#!/usr/bin/env python3
"""HOL Light's library, checked by the calculus with the definition of HOL Light's logic.

    check_hol_light.py RUNNER PROGRAM [RECORD [SIZE]]

RUNNER is tests/tcalc/tcalc_session_main.c, compiled, and PROGRAM the compiled page HOLLogic, its theory HOL. A RECORD is
what hol_light_record.py writes while HOL Light loads a library: each inference of its kernel. A definition is a new
constant and the equation for it. A type definition is a new type, its two functions and their two theorems, and it comes
after the theorem from which it starts. The axioms are HOL Light's three, for the connectives that HOL Light defines.
Every theorem with a name is proved, as a lemma whose derivation has the inferences of the record. A record is accepted
if every operation is.

Without a RECORD the small one of this directory is checked, then the same with a change, for each of the changes below.
A RECORD is checked in sessions of SIZE lemmas each, and once more with wrong operations between the right ones. What a
session proves and a later one cites is given to the later one as the first one said it."""
from collections import Counter
from pathlib import Path
import re
import sys

from hol_light import ABSTRACTION, APPLICATION, BOUND, CONSTANT, VARIABLE, Library
from session import ACCEPTED, Refused, Table, answers, outcome, tally

HERE = Path(__file__).resolve().parent
SMALL = HERE / "hol_light/small.txt"
BUDGET = 100000000
RULES = {"R": "REFL", "B": "BETA", "F": "ABS", "V": "TRANS", "E": "MK_COMB", "P": "EQ_MP", "Z": "DEDUCT_ANTISYM_RULE"}
HEADS = {"bool": "Bool", "fun": "Fun", "=": "Equal"}                    # what the page has itself

# What the axioms say depends on these definitions. An index counts the binders between a variable and its own.
CONNECTIVES = {
    "T": r"((= (\bool. #0)) (\bool. #0))",
    "/\\": r"(\bool. (\bool. ((= (\(bool->(bool->bool)). ((#0 #2) #1))) (\(bool->(bool->bool)). ((#0 T) T)))))",
    "==>": r"(\bool. (\bool. ((= ((/\ #1) #0)) #1)))",
    "!": r"(\(A->bool). ((= #0) (\A. T)))",
    "?": r"(\(A->bool). (! (\bool. ((==> (! (\A. ((==> (#2 #0)) #1)))) #0))))",
    "F": r"(! (\bool. #0))",
    "~": r"(\bool. ((==> #0) F))",
    "ONE_ONE": r"(\(A->B). (! (\A. (! (\A. ((==> ((= (#2 #1)) (#2 #0))) ((= #1) #0)))))))",
    "ONTO": r"(\(A->B). (! (\B. (? (\A. ((= #1) (#2 #0)))))))",
}
AXIOMS = {
    r"(! (\(A->B). ((= (\A. (#1 #0))) #0)))",                          # ETA_AX
    r"(! (\(A->bool). (! (\A. ((==> (#1 #0)) (#1 (@ #1)))))))",        # SELECT_AX
    r"(? (\(ind->ind). ((/\ (ONE_ONE #0)) (~ (ONTO #0)))))",           # INFINITY_AX
}


class Scope:
    """Where a step stands: the number of its context and how many entries this has, how many names the proof has opened,
    the place and the entry of each hypothesis, and the entries of the terms, as their variables are called here."""

    def __init__(self, context, size, opened, assumed, terms, variable=None, outer=None):
        self.context, self.size, self.opened, self.assumed = context, size, opened, assumed
        self.terms, self.variable, self.outer = terms, variable, outer


class Session:
    """The commands of one session. Each term of the library is an entry of one table, once for all lemmas."""
    OPENED, WIDTH = 100000, 10000          # the names that a proof opens come after all others, and after those that it opened before

    def __init__(self, library, program):
        self.library, self.t, self.table = library, library.t, Table("hol")
        self.rules, self.judgments = ({name: i for i, name in enumerate(re.findall(rf"^\({word} (\S+)", program, re.M))} for word in ("infer", "mode"))
        if missing := {*RULES.values(), "MK_EQ", "DEST_EQ", "NONEMPTY"} - set(self.rules) | {"theorem", "equal"} - set(self.judgments):
            raise Refused(f"the program has no {' '.join(sorted(missing))}")
        self.names, self.names_opened, self.closed, self.closed_sorts = {}, {}, {}, {}
        self.proved, self.needed, self.count = set(), set(), 0
        self.another, self.wrong = {}, None

    # ---- terms as entries

    def put(self, *parts): return self.table.put(f"({' '.join(map(str, parts))})")

    def call(self, head, *parts): return self.put("app", '","', f'"{head}"', *parts)

    def head(self, kind, name):
        """what a type or a constant is called in the session"""
        return HEADS.get(name) or kind + " " + re.sub(r'[%"\\]', lambda c: f"%{ord(c[0]):02x}", name)

    def at_types(self, types):
        """From here on these type variables are the names @0 and so on."""
        self.sorts = {y: self.table.name_of_sort(k) for k, y in enumerate(types)}

    def sort(self, y):
        t = self.t
        known = self.sorts if t.type_vars[y] else self.closed_sorts
        k = known.get(y)
        if k is None:
            if t.type_args[y] is None: raise Refused(f"the type variable {t.type_name[y]} is not in scope")
            k = known[y] = self.call(self.head("type", t.type_name[y]), *map(self.sort, t.type_args[y]))
        return k

    def term(self, n, scope):
        t = self.t
        free = t.sets[t.free[n]]
        while scope.variable is not None and scope.variable not in free: scope = scope.outer
        known = scope.terms if free or t.tyfree[n] else self.closed
        k = known.get(n)
        if k is not None: return k
        kind, a, b = t.kind[n], t.a[n], t.b[n]
        if kind == APPLICATION: k = self.call("Comb", self.sort(t.type[b]), self.sort(t.type[n]), self.term(a, scope), self.term(b, scope))
        elif kind == ABSTRACTION: k = self.call("Abs", self.sort(a), self.sort(t.type[b]), f"(lam {self.term(b, scope)})")
        elif kind == CONSTANT: k = self.call(self.head("constant", t.names[a]), *map(self.sort, t.instance(n)))
        elif kind == BOUND: k = self.put("bound", a)
        else: raise Refused(f"the variable {t.names[a]} is not in scope")
        known[n] = k
        return k

    def judgment(self, n, equation, scope):
        """(judgment, entries) of the formula n, as an equation or as a theorem"""
        if not equation: return "theorem", [self.term(n, scope)]
        left, right = self.t.sides(n)
        return "equal", [self.sort(self.t.type[left]), self.term(left, scope), self.term(right, scope)]

    # ---- statements

    def label(self, i):
        """the line for inference i: a lemma, an axiom, or what is said of a new constant"""
        o, more = chr(self.library.op[i]), self.library.more
        if o == "C": return f'(said "{self.head("constant", more[i])}" 1)'
        if o in "AD": return f'(said "{self.head("constant", more[i if o == "A" else i - 1][2])}" {1 if o == "A" else 2})'
        return f"(l {i})"

    def equation(self, i): return self.library.op[i] not in b"X" and self.t.sides(self.library.conclusion[i]) is not None

    def scope(self, i):
        """The scope of statement i, and (name, entry, sort) for each of its variables, those for types first. The k-th
        variable of a sort has the same name in every statement."""
        types, variables, hypotheses, _ = self.library.statement(i)
        self.at_types(types)
        names, count = [(k, self.sorts[y], self.table.put('"Sort"')) for k, y in enumerate(types)], Counter()
        for v in variables:
            sort = self.sort(self.t.type[v])
            count[sort] += 1
            x = self.names.setdefault((sort, count[sort]), 100 + len(self.names))
            names.append((x, self.put("name", x), sort))
        if len(types) > 100 or len(self.names) > self.OPENED - 100: raise Refused("too many variables")
        scope = Scope(0, len(names), 0, {}, {v: entry for v, (_, entry, _) in zip(variables, names[len(types):])})
        for h in hypotheses:
            scope.size += 1
            scope.assumed[h] = scope.size, self.term(h, scope)
        return scope, names

    def says(self, i):
        """statement i, as an operation of the session takes it"""
        scope, names = self.scope(i)
        of = self.table.of
        judgment, entries = self.judgment(self.library.conclusion[i], self.equation(i), scope)
        context = [f"(binding @{x} {of(sort)})" for x, _, sort in names] + [f"(given (theorem {of(entry)}))" for _, entry in scope.assumed.values()]
        judgment = f"({judgment} {' '.join(map(of, entries))})"
        return f"(sequent (context {' '.join(context)}) {judgment})" if context else judgment

    # ---- proofs: a list of steps, each with the sequent that it shows

    def context(self, outer, entries):
        """the number of the context with these entries more"""
        if not entries: return outer
        text = f"(context {outer} {' '.join(entries)})"
        return self.contexts.setdefault(text, len(self.contexts) + 1)

    def sequent(self, judgment, entries, scope):
        return f"(sequent {self.judgments[judgment]} (arguments {' '.join(map(str, entries))}) {scope.context})"

    def infer(self, rule, n, equation, scope, parents, opened=None):
        fresh, parents = "" if opened is None else f" (fresh {opened} 1)", f" (parents {' '.join(map(str, parents))})" if parents else ""
        self.steps.append(f"(inference {self.sequent(*self.judgment(n, equation, scope), scope)} {self.rules.get(rule, rule)}{fresh}{parents})")
        return len(self.steps)

    def assumption(self, h, scope):
        if h not in scope.assumed: raise Refused("a hypothesis that is not assumed")
        place, entry = scope.assumed[h]
        self.steps.append(f"(assumption {self.sequent('theorem', [entry], scope)} {place})")
        return len(self.steps)

    def opening(self, v, scope):
        """(the scope in which the variable v has a new name, the name, its sort)"""
        sort, same = self.sort(self.t.type[v]), self.names_opened.setdefault(scope.opened, {})
        x = same.setdefault(sort, self.OPENED + self.WIDTH * scope.opened + len(same))
        if len(same) > self.WIDTH: raise Refused("too many sorts of variables that proofs open")
        entry = self.put("name", x)
        context = self.context(scope.context, [f"(binding {entry} {sort})"])
        return Scope(context, scope.size + 1, scope.opened + 1, scope.assumed, {v: entry}, v, scope), x, sort

    def assuming(self, h, scope):
        entry = self.term(h, scope)
        context = self.context(scope.context, [self.hypothesis(entry)])
        assumed = {**scope.assumed, h: (scope.size + 1, entry)}
        return Scope(context, scope.size + 1, scope.opened, assumed, scope.terms, scope.variable, scope.outer)

    def hypothesis(self, entry): return f"(hypothesis 0 {self.judgments['theorem']} (arguments {entry}))"

    def cite(self, i, scope):
        """(whether it is an equation, the step) for a statement that is there, at its values here"""
        j, of_type, of_term = self.library.instance(i)
        types, variables, hypotheses, _ = self.library.statement(j)
        if j not in self.proved and self.library.op[j] not in b"CXAD": self.needed.add(j)
        values = [self.sort(of_type(y)) for y in types] + [self.term(of_term(v), scope) for v in variables]
        parents = [self.assumption(of_term(h), scope) for h in hypotheses]
        rule = f"(line {' '.join([self.label(j), *map(str, values)])})"
        return self.equation(j), self.infer(rule, self.library.conclusion[i], self.equation(j), scope, parents)

    def step(self, i, scope, equation, top=False):
        """The number of a step that shows what inference i says, as an equation or as a theorem."""
        library, said = self.library, self.library.conclusion
        o, p, q = chr(library.op[i]), library.p[i], library.q[i]
        if o == "U": got, step = False, self.assumption(said[i], scope)
        elif o in "ST" or i in library.cited and not top: got, step = self.cite(i, scope)
        else:
            opened = None
            if o == "F":
                inner, opened, _ = self.opening(p, scope)
                parents = [self.step(q, inner, True)]
            elif o == "Z": parents = [self.step(p, self.assuming(said[q], scope), False), self.step(q, self.assuming(said[p], scope), False)]
            elif o in "EVP": parents = [self.step(p, scope, True), self.step(q, scope, o != "P")]
            else: parents = []
            got = o != "P"
            step = self.infer(RULES[o], said[i], got, scope, parents, opened)
        return step if got == equation else self.infer("DEST_EQ" if equation else "MK_EQ", said[i], equation, scope, [step])

    def lemma(self, i):
        """The operation that proves statement i. The proof can have variables that the statement does not have: any type is
        good for such a type variable, and each type has a value for such a variable."""
        self.contexts, self.steps = {}, []
        n, equation, (scope, names) = self.library.conclusion[i], self.equation(i), self.scope(i)
        scope.context = self.context(0, [f"(binding {entry} {sort})" for _, entry, sort in names] + [self.hypothesis(entry) for _, entry in scope.assumed.values()])
        types, variables, _, _ = self.library.statement(i)
        free, tyfree = self.library.used(i)
        for y in tyfree.difference(types): self.sorts[y] = self.sort(self.t.bool)
        outside = []
        for v in sorted(free.difference(variables)):
            inner, x, sort = self.opening(v, scope)
            outside.append((scope, x, sort))
            scope = inner
        self.step(i, scope, equation and not outside, top=self.library.op[i] not in b"ST")
        for scope, x, sort in reversed(outside):
            self.infer(f"(instance {self.rules['NONEMPTY']} (0 {sort}))", n, False, scope, [len(self.steps)], x)
        if outside and equation: self.infer("DEST_EQ", n, True, scope, [len(self.steps)])
        self.proved.add(i)
        self.count += len(self.steps)
        contexts = f" (contexts {' '.join(self.contexts)})" if self.contexts else ""
        text = lambda label, steps: f"(lemma {label} (derivation (terms {self.table.name}){contexts} {' '.join(steps)}))"
        # The same proof with the conclusion of an earlier lemma that has the same variables. It is wrong if the last step
        # has parents or cites something: any formula stands in REFL, and none of these takes another conclusion.
        says, last, self.wrong = self.judgment(n, equation, scope), self.steps[-1], None
        kind, other = (says[0], tuple(names)), self.another.get((says[0], tuple(names)), says[1])
        if other != says[1] and any(part in last for part in ("(parents ", "(line ", "(assumption ")):
            self.wrong = text(f"(wrong {i})", [*self.steps[:-1], last.replace(self.sequent(*says, scope), self.sequent(says[0], other, scope), 1)])
        self.another[kind] = says[1]
        return text(self.label(i), self.steps)

    # ---- the items of the library

    def new_type(self, name, arity):
        return f"(extend {self.table.constructor(self.head('type', name), arity, self.table.put(chr(34) + 'Sort' + chr(34)))} ())"

    def constant(self, name, *said):
        types = self.t.parameters(name)
        self.at_types(types)
        constructor = self.table.constructor(self.head("constant", name), len(types), self.sort(self.t.general[name]))
        return f"(extend {constructor} ({' '.join(map(self.says, said))}))"

    def axiom(self, i):
        """One of HOL Light's axioms, and no other one. What it says depends on the constants that it mentions, and they
        have to be HOL Light's own, too."""
        library, t = self.library, self.t
        formula, primitive = library.conclusion[i], {what[:2] for _, what in library.declared}
        if t.show(formula) not in AXIOMS: raise Refused(f"an axiom that HOL Light does not have: {t.show(formula)[:200]}")
        if "(ind->ind)" in t.show(formula) and ("type", "ind") not in primitive: raise Refused("an axiom for another type ind")
        seen, todo = {"="}, [formula]
        while todo:
            for name in t.constants(todo.pop()) - seen:
                seen.add(name)
                value = library.defined.get(name)
                if (name != "@" if value is None else t.show(value) != CONNECTIVES.get(name)): raise Refused(f"an axiom for another constant {name}")
                if value is not None: todo.append(value)
        return f"(given {self.label(i)} {self.says(i)})"

    def of(self, kind, what, *more):
        """The commands for an item of the library, each as (what it is, the command)."""
        library = self.library
        if kind == "type": commands = [self.new_type(what, *more)]
        elif kind == "constant": commands = [self.constant(what)]
        elif kind == "definition": commands = [self.constant(library.more[what], what)]
        elif kind == "new type":
            type_, abs_, rep = library.more[what]
            commands = [self.new_type(type_, library.arity[type_]), self.constant(abs_), self.constant(rep, what, what + 1)]
        elif kind == "axiom": commands = [self.axiom(what)]
        else: commands = [self.lemma(what)]
        return [("terms", entries) for entries in self.table.command()] + [(kind, command) for command in commands]


def pieces(library, size):
    """the items of the library in parts of SIZE lemmas"""
    part, count = [], 0
    for item in library.items():
        part.append(item)
        count += item[0] == "lemma"
        if count == size:
            yield part
            part, count = [], 0
    if part: yield part


def sessions(runner, program, library, size, wrong=False):
    """Checks the library in sessions of SIZE lemmas. Gives for each session its operations with their answers, and with WRONG
    also those of the same session with wrong operations between the others: before a lemma its proof with the conclusion of
    another one, and after each operation the same one again."""
    text, before, said = Path(program).read_text(), [], {}
    for part in pieces(library, size):
        session, lemmas = Session(library, text), [what for kind, what, *_ in part if kind == "lemma"]
        first, own, mixed = [command for item in before for command in session.of(*item)], [], []
        for item in part:
            for kind, command in session.of(*item):
                own.append((kind, command))
                if kind == "lemma" and session.wrong: mixed.append(("wrong: the conclusion of another lemma", session.wrong))
                mixed.append((kind, command))
                if kind != "terms": mixed.append(("wrong: once more", command))
        given = [("given", f"(given {session.label(i)} {said[i]})") for i in sorted(session.needed)]
        later = [("line", f"(line {session.label(i)})") for i in lemmas if library.last[i] > lemmas[-1]]
        def run(own):
            commands = first + given + own + later
            got = answers(runner, program, [command for _, command in commands], BUDGET)
            return [(kind, answer) for (kind, _), answer in zip(commands, got)]
        got = run(own)
        yield session, got, run(mixed) if wrong else []
        said = {i: statement for i, statement in said.items() if library.last[i] > lemmas[-1]} if lemmas else said
        for _, answer in got[len(got) - len(later):]:
            label, statement = re.fullmatch(r"\(line \(l (\d+)\) (.*)\)", answer).groups()
            said[int(label)] = statement
        before += [item for item in part if item[0] != "lemma"]


def verdict(runner, program, lines, size=20000):
    """None if a record is accepted, otherwise what stops it."""
    try:
        for _, got, _ in sessions(runner, program, Library(lines), size):
            for kind, answer in got:
                if outcome(answer) not in ACCEPTED: return f"{kind}: {answer[:200]}"
    except Refused as why: return str(why)
    return None


END = "N 102 83 | COPY"
A_TYPE = "y 0 two; b | two; b 0 26 | fun; k 27 two_ABS; b 26 0 | fun; k 28 two_REP; A {} two two_ABS two_REP; D"
ANY_TYPE = "y 1 wide; b 5 | wide; b 5 26 | fun; k 27 wide_ABS; b 26 5 | fun; k 28 wide_REP; A 90 wide wide_ABS wide_REP; D"

# What changes, and the lines that stand instead of a line, or after the last one. The small record is right with these changes:
RIGHT = [
    ("an inference cites another one that says the same", {"P 24 20": "P 24 21"}),
    ("a further definition", {END: "k 0 small; C 4 small"}),
    ("another type from the same theorem", {END: A_TYPE.format(80)}),
    ("a type of any type", {END: ANY_TYPE}),
    ("an axiom is told once more", {END: "X 28"}),
    ("a variable is called as a constant", {END: "v 1 T; R 84; e 0 84; e 85 84; N 103 86 | AGAIN"}),
]
# And it is wrong with these:
WRONG = [
    ("TRANS of equations whose middle terms differ", {"V 31 29": "V 31 30"}),
    ("TRANS in a theorem that is false", {"V 10 17": "V 10 12", "N 18 1 7 54 | BOTH": "N 18 1 54 | BOTH"}),
    ("EQ_MP with a theorem that is not the left side", {"P 7 1": "P 7 2"}),
    ("ABS for a variable of a hypothesis", {"F 10 32": "F 1 10", "N 35 68 | I_ABS": "", END: "f 1 5; e 3 84; N 35 1 85 | I_ABS"}),
    ("MK_COMB of a function and a value of another type", {"E 28 30": "E 28 2"}),
    ("INST with a value of another type", {"S 33 13 5": "S 33 10 5"}),
    ("INST for a constant", {"S 33 13 5": "S 33 5 13"}),
    ("BETA of an equation", {"B 12": "B 9"}),
    ("an inference cites itself", {"P 100 8": "P 101 8"}),
    ("a theorem says something else than its inference", {"N 34 64 | I_T": "N 34 60 | I_T"}),
    ("a theorem does not tell its hypothesis", {"N 10 1 9 | EQT_INTRO": "N 10 9 | EQT_INTRO"}),
    ("a constant at a type that it does not have", {END: "c 1 T; R 84; e 0 84; e 85 84; N 103 86 | AGAIN"}),
    ("a definition has a type variable that its type does not have", {END: "k 0 small; C 68 small"}),
    ("a definition has a free variable", {END: "k 0 small; C 1 small"}),
    ("a definition mentions its constant", {END: "k 0 small; c 0 small; C 84 small"}),
    ("a constant is defined a second time", {END: "k 0 T; C 5 T"}),
    ("a formula of another type is no definition of this constant", {END: "k 0 small; C 11 small"}),
    ("a type definition without its theorem", {END: A_TYPE.format(103)}),
    ("a type definition whose theorem has a wrong proof", {"P 79 8": "P 79 3"}),
    ("a type definition whose theorem has a hypothesis", {END: "U 48; " + A_TYPE.format(103)}),
    ("a type definition whose theorem is no P x", {END: A_TYPE.format(8)}),
    ("a type definition whose predicate has a free variable", {END: A_TYPE.format(27)}),
    ("a type that does not take the type variable of its predicate", {END: ANY_TYPE.replace("y 1 wide; b 5 | wide", "y 0 wide; b | wide")}),
    ("a type is defined a second time", {END: "y 0 one"}),
    ("an axiom that HOL Light does not have", {END: "X 5"}),
    ("an axiom for another connective of the same name", {"e 16 17": "e 16 14", "T 40 5 11": None}),
]


def changed(text, change):
    """The lines of a record with other lines in the places of some; None ends the record there."""
    lines = text.splitlines()
    for old, new in change.items():
        if lines.count(old) != 1: sys.exit(f"FAIL: {lines.count(old)} lines {old} in the small record")
        place = lines.index(old)
        if new is None: return lines[:place]
        lines[place:place + 1] = ([old] if old == END else []) + (new.split("; ") if new else [])
    return lines


def check_small(runner, program):
    text = SMALL.read_text()
    for what, change, *size in [("as it is", {}), ("in sessions of two lemmas", {}, 2), *RIGHT]:
        if why := verdict(runner, program, changed(text, change), *size): sys.exit(f"FAIL: the small record, {what}, is not accepted: {why}")
    for what, change in WRONG:
        why = verdict(runner, program, changed(text, change))
        if why is None: sys.exit(f"FAIL: accepted: {what}")
        print(f"  not accepted: {what}: {why}")
    print(f"PASS: HOL Light: a right record is accepted, with {len(RIGHT)} changes, too, and with {len(WRONG)} wrong ones it is not")


def check_record(runner, program, path, size):
    with open(path, encoding="utf-8") as lines: library = Library(lines)
    count, steps, wrong = Counter(kind for kind, *_ in library.items()), 0, []
    for session, got, mixed in sessions(runner, program, library, size, wrong=True):
        steps += session.count
        for kind, answer in got + mixed:
            if (outcome(answer) in ACCEPTED) == kind.startswith("wrong"): sys.exit(f"FAIL: {kind}: {answer[:300]}")
        if [one for one in mixed if not one[0].startswith("wrong")] != got: sys.exit("FAIL: a wrong operation changes a later answer")
        wrong += [(kind, outcome(answer)) for kind, answer in mixed if kind.startswith("wrong")]
    print(f"PASS: HOL Light: {len(library.named)} theorems are proved, by {count['lemma']} lemmas with {steps} steps, from "
          f"{count['axiom']} axioms, {count['definition']} definitions and {count['new type']} type definitions")
    print("PASS: HOL Light: wrong operations between them are not accepted and change nothing:", tally(wrong))


if __name__ == "__main__":
    if len(sys.argv) == 3: check_small(*sys.argv[1:])
    elif len(sys.argv) in (4, 5):
        try: check_record(*sys.argv[1:4], int(sys.argv[4]) if len(sys.argv) == 5 else 20000)
        except Refused as why: sys.exit(f"FAIL: the record is not accepted: {why}")
    else: sys.exit(__doc__)
