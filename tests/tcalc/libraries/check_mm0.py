#!/usr/bin/env python3
"""An MM0 library, checked by the calculus with the definition of MM0's logic.

    check_mm0.py RUNNER PROGRAM [LIBRARY]

RUNNER is tests/tcalc/tcalc_session_main.c, compiled, and PROGRAM the compiled page MM0Logic, its theory MM0. A LIBRARY is a
file of MM0 with its proofs as text (.mmu). Its sorts, terms and definitions are added to the program, a definition as an
equation. An axiom is a line of the session, and a theorem is a lemma, whose derivation has the steps of the file; what a
conversion of the file unfolds is recorded in it, so the calculus does not search.

A line cannot have a hypothesis that holds for all values of a variable. An axiom with such a hypothesis, like
generalization, is an inference of the program. So is a theorem with one, and there it is written before it is proved.
It is proved for constants that nothing else mentions, with its hypotheses as lines, and this reader refuses a proof that
cites a theorem which does not come before it. A library is accepted if every operation is.

Without a LIBRARY the small one of this directory is checked, then the same with one change, for each of the changes below.
With a LIBRARY it is checked whole, and once more with wrong operations between the right ones."""
from pathlib import Path
import sys
import tempfile

from mm0 import Library, Writer, constructor, program, sort, sort_of, substitute
from session import ACCEPTED, Refused, answers, outcome, tally

HERE = Path(__file__).resolve().parent
SMALL = HERE / "mm0/small.mmu"
BUDGET = 10000000
OPENED = 1000                              # the names that a proof opens come after the unknowns of its theorem


class Proof:
    """The derivation for one theorem of the library."""

    def __init__(self, library, d, places, closed):
        self.library, self.d, self.places = library, d, places
        self.steps, self.contexts, self.known = [], {}, {}
        # A bound variable that the statement does not mention can have any value.
        env = {b.name: closed[b.sort] for b in [*d.binders, *d.dummies] if b.bound and b.sort in closed}
        if d.general:
            self.writer = Writer(library, d, lambda b, arguments: f'("{d.name}:{b.name}"{"".join(" " + a for a in arguments)})')
            env.update({b.name: f'("{d.name}:{b.name}")' for b in d.unknowns if b.bound})
            context = 0
        else:
            self.writer, bound = parameters(library, d)
            env.update(bound)
            context = self.context(0, [f"(binding @{k} {sort_of(d, b)})" for k, b in enumerate(d.unknowns, 1)] +
                                   [f"(hypothesis 0 0 (arguments {self.said(h, env)}))" for _, h in d.hypotheses])
        self.env = env
        self.step(d.proof, env, {}, context, 0, d.conclusion)

    def said(self, e, env): return f"{self.library.sort(e, self.d)} {self.writer.expression(e, env)}"

    def context(self, outer, entries):
        if not entries: return outer
        return self.contexts.setdefault(f"(context {outer} {' '.join(entries)})", len(self.contexts) + 1)

    def write(self, kind, e, env, context, *how):
        self.steps.append(f"({kind} (sequent 0 (arguments {self.said(e, env)}) {context}) {' '.join(how)})")
        return len(self.steps)

    def step(self, p, env, lets, context, opened, root=None):
        """(the number of a step that shows what the proof P shows, this statement). LETS has the proofs with a name. The
        ROOT is the last step, and says what the theorem says."""
        while p[0] == ":let" or p in lets: p, lets = (p[3], {**lets, p[1]: (p[2], lets)}) if p[0] == ":let" else lets[p]
        key = id(p) if isinstance(p, tuple) else p, context, tuple(sorted(env.items()))
        if key not in self.known or root: self.known[key] = self.new_step(p, env, lets, context, opened, root)
        return self.known[key]

    def new_step(self, p, env, lets, context, opened, root):
        d, library = self.d, self.library
        if isinstance(p, str):
            place = next((i for i, (name, _) in enumerate(d.hypotheses) if name == p), None)
            if place is None: raise Refused(f"{d.name} has no hypothesis {p}")
            said = d.hypotheses[place][1]
            if not d.general: return self.write("assumption", root or said, env, context, str(len(d.unknowns) + place + 1)), said
            values = "".join(" " + env[x] for x in d.names[place])
            return self.write("inference", root or said, env, context, f'(line (h "{d.name}" {place}){values})'), said
        if p[0] == ":conv":
            parent, before = self.step(p[3], env, lets, context, opened)
            edges, writer = [], self.writer
            self.convert(p[2], lambda e: e, "", False, lambda way, name, path, e: edges.append(f'({way} "{name}" (at{path}) {writer.expression(e, env)})'))
            self.steps.append(f"(computed (sequent 1 (arguments {library.sort(p[1], d)} {writer.expression(before, env)} = {writer.expression(p[1], env)}) arguments {context}) {len(self.places) + 1} "
                              f"(witness{''.join(' ' + edge for edge in edges)}))")
            return self.write("inference", root or p[1], env, context, "0", f"(parents {parent} {len(self.steps)})"), p[1]
        t = library.statements.get(p[0])
        if t is None or t.place >= d.place: raise Refused(f"{d.name} cites {p[0]}, which does not come before it")
        if len(p) < 2 or len(p[1]) != len(t.binders) or len(p) - 2 != len(t.hypotheses): raise Refused(f"{d.name} cites {t.name} with another number of parts")
        value = {b.name: a for b, a in zip(t.binders, p[1])}
        values = [self.writer.function(value[b.name], [value[x] for x in b.depends], env) for b in t.unknowns]
        parents, first = [], OPENED + opened
        for (_, h), names, q in zip(t.hypotheses, t.names, p[2:]):
            self.writer.variables([value[x] for x in names])
            new = [first + i for i in range(len(names))]
            first += len(names)
            inner = self.context(context, [f"(binding @{n} {sort(t.variable[x].sort)})" for n, x in zip(new, names)])
            scope = {**env, **{value[x]: f"@{n}" for n, x in zip(new, names)}}
            parents.append(str(self.step(q, scope, lets, inner, first - OPENED)[0]))
        said = substitute(t.conclusion, value)
        if t.general: rule = f"(instance {self.places[t.name]}{''.join(f' ({i} {v})' for i, v in enumerate(values))})"
        else: rule = f'(line (t "{t.name}"){"".join(" " + v for v in values)})'
        more = [f"(fresh {OPENED + opened} {first - OPENED - opened})"] if first > OPENED + opened else []
        return self.write("inference", root or said, env, context, rule, *more, *([f"(parents {' '.join(parents)})"] if parents else [])), said

    def sides(self, c):
        """the two sides of a conversion"""
        if isinstance(c, str): return c, c
        if c[0] == ":sym": return self.sides(c[1])[::-1]
        if c[0] == ":unfold": return (c[1], *c[2]), self.sides(c[4])[1]
        parts = [self.sides(a) for a in c[1:]]
        return (c[0], *(p[0] for p in parts)), (c[0], *(p[1] for p in parts))

    def convert(self, c, whole, path, forward, edge):
        """The unfoldings of a conversion, from its left side to its right side if FORWARD, otherwise back, as calls of EDGE.
        WHOLE puts an expression into the place of C, to which PATH leads."""
        if isinstance(c, str): return
        if c[0] == ":sym": self.convert(c[1], whole, path, not forward, edge)
        elif c[0] == ":unfold":
            t = self.library.terms.get(c[1])
            if t is None or t.body is None: raise Refused(f"{c[1]} is no definition")
            if len(c[2]) != len(t.binders) or len(c[3]) != len(t.dummies): raise Refused(f"{c[1]} is unfolded with another number of parts")
            body = substitute(t.body, dict(zip([b.name for b in [*t.binders, *t.dummies]], [*c[2], *c[3]])))
            if forward: edge("forward", c[1], path, whole(body))
            self.convert(c[4], whole, path, forward, edge)
            if not forward: edge("reverse", c[1], path, whole((c[1], *c[2])))
        else:
            t, now, place = self.library.term(c), [self.sides(a)[not forward] for a in c[1:]], 0
            for i, (b, a) in enumerate(zip(t.binders, c[1:])):
                if b.bound: continue
                self.convert(a, lambda e: whole((c[0], *now[:i], e, *now[i + 1:])), f"{path} {place}{' 0' * len(b.depends)}", forward, edge)
                now[i], place = self.sides(a)[forward], place + 1

    def text(self, steps=None):
        contexts = f" (contexts {' '.join(self.contexts)})" if self.contexts else ""
        return f"(derivation{contexts} {' '.join(steps or self.steps)})"


def parameters(library, d):
    """(a writer that calls the k-th unknown of D the name @k, the names of its bound unknowns)"""
    name = {b.name: f"@{k}" for k, b in enumerate(d.unknowns, 1)}
    writer = Writer(library, d, lambda b, arguments: f"(@apply {name[b.name]} {' '.join(arguments)})" if arguments else name[b.name])
    return writer, {b.name: name[b.name] for b in d.unknowns if b.bound}


def statement(library, d):
    """what an axiom says, if no hypothesis of it holds for all values of a variable"""
    writer, env = parameters(library, d)
    says = lambda e: f"(theorem {library.sort(e, d)} {writer.expression(e, env)})"
    context = [f"(binding @{k} {sort_of(d, b)})" for k, b in enumerate(d.unknowns, 1)] + [f"(given {says(h)})" for _, h in d.hypotheses]
    return f"(sequent (context {' '.join(context)}) {says(d.conclusion)})" if context else says(d.conclusion)


def closed_terms(library):
    """for each sort a term without variables, if there is one"""
    closed = {}
    for t in [t for _ in library.sorts for t in library.terms.values()]:
        parts = [b for b in t.binders if not b.bound]
        if t.sort not in closed and all(b.sort in closed for b in parts):
            closed[t.sort] = f'({" ".join([chr(34) + t.name + chr(34), *("".join(f"({x}. " for x in b.depends) + closed[b.sort] + ")" * len(b.depends) for b in parts)])})'
    return closed


def operations(library, d, places, closed):
    """The operations for an axiom or a theorem, each as (what it is, the command), and the derivation of a lemma."""
    if d.kind == "axiom": return [] if d.general else [("axiom", f'(given (t "{d.name}") {statement(library, d)})')], None
    proof, out = Proof(library, d, places, closed), []
    if not d.general: return [("theorem", f'(lemma (t "{d.name}") {proof.text()})')], proof
    for b in d.unknowns:
        out.append(("variable", f'(extend {constructor(f"{d.name}:{b.name}", [d.variable[x] for x in b.depends], b.sort, d)} ())'))
    for i, ((_, h), names) in enumerate(zip(d.hypotheses, d.names)):
        says = f"(theorem {proof.said(h, {**proof.env, **{x: f'@{k}' for k, x in enumerate(names, 1)}})})"
        context = " ".join(f"(binding @{k} {sort(d.variable[x].sort)})" for k, x in enumerate(names, 1))
        out.append(("hypothesis", f'(given (h "{d.name}" {i}) ' + (f"(sequent (context {context}) {says}))" if names else f"{says})")))
    return [*out, ("theorem", f"(proof (theorem {proof.said(d.conclusion, proof.env)}) {proof.text()})")], None


def session(runner, page, text, wrong=False):
    """(the library, the number of steps, for each operation what it is and the answer). With WRONG there are wrong
    operations between the others: before a lemma its proof with the conclusion of another one, and after it the same lemma
    again."""
    library = Library(text)
    source, places = program(library, Path(page).read_text())
    closed, items, steps, another = closed_terms(library), [], 0, {}
    for d in library.all:
        if d.kind not in ("axiom", "theorem"): continue
        own, proof = operations(library, d, places, closed)
        steps += own[-1][1].count("(sequent 0 (arguments ") + own[-1][1].count("(computed ") if own else 0
        if wrong and proof:
            sorts, said = tuple(sort_of(d, b) for b in d.unknowns), proof.said(d.conclusion, proof.env)
            other = another.get(sorts, said)
            if other != said: items.append(("wrong: the conclusion of another theorem", f'(lemma (wrong "{d.name}") {proof.text([*proof.steps[:-1], proof.steps[-1].replace(said, other, 1)])})'))
            another[sorts] = said
        items += own
        if wrong and proof: items.append(("wrong: once more", own[-1][1]))
    with tempfile.NamedTemporaryFile("w", suffix=".tcalc") as file:
        file.write(source)
        file.flush()
        return library, steps, list(zip([kind for kind, _ in items], answers(runner, file.name, [command for _, command in items], BUDGET)))


def verdict(runner, page, text):
    """None if a library is accepted, otherwise what stops it."""
    try: got = session(runner, page, text)[2]
    except Refused as why: return str(why)
    return next((f"{kind}: {answer[:200]}" for kind, answer in got if outcome(answer) not in ACCEPTED), None)


# The small library is right with these changes, too, each a text and what stands for it:
RIGHT = [
    ("a further definition", {"-- definitions are opened": "(def nothing () (wff ()) () (not (tru)))\n-- definitions are opened"}),
    ("a dummy variable of another name", {"(def tru () (wff ()) ((x nat)) (al x (eq x x)))": "(def tru () (wff ()) ((y nat)) (al y (eq y y)))"}),
    ("a definition is opened with another variable", {"(:conv (tru) (:unfold tru () (x) (al x (eq x x)))": "(:conv (tru) (:unfold tru () (y) (al y (eq y y)))",
                                                      "(theorem truth () () (tru) ((x nat))": "(theorem truth () () (tru) ((x nat) (y nat))"}),
    ("a definition is opened and closed again", {"(id ((an a b)))))": "(:conv (im (an a b) (an a b)) (im (:unfold an (a b) () (:sym (:unfold an (a b) () (not (im a (not b)))))) (an a b)) (id ((an a b))))))"}),
    ("another proof of the same", {"(a1i ((eq x x) (eq (zero) (zero))) (ax_refl ((zero)))) (ax_refl (x))": "(id ((eq (zero) (zero)))) (ax_refl ((zero)))",
                                   "(ax_mp ((eq x x) (eq (zero) (zero)))": "(ax_mp ((eq (zero) (zero)) (eq (zero) (zero)))"}),
]
# And it is wrong with these:
WRONG = [
    ("the parts of ax_mp are exchanged", {"(ax_mp (a b) k h)": "(ax_mp (a b) h k)"}),
    ("a theorem says something else than its proof", {"((h b)) (im a b) ()": "((h b)) (im b a) ()"}),
    ("a hypothesis says something else", {"((h a) (g (im a (im a b)))) b": "((h a) (g (im a (im b a)))) b"}),
    ("a hypothesis is missing", {"((h a) (g (im a (im a b)))) b": "((g (im a (im a b)))) b"}),
    ("a name of a proof is used outside of its scope", {"(:let k (ax_mp (a (im a b)) g h) (ax_mp (a b) k h))": "(ax_mp (a b) (:let k (ax_mp (a (im a b)) g h) k) k)"}),
    ("a theorem cites itself", {"(ax_mp (b (im a b)) (ax_1 (b a)) h)": "(a1i (a b) h)"}),
    ("a theorem with a variable hypothesis cites itself", {"(ax_gen (x (al y p)) (ax_gen (y p) h))": "(al2 (x y p) h)"}),
    ("a theorem cites a later one", {"(ax_refl (x)))\n\n(theorem al_self": "(self (x)))\n\n(theorem al_self"}),
    ("a theorem cites one that is not there", {"(axiom ax_refl": "(axiom ax_reflexive"}),
    ("a theorem is cited with another number of values", {"(ax_1 (b a)) h": "(ax_1 (b)) h"}),
    ("a hypothesis is proved for one value only", {"(ax_gen (x (eq x x)) (self (x)))": "(ax_gen (x (eq x x)) (self ((zero))))"}),
    ("a variable is mentioned outside of its hypothesis", {"((h (im p q))) (im (al x p) (al x q))": "((h (im p q))) (im p (al x q))"}),
    ("variables are bound in another order", {"((h p)) (al x (al y p))": "((h p)) (al y (al x p))"}),
    ("one of two hypotheses with a variable is used for one value only", {"(ax_gen (x q) (ax_mp (p q) h1 h2))": "(ax_mp (p (al x q)) (ax_5 (x p)) h2)"}),
    ("another variable is generalized", {"(ax_gen (x (eq x x)) (self (x)))": "(ax_gen (y (eq x x)) (self (x)))", "(al x (eq x x)) ()\n  (ax_gen": "(al x (eq x x)) ((y nat))\n  (ax_gen"}),
    ("ax_5 for a formula with the variable that it binds", {"(theorem self ((x nat)) () (eq x x) ()": "(theorem five ((x nat)) () (im (eq x x) (al x (eq x x))) () (ax_5 (x (eq x x))))\n(theorem self ((x nat)) () (eq x x) ()"}),
    ("a term stands in the place of a bound variable", {"(ax_gen (x (eq x x)) (self (x)))": "(ax_gen ((zero) (eq x x)) (self (x)))"}),
    ("a regular variable stands in the place of a bound one", {"(im (some a) (not (al x (not (eq x a))))) ((x nat))": "(im (some a) (not (al a (not (eq a a))))) ((x nat))"}),
    ("a definition is opened to something else", {"(im (:unfold an (a b) () (not (im a (not b)))) (not (im a (not b))))\n": "(im (:unfold an (b a) () (not (im a (not b)))) (not (im a (not b))))\n"}),
    ("a definition is not opened", {"(:conv (tru) (:unfold tru () (x) (al x (eq x x))) (ax_gen (x (eq x x)) (ax_refl (x))))": "(ax_gen (x (eq x x)) (ax_refl (x)))"}),
    ("a definition is opened in the other direction", {"(:sym (:unfold an (a b) () (not (im a (not b)))))": "(:unfold an (a b) () (not (im a (not b))))"}),
    ("a definition captures a variable", {"(theorem self ((x nat)) () (eq x x) ()": "(theorem captured ((x nat)) () (im (some x) (ex x (eq x x))) () (:conv (im (some x) (ex x (eq x x))) (im (:unfold some (x) (x) (ex x (eq x x))) (ex x (eq x x))) (id ((ex x (eq x x))))))\n(theorem self ((x nat)) () (eq x x) ()"}),
    ("something is opened that is no definition", {"(:unfold tru () (x) (al x (eq x x)))": "(:unfold zero () () (al x (eq x x)))"}),
    ("a definition has a free variable", {"(def tru () (wff ()) ((x nat)) (al x (eq x x)))": "(def tru () (wff ()) ((x nat) (y nat)) (al x (eq x y)))"}),
    ("a definition uses its argument outside of the binder", {"(def ex ((x nat) (p wff (x))) (wff ()) () (not (al x (not p))))": "(def ex ((x nat) (p wff (x))) (wff ()) () (not p))"}),
    ("a definition mentions itself", {"(def tru () (wff ()) ((x nat)) (al x (eq x x)))": "(def tru () (wff ()) () (not (tru)))"}),
    ("a definition has another sort than its body", {"(def tru () (wff ()) ((x nat)) (al x (eq x x)))": "(def tru () (nat ()) ((x nat)) (al x (eq x x)))"}),
    ("a term is declared a second time", {"-- definitions are opened": "(def tru () (wff ()) () (eq (zero) (zero)))\n-- definitions are opened"}),
    ("a theorem has the name of another one", {"(theorem al_self ": "(theorem self "}),
    ("a term has another number of arguments", {"(theorem id ((a wff ())) () (im a a) ()": "(theorem id ((a wff ())) () (im a) ()"}),
    ("a term has an argument of another sort", {"((h b)) (im a b) ()": "((h b)) (im a (zero)) ()"}),
    ("an axiom has an argument of another sort", {"(axiom ax_1 ((a wff ()) (b wff ())) () (im a (im b a)))": "(axiom ax_1 ((a wff ()) (b nat ())) () (im a (im b a)))"}),
    ("a parenthesis is missing", {"(self (x))))": "(self (x)))"}),
]


def check_small(runner, page):
    text = SMALL.read_text()
    def changed(change):
        out = text
        for old, new in change.items():
            if out.count(old) != 1: sys.exit(f"FAIL: {out.count(old)} places with {old} in the small library")
            out = out.replace(old, new)
        return out
    for what, change in [("as it is", {}), *RIGHT]:
        if why := verdict(runner, page, changed(change)): sys.exit(f"FAIL: the small library, {what}, is not accepted: {why}")
    for what, change in WRONG:
        why = verdict(runner, page, changed(change))
        if why is None: sys.exit(f"FAIL: accepted: {what}")
        print(f"  not accepted: {what}: {why}")
    print(f"PASS: MM0: a right library is accepted, with {len(RIGHT)} changes, too, and with {len(WRONG)} wrong ones it is not")


def check_library(runner, page, path):
    text = Path(path).read_text()
    for wrong in (False, True):
        library, steps, got = session(runner, page, text, wrong)
        for kind, answer in got:
            if (outcome(answer) in ACCEPTED) == kind.startswith("wrong"): sys.exit(f"FAIL: {kind}: {answer[:300]}")
        count = {kind: sum(d.kind == kind for d in library.all) for kind in ("theorem", "axiom", "def")}
        if not wrong: print(f"PASS: MM0: {count['theorem']} theorems are proved with {steps} steps, from {count['axiom']} axioms and {count['def']} definitions")
        else: print("PASS: MM0: wrong operations between them are not accepted and change nothing:", tally((k, outcome(a)) for k, a in got if k.startswith("wrong")))


if __name__ == "__main__":
    if len(sys.argv) == 3: check_small(*sys.argv[1:])
    elif len(sys.argv) == 4:
        try: check_library(*sys.argv[1:])
        except Refused as why: sys.exit(f"FAIL: the library is not accepted: {why}")
    else: sys.exit(__doc__)
