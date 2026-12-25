#!/usr/bin/env python3
"""A derivation can list its contexts, and its steps then name them by number.

An entry of the list is an earlier context with more assumptions. A step has
the same meaning whether it names its context or writes it out. It can assume
less than the premise that cites it, since what is derived from some
assumptions is derived from more. It can assume nothing that the premise does
not have, and it leaves out nothing if it asks that something is absent.
The work of the check follows the number of the steps, however deep they are
nested.
"""

import argparse
import re
import subprocess


SIGNATURE = """(store set)
(native-binder lam)
(result-sort "S" "Sort")
(result-sort "T" "Sort")
(telescope "s" (result "S"))
(telescope "zero" (result "T"))
(telescope "one" (Pi "T" (x. (result "T"))))
(telescope "pair" (Pi "T" (x. (Pi "T" (y. (result "T"))))))
(telescope "all" (Pi (Arrow "T" "T") (b. (result "T"))))
(telescope "both" (Pi (Arrow "T" (Arrow "T" "T")) (b. (result "T"))))
(telescope "every" (Pi "Sort" (A. (Pi (Arrow A "T") (b. (result "T"))))))
(mode Good (in 0) (telescope (Pi "T" (x. (result Claim)))))
(mode Near (in 0 1) (telescope (Pi "T" (x. (Pi "T" (y. (result Claim)))))))
(mode Any (in 0 1) (telescope (Pi "Sort" (A. (Pi A (x. (result Claim)))))))
(mode Length (in 0) (out 1) (telescope (Pi "T" (x. (Pi "T" (n. (result Claim)))))))
(family good Good)
(family near Near)
(family any Any)
(family length Length)
"""
GOOD, NEAR, ANY, LENGTH = range(4)
# What an inference opens and assumes. The order here is the order of their numbers.
INFERENCES = {
    "zero": '(infer Zero --- (Good ("zero")))',
    "pair": '(infer Pair (($x "T") ($y "T")) (Good $x) (Good $y) --- (Good ("pair" $x $y)))',
    "all": '''(infer All (($b (Arrow "T" "T")))
  (fresh ($x "T") (with (good $x) (Good (@apply $b $x)))) --- (Good ("all" $b)))''',
    "both": '''(infer Both (($b (Arrow "T" (Arrow "T" "T"))))
  (fresh ($x "T") (with (good $x) (fresh ($y "T") (with (near $x $y) (Good (@apply $b $x $y))))))
  --- (Good ("both" $b)))''',
    "every": '''(infer Every (($A "Sort") ($b (Arrow $A "T")))
  (fresh ($x $A) (with (any $A $x) (Good (@apply $b $x)))) --- (Good ("every" $A $b)))''',
}
# Other inferences for ("both" (x. (y. ...))) and ("one" ...).
APART = '''(infer Both (($b (Arrow "T" (Arrow "T" "T"))))
  (fresh ($x "T") (with (good $x) (fresh ($y "T") (with (good $y) (Good (@apply $b $x $y))))))
  --- (Good ("both" $b)))'''
TWICE = '''(infer All (($b (Arrow "T" "T")))
  (fresh ($x "T") (with (good $x) (with (good $x) (Good (@apply $b $x))))) --- (Good ("all" $b)))'''
ASSUME = '(infer One (($x "T")) (with (good ("zero")) (Good $x)) --- (Good ("one" $x)))'
FORGET = '(infer One (($x "T")) (reset (good) (Good $x)) --- (Good ("one" $x)))'
RENEW = '(infer One (($x "T")) (reset (good) (with (good ("zero")) (Good $x))) --- (Good ("one" $x)))'
RETRACT = '(infer One (($x "T")) (with (good ("zero")) (reset (good) (Good $x))) --- (Good ("one" $x)))'
MEASURE = '''(infer All (($b (Arrow "T" "T")))
  (fresh ($x "T") (with (length $x ("zero")) (Good (@apply $b $x)))) --- (Good ("all" $b)))'''
# The first premise of ("pair" ...) has an assumption. PLAIN is right under it, and the other two are not:
# they ask that it is not there.
NEARBY = '''(infer Pair (($x "T") ($y "T")) (with (near ("zero") ("zero")) (Good $x)) (Good $y)
  --- (Good ("pair" $x $y)))'''
PLAIN = '(infer One (($x "T")) (Good $x) --- (Good ("one" $x)))'
ABSENT = '(infer One (($x "T")) (absent (Near ("zero") ("zero"))) (Good $x) --- (Good ("one" $x)))'
NO_FAMILY = '(infer One (($x "T")) (empty (near)) (Good $x) --- (Good ("one" $x)))'
# An assumption with a sort and a term that only the derivation gives.
WITNESS = '(infer One (($x "T")) (with (any $A $w) (Good $x)) --- (Good ("one" $x)))'
FORGOTTEN = '(infer One (($x "T")) (with (any $A $w) (reset (any) (Good $x))) --- (Good ("one" $x)))'
UNUSED = '(infer Unused (($x "T")) (absent (Near $x $x)) (empty (good)) --- (Good ("pair" $x $x)))'
STRANGE = '''(infer One (($x "T")) (with (good ("strange")) (fresh ($y "T") (Good $x)))
  --- (Good ("one" $x)))'''
TERM = '(infer One (($x "T")) --- (Good $x))'
SPARE = '(infer One (($x "T") ($w "T")) (Good $x) --- (Good ("one" $x)))'
SORTED = '(infer Every (($A "Sort") ($b (Arrow $A "T"))) (fresh ($x $A) (Good $x)) --- (Good ("every" $A $b)))'
NAMES = {"x": 0, "y": 1, "z": 2}
EMPTY = 0


class Derivation:
    """A list of terms, a list of contexts, and steps. Equal terms have one entry."""

    def __init__(self):
        self.terms, self.contexts, self.steps = [], [], []

    def term(self, text):
        if text not in self.terms:
            self.terms.append(text)
        return self.terms.index(text) + 1

    def app(self, head, *arguments):
        items = (self.term(f'"{head}"'), *arguments)
        return self.term(f'(app "@tuple" {" ".join(map(str, items))})')

    def name(self, number):
        return self.term(f"(name {number})")

    def assumes(self, family, *arguments):
        return f"(hypothesis {family} {family} (arguments {' '.join(map(str, arguments))}))"

    def binds(self, name, sort="T"):
        return f"(binding {name} {self.term(chr(34) + sort + chr(34))})"

    def context(self, outer, *assumptions):
        """The number of a new entry, the context OUTER with these assumptions behind its own."""
        self.contexts.append((outer, assumptions))
        return len(self.contexts)

    def assume(self, context, position, term):
        return self.step("assumption", term, context, str(position))

    def infer(self, context, inference, term, *parents, first=0, opens=0, values=()):
        """An inference that a page adds has the number behind the others. The values are pairs (VARIABLE, TERM)."""
        cited = " ".join(("parents", *map(str, parents)))
        site = list(INFERENCES).index(inference) if inference in INFERENCES else len(INFERENCES)
        if values:
            site = f"(instance {' '.join((str(site), *(f'({chr(34)}{x}{chr(34)} {t})' for x, t in values)))})"
        return self.step("inference", term, context, f"{site} (fresh {first} {opens}) ({cited}) (reads) (members)")

    def step(self, kind, term, context, rest):
        """The number of a new step, which says that the term is good."""
        self.steps.append((kind, term, context, rest))
        return len(self.steps)

    def whole(self, context):
        """All assumptions of a context, from the outside."""
        if not context:
            return ()
        outer, own = self.contexts[context - 1]
        return (*self.whole(outer), *own)

    def text(self, listed=True):
        def scope(context):
            return str(context) if listed else f"({' '.join(('context', *self.whole(context)))})"

        entries = [f"({' '.join(('context', str(outer), *own))})" for outer, own in self.contexts]
        table = f"(contexts {' '.join(entries)}) " if listed and entries else ""
        steps = [f"({kind} (sequent {GOOD} (arguments {term}) {scope(context)}) {rest})"
                 for kind, term, context, rest in self.steps]
        return f"(derivation (terms {' '.join(self.terms)}) {table}{' '.join(steps)})"


def assumption(d, words):
    """"x" and "x at S" bind a name. "good x", "good zero", "near x y", "length x y" and "S x" are facts."""
    first, *rest = words.split()
    if first in NAMES:
        return d.binds(d.name(NAMES[first]), rest[1] if rest else "T")
    subjects = [d.name(NAMES[word]) if word in NAMES else d.app(word) for word in rest]
    families = {"good": GOOD, "near": NEAR, "length": LENGTH}
    return d.assumes(families[first], *subjects) if first in families else d.assumes(ANY, d.app(first), *subjects)


def tree(text):
    """(all x (all y zero)) as nested lists, and a word as it is."""
    stack = [[]]
    for token in re.findall(r"[()]|[^()\s]+", text):
        if token == "(":
            stack.append([])
        elif token == ")":
            stack[-2].append(stack.pop())
        else:
            stack[-1].append(token)
    return stack[0][0]


def derive(entries, goal, at, **values):
    """The proof that the goal is good: an inference for each constructor and an assumption for each name.

    `x@3` cites the assumption at place 3, and (one y GOAL) opens a name that ("one" GOAL) does not have.
    The entries are (OUTER, WORDS ...), and `at` has the contexts of the steps, each before those of its
    premises. The values are those of variables of the inference for "one"."""
    d = Derivation()
    for outer, *own in entries:
        d.context(outer, *(assumption(d, words) for words in own))
    contexts = iter(at)

    def term(goal, bound=()):
        if isinstance(goal, str):
            word = goal.partition("@")[0]
            return d.app(word) if word not in NAMES else \
                d.term(f"(bound {bound.index(word)})") if word in bound else d.name(NAMES[word])
        head, *rest = goal
        if head == "bound":
            return d.term(f"(bound {rest[0]})")
        if head == "every":
            return d.app(head, d.app(rest[0]), abstraction(rest[1:], bound))
        if head in ("all", "both"):
            return d.app(head, abstraction(rest, bound))
        if head == "one":
            return d.app(head, term(rest[-1], bound))
        return d.app(head, *(term(part, bound) for part in rest))

    def abstraction(parts, bound):
        *names, body = parts
        made = term(body, (*reversed(names), *bound))
        for _ in names:
            made = d.term(f"(lam {made})")
        return made

    def prove(goal):
        context = next(contexts)
        if isinstance(goal, str) and "@" in goal:
            return d.assume(context, goal.partition("@")[2], term(goal))
        head, *rest = [goal] if isinstance(goal, str) else goal
        opened = rest[1:-1] if head == "every" else rest[:-1] if head in ("all", "both", "one") else []
        parents = [prove(premise) for premise in (rest[-1:] if opened else rest)]
        return d.infer(context, head, term(goal), *parents, first=NAMES[opened[0]] if opened else 3, opens=len(opened),
                       values=[(x, term(value)) for x, value in values.items()] if head == "one" else ())

    prove(tree(goal))
    return d


def run(binary, program):
    done = subprocess.run([binary, "--lang", "tcalc", "/dev/stdin"], input=program, text=True, capture_output=True, timeout=600)
    return done.stdout.strip() or done.stderr.strip()


def answer(binary, question, *, inferences=(), closed=True, budget=10**8):
    """`inferences` replaces those with the same name and adds the others."""
    rules = dict(INFERENCES)
    for rule in inferences:
        rules[rule.split()[1].lower()] = rule
    page = SIGNATURE + ("(object-signature)\n" if closed else "") + "\n".join(rules.values())
    return run(binary, f"(budget {budget})\n{page}\n{question}\n")


def read(binary, derivation, listed=True, **page):
    """The verdict on a derivation, and all that was said."""
    said = answer(binary, f"(read-judgment {derivation.text(listed)})", **page)
    verdict = re.match(r"\(judgment-proof (\w+)", said)
    assert verdict or "error:" in said, said
    return verdict[1] if verdict else "unreadable", said


X, Y = (EMPTY, "good x", "x"), (1, "good y", "y")
ONE_BY_ONE, AT_ONCE = "(all x (all y zero))", "(both x y zero)"
CASES = [
    # The context of the premise. A context is a set, so equal entries, more
    # entries and another order change nothing.
    ("checked", "each entry adds a name", [X, Y], ONE_BY_ONE, [EMPTY, 1, 2]),
    ("checked", "the inner assumption is used", [X, Y], "(all x (all y y@3))", [EMPTY, 1, 2]),
    ("checked", "the outer assumption is used", [X, Y], "(all x (all y x@1))", [EMPTY, 1, 2]),
    ("checked", "the bindings come first", [(EMPTY, "x", "good x"), (1, "y", "good y")], "(all x (all y y@4))", [EMPTY, 1, 2]),
    ("checked", "equal entries", [X, X, (2, "good y", "y")], ONE_BY_ONE, [EMPTY, 1, 3]),
    ("checked", "an equal entry in another order", [X, (EMPTY, "x", "good x"), (2, "y", "good y")], ONE_BY_ONE, [EMPTY, 1, 3]),
    ("checked", "two entries continue the same one", [X, Y, (1, "good z", "z")],
     "(all x (pair (all y y@3) (all z (pair z@3 x@1))))", [EMPTY, 1, 1, 2, 1, 3, 3, 3]),
    ("checked", "two parts open the same name", [X, X], "(pair (all x x@1) (all x zero))", [EMPTY, EMPTY, 1, EMPTY, 2]),
    ("checked", "one entry for two names", [(EMPTY, "good x", "x", "near x y", "y")], AT_ONCE, [EMPTY, 1]),
    ("checked", "an entry for each of two names", [X, (1, "near x y", "y")], AT_ONCE, [EMPTY, 2]),
    ("checked", "four entries for two names", [(EMPTY, "x"), (1, "good x"), (2, "y"), (3, "near x y")], AT_ONCE, [EMPTY, 4]),
    ("checked", "the sort of the name is an argument", [(EMPTY, "S x", "x at S")], "(every S x zero)", [EMPTY, 1]),
    # A part of it.
    ("checked", "without the inner assumption", [X, (1, "y")], ONE_BY_ONE, [EMPTY, 1, 2]),
    ("checked", "without the inner entry", [X], ONE_BY_ONE, [EMPTY, 1, 1]),
    ("checked", "without the outer entry", [X, (EMPTY, "good y", "y")], ONE_BY_ONE, [EMPTY, 1, 2]),
    ("checked", "without any assumption", [], ONE_BY_ONE, [EMPTY, EMPTY, EMPTY]),
    ("checked", "only the assumption that is used", [(EMPTY, "good y", "y")], "(all x (all y y@1))", [EMPTY, EMPTY, 1]),
    ("checked", "without the inner entry of two", [X], AT_ONCE, [EMPTY, 1]),
    # Not a part of it.
    ("invalid", "a name without its binding", [X, (1, "good y")], ONE_BY_ONE, [EMPTY, 1, 2]),
    ("invalid", "the outer name of two without its binding", [(EMPTY, "near x y", "y")], AT_ONCE, [EMPTY, 1]),
    ("invalid", "one assumption more", [X, (1, "good y", "y", "good zero")], ONE_BY_ONE, [EMPTY, 1, 2]),
    ("invalid", "one assumption instead of another", [X, (1, "near y y", "y")], ONE_BY_ONE, [EMPTY, 1, 2]),
    ("invalid", "the same assumptions behind another context", [X, (EMPTY, "good z", "z"), (2, "good y", "y")], ONE_BY_ONE, [EMPTY, 1, 3]),
    ("invalid", "the context of a sister", [X], "(pair (all x zero) (all y zero))", [EMPTY, EMPTY, 1, EMPTY, 1]),
    ("invalid", "a context for a closed conclusion", [X, Y], ONE_BY_ONE, [1, 1, 2]),
    ("invalid", "a name that the premise does not have", [(EMPTY, "x")], "(pair zero zero)", [EMPTY, 1, EMPTY]),
    ("invalid", "the name has another sort", [(EMPTY, "good x", "x at S"), Y], ONE_BY_ONE, [EMPTY, 1, 2]),
    ("invalid", "the assumption about the other name", [X, Y], "(all x (all y x@3))", [EMPTY, 1, 2]),
    ("invalid", "a binding is no assumption", [X, Y], "(all x (all y x@2))", [EMPTY, 1, 2]),
    ("invalid", "no assumption has this place", [X, Y], "(all x (all y y@5))", [EMPTY, 1, 2]),
    ("invalid", "the inner entry belongs to another step", [X, (1, "near x z", "z")], AT_ONCE, [EMPTY, 2]),
    ("invalid", "the outer entry belongs to another step", [(EMPTY, "S x", "x at S"), (1, "near x y", "y")], AT_ONCE, [EMPTY, 2]),
    ("invalid", "a sort that is not declared", [(EMPTY, "U x", "x at U")], "(every U x zero)", [EMPTY, 1]),
]
# Pages with other inferences.
OTHERS = [
    # Assumptions that do not depend on each other, one that is made twice, and one that is there already.
    ((APART,), "checked", "the entries of two names exchanged", [(EMPTY, "good y", "y"), (1, "good x", "x")], AT_ONCE, [EMPTY, 2]),
    ((APART,), "checked", "only one of them", [(EMPTY, "good y", "y")], AT_ONCE, [EMPTY, 1]),
    ((TWICE,), "checked", "an assumption that is made twice", [X], "(all x zero)", [EMPTY, 1]),
    ((TWICE,), "checked", "and written twice", [(EMPTY, "good x", "good x", "x")], "(all x zero)", [EMPTY, 1]),
    ((TWICE,), "invalid", "and another one written", [(EMPTY, "good x", "good zero", "x")], "(all x zero)", [EMPTY, 1]),
    ((ASSUME,), "checked", "an assumption that is there already", [(EMPTY, "good zero")], "(one (one zero))", [EMPTY, 1, 1]),
    ((ASSUME,), "checked", "and written again", [(EMPTY, "good zero"), (1, "good zero")], "(one (one zero))", [EMPTY, 1, 2]),
    # An answer belongs to its assumption.
    ((MEASURE,), "checked", "an assumption with its answer", [(EMPTY, "length x zero", "x")], "(all x zero)", [EMPTY, 1]),
    ((MEASURE,), "checked", "without it", [(EMPTY, "x")], "(all x zero)", [EMPTY, 1]),
    ((MEASURE,), "invalid", "with another answer", [(EMPTY, "length x x", "x")], "(all x zero)", [EMPTY, 1]),
    # A premise without the assumptions of a family.
    ((FORGET,), "checked", "a family is dropped", [X, (EMPTY, "x")], "(all x (one zero))", [EMPTY, 1, 2]),
    ((FORGET,), "checked", "and the name too", [X], "(all x (one zero))", [EMPTY, 1, EMPTY]),
    ((FORGET,), "invalid", "and the step has it", [X], "(all x (one zero))", [EMPTY, 1, 1]),
    ((RENEW,), "checked", "one of its assumptions is made again", [X, (EMPTY, "x", "good zero")], "(all x (one zero))", [EMPTY, 1, 2]),
    ((RENEW,), "checked", "and not used", [X, (EMPTY, "x")], "(all x (one zero))", [EMPTY, 1, 2]),
    ((RENEW,), "invalid", "and the step has the others", [X, (1, "good zero")], "(all x (one zero))", [EMPTY, 1, 2]),
    ((RETRACT,), "checked", "it is made before", [], "(one zero)", [EMPTY, EMPTY]),
    ((RETRACT,), "invalid", "and the step has it", [(EMPTY, "good zero")], "(one zero)", [EMPTY, 1]),
    # A step that asks that something is not assumed, and one that rests on it.
    ((NEARBY, PLAIN), "checked", "the step leaves an assumption out", [], "(pair (one zero) zero)", [EMPTY] * 4),
    ((NEARBY, ABSENT), "invalid", "which has to be absent", [], "(pair (one zero) zero)", [EMPTY] * 4),
    ((NEARBY, NO_FAMILY), "invalid", "whose family has to be empty", [], "(pair (one zero) zero)", [EMPTY] * 4),
    ((NEARBY, PLAIN), "checked", "a step above leaves it out", [X], "(pair (all x (one zero)) zero)", [EMPTY, EMPTY, 1, 1, EMPTY]),
    ((NEARBY, ABSENT), "invalid", "which has to be absent below", [X], "(pair (all x (one zero)) zero)", [EMPTY, EMPTY, 1, 1, EMPTY]),
    ((NEARBY, NO_FAMILY), "invalid", "whose family has to be empty below", [X], "(pair (all x (one zero)) zero)", [EMPTY, EMPTY, 1, 1, EMPTY]),
    ((ABSENT,), "checked", "nothing is left out", [X], "(all x (one zero))", [EMPTY, 1, 1]),
    ((NO_FAMILY,), "checked", "nothing is left out", [X], "(all x (one zero))", [EMPTY, 1, 1]),
    ((ABSENT,), "checked", "only the premise leaves something out", [X], "(all x (one zero))", [EMPTY, 1, EMPTY]),
]
# These lists of contexts are refused before any step is checked.
MALFORMED = [
    ("a later entry", [(2, "good y", "y"), X], ONE_BY_ONE, [EMPTY, 2, 1]),
    ("the entry itself", [X, (2, "good y", "y")], ONE_BY_ONE, [EMPTY, 1, 2]),
    ("no entry has this number", [X, Y], ONE_BY_ONE, [EMPTY, 1, 3]),
    ("a name bound again", [X, (1, "good y", "y", "x")], ONE_BY_ONE, [EMPTY, 1, 2]),
    ("a name bound twice in one entry", [(EMPTY, "good x", "x", "x"), Y], ONE_BY_ONE, [EMPTY, 1, 2]),
    ("a name bound further inside than its use", [(EMPTY, "good x"), (1, "x", "good y", "y")], ONE_BY_ONE, [EMPTY, 1, 2]),
    ("the entries of two names exchanged", [(EMPTY, "near x y", "y"), (1, "good x", "x")], AT_ONCE, [EMPTY, 2]),
    ("an entry that nothing cites", [X, Y, (EMPTY, "good y", "y")], ONE_BY_ONE, [EMPTY, 1, 2]),
    ("an entry that adds nothing", [X, Y, (2,)], ONE_BY_ONE, [EMPTY, 1, 3]),
]


def check_meanings(binary):
    """The same verdict, and the same answer, for both forms of the contexts and with one inference more."""
    for page, expected, title, *case in [*(((), *case) for case in CASES), *OTHERS]:
        said = read(binary, derive(*case), inferences=page)
        assert said[0] == expected, (page, title, said)
        for listed, more in ((False, page), (True, (*page, UNUSED))):
            again = read(binary, derive(*case), listed, inferences=more)
            assert again == said, (page, title, listed, again, said)
    for title, *case in MALFORMED:
        assert read(binary, derive(*case))[0] == "unreadable", title


def check_open_signature(binary):
    """An assumption about a constant that is not declared leaves its derivation undecided, however often
    its context is cited, whatever else becomes known, and also if no step has it."""
    for own in [("good strange", "y"), ("y", "good strange"), ("y",)]:
        derivation = derive([X, (1, *own)], "(all x (one y (pair x@1 x@1)))", [EMPTY, 1, 2, 2, 2])
        for form in (True, False):
            for closed, expected in [(False, "undecided"), (True, "invalid")]:
                verdict = read(binary, derivation, form, inferences=(STRANGE,), closed=closed)[0]
                assert verdict == expected, (own, form, closed, verdict)


def check_visible_names(binary):
    """A step uses the names of its context and no others, whatever numbers they have."""
    for goal, at, expected in [("x", [EMPTY], "invalid"), ("(all x x)", [EMPTY, 1], "checked")]:
        assert read(binary, derive([X] if len(at) > 1 else [], goal, at), inferences=(TERM,))[0] == expected, goal
    for name, expected in [("x", "checked"), ("y", "invalid"), ("z", "checked")]:
        proof = derive([(EMPTY, "x"), (1, "z")], name, [2]).text()
        said = answer(binary, f'(read-sequent (context (binding @0 "T") (binding @2 "T")) {proof})', inferences=(TERM,))
        assert said.startswith(f"(sequent-proof {expected}"), (name, said)
    for value, expected in [("x", "checked"), ("zero", "checked"), ("y", "invalid")]:
        proof = derive([X], "(all x (one zero))", [EMPTY, 1, EMPTY], w=value)
        assert read(binary, proof, inferences=(SPARE,))[0] == expected, value
    # A step that uses a name has its binding, whether the inference opens the name or its own context has it.
    for goal, at, expected in [("(all x x)", [EMPTY, EMPTY], "invalid"), ("(all x (pair x x))", [EMPTY, 1, 1, 1], "checked"),
                               ("(all x (pair x x))", [EMPTY, 1, 1, EMPTY], "invalid")]:
        proof = derive([(EMPTY, "x")] if any(at) else [], goal, at)
        assert read(binary, proof, inferences=(TERM,))[0] == expected, (goal, at)


def check_left_out_terms(binary):
    """What an inference assumes has to be formed, also where no step has the assumption."""
    values = [
        ("checked", dict(A="S", w="s")), ("checked", dict(A="T", w="zero")), ("checked", dict(A="T", w="(one zero)")),
        ("invalid", dict(A="S", w="zero")), ("invalid", dict(A="T", w="(one s)")), ("invalid", dict(A="zero", w="zero")),
        ("invalid", dict(A="U", w="zero")), ("invalid", dict(A="T", w="x")), ("invalid", dict(A="T", w="(bound 0)")),
    ]
    for expected, given in values:
        for rule in (WITNESS, FORGOTTEN):
            proof = derive([], "(one zero)", [EMPTY, EMPTY], **{x: tree(word) for x, word in given.items()})
            verdict = read(binary, proof, inferences=(rule,))[0]
            assert verdict == expected, (given, rule, verdict)
    # The premise says that the name x is good, which is right only if its sort is "T".
    for sort, own, expected in [("T", "x at T", "checked"), ("S", "x at S", "invalid"), ("T", None, "invalid"), ("S", None, "invalid")]:
        d = Derivation()
        context = d.context(EMPTY, assumption(d, own)) if own else EMPTY
        step = d.infer(context, "one", d.name(0), first=1)
        d.infer(EMPTY, "every", d.app("every", d.app(sort), d.term(f"(lam {d.app('zero')})")), step, opens=1)
        verdict = read(binary, d, inferences=(TERM, SORTED))[0]
        assert verdict == expected, (sort, own, verdict)


def check_members(binary):
    """The premise for the members of a collection is cited once for each of them, under its own assumptions."""
    page = """(signature (carrier args Many))
(telescope zero (result T))
(telescope one (result T))
(telescope two (result T))
(telescope Many (Pi T (x. (Pi T (y. (result T))))))
(mode good (in 0) (telescope (Pi T (x. (result Claim)))))
(mode whole (in 0) (telescope (Pi T (x. (result Claim)))))
(family good good)
(infer Zero --- (good zero))
(infer Whole (each $m $items (with (good one) (good $m))) --- (whole $items))
"""
    for assumed, expected in [("one", "checked"), ("two", "invalid")]:
        for parents in ("1 1", "1 2", "2 1"):
            question = f"""(read-judgment (derivation (terms (app "zero") (app "{assumed}") (app "Many" 1 1))
  (contexts (context 0 (hypothesis 0 0 (arguments 2))))
  (inference (sequent 0 (arguments 1) 1) 0 (fresh 0 0) (parents) (reads) (members))
  (inference (sequent 0 (arguments 1) 0) 0 (fresh 0 0) (parents) (reads) (members))
  (inference (sequent 1 (arguments 3) 0) 1 (fresh 0 0) (parents {parents}) (reads) (members))))"""
            said = run(binary, page + question)
            assert said.startswith(f"(judgment-proof {expected}"), (assumed, parents, said)


def check_questions(binary):
    """The last step has the context of the question, no more and no less."""
    proof = derive([(EMPTY, "x", "good x")], "x@2", [1]).text()
    for given, expected in [(["(good @0)"], "checked"), ([], "invalid"), (["(good (\"zero\"))"], "invalid"),
                            (["(good @0)", "(good (\"zero\"))"], "invalid")]:
        facts = "".join(f" (given {fact})" for fact in given)
        said = answer(binary, f'(read-sequent (context (binding @0 "T"){facts}) {proof})')
        assert said.startswith(f"(sequent-proof {expected}"), (given, said)


def check_lemmas(binary):
    """Each derivation has its own names, so the same number can have another sort in the next one."""
    at_t = derive([X], "(all x zero)", [EMPTY, 1])
    at_s = derive([(EMPTY, "S x", "x at S")], "(every S x zero)", [EMPTY, 1])
    less = derive([], "(every S x zero)", [EMPTY, EMPTY])
    for first, second in [(at_t, at_s), (at_s, at_t), (at_t, at_t), (at_t, less), (less, at_t)]:
        question = f"(read-judgment (with-lemmas (lemma First (context) {first.text()}) {second.text()}))"
        said = answer(binary, question)
        assert "(judgment-proof checked" in said and "(lemma First checked)" in said, said


def side_by_side(count):
    """("pair" P ("pair" P ...)) with ("all" (x. ("all" (y. ("zero"))))) for P. Each part opens another x and
    the same y, so many contexts end with the same assumptions."""
    d = Derivation()
    zero = d.app("zero")
    inner = d.app("all", d.term(f"(lam {zero})"))
    part = d.app("all", d.term(f"(lam {inner})"))
    whole, step = zero, d.infer(EMPTY, "zero", zero)
    for i in range(count):
        outer, below = d.name(i), d.name(count)
        context = d.context(EMPTY, d.assumes(GOOD, outer), d.binds(outer))
        inside = d.context(context, d.assumes(GOOD, below), d.binds(below))
        proof = d.infer(inside, "zero", zero, first=count + 1)
        proof = d.infer(context, "all", inner, proof, first=count, opens=1)
        proof = d.infer(EMPTY, "all", part, proof, first=i, opens=1)
        whole = d.app("pair", part, whole)
        step = d.infer(EMPTY, "pair", whole, proof, step)
    return d


def nested(depth, used=False):
    """("all" (x. ("all" (y. ... z)))) from the inside, a step for each name, and the last assumption. With
    `used` the steps have only the assumption that they use, so each can open the first name again."""
    d = Derivation()
    contexts = [EMPTY]
    for i in range(0 if used else depth - 1):
        contexts.append(d.context(contexts[-1], d.assumes(GOOD, d.name(i)), d.binds(d.name(i))))
    last = d.name(len(contexts) - 1)
    inner = d.context(contexts[-1], d.assumes(GOOD, last), d.binds(last))
    step, body = d.assume(inner, 2 * len(contexts) - 1, last), d.term("(bound 0)")
    for level in reversed(range(depth)):
        body = d.app("all", d.term(f"(lam {body})"))
        step = d.infer(EMPTY if used else contexts[level], "all", body, step, first=0 if used else level, opens=1)
    return d


def check_growth(binary, depth=250, times=8):
    """What is enough for a depth is enough for eight times the depth eight times over."""
    for used in (False, True):
        def enough(depth, budget):
            verdict = read(binary, nested(depth, used), budget=budget)[0]
            assert verdict in ("checked", "incomplete"), verdict
            return verdict == "checked"

        budget = depth
        while not enough(depth, budget):
            budget *= 2
        assert enough(times * depth, times * budget), (used, budget)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta")
    binary = parser.parse_args().cetta
    check_meanings(binary)
    check_open_signature(binary)
    check_visible_names(binary)
    check_left_out_terms(binary)
    check_members(binary)
    check_questions(binary)
    check_lemmas(binary)
    assert read(binary, side_by_side(100))[0] == "checked"
    check_growth(binary)
    print(f"PASS: {len(CASES) + len(OTHERS)} derivations mean the same with listed and with written contexts, "
          f"{len(MALFORMED)} lists are refused, and the work follows the depth")


if __name__ == "__main__":
    main()
