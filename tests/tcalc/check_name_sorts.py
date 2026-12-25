#!/usr/bin/env python3
"""A name has one sort in a derivation.

A step can open a name, or speak of one, without saying of which sort it is.
All steps that share the name then have to agree. If two of them need it at
two sorts, the search finds no answer and the reader accepts no derivation.
A statement that cannot be judged before the sort is known is judged when it
is. What an inference assumes for a premise counts as well, also when it takes
it back for the same premise, and so does what it asks to be absent. Names that
two branches open apart are two names, even if they have the same number. A
name comes from outside of each binder that it stands below, so the sort of its
place does not mention what is bound there.
"""

import argparse
import re

from check_derivation_contexts import run


# First, Second, Through, Above, Later and Under do not say of which sort their subject is.
SIGNATURE = """(native-binder lam)
(result-sort "S" "Sort")
(result-sort "T" "Sort")
(telescope "a" (result "S"))
(telescope "Vector" (Pi "S" (n. (result "Sort"))))
(telescope "at" (Pi "S" (n. (Pi {place} (v. (result "S"))))))
(telescope "all" (Pi (Arrow "S" "S") (f. (result "S"))))
(telescope "function" (Pi (Pi "S" (n. {place})) (f. (result "S"))))
(telescope "computed" (Pi (Arrow "S" "Sort") (P. (Pi (Pi "S" (n. (@apply P n))) (f. (result "S"))))))
(mode First (in 0))
(mode Second (in 0))
(mode Through (in 0))
(mode Above (in 0))
(mode Later (in 0))
(mode Holds (in 0) (telescope (Pi "S" (x. (result Claim)))))
(mode Noted (in 0) (telescope (Pi {noted} (x. (result Claim)))))
(mode Left (in))
(mode Right (in))
(mode Done (in))
(mode Under (in 0))
(family noted Noted)
(infer First (($x "S")) --- (First $x))
(infer Second (($x {second})) --- (Second $x))
(infer Through (Second $x) --- (Through $x))
(infer Above (Through $x) --- (Above $x))
(infer Holds (($x "S")) --- (Holds $x))
(infer Later (Holds (@apply $f ("a"))) --- (Later $f))
(infer Under (fresh $x (Holds (@apply $f $x)) (First $x)) --- (Under $f))
"""
S, T, S_TO_S, T_TO_S = '"S"', '"T"', '(Arrow "S" "S")', '(Arrow "T" "S")'
# The sort of a place below the binder of n. The second one mentions n.
OUTSIDE, INSIDE = '("Vector" ("a"))', '("Vector" n)'
BELOW = '("all" (n. ("at" n $x)))'
# The premises of (Done). One sort on the page is left open: the other steps agree with the first one here and not
# with the second one.
CASES = [
    ("two premises", "(fresh $x (First $x) (Second $x))", "second", S, T),
    ("in the other order", "(fresh $x (Second $x) (First $x))", "second", S, T),
    ("a premise with premises", "(fresh $x (First $x) (Above $x))", "second", S, T),
    ("a statement before the sort", '(fresh $f (Holds (@apply $f ("a"))) (Second $f))', "second", S_TO_S, T_TO_S),
    ("a statement behind the sort", '(fresh $f (Second $f) (Holds (@apply $f ("a"))))', "second", S_TO_S, T_TO_S),
    ("both from further up", "(fresh $f (Later $f) (Above $f))", "second", S_TO_S, T_TO_S),
    ("both, in the other order", "(fresh $f (Above $f) (Later $f))", "second", S_TO_S, T_TO_S),
    ("a statement that gives a sort",
     "(fresh $f (fresh $x (Holds (@apply $f $x)) (First $x) (Second $f)))", "second", S_TO_S, T_TO_S),
    ("to a name of a premise before",
     "(fresh $x (First $x) (fresh $f (Holds (@apply $f $x)) (Second $f)))", "second", S_TO_S, T_TO_S),
    ("to a name that ends before", "(fresh $f (Under $f) (Second $f))", "second", S_TO_S, T_TO_S),
    ("to a function for the next one",
     '(fresh $g (fresh $f (Holds (@apply $f ("a"))) (Holds (@apply $g $f)) (Second $g)))',
     "second", f"(Arrow {S_TO_S} {S})", f"(Arrow {T_TO_S} {S})"),
    ("an assumption", "(fresh $x (with (noted $x) (First $x)))", "noted", S, T),
    ("an assumption that is taken back", "(fresh $x (with (noted $x) (reset (noted) (First $x))))", "noted", S, T),
    ("an assumption about a term", '(with (noted ("a")) (First ("a")))', "noted", S, T),
    ("a term, taken back", '(with (noted ("a")) (reset (noted) (First ("a"))))', "noted", S, T),
    ("an assumption before the sort", '(fresh $f (with (noted (@apply $f ("a"))) (Second $f)))',
     "second", S_TO_S, T_TO_S),
    ("before the sort, taken back", '(fresh $f (with (noted (@apply $f ("a"))) (reset (noted) (Second $f))))',
     "second", S_TO_S, T_TO_S),
    ("with the sort from another premise", '(fresh $f (with (noted (@apply $f ("a"))) (First ("a"))) (Second $f))',
     "second", S_TO_S, T_TO_S),
    ("about a function of this very inference",
     '(fresh ($f (Arrow "S" "S")) (with (noted (@apply $f ("a"))) (First (@apply $f ("a")))))', "noted", S, T),
    ("what is absent", "(fresh $x (First $x) (absent (Noted $x)))", "noted", S, T),
    ("what is absent, before the sort", '(fresh $f (absent (Noted (@apply $f ("a")))) (Second $f))',
     "second", S_TO_S, T_TO_S),
    ("a proof that is absent", '(fresh $x (Second $x) (absent (prove "S" $x = ("a"))))', "second", S, T),
    ("absent under an assumption", "(fresh $x (First $x) (with (noted $x) (absent (Right))))", "noted", S, T),
    ("below a binder", f"(fresh $x (First {BELOW}))", "place", OUTSIDE, INSIDE),
    ("below two", '(fresh $x (First ("all" (n. ("all" (m. ("at" n $x)))))))', "place", OUTSIDE, INSIDE),
    ("as the value of a function", '(fresh $x (First ("function" (n. $x))))', "place", OUTSIDE, INSIDE),
    ("at a computed sort", '(fresh $x (First ("computed" (n. {place}) (n. $x))))', "place", OUTSIDE, INSIDE),
    ("below a binder, assumed", f'(fresh $x (with (noted {BELOW}) (First ("a"))))', "place", OUTSIDE, INSIDE),
    ("below a binder, assumed and taken back", f'(fresh $x (with (noted {BELOW}) (reset (noted) (First ("a")))))',
     "place", OUTSIDE, INSIDE),
    ("below a binder, absent", f"(fresh $x (absent (Noted {BELOW})))", "place", OUTSIDE, INSIDE),
    ("below a binder, in a proof", f'(fresh $x (prove "S" {BELOW} = {BELOW}))', "place", OUTSIDE, INSIDE),
]
# Questions about a name with a sort, the sort for which they hold, and one for which they do not.
QUESTIONS = [("(First @0)", S, T), ("(Above @0)", S, T), ("(Later @0)", S_TO_S, T_TO_S), ("(Under @0)", S_TO_S, T_TO_S)]
# Several opened names, each with an assumption, and a statement about all of them at every step.
NESTED = """(native-binder lam)
(object-signature)
(telescope "zero" (result "S"))
(telescope "pair" (Pi "S" (x. (Pi "S" (y. (result "S"))))))
(telescope "all" (Pi (Arrow "S" "S") (b. (result "S"))))
(mode Good (in 0) (telescope (Pi "S" (x. (result Claim)))))
(family good Good)
(infer Zero --- (Good ("zero")))
(infer Pair (($x "S") ($y "S")) (Good $x) (Good $y) --- (Good ("pair" $x $y)))
(infer All (($b (Arrow "S" "S"))) (fresh ($x "S") (with (good $x) (Good (@apply $b $x)))) --- (Good ("all" $b)))
"""


def page(rules, *, second=S, noted=S, place=OUTSIDE):
    return f"(budget 1000000)\n{SIGNATURE}{rules}\n".format(second=second, noted=noted, place=place)


def done(premises):
    return f"(infer Done {premises} --- (Done))"


def search(binary, program, question="(derive (Done) (shared))"):
    """The verdict on a question, and the derivation of its answer."""
    said = run(binary, program + question + "\n").splitlines()
    verdict = re.fullmatch(r"\(queried \w+ (\w+)\)", said[-1])
    assert verdict, said
    return verdict.group(1), next((line for line in said if line.startswith("(derivation ")), None)


def read(binary, program, derivation):
    said = run(binary, f"{program}(read-judgment {derivation})\n")
    verdict = re.match(r"\(judgment-proof (\w+)", said)
    assert verdict, said
    return verdict.group(1)


def check_pairs(binary):
    """A derivation stands as long as all steps agree. It falls when one of them takes the name at another sort."""
    for title, premises, hole, right, wrong in CASES:
        agreed, apart = (page(done(premises), **{hole: sort}) for sort in (right, wrong))
        verdict, derivation = search(binary, agreed)
        assert verdict == "answered" and read(binary, agreed, derivation) == "checked", (title, verdict)
        assert search(binary, apart) == ("refused", None), title
        assert read(binary, apart, derivation) == "invalid", title
        # what falls is not in the way of a longer derivation of the same premise
        longer = " ".join(20 * ['(First ("a"))'])
        beside = f"(infer Left {premises} --- (Left))\n(infer Longer {longer} --- (Left))\n{done('(Left)')}"
        assert search(binary, page(beside, **{hole: wrong}))[0] == "answered", title


def check_questions(binary):
    """The sort of a name can come from the question."""
    for question, right, wrong in QUESTIONS:
        for sort, expected in ((right, "answered"), (wrong, "refused")):
            said = search(binary, page(""), f"(derive-sequent (context (binding @0 {sort})) {question})")
            assert said[0] == expected, (question, sort, said)


# Terms of a derivation by number: (name 0), "a", ("a"), @0 applied to ("a"), the input @0, and no input or output.
TERMS = '(name 0) "a" (app "@tuple" 2) (app "@apply" 1 3) (app "arguments" 1) (app "arguments")'
NAME, APPLIED, NOTHING = "5 6", "(arguments 4)", "6 6"
FIRST, SECOND, LATER, HOLDS, LEFT, RIGHT, DONE = 0, 1, 4, 5, 7, 8, 9


def derivation(*steps, terms=TERMS):
    """Each step is (MODE, SUBJECT, INFERENCE, PARENTS, how many names it opens)."""
    written = []
    for mode, subject, inference, parents, opens in steps:
        cited = " ".join(("parents", *map(str, parents)))
        written.append(f"(inference (sequent {mode} {subject} (context)) {inference} (fresh {1 - opens} {opens}) "
                       f"({cited}) (reads) (members))")
    return f"(derivation (terms {terms}) {' '.join(written)})"


def check_unknown_sorts(binary):
    """A statement about a name is neither right nor wrong while no step says of which sort the name is."""
    waits = page(done('(fresh $f (Holds (@apply $f ("a"))) (Later $f))'))
    steps = [(HOLDS, APPLIED, 4, [], 0), (LATER, NAME, 5, [1], 0), (DONE, NOTHING, 7, [1, 2], 1)]
    assert search(binary, waits)[0] == "undecided"
    assert read(binary, waits, derivation(*steps)) == "undecided"
    # another name with the same number does not say it
    apart = page(f"""(infer Right (fresh $f (Holds (@apply $f ("a")))) --- (Right))
{done("(fresh $g (Right) (Second $g))")}""", second=S_TO_S)
    steps = [(HOLDS, APPLIED, 4, [], 0), (RIGHT, NOTHING, 7, [1], 1), (SECOND, NAME, 1, [], 0),
             (DONE, NOTHING, 8, [2, 3], 1)]
    assert search(binary, apart)[0] == "undecided"
    assert read(binary, apart, derivation(*steps)) == "undecided"


def check_left_out(binary):
    """A step can do without an assumption of its premise. The assumption is judged all the same, and the sort of a name
    in it stands in the binding, which the step can have."""
    premises = '(fresh ($f (Arrow "S" "S")) (with (noted (@apply $f ("a"))) (First (@apply $f ("a")))))'
    binding = '(binding @0 (Arrow "S" "S"))'
    text = f"""(derivation (inference (sequent {FIRST} (arguments (@apply @0 ("a"))) arguments (context {binding}))
 0 (fresh 1 0) (parents) (reads) (members))
 (inference (sequent {DONE} arguments arguments (context)) 7 (fresh 0 1) (parents 1) (reads) (members)))"""
    for sort, expected in ((S, "checked"), (T, "invalid")):
        assert read(binary, page(done(premises), noted=sort), text) == expected, sort


def check_values(binary):
    """A value that a derivation gives for a variable of an inference is judged as the statements are."""
    rules = f'(infer Spare (($w "S")) --- (Later $f))\n{done("(fresh $f (Later $f) (Second $f))")}'
    steps = [(LATER, NAME, '(instance 7 ("w" 4))', [], 0), (SECOND, NAME, 1, [], 0), (DONE, NOTHING, 8, [1, 2], 1)]
    for sort, expected in ((S_TO_S, "checked"), (T_TO_S, "invalid")):
        assert read(binary, page(rules, second=sort), derivation(*steps)) == expected, sort
    # also what it says of the sort of a name: the value is ("all" (n. ("at" n @0)))
    rules = f'(infer Spare (($w "S")) --- (Later $f))\n{done("(fresh $f (Later $f))")}'
    text = derivation((LATER, "2 3", '(instance 7 ("w" 9))', [], 0), (DONE, "3 3", 8, [1], 1),
                      terms='(name 0) (app "arguments" 1) (app "arguments") "at" "all" (bound 0) (app "@tuple" 4 6 1) (lam 7) '
                            '(app "@tuple" 5 8)')
    for sort, expected in ((OUTSIDE, "checked"), (INSIDE, "invalid")):
        assert read(binary, page(rules, place=sort), text) == expected, sort


def check_branches(binary):
    """The same number can be a name of another sort in the next branch."""
    rules = f"""(infer Left (fresh $x (First $x)) --- (Left))
(infer Right (fresh $x (Second $x)) --- (Right))
{done("(Left) (Right)")}"""
    steps = [(FIRST, "2 3", 0, [], 0), (LEFT, "3 3", 7, [1], 1), (SECOND, "2 3", 1, [], 0), (RIGHT, "3 3", 8, [3], 1),
             (DONE, "3 3", 9, [2, 4], 0)]
    text = derivation(*steps, terms='(name 0) (app "arguments" 1) (app "arguments")')
    for sort in (S, T):
        assert read(binary, page(rules, second=sort), text) == "checked", sort
        assert search(binary, page(rules, second=sort))[0] == "answered", sort


def check_growth(binary, depth=20, times=4):
    """What a step asks of its names is compared once, not again at every later step."""
    def enough(depth, budget):
        term = '("zero")'
        for i in range(depth):
            term = f'("pair" x{i} {term})'
        for i in reversed(range(depth)):
            term = f'("all" (x{i}. {term}))'
        said = run(binary, f"(budget {budget})\n{NESTED}(derive (Good {term}))\n").splitlines()[-1]
        assert said in ("(queried Good answered)", "(queried Good incomplete)"), said
        return said == "(queried Good answered)"

    budget = depth
    while not enough(depth, budget):
        budget *= 2
    assert enough(times * depth, times * times * budget), budget


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta")
    binary = parser.parse_args().cetta
    check_pairs(binary)
    check_questions(binary)
    check_unknown_sorts(binary)
    check_left_out(binary)
    check_values(binary)
    check_branches(binary)
    check_growth(binary)
    print(f"PASS: {len(CASES)} derivations stand as long as each name has one sort, and no longer")


if __name__ == "__main__":
    main()
