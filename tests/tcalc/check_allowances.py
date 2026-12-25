#!/usr/bin/env python3
"""An inference can have an allowance, `(first (NAME UNITS) ...)` at the end of a mode.

When so many units have been used since it began, it is laid aside and the
next inference is taken. This decides which work comes first. So the verdicts
are those of the page without allowances, where that has any, an inference
that does not end hides no answer, and no work is done twice.
"""

import argparse
import random

from check_first_answers import ask, one, page_text, random_page, table

ALLOWANCES = (1, 50, 2000)


def number(size):
    return size * '("s" ' + '("z")' + size * ")"


# Up has no end. Down has one after as many steps as the number is large.
STEPS = """(mode Up (in $i) (first))
(infer Up (Up ("s" $x)) --- (Up $x))
(mode Down (in $i) (first))
(infer Down (Down $x) --- (Down ("s" $x)))
(infer DownZ --- (Down ("z")))
"""


def page(units, inferences, mode="(mode Goal (in $i){})"):
    first = " (first)" if units is None else f" (first (A {units}))"
    return STEPS + mode.format(first) + "\n" + "\n".join(inferences)


def check_order(binary):
    """What does not end hides nothing behind it. What needs more than its allowance has its answer all the same."""
    endless, good, bad = "(infer {} (Up $x) --- (Goal $x))", "(infer {} (Down $x) --- (Goal $x))", \
        '(infer {} (Down ("t" $x)) --- (Goal $x))'
    for units in (*ALLOWANCES, None):
        for first, second, expected in [
                (endless, good, "answered" if units else "incomplete"), (good, endless, "answered"),
                (good, bad, "answered"), (bad, good, "answered"), (bad, bad, "refused"),
                (endless, bad, "incomplete"), (bad, endless, "incomplete")]:
            program = page(units, (first.format("A"), second.format("B")))
            said = one(binary, program, f"(query Goal {number(100)})")
            assert said[0] == expected, (units, first, second, said)
        # three inferences, and a question that is asked by another one
        program = page(units, (endless.format("A"), bad.format("B"), good.format("C"),
                               "(mode Uses (in $i))\n(infer Uses (Goal $x) --- (Uses $x))"))
        assert one(binary, program, f"(query Uses {number(9)})")[0] == ("answered" if units else "incomplete"), units


def least_budget(binary, program, question, most=1 << 22):
    """A budget with which there is a verdict, at most twice the least one."""
    budget = 32
    while ask(binary, f"(budget {budget})\n{program}\n{question}\n")[0][0] == "incomplete":
        budget *= 2
        assert budget <= most, (program, question)
    return budget


def check_nesting(binary):
    """Every question has an endless inference, so what is laid aside is laid aside again, at each level."""
    up, down = "(Up $x)", "(Goal $x)"
    zero = '(infer Z --- (Goal ("z")))'
    for units in ALLOWANCES:
        for first, second in ((up, down), (down, up)):
            inferences = [f'(infer {name} {asked} --- (Goal ("s" $x)))' for name, asked in (("A", first), ("B", second))]
            program = page(units, (zero, *inferences))
            small, large = (least_budget(binary, program, f"(query Goal {number(size)})") for size in (8, 32))
            # each of the levels can have something under way, so the turns of one step grow with their number
            assert large <= 4 * 4 * 2 * small + 2 * 32 * units, (units, first, small, large)


def check_counted_once(binary):
    """The units of an inference are all that are used while it waits, those of the inferences below it too. So where
    each level waits for the next one all allowances run out together, and the levels do not add theirs up."""
    program = page(2000, ('(infer A (Goal $x) (Up $x) --- (Goal ("s" $x)))', '(infer B (Goal $x) --- (Goal ("s" $x)))',
                          '(infer Z --- (Goal ("z")))'))
    for size in (10, 20, 40):
        budget = least_budget(binary, program, f"(query Goal {number(size)})")
        assert budget <= 2 * (2 * 2000 + 40 * size), (size, budget)


def check_work(binary):
    """What is laid aside goes on where it stood: together the two parts take no more than each of them alone."""
    long, bad = "(infer {} (Down $x) --- (Goal $x))", '(infer {} (Down ("t" $x)) --- (Goal $x))'
    for units in ALLOWANCES:
        for inferences in ((long.format("A"), bad.format("B")), (bad.format("A"), long.format("B"))):
            small, large = (least_budget(binary, page(units, inferences), f"(query Goal {number(size)})")
                            for size in (200, 1600))
            assert large <= 2 * 8 * small, (units, inferences, small, large)


def check_shared(binary):
    """A question that is asked for what is laid aside and for what goes on has its turns with the latter."""
    ways = 60
    many = "\n".join(f'(infer W{i} (Up ("w{i}" $x)) --- (Many $x))' for i in range(ways))
    program = page(20, ("(infer A (Many $x) --- (Goal $x))", "(infer B (Down $x) --- (Goal $x))",
                        f"(mode Many (in $i))\n{many}\n(infer Asks (Down $x) (Up $x) --- (Many $x))"))
    # with turns behind the others, each step of Down would wait for a step of every way
    size = 400
    budget = least_budget(binary, program, f"(query Goal {number(size)})")
    assert budget <= 16 * size, budget


def check_knots(binary):
    """Questions that ask each other, in either part or across both."""
    around = """(mode P (in $i) (first (A {units}) (B {units})))
(mode Q (in $i) (first (A {units})))
(infer A {first} --- (P $x))
(infer B (Q $x) --- (P $x))
(infer C --- (P ("good")))
(infer A (P $x) --- (Q $x))
(infer B {second} --- (Q $x))"""
    for units in ALLOWANCES:
        for first in ("(Up $x)", "(Q $x)", "(Up $x) (P $x)"):
            for second in ("(Up $x)", "(P $x)"):
                program = STEPS + around.format(units=units, first=first, second=second)
                for judgment in "PQ":
                    assert one(binary, program, f'(query {judgment} ("good"))')[0] == "answered", (units, first, second)
                said = one(binary, program, '(query P ("bad"))')[0]
                assert said == ("incomplete" if "Up" in first + second else "refused"), (units, first, second, said)


def check_absence(binary):
    """What is absent is looked for with the same allowances."""
    lacks = "(mode Lacks (in $i))\n(infer Lacks (absent (Goal $x)) --- (Lacks $x))"
    for units in ALLOWANCES:
        for first, second, expected in (("(Up $x)", "(Down $x)", "refused"), ('(Down ("t" $x))', '(Up $x)', "incomplete"),
                                        ('(Down ("t" $x))', '(Down ("t" $x))', "answered")):
            program = page(units, (f"(infer A {first} --- (Goal $x))", f"(infer B {second} --- (Goal $x))", lacks))
            assert one(binary, program, f"(query Lacks {number(5)})")[0] == expected, (units, first, second)


def check_random(binary, pages=60):
    """Pages with an end have the same verdicts with all allowances, and each answer is right."""
    rng = random.Random(2)
    for _ in range(pages):
        returns, rules = random_page(rng)
        facts = table(returns, rules)
        for units in (1, 2, 5, 12, 40):
            first = {judgment: " (first" + "".join(f" (R{i} {units})" for i, rule in enumerate(rules)
                                                    if rule[0] == judgment and rng.random() < .8) + ")"
                     for judgment in range(len(returns)) if rng.random() < .8}
            questions, program = page_text(returns, rules, first)
            said = ask(binary, program)
            assert len(said) == len(questions), program
            silent = not any(returns[judgment] for judgment in first)
            for (judgment, subject), (verdict, answers) in zip(questions, said):
                true = {f'("{result}")' if result else "arguments" for at, result in facts[judgment] if at == subject}
                where = f"M{judgment} {subject}: {verdict} {answers}, true {true}\n{program}"
                assert set(answers) <= true and (answers or verdict != "answered"), where
                assert verdict in ("answered", "undecided") if true else verdict in ("refused", "undecided"), where
                assert not silent or verdict != "undecided", where


def check_syntax(binary):
    """An allowance names an inference of its judgment and has a positive number of units."""
    for allowances, right in [("(A 1)", True), ("(A 1) (B 2)", True), ("(B 1000000000000)", True), ("(C 1)", False),
                              ("(Other 1)", False), ("(A 0)", False), ("(A -1)", False), ("(A)", False), ("A", False),
                              ("(A 1 2)", False), ("(A many)", False), ("1", False)]:
        program = f"""(mode J (in $i) (first {allowances}))
(mode K (in $i))
(infer A --- (J ("a")))
(infer B --- (J ("b")))
(infer Other --- (K ("a")))
(query J ("b"))
"""
        try:
            said = ask(binary, program)
        except AssertionError as error:
            assert str(error).startswith("error") and not right, (allowances, error)
        else:
            assert right and said == [("answered", ["arguments"])], (allowances, said)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta")
    binary = parser.parse_args().cetta
    check_syntax(binary)
    check_order(binary)
    check_nesting(binary)
    check_counted_once(binary)
    check_work(binary)
    check_shared(binary)
    check_knots(binary)
    check_absence(binary)
    check_random(binary)
    print("PASS: an allowance changes which work comes first, and no verdict")


if __name__ == "__main__":
    main()
