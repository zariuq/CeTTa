#!/usr/bin/env python3
"""Compare conversion classes and finite path observations with their mathematical answers."""

import argparse
from itertools import permutations
from pathlib import Path

from check_transform_steps import alpha, execute
from transform_program import compile_module, trees


def brackets(first, second, third):
    return {f'("Join" ("Join" {first} {second}) {third})',
            f'("Join" {first} ("Join" {second} {third}))'}


def ac_class(*values):
    return set().union(*(brackets(*p) for p in permutations(values)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("host", "runner", "work"):
        parser.add_argument(name, type=Path)
    opt = parser.parse_args()
    work = opt.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    tested = 0

    def theory(key, module="conversion_routes"):
        return compile_module(opt.host.resolve(), work, f"tests/tcalc/{module}.module", key)

    def visit(op, term, expected, sort='T', facts=""):
        nonlocal tested
        domain = f'(e. "{sort}")' if op == 'exchange' else f'"{sort}"'
        question = f'{facts}\n({op} {domain} (e. {term}) (f. (@ (answer (@apply f unit)))))'
        result = execute([opt.runner.resolve()], work / "question.tcalc", program, question)
        assert result[-1][0] == "explored" and ["finished", "true"] in result[-1], (term, result[-1])
        values = {alpha(atom[1]) for row in result if row[0] == "outcome"
                  for atom in row[1:] if atom[0] == "answer"}
        wanted = {alpha(trees(x)[0]) for x in expected}
        assert values == wanted, (op, term, values, wanted)
        tested += 1

    a, b, c, ok = ('("' + x + '")' for x in ("A", "B", "C", "Ok"))
    for name, answers in (("Semigroup", brackets), ("AC", ac_class)):
        program = theory(name)
        for word in sorted(ac_class(a, b, c)):
            visit('focus', f'("Box" {word})', {ok} if word in answers(a, b, c) else set())
        visit('focus', f'("Box" ("Join" {a} ("Join" {b} {b})))', set())
        visit('focus', ok, answers(a, c, c))
        visit('convert', f'("Join" ("Join" {a} {b}) {c})', answers(a, b, c))
        visit('convert', f'("Bind" (x. ("Join" ("Join" x {b}) {c})))',
              {f'("Bind" (z. {expr}))' for expr in answers("z", b, c)})
    program = theory("Paths")
    for route in ("Direct", "Indirect"):
        for t in (a, b, c, ok):
            visit("focus", f'("{route}" {t})', {ok} if t != ok else set())

    program = theory("GuardedEquations", "guarded_equations")
    for left, right, value in (("Ready", "Selected", a), ("Want", "Got", f'("Cells" {a})'),
                               ("Left", "Right", '(x. ("Tagged" x))')):
        for source, target in ((left, right), (right, left)):
            visit('exchange', f'("{source}" {value})', {f'("{target}" {value})'}, "Term")
    for term in (f'("Ready" {b})', f'("Selected" {b})', f'("Want" ("Cells" {a} {b}))',
                 f'("Right" (x. {b}))', f'("Ask" {a})'):
        visit('exchange', term, set(), "Term")
    row = lambda x: f'(row "Permitted" (sorts "Term") (e. (tuple {x})))'
    visit('exchange', f'("Ask" {a})', {f'("Reply" {a})'}, "Term", row(a))
    visit('exchange', f'("Ask" {a})', set(), "Term", row(b))

    # The same guards must survive when the equation belongs to a
    # conversion judgment indexed by a formation predicate. A pending
    # continuation containing (answer ok) is never an answer.
    program = theory("Typed", "guarded_equations")
    assert "(take (exchange " not in program
    for left, right, value, works in (
            ("Ready", "Selected", a, True), ("Ready", "Selected", b, False),
            ("Left", "Right", '(x. ("Tagged" x))', True), ("Left", "Right", '(x. ("B"))', False),
            ("Want", "Got", f'("Cells" {a})', True), ("Want", "Got", '("Cells")', True),
            ("Want", "Got", f'("Cells" {a} {b})', False),
            ("Clean", "Plain", a, True), ("Clean", "Plain", '((Free "Term") "reserved")', False),
            ("Ask", "Reply", a, True), ("Ask", "Reply", b, False)):
        for index in ("Here", "There"):
            facts = row(a) if left == "Ask" else ""
            claim = f'(sameAt ("{left}" {value}) ("{right}" {value}) ("{index}"))'
            question = f"{facts}\n(goal {claim} (@ (answer ok)))"
            result = execute([opt.runner.resolve()], work / "formed.tcalc", program, question)
            assert result[-1][0] == "explored" and ["finished", "true"] in result[-1], (claim, result[-1])
            actual = [v for tag, *items in result if tag == "outcome" for v in items if v[0] == "answer"]
            assert actual == ([["answer", "ok"]] if works and index == "Here" else []), (claim, actual)
            tested += 1

    program = theory("QuantifiedPremises", "quantified_premises")
    for ctor, carrier in (("Check", "Bag"), ("Nested", "Bag"), ("Distinct", "Members"),
                          ("Ordered", "Tape"), ("Under", "Bag")):
        for members, succeeds in (("", True), (f'("Pass" {a}) ("Pass" {b})', True),
                                  (f'("Pass" {a}) {b}', False)):
            subject = f'("{carrier}" {members})'
            if ctor == "Under":
                subject = f'(x. {subject})'
            visit("focus", f'("{ctor}" {subject})', {ok} if succeeds else set(), "Term")
    visit("focus", '("Under" (x. ("Bag" ("Pass" x))))', {ok}, "Term")
    def same(x, y, want, *, finite=True):
        nonlocal tested
        profile = "outcomes=answer" if finite else "shortest=answer,budget=700000"
        verdict = execute([opt.runner.resolve(), profile], work / "compare.tcalc", program,
                          f"(goal (same {x} {y}) (@ (answer ok)))")
        assert verdict[-1][0] == "explored", verdict[-1:]
        if finite or not want:
            assert ["finished", "true"] in verdict[-1], verdict[-1]
        hits = [atom for row in verdict if row[0] == ("outcome" if finite else "selected")
                for atom in row[1:] if atom[0] == "answer"]
        assert hits == ([["answer", "ok"]] if want else []), (x, y, hits, verdict[-1])
        tested += 1

    program = theory("Orthogonal", "equation_comparisons")
    assert "(take (join-at " in program
    same(f'("F" {a})', f'("G" {a})', True)
    same(f'("F" {a})', f'("G" {b})', False)
    same(f'("App" ("Lam" (x. ("F" x))) {b})', f'("G" {b})', True)
    same(f'("Lam" (x. ("App" ("Lam" (v. ("F" x))) {b})))', '("Lam" (v. v))', True)
    same(f'("Lam" (x. ("App" ("Lam" (v. ("F" v))) {b})))', '("Lam" (v. v))', False)
    # A and B have no common forward reduct in Overlap. In Below the
    # critical pair lies under G. Both require using equations backwards.
    for key in ("Overlap", "Below", "Self", "Aliased", "Conditional"):
        program = theory(key, "equation_comparisons")
        assert "(take (join-at " not in program, key
        if key == "Overlap":
            same(a, b, True, finite=False)
        elif key == "Below":
            same(a, f'("G" {b})', True, finite=False)
        elif key == "Self":
            same(f'("G" ("F" {b}))', f'("F" ("G" {b}))', True, finite=False)
        elif key == "Aliased":
            same(f'("Pair" {a} {b})', f'("F" {a})', False)
        else:
            same(f'("F" {a})', a, True, finite=False)

    print(f"{tested} exact conversion, path and quantified observations")


if __name__ == "__main__":
    main()
