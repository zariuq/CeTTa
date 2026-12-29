#!/usr/bin/env python3
"""Compare returned values and functions from native witness requests."""
import argparse
from itertools import product
from pathlib import Path

from check_scoped_hypotheses import ask, claims
from transform_program import compile_module, trees

PAGE = Path(__file__).with_name("inhabitants.module").resolve()
OFF, ON = '("Off")', '("On")'
BITS = OFF, ON


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("cetta", "runner", "work"):
        parser.add_argument(arg, type=Path)
    parser.add_argument("--examples", type=Path, help="directory with the authored DependentCollections module")
    options = parser.parse_args()
    binary, runner, work = options.cetta.resolve(), options.runner.resolve(), options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)

    def build(theory):
        return compile_module(binary, work, PAGE, theory)

    def compare(prog, request, want):
        got = ask(runner, prog, request)
        assert sorted(got) == sorted(trees(" ".join(want))), (request, got, want)

    generated = build("Choices")
    assert generated.count('inhabitant.start"') == 1
    compare(generated, '(goal (pick $x) (@ (answer $x)))', BITS)
    pairs = [f'("Pack" {a} {b})' for a, b in product(BITS, repeat=2)]
    compare(generated, '(goal (pair $x) (@ (answer $x)))', pairs)
    compare(generated, '(goal (duplicate $x $y) (@ (answer ("Pack" $x $y))))', [pairs[0], pairs[3]])
    compare(generated, f'(goal (fixed {ON} $x) (@ (answer $x)))', [ON])
    compare(generated, '(focus "Box" (e. ("Closed")) (r. (@ (answer (@apply r unit)))))',
            [f'("BitBox" {x})' for x in BITS])
    # Distinguish the two constants, the identity, and both nested projections by application.
    compare(generated, f'(goal (function $f) (@ (answer ("Pack" (@apply $f {OFF}) (@apply $f {ON})))))',
            [pairs[0], pairs[1], pairs[3]])
    compare(generated, f'(goal (projections $f) (@ (answer ("Pack" (@apply $f {OFF} {ON}) '
            f'(@apply $f {ON} {OFF})))))', pairs)
    claims(runner, generated, [
        (f'applied ("Lambda" (v. v)) {ON} {ON}', True),
        (f'applied ("Lambda" (v. v)) {ON} {OFF}', False),
        (f'applied ("Lambda" (v. {OFF})) {ON} {OFF}', True),
        ('term ("Lambda" (u. u))', True),
    ])
    claims(runner, build("Literal"), [("valid", True)])
    indexed = build("Indexed")
    for index, values in [("Nat", ['("Zero")', '("One")']), ("Bool", ['("Tt")']), ("Empty", [])]:
        compare(indexed, f'(goal (choose ("{index}") $x) (@ (answer $x)))', values)
        compare(indexed, f'(goal (tag ("{index}") $x) (@ (answer $x)))', [f'("Tagged" ("{index}"))'])
    claims(runner, indexed, [
        ('bag ("Nat") ((HashBag ("El" ("Nat"))) ("Zero"))', True),
        ('bag ("Nat") ((HashBag ("El" ("Nat"))))', False),
        ('distinct ("Nat") ((HashSet ("El" ("Nat"))) ("Zero"))', True),
        ('distinct ("Nat") ((HashSet ("El" ("Bool"))) ("Tt"))', False),
    ])
    claims(runner, build("NoInstance"), [('unsupported ("Nat")', True), ('unsupported ("Empty")', False)])
    claims(runner, build("NoArgument"), [('test ("One")', False)])
    if options.examples:
        page = options.examples.resolve() / "DependentCollections.module"
        program = compile_module(binary, work, page, "WithAssumedEach")
        claims(runner, program, [
            ('closed ("Bool") ("Tt")', False),
            ('assumedAll ("Bool") ("Tt")', True),
            ('assumedEach ("Bool") ("Tt")', True),
        ])
        request = '(focus "Answer" (e. ("Check" ("Bool") ((HashBag ("El" ("Bool"))) ("Tt")))) (r. (@ (answer (@apply r unit)))))'
        compare(program, request, [])
    print("Shared witness generation, higher-order fields, literal carriers and exact indexed domains agreed")


if __name__ == "__main__":
    main()
