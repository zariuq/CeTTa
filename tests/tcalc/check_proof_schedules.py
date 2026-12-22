#!/usr/bin/env python3
"""Replay every order of the steps in two copies of a policy.

The expected proofs are written here from the declared rules of
SplitRequests.module and the frames of SplitPanels.module. The compiler
is asked for the same proofs separately."""

import argparse
from dataclasses import replace
from itertools import permutations
from pathlib import Path
import re

from check_ordered_schedules import (
    APPROVED, B, MARKED, MODULES, SEALED, Request, Runner, ctor, display, forms, job, sites,
    split_plan,
)

STAGES = {"SplitRequests": ("Jobs",), "SplitInterface": ("Declared",), "SplitPanels": ("Editors",)}
BUDGET = "budget=150000"


def rewrite(rule, address, result, *premises):
    inner = f" (premises {' '.join(premises)})" if premises else ""
    return f'(witness (rewrite "{rule}" (at{address}) {result}{inner}))'


def scoped(before, after, rule, *premises):
    """A premise step under the editor and the local argument."""
    return (f'(scope (sorts "T" "T") (lam (lam (step "T" {before} {after} '
            f'{rewrite(rule, "", after, *premises)}))))')


def fact(label, value):
    return f'(fact "{label}" (sorts "T") (tuple {value}))'


def apart(value):
    return scoped(ctor("Check", "^1", value), ctor("Done"), "Apart", "(fresh-proof)")


def boxed(state, value):
    return f'("Box" (editor. ("Box" (lam ("{state}" ^1 ^0 {value})))))'


# Front and Back with their premises, by the state each one leaves.
PHASES = {
    "Start": ("Front", "Pending", (scoped('("Pair" ^0 ^0)', '("Mid" ^0)', "First"), apart(SEALED),
                                   fact("approved", SEALED))),
    "Pending": ("Back", "End", (scoped('("Mid" ^0)', '("Result" ^0)', "Last"),
                                fact("approved", SEALED))),
}
ORDERS = set(permutations((0, 0, 1, 1)))
CHOICES = {0: ((0, 1, 2), (0, 3)), 2: ((0, 1, 3), (0, 2))}


def job_step():
    """The one step of a sealed job, by Together."""
    before, after = (ctor("Seal", boxed(state, B)) for state in ("Run", "Out"))
    premises = (scoped('("Step" ^0)', '("Return" ^0)', "Leaf"), apart(B),
                fact("marked", B), fact("marked", B))
    return f'(prove "T" {before} ~> {after} {rewrite("Together", " 0 0 0 0 0", after, *premises)})'


def panel_path(order):
    """The four steps of a pair whose sides advance in the given order."""
    states, steps = ["Start", "Start"], []
    term = first = ctor("Pair", *(boxed(state, SEALED) for state in states))
    for side in order:
        rule, states[side], premises = PHASES[states[side]]
        result = ctor("Pair", *(boxed(state, SEALED) for state in states))
        proof = rewrite(rule, f" {side} 0 0 0 0", result, *premises)
        steps.append(f'(prove "T" {term} ~> {result} {proof})')
        term = result
    return f'(prove "T" {first} ~>* {term} (witness {" ".join(steps)}))'


def rule_sites():
    """Rules are numbered in the order of their declarations."""
    block = (MODULES / "SplitRequests.module").read_text().split("Rewrites {", 1)[1]
    return {name: i for i, name in enumerate(re.findall(r"^ +(\w+) [.:] ", block, re.M))}


def visits(order):
    """The rules applied at each step: the frame, the phase, then its premises."""
    site = rule_sites()
    phases = [[site[rule] for rule in rules]
              for rules in (("Body", "Front", "First", "Apart"), ("Body", "Back", "Last"))]
    return [phases[order[:i].count(side)] for i, side in enumerate(order)]


def check_allocation(run):
    # The native allocation checker works at the open policy. The panel
    # additionally tests its closed instances.
    source = run.derive("Jobs", MARKED, job("Run", B), job("Out", B))
    request = Request("Declared", "Declared", split_plan(), source)
    other = replace(request, schedule=split_plan((0, 1, 3), (0, 2)))
    records = {0: run.send("first", request), 2: run.send("second", other)}
    assert records[0][2] == records[2][2] and records[0][1] != records[2][1]
    run.accept("keep-first", request, records[0])
    run.accept("keep-second", other, records[2])
    run.refuse("crossed", request, "supplied origins", records[2])
    run.refuse("reused", replace(request, schedule=split_plan(late=(0, 2))), "no phase carries")
    run.refuse("wrong", replace(request, schedule=split_plan(wrong=True)), "selected rewrite")
    return records


def paths(run, program, path):
    query = display(("derivations", *path[1:5], ("proofs", "8")))
    *reached, status = run.native(program, APPROVED, query, BUDGET)
    assert status[:2] == ("derivations", "complete"), status
    result = set()
    for tag, proof in reached:
        assert tag == "reached"
        run.replay(program, APPROVED, display(proof), BUDGET)
        result.add(run.reading(program, APPROVED, display(proof), BUDGET))
    assert len(result) == len(reached)
    return result


def compare(run, allocations):
    assert set(allocations) == set(CHOICES)
    histories = {}
    for order in sorted(ORDERS):
        proof = panel_path(order)
        for key, slots in CHOICES.items():
            trace = allocations[key][1]
            assert [tuple(map(int, c[5][1:])) for c in trace[4][1:]] == list(slots)
            assert visits(order) == [sites(trace, order[:i].count(side))
                                     for i, side in enumerate(order)]
        run.replay("Editors", APPROVED, proof, BUDGET)
        histories[order] = run.reading("Editors", APPROVED, proof, BUDGET)
    assert len(set(histories.values())) == len(ORDERS) == 6
    [path] = forms(panel_path((0, 0, 1, 1)))
    assert paths(run, "Editors", path) == set(histories.values())
    return path


def mutate(run, first):
    proof = display(first)
    for old, new in (('(at 0 0 0 0 0)', '(at 1 0 0 0 0)'),
                     ('("Pair" ^0 ^0)', '("Pair" ^1 ^0)'),
                     ('"Pending" ^1 ^0', '"Pending" ^0 ^1'),
                     ('(fact "approved"', '(fact "marked"')):
        assert old in proof, old
        run.replay("Editors", APPROVED, proof.replace(old, new, 1), BUDGET, "invalid-witness")


def contexts(run, claim, first):
    [src] = forms(claim)
    run.replay("Editors", MARKED, claim, BUDGET)
    generated = run.derive("Editors", MARKED, display(src[2]), display(src[4]))
    assert run.reading("Editors", MARKED, claim) == run.reading("Editors", MARKED, generated)
    source = display(("prove", *src[1:5]))
    [refused] = run.native("Jobs", MARKED, source, BUDGET)
    assert refused[:2] == ("proof", "refused")
    assert not paths(run, "Jobs", first)
    for side in ("0", "1"):
        # Remove one permission only in the test program. The operator
        # and its type and equation congruences are still present.
        part = f'(context "Pair" {side})'
        commands = run.files["Editors"].read_text()
        assert commands.count(part) == 1
        run.files[side] = run.work / f"without-{side}.tcalc"
        run.files[side].write_text(commands.replace(part, "", 1))
        assert not paths(run, side, first)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    args.work.mkdir(exist_ok=True, parents=True)
    run = Runner(args.binary.resolve(), args.work.resolve(), STAGES)
    allocations = check_allocation(run)
    first = compare(run, allocations)
    mutate(run, first)
    contexts(run, job_step(), first)
    print("CeTTa replayed the source step and the 6 orders of 4 steps for both allocations. "
          "Its own enumeration found the same 6 proof readings.")
    print("Crossed, reused and wrong allocations and 4 altered paths were rejected. "
          "All 4 checks with missing permissions passed.")


if __name__ == "__main__":
    main()
