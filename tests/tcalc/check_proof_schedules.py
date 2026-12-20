#!/usr/bin/env python3
"""Replay the panel proofs exported by CheckProofSchedules.lean on Megalodon."""

import argparse
from collections import Counter
from dataclasses import replace
from itertools import permutations
import json
from pathlib import Path

from check_ordered_schedules import (
    APPROVED, B, MARKED, MODULES, Request, Runner, display, forms, job, sites, split_plan,
)

STAGES = {"SplitRequests": ("Jobs",), "SplitInterface": ("Declared",), "SplitPanels": ("Editors",)}
BUDGET = "budget=150000"


def check_allocation(run):
    # The native allocation checker works at the open policy. The panel
    # additionally tests the closed instances produced by the Lean reader.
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


def compare(run, rows, allocations):
    expected = {(k, order) for k in allocations for order in permutations((0, 0, 1, 1))}
    receipts = set()
    histories = Counter()
    for row in rows:
        key = row["choice"]
        order = tuple(p[0] for p in row["order"])
        assert row["order"] == [[i, 0, 0] for i in order]
        assert row["openings"] == [[["external"]]] * 4
        assert (key, order) not in receipts
        receipts.add((key, order))
        trace = allocations[key][1]
        assert row["positions"] == [list(map(int, c[5][1:])) for c in trace[4][1:]]
        [proof] = forms(row["proof"])
        steps = proof[-1][1:]
        assert len(steps) == 4
        # The two nested scopes must distinguish the editor from the
        # local argument even while the two copies have identical values.
        for j, (side, actual) in enumerate(zip(order, steps, strict=True)):
            phase = order[:j].count(side)
            assert row["visits"][j] == sites(trace, phase)
            rewrite = actual[-1][1]
            assert rewrite[1] == ('"Front"', '"Back"')[phase]
            assert rewrite[2] == ("at", str(side), "0", "0", "0", "0")
            assert '(editor. ("Box" (lam' in display(actual)
            assert '^1 ^0 ("Seal" ("A"))' in display(actual)
        run.replay("Editors", APPROVED, row["proof"], BUDGET)
        histories[run.reading("Editors", APPROVED, row["proof"], BUDGET)] += 1
    assert receipts == expected and len(rows) == 12
    assert len(histories) == 6 and set(histories.values()) == {2}
    [path] = forms(rows[0]["proof"])
    assert paths(run, "Editors", path) == set(histories)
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
    parser.add_argument("readings", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    data = json.loads(args.readings.read_text())
    for name, field in (("SplitRequests", "parent"), ("SplitPanels", "module")):
        assert (MODULES / f"{name}.module").read_text() == data[field], name
    assert data["lengths"] == [1, 2, 4, 8, 16, 32, 64]
    assert data["catalogues"] == [[[0, 2], [0]], [[0, 1], [1]], [[0], []]]
    args.work.mkdir(exist_ok=True, parents=True)
    run = Runner(args.binary.resolve(), args.work.resolve(), STAGES)
    allocations = check_allocation(run)
    first = compare(run, data["issued"], allocations)
    mutate(run, first)
    contexts(run, data["source"], first)
    print("Both source files agree. CeTTa replayed the source and the 12 proposed paths, "
          "including 6 distinct histories of 4 steps. All independently generated proof readings agree.")
    print("Crossed, reused and wrong allocations and 4 altered paths were rejected. "
          "All 4 checks with missing permissions passed.")


if __name__ == "__main__":
    main()
