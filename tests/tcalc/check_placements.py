#!/usr/bin/env python3
"""Check an open policy, ordered premise allocation and every closed visit in one native receipt."""

import argparse
from dataclasses import replace
from itertools import permutations
import json
from pathlib import Path

from check_ordered_schedules import (
    APPROVED, B, FREE, MARKED, MODULES, SEALED, Request, Runner, action, alter, display, forms,
    job, plan, sites, split_plan, table,
)
from check_proof_schedules import BUDGET, paths

STAGES = {"SplitRequests": ("Jobs",), "SplitPanels": ("Editors",),
          "SplitPanelsInterface": ("Reviewers",)}
OPS = {"Seal": '"Pair"(x,x)', "B": '"Seal"("A"())', "Step": '"Pair"(x,x)',
       "Return": '"Result"(x)', "Run": '"Start"(v,x,y)', "Out": '"End"(v,x,y)'}
TEMPLATES = action(OPS, [("marked", "approved")])
LOCAL = {0: split_plan(), 2: split_plan((0, 1, 3), (0, 2))}


def request(source, local, order, choice=0, *, at="(at 0 0 0)", names=FREE, permissions="",
            boundary=TEMPLATES, inner=None):
    calls = " ".join(f"(at {i} 0 0)" for i in order)
    placement = (f"(under-call {at} (opening {names}) (order {calls}) {local} "
                 f"{inner or LOCAL[choice]})")
    return Request("Reviewers", "Reviewers", plan(boundary, permissions, placement), source,
                   profile=BUDGET)


def check(run, data, local):
    seen = {}
    histories = set()
    for row in data["issued"]:
        key = row["choice"]
        order = tuple(p[0] for p in row["order"])
        req = request(data["source"], local, order, key)
        name = f"copy-{key}-" + "".join(map(str, order))
        rec = run.send(name, req, kind="placed")
        run.accept(name + "-check", req, rec)
        # Re-submit the path issued by Lean in the same record.
        [path] = forms(row["proof"])
        if path != rec[2]:
            run.accept(name + "-lean", req, (*rec[:2], path))
        assert run.reading("Reviewers", APPROVED, row["proof"], BUDGET) == run.reading(
            "Reviewers", APPROVED, display(rec[2]), BUDGET)
        assert (key, order) not in seen
        seen[key, order] = rec
        histories.add(rec[2])
        _, source, opening, before, allocation, visits, after = rec[1]
        assert opening == forms(f"(opening {FREE})")[0]
        assert [int(f[1]) for f in source[2][1:]] == [8, 0]
        assert display(before).count("(proof-ref 2)") == 2
        assert before[0] == after[0] == "evidence"
        trace = allocation[1]
        assert trace[:3] == ("event", "3", '"Together"')
        assert row["positions"] == [list(map(int, c[5][1:])) for c in trace[4][1:]]
        assert visits[0] == "visits"
        for i, (side, visit) in enumerate(zip(order, visits[1:], strict=True)):
            phase = order[:i].count(side)
            assert visit[:3] == ("visit", str(i), str(phase))
            assert visit[3][1] == ("at", str(side), "0", "0")
            assert [int(f[1]) for f in visit[3][2][1:]] == [side + 9, 0]
            assert sites(trace, phase) == row["visits"][i]
    assert set(seen) == {(k, order) for k in LOCAL for order in permutations((0, 0, 1, 1))}
    assert len(set(seen.values())) == 12 and len(histories) == 6
    generated = paths(run, "Reviewers", next(iter(histories)))
    checked = {run.reading("Reviewers", APPROVED, display(p), BUDGET) for p in histories}
    assert checked == generated and len(checked) == 6
    print("All 12 combined receipts passed. The 6 paths agree with both Lean and independent "
          "native enumeration, including allocation, phase order and context permissions.", flush=True)
    return seen


def changes(run, data, local, seen):
    source = data["source"]
    first = (0, 1, 1, 0)
    req = request(source, local, first)
    rec = seen[0, first]
    different = seen[2, first]
    other = seen[0, (1, 0, 1, 0)]
    assert rec[2] == different[2] and rec[1][4] != different[1][4]
    assert other[2] != rec[2]
    run.refuse("other-ordered-choice", req, "supplied origins", different)
    run.refuse("another-history", req, "differs from", (*rec[:2], other[2]))
    run.refuse("another-order", req, "supplied origins", (rec[0], other[1], rec[2]))
    run.refuse("another-site", req, "supplied origins", alter(rec, "frame-site 8", "frame-site 9"))
    run.refuse("another-phase", req, "supplied origins", alter(rec, "visit 1 0", "visit 1 1"))
    run.refuse("changed-middle", req, "differs from",
               (*rec[:2], alter(rec[2], '"Pending" ^1 ^0', '"Pending" ^0 ^1')))
    run.refuse("bad-inner", req, "supplied origins",
               alter(rec, "(slots 0 1 2)", "(slots 0 1 3)"))
    run.refuse("missing-visit", request(source, local, (0, 1, 1)), "leaves unvisited")
    run.refuse("third-copy", request(source, local, (0, 1, 1, 1)), "no unspent")
    run.refuse("unknown", request(source, local, (2, 1, 0, 1)), "no unspent")
    run.refuse("lost-binding", request(source, local, first, names=""), "opening does not match")
    run.refuse("wrong-sort", request(source, local, first, names=FREE.replace('"T"', '"Other"')),
               "opening does not match")
    run.refuse("unrelated", request(source, local, first, names=FREE.replace("external", "rival")),
               "another occupant")
    run.refuse("duplicate", request(source, local, first, names=f"{FREE} {FREE}"), "distinct fresh")
    run.refuse("removed-source", replace(req, before=table("marked", SEALED)), "does not replay", rec)
    run.refuse("changed-reply", replace(req, after=table("approved", SEALED, SEALED)), "matching", rec)
    perm = ('(permissions (route source (word (site 8 "OpenFile") (site 0 "Body"))) '
            '(route 0 (word (site 9 "Lead") (site 0 "Body"))) '
            '(route 1 (word (site 10 "Alternate") (site 0 "Body"))))')
    run.accept("authorized", request(source, local, first, permissions=perm), rec)
    run.refuse("swap-word", request(source, local, first, permissions=perm.replace('9 "Lead"', '10 "Alternate"')),
               "does not authorize", rec)
    # A consistently renamed opening is accepted. A pasted old record fails.
    name = FREE.replace("external", "sibling")
    renamed = request(source, local.replace("external", "sibling"), first, names=name)
    fresh = run.send("alternate-name", renamed, kind="placed")
    assert fresh[2] == rec[2] and fresh[1] != rec[1]
    run.accept("recheck-name", renamed, fresh)
    run.refuse("reused-name", renamed, "other operands", rec)
    run.refuse("old-name-only", renamed, "supplied origins",
               alter(fresh, '(opening ((Free "T") "sibling"))', '(opening ((Free "T") "external"))'))
    print("Closed receipt checks rejected switched allocations, histories, phases, positions and "
          "permissions. Fresh opening names survived. Old receipts failed.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("readings", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--changes-only", action="store_true",
                        help="read saved receipts from an earlier full run and recheck the controls")
    args = parser.parse_args()
    args.work.mkdir(exist_ok=True, parents=True)
    data = json.loads(args.readings.read_text())
    for name, field in (("SplitRequests", "parent"), ("SplitPanels", "module")):
        assert (MODULES / f"{name}.module").read_text() == data[field], name
    run = Runner(args.binary.resolve(), args.work.resolve(), STAGES)
    base = run.files["Editors"].read_text()
    program = run.files["Reviewers"].read_text()
    assert program.startswith(base)
    assert [row[1] for row in forms(program[len(base):])] == ["marked", "approved"]
    local = run.derive("Reviewers", MARKED, job("Run", B), job("Out", B))
    if args.changes_only:
        seen = {(k, order): forms((run.work / ("copy-" + str(k) + "-" +
                 "".join(map(str, order)) + ".record")).read_text())[0]
                for k, order in ((0, (0, 1, 1, 0)), (2, (0, 1, 1, 0)), (0, (1, 0, 1, 0)))}
    else:
        seen = check(run, data, local)
    changes(run, data, local, seen)


if __name__ == "__main__":
    main()
