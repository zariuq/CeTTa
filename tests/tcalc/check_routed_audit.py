#!/usr/bin/env python3
"""Replay one routed audit with paired approvals and two independent review rounds."""

import argparse
from dataclasses import replace
import json
from pathlib import Path

from check_ordered_schedules import (
    A, B, BLUE, D, EQUATIONAL, WRAPPED, Request, Runner, action, alter, ctor,
    phase, plan, projection, segments, sites, typed_values, want,
)
from guest_derivations import display, forms


STAGES = {"RoutedAudit": ("Desk", "Panel")}
BEFORE = typed_values("want", ["T", "Tag"], [(A, BLUE), (B, BLUE)])
AFTER = typed_values("got", ["Tag", "T", "T", "T"], [projection(WRAPPED), projection(D)])


def details(x, local="^0", outer="^1"):
    return ctor("Tie", local, ctor("Tie", outer, x))


def statement(head, x, names=None):
    outer, local = names or ("^1", "^0")
    data = ctor(head, details(x, local, outer), BLUE, f'((Vec "T") {x} {x})')
    for binder in (local, outer):
        spelling = binder + "." if names else "lam"
        data = ctor("Box", f"({spelling} {data})")
    return data


def close(proof):
    return f'(scope (sorts "T" "T") (lam (lam {proof})))'


def review(names=("author", "reader")):
    # Each equality belongs to the enclosing scope. In the first round
    # the first member has a literal permit, then the second uses Alias.
    # The second round uses those two replies in the opposite order.
    literal = want(False)
    [(_, fact, *equalities)] = forms(want(True))
    evidence = " ".join(close(display(item)) for item in equalities)
    alias = f"(presented-fact {display(fact)} {evidence})"
    start, end = [statement(label, A, names) for label in ("Dossier", "Report")]
    probe, stamp = [ctor(label, details(A)) for label in ("Probe", "Stamp")]
    visit = close(f'(step "T" {probe} {stamp} (witness (rewrite "Visit" (at) {stamp})))')
    out = ctor("Out", BLUE)
    permit = close(f'(step "T" {ctor("Run", A, BLUE)} {out}'
                   f' (witness (rewrite "Grant" (at) {out} (premises {alias}))))')
    rounds = f"(each-proof {literal} {alias}) (each-proof {alias} {literal})"
    move = f'(rewrite "Review" (at 0 0 0 0) {statement("Report", A)} (premises {visit} {permit} {rounds}))'
    return f'(prove "T" {start} ~> {end} (witness {move}))'


def mapping(leg=None):
    first, last = leg == "in", leg == "out"
    ops = {
        "A": '"Wrap"("C"())', "B": '"D"()',
        "Dossier": '"Resume"(x,t,xs)' if last else '"Intake"(x,t,xs)',
        "Report": '"Pending"(x,t,xs)' if first else '"Publish"(x,t,xs)',
        "Probe": '"Again"(x)' if last else '"Pair"(x,x)',
        "Stamp": '"Mid"(x)' if first else '"Result"(x)',
    }
    rules = [("Grant", "Issued"), ("Visit", "PairReview" if first else "Release"),
             ("Review", "CheckIn" if first else "CheckOut")] if leg else []
    fields = ("port1", '"Pair"(port0,port0)', '"Box"(^v."Pair"(v,port0))', "port0")
    ports = " ".join(map(json.dumps, fields))
    return action(ops, rewrites=rules).replace("(judgments)", f'(judgments ("want" "got" (ports {ports})))')


def route(first=2, second=3, child=True):
    # Reopen is the middle native path segment. Advance is necessary
    # only at the copied operand of the reviewer's scoped Visit.
    a, b = [statement(label, WRAPPED) for label in ("Pending", "Resume")]
    root = f'(prove "T" {a} = {b} (witness (forward "Reopen" (at 0 0 0 0) {b})))'
    mid, again = [ctor(label, details(WRAPPED)) for label in ("Mid", "Again")]
    advance = f'(prove "T" {mid} = {again} (witness (forward "Advance" (at) {again})))'
    local = f" (below 0 (joins (before 1 {advance})))" if child else ""
    return plan(mapping(), f"(joins (before 1 {root}){local})",
                phase(mapping("in"), (0, 1, 1, first), rule="Review"),
                phase(mapping("out"), (0, second), rule="Review"))


def audit(run):
    req = Request("Desk", "Panel", route(), review(), BEFORE, AFTER, profile=EQUATIONAL)
    run.replay("Desk", BEFORE, req.proof, EQUATIONAL)
    record = run.send("audit", req)
    _, origin, path = record
    assert path[2] == forms(statement("Intake", WRAPPED))[0]
    assert path[4] == forms(statement("Publish", WRAPPED))[0]
    front, join, back = segments(record)
    assert [part[3] for part in (front, join, back)] == ["~>", "=", "~>"]
    assert join[-1][1][:3] == ("forward", '"Reopen"', ("at", "0", "0", "0", "0"))
    assert sites(origin) == [0, 0, 3, 2, 1]
    assert sites(origin, 0) == [0, 0, 4, 2, 1, 1]
    assert sites(origin, 1) == [0, 0, 5, 3]
    assert display(path).count('(fact "got"') == 6
    assert display(path).count('(forward "Rename"') == 16
    assert display(origin).count('(forward "Advance"') == 1
    run.accept("fresh", replace(req, proof=review(("owner", "editor"))), record)

    # Both resident permit checks received the same selected proof.
    # The four equal round requests retained distinct choices.
    _, _, copy, again, first = front[-1][1][-1]
    last = back[-1][1][-1][-1]
    assert copy == again and first[1:] == tuple(reversed(last[1:]))
    literal, converted = map(display, first[1:])
    assert converted in display(copy) and literal not in display(copy)
    for count, reason in ((1, "copies of one port disagree"), (2, "lost the selected reply")):
        [changed] = forms(display(path).replace(converted, literal, count))
        assert changed != path
        run.replay("Panel", AFTER, display(changed), EQUATIONAL)
        run.refuse(f"changed-{count}", req, reason, ("Scheduled", origin, changed))

    exchanged = replace(req, schedule=route(3, 2))
    other = run.send("exchanged", exchanged)
    assert other[2][:5] == path[:5] and other[2][-1] != path[-1]
    run.refuse("wrong-rounds", req, "lost the selected reply", other)
    run.refuse("missing-join", replace(req, schedule=route(child=False)), "starts outside", record)
    run.refuse("stale-origin", req, "supplied origins", alter(record, "below 0", "below 1"))
    changed = alter(path, '("Pair" ("Tie" ^0', '("Pair" ("Tie" ^1')
    run.refuse("capture", req, "submitted path does not replay", ("Scheduled", origin, changed))
    print("Both audit rounds replayed. A different valid permit could replace neither one copy nor both.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    audit(Runner(args.cetta.resolve(strict=True), work, STAGES))


if __name__ == "__main__":
    main()
