#!/usr/bin/env python3
"""Replay explicit equality joins at roots, scoped children and quantified members."""

import argparse
from dataclasses import replace
from pathlib import Path

from check_ordered_schedules import (
    A, B, D, EQUATIONAL, MARKED, SEALED, WRAPPED, Request, Runner, action,
    alter, check_sources, ctor, image, job, phase, plan, segments, sites, sweep, table,
)
from guest_derivations import display


MODULES = {
    "ConvertedJobs": ("Client", "Server"),
    "SplitInterface": ("Declared",),
    "CheckedBatch": ("Source",),
    "JoinedJobs": ("Scoped", "Groups"),
}


def law(label, left, right):
    return f'(prove "T" {left} = {right} (witness (forward "{label}" (at) {right})))'


def use(key, left, right, literal=False):
    reply = left if literal else right
    fact = f'(fact "{key}" (sorts "T") (tuple {reply}))'
    if not literal:
        fact = f'(presented-fact {fact} {law("Alias", right, left)})'
    return f'(step "T" {left} {right} (witness (rewrite "Use" (at) {right} (premises {fact}))))'


def fire(rule, start, end, *children):
    premises = "(premises " + " ".join(children) + ")"
    return f'(prove "T" ("{start}") ~> ("{end}") (witness (rewrite "{rule}" (at) ("{end}") {premises})))'


def change(leg=None):
    ops = {"A": '"Wrap"("C"())', "B": '"D"()',
           "Begin": '"Resume"()' if leg == "Back" else '"Start"()',
           "End": '"Pending"()' if leg == "Front" else '"Stop"()'}
    rules = [("Launch", leg), ("Use", "Use")] if leg else []
    return action(ops, [("known", "recorded")], rules)


def jobs(run):
    middle = law("Join", ctor("Pending"), ctor("Resume"))
    cut = f"(before 1 {middle})"

    def route(*entries, last=1):
        choices = ["(joins " + " ".join(entries) + ")"] if entries else []
        return plan(change(), *choices, phase(change("Front"), (0, 0), rule="Launch"),
                    phase(change("Back"), (last,), rule="Launch"))

    old = use("known", A, B)
    source = fire("Launch", "Begin", "End", old, old)
    req = Request("Client", "Server", route(cut), source, table("known", B),
                  table("recorded", D), profile=EQUATIONAL)
    run.replay("Client", req.before, source, EQUATIONAL)
    sent = run.send("converted", req)
    first, join, last = segments(sent)
    child = use("recorded", WRAPPED, D)
    assert display(first) == fire("Front", "Start", "Pending", child, child)
    assert display(join) == middle
    assert display(last) == fire("Back", "Resume", "Stop", child)
    assert sites(sent[1]) == [1, 0, 0]
    assert sites(sent[1], 0) == [0, 1, 1] and sites(sent[1], 1) == [2, 1]
    run.accept("review", req, sent)
    run.refuse("missing", replace(req, schedule=route()), "starts outside")
    run.refuse("duplicate", replace(req, schedule=route(cut, cut)), "distinct retained")
    run.refuse("unknown", replace(req, schedule=route(cut.replace('"Join"', '"Missing"'))), "does not replay")
    run.refuse("misplaced", replace(req, schedule=route(f"(before 0 {middle})")), "different endpoints")

    # An additional valid conversion cannot supply a missing child.
    alias = law("Alias", D, WRAPPED)
    reuse = route(cut, f"(below 0 (joins (before 1 {alias})))", last=0)
    run.refuse("uncovered", replace(req, schedule=reuse), "no phase carries this premise", sent)

    # A longer walk has exactly the same endpoints and replays natively.
    edge = '(forward "Join" (at) ("Resume"))'
    walk = f'{edge} (symmetry ("Pending") {edge}) {edge}'
    different = alter(sent[2], edge, walk)
    run.replay("Server", req.after, display(different), EQUATIONAL)
    run.refuse("different-equality", req, "another equality", (*sent[:2], different))

    # A different answer supports the same erased firing. Replaying a
    # conversion that chose D still needs that particular provider row.
    direct = use("recorded", WRAPPED, D, literal=True)
    literal = display(sent[2]).replace(child, direct)
    rival = table("recorded", WRAPPED)
    run.replay("Server", rival, literal, EQUATIONAL)
    run.replay("Server", rival, display(sent[2]), EQUATIONAL, "invalid-witness")
    run.refuse("rival", replace(req, after=rival), "target does not replay")
    both = replace(req, after=table("recorded", D, WRAPPED))
    run.replay("Server", both.after, literal, EQUATIONAL)
    other = alter(sent[2], display(sent[2]), literal)
    run.refuse("other-reply", both, "lost the selected reply", (*sent[:2], other))
    print("Explicit Join replayed. A different valid equality, uncovered child and stale reply failed.", flush=True)


def final_phase(batch):
    leg = image(batch, "back").replace("Middle" if batch else "Mid", "Again")
    return leg.replace('"Last"', '"Continue"').replace('"Back"', '"Finish"')


def scoped(run):
    def route(*joins):
        choices = ["(joins " + " ".join(joins) + ")"] if joins else []
        return plan(image(False, "boundary"), *choices,
                    phase(image(False, "front"), (0, 1, 2)), phase(final_phase(False), (0, 3)))

    body = run.derive("Declared", MARKED, job("Run", B), job("Out", B))
    bridge = law("Change", ctor("Mid", "^0"), ctor("Again", "^0"))
    child = f"(below 0 (joins (before 1 {bridge})))"
    req = Request("Declared", "Scoped", route(child), body)
    sent = run.send("scoped", req)
    assert len(segments(sent)) == 2 and "Change" not in display(sent[2])
    assert sites(sent[1], 0) == [0, 6, 4, 1]
    assert sites(sent[1], 1) == [0, 9, 8]
    run.accept("check-scoped", req, sent)
    run.refuse("child-missing", replace(req, schedule=route()), "starts outside", sent)
    wrong = child.replace("^0", A)
    run.refuse("child-scope", replace(req, schedule=route(wrong)), "different endpoints", sent)
    wrong = child.replace('"Change"', '"Unknown"')
    run.refuse("child-law", replace(req, schedule=route(wrong)), "does not replay", sent)
    wrong = child.replace("below 0", "below 2")
    run.refuse("guard", replace(req, schedule=route(child, wrong)), "guard has no child cut", sent)
    run.refuse("child-identity", req, "supplied origins", alter(sent, "below 0", "below 1"))

    # The same operation can require an equality before a single step,
    # or as the final segment of a single-step image.
    local = run.derive("Declared", MARKED, ctor("Step", A), ctor("Return", A))
    equality = law("Change", ctor("Mid", A), ctor("Again", A))
    for label, cut, boundary, leg, slots in (
        ("prefix", "0", image(False, "back"), final_phase(False), (0, 3)),
        ("suffix", "finish", image(False, "front").replace("Mid", "Again"),
         image(False, "front"), (0, 1, 2)),
    ):
        schedule = plan(boundary, f"(joins (before {cut} {equality}))", phase(leg, slots))
        single = replace(req, schedule=schedule, proof=local)
        issued = run.send(label, single)
        assert display(segments(issued)[0 if cut == "0" else 1]) == equality
        run.accept(label + "-check", single, issued)
    print("A scoped child, initial and final equalities replayed at their own cuts.", flush=True)


def groups(run):
    source = run.derive("Source", MARKED, sweep("Sweep", [A, B, A]), sweep("Finished", [A, B, A]))
    bridges = []
    for i, x in enumerate((A, SEALED, A)):
        bridge = law("Change", ctor("Middle", x), ctor("Again", x))
        bridges.append(f"(below {i} (joins (before 1 {bridge})))")

    def route(items):
        nested = "(joins (below 2 (joins " + " ".join(items) + ")))"
        return plan(image(True, "boundary"), nested, phase(image(True, "front")), phase(final_phase(True)))

    req = Request("Source", "Groups", route(bridges), source)
    sent = run.send("groups", req)
    assert sites(sent[1], 1) == [0, 9, 8, 8, 8]
    assert display(sent[1]).count('(forward "Change"') == 3
    run.accept("check-groups", req, sent)
    run.refuse("short", replace(req, schedule=route(bridges[:2])), "starts outside", sent)
    run.refuse("twice", replace(req, schedule=route(bridges[:2] + [bridges[0]])), "distinct retained", sent)
    print("Three indexed child equalities survived. The repeated value needed both occurrences.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--lean-source", type=Path)
    parser.add_argument("--only", choices=("jobs", "scoped", "groups"))
    args = parser.parse_args()
    if args.lean_source:
        check_sources(args.lean_source, (("ConvertedJobs", "Converted"),))
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    run = Runner(args.cetta.resolve(strict=True), work, MODULES)
    for check in (jobs, scoped, groups):
        if args.only is None or args.only == check.__name__:
            check(run)


if __name__ == "__main__":
    main()
