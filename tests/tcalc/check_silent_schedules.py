#!/usr/bin/env python3
"""Compare discarded calls and checked equation trees on the same scheduling interface."""

import argparse
from dataclasses import replace
from pathlib import Path

from check_ordered_schedules import (
    A, B, D, EQUATIONAL, Request, Runner, action, alter,
    ctor, display, forms, plan, segments, table,
)
from check_proof_schedules import job_step
from check_scheduled_joins import fire, law, use

STAGES = {"SplitRequests": ("Jobs",), "SplitPanels": ("Editors",),
          "ConvertedJobs": ("Client", "Server")}


def cut(tree):
    """A requested tree of equations: a claim, or a pair joined at one term."""
    return tree if isinstance(tree, str) else f"(cut {cut(tree[0])} {cut(tree[1])})"


def claims(tree):
    return [tree] if isinstance(tree, str) else [*claims(tree[0]), *claims(tree[1])]


def shape(tree):
    return "leaf" if isinstance(tree, str) else ("cut", shape(tree[0]), shape(tree[1]))


def submit(run, name, req):
    rec = run.send(name, req, kind="quiet-image")
    run.accept(name + "-check", req, rec)
    origin = rec[1]
    assert origin[1][0] == "at-source" and origin[1][3][0] == origin[2][0] == "evidence"
    for stage, tables, claim, evidence in (
        (req.source, req.before, req.proof, origin[1][3]),
        (req.target, req.after, display(rec[2]), origin[2]),
    ):
        graph, status = run.native(stage, tables, f"(read-proof {claim} (citations occurrences selections))",
                                   req.profile)
        assert status[:2] == ("proof", "checked") and graph[1] == evidence[1]
    return rec


def hide(run):
    ops = {"Seal": '"Done"()', "B": '"Seal"("A"())', "Step": '"Pair"(x,x)',
           "Return": '"Result"(x)', "Run": '"Start"(v,x,y)', "Out": '"End"(v,x,y)'}
    request = Request("Editors", "Editors", plan(action(ops), "(quiet hidden)"), job_step())
    sent = submit(run, "hidden", request)
    assert display(sent[2]) == '(prove "T" ("Done") ~>* ("Done") (witness))'
    site, position, evidence, group = sent[1][1][1:]
    assert site == ("site", "3", '"Together"') and group == "hidden"
    assert position[1] == ("at", "0", "0", "0", "0", "0")
    assert [int(frame[1]) for frame in position[2][1:]] == [8, 0, 0]
    assert evidence[-1][1][-1] == ("rows", "1")
    assert display(evidence).count("(proof-ref 2)") == 2

    # Collapse the outer endpoints but keep the context. A rule for
    # discarding unobservable holes cannot apply at this surviving one.
    alive = action({"Out": '"Run"(v,x,y)'})
    run.refuse("active", replace(request, schedule=plan(alive, "(quiet hidden)")), "still has an image")
    run.refuse("bad-address", replace(request, proof=request.proof.replace("(at 0 0", "(at 1 0")),
               "does not replay", sent)
    run.refuse("extra-phase", replace(request, schedule=plan(action(ops), "(quiet hidden)", "(quiet hidden)")),
               "entire scheduled call")
    run.refuse("no-open", replace(request, source="Jobs"), "does not replay", sent)
    run.refuse("stale-context", request, "supplied origins", alter(sent, "frame-site 8", "frame-site 1"))
    run.refuse("empty-refused", request, "supplied origins", alter(sent, "rows 1", "rows 0"))
    more = replace(request, before=table("marked", B, B))
    duplicate = submit(run, "two-source-rows", more)
    assert duplicate[1][1][3][-1][1][-1] == ("rows", "0", "1")
    assert sent[2] == duplicate[2] and sent[1] != duplicate[1]
    run.refuse("old-count", more, "supplied origins", sent)
    # Membership agrees despite a different number of rows.
    member = replace(request, view="native")
    same = submit(run, "membership", member)
    assert same[1][1][3][-1] == "membership"
    run.accept("same-membership", replace(more, view="native"), same)

    grant = '(permissions (route source (word (site 8 "OpenFile") (site 0 "Body") (site 0 "Body"))))'
    explicit = replace(request, schedule=plan(action(ops), grant, "(quiet hidden)"))
    run.accept("frame-word", explicit, sent)
    wrong = replace(explicit, schedule=explicit.schedule.replace('(site 8 "OpenFile")', '(site 9 "Lead")'))
    run.refuse("wrong-frame-word", wrong, "does not authorize", sent)
    run.refuse("extra-word", replace(request, schedule=plan(action(ops), "(permissions (route 0 (word)))",
                                                           "(quiet hidden)")), "distinct caller")
    print("A hidden firing retained its source, its frame word and both uses of the same proof. "
          "The same endpoints in a surviving field did not authorize deletion.", flush=True)
    return sent


def cuts(run, empty):
    child = use("known", A, B)
    source = fire("Launch", "Begin", "End", child, child)
    boundary = action({"A": '"Wrap"("C"())', "B": '"D"()', "Begin": '"Pending"()', "End": '"Resume"()'},
                      [("known", "recorded")])
    start, end = ctor("Pending"), ctor("Resume")
    forward = law("Join", start, end)
    one = f'(prove "T" {start} = {start} (witness))'
    stay = f'(prove "T" {end} = {end} (witness))'
    reverse = f'(prove "T" {end} = {start} (witness (symmetry {start} (forward "Join" (at) {end}))))'

    def request(tree, site='(site 1 "Launch")'):
        return Request("Client", "Server", plan(boundary, f'(quiet {site} {tree})'), source,
                       table("known", B), table("recorded", D), profile=EQUATIONAL)

    req = request(forward)
    single = submit(run, "join", req)
    assert [display(x) for x in segments(single)] == [forward]
    assert single[1][1][4] == "leaf" and single[1][1][1] == ("site", "1", '"Launch"')
    assert single[1][1][3][-1][1][-1] == ("rows", "0")
    assert display(single[1][1]).count("(proof-ref 2)") == 2

    trees = {"left": ((one, forward), stay), "right": (one, (forward, stay)),
             "extra": (one, forward), "walk-0": forward}
    left, right = request(cut(trees["left"])), request(cut(trees["right"]))
    first = submit(run, "left-group", left)
    second = submit(run, "right-group", right)
    assert first[2] == second[2] and first[1][2] == second[1][2]
    run.refuse("other-group", right, "supplied origins", first)
    run.refuse("unaltered", left, "supplied origins", second)
    run.refuse("fewer-steps", left, "differs from", single)
    run.refuse("more-steps", req, "differs from", first)
    run.refuse("wrong-chosen", req, "supplied origins", (single[0], empty[1], single[2]))
    run.refuse("wrong-graph", req, "supplied origins", alter(single, "(occurrence 0", "(occurrence 1"))
    run.refuse("wrong-application", request(forward, '(site 0 "Use")'), "must be authorized")
    run.refuse("wrong-number", request(forward, '(site 0 "Launch")'), "must be authorized")
    run.refuse("wrong-label", request(forward, '(site 1 "Use")'), "must be authorized")
    run.refuse("wrong-equation", request(forward.replace('"Join"', '"Alias"')), "does not replay")
    run.refuse("root-deletion", replace(req, schedule=plan(boundary, "(quiet hidden)")), "still has an image")
    run.refuse("wrong-direction", request(reverse), "different endpoints")
    run.refuse("bad-middle", request(f'(cut {stay} {forward})'), "different terms")
    run.refuse("wrong-order", request(f'(cut {forward} {one})'), "different terms")
    run.refuse("wrong-sort", request(forward.replace('"T"', '"S"')), "mapped sort")
    run.refuse("lost-fact", replace(req, before=table("known", A)), "does not replay", single)
    seen = {"left": first, "right": second, "walk-0": single,
            "extra": submit(run, "reflexivity", request(cut(trees["extra"])))}
    for i in range(1, 5):
        label = f"walk-{i}"
        trees[label] = (forward, (reverse, trees[f"walk-{i - 1}"]))
        seen[label] = submit(run, label, request(cut(trees[label])))
        assert len(segments(seen[label])) == 1 + 2 * i
    # The path is the requested claims in order. The record keeps their tree.
    for label, tree in trees.items():
        path = f'(prove "T" {start} ~>* {end} (witness {" ".join(claims(tree))}))'
        assert [seen[label][2]] == forms(path) and seen[label][1][1][-1] == shape(tree), label
        assert all(step[3] == "=" for step in segments(seen[label]))
        run.replay("Server", req.after, path, EQUATIONAL)
    # This false cut would disappear if the implementation concatenated
    # the witness edges without checking the terms at every boundary.
    forged = f'(prove "T" {start} = {end} (witness))'
    no_move = f'(prove "T" {end} = {start} (witness))'
    run.refuse("forged-cut", request(f'(cut {forged} (cut {no_move} {forward}))'), "does not replay")
    run.refuse("path-as-law", request(display(single[2])), "equality or a cut")
    run.refuse("inverted", request(f'(cut {forward} (cut {forward} {reverse}))'), "different terms")
    print("All 8 equation trees gave the requested claims in order and kept their grouping.", flush=True)
    print("Both groupings of three equation claims produced one checked native path. "
          "Changing the requested grouping, origin, provider or middle term failed.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    args.work.mkdir(exist_ok=True, parents=True)
    run = Runner(args.binary.resolve(), args.work.resolve(), STAGES)
    cuts(run, hide(run))


if __name__ == "__main__":
    main()
