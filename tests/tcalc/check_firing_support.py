#!/usr/bin/env python3
"""Check local equation support, nested citations and composition through copies."""

import argparse
from dataclasses import replace
from pathlib import Path

from check_ordered_schedules import (
    A, B, D, EQUATIONAL, WRAPPED, Request, Runner, action, alter, check_sources,
    ctor, phase, plan, segments, sites, table,
)
from check_scheduled_joins import change, fire, law, use
from guest_derivations import display, forms


STAGES = {
    "ConvertedJobs": ("Client", "Server"),
    "ConvertedPhases": ("Final",),
    "LocalLaws": ("Earlier", "Moved", "Bare", "Equipped"),
}
SEED, TOKEN = ctor("Seed"), ctor("Token")
TWIN = ctor("Twin", SEED, SEED)
PENDING, RESUME = ctor("Pending"), ctor("Resume")
JOIN = law("Join", PENDING, RESUME)
ALIAS = law("Alias", TOKEN, TWIN)
CLIENT, SERVER, FINAL = table("known", B), table("recorded", D), table("ready", TOKEN)


def continuation(leg=None):
    ops = {"C": '"Seed"()', "D": '"Token"()', "Wrap": '"Twin"(x,x)'}
    if leg == "Early":
        ops["Pending"] = '"Between"()'
    if leg == "Late":
        ops["Start"] = '"Between"()'
    rules = [("Back" if leg == "Finish" else "Front", leg), ("Use", "Use")] if leg else []
    return action(ops, [("recorded", "ready")], rules)


def merged(leg=None):
    ops = {"A": '"Twin"("Seed"(),"Seed"())', "B": '"Token"()'}
    start, end = {"Early": ("Start", "Between"), "Late": ("Between", "Pending"),
                  "Finish": ("Resume", "Stop"), None: ("Start", "Stop")}[leg]
    ops["Begin"], ops["End"] = f'"{start}"()', f'"{end}"()'
    return action(ops, [("known", "ready")], [("Launch", leg), ("Use", "Use")] if leg else [])


def composition(run):
    old = use("known", A, B)
    source = fire("Launch", "Begin", "End", old, old)
    route = plan(change(), f"(joins (before 1 {JOIN}))",
                 phase(change("Front"), (0, 0), rule="Launch"), phase(change("Back"), (1,), rule="Launch"))
    req = Request("Client", "Server", route, source, CLIENT, SERVER, profile=EQUATIONAL)
    front, join, back = segments(run.send("initial", req))
    assert display(join) == JOIN

    # Early sends Pending to Between. That would change the unrelated
    # law Join to Between = Resume, which the receiver does not assert.
    def first(local):
        return plan(continuation(),
                    phase(continuation("Early"), (0,), rule="Front", local=local),
                    phase(continuation("Late"), (1,), rule="Front", local=local))

    follow = Request("Server", "Final", first(True), display(front), SERVER, FINAL, profile=EQUATIONAL)
    run.refuse("whole", replace(follow, schedule=first(False)), "image of the equation")
    carried = run.send("first", follow)
    assert display(carried[1][1]).count('(equation-site 0 "Alias")') == 2
    run.accept("first-fresh", follow, carried)
    early, late = segments(carried)
    run.replay("Final", FINAL, display(join), EQUATIONAL)
    finishing = plan(continuation(), phase(continuation("Finish"), local=True))
    [finish] = segments(run.send("last", replace(follow, schedule=finishing, proof=display(back))))

    # In the composite, both copies descend from child zero. That
    # child needs the conversion from Token back to Twin(Seed,Seed).
    legs = [phase(merged(leg), positions, rule="Launch")
            for leg, positions in (("Early", (0,)), ("Late", (0,)), ("Finish", (1,)))]
    root = f"(before 2 {JOIN})"
    links = f"(joins {root} (below 0 (joins (before 1 {ALIAS}))))"
    combo = Request("Client", "Final", plan(merged(), links, *legs), source,
                    CLIENT, FINAL, profile=EQUATIONAL)
    result = run.send("combined", combo)
    assert segments(result) == (early, late, join, finish)
    assert [sites(result[1], i) for i in range(3)] == [[0, 1], [2, 1], [3, 1]]
    assert display(result[2]).count('(fact "ready"') == 3
    run.accept("combined-fresh", combo, result)
    without = replace(combo, schedule=plan(merged(), f"(joins {root})", *legs))
    run.refuse("missing-child", without, "starts outside", result)
    print("Both continuations gave exactly Early, Late, Join, Finish. The child needed Alias.", flush=True)


def fact(key, value):
    return f'(fact "{key}" (sorts "T") (tuple {value}))'


def boxed(x):
    return ctor("Box", f'(lam {ctor("Tie", "^0", x)})')


def cited(which):
    reverse = which == "Revoke"
    x, y = (RESUME, PENDING) if reverse else (PENDING, RESUME)
    if which == "Under":
        x, y = boxed(x), boxed(y)
    place = "(at 0 0 1)" if which == "Under" else "(at)"
    direction = "reverse" if reverse else "forward"
    equality = f'(prove "T" {x} = {y} (witness ({direction} "Join" {place} {y})))'
    selected = f'(presented-fact {fact("mark", x)} {equality})'
    rules = [which]
    before = table("mark", x)
    after = table("found", x.replace("Pending", "Between"))
    if which == "Inside":
        selected = f'(step "T" ("Start") ("Pending") (witness (rewrite "Key" (at) ("Pending") (premises {selected}))))'
        rules.append("Key")
    if which in ("Release", "ReleaseTwice"):
        # Gate itself has a converted premise requiring Join.
        gate = "Gate"
        if which == "ReleaseTwice":
            gate = "GateTwice"
            selected += " " + selected
        equality = f'(prove "T" ("Start") = ("Stop") (witness (forward "{gate}" (at) ("Stop") (premises {selected}))))'
        selected = f'(presented-fact {fact("trigger", ctor("Start"))} {equality})'
        before += " " + table("trigger", ctor("Start"))
        after += " " + table("published", ctor("Start"))
    ends = {"Inside": ("Stop", "Start"), "Revoke": ("Resume", "Start")}.get(which, ("Start", "Pending"))
    proof = fire(which, *ends, selected)
    ops = {"C": '"Seed"()', "D": '"Token"()', "Wrap": '"Twin"(x,x)', "Pending": '"Between"()'}
    mapping = action(ops, [("recorded", "ready"), ("mark", "found"), ("trigger", "published")],
                     [(name, name) for name in rules])
    return Request("Earlier", "Equipped", plan(mapping, phase(mapping, local=True)),
                   proof, before, after, profile=EQUATIONAL)


def support(run):
    for name in ("Key", "Under", "Revoke", "Inside", "Release"):
        req = cited(name)
        run.replay("Earlier", req.before, req.proof, EQUATIONAL)
        [miss] = run.guest(name + "-absent", replace(req, target="Bare").command(stages=STAGES))
        assert miss == ("gslt:refused", '"the target cannot derive the image of the equation"', '"Join"'), miss
        sent = run.send(name, req)
        run.accept(name + "-check", req, sent)
        expected = '(equation-site 1 "Join")'
        if name == "Release":
            expected += ' (equation-site 2 "Gate")'
        assert display(sent[1][1]) == f"(firings (firing-at 0 (equations {expected})))"
        place = "(at 0 0 1)" if name == "Under" else "(at)"
        direction = "reverse" if name == "Revoke" else "forward"
        assert f'({direction} "Access" {place}' in display(sent[2])
        wrong = display(sent[2]).replace('"Access"', '"Join"')
        run.replay("Equipped", req.after, wrong, EQUATIONAL, "invalid-witness")
        if name == "Key":
            # The exact same label and path move one declaration later.
            moved = replace(req, source="Moved")
            revised = run.send("reordered", moved)
            assert revised[2] == sent[2]
            assert '(equation-site 2 "Join")' in display(revised[1][1])
            run.refuse("stale", moved, "supplied origins", sent)
            forged = alter(sent, "equation-site 1", "equation-site 0")
            run.refuse("renumbered", req, "supplied origins", forged)
    print("Nested, reversed and scoped law uses replayed, and stale source ordinals were refused.", flush=True)


def nested(run):
    req = cited("Release")
    between = ctor("Between")

    def supplied(before, after):
        return replace(req, before=table("mark", *before) + " " + table("trigger", ctor("Start")),
                       after=table("found", *after) + " " + table("published", ctor("Start")))

    left, right = [PENDING, PENDING], [between, between]
    repeated = supplied(left, right)
    issued = run.send("repeated", repeated)
    shifted = supplied(left, [RESUME, *right])
    moved = run.send("shifted", shifted)
    assert issued[2] == moved[2]
    assert '(target-reads (read-at 0 (fact "found" (sorts "T") (tuple ("Between"))) (rows 1 2)))' in display(moved[1])
    run.refuse("stale-nested", shifted, "supplied origins", issued)
    run.accept("shifted-check", shifted, moved)
    for name, changed in (("less", supplied(left, [between])), ("more", supplied([PENDING], right))):
        run.replay(changed.target, changed.after, display(issued[2]), EQUATIONAL)
        run.refuse(name, changed, "nested provider changed", issued)

    # The native view asks for membership alone. Shifts and repetitions
    # do not change the checked tuple. Removing it still invalidates use.
    basic = replace(req, view="native")
    native = run.send("native", basic)
    assert "(dependencies " not in display(native[1])
    run.accept("native-repeated", replace(basic, after=shifted.after), native)
    run.refuse("native-absent", replace(basic, after=supplied(left, [RESUME]).after),
               "submitted path does not replay", native)

    # Observe two occurrences of the very same query inside one
    # conditional equation. Each must keep its own dependency index.
    double = cited("ReleaseTwice")
    both = run.send("double", double)
    run.accept("double-check", double, both)
    assert display(both[1]).count("(read-at 0 ") == display(both[1]).count("(read-at 1 ") == 2
    run.refuse("double-lost", double, "supplied origins", alter(both, "read-at 1", "read-at 0"))
    print("Conditional queries retained duplicate rows, shifted positions and separate occurrence indices.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--lean-source", type=Path)
    parser.add_argument("--only", choices=("composition", "support", "nested"))
    args = parser.parse_args()
    if args.lean_source:
        check_sources(args.lean_source, (("ConvertedJobs", "Converted"), ("ConvertedPhases", "Phase")))
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    run = Runner(args.cetta.resolve(strict=True), work, STAGES)
    for group in (composition, support, nested):
        if args.only is None or group.__name__ == args.only:
            group(run)


if __name__ == "__main__":
    main()
