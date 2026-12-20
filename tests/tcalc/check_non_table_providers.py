#!/usr/bin/env python3
"""Check scoped membership and projected step providers on independently authored firings."""

import argparse
from dataclasses import replace
import json
from pathlib import Path
import re

from check_ordered_schedules import (
    BUDGET, ROOT, Request, Runner, action, alter, box, ctor, declaration,
    phase, plan, segments,
)
from guest_derivations import display, forms


STAGES = {
    "Dispatch": ("Desk", "Counter", "Twins"),
    "FunctionDispatch": ("Earlier", "Later"),
    "QueryPorts": ("Caller",),
}
LOAD = f'!(import! &self {json.dumps(str(ROOT / "lib/tcalc_gslt_ind.metta"))})'
OLD = '(relation-step "route" (sorts "T" "T") (from "Request" "Ask" 0) (to "Reply" "Answer" 1))'
NEW = ('(relation-step "verified" (sorts "T" "T" "T") '
       '(from "Request" "Ticket" 1 2) (to "Reply" "Receipt" 0))')
CARRIERS = (("HashBag", "Bag", "bagMember", "inBag"), ("Vec", "Sequence", "atMember", "inOrder"),
            ("HashSet", "Set", "setMember", "inSet"))
ARROW = '(Arrow "T" "T")'
CHOICE = f'(collection-members "choice" (sorts (HashBag {ARROW}) {ARROW}))'
SELECTED = CHOICE.replace('"choice"', '"selected"')
SOLVE = f'(relation-step "solve" (sorts {ARROW} "T") (from "Request" "Ask" 0) (to "T" 1))'
SOLVED = f'(relation-step "solved" (sorts "T" {ARROW}) (from "Request" "Verify" 1) (to "T" 0))'


def member(name, kind):
    return f'(collection-members "{name}" (sorts ({kind} "T") "T"))'


def application(ops, rules, queries):
    entries = []
    for source, target, *fields in queries:
        ports = " ".join(map(json.dumps, fields))
        entries.append(f'("{source}" "{target}" (ports {ports}))')
    return action(ops, rewrites=rules).replace("(judgments)", "(judgments " + " ".join(entries) + ")")


def dispatch(merge=False, twins=False):
    key = "x" if twins else '"Box"(^v."Tie"(v,x))'
    ops = {"A": '"Z"()', "B": '"Z"()' if merge else '"Y"()',
           "Ask": f'"Ticket"({key},x)', "Answer": '"Receipt"(x)'}
    rules = (("Duplicate", "TwinBag", "TwinSequence", "TwinSet") if twins else
             ("Confirm", "Serve", "Process", "Respond"))
    queries = [(left, right, "port0", "port1") for _, _, left, right in CARRIERS]
    column = "port0" if twins else '"Box"(^v."Tie"(v,port0))'
    queries.append(("route", "copied" if twins else "verified", "port1", column, "port0"))
    return application(ops, zip(("Copy", "Pick", "Next", "Find"), rules, strict=True), queries)


def functional(operator, field):
    return application({"Ask": '"Verify"(^v.?p[v])' if operator else '"Verify"(p)'},
                       [("Apply", "Compute"), ("Submit", "Send"), ("Pick", "Choose")],
                       [("solve", "solved", "port1", "^u.?port0[u]" if field else "port0"),
                        ("choice", "selected", "port0", "port1")])


def stage(name, rows):
    return f'(stage {declaration(name, STAGES)[1:-1]} (relations {rows}))'


def derive(run, name, rows, left, right):
    [claim] = forms(run.derive(name, rows, left, right))
    if claim[-1][0] == "derivation":
        [_, computed] = claim[-1]
        assert computed[0] == "computed"
        claim = computed[-1]
    run.replay(name, rows, display(claim))
    return claim


def selected(claim, position):
    text, count = re.subn(r'\(member-proof \d+\)', f"(member-proof {position})", display(claim))
    assert count == 1
    return forms(text)[0]


def check(run, name, req, mapping):
    a, b = stage(req.source, req.before), stage(req.target, req.after)
    command = f'''!(case (gslt:compile-probe-stage {a} LNil)
      (((Ok $source)
        (case (gslt:checked-arrow $source {b} {mapping} LNil "{BUDGET}")
          (((Ok $_ $_) (admitted)) ($failed $failed))))
       ($bad $bad)))'''
    loaded, answer = run.guest(name, LOAD, command)
    assert loaded == "true"
    return answer


def inferred(run, name, source, target, image, old):
    command = f'''!(let (TheoryMapWitnesses (MapSource $map $_ $_ $_ $_) $_ $_ $_)
        (gslt:check-transform-map {declaration(source, STAGES)} {declaration(target, STAGES)}
           LNil {image} "{BUDGET}")
        (gslt:provider-declarations (gslt:provider-image $map {old}) "{BUDGET}"))'''
    loaded, answer = run.guest(name, LOAD, command)
    assert loaded == "true"
    return answer


def single(s):
    return f"(diagram (stages {s}) (arrows) (cone {s} (routes (word))))"


def carry(run, name, req, mapping):
    a, b = stage(req.source, req.before), stage(req.target, req.after)
    route = f"(along {single(a)} (legs (via (to {b} {mapping}))) {single(b)})"
    [_, sort, left, _, right, _] = forms(req.proof)[0]
    goal = display(("between", ("at", a, sort, left), ("at", a, sort, right)))
    path = f"(prove {sort} {display(left)} ~>* {display(right)} (witness {req.proof}))"
    command = f"!(gslt:transport-transform-at {route} {goal} {path} LNil 50000)"
    _, answer = run.guest(name, LOAD, command)
    assert answer[0] == "found", display(answer)[:220]
    run.replay(req.target, req.after, display(answer[-1]))
    return answer[-1]


def subject(kind, tag, terms, chosen):
    def bind(x):
        return ctor("Tie", "local", x)
    values = " ".join(map(bind, terms))
    first = ctor(tag, f'(({kind} "T") {values})')
    return box(first, "local"), box(ctor("Accept", bind(chosen)), "local")


def queue(run):
    a, b, y, z = map(ctor, ("A", "B", "Y", "Z"))
    for number, (kind, tag, left, right) in enumerate(CARRIERS):
        before = member(left, kind) + " " + OLD
        after = member(right, kind) + " " + NEW
        earlier = derive(run, "Desk", before, *subject(kind, tag, [a, b, a], a))
        later = derive(run, "Counter", after, *subject(kind, tag, [z, y, z], z))
        assignments = ([(0, 1), (1, 2)], [(0, 0), (2, 2)], [(0, 1)])[number]
        records = []
        for i, j in assignments:
            label = f"{tag}-{i}"
            source, expected = selected(earlier, i), selected(later, j)
            run.replay("Desk", before, display(source))
            run.replay("Counter", after, display(expected))
            image = dispatch()
            req = Request("Desk", "Counter", plan(image, phase(image)), display(source), before, after)
            issued = run.send(label, req)
            [step] = segments(issued)
            assert run.reading("Counter", after, display(step)) == run.reading("Counter", after, display(expected))
            assert '(lam ("Tie" ^0 ("Tie" ^1 ("Z"))))' in display(step)
            observed = issued[1][-1][1][2]
            assert observed[0] == "membership-use"
            assert observed[1][-1] == str(i) and observed[2][1][-1][-1] == str(j)
            if kind == "HashBag" or i == 0:
                public = carry(run, label + "-public", req, image)
                assert run.reading("Counter", after, display(public)) == run.reading("Counter", after, display(issued[2]))
            if records:
                original, first = records[0]
                assert first[2][:5] == issued[2][:5] and first[2] != issued[2]
                run.refuse(label + "-crossed", original, "selected collection occurrence",
                           ("Scheduled", first[1], issued[2]))
            records.append((req, issued))
        if kind == "HashBag":
            req, first = records[0]
            run.accept("bag-fresh", req, first)
            wrong = replace(req, after=after.replace('Ticket" 1 2', 'Ticket" 2 1'))
            assert check(run, "transposed", wrong, image) == ("TransportPending", "step-provider-ports", '"route"')
            run.replay("Counter", wrong.after, display(first[2]), expected="invalid-witness")
            captured = display(first[2]).replace('("Tie" ^0 ("Tie" ^1', '("Tie" ^0 ("Tie" ^0', 1)
            assert captured != display(first[2])
            run.replay("Counter", after, captured, expected="invalid-witness")
        if kind == "HashSet":
            merged = dispatch(merge=True)
            steps = []
            for token in (a, b):
                src = derive(run, "Desk", before, *subject(kind, tag, [a, b, a], token))
                req = Request("Desk", "Counter", plan(merged, phase(merged)), display(src), before, after)
                steps.append(run.send("merge-" + str(len(steps)), req))
            assert steps[0][1] != steps[1][1] and steps[0][2] == steps[1][2]
    print("Both bag and vector occurrences survived. Merged set values retained both origins.", flush=True)


def functions(run):
    before, after = CHOICE + " " + SOLVE, SELECTED + " " + SOLVED
    terms = '(x. ("Tie" local x)) (y. ("Tie" y local)) (z. ("Tie" local z))'
    left = box(ctor("Samples", f'((HashBag {ARROW}) {terms})'), "local")
    right = box(ctor("Done", ctor("Tie", "local", ctor("A"))), "local")
    source = derive(run, "Earlier", before, left, right)
    target = derive(run, "Later", after, left, right)
    for explicit in (False, True):
        i = int(explicit)
        mapping = functional(explicit, explicit)
        req = Request("Earlier", "Later", plan(mapping, phase(mapping)), display(selected(source, i)), before, after)
        run.replay("Earlier", before, req.proof)
        assert check(run, f"function-{i}", req, mapping) == ("admitted",)
        mixed = functional(explicit, not explicit)
        assert check(run, f"eta-{i}", req, mixed) == ("TransportPending", "step-provider-ports", '"solve"')
        sent = run.send(f"choice-{i}", req)
        [step] = segments(sent)
        expected = selected(target, i)
        assert run.reading("Later", after, display(step)) == run.reading("Later", after, display(expected))
        run.accept(f"choice-{i}-fresh", req, sent)
        if explicit:
            reached = carry(run, "function-public", req, mapping)
            assert f"(member-proof {i})" in display(reached)
    print("The open caller and each function argument kept their own bound indices.", flush=True)


def projections(run):
    regular = dispatch()
    for i, (src, dst) in enumerate(((OLD, NEW), (member("bagMember", "HashBag"), member("inBag", "HashBag")))):
        assert inferred(run, f"declaration-{i}", "Desk", "Counter", regular, src) == (
            "Ok", ("LCons", forms(dst)[0], "LNil"))
    # Two equal request fields admit both orders. Without a declaration
    # either choice would invent a selector. A supplied order can be checked.
    copied = dispatch(twins=True)
    assert inferred(run, "underdetermined", "Desk", "Twins", copied, OLD) == (
        "TransportPending", "step-provider-ports", '"route"')
    before = member("bagMember", "HashBag") + " " + OLD
    a, b = map(ctor, ("A", "B"))
    source = derive(run, "Desk", before, *subject("HashBag", "Bag", [a, b, a], a))
    for i, order in enumerate(("1 2", "2 1")):
        relation = NEW.replace("verified", "copied").replace("1 2", order)
        after = member("inBag", "HashBag") + " " + relation
        req = Request("Desk", "Twins", plan(copied, phase(copied)), display(source), before, after)
        assert check(run, f"order-{i}", req, copied) == ("admitted",)
        issued = run.send(f"copy-{i}", req)
        run.accept(f"copy-{i}-check", req, issued)
    print("Unique providers were reconstructed. Equal field templates required an explicit declaration.", flush=True)


def probe_code(stage_name, provider, left, right, path, work=50000):
    point = stage(stage_name, provider)
    goal = f'(at {point} "T" {left}) (at {point} "T" {right})'
    return f'!(gslt:check-transform-stage-path {goal} (probe {point} (via) (via)) {display(path)} LNil {work})'


def representatives(run):
    rows = member("bagMember", "HashBag") + " " + OLD
    x, y = ('((Free "T") "author")', '((Free "T") "reader")')
    left, right = subject("HashBag", "Bag", [x, y, x], x)
    swapped, _ = subject("HashBag", "Bag", [y, x, x], x)
    shared, _ = subject("HashBag", "Bag", [x, x, x], x)
    source = derive(run, "Desk", rows, left, right)
    paths = []
    for i in (0, 1, 2):
        claim = selected(source, i)
        path = ("prove", claim[1], claim[2], "~>*", claim[4], ("witness", claim))
        run.replay("Desk", rows, display(path), expected="checked" if i < 2 else "invalid-witness")
        paths.append(path)
    # The received exterior is not normalized by replacing the witness.
    # Both original indices remain visible on the two accepted paths.
    commands = [probe_code("Desk", rows, swapped, right, path) for path in paths]
    commands.append(probe_code("Desk", rows, shared, right, paths[0]))
    commands.append(probe_code("Desk", rows, swapped, right, paths[1], 1))
    # Caller has a declared B = A. It cannot change the submitted source
    # from A to B without a corresponding equality step.
    identity = forms('(prove "T" ("A") ~>* ("A") (witness))')[0]
    commands.append(probe_code("Caller", "", ctor("B"), ctor("A"), identity))
    _, first, second, stale, captured, low, changed = run.guest("representatives", LOAD, *commands)
    assert first == ("Ok", paths[0]) and second == ("Ok", paths[1])
    assert stale[0] == "gslt:refused" and "does not replay" in stale[1], stale
    assert low[0] == "TransportPending", low
    for result in (captured, changed):
        assert result[:2] == ("gslt:refused", '"the path has different endpoints from the probe"'), result
    print("Bag permutation kept both original receipts. A stale index and free-name collision failed.", flush=True)


def attached(run):
    # A direct proof query supplies the computation as a judgment. Its
    # sequent retains the input spelling even when the proof of the
    # inner step uses a canonically ordered carrier.
    a, b = map(ctor, ("A", "B"))
    for number in (0, 2):
        kind, tag, old, new = CARRIERS[number]
        before = member(old, kind) + " " + OLD
        after = member(new, kind) + " " + NEW
        left, right = subject(kind, tag, [a, b, a], a)
        goal = f'(prove "T" {left} ~>* {right})'
        board, status = run.native("Desk", before, goal)
        assert status[:2] == ("proof", "proved") and board[0] == "derivation"
        assert board[-1][0] == "computed"
        [statement] = forms(goal)
        path = (*statement, board)
        sender, target = stage("Desk", before), stage("Counter", after)
        route = f"(along {single(sender)} (legs (via (to {target} {dispatch()}))) {single(target)})"
        question = f'(between (at {sender} "T" {left}) (at {sender} "T" {right}))'
        for i in range(2 if number == 0 else 1):
            original = selected(path, i)
            run.replay("Desk", before, display(original))
            command = f"!(gslt:transport-transform-at {route} {question} {display(original)} LNil 50000)"
            _, local, carried = run.guest(f"board-{number}-{i}", LOAD,
                probe_code("Desk", before, left, right, original), command)
            assert local == ("Ok", original)
            assert carried[0] == "found" and carried[-1][-1][0] == "derivation"
            assert re.findall(r'\(member-proof (\d+)\)', display(carried[-1])) == [str(i + 1)]
            run.replay("Counter", after, display(carried[-1]))
        if number == 0:
            stale = selected(path, 2)
            changed = alter(board, '("Tie" ^0 ("B"))', '("Tie" ^0 ("A"))')
            forged = (*statement, changed)
            wrong, _ = subject(kind, tag, [a, b, b], a)
            for broken in (stale, forged):
                run.replay("Desk", before, display(broken), expected="invalid-witness")
            _, bad_index, bad_computation, bad_goal = run.guest("board-errors", LOAD,
                probe_code("Desk", before, left, right, stale),
                probe_code("Desk", before, left, right, forged),
                probe_code("Desk", before, wrong, right, path))
            for invalid in (bad_index, bad_computation):
                assert invalid[0] == "gslt:refused" and "does not replay" in invalid[1], invalid
            assert bad_goal[0] == "gslt:refused" and "different endpoints" in bad_goal[1]
    print("Attached computations retained the written carrier and original selected member.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--only", choices=("queue", "functions", "projections", "representatives", "attached"))
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    run = Runner(args.cetta.resolve(strict=True), work, STAGES)
    for group in (queue, functions, projections, representatives, attached):
        if args.only is None or group.__name__ == args.only:
            group(run)


if __name__ == "__main__":
    main()
