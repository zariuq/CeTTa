#!/usr/bin/env python3
"""Check permission words against the declared openings at each source and target site."""

import argparse
from dataclasses import replace
from pathlib import Path

from check_ordered_schedules import A, B, Request, Runner, action, alter, box, ctor, phase, plan
from guest_derivations import display


STAGES = {"ReviewContexts": ("Earlier", "Later")}
AUTHOR, READER, SEALED = (0, "Author"), (1, "Reader"), (2, "Sealed")
WRAPPED, LEAD, PEER = (0, "Wrapped"), (1, "Lead"), (2, "Peer")
DIRECT = action({}, rewrites=[("Local", "Apply"), ("Parent", "Report")])


def word(role, *sites):
    entries = " ".join(f'(site {i} "{name}")' for i, name in sites)
    return f"(route {role} (word {entries}))"


def permissions(*entries):
    return "(permissions " + " ".join(entries) + ")"


def appointment(name):
    return box(box(ctor(name, "author", "reader"), "reader"), "author")


def route(*words):
    return plan(DIRECT, permissions(*words), phase(DIRECT))


def opened(place, *sites):
    _, address, (_, *entries) = place
    assert address == ("at", *("0" for _ in range(2 * len(sites))))
    for entry, (i, label) in zip(entries, sites, strict=True):
        sealed = (i, label) in (SEALED, WRAPPED)
        head, sort = ('"Seal"', '"Owner"') if sealed else ('"Box"', '"T"')
        assert entry == ("frame-site", str(i), f'"{label}"', head, "0", ("BinderField", sort, '"T"'))


def unresolved(run, name, request, record=None):
    [answer] = run.guest(name, request.command(record, STAGES))
    assert answer[:2] == ("TransportPending", "schedule-frame"), answer
    assert display(answer[2]).count("(frame-site ") == 2


def root(run):
    left, right = appointment("Inspect"), appointment("Done")
    proof = run.derive("Earlier", "", left, right)
    earlier = word("source", AUTHOR, READER)
    later = word(0, PEER, LEAD)
    req = Request("Earlier", "Later", route(earlier, later), proof, "", "")
    issued = run.send("assigned", req)
    run.accept("review", req, issued)
    opened(issued[1][3], AUTHOR, READER)
    opened(issued[1][4][1][4], PEER, LEAD)
    other = replace(req, schedule=route(word("source", READER, AUTHOR), word(0, LEAD, PEER)))
    alternate = run.send("swapped", other)
    assert issued[2] == alternate[2] and issued[1] != alternate[1]
    run.refuse("crossed", req, "supplied origins", alternate)
    run.refuse("forged-type", req, "supplied origins", alter(issued, 'BinderField "T"', 'BinderField "Owner"'))
    unresolved(run, "none", replace(req, schedule=plan(DIRECT, phase(DIRECT))))
    unresolved(run, "source-missing", replace(req, schedule=route(later)), issued)
    unresolved(run, "target-missing", replace(req, schedule=route(earlier)), issued)
    for name, first, second, reason in (
        ("wrong-source", word("source", (0, "Reader"), READER), later, "does not authorize"),
        ("wrong-target", earlier, word(0, (1, "Peer"), LEAD), "does not authorize"),
        ("unknown", word("source", (0, "NotDeclared"), READER), later, "does not authorize"),
        ("contract", earlier, word(0, PEER, (3, "Apply")), "does not authorize"),
        ("index", earlier, word(0, (99, "Lead"), LEAD), "does not authorize"),
        ("short", word("source", AUTHOR), later, "ends before"),
        ("long", earlier, word(0, PEER, LEAD, LEAD), "continues past"),
        ("other-sort", earlier, word(0, WRAPPED, LEAD), "does not authorize"),
        ("unused", earlier, word(1, LEAD, LEAD), "distinct caller"),
        ("duplicate", earlier, " ".join((later, later)), "distinct caller"),
        ("malformed", earlier, '(route 0 (word "Peer" "Lead"))', "ordinal"),
    ):
        run.refuse(name, replace(req, schedule=route(first, second)), reason, issued)
    # Reuse of the same declaration is justified at each of these
    # actual openings. It does not duplicate a phase or an address.
    duplicate = replace(req, schedule=route(word("source", AUTHOR, AUTHOR), word(0, PEER, PEER)))
    repeated = run.send("repeated", duplicate)
    assert repeated[2] == issued[2]
    opened(repeated[1][3], AUTHOR, AUTHOR)
    opened(repeated[1][4][1][4], PEER, PEER)
    print("Both routes authorized the same native path. Their permission receipts remained distinct.", flush=True)


def domains(run):
    def seal(term):
        return ctor("Seal", f"(owner. {term})")
    left, right = [seal(ctor(label, A, B)) for label in ("Inspect", "Done")]
    proof = run.derive("Earlier", "", left, right)
    req = Request("Earlier", "Later", plan(DIRECT, phase(DIRECT)), proof, "", "")
    unique = run.send("unique", req)
    opened(unique[1][3], SEALED)
    opened(unique[1][4][1][4], WRAPPED)
    run.accept("explicit", replace(req, schedule=route(word("source", SEALED), word(0, WRAPPED))), unique)

    left, right = [box(seal(ctor(label, "reader", A)), "reader") for label in ("Inspect", "Done")]
    source = run.derive("Earlier", "", left, right)
    receiving = word(0, LEAD, WRAPPED)
    mixed = replace(req, proof=source, schedule=route(word("source", READER, SEALED), receiving))
    result = run.send("mixed", mixed)
    opened(result[1][3], READER, SEALED)
    opened(result[1][4][1][4], LEAD, WRAPPED)
    wrong = replace(mixed, schedule=route(word("source", READER, AUTHOR), receiving))
    run.refuse("wrong-opening", wrong, "does not authorize", result)
    print("A unique opening required no word. The nested T and Owner permissions stayed separate.", flush=True)


def child(run):
    proof = run.derive("Earlier", "", ctor("Audit", A), ctor("Return", A))
    choice = permissions(word("source", AUTHOR), word(0, PEER))
    child = f"(below 0 {choice})"
    req = Request("Earlier", "Later", route(child), proof, "", "")
    first = run.send("child", req)
    nested = first[1][-1][1][2]
    opened(nested[3], AUTHOR)
    opened(nested[4][1][4], PEER)
    run.accept("child-fresh", req, first)
    wrong = replace(req, schedule=route(f"(below 1 {choice})"))
    run.refuse("wrong-slot", wrong, "distinct caller", first)

    copied = action({}, rewrites=[("Local", "Apply"), ("Parent", "Twice")])
    leg = phase(copied, (0, 0), rule="Parent")
    twice = replace(req, schedule=plan(DIRECT, permissions(child), leg))
    result = run.send("twice", twice)
    assert result[1][4][1][-1] == ("slots", "0", "0")
    assert display(result[2]).count('(rewrite "Apply" (at 0 0)') == 2
    run.accept("twice-fresh", twice, result)
    extra = replace(twice, schedule=plan(DIRECT, permissions(child, child), leg))
    run.refuse("duplicate-slot", extra, "distinct caller", result)
    unresolved(run, "missing-child", replace(twice, schedule=plan(DIRECT, leg)), result)
    print("Both copies used the checked source child. A second claim to its location was refused.", flush=True)


def phases(run):
    source = run.derive("Earlier", "", appointment("Inspect"), appointment("Done"))
    early = action({"Done": '"Partial"(x,y)'}, rewrites=[("Local", "Open")])
    late = action({"Inspect": '"Partial"(x,y)'}, rewrites=[("Local", "Close")])
    legs = [phase(early, local=True), phase(late, local=True)]
    left, first, second = word("source", AUTHOR, READER), word(0, LEAD, PEER), word(1, PEER, LEAD)
    schedule = plan(DIRECT, permissions(left, first, second), *legs)
    req = Request("Earlier", "Later", schedule, source, "", "")
    result = run.send("successive", req)
    opened(result[1][4][1][4], LEAD, PEER)
    opened(result[1][4][2][4], PEER, LEAD)
    run.accept("successive-check", req, result)
    partial = replace(req, schedule=plan(DIRECT, permissions(left, first), *legs))
    unresolved(run, "missing-second", partial, result)
    print("Each phase checked its own receiving word at the two openings.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--only", choices=("root", "domains", "child", "phases"))
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    run = Runner(args.cetta.resolve(strict=True), work, STAGES)
    for check in (root, domains, child, phases):
        if args.only is None or args.only == check.__name__:
            check(run)


if __name__ == "__main__":
    main()
