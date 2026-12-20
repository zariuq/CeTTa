#!/usr/bin/env python3
"""Check nested quantified dispatch through bag permutations and set quotients."""

import argparse
from dataclasses import replace
from pathlib import Path

from check_non_table_providers import NEW, OLD, derive, dispatch, member, subject
from check_ordered_schedules import A, B, Request, Runner, alter, ctor, phase, plan, segments, sites
from guest_derivations import display, forms


STAGES = {"GroupedDispatch": ("Submitted", "Received")}
Y, Z = ctor("Y"), ctor("Z")


def choices(positions):
    return ("each-proof", *(("member-proof", str(i)) for i in positions))


def assign(claim, first, matrix, *, distinct=False):
    # Keep the actual native transition witnesses from this derivation.
    # Supply the selected indices independently at both quantifiers.
    head = claim[-1][1]
    transitions = head[-1][2]
    if distinct:
        branch = alter(transitions[-1], '"Copy"', '"AlsoCopy"')
        transitions = (*transitions[:-1], branch)
    premises = ("premises", choices(first), transitions, ("each-proof", *map(choices, matrix)))
    return (*claim[:-1], ("witness", (*head[:-1], premises)))


def scan(run, which, *, merge=False, empty=False):
    bag = which == "Bag"
    kind = "Hash" + which
    origin, target = ("bagMember", "inBag") if bag else ("setMember", "inSet")
    before = member(origin, kind) + " " + OLD
    after = member(target, kind) + " " + NEW
    mapping = dispatch(merge=merge).replace('("Copy" "Confirm")', '("Copy" "Confirm") ("AlsoCopy" "AlsoConfirm")')
    old = [] if empty else [A, B, A]
    new = [] if empty else [Z, Z if merge else Y, Z]
    left = subject(kind, "Scan" + which, old, A)[0]
    right = subject(kind, "Scan" + which, new, Z)[0]
    end = '("Box" (local. ("Complete")))'
    raw = derive(run, "Submitted", before, left, end)
    receiving = derive(run, "Received", after, right, end)
    original, expected = ((0, 1, 2), (0, 1, 2)) if bag else ((0, 1), (0,) if merge else (0, 1))
    first = ((0, 1, 2), (1, 0, 2), (1, 1, 2)) if bag else (original,) * 2
    # The bag action sends member 0 to 1, member 1 to 2 and member
    # 2 to 0. Apply it separately to the row, column and chosen value.
    second = ((0, 2, 2), (0, 1, 2), (0, 2, 1)) if bag else (expected,) * len(expected)
    if empty:
        original = expected = first = second = ()
    source = assign(raw, original, first)
    independent = assign(receiving, expected, second)
    run.replay("Submitted", before, display(source))
    run.replay("Received", after, display(independent))
    name = "empty" if empty else "merged" if merge else which
    req = Request("Submitted", "Received", plan(mapping, phase(mapping)), display(source), before, after)
    result = run.send(name, req)
    [step] = segments(result)
    assert run.reading("Received", after, display(step)) == run.reading("Received", after, display(independent))
    assert sites(result[1]) == [0, 5 if bag else 6] + [1] * len(original)
    assert sites(result[1], 0) == [0, 5 if bag else 6] + [1] * len(expected)
    run.accept(name + "-check", req, result)
    if empty:
        return
    rank = "(positions 1 2 0)" if bag else "(positions 0 0)" if merge else "(positions 1 0)"
    assert display(result[1]).count(rank) == 3 + len(original)
    if bag:
        wrong = assign(step, expected, (second[0], (0, 2, 2), second[2]))
        other = (*result[2][:-1], ("witness", wrong))
        run.replay("Received", after, display(other))
        run.refuse("wrong-choice", req, "selected collection occurrence", (*result[:2], other))
        run.refuse("wrong-rank", req, "supplied origins", alter(result, rank, "(positions 2 1 0)"))
    else:
        # Changing a declaration behind one source member leaves both
        # requests and both results invariant. A merged proof still has
        # to justify the two original choices.
        changed = assign(raw, original, first, distinct=True)
        run.replay("Submitted", before, display(changed))
        req2 = replace(req, proof=display(changed))
        if merge:
            run.refuse("incompatible", req2, "another declaration")
        else:
            distinct = run.send("distinct", req2)
            assert sites(distinct[1]) == [0, 6, 1, 7]
            assert sites(distinct[1], 0) == [0, 6, 7, 1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    run = Runner(args.cetta.resolve(strict=True), work, STAGES)
    scan(run, "Bag")
    scan(run, "Bag", empty=True)
    scan(run, "Set")
    scan(run, "Set", merge=True)
    print("Both quantifiers retained their own ranks. Incompatible choices could not share a set image.")


if __name__ == "__main__":
    main()
