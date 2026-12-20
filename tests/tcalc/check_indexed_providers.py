#!/usr/bin/env python3
"""Check provider formation and specialization beneath a dependent function sort."""

import argparse
from dataclasses import replace
from pathlib import Path
import subprocess

from check_ordered_schedules import (
    BUDGET, EQUATIONAL, ROOT, Request, Runner, ctor, declaration, phase, plan,
)
from check_provider_images import FIXED, LOAD, SUCC, WIDEN, ZERO, indexed, ports, tables
from guest_derivations import display, forms


STAGES = {"IndexedScopes": ("Outer", "Inner", "Image", "Lifted", "Converted", "Shifted", "Fixed")}
LIFT = ports('"Succ"(port0)', '^u."Tag"("Succ"(port0))')
TWICE = ctor("Succ", SUCC)


def fiber(x, variable="z"):
    return f'(Pi "Nat" ({variable}. ("TagValue" {x})))'


def function(x, variable="z"):
    return f'({variable}. ("Tag" {x}))'


def row(index, result, variable="z"):
    return f'(tuple {index} {function(result, variable)})'


def header(index, *rows, key="mark", variable="z"):
    extra = "".join(" " + piece for piece in rows)
    return f'(relation-table "{key}" (sorts "Nat" {fiber(index, variable)}){extra})'


def stage(name, rows):
    return f'(stage {declaration(name, STAGES)[1:-1]} (relations {rows}))'


def projected(old, new, before, after, spec=WIDEN):
    return f'''!(case (gslt:compile-probe-stage {stage(old, before)} LNil)
      (((Ok $source)
        (case (gslt:checked-arrow $source {stage(new, after)} {spec} LNil "{BUDGET}")
          (((Ok $map $_)
            (gslt:provider-declarations (gslt:provider-image $map {before}) "{BUDGET}"))
           ($bad $bad))))
       ($bad $bad)))'''


def request(index):
    field = function(ZERO)
    fact = f'(fact "mark" (sorts "Nat" {fiber(ZERO)}) {row(index, ZERO)})'
    if index != ZERO:
        change = f'(prove "Nat" {index} = {ZERO} (witness (forward "Down" (at) {ZERO})))'
        same = f'(prove {fiber(ZERO)} {field} = {field} (witness))'
        fact = f'(presented-fact {fact} {change} {same})'
    statement = f'(prove "Nat" {ZERO} ~> {SUCC} (witness (rewrite "Ask" (at) {SUCC} (premises {fact}))))'
    return Request("Converted", "Shifted", plan(WIDEN, phase(WIDEN)), statement,
                   header(ZERO, row(index, ZERO)), indexed(ctor("Succ", index), 1), profile=EQUATIONAL)


def formation(run):
    good = header(ZERO, row(ZERO, ZERO))
    bad = header(ZERO, row(ZERO, "z"))
    image = indexed(SUCC, 1)
    wrong = indexed(SUCC, 1).replace(ctor("Tag", SUCC), ctor("Tag", ZERO))
    outside = header("^1")
    for name, entries, valid in (("Outer", good, True), ("Outer", header(ZERO), True),
                                 ("Outer", bad, False), ("Outer", outside, False),
                                 ("Image", image, True), ("Image", wrong, False)):
        text = run.files[name].read_text() + entries + f'\n(canonical "Nat" {ZERO})\n'
        result = subprocess.run([run.binary, "--lang", "tcalc", "--profile", BUDGET, "/dev/stdin"],
                                input=text, text=True, capture_output=True, cwd=ROOT)
        if valid:
            assert result.returncode == 0 and "canonical checked" in result.stdout, result.stderr
        else:
            assert result.returncode == 2, result
            reason = "outside its binder" if entries == outside else "tuple must be formed"
            assert reason in result.stderr, result.stderr

    _, left, right, level = run.guest("invalid", LOAD,
        projected("Outer", "Image", bad, image), projected("Outer", "Image", good, wrong),
        projected("Outer", "Image", outside, indexed(SUCC)))
    for reply in (left, right):
        assert reply[0] == "gslt:refused" and "tuple must be formed" in reply[1], reply
    assert level[0] == "gslt:refused" and "outside its binder" in level[1], level
    # Incompleteness at declaration admission and at proof checking are
    # independent. Neither one can issue an affirmative result.
    answers = ("()", "((proof unfinished (work 1)))", '((Error q "out of memory"))',
               "((RuleClasses ()) (RuleClasses ()))")
    pending = run.guest("pending", *(f'!(gslt:provider-status "program" LNil {x})' for x in answers))
    assert all(r[:2] == ("TransportPending", "relation-program") for r in pending)
    small = replace(request(ZERO), profile="budget=1")
    [low] = run.guest("budget", small.command(stages=STAGES))
    assert low[:2] == ("TransportPending", "source")
    print("Both programs require formed tuples. Missing checker results and low budgets remained pending.", flush=True)


def scopes(run):
    # The outer argument is visible below a Pi binder. In the other
    # declaration the same position refers to the local binder instead.
    known = header(ZERO)
    inner = header("z")
    filled = header("z", row(ZERO, "z"))
    lifted = header(SUCC, row(SUCC, SUCC), key="view")
    _, empty, missing, capture, explicit, target = run.guest("headers", LOAD,
        projected("Outer", "Image", known, indexed(SUCC)),
        projected("Inner", "Image", inner, indexed(SUCC)),
        projected("Outer", "Image", inner, indexed(SUCC)),
        projected("Inner", "Image", filled, indexed(SUCC, 1)),
        projected("Outer", "Lifted", header(ZERO, row(ZERO, ZERO)), lifted, LIFT))
    assert empty == tables(indexed(SUCC))
    assert missing == ("TransportPending", "empty-provider-telescope", '"mark"')
    assert capture[:2] == ("TransportPending", "source-provider-telescope")
    assert explicit == tables(indexed(SUCC, 1))
    # The receiving telescope and the projected lambda have their own
    # binders. Their display labels need not match the provider's label.
    expected = header(SUCC, row(SUCC, SUCC, "u"), key="view", variable="i")
    assert target == tables(expected), target
    print("Closed, undetermined and explicitly supplied indices stayed distinct beneath Pi.", flush=True)


def conversions(run):
    exact, converted = request(ZERO), request(SUCC)
    run.replay("Converted", exact.before, exact.proof)
    sent = run.send("exact", exact)
    renamed = header(ZERO, row(ZERO, ZERO, "term"), variable="sort")
    run.accept("renamed", replace(exact, before=renamed), sent)
    run.replay("Converted", converted.before, converted.proof, expected="invalid-witness")
    run.replay("Converted", converted.before, converted.proof, EQUATIONAL)
    # This is a genuine accepted source proof. Its first equality
    # changes the classifier for a subsequent field of the image.
    (run.work / "converted-source.tcalc").write_text(
        run.files["Converted"].read_text() + converted.before + f"\n(check-proof {converted.proof})\n")
    first = row(ZERO, ZERO)
    second = row(SUCC, ZERO)
    images = indexed(SUCC, 1) + " " + indexed(TWICE, 1)
    _, yes, one, left, right = run.guest("specialize", LOAD,
        projected("Converted", "Shifted", exact.before, exact.after),
        projected("Converted", "Shifted", converted.before, converted.after),
        projected("Converted", "Shifted", header(ZERO, first, second), images),
        projected("Converted", "Shifted", header(ZERO, second, first), images))
    assert yes == tables(exact.after)
    for result, position in ((one, 0), (left, 1), (right, 0)):
        assert result[:2] == ("TransportPending", "source-provider-telescope"), result
        name, index, fixed, needed = result[2]
        assert name == '"mark"' and int(index) == position
        assert fixed == forms(header(ZERO))[0][2]
        assert needed == forms(header(SUCC, variable="i"))[0][2]
    # The supplied conversion is exact enough for a fixed receiving
    # index. A change of dependent sort cannot use ordinary equality.
    fixed = replace(converted, target="Fixed", schedule=plan(FIXED, phase(FIXED)), after=indexed(ZERO, 1))
    received = run.send("constant-index", fixed)
    run.accept("constant-check", fixed, received)
    assert 'forward "Down"' in display(received[1]) and 'forward "Down"' not in display(received[2])
    [changing] = run.guest("changing-index", converted.command(stages=STAGES))
    expected = ('"view"', forms(indexed(TWICE))[0][2], forms(indexed(SUCC))[0][2])
    assert changing == ("TransportPending", "query-index-conversion", expected), changing
    print("A fixed receiving index replayed. A changed dependent sort needs typed transport.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    run = Runner(args.cetta.resolve(strict=True), work, STAGES)
    formation(run)
    scopes(run)
    conversions(run)


if __name__ == "__main__":
    main()
