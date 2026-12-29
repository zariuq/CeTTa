#!/usr/bin/env python3
"""Compare strong behavior using complete outgoing moves in both directions."""

import argparse
import json
from pathlib import Path

from check_contextual_gslt import refuses_calls, run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("modules", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    cetta = options.cetta.resolve(strict=True)
    coins = (options.modules / "Coins.module").resolve(strict=True)
    here = Path(__file__).resolve().parent
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    setup = f'''!(import! &self {json.dumps(str(here.parents[1] / "lib/tcalc_gslt_behavior.metta"))})
(= (coins) (stage {json.dumps(str(coins))} "Coins"))
(= (loops) (stage {json.dumps(str(here / "stage_search.module"))} "Loops"))
(= (stages 0) (some (probe (coins) (via) (via))))
(= (stages 0) (some (probe (loops) (via) (via))))
(= (toss) (at (coins) "Coin" ("Toss")))
(= (heads) (at (coins) "Side" ("H")))
(= (fixed) (at (coins) "Coin" ("Show" ("H"))))
(= (one) (at (loops) "Term" ("Start" ("Seed"))))
(= (two) (at (loops) "Term" ("Begin" ("Seed"))))
(= (stop) (at (loops) "Term" ("Ready" ("Seed"))))
(= (tokens) (stage {json.dumps(str(here / "stage_search.module"))} "Tokens"))
(= (a) (at (tokens) "Token" ("Before")))
(= (b) (at (tokens) "Token" ("After")))
(= (forget) (to (coins) (images (((point "Token" ("Before")) (point "Side" ("H")))
                                 ((point "Token" ("After")) (point "Side" ("T")))))))
(= (distinguish) (to (tokens) (images (((point "Side" ("H")) (point "Token" ("Before")))
                                       ((point "Side" ("T")) (point "Token" ("After")))))))
(= (omit) (to (coins) (images (((point "Token" ("Before")) (point "Side" ("H")))))))
(= (quotient 0) (some (probe (coins) (via (forget)) (via (forget)))))
(= (invalid 0) (some (probe (tokens) (via (distinguish)) (via (distinguish)))))
(= (missing 0) (some (probe (coins) (via (omit)) (via (omit)))))
(= (compare-at $x $y) (gslt:compare-transform-stages stages $x $y LNil (rounds 0 0 500)))
'''
    discover = work / "compare.metta"
    discover.write_text(setup + '''
!(compare-at (toss) (fixed))
!(compare-at (fixed) (toss))
!(compare-at (toss) (heads))
!(compare-at (heads) (toss))
!(compare-at (one) (two))
!(compare-at (two) (stop))
!(compare-at (two) (two))
!(let (Ok (StageProgram $stage $source $program)) (gslt:compile-probe-stage (coins) LNil)
   (bs:inspect $program "budget=3" (pair (point "Coin" ("Toss")) (point "Side" ("H")))))
!(gslt:compare-transform-stages quotient (a) (b) LNil (rounds 0 0 500))
!(gslt:compare-transform-stages invalid (heads) (heads) LNil (rounds 0 0 500))
!(gslt:compare-transform-stages missing (a) (a) LNil (rounds 0 0 500))
''')
    (proof, back, left, right, looping, extra, diagonal, pending,
     image, broken, omitted) = run(cetta, discover).splitlines()[1:]
    # Before can move, After cannot. Both images are terminal. The
    # reverse map splits one behavior class, even in a reflexive query.
    assert image.startswith("(found ") and '(by-head ' in image and '(head "H" 0)' in image and '(head "T" 0)' in image, image
    assert broken == omitted == "(not-yet 1)", (broken, omitted)
    assert left == right == extra == "(not-yet 1)" and pending == "pending", (left, right, extra, pending)
    assert diagonal.endswith("(bisimulation ()))"), diagonal
    turn = '(pair (point "Side" ("T")) (point "Side" ("H")))'
    assert turn in proof and '(pair (point "Side" ("H")) (point "Side" ("T")))' in back, (proof, back)
    assert '(head "Middle" 1)' in looping and looping.count("(head ") == 3, looping
    refuses_calls(cetta, work / "bisimulation-call.metta", setup,
                  "(gslt:check-transform-behavior stages (toss) (fixed) $record LNil 1000)", proof, '("Toss")')
    replay = work / "replay.metta"
    replay.write_text(setup + f'''
!(gslt:check-transform-behavior stages (toss) (fixed) {proof} LNil 1000)
!(gslt:check-transform-behavior stages (fixed) (toss) {back} LNil 1000)
!(gslt:check-transform-behavior stages (one) (two) {looping} LNil 1000)
!(gslt:check-transform-behavior stages (two) (two) {diagonal} LNil 1000)
!(gslt:check-transform-behavior quotient (a) (b) {image} LNil 1000)
!(gslt:check-transform-behavior stages (toss) (fixed) {proof.replace(turn, "")} LNil 1000)
!(gslt:check-transform-behavior stages (toss) (fixed) {proof.replace("probe-at 0", "probe-at 3")} LNil 1000)
!(gslt:check-transform-behavior stages (fixed) (toss) {proof} LNil 1000)
!(gslt:check-transform-behavior stages (toss) (fixed) {proof} LNil (work 1000 (internal equational)))
''')
    *passed, incomplete, unlisted, swapped, reading = run(cetta, replay).splitlines()[1:]
    assert passed == ["(Ok)"] * 5, passed
    assert incomplete.startswith('(gslt:invalid "a move has no matching reply"'), incomplete
    assert unlisted.startswith('(gslt:invalid "the probe is absent'), unlisted
    assert swapped.startswith('(gslt:invalid "the comparison belongs'), swapped
    assert reading.startswith('(gslt:invalid "the probe and receiver use different'), reading
    print("Bisimulation replay checked both directions, sort-changing moves, cycles and incomplete observations.")
    check_growing(cetta, work, here)
    check_indexed(cetta, work, here)
    check_separation(cetta, work, here)
    check_applied_sides(cetta, work, here)
    check_result_parameters(cetta, work, here)


def check_applied_sides(cetta, work, here):
    """A side ?p[x] can have any constructor. It must not hide a path or a move."""
    script = work / "applied-sides.metta"
    script.write_text(f'''!(import! &self {json.dumps(str(here.parents[1] / "lib/tcalc_gslt_behavior.metta"))})
(= (m $t) (stage {json.dumps(str(here / "applied_sides.module"))} $t))
''' + r'''
(= (alone $t) (probe (m $t) (via) (via)))
(= (each $t 0) (some (alone $t)))
(= (term $t $x) (at (m $t) "Proc" $x))
(= (opened $t) (term $t ("Open" (y. ("Zero")) ("N"))))
(= (apart $t $x) (gslt:separate-transform-stage (opened $t) (term $t $x) (alone $t) LNil 60000))
(= (verify-at $t $x $keys) (gslt:check-transform-separation (opened $t) (term $t $x) (alone $t) (closed $keys) LNil 60000))
(= (path $t $x $y) (gslt:probe-transform-stage (term $t $x) (term $t $y) (alone $t) LNil 60000))
(= (compare $t) (gslt:compare-transform-stages (with-argument each $t) (term $t ("Zero")) (term $t ("One")) LNil (rounds 0 0 4000)))
!(apart "Opens" ("Zero"))
!(path "Opens" ("Open" (y. ("Zero")) ("N")) ("Zero"))
!(verify-at "Opens" ("Zero") ((head "Open" 2)))
!(verify-at "Opens" ("Zero") ((head invoke 2) (head "Open" 2)))
!(apart "Equal" ("Zero"))
!(path "Equal" ("Zero") ("One"))
!(verify-at "Equal" ("One") ((head invoke 2) (head "Open" 2)))
!(compare "Equal")
!(apart "Wrapped" ("Zero"))
!(verify-at "Wrapped" ("Zero") ((head "Hold" 1) (head "Open" 2)))
!(compare "Wrapped")
''')
    (hidden, found, forged, named, equal, moved, across, differ,
     kept, checked, same) = run(cetta, script).splitlines()[1:]
    assert hidden == equal == "none", (hidden, equal)
    assert found.startswith("(Ok (prove") and '"Go"' in found, found
    assert moved.startswith("(Ok (prove") and '.reverse.0.Beta"' in moved and '"Go"' in moved, moved
    assert all(x.startswith('(gslt:invalid "the proposed invariant') for x in (forged, named, across)), (forged, named, across)
    # Zero equals an opened term that can move, One does not.
    assert differ == "(not-yet 1)", differ
    assert kept == '(closed ((head "Hold" 1) (head "Open" 2)))' and checked == "(stage-path absent)", (kept, checked)
    assert same.startswith("(found ") and "(by-head " in same, same
    print("Rules and equations with an applied parameter as a side leave every constructor possible.")


def check_result_parameters(cetta, work, here):
    """A parameter that only a result names takes every value, and no other."""
    script = work / "result-parameters.metta"
    script.write_text(f'''!(import! &self {json.dumps(str(here.parents[1] / "lib/tcalc_gslt_family.metta"))})
!(import! &self {json.dumps(str(here.parents[1] / "lib/tcalc_gslt_behavior.metta"))})
(= (m $t) (stage {json.dumps(str(here / "result_parameters.module"))} $t))
''' + r'''
(= (alone $t) (probe (m $t) (via) (via)))
(= (each $t 0) (some (alone $t)))
(= (term $t $x) (at (m $t) "Proc" $x))
(= (path $t $x $y) (gslt:probe-transform-stage (term $t $x) (term $t $y) (alone $t) LNil 60000))
(= (can $t $x $y) (gslt:observe-transform-modal declared (term $t $x) (dia (is (point "Proc" $y))) LNil 24000))
(= (must $t $x $y) (gslt:observe-transform-modal declared (term $t $x) (box (is (point "Proc" $y))) LNil 24000))
(= (compare $t $x $y) (gslt:compare-transform-stages (with-argument each $t) (term $t $x) (term $t $y) LNil (rounds 0 0 8000)))
(= (claim $t $x $y $why) (gslt:check-transform-behavior (with-argument each $t) (term $t $x) (term $t $y)
     (found (probe-at 0 8000) (behavior (term $t $x) (term $t $y)) (alone $t) $why) LNil 60000))
!(path "Guess" ("Hold" ("Zero")) ("One"))
!(path "Guess" ("Hold" ("Zero")) ("Send" ((Free "Name") "z")))
!(path "Guess" ("Run" ("Zero")) ("One"))
!(can "Guess" ("Hold" ("Zero")) ("Send" ("M")))
!(must "Guess" ("Hold" ("Zero")) ("Send" ("N")))
!(compare "Guess" ("Hold" ("Zero")) ("Run" ("Zero")))
!(claim "Guess" ("Hold" ("Zero")) ("Run" ("Zero"))
   (bisimulation ((pair (point "Proc" ("Send" ((Free "Name") "n"))) (point "Proc" ("Send" ("N"))))
                  (pair (point "Proc" ("Hold" ("Zero"))) (point "Proc" ("Run" ("Zero")))))))
!(path "Never" ("Hold" ("Zero")) ("One"))
!(compare "Never" ("Hold" ("Zero")) ("Run" ("Zero")))
!(claim "Never" ("Hold" ("Zero")) ("Run" ("Zero")) (by-head (((head "Run" 1) (head "Hold" 1)))))
!(path "Empty" ("Zero") ("One"))
!(path "Empty" ("Of" ((Free "Void") "v")) ("One"))
!(path "Empty" ("Zero") ("Of" ((Free "Void") "v")))
!(path "Implicit" ("Zero") ("Hold" ("Both" ("One") ("Send" ("M")))))
!(path "Equal" ("Zero") ("Both" ("Send" ("M")) ("Send" ("M"))))
!(path "Equal" ("Zero") ("Both" ("Send" ("M")) ("Send" ("N"))))
!(path "Function" ("Zero") ("New" (x. ("Both" ("Send" x) ("One")))))
!(path "Constant" ("Zero") ("New" (x. ("One"))))
!(path "Constant" ("Zero") ("New" (x. ("Send" x))))
!(path "Closed" ("Zero") ("New" (x. ("One"))))
!(path "Closed" ("Zero") ("New" (x. ("Send" x))))
''')
    (chosen, named, stuck, can, must, differ, points, never, unlike, heads, empty, given, supplied,
     implicit, twice, unequal, function, constant, scoped, closed, escaped) = run(cetta, script).splitlines()[2:]
    # Inspect the values produced by replay rather than matching a
    # value claimed inside a derivation tree. Include the intermediate
    # M whose final endpoint alone would not reveal the chosen name.
    cases = [
        ("Guess", chosen, '("Send" ("M"))'),
        ("Guess", named, '("Send" ((Free "Name") "z"))'),
        ("Empty", given, '("Of" ((Free "Void") "v"))'),
        ("Empty", supplied, '("Of" ((Free "Void") "v"))'),
        ("Implicit", implicit, '("Hold" ("Both" ("One") ("Send" ("M"))))'),
        ("Equal", twice, '("Both" ("Send" ("M")) ("Send" ("M")))'),
        ("Function", function, '("New" (x. ("Both" ("Send" x) ("One"))))'),
        ("Constant", constant, '("New" (x. ("One")))'),
        ("Constant", scoped, '("New" (x. ("Send" x)))'),
        ("Closed", closed, '("New" (x. ("One")))'),
    ]
    assert '"Take"' in given and '"Give"' in supplied, (given, supplied)
    assert '"input.lambda"' in function and '"input.here"' in scoped, (function, scoped)
    checks = []
    for theory, line, _ in cases:
        assert line.startswith("(Ok (prove") and "(recorded (steps " in line, (theory, line)
        checks.append(f'!(gslt:inspect-stage-path (m "{theory}") {line[4:-1]} LNil 60000)')
    script.write_text(script.read_text().split("!(path ", 1)[0] + "\n".join(checks) + "\n")
    traces = run(cetta, script).splitlines()[2:]
    for (_, _, wanted), trace in zip(cases, traces, strict=True):
        assert trace.startswith('(Ok (path "Proc" ') and wanted in trace, trace
    assert stuck == "(stage-path absent)", stuck
    assert can.startswith("(modal yes ") and must.startswith("(modal no ") and "(counterexample " in must, (can, must)
    assert differ == unlike == "(not-yet 1)", (differ, unlike)
    assert all(x.startswith("(gslt:invalid ") for x in (points, heads)), (points, heads)
    # The closed signature contains no constructor of Void. With no
    # supplied free value its grammar exhausts. The infinite Proc
    # grammar must never turn a cut into that conclusion.
    assert never == empty == "(stage-path absent)", (never, empty)
    assert unequal == escaped == "(stage-path pending)", (unequal, escaped)
    print("Parameters that only a result names take every value of their sort.")


def check_separation(cetta, work, here):
    """An inductive invariant separates endpoints only at its stated stage."""
    prefix = f'''!(import! &self {json.dumps(str(here.parents[1] / "lib/tcalc_gslt_growth.metta"))})
(= (m $t) (stage {json.dumps(str(here / "stage_search.module"))} $t))
''' + '''
(= (s $t $f) (at (m $t) "Term" ($f ("Seed"))))
(= (at-one $t) (probe (m $t) (via) (via)))
(= (apart $t)
  (gslt:separate-transform-stage (s $t "Start") (s $t "Ready") (at-one $t) LNil 100))
(= (verify-at $t $proof)
  (gslt:check-transform-separation (s $t "Start") (s $t "Ready") (at-one $t) $proof LNil 100))
(= (ask $t)
  (gslt:probe-transform-stage (s $t "Start") (s $t "Ready") (at-one $t) LNil 500))
(= (extend-at 0 $stage) (grow "NewEdge"))
(= (start) (at 0 "Term" ("Start" ("Seed"))))
(= (goal) (at 0 "Term" ("Ready" ("Seed"))))
'''
    script = work / "separation.metta"
    script.write_text(prefix + '''
!(apart "Growing")
!(apart "Inspecting")
!(apart "Crosses")
!(ask "Inspecting")
!(ask "Crosses")
!(gslt:search-transform-sequence extend-at (m "Growing") (start) (goal) LNil (rounds 0 0 500))
!(gslt:search-transform-sequence extend-at (m "Growing") (start) (goal) LNil (rounds 1 1 500))
''')
    one, two, crossing, absent, present, first, later = run(cetta, script).splitlines()[1:]
    assert one == '(closed ((head "Start" 1)))', one
    assert two == '(closed ((head "Seed" 0) (head "Start" 1)))', two
    assert crossing == "none" and absent == "(stage-path absent)", (crossing, absent)
    assert present.startswith("(Ok (prove") and '.reverse.0.Exit"' in present, present
    assert first == "(not-yet 1)" and later.startswith("(found (probe-at 1 500)") and '"Choose"' in later, (first, later)
    script.write_text(prefix + f'''
!(verify-at "Growing" {one})
!(verify-at "Growing" {two})
!(verify-at "Inspecting" {two})
!(verify-at "Inspecting" {one})
!(verify-at "Crosses" {one})
!(verify-at "Growing" (closed ((head "Ready" 1) (head "Start" 1))))
!(verify-at "Growing" (closed ((head "Seed" 0))))
!(gslt:check-transform-sequence extend-at (m "Growing") (start) (goal) {later} LNil 1000)
''')
    answers = run(cetta, script).splitlines()[1:]
    refuses_calls(cetta, work / "separation-call.metta", prefix,
                  '(gslt:check-transform-separation (s "Growing" "Start") (s "Growing" "Ready") (at-one "Growing") $record LNil 100)',
                  one, '(head "Start" 1)')
    assert answers[:3] == ["(stage-path absent)"] * 3 and len(answers) == 8, answers
    assert all(x.startswith('(gslt:invalid "the proposed invariant') for x in answers[3:7]), answers
    assert answers[7].startswith("(Ok (prove"), answers
    print("A local exclusion over an infinite graph survives replay and leaves later growth open.")


def check_indexed(cetta, work, here):
    """The same syntax at two indices need not be the same object of the diagram."""
    setup = f'''!(import! &self {json.dumps(str(here.parents[1] / "lib/tcalc_gslt_behavior.metta"))})
(= (m $t) (stage {json.dumps(str(here / "stage_search.module"))} $t))
''' + r'''
(= (index $n) (stage-at $n (m "Growing")))
(= (advance $n $stage)
   (to (index (+ $n 1)) (on ("Start" "Ready" "Begin")
      (interpret (sorts) (operators ("Start" "\"Start\"(\"Box\"(^v.x))")
                                   ("Ready" "\"Start\"(\"Box\"(^v.x))")) (judgments)))))
(= (line) (sequence advance (index 0)))
(= (first) (at 0 "Term" ("Start" ("Seed"))))
(= (second) (at 0 "Term" ("Ready" ("Seed"))))
(= (generator $n) (some (arrow (index $n) (advance $n (index $n)))))
(= (from-left) (at (index 0) "Term" ("Start" ("Seed"))))
(= (from-right) (at (index 0) "Term" ("Ready" ("Seed"))))
(= (all-arrows) (diagram generator))
'''
    script = work / "indexed.metta"
    script.write_text(setup + '''
!(gslt:diagram-probe (DiagramProbes generator (index 0) (index 0) LNil) 2)
!(gslt:compare-transform-stages (line) (first) (second) LNil (rounds 0 0 500))
!(gslt:compare-transform-stages (line) (first) (second) LNil (rounds 1 1 500))
!(gslt:compare-transform-stages (all-arrows) (from-left) (from-right) LNil (rounds 4 4 500))
!(gslt:search-transform-sequence advance (index 0) (first) (second) LNil (rounds 1 1 300))
''')
    different, early, later, diagram, path = run(cetta, script).splitlines()[1:]
    assert different == "none" and early == "(not-yet 1)" and path == "(not-yet 2)", (different, early, path)
    assert later.startswith("(found (probe-at 1 500)") and later.endswith("(bisimulation ()))"), later
    assert later.count("(via (to (stage-at 1 ") == 2, later
    assert diagram == later.replace("probe-at 1 ", "probe-at 4 "), diagram
    changed = later.replace("(stage-at 1 ", "(stage-at 2 ")
    script.write_text(setup + f'''
!(gslt:check-transform-behavior (line) (first) (second) {later} LNil 1000)
!(gslt:check-transform-behavior (all-arrows) (from-left) (from-right) {diagram} LNil 1000)
!(gslt:check-transform-behavior (line) (first) (second) {changed} LNil 1000)
''')
    sequence, listed, changed = run(cetta, script).splitlines()[1:]
    assert sequence == listed == "(Ok)", (sequence, listed)
    assert changed.startswith('(gslt:invalid "the probe is absent'), changed
    print("Sequence and generated routes agree on the first shared behavior and reject a changed index.")


def check_growing(cetta, work, here):
    setup = f'''!(import! &self {json.dumps(str(here.parents[1] / "lib/tcalc_gslt_behavior.metta"))})
(= (m $t) (stage {json.dumps(str(here / "stage_search.module"))} $t))
''' + r'''
(= (s $t $f) (at (m $t) "Term" ($f ("Seed"))))
(= (probes $t 0) (some (probe (m $t) (via) (via))))
(= (compare-at $t $x $y)
   (gslt:compare-transform-stages (with-argument probes $t) (s $t $x) (s $t $y) LNil (rounds 0 0 150)))
(= (dest) (m "Loops"))
(= (into $operators) (to (dest) (on ("Start" "Begin") (interpret (sorts) $operators (judgments)))))
(= (valid) (into (operators ("Start" "\"Begin\"(\"Box\"(^v.x))"))))
(= (valid-alt) (into (operators ("Start" "\"Begin\"(\"Box\"(^w.x))"))))
(= (breaks) (into (operators ("Begin" "\"Ready\"(x)"))))
(= (exposes) (into (operators ("Start" "x"))))
(= (root) (at (m "Growing") "Term" ("Start" ("Box" (lam ^0)))))
(= (to-side) (at (dest) "Term" ("Start" ("Seed"))))
(= (route $move 0) (some (probe (dest) (via $move) (via))))
(= (trial $hop)
   (gslt:compare-transform-stages (with-argument route $hop) (root) (to-side) LNil (rounds 0 0 300)))
(= (image $hop)
   (case (bs:follow (root) (via $hop) LNil "budget=400" 400)
      (((Arrive $program $point) $point) ($other $other))))
'''
    script = work / "infinite.metta"
    script.write_text(setup + '''
!(compare-at "Growing" "Start" "Begin")
!(compare-at "Growing" "Start" "Ready")
!(compare-at "Redundant" "Start" "Begin")
!(compare-at "PayloadChanges" "Start" "Begin")
!(trial (valid))
!(image (valid))
!(image (valid-alt))
!(gslt:alpha-eq (image (valid)) (image (valid-alt)))
!(image (breaks))
!(image (exposes))
!(let (Ok (StageProgram $stage $source $program)) (gslt:compile-probe-stage (m "Growing") LNil)
   (gslt:run-stage-goal $program (outgoing "Term" ("Start" ("Box" (lam ^0)))) "budget=200"))
''')
    proof, miss, redundant, modulo, mapped, image, image_alt, image_alpha, split, unknown, move = run(cetta, script).splitlines()[1:]
    assert miss == "(not-yet 1)", miss
    for hit in [proof, redundant, modulo, mapped]:
        assert "(by-head " in hit and hit.count("(head ") == 3, hit
    assert image == '(point "Term" ("Begin" ("Box" (v. ("Box" (lam ^0))))))', image
    assert image_alt == '(point "Term" ("Begin" ("Box" (w. ("Box" (lam ^0))))))', image_alt
    assert image_alpha == "true", image_alpha
    assert split.startswith('(gslt:invalid "the map splits a behavior class"'), split
    assert unknown.startswith('(gslt:invalid "the image head depends on the payload"'), unknown
    # The outer binder is introduced by Once. The inner binder arrived
    # anonymously from the query and retains that spelling.
    assert '~> ("Start" ("Box" (v. ("Box" (lam ^0)))))' in move and "(outgoing complete" in move, move
    assert '"Once"' in move and "(recorded (steps " in move, move
    check_classes(cetta, script, setup)

    def replay(name, claim):
        return (f'!(gslt:check-transform-behavior (with-argument probes "{name}") (s "{name}" "Start") '
                f'(s "{name}" "Begin") {claim} LNil 500)')

    wrong = proof.replace('(head "Middle" 1)', '')
    extra = proof.replace('(head "Middle" 1)', '(head "Box" 1)')
    repeated = proof.replace('(head "Middle" 1)', '(head "Start" 1)')
    inspect = proof.replace('"Growing"', '"Inspecting"')
    crosses = proof.replace('"Growing"', '"Crosses"')
    script.write_text(setup + "\n".join([
        replay("Growing", proof), replay("Redundant", redundant), replay("PayloadChanges", modulo),
        f'!(gslt:check-transform-behavior (with-argument route (valid)) (root) (to-side) {mapped} LNil 500)',
        replay("Growing", wrong), replay("Growing", extra), replay("Growing", repeated), replay("Inspecting", inspect),
        replay("Crosses", crosses),
    ]) + "\n")
    *passed, dropped, outside, duplicate, conditional, alias = run(cetta, script).splitlines()[1:]
    assert passed == ["(Ok)"] * 4, passed
    assert dropped.startswith('(gslt:invalid "a constructor move has no matching reply"'), dropped
    assert outside.startswith('(gslt:invalid "a constructor is outside'), outside
    assert duplicate.startswith('(gslt:invalid "a block needs distinct constructors"'), duplicate
    for refused in (conditional, alias):
        assert refused.startswith('(gslt:invalid "the constructors do not determine the moves"'), refused
    print("A three-constructor relation covers unbounded binder growth and replays after a typed interpretation.")


def check_classes(cetta, script, setup):
    """Ask whether Start and Begin have the same moves in each theory, up to their heads."""
    # Growing has five rules of its own and the one under Box. Inspecting and
    # Redundant add a rule at Start(Seed), and Crosses an equation between heads.
    # Only the added loop repeats a move that Start already has.
    expected = {"Growing": "6 same", "Loops": "6 same", "Inspecting": "7 inspect",
                "Redundant": "7 same", "PayloadChanges": "6 same", "Crosses": "6 inspect"}
    script.write_text(setup + '''
(= (observe-classes $name)
   (let* (((Ok (StageProgram $stage (Presented $q $lang $named) $pg))
           (gslt:compile-probe-stage (m $name) LNil))
          ((language $n $sorts $ops $eqs $rules) $lang)
          ($a (head "Start" 1)) ($b (head "Begin" 1)))
     (case (heads:project $lang (LCons $a (LCons $b LNil)))
       (((Ok $nodes $table)
         (classes $name (gslt:length $rules)
           (if (bs:related (pair $a $b) (bs:conclusions $nodes $table)) same different)))
        (none (classes $name (gslt:length $rules) inspect))))))
''' + "".join(f'!(observe-classes "{name}")\n' for name in expected))
    assert run(cetta, script).splitlines()[1:] == [f'(classes "{name}" {row})' for name, row in expected.items()]


if __name__ == "__main__":
    main()
