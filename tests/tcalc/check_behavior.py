#!/usr/bin/env python3
"""Compare strong behavior using complete outgoing moves in both directions."""

import argparse
import json
from pathlib import Path

from check_contextual_gslt import run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("modules", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--lean-output", type=Path,
                        help="output of scripts/CheckConstructorBehavior.lean on this checkout")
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
    assert incomplete.startswith('(gslt:refused "a move has no matching reply"'), incomplete
    assert unlisted.startswith('(gslt:refused "the probe is absent'), unlisted
    assert swapped.startswith('(gslt:refused "the comparison belongs'), swapped
    assert reading.startswith('(gslt:refused "the probe and receiver use different'), reading
    print("Bisimulation replay checked both directions, sort-changing moves, cycles and incomplete observations.")
    check_growing(cetta, work, here, options.lean_output)
    check_indexed(cetta, work, here)
    check_separation(cetta, work, here)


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
    assert present.startswith("(Ok (prove") and '(reverse "Exit"' in present, present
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
    assert answers[:3] == ["(stage-path absent)"] * 3 and len(answers) == 8, answers
    assert all(x.startswith('(gslt:refused "the proposed invariant') for x in answers[3:7]), answers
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
    assert changed.startswith('(gslt:refused "the probe is absent'), changed
    print("Sequence and generated routes agree on the first shared behavior and reject a changed index.")


def check_growing(cetta, work, here, lean_output=None):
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
    assert split.startswith('(gslt:refused "the map splits a behavior class"'), split
    assert unknown.startswith('(gslt:refused "the image head depends on the payload"'), unknown
    assert '~> ("Start" ("Box" (lam ("Box" (lam ^0)))))' in move and "(outgoing complete" in move, move
    if lean_output:
        compare_readings(cetta, script, setup, move, lean_output)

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
    assert dropped.startswith('(gslt:refused "a constructor move has no matching reply"'), dropped
    assert outside.startswith('(gslt:refused "a constructor is outside'), outside
    assert duplicate.startswith('(gslt:refused "a block needs distinct constructors"'), duplicate
    for refused in (conditional, alias):
        assert refused.startswith('(gslt:refused "the constructors do not determine the moves"'), refused
    print("A three-constructor relation covers unbounded binder growth and replays after a typed interpretation.")


def compare_readings(cetta, script, setup, move, lean_output):
    """Compare the two interpreters at the same theories and starting keys."""
    names = ["Growing", "Loops", "Inspecting", "Redundant", "PayloadChanges", "Crosses"]
    expected = [line for line in lean_output.read_text().splitlines() if line.startswith(("classes ", "next "))]
    assert len(expected) == len(names) + 1 and expected[-1].startswith("next "), expected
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
''' + "".join(f'!(observe-classes "{name}")\n' for name in names))
    actual = run(cetta, script).splitlines()[1:]
    wanted = []
    for name, line in zip(names, expected[:-1], strict=True):
        label, theory, count, verdict = line.split()
        assert theory == name and label == "classes", line
        wanted.append(f'(classes "{name}" {count} {verdict})')
    assert wanted == actual, (wanted, actual)
    assert "~> " + expected[-1].removeprefix("next ") + " (witness " in move, move
    print("Lean and CeTTa agree on six authored constructor families and a nested binder step.")


if __name__ == "__main__":
    main()
