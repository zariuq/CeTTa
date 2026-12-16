#!/usr/bin/env python3
"""Check filtered proof positions on authored higher-order Transform programs."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from check_contextual_gslt import run
from check_signature_transfers import _SOURCE, _TARGET
from guest_derivations import display, forms


def checked_diagram(project, work):
    """Use a fresh export so an earlier successful check cannot supply the live answers."""
    project = project.resolve(strict=True)
    with (work / "proof-table-build.log").open("w") as log:
        subprocess.run(["lake", "build", "Mettapedia.Validation.GSLT.TypedProofDiagram",
                        "Mettapedia.Validation.GSLT.TypedProofTransfers",
                        "Mettapedia.Validation.GSLT.TypedProofSeparation"],
                       check=True, cwd=project, stdout=log, stderr=subprocess.STDOUT)
    with tempfile.TemporaryDirectory(dir=work) as folder:
        path = Path(folder) / "diagram.json"
        for check in ("Diagram", "Transfers", "Separation"):
            subprocess.run(["lake", "env", "lean", f"scripts/CheckTypedProof{check}.lean"],
                           check=True, cwd=project, env=dict(os.environ, PROOF_DIAGRAM_OUTPUT=str(path)))
        return json.loads(path.read_text())


def check_diagram(binary, work, library, data):
    """Run Lean's four authored stages through the normal CeTTa reader."""
    stages = []
    for i, contents in enumerate(data["sources"]):
        stage = work / f"Stage{i}.module"
        stage.write_text(contents)
        stages.append(f'(stage {json.dumps(str(stage))} "")')
    a, b, c, d = stages
    definitions = f'''!(import! &self {json.dumps(str(library))})
(= (d:a) {a})
(= (d:b) {b})
(= (d:c) {c})
(= (d:d) {d})
''' + r'''
(= (d:one $x) (diagram (stages $x) (arrows) (cone $x (routes (word)))))
(= (d:leg $x $y $f) (along (d:one $x) (legs (via (to $y $f))) (d:one $y)))
(= (d:map01) (interpret (sorts) (operators ("Pair" "\"View\"(second,first)")) (judgments)))
(= (d:map12) (interpret (sorts) (operators ("View" "\"Keep\"(\"Wrap\"(second),first)"))
   (judgments) (rewrites ("Choose" "Here"))))
(= (d:map02) (interpret (sorts) (operators ("Pair" "\"Keep\"(\"Wrap\"(second),first)"))
   (judgments) (rewrites ("Choose" "Again"))))
(= (d:map23) (interpret (sorts) (operators ("A" "\"C\"()") ("B" "\"C\"()"))
   (judgments) (rewrites ("Again" "Here") ("Here" "Here"))))
(= (d:01) (d:leg (d:a) (d:b) (d:map01)))
(= (d:12) (d:leg (d:b) (d:c) (d:map12)))
(= (d:02) (d:leg (d:a) (d:c) (d:map02)))
(= (d:23) (d:leg (d:c) (d:d) (d:map23)))
(= (d:row $t $x $name) (prove "T" $t ~> $x (witness (rewrite $name (at) $x))))
(= (d:local) ((Free "T") "parameter"))
(= (d:keep $name $x $y) (d:row ("Keep" ("Wrap" $y) $x) $x $name))
(= (d:tables) (tables
  (at (d:a) (d:row ("Pair" ("A") ("B")) ("A") "Choose")
      (scope (sorts "T") (lam (d:row ("Pair" ^0 (d:local)) ^0 "Choose"))))
  (at (d:b) (d:row ("View" ("B") ("A")) ("A") "Choose")
      (scope (sorts "T") (lam (d:row ("View" (d:local) ^0) ^0 "Choose"))))
  (at (d:c) (d:keep "Here" ("A") ("B"))
      (scope (sorts "T") (lam (d:keep "Here" ^0 (d:local))))
      (d:keep "Again" ("A") ("B"))
      (scope (sorts "T") (lam (d:keep "Again" ^0 (d:local)))))
  (at (d:d) (d:keep "Here" ("C") ("C"))
      (scope (sorts "T") (lam (d:keep "Here" ^0 (d:local)))))))
(= (d:slots $x $i $j) (through (legs (at $x $i $j)) (actions)))
(= (d:p) (d:slots (d:a) 0 1))
(= (d:q) (d:slots (d:b) 0 1))
(= (d:r) (d:slots (d:a) 2 3))
(= (d:s) (through (legs (at (d:c) 0 1 0 1)) (actions)))
(= (d:long) (then-map (d:01) (d:12)))
(= (d:via) (then-legs (d:p) (d:q)))
(= (d:ask $m $xs) (gslt:check-transform-event-map $m (d:tables) (actions) $xs LNil 40000))
'''
    queries = [
        "(d:ask (d:01) (d:p))", "(d:ask (d:12) (d:q))", "(d:ask (d:02) (d:r))", "(d:ask (d:23) (d:s))",
        "(d:ask (d:long) (d:via))",
        "(d:ask (then-map (d:long) (d:23)) (then-legs (d:via) (d:s)))",
        "(d:ask (then-map (d:02) (d:23)) (then-legs (d:r) (d:s)))",
        "(d:ask (d:02) (d:p))",
        "(gslt:compare-transform-event-maps (d:long) (d:02) (d:tables) (actions) (d:via) (d:r) LNil 40000)",
        "(gslt:compare-transform-event-maps (then-map (d:long) (d:23)) (then-map (d:02) (d:23)) "
        "(d:tables) (actions) (then-legs (d:via) (d:s)) (then-legs (d:r) (d:s)) LNil 40000)",
    ]
    script = work / "listed-actions.metta"
    script.write_text(definitions + "".join(f"!{q}\n" for q in queries))
    loaded, *answers = run(binary, script).splitlines()
    assert loaded == "true" and len(answers) == len(queries), answers
    def vector(line, index):
        [(ok, (tag, mode, tip, (legs, (at, start, *slots))))] = forms(line)
        assert (ok, tag, mode, legs, at) == ("Ok", "event-cone", "finite", "legs", "at"), line
        assert display(start) == stages[index[0]] and display(tip) == stages[index[1]], line
        return list(map(int, slots))

    endpoints = [(0, 1), (1, 2), (0, 2), (2, 3), (0, 2), (0, 3), (0, 3)]
    vectors = [vector(line, pair) for line, pair in zip(answers[:7], endpoints, strict=True)]
    assert vectors == data["positions"], (vectors, data["positions"])
    assert vectors[2] != vectors[4] and vectors[5] == vectors[6]
    wrong, early, later = answers[7:]
    assert wrong.startswith('(gslt:refused "the receiving position has a different proof"'), wrong
    assert early.startswith('(gslt:refused "the maps choose different proof positions'), early
    assert vector(later, (0, 3)) == vectors[6]
    print("Lean and CeTTa agree on seven proof actions, the failed early comparison and the later merger.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    reference = parser.add_mutually_exclusive_group()
    reference.add_argument("--lean-root", type=Path, help="check the stages and proof actions in Lean")
    reference.add_argument("--lean-output", type=Path,
                           help="PROOF_DIAGRAM_OUTPUT file from CheckTypedProofDiagram.lean")
    args = parser.parse_args()
    binary, work = args.cetta.resolve(strict=True), args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    source, initial = work / "Wider.module", work / "Ordered.module"
    source.write_text(_TARGET)
    initial.write_text(_SOURCE)
    library = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_event_maps.metta"
    if args.lean_root:
        check_diagram(binary, work, library, checked_diagram(args.lean_root, work))
    elif args.lean_output:
        check_diagram(binary, work, library, json.loads(args.lean_output.read_text()))
    setup = f'''!(import! &self {json.dumps(str(library))})
(= (ex:m $i) (stage-at $i (stage {json.dumps(str(source))} "Result")))
(= (ex:root $r) (prove "T" ("Keep" ("A") ("B")) ~> ("B") (witness (rewrite $r (at) ("B")))))
(= (ex:open $r) (scope (sorts "T") (lam (prove "T" ("Keep" ("Scope" (w. ^1)) ^0)
  ~> ^0 (witness (rewrite $r (at) ^0))))))
(= (ex:copy $x $y) (arrow (ex:m $x) (to (ex:m $y) (interpret (sorts) (operators) (judgments)))))
(= (ex:small) (diagram (stages (ex:m 0) (ex:m 1)) (arrows (ex:copy 0 1))
   (cone (ex:m 1) (routes (word 0) (word)))))
(= (ex:data) (tables (at (ex:m 0) (ex:root "Here") (ex:root "Again") (ex:open "Again"))
  (at (ex:m 1) (ex:root "Again") (ex:open "Again") (ex:root "Here"))))
(= (ex:inspect $actions) (gslt:check-transform-event-cone (ex:small) (ex:data) $actions LNil 15000))
'''

    setup += '''
(= (ex:tables) (tables (at (ex:m 0) (ex:root "Again"))
  (at (ex:m 1) (ex:root "Again") (ex:root "Again") (ex:root "Here"))
  (at (ex:m 2) (ex:root "Here") (ex:root "Again"))))
(= (ex:legs) (actions (at 0 0) (at 1 1) (at 2 1 1 0)))
(= (ex:parallel) (arrows (ex:copy 0 1) (ex:copy 0 1) (ex:copy 1 2)))
(= (ex:later) (parallel (ex:m 0) (ex:m 2) (word 0 2) (word 1 2)))
(= (ex:early) (parallel (ex:m 0) (ex:m 1) (word 0) (word 1)))
(= (ex:tip $tail) (cone (ex:m 2) (proved (routes (word 0 2) (word 2) (word))
    (proofs (edits) (edits (use 0 (word) $tail)) (edits)))))
(= (ex:all) (stages (ex:m 0) (ex:m 1) (ex:m 2)))
(= (ex:d $law $ext) (diagram (ex:all) (presented (ex:parallel) (equations $law)) (ex:tip $ext)))
(= (ex:hover $i) (if (== $i 0) (some (ex:later)) none))
(= (ex:arrow $i) (gslt:arrow-at (ex:parallel) $i))
(= (ex:submitted) (fragment (ex:all) (presented ex:arrow (listed ex:hover))
    (indices 0 1 2) (ex:tip (word))))
(= (ex:cone $d) (gslt:check-transform-event-cone $d (ex:tables) (ex:legs) LNil 15000))
'''

    setup += f'''
(= (ex:start) (stage {json.dumps(str(initial))} "Initial"))
(= (ex:turn) (stage {json.dumps(str(initial))} ("Switch" "Initial")))
''' + r'''
(= (ex:direct) (interpret (sorts) (operators ("Pair" "\"Keep\"(\"Wrap\"(second),first)") ("Badge" "\"Scope\"(^w.x)")) (judgments)))
(= (ex:after) (interpret (sorts) (operators ("View" "\"Keep\"(\"Wrap\"(second),first)") ("Badge" "\"Scope\"(^w.x)")) (judgments)))
(= (ex:arc) (diagram (stages (ex:start) (ex:turn) (ex:m 0))
  (arrows (arrow (ex:start) (grow "Switch")) (arrow (ex:turn) (to (ex:m 0) (ex:after)))
          (arrow (ex:start) (to (ex:m 0) (ex:direct))))
  (cone (ex:m 0) (routes (word 0 1) (word 1) (word)))))
(= (ex:base $x $y) (prove "T" ("Pair" $x $y) ~> $x (witness (rewrite "Choose" (at) $x))))
(= (ex:turned $x $y) (prove "T" ("View" $y $x) ~> $x (witness (rewrite "Choose" (at) $x))))
(= (ex:hit $x $y) (prove "T" ("Keep" ("Wrap" $y) $x) ~> $x (witness (rewrite "Here" (at) $x))))
(= (ex:all-rows) (tables
  (at (ex:start) (ex:base ("A") ("B")) (scope (sorts "T") (lam (ex:base ^0 ("Badge" ^0)))))
  (at (ex:turn) (scope (sorts "T") (lam (ex:turned ^0 ("Badge" ^0)))) (ex:turned ("A") ("B")))
  (at (ex:m 0) (ex:hit ("A") ("B")) (scope (sorts "T") (lam (ex:hit ^0 ("Scope" (w. ^1))))))))
'''
    setup += '''
(= (ev:arrow $i) (to (ex:m $i) (interpret (sorts) (operators) (judgments))))
(= (ev:one $i) (diagram (stages (ex:m $i)) (arrows) (cone (ex:m $i) (routes (word)))))
(= (ev:both) (along (ex:small) (legs (via (ev:arrow 2)) (via (ev:arrow 2))) (ev:one 2)))
(= (ev:input) (along (ev:one 0) (legs (via (ev:arrow 1))) (ev:one 1)))
(= (ev:output) (along (ev:one 1) (legs (via (ev:arrow 2))) (ev:one 2)))
(= (ev:composed) (then-map (ev:input) (ev:output)))
(= (ev:rows) (tables (at (ex:m 0) (ex:root "Again"))
  (at (ex:m 1) (ex:root "Again") (ex:root "Again") (ex:root "Here"))
  (at (ex:m 2) (ex:root "Here") (ex:root "Again") (ex:root "Again"))))
(= (ev:send $a $b) (gslt:check-transform-event-map (ev:both) (ev:rows) (actions (at 0 0))
   (legs (at (ex:m 0) $a) (at (ex:m 1) $b 1 0)) LNil 15000))

(= (probe:base) (diagram (stages (ex:m 0)) (arrows) (cone (ex:m 0) (routes (word)))))
(= (probe:before) (at (ex:m 0) (ex:root "Again") (ex:root "Again") (ex:root "Here")))
(= (probe:q $i)
   (if (== $i 0)
     (some (events (probe:base) (tables (probe:before)) (actions)))
     (if (== $i 1)
        (some (events (ex:small) (tables (probe:before) (at (ex:m 1) (ex:root "Here") (ex:root "Again")))
                      (actions (at 0 1 1 0)))) none)))
(= (probe:never $i) none)
(= (probe:points) (together (coincide (source (ex:m 0) 0) (source (ex:m 0) 2))
                              (coincide (target (ex:m 0) 0) (target (ex:m 0) 2))))
(= (probe:events $i) (together (coincide (at (ex:m 0) 0) (at (ex:m 0) $i))))
(= (probe:ask $q $r) (gslt:search-transform-events probe:q $q LNil (rounds $r $r 14000)))
'''

    def issue(case, *commands):
        script = work / (case + ".metta")
        script.write_text(setup + "\n".join("!" + cmd for cmd in commands) + "\n")
        lines = run(binary, script).splitlines()
        assert lines[0] == "true" and len(lines) == len(commands) + 1, (case, lines)
        return lines[1:]

    def positions(answer):
        [(ok, (tag, _, _, legs))] = forms(answer)
        assert (ok, tag, legs[0]) == ("Ok", "event-cone", "legs"), answer
        return [tuple(map(int, row[2:])) for row in legs[1:]]

    # The first two proofs have equal endpoints. Only one uses Again.
    ok, swapped, missing, short, repeated, malformed = issue("positions",
        "(ex:inspect (actions (at 0 2 0 1)))",
        "(ex:inspect (actions (at 0 0 2 1)))",
        "(ex:inspect (actions (at 0 2 0 3)))",
        "(ex:inspect (actions (at 0 2 0)))",
        "(ex:inspect (actions (at 0 2 0 1) (at 0 2 0 1)))",
        "(ex:inspect (actions (at 0 2 0 $invalid)))")
    assert positions(ok) == [(2, 0, 1), (0, 1, 2)]
    for reply, reason in [
        (swapped, "the receiving position has a different proof"),
        (missing, "no such receiving position"),
        (short, "expected one position per event"),
        (repeated, "expected a distinct generator index"),
        (malformed, "proof tables and positions must be ground"),
    ]:
        assert reply.startswith(f'(gslt:refused "{reason}"'), reply

    # An empty interpretation on the same presentation has the same
    # proof action as the empty route, including after reindexing.
    piece = "(diagram (stages (ex:m 0)) (arrows) (cone (ex:m 0) (routes (word))))"
    step = '(observe declared step (at (ex:m 0) "T" ("Keep" ("A") ("B"))) (at (ex:m 0) "T" ("B")))'
    [first] = issue("first",
        f"(gslt:search-transform-family (fixed {piece}) {step} LNil (rounds 0 0 12000))")
    assert first.startswith("(found ") and '(rewrite "Here"' in first, first
    other = first.replace('(rewrite "Here"', '(rewrite "Again"', 1)
    forged = other.replace('(rewrite "Again"', '(rewrite "Missing"', 1)

    def transfer(proof, via, tip):
        target = piece.replace("(ex:m 0)", tip)
        action = f"(along {piece} (legs {via}) {target})"
        return f"(gslt:transport-transform-family (fixed {piece}) {step} {proof} {action} LNil 15000)"

    def identity(tip):
        return f"(via (to {tip} (interpret (sorts) (operators) (judgments))))"

    a, b = "(ex:m 0)", "(ex:m 1)"
    *moved, invalid = issue("identities", transfer(other, "(via)", a),
        transfer(other, identity(a), a), transfer(other, identity(b), b),
        transfer(forged, identity(a), a))
    assert all(r.startswith("(found ") and '(rewrite "Again"' in r and
               '(rewrite "Here"' not in r for r in moved), moved
    assert "(stage-at 1 " in moved[-1]
    assert invalid.startswith("(gslt:refused "), invalid

    # Two distinct positions contain identical derivations. The two
    # arrows agree on terms. They first agree on slots after a merger.
    same, early, late, partial = issue("equations",
        "(gslt:check-transform-cone (ex:d (ex:early) (word 2)) LNil 15000)",
        "(ex:cone (ex:d (ex:early) (word 2)))",
        "(ex:cone (ex:d (ex:later) (word)))",
        "(ex:cone (ex:submitted))")
    assert same.startswith("(Ok (index-cone finite"), same
    assert early.startswith('(gslt:refused "a path equation changes a proof occurrence"'), early
    assert late.startswith("(Ok (event-cone finite"), late
    assert partial.startswith("(Ok (event-cone (fragment "), partial
    assert positions(late) == positions(partial) == [(1,), (1, 1, 0), (0, 1)]

    # A replacement exchanges operands. The next interpretation
    # introduces a binder. Its ^1 still points at the caller.
    [image] = issue("templates",
        "(gslt:check-transform-event-cone (ex:arc) (ex:all-rows) "
        "(actions (at 0 1 0) (at 1 1 0) (at 2 0 1)) LNil 33000)")
    assert positions(image) == [(0, 1), (1, 0), (0, 1)]

    # A morphism between different index diagrams sends two objects
    # to one. Each leg can have the right proof but miss the square.
    square, wrong_slot, wrong_rule, composite = issue("cross",
        "(ev:send 1 1)", "(ev:send 2 1)", "(ev:send 0 1)",
        "(gslt:check-transform-event-map (ev:composed) (ev:rows) (actions) "
        "(legs (at (ex:m 0) 1)) LNil 15000)")
    assert positions(square) == [(1,), (1, 1, 0)]
    assert positions(composite) == [(1,)]
    assert wrong_slot.startswith('(gslt:refused "a generator changes the receiving occurrence"'), wrong_slot
    assert wrong_rule.startswith('(gslt:refused "the receiving position has a different proof"'), wrong_rule

    # Endpoints already coincide. Two copies of Again first coincide
    # at rank one, while Here remains separate in every supplied probe.
    endpoints, before, merged, separate = issue("trials",
        "(probe:ask (probe:points) 0)", "(probe:ask (probe:events 1) 0)",
        "(probe:ask (probe:events 1) 1)", "(probe:ask (probe:events 2) 1)")
    assert endpoints.startswith("(found (probe-at 0 "), endpoints
    assert before == "(not-yet 1)" and separate == "(not-yet 2)", (before, separate)
    assert merged.startswith("(found (probe-at 1 "), merged

    # Change just the proposed image of position zero, leaving the
    # presentation, generating action, observations and budget intact.
    [(found, rank, tests, probe, (tag, kind, tip, (legs, first, last)))] = forms(merged)
    assert first[2:] == ("1", "1", "0"), first
    changed = (*first[:2], "0", *first[3:])
    altered = display((found, rank, tests, probe, (tag, kind, tip, (legs, changed, last))))
    known, unlisted, wrong, forged = issue("reads",
        *(f"(gslt:check-transform-events {listing} (probe:events {i}) {receipt} LNil 15000)"
          for listing, i, receipt in [
              ("probe:q", 1, merged), ("probe:never", 1, merged),
              ("probe:q", 2, merged), ("probe:q", 1, altered)]))
    assert positions(known) == [(1, 1, 0), (0, 1)]
    for reply, reason in [
        (unlisted, "the probe is absent from the supplied listing"),
        (wrong, "the event comparisons differ"),
        (forged, "the event positions changed"),
    ]:
        assert reply.startswith(f'(gslt:refused "{reason}"'), reply
    # A proof and a position are different data. Only a declared arrow can
    # exchange equal copies. The empty route has no such choice.
    # The same explicitly declared syntax action can support several slot maps.
    setup += '''
(= (ev:left $a) (through (legs (at (ex:m 0) $a)) (actions)))
(= (ev:right $a $b) (through (legs (at (ex:m 1) $a $b 0)) (actions)))
(= (ev:seq $a $b $c) (then-legs (ev:left $a) (ev:right $b $c)))
(= (ev:follow $map $plan) (gslt:check-transform-event-map $map (ev:rows) (actions) $plan LNil 15000))
(= (ev:test $a $b $c) (ev:follow (ev:composed) (ev:seq $a $b $c)))
(= (ev:diagram) (diagram (stages (ex:m 1) (ex:m 2)) (arrows (ex:copy 1 2))
    (cone (ex:m 2) (routes (word 0) (word)))))
(= (ev:grow $i) (along (ev:one 0) (legs (via (ev:arrow $i))) (ev:diagram)))
(= (ev:to-two $slot $other) (through (legs (at (ex:m 0) $slot)) (actions (at 0 1 $other 0))))
(= (ev:pair $f $g $x $y)
    (gslt:compare-transform-event-maps $f $g (ev:rows) (actions) $x $y LNil 15000))
(= (ev:agree $i)
    (if (== $i 0)
      (some (compare-events (ev:input) (ev:input) (ev:rows) (actions) (ev:left 0) (ev:left 1)))
      (if (== $i 1)
        (some (compare-events (ev:grow 1) (ev:grow 1) (ev:rows) (actions)
          (ev:to-two 0 1) (ev:to-two 1 1))) none)))
(= (ev:search $n) (gslt:search-transform-events ev:agree same-positions LNil (rounds $n $n 15000)))
(= (ev:frag) (fragment (stages (ex:m 1)) ex:arrow (indices)))
(= (ev:land) (along (ev:one 0) (legs (via (ev:arrow 1)))
   (fragment (stages (ex:m 1)) ex:arrow (indices) (cone (ex:m 2) (routes (word 2))))))
(= (ev:fragment-image) (supported (ev:frag) (legs (via (ev:arrow 2))) (ev:one 2)))
(= (ev:pick $i) (through (legs (at (ex:m 0) $i)) (actions (at 2 2 1 0))))
(= (ev:collapse) (along (ev:one 2) (legs (via (ev:arrow 2))) (ev:one 2)))
(= (ev:join) (through (legs (at (ex:m 2) 0 1 1)) (actions)))
(= (ev:broken $i) (through (legs (at (ex:m 0) $i) (at (ex:m 1) 1 1 0)) (actions)))
(= (ev:hide $i) (gslt:check-transform-event-map (then-map (ev:both) (ev:collapse))
   (ev:rows) (actions (at 0 0)) (then-legs (ev:broken $i) (ev:join)) LNil 15000))
'''
    fixed_slots, swapped, collapsed, empty, missing = issue("slot-units",
        "(ev:follow (ev:one 1) identity)",
        "(ev:follow (ev:one 1) (legs (at (ex:m 1) 1 0 2)))",
        "(ev:follow (ev:one 1) (legs (at (ex:m 1) 0 0 2)))",
        "(ev:follow (along (ev:one 1) (legs (via)) (ev:one 1)) (legs (at (ex:m 1) 0 0 2)))",
        "(ev:follow (along wrong (legs (via)) (ev:one 1)) (ev:left 1))")
    assert positions(fixed_slots) == [(0, 1, 2)]
    for bad in (swapped, collapsed, empty, missing):
        assert bad.startswith("(gslt:refused "), bad

    # The first cone ends outside the receiving fragment. The second map
    # inspects the representative at stage 1, where slot zero still exists.
    landed, composed, square, broken, left, right, unit_l, unit_r = issue("slot-transport",
        "(ev:follow (ev:land) (ev:pick 0))",
        "(ev:follow (then-map (ev:land) (ev:fragment-image)) (then-legs (ev:pick 0) (ev:right 1 2)))",
        "(ev:hide 1)", "(ev:hide 2)",
        "(ev:follow (then-map (ev:composed) (ev:collapse)) (then-legs (ev:seq 0 2 1) (ev:join)))",
        "(ev:follow (then-map (ev:input) (then-map (ev:output) (ev:collapse))) "
        "(then-legs (ev:left 0) (then-legs (ev:right 2 1) (ev:join))))",
        "(ev:follow (then-map (ev:one 0) (ev:input)) (then-legs identity (ev:left 1)))",
        "(ev:follow (then-map (ev:input) (ev:one 1)) (then-legs (ev:left 1) identity))")
    assert positions(landed) == [(2,)] and positions(composed) == [(1,)]
    assert positions(square) == [(1,), (1, 1, 0)]
    assert broken.startswith('(gslt:refused "a generator changes the receiving occurrence"'), broken
    assert left == right and positions(left) == [(1,)]
    assert unit_l == unit_r and positions(unit_l) == [(1,)]

    separate, common, wrong_actions, missed, bad, early, later, unrelated = issue("slot-agreement",
        "(ev:pair (ev:composed) (ev:composed) (ev:seq 0 2 1) (ev:seq 1 2 1))",
        "(ev:pair (ev:grow 1) (ev:grow 2) (ev:to-two 0 1) (ev:to-two 1 1))",
        "(ev:pair (ev:grow 1) (ev:grow 1) (ev:to-two 0 2) (ev:to-two 1 1))",
        "(ev:test 3 1 1)", "(ev:test 2 1 1)",
        "(ev:search 0)", "(ev:search 1)",
        "(gslt:search-transform-events probe:q same-positions LNil (rounds 0 0 14000))")
    assert separate.startswith('(gslt:refused "the maps choose different proof positions'), separate
    assert positions(common) == [(1,)]
    assert wrong_actions.startswith('(gslt:refused "the receiving generator actions differ"'), wrong_actions
    assert missed.startswith('(gslt:refused "no such receiving position"'), missed
    assert bad.startswith('(gslt:refused "the receiving position has a different proof"'), bad
    assert early == unrelated == "(not-yet 1)" and later.startswith("(found (probe-at 1 "), later

    [(tag, rank, tests, probe, (kind, base, tip, (legs, first)))] = forms(later)
    assert first[2:] == ("1",)
    altered = display((tag, rank, tests, probe, (kind, base, tip, (legs, (*first[:2], "2")))))
    original, changed, other = issue("slot-replay",
        *(f"(gslt:check-transform-events {listing} same-positions {claim} LNil 15000)"
          for listing, claim in [("ev:agree", later), ("ev:agree", altered), ("probe:q", later)]))
    assert positions(original) == [(1,)]
    assert changed.startswith('(gslt:refused "the event positions changed"'), changed
    assert other.startswith('(gslt:refused "the probe is absent'), other
    # The target has two different declarations for the same open rule.
    # An explicit choice fixes the declaration for the whole interpretation.
    setup += r'''
(= (ev:map $w) (along (diagram (stages (ex:start)) (arrows) (cone (ex:start) (routes (word))))
   (legs (via (to (ex:m 0) $w))) (ev:one 0)))
(= (ev:b $name $x $y) (prove "T" ("Keep" ("Wrap" $y) $x) ~> $x (witness (rewrite $name (at) $x))))
(= (ev:choose $w $i) (gslt:check-transform-event-map (ev:map $w)
  (tables (at (ex:start) (ex:base ("A") ("B")))
   (at (ex:m 0) (ev:b "Here" ("A") ("B")) (ev:b "Again" ("A") ("B"))))
  (actions) (through (legs (at (ex:start) $i)) (actions)) LNil 15000))
(= (ev:select $name) (ev:select-many (rewrites ("Choose" $name))))
(= (ev:select-many $rules)
   (interpret (sorts) (operators ("Pair" "\"Keep\"(\"Wrap\"(second),first)") ("Badge" "\"Scope\"(^w.x)")) (judgments) $rules))
'''
    here, again, wrong, absent, unknown, repeated, malformed = issue("rule-selection",
        '(ev:choose (ev:select "Here") 0)', '(ev:choose (ev:select "Again") 1)',
        '(ev:choose (ev:select "Again") 0)', '(ev:choose (ev:select "Missing") 0)',
        '(ev:choose (ev:select-many (rewrites ("Missing" "Here"))) 0)',
        '(ev:choose (ev:select-many (rewrites ("Choose" "Here") ("Choose" "Again"))) 0)',
        '(ev:choose (ev:select-many (rewrites ("Choose"))) 0)')
    assert positions(here) == [(0,)] and positions(again) == [(1,)]
    for bad in (wrong, absent, unknown, repeated, malformed):
        assert bad.startswith("(gslt:refused "), bad

    # Both declarations still prove this particular step at A. The second
    # fails on an arbitrary x, so its successful example is insufficient.
    narrow = work / "Restricted.module"
    narrow.write_text(_TARGET.replace('Again . u:T, v:T |- "Keep"(u,v) ~> v;',
                                      'Again . u:T |- "Keep"(u,"A"()) ~> "A"();'))
    setup = setup.replace(json.dumps(str(source)), json.dumps(str(narrow)))
    accepted, too_specific = issue("rule-generality",
        '(ev:choose (ev:select "Here") 0)', '(ev:choose (ev:select "Again") 1)')
    assert positions(accepted) == [(0,)]
    assert too_specific.startswith('(gslt:refused "the selected rewrite does not cover'), too_specific
    print("Proof positions, open templates, composition, commuting squares and eventual agreement checked.")


if __name__ == "__main__":
    main()
