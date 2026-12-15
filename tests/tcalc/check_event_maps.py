#!/usr/bin/env python3
"""Check filtered proof positions on authored higher-order Transform programs."""

import argparse
import json
from pathlib import Path

from check_contextual_gslt import run
from check_signature_transfers import _SOURCE, _TARGET
from guest_derivations import display, forms


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary, work = args.cetta.resolve(strict=True), args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    source, initial = work / "Wider.module", work / "Ordered.module"
    source.write_text(_TARGET)
    initial.write_text(_SOURCE)
    library = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_event_maps.metta"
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
    print("Proof positions, open templates, commuting squares and eventual agreement checked.")


if __name__ == "__main__":
    main()
