#!/usr/bin/env python3
"""Check cones and maps of filtered presentations by their signature actions."""

import argparse
import json
from pathlib import Path
import re

from check_contextual_gslt import refuses_calls, run
from check_family_observers import run as check_family_observers
from transform_program import trees
from recorded_actions import boxed_bound, empty_path, mapped_copy, sequence


HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary, work = options.cetta.resolve(strict=True), options.work.resolve()
    evaluate = driver(binary, work)
    test_open_diagrams(evaluate)
    test_cones(evaluate)
    test_collection_actions(evaluate)
    test_transport(evaluate)
    test_composition(evaluate)
    test_representatives(evaluate)
    test_family_transport(evaluate)
    test_compatible_observation(evaluate)
    check_family_observers(evaluate)
    test_readings(evaluate)
    test_agreement(evaluate)


def driver(binary, work, extra=""):
    work.mkdir(parents=True, exist_ok=True)

    # Several distinct stages intentionally have the same declarations.
    # Structural changes to an otherwise unused field must be detected.
    signature = work / "Endpoints.module"
    signature.write_text("""Module Endpoints {
  Theory Syntax() {
    Types { Term; }
    Terms {
      Seed . |- "seed" : Term;
      Start . x:Term |- "start" x : Term;
      Begin . x:Term |- "begin" x : Term;
      Ready . x:Term |- "ready" x : Term;
      Box . ^v.f:[Term -> Term] |- "box" f : Term;
    }
    Judgments { outer(Term); inner(Term); }
  }
  Theory Carriers() {
    Types { T; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      U . x:T |- "u" x : T;
      P . x:T, y:T |- "p" x y : T;
      L . ^x.f:[T -> T] |- "l" f : T;
      S . xs:HashSet(T) |- "#{" xs sep(",") "}" : T;
      C . xs:HashBag(T) |- "{" xs sep(",") "}" : T;
    }
  }
  Theory Telescope() {
    Types { Term; }
    Terms {
      Twin . ^f:[Term -> Term -> Term], x:Term |- "twin" f x : Term;
    }
  }
  theory Syntax()
}
""")

    prelude = f'''!(import! &self {json.dumps(str(HERE.parents[1] / "lib/tcalc_gslt_ind.metta"))})
(= (ind-test:r $n) (stage-at $n (stage {json.dumps(str(signature))} "Syntax")))
(= (ind-test:c $n) (stage-at $n (stage {json.dumps(str(signature))} "Carriers")))
(= (ind-test:h $n) (stage-at $n (stage {json.dumps(str(signature))} "Telescope")))
(= (ind-test:d $t) (stage {json.dumps(str(HERE / "stage_search.module"))} $t))
(= (ind-test:t $t) (stage {json.dumps(str(HERE / "theory_maps.module"))} $t))
''' + r'''
(= (ind-test:one $a) (diagram (stages $a) (arrows) (cone $a (routes (word)))))
(= (ind-test:rename $ops) (interpret (sorts) $ops (judgments)))
(= (ind-test:keep) (ind-test:rename (operators)))
(= (ind-test:identify) (ind-test:rename (operators ("Start" "\"Ready\"(x)"))))
(= (ind-test:shape) (diagram (stages (ind-test:r 0)) (arrows (arrow (ind-test:r 0) (to (ind-test:r 0) (ind-test:identify))))))
(= (ind-test:loop $word) (diagram (stages (ind-test:r 0))
  (arrows (arrow (ind-test:r 0) (to (ind-test:r 0) (ind-test:identify)))) (cone (ind-test:r 0) (routes $word))))
(= (ind-test:first) (at (ind-test:r 0) "Term" ("Box" (lam ("Start" ^0)))))
(= (ind-test:last) (at (ind-test:r 0) "Term" ("Box" (lam ("Ready" ^0)))))
(= (ind-test:capture $template) (ind-test:rename (operators ("Start" $template))))
(= (ind-test:under) (ind-test:capture "\"Begin\"(\"Box\"(^a.x))"))
(= (ind-test:alpha) (ind-test:capture "\"Begin\"(\"Box\"(^z.x))"))
(= (ind-test:changed) (ind-test:capture "\"Begin\"(\"Box\"(^z.z))"))
(= (ind-test:arcs $other) (diagram (stages (ind-test:r 0) (ind-test:r 1))
  (arrows (arrow (ind-test:r 0) (to (ind-test:r 1) (ind-test:under))) (arrow (ind-test:r 0) (to (ind-test:r 1) $other)))
  (cone (ind-test:r 1) (routes (word 0) (word)))))
(= (ind-test:neighbor $i) (some (arrow (ind-test:r $i) (to (ind-test:r (+ $i 1)) (ind-test:keep)))))
(= (ind-test:portion) (fragment (stages (ind-test:r 3) (ind-test:r 4)) ind-test:neighbor (indices 3)
  (cone (ind-test:r 5) (routes (word 3 4) (word 4)))))
(= (ind-test:examine $d) (gslt:check-transform-cone $d LNil 6000))
(= (ind-test:mapped $a $b $map) (along (ind-test:one $a) (legs (via (to $b $map))) (ind-test:one $b)))
(= (ind-test:via-first) (ind-test:mapped (ind-test:r 0) (ind-test:r 1) (ind-test:keep)))
(= (ind-test:via-last) (ind-test:mapped (ind-test:r 1) (ind-test:r 2) (ind-test:identify)))
(= (ind-test:direct) (ind-test:mapped (ind-test:r 0) (ind-test:r 2) (ind-test:identify)))
(= (ind-test:bad-leg) (along (ind-test:loop (word 0)) (legs (via (to (ind-test:r 1) (ind-test:keep)))) (ind-test:one (ind-test:r 1))))
(= (ind-test:before) (ind-test:r 0))
(= (ind-test:after) (ind-test:r 1))
(= (ind-test:sender) (diagram (stages (ind-test:r 1) (ind-test:r 2)) (arrows (arrow (ind-test:r 1) (to (ind-test:r 2) (ind-test:keep))))
  (cone (ind-test:r 2) (routes (word 0) (word)))))
(= (ind-test:images $i) (some (arrow (ind-test:r (+ 10 $i)) (to (ind-test:r (+ 11 $i)) (ind-test:identify)))))
(= (ind-test:joint) (along (ind-test:sender) (legs (via (to (ind-test:r 10) (ind-test:keep))) (via (to (ind-test:r 10) (ind-test:identify))))
  (fragment (stages (ind-test:r 10)) ind-test:images (indices))))
(= (ind-test:unused) (interpret (sorts) (operators) (judgments ("outer" "inner"))))
(= (ind-test:paths) (ind-test:mapped (ind-test:d "Left") (ind-test:d "Early") (ind-test:rename (operators ("Start" "\"Begin\"(x)")))))
(= (ind-test:begin) (at (ind-test:d "Left") "Term" ("Box" (lam ("Start" ^0)))))
(= (ind-test:ready) (at (ind-test:d "Left") "Term" ("Box" (lam ("Ready" ^0)))))
(= (ind-test:prepare) (to (ind-test:d "Early") (ind-test:rename (operators ("Start" "\"Begin\"(x)")))))
(= (ind-test:arrive) (to (ind-test:d "Early") (ind-test:keep)))
(= (ind-test:fork) (diagram (stages (ind-test:d "Left") (ind-test:d "Right") (ind-test:d "Early"))
            (arrows (arrow (ind-test:d "Left") (ind-test:prepare)) (arrow (ind-test:d "Right") (ind-test:arrive)))
            (cone (ind-test:d "Early") (routes (word 0) (word 1) (word)))))
(= (ind-test:settled) (at (ind-test:d "Right") "Term" ("Box" (lam ("Ready" ^0)))))
(= (ind-test:extend-fork) (along (ind-test:fork)
  (legs (via (ind-test:prepare) (to (ind-test:d "Joined") (extend "Grow")))
        (via (ind-test:arrive) (to (ind-test:d "Joined") (extend "Grow")))
        (via (to (ind-test:d "Joined") (extend "Grow"))))
  (ind-test:one (ind-test:d "Joined"))))
(= (ind-test:identify-path) (ind-test:mapped (ind-test:d "Left") (ind-test:d "Right") (ind-test:identify)))
(= (ind-test:shrink) (along (ind-test:fork) (legs (via (ind-test:prepare)) (via (ind-test:arrive)) (via)) (ind-test:one (ind-test:d "Early"))))
(= (ind-test:embed) (along (ind-test:one (ind-test:d "Early")) (legs (via)) (ind-test:fork)))

(= (ind-test:pieces 0) none)
(= (ind-test:pieces 1) (some (ind-test:identify-path)))
(= (ind-test:pieces 1) (some (ind-test:one (ind-test:d "Right"))))
(= (ind-test:different $i) (some (ind-test:one (ind-test:d "Left"))))

(= (ind-test:later) (ind-test:mapped (ind-test:d "Early") (ind-test:d "Joined") (extend "Grow")))
(= (ind-test:partial) (along (ind-test:portion)
   (legs (via (to (ind-test:r 9) (ind-test:keep))) (via (to (ind-test:r 9) (ind-test:keep))))
   (ind-test:one (ind-test:r 9))))
(= (ind-test:seed $n) (at (ind-test:r $n) "Term" ("Seed")))

(= (ind-test:typed) (ind-test:mapped (ind-test:t "UnderBinder") (ind-test:t "UnderTargetBinder")
  (interpret (sorts ("Even" "Nat") ("Body" "Scope"))
    (operators ("Zero" "\"Nil\"()") ("Twice" "\"Step\"(\"Step\"(x))") ("Pack" "\"Bind\"(^x.?f[x])"))
    (judgments ("even" "nat") ("packed" "scoped") ("copied" "copyScoped")))))
(= (ind-test:question) (at (ind-test:t "UnderBinder") (copied ("Pack" (lam ("Twice" ("Zero")))))))
(= (ind-test:source) (fragment (stages (ind-test:r 1) (ind-test:r 2)) ind-test:neighbor (indices 1)))
(= (ind-test:offer (stage-at $i $base) $rank)
   (if (== ($i $rank) (1 1))
       (some (via (to (ind-test:r 10) (ind-test:keep))))
       (if (== ($i $rank) (2 0))
           (some (via (to (ind-test:r 10) (ind-test:identify))))
           none)))
(= (ind-test:infinite) (representatives (ind-test:source) ind-test:offer
    (fragment (stages) ind-test:images (indices))))
(= (ind-test:local $name) (at (ind-test:r 1) "Term" ("Box" (lam ($name ^0)))))
(= (ind-test:ask) (between (ind-test:local "Start") (ind-test:local "Ready")))
(= (ind-test:check $rank) (gslt:inspect-transform-family (ind-test:infinite) $rank LNil 10000))
(= (ind-test:merge-at-once $stage $rank)
   (if (== $rank 0) (some (via (to (ind-test:r 10) (ind-test:identify)))) none))
(= (ind-test:chosen) (representatives (ind-test:source) ind-test:merge-at-once
    (fragment (stages) ind-test:images (indices))))
(= (ind-test:joint-goals) (together (ind-test:ask) (between (ind-test:seed 1) (ind-test:seed 2))))
(= (ind-test:wrong-goals) (together (between (ind-test:seed 1) (ind-test:seed 2)) (ind-test:ask)))
(= (ind-test:representative) (supported (ind-test:source)
  (legs (via (to (ind-test:r 10) (ind-test:keep))) (via (to (ind-test:r 10) (ind-test:identify))))
  (fragment (stages (ind-test:r 10)) ind-test:images (indices)
    (cone (ind-test:r 11) (routes (word 0))))))
(= (ind-test:post) (supported
  (fragment (stages (ind-test:r 10)) ind-test:images (indices))
  (legs (via (to (ind-test:r 12) (ind-test:identify)))) (ind-test:one (ind-test:r 12))))
(= (ind-test:skip $stage $i) none)
(= (ind-test:without) (representatives (ind-test:source) ind-test:skip
    (fragment (stages) ind-test:images (indices))))
(= (ind-test:typed-supply $stage $i)
   (if (== $i 0)
       (let (along $_ (legs $choice) $target) (ind-test:typed) (some $choice))
       none))
(= (ind-test:typed-family) (representatives
   (diagram (stages (ind-test:t "UnderBinder")) (arrows)) ind-test:typed-supply
   (fragment (stages) (arrows) (indices))))
(= (ind-test:reading (stage-at $i $base)) (if (>= $i 10) equational presentation))
(= (ind-test:unit $work) (work $work (internal (by-stage ind-test:reading))))
(= (ind-test:once) (representatives
    (diagram (stages (ind-test:r 1)) (arrows)) ind-test:merge-at-once
    (fragment (stages) (arrows) (indices))))
(= (ind-test:agree $last)
   (agree-at (diagram (stages (ind-test:r 1)) (arrows))
     (legs (via (to (ind-test:r 10) (ind-test:keep))))
     (legs (via (to (ind-test:r 10) $last)))
     (fragment (stages (ind-test:r 10)) ind-test:images (indices))))
(= (ind-test:options $stage 0) (some (via (to (ind-test:r 10) (ind-test:keep)))))
(= (ind-test:options $stage 0) (some (via (to (ind-test:r 10) (ind-test:identify)))))
(= (ind-test:operator-body $body)
   (ind-test:mapped (ind-test:r 0) (ind-test:r 1)
     (ind-test:rename (operators ("Box" $body)))))
(= (ind-test:eta) (ind-test:operator-body "\"Box\"(^a.?f[a])"))
(= (ind-test:constant) (ind-test:operator-body "\"Box\"(^a.a)"))
(= (ind-test:telescope $op) (ind-test:mapped (ind-test:h 0) (ind-test:h 1) $op))
(= (ind-test:slots $body)
   (gslt:compare-transform-maps (ind-test:telescope (ind-test:keep))
     (ind-test:telescope (ind-test:rename (operators ("Twin" $body)))) LNil 6000))

'''

    def evaluate(label, *commands):
        script = work / f"{label}.metta"
        script.write_text(prelude + extra + "\n".join(f"!{cmd}" for cmd in commands) + "\n")
        lines = run(binary, script).splitlines()
        assert lines[0] == "true" and len(lines) == len(commands) + 1, (label, lines[:7])
        return lines[1:]

    def submit(label, request, record, part):
        refuses_calls(binary, work / f"{label}-call.metta", prelude + extra, request, record, part)

    evaluate.submit = submit
    return evaluate


def test_collection_actions(evaluate):
    """Substitution can change member order and make two members equal."""
    earlier = '(@apply (lam ^0) ("A"))'
    later = '("U" ("B"))'
    terms = [f'(bag {later} {earlier})', f'(bag {earlier} {later})',
             f'(bag ("A") {earlier})', f'(set ("A") {earlier})']
    ordered, swapped, twice, once = evaluate(
        "collection-images",
        *(f'(gslt:normalize-equation-term {x} 0 "budget=60000")' for x in terms),
    )
    assert ordered == swapped == '(Ok (bag ("A") ("U" ("B"))))', (ordered, swapped)
    assert twice == '(Ok (bag ("A") ("A")))' and once == '(Ok (set ("A")))', (twice, once)

    def arrow(i, j, images):
        fields = " ".join(f'("{key}" {json.dumps(value)})' for key, value in images.items())
        return (f"(arrow (ind-test:c {i}) (to (ind-test:c {j}) "
                f"(ind-test:rename (operators {fields}))))")

    def triangle(first, second, direct):
        return ("(gslt:check-transform-cone (diagram (stages (ind-test:c 0) (ind-test:c 1) (ind-test:c 2)) "
                f"(arrows {arrow(0, 1, first)} {arrow(1, 2, second)} {arrow(0, 2, direct)}) "
                "(cone (ind-test:c 2) (routes (word 2) (word 1) (word)))) LNil 60000)")

    first = {"A": '"C"({"A"(), "L"(^z.z)})'}
    second = {"A": '"U"("B"())', "L": '"L"(^w.?f[w])'}
    direct = {"A": '"C"({"L"(^v.v), "U"("B"())})', "L": second["L"]}
    extra = {**direct, "A": '"C"({"L"(^v.v), "U"("B"()), "U"("B"())})'}
    literal = '"C"({"A"()})'
    same, different, dropped = evaluate(
        "collection-triangles",
        triangle(first, second, direct),
        triangle(first, second, extra),
        triangle({"C": '"P"("C"(xs), "C"(xs))'}, {"P": literal}, {"C": literal, "P": literal}),
    )
    collapsed, counted, distinct = evaluate(
        "collection-quotients",
        triangle({"A": '"S"(#{"A"(), "B"()})'}, {"A": '"B"()'}, {"A": '"S"(#{"B"()})'}),
        triangle({"A": '"C"({"A"(), "B"()})'}, {"A": '"B"()'}, {"A": '"C"({"B"(), "B"()})'}),
        triangle({"A": '"C"({"A"(), "B"()})'}, {"A": '"B"()'}, {"A": '"C"({"B"()})'}),
    )
    assert distinct.startswith('(gslt:invalid "the two routes give different syntax actions"'), distinct
    for result in (same, dropped, counted, collapsed):
        assert result.startswith("(Ok (syntax-action "), result
    assert different.startswith('(gslt:invalid "the two routes give different syntax actions"'), different
    print("Substitution preserves bag multiplicity, set equality and collection actions along both routes.")


def test_open_diagrams(evaluate):
    # A missing diagram is an input error, even under a fixed listing.
    results = evaluate("unbound-diagram",
                       "(gslt:check-transform-cone $diagram LNil 1000)",
                       "(gslt:inspect-transform-family (fixed $diagram) 0 LNil 1000)")
    assert all(line.startswith("(gslt:invalid ") for line in results), results


def test_cones(evaluate):
    malformed, missing, repeated, outside, wrong, low = evaluate(
        "formation",
        "(ind-test:examine malformed)",
        "(ind-test:examine (ind-test:loop (word -1)))",
        "(ind-test:examine (diagram (stages (ind-test:r 0) (ind-test:r 0)) (arrows) (cone (ind-test:r 0) (routes (word) (word)))))",
        "(ind-test:examine (diagram (stages (ind-test:r 0)) (arrows) (cone (ind-test:r 1) (routes (word)))))",
        "(ind-test:examine (ind-test:loop (word 3)))",
        "(gslt:check-transform-cone (ind-test:paths) LNil 1)",
    )
    for result in (malformed, missing, repeated, outside, wrong):
        assert result.startswith("(gslt:invalid "), result
    assert low.startswith("(TransportPending "), low

    # A finite set of inspected arrows of the infinite chain has a cone
    # at a later object. The answer records just the inspected indices.
    [partial] = evaluate("fragment", "(ind-test:examine (ind-test:portion))")
    assert partial.startswith("(Ok (syntax-action (fragment (indices 3)) (stage-at 5 "), partial

    [located] = evaluate("discovery", "(gslt:search-transform-cone (ind-test:shape) LNil (rounds 1 1 3000))")
    assert located.startswith("(found (cone ") and "(routes (word 0))" in located, located
    [diagram] = evaluate("diagram", "(ind-test:loop (word 0))")
    evaluate.submit("diagram", "(gslt:check-transform-cone (parse $record) LNil 6000)", diagram, "(word 0)")
    evaluate.submit("cone", "(gslt:check-transform-cone (ind-test:shape) $record LNil 5000)",
                    located, "(word 0)")
    valid, removed = evaluate(
        "discovery-read",
        f"(gslt:check-transform-cone (ind-test:shape) {located} LNil 5000)",
        f"(gslt:check-transform-cone (diagram (stages (ind-test:r 0)) (arrows)) {located} LNil 5000)",
    )
    assert valid.startswith("(Ok (syntax-action finite "), valid
    assert removed.startswith('(gslt:invalid "the route word does not compose'), removed

    # Both legs land at stage 10. Only after one transition do their
    # images commute. The two legs must use the same continuation.
    [joint] = evaluate("joint", "(gslt:search-transform-cone (ind-test:joint) LNil (rounds 1 1 3000))")
    assert joint.startswith("(found (cone (stage-at 11 ") and "(routes (word 0))" in joint, joint
    [paired] = evaluate("joint-read", f"(gslt:check-transform-cone (ind-test:joint) {joint} LNil 5000)")
    assert paired.startswith("(Ok (syntax-action (family finite (fragment (indices)))"), paired

    equal, wrong_binder, loop_bad = evaluate(
        "coherence",
        "(ind-test:examine (ind-test:arcs (ind-test:alpha)))",
        "(ind-test:examine (ind-test:arcs (ind-test:changed)))",
        "(ind-test:examine (ind-test:loop (word)))",
    )
    assert equal.startswith("(Ok (syntax-action finite (stage-at 1 "), equal
    for result in (wrong_binder, loop_bad):
        assert result.startswith('(gslt:invalid "the two routes give different syntax actions"'), result

    # A constructor field of binding arity one is sampled under the
    # binder. The identity template preserves its body, unlike ^a.a.
    telescope, kept, discarded = evaluate("abstraction-slots",
        "(ind:formal 1 2)",
        "(gslt:compare-transform-maps (ind-test:via-first) (ind-test:eta) LNil 6000)",
        "(gslt:compare-transform-maps (ind-test:via-first) (ind-test:constant) LNil 6000)")
    assert telescope == "(lam (lam (@apply ^3 ^1 ^0)))", telescope
    assert kept.startswith("(Ok (same-syntax-action "), kept
    assert discarded.startswith('(gslt:invalid "the maps have different actions'), discarded

    exact, reversed_parameters = evaluate("telescope-order",
        r'(ind-test:slots "\"Twin\"(^a.^b.?f[a,b],x)")',
        r'(ind-test:slots "\"Twin\"(^a.^b.?f[b,a],x)")')
    assert exact.startswith("(Ok (same-syntax-action "), exact
    assert reversed_parameters.startswith('(gslt:invalid "the maps have different actions'), reversed_parameters

    # The self-map is idempotent. Its leg must coequalize the loop
    # with the identity, even though the stages have identical names.
    [merged] = evaluate("collapse", "(gslt:search-transform-image (ind-test:loop (word 0)) (ind-test:first) (ind-test:last) LNil (rounds 0 0 4000))")
    assert merged.startswith("(found ") and empty_path(merged), merged
    assert merged.count('("Ready" ^0)') == 3, merged
    [checked] = evaluate("collapse-read", f"(gslt:check-transform-image (ind-test:loop (word 0)) (ind-test:first) (ind-test:last) {merged} LNil 5000)")
    assert checked.startswith('(Ok (prove "Term"'), checked

    same, wrong_middle, hidden, different_judgment = evaluate(
        "maps",
        "(gslt:compare-transform-maps (then-map (ind-test:via-first) (ind-test:via-last)) (ind-test:direct) LNil 6000)",
        "(ind-test:examine (then-map (ind-test:via-last) (ind-test:via-first)))",
        "(ind-test:examine (then-map (ind-test:bad-leg) (ind-test:via-last)))",
        "(gslt:compare-transform-maps (ind-test:mapped (ind-test:before) (ind-test:after) (ind-test:keep)) "
        "(ind-test:mapped (ind-test:before) (ind-test:after) (ind-test:unused)) LNil 6000)",
    )
    assert same.startswith("(Ok (same-syntax-action (composite "), same
    assert wrong_middle.startswith('(gslt:invalid "the maps name different intermediate diagrams"'), wrong_middle
    # The last map would identify the two disagreeing images of the first.
    assert hidden.startswith('(gslt:invalid "the two routes give different syntax actions"'), hidden
    assert different_judgment.startswith('(gslt:invalid "the maps have different actions'), different_judgment

    # One source contraction becomes two target contractions under a binder.
    [path] = evaluate("path", "(gslt:search-transform-image (ind-test:paths) (ind-test:begin) (ind-test:ready) LNil (rounds 0 0 5000))")
    assert sequence(path, "Beneath", "Open", "stage.enter", "stage.move", "Beneath", "Arrive") == 1, path
    checked, wrong = evaluate(
        "path-read",
        f"(gslt:check-transform-image (ind-test:paths) (ind-test:begin) (ind-test:ready) {path} LNil 7000)",
        f"(gslt:check-transform-image (ind-test:paths) (ind-test:ready) (ind-test:begin) {path} LNil 7000)",
    )
    assert checked.startswith('(Ok (prove "Term"'), checked
    assert wrong.startswith('(gslt:invalid "the receipt belongs to different endpoints"'), wrong

    # A checked call with repeated parents, changed sorts and judgment
    # heads, and a constructor realized by a two-step operator template.
    [proof] = evaluate("typed", "(gslt:derive-transform-image (ind-test:typed) (ind-test:question) LNil (rounds 0 0 15000))")
    assert proof.startswith("(found "), proof
    mapped_copy(proof)
    evaluate.submit("image", "(gslt:check-transform-image (ind-test:paths) (ind-test:begin) (ind-test:ready) "
                    "$record LNil 7000)", path, '("Start" ^0)')
    evaluate.submit("typed", "(gslt:check-transform-image-derivation (ind-test:typed) (ind-test:question) "
                    "$record LNil 20000)", proof, '("Nil")')
    [read] = evaluate("typed-read", f"(gslt:check-transform-image-derivation (ind-test:typed) (ind-test:question) {proof} LNil 20000)")
    assert read.startswith("(Ok (copyScoped "), read
    print("Filtered syntax actions, a finite fragment, an idempotent identification and mapped proofs replayed.")


def test_transport(evaluate):
    path, typed = evaluate(
        "origins",
        '(gslt:search-transform-image (ind-test:one (ind-test:d "Left")) '
        '(ind-test:begin) (ind-test:ready) LNil (rounds 0 0 5000))',
        '(gslt:derive-transform-image (ind-test:one (ind-test:t "UnderBinder")) '
        '(ind-test:question) LNil (rounds 0 0 10000))',
    )
    assert sequence(path, "Beneath", "Prepare") == 1, path
    assert ('("proof:CopyPack" ("proof:PackTwice" ("proof:EvenZero")) '
            '("proof:PackTwice" ("proof:EvenZero")))') in typed, typed
    local = path[path.index("(prove "):-1]
    between = "(between (ind-test:begin) (ind-test:ready))"
    mapped, copied, collapsed = evaluate(
        "carry",
        f"(gslt:transport-transform-image (ind-test:paths) {path} LNil 10000)",
        f"(gslt:transport-transform-image (ind-test:typed) {typed} LNil 20000)",
        f"(gslt:transport-transform-at (ind-test:identify-path) {between} {local} LNil 10000)",
    )
    assert all(x.startswith("(found ") for x in (mapped, copied, collapsed)), (mapped, copied, collapsed)
    assert sequence(mapped, "Beneath", "Open", "stage.enter", "stage.move", "Beneath", "Arrive") == 1, mapped
    mapped_copy(copied)
    assert empty_path(collapsed), collapsed

    evaluate.submit("carried-path", "(gslt:transport-transform-image (ind-test:paths) $record LNil 10000)",
                    path, '("Start" ^0)')
    evaluate.submit("carried-proof", f"(gslt:transport-transform-at (ind-test:identify-path) {between} $record LNil 10000)",
                    local, '("Start" ^0)')

    # A derivable target cannot rescue a malformed proof sent to the map.
    wrong = typed.replace('"proof:PackTwice"', '"proof:EvenTwice"', 1)
    assert wrong != typed
    other = path.replace("probe-at 0 5000", "probe-at 0 (work 5000 (internal equational))")
    invalid, changed = evaluate(
        "replay-controls",
        f"(gslt:transport-transform-image (ind-test:typed) {wrong} LNil 15000)",
        f"(gslt:transport-transform-image (ind-test:paths) {other} LNil 10000)",
    )
    assert invalid.startswith("(gslt:invalid ") and "does not establish" in invalid, invalid
    assert changed.startswith('(gslt:invalid "the probe and receiver use different'), changed

    # Two incomparable origins first reach Early. Its leg carries that
    # very proof through the sort export and replacement at Joined.
    [branch] = evaluate(
        "branch",
        "(gslt:search-transform-image (ind-test:fork) (ind-test:begin) (ind-test:settled) "
        "LNil (rounds 0 0 6000))",
    )
    assert branch.startswith("(found "), branch
    [moved] = evaluate(
        "extend-branch", f"(gslt:transport-transform-image (ind-test:extend-fork) {branch} LNil 10000)"
    )
    assert moved.startswith("(found ") and '(prove "Value"' in moved and boxed_bound(moved, "Prepared"), moved
    [replayed] = evaluate(
        "replay-extension",
        f"(gslt:check-transform-image (ind-test:extend-fork) (ind-test:begin) (ind-test:settled) {moved} LNil 12000)",
    )
    assert replayed.startswith('(Ok (prove "Value"'), replayed

    # Restricting to the terminal stage and extending back has the same
    # signature action in both directions. The two shapes have 3 and 1 objects.
    back, forth = evaluate(
        "reindex",
        "(gslt:compare-transform-maps (then-map (ind-test:shrink) (ind-test:embed)) (ind-test:fork) LNil 10000)",
        '(gslt:compare-transform-maps (then-map (ind-test:embed) (ind-test:shrink)) '
        '(ind-test:one (ind-test:d "Early")) LNil 10000)',
    )
    assert all(s.startswith("(Ok (same-syntax-action ") for s in (back, forth)), (back, forth)
    early, later = evaluate(
        "families",
        *(f"(gslt:search-transform-family ind-test:pieces {between} LNil (rounds {i} {i} 8000))"
          for i in [0, 1]),
    )
    assert early == "(not-yet 1)" and later.startswith("(found (probe-at 1 8000)"), (early, later)
    evaluate.submit("family", f"(gslt:check-transform-family ind-test:pieces {between} $record LNil 10000)",
                    later, '("Start" ^0)')
    valid, removed = evaluate(
        "family-read",
        f"(gslt:check-transform-family ind-test:pieces {between} {later} LNil 10000)",
        f"(gslt:check-transform-family ind-test:different {between} {later} LNil 10000)",
    )
    assert valid.startswith('(Ok (prove "Term"'), valid
    assert removed.startswith('(gslt:invalid "the probe is absent'), removed
    # Both maps offered at rank 1 are in the listing. Retain the one
    # actually used, including the empty image of a proper source step.
    identity = '(ind-test:one (ind-test:d "Right"))'
    evaluate.submit("carried-family", f"(gslt:transport-transform-family ind-test:pieces {between} $record {identity} "
                    "LNil 22000)", later, '("Start" ^0)')
    moved = transport_family(evaluate, "nonzero", "ind-test:pieces", between, later, identity)
    assert "(probe-at 1 " in moved and "(instance 1 0 (then-map " in moved and empty_path(moved), moved
    [absent] = evaluate("nonzero-unlisted",
        f"(gslt:transport-transform-family ind-test:different {between} {later} {identity} LNil 15000)")
    assert absent.startswith('(gslt:invalid "the probe is absent'), absent
    print("Proof transport, branching diagrams, reindexing and search through effective presentations replayed.")

def transport_family(evaluate, label, listing, question, receipt, after, *, receiving=None):
    [image] = evaluate(f"{label}-push",
        f"(gslt:transport-transform-family {listing} {question} {receipt} {after} LNil 22000)")
    assert image.startswith("(found "), image
    slot = re.compile(r"\(probe-at (\d+) .*?\(instance (\d+) (\d+) ")
    assert slot.search(receipt).groups() == slot.search(image).groups(), (receipt, image)
    [checked] = evaluate(f"{label}-check",
        f"(gslt:check-transform-family (postcompose {listing} {after}) {receiving or question} {image} LNil 24000)")
    assert checked.startswith("(Ok "), checked
    return image


def receiving_proof(witness, caller, expected):
    [record] = trees(witness)
    tag, (kind, scope, assumptions, result), (by, (entry, proof)) = record[-1][-1]
    assert (tag, kind, by, entry) == ("derivation", "sequent", "by", '"proof:Sequent_apply"')
    assert scope == ["context", ["binding", caller, '"Nat"']]
    assert len(assumptions) == 2 and assumptions[1][0].strip('"') == "nat"
    assert result[0].strip('"') == "copyScoped" and result[1][0] == '"Bind"'
    body = result[1][1][1]
    for _ in range(expected):
        assert body[0] == '"Step"', body
        body = body[1]
    assert body == caller
    # The proof repeats a premise under two binders. Both instances
    # must refer to the very same local assumption.
    assert proof[0] == "lam" and proof[1][0] == "lam"
    term = ['"proof:ScopeTerm"', ['"proof:NatStep"', ['"proof:NatStep"', "^0"]]]
    assert proof[1][1] == ['"proof:CopyScope"', term, term], proof


def test_family_transport(evaluate):
    # The body uses a hypothesis from the caller, including at a binder.
    stage = '(ind-test:t "UnderBinder")'
    source = f"(fixed (ind-test:one {stage}))"
    scope = '(context (binding @0 "Even"))'
    given = f'(assumptions (at {stage} {scope} (even @0)))'
    goal = f'(at {stage} {scope} (copied ("Pack" (lam ("Twice" @0)))))'
    question = f"(sequent-at {given} {goal})"
    [proof] = evaluate("caller-source",
        f"(gslt:search-transform-family {source} {question} LNil (rounds 0 0 16000))")
    assert proof.startswith("(found ") and proof.count('"proof:PackTwice"') == 2, proof
    [listing] = evaluate("caller-listing", source)
    evaluate.submit("listing", f"(gslt:check-transform-family (parse $record) {question} {proof} LNil 24000)",
                    listing, '"UnderBinder"')
    moved = transport_family(evaluate, "caller-image", source, question, proof, "(ind-test:typed)")
    receiving_proof(moved, "@0", 2)
    # Inventing a different proof of the same target cannot repair a
    # missing or misplaced citation in the submitted receipt.
    wrong = proof.replace('"proof:PackTwice"', '"proof:EvenTwice"', 1)
    assert proof != wrong
    [bad] = evaluate("caller-incorrect",
        f"(gslt:transport-transform-family {source} {question} {wrong} (ind-test:typed) LNil 22000)")
    assert bad.startswith("(gslt:invalid "), bad

    # The source telescope remains Even. The receiving variable has
    # another name and a derived operation occurs inside its assignment.
    old = '(into (context (binding @4 "Even")) (assign @0 "Even" ("Twice" @4)))'
    new = '(into (context (binding @4 "Nat")) (assign @0 "Even" ("Step" ("Step" @4))))'
    asked, receiving = (question.replace(scope, entry) for entry in (old, new))
    [bound] = evaluate("caller-assigned",
        f"(gslt:search-transform-family {source} {asked} LNil (rounds 0 0 22000))")
    assert bound.startswith("(found "), bound
    sent = transport_family(evaluate, "caller-assigned", source, asked, bound,
                            "(ind-test:typed)", receiving=receiving)
    receiving_proof(sent, "@4", 4)
    [stale] = evaluate("caller-stale",
        f"(gslt:check-transform-family (postcompose {source} (ind-test:typed)) {asked} {sent} LNil 24000)")
    assert stale.startswith('(gslt:invalid "the family answer has a different question"'), stale

    # A path interpretation sends one step to two steps. The question
    # determines which of those observations the map must preserve.
    source = '(fixed (ind-test:one (ind-test:d "Left")))'
    pair = "(ind-test:begin) (ind-test:ready)"
    query = (f"(together (observe declared reach {pair}) (observe declared modulo {pair}) "
             "(observe declared same (ind-test:begin) (ind-test:begin)) "
             "(observe declared conversion (ind-test:begin) (ind-test:begin)))")
    step = f"(observe declared step {pair})"
    full, edge = evaluate("views-source",
        *(f"(gslt:search-transform-family {source} {q} LNil (rounds 0 0 16000))" for q in (query, step)))
    image = transport_family(evaluate, "views-images", source, query, full, "(ind-test:paths)")
    assert "(through-step " in image and image.count("(at-probe ") == 4, image
    assert image.count(' "Open")') == image.count(' "Arrive")') == 2, image
    [pending] = evaluate("views-wrong-shape",
        f"(gslt:transport-transform-family {source} {step} {edge} (ind-test:paths) LNil 22000)")
    assert pending.startswith("(TransportPending proper-step-image "), pending
    print("Selected proofs, repeated parents and the distinction between steps and paths checked.")


def test_compatible_observation(evaluate):
    """The outer context is visible only in the compatible reading."""
    source = '(fixed (ind-test:one (ind-test:d "Left")))'

    def point(head):
        return f'(at (ind-test:d "Left") "Term" ("Next" ("Box" (lam ("{head}" ^0)))))'

    left, right = point("Start"), point("Ready")
    pair = f"{left} {right}"
    query = (f"(together (observe compatible reach {pair}) (observe compatible modulo {pair}) "
             f"(observe compatible same {left} {left}) (observe compatible conversion {right} {right}))")
    step = f"(observe compatible step {pair})"
    full, edge, declared = evaluate("compatible-views",
        *(f"(gslt:search-transform-family {source} {q} LNil (rounds 0 0 16000))"
          for q in (query, step, f"(observe declared step {pair})")))
    assert full.startswith("(found ") and edge.startswith("(found "), (full, edge)
    assert declared == "(not-yet 1)", declared

    # The source rule now takes two moves, each at the same place below
    # Next and the binder. This suffices for both path questions.
    after = "(ind-test:paths)"
    image = transport_family(evaluate, "compatible-paths", source, query, full, after)
    assert image.count("(observed compatible ") == 4, image
    for label in ("Open", "Arrive"):
        assert sequence(image, 'compatible.in."Next".0', "compatible.root", "Beneath", label) == 2, image
    [pending] = evaluate("compatible-split",
        f"(gslt:transport-transform-family {source} {step} {edge} {after} LNil 22000)")
    assert pending.startswith("(TransportPending proper-step-image "), pending

    # Under a change of stage number the selected single firing survives.
    renamed = '(ind-test:mapped (ind-test:d "Left") (stage-at 5 (ind-test:d "Left")) (ind-test:keep))'
    moved = transport_family(evaluate, "compatible-renumbered", source, step, edge, renamed)
    assert "(observed compatible step " in moved and sequence(
        moved, 'compatible.in."Next".0', "compatible.root", "Beneath", "Prepare") == 1, moved


def test_representatives(evaluate):
    # The source support never supplies a cone. At independent ranks
    # (1, 0) the two legs reach 10, where the square still fails. A
    # shared continuation reaches 11 and identifies the open bodies.
    shape, ill_formed, pending, early, later = evaluate(
        "supports",
        "(gslt:search-transform-family (representatives (diagram (stages bad) (arrows)) "
        "ind-test:skip (fragment (stages) (arrows) (indices))) (ind-test:ask) LNil (rounds 0 0 7000))",
        "(gslt:search-transform-family (ind-test:infinite) (together z) LNil (rounds 0 0 7000))",
        "(gslt:search-transform-family (ind-test:without) (ind-test:ask) LNil (rounds 0 0 7000))",
        "(ind-test:check 1)",
        "(ind-test:check 2)",
    )
    assert shape.startswith('(gslt:invalid "expected a stage with a file and theory"'), shape
    assert ill_formed.startswith('(gslt:invalid "expected a path or judgment'), ill_formed
    assert pending == "(not-yet 1)", pending
    assert early.startswith('(gslt:invalid "the two routes give different syntax actions"'), early
    assert later.startswith("(candidate (supported "), later
    assert "(cone (stage-at 11 " in later and "(routes (word 0))" in later, later

    # The middle fragment names 10 only. It has no leg at the first
    # certificate's common stage 11. Composition must use the chosen
    # representatives at 10 and recheck all source squares.
    [composite] = evaluate("supports-composite",
        "(ind-test:examine (then-map (ind-test:representative) (ind-test:post)))")
    assert composite.startswith("(Ok (syntax-action (composite "), composite
    assert "(stage-at 12 " in composite, composite

    [joint] = evaluate("many",
        "(gslt:search-transform-family (ind-test:chosen) (ind-test:joint-goals) LNil (rounds 0 0 5000))")
    assert joint.startswith("(found ") and joint.count("(at-probe ") == 2, joint
    assert joint.count("(instance ") == 1, joint
    changed = joint.replace("(instance 0 0 ", "(instance 0 1 ", 1)
    # Keep the query and the individual proofs, but swap their positions.
    prefix, answers = joint.rsplit("(together (at-probe ", 1)
    first, second = answers[:-2].split(" (at-probe ")
    swapped = f"{prefix}(together (at-probe {second} (at-probe {first}))"
    missing = f"{prefix}(together (at-probe {first}))"
    def replay(receipt):
        return f"(gslt:check-transform-family (ind-test:chosen) (ind-test:joint-goals) {receipt} LNil 8000)"
    read, moved, reorder, short = evaluate(
        "many-replay", replay(joint), replay(changed), replay(swapped), replay(missing))
    assert read.startswith("(Ok (together ") and read.count("(prove ") == 2, read
    assert moved.startswith('(gslt:invalid "the probe is absent'), moved
    # These two representatives have identical hops. The final claim
    # still has to mention the actual endpoints of the selected goal.
    assert reorder.startswith('(gslt:invalid "the path has different endpoints'), reorder
    assert short.startswith('(gslt:invalid "expected one proof per goal'), short
    transferred = transport_family(evaluate, "joint-result", "(ind-test:chosen)",
                                   "(ind-test:joint-goals)", joint, "(ind-test:post)")
    assert transferred.count("(at-probe (probe (stage-at 12 ") == 2, transferred

    question = "(judgment-at (ind-test:question))"
    [typed] = evaluate("supported-judgment",
        f"(gslt:search-transform-family (ind-test:typed-family) {question} LNil (rounds 0 0 15000))")
    assert typed.startswith("(found "), typed
    mapped_copy(typed)
    [read] = evaluate("supported-judgment-replay",
        f"(gslt:check-transform-family (ind-test:typed-family) {question} {typed} LNil 20000)")
    assert read.startswith("(Ok "), read
    print("Independently listed representatives and joint evidence checked.")


def test_readings(evaluate):
    # The observer is determined by stage 10. Only the concrete
    # selection is stored in the receipt. Replay reselects independently.
    [proof] = evaluate("choose",
        "(gslt:search-transform-family (ind-test:once) (ind-test:ask) LNil "
        "(rounds 0 0 (ind-test:unit 5000)))")
    assert proof.startswith("(found (probe-at 0 (work 5000 (internal equational)))"), proof
    read, different = evaluate("choice-read",
        f"(gslt:check-transform-family (ind-test:once) (ind-test:ask) {proof} LNil (ind-test:unit 6000))",
        f"(gslt:check-transform-family (ind-test:once) (ind-test:ask) {proof} LNil 6000)")
    assert read.startswith('(Ok (prove "Term"'), read
    assert different.startswith('(gslt:invalid "the probe and receiver use different'), different
    [arrived] = evaluate("choice-transport",
        '(let (Ok $producer) (ind:plan (ind-test:once) LNil) '
        '(let (some $map) (gslt:stage-probes-at $producer 0) '
        '(gslt:transport-transform-at $map (between (ind-test:seed 1) (ind-test:seed 1)) '
        '(prove "Term" ("Seed") ~>* ("Seed") (recorded (steps (0 "stage.enter") (0 "stage.accept")))) LNil (ind-test:unit 5000))))')
    assert arrived.startswith("(found (probe-at 0 (work 5000 (internal equational)))"), arrived
    print("The stage selects its reading, and replay checks it.")


def test_agreement(evaluate):
    # Two distinct representatives first agree after 10 → 11.
    # Altering even an unused judgment survives that coequalizer.
    alternatives, later = evaluate("agreement",
        "(gslt:length (gslt:tuple-list (collapse (ind:draw ind-test:options "
        "(LCons (ind-test:r 1) (LCons (ind-test:r 2) LNil)) 0 LNil))))",
        "(gslt:search-transform-cone (ind-test:agree (ind-test:identify)) LNil (rounds 1 1 7000))")
    assert alternatives == "4", alternatives
    assert later.startswith("(found (cone (stage-at 11 ") and "(routes (word 0))" in later, later
    valid, changed = evaluate("agreement-replay",
        f"(gslt:check-transform-cone (ind-test:agree (ind-test:identify)) {later} LNil 8000)",
        f"(gslt:check-transform-cone (ind-test:agree (ind-test:unused)) {later} LNil 8000)")
    assert valid.startswith("(Ok (syntax-action (agrees-on "), valid
    assert changed.startswith('(gslt:invalid "the maps have different actions'), changed
    print("Every supported leg and both actions checked after a common continuation.")


def test_composition(evaluate):
    path, part = evaluate(
        "local-inputs",
        '(gslt:search-transform-image (ind-test:one (ind-test:d "Left")) '
        '(ind-test:begin) (ind-test:ready) LNil (rounds 0 0 5000))',
        "(gslt:search-transform-image (ind-test:portion) "
        "(ind-test:seed 3) (ind-test:seed 4) LNil (rounds 0 0 5000))",
    )
    assert path.startswith("(found ") and part.startswith("(found "), (path, part)
    result, missing = evaluate(
        "compose-proof",
        "(gslt:transport-transform-image (then-map (ind-test:paths) (ind-test:later)) "
        f"{path} LNil 10000)",
        f"(gslt:transport-transform-image (ind-test:partial) {part} LNil 10000)",
    )
    assert result.startswith("(found ") and '(prove "Value"' in result, result
    assert sequence(result, "Beneath", "Open", "stage.enter", "stage.move", "Beneath", "Arrive") == 1, result
    assert boxed_bound(result, "Prepared"), result
    # The source fragment has legs for 3 and 4. A proof using stage 5
    # needs a representative there, even when both endpoint images agree.
    assert missing.startswith("(TransportPending representative (stage-at 5 "), missing

if __name__ == "__main__":
    main()
