#!/usr/bin/env python3
"""Check route equations on finite and effectively listed diagrams."""

import argparse
import json
from pathlib import Path

from check_ind_maps import HERE, driver


EXTRA = r'''
; Two parallel generators between each adjacent pair of stages.
(= (pair:edge $n)
   (let $i (floor-math (/ $n 2))
     (some (arrow (ind-test:r $i) (to (ind-test:r (+ $i 1)) (ind-test:keep))))))
(= (pair:law $n)
   (some (parallel (ind-test:r $n) (ind-test:r (+ $n 1)) (word (* 2 $n)) (word (+ (* 2 $n) 1)))))
(= (pair:typed)
   (let* (((along $_ (legs (via $hop)) $_) (ind-test:typed))
          ($src (ind-test:t "UnderBinder"))
          ($dst (ind-test:t "UnderTargetBinder")))
     (diagram (stages $src $dst)
       (presented (arrows (arrow $src $hop) (arrow $src $hop))
          (equations (parallel $src $dst (word 0) (word 1))))
       (cone $dst (proved (routes (word 0) (word))
         (proofs (edits) (edits (use 0 (word) (word)))))))))
'''


def stage(number):
    return f"(ind-test:r {number})"


def edge(a, b, name="keep"):
    return f'(arrow {stage(a)} (to {stage(b)} (ind-test:{name})))'


def check(shape):
    return f'(gslt:check-transform-cone {shape} LNil 5000)'


def test_parallel(evaluate):
    a, b = stage(0), stage(1)
    arrows = f"(arrows {edge(0, 1)} {edge(0, 1)})"
    laws = f"(equations (parallel {a} {b} (word 0) (word 1)))"
    words = "(routes (word 0) (word))"
    use = "(use 0 (word) (word))"
    cert = f"(cone {b} (proved {words} (proofs (edits) (edits {use}))))"
    plain = f"(diagram (stages {a} {b}) {arrows} (cone {b} {words}))"

    def shape(relations=laws, certificate=""):
        return f"(diagram (stages {a} {b}) (presented {arrows} {relations}) {certificate})"

    action, proved, undeclared, empty = evaluate("parallel",
        check(plain), check(shape(certificate=cert)), check(shape("(equations)", cert)),
        check(shape(certificate=cert.replace(use, ""))))
    assert action.startswith("(Ok (syntax-action finite "), action
    assert proved.startswith("(Ok (index-cone finite "), proved
    assert undeclared.startswith('(gslt:refused "the indicated path equation is undeclared"'), undeclared
    assert empty.startswith('(gslt:refused "the equations do not establish the required route"'), empty
    wrong = f"(equations (parallel {a} {a} (word 0) (word 1)))"
    [end] = evaluate("wrong-endpoint", check(shape(wrong, cert)))
    assert end.startswith('(gslt:refused "both sides must reach the declared endpoint"'), end
    print("Parallel generators with identical actions require a declared equation.")

    # Arbitrary route and proof words are dovetailed. A bounded miss is pending.
    wrong_stage = '(diagram (stages (stage "absent.module" "NotHere")) (arrows))'
    miss, invalid, found = evaluate("route-search",
        f"(gslt:search-transform-cone {shape()} LNil (rounds 0 0 5000))",
        f"(gslt:search-transform-cone {wrong_stage} LNil (rounds 0 0 5000))",
        f"(gslt:search-transform-cone {shape()} LNil (rounds 8 8 5000))")
    assert miss == "(not-yet 1)" and invalid.startswith("(gslt:refused "), (miss, invalid)
    assert found.startswith("(found (cone ") and use in found, found
    valid, removed = evaluate("route-replay",
        f"(gslt:check-transform-cone {shape()} {found} LNil 6000)",
        f'(gslt:check-transform-cone {shape("(equations)")} {found} LNil 6000)')
    assert valid.startswith("(Ok (index-cone finite "), valid
    assert removed.startswith('(gslt:refused "the indicated path equation is undeclared"'), removed
    print("Search found an equation witness and replay checked it against the supplied shape.")


def test_listed(evaluate):
    # The second proof first changes 7 to 6, then 9 to 8. The equations
    # are used inside the words, beneath a prefix and with a suffix.
    first = "(use 4 (word 6) (word 10))"
    second = f"(use 3 (word) (word 9 10)) {first}"
    routes = "(routes (word 6 8 10) (word 9 10))"
    fragment = f"""(fragment (stages {stage(3)} {stage(4)})
      (presented pair:edge (listed pair:law)) (indices 6 7)
      (cone {stage(6)} (proved {routes} (proofs (edits {first}) (edits {second})))))"""
    altered = fragment.replace("(word 9 10)) (use", "(word 8 10)) (use")
    assert altered != fragment
    complete, changed = evaluate("listed", check(fragment), check(altered))
    assert complete.startswith("(Ok (index-cone (fragment (indices 6 7)) (stage-at 6 "), complete
    assert changed.startswith('(gslt:refused "the given path has no such occurrence"'), changed
    print("A named fragment reaches a later stage using both prefix and suffix replacements.")


def test_identification(evaluate):
    a = stage(0)
    arrows = f"(arrows {edge(0, 0, 'identify')})"
    routes = f"(cone {a} (proved (routes (word 0)) (proofs (edits (use 0 (word) (word))))))"

    def shape(w):
        laws = f"(equations (parallel {a} {a} {w} (word 0)))"
        return f"(diagram (stages {a}) (presented {arrows} {laws}) {routes})"

    loop = shape("(word 0 0)")
    ok, wrong = evaluate("idempotent", check(loop), check(shape("(word)")))
    assert ok.startswith("(Ok (index-cone finite "), ok
    assert wrong.startswith('(gslt:refused "the actions disagree on a declared path equation"'), wrong
    [receipt] = evaluate("observed", f"(gslt:search-transform-image {loop} (ind-test:first) "
                         "(ind-test:last) LNil (rounds 0 0 6000))")
    assert receipt.startswith("(found ") and '(witness))' in receipt, receipt
    [verified] = evaluate("observed-replay", f"(gslt:check-transform-image {loop} (ind-test:first) "
                          f"(ind-test:last) {receipt} LNil 7000)")
    assert verified.startswith('(Ok (prove "Term"'), verified
    print("A noninjective action respects idempotence, supports image search, and fails the identity equation.")

def test_observations(evaluate):
    # Reindex a fork to its tip, then embed the tip back into the fork.
    # All observations must use that same receiving presentation.
    maps = "(fixed (then-map (ind-test:shrink) (ind-test:embed)))"
    request = '''(together
        (observe declared reach (ind-test:begin) (ind-test:settled))
        (observe declared behavior (at (ind-test:d "Right") "Term" ("Seed"))
                                   (at (ind-test:d "Left") "Term" ("Goal" ("Seed"))))
        (cover declared presentation (ind-test:d "Right") (points (point "Term" ("Seed")))))'''
    [proof] = evaluate("reindexed-observations",
        f"(gslt:search-transform-family {maps} {request} LNil (rounds 0 0 16000))")
    assert proof.startswith("(found ") and proof.count("(at-probe ") == 3, proof
    assert '(rewrite "Open" (at 0 0)' in proof and '(rewrite "Arrive" (at 0 0)' in proof, proof
    assert '(observed declared behavior ' in proof and '(closed-region declared presentation ' in proof
    [ok] = evaluate("reindexed-replay", f"(gslt:check-transform-family {maps} {request} {proof} LNil 22000)")
    assert ok.startswith("(Ok (together "), ok

    # A noninjective family can identify distinct terms. Its source
    # region is closed because Syntax has no transitions.
    family = "(ind-test:chosen)"
    goals = '''(together (observe declared same (ind-test:local "Start") (ind-test:local "Ready"))
        (cover declared presentation (ind-test:r 1)
          (points (point "Term" ("Box" (lam ("Start" ^0))))
                  (point "Term" ("Box" (lam ("Ready" ^0)))))))'''
    [moved] = evaluate("listed-coverage",
        f"(gslt:search-transform-family {family} {goals} LNil (rounds 0 0 9000))")
    assert moved.startswith("(found ") and moved.count("(at-image ") == 2, moved
    assert '(observed declared same "Term" ("Box" (lam ("Ready" ^0)))' in moved
    checked, wrong = evaluate("listed-coverage-replay",
        f"(gslt:check-transform-family {family} {goals} {moved} LNil 11000)",
        f"(gslt:check-transform-family (ind-test:without) {goals} {moved} LNil 11000)")
    assert checked.startswith("(Ok (together ") and wrong.startswith("(gslt:refused "), (checked, wrong)
    print("A reindexed fork and independently offered representatives replay a joint family of observations.")


def test_open(evaluate):
    stage = '(ind-test:t "OpenRule")'
    single = f"(fixed (ind-test:one {stage}))"
    given = f'(at {stage} (nat ("Zero")))'
    goal = f'(at {stage} (ok ("Zero")))'
    request = f"(sequent-at (assumptions {given}) {goal})"
    source = '(ind-test:t "UnderBinder")'
    target = '(ind-test:t "UnderTargetBinder")'
    left = f'(at {source} (context (binding @0 "Even")) (even @0))'
    right = f'(at {target} (context (binding @0 "Nat")) (nat ("Step" ("Step" @0))))'
    mixed = f"(sequent-at (assumptions {left}) {right})"

    def ask(piece, question):
        return f"(gslt:search-transform-family {piece} {question} LNil (rounds 0 0 16000))"

    def check(piece, question, proof):
        return f"(gslt:check-transform-family {piece} {question} {proof} LNil 20000)"

    found, none, malformed = evaluate("sequent-search",
        ask(single, request), ask(single, f"(judgment-at {goal})"),
        ask(single, f"(sequent-at (assumptions (at {stage} (context (given (x))) (nat @0))) {goal})"))
    assert found.startswith("(found ") and "(assumption " in found, found
    assert none == "(not-yet 1)" and malformed.startswith("(gslt:refused "), (none, malformed)
    [ok] = evaluate("sequent-replay", check(single, request, found))
    assert ok.startswith("(Ok (sequent "), ok
    named = "(fixed (pair:typed))"
    [proof] = evaluate("sequent-maps", ask(named, mixed))
    assert proof.startswith("(found ") and "(assumption " in proof, proof
    assert proof.count("(inference ") == 2, proof
    [checked] = evaluate("sequent-receipt", check(named, mixed, proof))
    assert checked.startswith("(Ok (sequent "), checked
    print("A transported assumption and a two-step derivation replay in one typed receiving context.")

def test_assignment(evaluate):
    # The same two distinct input names can be interpreted by one caller.
    # A direct proof with those two names left distinct remains unavailable.
    stage = '(ind-test:t "OpenRule")'
    family = f"(ind-test:one {stage})"
    source = '(context (binding @0 "Nat") (binding @1 "Nat"))'
    declaration = '(into (context (binding @4 "Nat")) (assign @0 "Nat" @4) (assign @1 "Nat" @4))'

    def request(scope, result="@1"):
        return (f"(sequent-at (assumptions (at {stage} {scope} (nat @0))) "
                f"(at {stage} {scope} (ok {result})))")

    mapped = request(declaration)
    invalid = request(declaration.replace('(assign @1 "Nat" @4)', '(assign @1 "Nat" @5)'), "@0")
    inspect = f"(gslt:inspect-transform-image {family}"
    found, pending, refused = evaluate("assignment",
        f"{inspect} {mapped} LNil 10000)",
        f"(gslt:search-transform-family (fixed {family}) {request(source)} LNil (rounds 0 0 10000))",
        f"{inspect} {invalid} LNil 10000)")
    assert found.startswith("(found ") and '(hypothesis 0 0 (arguments @4)' in found, found
    assert pending == "(not-yet 1)", pending
    assert refused.startswith('(gslt:refused "the assignment does not preserve the sort"'), refused
    assert '(parents 1)' in found
    check = f"(gslt:check-transform-family (fixed {family}) {mapped}"
    changed = found.replace("(parents 1)", "(parents 2)")
    good, bad = evaluate("assignment-replay", f"{check} {found} LNil 14000)", f"{check} {changed} LNil 14000)")
    assert good.startswith("(Ok (sequent ") and bad.startswith("(gslt:refused "), (good, bad)
    print("A noninjective caller assignment is checked even at unused parameters.")


def test_telescope(evaluate):
    path = json.dumps(str(HERE / "judgment_telescopes.module"))
    endpoint = f'(stage {path} "Data")'
    stage = f"(ind-test:one {endpoint})"
    moved = f'(stage {path} ("Relocate" "Data"))'
    growth = f'(along {stage} (legs (via (grow "Relocate"))) (ind-test:one {moved}))'
    source = ('(context (binding @2 "Nat") (binding @4 ("TagValue" @2)) '
              '(binding @9 ("Certificate" @2 @4)))')
    assignment = ('(into (context (binding @2 "Nat")) (assign @0 "Nat" @2) '
                  '(assign @1 ("TagValue" @0) ("OtherTag" @2)) '
                  '(assign @3 ("Certificate" @0 @1) ("Cert" @2 ("OtherTag" @2))))')

    def request(scope, ports):
        return (f"(sequent-at (assumptions (at {endpoint} {scope} (view {ports}))) "
                f"(at {endpoint} {scope} (copied {ports})))")

    first = request(source, "@2 @4 @9")
    second = request(assignment, "@0 @1 @3")
    wrong = second.replace('("Cert" @2 ("OtherTag" @2))', '("Cert" @2 ("Tag" @2))')
    mapped, moved_proof = evaluate("telescope-growth",
        f"""(let (CompiledRoute (TheoryMap $map $js) $a $b)
              (gslt:compile-transform-route {path} "Data" "Relocate" LNil)
              (types (gslt:stage-sort $map ("TagValue" ("Zero")))
                     (gslt:stage-sort $map (Pi "Nat" (lam ("TagValue" ^0))))))""",
        f"(gslt:inspect-transform-image {growth} {first} LNil 18000)")
    assert mapped == '(types ("Payload" ("Origin")) (Pi "Index" (lam ("Payload" ^0))))', mapped
    assert moved_proof.startswith("(found ") and '(binding @4 ("Payload" @2))' in moved_proof, moved_proof
    assert '(parents 1 1)' in moved_proof, moved_proof
    good, bad = evaluate("telescope-substitution",
        f"(gslt:inspect-transform-image {stage} {second} LNil 18000)",
        f"(gslt:inspect-transform-image {stage} {wrong} LNil 18000)")
    assert good.startswith("(found ") and '(parents 1 1)' in good, good
    assert bad.startswith('(gslt:refused "the assignment does not preserve the sort"'), bad
    print("A dependent caller telescope moves through changing sorts, constructors and repeated uses.")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    evaluate = driver(options.cetta.resolve(strict=True), options.work.resolve(), EXTRA)
    test_parallel(evaluate)
    test_listed(evaluate)
    test_identification(evaluate)
    test_observations(evaluate)
    test_open(evaluate)
    test_assignment(evaluate)
    test_telescope(evaluate)


if __name__ == "__main__":
    main()
