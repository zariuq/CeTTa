#!/usr/bin/env python3
"""Check route equations on finite and effectively listed diagrams."""

import argparse
import json
from pathlib import Path

from check_ind_maps import HERE, driver
from recorded_actions import empty_path, sequence
from check_signature_transfers import signature_transfers
from guest_derivations import forms, display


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
; The first presentation has no outgoing step. All later ones admit
; Prepare. A finite piece sees the exact route to its current height.
(= (growing:stage $i)
   (stage-at $i (stage (growing:file) (if (== $i 0) "Before" "After"))))
(= (growing:edge $i)
   (some (arrow (growing:stage $i) (to (growing:stage (+ $i 1)) (ind-test:keep)))))
(= (growing:route $j $i)
   (if (== $i $j) LNil (LCons $j (growing:route (+ 1 $j) $i))))
(= (growing:fragment $i)
   (fragment (stages (growing:stage 0)) growing:edge (indices)
     (cone (growing:stage $i)
       (let $route (gslt:list-to-tuple (growing:route 0 $i)) (routes (cons-atom word $route))))))
(= (growing:offer $i) (some (growing:fragment $i)))
(= (growing:first) (at (growing:stage 0) "Term" ("Start" ("Seed"))))
(= (growing:last) (at (growing:stage 0) "Term" ("Ready" ("Seed"))))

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
    assert undeclared.startswith('(gslt:invalid "the indicated path equation is undeclared"'), undeclared
    assert empty.startswith('(gslt:invalid "the equations do not establish the required route"'), empty
    wrong = f"(equations (parallel {a} {a} (word 0) (word 1)))"
    [end] = evaluate("wrong-endpoint", check(shape(wrong, cert)))
    assert end.startswith('(gslt:invalid "both sides must reach the declared endpoint"'), end
    print("Parallel generators with identical actions require a declared equation.")

    # Arbitrary route and proof words are dovetailed. A bounded miss is pending.
    wrong_stage = '(diagram (stages (stage "absent.module" "NotHere")) (arrows))'
    miss, invalid, found = evaluate("route-search",
        f"(gslt:search-transform-cone {shape()} LNil (rounds 0 0 5000))",
        f"(gslt:search-transform-cone {wrong_stage} LNil (rounds 0 0 5000))",
        f"(gslt:search-transform-cone {shape()} LNil (rounds 8 8 5000))")
    assert miss == "(not-yet 1)" and invalid.startswith("(gslt:invalid "), (miss, invalid)
    assert found.startswith("(found (cone ") and use in found, found
    valid, removed = evaluate("route-replay",
        f"(gslt:check-transform-cone {shape()} {found} LNil 6000)",
        f'(gslt:check-transform-cone {shape("(equations)")} {found} LNil 6000)')
    assert valid.startswith("(Ok (index-cone finite "), valid
    assert removed.startswith('(gslt:invalid "the indicated path equation is undeclared"'), removed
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
    assert changed.startswith('(gslt:invalid "the given path has no such occurrence"'), changed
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
    assert wrong.startswith('(gslt:invalid "the actions disagree on a declared path equation"'), wrong
    [receipt] = evaluate("observed", f"(gslt:search-transform-image {loop} (ind-test:first) "
                         "(ind-test:last) LNil (rounds 0 0 6000))")
    assert receipt.startswith("(found ") and empty_path(receipt), receipt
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
    assert sequence(proof, "stage.once", "Beneath", "Open") == 1, proof
    assert sequence(proof, "stage.move", "Beneath", "Arrive") == 1, proof
    assert '(observed declared behavior ' in proof and '(closed-region declared presentation ' in proof
    [ok] = evaluate("reindexed-replay", f"(gslt:check-transform-family {maps} {request} {proof} LNil 22000)")
    assert ok.startswith("(Ok (together "), ok

    # A noninjective family can identify distinct terms. Its source
    # region is closed because Syntax has no transitions. Pin the two
    # legs and search for the receiving cone. An open supplier may
    # change the legs even when given the same finite receiving shape.
    family = "(ind-test:chosen)"
    target = "(fragment (stages (ind-test:r 10)) (arrows) (indices))"
    leg = "(via (to (ind-test:r 10) (ind-test:identify)))"
    certified = f"(refinements (supported (ind-test:source) (legs {leg} {leg}) {target}))"
    offered = f"(representatives (ind-test:source) ind-test:merge-at-once {target})"
    certified_without = f"(representatives (ind-test:source) ind-test:skip {target})"
    goals = '''(together (observe declared same (ind-test:local "Start") (ind-test:local "Ready"))
        (cover declared presentation (ind-test:r 1)
          (points (point "Term" ("Box" (lam ("Start" ^0))))
                  (point "Term" ("Box" (lam ("Ready" ^0)))))))'''
    offered_result, open_result, moved = evaluate("listed-coverage",
        f"(gslt:search-transform-family {offered} {goals} LNil (rounds 0 0 9000))",
        f"(gslt:search-transform-family {family} {goals} LNil (rounds 0 0 9000))",
        f"(gslt:search-transform-family {certified} {goals} LNil (rounds 0 0 9000))")
    assert open_result == offered_result == "(not-yet 1)", (open_result, offered_result)
    assert moved.startswith("(found ") and moved.count("(at-image ") == 2, moved
    assert '(observed declared same "Term" ("Box" (lam ("Ready" ^0)))' in moved
    checked, uncertified, wrong = evaluate("listed-coverage-replay",
        f"(gslt:check-transform-family {certified} {goals} {moved} LNil 11000)",
        f"(gslt:check-transform-family {family} {goals} {moved} LNil 11000)",
        f"(gslt:check-transform-family {certified_without} {goals} {moved} LNil 11000)")
    assert checked.startswith("(Ok (together ") and uncertified.startswith("(gslt:invalid ") and wrong.startswith("(gslt:invalid "), (checked, uncertified, wrong)
    print("A reindexed fork and independently offered representatives replay a joint family of observations.")


def test_operations(binary, work):
    """Compare the declaration and expression readings at a common target."""
    module = work / "ArgumentOrder.module"
    module.write_text('''Module ArgumentOrder {
  Theory Source() {
    Types { A; B; }
    Terms {
      A0 . |- "a" : A;
      B0 . |- "b" : B;
      K . x:A, y:B |- "k" x y : A;
      Nest . ^body:[A -> A], tag:B |- "nest" body tag : A;
    }
    Rewrites { Project . x:A, y:B |- "K"(x,y) ~> x; }
  }
  Theory Reorder(base:Source) {
    base
    Replacements {
      K => L . y:B, x:A |- "l" y x : A;
      Nest => Under . tag:B, ^body:[A -> A] |- "under" tag body : A;
    }
  }
  Theory Again(base:Reorder) {
    base
    Replacements {
      L => Choose . x:A, y:B |- "choose" x y : A;
      Under => Branch . ^body:[A -> A], tag:B |- "branch" body tag : A;
    }
  }
  theory Reorder(Source())
}''')
    setup = f'(= (order:at $q) (stage {json.dumps(str(module))} $q))\n' + r'''
(= (order:a) (order:at "Source"))
(= (order:b) (order:at ("Reorder" "Source")))
(= (order:c) (order:at ("Again" ("Reorder" "Source"))))
(= (order:grow $from $to $name)
   (along (ind-test:one $from) (legs (via (grow $name))) (ind-test:one $to)))
(= (order:step) (order:grow (order:a) (order:b) "Reorder"))
(= (order:second) (order:grow (order:b) (order:c) "Again"))
(= (order:express $body)
   (ind-test:mapped (order:a) (order:b)
     (ind-test:rename (operators ("K" "\"L\"(y,x)") ("Nest" $body)))))
(= (order:next) (order:express "\"Under\"(tag,^u.?body[u])"))
(= (order:next-alt) (order:express "\"Under\"(tag,^w.?body[w])"))
(= (order:lost) (order:express "\"Under\"(tag,^u.u)"))
(= (order:both)
   (ind-test:mapped (order:a) (order:c)
     (ind-test:rename (operators ("K" "\"Choose\"(x,y)") ("Nest" "\"Branch\"(^v.?body[v],tag)")))))
(= (order:compare $p $q) (gslt:compare-transform-maps $p $q LNil 10000))
(= (order:claim)
   (observe compatible step
     (at (order:a) "A" ("Nest" (lam ("K" ^0 ("B0"))) ("B0")))
     (at (order:a) "A" ("Nest" (lam ^0) ("B0")))))
(= (order:try $p) (gslt:inspect-transform-image $p (order:claim) LNil 10000))
'''
    evaluate = driver(binary, work, setup)
    same, same_alt, wrong, composed = evaluate("permutation",
        "(order:compare (order:step) (order:next))",
        "(order:compare (order:step) (order:next-alt))",
        "(order:compare (order:step) (order:lost))",
        "(order:compare (then-map (order:step) (order:second)) (order:both))")
    assert same.startswith("(Ok (same-syntax-action "), same
    assert same_alt.startswith("(Ok (same-syntax-action "), same_alt
    assert composed.startswith("(Ok (same-syntax-action (composite "), composed
    assert wrong.startswith('(gslt:invalid "the maps have different actions'), wrong
    left, right, right_alt = evaluate("under-parameter",
        "(order:try (order:step))", "(order:try (order:next))", "(order:try (order:next-alt))")
    field = r'compatible.in.\"Under\".1'
    project = f'(2 "{field}") (1 "compatible.arrow") (0 "compatible.root") (0 "Project")'
    for result, expected_term in (
        (left, '("Under" ("B0") (lam ("L" ("B0") ^0)))'),
        (right, '("Under" ("B0") (u. ("L" ("B0") u)))'),
        (right_alt, '("Under" ("B0") (w. ("L" ("B0") w)))'),
    ):
        assert result.startswith("(found ") and project in result, result
        assert expected_term in result, result

    def observed_expr(result):
        start = result.index("(observed ")
        depth = 0
        for i in range(start, len(result)):
            if result[i] == "(":
                depth += 1
            elif result[i] == ")":
                depth -= 1
                if depth == 0:
                    return result[start:i + 1]
        raise AssertionError(result)

    obs_left, obs_right, obs_alt = observed_expr(left), observed_expr(right), observed_expr(right_alt)
    changed = right.replace(field, r'compatible.in.\"Under\".0', 1)
    assert changed != right
    verify = "(gslt:check-transform-family (fixed (order:next)) (order:claim)"
    verify_alt = "(gslt:check-transform-family (fixed (order:next-alt)) (order:claim)"
    eq_lr, eq_ra, checked, checked_alt, refused = evaluate("permutation-readback",
        f"(gslt:alpha-eq {obs_left} {obs_right})",
        f"(gslt:alpha-eq {obs_right} {obs_alt})",
        f"{verify} {right} LNil 12000)",
        f"{verify_alt} {right_alt} LNil 12000)",
        f"{verify} {changed} LNil 12000)")
    assert eq_lr == "true", (eq_lr, obs_left, obs_right)
    assert eq_ra == "true", (eq_ra, obs_right, obs_alt)
    assert checked.startswith("(Ok (observed compatible step "), checked
    assert checked_alt.startswith("(Ok (observed compatible step "), checked_alt
    assert refused.startswith("(gslt:invalid "), refused
    print("Two named permutations and one derived interpretation agree on the operation under its binder.")

def test_members(evaluate):
    module = json.dumps(str(HERE / "collection_replacement.module"))
    base = f'(stage {module} "SingleCarrier")'
    later = f'(stage {module} ("DistinguishCarriers" "SingleCarrier"))'
    extension = '(grow "DistinguishCarriers")'
    carried = f'(along (ind-test:one {base}) (legs (via {extension})) (ind-test:one {later}))'
    cone, symbols = evaluate("member-interpretation", check(carried),
        f'(let (Ok $_ $symbols) (ind:action {base} (via {extension}) LNil "") $symbols)')
    assert cone.startswith("(Ok (syntax-action "), cone
    assert '(packed (HashBag "Item") ("Group" ^0))' in symbols, symbols

    def constructor(action):
        return f'(gslt:interp-stage LNil (LCons ("Group" (Ctor "Group" {action})) LNil) LNil LNil LNil)'

    wrapped = constructor('(members (wrapped (HashBag "Item")))')
    packed = '(packed (HashBag "Item") ("Group" ^0))'

    def action(mapping, operator='(variadic "Group" (HashBag "Item"))'):
        return f'(ind:operator {mapping} {operator} "")'

    def image(n):
        terms = " ".join(f'("Tag{j}")' for j in range(n))
        return f'(gslt:stage-term {wrapped} ("Group" {terms}))'

    renamed = ('(gslt:interp-stage (LCons ("Item" "Value") LNil) '
               '(LCons ("Group" (DerivedTemplate 1 (lam ("Box" (lam ("Out" ^1 ^0)))))) LNil) '
               'LNil LNil LNil)')
    wrong = renamed.replace("DerivedTemplate 1", "DerivedTemplate 2")
    bare, whole, fixed, short, carried, long, bad, unary = evaluate(
        "member-arity", action(constructor("(members bare)")), action(wrapped),
        action(constructor("(gathered bag bare)")), image(0), action(renamed, packed),
        image(7), action(wrong, packed), action(renamed))
    assert bare == '(Ok (variadic "Group" (HashBag "Item")))' and whole == f'(Ok {packed})', (bare, whole)
    assert fixed == unary == '(TransportPending carrier-image "Group")', (fixed, unary)
    assert short == '("Group" ((HashBag "Item")))', short
    assert long == '("Group" ((HashBag "Item") ' + " ".join(f'("Tag{j}")' for j in range(7)) + '))', long
    assert carried == '(Ok (packed (HashBag "Value") ("Box" (lam ("Out" ^1 ^0)))))', carried
    assert "wrong number of operands" in bad, bad
    change = wrapped.replace('gslt:interp-stage LNil', 'gslt:interp-stage (LCons ("Item" "Value") LNil)')
    later, stale, kind, other, one = evaluate("member-sorts",
        action(change.replace('(HashBag "Item")', '(HashBag "Value")')), action(change),
        action(wrapped.replace("HashBag", "HashSet")),
        action(wrapped, '(variadic "Group" (HashBag "Other"))'),
        action(constructor('(byname (LCons "xs" LNil) (LCons "xs" LNil))')))
    assert later == '(Ok (packed (HashBag "Value") ("Group" ^0)))', later
    assert one == fixed, one
    for rejected in (stale, kind, other):
        assert "target collection differs from the mapped member sort" in rejected, rejected
    print("A wrapped collection acts as a single parameter through a subsequent binder.")

def test_growing(evaluate):
    request = "(observe declared step (growing:first) (growing:last))"
    region = ('(cover declared presentation (growing:stage 0) '
              '(points (point "Term" ("Start" ("Seed")))))')

    def at(height, question):
        return f"(gslt:inspect-transform-image (growing:fragment {height}) {question} LNil 10000)"

    def query(last):
        return f"(gslt:search-transform-family (some-stage growing:offer) {request} LNil (rounds 0 {last} 10000))"

    absent, closed, short, beyond, later = evaluate(
        "growing", at(0, request), at(0, region), query(0), query(2), at(2, region))
    assert absent.startswith("(absent-at "), absent
    assert closed.startswith("(found ") and "(closed-region " in closed, closed
    assert short == "(not-yet 1)", short
    assert beyond.startswith("(found ") and sequence(beyond, "Prepare") == 1, beyond
    assert later.startswith('(gslt:invalid "a target successor at this image has no source lift"'), later
    good, stale = evaluate("growing-replay",
        f"(gslt:check-transform-family (some-stage growing:offer) {request} {beyond} LNil 12000)",
        f"(gslt:check-transform-family (fixed (growing:fragment 2)) {region} {closed} LNil 12000)")
    assert good.startswith("(Ok (observed declared step "), good
    assert stale.startswith("(gslt:invalid "), stale
    print("A missing step and closed region at height zero are local. Later growth supplies the step.")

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
    assert found.startswith("(found ") and '(assumptions (nat ("Zero")))' in found, found
    assert '"proof:FromNat"' in found, found
    assert none == "(not-yet 1)" and malformed.startswith("(gslt:invalid "), (none, malformed)
    [ok] = evaluate("sequent-replay", check(single, request, found))
    assert ok.startswith("(Ok (sequent "), ok
    named = "(fixed (pair:typed))"
    [proof] = evaluate("sequent-maps", ask(named, mixed))
    assert proof.startswith("(found ") and '(binding @0 "Nat")' in proof, proof
    assert proof.count('"proof:NatStep"') == 2, proof
    [checked] = evaluate("sequent-receipt", check(named, mixed, proof))
    assert checked.startswith("(Ok (sequent "), checked
    print("A transported assumption and a two-step derivation replay in one typed receiving context.")

def test_refinements(evaluate):
    """Derive one shared support from the problem and find a later witness."""
    def search(listing, query, first=0, last=1):
        return f"(gslt:search-transform-family {listing} {query} LNil (rounds {first} {last} 18000))"

    def replay(listing, query, proof):
        return f"(gslt:check-transform-family {listing} {query} {proof} LNil 24000)"

    generated = "(generated growing:edge)"
    shape = "(fragment (stages (growing:stage 0)) growing:edge (indices))"
    local = f"(some-stage {generated})"
    given = f"(some-stage (refinements {shape}))"
    path = "(between (growing:first) (growing:last))"
    step = "(observe declared step (growing:first) (growing:last))"
    pair = f"(together {path} {step})"
    # The empty word forms a valid cone. It lacks the rule for both questions.
    # A caller that stopped at the first cone would never discover Prepare.
    empty, before, later, whole, explicit = evaluate("generated-support",
        f"(gslt:search-transform-cone {shape} LNil (rounds 0 0 18000))",
        search(local, pair, last=0), search(local, pair, first=1),
        search(local, pair), search(given, pair))
    assert empty.startswith("(found (cone ") and "(routes (word))" in empty, empty
    assert before == "(not-yet 1)" and later == whole == explicit, (before, later)
    assert later.count("(at-probe ") == 2 and sequence(later, "Prepare") == 2, later
    assert "(routes (word 0))" in later, later
    closed = '(cover declared presentation (growing:stage 0) (points (point "Term" ("Start" ("Seed")))))'
    good, unlisted, partial, future, strict, borrowed, promoted = evaluate("generated-replay",
        replay(local, pair, later), replay("(some-stage (generated (arrows)))", pair, later),
        replay(local, path, later), search(generated, closed), search(generated, pair),
        replay(generated, pair, later), search(generated, path))
    assert strict == "(not-yet 2)" and "a proper step requires" in borrowed, (strict, borrowed)
    assert promoted.startswith("(found ") and sequence(promoted, "Prepare") == 1, promoted
    assert good.startswith("(Ok (together "), good
    assert unlisted.startswith("(gslt:invalid ") and partial.startswith("(gslt:invalid "), (unlisted, partial)
    assert future == "(not-yet 2)", future

    # The first point belongs to an assumption. Its stage must be included
    # even when the conclusion only mentions the other stage.
    src, dst = '(ind-test:t "UnderBinder")', '(ind-test:t "UnderTargetBinder")'
    left = f'(at {src} (context (binding @0 "Even")) (even @0))'
    right = f'(at {dst} (context (binding @0 "Nat")) (nat ("Step" ("Step" @0))))'
    goal = f"(sequent-at (assumptions {left}) {right})"
    # The support starts with the conclusion. Reverse its order by asking
    # for the source judgment under its own assumption in the same batch.
    goals = f"(together (sequent-at (assumptions {left}) {left}) {goal})"
    [receipt] = evaluate("generated-sequent",
        f"(let (along $_ (legs (via $hop)) $_) (ind-test:typed) "
        + search(f"(generated (arrows (arrow {src} $hop)))", goals) + ")")
    assert receipt.startswith("(found ") and receipt.count('"proof:Sequent_apply"') == 2 and '"proof:NatStep"' in receipt, receipt
    assert "(routes (word 0) (word))" in receipt, receipt
    [verified] = evaluate("generated-sequent-replay",
        f"(let (along $_ (legs (via $hop)) $_) (ind-test:typed) "
        + replay(f"(generated (arrows (arrow {src} $hop)))", goals, receipt) + ")")
    assert verified.startswith("(Ok (together "), verified
    # Interleaved order and a repeated target force four distinct origins.
    # At the first rank with the three required arrows, no extra coordinates
    # are needed for the shorter routes or the zero-length leg.
    family = "(together " + " ".join(
        f'(between (at (growing:stage {j}) "Term" ("Start" ("Seed"))) '
        f'(at (growing:stage 3) "Term" ("Ready" ("Seed"))))'
        for j in (2, 1, 0)) + ")"
    small, found = evaluate("generated-four-stages",
        search(generated, family, 5, 5), search(generated, family, 6, 6))
    assert small == "(not-yet 6)" and found.startswith("(found "), (small, found)
    assert "(routes (word 2) (word) (word 1 2) (word 0 1 2))" in found, found
    assert found.count("(at-probe ") == 3, found
    ok, skipped = evaluate("generated-four-replay", replay(generated, family, found),
        replay(generated, family, found.replace("(word 0 1 2)", "(word 0 2)", 1)))
    assert ok.startswith("(Ok (together ") and not skipped.startswith("(Ok "), (ok, skipped)
    print("A later cone answered both questions. Replay retained the common routes and open callers.")


def test_indexed_gate(evaluate):
    """The dependent non-table provider is actually used, including under a binder."""
    source = json.dumps(str(HERE.parents[1] / "examples/IndexedGate.module"))

    def stage_at(label, relation, index='("Zero")', reverse=False):
        ty = f'("TagValue" {index})'
        ins, outs = ('"Nat" 0', f'{ty} 1')
        if reverse:
            ins, outs = outs, ins
        provider = f'(relation-step "{relation}" (sorts "Nat" {ty}) (from {ins}) (to {outs}))'
        return f'(stage {source} "{label}" (relations {provider}))'

    a, b = stage_at("Source", "mark"), stage_at("Target", "view")
    before = '("Under" (x. ("Pair" x ("Job"))))'
    after = '("Under" (y. ("Pair" y ("Done"))))'
    request = (f'(together (between (at {a} "Test" {before}) (at {b} "Test" {after})) '
               f'(judgment-at (at {a} (finish ("Job")))))')

    def listing(dest, ports='(ports "port0" "port1")'):
        act = f'(interpret (sorts) (operators) (judgments ("mark" "view" {ports})))'
        return f'(generated (arrows (arrow {a} (to {dest} {act}))))'

    def search(plan):
        return f"(gslt:search-transform-family {plan} {request} LNil (rounds 1 1 18000))"

    plan = listing(b)
    plain, moved = evaluate("indexed-gate", search(listing(b, "")), search(plan))
    for result in (plain, moved):
        assert result.startswith("(found ") and "(routes (word 0) (word))" in result, result
        assert sequence(result, "Inside", "Second", "Call", "provided:view.0") == 1, result
        assert sequence(result, "stage.provider.0.step", "reading.outside",
                        "Wrap", "stage.provider.0.reply") == 1, result
        assert '(by ("proof:Finish" ("Job")))' in result, result
    # A claim of an arbitrary path at the new stage is insufficient.
    [packet] = forms(moved)
    one = display((*packet[:-1], packet[-1][:-1]))
    wrong = moved.replace('(0 "Wrap")', '(0 "Call")', 1)
    assert wrong != moved and one != moved
    good, missing, altered = evaluate("indexed-gate-replay", *(
        f"(gslt:check-transform-family {plan} {request} {item} LNil 24000)"
        for item in (moved, one, wrong)))
    assert good.startswith("(Ok (together ") and "(finish " in good, good
    assert not missing.startswith("(Ok ") and not altered.startswith("(Ok "), (missing, altered)
    for label, receiver in [("wrong-sort", stage_at("Target", "view", '("Succ" ("Zero"))')),
                            ("reversed", stage_at("Target", "view", reverse=True))]:
        # Retain exactly the receiving index and source nominal map, so
        # endpoint membership alone cannot reject the bad implementation.
        bad = request.replace(b, receiver)
        [failed] = evaluate(f"indexed-gate-{label}", search(listing(receiver)).replace(request, bad))
        assert failed == "(not-yet 2)", failed
    print("A dependent step and its judgment ran together. The reversed and misindexed providers failed.")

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
    assert found.startswith("(found ") and '(assumptions (nat @4)) (ok @4)' in found, found
    assert pending == "(not-yet 1)", pending
    assert refused.startswith('(gslt:invalid "the assignment does not preserve the sort"'), refused
    assert '"proof:FromNat"' in found
    check = f"(gslt:check-transform-family (fixed {family}) {mapped}"
    changed = found.replace('"proof:FromNat"', '"proof:NatZero"')
    assert found != changed
    good, bad = evaluate("assignment-replay", f"{check} {found} LNil 14000)", f"{check} {changed} LNil 14000)")
    assert good.startswith("(Ok (sequent ") and bad.startswith("(gslt:invalid "), (good, bad)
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
        f"""(let (CompiledRoute $map $a $b)
              (gslt:compile-transform-route {path} "Data" "Relocate" LNil)
              (types (gslt:stage-sort $map ("TagValue" ("Zero")))
                     (gslt:stage-sort $map (Pi "Nat" (lam ("TagValue" ^0))))))""",
        f"(gslt:inspect-transform-image {growth} {first} LNil 18000)")
    assert mapped == '(types ("Payload" ("Origin")) (Pi "Index" (lam ("Payload" ^0))))', mapped
    assert moved_proof.startswith("(found ") and '(binding @4 ("Payload" @2))' in moved_proof, moved_proof
    assert '("proof:Copy" v v)' in moved_proof, moved_proof
    good, bad = evaluate("telescope-substitution",
        f"(gslt:inspect-transform-image {stage} {second} LNil 18000)",
        f"(gslt:inspect-transform-image {stage} {wrong} LNil 18000)")
    assert good.startswith("(found ") and '("proof:Copy" v v)' in good, good
    assert bad.startswith('(gslt:invalid "the assignment does not preserve the sort"'), bad
    print("A dependent caller telescope moves through changing sorts, constructors and repeated uses.")

def setup(binary, work):
    work.mkdir(parents=True, exist_ok=True)
    source = work / "Growth.module"
    source.write_text('''Module Growth {
  Theory Before() {
    Types { Term; }
    Terms {
      Seed . |- "seed" : Term;
      Start . x:Term |- "start" x : Term;
      Ready . x:Term |- "ready" x : Term;
    }
  }
  Theory After() {
    Before()
    Rewrites { Prepare . x:Term |- "Start"(x) ~> "Ready"(x); }
  }
  theory Before()
}''')
    return driver(binary, work, f'(= (growing:file) {json.dumps(str(source))})\n' + EXTRA)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary, work = options.cetta.resolve(strict=True), options.work.resolve()
    evaluate = setup(binary, work)
    test_parallel(evaluate)
    test_listed(evaluate)
    test_identification(evaluate)
    test_observations(evaluate)
    test_members(evaluate)
    test_operations(binary, work)
    signature_transfers(binary, work)
    test_growing(evaluate)
    test_refinements(evaluate)
    test_indexed_gate(evaluate)
    test_open(evaluate)
    test_assignment(evaluate)
    test_telescope(evaluate)


if __name__ == "__main__":
    main()
