#!/usr/bin/env python3
"""Check complete judgment claims through projections, growth and interpretation."""

import argparse
from copy import deepcopy
import json
from pathlib import Path

from check_transform_corpus import order_projection
from direct_observations import one, native
from guest_transform import render
from judgment_probes import (HERE, Harness, alpha, changed, checked, derivation, group,
                             invalid, listing, observed, proof, same)
from test_gslt_diagnostics import invoke


SORT = '("lean:sort" ("lean:zero"))'
ID = f'("lean:lam" {SORT} (x. x))'
TYPE = f'("lean:pi" {SORT} (x. {SORT}))'
CLAIM = f'(eq {ID} {ID} {TYPE})'
CHOICES = ['(("eq" (0 1)) ("lookup" (0)))', '(("eq" (0)) ("lookup" (0)) ("level" (0)))',
           '(("eq" (1 0)) ("lookup" (0)))']
PARAMETERS = HERE / "judgment_parameters.module"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("modules", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    checks = Harness(options.cetta, options.modules, options.work)
    check_identity(checks)
    check_permutation(checks)
    check_growth(checks)
    check_discovery(checks)
    check_candidates(checks)
    check_collections(checks)
    check_assumptions(checks)
    check_parameters(checks)
    check_every(checks)
    print("Typed identity, scoped assignments, local assumptions, indexed growth and interpretation replayed.")


def identity_terms():
    domain = proof("SortEq", proof("LevelZero"))
    variable = proof("Var", "h")

    def lambdas(domains, bodies):
        return {alpha(proof("Lam", d, ["x.", ["h.", v]]))
                for d in domains for v in bodies}

    expected = proof("Lam", domain, ["x.", ["h.", variable]])
    # An additional level allows turning a premise around or composing
    # it with itself. A supplied intermediate type also permits Conv.
    transpose = lambda p: proof("Symm", p)
    compose = lambda p: proof("Trans", p, p)
    bodies = [variable, transpose(variable), compose(variable)]
    domains = [domain, transpose(domain), compose(domain)]
    allowed = lambdas(domains, [*bodies, proof("Conv", domain, variable)])
    families = []
    for operation in (transpose, compose, transpose):
        roots = {alpha(expected), alpha(operation(expected))}
        plain = lambdas([domain, operation(domain)], bodies) | roots
        offered = allowed | roots
        assert (len(roots), len(plain), len(offered)) == (2, 7, 13)
        families.append((roots, plain, offered))
    return expected, families


def check_identity(checks):
    source = checks.modules / "LeanLogicFixtures.module"
    base = f'''
(= (fixture) {json.dumps(str(source))})
(= (library) (LCons {json.dumps(str(checks.modules))} LNil))
(= (start) (stage (fixture) ""))
(= (here 0) (some (visit (start) (via))))
(= (identity-point) (at (start) {CLAIM}))
(= (identity-family $choices $height $supply)
   (every:ranked (inspect:actions (start) (library)) {CLAIM} $choices $height $supply "budget=900000"))
'''
    requests = [f'(gslt:compile-transform-observing (fixture) "" (library) {ports})' for ports in CHOICES]
    readers = [f'(inspect:project (fixture) "" (library) check-proof {ports} none)' for ports in CHOICES]
    opening = '(inspect:project (fixture) "" (library) record-proof (("eq" (1)) ("lookup" (0))) 3)'
    *images, open_page = checks.images("identity-images", base, [*requests, *readers, opening])
    programs, receivers = images[:3], images[3:]
    declarations = {"Var", "Symm", "Trans", "SortEq", "App", "Lam", "Pi", "Conv", "Beta", "Eta", "ProofIrrel",
                    "LevelZero", "LevelOne", "LevelScheme", "ConstNat", "ConstNatZero", "ConstId"}
    assert len(set(programs)) == 3
    for program in programs:
        assert all(f'(transform "{label}" ' in program for label in declarations)
    hit, missing, escaped, repeated = checks.evaluate("identity", base,
        '(gslt:derive-transform-stages here (identity-point) (library) (rounds 0 0 35000))',
        '(gslt:derive-transform-stages here (at (start) (level ("lean:zero") ("lean:succ" ("lean:zero")))) '
        '(library) (rounds 0 0 35000))',
        f'(gslt:derive-transform-stages here (at (start) (lookup {ID} {SORT})) (library) (rounds 0 0 35000))',
        '(gslt:compile-transform-observing (fixture) "" (library) (("eq" (0 0))))')
    expected, families = identity_terms()
    same(observed(hit, CLAIM), expected)
    assert "(observing " not in hit and missing == escaped == "(not-yet 1)", (hit, missing, escaped)
    invalid(repeated)
    assert '("eq" (LCons 0 (LCons 0 LNil)))' in repeated

    def swap(tree):
        tree[1], tree[2] = tree[2], tree[1]

    forged = changed(hit, swap)
    ok, wrong, low = checks.evaluate("identity-replay", base, *[
        f'(gslt:check-transform-derivation here (identity-point) {receipt} (library) {budget})'
        for receipt, budget in [(hit, 35000), (forged, 35000), (hit, 1)]])
    checked(ok, "eq")
    invalid(wrong)
    assert low.startswith("(TransportPending "), low

    # These are genuine mode-specific programs. Check the destination
    # query in each one. The independent proof-input projection always
    # returns the whole conclusion in declaration order.
    checks.language = "petta"
    for i, program in enumerate(programs):
        executable = order_projection(checks, checks.work / f"view-{i}", program)
        checks.probe(f"mode-{i}", order="first").witness("query", executable, f"(goal {CLAIM} (@ (answer yes)))")
    named = CLAIM.replace("(x. x)", "(a. a)", 1).replace("(x. x)", "(b. b)")
    combined = []
    recording = checks.images("record-roots", base, [
        f'(inspect:project (fixture) "" (library) record-proof {mode} 4)' for mode in CHOICES])
    for i, choices in enumerate(CHOICES):
        calls = [f"(identity-family {choices} {rank} {supply})"
                 for rank, supply in [(3, "none"), (4, "none"), (4, f"(supply ({SORT}))")]]
        reports = checks.evaluate(f"identity-family-{i}", base, *calls)
        actual = []
        for j, (height, report) in enumerate(zip((3, 4, 4), reports, strict=True)):
            terms = {}
            for k, item in enumerate(group(report, height, "pending")):
                conclusion, value = derivation(item)
                same(conclusion, one(CLAIM))
                terms[alpha(value)] = value
                for l, receiver in enumerate(receivers):
                    checks.verify(f"family-{i}-{j}-{k}-{l}", receiver, named, value)
                wrong_claim = f"(eq {ID} {ID} {SORT})"
                checks.verify(f"wrong-{i}-{j}-{k}", receivers[i], wrong_claim, value, False)
            actual.append(set(terms))
        three, four, supplied = actual
        roots, plain, expanded = families[i]
        assert three == {alpha(expected)}, three
        assert four == plain and supplied == expanded, (i, plain ^ four, expanded ^ supplied)
        # Independently search each exposed root with unknown children.
        # The shortest real witness must agree with the explicit tree,
        # and the full family must contain no unexamined root.
        first = set()
        alternatives = ['("proof:Lam" $lhs $rhs)',
                        '("proof:Trans" $lhs $rhs)' if i == 1 else '("proof:Symm" $child)']
        for k, root in enumerate(alternatives):
            ports = f"{ID} {root} {ID}" if i == 1 else f"{ID} {ID} {root}"
            query = f"(goal (eq {ports} {TYPE}) (@ (answer {root})))"
            found = checks.probe(f"root-{i}-{k}", budget=150000).witness("find", recording[i], query, None)
            first.add(alpha(one(found.answer)))
        assert {p[0] for p in first} == {p[0] for p in four}
        assert first == roots and first <= four < supplied, (i, first)
        combined.append(supplied)
    assert combined[0] == combined[2] and len(combined[0] | combined[1]) == 14

    # An exposed first argument is synthesized from the second. Its
    # proof is then submitted in the original two-input reading.
    query = f'(goal (eq {ID} $p $e {TYPE}) (@ (answer ($e $p))))'
    opened = checks.probe("open").witness("synthesize", open_page, query, None)
    expression, body = one(opened.answer)
    same(expression, one(ID))
    same(body, expected)
    checks.verify("open-replay", receivers[0], CLAIM, body)
    print("Identity had 1, 7 and 13 checked trees in every projection and 14 across the three.")


def check_permutation(checks):
    path = checks.work / "permutation.module"
    path.write_text('''Module Permutation {
  Theory Main() {
    Types { A; B; C; }
    Terms { a . |- "a" : A; b . |- "b" : B; c . |- "c" : C; }
    Judgments { relates(A,B) -> (C); }
    Inferences { Relate . |- relates("a"(), "b"(), "c"()); }
  }
  theory Main()
}''')
    source = listing(path, "")
    program, reader = checks.images("permuted", "", [
        f'(inspect:project {source} record-proof (("relates" (1 0))) none)',
        f'(gslt:compile-with-proofs {source})'])
    query = '(goal (relates ("b") ("a") $p $z) (@ (answer ($p $z))))'
    found = checks.probe("permuted").witness("discover", program, query, None)
    term, result = one(found.answer)
    assert term == proof("Relate") and result == ['"c"']
    checks.verify("permuted", reader, '(relates ("a") ("b") ("c"))', term)
    checks.verify("unpermuted", reader, '(relates ("b") ("a") ("c"))', term, False)


def check_growth(checks):
    evaluate = checks.evaluate
    setup = f'''
(= (data) (stage {json.dumps(str(HERE / "judgment_telescopes.module"))} "Data"))
(= (copy) (at (data) (copied ("Zero") ("Tag" ("Zero")) ("Cert" ("Zero") ("Tag" ("Zero"))))))
(= (wrong) (at (data) (copied ("Zero") ("OtherTag" ("Zero")) ("Cert" ("Zero") ("Tag" ("Zero"))))))
(= (expand $n $stage) (grow "Relocate"))
(= (later 0) (gslt:stage-probes-at (gslt:sequence-visits expand (copy) LNil) 1))
(= (start) (stage {json.dumps(str(HERE / "theory_maps.module"))} "UnderBinder"))
(= (target) (stage {json.dumps(str(HERE / "theory_maps.module"))} "UnderTargetBinder"))
(= (image) (interpret (sorts ("Even" "Nat") ("Body" "Scope"))
       (operators ("Zero" "\\"Nil\\"()") ("Twice" "\\"Step\\"(\\"Step\\"(x))") ("Pack" "\\"Bind\\"(^x.?f[x])"))
       (judgments ("even" "nat") ("packed" "scoped") ("copied" "copyScoped"))))
(= (point) (at (start) (copied ("Pack" (lam ("Twice" ("Zero")))))))
(= (arrows 0) (some (arrow (start) (to (target) (image)))))
(= (there 0) (gslt:stage-probes-at (gslt:diagram-visits arrows (point) LNil) 1))
(= (small) (stage {json.dumps(str(HERE / "theory_maps.module"))} "EmptyStep"))
(= (large) (stage {json.dumps(str(HERE / "theory_maps.module"))} "Steps"))
(= (ask-next) (at (small) (nat ("Step" ("Nil")))))
(= (advance 0 $s) (to (large) (interpret (sorts) (operators) (judgments))))
(= (advance 1 $s) stay)
(= (successive) (gslt:sequence-visits advance (ask-next) LNil))
'''
    early, late = evaluate("later", setup,
        '(gslt:derive-transform-stages (successive) (ask-next) LNil (rounds 0 0 5000))',
        '(gslt:derive-transform-stages (successive) (ask-next) LNil (rounds 1 1 5000))')
    assert early == "(not-yet 1)" and late.startswith("(found (probe-at 1 "), (early, late)
    same(observed(late), proof("NatStep", proof("NatNil")))
    [answer] = evaluate("later-read", setup,
        f'(gslt:check-transform-derivation (successive) (ask-next) {late} LNil 10000)')
    checked(answer, "nat")
    same(one(answer)[1][1], one('(arguments ("Step" ("Nil")))'))
    index, wrong, binder = evaluate("growth", setup,
        '(gslt:derive-transform-stages later (copy) LNil (rounds 0 0 15000))',
        '(gslt:derive-transform-stages later (wrong) LNil (rounds 0 0 15000))',
        '(gslt:derive-transform-stages there (point) LNil (rounds 0 0 15000))')
    make = proof("Make", ['"Origin"'])
    same(observed(index), proof("Copy", make, make))
    assert wrong == "(not-yet 1)", wrong
    image = proof("ScopeTerm", proof("NatStep", proof("NatStep", proof("NatNil"))))
    same(observed(binder), proof("CopyScope", image, image))
    same(derivation(binder)[0][1], one('("Bind" (v. ("Step" ("Step" ("Nil")))))'))
    first, second, unrelated = evaluate("growth-replay", setup,
        f'(gslt:check-transform-derivation later (copy) {index} LNil 15000)',
        f'(gslt:check-transform-derivation there (point) {binder} LNil 15000)',
        f'(gslt:check-transform-derivation there (copy) {index} LNil 15000)')
    checked(first, "copied")
    checked(second, "copyScoped")
    invalid(unrelated)


def check_discovery(checks):
    """The solver can use a different direction. The receiver uses its own declarations."""
    location = json.dumps(str(HERE / "judgment_search.module"))
    base = f'''
(= (source) {location})
(= (here $stage 0) (some (visit $stage (via))))
(= (visit-at $stage) (with-argument here $stage))
(= (discover $theory $goal)
   (let $s (stage (source) $theory)
     (gslt:derive-transform-stages (visit-at $s) (at $s $goal) LNil (rounds 0 0 12000))))
(= (directions $theory)
   (let (MapTheory $lang $named) (gslt:map-theory (source) $theory LNil)
     (gslt:flow-choices $lang $named)))
'''
    questions = [
        ("Links", '(path ("Start") ("Finish"))'),
        ("Links", '(twice ("Start"))'),
        ("Backwards", '(prefixOf ("Start") ("Right"))'),
        ("Functions", '(wraps ("Finish"))'),
        ("ScopedLinks", "(scoped)"),
    ]
    pages = list(dict.fromkeys(key for key, _ in questions))
    directions = checks.evaluate("directions", base, *(f'(directions "{name}")' for name in pages))
    assert directions == ['(("path" (0)))',
                          '(("path" (0)) ("startOf" (1)) ("prefixOf" (1)))',
                          '(("path" (0)) ("operation" ()))', '(("path" (0)))'], directions
    names = {"DeadEnd", "First", "Last", "Trans", "Arrive", "Twice"}
    extras = [set(), {"Here", "Next", "Prefix", "Extend"}, {"Identity", "Wrap"}, {"Scoped"}]
    plain = checks.images("declared", base,
                          [f'(gslt:compile-transform (source) "{name}" LNil)' for name in pages])
    for page, additional in zip(plain, extras, strict=True):
        assert all(f'(transform "{label}" ' in page for label in names | additional)
    readers = dict(zip(pages, checks.images("reading", base,
                       [f'(gslt:compile-with-proofs (source) "{name}" LNil)' for name in pages]), strict=True))
    *found, unreachable = checks.evaluate("discover", base,
        *(f'(discover "{key}" {request})' for key, request in questions),
        '(discover "Links" (path ("Start") ("Isolated")))')
    assert unreachable == "(not-yet 1)" and len(found) == len(questions), (unreachable, found)
    path = proof("Trans", proof("First"), proof("Last"))
    arrive = proof("Arrive", path)
    expected = [path, proof("Twice", arrive, arrive), proof("Extend", proof("Prefix", proof("Next")), proof("Here")),
                proof("Wrap", proof("Identity"), path),
                proof("Scoped", ["x.", ["hyp.", proof("Trans", "hyp", path)]])]
    for index, ((name, request), result, wanted) in enumerate(zip(questions, found, expected, strict=True)):
        term = observed(result, request)
        assert "(observing " not in result, result
        same(term, wanted)
        checks.verify(f"direct-{index}", readers[name], request, term)
    # Recover the omitted join value from the actual first and last
    # premises. A different valid fact cannot serve as this premise.
    probe = checks.probe("middle")
    probe.witness("first", readers["Links"],
                  '(goal (path ("proof:First") ("Start") $y) (@ (answer $y)))', '("Right")')
    probe.witness("last", readers["Links"],
                  '(goal (path ("proof:Last") $y ("Finish")) (@ (answer $y)))', '("Right")')
    checks.verify("wrong-middle", readers["Links"], '(path ("Left") ("Finish"))', proof("Last"), False)
    probe.witness("backwards", readers["Backwards"],
                  '(goal (startOf ("proof:Next") $x ("Right")) (@ (answer $x)))', '("Left")')
    identity = probe.witness("function", readers["Functions"],
                             '(goal (operation ("proof:Identity") $f) (@ (answer $f)))', None)
    same(one(identity.answer), ["x.", "x"])

    [direct] = checks.images("record-middle", base, ['(gslt:compile-recording (source) "Links" LNil)'])
    selected = probe.witness("plain", direct, '(goal (path ("Start") ("Finish") $p) (@ (answer $p)))', None)
    same(one(selected.answer), path)
    checks.verify("ordinary", readers["Links"], questions[0][1], one(selected.answer))
    different = changed(found[0], lambda t: t.__setitem__(1, proof("DeadEnd")))
    checks.verify("changed-fact", readers["Links"], questions[0][1], derivation(different)[1], False)
    good, bad = checks.evaluate("check-discovery", base, *[
        f'(gslt:check-transform-derivation (visit-at (stage (source) "Links")) '
        f'(at (stage (source) "Links") {questions[0][1]}) {r} LNil 12000)' for r in (found[0], different)])
    checked(good, "path")
    invalid(bad)


def check_candidates(checks):
    """A suggested value can guide a premise, never certify its answer."""
    evaluate = checks.evaluate
    location = json.dumps(str(HERE / "judgment_search.module"))
    setup = f'''
(= (source) {location})
(= (both) (stage (source) "BothDirections"))
(= (ops) (stage (source) "FunctionsInScope"))
(= (visit-both 0) (some (visit (both) (via))))
(= (visit-ops 0) (some (visit (ops) (via))))
(= (late-ops 1) (some (visit (ops) (via))))
(= (link) (at (both) (connected ("Left") ("Right"))))
(= (question) (at (ops) (ready)))
'''
    value, funcs = checks.images("candidates", setup, [
        f'(gslt:compile-transform (source) "{theory}" LNil)' for theory in ("BothDirections", "FunctionsInScope")])
    for page, expected in [(value, ("Identity", "Cross", "Connect")), (funcs, ("Self", "Select", "Use"))]:
        names = ("DeadEnd", "First", "Last", "Trans", "Arrive", "Twice", *expected)
        assert all(f'(transform "{name}" ' in page for name in names)
    hints = '''
(= (constant $s $q $rank) (lam ("Left")))
(= (choose-fn $s $q $rank) (lam ("Left")))
(= (choose-fn $s $q $rank) (if (== $rank 1) (lam ^0) (lam ("Right"))))
'''
    linked, missing, wrong, low, complete, automatic, late, retried = evaluate("suggest", setup + hints,
        '(gslt:derive-transform-stages visit-both (link) LNil (rounds 0 0 2500))',
        '(gslt:derive-transform-stages visit-ops (question) LNil (rounds 0 0 2500))',
        '(gslt:derive-transform-stages visit-ops (question) constant LNil (rounds 0 0 2500))',
        '(gslt:derive-transform-stages visit-ops (question) choose-fn LNil (rounds 0 0 2500))',
        '(gslt:derive-transform-stages visit-ops (question) choose-fn LNil (rounds 2 2 2500))',
        '(gslt:derive-transform-stages visit-ops (question) LNil (rounds 2 2 2500))',
        '(gslt:derive-transform-stages late-ops (question) LNil (rounds 4 4 2500))',
        '(gslt:derive-transform-stages visit-ops (question) choose-fn LNil (rounds 3 3 2500))')
    same(observed(linked), proof("Connect", proof("Identity", ['"Left"']),
                                  proof("Identity", ['"Right"']), proof("Cross")))
    same(observed(missing), proof("Use", proof("Self", ["x.", "x"]), proof("Select")))
    assert missing == wrong == low
    probe = "(probe-at 0 2500)"
    assert probe in missing and complete == automatic == missing.replace(probe, "(probe-at 0 7500)")
    assert late == missing.replace(probe, "(probe-at 1 10000)")
    assert retried == missing.replace(probe, "(probe-at 0 10000)")
    assert not any(key in complete for key in ("suggest", "choose-fn", "observing"))
    false = changed(complete, lambda t: t[1].__setitem__(1, ["x.", ['"Left"']]))
    results = evaluate("replay-suggest", setup,
        f'(gslt:check-transform-derivation visit-both (link) {linked} LNil 10000)',
        f'(gslt:check-transform-derivation visit-ops (question) {complete} LNil 10000)',
        f'(gslt:check-transform-derivation visit-ops (question) {false} LNil 10000)',
        f'(gslt:check-transform-derivation late-ops (question) {late} LNil 10000)',
        f'(gslt:check-transform-derivation visit-ops (question) {late} LNil 10000)')
    checked(results[0], "connected")
    checked(results[1], "ready")
    invalid(results[2])
    checked(results[3], "ready")
    invalid(results[4])
    declarations = '(source) "FunctionsInScope" LNil'
    reader, ordinary, offered, quoted = checks.images("provided", setup, [
        f'(gslt:compile-with-proofs {declarations})',
        *(f'(inspect:project {declarations} record-proof () {rank})'
          for rank in ["2", '(rank 2 (suggest (x. ("Left"))))', '(rank 2 (suggest "@0" (x. x)))'])])
    for i, program in enumerate([ordinary, offered, quoted]):
        chosen = checks.probe(f"hint-{i}").witness("find", program, "(goal (ready $p) (@ (answer $p)))", None)
        same(one(chosen.answer), observed(missing))
        checks.verify(f"hint-{i}", reader, "(ready)", one(chosen.answer))
    rejected = evaluate("invalid-suggestions", setup, *[
        f'(inspect:project {declarations} record-proof () (rank 2 (suggest {bad})))'
        for bad in ["$candidate", "^0", "@0"]],
        '(gslt:derive-transform-stages visit-ops (at (ops) (ready (suggest (x. x)))) LNil (rounds 0 0 2500))')
    for answer in rejected[:3]:
        invalid(answer)
    assert rejected[3] == "(not-yet 1)", rejected[3]


def check_collections(checks):
    evaluate = checks.evaluate
    location = json.dumps(str(HERE / "judgment_collections.module"))
    setup = f'''
(= (baskets) (stage {location} "Collections"))
(= (at-baskets 0) (some (visit (baskets) (via))))
(= (wanted) (at (baskets) (ready)))
'''
    pending, early, found = evaluate("collection-values", setup,
        '(gslt:derive-transform-stages at-baskets (wanted) LNil (rounds 0 0 1))',
        '(gslt:derive-transform-stages at-baskets (wanted) LNil (rounds 2 2 5000))',
        '(gslt:derive-transform-stages at-baskets (wanted) LNil (rounds 5 5 5000))')
    assert pending == "(not-yet 1)", pending
    same(observed(found), proof("Use", proof("Self", ['"Bag"']), proof("Empty")))
    assert "(probe-at 0 30000)" in found and early == found.replace("(probe-at 0 30000)", "(probe-at 0 15000)")
    change = changed(found, lambda t: t[1].__setitem__(1, ['"Members"']))
    correct, wrong = evaluate("collection-replay", setup, *[
        f'(gslt:check-transform-derivation at-baskets (wanted) {value} LNil 5000)' for value in (found, change)])
    checked(correct, "ready")
    invalid(wrong)



def check_assumptions(checks):
    """Check assignments recovered from the assumption ports of the proof."""
    source = HERE / "judgment_assumptions.module"
    setup = f'''
(= (facts) {json.dumps(str(source))})
(= (at-once $s 0) (some (visit $s (via))))
(= (ask-at $name $claim $r)
   (let $s (stage (facts) $name)
     (gslt:derive-transform-stages (with-argument at-once $s) (at $s $claim) LNil (rounds $r $r 12000))))
(= (route) (gslt:compile-transform-route (facts) "Functions" "Relocate" LNil))
'''
    single, pair, leak, function, capture = checks.evaluate("assumptions", setup,
        '(ask-at "Points" (single) 0)', '(ask-at "Points" (together) 0)', '(ask-at "Points" (escape) 0)',
        '(ask-at "Functions" (uniform) 2)', '(ask-at "Functions" (captured) 2)')
    assert leak == "(not-yet 1)" and capture == "(not-yet 3)", (leak, capture)
    right, left = ['"Right"'], ['"Left"']
    a, b, f = map(observed, [single, pair, function])
    same(a, proof("Single", right, ["p.", proof("RightHere", "p")]))
    same(b, proof("Together", right, left, ["p.", ["q.", proof("BothHere", "q", "p")]], proof("Order")))
    same(f, proof("Uniform", ["x.", "x"], ["x.", ["p.", proof("Diagonal", "p")]]))
    receiver, generating = checks.images("outer-parameters", setup, [
        '(gslt:compile-with-proofs (facts) "Functions" LNil)',
        '(inspect:project (facts) "Functions" LNil record-proof () 3)'])
    for name, body in [("single", a), ("together", b), ("uniform", f)]:
        checks.verify("outer-" + name, receiver, f"({name})", body)
    probe = checks.probe("inferred")
    query = deepcopy(a)
    query[1] = "$x"
    result = probe.witness("single", receiver, f'(goal (single {render(query)}) (@ (answer $x)))', None)
    same(one(result.answer), right)
    # Instantiate the missing function at a lexical opening before
    # checking the resulting certificate with the receiving image.
    result = probe.witness("uniform", generating, '(goal (uniform $p) (@ (answer $p)))', None)
    same(one(result.answer), f)
    checks.verify("recovered-function", receiver, "(uniform)", one(result.answer))
    # The complete proof names both lexical citations and supplies
    # Order. Its two arguments are therefore determined even when
    # omitted. Test the genuinely ambiguous unpinned case below.
    missing = deepcopy(b)
    missing[1:3] = ["$x", "$y"]
    question = f'(goal (together {render(missing)}) (@ (answer ($x $y))))'
    assert checks.exhaust("ordered", receiver, question) == [[right, left]]
    swapped = deepcopy(b)
    swapped[1:3] = [left, right]
    alternate = [
        ("context-swapped", "(together)", swapped),
        ("context-discarded", "(together)", b[:-1]),
        ("context-constant", "(uniform)", [f[0], ["x.", left], f[2]]),
        ("context-loose", "(uniform)", [f[0], "@0", f[2]]),
        ("context-duplicate", "(uniform)", [f[0], f[1], f[1], f[2]]),
        ("outside-fresh", "(captured)", proof("Captured", left, f[2]))]
    for name, claim, term in alternate:
        checks.verify(name, receiver, claim, term, False)

    # With neither the ordered premise nor a choice of lexical
    # citations there are two completions. A proof reader cannot
    # silently choose one and report a verified assignment.
    ambiguous = checks.work / "ambiguous.module"
    premise = "}}, ordered(x,y) |- together()"
    assert source.read_text().count(premise) == 1
    ambiguous.write_text(source.read_text().replace(premise, "}} |- together()"))
    declarations = listing(ambiguous, "Points")
    generator, verifier = checks.images("ambiguous", "", [
        f"(inspect:project {declarations} record-proof () 4)",
        f"(gslt:compile-with-proofs {declarations})"])
    open_query = '(goal (together ("proof:Together" $x $y $p)) (@ (answer ($x $y $p))))'
    rows, state = native(checks.binary, verifier, open_query, 35000, 25, "first")
    assert not rows and state["finished"] == "false" and int(state["work"]) < 35000, (rows, state)
    possibilities = checks.exhaust("without-order", generator, "(goal (together $p) (@ (answer $p)))")
    expected = [b[:-1], proof("Together", left, right, ["p.", ["q.", proof("BothHere", "p", "q")]])]
    assert len(possibilities) == 2 and set(map(alpha, possibilities)) == set(map(alpha, expected))
    for i, body in enumerate(possibilities):
        checks.verify(f"completion-{i}", verifier, "(together)", body)

    local = checks.work / "local_parameter.module"
    text = source.read_text()
    before = ("Captured . x:Point |", "with copy(v,x)")
    after = ("Captured . f:Point -> Point |", "with copy(v,?f[v])")
    for old, new in zip(before, after, strict=True):
        assert text.count(old) == 1
        text = text.replace(old, new)
    local.write_text(text)
    [inside] = checks.images("inside-parameters", "", [f'(gslt:compile-with-proofs {listing(local, "Functions")})'])
    checks.verify("inside-fresh", inside, "(captured)", proof("Captured", f[1], f[2]))
    relocated, *moves = checks.evaluate("move-instances", setup,
        '(let (CompiledRoute $map $_ $_1) (route) (gslt:stage-sort $map "Point"))', *[
        f'(gslt:transport-transform-proof (route) {render(one(row)[-1])} "")'
        for row in (single, pair, function)])
    assert relocated == '"Position"', relocated
    for row, moved in zip((single, pair, function), moves, strict=True):
        assert moved.startswith("(Transported "), moved
        expected = row.replace('("Right")', '("End")')
        same(list(derivation(moved)), list(derivation(expected)))
    incoming = setup + '''
(= (first-of-two $stage $claim $rank) (lam (lam ^1)))
(= (second-of-two $stage $claim $rank) (lam (lam ^0)))
(= (pairing $p)
   (let $s (stage (facts) "Inherited")
     (gslt:derive-transform-stages (with-argument at-once $s) (at $s (twoNames)) $p LNil (rounds 0 0 12000))))
(= (read-inherited $goal $proof)
   (let $s (stage (facts) "Inherited")
     (gslt:check-transform-derivation (with-argument at-once $s) (at $s $goal) $proof LNil 15000)))
'''
    nested, outside, siblings, first, second = checks.evaluate("incoming", incoming,
        '(ask-at "Inherited" (nested) 2)', '(ask-at "Inherited" (wrongScope) 2)',
        '(ask-at "Inherited" (siblings) 2)', '(pairing first-of-two)', '(pairing second-of-two)')
    assert outside == "(not-yet 3)" and first == second, (outside, first, second)
    def choose(slot):
        return proof("Choose", slot, ["q.", proof("Compare", "p", "q")])
    body = ["x.", ["p.", choose("x")]]
    same(observed(nested), proof("Nested", body))
    same(observed(siblings), proof("Siblings", ["a.", ["b.", "b"]], body))
    same(observed(first), proof("TwoNames", ["x.", ["y.", ["p.", choose("x")]]]))
    bad_pair = changed(first, lambda t: t[1][1][1][1].__setitem__(1, "^1"))
    stale = changed(siblings, lambda t: t[2][1][1].__setitem__(1, "@0"))
    values = checks.evaluate("incoming-replay", incoming,
        f'(read-inherited (twoNames) {first})', f'(read-inherited (twoNames) {bad_pair})',
        f'(read-inherited (siblings) {siblings})', f'(read-inherited (siblings) {stale})',
        f'(gslt:transport-transform-proof (gslt:compile-transform-route (facts) "Inherited" "Extend" LNil) '
        f'{render(one(siblings)[-1])} "")')
    checked(values[0], "twoNames")
    invalid(values[1])
    checked(values[2], "siblings")
    invalid(values[3])
    assert values[4].startswith("(Transported "), values[4]
    same(list(derivation(values[4])), list(derivation(siblings)))


def check_declarations(checks):
    """Malformed inputs have a location. No omitted answer is a diagnostic."""
    expected = list(map(one, PARAMETERS.with_suffix(".expected").read_text().splitlines()))
    assert {json.loads(row[1]) for row in expected} == {
        "WrongChild", "Negative", "Missing", "Duplicate", "DuplicateIndex", "Reverse"}
    calls = ['!(import! &self "lib/tcalc_gslt_transform.metta")']
    calls += [f'!(println! (gslt:compile-transform {listing(PARAMETERS, json.loads(row[1]))}))'
              for row in expected]
    previous = None
    for language in ("petta", "he"):
        result = invoke(checks.binary, "--lang", language, "--profile", "extended", "--no-results",
                        "-e", "\n".join(calls))
        (checks.work / f"malformed-{language}.out").write_text(result)
        for (tag, name, reason, details), message in zip(expected, result.splitlines(), strict=True):
            invalid(message)
            assert tag == "invalid" and one(message)[1:] == [reason, details], (name, message)
        assert previous is None or previous == result
        previous = result


def check_shared_answers(checks, formations):
    # Both equations determine their only unknown as A. The generated
    # grammar is the sole authority on whether it inhabits its domain.
    wrong = formations + """
(transform "Use" (take (root $k))
  (make (through (p. (@apply $k ("proof:Use" p))))))
(transform "Wrong" (take (through $k)) (tell (= $x ("A")))
  (make (well (e. empty) (e. "Bit") (e. $x) (@ (* (@apply $k ("proof:Wrong" $x)))))))
"""
    both = wrong + """
(transform "Right" (take (through $k)) (tell (= $x ("A")))
  (make (well (e. empty) (e. "Point") (e. $x) (@ (* (@apply $k ("proof:Right" $x)))))))
"""
    publish = """
(transform "Record" (take (request)) (read (submit)) (make (root (p. (@ (publish p))))))
(transform "publish" (take (submit) (publish $p)) (make (answer ("Recorded" $p))))
"""
    term = proof("Use", proof("Right", ['"A"']))
    for i, question in enumerate(['(root (p. (@ (answer p))))',
                                  '(through (p. (@ (candidate ("A") p))))']):
        test = both if not i else both + """
(transform "candidate" (take (candidate $x ($rule $x))) (make (answer ("proof:Use" ($rule $x)))))
"""
        assert checks.exhaust(f"share-{i}", test, question) == [term]
        checks.probe(f"share-{i}").witness("right", test, question, render(term))
    question = "(request)\n(submit)"
    probe = checks.probe("admission")
    probe.require("no-publication", wrong + publish, question, False)
    probe.witness("record", both + publish, question, render(['"Recorded"', term]))


def check_substitutions(checks, formations, generator, indexed):
    # The source supplies an infinite collection of closed functions.
    # An offered term still has to pass well at the actual requested type.
    program = generator + "\n" + formations[formations.index("(transform "):] + """
(transform "guard" (take (test $x))
  (check (= (@apply $x ("A")) ("A")) (= (@apply $x ("B")) ("B")))
  (make (answer ("proof:Good" $x))))
"""
    offer = """
(transform "suggest" (take (inhabitant $s $k))
  (make (well (e. empty) $s (e. (x. x)) (@ (* (@apply $k (e. (x. x))))))))
"""
    for i, image in enumerate([program, program + offer]):
        result = checks.probe(f"function-{i}").witness(
            "synthesize", image, "(goal (draw $f) (@ (test $f)))", None)
        same(one(result.answer), proof("Good", ["x.", "x"]))
        rows, status = native(checks.binary, image, "(goal (drawBad $f) (@ (test $f)))", 2500, 30, "shortest")
        assert not rows and status["finished"] == "false" and status["work"] == "2500", (rows, status)
    probe = checks.probe("function-type")
    probe.witness("right", formations, '(formation (Arrow "Point" "Point") (x. x))', "formed")
    probe.require("wrong", formations, '(formation (Arrow "Point" "Bit") (x. x))', False)

    # The actual substitution for x appears in the sort of y. Exercise
    # both inference from equations and a candidate supplied at the input.
    for i, value in enumerate(['("Zero")', '("Succ" ("Zero"))']):
        for j, args in enumerate(["", f' {value} ("Tag" ("Zero"))']):
            xs = " $x $y" if args else ""
            image = indexed + f"""
(transform "assignment" (take (pair{xs})) (tell (= $x {value}) (= $y ("Tag" ("Zero"))))
  (make (well (e. empty) (e. "Nat") (e. $x)
    (@ (well (e. empty) (e. ("TagValue" $x)) (e. $y) (@ (answer ("proof:Match" $x $y))))))))
"""
            probe = checks.probe(f"dependent-{i}-{j}")
            expected = '("proof:Match" ("Zero") ("Tag" ("Zero")))'
            if i:
                probe.require("wrong-index", image, f"(pair{args})", False)
            else:
                probe.witness("dependent", image, f"(pair{args})", expected)


def check_parameters(checks):
    check_declarations(checks)
    source = listing(PARAMETERS, "Application")
    options = '(rank 3 (suggest ("A") ("B") (z. ("B"))))'
    choices = '(("make" ()) ("chosen" ()))'
    formations, generator, indexed, applied, reader = checks.images("parameters", "", [
        f'(gslt:compile-formations {listing(PARAMETERS, "Data")})',
        f'(gslt:compile-transform {listing(PARAMETERS, "Generate")})',
        f'(gslt:compile-formations {listing(HERE / "judgment_telescopes.module", "Data")})',
        f'(inspect:project {source} record-proof {choices} {options})',
        f'(gslt:compile-with-proofs {source})'])
    check_shared_answers(checks, formations)
    check_substitutions(checks, formations, generator, indexed)

    # Applying f to A is a non-pattern until the child proof fixes
    # the function. Reading chosen as an output solves it first.
    value = ['"B"']
    for name, args, expected in [("make", ' ("B")', proof("Compose", proof("Chosen"))),
                                 ("guard", "", proof("Guard", value)),
                                 ("field", ' ("B")', proof("Result", value))]:
        request = f"(goal ({name} $p{args}) (@ (answer $p)))"
        term = checks.probe(name).witness("applied", applied, request, render(expected))
        checks.verify("read-" + name, reader, f"({name}{args})", one(term.answer))
    identity = proof("Compose", proof("Identity"))
    checks.verify("constant-to-identity", reader, '(make ("B"))', identity, False)
    checks.verify("identity-on-a", reader, '(make ("A"))', identity)


def check_every(checks):
    source = json.dumps(str(PARAMETERS))
    setup = f'''
(= (program $page) (inspect:actions (stage {source} $page) LNil))
(= (family $n $x $budget) (every:ranked (program "Words") (word $x) () $n none $budget))
(= (show $n)
   (let $cursor (every:run (local-judgment (program "Words") (word ("A"))) (every:settings 5000 diagonal) $n)
     ((every:published $cursor) (every:status $cursor))))
'''
    cutoff, complete, miss, low, early, later = checks.evaluate("families", setup,
        '(family 1 ("A") "budget=5000")', '(family 2 ("A") "budget=5000")',
        '(family 2 ("B") "budget=5000")', '(family 2 ("A") "budget=1")',
        '(show 1)', '(show 2)')
    assert not group(cutoff, 1, "pending")
    assert not group(miss, 2, "complete")
    assert not group(low, 2, "incomplete")
    assert early == "(() (open))", early
    published, status = one(later)
    assert status == ["exhausted", ["saturated", "2", "4"]], status
    expected = {alpha(proof("Both", proof(left), proof(right)))
                for left in ["First", "Next"] for right in ["First", "Next"]}
    for family in [group(complete, 2, "complete"), published]:
        assert len(family) == 4 and {alpha(derivation(row)[1]) for row in family} == expected
        for row in family:
            same(derivation(row)[0], one('(word ("A"))'))
    assert all(row[:2] == ["found", ["local", "10000"]] for row in published)

    # This call to "empty" follows a separate negative condition.
    # An existing counterexample at depth three must still block a
    # positive proof with height two.
    shallow, yes, absent, blocked = checks.evaluate("negative-family", setup, *[
        f'(every:ranked (program "{page}") ("test" ("{arg}")) () {height} none "budget=7500")'
        for page, arg, height in [("Empty", "A", 1), ("Empty", "A", 2),
                                  ("Empty", "B", 2), ("Present", "A", 2)]])
    assert not group(shallow, 1, "pending")
    [accepted] = group(yes, 2, "complete")
    claim, term = derivation(accepted)
    assert claim == one('("test" ("A"))') and term == proof("Both", proof("Base"))
    assert not group(absent, 2, "complete") and not group(blocked, 2, "complete")
    receiver, counterexample = checks.images("quoted", "", [
        f'(gslt:compile-with-proofs {listing(PARAMETERS, page)})' for page in ("Empty", "Present")])
    assert '("empty" ' in receiver
    checks.verify("quoted", receiver, '(test ("A"))', term)
    checks.verify("quoted-miss", receiver, '(test ("B"))', term, False)
    checks.verify("counterexample", counterexample, '(test ("A"))', term, False)

    # A provider is part of the stage, even when the proof constructor
    # for the step records no evidence field for the side condition.
    environment = f'''
(= (permitted $x)
   (stage {source} "Provided" (relations (relation-table "allowed" (sorts "Point") (tuple $x)))))
(= (original 0) (some (visit (permitted ("A")) (via))))
'''
    found, actual, alternate = checks.evaluate("provider", environment,
        '(gslt:derive-transform-stages original (at (permitted ("A")) (can ("A"))) LNil (rounds 0 0 13000))',
        *[f'(every:ranked (inspect:actions (permitted ("{x}")) LNil) (can ("A")) () 1 none "budget=5000")'
          for x in ["A", "B"]])
    same(observed(found, '(can ("A"))'), proof("Next", ['"A"']))
    assert group(actual, 1, "complete") == [one(found)[-1]] and not group(alternate, 1, "complete")
    receipt = render(one(found)[-1])
    right, changed_row, missing = checks.evaluate("provider-replay", environment, *[
        f'(gslt:replay-claim (inspect:actions {at} LNil) (can ("A")) {receipt} "budget=15000")'
        for at in ('(permitted ("A"))', '(permitted ("B"))', f'(stage {source} "Provided")')])
    checked(right, "can")
    invalid(changed_row)
    invalid(missing)
    route = f'''
(= (facts $t) (relations (relation-table "allowed" (sorts "Point") (tuple $t))))
(= (carry $a $b)
   (ind:proof-image proof (gslt:compile-transform-route {source} "Provided" "Extend" LNil)
     (facts $a) (facts $b) {receipt} "budget=15000"))
'''
    moved, changed_source, changed_destination = checks.evaluate("provider-route", route, *[
        f'(carry ("{a}") ("{b}"))' for a, b in [("A", "A"), ("B", "A"), ("A", "B")]])
    assert moved == f"(Transported {receipt})", moved
    invalid(changed_source)
    invalid(changed_destination)


if __name__ == "__main__":
    main()
