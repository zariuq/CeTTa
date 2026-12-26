"""Replay signed observations, behavior and coverage over a family."""


def run(evaluate):
    stage = '(ind-test:d "Left")'
    piece = f"(ind-test:one {stage})"
    maps = f"(fixed {piece})"
    after = f"(along {piece} (legs (via)) {piece})"
    questions = f'''(together
            (observe declared behavior (at {stage} "Term" ("Seed")) (at {stage} "Term" ("Goal" ("Seed"))))
            (cover declared presentation {stage}
              (points (point "Term" ("Start" ("Seed"))) (point "Term" ("Ready" ("Seed"))))))'''
    [proof] = evaluate("fixed-observers",
            f"(gslt:search-transform-family {maps} {questions} LNil (rounds 0 0 12000))")
    assert proof.startswith("(found ") and '(observed declared behavior ' in proof, proof
    assert '(closed-region declared presentation ' in proof, proof
    successor = '(successors ((point "Term" ("Ready" ("Seed")))))'
    assert proof.count(successor) == 2, proof
    altered = proof.replace(successor, "(successors ())", 1)
    moved, bad = evaluate("fixed-observers-move",
        *(f"(gslt:transport-transform-family {maps} {questions} {receipt} {after} LNil 15000)"
          for receipt in (proof, altered)))
    assert moved.startswith("(found ") and "(then-map " in moved, moved
    assert moved.split("(together (at-probe ", 1)[1] == proof.split("(together (at-probe ", 1)[1], moved
    assert bad.startswith('(gslt:refused "the coverage evidence has different successors"'), bad

    # This producer offers the very same map at every rank. An individual
    # receipt gives no evidence that the whole supply preserves the observations.
    post = f"(postcompose {maps} {after})"
    open_post = f"(postcompose ind-test:different {after})"
    checked, unproved, missed = evaluate("fixed-observers-check",
        f"(gslt:check-transform-family {post} {questions} {moved} LNil 15000)",
        f"(gslt:check-transform-family {open_post} {questions} {moved} LNil 15000)",
        f"(gslt:search-transform-family {open_post} {questions} LNil (rounds 0 0 12000))")
    assert checked.startswith("(Ok (together (observed declared behavior "), checked
    assert "(closed-region declared presentation " in checked and checked.count(successor) == 2, checked
    assert unproved.startswith('(gslt:refused "a non-monotone observation requires a fixed map'), unproved
    assert missed == "(not-yet 1)", missed
    print("Fixed postcomposition replays behavior and coverage with the original successors.")
    modal_questions(evaluate)


def modal_questions(evaluate):
    """The chosen branch determines which future observations need a cover."""
    left = '(ind-test:d "Left")'
    maps = f'(fixed (ind-test:one {left}))'
    here = f'(at {left} "Term" ("Start" ("Seed")))'
    ready = '(is (point "Term" ("Ready" ("Seed"))))'
    witness = f'(modal-at declared {here} yes (dia {ready}))'
    counter = f'(modal-at declared {here} no (box bot))'
    all_ready = f'(modal-at declared {here} yes (box {ready}))'
    empty = f'(modal-at declared {here} no (dia bot))'
    different = f'(modal-at declared {here} yes (not {ready}))'
    choice = f'(modal-at declared {here} yes (or (box top) (not (and top bot))))'

    def search(listing, q):
        return f'(gslt:search-transform-family {listing} {q} LNil (rounds 0 0 18000))'

    def check(listing, q, r):
        return f'(gslt:check-transform-family {listing} {q} {r} LNil 22000)'

    def push(listing, q, r, after):
        return f'(gslt:transport-transform-family {listing} {q} {r} {after} LNil 22000)'

    # A finite search miss cannot settle a well-formed negative.
    # A malformed point or connective at its own stage cannot be
    # repaired by a later arrow, even if the name will exist there.
    missing = f'(at {left} "Term" ("Box" (lam ("NoSuch"))))'
    unseen = f'(at {left} "Term" ("Goal" ("Seed")))'
    invalid = [witness.replace('"Ready"', '"NoSuch"'),
               witness.replace('"Start"', '"NoSuch"'),
               witness.replace('point "Term"', 'point "UnknownSort"'),
               f'(modal-at declared {here} yes (maybe top))',
               f'(modal-at declared {here} yes (dia top top))',
               f'(between {here} {missing})',
               f'(observe declared behavior {here} {missing})',
               f'(together {witness} (between {here} {missing}))']
    errors = evaluate("modal-ill-formed", *(search(maps, q) for q in invalid))
    for answer, name in zip(errors, ["NoSuch", "NoSuch", "UnknownSort", "maybe", "dia",
                                     "NoSuch", "NoSuch", "NoSuch"], strict=True):
        assert answer.startswith("(gslt:refused ") and name in answer, answer
    evaluate.submit("formula", search(maps, f"(modal-at declared {here} yes $record)"), f"(dia {ready})", '("Seed")')
    unreachable, starved = evaluate("modal-open-valid", search(maps, f'(between {here} {unseen})'),
        f'(gslt:search-transform-family {maps} {witness} LNil (rounds 0 0 1))')
    assert unreachable == starved == "(not-yet 1)", (unreachable, starved)

    # The anonymous supplier gives the exact same piece, with no promise
    # that another piece cannot extend it or identify its points.
    supplier = "ind-test:different"
    questions = [witness, counter, all_ready, empty, different, choice]
    fixed = evaluate("modal-fixed", *(search(maps, q) for q in questions))
    assert all(r.startswith("(found ") for r in fixed), fixed
    direct = evaluate("modal-check", *(check(maps, q, r) for q, r in zip(questions, fixed, strict=True)))
    assert all(r.startswith("(Ok (modal ") for r in direct), direct
    assert "(from-left (coverage " in fixed[-1], fixed[-1]
    stale = evaluate("modal-stale", *(check(supplier, q, r) for q, r in zip(questions, fixed, strict=True)))
    assert all(r.startswith('(gslt:refused "the family cannot certify') for r in stale), stale
    current = evaluate("modal-open", *(search(supplier, q) for q in questions))
    assert current[:5] == ["(not-yet 1)"] * 5, current
    # The same receipts remain valid as observations of one stage.
    local = f"(some-stage {supplier})"
    assert evaluate("modal-local", *(check(local, q, r) for q, r in zip(questions, fixed, strict=True))) == direct
    assert "(from-right (negated (from-right bot)))" in current[-1], current[-1]
    [right] = evaluate("modal-other-proof", check(supplier, choice, current[-1]))
    assert right.startswith("(Ok (modal yes "), right

    # The question can be asked again with another name for a bound variable.
    named = f'(modal-at declared {here} yes (not (is (point "Term" ("Box" (x. ("Ready" x)))))))'
    [answer] = evaluate("modal-named", search(maps, named))
    [again] = evaluate("modal-renamed", check(maps, named.replace('(x. ("Ready" x))', '(y. ("Ready" y))'), answer))
    assert again.startswith("(Ok (modal yes "), again

    # Change one citation, sign, comparison point or coverage row.
    full = fixed[2]
    mutations = [full.replace('"Prepare"', '"Wrong"'), full.replace('(modal yes', '(modal no'),
                 full.replace('(MIs (point "Term" ("Ready"', '(MIs (point "Term" ("Start"'),
                 full[:full.index('(coverage ')] + '(coverage LNil))))']
    assert all(r != full for r in mutations)
    bad = evaluate("modal-tampered", *(check(maps, all_ready, r) for r in mutations))
    assert all(r.startswith("(gslt:refused ") for r in bad), bad

    # Both sides of an equality travel, including below the binder.
    eq = '(modal-at compatible (ind-test:first) yes (is (point "Term" ("Box" (lam ("Ready" ^0))))))'
    no = eq.replace(" yes ", " no ")
    before = "(fixed (ind-test:via-first))"
    early, later, chosen = evaluate("modal-quotient", search(before, no),
        search("(fixed (ind-test:direct))", eq),
        search("(ind-test:chosen)", eq.replace("(ind-test:first)", '(ind-test:local "Start")')))
    assert " separated)" in early and " same)" in later and " same)" in chosen, (early, later, chosen)
    keep = eq.replace("Ready", "Start")
    [same] = evaluate("modal-source-identity", search(before, keep))
    sent, lost, path = evaluate("modal-push",
        push(before, keep, same, "(ind-test:via-last)"),
        push(before, no, early, "(ind-test:via-last)"),
        push(maps, witness, fixed[0], "(ind-test:paths)"))
    assert sent.startswith("(found ") and '(then-map ' in sent, sent
    assert lost.startswith("(TransportPending modal-image "), lost
    assert path.startswith("(TransportPending proper-step-image "), path
    [replayed] = evaluate("modal-pushed",
        check(f"(postcompose {before} (ind-test:via-last))", keep, sent))
    assert replayed.startswith("(Ok (modal yes "), replayed

    # An idempotent loop identifies A and B. It preserves all successors
    # but does not reflect equality. The second visit applies the loop.
    stage = '(ind-test:t "Points")'
    arrow = r'(ind-test:rename (operators ("B" "\"A\"()")))'
    generators = f'(arrows (arrow {stage} (to {stage} {arrow})))'
    fragment = f'(fixed (fragment (stages {stage}) {generators} (indices) (cone {stage} (routes (word)))))'
    loop = f'(fixed (diagram (stages {stage}) {generators} (cone {stage} (routes (word 0)))))'
    a = f'(at {stage} "Point" ("A"))'
    covered = f'(modal-at declared {a} yes (box bot))'
    apart = f'(modal-at declared {a} no (is (point "Point" ("B"))))'
    joint = f'(together {covered} {apart.replace(" no ", " yes ")})'
    box, negative, merged = evaluate("modal-covered", search(fragment, covered), search(fragment, apart),
                                     search(loop, joint))
    assert "(coverage LNil)" in box and negative == "(not-yet 1)", (box, negative)
    assert merged.count("(at-probe ") == 2 and " same)" in merged, merged
    ok, both = evaluate("modal-covered-replay", check(fragment, covered, box), check(loop, joint, merged))
    assert ok.startswith("(Ok (modal yes ") and both.startswith("(Ok (together "), (ok, both)
    print("Signed family queries distinguish a witness, a covering arrow and reflection of equality.")
