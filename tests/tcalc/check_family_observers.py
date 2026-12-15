"""Replay behavior and a closed region after postcomposing a fixed map."""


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
