#!/usr/bin/env python3
"""Check scoped rule actions with independent source and target evidence."""

import argparse
import json
from pathlib import Path

from check_ind_maps import HERE, driver
from transform_program import trees


def run(host, work):
    parameters = json.dumps(str(HERE / "judgment_parameters.module"))
    read = driver(host, work, extra=rf'''
(= (s:pair $src $dst)
   (let* (((stage $file $_) (ind-test:t $src))
          ($x (gslt:check-transform-map-in paths ($file $src) ($file $dst) LNil (ind-test:keep) "budget=32000")))
     (case $x
       (((TheoryMapWitnesses $_1 $_2 $_3 $images) (accepted $src $dst))
        ($bad (unproved $src $dst $bad))))))
(= (s:move-proof $src $dst $claim $written)
   (let* (((stage $file $_) (ind-test:t $src))
          ($map (gslt:check-transform-map-in paths ($file $src) ($file $dst) LNil $written "budget=33000")))
     (case $map
       (((TheoryMapWitnesses (MapSource $_1 (StageActions $_2 $lang $page $providers) $_4 $_5 $_6) $_7 $_8 $_9)
         (case (stage:discover $lang $page $providers $claim () "budget=21000")
           (((some $p) (moved $p (gslt:transport-theory-proof $map $p "budget=38000")))
            ($other (no-source $src $other)))))
        ($bad $bad)))))
(= (s:permitted $a)
   (relations (relation-table "allowed" (sorts "Point") (tuple $a))))
(= (s:row-image $src $dst)
   (let* (($file {parameters})
          ($m (gslt:check-transform-map-in paths ($file "Provided") ($file "Provided") LNil (ind-test:keep) "budget=33000"))
          ($claim (derivation (conclusion (can ("A"))) (by ("proof:Next" ("A"))))))
      (case $m
        (((TheoryMapWitnesses $_ $_2 $_3 $_4)
          (ind:proof-image claim $m (s:permitted $src) (s:permitted $dst) $claim "budget=15000"))
         ($bad $bad)))))
''')
    # The same two local assumptions occur in opposite orders. A
    # specialized proof at Seed cannot inhabit the universally open rule.
    pair = [('ScopedSource', 'ScopedTarget'), ('ScopedSource', 'WrongLocal'),
            ('Open', 'Closed'), ('ScopedProofAtSeed', 'ScopedProofTarget'),
            ('ScopedProofSource', 'ScopedProofTarget')]
    status = read("formal-images", *(f'(s:pair "{a}" "{b}")' for a, b in pair))
    for (a, b), yes, row in zip(pair, [True, False, False, True, False], status, strict=True):
        if yes:
            assert row == f'(accepted "{a}" "{b}")', row
        else:
            assert row.startswith(f'(unproved "{a}" "{b}" (gslt:invalid '), row

    forward, tested, repeated = read(
        "move-proofs",
        r'(s:move-proof "ScopedProofAtSeed" "ScopedProofTarget" (proved ("Seed")) (ind-test:keep))',
        r'(s:move-proof "More" "More" (marked ("B")) (ind-test:keep))',
        r'(s:move-proof "Reusing" "Steps" (even ("Twice" ("Zero"))) (interpret (sorts ("Even" "Nat")) (operators ("Zero" "\"Nil\"()") ("Twice" "\"Step\"(\"Step\"(x))")) (judgments ("even" "nat"))))',
    )
    [(_, before, (result, after))] = trees(forward)
    conclusion = ["conclusion", ["proved", ['"Seed"']]]
    assert before[1] == after[1] == conclusion and result == "Transported", forward
    assert before[2][1][0] == '"proof:AtSeed"', before
    node = after[2][1]
    assert node[0] == '"proof:CompleteAt"', node
    for op, depth in (('"proof:ConstructBody"', 5), ('"proof:ConstructInside"', 2)):
        for _ in range(depth):
            assert node[1][0] == "lam", node
            node = node[1]
        node = node[1]
        assert node[0] == op, node
    assert node[1:] == ["^0", "^5", ['"proof:Seeded"'], "^3"], node
    for image in (tested, repeated):
        [(_, before, (result, after))] = trees(image)
        assert before[0] == after[0] == "derivation" and result == "Transported", image
    assert tested.count('("proof:Other" ("B"))') == 2, tested
    assert '(conclusion (nat ("Step" ("Step" ("Nil")))))' in repeated, repeated
    assert '(by ("proof:NatStep" ("proof:NatStep" ("proof:NatNil"))))' in repeated, repeated

    # A provider is consulted on both sides, even though its truth
    # value occupies no field in the proof constructor.
    valid, wrong_target, wrong_source = read("provider-images", *(
        f'(s:row-image ("{a}") ("{b}"))' for a, b in (("A", "A"), ("A", "B"), ("B", "A"))))
    assert valid == '(Transported (derivation (conclusion (can ("A"))) (by ("proof:Next" ("A")))))'
    assert wrong_target.startswith('(gslt:invalid "the derivation does not establish'), wrong_target
    assert wrong_source.startswith('(gslt:invalid "the source derivation does not establish'), wrong_source
    print("PASS scoped actuals, specialization, repeated rules, guard and independent providers")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("cetta", type=Path)
    cli.add_argument("work", type=Path)
    args = cli.parse_args()
    run(args.cetta.resolve(strict=True), args.work.resolve())
