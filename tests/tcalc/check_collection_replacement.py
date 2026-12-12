#!/usr/bin/env python3
"""Carry addressed firings through authored binary-to-collection replacements."""

import argparse
import json
from pathlib import Path

from check_contextual_gslt import run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("monoids", type=Path, help="the authored CollectionIndependentMonoids.module")
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary = args.cetta.resolve(strict=True)
    monoids = args.monoids.resolve(strict=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    lib = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_transport.metta"
    module = Path(__file__).with_name("collection_replacement.module")
    script = work / "replacement.metta"
    script.write_text(f'''!(import! &self {json.dumps(str(lib))})
(= (replacement-route $source $target)
   (gslt:compile-transform-route {json.dumps(str(module))} $source $target LNil))
(= (source-value) ("Box" (lam ("P" ("P" ("Request" ^0) ("Empty")) ("Request" ^0)))))
(= (target-value) ("Box" (lam ("P" ("P" ("Reply" ^0) ("Empty")) ("Request" ^0)))))
(= (written-value $rest) ("Box" (lam ("Pool" ("Pool" ("Request" ^0) ("Empty")) $rest))))
(= (source-proof) (prove "Proc" (source-value) ~> (target-value)
                     (witness (rewrite "Advance" (at 0 0 0 0) (target-value)))))
(= (checked-reading (CompiledRoute $map $before $after) (Transported (prove $sort $source $dir $target $proof)))
   (let ((proof-reading $left $right $witness) (proof checked (work $w)))
          (gslt:run-stage-goal $after (read-proof $sort $source $dir $target $proof) "")
      (proof-reading $left $right $witness)))
!(let* (((CompiledRoute $map $before $after) (replacement-route "" "OpenPacked"))
         ((Transported (prove $sort $source ~> $target $proof))
           (gslt:transport-transform-proof (CompiledRoute $map $before $after) (source-proof) ""))
         ($later (replacement-route "PackedEntry" "Renamed"))
         ($whole (replacement-route "" "Full"))
         ($composed (gslt:transport-transform-proof $later (prove $sort $source ~> $target $proof) ""))
         ($direct (gslt:transport-transform-proof $whole (source-proof) "")))
   (packed-results (prove $sort $source ~> $target $proof)
     (gslt:run-stage-goal $after (read-proof $sort $source ~> $target $proof) "")
     $composed $direct
     (same-reading (== (checked-reading $later $composed) (checked-reading $whole $direct)))))
!(let* (((CompiledRoute $map $before $after) (replacement-route "" "OpenPacked"))
         ($left ("P" ("P" ("Request" ("Marker")) ("Empty")) ("Marker")))
         ($right ("P" ("Request" ("Marker")) ("P" ("Empty") ("Marker")))))
   (association (gslt:transport-transform-proof (CompiledRoute $map $before $after)
     (prove "Proc" $left = $right (witness (forward "Associate" (at) $right))) "")))
!(let* (($route (replacement-route "" "OpenPacked"))
         ($left ("P" ("Request" ("Marker")) ("Empty")))
         ($right ("Request" ("Marker"))))
   (unit (gslt:transport-transform-proof $route
     (prove "Proc" $right = $left (witness (symmetry $left (forward "Unit" (at) $right)))) "")))
!(blocked-place (gslt:transport-transform-proof (replacement-route "" "Packed") (source-proof) ""))
!(let* (((CompiledRoute $map $before $after) (replacement-route "" "OpenPacked"))
         ($left ("Box" (lam ("Pool" ("Request" ^0) ("Request" ^0)))))
         ($target ("Box" (lam ("Pool" ("Reply" ^0) ("Request" ^0)))))
         ($wrong (written-value ("Marker"))))
   (separation
     (gslt:run-stage-goal $after (prove "Proc" $left ~> $target
       (witness (rewrite "Advance" (at (in $wrong) 0 0 0 0) $target))) "")
     (gslt:run-stage-goal $after (prove "Proc" $left ~> $target
       (witness (rewrite "Advance" (at (in (written-value ("Request" ^0))) 0 0 0 1) $target))) "")
     (gslt:run-stage-goal $after (prove "Proc" $left = $target (witness (structural $target))) "")
     (gslt:run-stage-goal $after (prove "Proc" $left ~> $left (witness (structural $left))) "")))
!(let* (((CompiledRoute $map $before $after) (replacement-route "" "OpenPacked"))
         ($left ("Pool" ("Pool" ("Request" ("Marker")) ("Empty")) ("Empty") ("Marker")))
         ($right ("Pool" ("Reply" ("Marker")) ("Marker"))))
   (written-cut (gslt:run-stage-goal $after (prove "Proc" $left ~> $right
     (witness (rewrite "Advance" (at (in $left) (cut 0 1)) $right))) "")
      (gslt:run-stage-goal $after (prove "Proc" $left ~> $right
     (witness (rewrite "Advance" (at (in $left) (cut 1 2)) $right))) "")))
!(let* (($route (gslt:compile-transform-route {json.dumps(str(monoids))} "Operations" "Collections" LNil))
         ($left ("Add" ("Zero") ("One"))) ($right ("Mul" ("Zero") ("One"))))
   (monoids (gslt:transport-transform-proof $route
      (prove "Number" $left ~> $right (witness (rewrite "Compute" (at) $right))) "")))
!(let* (($route (replacement-route "SingleCarrier" "DistinguishCarriers"))
         ($left ("Group" ("One") ("Three"))) ($right ("Group" ("Two") ("Three"))))
   (distinguished-carrier (gslt:transport-transform-proof $route
     (prove "Item" $left = $right (witness (forward "ReplaceOne" (at 0) $right))) "")))
''')
    result = run(binary, script).splitlines()
    [packed] = [line for line in result if line.startswith("(packed-results ")]
    assert '(proof-reading ("Box" (lam ("Pool" ("Request" ^0) ("Request" ^0))))' in packed, packed
    assert '(proof checked ' in packed and packed.count('(Transported (prove "Proc"') == 2, packed
    assert packed.count('0 0 0 0)') >= 4, packed
    assert '("Pool" ("Pool" ("Request" ^0) ("Empty")) ("Request" ^0))' in packed, packed
    assert packed.count('"Response"') == 4, packed
    assert "(same-reading true)" in packed, packed
    [associate] = [line for line in result if line.startswith("(association ")]
    assert "(Transported " in associate and "(structural " in associate, associate
    [unit] = [line for line in result if line.startswith("(unit ")]
    assert "(Transported " in unit and '(symmetry ' in unit and '(forward "Unit" (at (in ' in unit, unit
    [blocked] = [line for line in result if line.startswith("(blocked-place ")]
    assert "(proof invalid-witness " in blocked, blocked
    [separation] = [line for line in result if line.startswith("(separation ")]
    assert separation.count("(proof invalid-witness ") == 4, separation
    [cut] = [line for line in result if line.startswith("(written-cut ")]
    assert "(proof checked " in cut and "(proof invalid-witness " in cut, cut
    [named] = [line for line in result if line.startswith("(monoids ")]
    assert '(Transported (prove "Number" ("Sum" ((HashBag "Number")' in named, named
    assert '("Product" ((HashBag "Number")' in named and '(rewrite "Compute" (at (in' in named, named
    [carrier] = [line for line in result if line.startswith("(distinguished-carrier ")]
    assert '(Transported (prove "Item" ("Group" ((HashBag "Item")' in carrier, carrier
    assert '(at (in ("Group" ((HashBag "Item") ("One") ("Three")))) 0 0)' in carrier, carrier
    print("Authored collection replacements carry selected places through normal forms and compose with renaming.")


if __name__ == "__main__":
    main()
