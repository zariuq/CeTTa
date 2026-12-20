#!/usr/bin/env python3
"""Replay a scoped witness across authored sort and constructor changes."""

import argparse
import json
from pathlib import Path
import re

from check_contextual_gslt import run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    lib = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_transport.metta"
    module = Path(__file__).with_name("stage_transport.module").resolve(strict=True)
    driver = work / "stage-transport.metta"
    driver.write_text(f'''!(import! &self {json.dumps(str(lib))})
(= (route-test) {json.dumps(str(module))})
(= (first-route) (gslt:compile-transform-route (route-test) "" "Later" LNil))
(= (left) ("Box" ((Free "Token") "Term") ((Free "Token") "mark ?37") (lam ("Request" ^0))))
(= (right) ("Box" ((Free "Token") "Term") ((Free "Token") "mark ?37") (lam ("Reply" ^0))))
!(let* (((CompiledRoute $map $before $after) (first-route))
         (($witness (proof proved (work $w))) (gslt:run-stage-goal $before (prove "Term" (left) ~> (right)) ""))
         ($source (prove "Term" (left) ~> (right) $witness))
         ((Transported $middle) (gslt:transport-transform-proof (CompiledRoute $map $before $after) $source ""))
         ($second (gslt:compile-transform-route (route-test) "Middle" "Final" LNil))
         ($direct (gslt:compile-transform-route (route-test) "" "Full" LNil)))
   (stage-results $source $middle
     (gslt:transport-transform-proof $second $middle "")
     (gslt:transport-transform-proof $direct $source "")))
!(gslt:compile-transform-route (route-test) "" "Independent" LNil)
!(case (gslt:compile-transform-route (route-test) "" "Shared" LNil)
   (((CompiledRoute $map $before $after) (same-stage (== $before $after)))
    ($other $other)))
!(gslt:compile-transform-route (route-test) "" "Colliding" LNil)
(= (collection-case $key (CompiledRoute $map $before $after) $left $right)
   (case (gslt:run-stage-goal $before (prove "Term" $left ~> $right) "")
     ((($witness (proof proved (work $w)))
       (case (gslt:transport-transform-proof (CompiledRoute $map $before $after)
                (prove "Term" $left ~> $right $witness) "")
         (((Transported $claim)
           (case (gslt:run-stage-goal $after (read-proof $claim) "")
             ((((proof-reading $expanded) (proof checked (work $checked)))
               (collection-witness $key $witness (Transported $expanded)))
              ($bad (no-target-witness $key $bad)))))
          ($bad (no-target-witness $key $bad)))))
      ($other (no-source-witness $key $other)))))
!(collection-case bag (first-route) ("PoolBag" ("A") ("A") ("B") ("C"))
  ("PoolBag" ("A") ("C") ("Combined")))
!(collection-case set (first-route) ("PoolSet" ("A") ("B") ("C"))
  ("PoolSet" ("A") ("C") ("Combined")))
!(collection-case opened (first-route)
  ("Box" ((Free "Token") "header") ((Free "Token") "marker")
    (lam ("Box" ((Free "Token") "header") ((Free "Token") "marker")
      (lam ("PoolBag" ("A") ("Tag" ^1) ("Tag" ^0))))))
  ("Box" ((Free "Token") "header") ((Free "Token") "marker")
    (lam ("Box" ((Free "Token") "header") ((Free "Token") "marker")
      (lam ("PoolBag" ("Combined") ("Tag" ^0)))))))
!(collection-case quantified (first-route)
  ("Check" ("SetData" ("Tag" ("B")) ("Tag" ("A")))) ("Ok"))
!(collection-case quantified-under (first-route)
  ("CheckUnder" (lam ("SetData" ("Tag" ("B")) ("Tag" ^0) ("Tag" ("A"))))) ("Ok"))
!(collection-case quantified-nested (first-route)
  ("CheckBoth" ("SetData" ("Tag" ("B")) ("Tag" ("A")))) ("Ok"))
!(collection-case quantified-returned (first-route)
  ("CheckReturned" ("Harvest" ("SetData" ("Tag" ("B")) ("Tag" ("A"))))) ("Ok"))
!(collection-case quantified-vector (first-route)
  ("CheckTape" ("Tape" ("Tag" ("A")) ("Tag" ("B")) ("Tag" ("A")))) ("Ok"))
!(collection-case quantified-empty (first-route) ("Check" ("SetData")) ("Ok"))
!(let* (((CompiledRoute $map $before $after) (first-route))
         ($source (format-args "{{}}(collection-members \\"PickMember\\" (sorts (HashSet \\"Term\\") \\"Term\\"))\\n" ($before)))
         ($target (format-args "{{}}(collection-members \\"PickMember\\" (sorts (HashSet \\"Expr\\") \\"Expr\\"))\\n" ($after)))
         ($left ("Choose" ("SetData" ("B") ("A"))))
         (($witness (proof proved (work $w))) (gslt:run-stage-goal $source (prove "Term" $left ~> ("B")) ""))
         ($read (gslt:run-stage-goal $source (read-proof "Term" $left ~> ("B") $witness) ""))
         ((($tag $from $to $expanded) $status) $read))
   (member-results $witness $read
     (gslt:transport-transform-proof (CompiledRoute $map $source $target)
       (prove "Term" $left ~> ("B") $witness) "")
     (gslt:run-stage-goal $source (read-proof "Term" $left ~> ("A") $witness) "")
     (gslt:run-stage-goal $source (prove "Term" $left ~> ("B") $expanded) "")))
''')
    output = run(binary, driver).splitlines()
    [line] = [line for line in output if line.startswith("(stage-results ")]
    assert '"Local" (at 2 0)' in line and '"Local" (at 0 0)' in line, line
    assert '(prove "Expr" ("Frame" (lam ("Request" ^0)) ((Free "Token") "mark ?37") ((Free "Token") "Term"))' in line, line
    assert '(scope (sorts "Expr" "Expr") (lam (lam (step "Expr" ("Start" ^0) ("Finish" ^0)' in line, line
    assert line.count('(Transported (prove "Core"') == 2, line
    assert line.count('"Local" (at 1 0)') == 2, line
    first, second = line.split(' (Transported (prove "Core"', 1)[1].split(' (Transported (prove "Core"', 1)
    assert first + ")" == second, line
    assert any(line.startswith('(gslt:refused "the target theory lost a source declaration\'s origin" ') for line in output), output
    assert "(same-stage true)" in output, output
    assert any(line.startswith('(gslt:refused "a join of declarations that collide" ') for line in output), output
    for kind in ("bag", "set", "opened"):
        [evidence] = [line for line in output if line.startswith(f"(collection-witness {kind} ")]
        assert '(Transported (prove "Expr"' in evidence, evidence
        if kind == "bag":
            [chosen] = re.findall(r'\(at \(cut ([01]) 2\)\)', evidence)
            assert f'(at (cut 0 {2 + int(chosen)}))' in evidence, evidence
        if kind == "set":
            assert '(at (cut (keep 0) 1))' in evidence and '(at (cut 0 (keep 2)))' in evidence, evidence
        if kind == "opened":
            assert '(at 2 0 2 0 (cut 0 1))' in evidence and '(at 0 0 0 0 (cut 0 2))' in evidence, evidence
    for kind in ("quantified", "quantified-under", "quantified-nested", "quantified-returned",
                 "quantified-vector", "quantified-empty"):
        [evidence] = [line for line in output if line.startswith(f"(collection-witness {kind} ")]
        source, target = evidence.split(' (Transported (prove "Expr"', 1)
        source_order = re.findall(r'\(step "Term" \("Tag" (\(["AB]+\)|\^0)\)', source)
        target_order = re.findall(r'\(step "Expr" \("Tag" (\(["BZ]+\)|\^0)\)', target)
        if kind == "quantified-vector":
            assert source_order == ['("A")', '("B")', '("A")'], evidence
            assert target_order == ['("Z")', '("B")', '("Z")'], evidence
        elif kind == "quantified-empty":
            assert "(each-proof)" in source and "(each-at " in target, evidence
        else:
            assert source_order.index('("A")') < source_order.index('("B")'), evidence
            assert target_order.index('("B")') < target_order.index('("Z")'), evidence
            if kind == "quantified-under":
                assert '^0' in source_order and '^0' in target_order, evidence
            if kind == "quantified-nested":
                assert len(source_order) == len(target_order) == 4, evidence
            if kind == "quantified-returned":
                assert '"Release" (at' in source and '"Release" (at' in target, evidence
    [membership] = [line for line in output if line.startswith("(member-results ")]
    assert '(member-proof 1)' in membership and '(member-at ((HashSet "Term") ("A") ("B")) 1)' in membership, membership
    assert '(Transported (prove "Expr"' in membership and '(member-proof 0)' in membership, membership
    assert membership.count('(proof invalid-witness ') == 2, membership
    print("Authored changes transport scoped witnesses, collection cuts, and ordered premise citations.")


if __name__ == "__main__":
    main()
