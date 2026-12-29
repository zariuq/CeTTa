#!/usr/bin/env python3
"""Replay a scoped witness across authored sort and constructor changes."""

import argparse
import json
from pathlib import Path

from check_contextual_gslt import run
from transform_program import trees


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
   (((CompiledRoute $map $before $after) (same-stage (== (gslt:action-code $before) (gslt:action-code $after))))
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
               (let (prove $s $x $op $y $new) $expanded
                 (collection-witness $key (prove "Term" $left ~> $right $witness) (Transported $expanded)
                   (gslt:run-stage-goal $after (check-proof (prove $s $x $op $y $witness)) ""))))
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
         ((Ok $source) (gslt:with-providers $before
                           (LCons (collection-members "PickMember" (sorts (HashSet "Term") "Term")) LNil)))
         ((Ok $target) (gslt:with-providers $after
                           (LCons (collection-members "PickMember" (sorts (HashSet "Expr") "Expr")) LNil)))
         ($left ("Choose" ("SetData" ("B") ("A"))))
         (($witness (proof proved (work $w))) (gslt:run-stage-goal $source (prove "Term" $left ~> ("B")) ""))
         ($read (gslt:run-stage-goal $source (read-proof (prove "Term" $left ~> ("B") $witness)) ""))
         (((proof-reading $expanded) $status) $read))
   (member-results $witness $read
     (gslt:transport-transform-proof (CompiledRoute $map $source $target)
       (prove "Term" $left ~> ("B") $witness) "")
     (gslt:run-stage-goal $source (read-proof (prove "Term" $left ~> ("A") $witness)) "")
     (gslt:run-stage-goal $source (check-proof (prove "Term" $left ~> ("B") $expanded)) "")))
''')
    output = run(binary, driver).splitlines()
    cases = trees("\n".join(output))
    assert len(cases) == 15 and cases[0] == "true", cases
    _, stage, lost, shared, colliding, *collections, member = cases
    tag, initial, middle, through, direct = stage
    assert tag == "stage-results" and through == direct and direct[0] == "Transported", stage
    final = direct[1]
    header, marker = [[["Free", '"Token"'], name] for name in ('"Term"', '"mark ?37"')]

    def word(claim):
        assert len(claim) == 6 and claim[0] == "prove" and claim[3] == "~>", claim
        tag, rows = claim[-1]
        assert tag == "recorded" and rows[0] == "steps" and len(rows) > 1, claim
        return [(int(i), json.loads(name)) for i, name in rows[1:]]

    def labels(claim):
        return [name for _, name in word(claim)]

    for position, head in [(2, '"Request"'), (4, '"Reply"')]:
        body = ["lam", [head, "^0"]]
        assert initial[1] == '"Term"' and initial[position] == ['"Box"', header, marker, body], initial
        assert middle[1] == '"Expr"' and middle[position] == ['"Frame"', body, marker, header], middle
        assert final[1] == '"Core"' and final[position] == ['"Packet"', marker, body, header], final
    for claim in (initial, middle, final):
        assert labels(claim)[2:5] == ["Body", "Local", "Base"], claim
    assert lost[:2] == ["gslt:invalid", json.dumps("the target theory lost a source declaration's origin")], lost
    assert shared == ["same-stage", "true"], shared
    assert colliding[:2] == ["gslt:invalid", '"a join of declarations that collide"'], colliding

    def rejected(check):
        [row] = check
        assert row[:2] == ["proof", "invalid-witness"], check

    cuts = {"bag": ("BagPart", "JoinBag"), "set": ("SetPart", "JoinSet"), "opened": ("BagPart", "JoinTagged")}
    visits = {"quantified": 2, "quantified-under": 3, "quantified-nested": 4,
              "quantified-returned": 2, "quantified-vector": 3, "quantified-empty": 0}
    assert sorted(row[1] for row in collections) == sorted([*cuts, *visits]), collections
    for tag, key, source, (result, target), old in collections:
        assert tag == "collection-witness" and result == "Transported", (tag, result)
        assert source[1] == '"Term"' and target[1] == '"Expr"', key
        path = labels(target)
        assert labels(source) == path, key
        if key in cuts:
            site, action = cuts[key]
            i = path.index(site)
            assert path[i+1] == action, path
            assert word(source)[i] != word(target)[i], key
            rejected(old)
            if key == "opened":
                assert path[2:i] == ["Body", "Body"], path
                opened = target[2][1][1][1][1]
                assert opened == ['"PoolBag"', ['"Z"'], ['"Tag"', "^1"], ['"Tag"', "^0"]], opened
                assert target[4][1][1][1][1] == ['"PoolBag"', ['"Combined"'], ['"Tag"', "^0"]]
            else:
                copies = 2 if key == "bag" else 1
                assert target[2][1:] == [['"Z"']] * copies + [['"B"'], ['"C"']], target
                assert target[4][1:] == [['"Z"'], ['"C"'], ['"Combined"']], target
            continue
        assert path.count("Visit") == path.count("reading.each.witness") == visits[key], path
        assert path.count("reading.each.empty") == (3 if key == "quantified-nested" else 1), path
        data = target[2][1]
        if key == "quantified-vector":
            assert data == ['"Tape"', ['"Tag"', ['"Z"']], ['"Tag"', ['"B"']], ['"Tag"', ['"Z"']]], data
            assert path.count("reading.each.vector") == 3, path
            continue
        if key == "quantified-returned":
            assert "Release" in path and data[0] == '"Harvest"', target
            data = data[1]
        if key == "quantified-under":
            assert data[0] == "lam" and data[1][2] == ['"Tag"', "^0"], data
            data = data[1]
        assert data[0] == '"SetData"', data
        if visits[key]:
            assert data[1] == ['"Tag"', ['"B"']] and data[-1] == ['"Tag"', ['"Z"']], data
        else:
            assert len(data) == 1, data

    tag, witness, ((read, source), ok), (moved, target), forged, nested = member
    assert tag == "member-results" and read == "proof-reading" and source[-1] == witness, member
    assert ok[:2] == ["proof", "checked"] and moved == "Transported", member
    assert source[4] == target[4] == ['"B"'] and target[1] == '"Expr"', member
    assert (1, "stage.provider.0.member") in word(source), source
    assert (0, "stage.provider.0.member") in word(target), target
    rejected(forged)
    rejected(nested)
    print("Authored changes transport scoped witnesses, collection cuts, and ordered premise citations.")


if __name__ == "__main__":
    main()
