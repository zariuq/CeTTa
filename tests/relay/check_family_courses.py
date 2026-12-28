"""Replay the questions induced by a declaration, not just its answer."""
import argparse
from pathlib import Path

from check_branch_questions import EXAMPLE
from check_principles import exact
from transport_support import ROOT, measure_cmd


ROUTE = ROOT / "examples/relay/route_questions.metta"
TREE = EXAMPLE.read_text().split("; --- SUMMARY ---", 1)[0] + "\n!(import! &self interface)\n"


def revised(binary):
    exact(binary, ROUTE,
          "(Travel (SameQuestions ((Id Nat (succ zero) (succ zero)) (Id Nat zero zero)) "
          "Reviewed zero (succ zero)) (Detour (Rejected question) (Keep ((Refl (succ zero)))) "
          "(Replace ((Refl zero))) (Rejected endpoints (Id Nat (succ zero) (succ zero)))) "
          "(NewQuestions ((Id Nat (succ zero) (succ zero)) (Id Nat (succ zero) (succ zero))) zero))")

    # Even though the first witness is still valid, the detour has
    # changed its remaining type. The entire old judgment cannot travel.
    exact(binary, ROUTE.read_text().split("; The course", 1)[0] + """
!(let* (((Stopped $why $left $part) (interface:course &revised &head &xs 3000000))
        ((Reviewed $key (Course $f $kept $domains $U) $article) $part)
        ($back (interface:carry-course &revised &origin $f $kept $part 3000000))
        ($stale (interface:carry-course &origin &price $f $kept $part 3000000))
        ($new (interface:replay-course &revised $f &ys $part 3000000))
        ($waiting (quote ((Refl (succ zero)) (Ref missing))))
        ((Stopped $why2 $rest $again) (interface:replay-course &revised $f $waiting $part 3000000)))
    (Prefix $back $stale $new $why2 (== $again $part)))
""", "(Prefix (Rejected question) (OriginRefused ChangedSignature) (Rejected question) "
          "(Residual unknown-definition (Id Nat (succ zero) (succ zero))) True)")


def branches(binary):
    program = TREE + """
(= (ask-probe $args)
  (let $r (interface:course &m &head $args 2000000)
    (case $r
       (((Reviewed $id (Course $h $us $domains $U) (Using $names $rows $p))
          (Done $names (== $us $args)
             (map-atom $domains $d (if (== (get-metatype $d) Expression) (car-atom $d) $d))))
        ((Stopped $why $left (Reviewed $id $call $p)) (Paused $why (size-atom $left)))
        ($bad $bad)))))
"""
    calls = ("args-leaf", "args-step", "args-step-conv", "args-br0", "args-br2", "args-nest",
             "bad-extra", "bad-wrong-idx", "bad-wrong-wit-step", "bad-wrong-wit-br", "bad-swap")
    exact(binary, program + "\n".join(f"!(ask-probe &{x})" for x in calls),
          "(Done () True (Nat QTree))",
          "(Done (AskType) True (Nat QTree Sigma Nat))",
          "(Done (AskType) True (Nat QTree Sigma Nat))",
          "(Done (AskType) True (Nat QTree Nat Sigma))",
          "(Done (AskType) True (Nat QTree Nat Sigma))",
          "(Done (AskType) True (Nat QTree Nat Nat))",
          "(Paused NotFunction 1)",
          "(Paused (Rejected type-mismatch (QTree (succ (succ zero)))) 1)",
          "(Paused (Rejected endpoints (Sigma Nat (Id Nat (idx 0) (succ (succ zero))))) 2)",
          "(Paused (Rejected endpoints (Sigma Nat (Id Nat (idx 0) (succ (succ (succ zero)))))) 1)",
          "(Paused (Rejected type-mismatch (Sigma Nat (Id Nat (idx 0) (succ (succ zero))))) 2)")


def replay(binary):
    exact(binary, TREE + """
!(let* (($r (interface:course &m &head &args-br2 2000000))
        ((Reviewed $id $call (Using $names $rows $proof)) $r)
        ($bad (quote (Reviewed $id $call (Using $names () $proof))))
        ($altered (quote (Reviewed $id $call (Using $names $rows (derivation bogus)))))
        ($stale (quote (Reviewed other $call (Using $names $rows $proof)))))
    (Replay (== $r (interface:replay-course &m &head &args-br2 $r 2000000))
            (interface:replay-course &m &head &args-br0 $r 2000000)
            (interface:replay-course &m &head &args-br2 $bad 2000000)
            (interface:replay-course &m &head &args-br2 $altered 2000000)
            (interface:replay-course &m &head &args-br2 $stale 2000000)
            (interface:replay-course &m &head &args-br2 $proof 2000000)
            (interface:course &m &head &args-br2 (Using ()) 2000000)
            (interface:course &m &head &args-br2 0)))
""", "(Replay True (Rejected question) (Rejected interface) (Outside response) ChangedSignature "
          "(Outside packet) (Pending selection) (Pending budget))")
    # These two heads elaborate alike but are different written questions.
    exact(binary, """
!(import! &self interface)
!(import-as! &self mathematics math)
(: pick (Definition (Pi x Nat (Pi y Nat Nat)) (fn x (fn y x))))
!(bind! &m (math:freeze))
!(bind! &a (quote (Ref pick zero)))
!(bind! &b (quote (App (Ref pick) zero)))
!(bind! &xs (quote (zero)))
!(let* (($p (interface:course &m &a &xs 1500000))
        ($r (interface:replay-course &m &b &xs $p 1500000)))
   (Alias $r (== $p (interface:replay-course &m &a &xs $p 1500000))))
""", "(Alias (Rejected question) True)")


def computed_sort(binary):
    exact(binary, """
!(import! &self theory)
!(bind! &T (quote (App (Ann (Pi n Nat (App (fn k Nat (Sort 0)) n)) (fn q Nat)) zero)))
!(let $t &T (theory:check ExplicitPaths (quote (checks zero $t)) 180000))
!(let $t &T (theory:check ExplicitPaths (quote (checks Nat $t)) 180000))
!(let $t &T (theory:check ExplicitPaths (quote (classifies Here $t Base)) 180000))
!(let $t &T (theory:check ExplicitPaths (quote (classifies Here $t (Up Base))) 180000))
""", "(Checked ExplicitPaths)", "(NotDerived ExplicitPaths)",
          "(Checked ExplicitPaths)", "(NotDerived ExplicitPaths)")


def bench(binary):
    """Include the original discovery and require an identical second packet."""
    for args, count in (("args-leaf", 2), ("args-br2", 4)):
        find = f"(interface:course &m &head &{args} 2000000)"
        verify = f"(interface:replay-course &m &head &{args} $first 2000000)"
        for what, again in (("discover", find), ("replay", verify)):
            source = TREE + f"""
!(let* (($first {find})
        ((Reviewed $id (Course $f $xs $ds $T) (Using $names $rows $p)) $first)
        ($second {again}))
   (Same (== $first $second) (== $xs &{args}) (size-atom $ds)))
"""
            expected = f"(Same True True {count})"
            exact(binary, source, expected)
            instructions, peak, seconds = measure_cmd(
                [str(binary), "--quiet", "--lang", "relay", "-e", source], 3, [f"[{expected}]"])
            print(f"{args} then {what}: {instructions} instructions, {peak} KiB, {seconds:.3f}s")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--bench", action="store_true")
    options = parser.parse_args()
    target = options.binary.resolve(strict=True)
    revised(target)
    branches(target)
    replay(target)
    computed_sort(target)
    print("PASS: revised route, 11 tree calls, replay boundary and computed classifiers")
    if options.bench:
        bench(target)
