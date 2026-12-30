"""Recheck scoped questions locally, replay portable evidence on import."""
import argparse
import json
from pathlib import Path

from check_family_courses import TREE
from check_principles import exact
from transport_support import ROOT, check, measure_cmd, run


PROGRAM = ROOT / "examples/relay/which_proof_survives.metta"
MIXED = ROOT / "examples/relay/shared_questions.metta"
BRANCH = TREE + """
!(import-as! &self numerals nat)
!(bind! &hold (let* (($h &head) ($a &args-br2)) (quote ((Ask $h $a)))))
(= (spare $i)
   (let $x (nat:term $i)
     (module:install (math:document (quote ((Record (: extra (Definition Nat $x)))))))))

(= (recheck $m (Readings (Reviewed $id $ask $article) $status))
   (let (Signature $stamp) (math:stamp $m)
     (interface:replay-courses $m &hold (quote (Reviewed $stamp $ask $article)) 3000000)))
(= (reuse $m $read)
   (let (Retained Reused $view $next) (App $read (At $m &hold)) $view))

(= (compared $count)
   (let* (($start (interface:courses &m &hold 3000000))
          ((Retained Built $first $read) (interface:retain-courses &m &hold 3000000)))
     (Agreed (== $start $first)
       (map-atom (range-atom 0 $count) $i
          (let $module (spare $i)
            (let* (($hit (reuse $module $read)) ($fresh (recheck $module $start))
                   ($a (source:write atoms (quote (Source (Record $hit)))))
                   ($b (source:write atoms (quote (Source (Record $fresh))))))
               (and (== $a $b) (and (== $hit $fresh) (== (get-metatype $a) Grounded)))))))))

(= (check-record (Readings (Reviewed $id $claims $proof) $status))
    (case $status (((Done) $id) ($other Unexpected))))
(= (retained $count)
   (let (Retained Built $first $read) (interface:retain-courses &m &hold 3000000)
     (map-atom (range-atom 0 $count) $i (check-record (reuse (spare $i) $read)))))
(= (ordinary $count)
   (let $start (interface:courses &m &hold 3000000)
     (map-atom (range-atom 0 $count) $i (check-record (recheck (spare $i) $start)))))
"""


def controls(binary):
    exact(binary, PROGRAM,
          "(Trip (Price Reused zero (succ zero)) (SameValue (Rejected interface) Rebuilt zero zero) "
          "(ChangedInput (Rejected question) Rebuilt (Accepted (zero)) "
          "((Stopped (Rejected endpoints (Id Nat (Ref mark) zero)) ((Refl zero))))) "
          "(Original True) (Current True))")
    exact(binary, MIXED.read_text().split("; The two complete", 1)[0] + """
!(let* (((Retained Built $before $visit) (interface:retain-courses &m &calls 900000))
        ((Retained Reused $after $new) (App $visit (At &m &later)))
        ((Readings $p $first) $before)
        ((Readings $q $now) $after)
        ((Retained Opened $view $again) (interface:open-courses &m &calls $p 900000)))
    (Same (== $p $q) (== $first $now) (== $before $view)
       (== $after (index-atom (App $again (At &m &later)) 2))))
""", "(Same True False True True)")
    header = PROGRAM.read_text().split("(= (amount", 1)[0]
    exact(binary, header + """
!(let* (((Retained Built $before $visit) (interface:retain-courses &old &qs 1200000))
        ((Readings $packet $first) $before)
        ((Reviewed $id $ask (Using $names $rows $proof)) $packet)
        ($false (quote (Reviewed $id $ask (Using $names $rows (derivation bogus)))))
        (($q) &qs)
        ($other (quote ((Ask (App (Ref fare) zero) ((Refl zero))))))
        ($twice (quote ($q $q)))
        ($read (interface:open-courses &old &qs $packet 1200000)))
   (Refusals
     (interface:open-courses &price &qs $packet 1200000)
     (interface:open-courses &old &qs $false 1200000)
     (interface:open-courses &old &qs $packet 0)
     (interface:open-courses &old &qs (quote (Retained Built $before Here)) 1200000)
     (index-atom $read 1)
     (App $visit (At &old $other))
     (App $visit (At &old $twice))
     (App $visit (Revise &same &qs 0))
     (App $visit (quote (Retained $id $ask $proof)))
     (App $visit (At &old (quote ((Ask (Ref fare) ($open))))))))
""", "(Refusals ChangedSignature (Outside response) (Pending budget) (Outside packet) "
          "Opened (Rejected question) (Rejected question) (Pending budget) "
          "(Outside revision) (Outside open))")


def compare(binary, count, timing):
    # The replay route does not pay for replay at the origin on each edit.
    exact(binary, BRANCH + f"!(compared {count})", "(Agreed True (" + " ".join(["True"] * count) + "))")
    expected = None
    for mode in ("ordinary", "retained"):
        source = BRANCH + f"!({mode} {count})"
        result = run(binary, source)
        check(len(result) == 1 and result[0].startswith("[(") and result[0].endswith(")]"), result)
        ids = [json.loads(s) for s in result[0][2:-2].split()]
        check(len(ids) == len(set(ids)) == count and all(len(k) == 64 for k in ids), result)
        if expected is not None:
            check(result == expected, (expected, result))
        expected = result
        if timing:
            ins, rss, sec = measure_cmd(
                [str(binary), "--quiet", "--lang", "relay", "-e", source], 3, expected)
            print(f"{count} {mode} {ins} {rss} {sec:.4f}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--bench", action="store_true")
    options = parser.parse_args()
    target = options.binary.resolve(strict=True)
    controls(target)
    for count in ((1, 4, 12) if options.bench else (2,)):
        compare(target, count, options.bench)
    print("PASS: revised declarations, exact destination packets, current suffixes and replay controls")
