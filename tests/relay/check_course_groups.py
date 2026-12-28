"""An ordered group of exact questions, one frame and distinct suffixes."""
import argparse
from pathlib import Path

from check_family_courses import TREE
from check_principles import exact
from check_question_course import numeral
from transport_support import ROOT, measure_cmd


PROGRAM = ROOT / "examples/relay/shared_questions.metta"
READ = TREE + """
(= (separate-readings $requests)
  (map-atom $requests (Ask $head $args)
    (let* (($r (interface:course &m $head $args 2000000))
           ($p (case $r (((Stopped $why $left $part) $part) ($ok $ok))))
           ((Reviewed $key $query $proof) $p)
           ($replayed (interface:replay-course &m $head $args $p 2000000))
           ($status (case $r (((Stopped $why $left $part) (quote (Stopped $why $left))) ($ok Done)))))
       (Entry $key $query $status (== $r $replayed)))))

(= (shared-readings $requests)
  (let* (($r (interface:courses &m $requests 6000000))
         ((Readings $p $status) $r)
         ((Reviewed $key (Courses $claims) $proof) $p)
         ($replayed (interface:replay-courses &m $requests $p 6000000))
         ($ok (== $r $replayed)))
     (map-atom (range-atom 0 (size-atom $claims)) $i
       (Entry $key (index-atom $claims $i) (index-atom $status $i) $ok))))
"""
MIXED = """
!(bind! &qs (let* (($h &head) ($a &args-leaf) ($b &args-step) ($c &args-br2)
                     ($d &args-nest) ($e &bad-wrong-wit-br) ($f &args-step-conv))
    (quote ((Ask $h $a) (Ask $h $b) (Ask $h $c) (Ask $h $d) (Ask $h $e) (Ask $h $f)))))
"""


def controls(binary):
    exact(binary, PROGRAM,
          "(Together (2 1 2) (Done (Stopped (Rejected endpoints (Id Nat (succ zero) (succ zero))) "
          "((Refl zero))) Done) (SameProof True) (Done (Stopped (Residual unknown-definition "
          "(Id Nat (succ zero) (succ zero))) ((Ref missing))) Done))")
    exact(binary, TREE + """
!(let* (($h &head) ($a &args-br2) ($b &args-step)
        ($q (quote ((Ask $h $a) (Ask $h $b))))
        ($swap (quote ((Ask $h $b) (Ask $h $a))))
        ($tail (cdr-atom $a))
        ($alias (quote ((Ask (App $h (succ (succ zero))) $tail) (Ask $h $b))))
        ((Readings $r $status) (interface:courses &m $q 4000000))
        ((Reviewed $id $call (Using $names $rows $proof)) $r)
        ($wrong (quote (Reviewed $id $call (Using $names $rows (derivation bogus)))))
        ($later (module:install (math:document
                   (quote ((Record (: extra (Definition Nat zero)))))))))
    (Controls (interface:replay-courses &m $swap $r 4000000)
       (interface:replay-courses &m $alias $r 4000000)
       (interface:replay-courses &m $q $wrong 4000000)
       (interface:replay-courses $later $q $r 4000000)
       (car-atom (interface:carry-courses &m $later $q $r 4000000))
       (interface:courses &m $q (Using ()) 4000000)
       (interface:courses &m $q 0)
       (interface:courses &m () 4000000)
       (interface:courses &m (quote (wrong)) 4000000)
       (interface:courses &m (quote ((Ask $h ($free)))) 4000000)))
""", "(Controls (Rejected question) (Rejected question) (Outside response) ChangedSignature "
          "Readings (Pending selection) (Pending budget) (Outside requests) (Outside request) (Outside open))")


def repeats(count):
    calls = []
    for i in range(count):
        v = numeral(i + 1)
        calls.append(f"(Ask $h ((succ (succ zero)) $t {numeral(i)} (Pair {v} (Refl {v}))))")
    return "!(bind! &qs (let* (($h &head) ($t &t-branch)) (quote (" + " ".join(calls) + "))))\n"


def compare(binary, label, queries, count, timing):
    # Compare complete stamped judgments, not counts or normal forms.
    source = READ + queries
    def program(which):
        return source + f"!(let $rs ({which}-readings &qs) " \
                        "(Results (size-atom $rs) (map-atom $rs (Entry $key $q $s $ok) $ok)))"
    want = f"[(Results {count} ({' '.join(['True'] * count)}))]"
    exact(binary, source + """
!(let* (($shared (shared-readings &qs)) ($each (separate-readings &qs)))
  (Same (== $shared $each) (size-atom $shared)
        (map-atom $shared (Entry $key $q $s $ok) $ok)))
""", f"(Same True {count} ({' '.join(['True'] * count)}))")
    for mode in ("shared", "separate"):
        script = program(mode)
        if timing:
            ins, rss, seconds = measure_cmd(
                [str(binary), "--quiet", "--lang", "relay", "-e", script], 3, [want])
            print(f"{label} {mode}: {ins} instructions, {rss} KiB, {seconds:.3f}s", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--bench", action="store_true")
    options = parser.parse_args()
    target = options.binary.resolve(strict=True)
    controls(target)
    compare(target, "mixed", MIXED, 6, options.bench)
    for count in ((1, 3, 6, 12) if options.bench else (2,)):
        compare(target, f"same-{count}", repeats(count), count, options.bench)
    print("PASS: exact scoped group, reply-dependent tree, mixed stops, order, alias and edit controls")
