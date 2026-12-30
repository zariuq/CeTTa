"""An ordered audience for shared, revisable application judgments."""
import argparse
import json
from pathlib import Path
from random import Random

from check_course_groups import MIXED
from check_family_courses import TREE
from check_principles import exact
from check_question_course import numeral
from transport_support import ROOT, check, measure_cmd, run


PROGRAM = ROOT / "examples/relay/keep_questions.metta"
DESKS = PROGRAM.read_text().split("; Proofs counts", 1)[0]
BASE = """
; Several requests, one declaration, distinct observations.
!(import! &self interface)
!(import-as! &self mathematics math)
(: ticket (Definition (Pi n Nat (Pi w (Id Nat n n) Nat)) (fn n (fn w n))))
!(bind! &m (math:freeze))
"""
# Covers are local. Only explicitly exported pieces go through full
# replay. Every visible observation includes the current stamp.
DRIVER = """
(= (full $qs)
   (let (Readings (Reviewed $key $claims $proof) $status)
       (interface:courses &m $qs 6000000)
     (quote (Current $key $claims $status))))
(= (evolve $read $turns)
   (if (== $turns ()) ()
     (let* ((($qs $tail) (decons-atom $turns))
            ((Portfolio $cost $current $next) (App $read (Revise &m $qs 6000000))))
        (cons-atom (quote (Visit $cost $current)) (evolve $next $tail)))))
(= (trace $initial $turns)
   (let (Portfolio $cost $current $read) (interface:portfolio &m $initial 6000000)
     (cons-atom (quote (Visit $cost $current)) (evolve $read $turns))))
(= (updates $initial $turns)
   (map-atom (trace $initial $turns) (Visit $cost $current) $current))
(= (joint $initial $turns)
   (map-atom (cons-atom $initial $turns) $qs (full $qs)))
"""


def controls(binary):
    exact(binary, PROGRAM,
          "(Edited (Proofs 0 3) (Recheck ((Ref fare))) (Proofs 3 0) (Proofs 3 1) (Proofs 3 1) "
          "(Done (Stopped (Rejected endpoints (Id Nat (Ref mark) zero)) ((Refl zero))) Done "
          "(Stopped (Residual unknown-definition (Id Nat (succ zero) (succ zero))) "
          "((Ref missing))) Done) (Proofs 4 0) True)",
          "(Visible (Proofs 2 0) (2 1) (Pending budget) (Proofs 1 1) (1 1) "
          "(Replay True) (Proofs 2 0) True)")
    exact(binary, DESKS + """
(= (alter $m (Cover $id $ask $pieces) $ps)
   (interface:open-portfolio $m &orders (quote (Cover $id $ask $ps)) 1200000))
!(let* (((Portfolio $_ $_2 $read) (interface:portfolio &old &orders 1200000))
        ($packet (App $read Archive))
        ((Cover $key $ask ((Reviewed $id $part (Using $names $slots $proof)) $other)) $packet)
        ($broken (quote (Reviewed $id (Courses (bad)) (Using $names $slots $proof))))
        ($fake (quote (Reviewed $id $part (Using $names $slots (derivation bogus))))))
   (Invalid (alter &old $packet bad) (alter &old $packet (quote (bad)))
     (alter &old $packet (quote ($broken $other))) (alter &old $packet (quote ($fake $other)))
     (alter &old $packet (quote ($other))) (interface:open-portfolio &old &orders $packet 0)))
""", "(Invalid (Outside portfolio) (Outside packet) (Outside request) (Outside response) "
          "(Missing ((Course (Ref ticket) (zero (Refl zero)) (Nat (Id Nat zero zero)) Nat) "
          "(Course (Ref ticket) ((succ zero)) (Nat) (Pi (Id Nat (succ zero) (succ zero)) Nat)))) "
          "(Pending budget))")
    exact(binary, DESKS + """
!(let* (((Portfolio $_i $first $visit) (interface:portfolio &old &orders 1200000))
        ($packet (App $visit Archive))
        ((Cover $id $ask ($a $b)) $packet)
        ($mangled (quote (Cover $id $ask ($a $a))))
        ($swap (quote (Cover $id $ask ($b $a)))))
   (Refusals (interface:open-portfolio &price &orders $packet 1200000)
     (interface:open-portfolio &old &revised $packet 1200000)
     (car-atom (interface:open-portfolio &old &orders $mangled 1200000))
     (index-atom (interface:open-portfolio &old &orders $swap 1200000) 1)
     (App $visit (Revise &changed &orders 0))
     (App $visit (At &old (quote ((Ask (Ref fare) ($open))))))
     (App $visit (At &old ())) (App $visit (At &old (quote (bad))))
     (App $visit (quote (Reviewed $id $ask $a)))))
""", "(Refusals ChangedSignature (Rejected question) Missing (Proofs 3 0) "
          "(Pending budget) (Outside open) (Outside requests) (Outside request) (Outside revision))")
    exact(binary, DESKS + """
!(let* (($id (quote (App (fn x Nat x) zero)))
        ($same (quote ((Ask (Ref ticket) ($id (Refl $id))))))
        ($plain (quote ((Ask (Ref ticket) (zero (Refl zero))))))
        ((Portfolio $i $v $visit) (interface:portfolio &old $plain 900000))
        ((Portfolio $cost $current $next) (App $visit (Revise &old $same 900000))))
   (Alias $cost (car-atom (App $next (At &old $plain)))))
""", "(Alias (Proofs 0 1) Missing)")
    # The extracted single article must match a fresh one exactly,
    # including the term dictionary. Displaying fewer rows is not enough.
    exact(binary, DESKS + """
!(bind! &new (quote ((Ask (Ref ticket) (zero (Refl zero))) (Ask (Ref ticket) (zero (Refl zero))))))
!(let* (((Portfolio $_i $all $visit) (interface:portfolio &old &orders 1200000))
        ((Portfolio $cost $current $subset) (App $visit (At &old &new)))
        ((Cover $id $ask ((Reviewed $_key (Courses $wider) $_wide))) (App $subset Archive))
        ((Extracted $work (Cover $stamp $expected ((Reviewed $k (Courses $kept) $proof))))
           (App $subset (Extract 1200000)))
        ((Readings (Reviewed $fresh (Courses $singles) $direct) $status)
          (interface:courses &old (cons-atom (car-atom &new) ()) 1200000)))
   (JustOne $cost $work (size-atom $wider) (size-atom $kept)
     (== $id $stamp) (== $k $fresh) (== $kept $singles) (== $proof $direct)
     (== $ask $expected)))
""", "(JustOne (Proofs 1 0) (Proofs 0 1) 2 1 True True True True True)")
    exact(binary, TREE + MIXED + """
!(let* (((Portfolio $i $first $visit) (interface:portfolio &m &qs 6000000))
        ($twice (cons-atom (index-atom &qs 5) &qs))
        ((Portfolio $cost $current $next) (App $visit (At &m $twice)))
        ((Readings (Reviewed $k $calls $_p) $how) (interface:courses &m $twice 6000000))
        ((Portfolio $_z $restored $last)
           (interface:open-portfolio &m $twice (App $next Archive) 6000000)))
  (Nested $i $cost (== $current (quote (Current $k $calls $how))) (== $restored $current)))
""", "(Nested (Proofs 0 6) (Proofs 6 0) True True)")


def sequence(xs):
    return "(" + " ".join(xs) + ")"


def ticket(n, kind):
    """Desired reading and actual stopping reason are different observations."""
    x = numeral(n)
    t = f"(Id Nat {x} {x})"
    y = {"good": f"(Refl {x})", "wrong": f"(Refl {numeral(n + 1)})",
         "unknown": "(Ref missing)"}[kind]
    q = f"(Ask (Ref ticket) ({x} {y}))"
    if kind == "good":
        return q, f"(Course (Ref ticket) ({x} {y}) (Nat {t}) Nat)", "Done"
    why = "Rejected endpoints" if kind == "wrong" else "Residual unknown-definition"
    return q, f"(Course (Ref ticket) ({x}) (Nat) (Pi {t} Nat))", f"(Stopped ({why} {t}) ({y}))"


def series(stamp, sessions):
    """Treat each proof block as indivisible; drop it when its last client leaves."""
    blocks, requests, trace, records = [], [], [], []
    for group in sessions:
        qs, claims, stops = zip(*(ticket(n, kind) for n, kind in group), strict=True)
        requested = set(claims)
        blocks = [b for b in blocks if requested & b]
        keep = requested.intersection(set().union(*blocks))
        new = requested - keep
        if new:
            blocks.append(new)
        requests.append(sequence(qs))
        record = f"(Current {stamp} (Courses {sequence(claims)}) {sequence(stops)})"
        records.append(record)
        trace.append(f"(Visit (Proofs {len(keep)} {len(new)}) {record})")
    args = f"(quote {requests[0]}) (quote {sequence(requests[1:])})"
    return args, sequence(trace), sequence(records)


def run_cases(binary, bench):
    key, = run(binary, BASE + "!(let (Signature $i) (math:stamp &m) $i)")
    stamp = key[1:-1]
    check(len(json.loads(stamp)) == 64, key)
    rng = Random(233)
    kinds = ("good", "wrong", "unknown")
    for _ in range(3):
        sessions = [[(rng.randrange(4), rng.choice(kinds)) for _ in range(rng.randrange(1, 7))]
                    for _ in range(6)]
        args, trace, _ = series(stamp, sessions)
        exact(binary, BASE + DRIVER + f"!(trace {args})", trace)
    trials = [(3, 3, 1, False), (3, 2, 3, True)]
    if bench:
        trials = [(1, 6, 1, True), (6, 6, 1, True), (12, 6, 1, True), (6, 6, 6, True),
                  (12, 6, 1, False), (16, 10, 1, False)]
    for size, changes, churn, alternate in trials:
        edit = [t % 2 if alternate else t for t in range(changes + 1)]
        sessions = [[(n if n < size - churn else n + edit[turn] * churn, "good")
                     for n in range(size)] for turn in range(changes + 1)]
        args, _, expected = series(stamp, sessions)
        for mode in ("joint", "updates"):
            source = BASE + DRIVER + f"!({mode} {args})"
            exact(binary, source, expected)
            if bench:
                ins, rss, sec = measure_cmd(
                    [str(binary), "--quiet", "--lang", "relay", "-e", source], 3, [f"[{expected}]"])
                label = "alternate" if alternate else "novel"
                print(f"{label} {size} {changes} {churn} {mode} {ins} {rss} {sec:.4f}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--bench", action="store_true")
    options = parser.parse_args()
    target = options.binary.resolve(strict=True)
    controls(target)
    run_cases(target, options.bench)
    print("PASS: dependent proof reuse, edited frames, import, higher-order trees and 18 ticket groups")
