"""Retain the template, recheck the operation, never copy a previous answer."""
import argparse
from itertools import product
from pathlib import Path

from check_changing_fold import example_parts, peano_to_int
from check_principles import exact
from check_two_index_reasons import example_parts as gauge_parts
from transport_support import ROOT, S, check, parse_row, run


SOURCE = ROOT / "examples/relay/fold_revision.metta"
TRACK = SOURCE.read_text().split("; Changing stop", 1)[0]
TREES = example_parts()[0]


def changed_dependencies(binary):
    row, = run(binary, TREES + """
!(let* (((Retained Built (Prepared $A $f) $rev)
           (interface:retain-layer &before &head 0))
        ($bad (App $rev (At &incompatible &head)))
        ((Retained $hit (Prepared $B $g) $back) (App $rev (At &after &head)))
        ((Retained $restored (Prepared $C $h) $next) (App $back (At &before &head)))
        ((Prepared $fresh $new-run) (interface:prepare-layer &after &head 0))
        ($pre (math:reviewer &before)) ($post (math:reviewer &after)))
   (Moved (car-atom $bad) $hit $restored (== $B $fresh) (== $A $C)
     (map-atom (&subject &sibling &child-fan &child-tag) $s
        (let* (($old (App $f $s)) ($current (App $g $s))
               ((Step $ko $xo $To $uo) $old) ((Step $kn $xn $Tn $un) $current))
           (At (== $uo $un) (not (== $ko $kn)) (== $current (App $new-run $s))
              (== $old (App $h $s)) (norm-in $pre $uo) (norm-in $post $un))))))
""")
    tag, failure, hit, restored, fresh, same, observations = parse_row(row)
    check((tag, failure, hit, restored, fresh, same) ==
          tuple(map(S, ["Moved", "OperationRefused", "Reused", "Reused", "True", "True"])), row)
    for result, new in zip(observations, [4, 3, 4, 6], strict=True):
        check(result[:-2] == (S("At"),) + (S("True"),) * 4, result)
        check((peano_to_int(result[-2]), peano_to_int(result[-1])) == (3, new), result)


def portable_steps(binary):
    # The outer step can be proved without unfolding f or g. A full
    # derivation that includes their bodies does not travel unchanged.
    exact(binary, TREES + """
!(let* (($ask (apply-head &head &child-tag))
        ($old (interface:layer &before $ask (Using ()) 4000000))
        ($wide (interface:layer &before $ask 4000000))
        ((Layer $key $src $T $out (Using $names $rows $proof)) $old)
        ($new (interface:carry-layer &before &after $ask $old 4000000)))
    (Result (car-atom $old) (car-atom $new)
      (interface:replay-layer &after $ask $old 4000000)
      (interface:carry-layer &before &after $ask $wide 4000000)
      (interface:carry-layer &after &before $ask $old 4000000)
      (car-atom (interface:carry-layer &before &incompatible $ask $old 4000000))
      (interface:replay-layer &before $ask (quote (Layer $key $src $T $out (Using () () $proof))) 4000000)
      (interface:replay-layer &before $ask (quote (Layer $key $src $T $out (Using (bad) $rows $proof))) 4000000)
      (interface:carry-layer &before &after $ask (quote (Layer $key $src $T zero (Using () $rows $proof))) 4000000)
      (== $old (interface:carry-layer &after &before $ask $new 4000000))))
""", "(Result Layer Layer ChangedSignature (Rejected article) (OriginRefused ChangedSignature) "
          "SourceRefused (Rejected interface) (Outside definitions) (OriginRefused (Rejected article)) True)")
    # A named length is different: conversion at the constructor index
    # needs the equation. Even an equivalent new body needs fresh evidence.
    exact(binary, """
!(import! &self interface)
!(import-as! &self mathematics math)
(= (length-test $n)
   (module:install (quote (Source
    (Record (: Vec (Inductive 1 (Pi A (Sort 0) (Pi n Nat (Sort 0)))
            (Constructors
              (vnil (Pi A (Sort 0) (Vec A zero)))
              (vcons (Pi A (Sort 0)
                (Pi n Nat (Pi hd A (Pi tl (Vec A n) (Vec A (succ n)))))))))))
    (Record (: depth (Definition Nat $n)))))))
!(bind! &m (length-test (succ zero)))
!(bind! &alias (length-test (quote (Fst (Pair (succ zero) zero)))))
!(bind! &short (length-test zero))
!(bind! &t (quote (IndG Vec (Params Nat) (fn i (fn v Nat))
     (Cases (Case vnil zero) (Case vcons (fn k (fn h (fn t (fn ih (succ ih)))))))
     (Indices (Ref depth)) (vcons Nat zero (succ (succ zero)) (vnil Nat)))))

!(let* (($p (interface:layer &m &t (Using (depth)) 1800000))
        ($carried (interface:carry-layer &m &alias &t $p 1800000)))
  (Vector (car-atom $p)
      (== $p (interface:replay-layer &m &t $p 1800000))
      (interface:layer &m &t (Using ()) 1800000)
      (interface:layer &m &t (Using (depth depth)) 1800000)
      (interface:layer &m &t (Using depth) 1800000)
      $carried (not (== (math:stamp &m) (math:stamp &alias)))
      (car-atom (interface:layer &alias &t (Using (depth)) 1800000))
      (car-atom (interface:carry-layer &m &short &t $p 1800000))))
!(import! &self reasons)
!(bind! &ask (FirstStep &t))
!(let* (($h (reasons:search &m &ask 1800000))
        ((Page ((Reason $names $p)) $how) (take $h 1)))
   (Discover $names $how (take $h 1)
      (reasons:carry &m &alias &ask (Reason $names $p) 1800000)
      (reasons:carry &m &m &ask (Reason () $p) 1800000)
      (reasons:carry &m &m &ask (quote (Reason $unknown $p)) 1800000)
      (take (reasons:search &m &ask 0) 1)
      (take (reasons:search &m (quote (FirstStep $x)) 1800000) 1)
      (reasons:value-claim &m (quote $x))))
""", "(Vector Layer True (Pending selection) (Outside definitions) (Outside definitions) "
          "(Rejected interface) True Layer SourceRefused)",
          "(Discover (depth) more (Page ((Unresolved (Without (depth)) (Residual body-check))) complete) "
          "(Rejected interface) (Rejected support) (Outside reason) "
          "(Page ((Unresolved (Without ()) (Pending budget))) complete) "
          "(Page ((Unresolved (Without ()) (Outside open))) complete) (Outside open))")
    exact(binary, TREES + """
!(let* (((IndG $name $params $P $cases $two) &head)
        ($prefix (quote (IndG $name $params $P $cases)))
        ((Retained Built (Family $M $at) $move) (interface:retain-layer &before $prefix 0))
        ((Retained $hit (Family $N $now) $to) (App $move (At &after $prefix)))
        ((Prepared $A $leaf) (App $now (Indices zero)))
        ((Prepared $B $deep) (App $now $two))
        ((Retained $hit2 (Prepared $C $direct) $again) (App $to (At &after &head))))
   (Later $hit $hit2 (== $B $C) (== (App $deep &subject) (App $direct &subject))
       (car-atom (App $leaf (tag Nat zero))) (car-atom (App $leaf &subject))
       (car-atom (App $deep (tag Nat zero))) (car-atom (App $deep &subject))
       (App $now (Indices)) (App $now (quote (Indices $x)))))
""", "(Later Reused Reused True True Step SourceRefused SourceRefused Step (Outside arity) (Outside indices))")


def observations(binary):
    # All four next steps travel. Only the sibling's old value travels.
    exact(binary, TREES + """
!(import! &self reasons)
(= (why $claim)
   (let* (($h (reasons:search &before $claim 4000000))
          ((Page ((Reason $names $p)) $how) (take $h 1))
          ($after (reasons:carry &before &after $claim (Reason $names $p) 4000000)))
     (Via $names $how (car-atom $after))))
!(map-atom (&subject &sibling &child-fan &child-tag) $s
    (let $x (apply-head &head $s)
       (Calls (why (FirstStep $x)) (why (reasons:value-claim &before $x)))))
""", "((Calls (Via () complete Reason) (Via (f) more SourceRefused)) "
          "(Calls (Via () complete Reason) (Via () complete Reason)) "
          "(Calls (Via () complete Reason) (Via (f) more SourceRefused)) "
          "(Calls (Via () complete Reason) (Via (g) more SourceRefused)))")


def alternative_indices(binary):
    exact(binary, gauge_parts()[0] + """
!(import! &self reasons)
!(bind! &front
  (let* (((Ready $w) (reasons:retain &start (FirstStep &x) 2000000))
         ((Yield $first $c) (App $w Next))
         ((Yield $second $q) (App $c Next)))
    $q))
!(map-atom (&rev-f &rev-right &rev-both) $m
   (let* (((Revised $stays (Lost $lost) $w) (App &front (At $m 2000000)))
          ($verified (map-atom (App $w Evidence) (Reason $s $p)
                       (== $p (interface:replay-layer $m &x $p 2000000)))))
     (Observed $stays (map-atom $lost (Drop $n $why) $n) $verified)))
!(App &front View)
""", "((Observed (Kept ((left right))) ((f)) (True)) (Observed (Kept ((f))) ((left right)) (True)) "
          "(Observed (Kept ()) ((left right) (f)) ()))",
          "(Frontier (Known ((left right) (f))) (Unresolved ()) (Next (Without (f left))))")
    # The input proof survives a change of f. It does not fix the
    # returned number. Conversely, changing one input leaves f usable.
    exact(binary, gauge_parts()[0] + """
!(import! &self reasons)
(= (observations $q)
  (let* (($h (reasons:search &start $q 2000000))
         ((Page $xs $how) (take $h 8)))
    (Found $how (map-atom $xs $r
       (case $r
          (((Reason $names $p)
             (Via $names
                (map-atom (&rev-f &rev-right &rev-both) $m
                   (car-atom (reasons:carry &start $m $q $r 2000000)))))
           ($bad $bad)))))))
!(observations (FirstStep &x))
!(observations (reasons:value-claim &start &x))
""", "(Found complete ((Via (f) (Rejected Reason SourceRefused)) "
          "(Via (left right) (Reason Rejected SourceRefused)) "
          "(Unresolved (Without (f left)) (Residual body-check)) "
          "(Unresolved (Without (f right)) (Residual body-check))))",
          "(Found complete ((Via (f) (SourceRefused Reason SourceRefused)) "
          "(Unresolved (Without (f)) (Residual body-check))))")
    # A body already hidden from the proof can become opaque in
    # the module. An exposed body cannot.
    exact(binary, gauge_parts()[0] + """
!(bind! &hidden
  (let (Answers ((Declarations $nat $gauge $left (: right (Definition $T $v)) $f)))
       (module:query &start (quote (type:declarations)))
    (module:install (quote (Source (Record $gauge) (Record $left)
                           (Record (: right (Opaque $T $v))) (Record $f))))))
!(let* (($p (interface:layer &start &x (Using (f)) 2000000))
        ($q (interface:layer &start &x (Using (left right)) 2000000))
        ($next (interface:carry-layer &start &hidden &x $p 2000000)))
    (Hidden (car-atom $next)
       (car-atom (interface:layer &hidden &x (Using (f)) 2000000))
       (interface:carry-layer &start &hidden &x $q 2000000)
       (== $p (interface:carry-layer &hidden &start &x $next 2000000))))

!(let* (($p (interface:layer &start &x (Using (f)) 2000000))
        ($q (interface:layer &start &x (Using (right left)) 2000000))
        ((Layer $id $call $T $out (Using $names $rows $proof)) $q))
    (Cross $names (interface:replay-layer &rev-f &x $p 2000000)
       (interface:replay-layer &rev-f &x $q 2000000)
       (== $q (interface:replay-layer &start &x $q 2000000))
       (interface:replay-layer &start &x
         (quote (Layer $id $call $T $out (Using (right left) $rows $proof))) 2000000)))
""", "(Hidden Layer Layer (Outside definitions) True)",
          "(Cross (left right) ChangedSignature ChangedSignature True (Rejected interface))")
    # The predecessor function agrees at zero and one without being
    # constant. Change one to two and the index agreement disappears.
    exact(binary, gauge_parts()[0] + """
!(bind! &prior (quote (fn x (IndG Nat (Params) (fn i Nat)
        (Cases (Case zero zero) (Case succ (fn k (fn ih k)))) (Indices) x))))
!(bind! &pred (make-mod zero (succ zero) &prior))
!(bind! &two (make-mod zero (succ (succ zero)) &prior))
!(import! &self reasons)
!(let $t &x
   (Check (norm-in (math:reviewer &pred) $t) (norm-in (math:reviewer &two) $t)
    (module:query &pred (quote (type:uses $t Nat)))
    (car-atom (interface:layer &pred $t (Using (left right f)) 4000000))))
!(let (Page $xs $how) (take (reasons:search &pred (FirstStep &x) 4000000) 6)
   (Which $how (map-atom $xs $r
       (case $r (((Reason $ns $p) (Via $ns)) ($bad $r))))))
""", "(Check (succ (succ zero)) (Rejected type-mismatch) (Answers ((Uses (left right f)))) Layer)",
          "(Which complete ((Via (f left right)) "
          "(Unresolved (Without (f)) (Residual body-check)) "
          "(Unresolved (Without (left)) (Residual body-check)) "
          "(Unresolved (Without (right)) (Residual body-check))))")


def refusals(binary):
    exact(binary, SOURCE,
          "(Movement Built Reused Rebound Rebuilt (NewStamp True True True) "
          "(Arms True False) (Next True False) "
          "(Values (Result True (succ zero)) (Result True (succ (succ zero))) "
          "(Result True (succ (succ (succ zero)))) (Result True (succ (succ zero)))))",
          "(Travel Layer Layer True ChangedSignature (Rejected interface))",
          "(Why (Next (Using () complete (After Reason))) (Value (Using (fuel) more (After SourceRefused))))")
    exact(binary, TRACK + """
!(bind! &missing (module:install (Source (track (Constructors &leaf &tick)))))
!(bind! &dup (fold (Cases (Case stop zero) (Case stop zero))))
!(bind! &invalid (fold (Cases (Case stop True) &common)))
!(let (Retained Built (Prepared $plan $f) $rev) (interface:retain-layer &v1 &head 0)
    (Refusals (App $rev $plan)
         (App $rev (At &v2 (quote $unknown)))
         (interface:layer &v2 (quote $t) 1000)
         (interface:prepare-layer &v2 (quote car-atom) 0)
         (App $rev (At &v3 &head))
         (App $rev (At &v2 &dup))
         (car-atom (App $rev (At &v2 &invalid)))
         (car-atom (App $rev (At &missing &head)))
         (record-result &v1 (App $f &subject))))
""", "(Refusals (Outside revision) (Outside header) (Outside open) (Outside header) "
          "(HeaderRefused (Outside coverage)) (HeaderRefused (Outside coverage)) "
          "OperationRefused OperationRefused (Result True (succ zero)))")


def histories(binary):
    # Compare every consecutive pair in a single chain. Vary declaration
    # order, referenced body, written method order and a method body.
    cases = list(product([1, 2], [False, True], [0, 1]))
    history = [pair for a, b in product(cases, repeat=2) for pair in (a, b)]
    history.extend([(3, False, 1), cases[0]])
    rows = []
    expected = []
    old = cases[0]
    for version, swap, bias in history:
        if version == 3:
            head = "&wide"
        elif not swap:
            head = "&next" if bias else "&head"
        else:
            body = "(succ (Ref fuel))" if bias else "(Ref fuel)"
            head = f"(fold (Cases &common (quote (Case stop {body}))))"
        rows.append(f"(At &v{version} {head})")
        prior, order, value = old
        change = ("Rebuilt" if (prior == 3) != (version == 3) or swap != order else
                  "Rebound" if bias != value else "Reused")
        expected.append((S(change), 1 + (version != 1) + bias))
        old = version, swap, bias
    history_term = " ".join(rows)
    source = TRACK + f"""
!(let* (((Retained Built $first $rev) (interface:retain-layer &v1 &head 0))
        ((History $end $results)
          (foldl-atom ({history_term}) (History $rev ()) $state (At $m $header)
            (let* (((History $advance $old) $state)
                   ((Retained $how (Prepared $plan $f) $again) (App $advance (At $m $header)))
                   ((Prepared $new $g) (interface:prepare-layer $m $header 0))
                   ($step (App $f &subject))
                   ($value (record-result $m $step)))
              (History $again (cons-atom
                (Seen $how (== $plan $new) (== $step (App $g &subject)) $value) $old))))))
    $results)"""
    row, = run(binary, source)
    for result, (mode, number) in zip(reversed(parse_row(row)), expected, strict=True):
        check(result[:4] == (S("Seen"), mode, S("True"), S("True")), result)
        check(result[4][:2] == (S("Result"), S("True")) and peano_to_int(result[4][2]) == number, result)
    return len(expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    binary = parser.parse_args().binary.resolve(strict=True)
    refusals(binary)
    changed_dependencies(binary)
    portable_steps(binary)
    observations(binary)
    alternative_indices(binary)
    n = histories(binary)
    print(f"PASS: {n} successive method edits versus fresh tables, changed children, portable steps and refusals")


if __name__ == "__main__":
    main()
