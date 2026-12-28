"""A checked method, independently scoped applications and the first bad late operand."""
import argparse
from pathlib import Path

from check_late_witness import example_parts, parse_obs
from check_principles import exact
from prefix_oracle import codomain, py_peel_prefix, to_db
from transport_support import ROOT, S, check, parse_row, run


EXAMPLE = ROOT / "examples/relay/reconsider_input.metta"
HEADER = """
!(bind! &base (let* (($f &head) ($early &early)) (quote (Call $f $early ()))))
"""
VIEWS = """
(= (observations $m $method)
   (let $reviewer (math:reviewer $m)
     (map-atom &late-inputs $l
       (let* (($seen (App $method (Apply $l)))
              ((Application $id $call $raw (Has $term $B)) $seen)
              (($n $args) (decons-atom $l))
              ((Prepared $p $at-n) (App $method (Supply (cons-atom $n ()))))
              ((Prepared $q $done) (App $at-n (Supply $args)))
              ((Judged $key $goal (Normal $T $value)) (App $done Run))
              ($source (term-at $l))
              ((Judged $orig $asked (Equal $U))
                (App $reviewer (quote (type:equal $B $source $term))))
              ((Judged $k $question (Normal $A $v))
                (App $reviewer (quote (type:normal $source)))))
          (Checked (== $id $key) (== $key $orig) (== $k $id) (== $A $T) (== $A $U)
              (== $v $value) (== $call (call-at $l)) (== $seen (App $done View))
              $raw $B (observe-term $reviewer $term))))))
!(let* (((Prepared $plan $use) (interface:prepare-prefix &v1 &base 2000000))
        ((Prepared $kept $use2) (App $use (At &v2)))
        ((Prepared $fresh $use3) (interface:prepare-prefix &v3 &base 2000000))
        ((Answers ((Declarations $nat $a $shift $read (: decide (Definition $type $rule)))))
          (module:query &v1 (quote (type:declarations)))))
  (Results &policy &rule-v1 &rule-v3 $type &late-inputs
     (observations &v1 $use) (observations &v2 $use2) (observations &v3 $use3)
     (App $use (At &v3))))
"""


def varying(binary):
    row, = run(binary, example_parts()[0] + HEADER + VIEWS)
    tag, policy, a, b, ty, late, first, second, third, changed = parse_row(row)
    check(tag == S("Results") and changed == (S("Rejected"), S("interface")), row)
    check(len(late) == 5 and late[1] == late[3], late)
    for results, rule, bias, scale in ((first, a, 1, 1), (second, a, 2, 1), (third, b, 1, 2)):
        for n, xs, item in zip([0, 1, 2, 1, 0], late, results, strict=True):
            check(item[:9] == (S("Checked"),) + (S("True"),) * 8, item)
            raw, result, obs = item[9:]
            wanted = py_peel_prefix(to_db(rule), [to_db(policy)], list(map(to_db, xs)))
            check(to_db(raw) == wanted, (raw, wanted))
            check(to_db(result) == codomain(to_db(ty), (policy, *xs)), result)
            k = n + 3 + bias
            check(parse_obs(obs) == (k, k + scale), obs)


def replay(binary):
    exact(binary, example_parts()[0] + HEADER + """
!(let* (((Prepared $plan $use) (interface:prepare-prefix &v1 &base 2000000))
        ($xs (car-atom &late-inputs))
        ($first (App $use (Apply $xs)))
        ((Application $id $call $raw (Has $term $T)) $first)
        ($other (App $use (Apply (index-atom &late-inputs 4))))
        ((Prefix $stamp $head $result $proof) $plan)
        ($forged (quote (Prefix $stamp $head $result Bogus)))
        ($lie (quote (Prefix $stamp $head (Has zero Nat) $proof)))
        ($no-ann (quote (Application $id $call $raw (Has $raw $T))))
        ($changed (quote (Application $id $call zero (Has $term $T))))
        ((Paused (ArgumentRefused $why) $left (Prepared $k $after))
           (App $use (Supply &wrong-cross)))
        ((Application $s (Call $op $es $kept) $u $v) (App $after View))
        ($back (App $after (Apply (cdr-atom $xs))))
        ($right (App $use (Apply (index-atom &late-inputs 1)))))
   (Control (== $first (interface:replay-application &v1 $call $plan $first 2000000))
     (interface:replay-application &v1 $call $plan $no-ann 2000000)
     (interface:replay-application &v1 $call $plan $changed 2000000)
     (interface:replay-application &v1 $call $plan $other 2000000)
     (interface:replay-application &v2 $call $plan $first 2000000)
     (interface:replay-application &v1 $call $forged $first 2000000)
     (interface:open-prefix &v1 &base $lie 2000000)
     (== $kept (quote (zero))) (== $left (cdr-atom &wrong-cross))
     (== $first $back) (== $first $right)
     (App $use (Apply missing)) (App $use (Apply (quote ($open))))))""",
          "(Control True (Rejected application) (Rejected application) (Rejected application) "
          "ChangedSignature (Outside article) (Rejected article) True True True False "
          "(Outside arguments) (Outside open))")


def changed_requirement(binary):
    # The method mentions read in a type but only the later witness
    # uses its equation. Change that equation without changing decide.
    exact(binary, example_parts()[0] + """
!(bind! &read2 (make-mod (quote (succ zero)) (quote (fn k Nat (succ (succ k)))) &rule-v1))
!(let* (((Prepared $plan $use) (interface:prepare-prefix &v1 &open-call 2000000))
        ((Prefix $id $ask $result (Using $names $rows $article)) $plan)
        ($xs (car-atom &late-inputs))
        ((Prepared $p $done) (App $use (Supply $xs)))
        ((Paused (ArgumentRefused (Judged $k $question (Rejected $why $q)))
                 $left (Prepared $passed $still)) (App $done (At &read2)))
        ((Application $mid (Call $op $es $kept) $u $v) (App $still View))
        ($new (quote ((Pair (succ (succ zero)) (Refl (succ (succ zero)))))))
        ((Prepared $cert $fresh) (App $still (Supply $new)))
        ((Application $j $call $raw (Has $term $T)) (App $fresh View))
        ((Prepared $return $original) (App $still (At &v1))))
  (Retain $names $why $kept (== $left (cdr-atom $xs)) (== $mid $j) (== $j $k)
     (== $cert $passed)
     (== (App $fresh View) (interface:replay-application &read2 $call $cert (App $fresh View) 2000000))
     (== (App $done View) (App $original (Apply $left)))
     (observe-term (math:reviewer &read2) $term)))
""", "(Retain (add decide) endpoints (zero) True True True True True True "
          "(Obs (succ (succ (succ (succ (succ zero))))) (succ (succ (succ (succ (succ (succ zero)))))) True))")


def interruption(binary):
    exact(binary, EXAMPLE, "(Reconsider (Kept ((Ref observed) (Ref reported))) "
          "(Replace (Refl zero)) (Remaining ((Lam (succ (idx 0))))) "
          "(Before (Pair (succ zero) (Refl (succ zero)))) "
          "(After (Pair (succ (succ zero)) (Refl (succ (succ zero))))) (Replay True))")
    exact(binary, EXAMPLE.read_text().split("; Both readings", 1)[0] + """
!(let* (((Prepared $plan $use) (interface:prepare-prefix &m &head 2000000))
        ((Prepared $proof $before) (App $use (Supply &args)))
        ((Paused (ArgumentRefused (Judged $k $q (Rejected $why $ask))) $left
                 (Prepared $next $after)) (App $before (At &n)))
        ((Stopped (Outside telescope) $extra $full)
            (App $use (Apply (quote (zero zero (Refl zero) (fn x x) zero)))))
        ((Stopped (ArgumentPending $unknown) $rest $v)
            (App $use (Apply (quote ((Ref missing) zero)))))
        ((Prepared $same $back) (App $after (At &m)))
        ((Prepared $k1 $saved) (App $back (Supply $left))))
   (Checked (== $q $ask) $q $why $extra $rest (== $v (App $use View))
      (== $proof $k1) (== (App $saved View) (App $before View))
      (== (App $saved Run) (App $before Run))))
""", "(Checked True (type:check (Refl zero) (Id Nat (Ref observed) (Ref reported))) "
          "endpoints (zero) ((Ref missing) zero) True True True True)")



if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    target = parser.parse_args().binary.resolve(strict=True)
    varying(target)
    replay(target)
    changed_requirement(target)
    interruption(target)
    print("PASS: dependent late calls, shared prefixes, receiver replay, stale and repaired witnesses")
