"""A checked head can expose another product after one or more late inputs."""
import argparse
from pathlib import Path

from check_computed_protocol import example_parts, peano_to_int, py_eval_protocol, to_db
from check_principles import exact
from transport_support import ROOT, S, check, parse_row, run


def controls(binary):
    # The standalone expected type loses the binder domain. In a call
    # the earlier argument supplied it and the same lambda checks.
    exact(binary, """
(: choose (Definition (Pi p (Sigma T (Sort 0) T) (Pi z (Fst p) (Fst p))) (fn p (fn z z))))
!(type:check (fn m m) (Fst (Pair (Pi x Nat Nat) (fn n (succ n)))))
!(type:spine (Ref choose) ((Pair (Pi x Nat Nat) (fn n (succ n))) (fn m m) zero))
""", "(Residual domain-required (type:check (Lam (idx 0)) "
         "(Fst (Pair (Pi Nat Nat) (Lam (succ (idx 0)))))))",
          "(Spine ((Input (Pair (Pi Nat Nat) (Lam (succ (idx 0)))) (Sigma (Sort 0) (idx 0))) "
          "(Input (Lam (idx 0)) (Fst (Pair (Pi Nat Nat) (Lam (succ (idx 0)))))) "
          "(Opened zero (Pi Nat Nat))) Nat Done)")
    exact(binary, ROOT / "examples/relay/open_package.metta",
          "(Domains ((Sigma (Sort 0) (idx 0)) Nat) NotFunction)",
          "(Repair (Nat) (Written (Id Nat (App (Lam Nat (idx 0)) zero) zero)) "
          "(Normal (Id Nat zero zero) (Refl zero)) (Replay True))")
    exact(binary, """
(: same (Definition (Pi A (Sort 0) (Pi x A A)) (fn A (fn x x))))
(: Alias (Definition (Sort 0) (Pi n Nat (Id Nat n (App (fn j Nat j) n)))))
!(type:spine (Ref same) ((Ref Alias) (fn n (Refl n)) zero))
!(type:spine (Ref same) ((Ref Alias) (fn n (Refl (succ n))) zero))
!(type:spine (fn x Nat zero) ((Ref missing) Nat))
!(type:spine (fn x Nat zero) (Nat (Ref missing)))
!(type:spine (fn x Nat zero) ((add-atom &self bad)))
!(type:spine (fn x x) (zero))
!(type:spine (fn x Nat zero) (zero (Ref missing)))
!(type:spine (fn x Nat zero) zero)
!(type:spine (fn x Nat zero) ())
!(type:spine (fn x Nat zero) ($x))
!(count (reify (match &self bad yes)))
""",
          "(Spine ((Input (Ref Alias) (Sort 0)) (Input (Lam (Refl (idx 0))) (Ref Alias)) "
          "(Opened zero (Pi Nat (Id Nat (idx 0) (App (Lam Nat (idx 0)) (idx 0)))))) "
          "(Id Nat zero (App (Lam Nat (idx 0)) zero)) Done)",
          "(Spine ((Input (Ref Alias) (Sort 0))) (Pi (Ref Alias) (Ref Alias)) "
          "(Rejected endpoints (Ref Alias)))",
          "(Spine () (Pi Nat Nat) (Residual unknown-definition Nat))",
          "(Spine () (Pi Nat Nat) (Rejected type-mismatch Nat))",
          "(Spine () (Pi Nat Nat) (Residual unknown Nat))",
          "(Residual domain-required (type:spine (Lam (idx 0)) (zero)))",
          "(Spine ((Input zero Nat)) Nat NotFunction)",
          "(Residual arguments (type:spine (Lam Nat zero) zero))",
          "(Spine () (Pi Nat Nat) Done)",
          "(Spine () (Pi Nat Nat) (Residual unknown Nat))", "0")


def telescope(n):
    body, result = "zero", "Nat"
    for _ in range(n):
        result = f"(Pi x Nat {result})"
        body = f"(fn x {body})"
    return (f"(: repeat (Definition {result} {body})) "
            f"!(type:spine (Ref repeat) ({' '.join(['zero'] * n)}))")


def sizes(binary):
    for n in (1, 4, 16, 32, 64, 96):
        # The result describes n questions, not n complete residual telescopes.
        path = " ".join(["(Input zero Nat)"] * n)
        exact(binary, telescope(n), f"(Spine ({path}) Nat Done)")


CROSS = """
!(import! &self interface)
(= (each-cut $use $args $all)
  (map-atom (range-atom 0 (+ 1 (size-atom $args))) $n
    (let* (($left (map-atom (range-atom 0 $n) $i (index-atom $args $i)))
           ($right (map-atom (range-atom $n (size-atom $args)) $i (index-atom $args $i)))
           ((Prepared $proof $resume) (App $use (Supply $left))))
       (== $all (App $resume (Apply $right))))))

(= (query-all $m $use $rows)
  (let $review (math:reviewer $m)
    (map-atom $rows $xs
      (let* (((Prepared $plan $done) (App $use (Supply $xs)))
             ($view (App $done View))
             ((Application $id $call $raw (Has $term $T)) $view)
             ((Judged $stamp $question (Normal $B (Pair $n (Refl $value)))) (App $done Run))
             ($initial (apply-late $xs))
             ((Judged $current $checked (Equal $C))
               (App $review (quote (type:equal $T $initial $term)))))
        (Result $xs $n (== $n $value) (== $current $stamp) (== $stamp $id)
           (== $B $C) (each-cut $use $xs $view))))))

!(let* (((Prepared $p $use) (interface:prepare-prefix &v1 &open-call 2000000))
        ((Prepared $q $after) (App $use (At &v2))))
   (Questions &scale (query-all &v1 $use &late-v1) (query-all &v2 $after &late-v2)))
"""


REPAIR = """
!(import! &self interface)
!(let* (((Prepared $plan $use) (interface:prepare-prefix &v1 &open-call 2000000))
        ($args (index-atom &late-v1 2))
        ((Prepared $proof $done) (App $use (Supply $args)))
        ((Paused (ArgumentRefused (Judged $k $req (Rejected $why $q)))
                  $left (Prepared $kept $paused)) (App $done (At &v2)))
        ((Application $id (Call $f $es $ok) $raw (Has $term $T)) (App $paused View))
        ($new &w3) ($boost &boost)
        ((Prepared $p $fixed) (App $paused (Supply (quote ($new $boost)))))
        ((Application $key $call $exact (Has $checked $B)) (App $fixed View))
        ((Judged $sig $ask (Normal $U (Pair $n (Refl $m)))) (App $fixed Run))
        ($lie (quote (Application $key $call $exact (Has $checked $U)))))
   (Repair $why (== $id $k) (== $kept $p) (size-atom $ok)
     (== $left (cons-atom &w2 (cons-atom &boost ()))) (car-atom $T) $n (== $n $m)
     (== (App $fixed View) (interface:replay-application &v2 $call $p (App $fixed View) 2000000))
     (interface:replay-application &v2 $call $p $lie 2000000)))
"""


def instrument(binary):
    header = example_parts()[0]
    row, = run(binary, header + CROSS)
    tag, scale, before, after = parse_row(row)
    check(tag == S("Questions") and len(before) == 5 and len(after) == 4, row)
    cuts = 0
    for shift, rows in enumerate((before, after), 1):
        for result, xs, n, *observations, splits in rows:
            expected = py_eval_protocol(xs, lambda k: k + shift, to_db(scale))
            check(result == S("Result") and ("Ok", peano_to_int(n)) == expected, xs)
            check(observations == [S("True")] * 4, observations)
            check(splits == (S("True"),) * (1 + len(xs)), (xs, splits))
            cuts += len(splits)
    row, = run(binary, header + REPAIR)
    fields = parse_row(row)
    check(fields[:7] == (S("Repair"), S("endpoints"), S("True"), S("True"),
                          3, S("True"), S("App")), row)
    check(peano_to_int(fields[7]) == 9 and fields[8:] == (
        S("True"), S("True"), (S("Rejected"), S("application"))), row)
    return cuts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    target = parser.parse_args().binary.resolve(strict=True)
    controls(target)
    sizes(target)
    count = instrument(target)
    print(f"PASS: package projection, computed products, {count} split calls, edited witness and replay")
