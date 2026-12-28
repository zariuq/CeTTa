"""Agreement at the written question, not just at the normalized value."""
import argparse
from pathlib import Path

from check_principles import exact
from check_question_fold import EXAMPLE as TOTALS
from transport_support import ROOT


PROGRAM = ROOT / "examples/relay/ask_in_order.metta"


def article_boundary(binary):
    exact(binary, PROGRAM,
          "(Paused (Rejected endpoints (Id Nat zero zero)) ((Refl (succ zero))) "
          "(Keep ((Refl (succ zero)))) (Earlier Reviewed) (Longer (Rejected article)))",
          "(Asked ((Id Nat (succ zero) (succ zero)) (Id Nat zero zero)) "
          "(Remaining IndG) (Replay Reviewed) (Answer (Normal Nat zero)))")
    header = PROGRAM.read_text().split("; A derivation", 1)[0]
    exact(binary, header + """
!(bind! &other (quote ((Refl (succ zero)) (Refl (Fst (Pair zero zero))))))
!(bind! &unknown (quote ((Refl (succ zero)) (Ref missing))))
!(let* (((Reviewed $id $ask $p) (judgment:course &m &two &proofs 1000000))
        ((Reviewed $j $alt $q) (judgment:course &m &two &other 1000000))
        ((Stopped $why $left (Reviewed $k $cut $prefix)) (judgment:course &m &two &wrong 1000000))
        ($bad (quote (derivation bogus)))
        ($no (judgment:replay-course &m &two &proofs $bad 1000000))
        ($new (judgment:replay-course &m &two &unknown $prefix 1000000)))
    (Control (== $id $j) (== $ask $alt) (== $p $q)
        (judgment:replay-course &m &two &other $p 1000000)
        $no (car-atom $new) (index-atom $new 1)
        (judgment:course &m &two &proofs 0)
        (judgment:course &m &two (quote ($open)) 1000000)))""",
          "(Control True False False (Rejected article) (Outside response) Stopped "
          "(Residual unknown-definition (Id Nat zero zero)) (Pending budget) (Outside open))")


def numeral(k):
    return "(succ " * k + "zero" + ")" * k


def ordered(binary):
    header = PROGRAM.read_text().split("; A derivation", 1)[0] + """
(= (ask-at $depth $answers)
   (let* (($fn &ask) ($call (quote (App $fn $depth)))
          ((Reviewed $_ (Course $operator $used $domains $U) $article)
             (judgment:course &m $call $answers 1200000))
          ($term (foldl-atom $used $operator $g $x (quote (App $g $x)))))
      (Answers $domains (type:normal $term))))
"""
    cases, expected = [], []
    for depth in range(6):
        seq = list(map(numeral, reversed(range(depth))))
        req = " ".join(f"(Refl {n})" for n in seq)
        domains = " ".join(f"(Id Nat {n} {n})" for n in seq)
        for tag in (numeral(depth), f"(Fst (Pair {numeral(depth)} zero))",
                    f"(App (fn i Nat i) {numeral(depth)})"):
            cases.append(f"!(ask-at (quote {tag}) (quote ({req})))")
            expected.append(f"(Answers ({domains}) (Normal Nat zero))")
    exact(binary, header + "\n".join(cases), *expected)
    return len(cases)


def distinct_readings(binary):
    projected = """
!(import! &self judgment)
!(import-as! &self mathematics math)
!(bind! &m (math:freeze))
!(bind! &T (quote (J Nat zero (fn k (fn p (Sort 0))) (Pi x Nat (Id Nat x x)) zero
  (Fst (Pair (Refl zero) (Refl (succ zero)))))))
!(let* (($A &T) ($f (quote (Ann $A (fn x (Refl x))))) ($xs (quote (zero))))
   (case (judgment:course &m $f $xs 1200000)
     (((Reviewed $id (Course $op $args $ds $U) $article)
        (Evidence $ds $U (car-atom (judgment:replay-course &m $f $xs $article 1200000))))
      ((SourceRefused (Judged $id $ask (Rejected $cause $query))) (Refused $cause))
      ($bad $bad))))
"""
    exact(binary, projected, "(Evidence (Nat) (Id Nat zero zero) Reviewed)")
    exact(binary, projected.replace("Fst (Pair", "Snd (Pair"), "(Refused type-mismatch)")
    header = PROGRAM.read_text().split("; A derivation", 1)[0]
    # At zero the two bodies have not yet been opened by an argument.
    # Conversion has to refer to these two endpoints, not just Nat.
    exact(binary, header + """
!(let* (($fn &ask) ($call (quote (App $fn zero)))
        ((Reviewed $id $ask (Contract $U $original $step)) (judgment:course &m $call () 1200000))
        ($packet (quote (Contract $U $original $step)))
        ($same (judgment:replay-course &m $call () $packet 1200000))
        ($other (quote (Contract Nat $original $step)))
        ($wrong (quote (Contract $U $original $original)))
        ($short (quote (Contract $U $original (Pending budget)))))
   (Control (== $same (quote (Reviewed $id $ask $packet)))
     (judgment:replay-course &m $call () $original 1200000)
     (judgment:replay-course &m $call () $other 1200000)
     (judgment:replay-course &m $call () $wrong 1200000)
     (judgment:replay-course &m $call () $short 1200000)))
""", "(Control True (Rejected article) (Rejected article) (Rejected article) (Outside article))")


def totals(binary):
    header = TOTALS.read_text().split("; --- SUMMARY ---", 1)[0] + """
!(import! &self judgment)
!(import-as! &self mathematics math)
!(bind! &m (math:freeze))
(= (both $head $args)
   (let* (((Reviewed $id (Course $f $us $domains $U) $article)
           (judgment:course &m $head $args 1200000))
          ($call (apply-args $f $us))
          ((Normal (Sigma Nat (Id Nat (idx 0) $t)) (Pair $n (Refl $v))) (type:normal $call))
          ($again (judgment:replay-course &m $head $args $article 1200000)))
     (Agreed $domains (car-atom $U) $n (== $n $v) (== $n $t)
       (== $again (quote (Reviewed $id (Course $f $us $domains $U) $article))))))
"""
    cases = [("head0", 0, 1), ("head1", 1, 1), ("head2", 2, 3),
             ("head2b", 2, 4), ("head3", 3, 6), ("direct2-ann", 2, 3)]
    code = "\n".join(f"!(both &{head} &args{k})" for head, k, _ in cases)
    expected = [f"(Agreed ({' '.join(['Nat'] * k)}) App {numeral(v)} True True True)"
                for _, k, v in cases]
    exact(binary, header + code, *expected)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    target = parser.parse_args().binary.resolve(strict=True)
    article_boundary(target)
    count = ordered(target)
    distinct_readings(target)
    totals(target)
    print(f"PASS: {count} ordered folds, six running totals, prefix and conversion article controls")
