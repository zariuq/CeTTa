"""Indexed families interpreted by operations in another frozen signature."""
import argparse
from pathlib import Path

from check_principles import exact
from check_question_course import numeral
from transport_support import ROOT, measure_cmd


PROGRAM = ROOT / "examples/relay/reading_paths.metta"
PRELUDE = PROGRAM.read_text().split("; --- Read ---", 1)[0]


def paths(binary):
    exact(binary, PROGRAM,
          "(Compared False (here) here Rejected not-convertible)",
          "(Answers ((Normal Nat (succ (succ zero)))))",
          "(here wrap)", "(Refused here not-convertible)",
          "(ByInduction Checked ByReflexivity Rejected)")
    # A finite set of closed tests alone would let the delayed operation through.
    closed = """
!(bind! &type (quote (Pi x Nat (Pi p (Pi y Nat (Pi e (Id Nat x y) (Sort 0)))
    (Pi h (App (App p x) (Refl x))
       (Pi y Nat (Pi e (Id Nat x y) (App (App p y) e))))))))
(= (try-number $op $x)
   (let* (($T &type) ($body (quote (App (App (App (App (App (Ann $T $op) $x)
       (fn y (fn e Nat))) (succ $x)) $x) (Refl $x)))))
     (module:query &dst (quote (type:normal $body)))))
"""
    calls, expected = [], []
    for i in range(12):
        for op in ("op", "slow"):
            calls.append(f"!(try-number &{op} (quote {numeral(i)}))")
            expected.append(f"(Answers ((Normal Nat {numeral(i + 1)})))")
    exact(binary, PRELUDE + closed + "\n".join(calls), *expected)
    # Reuse the same interpretation for the visible theorem and a different proof.
    exact(binary, PRELUDE + """
!(let* (((Model $a $b $ls $k) (reading &op))
        ((Instance $c (Has $t $T)) (App $k &answer))
        ((Instance $d (Has $proof $A)) (App $k (quote (Has (here zero) (Reach zero zero))))))
   (Checked (== $c $b) (== $d $b)
     (module:query &dst (quote (type:normal (Ann $A $proof))))
     (module:query &dst (quote (type:normal (App (App (App (Ann $T $t) zero) zero) (Refl zero)))))))
""", "(Checked True True (Answers ((Normal (Id Nat zero zero) (Refl zero)))) "
          "(Answers ((Normal Nat (succ zero)))))")


def boundaries(binary):
    exact(binary, PRELUDE + """
!(let* (($F &family) ($c &ctor) ($op &op))
 (map-atom (quote (
      ()
      ((Reach $F))
      ((Reach $F) (here $c) ((Eliminate Reach (here)) $op) (extra zero))
      ((here $c) (Reach $F) ((Eliminate Reach (here)) $op))
      ((Reach $F) (here zero) ((Eliminate Reach (here)) $op))
      ((Reach $F) (here $c) ((Eliminate Reach (here)) (fn x zero)))
      ((Reach $F) (here $c) ((Eliminate Reach (gone)) $op))
      ((Reach $F) (here $c) 0)
     )) $xs
    (car-atom (interface:model &m &dst Reach 0 $xs))))
!(let* (((Model $s $d $ls $f) (reading &op))
        ($proof (quote (Has (here zero) (Reach zero (succ zero)))))
        ($unknown (quote (Has (here $x) (Reach zero zero))))
        ($term (quote (Has (fn Reach (fn here Reach)) (Pi x Nat (Pi y Nat Nat))))))
   (Controls (car-atom (App $f $proof)) (App $f $unknown) (car-atom (App $f $term))))
""", "(Missing Missing Outside Expected Refused Refused Expected Outside)",
          "(Controls SourceRefused (Outside open) Instance)")
    # Both signatures know this spelling, but have different constructors.
    exact(binary, PRELUDE + """
!(bind! &outside (module:install (quote (Source
    (Record (: Reach (Inductive 1 (Pi x Nat (Pi y Nat (Sort 0)))
       (Constructors (here (Pi x Nat (Reach x x)))))))
    (Record (: Secret (Inductive 0 (Sort 0) (Constructors (secret Secret)))))))))
!(bind! &other (module:install (quote (Source
    (Record (: Secret (Inductive 0 (Sort 0) (Constructors (secret Secret) (another Secret)))))))))
!(let* (($F &family) ($c &ctor) ($op &op)
        ((Model $s $d $ls $k) (interface:model &outside &other Reach 0
         (quote ((Reach $F) (here $c) ((Eliminate Reach (here)) $op))))))
    (App $k (quote (Has secret Secret))))
""", "(Unmapped (secret Secret))")


def recursive(binary):
    exact(binary, """
!(import! &self interface)
!(import-as! &self mathematics math)
(: Count (Inductive 0 (Sort 0)
     (Constructors (start Count) (tick (Pi k Count Count)))))
!(bind! &m (math:freeze))
!(bind! &dst (module:install (quote (Source))))
!(bind! &op (quote (fn p (fn z (fn step (fn n
    (IndG Nat (Params) p (Cases (Case zero z) (Case succ step)) (Indices) n)))))))
(= (reading $op)
   (interface:model &m &dst Count 0
     (quote ((Count Nat) (start zero) (tick (fn n (succ n))) ((Eliminate Count (start tick)) $op)))))

!(bind! &q (quote (Has (fn c (IndG Count (Params) (fn n Nat)
      (Cases (Case start zero) (Case tick (fn n (fn ih (succ ih))))) (Indices) c))
          (Pi c Count Nat))))

!(case (reading &op)
    (((Model $a $b $ls $k)
        (let (Instance $id (Has $t $T)) (App $k &q)
          (Read (map-atom $ls (Holds $l $q) $l)
             (module:query &dst (quote (type:normal (App (Ann $T $t) (succ (succ zero)))))))))
     ($bad $bad)))
""", "(Read (start tick) (Answers ((Normal Nat (succ (succ zero))))))")


REUSE = """
(= (inspect-at (Model $a $b $ls $f) $n $mode)
   (let* (($claim (quote (Has (here $n) (Reach $n $n))))
          ((Instance $key (Has $t $T)) (App $f $claim))
          ((Answers ((Normal (Id Nat $x $y) (Refl $v))))
             (module:query &dst (quote (type:normal (Ann $T $t))))))
     (if (== $mode Full)
       (quote (Report $a $b $ls $key $t $T $x $y $v))
       (At (== $key $b) $x $y $v))))
(= (shared $xs $mode)
   (let $m (reading &op) (map-atom $xs $x (inspect-at $m $x $mode))))
(= (separate $xs $mode)
   (map-atom $xs $x (inspect-at (reading &op) $x $mode)))
"""


def compare(binary, count, measure):
    numbers = [numeral(i) for i in range(count)]
    expected = "[(" + " ".join(f"(At True {n} {n} {n})" for n in numbers) + ")]"
    xs = "(quote (" + " ".join(numbers) + "))"
    # First compare the entire translated records and open equations.
    exact(binary, PRELUDE + REUSE + f"!(== (shared {xs} Full) (separate {xs} Full))", "True")
    for mode in ("shared", "separate"):
        source = PRELUDE + REUSE + f"!({mode} {xs} Result)"
        exact(binary, source, expected[1:-1])
        if measure:
            ins, rss, seconds = measure_cmd(
                [str(binary), "--quiet", "--lang", "relay", "-e", source], 3, [expected])
            print(f"{count} {mode}: {ins} instructions, {rss} KiB, {seconds:.3f}s")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--bench", action="store_true")
    options = parser.parse_args()
    target = options.binary.resolve(strict=True)
    paths(target)
    boundaries(target)
    recursive(target)
    for count in ((1, 4, 12) if options.bench else (4,)):
        compare(target, count, options.bench)
    print("PASS: interpreted indexed & recursive families, 24 numeral calls, open laws and scope controls")
