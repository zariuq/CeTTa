"""Counterfactual use of mathematical definitions and checked alternatives."""
import argparse
from pathlib import Path
from check_principles import exact
from transport_support import ROOT

CLIENT = """!(import! &self interface)
!(bind! &left (quote (Record (: left (Definition Nat zero)))))
!(bind! &right (quote (Record (: right (Definition Nat zero)))))
!(bind! &const (quote (Record (: f (Definition (Pi x Nat Nat) (fn x zero))))))
!(bind! &identity (quote (Record (: f (Definition (Pi x Nat Nat) (fn x x))))))
!(bind! &first (module:install (Source &left &right &const)))
!(bind! &change (module:install (Source &identity &right &left)))
!(bind! &claim (quote (Has (Refl (Ref f (Ref left))) (Id Nat (Ref f (Ref left)) (Ref f (Ref right))))))
!(import! &self reasons)
"""
DEFS = """(: zeroish (Definition Nat zero))
(: takeFirst (Definition (Pi x Nat (Pi y Nat Nat)) (fn x (fn y x))))
(: echo (Definition Nat (succ zero)))
(: chosen (Definition Nat (Ref takeFirst (Ref zeroish) (Ref echo))))
"""


def masks(binary):
    exact(binary, DEFS + """!(type:uses (Ref echo) Nat)
!(type:uses (Refl zero) (Id Nat (Ref chosen) zero))
!(type:uses (Refl (Ref echo)) (Id Nat (Ref echo) (Ref echo)))
!(type:uses (Refl (Ref zeroish)) (Id Nat (Ref zeroish) (Ref echo)))
!(type:uses (App (fn x Nat zero) True) Nat)
!(type:uses (quote (Ref echo)) (Code Nat))
!(type:normal (Ref chosen))
""", "(Uses ())", "(Uses (zeroish takeFirst chosen))", "(Uses ())",
          "(Rejected endpoints (type:uses (Refl (Ref zeroish)) (Id Nat (Ref zeroish) (Ref echo))))",
          "(Rejected type-mismatch (type:uses (App (Lam Nat zero) True) Nat))",
          "(Uses ())", "(Normal Nat zero)")
    exact(binary, DEFS + """!(bind! &s (search (type:uses (Refl zero) (Id Nat (Ref chosen) zero))))
!(take &s 1 270)
!(take &s 1 1500)
!(type:normal (Ref zeroish))
""", "(Page () paused)", "(Page ((Uses (zeroish takeFirst chosen))) complete)", "(Normal Nat zero)")
    exact(binary, CLIENT + """
!(let (Has $t $a) &claim
     (map-atom (quote (() (f) (left) (f left) (x) Missing)) $bad
       (let (Answers ($ans)) (module:query &first (quote (type:uses $t $a (Without $bad))))
         (case $ans (((Residual $why $q) (Residual $why)) ($other $ans))))))
!(let $p (interface:translate-one &first &claim (Using (left right)) 400000)
    (let (Translation $k $ss $src $dst $proof) $p
       (interface:replay &first &claim (Translation $k bogus $src $dst $proof) 400000)))
""", "((Uses (f)) (Uses (left right)) (Uses (f)) (Residual body-check) "
          "(Residual unknown-definition) (Residual expected-exclusions))", "(DemandRefused slots)")


def alternatives(binary):
    exact(binary, ROOT / "examples/relay/two_reasons.metta",
          "(Needed (f) (Unchanged True) (Replayed True))",
          "(Needed (left right) (Unchanged True) (Replayed True))",
          "(NewFunction (Rejected Translation))", "(NewInput (Translation Rejected))",
          "(BothChanged (SourceRefused SourceRefused))",
          "(Page ((Via (f))) more)", "(Page ((Via (left right))) more)",
          "(Page ((Unresolved (Without (f left)) (Residual body-check)) "
          "(Unresolved (Without (f right)) (Residual body-check))) complete)")
    exact(binary, CLIENT + """
!(bind! &front (reasons:search &first &claim 400000))
!(let (Page ($x $y) $how) (take &front 2)
  (Kept $how (map-atom ($x $y) $r (car-atom (reasons:carry &first &change &claim $r 400000)))
     (let (Reason $n $p) $y (reasons:carry &first &change &claim (Reason () $p) 400000))))
!(let* (((Page ($x $y) $how) (take (reasons:search &first &claim 400000) 2))
        ((Reason $xs (Translation $k $ss $s $t $a)) $x)
        ((Reason $ys (Translation $_k $other $_s $_t $b)) $y))
   (Swap (interface:replay &first &claim (Translation $k $ss $s $t $b) 400000)
         (interface:replay &first &claim (Translation $k $other $s $t $a) 400000)))
!(map-atom (quote (() (f) (left) (right) (left left) (f unknown) (right left) (f left right))) $names
   (car-atom (interface:translate-one &first &claim (quote (Using $names)) 400000)))
!(take (reasons:search &first &claim 0) 3)
""", "(Kept more (Rejected Reason) (Rejected support))",
          "(Swap (Rejected article) (Rejected article))",
          "(InterfaceRefused Translation Pending Pending Outside Outside Translation Translation)",
          "(Page ((Unresolved (Without ()) (Pending budget))) complete)")


def interleaving(binary):
    # Both domains say Nat. Only the exposed body requires k first.
    exact(binary, """!(import! &self interface)
!(import-as! &self mathematics math)
(: k (Definition Nat zero))
(: readK (Definition Nat (Ref k)))
!(bind! &m (math:freeze))
!(bind! &q (quote (Has (Refl zero) (Id Nat (Ref readK) zero))))
!(let* (($path (interface:translate-one &m &q 500000))
      ((Translation $sig ($a $b) $src $dst $article) $path))
  (Opened ($a $b) (== $path (interface:replay &m &q $path 500000))
      (interface:replay &m &q (Translation $sig ($b $a) $src $dst $article) 500000)))
""", "(Opened ((Slot k (Visible zero) Nat) (Slot readK (Visible (Ref k)) Nat)) True (Rejected source))")
    # A later type needs a local computation to be well formed.
    exact(binary, """!(import! &self interface)
!(import-as! &self mathematics math)
(: Scalar (Definition (Sort 0) (IndG Nat (Params) (fn k (Sort 0)) (Cases (Case zero Nat) (Case succ (fn n (fn ih ih)))) (Indices) zero)))
(: e (Definition (Id (Ref Scalar) zero zero) (Refl zero)))
!(bind! &m (math:freeze))
!(bind! &q (quote (Has (Ref e) (Id Nat zero zero))))
!(type:check (Ref e) (Id Nat zero zero))
!(type:uses (Ref e) (Id Nat zero zero))

!(let* (($path (interface:translate-one &m &q 500000))
      ((Translation $id $ss $src $dst $proof) $path))
  (Opened (map-atom $ss (Slot $label $mode $type) $label)
    (== $src $dst) (== $path (interface:replay &m &q $path 500000))))
""", "(Checked (Id Nat zero zero))", "(Uses (Scalar))",
          "(Opened ((Eliminate Nat (zero succ)) Scalar e) True True)")
    # Excluding either function discovers the shared input reason.
    # Expand both questions but publish the shared support only once.
    exact(binary, """!(import! &self interface)
!(bind! &left (quote (Record (: left (Definition Nat zero)))))
!(bind! &right (quote (Record (: right (Definition Nat zero)))))
!(bind! &const (quote (Record (: f (Definition (Pi x Nat Nat) (fn x zero))))))
!(bind! &identity (quote (Record (: f (Definition (Pi x Nat Nat) (fn x x))))))
!(bind! &other (quote (Record (: g (Definition (Pi x Nat Nat) (fn x zero))))))
!(bind! &m (module:install (Source &left &right &const &other)))
!(import! &self reasons)
!(bind! &pair (quote (Has (Pair (Refl (Ref f (Ref left))) (Refl (Ref g (Ref left))))
  (Sigma p (Id Nat (Ref f (Ref left)) (Ref f (Ref right)))
           (Id Nat (Ref g (Ref left)) (Ref g (Ref right)))))))
!(let* (($h (reasons:search &m &pair 500000)) ((Page $xs $how) (take $h 20)))
  (Results $how (map-atom $xs $x
     (case $x (((Reason $s $p) (Via $s)) ((Unresolved $u $why) $u) ($bad Invalid))))))
""", "(Results complete ((Via (f g)) (Via (left right)) (Without (f left)) "
          "(Without (f right)) (Without (g left)) (Without (g right))))")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    binary = parser.parse_args().binary.resolve(strict=True)
    masks(binary)
    alternatives(binary)
    interleaving(binary)
    print("PASS: body proposals, exclusion search, independent replay and selective revision")


if __name__ == "__main__":
    main()
