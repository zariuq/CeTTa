"""Exercise name recovery, proof sharing and receiver-pinned replay."""
import argparse
from pathlib import Path

from transport_support import ROOT, check, run


BASIS = """
(: Panel (Inductive 1 (Pi q (Id (Sort 1) Nat Nat) (Sort 0))
   (Constructors
     (sample (Pi q (Id (Sort 1) Nat Nat) (Pi n Nat (Panel q))))
     (other (Pi q (Id (Sort 1) Nat Nat) (Pi n Nat (Panel q))))
     (link (Pi q (Id (Sort 1) Nat Nat) (Pi r (Panel q) (Panel q)))))))

(: named (Definition (Pi q (Id (Sort 1) Nat Nat) (Panel q)) (fn q (sample q zero))))
!(import-as! &self mathematics math)
!(import! &self interface)
!(bind! &m (math:freeze))
!(bind! &req (quote (Has (fn p (Id (Sort 0) Nat Nat) (sample p zero))
     (Pi p (Id (Sort 0) Nat Nat) (Panel p)))))
!(bind! &alt (quote (Has (fn p (Id (Sort 0) Nat Nat) (other p zero))
     (Pi p (Id (Sort 0) Nat Nat) (Panel p)))))
"""

def exact(binary, code, expected):
    got = run(binary, code)
    check(got == expected, (got, expected))


def names(binary):
    exact(binary, BASIS + """
!(bind! &packet (interface:translate-one &m &req 500000))
!(bind! &sibling (interface:translate-one &m &alt 500000))
!(let* (((Translation $key $slots $src $res $proof) &packet)
        ((Translation $kk $other $src2 $res2 $proof2) &sibling))
   (Twins (== $proof $proof2) (== $res $res2)
     (interface:replay &m &alt &packet 500000)
     (interface:replay &m &req (Translation $key $other $src $res $proof) 500000)
     (interface:replay &m &req (Translation $key $slots $src $res2 $proof) 500000)
     (interface:replay &m &req (Translation $key $slots $src $src $proof) 500000)))
(: extra (Definition Nat zero))
!(interface:replay (math:freeze) &req &packet 500000)
!(let $p &packet (== $p (interface:replay &m &req $p 500000)))
""", ["[(Twins True False (Rejected source) (Rejected source) (Rejected article) (Rejected article))]",
      "[ChangedSignature]", "[True]"])

    exact(binary, BASIS + """
!(bind! &shadow (quote (Has (fn sample Nat sample) (Pi other Nat Nat))))
!(bind! &local (quote (Has (fn p (Id (Sort 0) Nat Nat) (fn sample Nat (other p sample)))
   (Pi p (Id (Sort 0) Nat Nat) (Pi sample Nat (Panel p))))))
!(bind! &ref (quote (Has (fn p (Id (Sort 0) Nat Nat) (Ref named p))
    (Pi p (Id (Sort 0) Nat Nat) (Panel p)))))
!(let (Abstract $id $used $closed) (interface:abstract &m &shadow) (Local $used (== $closed &shadow)))
!(let (Translation $id $slots $src (Has $t $a) $proof) (interface:translate-one &m &local 500000)
   (Shadow (map-atom $slots (Slot $s $r $T) $s)
      (type:normal (App (App (Ann $a $t) (Refl Nat)) (succ zero)))))
!(let (Translation $id $slots $src (Has $t $a) $proof) (interface:translate-one &m &ref 500000)
   (ByType (map-atom $slots (Slot $s $r $T) ($s $r))
      (type:normal (App (Ann $a $t) (Refl Nat)))))
!(interface:batch &m () 10)
!(interface:batch &m (quote ((Has $x Nat) (Has zero Nat))) 0)
!(interface:translate-one &m (quote (Has (quote zero) (Code Nat))) 200000)
!(let (Translation $id $used $src (Has $term $T) $article)
   (interface:translate-one &m (quote (Has (IndG Nat (Params) (fn v Nat)
     (Cases (Case zero zero) (Case succ (fn k (fn ih (succ ih))))) (Indices) (succ zero)) Nat)) 500000)
   (type:normal (Ann $T $term)))
!(let $p (interface:translate &m &req 500000) (== $p (interface:replay &m &req $p 500000)))
!(interface:translate-one &m (quote (Has (fn x Nat x) (Pi s Nat Nat))) 1)
!(interface:translate-one bogus &req 1200)
!(interface:replay &m &req junk 10000)
!(car-atom (interface:translate-one &m (quote (Has (sample (Refl Nat)) Nat)) 50000))
!(car-atom (interface:translate-one &m (quote (Has zero (Sort 0))) 50000))
!(car-atom (interface:translate-one &m
    (quote (Has (fn p (Id (Sort 0) Nat Nat) (other p zero))
                (Pi p (Id (Sort 0) Nat Nat) (Panel (Refl Nat))))) 50000))
""", ["[(Local () True)]",
      "[(Shadow (Panel other) (Normal (Panel (Refl Nat)) (other (Refl Nat) (succ zero))))]",
      "[(ByType ((Panel (Family 1)) (named Definition)) (Normal (Panel (Refl Nat)) (sample (Refl Nat) zero)))]",
      "[(Translations (Selections 0) ())]",
      "[(Translations (Selections 1) ((Outside open) (Pending budget)))]",
      "[(Outside quote)]", "[(Normal Nat (succ zero))]", "[True]",
      "[(Pending search)]", "[(SourceRefused (NotRecorded not-installed))]",
      "[(Outside packet)]", "[SourceRefused]", "[SourceRefused]", "[SourceRefused]"])


def nested(binary):
    exact(binary, """
(: Seal (Inductive 1 (Pi q (Id (Sort 1) Nat Nat) (Sort 2))
  (Constructors (sealed (Pi q (Id (Sort 1) Nat Nat)
    (Pi proof (Id (Id (Sort 1) Nat Nat) q q) (Seal q)))))))
(: RelayCopy (Inductive 1 (Pi q (Id (Sort 1) Nat Nat) (Sort 2))
  (Constructors (post (Pi q (Id (Sort 1) Nat Nat)
    (Pi mail (Seal q) (RelayCopy q)))))))
!(import-as! &self mathematics math)
!(bind! &m (math:freeze))
!(import! &self interface)

!(bind! &req (quote (Has (fn p (Id (Sort 0) Nat Nat) (post p (sealed p (Refl p))))
     (Pi p (Id (Sort 0) Nat Nat) (RelayCopy p)))))
!(case (interface:translate-one &m &req 3000000)
  (((Translation $key $slots $src (Has $v $t) $proof)
    (let $packet (quote (Translation $key $slots $src (Has $v $t) $proof))
      (Result (size-atom $slots)
        (== $packet (interface:replay &m &req $packet 3000000))
        (type:normal (App (Ann $t $v) (Refl Nat))))))
   ($bad $bad)))
""", ["[(Result 4 True (Normal (RelayCopy (Refl Nat)) "
      "(post (Refl Nat) (sealed (Refl Nat) (Refl (Refl Nat))))))]"])


def sharing(binary):
    exact(binary, BASIS + """
!(let* (($calls (&req (quote (Has (fn x Nat x) (Pi x Nat Nat))) &alt &req junk))
          ((Translations (Selections $n) $rs) (interface:batch &m $calls 500000))
          ($separate (map-atom $calls $q (interface:translate-one &m $q 500000))))
    (Same $n (size-atom $rs) (== $rs $separate) (== (index-atom $rs 0) (index-atom $rs 3)) (index-atom $rs 4)))
!(interface:batch &m (&req &alt &req) 0)
""", ["[(Same 2 5 True True (Outside question))]",
      "[(Translations (Selections 1) ((Pending budget) (Pending budget) (Pending budget)))]"])


def revised(binary):
    # The type of witness, not its body, introduces endpoint.
    exact(binary, """
!(import! &self interface)
!(bind! &known (quote (Record (: endpoint (Definition Nat zero)))))
!(bind! &witness (quote (Record (: witness (Opaque (Id Nat (Ref endpoint) (Ref endpoint)) (Refl (Ref endpoint)))))))
!(bind! &use (quote (Record (: use (Definition (Pi p (Id Nat (Ref endpoint) (Ref endpoint)) Nat) (fn p zero))))))
!(bind! &spare (quote (Record (: spare (Definition Nat zero)))))
!(bind! &first (module:install (Source &known &spare &witness &use)))
!(bind! &drop (module:install (Source &known &witness &use)))
!(bind! &perm (module:install (Source &known &use &witness)))
!(bind! &client (quote (Has (Ref use (Ref witness)) Nat)))
!(bind! &original (interface:translate-one &first &client 500000))
!(let (Translation $key $sel $q $r $proof) &original (map-atom $sel (Slot $n $role $type) $n))
!(car-atom (interface:carry &first &drop &client &original 500000))
!(let* ((($eq $w $u) (index-atom &original 2))
         ($packet (interface:carry &first &perm &client &original 500000))
         ((Translation $k $ss $src $dst $article) $packet)
         ($again (interface:translate-one &perm &client 500000)))
    (Reordered (== $ss (index-atom &original 2))
       (== $article (index-atom &original 5)) (== $packet (interface:replay &perm &client $packet 500000))
       (== $ss (index-atom $again 2)) (== $dst (index-atom $again 4))
       (interface:replay &perm &client (Translation $k ($w $u $eq) $src $dst $article) 500000)
       (interface:replay &perm &client (Translation $k ($eq $w $w) $src $dst $article) 500000)))
!(car-atom (interface:translate-one &perm &client 500000))
!(bind! &revised (module:install (Source &known (Record (: use (Definition (Pi p (Id Nat (Ref endpoint) (Ref endpoint)) Nat) (fn p (succ zero))))) &spare &witness)))
!(let* (((Ready $send) (interface:carrier &first &client &original 500000))
      ($path (App $send &revised))
      ((Ready $run) (interface:runner &revised &client $path 500000))
      ((Judged $id $ask $result) (App $run ())))
    (After $result (== (index-atom &original 5) (index-atom $path 5))
       (== $path (App $send &revised))
       (interface:carrier &revised &client &original 500000)
       (interface:carrier &first &client (Ready $send) 500000)
       (interface:carrier &first &client &original 0)))
""", ["[(endpoint witness use)]", "[Translation]",
          "[(Reordered True True True False True (Rejected source) (Rejected source))]", "[Translation]",
          "[(After (Normal Nat (succ zero)) True True (OriginRefused ChangedSignature) "
          "(OriginRefused (Outside open)) (OriginRefused (Pending budget)))]"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    binary = parser.parse_args().binary.resolve(strict=True)
    names(binary)
    nested(binary)
    sharing(binary)
    revised(binary)
    exact(binary, ROOT / "examples/relay/changed_implementation.metta", [
        "[ChangedSignature]",
        "[(OriginRefused ChangedSignature)]",
        "[(Rejected source)]",
        "[(Revision (SignatureChanged True) (SameArticle True) (Replayed True) "
        "(Before (Normal Nat zero)) (After (Normal Nat (succ zero))) "
        "(OldValue (Rejected not-convertible)))]",
    ])
    print("PASS: named interfaces, exact readback, higher identities, shadows, revision and sharing")


if __name__ == "__main__":
    main()
