"""Independently exercise each obligation of a finite memory."""
from runner import EX, exact

world = """!(import! &self clauses (eq))
!(import-as! &self observed-types obs)
!(import! &self observed-types (is? subtype? typed2? typed?))
!(import-as! &self finite-memory mem)
""" + (EX / "plan_world.metta").read_text()
exact("context partition and edits", world + """
!(bind! &q (mem:question r1 (plans) (Consented)))
!(bind! &p (mem:propose &q))
!(mem:replay &q &p)
!(mem:replay (mem:question r2 (plans) (Consented)) &p)
!(let (Image $q $ns $s $m $t $pairs) &p (mem:replay &q (Image $q $ns $s (0 1 2 0) $t $pairs)))
!(let (Image $q $ns $s $m $t $pairs) &p (mem:replay &q (Image $q $ns $s $m $t (cdr-atom $pairs))))
!(bind! &n (mem:question r2 (plans) (Consented Asks)))
!(bind! &np (mem:propose &n))
!(mem:revise &q &p &n &np 2 Forgotten)
!(mem:revise &q &p &n &np 1 Forgotten)
!(mem:revise &q &p &n &np 2 (Saved (both act ask)))
!(mem:revise &q &p &n &np 2 (Saved done))
!(let (Image $q $ns $s $m $t $pairs) &p
    (mem:replay &q (Image $q (((Sees False False) act) ((Sees False True) ask)
                 ((Sees True False) done) ((Sees True True) (both act ask))) $s $m $t $pairs)))
!(let (Image $q $ns $s $m $t $pairs) &p
    (mem:replay &q (Image $q $ns $s $m $t
     ((Tell 0 2 Here Consented) (Tell 1 2 Here Consented)
      (Tell 0 1 (then Here Here) Consented)))))
!(let (Image $q $ns $s $m $t $pairs) &p
    (mem:replay &q (Image $q $ns $s $m $t
     ((Tell 0 2 Here Consented) (Tell 1 2 Here Consented)
      (Tell 0 1 Here Consented)))))
!(let (Image $q $ns $s $m $t $pairs) &p
    (mem:read $t Asks 2))
!(mem:generated ((z 0) (s 1)) (Model 2 ((z (0)) (s (0 1))) ()) ((x z) (y (s z))))
!(mem:generated ((z 0) (s 1)) (Model 2 ((z (0)) (s (1 1))) ()) ((x z) (y (s z))))
""", [
    "[(Verified 3 224)]", "[(Rejected request)]", "[(Rejected transport)]",
    "[(Rejected minimality)]", "[(NeedSource act (both act ask) (By Here Asks))]",
    "[(Recover 1)]", "[(Rebuilt 3)]", "[(Rejected source)]", "[(Rejected generation)]",
    "[(Rejected minimality)]", "[(Rejected minimality)]", "[(Outside (Asks 2))]",
    "[False]", "[True]",
])
exact("joint inputs", world + """
(= (handoff $x $y)
   (if (is? (plans) $x Asks) (then $x $y) (both $x $y)))
!(typed2? (plans) handoff Shared Consented Consented)
!(typed2? (plans) handoff Independent Consented Consented)
!(typed2? (plans) handoff Independent Asks Consented)
!(typed2? (plans) handoff Unknown Asks Consented)
(= (inspect $x $y) (if (== $x done) ask act))
!(typed2? (plans) inspect Shared Consented Consented)
(= (falsehole $x $y) (Hole 1))
!(typed2? (plans) falsehole Independent Any Consented)
""", [
    "[(Always 4)]", "[(Except done act gives (both done act))]",
    "[(Except (both act ask) done gives (then (both act ask) done))]",
    "[(Outside (Unknown handoff Asks Consented))]",
    "[(Outside (Shared inspect Consented Consented))]",
    "[(Outside (Independent falsehole Any Consented))]",
])

exact("admission", world + """
(= (ambiguous $x) (amb True True))
(= (label $x) (amb True False))
(= (watch-one z) row)
(= (choice z) (amb left right))
(= (pilot $see $p) (World (quote (Signature ((z 0)) (($p 1)))) $see ()))
!(subtype? (pilot watch-one ambiguous) ambiguous None)
!(subtype? (pilot watch-one label) label None)
!(subtype? (pilot watch-one missing) missing None)
!(obs:rows (World (Signature ((z 0)) ()) choice ()) Base)
!(obs:rows (World (Signature ((z 0)) ()) neverDefined ()) Base)
!(obs:rows (World (Signature ((z 0) (malformed -1)) ()) watch-one ()) Base)
(= (spoof $x) (Hole 0))
!(typed? (plans) spoof Any Any)
(= (amount done) 0)
(= (amount ask) -1)
(= (amount act) 1)
(= (amount (then $x $y)) (+ $x $y))
(= (amount (both $x $y)) (+ $x $y))
(= (Balanced $n) (== $n 0))
(= (balance)
   (let (World (Signature $fs $ps) $see $laws) (plans)
     (World (Signature $fs (quote ((Balanced 1)))) amount $laws)))
!(obs:bounded (balance) Base 5)
!(is? (balance) (then act ask) Balanced)
!(is? (balance) (then (then act act) ask) Balanced)
""", ["[(Outside (z))]"] * 5 + [
    "[(Outside signature)]", "[(Outside (spoof))]", "[(TooMany 5)]", "[True]", "[False]",
])

# All test bits agree even after the edit. The algebra is no longer lawful.
exact("constant observations do not prove a law", """!(import! &self clauses (eq))
!(import-as! &self finite-memory mem)
(= (tag z) red)
(= (tag (s red)) blue)
(= (tag (s blue)) red)
(= (ConstantView $color) True)
(= (tagged $laws) (World (quote (Signature ((z 0) (s 1)) ((ConstantView 1)))) tag $laws))
!(bind! &raw (mem:question r (tagged ()) (ConstantView)))
!(bind! &bad (mem:question r (tagged (quote (((Pos (eq (s $x) $x)))))) (ConstantView)))
!(mem:replay &raw (mem:propose &raw))
!(mem:replay &bad (mem:propose &bad))
!(mem:replay &bad (mem:propose &raw))
""", ["[(Verified 1 0)]", "[(Rejected laws)]", "[(Rejected request)]"])
