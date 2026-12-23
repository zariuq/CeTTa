; The argument of the predicate is a whole function. The two candidate
; functions disagree at zero. A proof of their equality would transport
; the positive instance to the negative one.
!(import! &self relay_refinement_tactics)
!(import! &self relay_mating)
!(bind! &id (quote (fn n Nat n)))
!(bind! &s (quote (fn n Nat (succ n))))
!(bind! &a (quote (Pi n Nat Nat)))
!(bind! &p (quote (fn f (Pi n Nat Nat) (Id Nat (App f zero) zero))))
!(bind! &q (quote (Pi no (Pi x (Id Nat (succ zero) zero) Void)
                (Pi e (Id (Pi n Nat Nat) (fn n Nat n) (fn n Nat (succ n))) Void))))
!(bind! &f (let* (($A &a) ($P &p) ($x &id) ($y &s)) (quote (Ref mate $A $P $x $y))))
!(bind! &r (Request revision (proof) (Dependent &f &q)))
!(tactic:search &r () solver ((Fill proof ((Refl zero)))) 1)
!(tactic:search &r () solver ((Fill proof ((Refl (succ zero))))) 1)

; Test all four orientations at four distinct endpoints.
!(let $terms (mating:four Nat zero (succ zero) (succ (succ zero)) (succ (succ (succ zero))))
    (map-atom $terms $t (case (type:infer $t)
        (((Typed $type) Checked) ($other $other)))))

; This version reverses the endpoints without reversing the path.
!(type:infer (Ref confront Nat zero (succ zero) zero zero (succ zero) zero (fn e e)))
