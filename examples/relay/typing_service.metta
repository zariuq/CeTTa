!(import! &self relay_typing)
; The input of a dependent proof is itself produced by an application.
!(bind! &given (quote ((Given prove (fn x Nat (Refl x)) (Pi x Nat (Id Nat x x)))
                    (Given next (fn x Nat (succ x)) (Pi x Nat Nat))
                    (Given first zero Nat))))
!(bind! &t (typing:admit &given))
!(bind! &a (typing:discover &given (quote (App (fn m Nat (Refl m)) (App (fn n Nat (succ n)) zero)))))
!(typing:compare &t &a)
!(type:normal (App (fn m Nat (Refl m)) (App (fn n Nat (succ n)) zero)))

; Forge both the proposed output and the alleged substitution.
; Checking the goal against itself would miss this change.
!(let (Article $term $T (By apply ($f $arg $A $body $out) $children)) &a
   (let $bad (quote (Id Nat zero zero))
      (typing:compare &t
         (quote (Article $term $bad (By apply ($f $arg $A $body $bad) $children))))))

; Even this mathematically correct normalized type is not the literal
; substitution. The article does not contain a conversion rule.
!(let (Article $term $T (By apply ($f $arg $A $body $out) $children)) &a
   (let $normal (quote (Id Nat (succ zero) (succ zero)))
      (typing:compare &t
         (quote (Article $term $normal (By apply ($f $arg $A $body $normal) $children))))))

; Withdrawing a base rule affects subsequent replay. The old declaration
; remains a valid mathematical expression in the ambient type theory.
!(bind! &smaller (typing:admit
    (quote ((Given prove (fn x Nat (Refl x)) (Pi x Nat (Id Nat x x)))
            (Given first zero Nat)))))
!(typing:compare &smaller &a)
!(typing:admit (quote ((Given cheat (Refl zero) (Id Nat zero (succ zero))))))
!(typing:discover &given (quote mystery))
