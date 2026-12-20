; Function domains are checked in order; an earlier received value
; is available both to later domains and to the final result family.
(: prove-self (Pi n Nat (Id Nat n n)))
(= (prove-self $n) (Refl $n))
!(prove-self (amb zero (succ zero)))

(: make-id (Pi A (Sort 0) (Pi a A A)))
(= (make-id $T $x) $x)
!(make-id Bool True)
!(make-id Nat zero)

; The same proof is acceptable at zero and rejected at its successor.
(: wrong (Pi n Nat (Id Nat zero n)))
(= (wrong $x) (Refl zero))
!(wrong zero)
!(wrong (succ zero))
