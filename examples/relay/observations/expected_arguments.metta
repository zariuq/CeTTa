!(import! &self develop (by-term))
!(import! &self identity (cong trans))

; The goal supplies the destination type of the function.
; The two paths supply the source and both pairs of endpoints.
!(by-term &self (quote (advance
    ((a b c : Nat) (p (Id Nat a b)) (q (Id Nat b c)))
    (Id Nat (succ a) (succ c))
    (Ref trans (Ref cong (fn v (succ v)) p)
               (Ref cong (fn v (succ v)) q)))))
!(type:infer (Ref advance))
!(type:normal (Ref advance zero zero zero (Refl zero) (Refl zero)))

; A constant function has a different destination, fixed by the goal.
!(by-term &self (quote (forget
    ((a b : Nat) (p (Id Nat a b)))
    (Id Bool True True)
    (Ref cong (fn v True) p))))
!(type:normal (Ref forget zero zero (Refl zero)))

; Without a result the destination is missing. A different endpoint fails.
!(car-atom (type:infer (Ref cong (fn v True) (Refl zero))))
!(car-atom (type:check (Ref forget zero zero (Refl zero)) (Id Bool True False)))

; A proof of n = n fixes n. In the last example the equation ignores n.
!(type:normal (Ann (Sigma n Nat (Id Nat n n)) (Pair (Refl (succ zero)))))
!(car-atom (type:check (Pair (Refl zero)) (Sigma n Nat (Id Nat n (succ n)))))
!(car-atom (type:check (Pair (Refl zero)) (Sigma n Nat (Id Nat zero zero))))
