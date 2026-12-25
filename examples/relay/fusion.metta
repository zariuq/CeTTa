; The intermediate type is itself a function. Each element closes
; over one natural number. The second pass calls the returned function.
!(import! &self vmap)
!(import! &self vectors (Cons Nil))
!(bind! &pass (vmap:plan Nat (Pi n Nat Nat) Nat
    (quote (fn n (fn ignored (succ n)))) (quote (fn f (App f zero)))))
!(bind! &data (quote (Cons Nat (succ zero) zero
                        (Cons Nat zero (succ (succ zero)) (Nil Nat)))))
!(case (vmap:judge &pass) (((Checked $T) Agrees) ($other $other)))
!(vmap:observe result &pass (succ (succ zero)) &data)
!(== (vmap:observe source &pass zero ()) (vmap:observe proposal &pass zero ()))
!(vmap:observe witness &pass zero ())
!(let (VectorPlan $A $B $original $replacement $proof) &pass
    (vmap:observe result
      (VectorPlan $A $B $original (quote (fn n (fn v v))) $proof)
      (succ (succ zero)) &data))

!(bind! &worker (vmap:install &pass))
!(vmap:run &worker (succ (succ zero)) &data)
!(vmap:run &worker zero (quote (Nil Nat)))
!(let (VectorPlan $A $B $original $replacement $proof) &pass
    (vmap:install (VectorPlan $A $B $original (quote (fn n (fn v v))) $proof)))
