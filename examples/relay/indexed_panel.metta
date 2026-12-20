; The two readings have different types. The second subtree has
; the same two dimensions as the first, but in reverse order.
(: Panel (Inductive 2
   (Pi A (Sort 0) (Pi B (Sort 0) (Pi i Nat (Pi j Nat (Sort 0)))))
   (Constructors
     (observation (Pi A (Sort 0) (Pi B (Sort 0)
        (Pi tags (Sigma i Nat Nat) (Pi a A (Pi b B (Panel A B (Fst tags) (Snd tags))))))))
     (grow (Pi A (Sort 0) (Pi B (Sort 0) (Pi n Nat (Pi m Nat
        (Pi left (Panel A B n m) (Pi right (Panel A B m n) (Panel A B (succ n) m)))))))))))
!(type:induction Panel)
!(type:normal (observation Bool Nat (Pair zero (succ zero)) True (succ zero)))
!(type:infer (grow Bool Nat zero (succ zero)
    (observation Bool Nat (Pair zero (succ zero)) True (succ zero))
    (observation Bool Nat (Pair (succ zero) zero) False zero)))
!(type:infer (grow Bool Nat zero (succ zero)
    (observation Bool Nat (Pair zero (succ zero)) True (succ zero))
    (observation Bool Nat (Pair zero (succ zero)) False zero)))
