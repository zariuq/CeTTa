!(import! &self formation (kernel:lift kernel:review))

; A type, a value of that type, and an operation on it move together.
(: Family (Definition (Sort 2) Nat))
(: package (Definition (Sigma A (Sort 2) A) (Pair (Ref Family) (succ zero))))
(: first (Definition Nat (Snd (Ref package))))
(: twice (Definition
  (Pi A (Sort 2) (Pi f (Pi x A A) (Pi a A A)))
  (fn A (fn f (fn a (App f (App f a)))))))
(: answer (Definition Nat (Ref twice Nat (fn n (succ n)) (Ref first))))
!(type:normal (Ref answer))
!(Ref answer)

; A path can occur as the argument of a dependent operation.
(: wider (Definition
  (Pi A (Sort 0) (Pi B (Sort 0) (Pi e (Id (Sort 0) A B) (Id (Sort 2) A B))))
  (fn A (fn B (fn e e)))))
!(type:normal (Ref wider Nat Nat (Refl Nat)))

!(bind! &claims (quote
  ((Has (Refl (succ (succ (succ zero)))) (Id Nat (Ref answer) (succ (succ (succ zero)))))
   (Has (Refl (Refl Nat))
      (Id (Id (Sort 2) Nat Nat) (Ref wider Nat Nat (Refl Nat)) (Refl Nat))))))
(= (verdict (Audited $source ((Receipt $id $answer)))) $answer)
(= (verdict Unavailable) Unavailable)
!(let ((Has $f $T) (Has $g $U)) &claims
    (Pair (type:check $f $T) (type:check $g $U)))
!(verdict (kernel:review host:relay-kernel "kernel" &claims))
!(verdict (kernel:lift host:relay-kernel "kernel" &claims))
