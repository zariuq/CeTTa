!(import! &self formation (kernel:review))

; Each query returns a horizon and two investigations at that horizon.
; The horizon is data, not a third recursive result.
(: Investigation (Inductive 1 (Pi A (Sort 0) (Pi horizon Nat (Sort 0)))
  (Constructors
    (ready (Pi A (Sort 0) (Pi n Nat (Pi a A (Investigation A n)))))
    (explore (Pi A (Sort 0) (Pi k Nat
      (Pi plans (Pi query Nat (Sigma n Nat
        (Sigma left (Investigation A n) (Investigation A n))))
        (Investigation A (succ k)))))))))

(: pursue (Definition
  (Pi A (Sort 0) (Pi pick (Pi x A (Pi y A A))
    (Pi n Nat (Pi tree (Investigation A n) A))))
  (fn A (fn pick (fn n (fn tree
    (IndG Investigation (Params A) (fn i (fn t A))
      (Cases (Case ready (fn j (fn a a)))
             (Case explore (fn k (fn plans (fn replies
               (App (App pick (Fst (App replies k))) (Snd (App replies k))))))))
      (Indices n) tree)))))))

(: trial (Definition (Investigation Nat (succ zero))
  (explore Nat zero (fn q (Pair (succ q)
    (Pair (ready Nat (succ q) q) (ready Nat (succ q) (succ q))))))))

!(Ref pursue Nat (fn x (fn y x)) (succ zero) (Ref trial))
!(Ref pursue Nat (fn x (fn y y)) (succ zero) (Ref trial))

; Which investigation is chosen is deliberately observable.
!(bind! &answers (quote
  ((Has (Refl zero)
     (Id Nat (Ref pursue Nat (fn x (fn y x)) (succ zero) (Ref trial)) zero))
   (Has (Refl (succ zero))
     (Id Nat (Ref pursue Nat (fn x (fn y y)) (succ zero) (Ref trial)) (succ zero))))))
!(case (kernel:review host:relay-kernel "kernel" &answers)
    (((Audited $who ((Receipt $id $answer))) $answer) ($other $other)))
