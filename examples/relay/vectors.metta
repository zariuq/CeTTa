; Declare the parameter A, the length index and both constructor types.
(: Vec (Inductive 1 (Pi A (Sort 0) (Pi n Nat (Sort 0)))
     (Constructors
       (Nil (Pi A (Sort 0) (Vec A zero)))
       (Cons (Pi A (Sort 0) (Pi n Nat (Pi x A (Pi xs (Vec A n) (Vec A (succ n))))))))))
!(type:infer (Vec Bool zero))
!(type:infer (Nil Bool))
!(type:infer (Cons Bool zero True (Nil Bool)))
!(type:infer (Cons Bool (succ zero) True (Nil Bool)))
!(type:infer (Cons Bool zero zero (Nil Bool)))
!(type:check (Cons Bool zero True (Nil Bool)) (Vec Bool (succ zero)))

(: single (Pi A (Sort 0) (Pi x A (Vec A (succ zero)))))
(= (single $type $x) (Cons $type zero $x (Nil $type)))
!(single Nat (succ zero))

; Length by induction, then a different result family at the same index.
!(IndG Vec (Params Bool) (fn n Nat (fn xs (Vec Bool n) Nat))
   (Cases (Case Nil zero) (Case Cons (fn n (fn x (fn tail (fn count (succ count)))))))
   (Indices (succ (succ zero))) (Cons Bool (succ zero) True (Cons Bool zero False (Nil Bool))))
!(type:normal (IndG Vec (Params Bool) (fn n Nat (fn xs (Vec Bool n) (Vec Nat n)))
   (Cases (Case Nil (Nil Nat)) (Case Cons (fn n (fn x (fn tail (fn count (Cons Nat n zero count)))))))
   (Indices (succ (succ zero))) (Cons Bool (succ zero) True (Cons Bool zero False (Nil Bool)))))
