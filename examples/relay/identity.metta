; The same syntax is inspected as a type, checked, normalized or run.
; x and a are bound object names. $variables would be open pattern slots.
!(type:infer (fn a (Sort 0) (fn x a x)))
!(type:infer (App (App (fn a (Sort 0) (fn x a x)) Nat) zero))
!(type:normal (App (fn x Nat (succ x)) zero))
!(type:infer (Pi x Nat (Id Nat x x)))
!(type:check (Refl zero) (Id Nat zero (succ zero)))
!(type:check (Pair zero (Refl zero)) (Sigma n Nat (Id Nat n n)))
; Identity elimination uses its actual motive. A proof of reflexivity
; does not establish equality between distinct endpoints.
!(type:normal (J Nat zero (fn y Nat (fn p (Id Nat zero y) Nat)) zero zero (Refl zero)))
!(type:normal (J Nat zero (fn y Nat (fn p (Id Nat zero y) (Id Nat zero y))) (Refl zero) zero (Refl zero)))
!(type:infer (J Nat zero (fn y Nat (fn p (Id Nat y zero) Nat)) zero zero (Refl zero)))
!(type:infer (J Nat zero (fn y Nat (fn p (Id Nat zero y) Nat)) zero (succ zero) (Refl zero)))
!(type:equal (Pi f (Pi n Nat Nat) (Pi n Nat Nat)) (fn f f) (fn f (fn x (f x))))
!(type:equal (Code Nat) (quote (App (fn x Nat x) zero)) (quote zero))
!(type:check (Sort 0) (Sort 1))
!(type:check (Sort 0) (Sort 0))
!(type:infer (unfamiliar thing))
