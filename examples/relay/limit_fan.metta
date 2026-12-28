; Ord gives well-founded notations, not equality of order types.
; At a limit, probe follows branch k. The kth branch of fan has k successors.
(: Ord (Inductive 0 (Sort 0) (Constructors
   (start Ord)
   (next (Pi o Ord Ord))
   (limit (Pi f (Pi n Nat Ord) Ord)))))
(: probe (Definition (Pi k Nat (Pi o Ord Nat))
  (fn k (fn o (IndG Ord (Params) (fn _ Nat)
    (Cases (Case start zero)
           (Case next (fn x (fn ih (succ ih))))
           (Case limit (fn f (fn ih (App ih k)))))
    (Indices) o)))))
(: fan (Definition Ord (limit (fn n
    (IndG Nat (Params) (fn _ Ord)
       (Cases (Case zero start) (Case succ (fn i (fn t (next t)))))
       (Indices) n)))))
!(type:infer (Ref fan))
!(type:normal (Ref probe zero (Ref fan)))
!(type:normal (Ref probe (succ (succ zero)) (Ref fan)))
