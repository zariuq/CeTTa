; The left reply is indexed by a requested horizon. The right
; reply is indexed by k, however large the request.
(: Inquiry (Inductive 1 (Pi A (Sort 0) (Pi n Nat (Sort 0)))
   (Constructors
     (noted (Pi A (Sort 0) (Pi n Nat (Pi sample A (Inquiry A n)))))
     (survey (Pi A (Sort 0) (Pi k Nat
          (Pi children (Pi request Nat (Sigma reply (Inquiry A request) (Inquiry A k)))
             (Inquiry A (succ k)))))))))
(: inquire (Definition
  (Pi A (Sort 0) (Pi n Nat (Pi t (Inquiry A n) (Sigma result A (Id Nat n n)))))
  (fn A (fn n (fn t
    (IndG Inquiry (Params A) (fn i (fn plan (Sigma a A (Id Nat i i))))
       (Cases
         (Case noted (fn j (fn x (Pair x (Refl j)))))
         (Case survey (fn k (fn kids (fn results (Fst (App results (succ k))))))))
       (Indices n) t))))))
!(type:induction Inquiry)
!(type:normal (Ref inquire Nat (succ zero)
   (survey Nat zero (fn p (Pair (noted Nat p p) (noted Nat zero zero))))))

; Here the second component's own type depends on the first.
(: Level (Inductive 0 (Pi n Nat (Sort 0))
   (Constructors (bare (Level zero))
      (rise (Pi pair (Sigma n Nat (Level n)) (Level (succ (Fst pair))))))))
(: measure (Definition (Pi n Nat (Pi tree (Level n) Nat))
   (fn n (fn t (IndG Level (Params) (fn i (fn x Nat))
       (Cases (Case bare zero) (Case rise (fn data (fn ih (succ ih))))) (Indices n) t)))))
!(type:normal (Ref measure (succ (succ zero)) (rise (Pair (succ zero) (rise (Pair zero bare))))))
!(type:infer (rise (Pair (succ zero) bare)))

; An ordinary payload may itself be a tree without being a child.
(: Rose (Inductive 1 (Pi A (Sort 0) (Sort 0))
 (Constructors
   (bud (Pi A (Sort 0) (Pi data A (Rose A))))
   (grove (Pi A (Sort 0) (Pi f (Pi n Nat (Sigma l (Rose A) (Rose A))) (Rose A)))))))
!(type:induction Rose)
(: countFirst (Definition
    (Pi A (Sort 0) (Pi t (Rose A) Nat))
    (fn A (fn t (IndG Rose (Params A) (fn x Nat)
       (Cases (Case bud (fn item zero))
              (Case grove (fn f (fn ih (succ (Fst (App ih zero)))))))
       (Indices) t)))))
!(type:normal (Ref countFirst (Rose Nat) (bud (Rose Nat) (bud Nat zero))))
!(type:normal (Ref countFirst Nat
    (grove Nat (fn i (Pair
       (grove Nat (fn j (Pair (bud Nat j) (bud Nat i)))) (bud Nat i))))))
