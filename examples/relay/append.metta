(: List (Inductive 1 (Pi A (Sort 0) (Sort 0))
  (Constructors
    (nil (Pi A (Sort 0) (List A)))
    (cons (Pi A (Sort 0) (Pi x A (Pi t (List A) (List A))))))))

(= (append-term)
   (quote (fn A (Sort 0)
     (fn xs (List A)
       (fn ys (List A)
         (IndG List (Params A) (fn zs (List A) (List A))
            (Cases (Case nil ys)
                   (Case cons (fn x (fn tail (fn rec (cons A x rec))))))
            (Indices) xs))))))

!(let $app (append-term) (type:infer $app))
!(let $app (append-term)
  (type:normal (App (App (App $app Nat) (cons Nat zero (nil Nat)))
                            (cons Nat (succ zero) (nil Nat)))))

; Induction over xs, lifting the recursive equality under cons via J.
(= (append-right $app)
  (quote (fn A (Sort 0) (fn xs (List A)
     (IndG List (Params A)
       (fn zs (List A) (Id (List A) (App (App (App $app A) zs) (nil A)) zs))
       (Cases
         (Case nil (Refl (nil A)))
         (Case cons (fn x (fn tail (fn ih
           (J (List A) (App (App (App $app A) tail) (nil A))
             (fn ys (List A)
               (fn proof (Id (List A) (App (App (App $app A) tail) (nil A)) ys)
                 (Id (List A) (cons A x (App (App (App $app A) tail) (nil A))) (cons A x ys))))
             (Refl (cons A x (App (App (App $app A) tail) (nil A))))
             tail ih))))))
       (Indices) xs)))))

!(let* (($app (append-term)) ($p (append-right $app)))
   (type:check $p
     (Pi A (Sort 0) (Pi xs (List A) (Id (List A) (App (App (App $app A) xs) (nil A)) xs)))))

!(let $p (append-right (append-term))
   (type:normal (App (App $p Bool) (cons Bool True (cons Bool False (nil Bool))))))

; Reflexivity alone is not the inductive proof at a neutral list.
!(let $app (append-term)
   (case (type:check (fn A (fn xs (Refl xs)))
          (Pi A (Sort 0) (Pi xs (List A)
             (Id (List A) (App (App (App $app A) xs) (nil A)) xs))))
     (((Rejected $reason $term) (NotByReflexivity $reason))
      ($other $other))))
