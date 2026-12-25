!(import! &self vectors (Cons End end Nil pack-vector Tuple Vec))
!(import! &self hedberg (absurd))
!(import! &self identity (sym))
!(import! &self empty (Void))

; Below n i computes the type of evidence that i < n.
(: Below (Definition (Pi n Nat (Pi i Nat (Sort 0)))
  (fn n
    (IndG Nat (Params) (fn k Nat (Pi i Nat (Sort 0)))
      (Cases (Case zero (fn i Void))
             (Case succ (fn k (fn smaller (fn i
                (IndG Nat (Params) (fn j Nat (Sort 0))
                  (Cases (Case zero End) (Case succ (fn j (fn ih (App smaller j)))))
                  (Indices) i))))))
      (Indices) n))))

(: Fin (Definition (Pi n Nat (Sort 0))
  (fn n (Sigma i Nat (Ref Below n i)))))

(: first-index (Definition (Pi n Nat (Ref Fin (succ n)))
  (fn n (Pair zero end))))
(: next-index (Definition (Pi n Nat (Pi i (Ref Fin n) (Ref Fin (succ n))))
  (fn n (fn i (Pair (succ (Fst i)) (Snd i))))))

; A successor index carries the bound needed by the tail.
(: at-cons (Definition
  (Pi A (Sort 0) (Pi n Nat (Pi x A (Pi recur (Pi j (Ref Fin n) A)
      (Pi i (Ref Fin (succ n)) A)))))
  (fn A (fn n (fn x (fn recur (fn i
    (App (IndG Nat (Params)
      (fn j Nat (Pi p (Ref Below (succ n) j) A))
      (Cases (Case zero (fn p x))
             (Case succ (fn j (fn ih (fn p (App recur (Pair j p)))))))
      (Indices) (Fst i))
      (Snd i)))))))))

(: at-tuple (Definition
  (Pi A (Sort 0) (Pi n Nat (Pi xs (Ref Tuple A n) (Pi i (Ref Fin n) A))))
  (fn A (fn n
    (IndG Nat (Params)
       (fn k Nat (Pi xs (Ref Tuple A k) (Pi i (Ref Fin k) A)))
       (Cases
         (Case zero (fn xs (fn i (Ref absurd A (Snd i)))))
         (Case succ (fn k (fn recur (fn xs
            (Ref at-cons A k (Fst xs) (App recur (Snd xs))))))))
       (Indices) n)))))

; The same branch operation also works directly on the indexed family.
(: at-vector (Definition
  (Pi A (Sort 0) (Pi n Nat (Pi xs (Vec A n) (Pi i (Ref Fin n) A))))
  (fn A (fn n (fn xs
    (IndG Vec (Params A) (fn k (fn ys (Pi i (Ref Fin k) A)))
       (Cases
         (Case Nil (fn i (Ref absurd A (Snd i))))
         (Case Cons (fn k (fn x (fn tail (fn recur (Ref at-cons A k x recur)))))))
       (Indices n) xs))))))

; Build the object program from four pieces of code. The function itself
; is closed. Length code n is shared by the tuple and the index.
(: stage-at (Definition
  (Pi A (Code (Sort 0)) (Pi n (Code Nat)
    (Pi xs (Code (Ref Tuple (Unquote A) (Unquote n)))
      (Pi i (Code (Ref Fin (Unquote n))) (Code (Unquote A))))))
  (fn A (fn n (fn xs (fn i
    (CodeApp (CodeApp (CodeApp (CodeApp (quote (Ref at-tuple)) A) n) xs) i)))))))

; Even when all four operands are variables, running the staged
; application is the same computation as reading the decoded tuple.
(: run-stage-at (Definition
  (Pi A (Code (Sort 0)) (Pi n (Code Nat)
    (Pi xs (Code (Ref Tuple (Unquote A) (Unquote n)))
      (Pi i (Code (Ref Fin (Unquote n)))
        (Id (Unquote A)
            (Unquote (Ref stage-at A n xs i))
            (Ref at-tuple (Unquote A) (Unquote n) (Unquote xs) (Unquote i)))))))
  (fn A (fn n (fn xs (fn i
    (Refl (Ref at-tuple (Unquote A) (Unquote n) (Unquote xs) (Unquote i)))))))))

; A pointwise induction hypothesis suffices for the tail. Split the
; actual index; never turn pointwise agreement into function identity.
(: at-cons-cong (Definition
  (Pi A (Sort 0) (Pi n Nat (Pi x A
    (Pi f (Pi u (Ref Fin n) A) (Pi g (Pi u (Ref Fin n) A)
      (Pi agree (Pi j (Ref Fin n) (Id A (App f j) (App g j)))
        (Pi i (Ref Fin (succ n)) (Id A (Ref at-cons A n x f i) (Ref at-cons A n x g i)))))))))
  (fn A (fn n (fn x (fn f (fn g (fn agree (fn i
    (App (IndG Nat (Params)
       (fn j Nat (Pi p (Ref Below (succ n) j)
         (Id A (Ref at-cons A n x f (Pair j p)) (Ref at-cons A n x g (Pair j p)))))
       (Cases (Case zero (fn p (Refl x)))
              (Case succ (fn j (fn ih (fn p (App agree (Pair j p)))))))
       (Indices) (Fst i))
      (Snd i)))))))))))

(: pack-at (Definition
  (Pi A (Sort 0) (Pi n Nat (Pi xs (Vec A n)
    (Pi i (Ref Fin n) (Id A (Ref at-vector A n xs i)
                         (Ref at-tuple A n (Ref pack-vector A n xs) i))))))
  (fn A (fn n (fn xs
    (IndG Vec (Params A)
      (fn k (fn ys (Pi i (Ref Fin k)
        (Id A (Ref at-vector A k ys i) (Ref at-tuple A k (Ref pack-vector A k ys) i)))))
      (Cases
        (Case Nil (fn i (Refl (Ref absurd A (Snd i)))))
        (Case Cons (fn k (fn x (fn tail (fn ih
          (Ref at-cons-cong A k x (Ref at-vector A k tail)
               (Ref at-tuple A k (Ref pack-vector A k tail)) ih)))))))
      (Indices n) xs))))))

; Two independent implementations meet in one checked identity:
; stage packing and tuple lookup, then compare with direct Vec induction.
(: stage-vector (Definition
  (Pi A (Code (Sort 0)) (Pi n (Code Nat)
    (Pi xs (Code (Vec (Unquote A) (Unquote n)))
      (Pi i (Code (Ref Fin (Unquote n))) (Code (Unquote A))))))
  (fn A (fn n (fn xs (fn i
    (Ref stage-at A n (CodeApp (CodeApp (CodeApp (quote (Ref pack-vector)) A) n) xs) i)))))))

(: run-stage-vector (Definition
  (Pi A (Code (Sort 0)) (Pi n (Code Nat)
    (Pi xs (Code (Vec (Unquote A) (Unquote n)))
      (Pi i (Code (Ref Fin (Unquote n)))
        (Id (Unquote A)
            (Unquote (Ref stage-vector A n xs i))
            (Ref at-vector (Unquote A) (Unquote n) (Unquote xs) (Unquote i)))))))
  (fn A (fn n (fn xs (fn i
    (Ref sym (Unquote A)
      (Ref at-vector (Unquote A) (Unquote n) (Unquote xs) (Unquote i))
      (Unquote (Ref stage-vector A n xs i))
      (Ref pack-at (Unquote A) (Unquote n) (Unquote xs) (Unquote i)))))))))

; A path between lengths transports a tuple. In particular a path
; from zero to a successor would give a first element of an empty type.
(: transport-tuple (Definition
  (Pi A (Sort 0) (Pi n Nat (Pi m Nat (Pi p (Id Nat n m)
    (Pi xs (Ref Tuple A n) (Ref Tuple A m))))))
  (fn A (fn n (fn m (fn p (fn xs
    (J Nat n (fn k Nat (fn eq (Id Nat n k) (Ref Tuple A k))) xs m p))))))))

(: exclude-length (Definition
  (Pi n (Code Nat) (Pi p (Code (Id Nat zero (succ (Unquote n)))) Void))
  (fn n (fn p
    (Fst (Ref transport-tuple Void zero (succ (Unquote n)) (Unquote p) end))))))
