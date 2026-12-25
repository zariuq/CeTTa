!(import! &self identity (cong sym))

; Two descriptions of length-indexed data, with the same element type.
; Vec stores a constructor spine. Tuple computes a type from its length.
(: Vec (Inductive 1 (Pi A (Sort 0) (Pi n Nat (Sort 0)))
     (Constructors
       (Nil (Pi A (Sort 0) (Vec A zero)))
       (Cons (Pi A (Sort 0) (Pi n Nat (Pi x A (Pi xs (Vec A n) (Vec A (succ n))))))))))

(: End (Inductive 0 (Sort 0) (Constructors (end End))))

(: Tuple (Definition (Pi A (Sort 0) (Pi n Nat (Sort 0)))
  (fn A (fn n
    (IndG Nat (Params) (fn k Nat (Sort 0))
      (Cases (Case zero End) (Case succ (fn k (fn rest (Sigma x A rest)))))
      (Indices) n)))))

(: pack-vector (Definition
  (Pi A (Sort 0) (Pi n Nat (Pi xs (Vec A n) (Ref Tuple A n))))
  (fn A (fn n (fn xs
    (IndG Vec (Params A) (fn k Nat (fn ys (Vec A k) (Ref Tuple A k)))
      (Cases (Case Nil end) (Case Cons (fn k (fn x (fn tail (fn rest (Pair x rest)))))))
      (Indices n) xs))))))

(: unpack-vector (Definition
  (Pi A (Sort 0) (Pi n Nat (Pi p (Ref Tuple A n) (Vec A n))))
  (fn A (fn n
    (IndG Nat (Params) (fn k Nat (Pi p (Ref Tuple A k) (Vec A k)))
      (Cases (Case zero (fn p (Nil A)))
             (Case succ (fn k (fn recur (fn p (Cons A k (Fst p) (App recur (Snd p))))))))
      (Indices) n)))))

; Vector induction: packing then unpacking returns the given vector.
(: unpack-pack (Definition
  (Pi A (Sort 0) (Pi n Nat (Pi v (Vec A n)
    (Id (Vec A n) (Ref unpack-vector A n (Ref pack-vector A n v)) v))))
  (fn A (fn n (fn v
    (IndG Vec (Params A)
      (fn k Nat (fn xs (Vec A k)
        (Id (Vec A k) (Ref unpack-vector A k (Ref pack-vector A k xs)) xs)))
      (Cases
        (Case Nil (Refl (Nil A)))
        (Case Cons
          (fn k (fn x (fn tail (fn ih
            (Ref cong (Vec A k) (Vec A (succ k))
              (fn rest (Cons A k x rest))
              (Ref unpack-vector A k (Ref pack-vector A k tail)) tail ih)))))))
      (Indices n) v))))))

; Index induction: the empty tuple is unique by End elimination.
; At a successor length, transport the actual tail while keeping the head.
; The reflexive case uses eta at the known pair type.
(: pack-unpack (Definition
  (Pi A (Sort 0) (Pi n Nat (Pi p (Ref Tuple A n)
    (Id (Ref Tuple A n) (Ref pack-vector A n (Ref unpack-vector A n p)) p))))
  (fn A (fn n
    (IndG Nat (Params)
      (fn k Nat (Pi p (Ref Tuple A k)
        (Id (Ref Tuple A k) (Ref pack-vector A k (Ref unpack-vector A k p)) p)))
      (Cases
        (Case zero (fn p (IndG End (Params) (fn e End (Id End end e))
                         (Cases (Case end (Refl end))) (Indices) p)))
        (Case succ
          (fn k (fn ih (fn p
            (J (Ref Tuple A k) (Snd p)
              (fn r (Ref Tuple A k)
                (fn path (Id (Ref Tuple A k) (Snd p) r)
                  (Id (Ref Tuple A (succ k)) (Pair (Fst p) r) p)))
              (Refl p)
              (Ref pack-vector A k (Ref unpack-vector A k (Snd p)))
              (Ref sym (Ref Tuple A k)
                   (Ref pack-vector A k (Ref unpack-vector A k (Snd p)))
                   (Snd p) (App ih (Snd p)))))))))
      (Indices) n)))))
