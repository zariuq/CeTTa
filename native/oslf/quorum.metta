; The module supplies exactly the finite voter and quorum types,
; membership steps and the ordinal number of each voter.
; A bound holds when its upper index is its lower index plus a gap.
(: addNat (Definition (Pi x Nat (Pi n Nat Nat))
  (fn x (fn n (IndG Nat (Params) (fn m Nat)
     (Cases (Case zero x) (Case succ (fn m (fn total (succ total)))))
     (Indices) n)))))

(: Bound (Inductive 1 (Pi l Nat (Pi r Nat (Sort 0)))
  (Constructors (byGap (Pi l Nat (Pi n Nat (Bound l (Ref addNat l n))))))))

; Covered x y b n carries n strictly increasing common voters at or above b.
(: Covered (Inductive 0 (Pi x Quorum (Pi y Quorum (Pi b Nat (Pi n Nat (Sort 0)))))
  (Constructors
    (endCover (Pi x Quorum (Pi y Quorum (Pi b Nat (Covered x y b zero)))))
    (addCover (Pi x Quorum (Pi y Quorum (Pi b Nat (Pi v Voter (Pi n Nat
      (Pi o (Bound b (Ref ordinal v)) (Pi l (Member x v) (Pi r (Member y v)
      (Pi rest (Covered x y (succ (Ref ordinal v)) n) (Covered x y b (succ n)))))))))))))))

; The same ordered list, with one proof of a predicate at each member.
(: Marked (Inductive 1
  (Pi P (Pi v Voter (Sort 0)) (Pi b Nat (Pi n Nat (Sort 0))))
  (Constructors
    (noneMarked (Pi P (Pi v Voter (Sort 0)) (Pi b Nat (Marked P b zero))))
    (moreMarked (Pi P (Pi v Voter (Sort 0))
      (Pi b Nat (Pi v Voter (Pi n Nat (Pi o (Bound b (Ref ordinal v))
        (Pi hit (App P v) (Pi rest (Marked P (succ (Ref ordinal v)) n) (Marked P b (succ n)))))))))))))

; Map an overlap witness to a list of the same length. At every step the
; two membership proofs supply exactly the arguments of the given function.
(: markOverlap (Definition
  (Pi P (Pi v Voter (Sort 0))
    (Pi x Quorum (Pi y Quorum (Pi b Nat (Pi n Nat (Pi cover (Covered x y b n)
      (Pi both (Pi v Voter (Pi l (Member x v) (Pi r (Member y v) (App P v))))
          (Marked P b n))))))))
  (fn P (fn x (fn y (fn b (fn n (fn cover
    (IndG Covered (Params)
      (fn p (fn q (fn low (fn width (fn h
        (Pi both (Pi v Voter (Pi l (Member p v) (Pi r (Member q v) (App P v))))
            (Marked P low width)))))))
      (Cases
        (Case endCover (fn p (fn q (fn low (fn both (noneMarked P low))))))
        (Case addCover (fn p (fn q (fn low (fn v (fn k (fn order (fn left (fn right
          (fn tail (fn ih (fn both
            (moreMarked P low v k order (App (App (App both v) left) right)
                        (App ih both)))))))))))))))
      (Indices x y b n) cover)))))))))

(: Void (Inductive 0 (Sort 0) (Constructors)))

; A fault allowance rules out every increasing list of n+1 faulty voters.
(: AtMost (Definition
  (Pi fault (Pi v Voter (Sort 0)) (Pi n Nat (Sort 0)))
  (fn fault (fn n (Pi excess (Marked fault zero (succ n)) Void)))))

(: Signed (Definition
  (Pi support (Pi v Voter (Sort 0)) (Pi q Quorum (Sort 0)))
  (fn support (fn q (Pi v Voter (Pi p (Member q v) (App support v)))))))

; For any two votes that only a faulty voter can cast together, two
; quorums cannot both certify them if the fault bound holds.
(: Agreement (Definition
  (Pi n Nat (Sort 1))
  (fn n (Pi fault (Pi v Voter (Sort 0)) (Pi bound (Ref AtMost fault n)
    (Pi L (Pi v Voter (Sort 0)) (Pi R (Pi v Voter (Sort 0))
      (Pi conflict (Pi v Voter (Pi l (App L v) (Pi r (App R v) (App fault v))))
        (Pi x Quorum (Pi y Quorum
          (Pi a (Ref Signed L x) (Pi b (Ref Signed R y) Void))))))))))))

(: excludeConflict (Definition
  (Pi n Nat (Pi overlap (Pi x Quorum (Pi y Quorum (Covered x y zero (succ n))))
                (Ref Agreement n)))
  (fn n (fn overlap (fn fault (fn bound (fn L (fn R (fn conflict
    (fn x (fn y (fn a (fn b
      (App bound
        (Ref markOverlap fault x y zero (succ n) (App (App overlap x) y)
          (fn v (fn l (fn r
            (App (App (App conflict v) (App (App a v) l)) (App (App b v) r))))))))))))))))))))
