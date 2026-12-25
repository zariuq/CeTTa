!(import! &self identity (cong trans))

; Complete induction on Nat. The history before n stores one result
; at each earlier argument. A call has to say which result it wants
; and supply evidence that it is already in the history.
(: AtMost (Inductive 0 (Pi i Nat (Pi j Nat (Sort 0)))
    (Constructors
      (at-limit (Pi i Nat (AtMost i i)))
      (below-step (Pi i Nat (Pi j Nat (Pi p (AtMost i j) (AtMost i (succ j)))))))))
(: raise-both (Definition
    (Pi i Nat (Pi j Nat (Pi p (AtMost i j) (AtMost (succ i) (succ j)))))
    (fn i (fn j (fn p (IndG AtMost (Params)
       (fn a (fn b (fn h (AtMost (succ a) (succ b)))))
       (Cases
         (Case at-limit (fn a (at-limit (succ a))))
         (Case below-step (fn a (fn b (fn h (fn ih (below-step (succ a) (succ b) ih)))))))
       (Indices i j) p))))))
(: Before (Definition
    (Pi P (Pi t Nat (Sort 0)) (Pi n Nat (Sort 0)))
    (fn P (fn n (IndG Nat (Params) (fn j (Sort 0))
        (Cases (Case zero Unit)
               (Case succ (fn j (fn past (Sigma value (App P j) past)))))
        (Indices) n)))))

(: recall (Definition
    (Pi P (Pi t Nat (Sort 0)) (Pi i Nat (Pi j Nat (Pi p (AtMost i j)
       (Pi history (Ref Before P (succ j)) (App P i))))))
    (fn P (fn i (fn j (fn p (IndG AtMost (Params)
       (fn a (fn b (fn h (Pi history (Ref Before P (succ b)) (App P a)))))
       (Cases
         (Case at-limit (fn a (fn history (Fst history))))
         (Case below-step (fn a (fn b (fn h (fn ih (fn history (App ih (Snd history)))))))))
       (Indices i j) p)))))))
(: course (Definition
    (Pi P (Pi t Nat (Sort 0))
      (Pi step (Pi i Nat (Pi past (Ref Before P i) (App P i)))
        (Pi n Nat (App P n))))
    (fn P (fn step (fn n
      (App (App step n)
        (IndG Nat (Params) (fn i (Ref Before P i))
          (Cases (Case zero ())
                 (Case succ (fn i (fn past (Pair (App (App step i) past) past)))))
          (Indices) n)))))))

(: within (Definition
    (Pi i Nat (Pi j Nat (Pi k Nat (Pi p (AtMost i j)
       (Pi q (AtMost j k) (AtMost i k))))))
    (fn i (fn j (fn k (fn p (fn q
      (App (IndG AtMost (Params)
        (fn a (fn b (fn h (Pi input (AtMost i a) (AtMost i b)))))
        (Cases (Case at-limit (fn a (fn input input)))
               (Case below-step (fn a (fn b (fn h (fn ih
                 (fn input (below-step i b (App ih input)))))))))
        (Indices j k) q) p))))))))

(: reserve (Definition (Pi k Nat (Pi extra Nat Nat))
   (fn k (fn extra (IndG Nat (Params) (fn i Nat)
       (Cases (Case zero extra) (Case succ (fn i (fn earlier (succ earlier)))))
       (Indices) k)))))

(: reserve-zero (Definition (Pi k Nat (Id Nat (Ref reserve k zero) k))
   (fn k (IndG Nat (Params) (fn i (Id Nat (Ref reserve i zero) i))
      (Cases (Case zero (Refl zero))
             (Case succ (fn j (fn ih
               (Ref cong Nat Nat (fn i (succ i)) (Ref reserve j zero) j ih)))))
      (Indices) k))))
(: reserve-next (Definition (Pi k Nat (Pi d Nat
      (Id Nat (Ref reserve k (succ d)) (succ (Ref reserve k d)))))
   (fn k (fn d (IndG Nat (Params)
      (fn i (Id Nat (Ref reserve i (succ d)) (succ (Ref reserve i d))))
      (Cases (Case zero (Refl (succ d)))
             (Case succ (fn j (fn ih
               (Ref cong Nat Nat (fn i (succ i))
                 (Ref reserve j (succ d)) (succ (Ref reserve j d)) ih)))))
      (Indices) k)))))

; Compute the spare part of a bound along with its reconstruction law.
(: spare (Definition
   (Pi i Nat (Pi j Nat (Pi h (AtMost i j)
     (Sigma d Nat (Id Nat (Ref reserve i d) j)))))
   (fn i (fn j (fn h (IndG AtMost (Params)
     (fn a (fn b (fn p (Sigma d Nat (Id Nat (Ref reserve a d) b)))))
     (Cases
       (Case at-limit (fn a (Pair zero (Ref reserve-zero a))))
       (Case below-step (fn a (fn b (fn p (fn ih
         (Pair (succ (Fst ih))
           (Ref trans Nat (Ref reserve a (succ (Fst ih))) (succ (Ref reserve a (Fst ih))) (succ b)
              (Ref reserve-next a (Fst ih))
              (Ref cong Nat Nat (fn i (succ i)) (Ref reserve a (Fst ih)) b (Snd ih))))))))))
     (Indices i j) h))))))
