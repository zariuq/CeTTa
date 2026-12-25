!(import! &self hedberg (decidable-uip DecidableId Decision Excluded Found
                         UIP))
!(import! &self identity (cong sym))
!(import! &self empty (Void))

; Transport unit across an alleged path between unlike constructors.
(: at-zero (Definition (Pi k Nat (Sort 0))
   (fn k (IndG Nat (Params) (fn n Nat (Sort 0))
     (Cases (Case zero Unit) (Case succ (fn n (fn ih Void)))) (Indices) k))))

(: zero-apart (Definition (Pi n Nat (Pi p (Id Nat zero (succ n)) Void))
   (fn n (fn p (J Nat zero (fn k Nat (fn e (Id Nat zero k) (Ref at-zero k)))
                    () (succ n) p)))))

(: pred (Definition (Pi n Nat Nat)
   (fn n (IndG Nat (Params) (fn k Nat Nat)
     (Cases (Case zero zero) (Case succ (fn k (fn ih k)))) (Indices) n))))

; Carry a proof forward by congruence, or a refutation back by pred.
(: step-decision (Definition
  (Pi m Nat (Pi n Nat (Pi d (Decision (Id Nat m n)) (Decision (Id Nat (succ m) (succ n))))))
  (fn m (fn n (fn d
    (IndG Decision (Params (Id Nat m n))
      (fn choice (Decision (Id Nat m n)) (Decision (Id Nat (succ m) (succ n))))
      (Cases
        (Case Found (fn p (Found (Id Nat (succ m) (succ n))
                     (Ref cong Nat Nat (fn k (succ k)) m n p))))
        (Case Excluded (fn no (Excluded (Id Nat (succ m) (succ n))
                     (fn q (App no (Ref cong Nat Nat (Ref pred) (succ m) (succ n) q)))))))
      (Indices) d))))))

(: compare-nat (Definition (Ref DecidableId Nat)
  (fn k (IndG Nat (Params) (fn m Nat (Pi n Nat (Decision (Id Nat m n))))
    (Cases
      (Case zero
        (fn n (IndG Nat (Params) (fn j Nat (Decision (Id Nat zero j)))
          (Cases
            (Case zero (Found (Id Nat zero zero) (Refl zero)))
            (Case succ (fn j (fn ih
               (Excluded (Id Nat zero (succ j)) (Ref zero-apart j))))))
          (Indices) n)))
      (Case succ
        (fn i (fn smaller (fn n
          (IndG Nat (Params) (fn j Nat (Decision (Id Nat (succ i) j)))
            (Cases
              (Case zero
                (Excluded (Id Nat (succ i) zero)
                  (fn eq (Ref zero-apart i (Ref sym Nat (succ i) zero eq)))))
              (Case succ (fn j (fn ih (Ref step-decision i j (App smaller j))))))
            (Indices) n))))))
    (Indices) k))))

(: nat-uip (Definition (Ref UIP Nat)
  (Ref decidable-uip Nat (Ref compare-nat))))

; Recheck the computed object, not just its tag. Keep failed attempts
; separate from a genuine argument that the equality leads to Void.
(= (nat:compare $m $n)
   (case (type:normal (Ref compare-nat $m $n))
     (((Normal $d (Found $claim $proof))
        (Pair found (type:check $proof (Id Nat $m $n))))
      ((Normal $d (Excluded $claim $refute))
        (Pair excluded (type:check $refute (Pi p (Id Nat $m $n) Void))))
      ($other $other))))
