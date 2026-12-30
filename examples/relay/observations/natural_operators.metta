; Load after installing the recursive arithmetic in score_program.
; At Nat, + and * take their second argument into the base and step.
; The named recursors return a function of that argument instead.
!(import! &self identity (cong trans sym cong2))

; The two additions have matching zero and successor cases. In the
; product step, first change addition, then its recursive argument.
(: plus-path (Definition (Pi m Nat (Pi n Nat (Id Nat (+ m n) (Ref plus m n))))
  (fn m Nat (fn n Nat
    (IndG Nat (Params) (fn k Nat (Id Nat (+ k n) (Ref plus k n)))
      (Cases (Case zero (Refl n))
             (Case succ (fn k (fn ih
               (Ref cong Nat Nat (fn a (succ a)) (+ k n) (Ref plus k n) ih)))))
      (Indices) m)))))

(: times-path (Definition (Pi m Nat (Pi n Nat (Id Nat (* m n) (Ref times m n))))
  (fn m Nat (fn n Nat
    (IndG Nat (Params) (fn k Nat (Id Nat (* k n) (Ref times k n)))
      (Cases (Case zero (Refl zero))
             (Case succ (fn k (fn ih
               (Ref trans Nat (+ n (* k n)) (Ref plus n (* k n)) (Ref plus n (Ref times k n))
                 (Ref plus-path n (* k n))
                 (Ref cong Nat Nat (fn a (Ref plus n a)) (* k n) (Ref times k n) ih))))))
      (Indices) m)))))
