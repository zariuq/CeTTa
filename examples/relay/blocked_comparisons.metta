; Two step methods in the same context. The input, not a change
; of program, decides whether the difference between them matters.
!(import! &self judgment)
!(import-as! &self mathematics math)
!(bind! &m (math:freeze))
!(bind! &step (quote (Pi i Nat (Pi h Nat Nat))))

(= (ask-equality $q)
   (let (Readings $claim $result (Judged $id $call $verdict))
          (judgment:compare &m $q 300000)
     (case $result
       (((Evidence $name $goal $proof $steps)
         (let (Readings $q2 $checked $local) (judgment:replay &m $q $proof 300000)
           (Report (car-atom $verdict) (Replay (== $checked $result)))))
        ($bad (Report (car-atom $verdict) $bad))))))

(= (two-steps $input)
   (let $S &step
     (ask-equality (quote
       (agrees (Pi f $S (Pi g $S (Pi n Nat Nat)))
         (fn f $S (fn g $S (fn n Nat
           (IndG Nat (Params) (fn k Nat)
             (Cases (Case zero zero) (Case succ (fn i (fn h (App (App f i) h)))))
             (Indices) (App $input n)))))
         (fn f $S (fn g $S (fn n Nat
           (IndG Nat (Params) (fn k Nat)
             (Cases (Case zero zero) (Case succ (fn i (fn h (App (App g i) h)))))
             (Indices) (App $input n))))))))))

!(two-steps (quote (fn k Nat k)))
!(two-steps (quote (fn k Nat zero)))

; The result depends on the path itself. Compare the unwritten and
; written motives under a fresh endpoint and a fresh path.
!(ask-equality (quote
  (agrees (Pi n Nat (Pi q (Id Nat zero n) (Id (Id Nat zero n) q q)))
    (fn n Nat (fn q (Id Nat zero n)
      (J Nat zero (fn y (fn p (Id (Id Nat zero y) p p)))
         (Refl (Refl zero)) n q)))
    (fn n Nat (fn q (Id Nat zero n)
      (J Nat zero (fn y Nat (fn p (Id Nat zero y) (Id (Id Nat zero y) p p)))
         (Refl (Refl zero)) n q))))))

; A constant motive does not identify two different path variables.
!(ask-equality (quote
  (agrees (Pi p (Id Nat zero zero) (Pi q (Id Nat zero zero) Nat))
    (fn p (Id Nat zero zero) (fn q (Id Nat zero zero)
      (J Nat zero (fn y (fn h Nat)) zero zero p)))
    (fn p (Id Nat zero zero) (fn q (Id Nat zero zero)
      (J Nat zero (fn y (fn h Nat)) zero zero q))))))
