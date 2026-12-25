; The old equations ignore the second argument. The replacement is
; addition and carries a proof of its right-zero law. They disagree as
; binary functions, yet give the same answer for each requested depth.
!(import-as! &self affine aff)
!(import-as! &self equations eqs)
!(bind! &old (eqs:install (quote (Source
    (Record (: rec.height (Pi n Nat (Pi m Nat Nat))))
    (Record (= (rec.height zero $x) zero))
    (Record (= (rec.height (succ $k) $b) (succ (rec.height $k $b))))))))
!(bind! &plan (aff:prepare &old 42))
; Give one source two readings: executable equations and induction.
; right-zero is checked at a variable n, not at a sample of inputs.
!(bind! &doc (quote (Source
    (Record (: rec.plus (Pi n Nat (Pi m Nat Nat))))
    (Record (= (rec.plus zero $x) $x))
    (Record (= (rec.plus (succ $k) $b) (succ (rec.plus $k $b)))))))
!(bind! &claim (quote (Pi n Nat (Id Nat (Ref rec.plus n zero) n))))
!(bind! &proof (quote (fn n
    (IndG Nat (Params) (fn k (Id Nat (Ref rec.plus k zero) k))
      (Cases (Case zero (Refl zero))
             (Case succ (fn k (fn ih
               (J Nat (Ref rec.plus k zero)
                   (fn y (fn p (Id Nat (succ (Ref rec.plus k zero)) (succ y))))
                   (Refl (succ (Ref rec.plus k zero))) k ih)))))
      (Indices) n))))
!(bind! &m (eqs:prove &doc right-zero &claim &proof))
!(bind! &post (quote (fn n Nat (fn y Nat (Id Nat y n)))))
!(module:query &old (quote (rec.height zero (succ zero))))
!(module:query &m (quote (rec.plus zero (succ zero))))
!(aff:apply &plan 7)
!(case (aff:contract host:equation-contract "check" &old 42 &m zero &post &plan)
    (((Reviewed $id $hash $reuse) (aff:apply $reuse 10000))
     ($other $other)))

; A candidate for addition at one fails the requested law at zero.
; Keep both occurrences of the good proposal and inspect all outcomes.
!(bind! &other (aff:prepare &m 1))
!(bind! &offers ((Candidate &old 42 &plan) (Candidate &m 1 &other) (Candidate &old 42 &plan)))
!(case (aff:contracts host:equation-contract "check" &offers &m zero &post)
   (((NotReviewed $reason) $reason)
    ($rows (map-atom $rows $row
       (case $row
         (((Reviewed $id $hash $method) (aff:apply $method 12))
          ((NotReviewed (Receipt $hash $why)) $why)
          ($else $else)))))))

; Only when the caller asks, recover proof syntax for one answer.
!(let $y (aff:apply &plan 4)
   (case (aff:witness &m zero &post (aff:unary 4) (aff:unary $y))
     (((Witness $term $T)
       (case (module:query &m (quote (type:check $term $T)))
          (((Answers ((Checked $type))) (Explained $y $term))
           ($bad $bad))))
      ($other $other))))

; This true theorem ignores y. It cannot certify a wrong output.
!(bind! &constant (eqs:prove &doc unrelated
      (quote (Pi n Nat (Id Nat n n))) (quote (fn n (Refl n)))))
!(bind! &weak (quote (fn n Nat (fn y Nat (Id Nat n n)))))
!(case (aff:witness &constant zero &weak (succ zero) zero)
  (((NotWitnessed (Answers ((Rejected $why $q)))) $why)
   ($other $other)))

; A saved number can be explained against the original module without
; the working Space. The annotation is data, never a proof premise.
!(bind! &q (Question &m zero &post 4))
!(aff:explain (Conclusion 4 Unknown &q) 7)
!(case (aff:explain (Conclusion 4 Unknown &q) 8)
    (((Witness $w $T) (Rebuilt $w)) ($other $other)))
!(case (aff:explain (Conclusion 3 Unknown &q) 8)
    (((NotWitnessed $why) NotWitnessed) ($other $other)))
!(aff:explain (Conclusion -1 Unknown &q) 8)
