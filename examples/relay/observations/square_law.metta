; Count pairs by the halves containing the two positions.
!(include "retained_score.metta")
!(bind! &book (plan:book &self (quote (
  (quadratic : Nat -> Nat -> Nat)
  (= (quadratic $l $r)
     (plus (plus (times $l $l) (plus (times $l $r) (times $l $r))) (times $r $r)))))))
!(bind! &goal (quote (theorem square-sum (l r : Nat)
    (== (quadratic l r) (times (plus l r) (plus l r)))
    (using times-over-plus times-add-right times-comm plus-assoc plus-comm plus-swap))))
(= (square:search) (auto &self &book &goal))
(= (square:proof) (plan:proof &book &goal 20000000))

; An independent control checks against the named statement in Measure.
(= (reading:square $sp $file $p)
   (let* (($lemmas (map-atom (plan:theorems) $row (reading:lemma $sp $row)))
          ($claims (union-atom $lemmas (quote ((Claim "factor" "Measure.factor" End $p)))))
          ($links (union-atom (reading:links)
                    (quote ((Link (Reference quadratic) "Measure.quadratic" () ()))))))
      (reading:over $file $links $claims)))

(= (review (Page ((Proved (Definition $T $p))) $_))
   (Evidence (car-atom (type:check $p $T))
       (car-atom (type:check $p (Pi l Nat (Pi r Nat
           (Id Nat (quadratic l r) (Ref times (Ref plus l r) (Ref plus l r)))))))))
