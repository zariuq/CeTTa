!(import! &self relay_formation)

; A count belongs to a specific sensor. In the target each Tally
; becomes Nat. The motive and each method still receive the index.
(: Tally (Inductive 1 (Pi A (Sort 0) (Pi id A (Sort 0)))
  (Constructors
    (begin (Pi A (Sort 0) (Pi id A (Tally A id))))
    (counted (Pi A (Sort 0) (Pi id A (Pi t (Tally A id) (Tally A id))))))))

(: reading (Definition (Sigma actual Nat (Sigma n Nat (Id Nat actual (succ zero))))
  (IndG Tally (Params Nat) (fn i (fn t (Sigma actual Nat (Sigma n Nat (Id Nat actual i)))))
  (Cases (Case counted (fn id (fn prior (fn ih (Pair (Fst ih) (Pair (succ (Fst (Snd ih))) (Snd (Snd ih))))))))
         (Case begin (fn id (Pair id (Pair zero (Refl id))))))
  (Indices (succ zero)) (counted Nat (succ zero) (counted Nat (succ zero) (begin Nat (succ zero)))))))
!(type:normal (Ref reading))

; Change just the sensor of the inner counter.
!(type:infer (counted Nat (succ zero) (begin Nat zero)))

!(bind! &family (formation:paths (formation:source (quote (Tally)))))
!(bind! &ops (quote ((Tally 0))))
!(bind! &client (formation:client reading))
!(bind! &implementation (quote
 ((Tally (fn A (fn i Nat)))
  (begin (fn A (fn i zero)))
  (counted (fn A (fn i (fn t (succ t)))))
  ((Elim Tally) (fn A (fn P (fn first (fn more (fn i (fn t
     (IndG Nat (Params) (App P i)
       (Cases (Case zero (App first i)) (Case succ (App more i))) (Indices) t)))))))))))

; A claimed result is part of the question, not read from type:normal.
!(bind! &expected (quote (Pair (succ zero) (Pair (succ (succ zero)) (Refl (succ zero))))))
(= (ask-review $question)
    (case (formation:eliminate host:formation "formation" 192 &family &ops
            (cons-atom $question ()))
      (((Audited $who ((Receipt $id $answer))) $answer)
       ($other $other))))
(= (computation $table (Has $term $T) $expected)
   (quote (Compute $table (At $term $expected $T))))

!(ask-review &client)
!(ask-review (computation &implementation &client &expected))
!(ask-review (computation &implementation &client (quote (Pair (succ zero) (Pair zero (Refl (succ zero)))))))
