; Each successor asks for an identity witness at its predecessor.
; All complete calls return the same value. Their obligations differ.
!(import! &self judgment)
!(import-as! &self mathematics math)
!(bind! &m (math:freeze))
!(bind! &questions
  (quote (fn n Nat
    (IndG Nat (Params) (fn i (Sort 0))
       (Cases (Case zero Nat)
              (Case succ (fn k (fn ih (Pi proof (Id Nat k k) ih)))))
       (Indices) n))))
!(bind! &ask
  (let $q &questions
    (quote (fn n Nat
      (IndG Nat (Params) (fn i (App $q i))
        (Cases (Case zero zero)
               (Case succ (fn k (fn ih (fn proof ih)))))
        (Indices) n)))))
!(bind! &two (let $f &ask (quote (App $f (Fst (Pair (succ (succ zero)) zero))))))
!(bind! &proofs (quote ((Refl (succ zero)) (Refl zero))))
!(bind! &wrong (quote ((Refl (succ zero)) (Refl (succ zero)))))

; A derivation travels with the accepted inputs, not with the refusal.
!(let* (((Stopped $reason $left (Reviewed $id (Course $f $kept $ds $T) $p))
           (judgment:course &m &two &wrong 1000000))
        ($old (judgment:replay-course &m &two $kept $p 1000000))
        ($rest (judgment:replay-course &m &two &proofs $p 1000000)))
   (Paused $reason $left (Keep $kept) (Earlier (car-atom $old)) (Longer $rest)))

!(let* ((($a $b) &proofs)
        ((Reviewed $key (Course $f $args $domains $U) $article)
          (judgment:course &m &two &proofs 1000000))
        ($replay (judgment:replay-course &m $f $args $article 1000000)))
    (Asked $domains (Remaining (car-atom $U))
       (Replay (car-atom $replay)) (Answer (type:normal (App (App $f $a) $b)))))
