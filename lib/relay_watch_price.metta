; One tick to open a log, then two per record (receive and review).
; Move the opening tick from the seed to the result. These are functions
; at a simple type. The proof about their programs is dependent.
!(import! &self relay_judgments)
!(import! &self relay_article)
!(import! &self relay_numerals)

(= (watch:upfront)
   (quote (fn n Nat
     (IndG Nat (Params) (fn k Nat)
       (Cases (Case zero (succ zero)) (Case succ (fn k (fn r (succ (succ r))))))
       (Indices) n))))
(= (watch:invoice)
   (quote (fn n Nat
     (succ (IndG Nat (Params) (fn k Nat)
       (Cases (Case zero zero) (Case succ (fn k (fn r (succ (succ r))))))
       (Indices) n)))))
(= (watch:law $f $g)
   (quote (checks
     (fn n Nat
       (IndG Nat (Params) (fn i (Id Nat (App $f i) (App $g i)))
         (Cases (Case zero (Refl (succ zero)))
           (Case succ (fn k (fn ih
             (J Nat (App $f k)
               (fn y (fn path (Id Nat (succ (succ (App $f k))) (succ (succ y)))))
               (Refl (succ (succ (App $f k)))) (App $g k) ih)))))
         (Indices) n))
     (Pi n Nat (Id Nat (App $f n) (App $g n))))))


; A candidate revision must give a proof at every input. Search for
; an article once; on review the receiver states its own obligation.
(= (watch:derive $alternative $budget)
   (theory:article (theory:derive CubicalPaths (watch:path $alternative) $budget)))

(= (watch:review $alternative $article $budget)
   (watch:review-without $alternative $article $budget ()))

(= (watch:review-without $alternative $article $budget $without)
   (let $claim (watch:law (watch:upfront) $alternative)
     (case (article:excluding CubicalPaths (watch:path $alternative) $article $budget $without)
       (((Reviewed CubicalPaths $rules)
         (let (checks $proof $goal) $claim
           (case (type:check $proof $goal)
             (((Checked $T) (quote (Tariff $alternative (Has $proof $goal) (Rules $rules))))
              ($other $other)))))
        ($other $other)))))

(= (watch:price $code $n)
   (if (nat:integer? $n)
      (let $k (nat:term $n)
        (case (type:normal (App $code $k))
          (((Normal Nat $numeral) (nat:read $numeral))
           ($other $other))))
      (Invalid records)))


(= (watch:line $alt)
   (let* (($f (watch:upfront))
          ((checks $proof $goal) (watch:law $f $alt)))
     (quote (Pointwise Nat (fn i Nat) $f $alt $proof))))
(= (watch:path $alt)
   (let* (($f (watch:upfront)) ($p (watch:line $alt)))
      (quote (connects $p (Pi n Nat Nat) $f $alt))))


; Endpoint and direction are observable parts of a question.
(= (watch:faces $g)
   (let* (($p (watch:line $g))
          ($f (watch:upfront))
          ($n (quote (succ zero))))
     (quote ((connects $p (Pi k Nat Nat) $f $g)
             (endpoint $p IZero $f)
             (endpoint $p IOne $g)
             (connects (Backwards $p) (Pi k Nat Nat) $g $f)
             (connects (AtArgument $p $n) Nat (App $f $n) (App $g $n))))))

; A stronger comparison: transport the receipt along the actual path.
; At n it belongs to the fibre of amounts justified by the original
; tariff at n. The identity eliminator moves the amount and its proof.
(= (watch:receipt-law $base $alt $agree)
  (quote (fn n Nat
     (J Nat (App $base n)
       (fn y (fn path
         (Id (Sigma k Nat (Id Nat (App $base n) k))
           (Ann (Sigma k Nat (Id Nat (App $base n) k))
                (Pair (App $base n) (Refl (App $base n))))
           (Ann (Sigma k Nat (Id Nat (App $base n) k)) (Pair y path)))))
       (Refl (Ann (Sigma k Nat (Id Nat (App $base n) k))
                (Pair (App $base n) (Refl (App $base n)))))
       (App $alt n) (App $agree n)))))

(= (watch:receipts $alt)
  (let* (($base (watch:upfront))
         ((checks $agree $T) (watch:law $base $alt))
         ($law (watch:receipt-law $base $alt $agree))
         ($family (quote (fn n (Sigma k Nat (Id Nat (App $base n) k)))))
         ($before (quote (fn n Nat (Ann (Sigma k Nat (Id Nat (App $base n) k))
                              (Pair (App $base n) (Refl (App $base n)))))))
         ($after (quote (fn n Nat (Ann (Sigma k Nat (Id Nat (App $base n) k))
                              (Pair (App $alt n) (App $agree n)))))))
     (quote (connects (Pointwise Nat $family $before $after $law)
       (Pi n Nat (Sigma k Nat (Id Nat (App $base n) k))) $before $after))))
