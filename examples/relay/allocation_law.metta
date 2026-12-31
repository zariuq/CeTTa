!(include "observations/allocations.metta")
!(include "observations/guarded_search.metta")

; A bound is witnessed by the unspent amount and an exact balance.
(: Within (Definition (Pi limit Nat (Pi used Nat (Sort 0)))
  (fn limit (fn used (Sigma left Nat (Id Nat (+ used left) limit))))))
(: spend (Definition (Pi amount Nat (Pi used Nat Nat))
  (fn amount (fn used (+ used amount)))))

; Reassociate the later balance to obtain a witness for an earlier
; state. This is the property a refund would invalidate.
(: regroup (Definition
  (Pi x Nat (Pi q Nat (Pi r Nat (Id Nat (+ x (+ q r)) (+ (+ x q) r)))))
  (fn x (fn q (fn r
    (IndG Nat (Params) (fn a (Id Nat (+ a (+ q r)) (+ (+ a q) r)))
      (Cases (Case zero (Refl (+ q r)))
        (Case succ (fn a (fn ih (Ref cong Nat Nat (fn v (succ v))
          (+ a (+ q r)) (+ (+ a q) r) ih)))))
      (Indices) x))))))

(: before-spending (Definition
  (Pi n Nat (Pi q Nat (Pi x Nat
    (Pi ok (Ref Within n (Ref spend q x)) (Ref Within n x)))))
  (fn n (fn q (fn x (fn ok
    (Pair (+ q (Fst ok))
      (J Nat (+ (+ x q) (Fst ok))
         (fn z (fn _ (Id Nat (+ x (+ q (Fst ok))) z)))
         (Ref regroup x q (Fst ok)) n (Snd ok)))))))))

; Read the guard expression separately from the recursive update.
; They can disagree, even with the same menu and number of steps.
(= (amount-term $term)
   (case $term
     ((((Op +) B C) (Update (quote (fn q Nat (fn x Nat (+ x q))))))
      (B (Update (quote (fn q Nat (fn x Nat x)))))
      (C (Update (quote (fn q Nat (fn x Nat q)))))
      ($other Outside))))

(= (allocation-input $early $late)
   (case ($early $late)
     ((((LoopBody $menu ((Op <=) $checked N) $advance)
         (FinalBody $last ((Op <=) B N) $other))
       (case ((amount-term $checked) (amount-term $advance) (amount-term $other))
         ((((Update $test) (Update $before) (Update $after))
           (quote (Compare $menu $test $before $last $after)))
          ($bad Outside))))
      ($bad Outside))))

(= (allocation-source $sp)
   (allocation-input (read-search $sp allocate) (read-search $sp settle)))

; At the forward endpoint we start within the budget. At zero steps
; the early checker returns even if this hypothesis is false.
(= (to-last (Compare $m $test $before $late $after))
   (type:check
     (fn n (fn k (fn x (fn y (fn run (fn initial
       (Pair
         (Ref forget-tests Nat Nat (Ref choices n)
             (Ref post Nat Nat (Ref spend) (Ref Within n)) (Ref spend) k x y run)
         (Ref final-state Nat Nat (Ref choices n) (Ref spend)
             (Ref Within n) k x y run initial))))))))
     (Pi n Nat (Pi k Nat (Pi x Nat (Pi y Nat
       (Pi run (Ref Runs Nat Nat (App $m n) (Ref post Nat Nat $test (Ref Within n))
                          $before k x y)
        (Pi initial (Ref Within n x)
          (Sigma plan (Plan Nat Nat (App $late n) $after k x y)
               (Ref Within n y))))))))))

; The inverse recovers all checks and the exact plan which supplied
; the final total. Its last field is an equality between derivations.
(= (to-every (Compare $m $test $before $late $after))
   (type:check
     (fn n (Ref restore-tests Nat Nat (Ref choices n) (Ref spend)
                    (Ref Within n) (Ref before-spending n)))
     (Pi n Nat (Pi k Nat (Pi x Nat (Pi y Nat
       (Pi plan (Plan Nat Nat (App $late n) $after k x y)
       (Pi last (Ref Within n y)
         (Sigma initial (Ref Within n x)
          (Sigma run (Ref Runs Nat Nat (App $m n) (Ref post Nat Nat $test (Ref Within n))
                                    $before k x y)
            (Id (Plan Nat Nat (App $late n) $after k x y)
                (Ref forget-tests Nat Nat (App $m n) (Ref post Nat Nat $test (Ref Within n))
                            $before k x y run)
                plan)))))))))))

(= (check-allocation $source)
   (case $source
     ((Outside (Outside clauses))
      ($pair (AtAllSizes (Later (car-atom (to-last $pair)))
                         (Earlier (car-atom (to-every $pair))))))))

!(check-allocation (allocation-source &self))
!(allocate 2 4 0)
!(settle 2 4 0)

; Two paths terminate at 3. Recover the actual first amount and
; remaining credit from a proof for each path.
!(import-as! &self occurs hop)
!(import-as! &self numerals num)
!(bind! &bids (cons Nat 3 (cons Nat 2 (cons Nat 1 (lists::nil Nat)))))
(= (plan-two $a $b)
   (let* (($cs &bids)
          ($i (hop:path Nat $a $cs (- 3 $a)))
          ($j (hop:path Nat $b $cs (- 3 $b))))
     (quote (move Nat Nat $cs (Ref spend) 1 $a 0 3 $i
       (move Nat Nat $cs (Ref spend) 0 $b $a 3 $j
          (stay Nat Nat $cs (Ref spend) 3))))))

(= (recover-plan $path)
   (let $proof (quote (Ref restore-tests Nat Nat (Ref choices 3) (Ref spend)
      (Ref Within 3) (Ref before-spending 3) 2 0 3 $path (Pair zero (Refl 3))))
     (case (type:normal (Fst (Snd $proof)))
       (((Normal $_ (Pair $a (Pair $_i (Pair (Pair $left $_eq) (Pair $b $_rest)))))
          (Recovered (First (num:read $a)) (Remaining (num:read $left)) (Second (num:read $b))))
        ($why (car-atom $why))))))

!(recover-plan (plan-two 1 2))
!(recover-plan (plan-two 2 1))
!(recover-plan (plan-two 2 2))

; The initial-state premise is needed when nobody bids.
!(ZeroSteps (count (reify (allocate 0 3 4))) (count (reify (settle 0 3 4))))
