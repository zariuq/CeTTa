!(import! &self nat)
!(import! &self course (at-limit AtMost Before below-step course raise-both
                        recall reserve reserve-next spare within))
!(import! &self identity (cong sym trans))
; At input n the state is (floor(n/2), floor((n+1)/2)).
; One induction carries both adjacent results.
(: halves (Definition
    (Pi n Nat (Sigma i Nat Nat))
    (fn n (IndG Nat (Params) (fn k (Sigma i Nat Nat))
       (Cases (Case zero (Pair zero zero))
              (Case succ (fn k (fn pair (Pair (Snd pair) (succ (Fst pair)))))))
       (Indices) n))))
(: half (Definition (Pi n Nat Nat) (fn n (Fst (Ref halves n)))))

; This computes a lower bound, min(limit, floor(log2 n)), with log2 0 = 0.
(: capped-log (Definition
    (Pi limit Nat (Pi n Nat Nat))
    (fn limit (IndG Nat (Params) (fn i (Pi n Nat Nat))
       (Cases (Case zero (fn n zero))
              (Case succ (fn i (fn earlier (fn n
                  (IndG Nat (Params) (fn k Nat)
                     (Cases (Case zero zero)
                       (Case succ (fn j (fn prev (succ (App earlier (succ j)))))))
                     (Indices) (Ref half n)))))))
       (Indices) limit))))
(: floor-log (Definition (Pi n Nat Nat) (fn n (Ref capped-log n n))))

; A finite derivation of the original, uncapped recursion equation.
(: Depth (Inductive 0 (Pi n Nat (Pi k Nat (Sort 0)))
   (Constructors
     (small-zero (Depth zero zero))
     (small-one (Depth (succ zero) zero))
     (halve (Pi p Nat (Pi k Nat
       (Pi earlier (Depth (Ref half (succ (succ p))) k)
         (Depth (succ (succ p)) (succ k)))))))))

; A longer clock cannot spoil the derivation. Allow any amount of
; spare time so the same induction is useful at many clients.
(: depth-enough (Definition
   (Pi n Nat (Pi k Nat (Pi trace (Depth n k) (Pi extra Nat
     (Id Nat (Ref capped-log (Ref reserve k extra) n) k)))))
   (fn n (fn k (fn trace (IndG Depth (Params)
     (fn x (fn y (fn p (Pi extra Nat
         (Id Nat (Ref capped-log (Ref reserve y extra) x) y)))))
     (Cases
       (Case small-zero (fn extra
         (IndG Nat (Params) (fn i (Id Nat (Ref capped-log i zero) zero))
            (Cases (Case zero (Refl zero))
                   (Case succ (fn j (fn ih (Refl zero)))))
            (Indices) extra)))
       (Case small-one (fn extra
         (IndG Nat (Params) (fn i (Id Nat (Ref capped-log i (succ zero)) zero))
            (Cases (Case zero (Refl zero))
                   (Case succ (fn j (fn ih (Refl zero)))))
            (Indices) extra)))
       (Case halve (fn p (fn d (fn earlier (fn ih (fn extra
         (Ref cong Nat Nat (fn i (succ i))
            (Ref capped-log (Ref reserve d extra) (Ref half (succ (succ p))))
            d (App ih extra)))))))))
     (Indices n k) trace))))))

; A pair of adjacent bounds, propagated under one successor.
(: halves-bounded (Definition
   (Pi n Nat (Sigma left (AtMost (Fst (Ref halves n)) n)
                         (AtMost (Snd (Ref halves n)) n)))
   (fn n (IndG Nat (Params)
     (fn i (Sigma left (AtMost (Fst (Ref halves i)) i)
                       (AtMost (Snd (Ref halves i)) i)))
     (Cases (Case zero (Pair (at-limit zero) (at-limit zero)))
            (Case succ (fn j (fn ih
              (Pair (below-step (Snd (Ref halves j)) j (Snd ih))
                    (Ref raise-both (Fst (Ref halves j)) j (Fst ih)))))))
     (Indices) n))))
(: half-earlier (Definition
   (Pi p Nat (AtMost (Ref half (succ (succ p))) (succ p)))
   (fn p (Ref raise-both (Ref half p) p (Fst (Ref halves-bounded p))))))

(: DepthOf (Definition (Pi n Nat (Sort 0))
   (fn n (Sigma k Nat (Depth n k)))))
(: depth-next (Definition
   (Pi p Nat (Pi evidence (Ref DepthOf (Ref half (succ (succ p))))
                         (Ref DepthOf (succ (succ p)))))
   (fn p (fn evidence
     (Pair (succ (Fst evidence)) (halve p (Fst evidence) (Snd evidence)))))))

(: depth-case (Definition
   (Pi n Nat (Pi past (Ref Before (Ref DepthOf) n) (Ref DepthOf n)))
   (fn n (IndG Nat (Params)
     (fn i (Pi past (Ref Before (Ref DepthOf) i) (Ref DepthOf i)))
     (Cases (Case zero (fn past (Pair zero small-zero)))
            (Case succ (fn m (fn ignore
              (IndG Nat (Params)
                (fn j (Pi past (Ref Before (Ref DepthOf) (succ j)) (Ref DepthOf (succ j))))
                (Cases (Case zero (fn past (Pair zero small-one)))
                       (Case succ (fn p (fn previous (fn past
                          (Ref depth-next p
                            (Ref recall (Ref DepthOf) (Ref half (succ (succ p)))
                               (succ p) (Ref half-earlier p) past)))))))
                (Indices) m)))))
     (Indices) n))))
(: depth-of (Definition (Pi n Nat (Ref DepthOf n))
   (Ref course (Ref DepthOf) (Ref depth-case))))

(: depth-limit (Definition
   (Pi n Nat (Pi k Nat (Pi p (Depth n k) (AtMost k n))))
   (fn n (fn k (fn p (IndG Depth (Params)
     (fn x (fn y (fn t (AtMost y x))))
     (Cases
       (Case small-zero (at-limit zero))
       (Case small-one (below-step zero zero (at-limit zero)))
       (Case halve (fn a (fn d (fn previous (fn ih
         (Ref raise-both d (succ a)
           (Ref within d (Ref half (succ (succ a))) (succ a) ih (Ref half-earlier a)))))))))
     (Indices n k) p))))))

; The spare time was computed, not assumed. Transport the theorem
; about a clock of k + extra to the actual clock chosen by floor-log.
(: depth-correct (Definition
   (Pi n Nat (Pi k Nat (Pi p (Depth n k) (Id Nat (Ref floor-log n) k))))
   (fn n (fn k (fn p
     (App (fn bound (Sigma d Nat (Id Nat (Ref reserve k d) n))
       (J Nat (Ref reserve k (Fst bound))
         (fn i (fn path (Id Nat (Ref capped-log i n) k)))
         (Ref depth-enough n k p (Fst bound)) n (Snd bound)))
       (Ref spare k n (Ref depth-limit n k p))))))))
(: depth-agrees (Definition
   (Pi n Nat (Id Nat (Ref floor-log n) (Fst (Ref depth-of n))))
   (fn n (Ref depth-correct n (Fst (Ref depth-of n)) (Snd (Ref depth-of n))))))

; Conversely, a proof about the executable result gives a trace by
; transport. This does not identify any two derivation witnesses.
(: log-explained (Definition
   (Pi n Nat (Depth n (Ref floor-log n)))
   (fn n (J Nat (Fst (Ref depth-of n))
      (fn k (fn path (Depth n k))) (Snd (Ref depth-of n))
      (Ref floor-log n)
      (Ref sym Nat (Ref floor-log n) (Fst (Ref depth-of n)) (Ref depth-agrees n))))))
(: depth-from-answer (Definition
   (Pi n Nat (Pi k Nat (Pi p (Id Nat (Ref floor-log n) k) (Depth n k))))
   (fn n (fn k (fn p (J Nat (Ref floor-log n) (fn y (fn path (Depth n y)))
       (Ref log-explained n) k p))))))
(: depth-unique (Definition
   (Pi n Nat (Pi i Nat (Pi j Nat (Pi p (Depth n i) (Pi q (Depth n j) (Id Nat i j))))))
   (fn n (fn i (fn j (fn p (fn q
      (Ref trans Nat i (Ref floor-log n) j
         (Ref sym Nat (Ref floor-log n) i (Ref depth-correct n i p))
         (Ref depth-correct n j q)))))))))

; A prefix grows at its right edge. Keeping its proof lets a future
; caller ask for an explanation without rediscovering earlier calls.
(: Halvings (Inductive 0 (Pi n Nat (Pi rest Nat (Pi used Nat (Sort 0))))
    (Constructors
      (start-log (Pi n Nat (Halvings n n zero)))
      (advance-log (Pi n Nat (Pi p Nat (Pi t Nat
         (Pi history (Halvings n (succ (succ p)) t)
           (Halvings n (Ref half (succ (succ p))) (succ t))))))))))

(: finish-log (Definition
   (Pi n Nat (Pi rest Nat (Pi t Nat (Pi h (Halvings n rest t)
       (Pi d Nat (Pi proof (Depth rest d) (Depth n (Ref reserve t d))))))))
   (fn n (fn rest (fn t (fn h (IndG Halvings (Params)
     (fn x (fn y (fn k (fn history
       (Pi d Nat (Pi proof (Depth y d) (Depth x (Ref reserve k d))))))))
     (Cases
       (Case start-log (fn x (fn d (fn proof proof))))
       (Case advance-log (fn x (fn p (fn k (fn prev (fn ih (fn d (fn proof
         (J Nat (Ref reserve k (succ d))
           (fn y (fn e (Depth x y)))
           (App (App ih (succ d)) (halve p d proof))
           (succ (Ref reserve k d)) (Ref reserve-next k d)))))))))))
     (Indices n rest t) h)))))))

; A job contains scoped mathematical data. Resuming checks the actual
; prefix in the current signature. No caller-supplied term is run.
(= (depth:start $x)
   (if (nat:integer? $x)
      (let $n (nat:term $x) (Prefix $n $n zero (start-log $n)))
      (Invalid input)))
(= (depth:check $work)
   (case (scope:generalize $work)
     (((Contextual 0 (Prefix $n $r $k $path))
        (case (type:check $path (Halvings $n $r $k))
          (((Checked $t) Ready)
           ($other $other))))
      ($bad (Invalid prefix)))))
(= (depth:resume $work $fuel)
   (if (nat:integer? $fuel)
     (case (depth:check $work)
       ((Ready (depth:continue $work $fuel))
        ($other $other)))
     (Invalid budget)))
(= (depth:continue (Prefix $n $r $k $path) $fuel)
   (case $r
     ((zero (depth:end $n $r $k $path small-zero))
      ((succ zero) (depth:end $n $r $k $path small-one))
      ((succ (succ $p))
       (if (== $fuel 0) (Prefix $n $r $k $path)
         (case (type:normal (Ref half $r))
           (((Normal Nat $m)
              (depth:continue (Prefix $n $m (succ $k) (advance-log $n $p $k $path))
                              (- $fuel 1)))
            ($error $error)))))
      ($other (Unresolved numeral)))))
(= (depth:end $n $r $k $path $base)
   (case (type:normal (Ref finish-log $n $r $k $path zero $base))
      (((Normal (Depth $input $d) $proof) (Answer $input $d $proof))
       ($other $other))))

(= (depth:report $progress)
   (case $progress
     (((Prefix $n $r $t $path)
         (case (depth:check $progress)
           ((Ready (Paused (nat:read $t) (nat:read $r)))
            ($problem $problem))))
      ((Answer $n $d $trace)
         (case (type:check $trace (Depth $n $d))
           (((Checked $t) (Explained (nat:read $n) (nat:read $d)))
            ($problem $problem))))
      ($other $other))))
