; Higher-order inductive learning of a mapped composition in Relay.
; Type-directed search queries type:infer before building terms, submits every
; complete candidate to type:check, selects an unused distinguishing probe from
; a finite pool, and tracks observations in a live evidence space.

!(import! &self vmap)
!(import! &self vmap (vmap))
!(import! &self vectors (Cons Nil Vec))
!(import! &self lists (List plain))
!(import! &self direction (Direction Left Right))
!(import-as! &self numerals nat)
!(import-as! &self evidence ev)
!(import! &self relay (answers))

; Typed higher-order vocabulary spanning Nat, Direction, and List Nat.
(: step (Definition (Pi n Nat Nat) (fn n (succ n))))
(: twice (Definition (Pi n Nat Nat)
  (fn n (IndG Nat (Params) (fn k Nat Nat)
    (Cases (Case zero zero)
           (Case succ (fn k (fn ih (succ (succ ih))))))
    (Indices) n))))
(: turn (Definition (Pi d Direction Direction)
  (fn d (IndG Direction (Params) (fn x Direction Direction)
    (Cases (Case Left Right) (Case Right Left))
    (Indices) d))))
(: parity (Definition (Pi n Nat Direction)
  (fn n (IndG Nat (Params) (fn k Nat Direction)
    (Cases (Case zero Left)
           (Case succ (fn k (fn ih (Ref turn ih)))))
    (Indices) n))))
(: bit-nat (Definition (Pi d Direction Nat)
  (fn d (IndG Direction (Params) (fn x Direction Nat)
    (Cases (Case Left zero) (Case Right (succ zero)))
    (Indices) d))))
(: rev-nat (Definition (Pi xs (List Nat) (List Nat))
  (fn xs (Ref plain Nat xs))))

!(bind! &ops (new-space))
!(add-atom &ops (Op (Ref step)))
!(add-atom &ops (Op (Ref twice)))
!(add-atom &ops (Op (Ref turn)))
!(add-atom &ops (Op (Ref parity)))
!(add-atom &ops (Op (Ref bit-nat)))
!(add-atom &ops (Op (Ref rev-nat)))

; Candidate construction, pre-construction type pruning, and type:check.
(= (mapped-composition $in $out $f $g)
   (quote (fn n (fn v (Ref vmap $in $out (fn x (App $g (App $f x))) n v)))))

(= (op-arrow $op)
   (case (type:infer $op)
     (((Typed (Pi $dom $cod)) (Arrow $dom $cod))
      ($other NotArrow))))

(= (check-candidate $in $out $term)
   (let $target (quote (Pi n Nat (Pi v (Vec $in n) (Vec $out n))))
     (type:check $term $target)))

(= (check-tag $verdict)
   (case $verdict
     (((Checked $T) Checked)
      ((Rejected $why $where) (Rejected $why))
      ($other $other))))

(= (admitted? $in $out $term)
   (== (check-tag (check-candidate $in $out $term)) Checked))

(= (untyped-step $in $out)
   (let $f (match &ops (Op $a) $a)
     (let $g (match &ops (Op $b) $b)
       (mapped-composition $in $out $f $g))))

(= (typed-step $in $out)
   (let $f (match &ops (Op $a) $a)
     (case (op-arrow $f)
       (((Arrow $dom1 $mid)
         (if (== $dom1 $in)
             (let $g (match &ops (Op $b) $b)
               (case (op-arrow $g)
                 (((Arrow $dom2 $cod2)
                   (if (and (== $dom2 $mid) (== $cod2 $out))
                       (mapped-composition $in $out $f $g)
                       (fail)))
                  ($other (fail)))))
             (fail)))
        ($other (fail))))))

; Vector numeral bridge, live observations, probe selection, and fusion check.
(= (vec-term $nums)
   (case $nums
     ((() (quote (Nil Nat)))
      ($xs (let* (($h (nat:term (car-atom $xs)))
                  ($t (cdr-atom $xs))
                  ($k (nat:term (size-atom $t)))
                  ($rest (vec-term $t)))
             (quote (Cons Nat $k $h $rest)))))))

(= (vec-read $v)
   (case $v
     (((Nil $T) ())
      ((Cons $T $k $h $rest) (cons-atom (nat:read $h) (vec-read $rest)))
      ($other Unresolved))))

(= (run-candidate $term $nums)
   (let* (($n (nat:term (size-atom $nums)))
          ($v (vec-term $nums)))
     (case (type:normal
             (App (App (Ann (Pi k Nat (Pi w (Vec Nat k) (Vec Nat k))) $term) $n) $v))
       (((Normal $T $out) (vec-read $out))
        ($other $other)))))

(= (live-obs $space)
   (match $space (Live $id (Obs $in $out)) (Obs $in $out)))
(= (live-inputs $space)
   (match $space (Live $id (Obs $in $out)) $in))
(= (withdrawn-ids $space)
   (match $space (Withdrawn $id $claim) $id))

(= (fits-all $term $observations)
   (foldl-atom $observations True $ok (Obs $in $out)
     (if $ok (== (run-candidate $term $in) $out) False)))

(= (consistent-candidates $space $admitted)
   (let $observations (answers (quote (live-obs $space)))
     (filter-atom $admitted $cand (fits-all $cand $observations))))

; Pick the first unused probe whose actual outputs separate the survivors.
(= (choose-probe $space $candidates $probes)
   (if (< (size-atom $candidates) 2)
       NoDistinguishingProbe
       (let $used (answers (quote (live-inputs $space)))
         (foldl-atom $probes NoDistinguishingProbe $found $probe
           (if (== $found NoDistinguishingProbe)
               (if (ev:has $used $probe)
                   NoDistinguishingProbe
                   (let $outputs (map-atom $candidates $cand (run-candidate $cand $probe))
                     (if (> (size-atom (unique-atom $outputs)) 1)
                         (Probe $probe $outputs)
                         NoDistinguishingProbe)))
               $found)))))

(= (probe-input $choice)
   (case $choice
     (((Probe $in $outputs) $in)
      ($other NoDistinguishingProbe))))

; Read the operations from the lambda we found.
(= (describe $term)
   (case $term
     (((fn n (fn v (Ref vmap $a $b (fn x (App (Ref $g) (App (Ref $f) x))) n v)))
       (Map (Then $f $g)))
      ($other NotMappedComposition))))

; Check the fusion proof against this very term as its target.
(= (certify-fusion $in $out $term)
   (case $term
     (((fn n (fn v (Ref vmap $in $out (fn x (App $g (App $f x))) n v)))
       (case (op-arrow $f)
         (((Arrow $dom $mid)
           (if (== $dom $in)
               (let (VectorPlan $a $b $pipeline $target $proof)
                     (vmap:plan $in $mid $out $f $g)
                 (check-tag (vmap:judge (VectorPlan $a $b $pipeline $term $proof))))
               NotComposable))
          ($other NotComposable))))
      ($other NotMappedComposition))))

; Type-directed pruning vs untyped search, and incompatible terms rejected.
!(bind! &untyped-built (answers (quote (untyped-step Nat Nat))))
!(bind! &typed-built (answers (quote (typed-step Nat Nat))))
!(bind! &untyped-checked (filter-atom &untyped-built $c (admitted? Nat Nat $c)))
!(bind! &typed-checked (filter-atom &typed-built $c (admitted? Nat Nat $c)))

!(let $hetero (mapped-composition Nat Nat (quote (Ref parity)) (quote (Ref bit-nat)))
   (Pruning
     (UntypedBuilt (size-atom &untyped-built))
     (TypedBuilt (size-atom &typed-built))
     (UntypedChecked (size-atom &untyped-checked))
     (TypedChecked (size-atom &typed-checked))
     (SameAdmitted (== &untyped-checked &typed-checked))
     (HeterogeneousAdmitted (ev:has &typed-checked $hetero))))

!(let* (($bad-cross (mapped-composition Nat Nat (quote (Ref step)) (quote (Ref turn))))
        ($bad-list (mapped-composition Nat Nat (quote (Ref rev-nat)) (quote (Ref step)))))
   (Incompatible
     (CrossType (check-tag (check-candidate Nat Nat $bad-cross)))
     (ListOp (check-tag (check-candidate Nat Nat $bad-list)))))

; Ambiguous observation and active choice of an unused distinguishing probe.
; Pool includes used (1) and unused agreeing (1 1) before separating (2) and (0).
!(bind! &obs (new-space))
!(bind! &probe-pool (quote ((1) (1 1) (2) (0))))
!(bind! &short-pool (quote ((1) (1 1))))
!(bind! &add-obs-1 (ev:assert &obs obs-1 (Obs (1) (3))))
!(bind! &ambiguous (consistent-candidates &obs &typed-checked))
!(bind! &chosen-probe (choose-probe &obs &ambiguous &probe-pool))

!(Ambiguous
   (Recorded &add-obs-1)
   (Live (ev:live &obs))
   (Count (size-atom &ambiguous))
   (Survivors (map-atom &ambiguous $term (describe $term)))
   (ChosenProbe &chosen-probe)
   (ShortPool (choose-probe &obs &ambiguous &short-pool)))

; Supplied second observation matches the chosen probe and narrows uniquely.
!(bind! &obs-2-data (Obs (2) (5)))
!(bind! &add-obs-2 (ev:assert &obs obs-2 &obs-2-data))
!(bind! &narrowed (consistent-candidates &obs &typed-checked))

; Only a unique survivor makes predictions. Keep both test vectors out
; of the observation space and the probe pool.
(= (predict $survivors $xs)
   (case $survivors
     ((() Inconsistent)
      (($term) (run-candidate $term $xs))
      ($many Underdetermined))))

!(let (Obs $obs-in $obs-out) &obs-2-data
   (case &narrowed
     ((($learned)
       (Distinguished
         (Recorded &add-obs-2)
         (MatchesProbe (== $obs-in (probe-input &chosen-probe)))
         (Live (ev:live &obs))
         (AfterNarrow (choose-probe &obs &narrowed &probe-pool))
         (Learned (describe $learned))
         (TypeCheck (check-tag (check-candidate Nat Nat $learned)))
         (FusionLaw (certify-fusion Nat Nat $learned))))
      ($other (Unresolved (size-atom $other))))))

!(HeldOut
   (TrainingLive (ev:live &obs))
   (Empty () (predict &narrowed ()))
   (Three (0 3 4) (predict &narrowed (0 3 4))))

; Withdrawal restores ambiguity and the probe; contradiction leaves zero survivors.
!(let* (($wd-2 (ev:withdraw &obs obs-2))
        ($live-after-wd (ev:live &obs))
        ($withdrawn-after-wd (answers (quote (withdrawn-ids &obs))))
        ($after-withdraw (consistent-candidates &obs &typed-checked))
        ($probe-after-wd (choose-probe &obs $after-withdraw &probe-pool))
        ($add-3 (ev:assert &obs obs-3 (Obs (2) (9))))
        ($live-contra (ev:live &obs))
        ($contradiction (consistent-candidates &obs &typed-checked))
        ($wd-3 (ev:withdraw &obs obs-3))
        ($live-recovered (ev:live &obs))
        ($withdrawn-final (answers (quote (withdrawn-ids &obs))))
        ($recovered (consistent-candidates &obs &typed-checked)))
   (Revision
     (AfterWithdraw
       (Withdrew $wd-2)
       (Live $live-after-wd)
       (Withdrawn $withdrawn-after-wd)
       (Count (size-atom $after-withdraw))
       (Prediction (predict $after-withdraw (0 3 4)))
       (RestoredAmbiguity (== $after-withdraw &ambiguous))
       (ChosenProbe $probe-after-wd))
     (Contradiction
       (Recorded $add-3)
       (Live $live-contra)
       (Prediction (predict $contradiction (0 3 4)))
       (Count (size-atom $contradiction)))
     (Recovered
       (Withdrew $wd-3)
       (Live $live-recovered)
       (Withdrawn $withdrawn-final)
       (Count (size-atom $recovered))
       (RestoredAmbiguity (== $recovered &ambiguous)))))
