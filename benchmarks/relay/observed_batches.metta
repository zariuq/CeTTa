!(include "../../examples/relay/observations/list_views.metta")
!(import! &self identity (cong))
!(import! &self system)
!(import-as! &self numerals nat)

; Number of unordered pairs of positions in two concatenated copies.
(: pairs (Definition (Pi n Nat Nat) (fn n
    (IndG Nat (Params) (fn _ Nat)
      (Cases (Case zero zero)
             (Case succ (fn k (fn total (Ref plus k total)))))
      (Indices) n))))
(: count-pairs (Definition (Pi x Numbers Nat)
   (fn x (Ref pairs (Ref twice x)))))
(: same-count (Definition
   (Ref Respects Numbers Nat (Ref len) Nat (Ref count-pairs))
   (fn x (fn y (fn path
     (Ref cong Nat Nat (Ref pairs) (Ref twice x) (Ref twice y)
       (Ref double-same x y path)))))))

!(bind! &model (math:freeze))
!(bind! &pairs-view (quote (View Numbers Nat (Ref len) Nat (Ref count-pairs))))
!(bind! &option (case (system:args) ((($mode) $mode) (($mode shared-first) $mode) ($_ plain))))
!(bind! &priced (or (== &option priced) (== &option median)))
!(bind! &reverse (case (system:args) (((shared-first) True) (($_ shared-first) True) ($_ False))))
; Estimate setup on the length theorem. In priced mode only a
; successful decision to try sharing submits the count theorem.
!(bind! &start (system:monotonic-ns))
!(bind! &sample-law
   (if &priced
       (math:respects &model &width-view (quote (Ref double-same)) (Levels 0 0 0))
       (math:respects &model &pairs-view (quote (Ref same-count)) (Levels 0 0 0))))
!(bind! &law-ns (- (system:monotonic-ns) &start))
!(let (Judged $_stamp $_question $verdict) &sample-law
   (if &priced (TrainingNs &law-ns (car-atom $verdict)) (LawNs &law-ns (car-atom $verdict))))

(= (make-list $width $i)
   (foldl-atom (range-atom 0 $width) Nil $acc $j
       (let $item (nat:term (% (+ $i $j) $width))
         (quote (Cons $item $acc)))))

; Check against an arithmetic answer and independently check the actual
; path supplied for each row, including those answered by the same key.
(= (check-row $expected $input ($how $x $v $path))
   (let* (($claim (math:row-claim &pairs-view $input $expected))
          ($verdict (car-atom (type:check $path $claim))))
     (and (== $x $input) (and (== $v $expected) (== $verdict Checked)))))

; Time a separate pair of same-width lists. Neither is a rotation
; used by the trial. Estimate setup from the earlier check of the law.
; The trial cannot use a pilot answer or proof.
(= (pilot $width $expected)
   (let* (($all (range-atom 0 $width))
          ($x (foldl-atom $all Nil $a $_i (Cons zero $a)))
          ($y (foldl-atom $all Nil $a $_i (Cons (succ zero) $a)))
          ($len (quote (Ann (Pi Numbers Nat) (Ref len))))
          ($store (new-space))
          ($t1 (system:monotonic-ns))
          ((Answers ((Normal Nat $key))) (module:query &model (quote (type:normal (App $len $x)))))
          ($t2 (system:monotonic-ns))
          ((Batch (Direct NoProof) ((Computed $_input $v $_proof)))
            (math:batch &model &pairs-view NoProof (quote ($x))))
          ($t3 (system:monotonic-ns))
          ($_put (add-atom $store (quote (Entry $key $x $v))))
          ($t4 (system:monotonic-ns))
          ($first (match $store (Entry $key $a $_v) $a))
          ((Answers ((Checked $_T))) (module:query &model
             (quote (type:check (Refl $key) (Id Nat (App $len $y) (App $len $first)) (Levels 0 0 0)))))
          ($t5 (system:monotonic-ns)))
     (if (== $v $expected)
        (Prices &law-ns (- $t2 $t1) (- $t3 $t2) (- $t4 $t3) (- $t5 $t4))
        BadPilot)))

; The median of three prevents one slow clock sample from setting
; the price of every key in the batch. Charge for all three pilots.
(= (middle $a $b $c)
   (let* (($lo (if (< $a $b) $a $b))
          ($hi (if (< $a $b) $b $a)))
      (if (< $c $lo) $lo (if (> $c $hi) $hi $c))))

(= (prices $width $expected)
   (let $one (pilot $width $expected)
     (if (== &option median)
       (let* (($two (pilot $width $expected)) ($three (pilot $width $expected)))
         (if (or (== $one BadPilot) (or (== $two BadPilot) (== $three BadPilot)))
           BadPilot
           (cons-atom Prices (map-atom (range-atom 1 6) $i
             (middle (index-atom $one $i) (index-atom $two $i) (index-atom $three $i))))))
       $one)))

(= (execute $record $inputs)
   (let* (($begin (system:monotonic-ns))
          ((Ready $reader) (math:observer &model &pairs-view $record))
          ($ready (system:monotonic-ns))
          ($batch (App $reader $inputs))
          ($end (system:monotonic-ns)))
     (Timed $record $batch (Prepare (- $ready $begin)) (- $end $ready) $end)))

(= (choose-plan $prices $inputs)
   (let* (($begin (system:monotonic-ns))
          ((Decision $decision $basis $batch)
           (math:priced-batch &model &pairs-view (quote (Try (Ref same-count) (Levels 0 0 0)))
                              $inputs $prices))
          ($end (system:monotonic-ns)))
     (Timed $basis $batch (Choice $decision (car-atom $basis)) (- $end $begin) $end)))

(= (trial $plan $inputs $expected)
   (let* (((Timed $record $batch $prep $duration $end)
            (case $plan
              (((Prices $_a $_b $_c $_d $_e) (choose-plan $plan $inputs))
               (BadPilot Empty)
               ($_ (execute $plan $inputs)))))
          ($review (math:replay-batch &model &pairs-view $record $inputs $batch))
          ($replayed (system:monotonic-ns))
          ((Batch $mode $rows) $batch)
          ($n (size-atom $inputs))
          ($valid (foldl-atom (range-atom 0 $n) (== (size-atom $rows) $n) $ok $i
                    (and $ok (check-row $expected (index-atom $inputs $i) (index-atom $rows $i)))))
          ($checked (system:monotonic-ns))
          ($used (size-atom (filter-atom $rows $row (== (car-atom $row) Computed)))))
      (ElapsedNs $mode $prep (Run $duration)
        (BatchReplay (- $replayed $end) $review)
        (SeparateChecks (- $checked $replayed)) (Computations $used) (Verified $valid))))

; Pass priced or median to measure planning and execution. Record the
; cost of obtaining estimates separately. Reverse either comparison
; by adding shared-first.
(= (compare $width $n)
   (let* (($inputs (map-atom (range-atom 0 $n) $i (make-list $width $i)))
          ($count (* $width (- (* 2 $width) 1)))
          ($expected (nat:term $count))
          ($start (system:monotonic-ns))
          ($plan (if &priced (prices $width $expected) &sample-law))
          ($pilot-ns (- (system:monotonic-ns) $start))
          ($first (trial (if &reverse $plan NoProof) $inputs $expected))
          ($second (trial (if &reverse NoProof $plan) $inputs $expected)))
     (if &priced
       (Rows $n (Width $width) (Pairs $count) (PilotNs $pilot-ns $plan) $first $second)
       (Rows $n (Width $width) (Pairs $count) $first $second))))

!(compare 3 6)
!(compare 20 24)
