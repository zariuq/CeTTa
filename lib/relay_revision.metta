; Confidence-weight revision with explicit supports. A report names
; one derivation, not a sum of the possible proofs of that derivation.
; Revision assumes additivity for disjoint bases in a common chart.
; This does not infer a statistical independence relation.
!(import-as! &self evidence ev)
!(import-as! &self probability dm)
!(import! &self relay (answers reverse))

(= (rev:distinct $a $b)
   (foldl-atom $a True $ok $x (and $ok (not (ev:has $b $x)))))

(= (rev:closed $x)
   (case (scope:generalize $x) (((Contextual 0 $term) True) ($open False))))

; Equal replication of every transition ticket preserves the posterior.
; The observer supplies an evidence weight separately from that ratio.
(= (rev:from-posterior $name $proof $scale $weight $reading)
   (if (rev:closed (quote ($name $proof $scale $weight $reading)))
      (case $reading
        (((Evidence $word $data $result)
          (rev:from-posterior $name $proof $scale $weight $result))
         ((Posterior $topic $part $total)
          (if (if (and (dm:exact $part) (dm:exact $total))
                  (and (> $total 0) (and (>= $part 0) (<= $part $total))) False)
             (if (if (and (dm:exact $scale) (dm:exact $weight))
                     (and (> $scale 0) (> $weight 0)) False)
                (Report $name $topic $proof (STV (/ $part $total) (/ $weight (+ $weight $scale))))
                (NoReport InvalidCalibration ($scale $weight)))
             (NoReport InvalidRatio ($part $total))))
         ((Anomaly $obs) (NoReport Anomaly $obs))
         ((Unknown $why) (NoReport Unknown $why))
         ($bad (NoReport Invalid $bad))))
      (NoReport Open ())))

(= (rev:item $goal $scale $report)
   (case $report
     (((Report $name $topic $proof (STV $s $c))
       (if (and (== $topic $goal) (and (dm:prob $s) (dm:prob $c)))
          (if (and (> $c 0) (< $c 1))
            (if (ev:formed $proof)
              (case (answers (quote (ev:derive $proof)))
                ((((Proof $path $base))
                   (let $w (/ (* $scale $c) (- 1 $c))
                     (Pack (cons-atom $name ()) $base (* $s $w) $w)))
                 ($other AmbiguousProof)))
              InvalidProof)
            OutsideChart)
          InvalidReport))
      ($bad InvalidReport))))

(= (rev:admit $topic $scale $reports $names)
    (if (== $reports ()) ()
      (let ($row $rest) (decons-atom $reports)
        (case (rev:item $topic $scale $row)
          (((Pack ($id) $base $p $w)
             (if (ev:has $names $id) ReusedName
                 (let $later (rev:admit $topic $scale $rest (cons-atom $id $names))
                   (if (== (get-metatype $later) Expression)
                       (cons-atom (Pack (cons-atom $id ()) $base $p $w) $later)
                       $later))))
           ($error $error))))))

(= (rev:unit) (Pack () () 0 0))

(= (rev:add (Pack ($name) $base $p $w) (Pack $names $used $total $mass))
   (Pack (cons-atom $name $names) (ev:union $base $used) (+ $p $total) (+ $w $mass)))
(= (rev:can (Pack $id $base $p $w) (Pack $names $used $sum $total))
   (rev:distinct $base $used))

; A strictly heavier pack supported by a subset will still be
; available after any withdrawal where this one survives. Keep ties.
(= (rev:keep $pool (Pack $ids $base $p $w))
   (foldl-atom $pool True $ok (Pack $other $less $q $v)
     (if (and $ok (> $v $w)) (not (ev:subset $less $base)) $ok)))
(= (rev:extend $first $pool)
   (let* (($partners (filter-atom $pool $old (rev:can $first $old)))
          ($added (map-atom $partners $old (rev:add $first $old)))
          ($all (foldl-atom (reverse $pool) $added $acc $e (cons-atom $e $acc))))
      (filter-atom $all $row (rev:keep $all $row))))
(= (rev:build $offers)
   (foldl-atom (reverse $offers) (cons-atom (rev:unit) ()) $pool $e
      (rev:extend $e $pool)))

; Blocks have disjoint support alphabets. A new report may join
; several blocks at once. Do not select local winners before this step.
(= (rev:append $xs $ys)
   (foldl-atom (reverse $xs) $ys $tail $x (cons-atom $x $tail)))

(= (rev:link (Joining $basis $members $aside) (Block $other $items))
   (if (rev:distinct $basis $other)
       (Joining $basis $members (cons-atom (Block $other $items) $aside))
       (Joining (ev:union $basis $other) (rev:append $members $items) $aside)))

(= (rev:attach $blocks (Pack $ids $base $p $w))
   (let* (($single (cons-atom (Pack $ids $base $p $w) ()))
          ((Joining $basis $all $aside)
            (foldl-atom $blocks (Joining $base $single ()) $state $other
                (rev:link $state $other))))
     (cons-atom (Block $basis $all) $aside)))

(= (rev:components $items)
   (let $blocks (foldl-atom $items () $groups $row (rev:attach $groups $row))
      (map-atom $blocks (Block $support $rows) (rev:build $rows))))

(= (rev:single $items) (cons-atom (rev:build $items) ()))
(= (rev:compile $topic $scale $reports)
   (rev:plan rev:components $topic $scale $reports))
(= (rev:stored (Revision $goal $k $blocks))
   (foldl-atom $blocks 0 $n $pool (+ $n (size-atom $pool))))

(= (rev:plan $partition $topic $scale $reports)
   (if (and (rev:closed (quote ($topic $reports))) (== (get-metatype $reports) Expression))
     (if (if (dm:exact $scale) (> $scale 0) False)
        (let $offers (rev:admit $topic $scale $reports ())
           (if (== (get-metatype $offers) Expression)
               (Revision $topic $scale ($partition $offers)) $offers))
        InvalidScale)
     InvalidReport))

(= (rev:live $live (Pack $ids $base $p $w)) (ev:subset $base $live))
(= (rev:display $scale (Pack $names $base $p $w))
   (Estimate (sort-atom $names) (sort-atom $base) (STV (/ $p $w) (/ $w (+ $w $scale)))))
(= (rev:weight (Pack $ids $base $p $w)) $w)
(= (rev:select $goal $scale $active)
   (let $best (foldl-atom $active 0 $top $e
                 (let $w (rev:weight $e) (if (> $w $top) $w $top)))
     (if (== $best 0) (NoEvidence $goal)
       (let $ties (filter-atom $active $e (== (rev:weight $e) $best))
          (Alternatives $goal $best (sort-atom (map-atom $ties $e (rev:display $scale $e))))))))

(= (rev:join (Pack $a $left $p $w) (Pack $b $right $q $v))
   (Pack (rev:append $a $b) (rev:append $left $right) (+ $p $q) (+ $w $v)))

(= (rev:local $pool $live)
   (let* (($active (filter-atom $pool $row (rev:live $live $row)))
          ($best (foldl-atom $active 0 $top $e
                    (let $w (rev:weight $e) (if (> $w $top) $w $top)))))
      (filter-atom $active $a (== (rev:weight $a) $best))))

(= (rev:cross $pool $next)
   (foldl-atom $pool () $all $a
      (rev:append (map-atom $next $b (rev:join $a $b)) $all)))
(= (rev:combine $groups $live)
   (foldl-atom $groups (cons-atom (rev:unit) ()) $pool $group
       (rev:cross $pool (rev:local $group $live))))

(= (rev:at $index $live)
   (if (and (rev:closed $live) (== (get-metatype $live) Expression))
      (case $index
        (((Revision $goal $scale $pool)
           (rev:select $goal $scale (rev:combine $pool $live)))
         ($bad $bad)))
      InvalidLedger))

; Only compare an explanation with a fresh calculation in the
; receiving context. A score is not authority to change the world.
(= (rev:confirm $topic $scale $reports $live $claim)
    (if (rev:closed $claim)
      (case (rev:at (rev:compile $topic $scale $reports) $live)
        (((Alternatives $g $weight $winners)
           (if (ev:has $winners $claim) Supported NotSupported))
         ((NoEvidence $g) NoEvidence)
         ($invalid $invalid)))
      InvalidClaim))
