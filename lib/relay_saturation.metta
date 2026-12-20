!(import! &self relay_clause_steps)
!(import! &self relay_clause_check)

; A job names one occurrence by its index in the immutable history.
; Selection receives a tuple of jobs, not permission to insert a clause.
(= (gc:contains $xs $x)
   (foldl-atom $xs False $hit $y (or $hit (== $x $y))))
(= (gc:aged (Job $i $m) (Job $j $n))
   (if (< $j $i) (Job $j $n) (Job $i $m)))
(= (gc:small (Job $i $m) (Job $j $n))
   (if (== $m $n) (gc:aged (Job $i $m) (Job $j $n))
       (if (< $n $m) (Job $j $n) (Job $i $m))))
(= (gc:best $compare $jobs)
   (let ($head $tail) (decons-atom $jobs)
     (foldl-atom $tail $head $best $item ($compare $best $item))))
(= (gc:oldest $round $jobs) (gc:best gc:aged $jobs))
(= (gc:lightest $round $jobs) (gc:best gc:small $jobs))
(= (gc:balanced $round $jobs)
   (if (== (% $round 4) 0) (gc:oldest $round $jobs) (gc:lightest $round $jobs)))

; Each occurrence is paired in both roles with previously selected
; clauses and in a fresh role with itself. Unary rules fire once.
(= (gc:generate $mode $sig $history $active $g)
   (let $c (index-atom $history $g)
     (amb (gc:unary $mode $g $c)
          (gc:binary $mode $sig $g $c $g $c)
          (let* (($i (superpose $active)) ($d (index-atom $history $i)))
             (amb (gc:binary $mode $sig $g $c $i $d)
                  (gc:binary $mode $sig $i $d $g $c))))))

; Complement and reflexivity are syntactic checks, not unification
; opportunities. A positive and negative predicate can differ only
; in variable sharing and still be essential to a refutation.
(= (gc:trivial $xs)
   (foldl-atom $xs False $done $lit
     (if $done True
       (case $lit
         (((Pos (eq $s $t))
            (or (== $s $t) (or (gc:contains $xs (quote (Neg (eq $s $t))))
                                (gc:contains $xs (quote (Neg (eq $t $s)))))))
          ((Pos $p) (gc:contains $xs (quote (Neg $p))))
          ($other False))))))
(= (gc:subset $xs $ys)
   (foldl-atom $xs True $all $x (and $all (gc:contains $ys $x))))
(= (gc:weaker $rows $xs)
   (foldl-atom $rows False $skip $entry
     (if $skip True
       (case $entry
         (((Contextual 0 $ys)
           (if (< (size-atom $ys) (size-atom $xs)) (gc:subset $ys $xs) False))
          ($other False))))))

(= (gc:discard $history $packed)
   (if (gc:contains $history $packed) variant
       (let $xs (scope:fresh $packed)
         (if (gc:trivial $xs) tautology
            (if (gc:weaker $history $xs) subsumed retain)))))

(= (gc:job $i $packed)
   (Job $i (cl:weight (scope:fresh $packed))))

(= (gc:put $sig (Pool $history $pending $lines $drops) (Line $rule $claim))
   (let $line (Line $rule $claim)
     (if (check:accepts $sig $history $line)
       (let $why (gc:discard $history $claim)
          (if (== $why retain)
             (let $proof (cl:append $lines (cons-atom $line ()))
               (if (== $claim (Contextual 0 ())) (FoundProof $proof)
                  (Pool (cl:append $history (cons-atom $claim ()))
                        (cons-atom (gc:job (size-atom $history) $claim) $pending)
                        $proof $drops)))
             (Pool $history $pending $lines (cons-atom $why $drops))))
       (ReplayFailed $line))))

(= (gc:put-all $sig $pool $items)
   (if (== $items ()) $pool
     (case $pool
       (((Pool $h $q $ls $ds)
          (let ($x $tail) (decons-atom $items)
             (gc:put-all $sig (gc:put $sig $pool $x) $tail)))
        ($done $done)))))

(= (gc:seed $mode $sig $clauses)
   (if (and (gc:contains (either decreasing resolution) $mode)
            (check:valid-input $sig $clauses))
       (let $cs (cl:pack $clauses)
         (if (gc:contains $cs (Contextual 0 ())) (FoundProof ())
           (let $jobs (map-atom (range-atom 0 (size-atom $cs)) $i
                          (gc:job $i (index-atom $cs $i)))
              (Frontier $mode $sig () (Pool $cs $jobs () ())))))
       Malformed))

(= (gc:round $policy (Frontier $mode $sig $active (Pool $history $pending $lines $drops)))
   (if (== $pending ()) (Drained $mode (size-atom $active) $drops)
     (let $job ($policy (size-atom $active) $pending)
       (if (gc:contains $pending $job)
          (let* (((Job $g $weight) $job)
                 ($todo (filter-atom $pending $j (not (== $j $job))))
                 ($items (answers:values (reify (gc:generate $mode $sig $history $active $g))))
                 ($pool (gc:put-all $sig (Pool $history $todo $lines $drops) $items)))
             (case $pool
               (((Pool $h $q $ls $ds) (Frontier $mode $sig (cons-atom $g $active) $pool))
                ($exit $exit))))
          (InvalidSelection $job)))))

(= (gc:advance $policy $limit $state)
   (case $state
     (((Frontier $mode $sig $active $pool)
        (if (<= $limit 0) $state
            (gc:advance $policy (- $limit 1) (gc:round $policy $state))))
      ($done $done))))

; Recheck the whole article against supplied inputs, not the prover's
; cache of intermediate clauses. A budget cut retains the frontier;
; exhausting this particular strategy is not a satisfiability certificate.
(= (gc:report $sig $clauses $state)
   (case $state
     (((FoundProof $rows)
        (case (check:refutation $sig $clauses $rows)
           ((Accepted (Refuted $rows)) ($why (InvalidProof $why)))))
      ((Frontier $mode $alphabet $active (Pool $history $pending $lines $drops))
         (Paused $mode (size-atom $active) (size-atom $pending) $drops))
      ($other $other))))

(= (gc:search $mode $policy $fuel $sig $clauses)
   (gc:report $sig $clauses (gc:advance $policy $fuel (gc:seed $mode $sig $clauses))))
