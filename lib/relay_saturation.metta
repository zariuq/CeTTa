!(import-as! &self clause-check check)
!(import-as! &self clauses cl)
!(import! &self clauses (eq))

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
     (amb (gc:unary $mode $sig $g $c)
          (gc:binary $mode $sig $g $c $g $c)
          (let* (($i (superpose $active)) ($d (index-atom $history $i)))
             (amb (gc:binary $mode $sig $g $c $i $d)
                  (gc:binary $mode $sig $i $d $g $c))))))

; Rewriting replaces a clause by a smaller one with the same meaning. The
; clause is opened with numbers for its variables, so a law must match it
; and cannot specialize it.
(= (gc:turns $sig $claim $i)
   (case (check:law $sig $claim)
     ((None ()) ($turn (cons-atom (By $i $turn) ())))))
(= (gc:match $laws $node $n $j $path)
   (if (== $laws ()) None
     (let* ((((By $i $law) $rest) (decons-atom $laws)) ((Turn $dir $l $r) (scope:fresh $law)))
       (unify $l $node (Super decreasing $i 0 $dir $n $j $path)
         (gc:match $rest $node $n $j $path)))))
(= (gc:inside $laws $xs $i $n $j $path)
   (if (== $xs ()) None
     (let ($x $rest) (decons-atom $xs)
       (case (gc:redex $laws $x $n $j (cl:append $path (cons-atom $i ())))
         ((None (gc:inside $laws $rest (+ $i 1) $n $j $path)) ($found $found))))))
(= (gc:redex $laws $t $n $j $path)
   (if (== (get-metatype $t) Expression)
     (case (gc:inside $laws (cdr-atom $t) 1 $n $j $path)
       ((None (gc:match $laws $t $n $j $path)) ($found $found)))
     (gc:match $laws $t $n $j $path)))
; A negative equation between equal sides is false and leaves the clause.
(= (gc:reduce $laws (Contextual $k $body) $n)
   (if (== $laws Off) None
     (let $clause (cons-atom ctx (cons-atom (Contextual $k $body) (range-atom 0 $k)))
       (foldl-atom (range-atom 0 (size-atom $clause)) None $found $j
         (if (== $found None)
           (case (index-atom $clause $j)
             (((Neg (eq $s $s)) (Delete $n $j))
              (($sign $p) (gc:inside $laws (cdr-atom $p) 1 $n $j ()))))
           $found)))))
; Of two laws with the same left side the one with the larger right side is
; replaced, whichever came first. A clause replaced by a law that is itself
; replaced later would be lost.
(= (gc:shorten $sig $laws $claim $n)
   (let $rule (gc:reduce $laws $claim $n)
     (case $rule
       (((Super $order $i $a $dir $n $j ($side))
          (let (Of $law $rest) (gc:apart-from $i $laws)
            (if (gc:replaces $sig $law (index-atom (scope:fresh $claim) $j)) $rule
              (gc:shorten $sig $rest $claim $n))))
        ($other $rule)))))
(= (gc:apart-from $i $laws)
   (let ((By $k $law) $rest) (decons-atom $laws)
     (if (== $k $i) (Of $law $rest)
       (let (Of $found $others) (gc:apart-from $i $rest)
         (Of $found (cons-atom (By $k $law) $others))))))
(= (gc:replaces $sig $law $lit)
   (case $lit
     (((Pos $p)
        (case (check:law $sig (scope:generalize (cons-atom (quote (Pos $p)) ())))
          ((None True)
           ($own (let* (((Turn $d $l $r) (scope:fresh $own)) ((Turn $e $s $t) (scope:fresh $law))
                        ((Signature $fs $ps) (check:symbols $sig)))
                   (if (== (scope:generalize $l) (scope:generalize $s))
                     (unify $l $s (or (== $r $t) (cl:greater $fs $r $t)) True) True))))))
      ($other True))))
; The laws among the clauses at the given addresses.
(= (gc:laws $sig $history $ids)
   (foldl-atom $ids () $laws $i
     (cl:append (gc:turns $sig (index-atom $history $i) $i) $laws)))
(= (gc:recall $sig $law $history $active)
   (if (== $law ()) ()
     (filter-atom $active $i (not (== None (gc:shorten $sig $law (index-atom $history $i) $i))))))
; A ground equation and another ground literal have nothing to combine:
; the equation would already have shortened the literal.
(= (gc:partners $history $active $claim)
   (case $claim
     (((Contextual 0 ((Pos (eq $l $r))))
        (filter-atom $active $i
          (case (index-atom $history $i) (((Contextual 0 ($lit)) False) ($other True)))))
      ((Contextual 0 ($lit))
        (filter-atom $active $i
          (case (index-atom $history $i) (((Contextual 0 ((Pos (eq $l $r)))) False) ($other True)))))
      ($other $active))))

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

(= (gc:put $sig $laws (Pool $history $pending $lines $drops) (Line $rule $claim))
   (let $line (Line $rule $claim)
     (if (check:accepts $sig $history $line)
       (let $why (gc:discard $history $claim)
          (if (== $why retain)
             (let $proof (cl:append $lines (cons-atom $line ()))
               (if (== $claim (Contextual 0 ())) (FoundProof $proof)
                  (gc:settle $sig $laws (cl:append $history (cons-atom $claim ()))
                             $pending $proof $drops (size-atom $history) $claim)))
             (Pool $history $pending $lines (cons-atom $why $drops))))
       (ReplayFailed $line))))
; The clause at address n is scheduled, or its rewritten form is put in
; its place.
(= (gc:settle $sig $laws $history $pending $lines $drops $n $claim)
   (case (gc:shorten $sig $laws $claim $n)
     ((None (Pool $history (cons-atom (gc:job $n $claim) $pending) $lines $drops))
      ($rule (gc:put $sig $laws (Pool $history $pending $lines $drops)
               (Line $rule (scope:generalize (check:read $sig $history $rule))))))))

(= (gc:put-all $sig $laws $pool $items)
   (if (== $items ()) $pool
     (case $pool
       (((Pool $h $q $ls $ds)
          (let ($x $tail) (decons-atom $items)
             (gc:put-all $sig $laws (gc:put $sig $laws $pool $x) $tail)))
        ($done $done)))))

(= (gc:seed $mode $sig $clauses)
   (if (and (gc:contains (either decreasing resolution rewriting) $mode)
            (check:valid-input (check:symbols $sig) $clauses))
       (let $cs (cl:pack $clauses)
         (if (gc:contains $cs (Contextual 0 ())) (FoundProof ())
           (let* (($ids (range-atom 0 (size-atom $cs)))
                  ($jobs (map-atom $ids $i (gc:job $i (index-atom $cs $i))))
                  ($how (if (== $mode rewriting) (Rewriting (gc:laws $sig $cs $ids)) $mode)))
              (Frontier $how $sig () (Pool $cs $jobs () ())))))
       Malformed))
(= (gc:mode $how) (case $how (((Rewriting $laws) rewriting) ($mode $mode))))

(= (gc:round $policy (Frontier $how $sig $active (Pool $history $pending $lines $drops)))
   (if (== $pending ()) (Drained (gc:mode $how) (size-atom $active) $drops)
     (let $job ($policy (size-atom $active) $pending)
       (if (gc:contains $pending $job)
          (let* (((Job $g $weight) $job)
                 ($todo (filter-atom $pending $j (not (== $j $job)))))
            (case $how
              (((Rewriting $laws) (gc:rewrite $laws $sig $active (Pool $history $todo $lines $drops) $g))
               ($mode
                 (let* (($items (answers:values (reify (gc:generate $mode $sig $history $active $g))))
                        ($pool (gc:put-all $sig Off (Pool $history $todo $lines $drops) $items)))
                    (case $pool
                      (((Pool $h $q $ls $ds) (Frontier $mode $sig (cons-atom $g $active) $pool))
                       ($exit $exit))))))))
          (InvalidSelection $job)))))

; All live clauses rewrite, used or waiting. One already replaced by its
; smaller form does not: it could rewrite that form away, and both would be
; lost. A clause in use that the selected one can shorten waits again. A new
; equation whose sides already have a common form says nothing new, and an
; input x = x says nothing at all.
(= (gc:rewrite $laws $sig $active (Pool $history $todo $lines $drops) $g)
   (let* (($claim (index-atom $history $g)) ($size (size-atom $history))
          ($other (filter-atom $laws $law (let (By $i $turn) $law (not (== $i $g))))))
     (if (gc:trivial (scope:fresh $claim))
       (Frontier (Rewriting $laws) $sig $active (Pool $history $todo $lines $drops))
     (if (== None (gc:shorten $sig $other $claim $g))
       (let* (($law (filter-atom $laws $law (let (By $i $turn) $law (== $i $g))))
              ($back (gc:recall $sig $law $history $active))
              ($used (filter-atom $active $i (not (gc:contains $back $i))))
              ($wait (cl:append (map-atom $back $i (gc:job $i (index-atom $history $i))) $todo))
              ($turns (map-atom $laws $law (let (By $i $turn) $law $turn)))
              ($items (answers:values (reify
                        (gc:generate rewriting $sig $history (gc:partners $history $used $claim) $g))))
              ($new (filter-atom $items $item
                      (let (Line $rule $result) $item (not (check:joins $turns $result))))))
         (gc:resume $laws $sig (cons-atom $g $used) $size
           (gc:put-all $sig $laws (Pool $history $wait $lines $drops) $new)))
       (gc:resume $other $sig $active $size
         (gc:settle $sig $other $history $todo $lines $drops $g $claim))))))
(= (gc:resume $laws $sig $active $size $pool)
   (case $pool
     (((Pool $history $pending $lines $drops)
        (let* (($new (filter-atom $pending $job (let (Job $i $w) $job (>= $i $size))))
               ($more (gc:laws $sig $history (map-atom $new $job (let (Job $i $w) $job $i)))))
          (Frontier (Rewriting (cl:append $more $laws)) $sig $active $pool)))
      ($exit $exit))))

(= (gc:advance $policy $limit $state)
   (case $state
     (((Frontier $mode $sig $active $pool)
        (if (<= $limit 0) $state
            (gc:advance $policy (- $limit 1) (gc:round $policy $state))))
      ($done $done))))

; Run until nothing waits. If every clause left in use is a law, their
; normal forms are unique; check:decides tells.
(= (gc:complete $limit $state)
   (case $state
     (((Frontier $mode $sig $active (Pool $history () $lines $drops)) $state)
      ((Frontier $mode $sig $active $pool)
        (if (<= $limit 0) $state
            (gc:complete (- $limit 1) (gc:round gc:lightest $state))))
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
         (Paused (gc:mode $mode) (size-atom $active) (size-atom $pending) $drops))
      ($other $other))))

(= (gc:search $mode $policy $fuel $sig $clauses)
   (gc:report $sig $clauses (gc:advance $policy $fuel (gc:seed $mode $sig $clauses))))
