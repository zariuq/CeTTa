; Finite observations -> checked affine recurrence -> new predictions.
; The free term comes first. Coefficients multiply a window in time
; order. Division of exact inputs stays rational throughout.
!(import-as! &self probability dm)
!(import-as! &self evidence ev)
!(import! &self relay (reverse))

; A finite class with revisable evidence. A trial carries one positive
; explanation and a value for the caller's pure comparison. Keep a
; decision per model and trial. Querying the resulting closure changes
; only the live sources, never the meaning of the recorded comparisons.
(= (learn:verdict $judge $model $sample)
   (let $votes (reify ($judge $model $sample))
     (if (== $votes (reify True)) Fits
       (if (== $votes (reify False)) Refutes Pending))))

(= (learn:mark (Candidate $m $against $open) $why $answer)
   (case $answer
     ((Refutes (Candidate $m (cons-atom $why $against) $open))
      (Pending (Candidate $m $against (cons-atom $why $open)))
      (Fits (Candidate $m $against $open)))))

(= (learn:assess $judge $prior $trials)
   (let (Candidate $m $_a $_u) $prior
     (foldl-atom $trials $prior $prev (Trial $why $sample)
        (learn:mark $prev $why (learn:verdict $judge $m $sample)))))

; In a revisable study the judge sees just the selected part and the
; trial. A selector must return a single closed (Use part). Reuse is
; local to this candidate position and the same occurrence of the trial.
; Close ambiguous or open outputs before extracting the answer bag.
; A repeated Use is still two results even if they agree.
(= (learn:decision $select $judge $m $sample $old)
   (let $parts (reify (let $x ($select $m $sample)
                        (if (ev:closed $x) $x Unselected)))
     (case (answers:values $parts)
       ((((Use $part))
          (if (case $old (((On $before $_) (== $before $part)) ($_ False)))
              (Kept $old)
              (New (On $part (learn:verdict $judge $part $sample)))))
        ($_ Unselected)))))

(= (learn:visit $select $judge $m (Row $prior $log $n $k $u) (Cell $why $sample $old))
   (let* (($d (learn:decision $select $judge $m $sample $old))
          ((Vote $value $record $a $b $c)
            (case $d
              (((Kept (On $_ $v)) (Vote $v $old $n (+ $k 1) $u))
               ((New (On $key $v)) (Vote $v (On $key $v) (+ $n 1) $k $u))
               (Unselected (Vote Pending none $n $k (+ $u 1)))))))
      (Row (learn:mark $prior $why $value)
           (cons-atom (quote (Cell $why $sample $record)) $log) $a $b $c)))

(= (learn:scan $select $judge $prior $saved $cells)
   (let (Candidate $m $_a $_b) $prior
     (foldl-atom $cells (Row $prior $saved 0 0 0) $state $cell
        (learn:visit $select $judge $m $state $cell))))

(= (learn:fill $prior $keys $judge $trials $mode)
   (case $mode
     ((Plain (Table (map-atom $prior $row (learn:assess $judge $row $trials)) $keys Plain))
      ((By $select $saved $_stats)
       (let* (($cells (map-atom $trials (Trial $why $sample) (quote (Cell $why $sample none))))
              ($batch (map-atom (range-atom 0 (size-atom $prior)) $i
                        (learn:scan $select $judge (index-atom $prior $i) (index-atom $saved $i) $cells)))
              ($rows (map-atom $batch (Row $row $_log $_n $_k $_u) $row))
              ($logs (map-atom $batch (Row $_row $log $_n $_k $_u) $log))
              ($stats (foldl-atom $batch (Comparisons 0 0 0) (Comparisons $a $b $c)
                        (Row $_row $_log $n $k $u) (Comparisons (+ $a $n) (+ $b $k) (+ $c $u)))))
         (quote (Table $rows $keys (By $select $logs $stats))))))))

(= (learn:replace-at $xs $i $v)
   (map-atom (range-atom 0 (size-atom $xs)) $j (if (== $i $j) $v (index-atom $xs $j))))

(= (learn:replace $rows $keys $judge $mode $i $m)
   (case $mode
     ((Plain (Outside request))
      ((By $select $saved $_stats)
       (if (if (learn:order $i) (< $i (size-atom $rows)) False)
         (let* (($cells (reverse (index-atom $saved $i)))
                ((Row $row $log $n $k $u) (learn:scan $select $judge (Candidate $m () ()) () $cells))
                ($next (learn:replace-at $rows $i $row))
                ($logs (learn:replace-at $saved $i $log)))
           (quote (Table $next $keys (By $select $logs (Comparisons $n $k $u)))))
         (Outside position))))))

(= (learn:available $proofs $live)
   (foldl-atom $proofs False $ok $proof
     (if $ok True (ev:test ev:available $live $proof))))

; The rivals have to be excluded together. One source may eliminate
; several rivals. Enumerate supports only when a client asks Why.
(= (learn:reasons $rejected $live)
   (foldl-atom $rejected (quote (())) $basis (Candidate $model $against $open)
     (ev:combine $basis $against $live)))

(= (learn:choose $rows $live $why)
   (let* (($left (filter-atom $rows (Candidate $m $against $open)
                    (not (learn:available $against $live))))
          ($pending (filter-atom $left (Candidate $m $against $open)
                       (learn:available $open $live))))
     (if (not (== $pending ())) (Pending evidence)
       (case $left
         ((() Inconsistent)
          (((Candidate $term $no $wait))
            (if $why
              (let $others (filter-atom $rows (Candidate $m $a $b) (not (== $term $m)))
                 (Selected $term (Supports (learn:reasons $others $live))))
              (Selected $term)))
          ($many (Ambiguous (map-atom $many (Candidate $m $a $b) $m))))))))

(= (learn:review (Table $rows $keys $mode) $judge $reads $request)
   (case $request
     (((More $_trials) (learn:record $rows $keys $mode $judge $reads $request))
      ((Replace $_i $_model) (learn:record $rows $keys $mode $judge $reads $request))
      (Comparisons (case $mode
         (((By $_s $_saved (Comparisons $n $k $u))
            (Comparisons (Run $n) (Reused $k) (Unselected $u)))
          (Plain (Outside request)))))
      (($op $live)
       (if (and (or (== $op At) (== $op Why)) (== (get-metatype $live) Expression))
          (if (ev:subset $live $keys)
             (learn:choose $rows $live (== $op Why))
             (Outside sources))
          (Outside request)))
      ($other (Outside request)))))

; Evaluate only new columns. Carry the reasons for earlier rejections
; even for candidates that no longer fit the latest observations.
(= (learn:matrix $prior $keys $mode $judge (More $trials))
   (if (not (== (get-metatype $trials) Expression)) (Outside inputs)
     (if (not (foldl-atom $trials True $ok $trial
                (and $ok (case $trial
                  (((Trial $why $sample) (ev:formed $why)) ($bad False))))))
       (Outside trial)
       (let $all (foldl-atom $trials $keys $ks (Trial $why $sample)
                   (ev:union $ks (ev:tokens $why)))
         (learn:fill $prior $all $judge $trials $mode)))))
(= (learn:matrix $prior $keys $mode $judge (Replace $i $m))
   (learn:replace $prior $keys $judge $mode $i $m))

; A child borrows earlier comparison results. Closing it releases
; only its own reads. Closing a parent also prevents reuse below it.
(= (learn:current $reads)
   (foldl-atom $reads current $state $job
     (if (== $state current)
       (case (work:revalidate $job)
         ((revalidated current) ($other $other)))
       $state)))

(= (learn:consult $reads $table $judge $request)
   (if (not (ev:closed $request)) (Outside open)
     (if (== $request Close) (let $job (car-atom $reads) (work:cancel $job))
       (case (learn:current $reads)
         ((current (learn:review $table $judge $reads $request))
          ($other (Outside $other)))))))

(= (learn:record $prior $keys $mode $judge $parents $delta)
   (let $job (search (learn:matrix $prior $keys $mode $judge $delta))
     (case (take $job 2)
       (((Page ((Table $rows $all $next)) complete)
          (let* (($reads (cons-atom $job $parents))
                 ($table (quote (Table $rows $all $next))))
            (Ready (fn request (learn:consult $reads $table $judge request)))))
        ((Page ($bad) complete) (let $_ (work:cancel $job) $bad))
        ((Page $xs (fault (Error $call $reason)))
          (let $_ (work:cancel $job) (Outside (Comparison $reason))))
        ((Page $xs $state)
          (let $_ (work:cancel $job) (Pending (Study $state))))
        ($other (let $_ (work:cancel $job) (Pending study)))))))

(= (learn:study $models $trials $judge)
   (learn:begin $models $trials $judge Plain))
(= (learn:study $models $trials $judge (By $select))
   (learn:begin $models $trials $judge (By $select)))

; Keep the actual inputs only when the caller requests replacement.
(= (learn:begin $models $trials $judge $policy)
   (if (not (ev:closed (quote ($models $trials $judge $policy)))) (Outside open)
     (if (not (== (get-metatype $models) Expression)) (Outside inputs)
       (let* (($prior (map-atom $models $m (Candidate $m () ())))
              ($mode (case $policy
                       ((Plain Plain)
                        ((By $f) (By $f (map-atom $models $_ ()) (Comparisons 0 0 0)))))))
         (learn:record $prior () $mode $judge () (More $trials))))))

(= (learn:slice $xs $start $end)
   (map-atom (range-atom $start $end) $i (index-atom $xs $i)))
(= (learn:snoc $xs $y)
   (let $rev (foldl-atom $xs () $acc $x (cons-atom $x $acc))
      (foldl-atom $rev (cons-atom $y ()) $ys $x (cons-atom $x $ys))))
(= (learn:dot $xs $ys)
   (foldl-atom (range-atom 0 (size-atom $xs)) 0 $s $i
     (+ $s (* (index-atom $xs $i) (index-atom $ys $i)))))
(= (learn:clear $row $pivot)
   (let ($a $tail) (decons-atom $row)
     (if (== $a 0) $tail
        (map-atom (range-atom 0 (size-atom $tail)) $i
          (- (index-atom $tail $i) (* $a (index-atom $pivot $i)))))))
(= (learn:rows $seq $k)
   (map-atom (range-atom 0 (- (size-atom $seq) $k)) $start
     (cons-atom 1 (learn:slice $seq $start (+ $start (+ $k 1))))))

; A zero pivot in a tall matrix does not prove that the observations
; are inconsistent. Stop on unresolved rank without inventing a value.
(= (learn:solve $rows $width)
   (if (== $width 0)
     (if (foldl-atom $rows True $ok $r (and $ok (== (car-atom $r) 0)))
        (Unique ()) Inconsistent)
     (let $slot (foldl-atom (range-atom 0 (size-atom $rows)) -1 $prev $i
          (if (== (car-atom (index-atom $rows $i)) 0) $prev $i))
       (if (< $slot 0) RankDeficient
         (let* ((($a $p) (decons-atom (index-atom $rows $slot)))
                ($pivot (map-atom $p $v (/ $v $a)))
                ($others (filter-atom (range-atom 0 (size-atom $rows)) $i (not (== $i $slot))))
                ($rest (map-atom $others $i (learn:clear (index-atom $rows $i) $pivot))))
           (case (learn:solve $rest (- $width 1))
              (((Unique $cs)
                 (let $last (index-atom $pivot (- $width 1))
                    (Unique (cons-atom (- $last (learn:dot $cs $pivot)) $cs))))
               ($open $open))))))))

(= (learn:solve-order $seq $k)
   (if (or (< $k 0) (<= (size-atom $seq) $k)) Insufficient
     (case (learn:solve (learn:rows $seq $k) (+ $k 1))
       (((Unique $cs) (Recurrence (learn:slice $seq 0 $k) $cs))
        ($other $other)))))

(= (learn:exact $xs)
   (if (== (get-metatype $xs) Expression)
      (foldl-atom $xs True $ok $v (and $ok (dm:exact $v)))
      False))
(= (learn:order $k)
   (if (dm:exact $k) (and (>= $k 0) (== $k (// $k 1))) False))
(= (learn:formed $rule)
   (case $rule
     (((Recurrence $init $cs)
        (if (and (learn:exact $init) (learn:exact $cs))
            (== (+ (size-atom $init) 1) (size-atom $cs))
            False))
      ($other False))))
(= (learn:next $cs $window)
   (+ (car-atom $cs) (learn:dot (cdr-atom $cs) $window)))
(= (learn:advance $window $x)
   (if (== $window ()) () (learn:snoc (cdr-atom $window) $x)))

(= (learn:extend $window $cs $n)
   (if (<= $n 0) ()
     (let $next (learn:next $cs $window)
       (cons-atom $next (learn:extend (learn:advance $window $next) $cs (- $n 1))))))
(= (learn:forecast $rule $start $n)
   (if (and (learn:formed $rule) (and (learn:order $n) (learn:exact $start)))
     (let (Recurrence $init $cs) $rule
       (let $from (- (size-atom $start) (size-atom $init))
         (if (< $from 0) Insufficient
            (learn:extend (learn:slice $start $from (size-atom $start)) $cs $n))))
     Malformed))

; A certificate is about the finite prefix, not its unknown continuation.
; This check executes the recurrence; it does not repeat elimination.
(= (learn:check $rule $observations)
   (if (and (learn:formed $rule) (learn:exact $observations))
     (let* (((Recurrence $init $cs) $rule)
            ($k (size-atom $init)) ($n (size-atom $observations)))
       (if (<= $n $k) Insufficient
         (if (== $init (learn:slice $observations 0 $k))
           (if (== (learn:extend $init $cs (- $n $k)) (learn:slice $observations $k $n))
               Fits Different)
           Different)))
     Malformed))

(= (learn:discover $seq $limit)
   (if (and (learn:order $limit) (learn:exact $seq))
      (learn:search $seq 0 $limit)
      Malformed))
(= (learn:search $seq $k $limit)
   (if (or (> $k $limit) (>= (* 2 $k) (size-atom $seq))) Unresolved
     (let $rule (learn:solve-order $seq $k)
       (case $rule
          (((Recurrence $seed $cs)
             (if (== (learn:check $rule $seq) Fits)
                 $rule InconsistentCertificate))
           ($other (learn:search $seq (+ 1 $k) $limit)))))))
(= (learn:fit $seq $k)
   (if (and (learn:order $k) (learn:exact $seq))
       (learn:solve-order $seq $k)
       Malformed))

; Synthesize fresh lexical slots and a tail-recursive equation.
; No name or program text is supplied by the sequence.
(= (learn:affine $args $cs)
   (foldl-atom (range-atom 0 (size-atom $args)) (car-atom $cs) $body $i
     (let* (($w (index-atom $cs (+ $i 1)))
            ($v (index-atom $args $i))
            ($term (if (== $w 1) $v (quote (* $w $v)))))
       (if (== $w 0) $body (if (== $body 0) $term (quote (+ $body $term)))))))
(= (learn:generate $rule)
   (if (learn:formed $rule)
      (let* (((Recurrence $init $cs) $rule)
             ($n (copy_term $position)))
        (if (== $init ())
           (let $y (car-atom $cs) (quote (Source (Record (= (sequence $n) $y)))))
           (let* (($args (map-atom (range-atom 0 (size-atom $init)) $i (copy_term $lag)))
                  ($out (car-atom $args))
                  ($lhs (cons-atom roll (cons-atom $n $args)))
                  ($term (learn:affine $args $cs))
                  ($later (learn:snoc (cdr-atom $args) $term))
                  ($call (cons-atom roll (cons-atom (quote (- $n 1)) $later)))
                  ($first (cons-atom roll (cons-atom $n $init))))
             (quote (Source
                       (Record (= (sequence $n) $first))
                       (Record (= $lhs (if (<= $n 0) $out $call))))))))
      Malformed))
