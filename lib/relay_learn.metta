; Finite observations -> checked affine recurrence -> new predictions.
; The free term comes first. Coefficients multiply a window in time
; order. Division of exact inputs stays rational throughout.
!(import-as! &self probability dm)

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
