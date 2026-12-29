; Read finite forward observations. The producer supplies the transition
; relation and its coverage. Check closure, terminal predicates, ranks
; and path references against that graph. A missing row proves nothing.
!(import! &self json)
!(import! &self nat)
!(import! &self relay (answers))

(= (lookup $space $key) (match $space (AtKey $key $v) $v))
(= (unique $space $key)
   (case (answers (quote (lookup $space $key)))
     ((($one) $one)
      ($_ Missing))))

(= (reading $start $target $text)
   (case (parse $text)
     (((edge (prove $_t $lhs ~> $rhs (witness $rw)))
       (if (and (== $lhs $start) (== $rhs (parse $target)))
           (case $rw
             (((rewrite $name $_site $_term) $name)
              ((rewrite $name $_site $_term $_premises) $name)
              ($_ Missing)))
           Missing))
      ($_ Missing))))

(= (record-row $graph $s $ok $to $proofs)
   (let* (($source (parse $s))
          ($labels (foldl-atom $proofs () $out $proof
            (let $name (reading $source (index-atom $to (size-atom $out)) $proof)
              (union-atom $out (cons-atom $name ()))))))
     (if (foldl-atom $labels True $all $name (and $all (== (get-type $name) (Typed String))))
         (add-atom $graph (AtKey $s (Node $ok $to $labels))) ())))

(= (index $rows)
   (let* (($graph (new-space))
          ($_put (map-atom $rows $r
            (case ((json:get $r "direction") (json:get $r "complete")
                   (json:get $r "targets") (json:get $r "edges"))
              ((("forward" $ok (JsonArray $to) (JsonArray $proofs))
                (if (== (size-atom $to) (size-atom $proofs))
                    (record-row $graph (json:get $r "term") $ok $to $proofs)
                    ()))
               ($_ ()))))))
     $graph))

(= (natural $n) (if (nat:integer? $n) (>= $n 0) False))

(= (index-ranks $ranks)
   (let* (($numbers (new-space))
          ($_put (map-atom $ranks $r
            (let* (($s (json:get $r "term")) ($n (json:get $r "rank")))
              (add-atom $numbers (AtKey $s $n))))))
     $numbers))

(= (below $n $numbers $child)
   (let $m (unique $numbers $child)
     (if (natural $m) (< $m $n) False)))

(= (ranked $numbers $s $to)
   (let $n (unique $numbers $s)
     (if (natural $n)
         (if (== $to ()) (== $n 0)
             (foldl-atom $to True $ok $target (if $ok (below $n $numbers $target) False)))
         False)))

(= (closed-at $graph $numbers $done $s)
   (case (unique $graph $s)
     (((Node True $to $_labels)
       (if (if (== $to ()) ($done (parse $s))
               (foldl-atom $to True $ok $target
                 (if $ok (not (== (unique $graph $target) Missing)) False)))
           (if (== $numbers none) True (ranked $numbers $s $to))
           False))
      ($_ False))))

(= (closed $graph $numbers $rows $done)
   (foldl-atom $rows True $ok $row
     (if $ok (closed-at $graph $numbers $done (json:get $row "term")) False)))

(= (success $doc $rows $graph $initial $done $must)
   (let $roots (filter-atom $rows $r ($initial (parse (json:get $r "term"))))
     (case $roots
       ((($root)
         (if $must
             (let* (($summary (json:get $doc "progress"))
                    ($bound (json:get $summary "bound")))
               (case ((json:get $summary "require_move") (json:get $summary "ranks"))
                 (((True (JsonArray $ranks))
                   (let $numbers (index-ranks $ranks)
                     (if (and (== (size-atom $rows) (size-atom $ranks))
                              (== (unique $numbers (json:get $root "term")) $bound))
                         (if (closed $graph $numbers $rows $done) (Progress $bound) Unknown)
                         Unknown)))
                  ($_ Unknown))))
             (if (closed $graph none $rows $done) Agreement Unknown)))
        ($_ Unknown)))))

(= (hop $graph $path $edge)
   (case $path
     (((Trail $here $visited)
       (case (unique $graph $here)
         (((Node $_covered $targets $labels)
           (let* (($i (json:get $edge "edge")) ($next (json:get $edge "to")))
             (if (if (natural $i) (< $i (size-atom $targets)) False)
                 (if (and (== (index-atom $targets $i) $next)
                          (== (index-atom $labels $i) (json:get $edge "rule")))
                     (Trail $next (cons-atom $here $visited)) Unknown)
                 Unknown)))
          ($_ Unknown))))
      ($_ Unknown))))

(= (ends $graph $trail $done $must $loop)
   (case $trail
     (((Trail $last $prior)
       (if (== $loop JsonNull)
           (case (unique $graph $last)
             (((Node True () ()) (if ($done (parse $last)) Unknown (Stuck (size-atom $prior))))
              ($_ Unknown)))
           (if (and $must (natural $loop))
               (let $n (size-atom $prior)
                 (if (< $loop $n)
                     (if (== (index-atom $prior (- (- $n 1) $loop)) $last) (Loop $loop $n) Unknown)
                     Unknown))
               Unknown)))
      ($_ Unknown))))

(= (failure $doc $graph $initial $done $must)
   (let* (($path (json:get $doc "path")) ($start (json:get $path "start")))
     (case ((json:get $path "kind") (json:get $path "steps"))
       ((("counterexample" (JsonArray $steps))
         (if (and (== (size-atom $steps) (json:get $path "length")) ($initial (parse $start)))
             (let $trail (foldl-atom $steps (Trail $start ()) $acc $edge (hop $graph $acc $edge))
               (ends $graph $trail $done $must (json:get $path "loop_to")))
             Unknown))
        ($_ Unknown)))))

; The goal is agreement at terminal states. With must, every path must
; reach such a terminal state. The concrete program supplies the two tests.
(= (verify $doc $initial $done $must)
   (case (json:get $doc "observations")
     (((JsonArray $rows)
       (let $graph (index $rows)
         (case (json:get $doc "answer")
           (("established" (success $doc $rows $graph $initial $done $must))
            ("refuted" (failure $doc $graph $initial $done $must))
            ($_ Unknown)))))
      ($_ Unknown))))
