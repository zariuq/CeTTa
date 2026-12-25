; Finite synchronous monitors. A state emits a message (a point of a
; shared membership graph) and then chooses one of its successors.
; A terminal outcome needs an explicit stuttering state, not a missing row.
!(import! &self set)
!(import! &self relay (reverse))
!(import-as! &self evidence ev)

(= (twin:monitor? $m $letters)
   (case $m
      (((Monitor $i $rs $labels)
         (if (and (set:table $i $rs) (== (get-metatype $labels) Expression))
            (and (== (size-atom $rs) (size-atom $labels))
                 (and (foldl-atom $rs True $ok $r (and $ok (not (== $r ()))))
                      (foldl-atom $labels True $ok $l (and $ok (set:index $l $letters)))))
            False))
       ($other False))))

; A colour has meaning only within this joint observation of the alphabet.
(= (twin:colours $rs $cs $depth)
   (if (== $depth 0) $cs
     (let $next (set:step $rs $cs)
       (if (== $cs $next) $cs (twin:colours $rs $next (- $depth 1))))))

(= (twin:admit $letters $left $right $d)
   (if (set:closed ($letters $left $right $d))
     (if (and (set:nat $d) (set:table 0 $letters))
       (let $n (size-atom $letters)
         (if (and (twin:monitor? $left $n) (twin:monitor? $right $n))
           Admitted
           (Invalid monitor)))
       (Invalid observer))
     (Unresolved open monitor)))

(= (twin:label (Monitor $i $ls $a) (Monitor $j $rs $b) $readings)
   (Ready ($i $j) (Machines $ls $rs
     (map-atom $a $x (index-atom $readings $x))
     (map-atom $b $x (index-atom $readings $x)))))

(= (twin:prepare $letters $left $right $d)
   (case (twin:admit $letters $left $right $d)
     ((Admitted (twin:label $left $right (twin:colours $letters (set:initial $letters) $d)))
      ($other $other))))

(= (twin:same (Machines $ls $rs $a $b) ($i $j))
   (== (index-atom $a $i) (index-atom $b $j)))

; The right fibre depends on the left state. Retain the state addresses,
; even if many different states have the same material reading.
(= (twin:successors (Machines $ls $rs $a $b) ($i $j))
   (let $right (index-atom $rs $j)
     (foldl-atom (index-atom $ls $i) () $acc $x
       (let $c (index-atom $a $x)
         (foldl-atom $right $acc $seen $y
           (if (== $c (index-atom $b $y)) (set:intern $seen ($x $y)) $seen))))))

; Explore only reachable pairs. The prefix of length i has been expanded,
; so each pair gets a stable address in a rooted membership graph.
(= (twin:expand $m $pairs $i $back)
   (if (== $i (size-atom $pairs))
      (Compatible $pairs (Picture 0 (reverse $back)))
      (let* (($succ (twin:successors $m (index-atom $pairs $i)))
             ($more (foldl-atom $succ $pairs $xs $p (set:intern $xs $p)))
             ($row (map-atom $succ $p (set:pos $more $p))))
        (twin:expand $m $more (+ $i 1) (cons-atom $row $back)))))

(= (twin:product $letters $left $right $d)
   (twin:graph (twin:prepare $letters $left $right $d)))

(= (twin:graph $ready)
   (case $ready
     (((Ready $root $m) (if (twin:same $m $root) (twin:expand $m ($root) 0 ()) Apart))
      ($other $other))))

; Peel sinks. A removed state has height 1 + the maximum height
; of a compatible continuation (maximum of no heights = 0).
; At a nonempty fixed point choose a path, stopping on the first repeat.
(= (twin:loop $pairs $rows $live $i $path)
   (let* (($p (index-atom $pairs $i)) ($next (cons-atom $p $path)))
     (if (ev:has $path $p) (Ambiguous (reverse $next))
       (let $keep (filter-atom (index-atom $rows $i) $j (ev:has $live $j))
         (twin:loop $pairs $rows $live (index-atom $keep 0) $next)))))

(= (twin:peel $pairs $rows $live $height $ranks)
   (let $sinks (filter-atom $live $i
          (foldl-atom (index-atom $rows $i) True $ok $j
            (and $ok (not (ev:has $live $j)))))
     (if (== $sinks ()) (twin:loop $pairs $rows $live 0 ())
       (let $proof (foldl-atom $sinks $ranks $acc $i
                     (cons-atom ((index-atom $pairs $i) $height) $acc))
         (if (ev:has $sinks 0) (Separated (+ $height 1) $proof)
           (twin:peel $pairs $rows
             (filter-atom $live $i (not (ev:has $sinks $i))) (+ $height 1) $proof))))))

(= (twin:diagnose $letters $left $right $d)
   (twin:solve (twin:product $letters $left $right $d)))

(= (twin:solve $result)
   (case $result
     ((Apart (Separated 1 ()))
      ((Compatible $pairs (Picture 0 $rows))
        (twin:peel $pairs $rows (set:indices $pairs) 1 ()))
      ($other $other))))

; Keep only strict improvements in delay. Once the joint message
; partition no longer changes, deeper views cannot split any pair.
(= (twin:improve $best $depth $proof)
   (case $proof
     (((Separated $n $table)
        (if (== $best ()) (($depth $proof))
           (let ($last (Separated $k $prior)) (car-atom $best)
             (if (< $n $k) (cons-atom ($depth $proof) $best) $best))))
      ($other $best))))

(= (twin:refine $letters $left $right $depth $cs $best)
   (let* (($proof (twin:solve (twin:graph (twin:label $left $right $cs))))
          ($results (twin:improve $best $depth $proof))
          ($next (set:step $letters $cs)))
     (if (== $next $cs)
       (if (== $results ()) (Stable $depth $proof) (Options (reverse $results)))
       (twin:refine $letters $left $right (+ $depth 1) $next $results))))

(= (twin:options $letters $left $right)
   (case (twin:admit $letters $left $right 0)
     ((Admitted (twin:refine $letters $left $right 0 (set:initial $letters) ()))
      ($other $other))))

; Check supplied evidence against the two original machines. Use actual
; compact reports, not the producer's colours, pair table or peeling order.
(= (twin:point? (Machines $ls $rs $a $b) $p)
   (case $p
     ((($i $j) (if (and (set:index $i (size-atom $ls)) (set:index $j (size-atom $rs)))
                  (== (index-atom $a $i) (index-atom $b $j)) False))
      ($other False))))

(= (twin:edge? (Machines $ls $rs $a $b) ($i $j) ($x $y))
   (and (ev:has (index-atom $ls $i) $x) (ev:has (index-atom $rs $j) $y)))

(= (twin:path? $m $p $tail $past)
   (if (== $tail ()) (ev:has $past $p)
      (let ($q $rest) (decons-atom $tail)
        (if (twin:point? $m $q)
           (if (twin:edge? $m $p $q) (twin:path? $m $q $rest (cons-atom $p $past)) False)
           False))))

(= (twin:height $ranks $p)
   (foldl-atom $ranks Missing $v ($q $h) (if (== $p $q) $h $v)))

; If a child agrees it must have a rank in the table. Check every
; combination (not one arbitrarily chosen matching successor).
(= (twin:maximum (Machines $ls $rs $a $b) ($i $j) $ranks)
   (foldl-atom (index-atom $ls $i) 0 $best $x
     (foldl-atom (index-atom $rs $j) $best $k $y
       (if (or (== $k Missing) (not (== (index-atom $a $x) (index-atom $b $y)))) $k
         (let $h (twin:height $ranks ($x $y))
           (if (== $h Missing) Missing (if (> $h $k) $h $k)))))))

(= (twin:ranks? $m $root $n $table)
   (if (== (get-metatype $table) Expression)
     (let $keys (foldl-atom $table () $seen $entry
                    (if (== $seen Invalid) Invalid
                       (case $entry
                         ((($p $h)
                           (if (and (twin:point? $m $p) (set:nat $h))
                             (if (ev:has $seen $p) Invalid (cons-atom $p $seen)) Invalid))
                          ($other Invalid)))))
       (if (== $keys Invalid) False
         (if (ev:has $keys $root)
           (and (== $n (+ 1 (twin:height $table $root)))
             (foldl-atom $table True $ok ($p $h)
               (let $k (twin:maximum $m $p $table)
                 (if (or (not $ok) (== $k Missing)) False (== $h (+ 1 $k))))))
           False)))
     False))

(= (twin:verify (Ready $root $m) $proof)
   (if (twin:same $m $root)
     (case $proof
       (((Ambiguous $path)
         (if (and (== (get-metatype $path) Expression) (not (== $path ())))
           (let ($p $tail) (decons-atom $path)
             (if (== $p $root) (twin:path? $m $p $tail ()) False)) False))
        ((Separated $n $table) (if (set:nat $n) (twin:ranks? $m $root $n $table) False))
        ($other False)))
     (== $proof (Separated 1 ()))))

(= (twin:check $letters $left $right $d $proof)
   (if (and (set:closed $proof) (== (twin:admit $letters $left $right $d) Admitted))
     (let $readings (map-atom (set:indices $letters) $i
                       (set:observe (Material compact $i $letters) $d))
       (twin:verify (twin:label $left $right $readings) $proof))
     False))
