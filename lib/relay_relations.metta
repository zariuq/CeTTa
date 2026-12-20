; An ordered table of natural-number pairs. The root has one port
; per occurrence; membership forgets order and duplicate ports.
!(import! &self relay_sets)
!(import! &self relay_numerals)

(= (relation:bound $pairs)
   (if (and (ev:closed $pairs) (== (get-metatype $pairs) Expression))
     (foldl-atom $pairs 0 $n $row
       (if (== $n Invalid) Invalid
         (case $row
           ((($x $y)
              (if (and (set:nat $x) (set:nat $y))
                 (let $m (+ 1 (if (> $x $y) $x $y)) (if (< $n $m) $m $n))
                 Invalid))
            ($other Invalid)))))
     Invalid))

; The budget counts vertices plus ports, before any construction.
(= (relation:charge $m $n) (+ 1 (+ (* 9 $n) (// (* $m (+ $m 1)) 2))))
; The second address may point to a later node, including one on
; a cycle. The final rows say how the entries are connected.
(= (relation:entries $m $pairs $links)
   (let* (($n (size-atom $pairs))
          ($keys (if (== $m 0) () (set:ordinal-rows (- $m 1))))
          ($xs (map-atom $pairs ($x $y) (cons-atom $x ())))
          ($entries (map-atom (range-atom $m (+ $m $n)) $i ($i (+ $i $n))))
          ($nodes (set:cat $keys (set:cat $xs (set:cat $pairs (set:cat $entries $links))))))
     (Picture (+ $m (* 3 $n)) $nodes)))
(= (relation:assemble $m $pairs)
   (let* (($n (size-atom $pairs)) ($end (+ $m (* 3 $n)))
          ($ports (range-atom (- $end $n) $end)))
     (relation:entries $m $pairs (cons-atom $ports ()))))
(= (relation:build $pairs $budget)
   (if (set:nat $budget)
     (let $m (relation:bound $pairs)
       (if (== $m Invalid) (Invalid rows)
         (let $cost (relation:charge $m (size-atom $pairs))
           (if (> $cost $budget) (Pending relation $cost)
              (relation:assemble $m $pairs)))))
     (Invalid budget)))

; Independent ordered pair, using the ordinary material primitives.
(= (relation:pair $x $y)
   (if (and (set:nat $x) (set:nat $y))
     (let* (($a (set:ordinal $x)) ($b (set:ordinal $y)))
        (set:pair (set:pair $a $a) (set:pair $a $b)))
     (Invalid coordinates)))

; A slice claims exactly the observed positions. It is not a
; total function graph. A pending build retains the input rows.
(= (relation:slice $rows $budget)
   (let $result (relation:build $rows $budget)
     (case $result
       (((Picture $i $rs) (Slice $rows $result))
        ((Pending relation $n) (Deferred $rows $n))
        ($other $other)))))
(= (relation:resume (Deferred $rows $need) $budget)
   (relation:slice $rows $budget))

(= (relation:cells $rows)
   (foldl-atom $rows (size-atom $rows) $n $row (+ $n (size-atom $row))))
(= (relation:check $rows $pic)
   (if (ev:closed $pic)
     (case $pic
       (((Picture $i $rs)
         (if (set:table $i $rs)
            (== (relation:build $rows (relation:cells $rs)) $pic) False))
        ($other False)))
     False))
(= (relation:at $slice $position $value)
   (case $slice
     (((Slice $rows $p)
       (if (and (relation:check $rows $p) (and (set:nat $position) (set:nat $value)))
          (let $m (relation:bound $rows)
            (if (== $m Invalid) (Invalid rows)
              (if (foldl-atom $rows False $seen ($i $x) (or $seen (== $position $i)))
                 (if (>= $value $m) False
                    (set:member (relation:pair $position $value) $p))
                 (Unobserved $position))))
          (Invalid question)))
      ((Deferred $rows $need) (Pending relation $need))
      ($other (Outside slice)))))

; A finite list has its own known domain. In a stream, each reply
; already carries its index and must not be relabelled by this rule.
(= (relation:number $xs)
   (if (== (get-metatype $xs) Expression)
      (map-atom (set:indices $xs) $i ($i (index-atom $xs $i)))
      Invalid))
