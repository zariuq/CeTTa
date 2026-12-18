; Retrieval is a proposal, not a proof or a grant. Distances are
; computed on the specified features. Slots count occurrences; at
; equal distances the original slot order breaks ties.
!(import! &self relay_pattern)
!(import! &self relay_probability)

(= (recall:vector $v)
   (if (== (get-metatype $v) Expression)
      (foldl-atom $v (not (== $v ())) $ok $x (and $ok (dm:exact $x)))
      False))
(= (recall:align $x $y)
   (if (and (recall:vector $x) (recall:vector $y))
      (== (size-atom $x) (size-atom $y)) False))
(= (recall:l2 $x $y)
   (if (recall:align $x $y)
     (foldl-atom (range-atom 0 (size-atom $x)) 0 $sum $i
       (let $diff (- (index-atom $x $i) (index-atom $y $i))
          (+ $sum (* $diff $diff))))
     Incomparable))
(= (recall:analogy $x $y $z)
   (if (and (recall:align $x $y) (recall:align $y $z))
     (map-atom (range-atom 0 (size-atom $x)) $i
        (+ (index-atom $z $i) (- (index-atom $y $i) (index-atom $x $i))))
     Incomparable))

; A structural feature is the label at an ordered tree path,
; including context width, the constructor tag and arity. Absent
; paths are a separate feature. Compare canonical syntax, not effects.
(= (recall:describe $cut)
   (if (== $cut Missing) (Desc Missing ())
     (case (scope:view $cut)
       (((Children $cs) (Desc (Node (pattern:width $cut) (size-atom $cs)) $cs))
        ($atom (Desc (Terminal (pattern:width $cut) $atom) ()))))))
(= (recall:child $xs $i)
   (if (< $i (size-atom $xs)) (index-atom $xs $i) Missing))
(= (recall:cost $x $y)
   (if (== $x $y) 0
     (let* (((Desc $a $xs) (recall:describe $x))
            ((Desc $b $ys) (recall:describe $y))
            ($m (size-atom $xs)) ($n (size-atom $ys)))
       (foldl-atom (range-atom 0 (if (> $m $n) $m $n)) (if (== $a $b) 0 1) $sum $i
          (+ $sum (recall:cost (recall:child $xs $i) (recall:child $ys $i)))))))
(= (recall:syntax $x $y)
   (if (and (pattern:closed $x) (pattern:closed $y))
       (recall:cost (Contextual 0 $x) (Contextual 0 $y))
       Incomparable))

; Maintain a bounded ordered prefix. Inserting a new occurrence
; walks past all previous ties. Return unscored slots separately.
(= (recall:insert $k $hit $rows)
   (if (== $k 0) ()
     (if (== $rows ()) (cons-atom $hit ())
       (let* ((($top $tail) (decons-atom $rows))
              ((Hit $a $i $left $u) $hit) ((Hit $b $j $right $v) $top))
          (if (< $a $b)
             (cons-atom $hit (recall:front (- $k 1) $rows))
             (cons-atom $top (recall:insert (- $k 1) $hit $tail)))))))
(= (recall:front $k $xs)
   (if (or (== $k 0) (== $xs ())) ()
       (cons-atom (car-atom $xs) (recall:front (- $k 1) (cdr-atom $xs)))))
(= (recall:consider $k $i $metric $query (Ranked $rows $skipped) $item)
   (case $item
      (((Item $key $features $answer)
        (let $d ($metric $query $features)
          (if (if (dm:exact $d) (>= $d 0) False)
             (Ranked (recall:insert $k (Hit $d $i $key $answer) $rows) $skipped)
             (Ranked $rows (cons-atom $i $skipped)))))
       ($other (Ranked $rows (cons-atom $i $skipped))))))
(= (recall:k $k $metric $x $corpus)
   (if (if (and (dm:exact $k) (== (get-metatype $corpus) Expression))
           (and (>= $k 0) (== $k (// $k 1))) False)
      (foldl-atom (range-atom 0 (size-atom $corpus)) (Ranked () ()) $r $i
        (recall:consider $k $i $metric $x $r (index-atom $corpus $i)))
      InvalidQuery))

; Keep all equally close alternatives for a classification. An
; unscored row is a gap: it cannot be assumed farther than the best.
(= (recall:classify $metric $query $xs)
   (if (== (get-metatype $xs) Expression)
      (let (Ranked $hits $skipped) (recall:k (size-atom $xs) $metric $query $xs)
        (if (not (== $skipped ())) (Incomplete $skipped)
          (if (== $hits ()) Unknown
            (let (Hit $distance $position $key $label) (car-atom $hits)
              (let $ties (filter-atom $hits (Hit $d $i $k $v) (== $d $distance))
                (if (foldl-atom $ties True $ok (Hit $d $i $k $v) (and $ok (== $label $v)))
                    (Suggestion $label $distance (size-atom $ties))
                    (Conflict $ties)))))))
      InvalidQuery))

; A 2D foreground grid is a sequence of rows. Include width and height
; in the comparison so transposed layouts are not silently identified.
(= (recall:grid $g)
   (if (and (== (get-metatype $g) Expression) (not (== $g ())))
      (if (recall:vector (car-atom $g))
         (let $width (size-atom (car-atom $g))
            (foldl-atom $g True $valid $row
              (and $valid (if (recall:vector $row) (== (size-atom $row) $width) False))))
         False)
      False))
(= (recall:pixels $a $b)
   (if (and (recall:grid $a) (recall:grid $b))
      (if (and (== (size-atom $a) (size-atom $b))
               (== (size-atom (car-atom $a)) (size-atom (car-atom $b))))
        (foldl-atom (range-atom 0 (size-atom $a)) 0 $s $i
          (+ $s (recall:l2 (index-atom $a $i) (index-atom $b $i))))
        Incomparable)
      Incomparable))
