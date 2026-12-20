; The same finite observation can come from worlds with incompatible
; membership answers. Provide witnesses without turning possibilities
; into claims about a hidden source.
!(import! &self relay_perspectives)

; Number nodes one level at a time. At each unobserved tip choose the
; empty set. When there are no such tips no extra node is needed.
(= (set:unroll-levels $tables $start)
   (if (== $tables ()) (())
      (let* ((($rows $later) (decons-atom $tables))
             ($next (+ $start (size-atom $rows))))
        (if (== $rows (())) $rows
          (set:cat (set:shift $rows $next) (set:unroll-levels $later $next))))))
(= (set:self-worlds $view)
   (if (set:shadow? $view)
      (let* (((Shadow $n $tables) $view)
             ($rows (set:unroll-levels $tables 0))
             ($finite (Picture 0 $rows))
             ($possible (if (== $n 0) True
                (ev:has (set:children $view) (set:project $view (- $n 1))))))
        (if $possible
          (let* ((($top $tail) (decons-atom $rows))
                 ($cycle (Picture 0 (cons-atom (cons-atom 0 $top) $tail))))
             (Undecided (Absent $finite) (Present $cycle)))
          (Excluded $n)))
      (Invalid shadow)))

; These are material alternatives under Aczel. A finite picture
; differing from its predicted answer is not a valid witness.
(= (set:self-witness $view $picture $expected)
   (if (and (set:shadow? $view) (set:closed $picture))
     (let* (((Shadow $n $tables) $view) ($v (set:interpret $picture aczel)))
       (and (== (set:observe $v $n) $view) (== (set:member $v $v) $expected)))
     False))

; A finite question over every root in the frame. The old colour of
; each vertex is meaningful only together with the old vertex names.
; At depth d+1, the memory keeps these d-colours and successor support,
; not the source rows, multiplicities or attached notes.
(= (set:colours $rows $cs $n)
   (if (== $n 0) $cs
     (let $next (set:step $rows $cs)
        (if (== $cs $next) $cs
            (set:colours $rows $next (- $n 1))))))
(= (set:signatures $rows $colours)
   (map-atom $rows $r
       (ev:union () (map-atom $r $i (index-atom $colours $i)))))

; A label used anywhere must also be kept on vertices not currently
; targeted. Outside is a real label, not a missing edge.
(= (set:visible-labels $colours $keys)
   (let $used (foldl-atom $keys () $seen $row (ev:union $seen $row))
      (map-atom $colours $c (if (ev:has $used $c) $c Outside))))
(= (set:monitor $g $type $role $depth)
   (set:prepare-monitor $g $type $role $depth direct))
(= (set:prepare-monitor $g $type $role $depth $codec)
   (if (not (set:nat $depth)) (Invalid depth)
     (if (set:closed (quote ($type $role)))
       (case (set:snapshot $g $type $role)
         (((Frame $sort $field $ids $rows $facts)
           (if (set:closed $facts)
             (let* (($cs (if (== $depth 0) ()
                            (set:colours $rows (set:initial $rows) (- $depth 1))))
                    ($keys (if (== $depth 0) () (set:signatures $rows $cs)))
                    ($labels (if (== $codec reduced) (set:visible-labels $cs $keys) $cs))
                    ($law (foldl-atom $facts Missing $k $fact
                      (case $fact
                        (((Role $from $name $to $policy)
                          (if (and (== $from $sort) (== $name $field)) $fact $k))
                         ($other $k))))))
                (fn next (set:receive-view $ids $depth $labels $keys $law next)))
             (Unresolved open frame)))
          ($bad $bad)))
       (Unresolved open role))))

(= (set:receive-view $ids $depth $cs $keys $law $target)
   (let (Role $kind $name $to $policy) $law
     (if (== (get-metatype $target) Grounded)
       (set:review-rows $ids $depth $cs $keys $law SameNames
                        (set:snapshot $target $kind $name))
       (if (== (get-metatype $target) Expression)
          (if (and (== (size-atom $target) 3) (== (car-atom $target) Along))
            (let (Along $space $pairs) $target
              (if (and (== (get-metatype $space) Grounded) (set:closed $pairs))
                (set:review-rows $ids $depth $cs $keys $law (Alignment $pairs)
                                 (set:snapshot $space $kind $name))
                (Unresolved open map)))
            (Invalid comparison))
          (Invalid comparison)))))

; A correspondence supplies exactly one old name for each new vertex.
; Distinct new vertices may refer to the same old one. No authority,
; payload or occurrence is transferred by this membership comparison.
(= (set:alignment $ids $names $pairs)
   (if (not (== (get-metatype $pairs) Expression)) (Invalid map)
     (let $sources (filter-atom $pairs $pair
                    (case $pair
                       (((From $new $old) (ev:has $ids $old))
                        ($bad False))))
       (if (and (== (size-atom $sources) (size-atom $pairs))
                (== (sort-atom (map-atom $sources (From $new $old) $new)) (sort-atom $names)))
         (Aligned (map-atom $names $n
           (foldl-atom $sources Missing $p (From $new $old)
             (if (== $n $new) (set:pos $ids $old) $p))))
         (Invalid map)))))

; A different enumeration of the same stable identifiers is harmless.
; A different set of identifiers calls for a new comparison.
(= (set:same-support $rows $depth $cs $keys)
   (if (== $keys (set:signatures $rows $cs)) (Retained $depth) (Changed $depth)))
(= (set:correspondence $ids $names $request)
   (case $request
      ((SameNames
         (if (== $ids $names) Unmoved
            (if (== (sort-atom $ids) (sort-atom $names))
                (Aligned (map-atom $names $k (set:pos $ids $k)))
                (Rebuild vertices))))
       ((Alignment $pairs) (set:alignment $ids $names $pairs)))))
(= (set:review-rows $ids $depth $cs $keys $law $request $after)
   (case $after
     (((Frame $sort $field $names $rows $facts)
       (if (not (set:closed $facts)) (Unresolved open frame)
         (if (not (ev:has $facts $law)) (Rebuild role)
           (case (set:correspondence $ids $names $request)
             ((Unmoved (if (== $depth 0) (Retained 0)
                           (set:same-support $rows $depth $cs $keys)))
              ((Aligned $positions)
               (if (== $depth 0) (Retained 0)
                 (let* (($aligned (map-atom $positions $i (index-atom $cs $i)))
                        ($before (map-atom $positions $i (index-atom $keys $i))))
                   (set:same-support $rows $depth $aligned $before))))
              ($other $other))))))
      ($bad $bad))))
