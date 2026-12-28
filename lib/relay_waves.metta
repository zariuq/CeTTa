; Closed instances, observed by action label and remaining bag.
; Take and make are bags. Repeated reads of one value can share.
!(import-as! &self evidence ev)
!(import! &self relay (reverse))

(= (wave:plus $xs $ys)
   (foldl-atom $xs $ys $w $x (cons-atom $x $w)))

(= (wave:trial (Action $tag $take $read $make))
   (let* (($see (ev:union () $read))
          ($basis (sort-atom (wave:plus $take $see)))
          ($after (sort-atom (wave:plus $make $see))))
     (quote (Test $tag $basis $see $after))))

(= (wave:run $stock $watch (Action $tag $take $read $make))
   (let* (($s (new-space))
          ($_ (add-atom $s (quote (Start))))
          ($_ (foldl-atom $stock () $u $x (add-atom $s (quote (Pool $x)))))
          ($t (foldl-atom $take (quote ((take (Start)))) $p $x
                 (cons-atom (quote (take (Pool $x))) $p)))
          ($source (cons-atom , (foldl-atom (ev:union $watch $read) $t $p $x
                      (cons-atom (quote (read (Pool $x))) $p)))))
     (if (== (count (transform:commit-one $s $source (Result $make))) 1)
        (let* (($items (answers:values (reify (get-atoms $s))))
               ($raw (foldl-atom $items () $after $entry
                    (case $entry
                      (((Pool $key) (cons-atom $key $after))
                       ((Result $results) (wave:plus $results $after))))))
               ($final (sort-atom $raw)))
           (quote (Reported $tag $final)))
        Unavailable)))

(= (wave:list $xs) (== (get-metatype $xs) Expression))
(= (wave:formed $items)
   (if (and (wave:list $items) (ev:closed $items))
     (foldl-atom $items True $ok $item
       (case $item
         (((Action $tag $t $r $m) (and $ok (and (wave:list $t) (and (wave:list $r) (wave:list $m)))))
          ($other False))))
     False))

; An alternative may refrain from taking and returning some copies.
; For each key these saved copies may also be used for extra reads.
(= (wave:count $xs $x)
   (foldl-atom $xs 0 $n $y (if (== $x $y) (+ 1 $n) $n)))
(= (wave:needing $xs $x)
   (if (ev:has $xs $x) 1 0))
(= (wave:keys (Action $tag $t $r $m)) (ev:union (ev:union () $t) (ev:union $r $m)))
(= (wave:matches (Action $tag $t $r $m) (Action $name $u $s $n))
   (if (== $tag $name)
      (let* (($left (wave:keys (quote (Action $tag $t $r $m))))
             ($right (wave:keys (quote (Action $name $u $s $n)))))
        (foldl-atom (ev:union $left $right) True $ok $x
          (if $ok
            (let $free (- (wave:count $t $x) (wave:count $u $x))
               (and (>= $free 0)
                   (and (== $free (- (wave:count $m $x) (wave:count $n $x)))
                        (<= (wave:needing $s $x) (+ $free (wave:needing $r $x))))))
            False)))
      False))

(= (wave:slots $xs) (range-atom 0 (size-atom $xs)))
(= (wave:pick $p $ys)
   (foldl-atom (wave:slots $ys) Missing $best $j
      (if (== $best Missing)
          (if (wave:matches $p (index-atom $ys $j)) $j Missing)
          $best)))

; Each source position needs one witness. A repeated target position
; is allowed. The claim is about possible results, not multiplicities.
(= (wave:cover $xs $ys)
   (if (and (wave:formed $xs) (wave:formed $ys))
      (let $result
         (foldl-atom (wave:slots $xs) (Keep ()) $state $i
            (case $state
              (((Keep $reverse)
                  (let $p (index-atom $xs $i)
                    (case (wave:pick $p $ys)
                       ((Missing (Separates $i (wave:trial $p)))
                        ($j (Keep (cons-atom $j $reverse)))))))
               ($end $end))))
         (case $result
            (((Keep $rev) (Covers (reverse $rev)))
             ($bad $bad))))
      (Outside actions)))

; Replay the experiment in a fresh Space, using actual Transform
; operations rather than the counter comparison above.
(= (wave:passes (Test $label $before $extra $after) $action)
   (== (wave:run $before $extra $action) (quote (Reported $label $after))))
(= (wave:representatives $xs $ys $js)
   (if (wave:list $js)
     (if (== (size-atom $xs) (size-atom $js))
        (foldl-atom (wave:slots $xs) True $ok $i
          (let $j (index-atom $js $i)
            (if (and $ok (ev:has (wave:slots $ys) $j))
               (wave:passes (wave:trial (index-atom $xs $i)) (index-atom $ys $j))
               False)))
        False)
     False))
(= (wave:separates $xs $ys $i $trial)
   (if (ev:has (wave:slots $xs) $i)
      (let $action (index-atom $xs $i)
        (if (== (wave:trial $action) $trial)
          (foldl-atom $ys (wave:passes $trial $action) $ok $p
             (if $ok (not (wave:passes $trial $p)) False))
          False))
      False))
(= (wave:replay $xs $ys $certificate)
   (if (and (ev:closed $certificate) (and (wave:formed $xs) (wave:formed $ys)))
      (case $certificate
         (((Covers $js) (wave:representatives $xs $ys $js))
          ((Separates $i $trial) (wave:separates $xs $ys $i $trial))
          ($other False)))
      False))

; Observe the answer and the remaining resources, deleting the
; route number in both the label and the publication. Reads of
; permissions and the premise of Requires are outside this question.
(= (wave:outcomes $request)
   (case $request
     (((Requires $h (Transform $body (observe Returned)))
        (if (and (ev:closed $body) (wave:list $body))
           (if (== (size-atom $body) 0) (Outside plan)
             (if (== (car-atom $body) (quote (step one)))
                (let $xs (map-atom (cdr-atom $body) $r (wave:entry $r))
                  (if (wave:formed $xs) $xs (Outside rule)))
                (Outside plan)))
           (Outside plan)))
      (NoListedPath ())
      ($other (Outside plan)))))

(= (wave:entry $row)
   (case $row
     (((transform $name $take $read (make (Returned $tag $index $answer)))
        (if (and (wave:port take $take) (wave:port read $read))
          (let* (($ts (cdr-atom $take)) ($rs (cdr-atom $read)))
            (quote (Action (Returned $tag $answer) $ts $rs ((Returned $tag outcome $answer)))))
          Outside))
      ($bad Outside))))
(= (wave:port $name $p)
   (if (wave:list $p)
       (if (> (size-atom $p) 0) (== $name (car-atom $p)) False)
       False))
