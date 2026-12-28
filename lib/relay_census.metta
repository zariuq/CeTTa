; Each conditional occurrence lists the worlds where it holds.
; One occurrence counts at most once, even if several worlds support
; it. Two occurrences with identical supports still count twice.
!(import! &self pattern (closed))

(= (census:table $worlds $rows)
    (if (and (== (get-metatype $worlds) Expression)
             (== (get-metatype $rows) Expression))
        (if (closed ($worlds $rows))
            (foldl-atom $rows True $ok $s (and $ok (== (get-metatype $s) Expression)))
            False)
        False))

(= (census:hits $worlds $rows)
    (foldl-atom $rows 0 $n $support
       (if (== (intersection-atom $support $worlds) ()) $n (+ $n 1))))

; Among nonempty restrictions, the current world set realizes
; the maximum. Some singleton realizes the minimum.
(= (census:bounds $worlds $rows)
    (if (census:table $worlds $rows)
      (if (== $worlds ()) Inconsistent
        (let* (($now (census:hits $worlds $rows))
               ($low (foldl-atom $worlds (At (car-atom $worlds) $now) $best $w
                 (let* (((At $where $least) $best)
                        ($count (census:hits (cons-atom $w ()) $rows)))
                   (if (< $count $least) (At $w $count) $best)))))
           (Counts (Now $now) $low)))
      InvalidSupports))

(= (census:observe $query $n)
   (case $query
     ((Count $n)
      (Empty (== $n 0))
      ((AtLeast $k)
        (if (and (== (get-metatype $k) Grounded) (== (type:infer $k) (Typed Number)))
          (if (and (>= $k 0) (== (% $k 1) 0)) (>= $n $k) InvalidObservation)
          InvalidObservation))
      ($other InvalidObservation))))

(= (census:ask $worlds $rows $query)
   (if (closed $query) (census:read (census:bounds $worlds $rows) $query)
       InvalidObservation))

(= (census:survey $worlds $rows $queries)
   (if (and (== (get-metatype $queries) Expression) (closed $queries))
     (case (census:bounds $worlds $rows)
       (((Counts $now $at)
          (Survey $now $at (map-atom $queries $q (census:read (Counts $now $at) $q))))
        ($bad $bad)))
     InvalidObservation))

(= (census:read $bounds $query)
   (case $bounds
     (((Counts (Now $n) (At $w $k))
       (let* (($here (census:observe $query $n)) ($there (census:observe $query $k)))
         (if (== $here InvalidObservation) InvalidObservation
           (if (== $here $there) (Stable $here)
             (Changes (Now $here) (At $w $there))))))
      ($bad $bad))))
