!(include "paired_maps.metta")

; Each station resolves the first operation of a learned composition in
; its own Space. Both start with the same equations. The seed has already
; narrowed the search to two checked maps.
(= (station)
   (let* (($s (new-space))
          ($_a (add-atom $s (= (stage twice) twice)))
          ($_b (add-atom $s (= (stage step) step)))
          ($_c (add-atom $s (= (resolve (Map (Then $f $g))) (Map (Then (stage $f) $g))))))
     $s))

; Resolve every occurrence. Keep empty and repeated answers distinct
; from a single answer, even when all the repeated answers agree.
(= (listen-to $s $names)
   (let* (($job (in $s (search (map-atom $names $name
                  (answers:values (reify (resolve $name)))))))
          ($page (in $s (take $job 2))))
     (case $page
       (((Page ($rows) complete) (Column $s $job $names $rows))
        ($other (let $_ (work:cancel $job) (Unfinished $other)))))))

(= (status (Column $s $job $_names $_)) (in $s (work:revalidate $job)))
(= (release (Column $_s $job $_names $_)) (work:cancel $job))
(= (refresh (Column $s $job $names $rows))
   (case (in $s (work:revalidate $job))
     ((current (Kept (Column $s $job $names $rows)))
      (revalidated (Kept (Column $s $job $names $rows)))
      (invalidated (let $_ (work:cancel $job) (Read (listen-to $s $names))))
      ($why (Stopped $why)))))

; A station can refer only to a checked candidate. A name with no
; unique interpretation cannot supply the map for a prediction.
(= (terms (Column $_s $_j $_names $rows) $pool)
   (map-atom $rows $row
     (case $row
       ((($name) (case (filter-atom $pool $term (== (describe $term) $name))
                   ((($one) $one) ($other Unresolved))))
        ($bad Unresolved)))))

(= (resolve-pair $east $west $pool)
   (let* (($left (terms $east $pool))
          ($right (terms $west $pool))
          ($is (range-atom 0 (size-atom $pool))))
     (if (or (ev:has $left Unresolved) (ev:has $right Unresolved))
         (Pending station)
         (Resolved (map-atom $is $i (Stations (index-atom $left $i) (index-atom $right $i)))))))

; One changed position in this example. Compute its index from the
; two lists of actual programs. The other position needs no comparison.
(= (update-one $study $old $new)
   (let* (($is (range-atom 0 (size-atom $old)))
          (($i) (filter-atom $is $j (not (== (index-atom $old $j) (index-atom $new $j))))))
     (request $study (Replace $i (index-atom $new $i)))))

; All writers enter through this owner. Taking Using invalidates old
; proposals before either station changes. The owner installs a new
; selection only after resolving both stations. A stopped editor leaves
; Editing visible and the output slot unspent.
(= (switch-phase $hall $before $after)
   (let $grant (world:grant $hall (quote (Rule (take $before) $after)))
     (case (propose $grant)
       ((no-match Busy)
        ($ticket (car-atom (commit $grant $ticket)))))))

(= (edit-helper $hall $old $desk $from $to)
   (case (switch-phase $hall (Using $old) (Editing))
     ((Committed
       (let* (($_withdraw (remove-atom $desk (quote (= (stage twice) $from))))
              ($_install (add-atom $desk (quote (= (stage twice) $to)))))
         Editing))
      ($why $why))))

!(bind! &east (station))
!(bind! &west (station))
!(bind! &names (map-atom &ambiguous $m (describe $m)))
!(bind! &left (listen-to &east &names))
!(bind! &right (listen-to &west &names))
!(bind! &before (let (Resolved $xs) (resolve-pair &left &right &ambiguous) $xs))
