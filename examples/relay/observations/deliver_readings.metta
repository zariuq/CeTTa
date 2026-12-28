; Supply the compiled policy as &image and the exported request as &job.
; Only a terminal with the completion marker publishes a whole column.
(= (has-row $state $kind)
   (not (== (filter-atom $state $entry (== (car-atom $entry) $kind)) ())))

(= (reading-status $state)
   (if (has-row $state goal) Unproved
     (if (has-row $state post) Withheld
       (if (has-row $state done) Delivered Waiting))))

(= (report-readings $trace)
   (let* (($end (index-atom $trace (- (size-atom $trace) 1)))
          ($outcomes (filter-atom $trace $entry (== (car-atom $entry) outcome))))
     (case $end
       (((explored (states $n) (work $w) (finished true) (cycle false))
         (let* (($groups (map-atom $outcomes $out
                    (let $state (cdr-atom $out)
                      (case (reading-status $state)
                        ((Delivered (Delivered (filter-atom $state $x (== (car-atom $x) seen))))
                         ($other $other))))))
                ($columns (filter-atom $groups $item (== (get-metatype $item) Expression))))
           (Report $columns
             (Unproved (size-atom (filter-atom $groups $g (== $g Unproved))))
             (Withheld (size-atom (filter-atom $groups $g (== $g Withheld))))
             (Waiting (size-atom (filter-atom $groups $g (== $g Waiting)))))))
        ((explored (states $n) (work $w) (finished $done) (cycle $cycle))
          (Pending $n $w $cycle))
        ($other (Outside observation))))))

!(report-readings (transform:outcomes
    (str:concat (document:text &image) (document:text &job)) "budget=600000"))
