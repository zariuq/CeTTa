; Bounded visits to retained computations. Each occurrence has a
; distinct address and work owner. A label is not an answer value.
!(import! &self numerals)
!(import! &self pattern)

(= (rotation:positive $n)
   (if (numerals:integer? $n) (> $n 0) False))

(= (rotation:quantum $n)
   (case $n (((Dispatches $k) (rotation:positive $k))
             ((Dispatches tree $k) (rotation:positive $k))
             ($fuel (rotation:positive $fuel)))))

; Check input shape before taking the first turn. Only the native work
; operations can use a handle; its spelling does not confer ownership.
(= (rotation:roster $jobs)
   (if (== (get-metatype $jobs) Expression)
     (foldl-atom $jobs True $ok $j
       (if $ok
         (case $j
           (((Job $id (NativeHandle "relay-work" $key) $wake)
             (case $wake ((None True) ((Some $f) True) ($bad False))))
            ($bad False)))
         False))
     False))

(= (rotation:request $n $evts)
   (if (and (numerals:integer? $n) (== (get-metatype $evts) Expression))
     (foldl-atom $evts True $ok $e
       (if $ok (case $e (((Evt $i $event) (numerals:integer? $i)) ($bad False))) False))
     False))

(= (rotation:begin $mode $cap $fuel $jobs)
   (if (and (or (== $mode Fair) (== $mode Greedy))
            (and (rotation:positive $cap) (rotation:quantum $fuel)))
     (if (rotation:roster $jobs)
        (let* (($ids (map-atom $jobs (Job $id $h $w) $id))
               ($owners (map-atom $jobs (Job $id $h $w) $h))
               ($width (size-atom $jobs)))
           (if (not (pattern:closed $ids)) (Outside addresses)
             (if (not (== $width (size-atom (unique-atom $ids)))) (Outside addresses)
               (if (not (== $width (size-atom (unique-atom $owners)))) (Outside owners)
                 (Sched (rotation:q-new $jobs) () () () ())))))
        (Outside jobs))
     (Outside schedule)))

(= (rotation:job-id    (Job $id $_h $_w)) $id)
(= (rotation:job-wake  (Job $_id $_h $w)) $w)
(= (rotation:done-id   (Done $id $_s)) $id)
(= (rotation:rev $xs) (foldl-atom $xs () $acc $x (cons-atom $x $acc)))
(= (rotation:q-new $xs) (Q $xs ()))
(= (rotation:q-empty (Q $f $b)) (if (== $f ()) (== $b ()) False))
(= (rotation:q-push-back  (Q $f $b) $x) (Q $f (cons-atom $x $b)))
(= (rotation:q-push-front (Q $f $b) $x) (Q (cons-atom $x $f) $b))
(= (rotation:q-pop (Q $f $b))
   (if (== $f ()) (let $r (rotation:rev $b) (Pair (car-atom $r) (Q (cdr-atom $r) ())))
       (Pair (car-atom $f) (Q (cdr-atom $f) $b))))
(= (rotation:q-to-list (Q $f $b)) (foldl-atom (rotation:rev $f) (rotation:rev $b) $acc $x (cons-atom $x $acc)))
(= (rotation:find-job $id $xs) (filter-atom $xs $j (== (rotation:job-id $j) $id)))
(= (rotation:drop-job $id $xs) (filter-atom $xs $j (not (== (rotation:job-id $j) $id))))
(= (rotation:q-find $id (Q $f $b)) (let $h (rotation:find-job $id $f) (if (== $h ()) (rotation:find-job $id $b) $h)))
(= (rotation:q-drop $id (Q $f $b)) (Q (rotation:drop-job $id $f) (rotation:drop-job $id $b)))
(= (rotation:find-done $id $xs) (filter-atom $xs $d (== (rotation:done-id $d) $id)))
(= (rotation:call-wake $w $val) (case $w (((Some $f) ($f $val)) (None no-input))))

(= (rotation:apply-evt $step $evt (Sched $act $wait $ret $log $emits))
   (case $evt
     (((Cancel $id)
       (let* (($in-a (rotation:q-find $id $act)) ($in-w (rotation:find-job $id $wait))
              ($hit (if (== $in-a ()) $in-w $in-a)))
         (if (== $hit ())
             (let $why (if (== (rotation:find-done $id $ret) ()) absent already-retired)
               (Sched $act $wait $ret (cons-atom (EvtCancel $step $id $why) $log) $emits))
             (let* (((Job $_id $h $w) (car-atom $hit)) ($res (work:cancel $h)))
               (Sched (rotation:q-drop $id $act) (rotation:drop-job $id $wait)
                      (cons-atom (Done $id $res) $ret)
                      (cons-atom (EvtCancel $step $id $res) $log) $emits)))))
      ((Wake $id $val)
       (let $in-w (rotation:find-job $id $wait)
         (if (not (== $in-w ()))
             (let* (($job (car-atom $in-w)) ((Job $_i $_h $w) $job)
                    ($res (rotation:call-wake $w $val))
                    ($log2 (cons-atom (EvtWake $step $id $val $res) $log)))
               (if (numerals:integer? $res)
                   (if (> $res 0) (Sched (rotation:q-push-back $act $job) (rotation:drop-job $id $wait) $ret $log2 $emits)
                       (Sched $act $wait $ret $log2 $emits))
                   (if (== $res no-input) (Sched $act $wait $ret $log2 $emits)
                       (Sched $act (rotation:drop-job $id $wait) (cons-atom (Done $id $res) $ret) $log2 $emits))))
             (let* (($in-a (rotation:q-find $id $act)) ($in-r (rotation:find-done $id $ret))
                    ($res (if (not (== $in-a ())) (rotation:call-wake (rotation:job-wake (car-atom $in-a)) $val)
                            (if (not (== $in-r ())) already-retired
                                absent))))
               (Sched $act $wait $ret (cons-atom (EvtWake $step $id $val $res) $log) $emits)))))
      ($other (Sched $act $wait $ret (cons-atom (EvtIgnored $step $other) $log) $emits)))))

(= (rotation:apply-evts $step $evts $st)
   (foldl-atom $evts $st $cur $e
     (let (Evt $at $body) $e (if (== $at $step) (rotation:apply-evt $step $body $cur) $cur))))

(= (rotation:take-turn $mode $cap $fuel $step (Sched $act $wait $ret $log $emits))
   (let* (((Pair $job $rest) (rotation:q-pop $act))
          ((Job $id $h $w) $job) ($page (take $h $cap $fuel)))
     (case $page
       (((Page $vals $st)
         (let* (($em2 (foldl-atom $vals $emits $acc $v (cons-atom (Emit $id $v) $acc)))
                ($log2 (cons-atom (Turn $step $id $st $vals) $log)))
           (case (if (== $st paused) more $st)
             ((more    (let $a2 (if (== $mode Fair) (rotation:q-push-back $rest $job) (rotation:q-push-front $rest $job))
                         (Sched $a2 $wait $ret $log2 $em2)))
              (waiting (Sched $rest (cons-atom $job $wait) $ret $log2 $em2))
              ($done   (Sched $rest $wait (cons-atom (Done $id $done) $ret) $log2 $em2))))))
        ($other (Sched $rest $wait (cons-atom (Done $id $other) $ret)
                       (cons-atom (Turn $step $id $other ()) $log) $emits))))))

(= (rotation:run-loop $mode $cap $fuel $step $limit $evts $st)
   (if (== $step $limit)
       (let (Sched $act $wait $_r $_l $_e) $st
         (Pair (if (rotation:q-empty $act) (if (== $wait ()) AllDone IdleWaiting) BudgetReached) $st))
       (let* (($st1 (rotation:apply-evts $step $evts $st))
              ((Sched $act $wait $_r $_l $_e) $st1))
         (if (rotation:q-empty $act) (Pair (if (== $wait ()) AllDone IdleWaiting) $st1)
             (rotation:run-loop $mode $cap $fuel (+ $step 1) $limit $evts (rotation:take-turn $mode $cap $fuel $step $st1))))))

(= (rotation:report $mode $stop (Sched $act $wait $ret $log $emits))
   (Run $mode (Stop $stop)
       (Active  (map-atom (rotation:q-to-list $act) $j (rotation:job-id $j)))
       (Waiting (map-atom (rotation:rev $wait) $j (rotation:job-id $j)))
       (Retired (rotation:rev $ret))
       (Emits (rotation:rev $emits)) (Log (rotation:rev $log))))

(= (rotation:run $mode $cap $fuel $limit $evts $jobs)
   (case (rotation:begin $mode $cap $fuel $jobs)
     (((Sched $a $w $r $l $v)
       (if (rotation:request $limit $evts)
         (let (Pair $stop $out) (rotation:run-loop $mode $cap $fuel 0 $limit $evts (Sched $a $w $r $l $v))
           (rotation:report $mode $stop $out))
         (Outside visit)))
      ($bad $bad))))

; Keep the actual continuation inside a live search. A fresh reply
; slot addresses each pause, even if the public report is unchanged.
(= (rotation:open $mode $cap $fuel $jobs)
   (case (rotation:begin $mode $cap $fuel $jobs)
     (((Sched $a $w $r $l $v)
       (work:live (rotation:await $mode $cap $fuel $a $w $r Start)))
      ($bad $bad))))

(= (rotation:await $mode $cap $fuel $a $w $r $last)
   (amb (quote (Between $last $slot))
     (let (Visit $limit $events) (superpose $slot)
       (if (rotation:request $limit $events)
         (let* (((Pair $why $next) (rotation:run-loop $mode $cap $fuel 0 $limit $events (Sched $a $w $r () ())))
                ($seen (rotation:report $mode $why $next))
                ((Sched $active $waiting $ret $_1 $_2) $next))
            (if (== $why AllDone) $seen
                (rotation:await $mode $cap $fuel $active $waiting $ret $seen)))
         (rotation:await $mode $cap $fuel $a $w $r (Outside visit))))))

(= (rotation:advance $job $page $limit $events)
   (case $page
     (((Page ((Between $report $slot)) waiting)
        (let $one (work:input $job $slot (quote ((Visit $limit $events))))
           (if (== $one 1) (take $job 2) (NotAdvanced $one))))
      ($bad (Outside pause)))))
