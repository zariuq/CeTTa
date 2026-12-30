!(include "reopen.metta")
!(import! &self history)

; The visits read the same two answers, with their individual read
; records. Import time, program construction and printing are separate.
(= (visit $job)
   (let* (($start (system:monotonic-ns))
          ((Page $answers complete) (take $job 3))
          ($end (system:monotonic-ns))
          ((Frontier $issued $ready $waiting $order $steps) (work:view $job))
          ($_ (work:cancel $job)))
     (Result $answers (Work $steps (ElapsedNs (- $end $start))))))

(= (observe $mode $n)
   (let* (($p (program $n (quote (fn i Nat Nat))))
          ($table ((zero zero) ((succ zero) (succ zero))))
          ((Result $plain $ordinary) (visit (search (open:run $table $p)))))
     (if (== $mode plain)
       (Plain $n $ordinary (size-atom $plain))
       (let* (((Result $rows $recorded)
               (visit (search (open:rows (open:save $table $p)))))
              ($t (open:save $table $p))
              ((Result $g $graph) (measure (search (history:graph $t))))
              ($left (history:path $g (+ $n 3)))
              ($right (history:path $g (+ $n 5))))
         (HistoryCost $n (Plain $ordinary) (Recorded $recorded) (Explain $graph)
              (SameRows (== $plain $rows)) (Occurrences (size-atom $plain))
              (Events (- (size-atom $g) 1))
              (Replay (history:replay $p $left) (history:replay $p $right)))))))

; Repeat one authorized state transition. The final fact is unchanged,
; but every recorded confirmation has a distinct predecessor.
(= (confirm $g $n)
   (if (== $n 0) Checked
     (let (Committed ((Pulse))) (commit $g (propose $g))
       (confirm $g (- $n 1)))))

(= (acts $room $n)
   (let* (($g (world:grant $room (quote (Rule (take (Pulse)) (Pulse)))))
          ((Result $ok $cost) (measure (work:live (confirm $g $n))))
          ($facts (world:facts $room))
          ($usage (world:history $room usage))
          ($h (world:history $room)))
     (case $h
       ((not-recording (Run $ok $facts $cost $usage Off))
        ($graph (let $last (- (size-atom $graph) 1)
          (Run $ok $facts $cost $usage
            (Events $last (Ancestors (size-atom (history:past $graph $last)))))))))))

(= (transactions $n)
   (let* (($facts (quote ((Pulse))))
          ($plain (world:new $facts))
          ($recorded (world:recorded $facts)))
     (Transactions $n (acts $plain $n) (acts $recorded $n))))

!(case (system:args)
  ((() (observe both 8))
   (($arg $mode) (let $n (str:string->number (str:concat $arg ""))
     (if (and (numerals:integer? $n) (>= $n 0))
       (case $mode
         ((plain (observe plain $n)) (both (observe both $n))
          (actions (transactions $n)) ($other (Usage size plain both actions))))
       InvalidSize)))
    ($other (Usage size plain both actions))))
