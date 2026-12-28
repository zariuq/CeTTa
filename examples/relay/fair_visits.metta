; Fair round-robin scheduler over retained Relay searches with mixed behaviors:
;   loop    : never-answering search -> (Page () paused) (silent/paused, NOT complete)
;   empty   : empty search (amb)     -> (Page () complete) (contrasted directly with paused)
;   stream  : infinite stream 0,1,2..-> (Page (n) more), emits duplicate answer 2
;   quick   : finite (amb 7 2)       -> emits 7 then duplicate answer 2, completes
;   blocked : suspended (+ $x 1)     -> parks waiting, wakes on late input, emits duplicate 2
; Uses bounded (take h cap fuel), 1 turn per active job (Fair 2-list FIFO vs Greedy head),
; retires complete/faulted/cancelled jobs, and shows cancellation + late input never lose answers.

!(import! &self rotation)

(= (spin) (amb (amb) (spin)))
(= (from $n) (amb $n (from (+ $n 1))))
(= (mk-blocked $id $k)
   (let $h (search (+ $x $k)) (Job $id $h (Some (fn v (work:input $h $x v))))))
(= (mk-worker $i) (let $v (+ 100 $i) (Job (W $i) (search (amb $v 2)) None)))

(= (mk-main-jobs)
   (let* (($jl (Job loop    (search (spin))    None))
          ($je (Job empty   (search (amb))     None))
          ($js (Job stream  (search (from 0))  None))
          ($jq (Job quick   (search (amb 7 2)) None))
          ($jb (mk-blocked blocked 1)))
     (cons-atom $jl (cons-atom $je (cons-atom $js (cons-atom $jq (cons-atom $jb ())))))))

(= (main-events) (quote ((Evt 5 (Cancel loop)) (Evt 7 (Wake blocked 1)) (Evt 10 (Wake blocked 99)))))
(= (mk-workers $i $k) (if (== $i $k) () (cons-atom (mk-worker $i) (mk-workers (+ $i 1) $k))))

(= (run-width $k $cap $fuel)
   (let* (($w (+ 3 $k))
          ($jobs (cons-atom (Job loop (search (spin)) None)
                   (cons-atom (Job stream (search (from 0)) None)
                     (cons-atom (mk-blocked blocked 1) (mk-workers 0 $k)))))
          ($evts (let $at $w (quote ((Evt $at (Wake blocked 1)))))))
     (rotation:run Fair $cap $fuel (* 3 $w) $evts $jobs)))

; --- SUMMARY ---
!(FairVisits
   (FairMain   (rotation:run Fair   1 40 12 (main-events) (mk-main-jobs)))
   (GreedyMain (rotation:run Greedy 1 40 12 (main-events) (mk-main-jobs)))
   (Width4     (run-width 1 1 40)))
