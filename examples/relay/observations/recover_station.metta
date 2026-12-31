!(include "live_stations.metta")

; The installation owner records the intended change before a worker
; touches the station. A replacement reads the surviving equation.
; It may finish a missing write but never overwrite an unexpected one.
(= (stage-of $s) (match $s (= (stage twice) $op) $op))
(= (installed $s)
   (answers:values (reify (stage-of $s))))

(= (write-stage $s $from $to)
   (let $found (installed $s)
     (case $found
       ((() (let $_ (add-atom $s (= (stage twice) $to)) Filled))
        (($x)
         (if (== $x $to) Present
           (if (== $x $from)
             (let* (($_gone (remove-atom $s (quote (= (stage twice) $from))))
                    ($_new (add-atom $s (= (stage twice) $to))))
               Replaced)
             Conflict)))
        ($other Conflict)))))

; There is only one trusted issuer. Each generation guards at most
; one worker, including every alias of a transferred job.
(= (writer $hall $s $from $to $generation)
   (let* (($g (world:grant $hall (quote (Rule (read (Writing $from $to $generation)) (,)))))
          ($ticket (propose $g))
          ($worker (work:live (write-stage $s $from $to))))
     (case (work:watch $worker $g $ticket)
       ((watching (Worker $worker))
        ($why (let $_ (work:cancel $worker) (Denied $why)))))))

; Use a fresh world and station per cut. An old prediction ticket
; would consume Slot if the editor failed to invalidate it.
(= (recover $fuel)
   (let* (($s (station))
          ($hall (world:new (quote ((Using twice) (Slot)))))
          ($send (world:grant $hall (quote (Rule (, (take (Slot)) (read (Using twice))) (Old)))))
          ($offer (propose $send))
          (Committed (switch-phase $hall (Using twice) (Writing twice step 0)))
          ((Worker $j) (writer $hall $s twice step 0))
          ($_initial (take $j 1 $fuel))
          ($old (work:transfer $j))
          (moved (take $j 1 8000))
          ($left (installed $s))
          (Committed (switch-phase $hall (Writing twice step 0) (Writing twice step 1)))
          ($stopped (take $old 1 8000))
          ($wrong (writer $hall $s twice step 0))
          ((Worker $k) (writer $hall $s twice step 1))
          ((Page ($action) complete) (take $k 1 8000))
          ((step) (installed $s))
          (Committed (switch-phase $hall (Writing twice step 1) (Using step)))
          ($late (commit $send $offer))
          ($_a (work:cancel $old))
          ($_b (work:cancel $k)))
     (Recovery $left $action $stopped $wrong $late (world:facts $hall))))

!(recover 0)
!(recover 59)
!(recover 8000)

; An unexpected installation is a conflict. Leave it intact.
!(bind! &unexpected (station))
!(add-atom &unexpected (= (stage twice) other))
!(write-stage &unexpected twice step)
!(size-atom (installed &unexpected))
