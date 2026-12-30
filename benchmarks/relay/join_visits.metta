; One expansion of two postings. All possible pairs fail the guard.
; Count the work at a cut and compare the final trace with the same
; program run as one visit. Supply a width and a number of probes.
!(import! &self system)
!(import! &self str)

(= (document $n)
   (let $body (foldl-atom (range-atom 0 $n) "(step one)" $s $i
                 (str:concat $s (format-args " (L {}) (R {})" ($i $i))))
     (str:concat $body " (transform join (read (L $x) (R $y)) (check (< (+ $x $y) 0)) (make (bad)))")))

(= (measure $text $limit)
   (let* (($job (transform:frontier $text 1000000 Probes))
          ($start (system:monotonic-ns))
          ($first (take $job 1 $limit))
          ($cut (work:view $job))
          ($pause (system:monotonic-ns))
          ((Page ($trace) complete)
            (if (== $first (quote (Page () paused))) (take $job 1) $first))
          ($end (work:view $job))
          ($finish (system:monotonic-ns))
          ($_release (work:cancel $job))
          ($once (transform:frontier $text 1000000 Outcomes))
          ($again (system:monotonic-ns))
          ((Page ($reference) complete) (take $once 1 1))
          ($last (system:monotonic-ns))
          ($_close (work:cancel $once)))
     (Visits $cut $end (Same (=alpha $trace $reference))
             (ElapsedNs (First (- $pause $start)) (Rest (- $finish $pause))
                        (Whole (- $last $again))))))

!(case (system:args)
   ((($n $limit) (measure (document (str:string->number (str:concat $n "")))
                          (str:string->number (str:concat $limit ""))))
    ($other (Usage width visits))))
