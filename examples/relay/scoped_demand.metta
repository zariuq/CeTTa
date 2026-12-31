!(import! &self relay (with-demand twice))

; This client has no policy of its own.
(= (report $use)
   (($use (quote (amb red blue))) twice))
!(with-demand name report)
!(with-demand need report)
!(with-demand eager report)

; An inner request refers to the same branch-local choice.
(= (local $use)
   (($use (quote (amb 1 2))) (fn sample
     (($use (quote (+ (sample ()) 2))) (fn plus-two
       (Pair (sample ()) (plus-two ())))))))
!(with-demand need local)
!(with-demand name local)

; Choose one default for a group of clients and override it locally.
(= (unused $use) (($use (quote (amb red blue))) (fn sample (quote held))))
(= (section $use) (Summary (unused $use) (with-demand eager unused)))
!(with-demand need section)
!(with-demand need (fn use
   ((use (quote (quote (+ 1 2)))) twice)))

; An unused failing operand separates eager and delayed evaluation.
(= (skip $use) (($use (quote (fail))) (fn sample held)))
!(count (reify (with-demand eager skip)))
!(count (reify (with-demand need skip)))
!(count (reify (with-demand name skip)))

; The returned pairs agree. Count the writes to distinguish one
; evaluation from two. The second count includes the earlier write.
(= (report-write $use)
   (($use (quote (let $_ (add-atom &self Touched) red))) twice))
!(with-demand need report-write)
!(count (reify (match &self Touched yes)))
!(with-demand name report-write)
!(count (reify (match &self Touched yes)))

; Ask for another draw explicitly inside the sharing policy.
(= (resample $use)
   (let $p (quote (amb red blue))
     (($use $p) (fn sample (Pair (sample ()) (run $p))))))
!(with-demand need resample)

; In a fresh Space, count writes at entry to the very same client.
(= (when-read $use)
   (let $s (new-space)
     (($use (quote (let $_ (add-atom $s observed) 7)))
       (fn sample
         (let $n (count (reify (match $s observed yes))) (AtEntry $n (sample ())))))))
!(with-demand eager when-read)
!(with-demand need when-read)
!(with-demand name when-read)
