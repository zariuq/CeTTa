; The policy is a function of the attempt, not a cached choice.
; Only the completed reading is shared. Retry here is an explicit
; application reply: a VM error is not silently retried.
(= (try-sensor $act $n)
    (case ($act $n)
       ((Retry (try-sensor $act (+ $n 1)))
        ((Report $v) (Reading $n $v)))))
(= (observe-twice $act)
    (delay $cell (try-sensor $act 0)
        (Pair (force $cell) (force $cell))))
(= (threshold $k)
    (fn n (if (< n $k) Retry (Report 23))))
(= (uncertain $n) (amb Retry (Report 23)))
(= (patient $n) Retry)
(= (two-ways $n) (if (== $n 0) (amb Retry (Report 23)) (Report 23)))

; One sensor used twice, then two separately allocated sensors.
!(observe-twice two-ways)
!(delay $a (try-sensor two-ways 0)
     (delay $b (try-sensor two-ways 0)
       (Pair (force $a) (force $b))))

; A live search over all finite retry lengths.
!(let* (($h (search (observe-twice uncertain)))
        ($a (take $h 3 3000)))
   (Series $a (take $h 2 3000)))

; Even though every finite threshold finishes, there is no shared
; deadline. The limiting policy below has no successful observation.
!(let* (($h (search (observe-twice patient)))
        ($cut (take $h 1 200)))
    (Limit $cut (work:cancel $h)))

; Two hypotheses printed the same answer but assigned different values
; to the trial. A third arm has a pending measurement. A tell must reach
; both the already stored alternatives and the sleeping sensor.
!(let* (($h (search (count (collapse (amb
           (chain (unify $trial 1) $_ yes)
           (chain (unify $trial 2) $_ yes)
           (observe-twice (threshold $limit)))))))
        ($a (take $h 8))
        ($b (work:refine $h (quote (($trial 1)))))
        ($c (work:refine $h (quote (($limit 3))))))
   (StillPossible $a $b $c (take $h 8)))
