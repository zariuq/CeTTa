; Keep a result now and inspect the computation still behind it.
(= (fire) surprise)
!(let* (($h (search (superpose ((+ 1 (let 3 (+ $x 1) $x)) 42))))
        ($a (take $h 8)) ($b (work:obligations $h))
        ($r (work:input $h $x 2)))
   (Report $a $b $r (take $h 8)))

; The same syntax as the procedure above, but held as data.
!(let* (($h (search (let $name (quote (fire))
                       (let $n (+ $x 1) (Pair $n $name (fire))))))
        ($a (take $h 8)) ($b (work:obligations $h))
        ($r (work:input $h $x 2)))
   (Report $a $b $r (take $h 8)))

; A diagonal observation does not determine the projection.
(f (fn i i))
!(let* (($p (unify (fn x (fn y (ctx $k x y))) (fn i (fn j i)) $k bad))
        ($h (search (Pair left (match &self (f (fn t (ctx $F t t))) (ctx $F left right)) done)))
        ($a (take $h 8)) ($b (work:obligations $h)) ($r (work:refine $h (quote (($F $p))))))
    (Report $a $b $r (take $h 8)))

; One coin per branch. The pending store and the second force
; refer to the same local name. Neither page mixes their answers.
!(let* (($h (search (delay $d (amb (+ $x 1) 7)
                              (Pair (force $d) (force $d)))))
        ($a (take $h 8)) ($b (work:obligations $h))
        ($r (work:input $h $x 2)))
   (Report $a $b $r (take $h 8)))
