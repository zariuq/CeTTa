; A reader knows only the diagonal F(x,x). A projection or a constant
; could explain it. Two reads have four possible pairs of witnesses.
(f (fn i i))
(f (fn i a))

(= (first-projection)
   (unify (fn x (fn y (ctx $k x y))) (fn i (fn j i)) $k bad))
(= (constant-a)
   (unify (fn x (fn y (ctx $k x y))) (fn i (fn j a)) $k bad))

!(let* (($p (first-projection))
        ($c (constant-a))
        ($h (search (match &self (, (f (fn t (ctx $F t t)))
                                    (f (fn u (ctx $G u u))))
                           (Answer (ctx $F left right) (ctx $G left right)))))
        ($start (take $h 8))
        ($one (work:refine $h (quote (($F $p)))))
        ($waiting (take $h 8))
        ($open (work:obligations $h))
        ($two (work:refine $h (quote (($G $c))))))
   (Report $start $one $waiting $open $two (take $h 8)))

; In a single step, the same choices leave just one of the four.
!(let* (($p (first-projection))
        ($c (constant-a))
        ($h (search (match &self (, (f (fn t (ctx $F t t)))
                                    (f (fn u (ctx $G u u))))
                           (Answer (ctx $F left right) (ctx $G left right)))))
        ($_ (take $h 8))
        ($both (work:refine $h (quote (($G $c) ($F $p))))))
   (Report $both (take $h 8)))

; Supplying tomorrow's input doesn't wake today's reader.
!(let* (($h (search (Pair (+ $x 1) (+ $y 1))))
        ($_ (take $h 8))
        ($later (work:refine $h (quote (($y 1)))))
        ($now (work:refine $h (quote (($x 2))))))
   (Report $later $now (take $h 8)))
