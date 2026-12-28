; Each order gets the next number.
;
; To number an order means to read the counter and to set it.  A firing is one step: nobody
; else comes between the two, and that it sets the counter itself doesn't make what it has
; read before untrue.  So no number is given twice and none is left out, however many
; orders come at once.
;
; Proved for every firing that nobody disturbs in MeTTapedia: StandingAnswers/OneMoment.
!(import! &self waiting)
!(bind! &orders (new-space))
!(bind! &books (new-space))
!(bind! &next (new-state 1))

!(whenever (transform &orders (, (take (order $what))
                                 (let $n (get-state &next))
                                 (let $_ (change-state! &next (+ $n 1))))
                      (add-atom &books (number $n is $what))))

(= (send $who $n)
   (if (== $n 0) sent (let* (($a (add-atom &orders (order (from $who $n)))) ($m (- $n 1))) (send $who $m))))
(= (times $n)
   (let $all (collapse (match &books (number $n is $what) $what)) (size-atom $all)))
; How many of the numbers from $n to $to have been given once.
(= (given-once $n $to $found)
   (if (> $n $to)
       $found
       (let* (($m (+ $n 1)) ($t (times $n)) ($f (if (== $t 1) (+ $found 1) $found))) (given-once $m $to $f))))

; Three clerks send their orders at the same time.
!(par (send ann 20) (send bob 20) (send cyd 20))
!(let* (($good (given-once 1 60 0)) ($n (get-state &next)) ($left (collapse (match &orders $x $x))))
   (println! (numbers-given-once $good next-number $n orders-left $left)))
