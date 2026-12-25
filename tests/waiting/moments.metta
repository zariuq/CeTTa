; A firing now, once later, or whenever it can: what each answers, does and leaves.
!(import! &self waiting)
!(bind! &q (new-space))
!(bind! &out (new-space))

(= (show $label)
   (let* (($made (collapse (get-atoms &out))) ($out (sort-atom $made))
          ($rest (collapse (get-atoms &q))) ($left (sort-atom $rest))
          ($rules (collapse (get-atoms (waiting &q)))))
     (println! ($label made $out left $left rules (size-atom $rules)))))
(= (take-all $space) (collapse (transform $space (take $x) $x)))
(= (clear) (let* (($a (take-all &q)) ($b (take-all &out))) done))

; choose now: the first alternative that can fire answers, once; none, and there
; is no answer
(= (x-or-y) (choose (transform &q (take (x $n)) (took x $n)) (transform &q (take (y $n)) (took y $n))))
!(let $a (collapse (x-or-y)) (println! (nothing-there $a)))
!(let $a (collapse (add-atom &q (y 1))) (add-atom &q (y 2)))
!(let $a (collapse (x-or-y)) (println! (a-y-there (size-atom $a))))
!(let $a (collapse (add-atom &q (x 3))) (println! (an-x-comes (collapse (x-or-y)))))
!(let $left (collapse (get-atoms &q)) (println! (left (size-atom $left))))
!(clear)

; else: what to do now if it cannot fire now
!(let $a (else (transform &q (take (x)) one) (+ 1 2)) (println! (or-else $a)))
!(add-atom &q (x))
!(let $a (else (transform &q (take (x)) one) (println! never)) (println! (or-else $a)))
!(show nothing-waits)

; choices may be nested, and of any number
!(await (choose (choose (transform &q (take (m1 $x)) (add-atom &out (got 1 $x)))
                        (transform &q (take (m2 $x)) (add-atom &out (got 2 $x))))
                (choose (transform &q (take (m3 $x)) (add-atom &out (got 3 $x)))
                        (choose (transform &q (take (m4 $x)) (add-atom &out (got 4 $x)))))
                (transform &q (take (m5 $x)) (add-atom &out (got 5 $x)))
                (transform &q (take (m6 $x)) (add-atom &out (got 6 $x)))))
!(add-atom &q (m4 four))
!(add-atom &q (m1 one))
!(show nested)
!(clear)

; two equal rules are two rules
(= (hello) (await (transform &q (take (msg $x)) (add-atom &out (hello $x)))))
!(hello)
!(hello)
!(show two)
!(add-atom &q (msg 1))
!(show one)
!(add-atom &q (msg 2))
!(add-atom &q (msg 3))
!(show none)
!(clear)

; a rule that stays serves each job once, those that come at once too
!(add-atom &q (job 0))
!(whenever (transform &q (take (job $n)) (add-atom &out (done $n))))
!(show at-first)
!(let $n (superpose (1 2 3 4 5 6 7 8)) (add-atom &q (job $n)))
!(add-atom &q (job 9))
!(show served)

; what follows from a firing may wait again: a server that counts
(= (serve $k)
   (await (transform &q (take (order $n))
            (let $served (add-atom &out (order $k $n)) (serve (+ $k 1))))))
!(serve 1)
!(add-atom &q (order a))
!(add-atom &q (order b))
!(add-atom &q (order c))
!(show and-a-counting-one)
!(clear)

; what one firing makes, another waits for
!(await (transform &q (take (one)) (add-atom &q (two))))
!(await (transform &q (take (three)) (add-atom &out (all-three))))
!(await (transform &q (take (two)) (add-atom &q (three))))
!(add-atom &q (one))
!(show passed-on)
