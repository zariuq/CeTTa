; A question of a transform rewrites a long atom, once for every twenty of (argv 1).
; The transform looks at each atom that the question changes, and keeps none of them, so
; the program's live data stays the same.
!(import! &self (library lib_transform))
!(bind! &st (new-space))
!(add-atom &st (row 1))
(= (state-of $n)
   (quote (S "state" (C $n "of" "the" "rounds" (a (long (tuple $n)) (of 5 parts)) (that is (read (whole $n))))
             (1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32)
             (a (b (c (d (e (f (g (h (i (j (k (l (m (n (o (p $n)))))))))))))))))))
(= (rewrite $n)
   (let* (((quote $old) (state-of (+ $n 20))) ((quote $new) (state-of $n)) ($_ (remove-atom &st $old)))
     (add-atom &st $new)))
(= (turn $n) (once (transform &st (, (row 1) (let $_ (rewrite $n))) (1))))
(= (loop $n) (if (<= $n 0) done (let (1) (turn $n) (loop (- $n 20)))))
!(loop (argv 1))
!(get-atoms &st)
