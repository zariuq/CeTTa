; Each call waits for the next one, and at each of them a second equation is
; still to come. It gives nothing.
(= (walk $n) (if (== $n 0) 0 (+ 1 (walk (- $n 1)))))
(= (walk $n) (if (< $n 0) $n (empty)))
!(walk 600)
