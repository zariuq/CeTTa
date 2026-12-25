; A rule tries its choices one after another, and what others change in between is not lost:
; it takes an odd number whose successor is not there.  2 goes while the rule is still busy
; with 3, after it has tried 1.  It has not fired then, and looks again.
!(import! &self waiting)
!(import! &self io)

(= (fib $n) (if (< $n 2) $n (+ (fib (- $n 1)) (fib (- $n 2)))))
(= (next $x) (let $_ (if (== $x 3) (fib 32) 0) (+ $x 1)))
!(bind! &q (new-space))
!(superpose ((add-atom &q (odd 1)) (add-atom &q (odd 3)) (add-atom &q (n 2)) (add-atom &q (n 4))))
!(par (await (transform &q (, (read (go)) (take (odd $x)) (let $y (next $x)) (absent (n $y))) (println! (fired $x))))
      (let $_ (io:sleep 150) (remove-atom &q (n 2)))
      (add-atom &q (go)))
!(println! (left (msort (collapse (get-atoms &q)))))
