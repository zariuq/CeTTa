; The callee writes its result into a fresh binding before the next turn.
; The two results are 700003 and 42 in HE, PeTTa and Relay.

(= (gap $x) (+ $x 7))
(= (iter $n $a)
   (if (<= $n 0) $a
       (let $b (gap $a)
           (iter (- $n 1) $b))))

!(iter 100000 3)
!(iter 0 42)
