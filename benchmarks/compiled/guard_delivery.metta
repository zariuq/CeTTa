; A truth value produced by operations and a truth value returned through
; two different formal positions. The results are 100003 and 100007.
(= (select-input $x $y) $y)
(= (forward-test $y) (select-input False $y))
(= (from-ops $n $a)
   (if (and (> $n 0) (not (< $a 0)))
       (from-ops (- $n 1) (+ $a 1)) $a))
(= (from-call $n $a)
   (if (forward-test (<= $n 0)) $a
       (from-call (- $n 1) (+ $a 1))))

!(from-ops 100000 3)
!(from-call 100000 7)
