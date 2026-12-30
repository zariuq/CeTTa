; In two calls each value moves to the other position and back, gaining five.
; The even and odd stops should return 500004 and 500016, respectively.

(= (advance $n $left $right)
   (if (<= $n 0)
       $left
       (advance (- $n 1) (+ $right 9) (- $left 4))))

!(advance 200000 4 7)
!(advance 200001 4 7)
