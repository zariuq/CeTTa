; In HE and Relay the parameter names a function. Repeated applications
; can share its definition while that definition and the name stay fixed.
(= (rise $x) (+ $x 2))
(= (fall $x) (- $x 3))
(= (twice $f $x) ($f ($f $x)))
(= (iterate $f $n $x)
   (if (== $n 0) $x (iterate $f (- $n 1) (twice $f $x))))

!(iterate rise 123 10)
!(iterate fall 123 10)
!(iterate unknown 1 4)

; Here the two functions exchange places at each step.
(= (alternate $f $g $n $x)
   (if (== $n 0) $x (alternate $g $f (- $n 1) ($f $x))))
!(alternate rise fall 41 1)

; The next call observes each change. Without an equation, the application
; stays an expression.
!(iterate rise 25 0)
!(remove-atom &self (= (rise $x) (+ $x 2)))
!(iterate rise 1 2)
!(add-atom &self (= (rise $x) (* $x 2)))
!(iterate rise 2 3)
