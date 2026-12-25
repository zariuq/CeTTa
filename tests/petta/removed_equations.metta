; A function is a head with equations.  When the last of them is removed, a
; call of it is data from then on: in equations that were read before, in a
; call whose arguments remove it, and for a function that is passed on by
; name.  Beside each function that loses its only equation stands one that
; keeps another.

; A call that waits for its argument, in an equation already used.
(= (one $x) 1)
(= (two $x) 1)
(= (two $x) 2)
(= (call-one $x) (one (superpose (1 2))))
(= (call-two $x) (two (superpose (1 2))))
!(call-one $z)
!(call-two $z)
!(remove-atom &self (= (one $x) 1))
!(remove-atom &self (= (two $x) 1))
!(call-one $z)
!(call-two $z)

; The same in the other places where a body calls.
(= (three $x $y) 1)
(= (four $x $y) 1)
(= (four $x $y) 2)
(= (wrap-three $x) (got (three (+ 1 1) $x)))
(= (wrap-four $x) (got (four (+ 1 1) $x)))
(= (case-three $x) (case (three (+ 1 1) $x) (($a (answer $a)))))
(= (case-four $x) (case (four (+ 1 1) $x) (($a (answer $a)))))
(= (loop-three $x $n) (if (== $n 0) (three (+ 1 1) $x) (loop-three $x (- $n 1))))
(= (loop-four $x $n) (if (== $n 0) (four (+ 1 1) $x) (loop-four $x (- $n 1))))
!(remove-atom &self (= (three $x $y) 1))
!(remove-atom &self (= (four $x $y) 1))
!(wrap-three 7)
!(wrap-four 7)
!(case-three 7)
!(case-four 7)
!(loop-three 7 5)
!(loop-four 7 5)
!(collapse (loop-three $z 5))

; The argument of the call removes the equation.
(= (late $x) 1)
(= (half $x) 1)
(= (half $x) 2)
(= (lose-late) (let $_ (remove-atom &self (= (late $x) 1)) 5))
(= (lose-half) (let $_ (remove-atom &self (= (half $x) 1)) 5))
!(late 6)
!(late (lose-late))
!(late 6)
!(half (lose-half))
!(half 6)

; The body removes it before it calls, or between two calls.
(= (early $x) 1)
(= (call-early) (let $a (early 5) (let $_ (remove-atom &self (= (early $x) 1)) (got $a (early 5)))))
(= (rest $x) 1)
(= (rest $x) 2)
(= (call-rest) (let $_ (remove-atom &self (= (rest $x) 1)) (got (rest 5))))
!(call-early)
!(call-early)
!(call-rest)

; A function handed on by name.
(= (named $x) 1)
(= (other $x) 1)
(= (other $x) 2)
(= (over $l $f) (map-atom $l $f))
(= (apply-late $f) ($f (let $_ (remove-atom &self (= (named $x) 1)) 5)))
!(over (1 2) named)
!(apply-late named)
!(over (1 2) named)
!(remove-atom &self (= (other $x) 2))
!(over (1 2) other)

; An equation that is added makes the head a function.
(= (gain) (let $_ (add-atom &self (= (fresh $x) (new $x))) 5))
!(fresh 6)
!(gain)
!(fresh 6)
