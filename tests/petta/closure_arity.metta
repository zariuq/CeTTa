; The recursive call passes the same closure to a different arity.
; Both answers and the effect of the shorter relation must survive.
(= (offset $k $x) (+ $k $x))
(= (shorten $fn $x $y) ($fn $x))
(= (shorten $fn $x $y) (shorten $fn (+ $x $y)))
(= (shorten $fn $x) (let $_ (add-atom &self (hit $x)) (* 10 ($fn $x))))
!(collapse (shorten (offset 1) 2 3))
!(collapse (match &self (hit $x) (hit $x)))

; A longer relation can take a closure as well, including one with two holes.
(= (offsets $k $m $x) (+ $k (+ $m $x)))
(= (extend $fn $x) ($fn $x))
(= (extend $fn $x) (extend $fn $x 10))
(= (extend $fn $x $y) (+ ($fn $x) $y))
!(collapse (extend (offset 1) 5))
!(collapse (extend (offsets 1 4) 5))
