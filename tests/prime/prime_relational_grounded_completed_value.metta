; Prime relational machine must mark CETTA_CALL_RESULT_COMPLETED_VALUE results
; from grounded sequence constructors as completed Data so callers do not
; re-evaluate the constructed expression.
(seed k 2)
(= (boom boom) 10)
(= (rel-boom $k) (match &self (seed $k $n) (repeat-atom $n boom)))
(= (rel-boom-direct $k) (match &self (seed $k $n) (+ (repeat-atom $n boom) 1)))
!(let $x (rel-boom k) (+ $x 1))
!(+ (rel-boom k) 1)
!(rel-boom-direct k)
