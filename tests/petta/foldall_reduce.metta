;; PeTTa's foldall calls its step through reduce for every value the
;; generator yields, as (step value state).  A step with several answers
;; leaves the last as the state; a step with none, or one that raises,
;; leaves the state as it was; an error in the generator ends it.

(atom 1)
(atom 2)
(edge a b)
(edge b c)
(edge b d)
(n p)
(n q)
(= (bump $v $s) (+ $v 1))
(= (explode $x) (superpose 1 2))
(= (amb $v $s) (+ $v 1))
(= (amb $v $s) (+ $v 2))
(= (literal-alt $v $s) (+ $v $s))
(= (literal-alt 1 $s) 99)
(= (pick $v $s) (if (> $v 1) $v (empty)))
(= (minus $v $s) (- $s $v))

!(foldall minus (match &self (atom $x) $x) 10)
!(foldall amb (match &self (atom $x) $x) 0)
!(foldall literal-alt (match &self (atom $x) 1) 0)
!(foldall pick (match &self (atom $x) $x) 0)
!(foldall % (match &self (edge $x $y) 4) 23)
!(foldall bump (match &self (n $x) (explode $x)) 0)
!(foldall + (superpose (1 2 3)) 0)
!(foldall minus (empty) 5)

; An answer reaches the step as the generator gave it: a step that counts
; counts every answer, calls among them included, as SWI's foldall/4 does.
(stored (no-answer))
(stored (no-answer))
(stored 5)
(stored (two-answers))
(= (no-answer) (empty))
(= (two-answers) 1)
(= (two-answers) 2)
(= (count-step $v $s) (+ $s 1))
!(foldall count-step (match &self (stored $e) $e) 0)
