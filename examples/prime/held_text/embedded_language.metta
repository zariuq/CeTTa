; A small expression language: functions build its terms, and an interpreter
; the program writes takes the held terms apart and runs them.
(= (lit $n) (Lit $n))
(= (add $a $b) (Add $a $b))
(= (mul $a $b) (Mul $a $b))
(: interp (-> Atom Number))
(= (interp (Lit $n)) $n)
(= (interp (Add $a $b)) (+ (interp $a) (interp $b)))
(= (interp (Mul $a $b)) (* (interp $a) (interp $b)))
(= (program) (add (lit 1) (mul (lit 2) (lit 3))))
!(program)
!(let $p (program) (interp $p))
!(interp (Add (Lit 4) (Lit 5)))
