; A quoted name of a function calls it, and an error of the call ends the run as one of a written call does.
(= (add $x $y) (+ $x $y))
!((quote add) 1 2)
!(println! before)
!((quote add) 1 word)
!(println! unreached)
