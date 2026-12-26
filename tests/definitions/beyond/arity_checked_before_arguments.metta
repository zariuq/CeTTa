; Over-arity on a written call ends the run before its arguments are evaluated.
(= (f1 a) 1)
!(println! before)
!(f1 (empty) 2)
!(println! unreached)
