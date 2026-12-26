; The function is known where the call is written, so its error ends the run.
(= (add $x $y) (+ $x $y))
(first 1)
!(println! before)
!((let* (($x 1)) (add $x)) word)
!(println! unreached)
