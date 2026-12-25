; An uncaught error raised in a hyperpose branch aborts evaluation before
; subsequent top-level expressions run.
(= (bad $x) (+ $x a))
!(hyperpose (1 (bad 2) 3))
!(println! after)
