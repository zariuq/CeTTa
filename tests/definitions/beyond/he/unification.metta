; Two atoms are made equal both ways, and no value is a part of itself.
!(unify (a $x $y) (a $y 1) ($x $y) no)
!(unify ($x 1) $x yes no)
!(unify (a 1) (a 2) yes no)
!(let ($x $x) (1 $y) ($x $y))
!(let* (((p $x) (p 1)) ($y (+ $x 1))) ($x $y))
