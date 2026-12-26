; Alpha equivalence checks structural identity up to renaming of variables.
!(=alpha (pair $x $y $x) (pair $a $b $a))
!(=alpha (pair $x $y $x) (pair $a $b $b))
!(=alpha (pair $x $x) (pair 1 1))
!(=alpha (pair $x $y) (pair $z $z))
!(=alpha (pair 1 (2 3)) (pair 1 (2 3)))
!(=alpha (pair 1 2) (pair 1 3))
