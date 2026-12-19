; a variable is new at each call; programs that cannot tell
(= (f $x) (collapse (match &self (a $m) $m)))
(a 1)
(a 2)
!(f 0)
!(test (pair $x $y $x) (pair $a $b $a))
!(let $l (collapse (g $x)) (size-atom $l))
