; A bag operation consumes a single occurrence, keeping the other copies in order.
!(intersection-atom (a $x b) ($y b))
!(subtraction-atom (a b b c) (c b))
!(collapse (union (a b) (b c)))
!(collapse (intersection (superpose (a b b)) (superpose (b c))))
!(collapse (let $hit (member $x (a b b)) ($x $hit)))
!(=alpha (alpha-unique-atom ((p $x $x) (p $y $y) (p $x $y))) ((p $a $a) (p $a $b)))
