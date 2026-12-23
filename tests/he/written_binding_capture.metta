!(let $a kept (collapse-bind (let $x (superpose (1 2)) ($a $x))))
!(let ($a $b) (8 9) (collapse-bind (pair $a $b)))
!(let ($a ($b $c)) (1 (2 3)) (collapse-bind (pair $a $b $c)))
