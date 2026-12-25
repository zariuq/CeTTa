!(let $a kept (collapse-bind (let $x (superpose (1 2)) ($a $x))))
!(let ($a $b) (8 9) (collapse-bind (pair $a $b)))
!(let ($a ($b $c)) (1 (2 3)) (collapse-bind (pair $a $b $c)))
; case and switch show what the match has bound, too, also within another call and what the body does not use.
!(case (8 9) ((($a $b) (collapse-bind (pair $a $b)))))
!(switch (8 9) ((($a $b) (collapse-bind (pair $a $b)))))
!(let $r (case (8 9) ((($a $b) (collapse-bind (one $a))))) $r)
!(case a ((b no) ($c (collapse-bind (superpose (1 2))))))
!(case (superpose (1 2)) (($a (collapse-bind (at $a)))))
