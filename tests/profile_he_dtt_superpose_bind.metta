!(let $c (collapse-bind (superpose (a b))) (superpose-bind $c))
!(collapse (superpose-bind ((a))))
!(collapse (superpose-bind (1 2)))
!(collapse (superpose-bind ((a ()))))
