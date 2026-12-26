; A function that waits for inputs is printed like a list and is none.
(= (add $x $y) (+ $x $y))
!(add 1)
!(size-atom (add 1))
!(car-atom (add 1))
!(let $f (add 1) (== $f (add 1)))
!(let $f (add 1) (== $f (add 2)))
!(let (partial $f $a) (add 1) $f)
!(let $f (add 1) (collapse ($f 2)))
