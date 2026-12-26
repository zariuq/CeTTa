; Terms 200,000 levels deep in a PathMap space and in a MORK space: added, found, compared with a
; fresh copy, matched below their top, listed, and taken away again.
!(include mork)
(= (build $n $acc) (if (== $n 0) $acc (build (- $n 1) (s $acc))))
(= (deep) (build 200000 z))

!(bind! &p (new-space pathmap))
!(let $t (deep) (add-atom &p (d $t)))
!(let $t (deep) (match &p (d $x) (== $x $t)))
!(match &p (d (s (s $x))) found)
!(let $t (deep) (add-atom &p (open $y $t $y)))
!(let $t (deep) (match &p (open 1 $x $y) (if (== $x $t) $y different)))
!(let $t (deep) (remove-atom &p (d $t)))
!(collapse (match &p (d $x) found))

!(bind! &m (mork:new-space))
!(let $t (deep) (mork:add-atom &m (d $t)))
!(let $t (deep) (assertEqualToResult (mork:get-atoms &m) ((d $t))))
!(let $t (deep) (mork:remove-atom &m (d $t)))
!(mork:size &m)
