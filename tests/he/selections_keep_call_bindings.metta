; The operations that take a stream apart: what let binds around them holds
; outside, what their stream binds only where one answer of it is chosen.
(fact a)
(= (same $x) $x)
(= (none $x) (empty))

!(collapse (pair $v (let $v c (once (superpose (d d))))))
!(collapse (pair (get-metatype $v) (once (same d))))
!(collapse (pair (case (let $v c (once (none d))) ((Empty no) ($r $r))) (get-metatype $v)))
!(collapse (pair (once (let $v (superpose (c c)) d)) $v))
!(collapse (pair $v (let $v c (once (match &self (fact $x) $x)))))

!(collapse (pair $v (let $v c (select 1 (superpose (d d))))))
!(collapse (pair $v (let $v c (select 2 (superpose (d d d))))))
!(collapse (pair (get-metatype $v) (select 2 (same d))))
!(collapse (pair (let $v c (select 2 (let $w d $w))) (get-metatype $w)))

!(collapse (pair $v (let $v c (collect (superpose (d e))))))
!(collapse (pair (get-metatype $v) (collect (superpose (d e)))))
!(collapse (pair (let $v c (collect (let $w d $w))) (get-metatype $w)))

!(collapse (pair $v (let $v c (fold (superpose (1 2)) 0 $q $r (+ $q $r)))))
!(collapse (pair $v (let $v c (reduce (superpose (1 2)) 0 $q $r (+ $q $r)))))
!(collapse (pair (get-metatype $v) (fold (superpose (1 2)) 0 $q $r (+ $q $r))))
!(collapse (pair (case (let $v c (let 4 (fold (superpose (1 2)) 0 $q $r (+ $q $r)) $v)) ((Empty no) ($r $r))) (get-metatype $v)))
!(collapse (pair $v (let $v c (fold-by-key (superpose (1 2)) 0 $q $r key (+ $q $r)))))
!(collapse (pair $v (let $v c (foldl-atom-in-space (1 2) 0 $q $r (+ $q $r) &self))))
