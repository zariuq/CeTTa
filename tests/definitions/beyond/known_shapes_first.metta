; What is known of a value is compared with what is expected of it before any call runs.
(= (up $n) (up (+ $n 1)))
(= (made) (pair (get-state no-such-cell) 1))
(= (three $x) (p 1 $x))
!(collapse (let (p $x) (pair (up 1) 2) $x))
!(collapse (let (p $u $u) (let $x (superpose (1 2)) (pair (up 1) $x)) $u))
!(collapse (let (p 1) (made) yes))
!(collapse (let (p 2 $x) (three 5) $x))
!(let (p 1 $x) (three 5) $x)
