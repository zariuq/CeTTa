; A word is decided when it is reached: what the program has made a function by then is called, and a function that has
; lost its rewrites is a word again.
!(let $u (add-atom &self (= (late $x) (called $x))) (late 1))
(= (body) (let $u (add-atom &self (= (in-body $x) (called $x))) (in-body 2)))
!(body)
!(let $u (add-atom &self (= (nested $x) (called $x))) (r (nested (late 3)) (unknown (nested 4))))
!((let $u (add-atom &self (= (beside $x) (called $x))) word) (beside 5))
(= (gone $x) (was $x))
!(gone 6)
!(let $u (remove-atom &self (= (gone $x) (was $x))) (gone 6))
!(let $f gone ($f 7))
(= (lost $x) (was $x))
(drop (lost $x) (was $x))
!(let $u (match &self (drop $a $b) (remove-atom &self (= $a $b))) (lost 8))
