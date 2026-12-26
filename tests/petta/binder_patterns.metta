; The binder of a map, a filter and a fold is a pattern, as a let's is: a variable
; takes the element, an expression takes it apart, and a variable that already has
; a value is that value. Over an element that does not match, a map and a fold
; have no answer, and a filter omits the element.
!(collapse (map-atom ((a 1) (b 2)) ($k $v) ($v $k)))
!(collapse (map-atom ((a 1) (b 2) 3) ($k $v) ($v $k)))
!(collapse (map-atom ((a 1) (a 2)) (a $v) $v))
!(collapse (map-atom ((a 1) (b 2)) (a $v) $v))
!(collapse (map-atom ((1) (2 3)) (cons $h $t) ($h $t)))
!(collapse (map-atom (1 1) 1 x))
!(collapse (map-atom (1 2) 1 x))
!(collapse (filter-atom ((a 1) (b 2) 3) ($k $v) (> $v 1)))
!(collapse (filter-atom (1 2 1) 1 True))
!(collapse (foldl-atom ((a 1) (b 2)) 0 $sum ($k $v) (+ $sum $v)))
!(collapse (foldl-atom ((a 1) (b 2)) (0 0) ($sum $last) ($k $v) ((+ $sum $v) $k)))
!(collapse (foldl-atom ((a 1) 2) 0 $sum ($k $v) (+ $sum $v)))

; A variable that has a value, around the form and as a parameter.
!(collapse (let $m 2 (map-atom (2 2) $m (got $m))))
!(collapse (let $m 2 (map-atom (1 2) $m (got $m))))
!(collapse (let $m 2 (filter-atom (1 2 2) $m True)))
!(collapse (let $m 5 (filter-atom (1 2) $m True)))
!(collapse (let $m 2 (foldl-atom (2 2) 0 $sum $m (+ $sum $m))))
!(collapse (let $m 2 (foldl-atom (1 2) 0 $sum $m (+ $sum $m))))
!(collapse (let $m 2 (map-atom () $m (got $m))))
!(collapse (let $k a (map-atom ((a 1) (a 2)) ($k $v) $v)))
!(collapse (let $k a (filter-atom ((a 1) (b 2)) ($k $v) True)))
(= (values-at $k $pairs) (map-atom $pairs ($k $v) $v))
(= (pairs-at $k $pairs) (filter-atom $pairs ($k $v) True))
!(collapse (values-at a ((a 1) (a 2))))
!(collapse (values-at a ((a 1) (b 2))))
!(collapse (pairs-at b ((a 1) (b 2))))
; Its value is no pattern that would be run, whatever it spells.
(= (inc $n) (+ $n 1))
(= (same-as $m $list) (filter-atom $list $m True))
!(collapse (same-as (cons inc (1)) ((cons inc (1)) 2 (cons inc (2)))))

; The accumulator and the element under one name are one value.
!(collapse (foldl-atom (4 4) 4 $x $x $x))
!(collapse (foldl-atom (4 1) 4 $x $x $x))
!(collapse (foldl-atom () 4 $x $x $x))

; A binder's variables are new for each element, and the form leaves them open.
!(collapse (let $list (map-atom ((a 1) (b 2)) ($k $v) $v) ($list (is-var $k))))
!(collapse (let $list (map-atom (1 2) $m (got $m)) ($list (is-var $m))))
