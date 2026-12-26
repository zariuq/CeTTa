; A cut commits the body it is written in: the equation it stands in, or a
; lambda, or the body a mapping or a fold has for one item.  It drops the
; alternatives left since that body began, and none of whoever runs it.

; An equation: the choices before the cut, and the equations after this one.
(= (in-an-equation) (let $x (superpose (1 2 3)) (let $_ (cut) (got $x))))
(= (in-an-equation) more)
!(collapse (in-an-equation))
!(collapse (let $k (superpose (a b)) ($k (in-an-equation))))

; A lambda: its own choices, not those of the code that applies it.
(= (applied-in-place) (let $x (superpose (1 2 3)) ((|-> ($v) (let $_ (cut) (got $v))) $x)))
(= (applied-in-place) more)
!(collapse (applied-in-place))
(= (applied-by-name) (let* (($f (|-> ($v) (let $x (superpose (1 2 3)) (let $_ (cut) ($v $x))))) ($k (superpose (a b)))) ($f $k)))
(= (applied-by-name) more)
!(collapse (applied-by-name))
(= (without-arguments) (let* (($x (superpose (1 2 3))) ($f (|-> () (let $_ (cut) ok))) ($r ($f))) ($x $r)))
!(collapse (without-arguments))
(= (closes-over $left) (let* (($item (superpose (first second))) ($step (|-> ($value) (let $_ (cut) (Pair $left $value))))) ($step $item)))
!(collapse (closes-over it))

; One item of a list: the choices of its body, not those of another item.
(= (second-item) (map-atom (1 2) $x (let $y (superpose (a b)) (if (== $x 2) (let $_ (cut) ($x $y)) ($x $y)))))
(= (second-item) more)
!(collapse (second-item))
(= (first-item) (map-atom (1 2) $x (let $y (superpose (a b)) (if (== $x 1) (let $_ (cut) ($x $y)) ($x $y)))))
(= (first-item) more)
!(collapse (first-item))
(= (fold-second) (foldl-atom (1 2) 0 $acc $x (let $y (superpose (10 20)) (if (== $x 2) (let $_ (cut) (+ $acc (+ $x $y))) (+ $acc (+ $x $y))))))
(= (fold-second) more)
!(collapse (fold-second))
(= (fold-first) (foldl-atom (1 2) 0 $acc $x (let $y (superpose (10 20)) (if (== $x 1) (let $_ (cut) (+ $acc (+ $x $y))) (+ $acc (+ $x $y))))))
(= (fold-first) more)
!(collapse (fold-first))
(= (filtered) (filter-atom (1 2 3) $x (let $y (superpose (0 1)) (if (== $x 2) (let $_ (cut) (> $x $y)) (> $x $y)))))
(= (filtered) more)
!(collapse (filtered))
(= (mapped-lambda) (map-atom (1 2) (|-> ($z) (let $y (superpose (a b)) (let $_ (cut) ($z $y))))))
(= (mapped-lambda) more)
!(collapse (mapped-lambda))

; Evaluated code: its own choices, and nothing of the code that evaluates it.
; (PeTTa on SWI-Prolog runs each goal of evaluated code by itself, so there
; such a cut drops nothing at all.)
(= (evaluates $code) (let $x (superpose (1 2 3)) (let $u (eval $code) ($x $u))))
!(collapse (evaluates (quote (cut))))
(= (runs $code) (eval $code))
(= (runs $code) more)
!(collapse (runs (quote (let $x (superpose (1 2 3)) (let $_ (cut) (got $x))))))
