; A variable that let, let* or case binds inside an argument keeps its value
; in the rest of the expression.
(= (same $x) $x)
(= (both $x) $x)
(= (both $x) (box $x))
(= (none $x) (empty))
(= (inner $x) (let $v $x done))

!(collapse (pair (same (let $v a b)) $v))
!(collapse (let $w (same (let $v a b)) (pair $w $v)))
!(collapse (pair (same (let* (($v a) ($w (box $v))) $w)) (pair $v $w)))
!(collapse (pair (same (case a ((b no) ($v (box $v))))) $v))
!(collapse (pair (same (let (two $v $w) (two a b) c)) (pair $w $v)))
!(collapse (pair (same (let $v (both a) b)) $v))
!(collapse (pair (same (let $v a b)) (same (let $v a c))))
!(collapse (pair (same (let $v a b)) (same (let $v c d))))
!(collapse (pair (same (superpose ((let $v a (none b)) (let $v b c)))) $v))
(= (outside $x) (pair (same (let $v $x (box $v))) $v))
!(collapse (outside a))
