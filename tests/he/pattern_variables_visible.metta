; A variable that let, let*, case, switch or unify binds belongs to the whole
; expression, as every other variable does: what one argument of a call binds
; in it holds in the other arguments, and around the call.
(= (same $x) $x)
(= (both $x) $x)
(= (both $x) (box $x))
(= (none $x) (empty))
(= (inner $x) (let $v $x done))

; Read after the argument and before it.
!(collapse (pair (same (let $v a b)) $v))
!(collapse (pair $v (same (let $v a b))))
!(collapse (let $w (same (let $v a b)) (pair $w $v)))
!(collapse (same (pair (let $v a b) (same $v))))

; The other binders, and a pattern with two variables.
!(collapse (pair (same (let* (($v a) ($w (box $v))) c)) (pair $v $w)))
!(collapse (pair (same (case a ((b no) ($v (same $v))))) $v))
!(collapse (pair (same (switch a ((b no) ($v (same $v))))) $v))
!(collapse (pair (same (unify a $v (same $v) no)) $v))
!(collapse (pair (same (let (two $v $w) (two a b) c)) (pair $w $v)))

; Each result of the argument has its own value for it.
!(collapse (pair (same (let $v (both a) b)) $v))
!(collapse (pair (same (superpose ((let $v a b) (let $v c d)))) $v))

; Bound in two arguments: the values have to agree.
!(collapse (pair (same (let $v a b)) (same (let $v a c))))
!(collapse (pair (same (let $v a b)) (same (let $v c d))))
!(collapse (pair (same (let $v (both a) b)) (same (let $v (box a) c))))

; A branch without results leaves nothing behind.
!(collapse (pair (same (superpose ((let $v a (none b)) (let $v b c)))) $v))
!(collapse (pair (same (case (let $v a (none b)) ((Empty c)))) (get-metatype $v)))
!(collapse (pair (same (unify (two a b) (two $v $v) no yes)) (get-metatype $v)))

; The variable of an equation is another one, and collapse keeps its own.
!(collapse (pair (inner a) (get-metatype $v)))
!(collapse (pair (same (collapse (let $v a b))) (get-metatype $v)))

; In the body of a function.
(= (outside $x) (pair (same (let $v $x (same $v))) $v))
!(collapse (outside a))
(= (count $n $acc) (if (== $n 0) $acc (count (- $n 1) (let $next (+ $acc 1) $next))))
!(collapse (count 3000 0))
