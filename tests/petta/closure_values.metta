; A lambda that names variables of its enclosing form is a closure over
; their values: applied anywhere, it reads each as the value it held, and a
; function whose body gives a closure takes the closure's parameters as its
; own.
(= (keep $k $a $x) (got $k $a $x))
(= (my-apply $f $a $x) ($f $a $x))
(= (apply1 $f $x) ($f $x))
(= (adder $k) (|-> ($x) (+ $k $x)))
(= (adder2 $k) (|-> ($x $y) (+ $k (* $x $y))))
(= (twice-of $k) (let $j (* 2 $k) (|-> ($x) (+ $j $x))))
(= (thunk $k) (|-> () (w $k)))
!(let $k (quote (+ 1 2)) (my-apply (|-> ($a $x) (keep $k $a $x)) a b))
!(let $k (quote (+ 1 2)) ((|-> ($x) (g $k $x)) a))
!(let $k (quote (Q (+ 1 2))) (let $f (|-> () (w $k)) ($f)))
!(let $k (quote (+ 1 2)) (let $f (|-> (($a $b)) (p $k $a $b)) ($f (1 2))))
!(let $k (quote (+ 1 2)) (let $f (|-> ($x) (case $x (($k yes) ($_ no)))) ($f 3)))
!(let $k (quote (+ 1 2)) (let $f (|-> ($x) (case $x (($k yes) ($_ no)))) ($f (quote (+ 1 2)))))
!(let $k 5 (let $f (|-> ($x) (+ $k $x)) (sort-atom (collapse (superpose (($f 1) ($f 2)))))))
!(collapse (let $f (|-> ($x) (let $y $x $y)) (($f 1) ($f 2))))
!(let $f (|-> ($x) (+ $k $x)) (let $k 5 ($f 1)))
!(let $k 2 (let $f (|-> ($x) (|-> ($y) (+ $k (* $x $y)))) (($f 3) 4)))
!(let $f (|-> ((f $a) $c) (r $a $c)) ($f (quote (f (+ 1 2))) z))
!(adder 5 1)
!(adder2 1 2 3)
; Supplying one of the returned lambda's parameters preserves the
; selected closure, including when it is printed. Compare both routes.
!(adder2 1 2)
!(== (adder2 1 2) ((adder2 1) 2))
!(twice-of 2 1)
!(thunk 5)
!((adder2 1 2) 3)

; A call through an equation that returns a lambda selects the same
; function as the explicitly nested call. One result captures a value
; and the other takes no environment.
(= (selector $k) (|-> ($x $y) (+ $k (* $x $y))))
(= (selector $k) (|-> ($x $y) (+ 100 (* $x $y))))
!(collapse (selector 1 2 3))
!(collapse ((selector 1) 2 3))
!(collapse (((selector 1) 2) 3))
!(collapse (let $p (selector 1 2) (Both ($p 3) ($p 4))))
!(collapse (let $p ((selector 1) 2) (Both ($p 3) ($p 4))))
; A choice made in the body is repeated on each invocation.
!(collapse (let $p (|-> ($x) (superpose ((L $x) (R $x)))) (Both ($p 1) ($p 2))))
; Result selection may itself have multiple answers and effects.
(= (colors $seed)
   (let $color (superpose (red blue)) (|-> ($x $y) (Cell $color $x $y))))
!(collapse (let $p (colors u 2) (Both ($p 3) ($p 4))))
(= (select-with-effect $s)
   (let $_ (add-atom $s selected) (|-> ($x $y) (Pair $x $y))))
!(let $s (new-space)
   (let $p (select-with-effect $s a)
     (Both ($p b) ($p c) (collapse (get-atoms $s)))))
; Neither argument is a new piece of code.
!(let $s (new-space)
   (select-with-effect $s (quote (+ 1 2)) (quote (+ 3 4))))
; Explicit local variables are fresh per invocation. An enclosing
; variable used in a pattern still participates in unification.
(= (local-plus $k) (|-> ($x) (sealed ($y) (let $y (+ $k $x) $y))))
!(let $f (local-plus 7) (Both ($f 1) ($f 2)))
!(collapse (let $f (|-> ($x) (let $y $x $y))
   (let $y 1 (Both ($f 1) ($f 2)))))
; An arrow on the producer types the prefix. An arrow on the full
; application continues through successive partial applications.
(: typed-maker (-> Number %Undefined%))
(= (typed-maker $k) (|-> ($x) (K $k $x)))
!(collapse (typed-maker 5 6))
!(collapse (typed-maker bad 6))
!(collapse ((typed-maker bad) 6))
(: syntax-maker (-> Atom %Undefined%))
(= (syntax-maker $a) (|-> ($b) (Pair $a $b)))
!(syntax-maker (+ 1 2) (+ 3 4))
(: typed-three (-> Number Number Number %Undefined%))
(= (typed-three $k) (|-> ($x $y) (Triple $k $x $y)))
!(collapse (typed-three 1 2 3))
!(collapse (typed-three 1 2 bad))
!(collapse ((typed-three 1) 2 bad))
!(collapse (((typed-three 1) 2) bad))
!(collapse (let $p (typed-three 1 2) ($p bad)))
!(collapse (let $p (typed-three 1 2) ($p 3)))
(: wrong-result (-> Number Number Number Number))
(= (wrong-result $k) (|-> ($x $y) NotANumber))
!(collapse (let $p (wrong-result 1 2) ($p 3)))
; A held result and quoted syntax cannot supply more arguments.
(: held-maker (-> Number Atom))
(= (held-maker $k) (|-> ($x) (Found $x)))
!(let (Error $reason $where) (catch (held-maker 1 2)) held)
(= (data-maker $k) (quote (Q $k)))
!(let (Error $reason $where) (catch (data-maker 1 2)) data)
