; A metatype holds an argument as written only where the function type names
; it.  The type variable of == stands for Expression here, because cdr-atom
; returns one, and both arguments are evaluated.
!(== (cdr-atom (1 2 3)) (cons-atom 2 (3)))
!(== (cdr-atom (1 2 3)) (cons-atom 1 (3)))
!(if (== (cdr-atom (1)) ()) last more)

(: first (-> $t $t $t))
(= (first $a $b) $a)
!(first (cdr-atom (1 2)) (cons-atom 3 ()))

(: colour (-> Symbol))
(= (colour) red)
(= (colour) green)
(: pair (-> $t $t %Undefined%))
!(collapse (pair (colour) (colour)))

; A type that fits neither way is refused in both orders.
!(collapse (== (cdr-atom (1 2 3)) (2 3)))
!(collapse (== (2 3) (cdr-atom (1 2 3))))

; A metatype in the function type still holds its argument.
(: held (-> Expression Bool))
(= (held $x) (== (quote $x) (quote (cdr-atom (1 2)))))
!(held (cdr-atom (1 2)))

; A result whose type is a variable is evaluated, whatever the variable stands
; for: Expression here, the type of what cdr-atom returns.
(: second (-> $a $b $b))
(= (second $a $b) $b)
!(second 1 (cdr-atom (3 4)))
!(second 1 (second 2 (cdr-atom (3 4))))
(: rest (-> $a $t $t))
(= (rest $a $b) (cdr-atom (5 6)))
!(rest 1 (cdr-atom (3 4)))
!(let $r (rest 1 (cdr-atom (3 4))) (got $r))
(: chosen (-> $c $t $t $t))
(= (chosen $c $a $b) (if $c $a $b))
!(chosen True (cdr-atom (3 4)) (cdr-atom (5 6)))
!(collapse (chosen (== 1 2) (cdr-atom (3 4)) (cdr-atom (7 8))))

; The variable can also be bound while an earlier argument is evaluated, here
; to the type Expression of the first argument's value.  The later argument is
; evaluated all the same, and a concrete type learned so is still checked.
(: value Expression)
(= (late-a) value)
(= (late-b) value)
(: see (-> $t $t %Undefined%))
(= (see $a $b) (quote (seen $a $b)))
!(see (late-a) (late-b))
!(see (late-b) (late-a))
(= (late-number) 1)
(= (late-string) "s")
!(see (late-number) (late-string))
