; One invocation shares its type variable. Each new call gets its own.
(: same-type (-> $t $t %Undefined%))
(= (same-type $a $b) (both $a $b))
!(same-type 1 2)
!(same-type 1 "a")
!(same-type "a" "b")
!(same-type a 1)
!(same-type $u 1)
!((same-type 1) 2)
!((same-type 1) "b")

; Independent variables, a shared result, and a literal held position.
(: choose-left (-> $a $b $a))
(= (choose-left $x $y) $x)
!(choose-left (+ 1 2) "s")
(: answer (-> $t $t))
(= (answer $x) "answer")
!(answer 1)
!(answer "s")
(: keep (-> $a Atom Atom))
(= (keep $x $y) (give $x $y))
!(keep (+ 1 2) (+ 3 4))

; A successful arrow gives the constructor its range. A failed one
; leaves a tuple of types. These two types must stay distinguishable.
(: pair (-> $t $t (Pair $t)))
(: left-of (-> (Pair $a) $a))
(= (left-of (pair $x $y)) $x)
!(left-of (pair 1 2))
!(left-of (pair 1 "x"))
!(same-type (pair 1 "x") (pair 2 "y"))
!(same-type (pair 1 2) (pair 2 "y"))

; Two witnesses run the body once. A failed prefix skips the next effect.
(: witness (-> $a $a %Undefined%))
(: witness (-> Number Number %Undefined%))
(= (witness $x $y) (println! (done $x $y)))
!(witness 1 2)
(: probe (-> $a $a $b %Undefined%))
(= (probe $x $y $z) yes)
!(probe 1 "x" (println! late))
