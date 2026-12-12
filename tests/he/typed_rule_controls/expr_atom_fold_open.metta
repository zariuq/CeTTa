; A type atom on the expression itself comes first among its typings: HE binds
; the formal there, then checks the expression's own application at it.
(: List (-> Type Type))
(: Nil (List $a))
(: Cons (-> $a (List $a) (List $a)))
(: Pair (-> Type Type Type))
(: (Cons 1 (Cons 2 Nil)) (List (Pair Number Number)))
(: g (-> (List $t) Number))
(= (g Nil) 0)
(= (g (Cons $x $xs)) (+ $x (g $xs)))
!(g (Cons 1 (Cons 2 Nil)))
