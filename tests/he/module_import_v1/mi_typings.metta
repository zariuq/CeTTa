; The module that typings_over_modules changes: lists, and functions with a
; type that read them.  A symbol of it has a type, another one has none.
(: List (-> $t Type))
(: Nil (List $t))
(: Cons (-> $t (List $t) (List $t)))
(: numbers (-> (List Number) Number))
(= (numbers Nil) 0)
(= (numbers (Cons $x $xs)) (+ 1 (numbers $xs)))
(: strings (-> (List String) Number))
(= (strings Nil) 0)
(= (strings (Cons $x $xs)) (+ 10 (strings $xs)))
(: counted Number)
(= (of-module $x) (Cons $x (Cons $x Nil)))
