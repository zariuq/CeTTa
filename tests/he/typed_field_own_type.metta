; A field of a typed constructor is evaluated at its parameter's type, and
; there the field's own head decides. A type declared for the whole field lets
; the call through, as it does for a function, but it does not type the
; evaluation.
(: h (-> T3 T2))
(: (h $x) T4)
(: c2 (-> T2 (Box T2)))
(: c4 (-> T4 (Box T4)))
(: any (-> $t (Box $t)))
(: d4 (-> T4 (Box T4)))
(= (d4 $x) (got $x))
!(get-type (h S))
!(collapse (h S))
!(collapse (d4 (h S)))
!(collapse (c4 (h S)))
!(collapse (any (h S)))
!(collapse (c2 (h S)))
!(collapse (any (c4 (h S))))
!(collapse (pair 1 (c4 (h S))))
!(collapse (pair 1 (h S)))
; in the body of an equation, and as the operand of let
(= (build $x) (c4 (h $x)))
!(collapse (build S))
!(collapse (let $y S (c4 (h $y))))
!(collapse (let $y (c4 (h S)) $y))
; a value that was evaluated before stays as it is
(= (wrap $x) (c4 $x))
!(collapse (wrap (h S)))
; a field whose head has no type of its own keeps the declared one
(: (plain a) T4)
!(collapse (c4 (plain a)))
!(collapse (any (plain a)))
; the declared type is the one the head gives: nothing changes
(: g (-> T3 T4))
(: (g $x) T4)
!(collapse (c4 (g S)))
!(collapse (any (g S)))
; no declaration of its own
(: k (-> T3 T4))
!(collapse (c4 (k S)))
!(collapse (any (any (k S))))
