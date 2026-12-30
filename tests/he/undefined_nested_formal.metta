; Nested `%Undefined%` matches any type at every depth across HE profiles,
; so `f` accepts `(List String)` and `g` reports the narrower type mismatch.
(: List (-> Type Type))
(: Nil (List $a))
(: Cons (-> $a (List $a) (List $a)))
(: g (-> (List Number) Number))
(= (g Nil) 0)
(= (g (Cons $h $t)) 1)
(: f (-> (List %Undefined%) Number))
(= (f $l) (g $l))
!(f (Cons "x" Nil))
