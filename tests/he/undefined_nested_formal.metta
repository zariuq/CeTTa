; In HE, (List %Undefined%) rejects (List String). In he-dtt, the
; nested unknown matches, so g reports the narrower type mismatch.
(: List (-> Type Type))
(: Nil (List $a))
(: Cons (-> $a (List $a) (List $a)))
(: g (-> (List Number) Number))
(= (g Nil) 0)
(= (g (Cons $h $t)) 1)
(: f (-> (List %Undefined%) Number))
(= (f $l) (g $l))
!(f (Cons "x" Nil))
