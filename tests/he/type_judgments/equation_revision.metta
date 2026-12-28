; The type of x depends on an equation. A separate declaration for
; an expression headed by f also exercises the general type cache.
(= (T) Number)
(: x (T))
(: (f dummy) Dummy)
(: ok (-> Number Bool))
(= (ok $y) True)
(: f (-> Number (-> Number Bool)))
(= (f $n) ok)
!((f x) 1)
!(remove-atom &self (= (T) Number))
!(add-atom &self (= (T) String))
!((f x) "wrong")
