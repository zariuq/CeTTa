; Non-arrow supertypes do not prevent an arrow from taking the remaining
; arguments. A direct, independent value declaration still has its own reading.
(:< (-> Number (-> Number (-> Number Number))) MyFn3)
(: add3 (-> Number Number Number Number))
(= (add3 $x $y $z) (+ (+ $x $y) $z))
(: k (-> Number (-> Number Number)))
(= (k $x) (add3 10 $x))
(: h (-> Number (-> Number (-> Number Number))))
(= (h $x) k)
!(collapse (h 1 2 3))
!(collapse (get-type ((h 1) 2 3)))
!(collapse (h 1 2 "bad"))

; Holding an Atom in a further partial application must keep its effects
; suspended as well.
(:< (-> Number (-> Atom Number Number)) MyFn)
(: held (-> Number Atom Number Number))
(= (held $a $x $y) (+ $a $y))
(: hold (-> Number (-> Atom Number Number)))
(= (hold $a) (held $a))
(= (tick) (let $_ (add-atom &self ticked) 1))
!(collapse (hold 10 (tick)))
!(collapse (match &self ticked hit))

(:< (-> Number (-> Number Number Number)) More)
(: f (-> Number (-> Number Number Number)))
(= (f $x) (add3 $x))
(: bad (-> (-> Number Number)))
(= (bad) (f 1 "bad"))
!(collapse (get-type ((f 1) 2)))
!(collapse (bad))
(: direct (-> Number Number Number))
(: direct Callable)
!(collapse (get-type (direct 1)))
