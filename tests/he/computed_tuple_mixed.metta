; Computed heads keep both the value and the application readings.
(: sf (-> Number String))
(: sf ValueType)
(: w (-> (ValueType Number) Symbol))
(= (w $x) ok)
(= (gf) sf)
!(collapse (w ((gf) 1)))
!(collapse (+ ((gf) 1) 2))
; A failing arrow cannot hide an instance of a declared row.
(: pattern-head (-> String Number))
(: (pattern-head $x) Number)
(: okfn (-> Number Symbol))
(= (okfn $x) ok)
(= (pattern-fn) pattern-head)
!(collapse (okfn ((pattern-fn) 1)))
(: other-head (-> String Number))
(: (other-head $x) String)
(= (other-fn) other-head)
!(collapse (+ ((other-fn) 1) 2))
; Nested applications with no valid type must still be rejected. In HE
; the tuple type can include the rejected arrow in a field. In he-dtt
; the nested application gives its own typing error.
(: bad (-> String Number))
(= (bad-fn) bad)
!(collapse (okfn (2 ((bad-fn) 1))))
!(collapse (+ (2 ((bad-fn) 1)) 3))
!(collapse (== (2 ((bad-fn) 1)) 1))
!(collapse (+ (((bad-fn) 1) 2) 3))
; A let returning its bound value keeps that same check in CeTTa.
!(collapse (+ (let $x (2 ((bad-fn) 1)) $x) 3))
; Diagnose the outer application even when the rejected operator is nested.
!(collapse (okfn ((((bad-fn) 1) 2) 3)))
!(collapse (+ ((((bad-fn) 1) 2) 3) 4))
!(collapse (== ((((bad-fn) 1) 2) 3) 1))
(: binary (-> Number Number Number))
(= (gb) binary)
!(collapse (+ ((((gb) 1) 2) 3) 4))
!(collapse (+ ((((((bad-fn) 1) 2) 3) 4) 5) 6))
