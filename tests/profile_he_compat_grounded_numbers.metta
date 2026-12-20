; Arithmetic as Rust's Hyperon answers it: a float is printed in Rust's
; shortest form, an integer power is taken by repeated squaring, division
; refuses a non-number that the other arithmetic and comparisons leave as
; written, a non-number index is refused, a float index is truncated, and a
; space is typed SpaceType.
!(+ 0.1 0.2)
!(sqrt-math 2)
!(* 1.0 1e300)
!(/ 1 1e-300)
!(pow-math 10 21)
!(pow-math 2 64)
!(* 1.0 1e15)
!(* 1.0 1e16)
!(* 1.0 0.0001)
!(* 1.0 0.00009)
!(pow-math 0.1 7)
!(pow-math 1e16 7)
!(pow-math 7 -7)
!(collapse (/ a 1))
!(index-atom (a b c) 1.0)
!(index-atom (a b c) 1.9)
!(collapse (index-atom a 0))
!(collapse (unique-atom a))
!(get-type get-type)
!(get-type &self)
!(collapse (/ 1 (car-atom ("s"))))
!(collapse (+ 1 (car-atom ("s"))))
!(collapse (< (car-atom (True)) 1))
!(collapse (index-atom (a b c) (car-atom ("s"))))
