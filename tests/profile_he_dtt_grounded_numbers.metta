; Arithmetic as HE-fixed answers it: an integer is exact at any size, also
; where it is read or unified with an equal float, a float is printed in
; Rust's shortest form, an integer power is taken by repeated squaring,
; an arithmetic call or comparison on a non-number stays as written, a
; non-number an argument computes is refused at the operation's formal
; (BadType at the value), a non-number index is refused, a float index is
; truncated, and a space is
; typed SpaceType. The dependent-types edition types get-type
; (-> Atom Atom).
!(collapse (+ 9223372036854775807 1))
!(collapse (- -9223372036854775808 1))
!(collapse (* 4611686018427387904 2))
!(collapse (/ -9223372036854775808 -1))
!(collapse (abs-math -9223372036854775808))
!(% -9223372036854775808 -1)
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
!(collapse 340282366920938463463374607431768211456)
!(collapse (unify 9223372036854775808 9223372036854775808.0 yes no))
!(collapse (unify 9223372036854775809 9223372036854775808.0 yes no))
!(collapse (/ 1 (car-atom ("s"))))
!(collapse (+ 1 (car-atom ("s"))))
!(collapse (< (car-atom (True)) 1))
!(collapse (index-atom (a b c) (car-atom ("s"))))
