; HE's equality as transform's takes and the evaluator of unique answers see
; it: numbers are one value across representations (1 is 1.0, 0.0 is -0.0),
; a NaN equals nothing, and a state is never merged with another.

; Three takes need three copies of one atom; (p 1) and (p 1.0) are two.
!(bind! &n (new-space))
!(add-atom &n (p 1))
!(add-atom &n (p 1.0))
!(three-takes (collapse (transform &n (, (take (p $x)) (take (p $y)) (take (p $z))) (three $x $y $z))))
!(after-three (collapse (get-atoms &n)))
; Two takes find both copies, in one firing.
!(two-takes (collapse (transform &n (, (take (p $x)) (take (p $y))) (two $x $y))))
!(after-two (collapse (get-atoms &n)))

; The same values inside nested atoms.
!(bind! &m (new-space))
!(add-atom &m (q (r 2) s))
!(add-atom &m (q (r 2.0) s))
!(nested-three (collapse (transform &m (, (take (q $x s)) (take (q $y s)) (take (q $z s))) (three $x $y $z))))
!(nested-after (collapse (get-atoms &m)))
!(nested-two (collapse (transform &m (, (take (q $x s)) (take (q $y s))) (two $x $y))))
!(nested-left (collapse (get-atoms &m)))

; A negative control: 1 and 2 are two atoms; one take each.
!(bind! &d (new-space))
!(add-atom &d (p 1))
!(add-atom &d (p 2))
!(distinct-takes (collapse (transform &d (, (take (p 1)) (take (p 2))) (both))))
!(distinct-left (collapse (get-atoms &d)))

; A NaN equals nothing, not even itself: a take of it never validates.
!(bind! &f (new-space))
!(let $nan (/ 0.0 0.0) (add-atom &f (p $nan)))
!(nan-take (collapse (transform &f (take (p $x)) (took $x))))
!(nan-read (collapse (transform &f (read (p $x)) (read $x))))
!(nan-left (collapse (get-atoms &f)))
; Removal looks for an equal atom, and finds none: interning keeps one id
; for one NaN's bits, but the NaN is still equal to nothing.
!(nan-remove (let $nan (/ 0.0 0.0) (remove-atom &f (p $nan))))
!(nan-kept (collapse (get-atoms &f)))

; A state is never merged with another: two cells holding equal values stay
; two atoms, each reading its own cell.
!(bind! &s (new-space))
!(bind! &a (new-state 1))
!(bind! &b (new-state 1))
!(add-atom &s (c &a))
!(add-atom &s (c &b))
!(change-state! &a 5)
!(state-reads (collapse (transform &s (read (c $x)) (cell $x))))
!(state-left (collapse (get-atoms &s)))

; The evaluator of unique answers: an answer set holds one of each value.
(= (number) 1)
(= (number) 1.0)
!(unique-number (collapse (unique (number))))
(= (zero) 0.0)
(= (zero) -0.0)
!(unique-zero (collapse (unique (zero))))
(= (negative-zero) -0.0)
!(unique-negative-zero (collapse (unique (negative-zero))))
(= (nested-number) (n (m 1)))
(= (nested-number) (n (m 1.0)))
!(unique-nested (collapse (unique (nested-number))))
; Atoms that look like encodings are themselves.
(= (marked) (__tc_float 4607182418800017408))
(= (marked) 1.0)
!(unique-marked (collapse (unique (marked))))
(= (marked-truth) (__tc_bool 1))
(= (marked-truth) True)
!(unique-marked-truth (collapse (unique (marked-truth))))
; A clause's number matches a call's by value.
(= (at-one 1) yes)
!(unique-at-one (collapse (unique (at-one 1.0))))
; True is a boolean and true a symbol in HE: two answers.
(= (truths) True)
(= (truths) true)
!(unique-truths (collapse (unique (truths))))
