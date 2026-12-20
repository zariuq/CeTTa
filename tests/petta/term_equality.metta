; PeTTa's equality as transform's takes and the evaluator of unique answers
; see it: numbers keep their kinds (1 is not 1.0), a float is its bits (0.0
; is not -0.0, a NaN is itself), True and true are one atom, and a state is
; never merged with another.

; True and true are one atom: two takes find two copies of it.
!(bind! &t (new-space))
!(add-atom &t (p True))
!(add-atom &t (p true))
!(truth-takes (collapse (transform &t (, (take (p true)) (take (p True))) (both))))
!(truth-left (collapse (get-atoms &t)))

; 1 and 1.0 are two atoms: a take of one leaves the other.
!(bind! &n (new-space))
!(add-atom &n (p 1))
!(add-atom &n (p 1.0))
!(two-takes (collapse (transform &n (, (take (p 1)) (take (p 1))) (two))))
!(one-take (collapse (transform &n (take (p 1.0)) (one))))
!(numbers-left (collapse (get-atoms &n)))

; The same values inside nested atoms.
!(bind! &m (new-space))
!(add-atom &m (q (r True) s))
!(add-atom &m (q (r true) s))
!(add-atom &m (q (r 2.0) s))
!(nested-takes (collapse (transform &m (, (take (q (r true) s)) (take (q (r True) s))) (both))))
!(nested-left (collapse (get-atoms &m)))

; A NaN is itself.
!(bind! &f (new-space))
!(let $_ (translatePredicate (is $n nan)) (add-atom &f (p $n)))
!(nan-take (collapse (transform &f (take (p $x)) (took))))
!(nan-left (collapse (get-atoms &f)))
; Two copies of it, each its bits: removal takes both, as SWI-PeTTa's does.
!(let $_ (translatePredicate (is $n nan)) (add-atom &f (p $n)))
!(let $_ (translatePredicate (is $n nan)) (add-atom &f (p $n)))
!(nan-remove (let $_ (translatePredicate (is $n nan)) (remove-atom &f (p $n))))
!(nan-removed (collapse (get-atoms &f)))

; A state is never merged with another.
!(bind! &s (new-space))
!(bind! &a (new-state 1))
!(bind! &b (new-state 1))
!(add-atom &s (c &a))
!(add-atom &s (c &b))
!(change-state! &a 5)
!(state-reads (collapse (transform &s (read (c $x)) (cell (get-state $x)))))
!(state-left (size-atom (collapse (get-atoms &s))))

; The evaluator of unique answers: an answer set holds one of each atom.
(= (truth) (== 1 1))
(= (truth) true)
!(unique-truth (collapse (unique (truth))))
(= (nested-truth) (n (== 1 1)))
(= (nested-truth) (n true))
!(unique-nested-truth (collapse (unique (nested-truth))))
(= (number) 1)
(= (number) 1.0)
!(unique-number (size-atom (collapse (unique (number)))))
(= (zero) 0.0)
(= (zero) -0.0)
!(unique-zero (size-atom (collapse (unique (zero)))))
(= (negative-zero) -0.0)
!(unique-negative-zero (collapse (unique (negative-zero))))
; Atoms that look like encodings are themselves.
(= (marked) (__tc_float 4607182418800017408))
(= (marked) 1.0)
!(unique-marked (size-atom (collapse (unique (marked)))))
; A clause's number matches a call's of its own kind alone.
(= (at-one 1) yes)
!(unique-at-one-float (collapse (unique (at-one 1.0))))
!(unique-at-one (collapse (unique (at-one 1))))
(fact 1)
(= (lookup $x) (match &self (fact $x) found))
!(unique-lookup-float (collapse (unique (lookup 1.0))))
!(unique-lookup (collapse (unique (lookup 1))))
