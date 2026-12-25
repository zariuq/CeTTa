; import_as_collisions in extended HE: a refusal is the answer of its call,
; collapsed so the run goes on past it.
!(import-as! &self import_as_lib t)
!(t:twice 21)
!(import-as! &self import_as_lib u)
!(u:quad 2)
(= (v:twice $x) (* 3 $x))
!(collapse (import-as! &self import_as_lib v))
!(v:twice 21)
!(collapse (add-atom &self (= (t:twice $x) 0)))
!(t:twice 21)
!(collapse (add-atom &self (note t:quad)))
!(collapse (match &self (note $x) $x))
!(add-atom &self (note t:other))
!(collapse (match &self (note $x) $x))
!(remove-atom &self (note t:other))
!(collapse (match &self (note $x) $x))
; A definition uses the names a prefix gives; only the names it defines are
; its own.
(= (both $x) (u:quad (t:twice $x)))
!(both 3)
!(add-atom &self (= (thrice $x) (+ $x (t:twice $x))))
!(thrice 2)
!(collapse (add-atom &self (= (u:quad $x) (t:twice $x))))
