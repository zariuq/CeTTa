; A function whose declared result is Atom gives its body as it is written.  A
; body headed by function is the exception: it runs, which is how such a function
; gives what it computes.  Each question calls the function as a directive, in an
; equation, for a demanded answer and through a variable.
(= (two) 2)
(: held (-> Atom Atom))
(= (held $x) (sum (two) $x))
(: run (-> Atom Atom))
(= (run $x) (function (return $x)))
(: computed (-> Atom))
(= (computed) (function (chain (eval (two)) $two (return (got $two)))))
(: chosen (-> Atom Atom))
(= (chosen $x) (function (if (== $x 1) (return one) (return (other $x)))))

(= (calls-held) (held 1))
(= (calls-run) (run (two)))
(= (calls-computed) (computed))
(= (calls-chosen $x) (chosen $x))
!((held 1) (calls-held))
!((run (two)) (calls-run))
!((computed) (calls-computed))
!((chosen 1) (calls-chosen 1))
!((chosen 2) (calls-chosen 2))

(= (demands-held) (let (sum $a $b) (held 1) $b))
(= (demands-run) (let (two) (run (two)) yes))
(= (demands-computed) (let (got $x) (computed) $x))
!(collapse (demands-held))
!(collapse (demands-run))
!(collapse (demands-computed))
!(collapse (let (function $x) (computed) $x))

(= (through $f $x) ($f $x))
!((through held 1) (through run (two)) (through chosen 2))
!(collapse (map-atom (1 2) $x (chosen $x)))

; Two equations, one of either kind.
(: either (-> Atom Atom))
(= (either $x) (sum (two) $x))
(= (either $x) (function (return (run $x))))
(= (calls-either) (either 2))
!(collapse (either 2))
!(collapse (calls-either))

; A head that is found by running an equation backwards, and a demanded answer.
(= (made $x) (pair $x))
(: opened (-> Atom Atom))
(= (opened (made $x)) (function (return (got $x))))
(: kept (-> Atom Atom))
(= (kept (made $x)) (sum $x (two)))
(= (calls-opened) (let (got $x) (opened (pair 1)) $x))
(= (calls-kept) (let (sum $x $two) (kept (pair 1)) $x))
!(collapse (calls-opened))
!(collapse (let (got $x) (opened (pair 1)) $x))
!(collapse (calls-kept))
!(collapse (let (function $x) (opened (pair 1)) $x))

; Without the declaration the body runs in either case.
(= (plain $x) (sum (two) $x))
(= (plain-run $x) (function (return $x)))
(= (calls-plain) ((plain 1) (plain-run 1)))
!((plain 1) (plain-run 1))
!(calls-plain)
