; Builtin names that PeTTa does not register as functions are data in an
; equation body and in an equation head: the expression keeps its head and
; its arguments are evaluated, as for any unregistered head.  Inside a
; `match` query, `,` is still the conjunction of two patterns.
!(, (+ 1 2) x)
!(| (+ 1 2) x)
!(True (+ 1 2))
!(Atom (+ 1 2) (Expression))
!(LNil)
!(List (cdr-atom (a (+ 1 2))))
!(NotReducible (cdr-atom (a (+ 1 2))))
(= (ones $n) (if (== $n 0) () (let $less (ones (- $n 1)) (append $less (1)))))
!(size-atom (List (ones 3000)))
(= (pair-of $x $y) (, $x $y))
!(pair-of (+ 1 2) b)
(= (first-of (, $x $y)) $x)
!(first-of (, a b))
(= (swap (, $x $y)) (, $y $x))
!(swap (swap (, a b)))
(= (sized (, $x $y)) (Sized 2 (, $x $y)))
!(sized (, a (+ 1 1)))
(edge 1 2)
(edge 2 3)
!(match &self (, (edge 1 $m) (edge $m $z)) (, $m $z))

; A name used by Prime syntax is ordinary PeTTa data until the program
; gives it an equation. In particular its arguments still compute in a
; compiled body when they refer to the caller's variables.
(= (one $x) $x)
(= (rest $xs) $xs)
(= (wrap-lam $x) (lam (cons-atom (one a) (rest $x))))
(= (wrap-meta $x) (meta (cons-atom (one a) (rest $x))))
(= (wrap-new $x) (new (cons-atom (one a) (rest $x))))
!(wrap-lam (b c))
!(wrap-meta (b c))
!(wrap-new (b c))
!(add-atom &self (= (lam $xs) (User $xs)))
!(wrap-lam (b c))
