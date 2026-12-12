; Whether a match has an atom, observed as (== () (collapse (once (match ...)))):
; a membership question inside relations, over a named space, the program's
; own space, patterns with and without variables, and either side of ==.

(= (seen-or-add $space $x)
   (let $st (s $x)
        (if (== () (collapse (once (match $space $st True))))
            (add-atom $space $st)
            (empty))))
(= (probe $x) (collapse (seen-or-add &dup $x)))

!(probe a)
!(probe a)
!(probe (b 1))
!(probe (b 1))
!(probe (b 2))
!(sort-atom (collapse (match &dup $y $y)))

; The collection on the left.
(= (known $x) (if (== (collapse (once (match &dup (s $x) yes))) ()) no yes))
!(known a)
!(known c)

; A pattern with a variable.
(= (any-b) (if (== () (collapse (once (match &dup (s (b $n)) True)))) none some))
!(any-b)

; The program's own space.
(fact 1)
(= (has-fact $n) (== () (collapse (once (match &self (fact $n) True)))))
!(has-fact 1)
!(has-fact 2)

; A template that is not a constant stays whole: the one answer is the
; template of one matching atom, whichever atom that is.
(= (one-b) (let $one (collapse (once (match &dup (s (b $n)) $n)))
             (and (== (size-atom $one) 1) (once (is-member (car-atom $one) (1 2))))))
!(one-b)
