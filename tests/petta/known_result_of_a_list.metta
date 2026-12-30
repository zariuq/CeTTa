; `cons` is a call at its own place. What a caller wants of a function reaches
; the data in its body before anything runs, but a list only where it is made:
; everything written before it has run by then.
(= (note $x) (let $_ (add-atom &self (noted $x)) $x))

; After an effect, around one, and through a second function.
(= (after $x) (let $_ (note $x) (cons $x ())))
(= (around $x) (cons (note $x) ()))
(= (through $x) (after $x))
!(collapse (let () (after a1) yes))
!(collapse (let (other) (around a2) yes))
!(collapse (let (cons other $r) (through a3) yes))
!(collapse (let ($x) (around a4) (got $x)))

; Every element of a recursion.
(= (all ()) ())
(= (all (cons $h $t)) (cons (note $h) (all $t)))
!(collapse (let (other $x $y) (all (b1 b2)) yes))
!(collapse (let (b3 $x) (all (b3 b4)) (got $x)))

; In the pattern of a let, where the value is no list, another list, and fits.
(= (starts $x) (let (cons (note c1) $r) $x (rest $r)))
!(collapse (starts atom))
!(collapse (starts (c2 d)))
!(collapse (starts (c1 d)))

; The goals of a pattern run from left to right, and a list is one of them.
(= (both $x) (let (pair (note c3) (cons $a $b)) $x (got $a $b)))
!(collapse (both (pair c3 atom)))
!(collapse (both (pair c4 (1 2))))
!(collapse (both (pair c3 (1 2))))

; An error is not left out either.
(= (next $x) (cons (+ $x 1) ()))
!(case (catch (let () (next foo) yes)) (((Error $e $c) raised) ($o (no $o))))

; Data refuses at once: nothing is noted here, also through a variable.
(= (built $x) (pair (note $x) k))
(= (given $x) (let $v (pair (note $x) (pair k k)) $v))
!(collapse (let (pair $q other) (built e1) yes))
!(collapse (let (pair $q (pair other $r)) (given e2) yes))

; In a head `cons` writes a list and is no call.
(= (taken (cons (note $a) $r)) (got $a $r))
!(collapse (taken atom))
!(collapse (taken (f1 2)))

; What the caller wants binds no variable before the list is made: a goal that
; looks at the variable finds it as it was.
(= (seen $x) (let $t (is-var $x) (cons $x (cons (was $t) ()))))
(= (inside $x) (cons $x (cons (was (is-var $x)) ())))
(= (equal $x) (let $t (== $x 1) (cons $x (cons (was $t) ()))))
(= (chosen $x) (let $t (case $x ((1 one) (2 two))) (cons $x (cons (was $t) ()))))
(= (letter 1) a)
(= (letter 2) b)
(= (letters $x) (let $t (collapse (letter $x)) (cons $x (cons (was $t) ()))))
(= (one-letter $x) (let $t (once (letter $x)) (cons $x (cons (was $t) ()))))
!(collapse (let (1 (was $r)) (seen $q) $r))
!(collapse (let (1 (was $r)) (seen 1) $r))
!(collapse (let (1 (was $r)) (inside $q) $r))
!(collapse (let (1 (was $r)) (equal $q) $r))
!(collapse (let (2 (was $r)) (chosen $q) $r))
!(collapse (let (1 (was $r)) (letters $q) $r))
!(collapse (let (2 (was $r)) (one-letter $q) $r))
!(collapse (let (1 (was $r)) (one-letter $q) $r))

; Where nobody can tell, a known list refuses early, and the search ends.
(= (app () $y) $y)
(= (app (cons $h $t) $y) (cons $h (app $t $y)))
!(collapse (let (1 2 3) (app $a $b) ($a $b)))

!(collapse (match &self (noted $x) $x))
