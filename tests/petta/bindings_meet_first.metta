; The pattern of a let and its value meet as they are written, with a variable
; in the place of every call, before a call of either runs.  Then the calls of
; the pattern run, then those of the value, then the body.  A chain is the same
; with its first operand in the pattern's place, a let* is lets, one in the
; other.  Each question gives its answers and what has run for them, in order.
!(bind! &ran (new-state ()))
(= (note $x) (progn (change-state! &ran (append (get-state &ran) (cons $x ()))) $x))
(= (ran) (let $seen (get-state &ran) (progn (change-state! &ran ()) $seen)))

; Data behind a call, at any depth, whatever its head is.
(= (behind) (let (foo $a (bar $b)) (foo (note 1) (baz 2)) yes))
!(let $r (collapse (behind)) (got $r (ran)))
!(let $r (collapse (let (foo $a (bar $b)) (foo (note 1) (baz 2)) yes)) (got $r (ran)))
(= (behind-meets) (let (foo $a (bar $b)) (foo (note 1) (bar 2)) ($a $b)))
!(let $r (collapse (behind-meets)) (got $r (ran)))
!(let $r (collapse (let (foo $a (bar $b)) (foo (note 1) (bar 2)) ($a $b))) (got $r (ran)))
(= (behind-number) (let (7 $a (8 $b)) (7 (note 1) (9 (note 2))) yes))
!(let $r (collapse (behind-number)) (got $r (ran)))
!(let $r (collapse (let (7 $a (8 $b)) (7 (note 1) (9 (note 2))) yes)) (got $r (ran)))
(= (behind-number-meets) (let (7 $a (8 $b)) (7 (note 1) (8 (note 2))) ($a $b)))
!(let $r (collapse (behind-number-meets)) (got $r (ran)))
!(let $r (collapse (let (7 $a (8 $b)) (7 (note 1) (8 (note 2))) ($a $b))) (got $r (ran)))
(= (behind-list) (let ((a $a) (b 3)) ((a (note 1)) (b 2)) yes))
!(let $r (collapse (behind-list)) (got $r (ran)))
!(let $r (collapse (let ((a $a) (b 3)) ((a (note 1)) (b 2)) yes)) (got $r (ran)))
(= (behind-list-meets) (let ((a $a) (b 3)) ((a (note 1)) (b 3)) $a))
!(let $r (collapse (behind-list-meets)) (got $r (ran)))
!(let $r (collapse (let ((a $a) (b 3)) ((a (note 1)) (b 3)) $a)) (got $r (ran)))
(= (behind-text) (let ("t" $a "u") ("t" (note 1) "v") yes))
!(let $r (collapse (behind-text)) (got $r (ran)))
(= (behind-text-meets) (let ("t" $a "u") ("t" (note 1) "u") $a))
!(let $r (collapse (behind-text-meets)) (got $r (ran)))

; A value that is a let, a let*, a progn, a branch or an equation's body shows
; what it will give.
(= (from-let) (let (foo $a) (let $y (note 1) (bar $y)) yes))
!(let $r (collapse (from-let)) (got $r (ran)))
!(let $r (collapse (let (foo $a) (let $y (note 1) (bar $y)) yes)) (got $r (ran)))
(= (from-let-meets) (let (bar $a) (let $y (note 1) (bar $y)) $a))
!(let $r (collapse (from-let-meets)) (got $r (ran)))
(= (from-lets) (let (foo $a) (let* (($y (note 1)) ($z (note 2))) (bar $y $z)) yes))
!(let $r (collapse (from-lets)) (got $r (ran)))
(= (from-lets-meets) (let (bar $a $b) (let* (($y (note 1)) ($z (note 2))) (bar $y $z)) ($a $b)))
!(let $r (collapse (from-lets-meets)) (got $r (ran)))
(= (from-progn) (let (foo $a) (progn (note 1) (bar (note 2))) yes))
!(let $r (collapse (from-progn)) (got $r (ran)))
(= (from-progn-meets) (let (bar $a) (progn (note 1) (bar (note 2))) $a))
!(let $r (collapse (from-progn-meets)) (got $r (ran)))
(= (branch $x) (let (foo $a (bar $b)) (if (== $x 1) (foo (note $x) (baz 2)) (foo (note $x) (bar 2))) ($a $b)))
!(let $r (collapse (branch 1)) (got $r (ran)))
!(let $r (collapse (branch 2)) (got $r (ran)))
(= (made-baz $x) (foo (note $x) (baz 2)))
(= (made-bar $x) (foo (note $x) (bar 2)))
(= (body-of-baz) (let (foo $a (bar $b)) (made-baz 1) ($a $b)))
(= (body-of-bar) (let (foo $a (bar $b)) (made-bar 1) ($a $b)))
!(let $r (collapse (body-of-baz)) (got $r (ran)))
!(let $r (collapse (body-of-bar)) (got $r (ran)))
(= (made-of-lists $x) ((a (note 1)) (b $x)))
(= (lists-of $x) (let ((a $a) (b 3)) (made-of-lists $x) $a))
!(let $r (collapse (lists-of 2)) (got $r (ran)))
!(let $r (collapse (lists-of 3)) (got $r (ran)))

; The calls of the pattern run after this meeting and before those of the value.
(= (called) (let (foo (note 1) $y) (foo 2 (note 3)) $y))
!(let $r (collapse (called)) (got $r (ran)))
!(let $r (collapse (let (foo (note 1) $y) (foo 2 (note 3)) $y)) (got $r (ran)))
!(let $r (collapse (let (foo (note 1) $y) (foo 1 (note 3)) $y)) (got $r (ran)))
!(let $r (collapse (let (foo (note 1) 2) (foo (note 1) (note 2)) yes)) (got $r (ran)))
!(let $r (collapse (let (foo (note 1) $y) (foo (note 2) (note 3)) $y)) (got $r (ran)))
!(let $r (collapse (let* (($x 2) ((foo (note 1) $y) (foo $x (note 3)))) $y)) (got $r (ran)))
!(let $r (collapse (let* (($x 1) ((foo (note 1) $y) (foo $x (note 3)))) $y)) (got $r (ran)))
!(let $r (collapse (chain (foo (note 1) 2) (foo $a 3) yes)) (got $r (ran)))
!(let $r (collapse (chain (foo (note 1) 2) (foo $a 2) $a)) (got $r (ran)))
!(let $r (collapse (chain (foo (note 1) (note 2)) (foo $a $a) yes)) (got $r (ran)))
!(let $r (collapse (chain (foo (note 1) (note 1)) (foo $a $a) $a)) (got $r (ran)))

; So a function whose answers have no end takes a list apart from its value.
(= (last-of $list) (let (append $most ($last)) $list ($most $last)))
!(last-of (1 2 3))
!(let (append $most ($last)) (1 (+ 1 1)) ($most $last))
!(let* (($list (1 2 3)) ((append $most ($last)) $list)) ($most $last))
!(chain (append $most ($last)) (1 2 3) ($most $last))

; Printing, comparing and using a state leave the program as it is: what is
; written after them is as fixed as what is written before.
(= (printed) (let (foo $a 3) (foo (println! printed) 2) yes))
!(let $r (collapse (printed)) (got $r (ran)))
!(let $r (collapse (let (foo $a 3) (foo (println! printed) 2) yes)) (got $r (ran)))
!(let $r (collapse (let (foo $a 3) (foo (println! printed) 3) yes)) (got $r (ran)))
!(let $r (collapse (let (foo $a 3) (foo (!= (note 1) (note 2)) 2) yes)) (got $r (ran)))
!(let $r (collapse (let (foo $a 3) (foo (!= (note 1) (note 2)) 3) $a)) (got $r (ran)))

; An equation added by a call is the program's when a later occurrence is
; reached: what is written there may be a call by then, and is not met before.
(= (grow $name) (progn (add-atom &self (= ($name $x) (+ $x 1))) (note $name)))
!(let $r (collapse (let (foo $a 3) (foo (grow next1) (next1 2)) $a)) (got $r (ran)))
!(let $r (collapse (let (foo $a 4) (foo (grow next2) (next2 2)) $a)) (got $r (ran)))
!(let $r (collapse (let (foo (grow next3) 3) (foo next3 (next3 2)) yes)) (got $r (ran)))
!(let $r (collapse (let* (($_ (grow next4)) ((foo (note 1) 3) (foo $a (next4 2)))) $a)) (got $r (ran)))
