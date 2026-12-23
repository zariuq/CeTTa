; Binding-sensitive controls and result-shape controls for HE consumers.
(= (bindy $v) (unify $v 5 ok nok))
!(case (unify $y 5 ok nok) ((ok $y) (nok none)))
!(switch (unify $y 6 ok nok) ((ok $y) (nok none)))
!(case (bindy $z) ((ok (got $z)) (nok none)))
!(let $r (nop (unify $y 9 ok nok)) ($r $y))
; A scrutinee binding also constrains branch selection, not only its body.
!(case (unify $y 5 ok nok) (($y incorrectly-unbound) (ok correctly-bound)))
; Distinct alternatives keep distinct binding environments.
!(let $answers (collapse (case (superpose ((unify $y 1 ok nok) (unify $y 2 ok nok))) ((ok $y)))) (sort-atom $answers))
; An ordinary function returning unit still has alternatives and errors.
!(nop (empty))
!(collapse (nop (superpose (1 2))))
!(let $answers (collapse (let $_ (nop (superpose ((unify $y 1 ok nok) (unify $y 2 ok nok)))) $y)) (sort-atom $answers))
; Collapse deliberately collects values without exporting inner bindings.
!(let $r (collapse (unify $y 8 ok nok)) ($r $y))
; Ordinary let is the positive binding-propagation control.
!(let $r (unify $y 10 ok nok) ($r $y))
; However many steps down a recursion binds its caller's variable, the caller
; reads it; the variables of the steps between stay private.
(= (down $q $n) (if (== $n 0) (let $q (bottom $z) (let $z here done)) (let $x (+ $n 1) (down $q (- $n 1)))))
!(let $r (down $q 20) ($r $q))
!(collapse (down (bottom there) 20))
; Two equations at every step, each with its own binding of that variable.
(= (either $q $n) (if (> $n 0) (let $x (s $n) (either $q (- $n 1))) (empty)))
(= (either $q $n) (if (< $n 2) (let $q (at $n) found) (empty)))
!(let $answers (collapse (let $r (either $q 5) ($r $q))) (sort-atom $answers))
; What the caller's variable or the answer holds is bound for them two calls
; later as well.
(= (hold $q) (let $q (box $inner) (fill $inner (kept $other) $other)))
(= (fill $inner $answer $other) (let $n 1 (filled $inner $answer $other)))
(= (filled $inner $answer $other) (let $inner gold (let $other silver $answer)))
!(let $r (hold $q) ($r $q))
; A call that no equation reduces keeps what its variables were bound to.
(= (stuck $q $n) (let $q (g $n) (nowhere $q $n)))
!(let $r (stuck $q 2) ($r $q))
; A head binds the caller's variable though its body never mentions it.
(= (outer $n) (let $r (inner $q) ($r $q $n)))
(= (inner (box gold)) (last step))
(= (last $x) (let $y $x (was $y)))
!(outer 1)
; So does each of several equations.
(= (coin heads) (last heads))
(= (coin tails) (last tails))
!(let $answers (collapse (let $r (coin $q) ($r $q))) (sort-atom $answers))
; Keep the explicit error last: file runners may stop after reporting it.
!(nop (Error probe reason))
