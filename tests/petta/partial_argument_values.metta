; A partial application holds the values of its argument occurrences: a
; variable's value is held as it is and never run again, whatever calls its
; expression spells.
(= (keep $k $a $x) (got $k $a $x))
(= (my-apply $f $a $x) ($f $a $x))
!(let $k (quote (+ 1 2)) (my-apply (keep $k) a b))
!(let $k (quote (+ 1 2)) (keep $k))
!(let $k (quote (Q (+ 1 2))) ((keep $k) a b))
!(let $g (quote (CPU F (* 2 3) o)) (let $p (keep 7 $g) ($p z)))
!(let $k (quote (+ 1 2)) (collapse (foldl-atom (1 2) () $acc $x (cons-atom ((keep $k) $acc $x) ()))))
; The argument it holds may itself be written as a call: each answer of that
; call makes a partial application, wherever in a body it stands.
(= (either $x) (superpose ($x other)))
(= (apply-to $x $f) ($f a $x))
(= (in-case $source $k)
   (case $source (((One $x) (apply-to $x (keep (either $k)))) ($_ none))))
(= (in-if $x $k) (if (== $x 1) (apply-to $x (keep (either $k))) none))
(= (in-let $x $k) (let $f (keep (either $k)) (apply-to $x $f)))
(= (in-call $x $k) (apply-to $x (keep (either $k))))
!(collapse (in-case (One 1) 5))
!(collapse (in-case Two 5))
!(collapse (in-if 1 5))
!(collapse (in-let 1 5))
!(collapse (in-call 1 5))
