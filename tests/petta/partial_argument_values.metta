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
; A call that a loop ends in may lack an argument, and have a call among those
; it has: it is that partial application, wherever the loop's answer goes. With
; an argument too many it is an error.
(= (add3 $a $b $c) (+ $a (+ $b $c)))
(= (turned $xs $acc) (if (== $xs ()) $acc (let ($x $more) (decons-atom $xs) (turned $more (cons-atom $x $acc)))))
(= (split $n $xs $acc)
   (if (== $n 0) (add3 (turned $acc ()) $xs)
     (let ($x $more) (decons-atom $xs) (split (- $n 1) $more (cons-atom $x $acc)))))
(= (parts $n $xs) (let (add3 $front $back) (split $n $xs ()) (front $front back $back)))
(= (sum-after $n $k $extra) (if (== $n 0) (add3 (+ $k 1) $extra) (let $m (- $n 1) (sum-after $m $k $extra))))
(= (sum-of $k) (let $f (sum-after 1 $k 10) ($f 100)))
(= (too-many $n $k) (if (== $n 0) (add3 (+ $k 1) 1 2 3) (let $m (- $n 1) (too-many $m $k))))
!(split 2 (a b c d) ())
!(collapse (parts 2 (a b c d)))
!(collapse (sum-of 1))
!(catch (too-many 1 5))
