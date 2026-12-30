; A call may have no answer. An operand, a let and a condition then have none
; either, and so has the function they stand in. An arm Empty of a case takes
; it: that of the nearest case, over any number of calls between.

(= (even $n) (if (== (% $n 2) 0) $n (empty)))
(= (name 1) one)
(= (name 2) two)
(= (name (of $x)) $x)
(= (two) 1)
(= (two) 2)

; Operands, lets and conditions pass it on, and a branch that has none.
(= (operand $n) (case (+ 1 (even $n)) ((Empty none) ($x (some $x)))))
(= (named $n) (case (let $x (even $n) (pair $x $n)) ((Empty none) ($p $p))))
(= (condition $n) (case (if (> (even $n) 2) more less) ((Empty none) ($w $w))))
(= (branch $n) (case (if (> $n 2) (even $n) $n) ((Empty none) ($x (some $x)))))
!(operand 4)
!(operand 3)
!(named 6)
!(named 5)
!(condition 4)
!(condition 2)
!(condition 1)
!(branch 1)
!(branch 3)

; The nearest arm takes it, and an arm does not take its own.
(= (inner $n) (case (even $n) ((Empty inside) ($x $x))))
(= (outer $n) (case (inner $n) ((Empty outside) ($x (out $x)))))
(= (again $n) (case (even $n) ((Empty (even 5)) ($x $x))))
(= (outside $n) (case (again $n) ((Empty outside) ($x (out $x)))))
(= (within $n) (case (case (even $n) ((Empty (even (+ $n 1))) ($x $x))) ((Empty lost) ($y (found $y)))))
!(outer 3)
!(outside 3)
!(outside 4)
!(within 3)
!(within 4)

; A value that no arm fits gives none, and Empty stands among other arms.
(= (only $x) (case $x ((2 two) ((of $y) $y))))
(= (among $n) (case (only $n) ((two second) (Empty none) ($x (other $x)))))
!(among 2)
!(among (of 7))
!(among 3)

; The arm reads what was there before the key.
(= (kept $n $sum) (let $more (* $sum 2)
  (case (let $sum2 (+ $sum $n) (even (+ $sum2 (* 0 $more)))) ((Empty (held $n $sum $more)) ($x (added $x $sum))))))
!(kept 3 5)
!(kept 3 4)

; In every step of a loop, and at the end of a recursion that waits.
(= (count $n $a) (if (== $n 0) $a (count (- $n 1) (case (even $n) ((Empty $a) ($x (+ $a 1)))))))
(= (down $n) (if (== $n 0) (empty) (+ 1 (down (- $n 1)))))
(= (bottom $n) (case (down $n) ((Empty bottom) ($x $x))))
(= (levels $n) (if (== $n 0) (empty) (case (levels (- $n 1)) ((Empty 0) ($x (+ $x 1))))))
!(count 1001 0)
!(bottom 300)
!(levels 300)
!(levels 1)

; Either operand may have none.
(= (tree $n) (if (< $n 1) (empty) (if (== $n 1) 1
  (case (+ (tree (- $n 1)) (tree (- $n 2))) ((Empty $n) ($x $x))))))
!(tree 0)
!(tree 2)
!(tree 12)

; A key with two answers asks its arms for each, and none beside one is no answer.
(= (each) (case (two) ((Empty none) ($x (got $x)))))
(= (some-even) (case (even (two)) ((Empty none) ($x (got $x)))))
!(each)
!(some-even)

; What was done before is done once.
(= (note $n) (let $_ (add-atom &self (seen $n)) (even $n)))
(= (noted $n) (case (note $n) ((Empty none) ($x (some $x)))))
!(noted 3)
!(noted 4)
!(match &self (seen $n) (was $n))

; A call that no equation takes is itself the value. A variable arm takes a
; missing answer too: its variable is then the word Empty, which has no answer
; where it is evaluated.
(= (naming $n) (case (name $n) ((Empty unnamed) ($x (is $x)))))
(= (any $n) (case (even $n) (($x (saw $x)))))
(= (blind $n) (case (even $n) (($x seen))))
(= (tried $n) (case (any $n) ((Empty nothing) ($x $x))))
!(naming 1)
!(naming 3)
!(naming (of name))
!(tried 4)
!(tried 3)
!(blind 4)
!(blind 3)
!(case (operand (even 3)) ((Empty none) ($x $x)))

; An error is a value. That of an operand comes before the missing answer of
; a later one, and where the type of what is written does not fit, before all.
(= (text $n) "text")
(: length (-> String Number))
(= (length $s) (if (== $s "text") 4 (empty)))
(= (wrong $n) (case (+ (name $n) 1) ((Empty none) ($x (got $x)))))
(= (late $n) (case (+ (text $n) (even $n)) ((Empty none) ($x (got $x)))))
(= (early $n) (case (+ (even $n) (text $n)) ((Empty none) ($x (got $x)))))
(= (given $s $n) (case (+ (even $n) $s) ((Empty none) ($x (got $x)))))
(= (counted $s $n) (case (< (length $s) (even $n)) ((Empty none) ($x (got $x)))))
(= (alike $n) (case (== (text $n) (even $n)) ((Empty none) ($x (got $x)))))
!(wrong 1)
!(case (late 3) (((Error $where $why) (failed $why)) ($x $x)))
!(early 3)
!(given 1 3)
!(case (given "s" 3) (((Error $where $why) (failed $why)) ($x $x)))
!(counted "text" 6)
!(counted "text" 3)
!(counted "s" 6)
!(alike 3)
