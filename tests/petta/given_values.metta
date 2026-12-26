; A value is never evaluated again: where one stands in a text that runs, it
; stands there as a constant, also when it spells a call.  Beside a value that
; is given stands the same text written in the program, which is a call.
(= (one $n) (got $n))
(= (several $n) (superpose (a (b b))))
(= (spelled $n) (cons one ($n)))
(= (kept $v) (same $v))
(= (tick $x $a) (+ $a 1))
(= (over $n) (/ $n 0))
(= (here) &self)
(= (here-and-said) (let $_ (add-atom &self (took said)) &self))
(item 1)
(item 2)
(call (one 1))
(many (several 1))
(sum (+ 1 1))
(either (if true yes no))
(effect (add-atom &self (took 1)))
; What was added since the last question, which is taken out again.
(= (added) (let $l (msort (collapse (match &self (took $t) $t)))
             (let $gone (collapse (match &self (took $t) (remove-atom &self (took $t)))) $l)))

; A switch is a case whose patterns are data: its value is matched, its arms are
; texts.  An equation for one argument is another function.
(= (switch $one) (alone $one))
!(switch 3)
!(switch 1 ((1 (kept (one 2))) ($w no)))
!(let $v (spelled 1) (switch 1 ((1 $v) ($w no))))
!(let $v (spelled 1) (switch 1 ((1 (kept $v)) ($w no))))
!(let $v (spelled 1) (switch 2 ((1 no) ($w (pair $w $v)))))
!(let $v (spelled 1) (switch $v (((one 1) data) ((got 1) evaluated) ($w $w))))
!(switch (one 1) (((one 1) data) ((got 1) evaluated) ($w $w)))
!(let $v (spelled 1) (switch $v ((($a 1) $a) ($w $w))))
!(collapse (switch (superpose (1 2 3)) ((1 one) (2 two))))
!(collapse (switch 5 ((1 one) (2 two))))
(= (switched $v) (switch $v ((1 (kept $v)) ((one $n) (kept $v)) ($w (kept (one $w))))))
!(switched (spelled 1))
!(switched 1)
!(switched 2)
!(match &self (effect $e) (let $r (switch 1 ((1 $e))) ($r (added))))

; Operations on the answers of an operand: one that is a value is one answer.
!(match &self (call $v) (collapse (superpose ($v $v))))
!(match &self (call $v) (collapse (superpose ($v (one 2)))))
!(collapse (superpose ((several 1) c)))
!(match &self (call $v) (collapse (once $v)))
!(match &self (call $v) (unique $v))
!(unique (one 1))
!(match &self (call $v) (collapse (unique (superpose ($v $v 1)))))
!(match &self (call $v) (size-atom (collapse (unique $v))))
!(match &self (call $v) (collapse (alpha-unique (superpose ($v $v)))))
!(let $v (spelled 1) (collapse (union (superpose ($v 2)) (superpose ($v)))))
!(let $v (spelled 1) (collapse (intersection (superpose ($v 2)) (superpose ($v 3)))))
!(let $v (spelled 1) (collapse (subtraction (superpose ($v 2)) (superpose (2)))))
!(match &self (call $v) (forall (superpose ($v $v)) kept))
!(match &self (call $v) (foldall tick $v 0))
!(match &self (sum $v) (foldall cons (superpose ($v $v)) ()))
!(match &self (effect $e) (let $r (collapse (unique $e)) ($r (added))))
!(match &self (effect $e) (let $r (foldall tick $e 0) ($r (added))))
!(let $v (cons over (1)) (collapse (unique (superpose ($v $v)))))
!(collapse (catch (unique (over 1))))
; Two written superposes are joined; of anything else a name of this kind is
; applied, and with no function of its own it is data.
!(collapse (union (+ 1 1) 3))
(= (joined $x) (union $x (one 1)))
!(let $v (spelled 1) (collapse (joined $v)))

; The step of a fold over numbers.
!(foldl-atom (1 2) 0 $a $x (if (== $x (+ 1 1)) 1 $a))
!(match &self (sum $v) (foldl-atom (1 2) 0 $a $x (if (== $x $v) 1 $a)))
!(let $v (cons + (1 1)) (foldl-atom (1 2) 0 $a $x (if (== $x $v) 1 $a)))
!(match &self (sum $v) (foldl-atom (1 2) 0 $a $x (if (== $x 1) $v $a)))
!(match &self (sum $v) (foldl-atom (1 2) 0 $a $x (if (== $x 2) $v $a)))
!(match &self (either $v) (foldl-atom (1 2) 0 $a $x (if (== $x 2) $v $a)))
!(match &self (sum $v) (foldl-atom (1 2) (0 0) ($a $b) $x (if (== $x 1) ($a $b) ($v $x))))
!(match &self (sum $v) (collapse (catch (foldl-atom (1 2) 0 $a $x (+ $a $v)))))
!(foldl-atom (1 2) 0 $a $x (+ $a (+ 1 1)))
!(match &self (sum $v) (foldl-atom (collapse (match &self (item $m) $m)) 0 $a $x (if (== $x $v) 1 $a)))

; The space of a match is a call's answer where the call is written.
!(collapse (match (here) (item $m) $m))
!(collapse (match (here-and-said) (item $m) $m))
!(added)
!(let $s (here) (collapse (match $s (item $m) $m)))
!(collapse (let $s (superpose (&self (here))) (match $s (item $m) $m)))
!(collapse (match (superpose (&self (here))) (item $m) $m))
!(once (match (here) (item $m) $m))
!(let $s (here) (add-atom $s (item 3)))
!(remove-atom (here) (item 3))
!(collapse (match (here) (item $m) $m))

; Lists that are joined, taken apart and mapped.
!(let $v (spelled 1) (append $v (3)))
!(append (one 1) (3))
!(let $v (spelled 1) (append (3) $v))
!(let $v (spelled 1) (let ($a $b $c) (append $z $v) (pair $b $c)))
!(match &self (call $v) (let ($h $t) (decons-atom $v) ($h (kept $t))))
!(match &self (call $v) (map-atom ($v 2) kept))
!(match &self (call $v) (map-atom (1 2) $m (pair $m $v)))
!(map-atom (1 2) $m (pair $m (one $m)))
!(match &self (call $v) (filter-atom ($v 2) $m (== $m $v)))
!(match &self (call $v) (let $f (|-> ($q) (pair $q $v)) ($f (one 2))))

; The pattern of a let that calls a function, over a list that is written and
; over values.
(= (last-of $l) (append $p ($l)))
!(let (last-of $l) (1 2 3) $l)
!(let $v (spelled 1) (let (last-of $l) (0 $v) $l))
!(let $v (spelled 1) (let (last-of $l) $v $l))

; Lists of fewer, as many and more cells than one step of append takes, whole
; and with an end of its own.
(= (upto-then $n $end) (if (== $n 0) $end (cons $n (upto-then (- $n 1) $end))))
(= (upto $n) (upto-then $n ()))
!(map-atom (0 1 511 512 513 1025 100000) $n (== (append (upto $n) (a b)) (upto-then $n (a b))))
!(append (upto 3) (cons (one 1) (upto 1)))
!(once (let $l (upto-then 600 $end) (let $r (append $l (a)) (let $end (z) (size-atom $r)))))

; is/2 that the program calls itself is given a value, which is not evaluated:
; text and a list are read as SWI-Prolog reads them, the code of a character.
(= (is-of $v) (catch (let $_ (callPredicate (Predicate (is $x $v))) $x)))
!(is-of (cons + (1 1)))
!(is-of (+ 1 1))
!(map-atom ("a" "" "ab" " " "€") $v (is-of $v))
!(map-atom ((7) (a) (-1) (55296) (1114111) (ab) ("a") (()) () (1 2) (ab 2) ((1 1))) $v (is-of $v))
!(is-of (cons 7 $o))
!(is-of (cons $o (7)))

; What a lambda is given is a value in every form of its body, and so in a
; form that reads its parts before they run.
!(match &self (call $v) ((|-> ($q) (unique $q)) $v))
!(match &self (call $v) (collapse ((|-> ($q) (match (here) (item $m) (pair $q $m))) $v)))
!(match &self (many $v) ((|-> ($q) (size-atom (collapse (match &self (item $m) $q)))) $v))
!(match &self (many $v) ((|-> ($q) (let $l (collapse (match &self (item $m) $q)) (car-atom $l))) $v))
!(match &self (many $v) (let $f (|-> ($q $r) (collapse (superpose ($q $r (one 2))))) ($f $v 1)))
!(match &self (effect $e) (let $r ((|-> ($q) (collapse (match &self (item $m) $q))) $e) ($r (added))))
!((|-> ($q) (unique (one $q))) 1)
; Names of operations of other dialects are data here, over their values.
!(match &self (call $v) ((|-> ($q) (list-of-calls (! $q) (function $q 1) (nop $q 1))) $v))
!(match &self (call $v) ((|-> ($q) (! $q)) $v))
!(match &self (call $v) ((|-> ($q) (function $q 1)) $v))
!(match &self (call $v) ((|-> ($q) (range-atom $q)) $v))
!((|-> ($q) (repeat-atom (spelled $q) 2)) 1)
