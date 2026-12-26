; What a collected match reads as a call is what is written as one.  A value
; that spells a call is an answer, or data, however it came into the text; a
; call written in the text runs, in a superposed list and in the pattern of a
; let or a case as well.  Each program stands beside its twin, where the other
; reading is the right one.
(= (one $n) (got $n))
(= (several $n) (superpose (a (b b))))
(= (kept-as $w) (match &self (item $m) $w))
(= (kept-one $k) (match &self (item $m) (one $k)))
(= (kept-part (part $w)) (match &self (item $m) $w))
(= (keep-all $w) (match &self (item $m) (add-atom &self (took $w))))
(= (add-written) (let $x (superpose ((one 1) 2)) (add-atom &self (took $x))))
(= (add-each $l) (let $x (superpose $l) (add-atom &self (took $x))))
; Pure functions: the numbers from $n down to 0, and an addition of each, as
; data.
(= (upto $n) (if (< $n 0) (empty) $n))
(= (upto $n) (if (< $n 1) (empty) (let $m (- $n 1) (upto $m))))
(= (writes $n) (if (< $n 0) (empty) (quote (add-atom &self (took $n)))))
(= (writes $n) (if (< $n 1) (empty) (let $m (- $n 1) (writes $m))))
(= (run-writes) (let* (($s (writes 1))) (match &self (item $m) $s)))
(= (tick $x $a) (+ $a 1))
(= (tock $a $x) (+ $a 1))
; What was added since the last question, sorted, which is taken out again.
(= (added) (let $l (msort (collapse (match &self (took $t) $t)))
             (let $gone (collapse (match &self (took $t) (remove-atom &self (took $t)))) $l)))
(item 1)
(item 2)
(call (one 1))
(calls ((one 1) (one 2)))
(sum (+ 1 1))
(truth (== 1 1))
(form (and p q))
(effect (add-atom &self (took 1)))
(nothing (empty))
(edge 1 2)
(edge 2 3)

; A value as the template: made by cons, and stored in the space.
!(let $v (cons one (1)) (collapse (match &self (item $m) $v)))
!(match &self (call $v) (collapse (match &self (item $m) $v)))
!(collapse (match &self (item $m) (one 1)))
!(match &self (call $v) (collapse (match &self (item $m) (k $v $m))))
!(match &self (call $v) (collapse (match &self (item $m) (match &self (item $o) $v))))
!(match &self (call $v) (collapse (kept-as $v)))
!(collapse (kept-one 1))
!(match &self (call $v) (collapse (kept-part (part $v))))
!(match &self (call $v) (collapse (match &self (item $m) (case $m ((1 $v))))))
!(collapse (match &self (item $m) (case $m ((1 (one 1))))))
!(match &self (call $v) (collapse (match &self (item $m) (if (== $m 1) $v no))))
!(match &self (sum $v) (collapse (match &self (item $m) (let $x $v (k $x $m)))))
!(collapse (match &self (item $m) (let $x (+ 1 1) (k $x $m))))

; `(empty)` ends a branch where it is written; a value spelled so is an answer.
!(match &self (nothing $v) (collapse (match &self (item $m) (if (== $m 1) $v no))))
!(match &self (nothing $v) (collapse (match &self (item $m) (if (== $m 1) $m $v))))
!(match &self (nothing $v) (collapse (match &self (item $m) (if (== $m 1) $v (empty)))))
!(collapse (match &self (item $m) (if (== $m 1) (empty) no)))
!(collapse (match &self (item $m) (if (== $m 1) $m (empty))))

; An effect that is only data changes nothing, and one that is written does.
!(match &self (effect $v) (let $l (collapse (match &self (item $m) $v)) ($l (added))))
!(let $l (collapse (match &self (item $m) (add-atom &self (took 1)))) ($l (added)))
!(match &self (effect $v) (let $l (collapse (match &self (item $m) (let $x $v 1))) ($l (added))))
!(let $l (collapse (match &self (item $m) (let $x (add-atom &self (took 1)) 1))) ($l (added)))
!(match &self (effect $v) (let $l (collapse (match &self (item $m) (if (== $m 1) $v (empty)))) ($l (added))))
!(match &self (effect $v) (let $l (collapse (match &self (item $m) (progn $v 1))) ($l (added))))
!(match &self (effect $v) (let $l (collapse (kept-as $v)) ($l (added))))
!(match &self (effect $v) (let $n (size-atom (collapse (match &self (item $m) $v))) ($n (added))))
!(match &self (effect $v) (let $l (collapse (let $x (superpose (1 2)) $v)) ($l (added))))
!(match &self (effect $v) (let $l (collapse (let* (($x (match &self (item $m) $m))) $v)) ($l (added))))
!(match &self (effect $v) (let $n (foldall tick (match &self (item $m) $v) 0) ($n (added))))
!(match &self (effect $v) (let $l (collapse (match &self (item $m) $v))
                            (let $q (collapse (let $x (superpose $l) $x)) ($q (added)))))
!(match &self (effect $v) (let $l (collapse (match &self (item $m) $m))
                            (let $q (collapse (let $x (superpose $l) $v)) ($q (added)))))
!(match &self (effect $v) (let $l (collapse (match &self (item $m) $m))
                            (let $n (size-atom (collapse (let $x (superpose $l) $v))) ($n (added)))))
!(match &self (call $v) (let $l (collapse (match &self (item $m) $m)) (collapse (let $x (superpose $l) $v))))

; The same for the answers of a function that a let* hands on one by one: an
; answer that is an addition stays data, whether it is the template, does not
; fit the binding, or is not there at all.  The additions that are written are
; made once for each solution.
!(let $n (size-atom (collapse (let* (($s (writes 1))) (match &self (item $m) $s)))) ($n (added)))
!(let $n (size-atom (collapse (run-writes))) ($n (added)))
!(let $n (size-atom (collapse (let* (($s (upto 1))) (match &self (item $m) (add-atom &self (took $s)))))) ($n (added)))
!(let $n (size-atom (collapse (let* (($s (writes 1))) (match &self (item $m) (let $_ (add-atom &self (took $m)) $s))))) ($n (added)))
!(let $n (size-atom (collapse (let* (((other $x) (writes 1))) (match &self (item $m) (add-atom &self (took $m)))))) ($n (added)))
!(let $n (size-atom (collapse (let* ((1 (upto 1))) (match &self (item $m) (add-atom &self (took $m)))))) ($n (added)))
!(let $n (size-atom (collapse (let* (($s (writes -1))) (match &self (item $m) (add-atom &self (took $m)))))) ($n (added)))
!(let $l (collapse (let* (($s (writes 1))) (match &self (item $s) (add-atom &self (took $s))))) ($l (added)))
!(let $l (collapse (let* (($s (upto 1))) (match &self (item $s) (add-atom &self (took $s))))) ($l (added)))

; What an addition names is stored as it stands, a call too.
!(match &self (form $f) (let $l (collapse (match &self (item $m) (add-atom &self (took $f)))) ($l (added))))
!(match &self (form $f) (let $l (collapse (keep-all $f)) ($l (added))))
!(let $l (collapse (match &self (item $m) (add-atom &self (took (one $m))))) ($l (added)))

; The elements of a superposed list: a written call is evaluated, a value not.
!(let $l (collapse (let $x (superpose ((one 1) 2)) (add-atom &self (took $x)))) ($l (added)))
!(match &self (calls $c) (let $l (collapse (let $x (superpose $c) (add-atom &self (took $x)))) ($l (added))))
!(match &self (call $v) (let $l (collapse (let $x (superpose ($v (one 2))) (add-atom &self (took $x)))) ($l (added))))
!(match &self (call $v) (let $l (collapse (let $x (superpose ($v 2)) (add-atom &self (took $x)))) ($l (added))))
!(let $l (collapse (add-written)) ($l (added)))
!(match &self (calls $c) (let $l (collapse (add-each $c)) ($l (added))))
!(size-atom (collapse (let $x (superpose ((several 1) 2)) (add-atom &self (took $x)))))
!(added)
!(size-atom (collapse (let $x (superpose ((one 1) 2)) (add-atom &self (took $x)))))
!(added)
!(let $s (add-atom &self (took (one 1)))
   (let $t (add-atom &self (took (got 1)))
     (let $l (collapse (let $x (superpose ((one 1) 2)) (remove-atom &self (took $x)))) (added))))

; The pattern of a let or a case is evaluated, that of a match is not.
!(collapse (match &self (call $c) (let (one $k) $c $k)))
!(collapse (match &self (call $c) (let (is $k) (is $c) $k)))
!(collapse (match &self (call $c) (case $c (((one $k) (k $k)) ($o no)))))
!(collapse (match &self (call $c) (case $c (((one $k) (k $k))))))
!(collapse (match &self (call $c) (case $c (((one $k) (k $k)) ($o (empty))))))
!(collapse (match &self (item $c) (case $c ((1 yes) ($o (empty))))))
!(collapse (match &self (calls $c) (case $c ((($a $b) ($b $a)) ($o (empty))))))
!(collapse (match &self (call (one $k)) $k))
!(let $l (collapse (let (one $k) (superpose ((one 1) (got 2))) (add-atom &self (took $k)))) ($l (added)))
; The same over a list that is long enough to be joined with the relation.
!(sort-atom (collapse (let (one $k) (superpose ((got 1) (got 2) (got 3) (got 1) (got 1) (got 1) (got 1) (got 1) (got 1)
                                                (got 1) (got 1) (got 1) (got 1) (got 1) (got 1) (got 1) (got 1)))
                        (match &self (edge $k $j) ($k $j)))))

; A test that is a value is no comparison.
!(match &self (truth $b) (collapse (match &self (item $m) (if $b $m (empty)))))
!(match &self (truth $b) (collapse (match &self (item $m) (if (and (== $m 1) $b) $m (empty)))))
!(collapse (match &self (item $m) (if (and (== $m 1) (== 1 1)) $m (empty))))
; One that is an expression is not run, whatever the match binds in it.
!(collapse (let $t (quote (== $m 1)) (match &self (item $m) (if $t $m (empty)))))
!(collapse (let $t (quote (== $m 1)) (match &self (item $m) (if $t (empty) $m))))
!(let $t (quote (== $m 1)) (match &self (item $m) (if $t (empty) $m)))
