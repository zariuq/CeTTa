; A program may define a word that PeTTa's library has and HE does not.  In HE
; the definition is a function like any other: called directly, bound by let*,
; as an argument and as the last call of a recursion.  A call with another
; number of arguments has no equation and stays as it is.

; Defined and called with the word's own number of arguments.
(= (transaction $x) (mine $x))
(= (transaction-bound $x) (let* (($a (h $x $x)) ($b (transaction $a))) (pair $a $b)))
(= (transaction-last $n $x) (if (== $n 0) (transaction $x) (transaction-last (- $n 1) $x)))
!(transaction (h 3 1))
!(transaction-bound 7)
!(got (transaction (h 3 1)))
!(transaction-last 2 (h 3 1))

(= (sort $x) (mine $x))
(= (sort-bound $x) (let* (($a (h $x $x)) ($b (sort $a))) (pair $a $b)))
(= (sort-last $n $x) (if (== $n 0) (sort $x) (sort-last (- $n 1) $x)))
!(sort (h 3 1))
!(sort-bound 7)
!(got (sort (h 3 1)))
!(sort-last 2 (h 3 1))

(= (current-time) (mine))
(= (current-time-bound $x) (let* (($a (h $x $x)) ($b (current-time))) (pair $a $b)))
!(current-time-bound 7)

(= (library $x) (mine $x))
(= (library-bound $x) (let* (($a (h $x $x)) ($b (library $a))) (pair $a $b)))
!(library-bound 7)

; Defined with another number of arguments.
(= (with_mutex $x) (mine $x))
(= (with_mutex-bound $x) (let* (($a (h $x $x)) ($b (with_mutex lock $a))) (pair $a $b)))
(= (with_mutex-last $n $x) (if (== $n 0) (with_mutex lock $x) (with_mutex-last (- $n 1) $x)))
!(with_mutex lock (h 3 1))
!(with_mutex-bound 7)
!(got (with_mutex lock (h 3 1)))
!(with_mutex-last 2 (h 3 1))
!(with_mutex (h 3 1))

(= (decons $x $y) (mine $x $y))
(= (decons-bound $x) (let* (($a (h $x $x)) ($b (decons $a))) (pair $a $b)))
(= (decons-last $n $x) (if (== $n 0) (decons $x) (decons-last (- $n 1) $x)))
!(decons (h 3 1))
!(decons-bound 7)
!(got (decons (h 3 1)))
!(decons-last 2 (h 3 1))
!(decons (h 3 1) 2)

(= (!= $x) (mine $x))
(= (!=-bound $x) (let* (($a (h $x $x)) ($b (!= $a 1))) (pair $a $b)))
(= (!=-last $n $x) (if (== $n 0) (!= $x 1) (!=-last (- $n 1) $x)))
!(!= (h 3 1) 1)
!(!=-bound 7)
!(got (!= (h 3 1) 1))
!(!=-last 2 (h 3 1))
!(!= (h 3 1))

(= (implies $x) (mine $x))
(= (implies-bound $x) (let* (($a (h $x $x)) ($b (implies True $a))) (pair $a $b)))
!(implies-bound 7)
!(implies (h 3 1))

(= (random-int $x) (mine $x))
(= (random-int-bound $x) (let* (($a (h $x $x)) ($b (random-int 1 5))) (pair $a $b)))
!(random-int-bound 7)
!(random-int (h 3 1))

; A word of Prime's is as free in HE, also where the call is open.
(= (suspension:rights $x $y) (mine $x $y))
!(suspension:rights (h 3 1) 2)
!(collapse (let (mine $a $b) (suspension:rights $q 2) $b))

; So is a word that PeTTa's translator reads as a form.
(= (first (Cons $x $xs)) $x)
(= (length Nil) 0)
(= (length (Cons $x $xs)) (+ 1 (length $xs)))
(= (append Nil $ys) $ys)
(= (append (Cons $x $xs) $ys) (Cons $x (append $xs $ys)))
(= (foldl $f $a Nil) $a)
(= (foldl $f $a (Cons $x $xs)) (foldl $f ($f $a $x) $xs))
(= (cut $x) (mine $x))
(= (catch $x) (mine $x))
(= (call $x) (mine $x))
(= (progn $x $y) (mine $x $y))
(items (Cons 1 (Cons 2 Nil)))
!(match &self (items $l) (first (append $l $l)))
!(match &self (items $l) (length (append $l $l)))
!(match &self (items $l) (foldl + 0 (append $l $l)))
!(let* (($a (cut 1)) ($b (catch $a)) ($c (call $b))) (progn $a $c))
!(match &self (items $l) (case (cut (first $l)) (((mine $x) (progn $x (call $x))))))
!(catch 1 2)
