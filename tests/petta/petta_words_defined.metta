; A program may define a word of PeTTa's library.  Its definition answers calls
; with the number of arguments it was written with; a call with the number of
; arguments that the word itself has runs PeTTa's operation.

; The word's own number of arguments: the definition is not asked.
(= (transaction $x) (mine $x))
(= (transaction-bound $x) (let* (($a (h $x $x)) ($b (transaction $a))) (pair $a $b)))
(= (transaction-last $n $x) (if (== $n 0) (transaction $x) (transaction-last (- $n 1) $x)))
!(transaction (h 3 1))
!(transaction-bound 7)
!(got (transaction (h 3 1)))
!(transaction-last 2 (h 3 1))

; Another number of arguments.
(= (sort $x $y) (mine $x $y))
(= (sort-bound $x) (let* (($a (h $x $x)) ($b (sort $a))) (pair $a $b)))
(= (sort-last $n $x) (if (== $n 0) (sort $x) (sort-last (- $n 1) $x)))
!(sort (h 3 1))
!(sort-bound 7)
!(got (sort (h 3 1)))
!(sort-last 2 (h 3 1))
!(sort (h 3 1) 2)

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
