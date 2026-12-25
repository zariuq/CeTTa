; index-atom, intersection-atom and subtraction-atom select an element that
; matches, so they bind what is unknown in their lists and in the index; so
; does append, whose answer can be asked for in part.

; The index of an element.
(= (places $x $l) (let $x (index-atom $l $i) $i))
(= (pairs $l) (let* (($x (index-atom $l $i)) ($y (index-atom $l $j))) (if (< $i $j) ($x $y) (empty))))
!(index-atom (a b a) 1)
!(index-atom (a b a) 3)
!(collapse (let $e (index-atom (a b a) $i) ($i $e)))
!(collapse (places a (a b a)))
!(collapse (places c (a b a)))
!(collapse (pairs (1 2 3)))
!(collapse (index-atom () $i))
!(collapse (let $e (index-atom (cons 1 5) $i) ($i $e)))
!(let $e (index-atom (cons 1 $o) 1) (got $e $o))
!(let 7 (index-atom $o 1) $o)

; Elements that two lists have in common, and what is left of one.
(= (common $a $b) (let $r (intersection-atom $a $b) (got $r $a)))
(= (left $a $b) (let $r (subtraction-atom $a $b) (got $r $a)))
!(common (1 2 2) (2 3 2 2))
!(left (1 2 2 2) (2 3 2))
!(common ((a $x)) ((a 1)))
!(common ((b $x)) ((a 1)))
!(left ((a $x) b) ((a 1)))
!(left ((c $x) b) ((a 1)))
!(common ((a $x) (a $x)) ((a 1) (a 2)))
!(common ((a $x) (a $y)) ((a 1) (a 2)))
!(common ((a 1) (a 2)) ((a $x) (a $x)))
!(left ((p $x) (q $x)) ((p 1) (q 2)))
!(collapse (intersection-atom ((a $x)) ((a 1) (a 2))))

; The lists whose concatenation is wanted.
(= (split $l) (let $l (append $a $b) ($a $b)))
(= (after $l) (let $l (append (1 2) $o) (rest $o)))
!(collapse (split (1 2)))
!(collapse (split (cons 1 5)))
!(after (1 2 3 4))
!(after (1 2))
!(collapse (after (1 3)))
!(collapse (after (1)))
!(let (cons $h $t) (append (1 2) $o) ($h $t $o))
!(let (cons $h $t) (append () $o) ($h $t $o))
!(let 5 (append () $o) $o)
!(let ($x 2) (append $o (2)) ($o $x))
