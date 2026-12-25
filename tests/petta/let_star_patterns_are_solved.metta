; PeTTa reads let* as nested lets too, and there the pattern of a binding is an
; expression: a part headed by a function of the program is solved.
(= (z 1) one)
(= (z 2) two)
(= (w $x) (mine $x))

(= (whole $x) (let* (((w $a) (w $x))) (got $a)))
(= (whole-let $x) (let (w $a) (w $x) (got $a)))
!(collapse (whole 1))
!(collapse (whole-let 1))

(= (part $x) (let* (((p (z $a)) (p $x))) (got $a)))
(= (part-let $x) (let (p (z $a)) (p $x) (got $a)))
!(collapse (part two))
!(collapse (part-let two))
!(collapse (part three))
!(collapse (part-let three))

(= (later $x) (let* (($k $x) ((p $b (z $a)) (p 0 $k))) (got $a $b)))
(= (later-let $x) (let $k $x (let (p $b (z $a)) (p 0 $k) (got $a $b))))
!(collapse (later one))
!(collapse (later-let one))

(= (plain $x) (let* (((c (d $a) $b) (c (d $x) 5)) ($r (got $a $b))) $r))
!(collapse (plain 4))

!(collapse (let* (((w $a) (w 1))) (got $a)))
!(collapse (let* (((p (z $a)) (p two))) (got $a)))
