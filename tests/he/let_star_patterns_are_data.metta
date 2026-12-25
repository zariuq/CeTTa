; HE reads let* as nested lets. The pattern of a binding is data in both: it
; meets the value as it is written, also where one of its parts is headed by a
; function of the program.
(= (z 1) one)
(= (z 2) two)
(= (w $x) (mine $x))

; The value is an answer of w, so it no longer has the head w.
(= (whole $x) (let* (((w $a) (w $x))) (got $a)))
(= (whole-let $x) (let (w $a) (w $x) (got $a)))
!(collapse (whole 1))
!(collapse (whole-let 1))

; Below another constructor.
(= (part $x) (let* (((p (z $a)) (p $x))) (got $a)))
(= (part-let $x) (let (p (z $a)) (p $x) (got $a)))
!(collapse (part two))
!(collapse (part-let two))

; In a later binding, over a value bound before.
(= (later $x) (let* (($k $x) ((p $b (z $a)) (p 0 $k))) (got $a $b)))
(= (later-let $x) (let $k $x (let (p $b (z $a)) (p 0 $k) (got $a $b))))
!(collapse (later one))
!(collapse (later-let one))

; A call that no equation answers stays as it is, and the pattern finds it.
!(collapse (part (z 7)))
!(collapse (part-let (z 7)))
!(collapse (later (z 7)))
!(collapse (later-let (z 7)))

; No equation has this head: constructors on both sides.
(= (plain $x) (let* (((c (d $a) $b) (c (d $x) 5)) ($r (got $a $b))) $r))
(= (plain-let $x) (let (c (d $a) $b) (c (d $x) 5) (let $r (got $a $b) $r)))
!(collapse (plain 4))
!(collapse (plain-let 4))

; Written at the top level.
!(collapse (let* (((w $a) (w 1))) (got $a)))
!(collapse (let* (((p (z $a)) (p two))) (got $a)))
