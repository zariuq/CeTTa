; A variable in the pattern of a match belongs to the whole expression: a second
; pattern with the same name asks for the same value. A let has a variable of its
; own: the value it is given does not see it, and nothing outside does.

(fact 1 3)
(p 1)
(q 1)
(q 2)

(= (joined) (let $a (match &self (p $x) $x) (match &self (q $x) ($a $x))))
(= (apart) (let $a (let $w 1 $w) (match &self (q $w) ($a $w))))
(= (named $w) (match &self (q $w) (found $w)))
(= (either $b) (if $b (match &self (p $x) (first $x)) (let $x 5 (second $x))))

; One variable in two patterns.
!(let $a (match &self (p $x) $x) (match &self (q $x) ($a $x)))
!(joined)
!(let $a (match &self (p $x) $x) (seen $a $x))

; The variable of a let and one of the same name in its value.
!(let $w (match &self (fact $z $w) (tri $z $w)) (res $w))
!(let $z (match &self (fact $z $w) $w) (res $z))
!(let* (($w (match &self (fact $z $w) (tri $z $w)))) (res $w))

; After the let its name is free again, for a match and for another let.
!(apart)
!(pair (let $a 1 $a) (let $a 2 $a))
!(pair (let $x 7 $x) (match &self (q $x) $x))

; Inside of a let the name stands for the value it has there.
!(named 2)
!(let $w 2 (match &self (q $w) (found $w)))

; Each branch of an if has names of its own, and what stands behind it too.
!(either True)
!(either False)
!(pair (either True) (let $x 6 $x))
