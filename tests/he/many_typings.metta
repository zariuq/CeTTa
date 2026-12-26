; A call is typed by the parts of its arguments.  An expression whose parts have
; two types each has a type for every choice of theirs, 2^n of n parts; which of
; them a parameter takes is found part by part, whatever n is.  What is too much
; to be tried is an error of that one call, and the program goes on.

(: w W1)
(: w W2)
(: second W2)
(: other V)

; `$n` times `$x` before the parts of `$rest`.
(= (times $n $x $rest)
   (if (== $n 0) $rest (times (- $n 1) $x (cons-atom $x $rest))))
; `$n` times `(pair $x ..)` around `$rest`.
(= (around $n $x $rest)
   (if (== $n 0) $rest (around (- $n 1) $x (pair $x $rest))))

(= (after $n) $n)

; What a call answers, by kinds, each kind once.
(: kinds (-> Atom %Undefined%))
(= (kinds $call)
   (let $answers
     (collapse (case $call
       (((Error $at (BadArgType $place $wanted $given)) wrong)
        ((Error $at (TypeSearchLimit $limit)) limit)
        ($value (value $value)))))
     (let $each (unique-atom $answers) (superpose $each))))

; Every part at its second type.
!(let $types (times 33 W2 ()) (add-atom &self (: all33 (-> $types Number))))
!(let $types (times 200 W2 ()) (add-atom &self (: all200 (-> $types Number))))
(= (all33 $x) (size-atom $x))
(= (all200 $x) (size-atom $x))
!(let $w (times 33 w ()) (all33 $w))
!(let $w (times 200 w ()) (all200 $w))
; One part of another type, the last, the first.
!(let $w (times 32 w (other)) (kinds (all33 $w)))
!(let $w (times 32 w ()) (let $v (cons-atom other $w) (kinds (all33 $v))))
; All parts have a type, and one of them the wrong one: what is said ends with
; the limit.
!(let $types (times 32 W2 (V)) (add-atom &self (: last33 (-> $types Number))))
(= (last33 $x) never)
!(let $w (times 33 w ()) (kinds (last33 $w)))
!(after 1)

; Parts that share a type: which one the first parts have is known at the last.
!(let $types (times 33 $a ()) (add-atom &self (: same33 (-> $types $a))))
!(let $types (times 200 $a ()) (add-atom &self (: same200 (-> $types $a))))
(= (same33 $x) second)
(= (same200 $x) second)
!(let $w (times 32 w (second)) (same33 $w))
!(let $w (times 199 w (second)) (same200 $w))
!(let $w (times 32 w (other)) (kinds (same33 $w)))
; An equality asks for one type of both sides.
!(let $w (times 33 w ()) (== $w $w))
!(let $w (times 32 w (second)) (let $v (times 33 w ()) (== $v $w)))

; The type that a call needs is found through the calls around it.
!(let $types (times 33 W2 ()) (add-atom &self (: made33 (-> $types Made))))
(: thing Made)
(= (made33 $x) thing)
(: takes (-> Made Number))
(= (takes $x) 7)
!(let $w (times 33 w ()) (takes (made33 $w)))
(: refuses (-> V Number))
(= (refuses $x) never)
!(let $w (times 33 w ()) (kinds (refuses (made33 $w))))

; Many arguments, each of two types.
!(let $types (times 200 W2 (Number)) (let $type (cons-atom -> $types) (add-atom &self (: args200 $type))))
!(let $w (times 200 w ()) (let $call (cons-atom args200 $w) (collapse (get-type $call))))
!(let $w (times 199 w (other)) (let $call (cons-atom args200 $w) (collapse (get-type $call))))

; Pairs within pairs: the type is as deep as the value.
(: pair (-> $a $b (Pair $a $b)))
(: ends (-> $p Number))
(= (ends (pair $x $y)) (ends $y))
(= (ends second) 5)
!(let $p (around 20 w second) (ends $p))

!(after 2)
