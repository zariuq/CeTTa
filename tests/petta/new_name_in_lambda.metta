; A name that text brings at run time may be one nobody has named before.
; It may stand in a lambda's body like any other name.
;
; The new names of this file stand inside strings only: the reader numbers
; every other name of a file before the first form runs.
(= (run $text) (let $code (sread $text) (eval $code)))
(= (twice $f $x) ($f ($f $x)))
(told by-let by-steps handed chosen mapped several nested)

; Bound by let and by let*, and called there.
!(run "(add-atom &self (= (by-let $x) (let $f (|-> ($u) (New-1 $u $x)) ($f 1))))")
!(run "(by-let 2)")
!(run "(add-atom &self (= (by-steps $x) (let* (($f (|-> ($u) (New-2 $u $x))) ($r ($f 1))) (got $r))))")
!(run "(by-steps 2)")

; Handed to a function that this file defines.
!(run "(add-atom &self (= (handed $x) (twice (|-> ($u) (New-3 $u)) $x)))")
!(run "(handed 7)")

; The name alone, as one of two answers of a choice.
!(run "(add-atom &self (= (chosen $x) (let $f (|-> ($u) (if (== $u 1) New-4 New-5)) (($f $x) ($f 1)))))")
!(run "(chosen 2)")

; Mapped over a list, and called once for each of several answers.
!(run "(add-atom &self (= (mapped $l) (maplist (|-> ($e) (New-6 $e)) $l)))")
!(run "(mapped (1 2 3))")
!(run "(add-atom &self (= (several $x) (let $v (superpose (1 2 $x)) (let $f (|-> ($u) (New-7 $u $v)) ($f 0)))))")
!(run "(collapse (several 3))")

; Under other new names, beside a text and a number.
!(run "(add-atom &self (= (nested $x) (let $f (|-> ($u) (New-8 (New-9 $u) \"text\" 5 New-10)) ($f $x))))")
!(run "(nested 3)")

; In no function at all.
!(run "(let $f (|-> ($u) (New-11 $u)) ($f 1))")

; What comes out is the name itself: it equals the same text read again.
!(let $new (sread "(New-1 1 2)") (== (by-let 2) $new))
!(let $new (sread "(New-1 1 3)") (== (by-let 2) $new))
