; Is a function of the engine asked for a result that is known before it runs? known_results.pl states the rule.
; Written for the kernel, its driver and its tables. The three lines printed at the end must be, but for the two numbers of
; the second, which must not be 0:
;   (Examples (example:unseen-1 example:unseen-2 example:branch example:earlier example:first example:in-deep example:in-findall example:in-lit example:in-parts example:known example:once example:pattern example:through example:unseen-3))
;   (Kernel (Looked 363 23 ()))
;   (Free (Tried 58 ()))

; Against the rule.
(= (example:pattern $x) (let "ab" (str:concat $x "b") yes))
(= (example:known $x $y) (let $y (str:trim $x) yes))
(= (example:earlier $x) (let* (($y (id $x)) ($y (str:trim $x))) yes))
(= (example:first $xs) (let () (car-atom $xs) yes))
(= (example:branch $x) (case $x (((A $y) (let "ab" (str:trim $y) yes)) ($_ no))))
(= (example:in-findall $x) (let ($_one) (collapse (let ab (str:trim $x) yes)) yes))
(= (example:once $x) (let b (once (superpose ($x b))) yes))
; Against the rule, through a function that hands the result on.
(= (example:hands-on $x) (if (== $x "") "" (str:trim $x)))
(= (example:through $x) (let ab (example:hands-on $x) yes))
(= (example:pair $x) (let $y (str:trim $x) (Pair $y $x)))
(= (example:in-parts $x) (let (Pair a $z) (example:pair $x) $z))
(= (example:lit $x) (Lit (if (== $x "") "" (str:trim $x))))
(= (example:in-lit $x) (let (Lit "ab") (example:lit $x) yes))
(= (example:deep-1 $x) (S (example:lit $x)))
(= (example:deep $x) (let (S $out) (example:deep-1 $x) $out))
(= (example:in-deep $x) (let (Lit ab) (example:deep $x) yes))
; Against the rule, or not to be seen, in a form that calls what it is given.
(= (example:unseen-1 $xs) (map-atom $xs $x (let ab (str:trim $x) yes)))
(= (example:unseen-2 $x) ((|-> ($y) (let ab (str:trim $y) yes)) $x))
(= (example:unseen-3 $f $x) (let ab ($f $x) yes))
; Right.
(= (example:right-1 $x) (let $y (str:concat $x "b") (== $y "ab")))
(= (example:right-2 $x) (case (str:concat $x "b") (("ab" yes) ($_ no))))
(= (example:right-3 $x) (let true (== (str:trim $x) "ab") yes))
(= (example:right-4 $xs) (let 2 (size-atom $xs) yes))
(= (example:right-5 $x) (let $y (example:hands-on $x) (== $y "ab")))
(= (example:right-6 $x) (let ($y) (collapse (str:trim $x)) $y))
(= (example:right-7 $x) (let (Lit $y) (example:lit $x) (== $y "ab")))
(= (example:right-8 $x) (let true (str:is-all-in digit $x) yes))
(= (example:right-9 $x) (let (Lit $y) (example:deep $x) $y))
(= (example:turns $x) (let (S $out) (example:turns (S $x)) $out))

(= (example:callers $found) (unique-atom (collapse (let $one (superpose $found) (index-atom $one 1)))))

!(let (Looked $_clauses $_calls $found) (known_results (example:)) (println! (Examples (example:callers $found))))
!(println! (Kernel (known_results (kernel: check: library: literal: axiom:))))
!(println! (Free (wrong_answers)))
