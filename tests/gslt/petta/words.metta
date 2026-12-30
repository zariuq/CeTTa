; What the words of PeTTa unfold to, by langdef/basis/PeTTa.module. A program that
; the definition of PeTTa gives back is written with a plain comes-back. For the
; others the second text says what has become of it.
!(import! &self (library gslt_programs))
!(bind! &languages (new-space))
!(let $definition (gslt:definition-of "langdef/basis/PeTTa.module" "PeTTa" LNil) (add-atom &languages (language $definition)))
(= (unfolded $text) (match &languages (language $definition) (gslt:metta-text (gslt:unfolded-program $definition $text))))
(= (comes-back $text) (let $now (unfolded $text) (if (== $now $text) True (println! (other $text $now)))))
(= (becomes $text $other) (let $now (unfolded $text) (if (== $now $other) True (println! (other $text $now)))))

; Functions without a name.
!(comes-back "(= (adder $n) (|-> ($x) (+ $x $n)))")
!(comes-back "(= (compose $f $g) (|-> ($x) ($f ($g $x))))")
!(comes-back "(= (made-once $x) (let $k (|-> ($y) (+ $x $y)) (pair $k $k)))")
!(comes-back "(= (kept $a $l) (maplist (|-> ($x) (let ($b $c) $x (these $a $b $c))) $l))")
!(becomes "(= (called) ((|-> ($x) (+ $x 1)) 5))" "(= (called) (+ 5 1))")
!(becomes "(= (kept-apart $x) (let $z $x (|-> ($x) (pair $z $x))))" "(= (kept-apart $x) (|-> ($x1) (pair $x $x1)))")
!(becomes "(= (parts $l) (map-atom $l (|-> (($a $b)) (pair $b $a))))" "(= (parts $l) (map-atom $l (|-> ($given) (let ($a $b) $given (pair $b $a)))))")
; An error comes out of the first, and out of the second it does not.
!(comes-back "(= (each $l) (map-atom $l $x (+ $x 1)))")
!(comes-back "(= (each $l) (map-atom $l (|-> ($x) (+ $x 1))))")
!(comes-back "(= (above $l $n) (filter-atom $l (|-> ($x) (> $x $n))))")
!(comes-back "(= (sum $l) (foldl-atom $l 0 (|-> ($a $x) (+ $a $x))))")
!(comes-back "(= (sum $l $k) (foldl-atom $l 0 $a $x (+ $a (* $k $x))))")
!(becomes "(= (threes) (let $x 3 (filter-atom (1 2 3) $x True)))" "(= (threes) (filter-atom (1 2 3) $given (let 3 $given True)))")

; What CeTTa evaluates, with a program for each operand.
!(comes-back "(= (all $s) (forall (superpose $s) (|-> ($x) (> $x 0))))")
!(comes-back "(= (total) (foldall + (match &s (foo $x) $x) 0))")
!(comes-back "(= (beside) (hyperpose ((+ 1 2) (match &s (foo $y) $y))))")
!(comes-back "(= (beside $l) (hyperpose $l))")
!(comes-back "(= (alone $l) (with_mutex m (+ $l 1)))")
!(comes-back "(= (caught $x) (catch (+ $x 1)))")
!(comes-back "(= (whole $x) (transaction (add-atom &s (foo $x))))")
!(comes-back "(= (many $s) (add-atoms $s ((foo 1) (foo (+ 1 2)))))")
!(becomes "(= (undone $x) (case (catch (/ 1 $x)) (((Error $k $c) (no $k)) ($v $v))))" "(= (undone $x) (case (catch (/ 1 $x)) (((Error $k $v) (no $k)) ($v1 $v1))))")

; Data as a program.
!(comes-back "(= (run-it $e) (eval $e))")
!(comes-back "(= (run-each) (match &s (rule $e) (eval $e)))")
!(comes-back "(= (run-one $x) (let $y (+ $x 1) (eval (g $y))))")
!(becomes "(= (run-in $x) (let $y (quote (g $x)) (eval (+ $y 1))))" "(= (run-in $x) (eval (+ (g $x) 1)))")

; Spaces.
!(comes-back "(= (everything $s) (collapse (match $s $a $a)))")
!(comes-back "(= (both $k) (match &s (, (p $k $x) (q $x $y)) $y))")
!(comes-back "(= (both $k) (match &s (p $k $x) (match &s (q $x $y) $y)))")

; Names.
!(becomes "(= (join) (pair (match &s (p $y) $y) (match &s (q $y) $y)))" "(= (join) (match &s (p $y) (match &s (q $y) (pair $y $y))))")
!(becomes "(= (call-there $v) (let $h f (let ($h 2) $v yes))) (= (f $x) $x)" "(= (call-there $v) (let $v (let $f1 f ($f1 2)) yes))\n(= (f $x) $x)")
!(becomes "(= (new-names $x) (sealed ($y) (pair $x $y)))" "(= (new-names $x) (pair $x $y))")
!(becomes "(= (chosen $x) (switch $x ((1 one) (2 two) ($_ other))))" "(= (chosen $x) (case $x ((1 one) (2 two) ($_ other))))")

; Declared types.
!(comes-back "(: hold (-> Atom %Undefined%))\n(= (hold $x) (got $x))\n(= (use $y) (hold (+ 1 $y)))")
!(comes-back "(: hold (-> Atom %Undefined%))\n(= (hold $x) (got $x))\n(= (use $y) (let $m (+ $y 1) (hold $m)))")
!(comes-back "(: as-written (-> Atom Atom))\n(= (as-written $x) (let $y 1 (g $y $x)))")
!(comes-back "(: S (-> Nat Nat))\n(: plus (-> Nat Nat Nat))\n(= (plus Z $y) $y)\n(= (plus (S $x) $y) (S (plus $x $y)))")
!(comes-back "(: over (-> Number Number))\n(: over (-> String String))\n(= (over $x) $x)")
!(println! done)
