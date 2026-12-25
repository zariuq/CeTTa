; In an equation's head and in a case arm a function runs, and the argument
; meets its answer.  An expression that no function heads is matched as it
; stands, and so is a special form's: only functions run in a pattern.
(= (double $x) (* 2 $x))

; A function PeTTa provides, whatever its name.
(= (by-max (max 1 2)) yes)
(= (by-max 1) one)
!(by-max 2)
!(by-max 1)
!(collapse (by-max 3))
!(collapse (by-max (quote (max 1 2))))
(= (by-sort (sort (3 1 2))) yes)
!(by-sort (1 2 3))
!(collapse (by-sort (3 1 2)))
; Given fewer arguments than it takes, its answer is the function that waits.
(= (by-partial (max 1)) yes)
!(by-partial (max 1))
!(collapse (by-partial (max 2)))
!(collapse (by-partial (quote (max 1))))
; A function of the program.
(= (by-double (double 2)) yes)
!(by-double 4)
!(collapse (by-double (quote (double 2))))
; A name nobody defines.
(= (by-pair (pair 1 2)) yes)
!(by-pair (pair 1 2))
!(collapse (by-pair 2))

; The arms of a case.
!(case 2 (((max 1 2) yes) ($_ no)))
!(case 1 (((max 1 2) yes) ($_ no)))
!(case (quote (max 1 2)) (((max 1 2) yes) ($_ no)))
!(case (1 2) (((sort (2 1)) yes) ($_ no)))
!(case (2 1) (((sort (2 1)) yes) ($_ no)))
!(case 4 (((double 2) yes) ($_ no)))
!(case (pair 1 2) (((pair $x $y) ($y $x)) ($_ no)))

; A special form's expression.
(= (parts (if $x $y)) (if-parts $x $y))
(= (parts (case $x $y)) (case-parts $x $y))
(= (parts (once $x)) (once-part $x))
(= (parts $_) other)
!(once (parts (quote (if 7 2))))
!(once (parts (quote (case 7 ((7 seven))))))
!(once (parts (quote (once 7))))
!(once (parts (quote (when 7 2))))
!(case (quote (if 7 2)) (((if $x $y) (got $x $y)) ($_ no)))
!(case (quote (collapse 7)) (((collapse $x) (got $x)) ($_ no)))
!(case (quote (when 7 2)) (((if $x $y) (got $x $y)) ($_ no)))
