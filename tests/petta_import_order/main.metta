; A space's rows keep the order they were added in, and an import does not move
; them: not directly, not through another file, not with equations defined later.
!(import! &self nested)
!(println! (nested (collapse (match &self (row $f $value) $f))))
!(add-row zeta)
(= (alpha $x) (+ 1 $x))
!(println! (defined-later (collapse (match &self (row $f $value) $f))))
