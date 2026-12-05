; A rival clause that spells the argument as a symbol adds no test below
; the cell: the cons clause answers beside it.
(= (diag (cons a $xs) $other) first)
(= (diag q z) second)
!(collapse (diag (a b c) (b c)))
!(collapse (diag q z))
!(collapse (diag (b c) (b c)))
