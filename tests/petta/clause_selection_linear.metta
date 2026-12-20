; A clause whose argument is a cons cell keeps its answers when a rival
; clause spells that argument as a list: the rival adds tests below the
; cell, which the cell's clause does not take part in.
(= (diag (cons a $xs) $other) first)
(= (diag (a b c) (b z)) second)
!(collapse (diag (a b c) (b c)))
!(collapse (diag (a b c) (b z)))
!(collapse (diag (a q) (b z)))
