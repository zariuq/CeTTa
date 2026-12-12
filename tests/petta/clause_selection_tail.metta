; A second clause cannot remove the first clause's solution.
(= (stored-tail (cons a $xs) $xs) first)
!(collapse (stored-tail (a b c) (b c)))
(= (stored-tail (a b c) (b z)) second)
!(collapse (stored-tail (a b c) (b c)))
!(collapse (stored-tail (a b c) (b z)))

