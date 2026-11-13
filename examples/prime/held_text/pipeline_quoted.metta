; The same pipeline with no Atom parameter: every call site quotes its
; formula and every equation takes the quotation apart (nine marks).
(= (add $a $b) (+ $a $b))
(= (mul $a $b) (* $a $b))
(= (op-of (quote $e)) (car-atom $e))
(= (node-count (quote $e)) (size-atom $e))
(= (first-arg (quote ($op $a $b))) $a)
(= (rename (quote (add $a $b))) (quote (plus $a $b)))
!(op-of (quote (add (mul 4 2) 3)))
!(node-count (quote (add (mul 4 2) 3)))
!(first-arg (quote (add (mul 4 2) 3)))
!(rename (quote (add (mul 4 2) 3)))
!(add (mul 4 2) 3)
