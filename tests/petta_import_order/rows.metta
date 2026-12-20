; Adds rows through a function the specializer specializes for each argument that
; names a function.
(= (add-row $f) (add-atom &self (row $f ($f 1))))
(= (beta $x) $x)
(= (delta $x) $x)
!(add-row alpha)
!(add-row beta)
!(add-row gamma)
!(add-row delta)
!(add-row epsilon)
