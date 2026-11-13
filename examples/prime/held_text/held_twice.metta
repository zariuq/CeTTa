; A held argument used twice, with a two-way choice inside: one shared
; choice, two independent ones, or the text twice.
(= (two) 1)
(= (two) 2)
(: same (-> Atom %Undefined%))
(= (same $x) $x)
(: twice (-> Atom %Undefined%))
(= (twice $x) (pair (same $x) (same $x)))
(= (twice-value $x) (pair $x $x))
!(twice (two))
!(twice-value (two))
