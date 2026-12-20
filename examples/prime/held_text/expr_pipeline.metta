; Expressions as data: a pipeline takes them apart, rebuilds them and counts
; their parts, through a helper with no declaration.
(: as-data (-> Atom %Undefined%))
(= (as-data $e) $e)
(= (mirror ($op $a $b)) ($op $b $a))
(: rebuild (-> Atom %Undefined%))
(= (rebuild $e) (mirror $e))
(: parts (-> Atom Number))
(= (parts $e) (size-atom $e))
!(rebuild (- 10 3))
!(parts (- 10 3))
!(as-data (- 10 3))
; Under stays the pattern can read all three fields of the returned value.
; Compare a Proc return, which preserves the same expression in both modes.
!(mirror (as-data (- 10 3)))
(: as-written (-> Atom Proc))
(= (as-written $e) $e)
!(mirror (as-written (- 10 3)))
