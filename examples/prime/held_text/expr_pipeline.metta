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
!(mirror (as-data (- 10 3)))
