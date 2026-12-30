; Collapse inside a weighted read collects the inner answers without hanging
; on externalized equation choices, drops inner factors at the collection
; boundary, and preserves outer factors around the collection.
(=w (rate $x) $x 2)
!(weight:read (algebra 0 1 + *) (collapse (superpose (3 4))))
!(weight:read (algebra 0 1 + *) (collapse (rate 3)))
!(weight:read (algebra 0 1 + *) (weight:where (collapse (superpose (3 4))) 5))
!(weight:read (algebra 0 1 + *) (collapse (weight:where (superpose (3 4)) 5)))
!(weight:read (algebra 0 1 + *) (collapse (weight:read (algebra 0 1 + *) (rate 3))))
