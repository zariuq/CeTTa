!(bind! &native (new-space))
!(add-atom &native (schema $x (wrap $x)))
!(assertAlphaEqualToResult
  (match &native (schema $q $body) ($q $body))
  (($a (wrap $a))))
!(match &native (schema $q $body)
  (remove-atom &native (schema $q $body)))
!(assertEqualToResult (count-atoms &native) (0))

!(bind! &native2 (new-space))
!(add-atom &native2 (schema $x (wrap $x)))
!(add-atom &native2 (schema $y (wrap $y)))
!(assertEqualToResult (count-atoms &native2) (2))
!(remove-atom &native2 (schema $z (wrap $z)))
!(assertEqualToResult (count-atoms &native2) (2))
!(assertAlphaEqualToResult
  (match &native2 (schema $q $body) ($q $body))
  (($a (wrap $a)) ($b (wrap $b))))
!(match &native2 (schema $q $body)
  (remove-atom &native2 (schema $q $body)))
!(assertEqualToResult (count-atoms &native2) (0))

!(bind! &p (new-space pathmap))
!(add-atom &p (schema $x (wrap $x)))
!(assertAlphaEqualToResult
  (match &p (schema $q $body) ($q $body))
  (($a (wrap $a))))
!(match &p (schema $q $body)
  (remove-atom &p (schema $q $body)))
!(assertEqualToResult (count-atoms &p) (0))

!(bind! &p2 (new-space pathmap))
!(add-atom &p2 (schema $x (wrap $x)))
!(add-atom &p2 (schema $y (wrap $y)))
!(assertEqualToResult (count-atoms &p2) (2))
!(remove-atom &p2 (schema $z (wrap $z)))
!(assertEqualToResult (count-atoms &p2) (2))
!(assertAlphaEqualToResult
  (match &p2 (schema $q $body) ($q $body))
  (($a (wrap $a)) ($b (wrap $b))))
!(match &p2 (schema $q $body)
  (remove-atom &p2 (schema $q $body)))
!(assertEqualToResult (count-atoms &p2) (0))

!(bind! &native3 (new-space))
!(add-atom &native3 (edge a b))
!(add-atom &native3 (edge a c))
!(assertEqualToResult (count-atoms &native3) (2))
!(match &native3 (, (edge $x $y) (edge $x $z))
  (remove-atom &native3 (edge $x $y)))
!(assertEqualToResult (count-atoms &native3) (0))

!(bind! &p3 (new-space pathmap))
!(add-atom &p3 (edge a b))
!(add-atom &p3 (edge a c))
!(assertEqualToResult (count-atoms &p3) (2))
!(match &p3 (, (edge $x $y) (edge $x $z))
  (remove-atom &p3 (edge $x $y)))
!(assertEqualToResult (count-atoms &p3) (0))

; The explicit comma syntax materializes its bindings before evaluating the
; body.  Opening provenance must survive that observation boundary so removal
; still names the stored occurrence, rather than an alpha-equivalent pattern.
!(bind! &p4 (new-space pathmap))
!(add-atom &p4 (schema $x (wrap $x)))
!(match &p4 (, (schema $q $body))
  (remove-atom &p4 (schema $q $body)))
!(assertEqualToResult (count-atoms &p4) (0))

; A prefix reader runs just the first removal. The remaining variable
; identifies the survivor even though the two atoms are variants.
!(bind! &prefix (new-space))
!(add-atom &prefix (schema $x (wrap $x)))
!(add-atom &prefix (schema $y (wrap $y)))
!(once (match &prefix (schema $q $body)
         (remove-atom &prefix (schema $q $body))))
!(get-atoms &prefix)

; A field taken from another row or another space supplies no identity
; for either of two possible targets. The same row can still be given back.
!(bind! &from (new-space))
!(bind! &to (new-space))
!(add-atom &from (note $x))
!(add-atom &from (other $x))
!(add-atom &from (other $y))
!(add-atom &to (note $x))
!(add-atom &to (note $y))
!(match &from (note $q) (remove-atom &from (other $q)))
!(match &from (note $q) (remove-atom &to (note $q)))
!(assertEqualToResult (count-atoms &from) (3))
!(assertEqualToResult (count-atoms &to) (2))
!(match &from (, (other $v) (note $w)) (remove-atom &from (other $v)))
!(assertEqualToResult (count-atoms &from) (1))

; Each call supplies a distinct capture of the same source variable.
; Neither identifying the slots nor swapping them returns the opened row.
(= (fresh-cell) (cell $x))
(= (separate (cell $x) (cell $y)) (pair $x $y))
!(bind! &captured (new-space pathmap))
!(let $p (separate (fresh-cell) (fresh-cell)) (add-atom &captured $p))
!(let $p (separate (fresh-cell) (fresh-cell)) (add-atom &captured $p))
!(match &captured (pair $l $r) (remove-atom &captured (pair $l $l)))
!(assertEqualToResult (count-atoms &captured) (2))
!(match &captured (pair $l $r) (remove-atom &captured (pair $r $l)))
!(assertEqualToResult (count-atoms &captured) (2))
!(match &captured (, (pair $l $r)) (remove-atom &captured (pair $l $r)))
!(assertEqualToResult (count-atoms &captured) (0))

; A direct request first distinguishes copies by name and scope. A third
; spelling and the private variable of another call cannot pick a copy.
(= (put-local $s) (add-atom $s (ticket $x)))
(= (drop-local $s) (remove-atom $s (ticket $x)))
!(bind! &named (new-space pathmap))
!(add-atom &named (ticket $x))
!(add-atom &named (ticket $y))
!(remove-atom &named (ticket $z))
!(assertEqualToResult (count-atoms &named) (2))
!(remove-atom &named (ticket $y))
!(get-atoms &named)
!(put-local &named)
!(drop-local &named)
!(assertEqualToResult (count-atoms &named) (2))
!(remove-atom &named (ticket $x))
!(assertEqualToResult (count-atoms &named) (1))

; A disabled or declined cursor still consumes only the requested prefix.
; The first alternative already supplies one of the two answers.
!(bind! &prefix-map (new-space pathmap))
!(add-atom &prefix-map (row x a))
!(add-atom &prefix-map (row y a))
!(add-atom &prefix-map (row z a))
!(select 2 (superpose (seed (match &prefix-map (row $v a)
   (remove-atom &prefix-map (row $v a))))))
!(assertEqualToResult (count-atoms &prefix-map) (2))
!(once (match &prefix-map (row $v a) (remove-atom &prefix-map (row $v a))))
!(assertEqualToResult (count-atoms &prefix-map) (1))

; A candidate whose body gives no answer does not spend the bound.
!(bind! &filtered-map (new-space pathmap))
!(add-atom &filtered-map (item a))
!(add-atom &filtered-map (item b))
!(add-atom &filtered-map (item c))
!(once (match &filtered-map (item $v)
    (if (== $v a) (empty) (remove-atom &filtered-map (item $v)))))
!(assertEqualToResult (count-atoms &filtered-map) (2))

; Errors before a match are provisional. They spend none of its bound.
!(bind! &log-map (new-space))
!(add-atom &filtered-map (item d))
!(select 2 (superpose ((Error e1 bad) (Error e2 bad)
   (match &filtered-map (item $v) (let $_ (add-atom &log-map (seen $v)) hit)))))
!(assertEqualToResult (count-atoms &log-map) (2))
