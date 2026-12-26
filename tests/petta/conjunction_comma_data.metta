; Comma is associative conjunction. A stored comma-shaped datum does not
; replace the separate facts required by its nested query.
!(bind! &s (new-space))
!(add-atom &s (p a))
!(add-atom &s (p b))
!(add-atom &s (, (r a) (q a)))
(= (entry-nested) (match &s (, (p $x) (, (r $x) (q $x))) $x))
!(collapse (let $answer (entry-nested) (let $written (add-atom &s (, (r b) (q b))) $answer)))
; The comma-shaped data still do not supply the separate facts.
!(collapse (match &s (, (p $x) (, (r $x) (q $x))) $x))
; Separate facts supply the conjunction, independent of grouping.
!(add-atom &s (p c))
!(add-atom &s (r c))
!(add-atom &s (q c))
!(collapse (match &s (, (p c) (, (r c) (q c))) found))
; A nested match is a query of its own. A comma that the outer match finds for
; the head of its pattern, or for the whole of it, joins patterns there.
!(bind! &t (new-space))
!(add-atom &t (operator ,))
!(add-atom &t (p a))
!(add-atom &t (q b))
!(add-atom &t (q c))
!(add-atom &t (, (p stored) (q stored)))
!(add-atom &t (asked (, (p $i) (q $j))))
!(collapse (match &t (operator $op) (match &t ($op (p $i) (q $j)) (hit $i $j))))
!(size-atom (collapse (match &t (operator $op) (match &t ($op (p $i) (q $j)) (hit $i $j)))))
!(collapse (match &t (operator $op) (match &t (p $k) (match &t ($op (p $i) (q $j)) (hit $k $i $j)))))
!(collapse (match &t (asked $q) (match &t $q seen)))
; Within one conjunction the comma that a pattern finds is a datum.
!(collapse (match &t (, (operator $op) ($op (p $i) (q $j))) (hit $i $j)))
