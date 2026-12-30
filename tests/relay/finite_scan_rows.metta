; The same search revisits the first state and then changes only the
; last item. A mask for either the previous state or row would be stale.
(= (draw card) 3)
(= (draw card) 0)
(= (draw card) 3)
(= (draw card) -1)
(= (draw card) -4)
(= (miss $d end $q) True)
(= (miss $d (link $x $xs) $q)
   (if (or (== (* $d $x) $q) (== $q (- $d $x))) False
       (miss (+ $d -2) $xs $q)))
(= (sample-row $d $a) (let $q (draw card) (answer $q (miss $d $a $q))))
(= (stride batch) 1)
(= (stride batch) 2)
(= (stride batch) 1)
(= (samples batch) (link 3 (link 4 end)))
(= (samples batch) (link 3 (link 5 end)))
!(let* (($a (samples batch)) ($d (stride batch))) (sample-row $d $a))
