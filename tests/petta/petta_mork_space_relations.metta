; PeTTa's &mork read through the native space a read takes its atoms into:
; that space keeps a head's facts in a relation from its 4096th fact, and
; those facts are read as the others are.
(= (fill $i $n)
   (if (>= $i $n) done
       (let $_ (add-atom &mork (friend sam $i)) (fill (+ $i 1) $n))))
!(fill 0 4100)
!(add-atom &mork (note kept))
!(let $all (collapse (get-atoms &mork)) (size-atom $all))
!(let $all (collapse (match &mork (friend sam $i) $i)) (size-atom $all))
!(collapse (match &mork (friend sam 4099) found))
!(collapse (match &mork (friend sam 0) found))
!(collapse (match &mork (note $x) $x))
; An atom &mork does not hold is not read.
!(collapse (match &mork (friend sam 4100) found))
!(collapse (match &mork (friend tom 1) found))
