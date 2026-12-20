; The atoms a MORK space lists, added to a native space with add-atoms, are
; all held there: the native space keeps the facts of a head in a relation
; from its 4096th fact, and those facts answer as the others do.
!(import! &self mork)
(= (fill $s $i $n)
   (if (>= $i $n) done
       (let $_ (mork:add-atom $s (friend sam $i)) (fill $s (+ $i 1) $n))))
!(bind! &src (mork:new-space))
!(fill &src 0 4100)
!(mork:add-atom &src (note kept))
!(mork:size &src)
!(bind! &dst (new-space native))
!(let $atoms (collapse (mork:get-atoms &src)) (add-atoms &dst $atoms))
!(size &dst)
!(let $all (collapse (match &dst (friend sam $i) $i)) (size-atom $all))
!(collapse (match &dst (friend sam 4099) found))
!(collapse (match &dst (friend sam 0) found))
!(collapse (match &dst (note $x) $x))
; An atom the MORK space does not list is not held.
!(collapse (match &dst (friend sam 4100) found))
!(collapse (match &dst (friend tom 1) found))
; A few facts, which no relation takes.
!(bind! &few-src (mork:new-space))
!(fill &few-src 0 3)
!(bind! &few (new-space native))
!(let $atoms (collapse (mork:get-atoms &few-src)) (add-atoms &few $atoms))
!(size &few)
!(collapse (match &few (friend sam $i) $i))
