; A hash space keeps the relations a plain space keeps: its reads promise no
; order, so a head's facts may be listed after its other atoms, and every
; read agrees, as a bag, with the reads of a space that keeps no relation.
; Its exact membership and its nodup add answer from a relation as from its
; other atoms.
!(bind! &bag (new-space))
!(bind! &hash (new-space hash))
(= (fill $space $k $n)
   (if (>= $k $n) done
       (let* (($k1 (+ $k 1))
              ($j (% (* $k 7) 13))
              ($a (add-atom $space (lt $k $k1)))
              ($b (add-atom $space (edge $k $j))))
         (fill $space $k1 $n))))
!(fill &bag 0 40)
!(fill &hash 0 40)
; a copy of a fact the space holds already
!(add-atom &bag (lt 3 4))
!(add-atom &hash (lt 3 4))
!(size-atom (collapse (match &bag (lt $x $y) $x)))
!(size-atom (collapse (match &hash (lt $x $y) $x)))
; one column fixed, then the other, then both, then an absent fact
!(collapse (match &hash (lt 5 $y) $y))
!(collapse (match &hash (edge $x 3) $x))
!(collapse (match &hash (lt 3 4) yes))
!(collapse (match &hash (lt 4 3) yes))
; a conjunction binding a column from an earlier pattern
!(size-atom (collapse (match &hash (, (edge $k $j) (lt $j $m)) ($k $j $m))))
; the nodup add of a held fact and of a new one
!(add-atom-nodup &hash (lt 7 8))
!(add-atom-nodup &hash (lt 70 71))
!(size-atom (collapse (match &hash (lt $x $y) $x)))
; removals: a held fact, its second copy, an absent one
!(remove-atom &hash (lt 3 4))
!(collapse (match &hash (lt 3 4) yes))
!(remove-atom &hash (lt 3 4))
!(collapse (match &hash (lt 3 4) yes))
!(remove-atom &hash (lt 90 91))
; the whole space, listed as a bag
!(collapse (get-atoms &hash))
!(space-len &hash)
!(space-len &bag)
