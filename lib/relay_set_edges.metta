; Encode only the finite presentation, never its infinite unfolding.
; The proof path selects one source slot even for two identical entries.
!(import! &self relay_set_queries)
!(import! &self relay_ambient_proofs)

(= (edge:tag $i)
   (foldl-atom (range-atom 0 $i) EmptySet $t $k (PairSet EmptySet $t)))
(= (edge:ordered $x $y)
   (PairSet (PairSet $x $x) (PairSet $x $y)))

; The two sides of the binary union have logarithmic nesting depth.
; Each subtree constructs a proof for its selected leaf (its only
; leaf in the base case). Only the path to the requested slot survives.
(= (edge:segment $items $lo $hi $slot)
   (if (>= $lo $hi) (Invalid segment)
    (if (== (+ $lo 1) $hi)
     (let $x (index-atom $items $lo)
       (Entry (set:singleton-term $x) (set:point-proof $x)))
     (let* (($mid (// (+ $lo $hi) 2))
            ((Entry $a $left) (edge:segment $items $lo $mid $slot))
            ((Entry $b $right) (edge:segment $items $mid $hi $slot)))
       (Entry (Union (PairSet $a $b))
         (if (< $slot $mid)
           (UnionIntro (PairIntro $a $a $b (Left (Reflexive $a) (Same $a $b))) $left)
           (UnionIntro (PairIntro $b $a $b (Right (Same $b $a) (Reflexive $b))) $right)))))))

(= (edge:claim $rows $i $k)
   (let* (($ids (set:indices $rows))
          ($tags (map-atom $ids $j (edge:tag $j)))
          ($child (index-atom (index-atom $rows $i) $k))
          ($x (index-atom $tags $i))
          ($y (index-atom $tags $child))
          ($pairs (foldl-atom $ids () $bag $j
                    (let $a (index-atom $tags $j)
                      (set:cat $bag (map-atom (index-atom $rows $j) $u
                                       (edge:ordered $a (index-atom $tags $u)))))))
          ($slot (foldl-atom (range-atom 0 $i) $k $n $j
                   (+ $n (size-atom (index-atom $rows $j)))))
          ((Entry $vertices $start) (edge:segment $tags 0 (size-atom $tags) $i))
          ((Entry $vertices $end) (edge:segment $tags 0 (size-atom $tags) $child))
          ((Entry $edges $link) (edge:segment $pairs 0 (size-atom $pairs) $slot)))
     (quote (proves (Follow $vertices $edges $x $y $start $end $link)
       (In (Decorate $vertices $edges $y) (Decorate $vertices $edges $x))))))

; The receiver reconstructs both the proof term and its conclusion.
; A finite view alone or a witness under a different reading is insufficient.
(= (set:edge-claim $source $slot)
   (if (set:closed (quote ($source $slot)))
     (case (set:read $source)
       (((Material aczel $i $rows)
         (if (set:index $slot (size-atom (index-atom $rows $i)))
             (edge:claim $rows $i $slot)
             (Outside slot)))
        ((Material $mode $i $rows) (Outside reading))
        ($bad $bad)))
     (Unresolved open edge)))
