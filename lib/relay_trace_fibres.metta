; The reports supplied to the dependent checker share one dictionary.
; A witness gives two in-bounds state addresses and a path between the
; two entries read there. This is a local obligation, not reachability.
!(import! &self vector-index (at-tuple Fin))
!(import! &self nat)
!(import! &self relay (reverse))
!(import! &self vectors (end Tuple))
!(import! &self set)

(: SameReading (Definition
  (Pi n Nat (Pi m Nat
    (Pi xs (Ref Tuple Nat n) (Pi ys (Ref Tuple Nat m) (Sort 0)))))
  (fn n (fn m (fn xs (fn ys
    (Sigma i (Ref Fin n) (Sigma j (Ref Fin m)
      (Id Nat (Ref at-tuple Nat n xs i) (Ref at-tuple Nat m ys j))))))))))

(= (twin:tuple $data)
   (foldl-atom (reverse $data) end $rest $v
     (let $x (nat:term $v) (quote (Pair $x $rest)))))

; Name a view by the first dictionary entry carrying it. These names
; have meaning only in this observation, not across revisions.
(= (twin:fibre $letters $left $right $depth)
   (case (twin:admit $letters $left $right $depth)
     ((Admitted
       (let* (($views (map-atom (set:indices $letters) $i
                        (set:observe (Material compact $i $letters) $depth)))
              ($dict (foldl-atom $views () $ds $v (set:intern $ds $v)))
              ($entries (map-atom $views $v (set:pos $dict $v)))
              ((Ready $root (Machines $ls $rs $a $b)) (twin:label $left $right $entries))
              ($n (nat:term (size-atom $a))) ($m (nat:term (size-atom $b)))
              ($xs (twin:tuple $a)) ($ys (twin:tuple $b)))
         (quote (Fibre $dict (Ref SameReading $n $m $xs $ys)))))
      ($other $other))))

; The caller proposes an entry k. Both indices and the two lookups
; are checked in the type, with no external range or equality flag.
(= (twin:point $i $j $k)
   (let* (($x (nat:term $i)) ($y (nat:term $j)) ($key (nat:term $k)))
     (quote (Pair (Pair $x end) (Pair (Pair $y end) (Refl $key))))))
