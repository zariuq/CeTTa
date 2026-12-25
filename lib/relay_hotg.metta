!(import! &self set)
!(import-as! &self megalodon mg)
!(import! &self tcalc)
!(import-as! &self evidence ev)
; A source name can be an alias. Look up the declaration, including
; its checked proposition identity, before asking for a theorem.

(= (hotg:id $t $alias)
   (case (mg:lookup $t $alias)
     (((Megalodon.found $d) (index-atom $d 1))
      ((Megalodon.found) (Unresolved missing $alias))
      ($other (Unresolved ambiguous $alias)))))
(= (hotg:power-proof $u $closed $inside $power)
   (Pf.termLam (Tp.base 0)
     (Pf.proofApp
       (Pf.termApp
         (Pf.proofApp
           (Pf.termApp (Pf.known $power) (Tm.app (Tm.named $u) (Tm.db 0)))
           (Pf.termApp (Pf.known $closed) (Tm.db 0)))
         (Tm.db 0))
       (Pf.termApp (Pf.known $inside) (Tm.db 0)))))
(= (hotg:power $t)
   (let* (($ids (map-atom ("UnivOf" "UnivOf_ZF_closed" "UnivOf_In" "ZF_Power_closed")
                         $name (hotg:id $t $name)))
          ($missing (filter-atom $ids $id (== (get-metatype $id) Expression))))
     (if (== $missing ())
        (let ($u $closure $inside $power) $ids
          (mg:try-check $t (mg:empty-context)
             (hotg:power-proof $u $closure $inside $power)))
        (Unresolved laws $missing))))
; A finite graph is a predicate on ordinals. Swap the root and last
; ordinals so ordsuccI2 supplies root membership for every size.
(= (hotg:ordinal $t $n)
   (foldl-atom (range-atom 0 $n) (Tm.named (hotg:id $t "Empty")) $v $ignored
     (Tm.app (Tm.named (hotg:id $t "ordsucc")) $v)))
(= (hotg:point $t $i $root $last)
   (hotg:ordinal $t (if (== $i $root) $last (if (== $i $last) $root $i))))
(= (hotg:at $t $var $ordinal)
   (Tm.app (Tm.app (Tm.typeApp (Tm.named (hotg:id $t "eq")) (Tp.base 0)) (Tm.db $var)) $ordinal))
(= (hotg:join $id $x $y) (Tm.app (Tm.app (Tm.named $id) $x) $y))
(= (hotg:relation $t $root $rows $last)
   (let* (($disj (hotg:id $t "or")) ($both (hotg:id $t "and"))
          ($false (Tm.named (hotg:id $t "False"))))
     (Tm.lam (Tp.base 0) (Tm.lam (Tp.base 0)
       (foldl-atom (set:indices $rows) $false $acc $i
          (hotg:join $disj $acc
             (hotg:join $both (hotg:at $t 1 (hotg:point $t $i $root $last))
                 (foldl-atom (index-atom $rows $i) $false $out $j
                   (hotg:join $disj $out (hotg:at $t 0 (hotg:point $t $j $root $last)))))))))))
(= (hotg:graph $t $picture)
   (if (set:closed $picture) (hotg:graph-closed $t $picture) (Unresolved open picture)))
(= (hotg:graph-closed $t $picture)
   (case $picture
     (((Picture $i $rows)
       (if (set:table $i $rows)
         (let* (($last (- (size-atom $rows) 1))
                ($p (hotg:ordinal $t $last))
                ($n (Tm.app (Tm.named (hotg:id $t "ordsucc")) $p))
                ($r (hotg:relation $t $i $rows $last)))
           (Encoded $n $r $p)) (Invalid picture)))
      ($else (Invalid picture)))))
(= (hotg:decoration $t $picture)
   (case (hotg:graph $t $picture)
     (((Encoded $n $r $p)
        (mg:try-check $t (mg:empty-context)
          (Pf.proofApp
            (Pf.termApp (Pf.termApp (Pf.termApp
              (Pf.known (hotg:id $t "decoration_from_iff_acc")) $n) $r) $p)
            (Pf.termApp (Pf.known (hotg:id $t "ordsuccI2")) $p))))
      ($bad $bad))))
(= (hotg:transfer $t $proof)
   (let* (($s (mg:tcalc $t)) ($ref (mg:tcalc-cite $s $proof))
          ($answer (mg:tcalc-theorem $ref)))
     (Transfer (mg:is-valid $answer)
       (== (mg:statement $proof) (mg:statement $answer))
       (size-atom (tcalc:inspect $s SUPPORT ($ref))))))

; A citation and its proof travel together. Lookup of a term or an
; unknown alias must not fall through as a negative judgement.
(= (hotg:law $t $alias)
   (case (mg:lookup $t $alias)
     (((Megalodon.found $d)
       (if (ev:has (Megalodon.axiom Megalodon.theorem) (index-atom $d 0))
           (mg:known $t (index-atom $d 1))
           (Unresolved not-proposition $alias)))
      ((Megalodon.found) (Unresolved missing $alias))
      ($else (Unresolved ambiguous $alias)))))
(= (hotg:power-goal $t)
    (Tm.all (Tp.base 0)
      (hotg:join (hotg:id $t "In")
         (Tm.app (Tm.named (hotg:id $t "Power")) (Tm.db 0))
         (Tm.app (Tm.named (hotg:id $t "UnivOf")) (Tm.db 0)))))
