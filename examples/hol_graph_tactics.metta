; Goal-directed tactics over one resident HOL theorem store.
!(import! &self holkernel)

; Prove a requested equality, including two different spellings of a binder.
; TRANS joins the two reflexive equalities when their middle terms are alpha-equal.
(= (by-reflexivity $session $goal)
   (case (hol:graph-dest-eq $goal)
     ((($left $right)
       (if (hol:graph-aconv $session $left $right)
           (let* (($dag (hol:view $session dag))
                  ($first (hol:infer $dag REFL ($left))))
             (if (hol:graph-same $left $right) $first
                 (let* (($flat (hol:view $session flat))
                        ($second (hol:infer $flat REFL ($right)))
                        ($frames (hol:view $session frames)))
                   (hol:infer $frames TRANS ($first $second)))))
           (empty))))))

; The search Space is private to this session. Its integer keys index exact
; term addresses. Only sealed theorem handles can justify a successful join.
(= (index-equality $space $th)
   (case (hol:graph-dest-eq (hol:graph-concl $th))
     ((($left $right)
       (let* (($src (hol:graph-id $left)) ($dst (hol:graph-id $right)))
         (add-atom $space (edge $src $dst $th)))))))

; Prime introduces fresh variables in a match pattern. Check the three
; endpoint identities explicitly so the same source works in all dialects.
(= (by-two-steps $view $space $goal)
   (case (hol:graph-dest-eq $goal)
     ((($left $right)
       (let* (($src (hol:graph-id $left)) ($dst (hol:graph-id $right))
              (($mid $first) (match $space (edge $from $m $a)
                                     (if (== $src $from) ($m $a) (empty))))
              ($second (match $space (edge $via $to $b)
                              (if (and (== $mid $via) (== $dst $to)) $b (empty))))
              ($result (hol:infer $view TRANS ($first $second))))
         (if (hol:graph-aconv $view (hol:graph-concl $result) $goal)
             $result (empty)))))))

; The two lambdas have different syntax handles. The result is a closed theorem
; whose conclusion has exactly the spelling of the submitted goal.
!(let* (($s (hol:tcalc))
        ($b (hol:graph-type $s "bool" ()))
        ($x (hol:graph-var $s "x" $b))
        ($y (hol:graph-var $s "y" $b))
        ($lx (hol:graph-lam $s $x $x))
        ($ly (hol:graph-lam $s $y $y))
        ($goal (hol:graph-eq $s $lx $ly))
        ($th (by-reflexivity $s $goal)))
   (alpha-reflexivity
     (requested-conclusion (hol:graph-same $goal (hol:graph-concl $th)))
     (hypotheses (hol:graph-hyps $th))))

; Supply three hypotheses. Search should select x=y and y=z and leave x=u unused.
; Give the index a misleading x→y entry whose proof really says y=y.
; Following that proposal derives y=z, so the final goal check must discard it.
; The reverse query z=x has no two-step path.
!(let* (($s (hol:tcalc))
        ($dag (hol:view $s dag))
        ($flat (hol:view $s flat))
        ($frames (hol:view $s frames))
        ($b (hol:graph-type $s "bool" ()))
        ($x (hol:graph-var $s "x" $b)) ($y (hol:graph-var $s "y" $b))
        ($z (hol:graph-var $s "z" $b)) ($u (hol:graph-var $s "u" $b))
        ($xy (hol:graph-eq $s $x $y)) ($yz (hol:graph-eq $s $y $z))
        ($xu (hol:graph-eq $s $x $u))
        ($goal (hol:graph-eq $s $x $z)) ($reverse (hol:graph-eq $s $z $x))
        ($a (hol:infer $dag ASSUME ($xy)))
        ($bth (hol:infer $flat ASSUME ($yz)))
        ($irrelevant (hol:infer $dag ASSUME ($xu)))
        ($kb (new-space))
        ($_a (index-equality $kb $a)) ($_b (index-equality $kb $bth))
        ($_u (index-equality $kb $irrelevant))
        ($yy (hol:infer $flat REFL ($y)))
        ($xid (hol:graph-id $x)) ($yid (hol:graph-id $y))
        ($_hint (add-atom $kb (edge $xid $yid $yy)))
        ($th (by-two-steps $frames $kb $goal)))
   (two-step-search
     (requested-conclusion (hol:graph-same (hol:graph-concl $th) $goal))
     (ordered-parents (case (hol:graph-ports $th)
       (((TRANS $p $q) (if (hol:graph-same $p $a) (hol:graph-same $q $bth) False)))))
     (selected-hypotheses (case (hol:graph-hyps $th)
       ((($h1 $h2) (if (hol:graph-same $h1 $xy)
                     (hol:graph-same $h2 $yz)
                     (if (hol:graph-same $h1 $yz) (hol:graph-same $h2 $xy) False))))))
     (reverse-answers (collapse (by-two-steps $frames $kb $reverse)))
     (false-reflexivity-answers (collapse (by-reflexivity $s $xy)))))
