; Introduce binders and solve the remaining goal from the local context.
; Both tactics return the live judgment handle to their caller.
!(import! &self tcalc)

(= (hotg-hyp $s $v $ctx $goal $i $count)
   (if (== $i $count) (empty)
       (let* (($p (tcalc:infer $v HYP ($ctx $i)))
              ($checked (tcalc:inspect $s CHECK ($p $ctx $goal))))
         (case $checked
           ((True $p)
            ((tcalc:refused $why) (hotg-hyp $s $v $ctx $goal (+ $i 1) $count))
            ($other $other))))))

(= (hotg-intros $s $v $ctx $goal $count)
   (case (tcalc:inspect $s NODE ($goal))
     (((ALL $ty $body)
        (let* (($next (tcalc:node $s BIND ($ctx $ty)))
               ($th (hotg-intros $s $v $next $body $count)))
          (tcalc:infer $v TLAM ($ctx $ty $th))))
      ((IMP $antecedent $body)
        (let* (($next (tcalc:node $s ASSUME ($ctx $antecedent)))
               ($th (hotg-intros $s $v $next $body (+ $count 1))))
          (tcalc:infer $v PLAM ($ctx $antecedent $th))))
      ($atom (hotg-hyp $s $v $ctx $goal 0 $count)))))

(= (dk-variable $s $v $ctx $goal $i $depth)
   (if (== $i $depth) (empty)
       (let* (($x (tcalc:node $s DB ($i)))
              ($checked (tcalc:infer $v CHECK ($ctx $x $goal))))
         (case $checked
           (((tcalc:refused $why) (dk-variable $s $v $ctx $goal (+ $i 1) $depth))
            ($other $other))))))

(= (dk-intros $s $v $ctx $goal $depth)
   (case (tcalc:inspect $s NODE ($goal))
     ((($tag $dom $body)
        (case (repr $tag)
          (("PI"
            (let* (($domain (tcalc:infer $v INFER ($ctx $dom)))
                   ($next (tcalc:node $s EXTEND ($domain)))
                   ($proof (dk-intros $s $v $next $body (+ $depth 1))))
              (tcalc:infer $v ABS ($domain $proof))))
           ($other (dk-variable $s $v $ctx $goal 0 $depth)))))
      ($atom (dk-variable $s $v $ctx $goal 0 $depth)))))

; From p and then q, recover p at hypothesis index 1. An unrelated open
; proposition has no proof from the empty hypothesis list.
!(let* (($s (mg:tcalc)) ($v (tcalc:view $s dag)) ($g (tcalc:node $s EMPTY ()))
        ($ty (tcalc:node $s PROP ())) ($p (tcalc:node $s DB (1))) ($q (tcalc:node $s DB (0)))
        ($qp (tcalc:node $s IMP ($q $p))) ($pqp (tcalc:node $s IMP ($p $qp)))
        ($inner (tcalc:node $s ALL ($ty $pqp))) ($goal (tcalc:node $s ALL ($ty $inner)))
        ($proof (hotg-intros $s $v $g $goal 0))
        ($one (tcalc:node $s BIND ($g $ty))))
   (hotg-tactic (checks (tcalc:inspect $s CHECK ($proof $g $goal)))
     (unproved (collapse (hotg-intros $s $v $one $q 0)))))

; Synthesize a term of A → B → A. The existing typing occurrence immediately
; supplies the function argument of APPLY in another view.
!(let* (($s (dk:tcalc)) ($v (tcalc:view $s flat)) ($f (tcalc:view $s frames))
        ($g (tcalc:node $s EMPTY ())) ($ty (tcalc:node $s TYPE ()))
        ($sort (tcalc:infer $v INFER ($g $ty)))
        ($a (tcalc:declare $s DECLARE ("A" $sort))) ($b (tcalc:declare $s DECLARE ("B" $sort)))
        ($ba (tcalc:node $s "PI" ($b $a))) ($goal (tcalc:node $s "PI" ($a $ba)))
        ($proof (dk-intros $s $v $g $goal 0))
        ($as (tcalc:infer $f INFER ($g $a))) ($x (tcalc:declare $s DECLARE ("x" $as)))
        ($xj (tcalc:infer $f INFER ($g $x))) ($ap (tcalc:infer $f APPLY ($proof $xj))))
   (dedukti-tactic (checks (tcalc:same (tcalc:inspect $s TYPEOF ($proof)) $goal))
     (applied (tcalc:same (tcalc:inspect $s TYPEOF ($ap)) $ba))
     (unproved (collapse (dk-intros $s $v $g $a 0)))))
