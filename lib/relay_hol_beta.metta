; One leftmost beta contraction in a HOL term. The producer selects
; primitive inferences. The kernel performs substitution and checks types.
!(import-as! &self holkernel hol)

(= (beta:step $term)
   (case $term
     (((A (L $v $body) $arg)
       (quote (Proof 2 ((HolNode 1 (BETA (A (L $v $body) $v)) ())
                        (HolNode 2 (INST (($arg $v))) (1))))))
      ((L $v $body)
       (case (beta:step $body)
         (((Proof $i $rows)
           (let* (($j (+ $i 1))
                  ($more (union-atom $rows (quote ((HolNode $j (ABS $v) ($i)))))))
              (Proof $j $more)))
          ($other $other))))
      ((A $f $x)
       (case (beta:step $f)
         ((Normal (beta:lift (beta:step $x) $f False))
          ($found (beta:lift $found $x True)))))
      ($other Normal))))

(= (beta:lift Normal $term $left) Normal)
(= (beta:lift (Proof $i $rows) $term $left)
   (let* (($j (+ $i 1)) ($k (+ $j 1))
          ($parents (if $left ($i $j) ($j $i)))
          ($more (union-atom $rows (quote ((HolNode $j (REFL $term) ())
                                           (HolNode $k (MK_COMB) $parents))))))
     (Proof $k $more)))

; The request fixes the conclusion independently of the supplied rows.
; The fresh session has no caller declarations or additional axioms.
(= (beta:check $type $left $right $proof)
   (case $proof
     (((Proof $root $rows)
       (let* (($k (hol:kernel sealed))
              ($h (hol:check-dag $k $rows $root)))
         (case $h
           (((hol:refused $code $why) (Refused $code $why))
            ((hol:error $code $why) (Outside $code $why))
            ($theorem
             (case (hol:sequent $theorem)
               (((thm () $actual)
                 (let* (($eq (quote (c "=" (T "fun" $type (T "fun" $type (T "bool"))))))
                        ($expected (quote (A (A $eq $left) $right))))
                   (case (hol:aconv $k $actual $expected)
                     ((True (case (hol:axioms $theorem)
                              ((() Checked) ($deps (Outside axioms)))))
                      (False (Refused conclusion))
                      ($other (Outside conclusion))))))
                ((thm $hyps $result) (Refused hypotheses))
                ($other (Outside theorem)))))))))
      ($other (Outside proof)))))
