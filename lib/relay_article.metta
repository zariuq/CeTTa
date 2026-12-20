; Interpret a replayed derivation in premise order. Resolve the rule
; labels in the selected image, including shared declarations. Step
; positions start at 1; inference ordinals start at 0.
!(import! &self relay)
!(import! &self relay_theory)

(= (article:rules $name)
   (reverse (foldl-atom (theory:forms $name) () $seq $r
     (if (== (car-atom $r) infer) (cons-atom (index-atom $r 1) $seq) $seq))))

(= (article:fold $rules $proof $step)
   (car-atom (foldl-atom (cdr-atom $proof) () $rev $row
     (let* (($id (index-atom $row 2))
            ($label (index-atom $rules $id))
            ($parents (cdr-atom (index-atom $row 4)))
            ($n (size-atom $rev))
            ($args (map-atom $parents $p (index-atom $rev (- $n $p))))
            ($value ($step $label $args)))
        (cons-atom $value $rev)))))

(= (article:read $name $claim $proof $budget $step)
   (case (theory:replay $name $claim $proof $budget)
     (((Checked $ok) (article:fold (article:rules $name) $proof $step))
      ($other $other))))
