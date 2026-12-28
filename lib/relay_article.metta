; Interpret a replayed derivation in premise order. Resolve the rule
; labels in the selected image, including shared declarations. Step
; positions start at 1; inference ordinals start at 0.
!(import! &self relay (reverse))
!(import! &self theory)
!(import-as! &self evidence ev)

(= (article:rules $name)
   (reverse (foldl-atom (theory:forms $name) () $seq $r
     (if (== (car-atom $r) infer) (cons-atom (index-atom $r 1) $seq) $seq))))

; The term dictionary of a shared article is not a proof step.
; Called after replay, so the first row and all references are known.
(= (article:rows $proof)
   (let $rs (cdr-atom $proof)
      (if (== (car-atom (car-atom $rs)) terms) (cdr-atom $rs) $rs)))

; Preserve premise order and multiplicity, even if a node has
; several incoming edges. An assumption is a leaf, not a rule id.
(= (article:walk $proof $step $config)
   (car-atom (foldl-atom (article:rows $proof) () $rev $row
     (let* (($parents (if (== (car-atom $row) assumption) () (cdr-atom (index-atom $row 4))))
            ($n (size-atom $rev))
            ($args (map-atom $parents $p (index-atom $rev (- $n $p))))
            ($value ($step $config $row $args)))
        (cons-atom $value $rev)))))

(= (article:labelled (Using $rules $step) $row $args)
   (let $label (if (== (car-atom $row) assumption)
                  (Assumption (index-atom $row 1) (index-atom $row 2))
                  (index-atom $rules (index-atom $row 2)))
     ($step $label $args)))

(= (article:fold $rules $proof $step)
   (article:walk $proof article:labelled (Using $rules $step)))

(= (article:read $name $claim $proof $budget $step)
   (case (theory:replay $name $claim $proof $budget)
     (((Checked $ok) (article:fold (article:rules $name) $proof $step))
      ($other $other))))

; A profile may import more than one article uses. Inspect the checked
; replay rows, not their displayed conclusions. Local assumptions do not
; name global rules. These labels do not identify a theory revision,
; the constants in a question or its transitive axiom dependencies.
(= (article:use-step $rules $state $row)
   (case $state
     (((Rules $seen)
        (case (car-atom $row)
          ((assumption $state)
           (inference
             (let $name (index-atom $rules (index-atom $row 2))
                (Rules (ev:insert $seen $name))))
           ($other (Outside article-format)))))
      ($other $state))))

(= (article:usage $name $claim $proof $budget)
   (case (theory:replay $name $claim $proof $budget)
     (((Checked $source)
        (let $rules (article:rules $source)
           (foldl-atom (article:rows $proof) (Rules ()) $seen $row
             (article:use-step $rules $seen $row))))
      ($other $other))))

; A misspelled exclusion is not an empty policy. A blocked article
; does not decide whether some different proof could meet the policy.
(= (article:excluding $name $claim $proof $budget $without)
   (if (and (theory:closed $without) (== (get-metatype $without) Expression))
     (case (article:usage $name $claim $proof $budget)
       (((Rules $used)
          (if (or (== $without ()) (ev:subset $without (article:rules $name)))
            (let $conflicts (filter-atom $used $rule (ev:has $without $rule))
              (if (== $conflicts ()) (Reviewed $name $used) (Blocked $name $conflicts)))
            (Outside rule-list)))
        ($other $other)))
     (Outside rule-list)))
