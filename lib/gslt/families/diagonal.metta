; A diagonal lists all pairs of natural numbers with each sum together.
; The same listing schedules visits, paths and term arguments.
(= (gslt:route-pair-at $offset $sum)
   (if (<= $offset $sum) (Pair (- $sum $offset) $offset)
       (gslt:route-pair-at (- $offset (+ $sum 1)) (+ $sum 1))))

; At depth d the first d terms are the available variables. The rest
; select a lambda, a declared constructor or binary application. The
; children have smaller ranks, except that opening the outermost lambda
; may keep its rank once. The declaration checks the resulting sorts.
(= (gslt:value-at $terms $depth $rank)
   (if (< $rank $depth) (gslt:bound-index-atom $rank)
       (let (Pair $choice $children) (gslt:route-pair-at (- $rank $depth) 0)
         (if (== $choice 0) (lam (gslt:value-at $terms (+ $depth 1) $children))
             (case (gslt:nth $terms (- $choice 1))
               (((some $op)
                 (let (Pair $arity $args) (gslt:value-arity $op $children)
                   (gslt:prepend-field (gslt:rule-label $op) (gslt:value-fields $terms $depth $arity $args))))
                (none (gslt:prepend-field @apply (gslt:value-fields $terms $depth 2 $children)))))))))

; A bare carrier takes the elements themselves, including zero of them.
; A wrapped constructor retains its ordinary parameter count.
(= (gslt:value-arity (grule $label $category $fields $syntax $mode) $rank)
   (case (gslt:bare-carrier (grule $label $category $fields $syntax $mode))
     ((none (Pair (gslt:length $fields) $rank))
      ((some $carrier) (gslt:route-pair-at $rank 0)))))

(= (gslt:value-fields $terms $depth $count $rank)
   (if (== $count 0) ()
       (let (Pair $first $rest) (gslt:route-pair-at $rank 0)
         (gslt:prepend-field (gslt:value-at $terms $depth $first)
           (gslt:value-fields $terms $depth (- $count 1) $rest)))))

(= (gslt:closed-values $terms $limit)
   (if (== $limit 0) LNil
       (LCons (gslt:value-at $terms 0 (- $limit 1))
              (gslt:closed-values $terms (- $limit 1)))))
