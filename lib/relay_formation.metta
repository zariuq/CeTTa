!(import-as! &self conversion conv)

; The receiver supplies Nat, zero and succ. Project named rows in
; declaration order. Do not silently drop, duplicate or reorder a row.
(= (formation:selected $names $id)
    (foldl-atom $names False $found $name (or $found (== $id $name))))

(= (formation:source $names)
    (formation:project (type:declarations) $names))

(= (formation:project $declarations $names)
    (let* (($all (cdr-atom $declarations))
           ($entries (filter-atom $all (: $id $value) (formation:selected $names $id)))
           ($actual (map-atom $entries (: $id $value) $id)))
       (if (and (not (== $actual ())) (== $names $actual))
           (cons-atom Declarations $entries)
           (NotSelected $names $actual))))

; Attach the induction readouts only when requested. A failed
; admission need not prevent review of the unannotated source.
(= (formation:attach $row)
   (case $row
     (((: $name (Inductive $p $T $ctors))
        (let $plan (type:induction $name) (quote (WithPaths $row $plan))))
      ($other $row))))

(= (formation:paths $source)
   (if (== (car-atom $source) Declarations)
       (cons-atom Declarations (map-atom (cdr-atom $source) $row (formation:attach $row)))
       $source))

(= (formation:review $service $authority $budget $block)
   (if (== (car-atom $block) Declarations)
       (let $item (quote (Formation $budget $block))
         (conv:audit $service $authority (cons-atom $item ())))
       $block))

; The basis is an input to the reading, not a lookup at the receiver.
; A preceding declaration travels with its own induction paths.
(= (formation:material-source $request)
   (case (scope:generalize $request)
     (((Contextual 0 $closed)
        (let* ((($limit $names) (case $closed
                   (((Using $space $ds) ((Cap $space) $ds))
                    ((After $prior $family) (Immediate ($prior $family)))
                    ($name (Immediate (cons-atom $name ()))))))
               ($block (formation:paths (formation:source $names))))
           (if (== (car-atom $block) Declarations)
             (let $item (case $limit
                    (((Cap $size) (quote (Using $size $block)))
                     (Immediate (if (== (size-atom $block) 2) (index-atom $block 1) $block))))
               (Selected $item))
             $block)))
      ($other (Outside open)))))

(= (formation:material $service $authority $budget $request)
   (case (formation:material-source $request)
     (((Selected $item)
        (conv:audit $service $authority (quote ((MaterialFamily $budget $item)))))
      ($other $other))))

; Ask about exactly one constructor expression in the projected
; signature, not just the existence of some element of the set.
(= (formation:member $service $authority $budget $request $visits $proof $T)
   (case (formation:material-source $request)
     (((Selected $item)
        (conv:audit $service $authority
          (quote ((MaterialMember $budget $item $visits (Has $proof $T))))))
      ($other $other))))

; The claim is a question, not another declaration or a new axiom.
(= (formation:check $service $authority $budget $block $term $T)
   (formation:check-all $service $authority $budget $block (quote ((Has $term $T)))))

(= (formation:check-all $service $authority $budget $block $claims)
   (if (== (car-atom $block) Declarations)
       (let $item (cons-atom Formation (cons-atom $budget (cons-atom $block $claims)))
         (conv:audit $service $authority (cons-atom $item ())))
       $block))

; The prefix is read through its interface. Only public bodies in
; the following definitions may unfold. Both sides are checked first.
(= (formation:compare $service $authority $budget $space $prefix $defs $x $y $T)
   (if (== (car-atom $prefix) Declarations)
       (if (== (car-atom $defs) Declarations)
           (let $item (quote (CompareDefinitions $budget $space $prefix $defs $x $y $T))
             (conv:audit $service $authority (cons-atom $item ())))
           $defs)
       $prefix))

; Read the body of a declaration as a question. The definition
; being reviewed is not available as a premise of its own proof.
(= (formation:client $name)
   (case (formation:source (cons-atom $name ()))
     (((Declarations (: $id (Definition $T $t))) (quote (Has $t $T)))
      ((Declarations (: $id (Opaque $T $t))) (quote (Has $t $T)))
      ($other (NotAClient $other)))))

; The receiver generates each induction principle from its family
; and the requested motive level. Keep the original IndG expressions.
(= (formation:eliminate $service $authority $budget $block $operations $questions)
   (if (== (car-atom $block) Declarations)
       (let $item (cons-atom Elimination
          (cons-atom $budget (cons-atom $block (cons-atom $operations $questions))))
         (conv:audit $service $authority (cons-atom $item ())))
       $block))

; Submit the actual declarations with receiver-chosen questions.
; The receipt concerns the translated judgment, not native authority.
(= (kernel:review $service $authority $questions)
   (kernel:submit $service $authority (type:declarations) $questions))

; A returned term may mean something else in the caller's signature.
; Ask in exactly the declarations retained by the immutable module.
(= (kernel:review-in $service $authority $module $questions)
   (case (module:query $module (quote (type:declarations)))
     (((Answers ($ds)) (kernel:submit $service $authority $ds $questions))
      ($other (NotReviewed $other)))))

(= (kernel:submit $service $authority $ds $questions)
   (let $article (cons-atom Kernel (cons-atom $ds $questions))
     (conv:audit $service $authority (cons-atom $article ()))))

; Select a representation that can insert checked lifts. The choice
; belongs to this question; it does not change the ambient theory.
(= (kernel:lift $service $authority $questions)
   (let* (($ds (type:declarations))
          ($article (cons-atom KernelLift (cons-atom $ds $questions))))
     (conv:audit $service $authority (cons-atom $article ()))))
