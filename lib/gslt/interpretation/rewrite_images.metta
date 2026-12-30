!(import! &self "path_lifting.metta")

; A directed rule's image is a finite path in the receiving theory.
; Each segment keeps its own sort and original primitive witness.

; Keep the emitted domain spelling until the source language is
; available. Providers and computed judgments use the same test.
(= (grade:require $sort steps) steps)
(= (grade:require $sort paths) (preserve (LCons $sort LNil)))
(= (grade:require $sort (preserve $more)) (preserve (LCons $sort $more)))

(= (grade:blocked LNil $types $wide) none)
(= (grade:blocked (LCons $sort $more) $types $wide)
   (let (some $family) (grade:sort $sort $types)
     (if (grade:may-widen $family $wide) (some $family) (grade:blocked $more $types $wide))))

; If all widened families require a step, the original step check
; already supplies the precise failure. With mixed grades, a failure
; on a different family says nothing about the requested one.
(= (grade:all-required $strict $types LNil) True)
(= (grade:all-required $strict $types (LCons $family $rest))
   (case (grade:blocked $strict $types (LCons $family LNil))
     ((none False) ((some $_) (grade:all-required $strict $types $rest)))))

(= (grade:select $strength $types $mixed $miss)
   (case $strength
     (((preserve $strict)
       (case $mixed
         (((Ok (RewriteImages (graded $_ $paths) $_2))
           (let $wide (gslt:receipt-fields paths $paths)
             (case (grade:blocked $strict $types $wide)
               ((none $mixed)
                ((some $family) (if (grade:all-required $strict $types $wide) $miss
                                    (TransportPending proper-step-image $family)))))))
          ($_3 $miss))))
      ($_4 $mixed))))

(= (gslt:rewrite-images $mode $map (language $name $types $terms $equations $rules) $target $program $comparison $profile)
   (let* (($source (language $name $types $terms $equations $rules))
          ($direction (if (== $mode paths) ~>* ~>))
          ($result (gslt:rewrite-image-list $direction $map $source $target $program $comparison $rules $profile)))
     (classes:assigned (gslt:interp-rules $map)
       (case $result
         (((Ok $images) (Ok (RewriteImages (if (== $mode paths) paths steps) $images)))
          ($miss (if (== $mode steps) $miss
                   (grade:select $mode (gslt:language-types $source)
                     (grade:retry $map $source $target $program $comparison $profile $rules $miss)
                     $miss))))))))

; Context-only declarations have no contraction for a name to select.
; Check the issued images also after a change of premise grades.
(= (classes:assigned LNil $result) $result)
(= (classes:assigned (LCons ($from $to) $rest) $result)
   (case $result
     (((Ok (RewriteImages $_ $images))
       (case (gslt:find-rule-image $from $images)
         (((some (ConditionalImage $from $_2 $_3 $_4)) (classes:assigned-proof $from $to $rest $result))
          ((some (ReadingImages $from $sites))
           (if (classes:all-assigned $from $to $sites) (classes:assigned $rest $result)
               (classes:assigned-proof $from $to $rest $result)))
          ((some (GuardedImage $from $to $_6 $_7)) (classes:assigned $rest $result))
          ((some (LiftImage $from $to $_8 $_9 $_10)) (classes:assigned $rest $result))
          ($_11 (gslt:bad "the selected rule has no direct contraction image" ($from $to))))))
      ($bad $bad))))

; A rule with several readings has an image for each of them.
(= (classes:all-assigned $from $to LNil) True)
(= (classes:all-assigned $from $to (LCons $image $images))
   (case $image
     (((GuardedImage $from $to $_ $_2) (classes:all-assigned $from $to $images))
      ($_3 False))))

(= (classes:assigned-proof $from $to $rest $result)
   (case $to
     (((by $_ $_2) (classes:assigned $rest $result))
      ($_3 (gslt:bad "the selected rule has no direct contraction image" ($from $to))))))

; A sort family is one relation for grading. A variable can
; instantiate to any family. An open producer therefore owes a
; single step uniformly. An open consumer must accept paths as
; soon as even one possible instance has that grade.
; A heterogeneous relation is dispatched by the source sort. A
; polymorphic head or unknown type can still range over every sort.
(= (grade:sort $sort $types)
   (if (str:starts-with $sort "(sorts ")
       (case (parse $sort)
         (((sorts $source $_) (grade:head (repr $source) $types))
          ($_2 (some any-sort))))
       (grade:head $sort $types)))
(= (grade:head $sort LNil) (some any-sort))
(= (grade:head $sort (LCons $s $more))
   (let $name (repr $s)
     (if (or (== $sort $name) (str:starts-with $sort (format-args "({} " ($name))))
         (some $s) (grade:head $sort $more))))

(= (grade:may-widen $rel $paths)
   (if (== $rel any-sort) (not (== $paths LNil)) (gslt:member $rel $paths)))

; The same typed premise forms used by the emitter carry the two
; endpoint sorts. A scope, binder or quantifier keeps the child sort.
(= (grade:call $types $goal)
   (case $goal
     (((form (LCons (token "step") (LCons (token $sort) $_))) (grade:sort $sort $types))
      ((form (LCons (token "each") (LCons $_2 (LCons $_3 (LCons $body LNil)))))
       (grade:call $types $body))
      ((form (LCons (token "scope") (LCons $_4 (LCons $body LNil))))
       (grade:call $types $body))
      ((form (LCons (token $_5) (LCons $body LNil))) (grade:call $types $body))
      ($_6 none))))

; The goals follow the calls of the rule. Goals behind them only ask for
; inhabitants.
(= (grade:dependencies $types $calls $goals)
   (case (Pair $calls $goals)
     (((Pair LNil $_) (some LNil))
      ((Pair (LCons $p $ps1) (LCons $goal $rest))
       (let $dependency (if (== $p (gslt:as-path-premise $p))
                           (some ordinary) (grade:call $types $goal))
         (case (Pair $dependency (grade:dependencies $types $ps1 $rest))
           (((Pair (some $rel) (some $more)) (some (LCons ($p $rel) $more)))
            ($_2 none)))))
      ($_3 none))))

; A declaration can have multiple readings. They must agree on
; the relation of its conclusion and each directed premise.
(= (grade:readings $types $ps LNil $prior) $prior)
(= (grade:readings $types $ps (LCons $reading $rest) $prior)
   (case $reading
     (((Instance $sort $_ $_2 $goals $_3)
       (case (Pair (grade:sort $sort $types) (grade:dependencies $types $ps $goals))
         (((Pair (some $rel) (some $deps))
           (let $new (some $rel $deps)
             (if (or (== $prior none) (== $prior $new))
                 (grade:readings $types $ps $rest $new) none)))
          ($_4 none))))
      ($_5 none))))

(= (grade:rules $source $types LNil) (some LNil))
; For a frame, read the very same formation as a rule to recover
; the argument and result relations. Keep its actual frame proof.
(= (grade:rows $source $types $rule (Readings $frames $cases))
   (let* (((rewrite $_ $ctx $ps $lhs $rhs $_2) $rule)
          ($calls (gslt:rule-calls rewrite $ctx $ps $lhs $rhs))
          ($ordinary (== $frames LNil))
          ($instances (if $ordinary $cases
                         (if (== $cases LNil)
                             (gslt:tuple-list (collapse (gslt:rewrite-reading as-rule $source $rule)))
                             LNil))))
     (case (grade:readings $types $calls $instances none)
       (((some $rel $deps) (some (Row $rel $deps (if $ordinary $rule (FrameRule $rule)))))
        (none none)))))

(= (grade:rules $source $types (LCons $rule $rest))
   (case (grade:rows $source $types $rule (gslt:rewrite-readings $source $rule))
     (((some $row)
       (case (grade:rules $source $types $rest)
         (((some $more) (some (LCons $row $more)))
          (none none))))
      (none none))))

(= (grade:premises $paths $deps LNil) LNil)
(= (grade:premises $paths $deps (LCons $p $ps))
   (LCons (case (gslt:lookup-type $deps $p)
            (((some $rel) (if (grade:may-widen $rel $paths) (gslt:as-path-premise $p) $p)) (none $p)))
          (grade:premises $paths $deps $ps)))

(= (grade:image (Grading $map $source $target $text $comparison $profile) $paths $mode
      (LCons ($_ $child) LNil) (FrameRule $rule))
   (if (and (== $mode steps) (grade:may-widen $child $paths))
       (TransportPending context-premise $child)
       (gslt:check-frame (if (== $mode steps) ~> ~>*) $map $source $target $text $rule $profile)))

(= (grade:image (Grading $map $source $target $text $comparison $profile) $paths $mode $deps
      (rewrite $label $ctx $ps $lhs $rhs $binding))
   (let* (($guards (grade:premises $paths $deps $ps))
          ((Comparison $prefix $_ (Catalogue $received $_2) $_3 $receivers) $comparison)
          ($index (if (== $guards $ps) $comparison (Comparison $prefix False (Catalogue $received none) $profile $receivers)))
          ($decl (drewrite (rewrite $label $ctx $guards $lhs $rhs $binding))))
     (let $image (gslt:guarded-declaration-image $mode $map (SourceReading $source LNil)
                  $target $text $index rewrite-premises $profile $label $decl)
       (if (and (== $mode path-conclusion) (not (== $guards $ps)))
           (lift:resolve ~>* $map $source $target $text $comparison
              (rewrite $label $ctx $ps $lhs $rhs $binding) $image)
           $image))))

(= (grade:derive $problem $paths LNil) (Ok LNil))
(= (grade:derive $problem $paths (LCons (Row $rel $deps $rule) $rest))
   (let $mode (if (gslt:member $rel $paths) path-conclusion steps)
     (case (grade:image $problem $paths $mode $deps $rule)
       (((Ok $images)
         (case (grade:derive $problem $paths $rest)
           (((Ok $more) (Ok (gslt:append $images $more)))
            ($miss $miss))))
        ($miss (if (== $mode steps) (Widen $rel) $miss))))))

(= (grade:strict LNil $paths) LNil)
(= (grade:strict (LCons (Row $rel $_ $_2) $rest) $paths)
   (let $tail (grade:strict $rest $paths)
     (if (or (grade:may-widen $rel $paths) (gslt:member $rel $tail)) $tail (LCons $rel $tail))))

; Widen each relation at most once. Rebuild all the images after
; every widening, including rules already visited in this pass.
(= (grade:close $problem $rows $paths)
   (case (grade:derive $problem $paths $rows)
     (((Widen any-sort) none)
      ((Widen $rel) (grade:close $problem $rows (LCons $rel $paths)))
      ((Ok $images)
       ; With no widening the existing whole-presentation step check
       ; can also certify the judgment and equation images.
       (if (== $paths LNil) none
           (Ok (RewriteImages
             (graded (gslt:tagged steps (grade:strict $rows $paths))
                     (gslt:tagged paths (gslt:reverse $paths))) $images))))
      ((TransportPending $phase $label) (TransportPending $phase $label))
      ($miss none))))

(= (grade:retry $map $source $target $text $comparison $profile $rules $miss)
   (case (grade:rules $source (gslt:language-types $source) $rules)
     (((some $rows)
       (let $problem (Grading $map $source $target $text $comparison $profile)
         (case (grade:close $problem $rows LNil)
           ((none $miss) ($result $result)))))
      (none $miss))))

; The guarantee on rewrite conclusions of a checked interpretation.
(= (gslt:rewrite-grades $result)
   (case $result
     (((TheoryMapWitnesses (MapSource $_ $_2 $_3 $_4 (ComputationImages $_5 $_6 $_7 $_8 (RewriteImages $mode $_9))) $_10 $_11 $_12)
       $mode)
      ($bad $bad))))

(= (gslt:rewrite-image-list $direction $map $source $target $program $comparison LNil $profile) (Ok LNil))
(= (gslt:rewrite-image-list $direction $map $source $target $program $comparison (LCons $rule $rest) $profile)
   (case (gslt:rewrite-image $direction $map $source $target $program $comparison $rule $profile)
     (((Ok $images)
       (case (gslt:rewrite-image-list $direction $map $source $target $program $comparison $rest $profile)
         (((Ok $tail) (Ok (gslt:append $images $tail))) ($other $other))))
      ($other $other))))

; Frame declarations are the only positions at which a child's step
; lifts directly. Equation congruence does not supply these permissions.
(= (gslt:declared-frames $language LNil) LNil)
(= (gslt:declared-frames $language (LCons $rule $rules))
   (gslt:append (gslt:frame-places $language $rule) (gslt:declared-frames $language $rules)))

(= (gslt:context-port $frames $head $i)
   (let $name (repr $head)
     (or (gslt:member (ContextPort $name $i none) $frames)
         (gslt:member (ContextPort $name "each" none) $frames))))

(= (gslt:context-body LNil $head $i) False)
(= (gslt:context-body (LCons (ContextPort $name $position $domain) $rest) $head $i)
   (or (and (== $name (repr $head)) (and (== $position $i) (not (== $domain none))))
       (gslt:context-body $rest $head $i)))

(= (gslt:permitted-place $frames $term LNil) True)
(= (gslt:permitted-place $frames $term (LCons $i $tail))
   (let ($head $args) (decons-atom $term)
     (case (gslt:nth (gslt:tuple-list $args) $i)
       (((some $child)
         (case (Pair (gslt:binder-form $child) $tail)
           (((Pair (some (Binder $_ $_2 $body)) (LCons 0 $rest))
             (and (gslt:context-body $frames $head $i)
                  (gslt:permitted-place $frames $body $rest)))
            ($term-field
             (and (gslt:context-port $frames $head $i)
                  (gslt:permitted-place $frames $child $tail))))))
        (none False)))))

(= (gslt:permitted-places $frames $term LNil) True)
(= (gslt:permitted-places $frames $term (LCons $path $rest))
   (and (gslt:permitted-place $frames $term $path)
        (gslt:permitted-places $frames $term $rest)))

(= (gslt:rigid-arguments $n)
   (if (== $n 0) ()
       (gslt:prepend-field (gslt:bound-index-atom (- $n 1)) (gslt:rigid-arguments (- $n 1)))))

; Inspect the same normal form used to locate the hole. The outer
; indices stand for the formal slots. Beneath a binder a higher-order
; slot can only be applied to distinct local variables. A whole
; operand could otherwise be copied or discarded by substitution.
(= (gslt:context-variables $depth LNil) True)
(= (gslt:context-variables $depth (LCons $v $rest))
   (case (gslt:evidence-index $v)
     (((some $i) (and (< $i $depth)
                      (and (not (gslt:member $v $rest)) (gslt:context-variables $depth $rest))))
      (none False))))

(= (gslt:context-fields $depth LNil) True)
(= (gslt:context-fields $depth (LCons $x $xs))
   (and (gslt:context-field $depth $x) (gslt:context-fields $depth $xs)))

(= (gslt:context-field $depth $term)
   (if (and (== (get-metatype $term) Expression) (not (== $term ())))
       (let ($head $args) (decons-atom $term)
         (case $head
           ((lam (case $args ((($body) (gslt:context-field (+ 1 $depth) $body)) ($_ False))))
            (@apply
             (case (gslt:tuple-list $args)
               (((LCons $slot $vs)
                 (case (gslt:evidence-index $slot)
                   (((some $i) (and (>= $i $depth) (gslt:context-variables $depth $vs)))
                    (none False))))
                (LNil False))))
            ($_2 (and (== (get-type $head) String)
                     (gslt:context-fields $depth (gslt:tuple-list $args)))))))
       (case (gslt:evidence-index $term) (((some $_3) True) (none False)))))

(= (gslt:context-template $map $head $value)
   (case (gslt:lookup-type (gslt:interp-ops $map) $head)
     (((some (OpTemplate $_ $_2 $_3)) (gslt:context-field 0 (gslt:alpha-canon LNil $value)))
      ($_4 True))))

; Mark the selected slot by a fresh index in its actual scope.
; The normal form of the template shows exactly which receiving
; positions carry it. A path may duplicate or discard the position.
(= (gslt:context-image $direction $map $frames (apply $head $args) $position $kind $profile)
   (let* (($size (gslt:length $args))
          ($marker (- $size (+ $position 1)))
          ($variables (gslt:tuple-list (gslt:rigid-arguments $size)))
          ($fields (if (== $kind binder)
                     (gslt:replace-equation-port $position (lam (gslt:bound-index-atom (+ $marker 1))) $variables)
                     $variables))
          ($source (gslt:tagged $head $fields)))
     (case (gslt:normalize-equation-term (gslt:stage-image $map $source LNil 0 False) $size $profile)
       (((Ok $value)
         (let $places (gslt:equation-hole-paths $value $marker LNil)
           (and (gslt:context-template $map $head $value)
                (and (or (== $direction ~>*) (== (gslt:length $places) 1))
                     (gslt:permitted-places $frames $value $places)))))
        ($bad False)))))

(= (gslt:keeps-context $direction $map $frames $lhs $rhs $before $after $profile)
   (case (Pair $lhs $rhs)
     (((Pair (apply $head $xs) (apply $target $ys))
       (case (gslt:transform-slot $before $after 0 (LCons $before (LCons $after LNil)) none $xs $ys)
         (((some ($position $kind))
           (gslt:context-image $direction $map $frames $lhs $position $kind $profile))
          (none False))))
      ($other False))))

(= (gslt:context-assumption $language $head $args $position $kind)
   (let* (((some $operator) (gslt:find-rule $head (gslt:language-terms $language)))
          ((some $field) (gslt:nth (gslt:occurrence-params $operator $args) $position))
          ((some $type) (gslt:parameter-type $field)))
     (case (Pair $kind $type)
       (((Pair binder (tarrow $domain $codomain))
         (BinderField (gslt:type-atom $domain) (gslt:type-atom $codomain)))
        ((Pair term $ordinary) (ValueField (gslt:type-atom $ordinary)))))))

; A derived context has a proof under the assumption of a child step.
; The occurrence of a child step in a proof is identified by its path,
; so index its open proof by the source head and the selected field.
(= (gslt:derived-frame $direction $source $map $program $frame $label
      $lhs $rhs $before $after $profile)
   (let $pending (TransportPending context-image $label)
     (case (Pair $lhs $rhs)
       (((Pair (apply $head $xs) (apply $head $ys))
         (case (gslt:transform-slot $before $after 0 (LCons $before (LCons $after LNil)) none $xs $ys)
           (((some ($i $kind))
             (case (gslt:frame-law $direction $source $map $program $frame $profile)
               (((some (LCons (ConditionalImage $label $formals (LCons $grade LNil) $claim) LNil))
                 (let $slot (gslt:context-assumption $source $head $xs $i $kind)
                   (Ok (LCons (ContextImage $head $i $slot $grade (RuleImage $label $formals $claim)
                                (Ends $before $after)) LNil))))
                ($other $pending))))
            (none $pending))))
        ($other $pending)))))

; Form the premise in its source scope before applying the map. A copied
; operand can be applied under a new binder in the template. Inferring
; dependencies from the unreduced application would bind both variables.
; Try a path assumption first, then a law under one step for induction.
(= (gslt:frame-law $direction $source $map $program $frame $profile)
   (let $lifted (gslt:derive-conditional-image (if (== $direction ~>*) paths steps)
                  $map (FrameSource $source) $program $frame $profile)
     (if (and (== $direction ~>*) (== $lifted none))
         (gslt:derive-conditional-image path-conclusion
           $map (FrameSource $source) $program $frame $profile)
         $lifted)))

(= (gslt:find-rule-image $name (LCons (ContextImage $head $i $slot $grade $law $ends) $rest))
   (if (== $name (FrameOf $head $i)) (some (ContextImage $head $i $slot $grade $law $ends))
       (gslt:find-rule-image $name $rest)))

(= (gslt:check-frame $direction $map $language (language $name $types $terms $eqs $rules) $program
    (rewrite $label $vars (LCons (step (fvar $before) (fvar $after)) LNil) $lhs $rhs none) $profile)
   (let* (($target (language $name $types $terms $eqs $rules))
          ($source (drewrite (rewrite $label $vars (LCons (step (fvar $before) (fvar $after)) LNil) $lhs $rhs none)))
          ((drewrite $mapped) (gslt:edit-declaration $map $source))
          ($places (gslt:declared-frames $target $rules))
          ($direct (gslt:frame-places $target $mapped)))
     (if (or (and (not (== $direct LNil)) (gslt:all-member $direct $places))
             (gslt:keeps-context $direction $map $places $lhs $rhs $before $after $profile))
         (Ok LNil)
         (gslt:derived-frame $direction $language $map $program $source $label $lhs $rhs $before $after $profile))))

(= (gslt:rewrite-image $direction $map $source $target $program $comparison
     (rewrite $label $types $premises $lhs $rhs $binding) $profile)
   (let $rule (rewrite $label $types $premises $lhs $rhs $binding)
         (case (gslt:context-readings $source $rule)
           (((Readings LNil $instances)
             (lift:resolve $direction $map $source $target $program $comparison $rule
               (gslt:guarded-declaration-image (if (== $direction ~>*) paths steps)
                 $map (SourceReading $source LNil) $target $program $comparison rewrite-premises $profile $label (drewrite $rule))))
            ((Readings $places $instances)
             (case (gslt:check-frame $direction $map $source $target $program $rule $profile)
               (((Ok $frames)
                 (if (== $instances LNil) (Ok $frames)
                     (case (gslt:guarded-declaration-image (if (== $direction ~>*) paths steps)
                             $map (SourceReading $source LNil) $target $program $comparison rewrite-premises $profile $label (drewrite $rule))
                       (((Ok $images) (Ok (gslt:append $frames $images)))
                        ($bad $bad)))))
                ($bad $bad))))))))

; An occurrence travels with its term image before the carrier is ordered.
(= (gslt:guard-values $map (Carrier $head $args $binders) $profile)
   (let* (($depth (gslt:length $binders))
          ($mapped (gslt:stage-arguments-image $map $binders $depth False $args))
          ($tuple (gslt:tagged tuple $mapped)))
     (case (gslt:normalize-equation-term $tuple $depth $profile)
       (((Ok $values) (Ok (gslt:receipt-fields tuple $values)))
        ($other $other)))))

(= (gslt:guard-positions $map (Carrier $head $args $binders) $profile)
   (case (gslt:guard-values $map (Carrier $head $args $binders) $profile)
     (((Ok $values)
       (case (gslt:carrier-positions $head $args $values $binders (gslt:length $binders))
         (((Positions $old $new) (Ok (Positions $old $new))) ($bad $bad))))
      ($other $other))))

(= (gslt:map-guard-member $map (Carrier $head $args $binders) $index $profile)
   (if (gslt:stage-unordered-head $map $head)
       (case (gslt:guard-positions $map (Carrier $head $args $binders) $profile)
         (((Ok $positions)
           (case (gslt:stage-position $positions $index)
             (((AtMember $original $image) (Ok (member-proof $image))) ($bad $bad))))
          ($bad $bad)))
       (Ok (member-proof $index))))

(= (gslt:map-guard-each $map (Carrier $head $args $binders) $images $profile)
   (if (gslt:stage-unordered-head $map $head)
       (case (gslt:guard-positions $map (Carrier $head $args $binders) $profile)
         (((Ok (Positions $old $new)) (Ok (gslt:ordered-citations (Positions $old $new) $images)))
          ($bad $bad)))
       (Ok (gslt:tagged each-proof $images))))

; Replay the source first. A selection takes the proofs of the
; receiver's premises from the checked source receipt.
(= (gslt:map-guard-premises $map $laws $rules $binders (gslt:premise-selection $grades $arity $slots) $proofs $profile)
   (if (and (== (gslt:length $proofs) $arity) (gslt:all-member $slots (gslt:range-from 0 $arity)))
       (gslt:map-guard-premises $map $laws $rules $binders $grades (gslt:select-ports $slots $proofs) $profile)
       (gslt:bad "invalid citation positions for the selected source reading" $proofs)))

; The remaining citations establish inhabitation of omitted parameters.
; They follow the ordered source premises and carry ordinary scoped values.
(= (gslt:map-guard-premises $map $laws $rules $binders LNil $proofs $profile)
   (case $proofs
     ((LNil (Ok LNil))
      ((LCons (inhabitant $value) $rest)
       (gslt:map-guard-premises $map $laws $rules $binders (LCons exact LNil) $proofs $profile))
      ($_ (gslt:bad "an additional citation must supply an inhabitant" $proofs)))))
(= (gslt:map-guard-premises $map $laws $rules $binders (LCons $grade $grades) LNil $profile)
   (gslt:bad "missing a premise citation" $grade))
(= (gslt:map-guard-premises $map $laws $rules $binders (LCons $grade $grades) (LCons $proof $rest) $profile)
   (case (gslt:map-guard-premise $map $laws $rules $binders $grade $proof $profile)
     (((Ok $image)
       (case (gslt:map-guard-premises $map $laws $rules $binders $grades $rest $profile)
         (((Ok $more) (Ok (LCons $image $more))) ($other $other))))
      ($other $other))))

(= (gslt:raw-step-reading $path)
   (case $path
     (((scope $sorts $body)
       (case (gslt:raw-step-reading $body) (((some $step) (some (scope $sorts $step))) (none none))))
      ((prove $sort $a ~>* $b (witness (prove $step-sort $a ~> $b (witness $edge))))
       (some (step $sort $a $b (witness $edge))))
      ($other
       (case (gslt:binder-form $path)
         (((some (Binder $head $label $body))
           (case (gslt:raw-step-reading $body)
             (((some $step) (some (gslt:rebind $head $step))) (none none))))
          (none none)))))))

; A relation premise may cite a fact or a single native transition.
; Its exact grade retains that choice through a shared proof reference.
(= (gslt:cites-step $proof)
   (case $proof
     (((step $_ $_2 $_3 $_4) True)
      ((scope $_5 $body) (gslt:cites-step $body))
      ((matched $_6 $body) (gslt:cites-step $body))
      ($_7 (case (gslt:binder-form $proof)
            (((some (Binder $_8 $_9 $body)) (gslt:cites-step $body))
             (none False)))))))

(= (gslt:use-proof-image (RuleImagesWithCitations $rules $citations) $id $grade)
   (case (gslt:lookup-type $citations $id)
     (((some (ProofUses $path $step $_ $direct))
       (if (or (== $grade step) (and (== $grade exact) $direct)) $step (Ok $path)))
      (none (gslt:bad "a proof reference needs an earlier checked image" $id)))))

(= (gslt:map-guard-premise $map $laws $rules $binders $grade $proof $profile)
   (case $proof
     (((matched $choice $body)
       (case (gslt:guarded-choice $map $choice)
         (((Ok $moved)
           (case (gslt:map-guard-premise $map $laws $rules $binders $grade $body $profile)
             (((Ok $image) (Ok (gslt:matched-use $moved $image))) ($bad $bad))))
          ($bad $bad))))
      ((proof-ref $id) (gslt:use-proof-image $rules $id $grade))
      ((scope $sorts $body)
       (let $types (gslt:stage-sort $map $sorts)
         (case (gslt:map-guard-premise (gslt:with-caller $map $types) $laws $rules LNil $grade $body $profile)
           (((Ok $image) (Ok (scope $types $image))) ($other $other)))))
      ((step $type $left $right $witness)
       (let $path (gslt:map-path-claim $map $laws $rules (gslt:length $binders)
                     (prove $type $left ~> $right $witness) $profile)
         (if (== $grade path) $path
             (case $path
               (((Ok $body)
                 (case (gslt:raw-step-reading $body)
                   (((some $step) (Ok $step)) (none (TransportPending raw-premise-step $body)))))
                ($other $other))))))
      ((prove $type $left = $right $witness)
       (gslt:map-equation-claim $map $laws $rules (gslt:length $binders) $proof $profile))
      ((fact $_ $_2 $_3) (gslt:map-query-reply $map $binders $proof $profile))
      ((prove $type $left ~>* $right $witness)
       (gslt:map-path-claim $map $laws $rules (gslt:length $binders)
         (prove $type $left ~>* $right $witness) $profile))
      ((member-at $carrier $index) (gslt:map-guard-member $map (gslt:read-carrier $carrier) $index $profile))
      ($other
       (case (gslt:binder-form $proof)
         (((some (Binder $head $label $body))
           (case (gslt:map-guard-premise $map $laws $rules (LCons $head $binders) $grade $body $profile)
             (((Ok $image) (Ok (gslt:rebind $head $image))) ($bad $bad))))
          (none
           (let ($head $fields) (decons-atom $proof)
             (case $head
               ((each-at
                 (let* ((($carrier $uses) (decons-atom $fields))
                        ((each $member-grade) $grade)
                        ($members (gslt:tuple-list $uses)))
                   (case (gslt:map-guard-premises $map $laws $rules $binders
                            (gslt:replicate (gslt:length $members) $member-grade LNil) $members $profile)
                     (((Ok $images) (gslt:map-guard-each $map (gslt:read-carrier $carrier) $images $profile))
                      ($bad $bad)))))
                (presented-fact (gslt:map-presented-query $map $laws $rules $binders $fields $profile))
                ; the premises about one member of a collection
                (premises
                 (let $uses (gslt:tuple-list $fields)
                   (case (gslt:map-guard-premises $map $laws $rules $binders
                            (gslt:replicate (gslt:length $uses) $grade LNil) $uses $profile)
                     (((Ok $images) (Ok (gslt:tagged premises $images))) ($bad $bad)))))
                ($leaf
                 (let $image (gslt:stage-citation $map $proof $binders)
                   (case (gslt:bad-in $image) (((some $bad) $bad) (none (Ok $image))))))))))))))))

(= (gslt:fill-guarded-path $use $current $target $from $to $ambient $depth LNil)
   (if (gslt:alpha-eq $current $target) (Ok LNil) (TransportPending guarded-context ($current $target))))
(= (gslt:fill-guarded-path (GuardUse $rule $action $inverse $premises $suffix) $current $target $from $to $ambient
     $depth (LCons $place $rest))
   (case (Pair (gslt:equation-place $current $place $ambient LNil)
               (gslt:equation-place $target $place $ambient LNil))
     (((Pair (EquationPlace $before $depth $frames) (EquationPlace $after $depth $unused))
       (if (or (== $place LNil) (gslt:same $from $to))
           (let* (($next (gslt:fill-equation-place $frames $after))
                  ($address (gslt:image-call-address (gslt:append $place $suffix)))
                  ($end (if $inverse $current $next))
                  ($use (gslt:prepend-field $action (if (== $premises (premises)) ($rule $address $end)
                                                ($rule $address $end $premises))))
                  ($edge (if $inverse (symmetry $next $use) $use))
                  ($relation (if (== $action rewrite) ~> =))
                  ($sort (gslt:probe-path-sort $from $to)))
             (case (gslt:fill-guarded-path (GuardUse $rule $action $inverse $premises $suffix) $next $target
                      $to $to $ambient $depth $rest)
               (((Ok $tail) (Ok (LCons (prove $sort $current $relation $next (witness $edge)) $tail)))
                ($bad $bad))))
           (TransportPending dependent-frame-path $place)))
      ($other (TransportPending guarded-context $place)))))

; Every occurrence of the enclosing image carries each relative place
; of the declaration, in the order checked by the interpretation.
(= (gslt:under-place $prefix LNil) LNil)
(= (gslt:under-place $prefix (LCons $at $rest))
   (LCons (gslt:append $prefix $at) (gslt:under-place $prefix $rest)))
(= (gslt:under-places LNil $relative) LNil)
(= (gslt:under-places (LCons $prefix $rest) $relative)
   (gslt:append (gslt:under-place $prefix $relative) (gslt:under-places $rest $relative)))

; A matching declaration uses the same local alignment after moving
; its positions. Only the enclosing path is a context. Derived paths
; instead have their own selections from the proof of the rule image.
(= (gslt:guarded-choice $map $choice)
   (let $moved (gslt:stage-choice $map $choice)
     (case (gslt:bad-in $moved)
       ((none (Ok $moved))
        ((some (gslt:bad choice-order $where)) (TransportPending choice-order $where))
        ((some $bad) $bad)))))

(= (gslt:guarded-suffix $map none) (Ok LNil))
(= (gslt:guarded-suffix $map (some $choice))
   (case (gslt:guarded-choice $map $choice)
     (((Ok $moved) (Ok (gslt:with-choice LNil $moved))) ($bad $bad))))

(= (gslt:carry-guarded-path $map $laws $rules $rule $grades $relative $action $inverse $address $source $before $after
     $from $to $ambient $premises $profile)
   (let (Pair $path $selection) (gslt:split-choice (gslt:receipt-fields at $address))
     (case (gslt:equation-place $source $path $ambient LNil)
       (((EquationPlace $subject $depth $frames)
         (case (gslt:image-places $map $source $ambient $path $profile)
           (((Ok $places)
             (case (gslt:map-guard-premises $map $laws $rules LNil $grades (gslt:receipt-fields premises $premises) $profile)
               (((Ok $images)
                 (case (gslt:guarded-suffix $map $selection)
                   (((Ok $suffix)
                     (gslt:fill-guarded-path
                       (GuardUse $rule $action $inverse (gslt:tagged premises $images) $suffix)
                       $before $after $from $to $ambient $depth (gslt:under-places $places $relative)))
                    ($bad $bad))))
                ($bad $bad))))
            ($bad $bad))))
        ($bad $bad)))))

; Substituting a sort argument supplies its constructor term. As in
; tc_sort_value, the nullary form names the sort at an endpoint.
; Keep constructor applications intact inside dependent operands.
(= (gslt:endpoint-sort $type)
   (case $type
     ((($name) (if (or (== (get-type $name) String) (== (get-metatype $name) Symbol)) $name $type))
      ($other $other))))

(= (gslt:path-annotation $type)
   (let (Pair $from $to) (gslt:path-sorts $type)
     (gslt:probe-path-sort (gslt:endpoint-sort $from) (gslt:endpoint-sort $to))))

(= (gslt:lift-path-segment $frames $place $outer (prove $sort $left $op $right $witness))
   (prove (if (== $frames LNil) (gslt:path-annotation $sort) $outer) (gslt:fill-equation-place $frames $left) $op
     (gslt:fill-equation-place $frames $right)
     (gslt:tagged witness (gslt:lift-equation-path $frames $place (gslt:receipt-fields witness $witness)))))

(= (gslt:lift-path-segments $frames $place $outer LNil) LNil)
(= (gslt:lift-path-segments $frames $place $outer (LCons $segment $rest))
   (LCons (gslt:lift-path-segment $frames $place $outer $segment)
     (gslt:lift-path-segments $frames $place $outer $rest)))

(= (gslt:place-path-witness (RuleImage $name $formals (prove $type $left $direction $right $checked))
     $frames $place $before $after $from $to $witness)
   (let* (($sort (gslt:probe-path-sort $from $to))
          ($segments (if (== $direction ~>*)
                         (gslt:receipt-fields witness $witness)
                         (LCons (prove $sort $before $direction $after $witness) LNil))))
     (if (or (== $place LNil) (gslt:same $from $to))
         (Ok (gslt:lift-path-segments $frames $place $from $segments))
         (TransportPending dependent-frame-path $place))))

(= (gslt:place-path-witness (RuleApplication $law $given $depth) $frames $place $before $after $from $to $witness)
   (gslt:place-path-witness $law $frames $place $before $after $from $to $witness))

; A chain's witness is the joined path of its steps' laws.
(= (gslt:place-path-witness (RuleChain (RuleImage $name $formals (prove $type $left $direction $right $checked))
     $ends $child $depth) $frames $place $before $after $from $to $witness)
   (gslt:place-path-witness (RuleImage $name $formals (prove $type $left ~>* $right $checked))
     $frames $place $before $after $from $to $witness))

(= (gslt:fill-rewrite-image $map $law $current $target $from $to $ambient LNil $profile)
   (if (gslt:alpha-eq $current $target) (Ok LNil) (TransportPending rewrite-context ($current $target))))
(= (gslt:fill-rewrite-image $map $law $current $target $from $to $ambient (LCons $place $rest) $profile)
   (case (Pair (gslt:equation-place $current $place $ambient LNil) (gslt:equation-place $target $place $ambient LNil))
     (((Pair (EquationPlace $before $depth $frames) (EquationPlace $after $depth $unused))
       (case (gslt:instantiate-rule-image $map $frames $law $before $after $depth $profile)
         (((Ok $witness)
           (case (gslt:place-path-witness $law $frames $place $before $after $from $to $witness)
             (((Ok $first)
               (case (gslt:fill-rewrite-image $map $law (gslt:fill-equation-place $frames $after) $target
                       $from $to $ambient $rest $profile)
                 (((Ok $tail) (Ok (gslt:append $first $tail))) ($other $other))))
              ($other $other))))
          ($other $other))))
      ($other (TransportPending rewrite-context $place)))))

; A path through an ordinary frame just moves the redex. At the first
; frame proved by a derivation, cut its child step against the open
; proof of that frame. The recursive call has a shorter address.
(= (gslt:first-derived-frame $rules $source $prefix LNil) none)
(= (gslt:first-derived-frame $rules $source $prefix (LCons $i $tail))
   (if (and (== (get-metatype $source) Expression) (== (get-metatype $i) Grounded))
       (let* ((($head $children) (decons-atom $source))
              ($field (gslt:append $prefix (LCons $i LNil))))
         (case (gslt:find-rule-image (FrameOf $head $i) $rules)
           (((some (ContextImage $_ $_2 (ValueField $type) $grade $law $ends))
             (UseFrame $prefix $field $tail $type none $grade $law $ends))
            ((some (ContextImage $_3 $_4 (BinderField $domain $type) $grade $law $ends))
             (case $tail
               (((LCons 0 $rest) (UseFrame $prefix (gslt:append $field (LCons 0 LNil))
                                     $rest $type (some $domain) $grade $law $ends))
                ($other (TransportPending body-position $field)))))
            (none
             (case (gslt:nth (gslt:tuple-list $children) $i)
               (((some $child) (gslt:first-derived-frame $rules $child $field $tail))
                (none (TransportPending missing-field $field))))))))
       (TransportPending source-position $prefix)))

(= (gslt:edge-frame $rules $source $edge)
   (case $edge
     (((rewrite $label $address $value)
       (gslt:first-derived-frame $rules $source LNil (gslt:context-path $address)))
      ((rewrite $label $address $value $premises)
       (gslt:first-derived-frame $rules $source LNil (gslt:context-path $address)))
      ($other none))))

; A written representative (in W) names the subject as written. W is
; equal to the subject modulo the collection laws. The edge is carried
; as its plain edge on W, and the receiving step names the image of W.
(= (gslt:written-split $address)
   (case (gslt:context-path $address)
     (((LCons (in $written) $path) (Written $written $path))
      ($path (Plain $path)))))

(= (gslt:plain-address $address)
   (case (gslt:receipt-fields at $address)
     (((LCons (in $written) $rest) (gslt:image-call-address $rest))
      ($_ $address))))

(= (gslt:edge-written $edge)
   (case $edge
     ((($action $label $address $value)
       (case (gslt:written-split $address)
         (((Written $written $path) (Written $written ($action $label (gslt:plain-address $address) $value)))
          ($_ none))))
      (($action $label $address $value $premises)
       (case (gslt:written-split $address)
         (((Written $written $path)
           (Written $written ($action $label (gslt:plain-address $address) $value $premises)))
          ($_2 none))))
      ($_3 none))))

(= (gslt:edge-address $edge)
   (case $edge
     ((($action $label $address $value) $address)
      (($action $label $address $value $premises) $address)
      ($_ (at)))))

; The child of a derived frame is written in turn: its representative
; is the part of W below the frame.
(= (gslt:child-address $address $written $rest)
   (let* (((Pair $_ $selection) (gslt:split-choice (gslt:receipt-fields at $address)))
          ($ports (case $selection
                    ((none $rest) ((some $choice) (gslt:append $rest (LCons $choice LNil)))))))
     (gslt:image-call-address (case $written ((none $ports) ((some $part) (LCons (in $part) $ports)))))))

(= (gslt:child-edge (rewrite $label $address $value) $written $rest $target)
   (rewrite $label (gslt:child-address $address $written $rest) $target))
(= (gslt:child-edge (rewrite $label $address $value $premises) $written $rest $target)
   (rewrite $label (gslt:child-address $address $written $rest) $target $premises))

; A binding field is opened one level inside the frame. The body
; retains this depth. Matching the enclosing boundary consumes it once.
(= (gslt:frame-proof $map $laws $rules $source $ambient $edge $written
     (UseFrame $prefix $field $rest $type $binder $grade $law $ends))
   (case (Pair (gslt:equation-place $source $field $ambient LNil)
               (gslt:equation-place (gslt:equation-edge-end $edge) $field $ambient LNil))
     (((Pair (EquationPlace $x $depth $_) (EquationPlace $y $depth $_2))
       (let $child (step $type $x $y (witness (gslt:child-edge $edge (if $written (some $x) none) $rest $y)))
         (let $body (FrameChild $laws $rules $grade $child $depth)
           (case $binder
             ((none (Ok (RuleChain $law $ends $body $depth)))
              ((some $domain)
               (Ok (RuleChain $law (ScopedEnds $ends (gslt:stage-sort $map $domain)) $body (- $depth 1)))))))))
      ($other (TransportPending child-position $field)))))

; Map the child at each receiving site, once its caller domains are
; known. Nested premises must reopen the caller and the field itself.
; A path premise takes the entire image. A step premise uses its frame
; proof once per firing. A conversion lifts by congruence at every copy.
(= (gslt:frame-chain $map $ends (FrameChild $laws $rules $grade $child $depth) $sorts $profile)
   (let* (($fields (case $ends
                     (((ScopedEnds $_ $domain) (gslt:append $sorts (LCons $domain LNil)))
                      ($_2 $sorts))))
          ($local (gslt:with-caller $map (gslt:tagged sorts $fields))))
     (case (gslt:map-guard-premise $local $laws $rules (gslt:replicate $depth lam LNil)
             path $child $profile)
       (((Ok $path)
         (if (== $grade path) (Ok (LCons $path LNil))
             (case (gslt:path-steps (Joins $map $fields $profile) $path)
               (((some $steps) (Ok $steps))
                (none (TransportPending raw-premise-step $path))))))
        ($bad $bad)))))

; Set contraction and flattening can change a representative at a join.
; Check the empty conversion in the receiving program, under the entire
; telescope. Never use a search for a proof with the requested endpoints.
(= (gslt:join-ends (Joins $map $fields $profile) $sort $x $y)
   (if (gslt:alpha-eq $x $y) True
       (case (gslt:lookup-type (gslt:interp-collections $map) receiving-program)
         (((some $program)
           (let* (($n (gslt:length $fields))
                  ($type (parse (lift:arrow $fields $sort)))
                  ($claim (prove $type (gslt:proof-lambdas $x $n) = (gslt:proof-lambdas $y $n) (witness))))
             (case (gslt:run-stage-goal $program (check-proof $claim) $profile)
               ((((proof checked (work $_))) True) ($_2 False)))))
          (none False)))))

; Keep conversion evidence. The declared relation must admit each
; intermediate sort and joins must agree in the receiver.
(= (gslt:path-steps $joins $path)
   (case $path
     (((prove $sort $a ~>* $b $witness)
       (gslt:segment-steps $joins $sort $a $b (gslt:receipt-fields witness $witness)))
      ($other none))))
(= (gslt:segment-steps $joins $sort $a $b LNil)
   (if (gslt:join-ends $joins $sort $a $b) (some LNil) none))
(= (gslt:segment-steps $joins $sort $a $b (LCons $segment $rest))
   (case $segment
     (((prove $type $x $op $y $witness)
       (if (and (gslt:same (gslt:path-annotation $type) (gslt:path-annotation $sort))
                (and (gslt:join-ends $joins $sort $a $x) (or (== $op ~>) (== $op =))))
           (case (gslt:segment-steps $joins $sort $y $b $rest)
             (((some $steps)
               (some (LCons (if (== $op ~>) (step $sort $x $y $witness) $segment) $steps)))
              (none none)))
           none))
      ($other none))))

(= (gslt:carry-path-action $map $laws $rules $source $before $after $from $to $ambient $edge $profile)
   (case (gslt:edge-written $edge)
     (((Written $written $plain)
       (gslt:carry-edge-action $map $laws $rules $written $before $after $from $to $ambient $plain True $profile))
      (none
       (gslt:carry-edge-action $map $laws $rules $source $before $after $from $to $ambient $edge False $profile)))))

(= (gslt:carry-edge-action $map $laws $rules $source $before $after $from $to $ambient $edge $written $profile)
   (let $frame (gslt:edge-frame $rules $source $edge)
     (case $frame
       ((none
         (if $written
             (gslt:carry-written-action $map $laws $rules $source $before $after $from $to $ambient $edge $profile)
             (gslt:carry-direct-action $map $laws $rules $source $before $after $from $to $ambient $edge $profile)))
        ((UseFrame $prefix $_ $_2 $_3 $_4 $_5 $_6 $_7)
         (case (gslt:frame-proof $map $laws $rules $source $ambient $edge $written $frame)
           (((Ok $image)
             (case (gslt:image-places $map $source $ambient $prefix $profile)
               (((Ok $places)
                 (case (gslt:fill-rewrite-image $map $image $before $after $from $to $ambient $places $profile)
                   (((Ok $segments) (PathPart $to $segments)) ($bad $bad))))
                ($bad $bad))))
            ($bad $bad))))
        ($bad $bad)))))

; The receiving place of a written edge, in the normal form used by the
; step and as written in the image of W. A derived operation around the
; place is applied first (gslt:reduce-image). When the image erases the
; place, no receiving step acts there. When it copies the place, the
; first receiving step acts at the first copy; the written image names
; it when the copies are written at their normal-form places. Otherwise
; (copies merged by the collection laws, or reordered) no written
; occurrence is the place of one step, and the steps keep their
; normal-form addresses.
(= (gslt:written-place $map $written $path $ambient $profile)
   (case (Pair (gslt:image-places $map $written $ambient $path $profile)
               (gslt:equation-place $written $path $ambient LNil))
     (((Pair (Ok LNil) $_) Erased)
      ((Pair (Ok (LCons $place $copies)) (EquationPlace $part $depth $frames))
       (let* (($image (gslt:reduce-image (gslt:stage-image $map $written LNil 0 False)))
              ($context (gslt:reduce-image
                          (gslt:stage-image $map (gslt:fill-equation-place $frames (gslt:bound-index-atom $depth))
                            LNil 0 False))))
         (if (or (gslt:written-redex $image) (gslt:written-redex $context))
             (gslt:bad "an operation image does not bind its operands" $path)
             (case (Pair $copies (gslt:equation-hole-paths $context $ambient LNil))
               (((Pair LNil (LCons $holes LNil)) (WrittenPlace $place (LCons (in $image) $holes)))
                ((Pair $_2 (LCons $place $more))
                 (if (== $more $copies) (WrittenPlace $place (LCons (in $image) $place)) Copied))
                ($_3 Copied))))))
      ((Pair $bad $_4) $bad))))

(= (gslt:written-redex $term)
   (if (and (== (get-metatype $term) Expression) (not (== $term ())))
       (let ($head $args) (decons-atom $term)
         (if (== $head @apply) True (gslt:written-redexes (gslt:tuple-list $args))))
       False))
(= (gslt:written-redexes LNil) False)
(= (gslt:written-redexes (LCons $term $rest))
   (if (gslt:written-redex $term) True (gslt:written-redexes $rest)))

(= (gslt:carry-written-action $map $laws $rules $written $before $after $from $to $ambient $edge $profile)
   (case (gslt:written-place $map $written (gslt:context-path (gslt:edge-address $edge)) $ambient $profile)
     (((WrittenPlace $place $ports)
       (case (gslt:carry-direct-action $map $laws $rules $written $before $after $from $to $ambient $edge $profile)
         (((PathPart $type $segments)
           (case (gslt:written-segments $place $ports $segments)
             (((Ok $kept) (PathPart $type $kept)) ($bad $bad))))
          ($other $other))))
      (Erased (gslt:carry-direct-action $map $laws $rules $written $before $after $from $to $ambient $edge $profile))
      (Copied (gslt:carry-direct-action $map $laws $rules $written $before $after $from $to $ambient $edge $profile))
      ($bad $bad))))

; The first receiving step acts at the image of the source place. Its
; address replaces that place by the written image of W and the place
; in it. Later steps act on terms that W does not name. An edge whose
; image needs no receiving step has no written place.
(= (gslt:written-segments $place $ports LNil) (Ok LNil))
(= (gslt:written-segments $place $ports (LCons (prove $sort $a $relation $b $witness) $rest))
   (case (gslt:receipt-fields witness $witness)
     ((LNil
       (case (gslt:written-segments $place $ports $rest)
         (((Ok $tail) (Ok (LCons (prove $sort $a $relation $b $witness) $tail))) ($bad $bad))))
      ((LCons $edge $edges)
       (case (gslt:written-edge $place $ports $edge)
         (((Ok $first)
           (Ok (LCons (prove $sort $a $relation $b (gslt:tagged witness (LCons $first $edges)))
                      $rest)))
          ($bad $bad)))))))

; A first step that does not act inside the place keeps its normal-form
; address.
(= (gslt:written-edge $place $ports $edge)
   (let $address (gslt:edge-address $edge)
     (case (gslt:strip-prefix $place (gslt:receipt-fields at $address))
       (((some $inside)
         (let $moved (gslt:image-call-address (gslt:append $ports $inside))
           (case $edge
             ((($action $label $old $value) (Ok ($action $label $moved $value)))
              (($action $label $old $value $premises) (Ok ($action $label $moved $value $premises)))
              ($_ (Ok $edge))))))
        (none (Ok $edge))))))

(= (gslt:strip-prefix LNil $ports) (some $ports))
(= (gslt:strip-prefix (LCons $p $prefix) $ports)
   (case $ports
     (((LCons $q $rest) (if (== $p $q) (gslt:strip-prefix $prefix $rest) none))
      ($_ none))))

(= (gslt:carry-rule-use $map $image $source $address $ambient $before $after $from $to $profile)
   (case (gslt:image-places $map $source $ambient (gslt:context-path $address) $profile)
     (((Ok $places)
       (case (gslt:fill-rewrite-image $map $image $before $after $from $to $ambient $places $profile)
         (((Ok $segments) (PathPart $to $segments)) ($bad $bad))))
      ($bad $bad))))

; A source step modulo equations has exactly one proper action. Its
; equality prefix and suffix become equality segments of the image path.
(= (gslt:carry-direct-action $map $laws $rules $source $before $after $from $to $ambient $edge $profile)
   (case $edge
     (((rewrite $label $address $value)
       (gslt:carry-direct-action $map $laws $rules $source $before $after $from $to $ambient
         (gslt:prepend-field rewrite ($label $address $value premises)) $profile))
      ((rewrite $selector $address $value $premises)
       (case (classes:use $selector $rules)
         (((some (RuleImage $label $formals $claim))
           (gslt:carry-rule-use $map (RuleImage $label $formals $claim)
             $source $address $ambient $before $after $from $to $profile))
          ((some (LiftImage $label $receiver $outer $inner $matcher))
           (lift:carry (LiftImage $label $receiver $outer $inner $matcher) $map $laws $rules $source $address
                     $before $after $from $to $ambient $premises $profile))
          ((some (GuardedImage $label $receiving $grades $places))
           (case (gslt:carry-guarded-path $map $laws $rules $receiving $grades $places rewrite False $address
                    $source $before $after $from $to $ambient $premises $profile)
             (((Ok $segments) (PathPart $to $segments)) ($bad $bad))))
          ((some (ConditionalImage $label $formals $grades $claim))
           (case (gslt:conditional-use $map $laws $rules (ConditionalImage $label $formals $grades $claim)
                    $source $address $ambient $premises $profile)
             (((Ok $image)
               (gslt:carry-rule-use $map $image $source $address $ambient $before $after $from $to $profile))
              ($bad $bad))))
          (none (TransportPending rewrite-declaration $selector))
          ($other (TransportPending rewrite-premises $selector)))))
      ($other
       (case (gslt:carry-equation-edge $map $laws $rules $source $before $after $from $ambient $edge $profile)
         (((Ok $edges)
           (PathPart $from (if (gslt:alpha-eq $before $after) LNil
               (LCons (prove $from $before = $after (gslt:tagged witness $edges)) LNil))))
          ($bad $bad)))))))

(= (gslt:carry-step-path $map $laws $rules $source $mapped $from $to $ambient LNil $profile) (Ok LNil))
(= (gslt:carry-step-path $map $laws $rules $source $mapped $from $to $ambient (LCons $edge $rest) $profile)
   (let $target (gslt:equation-edge-end $edge)
     (case (gslt:normalize-equation-term (gslt:stage-image $map $target LNil 0 False) $ambient $profile)
       (((Ok $after)
         (case (gslt:carry-path-action $map $laws $rules $source $mapped $after $from $to $ambient $edge $profile)
           (((PathPart $type $prefix)
             (case (gslt:carry-step-path $map $laws $rules $target $after $type $to $ambient $rest $profile)
               (((Ok $tail) (Ok (gslt:append $prefix $tail))) ($other $other))))
            ($other $other))))
        ($other $other)))))

(= (gslt:carry-path-segments $map $laws $rules $ambient LNil $profile) (Ok LNil))
(= (gslt:carry-path-segments $map $laws $rules $ambient (LCons $segment $rest) $profile)
   (case (gslt:map-path-claim $map $laws $rules $ambient $segment $profile)
     (((Ok (prove $sort $a ~>* $b $prefix))
       (case (gslt:carry-path-segments $map $laws $rules $ambient $rest $profile)
         (((Ok $tail) (Ok (gslt:append (gslt:receipt-fields witness $prefix) $tail))) ($other $other))))
      ($other $other))))

(= (gslt:map-path-body $map $laws $rules $source $a $sort $ambient $direction $witness $profile)
   (if (== $direction ~>*)
       (gslt:carry-path-segments $map $laws $rules $ambient (gslt:receipt-fields witness $witness) $profile)
       (let (Pair $from $to) (gslt:path-sorts $sort)
         (gslt:carry-step-path $map $laws $rules $source $a $from $to $ambient
           (gslt:receipt-fields witness $witness) $profile))))

(= (gslt:map-path-claim $map $laws $rules $ambient $claim $profile)
   (case $claim
     (((scope $sorts $body)
       (let $types (gslt:stage-sort $map $sorts)
         (case (gslt:map-path-claim (gslt:with-caller $map $types) $laws $rules $ambient $body $profile)
           (((Ok $image) (Ok (scope $types $image))) ($other $other)))))
      ((prove $sort $source $direction $target $witness)
       (let* (($type (gslt:stage-sort $map $sort))
              ($before (gslt:normalize-equation-term (gslt:stage-image $map $source LNil 0 False) $ambient $profile))
              ($after (gslt:normalize-equation-term (gslt:stage-image $map $target LNil 0 False) $ambient $profile)))
         (case (Pair $before $after)
           (((Pair (Ok $a) (Ok $b))
             (case (gslt:map-path-body $map $laws $rules $source $a $type $ambient $direction $witness $profile)
               (((Ok $segments) (Ok (prove $type $a ~>* $b (gslt:tagged witness $segments))))
                ($other $other))))
            ($other (TransportPending path-endpoints $other))))))
      ($other
       (case (gslt:binder-form $claim)
         (((some (Binder $head $label $body))
           (case (gslt:map-path-claim $map $laws $rules (+ $ambient 1) $body $profile)
             (((Ok $image) (Ok (gslt:rebind $head $image))) ($bad $bad))))
          (none (TransportPending path-claim $claim))))))))

; An exact premise accepts an image with one proper segment. Its equation
; segments become part of the one-step witness.
(= (gslt:path-actions LNil) (PathActions 0 LNil))
(= (gslt:path-actions (LCons (prove $sort $a $op $b $witness) $rest))
   (let (PathActions $count $tail) (gslt:path-actions $rest)
     (PathActions (+ $count (if (== $op ~>) 1 0))
       (gslt:append (gslt:receipt-fields witness $witness) $tail))))

(= (gslt:replace-root $frames (Enclosing $defs $previous $mode $site $uses) (prove $s $x $op $y $w))
   (let* (($result (sequent $mode (arguments $s $x (view:wrap $frames $op $op) $y) arguments (context)))
          ($node (gslt:prepend-field computed (gslt:prepend-field $result
                   (gslt:prepend-field $site (gslt:tagged (view:wrap $frames $op (prove $s $x $op $y $w)) $uses)))))
          ($nodes (gslt:reverse (LCons $node $previous))))
     (gslt:receipt-with-bodies $defs (gslt:tagged derivation $nodes))))

(= (gslt:single-path-body (Pair $a $b) $witness)
   (if (== (car-atom $witness) witness)
       (case (gslt:path-actions (gslt:receipt-fields witness $witness))
         (((PathActions 1 $edges) (Ok (gslt:tagged witness $edges)))
          ((PathActions $count $_) (TransportPending proper-step-image ($a $b $count)))))
       (TransportPending path-reading $witness)))

(= (gslt:single-path $s $a $b $witness)
   (case (gslt:map-witness-body gslt:single-path-body (Pair $a $b) $witness)
     (((Ok $body) (Ok (prove $s $a ~> $b $body)))
      ($other $other))))

(= (gslt:single-attached $s $x $y $receipt)
   (case (gslt:computation-root $receipt)
     (((Root $s $x $direction $y $proof $context)
       (let* (((Pair $frames $op) (view:unframe $direction))
              ((Pair $_ $body) (view:unframe $proof))
              ($path (case $body (((prove $s $x ~>* $y $w) $w) ($relative $relative)))))
         (if (== $op ~>*)
             (case (gslt:single-path $s $x $y (view:witness read $path))
               (((Ok $edge) (Ok (prove $s $x ~> $y (gslt:replace-root $frames $context $edge))))
                ($bad $bad)))
             (TransportPending path-reading $receipt))))
      ($other (TransportPending path-reading $receipt)))))

(= (gslt:one-step-image $claim)
   (case $claim
     (((prove $_ $_2 ~> $_3 $_4) (Ok $claim))
      ((scope $sorts $body)
       (case (gslt:one-step-image $body)
         (((Ok $image) (Ok (scope $sorts $image))) ($other $other))))
      ((prove $sort $a ~>* $b $witness)
       (case (gslt:attached $claim)
         (((some $receipt) (gslt:single-attached $sort $a $b $receipt))
          (none (gslt:single-path $sort $a $b $witness)))))
      ($other
       (case (gslt:binder-form $claim)
         (((some (Binder $head $label $body))
           (case (gslt:one-step-image $body)
             (((Ok $image) (Ok (gslt:rebind $head $image))) ($bad $bad))))
          (none (TransportPending proper-step-image $claim))))))))

; The same native declaration reader checks the complete environment,
; including empty tables, tuple formation and conflicting declarations
; at one signature. Reading rule classes issues no query or proof search.
; An absent result cannot stand in for an admitted program.
; An unreadable program gives an Error atom, so take the answer as data.
(: gslt:provider-status (-> %Undefined% %Undefined% Atom %Undefined%))
(= (gslt:provider-status $program $declarations $answer)
   (case (gslt:as-data $answer)
     ((((RuleClasses $_)) (Ok $program))
      (((Error $_2 "out of memory")) (TransportPending relation-program memory))
      (((Error $_3 $why)) (gslt:bad $why $declarations))
      ($_4 (TransportPending relation-program $declarations)))))

(= (gslt:provider-program $program LNil) (Ok $program))
(= (gslt:provider-program $program (LCons $decl $rest))
   (if (or (gslt:map-section relation-table $decl)
           (or (gslt:map-section relation-step $decl) (gslt:map-section collection-members $decl)))
       (gslt:provider-program (gslt:format "{}{}\n" $program (repr $decl)) $rest)
       (gslt:bad "a proof environment needs relation declarations" $decl)))

(= (gslt:with-relation-providers $program LNil) (Ok $program))
(= (gslt:with-relation-providers $program (LCons $decl $rest))
   (let $declarations (LCons $decl $rest)
     (case (gslt:provider-program $program $declarations)
       (((Ok $text)
         (let $answer (collapse (tcalc:rule-classes $text))
           (gslt:provider-status $text $declarations $answer)))
        ($bad $bad)))))

; Accept either an atom or the explicit reading of a literal. Nothing
; may evaluate the claim before it is known to hold no call.
(: gslt:computation-input (-> Atom %Undefined%))
(= (gslt:computation-input $claim)
   (if (== (get-metatype $claim) Expression)
       (if (== (size-atom $claim) 0) $claim
           (let ($head $args) (decons-atom $claim)
             (if (== (quote $head) (quote parse))
                 (case (gslt:as-data $args)
                   ((($text) (if (== (get-metatype $text) Grounded)
                                 (let $read (parse $text) (gslt:given-data $read)) (gslt:given-data $claim)))
                    ($other (gslt:given-data $claim))))
                 (gslt:given-data $claim))))
       $claim))

(: gslt:transport-theory-path (-> %Undefined% Atom %Undefined% %Undefined%))
(= (gslt:transport-theory-path $map $claim $profile)
   (gslt:transport-theory-path-in $map $claim relations relations $profile))
(: gslt:transport-theory-path-in (-> %Undefined% Atom %Undefined% %Undefined% %Undefined% %Undefined%))
(= (gslt:transport-theory-path-in $map $claim $source-relations $target-relations $profile)
   (let $body (gslt:computation-input $claim)
     (gslt:transport-computation-in path $map $body $source-relations $target-relations $profile)))

; A failed map check is already a result. Propagate it even if the
; caller supplied the check directly as the map argument.
(= (gslt:transport-computation-in $kind (TransportPending $phase $at) $claim $before $after $profile)
   (TransportPending $phase $at))
(= (gslt:transport-computation-in $kind (gslt:invalid $why $where) $claim $before $after $profile)
   (gslt:invalid $why $where))
(= (gslt:transport-computation-in $kind
     (TheoryMapWitnesses (MapSource $map $source $inferences $boundary
                         (ComputationImages $laws $renames $source-modes $target-modes (RewriteImages $mode $rules)))
                         $target $observer $proofs) $claim $source-relations $target-relations $profile)
   (let $premises (Pair (gslt:relation-environment $source $source-relations)
                         (gslt:relation-environment $target $target-relations))
     (case $premises
       (((Pair (Ok $before) (Ok $after))
         (case $before
           (((StageActions $_0 $_1 $_2 $_3)
             (gslt:map-result (movement:send $map $laws $rules $before $after $claim $profile)))
            ($program
             (let $action (TheoryMapWitnesses (MapSource $map $program $inferences $boundary
                             (ComputationImages $laws $renames $source-modes $target-modes (RewriteImages $mode $rules)))
                             $after $observer $proofs)
               (gslt:carry-computation-receipt $kind $map $laws $rules $program $after $action $claim $profile))))))
        ((Pair (Ok $_) $bad) (gslt:map-result $bad))
        ((Pair $bad $_2) (gslt:map-result $bad))))))

(= (gslt:relation-environment $program $relations)
   (if (== $relations relations) (Ok $program)
       (if (gslt:map-section relations $relations)
           (let $declarations (gslt:receipt-fields relations $relations)
             (case $program
               (((StageActions $text $lang $page $rows)
                 (gslt:with-providers (StageActions $text $lang $page $rows) $declarations))
                ($source (gslt:with-relation-providers $source $declarations)))))
           (gslt:bad "a proof environment needs a relations atom" $relations))))

; Interpret each closed child once. A use requiring a single raw rewrite
; has its own reading of the image. Path uses retain all of its segments.
(= (gslt:map-proof-citations $map $laws $rules LNil $id $definitions $profile)
   (Ok $rules (gslt:reverse $definitions)))
(= (gslt:map-proof-citations $map $laws (RuleImagesWithCitations $rules $images)
      (LCons $body $rest) $id $definitions $profile)
   (case (gslt:map-guard-premise $map $laws (RuleImagesWithCitations $rules $images) LNil path $body $profile)
     (((Ok $image)
       (let* (($path-id (* $id 2))
              ($path (proof-ref $path-id))
              ($direct (gslt:cites-step $body))
              ($new (LCons (ProofDefinition $path-id $image) $definitions)))
         (case (gslt:raw-step-reading $image)
           (((some $step)
             (let $step-id (+ $path-id 1)
               (gslt:map-proof-citations $map $laws
                 (RuleImagesWithCitations $rules (LCons ($id (ProofUses $path (Ok (proof-ref $step-id)) $image $direct)) $images))
                 $rest (+ $id 1) (LCons (ProofDefinition $step-id $step) $new) $profile)))
            (none (gslt:map-proof-citations $map $laws
                    (RuleImagesWithCitations $rules
                      (LCons ($id (ProofUses $path (TransportPending raw-premise-step $image) $image $direct)) $images))
                    $rest (+ $id 1) $new $profile))))))
      ($bad $bad))))

(= (gslt:map-computation-graph $kind $map $laws $rules (proof-graph $citations $root) $profile)
   (case (gslt:map-proof-citations $map $laws (RuleImagesWithCitations $rules LNil)
           (gslt:receipt-fields citations $citations) 0 LNil $profile)
     (((Ok $images $definitions)
       (let $mapped (if (== $kind equation) (gslt:map-equation-claim $map $laws $images 0 $root $profile)
                        (gslt:map-path-claim $map $laws $images 0 $root $profile))
         (case $mapped
           (((Ok $image) (Ok (ComputationReading $definitions $image))) ($bad $bad)))))
      ($bad $bad))))

(= (gslt:carry-computation-receipt $kind $map $laws $rules $source $target $action $claim $profile)
   (case (gslt:read-movement $map typed-selections $source $claim $profile "the source computation does not replay")
     (((Attached $receipt)
       (gslt:attach-image $target (gslt:proof-image $action $receipt $profile) $profile))
      ((Ok $frames $graph)
       (case (gslt:map-computation-graph $kind (gslt:for-replay $map $target) $laws $rules $graph $profile)
         (((Ok $reading)
           (gslt:receive-movement $target $frames (gslt:close-rule-reading $reading) $profile
             "the target does not replay the image of the computation"))
          ((gslt:bad $why $detail) (gslt:invalid $why $detail))
          ($other $other))))
      ($bad $bad))))
