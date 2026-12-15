; A directed rule's image is a finite path in the receiving theory.
; Each segment keeps its own sort and original primitive witness.

(= (gslt:rewrite-images $mode $map (language $name $types $terms $equations $rules) $target $program $prefix $profile)
   (gslt:rewrite-image-list (if (== $mode paths) ~>* ~>) $map
     (language $name $types $terms $equations $rules) $target $program $prefix $rules $profile))

(= (gslt:rewrite-image-list $direction $map $source $target $program $prefix LNil $profile) (Ok LNil))
(= (gslt:rewrite-image-list $direction $map $source $target $program $prefix (LCons $rule $rest) $profile)
   (case (gslt:rewrite-image $direction $map $source $target $program $prefix $rule $profile)
     (((Ok $images)
       (case (gslt:rewrite-image-list $direction $map $source $target $program $prefix $rest $profile)
         (((Ok $tail) (Ok (gslt:append $images $tail))) ($other $other))))
      ($other $other))))

; Frame declarations are the only positions at which a child's step
; lifts directly. Equation congruence does not supply these permissions.
(= (gslt:declared-frames $language LNil) LNil)
(= (gslt:declared-frames $language (LCons $rule $rules))
   (gslt:append (gslt:frame-places $language $rule) (gslt:declared-frames $language $rules)))

(= (gslt:context-port $frames $head $i)
   (or (gslt:member (format-args "(context {} {})\n" ((repr $head) $i)) $frames)
       (gslt:member (format-args "(context {} each)\n" ((repr $head))) $frames)))

(= (gslt:context-body LNil $head $i) False)
(= (gslt:context-body (LCons $place $rest) $head $i)
   (case (parse $place)
     (((context $h $j (body $type))
       (or (== ($h $j) ($head $i)) (gslt:context-body $rest $head $i)))
      ($other (gslt:context-body $rest $head $i)))))

(= (gslt:permitted-place $frames $term LNil) True)
(= (gslt:permitted-place $frames $term (LCons $i $tail))
   (let ($head $args) (decons-atom $term)
     (case (gslt:nth (gslt:tuple-list $args) $i)
       (((some $child)
         (case (Pair (gslt:binder-form $child) $tail)
           (((Pair (some (Binder $_ $_ $body)) (LCons 0 $rest))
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
       (cons-atom (gslt:bound-index-atom (- $n 1)) (gslt:rigid-arguments (- $n 1)))))

; A higher-order slot can be applied to distinct local variables.
; Applying it to a whole operand could copy or discard that operand.
(= (gslt:context-variables LNil) True)
(= (gslt:context-variables (LCons $v $rest))
   (case $v
     (((bvar $_) (and (not (gslt:member $v $rest)) (gslt:context-variables $rest)))
      ($other False))))
(= (gslt:context-fields LNil) True)
(= (gslt:context-fields (LCons $x $xs))
   (and (gslt:context-field $x) (gslt:context-fields $xs)))
(= (gslt:context-field $term)
   (case $term
     (((fvar $_) True)
      ((bvar $_) True)
      ((apply invoke (LCons (fvar $_) $args)) (gslt:context-variables $args))
      ((apply $f $args) (and (not (== $f invoke)) (gslt:context-fields $args)))
      ((lambda $_ $body) (gslt:context-field $body))
      ((mlambda $_ $_ $body) (gslt:context-field $body))
      ($active False))))

(= (gslt:context-template $map $head)
   (case (gslt:lookup-type (gslt:interp-ops $map) $head)
     ((none True)
      ((some (OpTemplate $_ $body $_)) (gslt:context-field $body))
      ((some $_) True))))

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
          ($source (cons-atom $head (gslt:list-to-tuple $fields))))
     (case (gslt:normalize-equation-term (gslt:stage-image $map $source LNil 0 False) $size $profile)
       (((Ok $value)
         (let $places (gslt:equation-hole-paths $value $marker LNil)
           (and (gslt:context-template $map $head)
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
         (BinderField (parse (gslt:transform-type $domain)) (parse (gslt:transform-type $codomain))))
        ((Pair term $ordinary) (ValueField (parse (gslt:transform-type $ordinary))))))))

; A derived context has a proof under the assumption of a child step.
; The occurrence of a child step in a proof is identified by its path,
; so index its open proof by the source head and the selected field.
(= (gslt:derived-frame $direction $source $target $program $mapped $label
      $lhs $rhs $before $after $profile)
   (let $pending (TransportPending context-image $label)
     (case (Pair $lhs $rhs)
       (((Pair (apply $head $xs) (apply $head $ys))
         (case (gslt:transform-slot $before $after 0 (LCons $before (LCons $after LNil)) none $xs $ys)
           (((some ($i $kind))
             (case (gslt:derive-conditional-image (if (== $direction ~>*) paths steps)
                      $target $program (drewrite $mapped) $profile)
               (((some (LCons (ConditionalImage $label $formals (LCons $grade LNil) $claim) LNil))
                 (let $slot (gslt:context-assumption $source $head $xs $i $kind)
                   (Ok (LCons (ContextImage $head $i $slot $grade (RuleImage $label $formals $claim)) LNil))))
                ($other $pending))))
            (none $pending))))
        ($other $pending)))))

(= (gslt:find-rule-image $name (LCons (ContextImage $head $i $slot $grade $law) $rest))
   (if (== $name (FrameOf $head $i)) (some (ContextImage $head $i $slot $grade $law))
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
         (gslt:derived-frame $direction $language $target $program $mapped $label $lhs $rhs $before $after $profile))))

(= (gslt:rewrite-image $direction $map $source $target $program $prefix
     (rewrite $label $types $premises $lhs $rhs $binding) $profile)
   (if (== $premises LNil)
       (case (gslt:rule-image $map $target $program $label $lhs $rhs
               (gslt:step-formation $source $types $premises LNil $lhs $rhs) $direction $profile)
         (((Ok $image) (Ok (LCons $image LNil))) ($other $other)))
       (let $rule (rewrite $label $types $premises $lhs $rhs $binding)
         (case (gslt:context-readings $source $rule)
           (((Readings LNil $instances)
             (gslt:guarded-declaration-image (if (== $direction ~>*) paths steps)
               $map $target $program $prefix rewrite-premises $profile $label (drewrite $rule)))
            ((Readings $places $instances)
             (case (gslt:check-frame $direction $map $source $target $program $rule $profile)
               (((Ok $frames)
                 (if (== $instances LNil) (Ok $frames)
                     (case (gslt:guarded-declaration-image (if (== $direction ~>*) paths steps)
                             $map $target $program $prefix rewrite-premises $profile $label (drewrite $rule))
                       (((Ok $images) (Ok (gslt:append $frames $images)))
                        ($bad $bad)))))
                ($bad $bad)))))))))

(= (gslt:path-sorts $type)
   (case $type (((sorts $a $b) (Pair $a $b)) ($other (Pair $type $type)))))

; An occurrence travels with its term image before the carrier is ordered.
(= (gslt:guard-positions $map (Carrier $head $args $binders) $profile)
   (let* (($depth (gslt:length $binders))
          ($mapped (gslt:stage-arguments-image $map $binders $depth False $args))
          ($tuple (cons-atom tuple (gslt:list-to-tuple $mapped))))
     (case (gslt:normalize-equation-term $tuple $depth $profile)
       (((Ok $values)
         (case (gslt:carrier-positions $head $args (gslt:receipt-fields tuple $values) $binders $depth)
           (((Positions $old $new) (Ok (Positions $old $new))) ($bad $bad))))
        ($other $other)))))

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
       (Ok (cons-atom each-proof (gslt:list-to-tuple $images)))))

(= (gslt:map-guard-premises $map $laws $rules $binders LNil LNil $profile) (Ok LNil))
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
             (((some $step) (some (cons-atom $head (cons-atom $step ())))) (none none))))
          (none none)))))))

(= (gslt:use-proof-image (RuleImagesWithCitations $rules $citations) $id $grade)
   (case (gslt:lookup-type $citations $id)
     (((some (ProofUses $path $step))
       (if (== $grade step) $step (Ok $path)))
      (none (gslt:bad "a proof reference needs an earlier checked image" $id)))))

(= (gslt:map-guard-premise $map $laws $rules $binders $grade $proof $profile)
   (case $proof
     (((proof-ref $id) (gslt:use-proof-image $rules $id $grade))
      ((scope $sorts $body)
       (case (gslt:map-guard-premise $map $laws $rules LNil $grade $body $profile)
         (((Ok $image) (Ok (scope (gslt:stage-sort $map $sorts) $image))) ($other $other))))
      ((step $type $left $right $witness)
       (let $path (gslt:map-path-claim $map $laws $rules (gslt:length $binders)
                     (prove $type $left ~> $right $witness) $profile)
         (if (== $grade path) $path
             (case $path
               (((Ok $body)
                 (case (gslt:raw-step-reading $body)
                   (((some $step) (Ok $step)) (none (TransportPending raw-premise-step $body)))))
                ($other $other))))))
      ((prove $type $left ~>* $right $witness)
       (gslt:map-path-claim $map $laws $rules (gslt:length $binders)
         (prove $type $left ~>* $right $witness) $profile))
      ((member-at $carrier $index) (gslt:map-guard-member $map (gslt:read-carrier $carrier) $index $profile))
      ($other
       (case (gslt:binder-form $proof)
         (((some (Binder $head $label $body))
           (case (gslt:map-guard-premise $map $laws $rules (LCons $head $binders) $grade $body $profile)
             (((Ok $image) (Ok (cons-atom $head (cons-atom $image ())))) ($other $other))))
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
                ($leaf
                 (let $image (gslt:stage-citation $map $proof $binders)
                   (case (gslt:bad-in $image) (((some $bad) $bad) (none (Ok $image))))))))))))))))

(= (gslt:fill-guarded-path $use $current $target $from $to $ambient $depth LNil)
   (if (gslt:alpha-eq $current $target) (Ok LNil) (TransportPending guarded-context ($current $target))))
(= (gslt:fill-guarded-path (GuardUse $rule $action $inverse $premises) $current $target $from $to $ambient
     $depth (LCons $place $rest))
   (case (Pair (gslt:equation-place $current $place $ambient LNil)
               (gslt:equation-place $target $place $ambient LNil))
     (((Pair (EquationPlace $before $depth $frames) (EquationPlace $after $depth $unused))
       (if (or (== $place LNil) (== $from $to))
           (let* (($next (gslt:fill-equation-place $frames $after))
                  ($address (gslt:image-call-address $place))
                  ($end (if $inverse $current $next))
                  ($use (cons-atom $action ($rule $address $end $premises)))
                  ($edge (if $inverse (symmetry $next $use) $use))
                  ($relation (if (== $action rewrite) ~> =))
                  ($sort (if (== $from $to) $from (sorts $from $to))))
             (case (gslt:fill-guarded-path (GuardUse $rule $action $inverse $premises) $next $target
                      $to $to $ambient $depth $rest)
               (((Ok $tail) (Ok (LCons (prove $sort $current $relation $next (witness $edge)) $tail)))
                ($bad $bad))))
           (TransportPending dependent-frame-path $place)))
      ($other (TransportPending guarded-context $place)))))

(= (gslt:carry-guarded-path $map $laws $rules $rule $grades $action $inverse $address $source $before $after
     $from $to $ambient $premises $profile)
   (let $path (gslt:receipt-fields at $address)
     (case (gslt:equation-place $source $path $ambient LNil)
       (((EquationPlace $subject $depth $frames)
         (case (gslt:image-places $map $source $ambient $path $profile)
           (((Ok $places)
             (case (gslt:map-guard-premises $map $laws $rules LNil $grades (gslt:receipt-fields premises $premises) $profile)
               (((Ok $images)
                 (gslt:fill-guarded-path (GuardUse $rule $action $inverse (cons-atom premises (gslt:list-to-tuple $images)))
                   $before $after $from $to $ambient $depth $places))
                ($bad $bad))))
            ($bad $bad))))
        ($bad $bad)))))

(= (gslt:lift-path-segment $frames $place $outer (prove $sort $left $op $right $witness))
   (prove (if (== $frames LNil) $sort $outer) (gslt:fill-equation-place $frames $left) $op
     (gslt:fill-equation-place $frames $right)
     (cons-atom witness (gslt:list-to-tuple (gslt:lift-equation-path $frames $place (gslt:receipt-fields witness $witness))))))

(= (gslt:lift-path-segments $frames $place $outer LNil) LNil)
(= (gslt:lift-path-segments $frames $place $outer (LCons $segment $rest))
   (LCons (gslt:lift-path-segment $frames $place $outer $segment)
     (gslt:lift-path-segments $frames $place $outer $rest)))

(= (gslt:place-path-witness (RuleImage $name $formals (prove $type $left $direction $right $checked))
     $frames $place $before $after $from $to $witness)
   (let* (($sort (if (== $from $to) $from (sorts $from $to)))
          ($segments (if (== $direction ~>*)
                         (gslt:receipt-fields witness $witness)
                         (LCons (prove $sort $before $direction $after $witness) LNil))))
     (if (or (== $place LNil) (== $from $to))
         (Ok (gslt:lift-path-segments $frames $place $from $segments))
         (TransportPending dependent-frame-path $place))))

(= (gslt:place-path-witness (RuleApplication $law $given $depth) $frames $place $before $after $from $to $witness)
   (gslt:place-path-witness $law $frames $place $before $after $from $to $witness))

(= (gslt:fill-rewrite-image $law $current $target $from $to $ambient LNil $profile)
   (if (gslt:alpha-eq $current $target) (Ok LNil) (TransportPending rewrite-context ($current $target))))
(= (gslt:fill-rewrite-image $law $current $target $from $to $ambient (LCons $place $rest) $profile)
   (case (Pair (gslt:equation-place $current $place $ambient LNil) (gslt:equation-place $target $place $ambient LNil))
     (((Pair (EquationPlace $before $depth $frames) (EquationPlace $after $depth $unused))
       (case (gslt:instantiate-rule-image $law $before $after $depth $profile)
         (((Ok $witness)
           (case (gslt:place-path-witness $law $frames $place $before $after $from $to $witness)
             (((Ok $first)
               (case (gslt:fill-rewrite-image $law (gslt:fill-equation-place $frames $after) $target
                       $from $to $ambient $rest $profile)
                 (((Ok $tail) (Ok (gslt:append $first $tail))) ($other $other))))
              ($other $other))))
          ($other $other))))
      ($other (TransportPending rewrite-context $place)))))

(= (gslt:carry-rewrite-edge $map $rules $label $address $source $before $after $from $to $ambient $profile)
   (case (gslt:find-rule-image $label $rules)
     (((some $law)
       (case (gslt:image-places $map $source $ambient (gslt:receipt-fields at $address) $profile)
         (((Ok $places) (gslt:fill-rewrite-image $law $before $after $from $to $ambient $places $profile))
          ($other $other))))
      (none (TransportPending rewrite-declaration $label)))))

; A path through an ordinary frame just moves the redex. At the first
; frame proved by a derivation, cut its child step against the open
; proof of that frame. The recursive call has a shorter address.
(= (gslt:first-derived-frame $rules $source $prefix LNil) none)
(= (gslt:first-derived-frame $rules $source $prefix (LCons $i $tail))
   (if (and (== (get-metatype $source) Expression) (== (get-metatype $i) Grounded))
       (let* ((($head $children) (decons-atom $source))
              ($field (gslt:append $prefix (LCons $i LNil))))
         (case (gslt:find-rule-image (FrameOf $head $i) $rules)
           (((some (ContextImage $_ $_ (ValueField $type) $grade $law))
             (UseFrame $prefix $field $tail $type none $grade $law))
            ((some (ContextImage $_ $_ (BinderField $domain $type) $grade $law))
             (case $tail
               (((LCons 0 $rest) (UseFrame $prefix (gslt:append $field (LCons 0 LNil))
                                     $rest $type (some $domain) $grade $law))
                ($other (TransportPending body-position $field)))))
            (none
             (case (gslt:nth (gslt:tuple-list $children) $i)
               (((some $child) (gslt:first-derived-frame $rules $child $field $tail))
                (none (TransportPending missing-field $field))))))))
       (TransportPending source-position $prefix)))

(= (gslt:edge-frame $rules $source $edge)
   (case $edge
     (((rewrite $label $address $value)
       (gslt:first-derived-frame $rules $source LNil (gslt:receipt-fields at $address)))
      ((rewrite $label $address $value $premises)
       (gslt:first-derived-frame $rules $source LNil (gslt:receipt-fields at $address)))
      ($other none))))

(= (gslt:child-edge (rewrite $label $address $value) $rest $target)
   (rewrite $label (gslt:image-call-address $rest) $target))
(= (gslt:child-edge (rewrite $label $address $value $premises) $rest $target)
   (rewrite $label (gslt:image-call-address $rest) $target $premises))

(= (gslt:frame-proof $map $laws $rules $source $ambient $edge
     (UseFrame $prefix $field $rest $type $binder $grade $law) $profile)
   (case (Pair (gslt:equation-place $source $field $ambient LNil)
               (gslt:equation-place (gslt:equation-edge-end $edge) $field $ambient LNil))
     (((Pair (EquationPlace $x $depth $_) (EquationPlace $y $depth $_))
       (let $child (step $type $x $y (witness (gslt:child-edge $edge $rest $y)))
         (case (gslt:map-guard-premise $map $laws $rules (gslt:replicate $depth lam LNil)
                  $grade $child $profile)
           (((Ok $image)
             (case $binder
               ((none (Ok (RuleApplication $law (LCons $image LNil) $depth)))
                ((some $domain)
                 (let $scoped (scope (sorts (gslt:stage-sort $map $domain)) (lam $image))
                   (Ok (RuleApplication $law (LCons $scoped LNil) (- $depth 1))))))))
            ($bad $bad)))))
      ($other (TransportPending child-position $field)))))

(= (gslt:carry-path-action $map $laws $rules $source $before $after $from $to $ambient $edge $profile)
   (let $frame (gslt:edge-frame $rules $source $edge)
     (case $frame
       ((none (gslt:carry-direct-action $map $laws $rules $source $before $after $from $to $ambient $edge $profile))
        ((UseFrame $prefix $_ $_ $_ $_ $_ $_)
         (case (gslt:frame-proof $map $laws $rules $source $ambient $edge $frame $profile)
           (((Ok $image)
             (case (gslt:image-places $map $source $ambient $prefix $profile)
               (((Ok $places)
                 (case (gslt:fill-rewrite-image $image $before $after $from $to $ambient $places $profile)
                   (((Ok $segments) (PathPart $to $segments)) ($bad $bad))))
                ($bad $bad))))
            ($bad $bad))))
        ($bad $bad)))))

; A source step modulo equations has exactly one proper action. Its
; equality prefix and suffix become equality segments of the image path.
(= (gslt:carry-direct-action $map $laws $rules $source $before $after $from $to $ambient $edge $profile)
   (case $edge
     (((rewrite $label $address $value)
       (case (gslt:carry-rewrite-edge $map $rules $label $address $source $before $after $from $to $ambient $profile)
         (((Ok $segments) (PathPart $to $segments)) ($other $other))))
      ((rewrite $label $address $value $premises)
       (case (gslt:find-rule-image $label $rules)
         (((some (GuardedImage $label $receiving $grades))
           (case (gslt:carry-guarded-path $map $laws $rules $receiving $grades rewrite False $address
                    $source $before $after $from $to $ambient $premises $profile)
             (((Ok $segments) (PathPart $to $segments)) ($bad $bad))))
          ((some (ConditionalImage $label $formals $grades $claim))
           (case (gslt:conditional-use $map $laws $rules (ConditionalImage $label $formals $grades $claim)
                    $source $address $ambient $premises $profile)
             (((Ok $image)
               (case (gslt:image-places $map $source $ambient (gslt:receipt-fields at $address) $profile)
                 (((Ok $places)
                   (case (gslt:fill-rewrite-image $image $before $after $from $to $ambient $places $profile)
                     (((Ok $segments) (PathPart $to $segments)) ($bad $bad))))
                  ($bad $bad))))
              ($bad $bad))))
          ($other (TransportPending rewrite-premises $label)))))
      ($other
       (case (gslt:carry-equation-edge $map $laws $rules $source $before $after $from $ambient $edge $profile)
         (((Ok $edges)
           (PathPart $from (if (gslt:alpha-eq $before $after) LNil
               (LCons (prove $from $before = $after (cons-atom witness (gslt:list-to-tuple $edges))) LNil))))
          ($other $other)))))))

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
       (case (gslt:map-path-claim $map $laws $rules $ambient $body $profile)
         (((Ok $image) (Ok (scope (gslt:stage-sort $map $sorts) $image))) ($other $other))))
      ((prove $sort $source $direction $target $witness)
       (let* (($type (gslt:stage-sort $map $sort))
              ($before (gslt:normalize-equation-term (gslt:stage-image $map $source LNil 0 False) $ambient $profile))
              ($after (gslt:normalize-equation-term (gslt:stage-image $map $target LNil 0 False) $ambient $profile)))
         (case (Pair $before $after)
           (((Pair (Ok $a) (Ok $b))
             (case (gslt:map-path-body $map $laws $rules $source $a $type $ambient $direction $witness $profile)
               (((Ok $segments) (Ok (prove $type $a ~>* $b (cons-atom witness (gslt:list-to-tuple $segments)))))
                ($other $other))))
            ($other (TransportPending path-endpoints $other))))))
      ($other
       (case (gslt:binder-form $claim)
         (((some (Binder $head $label $body))
           (case (gslt:map-path-claim $map $laws $rules (+ $ambient 1) $body $profile)
             (((Ok $image) (Ok (cons-atom $head (cons-atom $image ())))) ($other $other))))
          (none (TransportPending path-claim $claim))))))))

; An exact premise accepts an image with one proper segment. Its equation
; segments become part of the one-step witness.
(= (gslt:path-actions LNil) (PathActions 0 LNil))
(= (gslt:path-actions (LCons (prove $sort $a $op $b $witness) $rest))
   (let (PathActions $count $tail) (gslt:path-actions $rest)
     (PathActions (+ $count (if (== $op ~>) 1 0))
       (gslt:append (gslt:receipt-fields witness $witness) $tail))))

(= (gslt:replace-root (Enclosing $defs $previous $mode $site $uses) (prove $s $x $op $y $w))
   (let* (($result (sequent $mode (arguments $s $x $op $y) arguments (context)))
          ($node (cons-atom computed (cons-atom $result
                   (cons-atom $site (cons-atom (prove $s $x $op $y $w) (gslt:list-to-tuple $uses))))))
          ($nodes (gslt:reverse (LCons $node $previous))))
     (gslt:receipt-with-bodies $defs (cons-atom derivation (gslt:list-to-tuple $nodes)))))

(= (gslt:single-path $s $a $b $witness)
   (if (== (car-atom $witness) witness)
       (case (gslt:path-actions (gslt:receipt-fields witness $witness))
         (((PathActions 1 $edges) (Ok (prove $s $a ~> $b (cons-atom witness (gslt:list-to-tuple $edges)))))
          ((PathActions $count $_) (TransportPending proper-step-image ($a $b $count)))))
       (TransportPending path-reading $witness)))

(= (gslt:single-attached $s $x $y $receipt)
   (case (gslt:computation-root $receipt)
     (((Root $s $x ~>* $y $proof $context)
       (let $path (case $proof (((prove $s $x ~>* $y $w) $w) ($relative $relative)))
         (case (gslt:single-path $s $x $y $path)
           (((Ok $edge) (Ok (prove $s $x ~> $y (gslt:replace-root $context $edge))))
            ($bad $bad)))))
      ($other (TransportPending path-reading $receipt)))))

(= (gslt:one-step-image $claim)
   (case $claim
     (((prove $_ $_ ~> $_ $_) (Ok $claim))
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
             (((Ok $image) (Ok (cons-atom $head (cons-atom $image ())))) ($other $other))))
          (none (TransportPending proper-step-image $claim))))))))

(= (gslt:with-relation-providers $program LNil) (Ok $program))
(= (gslt:with-relation-providers $program (LCons $decl $rest))
   (let $name (car-atom $decl)
     (if (or (== $name relation-table) (or (== $name relation-step) (== $name collection-members)))
         (gslt:with-relation-providers (format-args "{}{}\n" ($program (repr $decl))) $rest)
         (gslt:bad "a proof environment needs relation declarations" $decl))))

; Accept either an atom or the explicit reading of a literal.
(: gslt:computation-input (-> Atom %Undefined%))
(= (gslt:computation-input $claim)
   (if (and (== (get-metatype $claim) Expression) (not (== $claim ())))
       (let ($head $args) (decons-atom $claim)
         (if (== $head parse)
             (case $args
               ((($text) (if (== (get-metatype $text) Grounded) (parse $text) $claim))
                ($other $claim)))
             $claim))
       $claim))

(: gslt:transport-theory-path (-> %Undefined% Atom %Undefined% %Undefined%))
(= (gslt:transport-theory-path $map $claim $profile)
   (gslt:transport-theory-path-in $map $claim relations relations $profile))
(: gslt:transport-theory-path-in (-> %Undefined% Atom %Undefined% %Undefined% %Undefined% %Undefined%))
(= (gslt:transport-theory-path-in $map $claim $source-relations $target-relations $profile)
   (let $body (gslt:computation-input $claim)
     (gslt:transport-computation-in path $map $body $source-relations $target-relations $profile)))

(= (gslt:transport-computation-in $kind
     (TheoryMapWitnesses (MapSource $map $source $inferences $boundary
                         (ComputationImages $laws $renames $source-modes $target-modes (RewriteImages $mode $rules)))
                         $target $observer $proofs) $claim $source-relations $target-relations $profile)
   (let $premises (Pair (gslt:relation-environment $source $source-relations)
                         (gslt:relation-environment $target $target-relations))
     (case $premises
       (((Pair (Ok $before) (Ok $after))
         (let $action (TheoryMapWitnesses (MapSource $map $before $inferences $boundary
                         (ComputationImages $laws $renames $source-modes $target-modes (RewriteImages $mode $rules)))
                         $after $observer $proofs)
           (gslt:carry-computation-receipt $kind $map $laws $rules $before $after $action $claim $profile)))
        ((Pair (gslt:bad $why $detail) $other) (gslt:refused $why $detail))
        ((Pair $first (gslt:bad $why $detail)) (gslt:refused $why $detail))))))

(= (gslt:relation-environment $program $relations)
   (if (== $relations relations) (Ok $program)
       (if (== (car-atom $relations) relations)
           (gslt:with-relation-providers $program (gslt:receipt-fields relations $relations))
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
              ($new (LCons (ProofDefinition $path-id $image) $definitions)))
         (case (gslt:raw-step-reading $image)
           (((some $step)
             (let $step-id (+ $path-id 1)
               (gslt:map-proof-citations $map $laws
                 (RuleImagesWithCitations $rules (LCons ($id (ProofUses $path (Ok (proof-ref $step-id)))) $images))
                 $rest (+ $id 1) (LCons (ProofDefinition $step-id $step) $new) $profile)))
            (none (gslt:map-proof-citations $map $laws
                    (RuleImagesWithCitations $rules
                      (LCons ($id (ProofUses $path (TransportPending raw-premise-step $image))) $images))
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
   (case (gslt:read-movement $source $claim $profile "the source computation does not replay")
     (((Attached $receipt)
       (gslt:attach-image $target (gslt:transport-theory-proof $action $receipt $profile) $profile))
      ((Ok $frames $graph)
       (case (gslt:map-computation-graph $kind $map $laws $rules $graph $profile)
         (((Ok $reading)
           (gslt:receive-movement $target $frames $reading $profile
             "the target does not replay the image of the computation"))
          ((gslt:bad $why $detail) (gslt:refused $why $detail))
          ($other $other))))
      ($bad $bad))))
