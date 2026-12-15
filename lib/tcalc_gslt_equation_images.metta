; A declared equation is carried by a checked proof at its schematic
; operands. The receiving proof can use any number of primitive equations.

(= (gslt:equation-images $mode $map (language $name $types $terms $equations $rules) $target $program $prefix $profile)
   (gslt:equation-image-list $mode $map (language $name $types $terms $equations $rules) $target $program $prefix $equations $profile))

(= (gslt:equation-image-list $mode $map $source $target $program $prefix LNil $profile) (Ok LNil))
(= (gslt:equation-image-list $mode $map $source $target $program $prefix
     (LCons (equation $label $types $premises $lhs $rhs $binding) $rest) $profile)
   (let $images (if (== $premises LNil)
                   (let $forms (gslt:dedup (gslt:tuple-list (collapse
                                  (gslt:rule-formation homogeneous directional $source $types LNil LNil $lhs $rhs))))
                     (if (== $forms LNil)
                         (gslt:bad "an equation image needs a source formation" $label)
                         (gslt:equation-image-formations $map $target $program $label $lhs $rhs $forms $profile)))
                   (gslt:guarded-declaration-image $mode $map $target $program $prefix equation-premises $profile
                     $label (dequation (equation $label $types $premises $lhs $rhs $binding))))
     (case $images
       (((Ok $found)
         (case (gslt:equation-image-list $mode $map $source $target $program $prefix $rest $profile)
           (((Ok $tail) (Ok (gslt:append $found $tail))) ($other $other))))
        ($other $other)))))

(= (gslt:declaration-classes $name LNil) LNil)
(= (gslt:declaration-classes $name (LCons ($label $class) $rest))
   (let $tail (gslt:declaration-classes $name $rest)
     (if (== $name $label) (LCons $class $tail) $tail)))

(= (gslt:guarded-declaration-text $target $name (drewrite (rewrite $label $types $premises $lhs $rhs $binding)))
   (case (gslt:compile-rewrite $target (rewrite $name $types $premises $lhs $rhs $binding))
     (((Rewrite $text) (Ok $text)) ($other $other))))
(= (gslt:guarded-declaration-text $target $name (dequation (equation $label $types $premises $lhs $rhs $binding)))
   (case (gslt:transform-equation-schemas $target LNil (LCons (equation $name $types $premises $lhs $rhs $binding) LNil) "")
     (((Equations $text) (Ok $text)) ($other $other))))

(= (gslt:premise-grade $premise)
   (case $premise
     (((step $s $t) step)
      ((scoped $bs $type $s $t) step)
      ((path $s $t) path)
      ((scoped-path $bs $a $b $s $t) path)
      ((allof $coll $x $body) (each (gslt:premise-grade $body)))
      ($other exact))))

(= (gslt:path-premise-image $from $to)
   (case (Pair $from $to)
     (((Pair (step $a $b) (path $s $t)) (path $a $b))
      ((Pair (scoped $bs $type $a $b) (scoped-path $names $s $t $left $right))
       (scoped-path $bs $type $type $a $b))
      ((Pair (allof $coll $x $body) (allof $values $y $goal))
       (allof $coll $x (gslt:path-premise-image $body $goal)))
      ($other $from))))

(= (gslt:align-premises $mode LNil LNil) (some LNil))
(= (gslt:align-premises $mode (LCons $from $rest) (LCons $to $next))
   (case (gslt:align-premises $mode $rest $next)
     (((some $tail) (some (LCons (if (== $mode paths) (gslt:path-premise-image $from $to) $from) $tail)))
      (none none))))
(= (gslt:align-premises $mode LNil (LCons $to $next)) none)
(= (gslt:align-premises $mode (LCons $from $rest) LNil) none)

(= (gslt:declared-guard-image $target $program $candidate $receiving $declaration)
   (case (gslt:guarded-declaration-text $target $candidate $declaration)
     (((Ok $text)
       (let $combined (format-args "{}{}" ($program $text))
         (case (tcalc:rule-classes $combined)
           (((RuleClasses $entries)
             (let* (($classes (gslt:tuple-list $entries))
                    ($wanted (gslt:declaration-classes $candidate $classes)))
               (and (not (== $wanted LNil))
                    (gslt:all-member $wanted (gslt:declaration-classes $receiving $classes)))))
            ($other False)))))
      ($other False))))

(= (gslt:guarded-target $mode $target $program $candidate $source LNil) none)
(= (gslt:guarded-target $mode $target $program $candidate ($tag ($kind $label $types $premises $lhs $rhs $scope))
     (LCons ($kind $receiving $sorts $guards $left $right $binding) $rest))
   (let $found (case (gslt:align-premises $mode $premises $guards)
                  (((some $aligned)
                    (if (gslt:declared-guard-image $target $program $candidate $receiving
                           ($tag ($kind $label $types $aligned $lhs $rhs $scope)))
                        (some (GuardedImage $label $receiving (gslt:grades $aligned))) none))
                   (none none)))
     (case $found
       ((none (gslt:guarded-target $mode $target $program $candidate
                 ($tag ($kind $label $types $premises $lhs $rhs $scope)) $rest))
        ($image $image)))))

(= (gslt:grades LNil) LNil)
(= (gslt:grades (LCons $premise $rest)) (LCons (gslt:premise-grade $premise) (gslt:grades $rest)))

; A path interpretation may change the observation at individual premise
; ports. The receiving declaration fixes the grades and the order.
(= (gslt:guarded-declaration-image $mode $map (language $name $types $terms $equations $rules) $program $prefix $phase $profile $label $declaration)
   (let* (($target (language $name $types $terms $equations $rules))
          ($candidate (str:concat $prefix "Guard"))
          ($receiving (if (== (car-atom $declaration) dequation) $equations $rules))
          ($mapped (gslt:edit-declaration $map $declaration))
          ($image (gslt:guarded-target $mode $target $program $candidate $mapped $receiving)))
     (case $image
       (((some $rule) (Ok (LCons $rule LNil)))
        (none (case (gslt:derive-conditional-image $mode $target $program $mapped $profile)
                (((some $proofs) (Ok $proofs)) (none (TransportPending $phase $label)))))))))

(= (gslt:equation-image-formations $map $target $program $label $lhs $rhs LNil $profile) (Ok LNil))
(= (gslt:equation-image-formations $map $target $program $label $lhs $rhs
     (LCons $formation $rest) $profile)
   (case (gslt:rule-image $map $target $program $label $lhs $rhs $formation = $profile)
     (((Ok $image)
       (case (gslt:equation-image-formations $map $target $program $label $lhs $rhs $rest $profile)
         (((Ok $tail) (Ok (LCons $image $tail))) ($other $other))))
      ($other $other))))

(= (gslt:rule-image $map $target $program $label $lhs $rhs
     (Formation $source $target-sort $ctx $left $right) $direction $profile)
   (let* (($type (gslt:edit-annotation $map $source))
          ($result (gslt:edit-annotation $map $target-sort))
          ($given (gslt:edit-context $map $ctx))
          ($from (gslt:transform-object-at $target $type $given (gslt:edit-pattern $map 0 $lhs)))
          ($to (gslt:transform-object-at $target $result $given (gslt:edit-pattern $map 0 $rhs))))
     (case (Pair $from $to)
       (((Pair (gslt:refused $why $detail) $other) (gslt:bad $why ($label $detail)))
        ((Pair $first (gslt:refused $why $detail)) (gslt:bad $why ($label $detail)))
        ((Pair $a $b)
         (let $claim (prove (parse (gslt:transform-endpoint-sorts LNil $type $result)) (parse $a) $direction (parse $b))
           (case (gslt:derive-rule-image $program $label $claim $profile)
             (((Ok $proof) (Ok (RuleImage $label (gslt:inference-names $ctx) $proof)))
              ($other $other)))))))))

(= (gslt:derive-rule-image $program $label (prove $type $a $direction $b) $profile)
   (case (gslt:run-stage-goal $program (prove $type $a $direction $b) $profile)
     ((($witness (proof proved (work $work)))
       (let $claim (prove $type $a $direction $b $witness)
         (case (gslt:run-stage-goal $program (read-proof $claim) $profile)
           ((((proof-reading $expanded) (proof checked (work $checked))) (Ok $expanded))
            (((proof unfinished (work $checked))) (TransportPending rule-image $label))
            ($other (gslt:bad "the target does not replay the image of the rule" ($label $other)))))))
      (((proof refused (work $work)))
       (gslt:bad (case $direction
           ((= "the target cannot derive the image of the equation")
            (~> "the target cannot derive one step for the rewrite")
            (~>* "the target cannot derive a path for the rewrite"))) $label))
      ($other (TransportPending rule-image $label)))))

(= (gslt:equation-indices $count $depth)
   (if (== $count 0) LNil
       (LCons (gslt:bound-index-atom (+ $depth (- $count 1))) (gslt:equation-indices (- $count 1) $depth))))

(= (gslt:equation-apply $function $count $depth)
   (if (== $count 0) $function
       (cons-atom @apply (cons-atom $function (gslt:list-to-tuple (gslt:equation-indices $count $depth))))))

(= (gslt:equation-variables LNil $next) LNil)
(= (gslt:equation-variables (LCons $name $rest) $next)
   (LCons (token (format-args "$operand{}" ($next))) (gslt:equation-variables $rest (+ $next 1))))

(= (gslt:equation-index-tokens LNil) LNil)
(= (gslt:equation-index-tokens (LCons $index $rest))
   (LCons (token (repr $index)) (gslt:equation-index-tokens $rest)))

; Render a matcher from one lexical variable list. The MeTTa evaluator
; freshens variables in data, so the native variable tokens carry spelling.
(= (gslt:equation-pattern $bindings $ambient $depth $term)
   (case $term
     ((((Free $type) $name)
       (case (gslt:lookup-type $bindings $name)
         (((some $value)
           (if (== $ambient 0) $value
               (form (LCons (token "@apply") (LCons $value
                 (gslt:equation-index-tokens (gslt:equation-indices $ambient $depth)))))))
          (none (token (repr $term))))))
      ($other
       (case (gslt:binder-form $term)
         (((some (Binder $head $label $body))
           (form (LCons (token (repr $head))
             (LCons (gslt:equation-pattern $bindings $ambient (+ $depth 1) $body) LNil))))
          (none (if (== (get-metatype $term) Expression)
                    (form (gslt:equation-pattern-list $bindings $ambient $depth (gslt:tuple-list $term)))
                    (token (repr $term))))))))))

(= (gslt:equation-pattern-list $bindings $ambient $depth LNil) LNil)
(= (gslt:equation-pattern-list $bindings $ambient $depth (LCons $term $rest))
   (LCons (gslt:equation-pattern $bindings $ambient $depth $term)
     (gslt:equation-pattern-list $bindings $ambient $depth $rest)))

(= (gslt:equation-pattern-lambdas $body $count)
   (if (== $count 0) $body
       (form (LCons (token "lam") (LCons (gslt:equation-pattern-lambdas $body (- $count 1)) LNil)))))

; An operand at a place is an abstraction over the names available there.
; Raising the variables in a pair of boundary terms lets the native matcher
; recover one joint instantiation, even inside a binder.
(= (gslt:equation-substitution $bindings $ambient $depth $term)
   (case $term
     ((((Free $type) $name)
       (case (gslt:lookup-type $bindings $name)
         (((some $value) (gslt:equation-apply $value $ambient $depth))
          (none ((Free $type) $name)))))
      ($other
       (case (gslt:binder-form $term)
         (((some (Binder $head $label $body))
           (cons-atom $head (cons-atom (gslt:equation-substitution $bindings $ambient (+ $depth 1) $body) ())))
          (none (if (== (get-metatype $term) Expression)
                    (map-atom $term $part (gslt:equation-substitution $bindings $ambient $depth $part)) $term))))))))

(= (gslt:strip-equation-lambdas $term $count)
   (gslt:strip-equation-lambdas-in $term $count LNil))
(= (gslt:strip-equation-lambdas-in $term $count $env)
   (if (== $count 0) (Ok (gslt:close-walked-names $env 0 $term))
       (case (gslt:binder-form $term)
         (((some (Binder $head $label $body))
           (gslt:strip-equation-lambdas-in $body (- $count 1) (LCons $label $env)))
          (none (gslt:bad "the equation image lost a binder" $term))))))

(= (gslt:normalize-equation-term $term $ambient $profile)
   (let $body (gslt:proof-lambdas $term $ambient)
     (case (gslt:evaluate-proof-application $term (lam ^0) (cons-atom $body ()) $profile)
       (((Ok $value) (gslt:strip-equation-lambdas $value $ambient)) ($other $other)))))

(= (gslt:instantiate-rule-image (RuleImage $label $formals (prove $sort $a $direction $b $witness))
     $actual-left $actual-right $ambient $profile)
   (if (and (gslt:alpha-eq $actual-left $actual-right) (== (gslt:receipt-fields witness $witness) LNil))
       (Ok (witness))
       (gslt:instantiate-rule-witness $label $formals $a $b $witness $actual-left $actual-right $ambient $profile)))

(= (gslt:instantiate-rule-image (RuleApplication (RuleImage $label $formals (prove $sort $a $op $b $witness)) $given $depth)
     $actual-left $actual-right $ambient $profile)
   (if (== $depth $ambient)
       (case (gslt:instantiate-rule-witness $label $formals $a $b $witness $actual-left $actual-right $ambient $profile)
         (((Ok $body)
           (let $open (gslt:discharge-witness $given $op $body)
             (case (gslt:bad-in $open) (((some $bad) $bad) (none (Ok $open))))))
          ($bad $bad)))
       (TransportPending guarded-scope-mapping $label)))

(= (gslt:instantiate-rule-witness $label $formals $a $b $witness $actual-left $actual-right $ambient $profile)
   (let* (($variables (gslt:equation-variables $formals 0))
          ($patterns (gslt:equation-pattern (gslt:scope-zip $formals $variables) $ambient 0 (pair $a $b)))
          ($pattern (gslt:equation-pattern-lambdas $patterns $ambient))
          ($actual (gslt:proof-lambdas (pair $actual-left $actual-right) $ambient))
          ($ports (form (LCons (token "out") $variables)))
          ($conclusion (form (LCons (token "operands") (LCons $pattern $variables))))
          ($matcher (format-args "(native-binder lam)\n(mode operands (in $pair) {})\n(infer Boundary --- {})\n"
                      ((gslt:transform-text $ports) (gslt:transform-text $conclusion)))))
     (case (gslt:tuple-list (gslt:run-stage-goal $matcher (query operands $actual) $profile))
       (((LCons (answer operands $tuple $evidence) $rest)
         (let $values (gslt:receipt-fields arguments $tuple)
           (gslt:normalize-equation-term
             (gslt:equation-substitution (gslt:scope-zip $formals $values) $ambient 0 $witness) $ambient $profile)))
        ((LCons (queried operands refused) $rest) (gslt:bad "the receiving operands do not instantiate the rule image" $label))
        ($other (TransportPending rule-image-operands $label))))))

(= (gslt:replace-equation-port $port $value (LCons $first $rest))
   (if (== $port 0) (LCons $value $rest)
       (LCons $first (gslt:replace-equation-port (- $port 1) $value $rest))))

(= (gslt:equation-place $term $path $depth $frames)
   (gslt:equation-place-in $term $path $depth LNil $frames))
(= (gslt:equation-place-in $term LNil $depth $env $frames)
   (EquationPlace (gslt:close-walked-names $env 0 $term) $depth $frames))
(= (gslt:equation-place-in $term (LCons $port $rest) $depth $env $frames)
   (if (and (== (get-metatype $term) Expression) (== (get-metatype $port) Grounded))
       (let* ((($head $children) (decons-atom $term))
              ($args (gslt:tuple-list $children))
              ($binder (gslt:binder-form $term))
              ($scope (case $binder (((some $_) (+ $depth 1)) (none $depth))))
              ($next-env (case $binder (((some (Binder $_ $label $_)) (LCons $label $env)) (none $env)))))
         (case (gslt:nth $args $port)
           (((some $child)
             (gslt:equation-place-in $child $rest $scope $next-env (LCons (EquationFrame $head $args $port) $frames)))
            (none (TransportPending equation-place ($term $port))))))
       (TransportPending equation-place ($term $port))))

(= (gslt:fill-equation-place LNil $term) $term)
(= (gslt:fill-equation-place (LCons (EquationFrame $head $args $port) $rest) $term)
   (gslt:fill-equation-place $rest (cons-atom $head (gslt:list-to-tuple (gslt:replace-equation-port $port $term $args)))))

; The hole is a bound variable outside the existing scope. Moving or
; duplicating an operand carries its binding through native substitution.
(= (gslt:equation-hole-paths $term $depth $path)
   (if (== $term (gslt:bound-index-atom $depth))
       (LCons (gslt:reverse $path) LNil)
       (if (and (== (get-metatype $term) Expression) (not (== $term ())))
           (let* ((($head $children) (decons-atom $term))
                  ($scope (case (gslt:binder-form $term) (((some $_) (+ $depth 1)) (none $depth)))))
             (gslt:equation-hole-children (gslt:tuple-list $children) $scope $path 0))
           LNil)))

(= (gslt:equation-hole-children LNil $depth $path $port) LNil)
(= (gslt:equation-hole-children (LCons $child $rest) $depth $path $port)
   (gslt:append (gslt:equation-hole-paths $child $depth (LCons $port $path))
     (gslt:equation-hole-children $rest $depth $path (+ $port 1))))

(= (gslt:equation-edge-end (structural $term)) $term)
(= (gslt:equation-edge-end (symmetry $term $edge)) $term)
(= (gslt:equation-edge-end ($direction $label $place $term)) $term)
(= (gslt:equation-edge-end ($direction $label $place $term $premises)) $term)

(= (gslt:reverse-equation-path $start LNil $path) $path)
(= (gslt:reverse-equation-path $start (LCons $edge $rest) $path)
   (let $reverse (case $edge
          (((symmetry $value $forward) $forward)
           ((structural $value) (structural $start))
           ($other (symmetry $start $edge))))
     (gslt:reverse-equation-path (gslt:equation-edge-end $edge) $rest (LCons $reverse $path))))

(= (gslt:lift-equation-address $frames $prefix $address)
   (let $ports (gslt:receipt-fields at $address)
     (case $ports
       (((LCons (in $written) $rest)
         (gslt:image-call-address (LCons (in (gslt:fill-equation-place $frames $written))
           (gslt:append $prefix $rest))))
        ($other (gslt:image-call-address (gslt:append $prefix $ports)))))))
(= (gslt:image-call-address $ports) (cons-atom at (gslt:list-to-tuple $ports)))

(= (gslt:lift-equation-edge $frames $prefix (structural $value))
   (structural (gslt:fill-equation-place $frames $value)))
(= (gslt:lift-equation-edge $frames $prefix (symmetry $value $edge))
   (symmetry (gslt:fill-equation-place $frames $value) (gslt:lift-equation-edge $frames $prefix $edge)))
(= (gslt:lift-equation-edge $frames $prefix ($action $label $address $value))
   (gslt:lift-equation-move $frames $prefix $action $label $address $value ()))
(= (gslt:lift-equation-edge $frames $prefix ($action $label $address $value $premises))
   (gslt:lift-equation-move $frames $prefix $action $label $address $value (cons-atom $premises ())))

(= (gslt:lift-equation-move $frames $prefix $action $label $address $value $tail)
   (cons-atom $action (cons-atom $label
     (cons-atom (gslt:lift-equation-address $frames $prefix $address)
       (cons-atom (gslt:fill-equation-place $frames $value) $tail)))))

(= (gslt:lift-equation-path $frames $prefix LNil) LNil)
(= (gslt:lift-equation-path $frames $prefix (LCons $edge $rest))
   (LCons (gslt:lift-equation-edge $frames $prefix $edge) (gslt:lift-equation-path $frames $prefix $rest)))

(= (gslt:fill-equation-image $law $back $current $target $ambient LNil $profile)
   (if (gslt:alpha-eq $current $target) (Ok LNil) (TransportPending equation-context ($current $target))))
(= (gslt:fill-equation-image $law $back $current $target $ambient (LCons $path $rest) $profile)
   (case (Pair (gslt:equation-place $current $path $ambient LNil) (gslt:equation-place $target $path $ambient LNil))
     (((Pair (EquationPlace $before $depth $frames) (EquationPlace $after $depth $unused))
       (case (gslt:instantiate-rule-image $law (if $back $after $before) (if $back $before $after) $depth $profile)
         (((Ok $image)
           (let* (($edges (gslt:receipt-fields witness $image))
                  ($oriented (if $back (gslt:reverse-equation-path $after $edges LNil) $edges))
                  ($tail (gslt:fill-equation-image $law $back (gslt:fill-equation-place $frames $after)
                            $target $ambient $rest $profile)))
             (case $tail
               (((Ok $later) (Ok (gslt:append (gslt:lift-equation-path $frames $path $oriented) $later)))
                ($other $other)))))
          ($other $other))))
      ($other (TransportPending equation-context $path)))))

(= (gslt:equation-image-edge $map $law $back $source $before $after $ambient $path $profile)
   (if (gslt:alpha-eq $before $after)
       (Ok LNil)
       (case (gslt:image-places $map $source $ambient $path $profile)
         (((Ok $places) (gslt:fill-equation-image $law $back $before $after $ambient $places $profile))
          ($other $other)))))

(= (gslt:image-places $map $source $ambient $path $profile)
   (case (gslt:equation-place $source $path $ambient LNil)
     (((EquationPlace $part $depth $frames)
       (let $context (gslt:fill-equation-place $frames (gslt:bound-index-atom $depth))
         (case (gslt:normalize-equation-term (gslt:stage-image $map $context LNil 0 False) (+ $ambient 1) $profile)
           (((Ok $image) (Ok (gslt:equation-hole-paths $image $ambient LNil)))
            ($other $other)))))
      ($other $other))))

(= (gslt:find-rule-image $name LNil) none)
(= (gslt:find-rule-image $name (RuleImagesWithCitations $rules $citations))
   (gslt:find-rule-image $name $rules))
(= (gslt:find-rule-image $name (LCons (RuleImage $label $parameters $claim) $rest))
   (if (== $name $label) (some (RuleImage $label $parameters $claim)) (gslt:find-rule-image $name $rest)))
(= (gslt:find-rule-image $name (LCons (GuardedImage $label $receiving $grades) $rest))
   (if (== $name $label) (some (GuardedImage $label $receiving $grades)) (gslt:find-rule-image $name $rest)))
(= (gslt:find-rule-image $name (LCons (ConditionalImage $label $formals $grades $claim) $rest))
   (if (== $name $label) (some (ConditionalImage $label $formals $grades $claim)) (gslt:find-rule-image $name $rest)))

(= (gslt:carry-equation-edge $map $laws $rules $source $before $after $sort $ambient $edge $profile)
   (case $edge
     (((structural $value) (Ok (LCons (structural $after) LNil)))
      ((symmetry $value $body) (gslt:carry-equation-action $map $laws $rules $source $before $after $sort $ambient True $body $profile))
      ($other (gslt:carry-equation-action $map $laws $rules $source $before $after $sort $ambient False $edge $profile)))))

(= (gslt:carry-equation-action $map $laws $rules $source $before $after $sort $ambient $inverse $edge $profile)
   (case $edge
     ((($direction $name $address $value)
       (case (gslt:find-rule-image $name $laws)
         (((some $law)
           (if (or (== $direction forward) (== $direction reverse))
               (gslt:equation-image-edge $map $law (not (== (== $direction reverse) $inverse))
                 $source $before $after $ambient (gslt:receipt-fields at $address) $profile)
               (TransportPending rewrite-images $name)))
          (none (TransportPending equation-declaration $name)))))
      (($direction $name $address $value $premises)
       (case (gslt:find-rule-image $name $laws)
         (((some (GuardedImage $name $receiving $grades))
           (case (gslt:carry-guarded-path $map $laws $rules $receiving $grades $direction $inverse $address
                    $source $before $after $sort $sort $ambient $premises $profile)
             (((Ok $segments)
               (let (PathActions $count $edges) (gslt:path-actions $segments) (Ok $edges)))
              ($bad $bad))))
          ((some (ConditionalImage $name $formals $grades $claim))
           (case (gslt:conditional-use $map $laws $rules (ConditionalImage $name $formals $grades $claim)
                    $source $address $ambient $premises $profile)
             (((Ok $image)
               (gslt:equation-image-edge $map $image (not (== (== $direction reverse) $inverse))
                 $source $before $after $ambient (gslt:receipt-fields at $address) $profile))
              ($bad $bad))))
          ($other (TransportPending equation-premises $name)))))
      ($other (TransportPending equation-premises $edge)))))

(= (gslt:carry-equation-path $map $laws $rules $source $mapped $sort $ambient LNil $profile) (Ok LNil))
(= (gslt:carry-equation-path $map $laws $rules $source $mapped $sort $ambient (LCons $edge $rest) $profile)
   (let $target (gslt:equation-edge-end $edge)
     (case (gslt:normalize-equation-term (gslt:stage-image $map $target LNil 0 False) $ambient $profile)
       (((Ok $after)
         (case (gslt:carry-equation-edge $map $laws $rules $source $mapped $after $sort $ambient $edge $profile)
           (((Ok $prefix)
             (case (gslt:carry-equation-path $map $laws $rules $target $after $sort $ambient $rest $profile)
               (((Ok $tail) (Ok (gslt:append $prefix $tail))) ($other $other))))
            ($other $other))))
        ($other $other)))))

(= (gslt:map-equation-claim $map $laws $rules $ambient $claim $profile)
   (case $claim
     (((scope $sorts $body)
       (case (gslt:map-equation-claim $map $laws $rules $ambient $body $profile)
         (((Ok $image) (Ok (scope (gslt:stage-sort $map $sorts) $image))) ($other $other))))
      ((prove $sort $source = $target $witness)
       (let* (($before (gslt:normalize-equation-term (gslt:stage-image $map $source LNil 0 False) $ambient $profile))
              ($after (gslt:normalize-equation-term (gslt:stage-image $map $target LNil 0 False) $ambient $profile)))
         (case (Pair $before $after)
           (((Pair (Ok $a) (Ok $b))
             (case (gslt:carry-equation-path $map $laws $rules $source $a $type $ambient (gslt:receipt-fields witness $witness) $profile)
               (((Ok $steps) (Ok (prove (gslt:stage-sort $map $sort) $a = $b (cons-atom witness (gslt:list-to-tuple $steps)))))
                ($other $other))))
            ($other (TransportPending equation-endpoints $other))))))
      ($other
       (case (gslt:binder-form $claim)
         (((some (Binder $head $label $body))
           (case (gslt:map-equation-claim $map $laws $rules (+ $ambient 1) $body $profile)
             (((Ok $image) (Ok (cons-atom $head (cons-atom $image ())))) ($other $other))))
          (none (TransportPending equation-claim $claim))))))))

; Read proof syntax as data. A reverse equation edge has the same
; spelling as a list operation in the host language.
(: gslt:transport-theory-computation (-> %Undefined% Atom %Undefined% %Undefined%))
(= (gslt:transport-theory-computation $map $claim $profile)
   (gslt:transport-theory-computation-in $map $claim relations relations $profile))
(: gslt:transport-theory-computation-in (-> %Undefined% Atom %Undefined% %Undefined% %Undefined% %Undefined%))
(= (gslt:transport-theory-computation-in $map $claim $source-relations $target-relations $profile)
   (let $body (gslt:computation-input $claim)
     (gslt:transport-computation-in equation $map $body $source-relations $target-relations $profile)))

; A computed judgment's declaration supplies its mode and producer site.
; Temporary observer rules can move the producer without moving the mode.
(= (gslt:computation-modes LNil $mode $site)
   (LCons (ComputationMode BuiltinProof $mode $site exact) LNil))
(= (gslt:computation-modes (LCons (JudgmentPorts $name $types $in $out $kind) $rest) $mode $site)
   (if (== $kind ordinary)
       (gslt:computation-modes $rest (+ $mode 1) $site)
       (LCons (ComputationMode $name $mode $site $kind)
          (gslt:computation-modes $rest (+ $mode 1) (+ $site 1)))))

(= (gslt:computation-mode LNil $index) none)
(= (gslt:computation-mode (LCons (ComputationMode $name $mode $site $kind) $rest) $index)
   (if (== $index $mode) (some (ComputationMode $name $mode $site $kind))
       (gslt:computation-mode $rest $index)))

(= (gslt:computation-named LNil $label) none)
(= (gslt:computation-named (LCons (ComputationMode $name $mode $site $kind) $rest) $label)
   (if (== $label $name) (some (ComputationMode $name $mode $site $kind))
       (gslt:computation-named $rest $label)))

(= (gslt:computation-arguments $bindings LNil) (Ok LNil))
(= (gslt:computation-arguments $bindings (LCons $name $rest))
   (case (gslt:lookup-type $bindings $name)
     (((some $term)
       (case (gslt:computation-arguments $bindings $rest)
         (((Ok $args) (Ok (LCons $term $args))) ($bad $bad))))
      (none (gslt:bad "the receiving context lacks a name in the checked computation" $name)))))

(= (gslt:apply-computation $openings $bindings $proof $profile)
   (case $proof
     (((ComputationReading $definitions $root)
       (case (gslt:apply-computation $openings $bindings $root $profile)
         (((Ok $instance) (Ok (gslt:bind-proof-reading $definitions $instance))) ($bad $bad))))
      ($plain
       (case (gslt:computation-arguments $bindings (gslt:receipt-fields openings $openings))
         (((Ok $args)
           (case $plain
             (((scope $sorts $closure)
               (gslt:evaluate-proof-application $plain $closure (gslt:list-to-tuple $args) $profile))
              ($other (if (== $args LNil) (Ok $plain)
                         (gslt:bad "the computation lacks its binding scope" $openings))))))
          ($bad $bad)))))))

; The receiving sequent determines the boundary of this relative witness.
; Native replay closes it over the names that the endpoints actually use.
(= (gslt:computed-instance (ComputationMode $name $mode $site $kind)
     (prove $sort $a $op $b $witness) $context)
   (let* ((($in $out) (if (== $kind exact) ((arguments $sort $a $op $b) arguments)
                         ((arguments $a) (arguments $b))))
          ($prepared (if (== (car-atom $witness) @apply) $witness
                         (let $edges (gslt:receipt-fields witness $witness)
                           (cons-atom witness (gslt:list-to-tuple (if (== $op ~>*)
                             (gslt:lift-path-segments LNil LNil $sort $edges)
                             (gslt:lift-equation-path LNil LNil $edges))))))))
     (computed (sequent $mode $in $out $context) $site $prepared)))
