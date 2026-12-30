; The indexed observer carries proof occurrences from derive and
; read-judgment. Its temporary rules only select an image. Replay checks
; the selected proof in the receiving page without the observer.

(= (gslt:image-test-evidence none $evidence) $evidence)
(= (gslt:image-test-evidence (ImageTest $program) $evidence) (ConditionalImage $program $evidence))

(= (gslt:image-ports $prefix $next LNil) LNil)
(= (gslt:image-ports $prefix $next (LCons $argument $rest))
   (LCons (token (format-args "${}{}" ($prefix $next))) (gslt:image-ports $prefix (+ $next 1) $rest)))

(= (gslt:image-atomic-premise $language $readings $context $family (judgment $head $arguments))
   (gslt:image-given $family $head
     (gslt:write-judgment-call $language $readings $context LNil True (judgment $head $arguments))))

(= (gslt:image-given $family $mode $claim)
   (case (gslt:bad-in $claim)
     ((none (let (form (LCons $tag $args)) $claim
              (OpenPremise (gslt:image-call $family $args) ($family $mode) "")))
      ((some $bad) $bad))))

(= (gslt:opening-declarations LNil) LNil)
(= (gslt:opening-declarations (LCons (Opening $name $sort) $rest))
   (LCons ($name $sort) (gslt:opening-declarations $rest)))

(= (gslt:parameter-telescope LNil $index) "")
(= (gslt:parameter-telescope (LCons ($name $sort) $rest) $index)
   (gslt:format "(binding @{} {}) {}"
     $index (gslt:transform-type $sort) (gslt:parameter-telescope $rest (+ $index 1))))

(= (gslt:parameter-hypotheses LNil) "")
(= (gslt:parameter-hypotheses (LCons $term $rest))
   (gslt:format "(given {}) {}"
     (gslt:transform-text $term) (gslt:parameter-hypotheses $rest)))

(= (gslt:image-parameter $language $readings $context $scope $hypotheses $family $claim)
   (let $conditions (gslt:read-judgment-premises unique $language $readings $context $scope (gslt:reverse $hypotheses))
     (case (gslt:bad-in ($claim $conditions))
       ((none
         (let* (($fields (gslt:append $context (gslt:opening-declarations (gslt:reverse $scope))))
                ($names (gslt:parameter-bindings $fields 0))
                ($actual (gslt:image-parameters (gslt:inference-names $context)))
                ($declaration (gslt:format "(parameter {} {} (context {}{}) {})\n"
                                $family (gslt:length $context) (gslt:parameter-telescope $fields 0)
                     (gslt:parameter-hypotheses (gslt:parameter-terms $names $conditions))
                     (gslt:transform-text (gslt:parameter-term $names $claim)))))
           (OpenPremise (gslt:image-call $family $actual) (ProofParameter $family $declaration) "")))
        ((some $bad) $bad)))))

; The observer opens its formals as names too. A fresh premise can
; use only other names, with one distinct operand per local binder.
(= (gslt:image-distinct $x LNil) "")
(= (gslt:image-distinct $x (LCons (token $y) $rest))
   (gslt:format "(check (apart {} {})) {}" $x $y (gslt:image-distinct $x $rest)))

(= (gslt:image-openings $seen LNil) "")
(= (gslt:image-openings $seen (LCons (token $x) $rest))
   (gslt:format "(check (kind {} name)) {}{}"
     $x (gslt:image-distinct $x $seen) (gslt:image-openings (LCons (token $x) $seen) $rest)))

; A contextual premise is a proof function. Its temporary rule gets the
; enclosing instance from a private assumption and calls on proofs of all
; its local hypotheses. Equate its arguments after reading that instance,
; when applications of the enclosing formals can be decomposed.
(= (gslt:image-open-premise $mode $language $readings $context $operands $family
     (PremiseFrame $scope $hypotheses (judgment $head $arguments)))
   (if (and (== $scope LNil) (== $hypotheses LNil))
       (gslt:image-atomic-premise $language $readings $context $family (judgment $head $arguments))
       (gslt:image-proof-function $language $readings $context $operands $family $scope $hypotheses $head
         (gslt:write-judgment-call $language $readings $context $scope True (judgment $head $arguments)))))

(= (gslt:image-open-premise $mode $language $readings $context $operands $family
     (PremiseFrame $scope $hypotheses (proving $direction $a $b $lhs $rhs)))
   ; A map can identify two distinct constructors. Its action on
   ; equation proofs alone cannot transport structural apartness.
   (if (== $direction "/=")
       (gslt:bad "an image of apartness requires a separating map" $family)
       (let* (($relation (if (and (== $mode paths) (== $direction "~>")) "~>*" $direction))
              ($claim (gslt:write-judgment-proof $language $context $scope $relation $a $b $lhs $rhs)))
         (if (and (== $scope LNil) (== $hypotheses LNil))
             (gslt:image-given $family "(prove)" $claim)
             (gslt:image-parameter $language $readings $context $scope $hypotheses $family $claim)))))

(= (gslt:image-proof-function $language $readings $context $operands $family $scope $hypotheses $head $claim)
   (let* (($formals (gslt:inference-names $context))
          ($params (gslt:image-parameters $formals))
          ($capability (str:concat $family "Context"))
          ($use (str:concat $family "Apply"))
          ($domain (gslt:image-parameters (gslt:opening-names (gslt:reverse $scope))))
          ($need (if (== $scope LNil) "" (gslt:image-call $operands
                (LCons (form (LCons (token "arguments") $domain)) LNil))))
          ($requirements (gslt:read-judgment-premises unique $language $readings $context $scope (gslt:reverse $hypotheses))))
     (case (gslt:bad-in ($claim $requirements))
       ((none
         (let* (((form (LCons $label $args)) $claim)
                ($prefix (gslt:unused-rule-prefix "port" (gslt:append $formals (gslt:opening-names $scope))))
                ($ports (gslt:image-ports $prefix 0 $args))
                ($equation (gslt:format "(= {} {})"
                             (gslt:image-call "arguments" $ports) (gslt:image-call "arguments" $args)))
                ($cap (gslt:image-call $capability $params))
                ($text (gslt:format "(mode {} (in) {})\n(infer {} {} {} {}{} {} --- {})\n"
                         $capability (gslt:image-call "out" $params) $use $cap $equation (gslt:image-openings $params $domain) $need
                         (gslt:inference-text $requirements) (gslt:image-call $head $ports))))
           (OpenPremise (gslt:image-call $family $params) ($family $capability) $text)))
        ((some $bad) $bad)))))

(= (gslt:image-assumptions $mode $language $readings $context $operands $label $port LNil $goal)
   (WithPremises $goal LNil ""))
(= (gslt:image-assumptions $mode $language $readings $context $operands $label $port (LCons $premise $rest) $goal)
   (let $family (format-args "{}Premise{}" ($label $port))
     (case (gslt:image-open-premise $mode $language $readings $context $operands $family $premise)
       (((OpenPremise $fact $declaration $apply)
         (case (gslt:image-assumptions $mode $language $readings $context $operands $label (+ $port 1) $rest $goal)
           (((WithPremises $body $families $support)
             (WithPremises (format-args "(with {} {})" ($fact $body)) (LCons $declaration $families)
               (str:concat $apply $support)))
            ($bad $bad))))
        ($bad $bad)))))

(= (receipt:plans $env $n LNil) (Ok LNil))
(= (receipt:plans $env $n (LCons $rule $rest))
   (let* (((ObserverEnv $mode $map $language $readings $prefix $targets) $env)
          ($mapped (gslt:edit-declaration $map $rule))
          ((dinference $site $context $premises $conclusion) $mapped)
          ($checks (gslt:read-judgment-premises unique $language $readings $context LNil
                     (gslt:image-apartness $premises))))
     (case (gslt:bad-in $checks)
       (((some $bad) $bad)
        (none
         (let $item (case (retained:plan $mode $language $readings $targets $rule $mapped $checks)
                      (((some $direct) (Ok (UseDeclaration $site $direct)))
                       (none (gslt:derived-observer $mode $language $readings $prefix $n $mapped $checks))))
           (case $item
             (((Ok $first)
               (case (receipt:plans $env (+ $n 1) $rest)
                 (((Ok $tail) (Ok (LCons $first $tail))) ($bad $bad))))
              ($bad $bad)))))))))

(= (gslt:derived-observer $mode $language $readings $prefix $next
     (dinference $site $context $premises $conclusion) $checks)
   (let* (($label (format-args "{}{}" ($prefix $next)))
          ($operands (str:concat $prefix "Operands"))
          ($frames (gslt:premise-frames (gslt:inference-names $context) LNil LNil $premises))
          ($claim (gslt:write-judgment-call $language $readings $context LNil True $conclusion)))
     (case (gslt:bad-in $claim)
       ((none
         (case (gslt:image-assumptions $mode $language $readings $context $operands $label 0 $frames
                 (gslt:transform-text (gslt:premise-call $claim)))
           (((WithPremises $open $families $support)
             (let* (($test (gslt:image-test $context $checks))
                    ($body (gslt:image-fresh $context $open))
                    ($text (format-args "{}(mode {} (in))\n(infer {} {} --- ({}))\n" ($support $label $label $body $label))))
               (Ok (ImageObserver $site $label $families $text (ImageTests $context $checks $test)))))
            ((TransportPending $phase $premise) (TransportPending $phase $site))
            ($bad $bad))))
        ((some $bad) $bad)))))

(= (gslt:image-families LNil) LNil)
(= (gslt:image-families (LCons (UseDeclaration $_ $_2) $rest)) (gslt:image-families $rest))
(= (gslt:image-families (LCons (ImageObserver $site $label $families $text $test) $rest))
   (gslt:append $families (gslt:image-families $rest)))

(= (gslt:image-family-declarations LNil) "")
(= (gslt:image-family-declarations (LCons (ProofParameter $family $declaration) $rest))
   (str:concat $declaration (gslt:image-family-declarations $rest)))
(= (gslt:image-family-declarations (LCons ($label $head) $rest))
   (gslt:format "(family {} {})\n{}"
     $label $head (gslt:image-family-declarations $rest)))

(= (gslt:image-observer-text LNil) "")
(= (gslt:image-observer-text (LCons (UseDeclaration $_ $_2) $rest)) (gslt:image-observer-text $rest))
(= (gslt:image-observer-text (LCons (ImageObserver $site $label $families $text $test) $rest))
   (str:concat $text (gslt:image-observer-text $rest)))

(= (gslt:exact-image-families $first LNil) LNil)
(= (gslt:exact-image-families $first (LCons (ProofParameter $family $declaration) $rest))
   (gslt:exact-image-families (+ $first 1) $rest))
(= (gslt:exact-image-families $first (LCons ($name $mode) $rest))
   (let $tail (gslt:exact-image-families (+ $first 1) $rest)
     (if (== $mode "(prove)") (LCons $first $tail) $tail)))

; When checking a rule image, its conclusion can supply all mapped
; arguments. The ordinary input projection is retained for replay.
(= (gslt:port-projections LNil) LNil)
(= (gslt:port-projections (LCons ($from $image) $rest))
   (let $tail (gslt:port-projections $rest)
     (case $image
       (((PortImage $to $names $fields $inputs (LCons $out $more))
         (LCons ($to (gslt:list-to-tuple (gslt:range-from 0 (gslt:length $fields)))) $tail))
        ($other $tail)))))

; Projection emits one tuple in declaration order. Restore only the
; proof constructors at the boundary, leaving object terms untouched.
; The original observer program independently checks the result.
(= (gslt:declared-ports $readings $mode $tuple)
   (case (gslt:nth $readings $mode)
     (((some (JudgmentPorts $_ (PortTelescope LNil $_2) $ins $outs $_3))
       (some (gslt:project-arguments $ins $outs (gslt:receipt-fields arguments $tuple))))
      ($local none))))

(= (gslt:declared-fact $readings $fact)
   (case $fact
     (((hypothesis $family $mode $tuple)
       (case (gslt:declared-ports $readings $mode $tuple)
         (((some (Pair $in $out)) (hypothesis $family $mode $in $out))
          (none $fact))))
      ($other $fact))))
(= (gslt:declared-context $readings $context)
   (if (== $context context) context
       (let ($tag $facts) (decons-atom $context)
         (gslt:prepend-field $tag (map-atom $facts $p (gslt:declared-fact $readings $p))))))

(= (gslt:declared-sequent $readings $claim)
   (case $claim
     (((sequent $mode $tuple $context)
       (let $ctx (gslt:declared-context $readings $context)
         (case (gslt:declared-ports $readings $mode $tuple)
           (((some (Pair $in $out)) (sequent $mode $in $out $ctx))
            (none (sequent $mode $tuple $ctx))))))
      ((sequent $mode $in $out $context)
       (sequent $mode $in $out (gslt:declared-context $readings $context))))))

(= (gslt:declared-node $readings $node)
   (case $node
     (((assumption $claim $slot) (assumption (gslt:declared-sequent $readings $claim) $slot))
      ((inference $claim $rule $fresh $parents $reads $members)
       (inference (gslt:declared-sequent $readings $claim) $rule $fresh $parents $reads $members))
      ((computed $claim $site $proof) (computed (gslt:declared-sequent $readings $claim) $site $proof))
      ((computed $claim $site $proof $parents) (computed (gslt:declared-sequent $readings $claim) $site $proof $parents))
      ($other $other))))
(= (gslt:declared-proof $readings $proof)
   (let ($tag $nodes) (decons-atom $proof)
     (gslt:prepend-field $tag (map-atom $nodes $node (gslt:declared-node $readings $node)))))

(= (gslt:observer-search $language $target $map $readings $suffix)
   (let $choices (gslt:dedup (gslt:port-projections (gslt:interp-judgments $map)))
     (if (== $choices LNil) none
         (case (gslt:inference-program $language $target $choices)
           (((Compiled $_ $_2 $text) (some $readings (str:concat $text $suffix)))
            ($unsupported none))))))

; The native checker verifies the telescope and the proof binding.
; An observer captures every outer formal and supplies scoped arguments
; after that prefix. Distinct local openings require distinct names,
; disjoint from the captured formals, even if a proof ignores one.
(= (gslt:image-openings-disjoint LNil) True)
(= (gslt:image-openings-disjoint (LCons $node $nodes))
   (let $valid (case $node
                (((computed (sequent $_ proof-arguments (arguments $values) $context) $_2 $_3)
                  (let* (($args (gslt:receipt-fields arguments $values))
                         ($scope (gslt:proof-bound-names (gslt:receipt-fields context $context))))
                    (and (== $args (gslt:dedup $args)) (gslt:all-member $args $scope))))
                 ($other True)))
     (if $valid (gslt:image-openings-disjoint $nodes) False)))

; An observer may have several returned derivations. Replay each proposed
; image at the original modes. Keep the first stable proof, including its
; actual computation citations, and leave an unsupported use pending.
(= (gslt:eligible-image $program $project $obligations $expected $profile LNil) none)
(= (gslt:eligible-image $program $project $obligations $expected $profile (LCons $item $rest))
   (case $item
     (((queried $label $status) (status $status))
      ($other
       (if (and (== (get-metatype $item) Expression) (== (car-atom $item) derivation))
         (let $proof (case $project ((none $item) ((some $readings) (gslt:declared-proof $readings $item))))
           (case (gslt:receipt-result (gslt:tuple-list
                   (gslt:run-stage-goal $program (read-judgment $proof (instances scopes computations citations)) $profile)))
             ((((judgment-proof checked ($expected arguments arguments)) $instances $frames $computations)
               (let* (($nodes (gslt:receipt-fields derivation $proof))
                      ($reason (if (apart:rests-on-absence $obligations $instances) absence-image
                                   (if (gslt:image-openings-disjoint $nodes)
                                       (if (apart:stable $obligations $proof $instances $profile)
                                           none apartness-image)
                                       fresh-image))))
                 (if (== $reason none)
                     (ChosenImage $proof $computations)
                     (case (gslt:eligible-image $program $project $obligations $expected $profile $rest)
                       (((ChosenImage $p $c) (ChosenImage $p $c))
                        ($remaining (Unstable $reason (gslt:length $nodes))))))))
              (((judgment-proof incomplete)) (status incomplete))
              (((judgment-proof undecided)) (status undecided))
              ($failed (InvalidImage $failed)))))
         (gslt:eligible-image $program $project $obligations $expected $profile $rest))))))

; A shorter proof may depend on an inequality that the source never
; promised. The family can have larger, uniformly valid proofs even if
; two successive ranks return exactly the same number of answers.
(= (gslt:image-family-open $label $rank LNil) False)
(= (gslt:image-family-open $label $rank (LCons $item $rest))
   (case $item
     (((proofs $label pending (rank $rank) (count $_)) True)
      ($other (gslt:image-family-open $label $rank $rest)))))

(= (gslt:deepen-image $program $search $project $label $profile $obligations $rank $limit $pending)
   (let* (($query (derive (cons-atom $label ()) (proofs $rank)))
          ($rows (gslt:tuple-list (gslt:run-stage-goal $search $query $profile)))
          ($result (gslt:eligible-image $program $project $obligations $label $profile $rows)))
     (case $result
       (((ChosenImage $p $c) (ChosenImage $p $c))
        ($miss
         (if (and (< $rank $limit) (gslt:image-family-open $label $rank $rows))
             (let* (($twice (+ $rank $rank))
                    ($next (if (> $twice $limit) $limit $twice)))
               (gslt:deepen-image $program $search $project $label $profile $obligations $next $limit $pending))
             $pending))))))

(= (gslt:try-image $program $search $project $label $profile $obligations)
   (let* (($head (parse $label))
          ($primary (gslt:tuple-list (gslt:run-stage-goal $search (derive $head) $profile)))
          ($result (gslt:eligible-image $program $project $obligations $head $profile $primary)))
     (case $result
       (((Unstable $reason $rank)
         (gslt:deepen-image $program $search $project $head $profile $obligations
           $rank (gslt:image-rank-limit $profile) (Unresolved $reason)))
        ((status incomplete)
         (gslt:deepen-image $program $search $project $head $profile $obligations
           1 (gslt:image-rank-limit $profile) $result))
        ((status undecided)
         (gslt:deepen-image $program $search $project $head $profile $obligations
           1 (gslt:image-rank-limit $profile) $result))
        ($known $known)))))

(= (gslt:search-image $program $fallback $label $profile $obligations)
   (let $result (gslt:try-image $program $program none $label $profile $obligations)
     (case (Pair $result $fallback)
       (((Pair (ChosenImage $_ $_2) $_3) $result)
        ((Pair $_4 (some $readings $alternative))
         (case (gslt:try-image $program $alternative (some $readings) $label $profile $obligations)
           (((ChosenImage $p $c) (ChosenImage $p $c))
            ((Unresolved $why) (Unresolved $why))
            ($bad $result))))
        ($other $result)))))

(= (gslt:replay-image-observers $program $fallback $table LNil $first $profile) (Ok LNil))
(= (gslt:replay-image-observers $program $fallback $table (LCons (UseDeclaration $site $proof) $rest) $first $profile)
   (case (gslt:replay-image-observers $program $fallback $table $rest $first $profile)
     (((Ok $tail) (Ok (LCons ($site $proof) $tail))) ($bad $bad))))
(= (gslt:replay-image-observers $program $fallback (GuardTable $terms $sites)
       (LCons (ImageObserver $site $label $families $text (ImageTests $ctx $checks $test)) $rest) $first $profile)
   (case (mapping:test $test $site (gslt:list-to-tuple (gslt:scope-name-list 0 (gslt:length $ctx))) $profile)
     (((Ok)
       (case (gslt:search-image $program $fallback $label $profile (Obligations $sites $terms $ctx $checks))
         (((ChosenImage $proof $computations)
           (let $count (gslt:length $families)
             (case (gslt:replay-image-observers $program $fallback (GuardTable $terms $sites)
                       $rest (+ $first $count) $profile)
               (((Ok $proofs)
                 (let $evidence (ImageEvidence (gslt:receipt-fields computations $computations)
                                    (gslt:exact-image-families $first $families))
                   (Ok (LCons ($site (ImageWitness $first $count $proof (gslt:image-test-evidence $test $evidence))) $proofs))))
                ($bad $bad)))))
          ((Unresolved $why) (TransportPending $why $site))
          ((InvalidImage $err) (gslt:bad "the target does not replay the image of the rule" ($site $err)))
          ((status refused) (gslt:bad "the target cannot derive the image of the rule" $site))
          ($other (TransportPending image $site)))))
      ((TransportPending collapsed-apartness $_) (gslt:bad "an image identifies terms required to be apart" $site))
      ($other (TransportPending apartness $site)))))

(= (receipt:images (IndexedPage $_ $text) (ObserverEnv $mode $map $lang $target $ports $targets $profile)
                    $source $reading $rules $families $prefix)
   (case (receipt:plans (ObserverEnv $mode $map $lang $ports $prefix $targets) 0 $source)
     (((Ok $plans)
       (let* (($sites (apart:sites $reading $ports 0 $rules))
              ($table (GuardTable (gslt:language-terms $reading) $sites))
              ($declarations (gslt:image-family-declarations (gslt:image-families $plans)))
              ($operands (str:concat $prefix "Operands"))
              ($observer-text (gslt:image-observer-text $plans))
              ($suffix (if (== $observer-text "") ""
                        (format-args "(mode {} (in $values))\n(infer {} --- ({} $values))\n{}{}"
                          ($operands $operands $operands $declarations $observer-text))))
              ($program (str:concat $text $suffix))
              ($alternative (if (== $suffix "") none (gslt:observer-search $lang $target $map $ports $suffix))))
         (case (gslt:replay-image-observers $program $alternative $table $plans (gslt:length $families) $profile)
           (((Ok $proofs) (Observed $program $proofs))
            ($bad $bad)))))
      ($bad $bad))))

(= (receipt:proof-image (TheoryMapWitnesses (MapSource $map $source $rules $boundary $images)
                                       $target $observer $proofs)
                      $derivation $profile)
   (case (gslt:read-map-derivation $map $source $derivation $profile)
     (((ReadDerivation $reading)
       (case (gslt:bad-in (gslt:interp-ops $map))
         ((none (gslt:check-image-root $target
                  (gslt:compose-source-proof (ProofMap (gslt:for-replay $map $target) $rules $proofs $boundary $images)
                    $reading $profile) $profile))
          ((some (gslt:bad $why $detail)) (gslt:invalid $why $detail)))))
      ($other $other))))

; A receipt for an open claim also records any judgments the steps cite.
(= (receipt:replay-under $program $label $open $claim $profile)
   (case (gslt:run-stage-goal $program (under $open (read-proof $claim)) $profile)
     ((((conditional-proof-reading $expanded) (conditional-proof checked (work $_)))
       (case (gslt:rule-conclusion $expanded)
         (((some $proof) (Ok $proof))
          (none (TransportPending rule-image-dependencies $label)))))
      (((conditional-proof invalid-witness (work $_2)))
       (gslt:bad "the target does not replay the image of the rule" ($label invalid-witness)))
      ($other (TransportPending rule-image $label)))))

(= (receipt:derive-under $program $label $open (prove $type $a $direction $b) $profile)
   (case (gslt:run-stage-goal $program (under $open (prove $type $a $direction $b)) $profile)
     ((($witness (conditional-proof proved (work $work)))
       (receipt:replay-under $program $label $open (prove $type $a $direction $b $witness) $profile))
      (((conditional-proof refused (work $work)))
       (gslt:bad (case $direction
           ((= "the target cannot derive the image of the equation")
            (~> "the target cannot derive one step for the rewrite")
            (~>* "the target cannot derive a path for the rewrite"))) $label))
      ((Error $op $why) (TransportPending rule-image ($label $why)))
      ($other (TransportPending rule-image $label)))))
