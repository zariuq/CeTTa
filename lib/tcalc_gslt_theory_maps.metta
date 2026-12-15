; Interpret source operations by typed target terms. Each source inference
; needs a target derivation of its image with its premises as assumptions.
!(import! &self "tcalc_gslt_transport.metta")
!(import! &self "tcalc_gslt_scoped_proofs.metta")
!(import! &self "tcalc_gslt_equation_images.metta")
!(import! &self "tcalc_gslt_rewrite_images.metta")
!(import! &self "tcalc_gslt_conditional_images.metta")

(= (gslt:map-theory $path $name $library)
   (case (gslt:read-theory-in $path $name $library)
     (((gslt:theory-document $theory $value $blocks)
       (case (gslt:read-presentation $theory $value)
         (((Presentation $language $named) (MapTheory $language $named)) ($bad $bad))))
      ($bad $bad))))

(= (gslt:name-images $domain $codomain LNil) (Ok LNil))
(= (gslt:name-images $domain $codomain (LCons ($from $to) $rest))
   (if (and (gslt:member $from $domain) (gslt:member $to $codomain))
       (case (gslt:name-images $domain $codomain $rest)
         (((Ok $images)
           (if (gslt:is-none (gslt:lookup-type $images $from)) (Ok (LCons ($from $to) $images))
               (gslt:bad "a declaration has two images" $from)))
          ($bad $bad)))
       (gslt:bad "an image needs a source and target declaration" ($from $to))))

(= (gslt:operation-images $parser $source $target LNil $images) (Ok $images))
(= (gslt:operation-images $parser $source $target (LCons ($head $text) $rest) $images)
   (case (gslt:rule-of $head $source)
     (((some (grule $name $sort $params $algebra $repr))
       (if (gslt:is-none (gslt:lookup-type $images $head))
           (let $names (gslt:param-names $params)
             (case (gslt:read-term-template $parser $target $names $text LNil $head)
               (((Ok $body)
                 (let $expanded (gslt:explicit-subst $body)
                   (gslt:operation-images $parser $source $target $rest
                     (LCons ($head (OpTemplate $names $expanded (gslt:render-template $names $expanded))) $images))))
                ($bad $bad))))
           (gslt:bad "a declaration has two images" $head)))
      (none (gslt:bad "an image needs a source operation" $head)))))

(= (gslt:map-formals LNil) LNil)
(= (gslt:map-formals (LCons $param $rest))
   (let (some $type) (gslt:parameter-type $param)
     (LCons ((gslt:param-name $param) $type) (gslt:map-formals $rest))))

(= (gslt:formal-values LNil) LNil)
(= (gslt:formal-values (LCons $name $rest))
   (LCons (fvar $name) (gslt:formal-values $rest)))

(= (gslt:check-operation-images $map $target LNil) ok)
(= (gslt:check-operation-images $map $target (LCons (grule $head $sort $params $algebra $repr) $rest))
   (let* (($context (gslt:edit-context $map (gslt:map-formals $params)))
          ($result (case $algebra (((indexed $ns $ts $r) (gslt:indexed-type $r)) ($plain (tbase $sort)))))
          ($type (gslt:edit-annotation $map $result))
          ($term (gslt:edit-pattern $map 0 (apply $head (gslt:formal-values (gslt:param-names $params)))))
          ($formed (gslt:formed-inference-value $target $context LNil $type $term)))
     (case (gslt:bad-in $formed)
       ((none (gslt:check-operation-images $map $target $rest))
        ((some $bad) (gslt:bad "an operation image has the wrong type" ($head $bad)))))))

(= (gslt:map-port-variables LNil $next) LNil)
(= (gslt:map-port-variables (LCons $type $rest) $next)
   (LCons (fvar (format-args "port{}" ($next))) (gslt:map-port-variables $rest (+ $next 1))))

(= (gslt:map-port-types $map LNil LNil) True)
(= (gslt:map-port-types $map (LCons $a $as) (LCons $b $bs))
   (and (gslt:same-type (gslt:edit-annotation $map $a) $b) (gslt:map-port-types $map $as $bs)))
(= (gslt:map-port-types $map LNil (LCons $b $bs)) False)
(= (gslt:map-port-types $map (LCons $a $as) LNil) False)

; A declaration (J K (ports P ...)) writes one target term per
; receiving argument. port0, port1, ... refer to the full source
; telescope, independent of the current scheduling of inputs.
(= (gslt:port-templates $parser $items $names $label LNil) (Ok LNil))
(= (gslt:port-templates $parser $items $names $label (LCons $text $rest))
   (if (== (get-type $text) String)
       (case (gslt:read-term-template $parser $items $names $text LNil $label)
         (((Ok $body)
           (case (gslt:port-templates $parser $items $names $label $rest)
             (((Ok $tail) (Ok (LCons (gslt:explicit-subst $body) $tail))) ($bad $bad))))
          ($bad $bad)))
       (gslt:bad "a judgment port needs a term template" ($label $text))))

(= (gslt:port-image $parser $items $before $after $from $to $written)
   (case (Pair (gslt:judgment-ports $from $before) (gslt:judgment-ports $to $after))
     (((Pair (some (JudgmentPorts $_ $source $_ $_ $kind))
             (some (JudgmentPorts $_ $target $inputs $outputs $observation)))
       (if (== $written none) (Ok $to)
           (if (and (== $kind ordinary) (== $observation ordinary))
               (let* (($names (gslt:pattern-names-list
                                (gslt:map-port-variables (gslt:port-types $source) 0)))
                      ($slots (gslt:receipt-fields ports $written)))
                 (if (== (gslt:length $slots) (gslt:length (gslt:port-types $target)))
                     (case (gslt:port-templates $parser $items $names $from $slots)
                       (((Ok $templates) (Ok (PortImage $to $names $templates $inputs $outputs)))
                        ($bad $bad)))
                     (gslt:bad "a judgment image needs one term per target port" ($from $to))))
               (gslt:bad "computed judgments must keep their observation ports" $from))))
      ($bad (gslt:bad "an image needs a source and target declaration" ($from $to))))))

(= (gslt:judgment-images $parser $items $before $after LNil $images) (Ok $images))
(= (gslt:judgment-images $parser $items $before $after (LCons $entry $rest) $images)
   (let $parts (case $entry
          ((($from $to) (PortChoice $from $to none))
           (($from $to $ports)
            (if (and (== (get-metatype $ports) Expression) (not (== $ports ())))
                (if (== (car-atom $ports) ports) (PortChoice $from $to $ports)
                    (gslt:bad "expected ports in a judgment image" $entry))
                (gslt:bad "expected ports in a judgment image" $entry)))
           ($bad (gslt:bad "expected a judgment image" $bad))))
     (case $parts
       (((PortChoice $name $target $written)
         (if (gslt:is-none (gslt:lookup-type $images $name))
             (case (gslt:port-image $parser $items $before $after $name $target $written)
               (((Ok $image) (gslt:judgment-images $parser $items $before $after $rest
                               (LCons ($name $image) $images)))
                ($bad $bad)))
             (gslt:bad "a declaration has two images" $name)))
        ($bad $bad)))))

(= (gslt:port-context $map LNil LNil) LNil)
(= (gslt:port-context $map (LCons $n $ns) (LCons $t $ts))
   (LCons ($n (gslt:edit-annotation $map $t)) (gslt:port-context $map $ns $ts)))

(= (gslt:check-judgment-images $map $language $target LNil) ok)
(= (gslt:check-judgment-images $map $language $target
     (LCons (djudgment $j (PortTelescope $names $types) $n $obs) $rest))
   (let* (($image (gslt:judgment-image $map $j))
          ($head (gslt:judgment-target $image))
          ($arguments (gslt:map-port-variables $types 0))
          ($source (gslt:port-instance (PortTelescope $names $types) $arguments)))
     (case $image
       (((PortImage $label $variables $fields $in $out)
         (let* (($context (gslt:port-context $map $variables $source))
                ($formed (gslt:write-judgment-call $language $target $context LNil True
                           (judgment $label $fields))))
           (case (gslt:bad-in $formed)
             ((none (gslt:check-judgment-images $map $language $target $rest))
              ((some $bad) (gslt:bad "a judgment image has an ill-typed argument" ($j $bad)))))))
        ($named
         (case (gslt:judgment-ports $head $target)
           (((some (JudgmentPorts $label $telescope $in $out $reading))
             (if (and (or (== $obs ordinary) (== $obs $reading))
                      (gslt:map-port-types $map $source (gslt:port-instance $telescope $arguments)))
                 (gslt:check-judgment-images $map $language $target $rest)
                 (gslt:bad "a judgment image needs its declared computation or matching port types" ($j $head))))
            (none (gslt:bad "a judgment needs a target declaration" $j)))))))))

; Open a schematic target proof under the mapped inference's formals and
; ordered premises. This observer is separate from the target presentation.
(= (gslt:image-fresh LNil $goal) $goal)
(= (gslt:image-fresh (LCons ($name $sort) $context) $goal)
   (format-args "(fresh (${} {}) {})" ($name (gslt:transform-type $sort) (gslt:image-fresh $context $goal))))

; Each leaf is an ordered premise. The frame carries its local binders and
; the hypotheses in scope at that leaf, weakened past later binders.
(= (gslt:premise-frames $formals $scope $hypotheses LNil) LNil)
(= (gslt:premise-frames $formals $scope $hypotheses (LCons $p $rest))
   (let $tail (gslt:premise-frames $formals $scope $hypotheses $rest)
     (case $p
       (((opening $hint $type $body)
         (let* (($used (gslt:append $formals (gslt:opening-names $scope)))
                ($name (gslt:transform-name (some $hint) $used))
                ($under (LCons (Opening $name $type) $scope))
                ($weakened (gslt:edit-judgment-premises (ShiftIndices 1) $hypotheses)))
           (gslt:append (gslt:premise-frames $formals $under $weakened $body) $tail)))
        ((assuming $fact $body)
         (gslt:append (gslt:premise-frames $formals $scope (LCons $fact $hypotheses) $body) $tail))
        ((proving "/=" $a $b $lhs $rhs) $tail)
        ($leaf (LCons (PremiseFrame $scope $hypotheses $leaf) $tail))))))

; A map may identify some terms. Structural comparisons consume no
; citation. Check exactly the pairs required by the rule, both on its
; formal names and at every use of its image. Keep the local binders
; fixed when comparing a pair under a fresh premise.
(= (gslt:image-apartness LNil) LNil)
(= (gslt:image-apartness (LCons $p $ps))
   (let $tail (gslt:image-apartness $ps)
     (case $p
       (((opening $hint $type $body)
         (let $checks (gslt:image-apartness $body)
           (if (== $checks LNil) $tail (LCons (opening $hint $type $checks) $tail))))
        ((assuming $fact $body) (gslt:append (gslt:image-apartness $body) $tail))
        ((proving "/=" $a $b $lhs $rhs) (LCons $p $tail))
        ($other $tail)))))

(= (gslt:image-test $context $checks)
   (if (== $checks LNil) none
       (let* (($conditions (gslt:transform-join $checks))
              ($args (gslt:image-parameters (gslt:inference-names $context)))
              ($goal (gslt:image-call "distinctValues" $args))
              ($program (format-args "(native-binder lam)\n(mode distinctValues {})\n(infer Check {} --- {})\n(mode distinctFormals (in))\n(infer Formal {} --- (distinctFormals))\n"
                ((gslt:image-call "in" $args) $conditions $goal (gslt:image-fresh $context $goal)))))
         (ImageTest $program))))

; A check owns its fresh names. Opening them in the image rule itself
; would give the resulting proof function spurious extra arguments.
(= (gslt:image-test-status none $profile) (status answered))
(= (gslt:image-test-status (ImageTest $program) $profile)
   (gslt:image-proof-reading (gslt:tuple-list (gslt:run-stage-goal $program (query distinctFormals) $profile))))

(= (gslt:image-test-evidence none $evidence) $evidence)
(= (gslt:image-test-evidence (ImageTest $program) $evidence) (ConditionalImage $program $evidence))

(= (gslt:checked-image $proofs $site $args $profile)
   (case (gslt:lookup-type $proofs $site)
     (((some (ImageWitness $family $count $proof (ConditionalImage $program $evidence)))
       (let* (($goal (cons-atom query (cons-atom distinctValues $args)))
              ($trace (gslt:run-stage-goal $program $goal $profile)))
         (case (gslt:image-proof-reading (gslt:tuple-list $trace))
           (((status answered) (some (ImageWitness $family $count $proof $evidence)))
            ((status refused) (gslt:bad "an image identifies terms required to be apart" $site))
            ($other (TransportPending apartness $site))))))
      ($other $other))))

(= (gslt:image-parameters LNil) LNil)
(= (gslt:image-parameters (LCons $name $rest))
   (LCons (token (format-args "${}" ($name))) (gslt:image-parameters $rest)))

(= (gslt:image-call $name $arguments) (gslt:transform-text (form (LCons (token $name) $arguments))))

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

(= (gslt:parameter-bindings LNil $index) LNil)
(= (gslt:parameter-bindings (LCons ($name $sort) $rest) $index)
   (LCons ((format-args "${}" ($name)) (format-args "@{}" ($index)))
          (gslt:parameter-bindings $rest (+ $index 1))))

(= (gslt:parameter-term $bindings (token $word))
   (token (gslt:get-or (gslt:lookup-type $bindings $word) $word)))
(= (gslt:parameter-term $bindings (form $children))
   (form (gslt:parameter-terms $bindings $children)))
(= (gslt:parameter-terms $bindings LNil) LNil)
(= (gslt:parameter-terms $bindings (LCons $term $rest))
   (LCons (gslt:parameter-term $bindings $term) (gslt:parameter-terms $bindings $rest)))

(= (gslt:parameter-telescope LNil $index) "")
(= (gslt:parameter-telescope (LCons ($name $sort) $rest) $index)
   (format-args "(binding @{} {}) {}"
     ($index (gslt:transform-type $sort) (gslt:parameter-telescope $rest (+ $index 1)))))

(= (gslt:parameter-hypotheses LNil) "")
(= (gslt:parameter-hypotheses (LCons $term $rest))
   (format-args "(given {}) {}" ((gslt:transform-text $term) (gslt:parameter-hypotheses $rest))))

(= (gslt:image-parameter $language $readings $context $scope $hypotheses $family $claim)
   (let $conditions (gslt:read-judgment-premises unique $language $readings $context $scope (gslt:reverse $hypotheses))
     (case (gslt:bad-in ($claim $conditions))
       ((none
         (let* (($fields (gslt:append $context (gslt:opening-declarations (gslt:reverse $scope))))
                ($names (gslt:parameter-bindings $fields 0))
                ($actual (gslt:image-parameters (gslt:inference-names $context)))
                ($declaration (format-args "(parameter {} {} (context {}{}) {})\n"
                    ($family (gslt:length $context) (gslt:parameter-telescope $fields 0)
                     (gslt:parameter-hypotheses (gslt:parameter-terms $names $conditions))
                     (gslt:transform-text (gslt:parameter-term $names $claim))))))
           (OpenPremise (gslt:image-call $family $actual) (ProofParameter $family $declaration) "")))
        ((some $bad) $bad)))))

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
                ($equation (format-args "(= {} {})"
                             ((gslt:image-call "arguments" $ports) (gslt:image-call "arguments" $args))))
                ($cap (gslt:image-call $capability $params))
                ($text (format-args "(mode {} (in) {})\n(infer {} {} {} {} {} --- {})\n"
                        ($capability (gslt:image-call "out" $params) $use $cap $equation $need
                         (gslt:inference-text $requirements) (gslt:image-call $head $ports)))))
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

(= (gslt:image-observers $mode $map $language $readings $prefix $next LNil) (Ok LNil))
(= (gslt:image-observers $mode $map $language $readings $prefix $next (LCons $rule $rest))
   (let* (((dinference $site $context $premises $conclusion) (gslt:edit-declaration $map $rule))
          ($label (format-args "{}{}" ($prefix $next)))
          ($operands (str:concat $prefix "Operands"))
          ($frames (gslt:premise-frames (gslt:inference-names $context) LNil LNil $premises))
          ($checks (gslt:read-judgment-premises unique $language $readings $context LNil (gslt:image-apartness $premises)))
          ($claim (gslt:write-judgment-call $language $readings $context LNil True $conclusion)))
     (case (gslt:bad-in ($claim $checks))
       ((none
         (case (gslt:image-assumptions $mode $language $readings $context $operands $label 0 $frames (gslt:transform-text $claim))
           (((WithPremises $open $families $support)
             (let* (($test (gslt:image-test $context $checks))
                    ($body (gslt:image-fresh $context $open))
                    ($text (format-args "{}(mode {} (in))\n(infer {} {} --- ({}))\n" ($support $label $label $body $label))))
               (case (gslt:image-observers $mode $map $language $readings $prefix (+ $next 1) $rest)
                 (((Ok $tail) (Ok (LCons (ImageObserver $site $label $families $text $test) $tail)))
                  ($bad $bad)))))
            ((TransportPending $phase $premise) (TransportPending $phase $site))
            ($bad $bad))))
        ((some $bad) $bad)))))

(= (gslt:image-families LNil) LNil)
(= (gslt:image-families (LCons (ImageObserver $site $label $families $text $test) $rest))
   (gslt:append $families (gslt:image-families $rest)))

(= (gslt:image-family-declarations LNil) "")
(= (gslt:image-family-declarations (LCons (ProofParameter $family $declaration) $rest))
   (str:concat $declaration (gslt:image-family-declarations $rest)))
(= (gslt:image-family-declarations (LCons ($label $head) $rest))
   (format-args "(family {} {})\n{}" ($label $head (gslt:image-family-declarations $rest))))

(= (gslt:image-observer-text LNil) "")
(= (gslt:image-observer-text (LCons (ImageObserver $site $label $families $text $test) $rest))
   (str:concat $text (gslt:image-observer-text $rest)))

(= (gslt:exact-image-families $first LNil) LNil)
(= (gslt:exact-image-families $first (LCons (ProofParameter $family $declaration) $rest))
   (gslt:exact-image-families (+ $first 1) $rest))
(= (gslt:exact-image-families $first (LCons ($name $mode) $rest))
   (let $tail (gslt:exact-image-families (+ $first 1) $rest)
     (if (== $mode "(prove)") (LCons $first $tail) $tail)))

(= (gslt:image-proof-reading LNil) none)
(= (gslt:image-proof-reading (LCons $item $rest))
   (case $item
     (((queried $label $status) (status $status))
      ($other (if (== (get-metatype $item) Expression)
                  (if (== (car-atom $item) derivation) (some $item) (gslt:image-proof-reading $rest))
                  (gslt:image-proof-reading $rest))))))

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
     (((some (JudgmentPorts $_ (PortTelescope LNil $_) $ins $outs $_))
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
         (cons-atom $tag (map-atom $facts $p (gslt:declared-fact $readings $p))))))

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
     (cons-atom $tag (map-atom $nodes $node (gslt:declared-node $readings $node)))))

(= (gslt:observer-search $language $target $map $readings $suffix)
   (let $choices (gslt:dedup (gslt:port-projections (gslt:interp-judgments $map)))
     (if (== $choices LNil) none
         (case (gslt:transform-theory-observing $language $target $choices)
           (((Compiled $_ $_ $text) (some $readings (str:concat $text $suffix)))
            ($unsupported none))))))

(= (gslt:observer-proof $program $label $profile)
   (gslt:image-proof-reading
     (gslt:tuple-list (gslt:run-stage-goal $program (derive (parse $label)) $profile))))
(= (gslt:find-image $program $fallback $label $profile)
   (let $result (gslt:observer-proof $program $label $profile)
     (case (Pair $result $fallback)
       (((Pair (some $proof) $_) $result)
        ((Pair $_ (some $readings $alternative))
         (case (gslt:observer-proof $alternative $label $profile)
           (((some $proof) (some (gslt:declared-proof $readings $proof))) ($other $result))))
        ($other $result)))))

(= (gslt:replay-image-observers $program $fallback LNil $first $profile) (Ok LNil))
(= (gslt:replay-image-observers $program $fallback (LCons (ImageObserver $site $label $families $text $test) $rest) $first $profile)
   (case (gslt:image-test-status $test $profile)
     (((status answered) (gslt:replay-image-observer $program $fallback $site $label $families $test $rest $first $profile))
      ((status refused) (gslt:bad "an image identifies terms required to be apart" $site))
      ($other (TransportPending apartness $site)))))

(= (gslt:replay-image-observer $program $fallback $site $label $families $test $rest $first $profile)
   (let $result (gslt:find-image $program $fallback $label $profile)
     (case $result
       (((some $proof)
         (case (gslt:receipt-result (gslt:tuple-list
                 (gslt:run-stage-goal $program (read-judgment $proof (instances scopes computations citations)) $profile)))
           ((((judgment-proof checked $root) $instances $frames $computations)
             (let $count (gslt:length $families)
               (case (gslt:replay-image-observers $program $fallback $rest (+ $first $count) $profile)
                 (((Ok $proofs)
                   (let $evidence (ImageEvidence (gslt:receipt-fields computations $computations)
                                      (gslt:exact-image-families $first $families))
                     (Ok (LCons ($site (ImageWitness $first $count $proof (gslt:image-test-evidence $test $evidence))) $proofs))))
                  ($bad $bad)))))
            (((judgment-proof incomplete)) (TransportPending image $site))
            (((judgment-proof undecided)) (TransportPending image $site))
            ($other (gslt:bad "the target does not replay the image of the rule" ($site $other))))))
        ((status refused) (gslt:bad "the target cannot derive the image of the rule" $site))
        ($other (TransportPending image $site))))))

(= (gslt:judgment-port-names LNil) (LCons (builtin prove) LNil))
(= (gslt:judgment-port-names (LCons (JudgmentPorts $name $types $inputs $outputs $observation) $rest))
   (LCons $name (gslt:judgment-port-names $rest)))

(= (gslt:context-judgment-names $map LNil) LNil)
(= (gslt:context-judgment-names $map (LCons $name $rest))
   (LCons (if (== $name (builtin prove)) $name (gslt:judgment-image $map $name))
          (gslt:context-judgment-names $map $rest)))

(= (gslt:derive-map-images $mode $map $source-program $source-language $before $language $target $readings $profile)
   (let* (((gvalue $items $exports $origins $collections $bare) $target)
          ((JudgmentPresentation $source-modes $source-rules $source-families) (gslt:judgment-presentation $before))
          ((JudgmentPresentation $modes $inferences $families) (gslt:judgment-presentation $items))
          ($source-readings (gslt:read-judgment-ports LNil (gslt:declaration-bodies $source-modes)))
          ((JudgmentClauses $structural $source-formations $ordinary $guarded)
            (gslt:judgment-clauses $source-language $source-readings $before $source-rules))
          ($source (gslt:declaration-bodies (gslt:append $ordinary $guarded)))
          ($used (gslt:append $families
                   (gslt:append (gslt:transform-rule-names $items) (gslt:judgment-names (gslt:declaration-bodies $modes)))))
          ($prefix (gslt:unused-rule-prefix "Image" $used))
          ($observers (gslt:image-observers $mode $map $language $readings $prefix 0 $source)))
     (case $observers
       (((Ok $plans)
         (case (gslt:transform-theory $language $target)
           (((Compiled $rules $frames $text)
             (let* (((JudgmentClauses $target-lang $target-forms $target-rules $target-laws)
                      (gslt:judgment-clauses $language $readings $items $inferences))
                    ($first (+ (gslt:length $target-rules) (gslt:length $target-laws)))
                    ($declarations (gslt:image-family-declarations (gslt:image-families $plans)))
                    ($operands (str:concat $prefix "Operands"))
                    ($suffix (format-args "(mode {} (in $values))\n(infer {} --- ({} $values))\n{}{}"
                              ($operands $operands $operands
                               $declarations (gslt:image-observer-text $plans))))
                    ($program (str:concat $text $suffix))
                    ($fallback (gslt:observer-search $language $target $map $readings $suffix)))
               (case (gslt:equation-images $mode $map $structural $language $text $prefix $profile)
                 (((Ok $laws)
                   (case (gslt:rewrite-images $mode $map $source-language $language $text $prefix $profile)
                     (((Ok $rewrites)
                       (case (gslt:replay-image-observers $program $fallback $plans (gslt:length $families) $profile)
                         (((Ok $proofs)
                           (let* (($computations (ComputationImages $laws (gslt:interp-judgments $map)
                                      (gslt:computation-modes $source-readings 0 (gslt:length $source))
                                      (gslt:computation-modes $readings 0 $first) (RewriteImages $mode $rewrites)))
                                  ($contexts (ContextImages
                                    (gslt:extend-proof-positions
                                      (Positions (gslt:context-judgment-names $map (gslt:judgment-port-names $source-readings))
                                                 (gslt:judgment-port-names $readings))
                                      (LCons (builtin prove) LNil))
                                    (Positions (gslt:context-judgment-names $map $source-families) $families) $prefix))
                                  ($boundary (ScopeBoundary (gslt:length $families) $first $contexts)))
                             (TheoryMapWitnesses (MapSource $map $source-program $source $boundary $computations) $text $program $proofs)))
                          ($bad $bad))))
                      ($bad $bad))))
                  ($bad $bad)))))
            ($bad $bad))))
        ($bad $bad)))))

(= (gslt:check-map-interpretation $mode $map (MapTheory $source $original)
                                 (MapTheory $target $value) $readings $profile)
   (let (gvalue $before $e $o $b $d) $original
     (case (gslt:transform-theory $source $original)
       (((Compiled $rules $frames $text)
         (gslt:form-map-images $mode $map $source $text $before $target $value $readings $profile))
        ($bad $bad)))))

; A declaration observing a single reduction requires single reductions
; even when the caller only asks to transport reachability. Each source
; position in an operation context must still have a receiving position.
(= (gslt:step-observed LNil) False)
(= (gslt:step-observed (LCons (djudgment $_ $_ $_ $kind) $rest))
   (or (== $kind "~>") (gslt:step-observed $rest)))

(= (gslt:form-map-images $mode $map $source $text $before $target $value $readings $profile)
   (let $declared (gslt:declaration-bodies (gslt:declarations-of-kind judgment $before))
     (case (gslt:check-operation-images $map $target (gslt:language-terms $source))
       ((ok
         (case (gslt:check-judgment-images $map $target $readings $declared)
           ((ok (gslt:derive-map-images (if (gslt:step-observed $declared) steps $mode)
                 $map $text $source $before $target $value $readings $profile))
            ($bad $bad))))
        ($bad $bad)))))

(= (gslt:read-interpretation (MapTheory $source (gvalue $before $e $o $b $d))
                            (MapTheory $target (gvalue $after $e2 $o2 $b2 $d2))
                            (interpret $sorts $operators $judgments))
   (let* ((($sort-tag $sort-pairs) (decons-atom $sorts))
          (($op-tag $operator-pairs) (decons-atom $operators))
          (($judgment-tag $judgment-pairs) (decons-atom $judgments))
          ($places (gslt:read-judgment-ports LNil
                     (gslt:declaration-bodies (gslt:declarations-of-kind judgment $before))))
          ($readings (gslt:read-judgment-ports LNil
                       (gslt:declaration-bodies (gslt:declarations-of-kind judgment $after))))
          ($sort-images (gslt:name-images (gslt:language-types $source) (gslt:language-types $target) (gslt:tuple-list $sort-pairs))))
     (case $sort-images
       (((Ok $s)
         (if (and (== ($sort-tag $op-tag $judgment-tag) (sorts operators judgments))
                  (gslt:all-member (gslt:map-sort-names $s (gslt:language-types $source)) (gslt:language-types $target)))
             (case (gslt:pattern-reader)
               (((gslt:reader $parser)
                 (let* (($result (gslt:operation-images $parser (gslt:language-terms $source) $after
                                   (gslt:tuple-list $operator-pairs) LNil))
                        ($ports (gslt:judgment-images $parser $after $places $readings
                                  (gslt:tuple-list $judgment-pairs) LNil))
                        ($closed (langdef:close-authored-parser $parser)))
                   (case (Pair $result $ports)
                     (((Pair (Ok $ops) (Ok $j)) (Ok (gslt:interp-syntax $s $ops $j) $readings))
                      ((Pair (Ok $_) $bad) $bad)
                      ((Pair $bad $_) $bad)))))
                ($bad $bad)))
             (gslt:bad "the interpretation needs a target for each source sort" $sorts)))
        ($bad $bad)))))

(= (gslt:map-sort-names $map LNil) LNil)
(= (gslt:map-sort-names $map (LCons $sort $rest))
   (LCons (gslt:get-or (gslt:lookup-type $map $sort) $sort) (gslt:map-sort-names $map $rest)))

(= (gslt:check-transform-map $from $to $library $written $profile)
   (gslt:check-transform-map-in steps $from $to $library $written $profile))
(= (gslt:check-transform-path-map $from $to $library $written $profile)
   (gslt:check-transform-map-in paths $from $to $library $written $profile))

(= (gslt:check-transform-map-in $mode ($from-file $from) ($to-file $to) $library $written $profile)
   (let* (($source (gslt:map-theory $from-file $from $library)) ($target (gslt:map-theory $to-file $to $library))
          ($result (case (Pair $source $target)
            (((Pair (MapTheory $a $av) (MapTheory $b $bv))
              (case (gslt:read-interpretation $source $target $written)
                (((Ok $map $readings) (gslt:check-map-interpretation $mode $map $source $target $readings $profile))
                 ($bad $bad))))
             ((Pair (gslt:refused $reason $detail) $other) (gslt:refused $reason $detail))
             ((Pair $first $bad) $bad)))))
     (case $result (((gslt:bad $reason $detail) (gslt:refused $reason $detail)) ($other $other)))))

; Abstract the fresh formals of a witnessed inference. Existing bound indices
; retain their meaning. Transform applies the resulting abstraction to closed
; arguments, using its ordinary capture-avoiding substitution.
(= (gslt:proof-formals $first $count $depth)
   (if (> $count 0)
       (LCons ((parse (format-args "@{}" ($first))) (parse (format-args "^{}" ((+ $depth (- $count 1))))))
         (gslt:proof-formals (+ $first 1) (- $count 1) $depth))
       LNil))

(= (gslt:abstract-proof $first $count $depth $term)
   (case (gslt:binder-form $term)
     (((some (Binder $head $label $body))
       (cons-atom $head (cons-atom (gslt:abstract-proof $first $count (+ $depth 1) $body) ())))
      (none (if (and (== (get-metatype $term) Expression) (not (== $term ())))
                (map-atom $term $part (gslt:abstract-proof $first $count $depth $part))
                (case (gslt:evidence-index $term)
                  (((some $idx)
                    (if (< $idx $depth) $term (gslt:bound-index-atom (+ $idx $count))))
                   (none (gslt:get-or (gslt:lookup-type (gslt:proof-formals $first $count $depth) $term) $term)))))))))

(= (gslt:proof-lambdas $body $count)
   (if (== $count 0) $body (gslt:proof-lambdas (lam $body) (- $count 1))))

(= (gslt:max-nat $a $b) (if (> $a $b) $a $b))

(= (gslt:free-index-depth-list LNil $depth) 0)
(= (gslt:free-index-depth-list (LCons $item $rest) $depth)
   (gslt:max-nat (gslt:free-index-depth $item $depth)
     (gslt:free-index-depth-list $rest $depth)))

(= (gslt:free-index-depth $term $depth)
   (case (gslt:binder-form $term)
     (((some (Binder $head $label $body)) (gslt:free-index-depth $body (+ $depth 1)))
      (none
       (if (and (== (get-metatype $term) Expression) (not (== $term ())))
           (gslt:free-index-depth-list (gslt:tuple-list $term) $depth)
           (case (gslt:evidence-index $term)
             (((some $idx) (if (< $idx $depth) 0 (+ (- $idx $depth) 1)))
              (none 0))))))))

(= (gslt:strip-proof-lambdas $term $count)
   (if (== $count 0) (Ok $term)
       (case $term
         (((lam $inner) (gslt:strip-proof-lambdas $inner (- $count 1)))
          ($other (gslt:bad "expected outer proof binder" ($count $term)))))))

(= (gslt:evaluate-proof-application $body $function $args $profile)
   (let* (($apply (cons-atom @apply (cons-atom $function $args)))
          ($outer (gslt:free-index-depth $apply 0))
          ($closed (gslt:proof-lambdas $apply $outer))
          ($program (format-args "(native-binder lam)\n(mode instantiate (in) (out $proof))\n(infer Substitute --- (instantiate {}))\n"
                      ((repr $closed))))
          ($trace (gslt:run-stage-goal $program (query instantiate) $profile)))
     (case (gslt:tuple-list $trace)
       (((LCons (answer instantiate (arguments $value) $evidence) $rest)
         (gslt:strip-proof-lambdas $value $outer))
        ((LCons (queried instantiate incomplete) $rest) (TransportPending image-substitution $body))
        ($other (gslt:bad "the image arguments need a closed substitution" $trace))))))

(= (gslt:apply-proof-image $body $first $count $args $profile)
   (if (== (size-atom $args) $count)
       (if (== $count 0) (Ok $body)
           (gslt:evaluate-proof-application $body (gslt:proof-lambdas (gslt:abstract-proof $first $count 0 $body) $count)
             $args $profile))
       (gslt:bad "the image needs one argument per formal" ($count $args))))

(= (gslt:proof-sequent (assumption $sequent $slot)) $sequent)
(= (gslt:proof-sequent (inference $sequent $site $fresh $parents $reads $members)) $sequent)
(= (gslt:proof-sequent (computed $sequent $site $claim)) $sequent)
(= (gslt:proof-sequent (computed $sequent $site $claim $parents)) $sequent)
(= (gslt:proof-context (sequent $mode $input $output $context)) $context)
(= (gslt:proof-context (sequent $mode $arguments $context)) $context)
(= (gslt:proof-without-assumptions (sequent $mode $input $output $context)) (sequent $mode $input $output (context)))
(= (gslt:proof-without-assumptions (sequent $mode $arguments $context)) (sequent $mode $arguments (context)))

(= (gslt:image-citations $positions LNil) LNil)
(= (gslt:image-citations $positions (LCons $local $rest))
   (LCons (gslt:get-or (gslt:nth $positions (- $local 1)) (gslt:bad "the image cites no earlier inference" $local))
          (gslt:image-citations $positions $rest)))

(= (gslt:hypothesis-family (hypothesis $family $mode $input $output)) $family)
(= (gslt:hypothesis-family (hypothesis $family $mode $arguments)) $family)

(= (gslt:premise-citation $first $sequent $slot $board $parents)
   (let* (((some $fact) (gslt:nth (gslt:receipt-fields context (gslt:proof-context $sequent)) (- $slot 1)))
          ($port (- (gslt:hypothesis-family $fact) $first))
          ($closed (gslt:proof-without-assumptions $sequent)))
     (case (gslt:nth $parents $port)
       (((some $parent)
         (case (gslt:nth $board (- $parent 1))
           (((some $node)
             (if (== (gslt:proof-sequent $node) $closed) $parent
                 (gslt:bad "the image needs a proof of this premise" ($port $closed))))
            (none (gslt:bad "the supplied premise cites no earlier proof" $parent)))))
        (none (gslt:bad "the image cites a hypothesis outside its premise ports" $fact))))))

(= (gslt:earlier-citations $count LNil) True)
(= (gslt:earlier-citations $count (LCons $index $rest))
   (and (and (> $index 0) (<= $index $count)) (gslt:earlier-citations $count $rest)))

(= (gslt:insert-image $board $first $premises $context $positions LNil) (Ok $board $positions))
(= (gslt:insert-image $board $first $premises $context $positions (LCons $node $rest))
   (let* (($sequent (gslt:proof-sequent $node)) ($closed (gslt:proof-without-assumptions $sequent)))
     (if (== (gslt:proof-context $sequent) $context)
         (case $node
           (((assumption $claim $slot)
             (let $citation (gslt:premise-citation $first $claim $slot $board $premises)
               (gslt:insert-image $board $first $premises $context (gslt:append $positions (LCons $citation LNil)) $rest)))
            ((inference $claim $site (fresh $opening 0) $parents $reads $members)
             (if (and (== (gslt:receipt-fields reads $reads) LNil) (== (gslt:receipt-fields members $members) LNil))
                 (let* (($actual (gslt:image-citations $positions (gslt:receipt-fields parents $parents)))
                        ($image (inference $closed $site (fresh 0 0)
                                  (cons-atom parents (gslt:list-to-tuple $actual)) (reads) (members)))
                        ($extended (gslt:append $board (LCons $image LNil))))
                   (gslt:insert-image $extended $first $premises $context
                     (gslt:append $positions (LCons (gslt:length $extended) LNil)) $rest))
                 (TransportPending image-reads $node)))
            ($other (TransportPending scoped-image $other))))
         (TransportPending scoped-image $sequent))))

(= (gslt:extend-transform-image $proofs $site $args $initial $citations $profile)
   (case (gslt:checked-image $proofs $site $args $profile)
     (((some (ImageWitness $family $premises $proof (ImageEvidence $computations $proof-families)))
       (let* ((($tag $nodes) (decons-atom $proof))
              ((LCons (inference $probe $rule (fresh $first $count) (parents $root) (reads) (members)) $open)
                (gslt:reverse (gslt:tuple-list $nodes)))
              ($body (gslt:list-to-tuple (gslt:reverse $open)))
              ($instance (gslt:apply-proof-image $body $first $count $args $profile)))
         (if (== $proof-families LNil)
           (case $instance
           (((Ok $steps)
             (let* (($local (gslt:tuple-list $steps))
                    ((some $end) (gslt:nth $local (- $root 1)))
                    ($context (gslt:proof-context (gslt:proof-sequent $end)))
                    ($inserted (if (and (== (gslt:length $citations) $premises)
                                        (gslt:earlier-citations (gslt:length $initial) $citations))
                                   (gslt:insert-image $initial $family $citations $context LNil $local)
                                   (gslt:bad "an image premise needs an earlier target proof" $citations))))
               (case $inserted
                 (((Ok $new $positions)
                   (case (gslt:bad-in ($new $positions))
                     ((none (let (some $position) (gslt:nth $positions (- $root 1)) (ProofAt $new $position)))
                      ((some $bad) $bad))))
                  ($bad $bad)))))
            ($other $other)))
           (TransportPending scoped-image $site))))
      (none (gslt:bad "the map has no such witnessed inference" $site))
      ($other $other))))

(= (gslt:check-receiving-proof $target $image $profile)
   (case (gslt:receipt-result (gslt:tuple-list (gslt:run-stage-goal $target (read-judgment $image) $profile)))
     ((((judgment-proof checked $claim)) (Transported $image))
      (((judgment-proof incomplete)) (TransportPending target $image))
      (((judgment-proof undecided)) (TransportPending target $image))
      ($other (case (gslt:receipt-body-pending $other)
                 (((some $name) (TransportPending scoped-proof-body $name))
                  (none (gslt:refused "the target does not replay the image instance" $other))))))))

(= (gslt:image-receipt $result)
   (case $result
     (((ProofAt $nodes $position)
       (Ok (cons-atom derivation (gslt:list-to-tuple (gslt:take $position $nodes)))))
      ((ProofWithBodies $definitions $nodes $position)
       (let $proof (cons-atom derivation (gslt:list-to-tuple (gslt:take $position $nodes)))
         (Ok (gslt:receipt-with-bodies $definitions $proof))))
      ((gslt:bad $why $detail) (gslt:refused $why $detail))
      ($other $other))))

(= (gslt:check-image-root $target $result $profile)
   (case (gslt:image-receipt $result)
     (((Ok $proof) (gslt:check-receiving-proof $target $proof $profile))
      ($other $other))))

; Append a witnessed rule instance to a derivation. A premise position may
; cite an existing proof more than once. Replay uses the original target.
(= (gslt:instantiate-transform-image (TheoryMapWitnesses $map $target $observer $proofs)
                                      $site $args $board $parents $profile)
   (let ($tag $nodes) (decons-atom $board)
     (gslt:check-image-root $target (gslt:extend-transform-image $proofs $site $args
          (gslt:tuple-list $nodes) (gslt:tuple-list $parents) $profile) $profile)))

(= (gslt:template-variables $count)
   (if (> $count 0) (LCons (bvar (- $count 1)) (gslt:template-variables (- $count 1))) LNil))

; Operators and judgment arguments use the same lexical abstraction.
; Instantiation is an ordinary application in Transform.
(= (gslt:render-template $formals $body)
   (let* (($count (gslt:length $formals))
          ($open (gslt:instantiate-data $formals (gslt:template-variables $count) $body))
          ($template (gslt:transform-telescope object right LNil LNil (gslt:replicate $count none LNil) $open)))
     (case (gslt:bad-in $template)
       ((none (DerivedTemplate $count (parse (gslt:transform-text $template))))
        ((some $bad) $bad)))))

(= (gslt:render-field-list $names $args LNil) LNil)
(= (gslt:render-field-list $names $args (LCons $body $rest))
   (let $value (case (gslt:render-template $names $body)
          (((DerivedTemplate $n $function)
            (if (== $n 0) $function (cons-atom @apply (cons-atom $function (gslt:list-to-tuple $args)))))
           ($bad $bad)))
     (LCons $value (gslt:render-field-list $names $args $rest))))

(= (gslt:render-image-fields $image $args)
   (case $image
     (((PortImage $target $names $fields $_ $_)
       (if (== (gslt:length $names) (gslt:length $args))
           (gslt:render-field-list $names $args $fields)
           (LCons (gslt:bad "an argument image needs the complete source telescope" $target) LNil)))
      ($plain $args))))

(= (gslt:map-instance-arguments $syntax $bindings LNil) (Ok LNil))
(= (gslt:map-instance-arguments $syntax $bindings (LCons $name $rest))
   (case (gslt:lookup-type $bindings $name)
     (((some $term)
       (case (gslt:map-instance-arguments $syntax $bindings $rest)
         (((Ok $args) (Ok (LCons (gslt:stage-image $syntax $term LNil 0 False) $args))) ($bad $bad))))
      (none (TransportPending source-binding $name)))))

(= (gslt:map-source-inferences $syntax $rules $proofs $nodes $instances $next $positions $board $root $profile)
   (case (Pair $nodes $instances)
     (((Pair LNil LNil) (ProofAt $board $root))
      ((Pair (LCons (inference $sequent $rule (fresh $first 0) $parents (reads) (members)) $rest)
             (LCons (instance $pos $site $bindings) $more))
       (gslt:map-source-inference $syntax $rules $proofs ($sequent (gslt:site-index $rule) $parents) ($pos $site $bindings)
         $rest $more $next $positions $board $profile))
      ($other (TransportPending source-premise $next)))))

(= (gslt:map-source-inference $syntax $rules $proofs ($sequent $rule $parents) ($pos $site $bindings)
                              $nodes $instances $next $positions $board $profile)
   (if (and (and (== $pos $next) (== $site $rule)) (== (gslt:proof-context $sequent) (context)))
       (case (gslt:nth $rules $rule)
         (((some (dinference $name $context $premises $conclusion))
           (case (gslt:map-instance-arguments $syntax (gslt:tuple-list $bindings) (gslt:inference-names $context))
             (((Ok $args)
               (let $citations (gslt:image-citations $positions (gslt:receipt-fields parents $parents))
                 (case (gslt:bad-in ($args $citations))
                   ((none
                     (case (gslt:extend-transform-image $proofs $name (gslt:list-to-tuple $args) $board $citations $profile)
                       (((ProofAt $more $root)
                         (gslt:map-source-inferences $syntax $rules $proofs $nodes $instances (+ $next 1)
                           (gslt:append $positions (LCons $root LNil)) $more $root $profile))
                        ($bad $bad))))
                    ((some $bad) $bad)))))
              ($bad $bad))))
          (none (gslt:bad "the source rule has no schematic image" $rule))))
       (TransportPending source-premise $sequent)))

(= (gslt:observed-derivation $body $instances $premises $computations $definitions)
   (SourceDerivation (gslt:receipt-fields derivation $body)
     (gslt:receipt-fields instances $instances) (gslt:receipt-fields premises $premises)
     (gslt:receipt-fields computations $computations) $definitions))

(= (gslt:read-map-derivation $program $receipt $profile)
   (case (gslt:read-derivation-receipt $program $receipt $profile)
     ((((judgment-proof checked $claim) $instances $premises $computations $readings)
       (let (ReceiptParts $definitions $body) (gslt:receipt-parts $receipt)
         (ReadDerivation (gslt:observed-derivation $body $instances $premises $computations
           (SourceProofs $definitions (gslt:receipt-fields definitions $readings))))))
      (((judgment-proof incomplete)) (TransportPending source $receipt))
      (((judgment-proof undecided)) (TransportPending source $receipt))
      ($other (case (gslt:receipt-body-pending $other)
                 (((some $name) (TransportPending scoped-proof-body $name))
                  (none (gslt:refused "the source derivation does not replay" $other))))))))

(= (gslt:transport-theory-proof (TheoryMapWitnesses (MapSource $map
                                                   $source $rules $boundary $images)
                                                   $target $observer $proofs)
                                 $derivation $profile)
   (case (gslt:read-map-derivation $source $derivation $profile)
     (((ReadDerivation $reading)
       (case (gslt:bad-in (gslt:interp-ops $map))
         ((none (gslt:check-image-root $target
                  (gslt:compose-source-proof (ProofMap $map $rules $proofs $boundary $images)
                    $reading $profile) $profile))
          ((some (gslt:bad $why $detail)) (gslt:refused $why $detail)))))
      ($other $other))))
