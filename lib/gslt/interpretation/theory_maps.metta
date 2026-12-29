(= (gslt:map-theory $path $name $library)
   (case (gslt:map-reading $path $name $library)
     (((MapReading $theory $_) $theory) ($bad $bad))))

(= (gslt:map-reading $path $entry $library)
   (let (Selected $name $notation) (gslt:selection $entry)
     (case (gslt:read-theory-in $path $name $library)
       (((gslt:theory-document $theory $value $blocks)
         (case (gslt:transform-reading $theory $value $notation)
           (((Ok (Presentation $language $named) $scope)
             (MapReading (MapTheory $language $named) $scope))
            ($bad $bad))))
        ($bad $bad)))))

; A rule may name a declaration or supply a schematic witness.
; Only the receiver can check the latter, after instantiating the
; source parameters and ordered assumptions of each reading.
(= (gslt:image-candidate $codomain $image)
   (case $codomain
     (((RewriteTargets $names)
       (case $image
         (((by $direction $proof) (or (== $direction ~>) (== $direction ~>*)))
          ($_ (gslt:member $image $names)))))
      ($_2 (gslt:member $image $codomain)))))

(= (gslt:name-images $domain $codomain LNil) (Ok LNil))
(= (gslt:name-images $domain $codomain (LCons $pair $rest))
   (case $pair
     ((($from $to)
       (if (and (gslt:member $from $domain) (gslt:image-candidate $codomain $to))
           (case (gslt:name-images $domain $codomain $rest)
             (((Ok $images)
               (if (gslt:is-none (gslt:lookup-type $images $from)) (Ok (LCons ($from $to) $images))
                   (gslt:bad "a declaration has two images" $from)))
              ($bad $bad)))
           (gslt:bad "an image needs a source and target declaration" $pair)))
      ($_ (gslt:bad "expected a pair of declaration names" $pair)))))

; A collection is one argument in the authored signature. The two
; presentations may give its members different positions, even when
; no operator was renamed. Explicit interpretations take precedence.
(= (gslt:carrier-images LNil $terms $images) $images)
(= (gslt:carrier-images (LCons $rule $rest) $terms $images)
   (let $tail (gslt:carrier-images $rest $terms $images)
     (case $rule
       (((grule $head $_ (LCons (psimple $_2 (tcoll $kind $_3)) LNil) $_4 $before)
         (case (Pair (gslt:lookup-type $images $head) (gslt:rule-of $head $terms))
           (((Pair none (some (grule $head $type $params $laws $after)))
             (if (== $before $after) $tail
                 (let $dest (grule $head $type $params $laws $after)
                   (LCons ($head (Ctor $head (gslt:carrier-change $rule $dest))) $tail))))
            ($_5 $tail))))
        ($_6 $tail)))))

; An earlier constructor's indices can refer to an operation whose
; image is written later. Install the entire substitution before
; reading any target collection at its translated result type.
(= (gslt:form-templates $language $syntax LNil) LNil)
(= (gslt:form-templates $language $syntax (LCons ($head $image) $rest))
   (let $body (case $image
          (((OpTemplate $names $term $rule)
            (OpTemplate $names $term (gslt:operation-template $language $syntax $rule $names $term)))
           ($other $image)))
     (LCons ($head $body) (gslt:form-templates $language $syntax $rest))))

(= (gslt:operation-images $parser $source (Receiver $language $_) (SortImages $sorts $codes $_2) LNil $images)
   (let* (($actions (gslt:carrier-images $source (gslt:language-terms $language) (scheme:install-images $images $codes)))
          ($syntax (gslt:interp-syntax $sorts $actions LNil)))
     (Ok (gslt:form-templates $language $syntax $actions))))
(= (gslt:operation-images $parser $source $receiver $plan (LCons $entry $rest) $images)
   (case $entry
     ((($name $term)
       (if (and (== (get-type $name) String) (== (get-type $term) String))
           (gslt:operation-image $parser $source $receiver $plan $name $term $rest $images)
           (gslt:bad "an operation image needs a name and a term string" $entry)))
      ($bad (gslt:bad "expected an operation name and its image" $bad)))))

(= (gslt:operation-image $parser $source (Receiver $language $target) $plan $head $text $rest $images)
   (case (gslt:rule-of $head $source)
     (((some (grule $name $sort $params $algebra $repr))
       (if (gslt:is-none (gslt:lookup-type $images $head))
           (let $names (gslt:param-names $params)
             (case (gslt:read-term-template $parser $target $names $text LNil $head)
               (((Ok $body)
                 (case (scheme:map-body $plan (grule $name $sort $params $algebra $repr)
                         (gslt:explicit-subst $body))
                   (((Ok $term)
                     (let $image (if (== $term induced) induced
                           (OpTemplate $names $term (grule $name $sort $params $algebra $repr)))
                       (gslt:operation-images $parser $source (Receiver $language $target) $plan $rest
                         (LCons ($head $image) $images))))
                    ($bad $bad))))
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

; A formation query can branch. Release the shared declaration index
; before returning its answers, including an empty family.
(= (gslt:check-operation-images $map $target $rules)
   (let $opened (gslt:open-prepared-language $target)
     (gslt:finish-prepared-language $opened
       (collapse (gslt:check-operations $map $opened $rules)))))

(= (gslt:operator-codomain $sort $algebra)
   (case $algebra (((indexed $ns $ts $r) (gslt:indexed-type $r)) ($plain (tbase $sort)))))

; An operator on collections can splice nested collections and drop a
; unit. These are equations of its theory. A proof can use them between
; any two of its steps. The image of the operator has to be one operator
; that declares them too.
(= (gslt:collection-law $algebra)
   (case $algebra (((algebra $flatten $unit) (Law $flatten $unit)) ($_ (Law False none)))))

(= (gslt:law-of $name $target)
   (case (gslt:rule-of $name (gslt:language-terms $target))
     (((some (grule $name $_ $_2 $algebra $_3)) (gslt:collection-law $algebra))
      ($_4 (Law False none)))))

(= (gslt:unit-image $map $unit)
   (case $unit
     (((some $name)
       (case (gslt:edit-pattern $map 0 (apply $name LNil))
         (((apply $image LNil) (some $image)) ($other (note:derived-image $other)))))
      ($_ none))))

(= (gslt:keeps-law $map $target $term $algebra)
   (let (Law $flatten $unit) (gslt:collection-law $algebra)
     (if (and (not $flatten) (== $unit none)) True
         (case $term
           (((apply $name (LCons (fvar $_) LNil))
             (let (Law $spliced $dropped) (gslt:law-of $name $target)
               (and (or (not $flatten) $spliced)
                    (or (== $unit none) (== $dropped (gslt:unit-image $map $unit))))))
            ($_2 False))))))

(= (gslt:operator-image $map $head $params)
   (gslt:edit-pattern $map 0 (apply $head (gslt:formal-values (gslt:param-names $params)))))

(= (gslt:check-operations $map $target LNil) ok)
(= (gslt:check-operations $map $target (LCons (grule $head $sort $params $algebra $repr) $rest))
   (let* (($context (gslt:edit-context $map (gslt:map-formals $params)))
          ($result (gslt:operator-codomain $sort $algebra))
          ($type (gslt:edit-annotation $map $result))
          ($term (gslt:operator-image $map $head $params))
          ($formed (gslt:formed-inference-value $target $context LNil $type $term)))
     (case (gslt:bad-in $formed)
       ((none (if (gslt:keeps-law $map $target $term $algebra)
                  (gslt:check-operations $map $target $rest)
                  (gslt:bad "an operation image loses a law of its collection" $head)))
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
     (((Pair (some (JudgmentPorts $_ $source $_2 $_3 $kind))
             (some (JudgmentPorts $_4 $target $inputs $outputs $observation)))
       (if (== $written none) (Ok $to)
           (if (and (== $kind ordinary) (== $observation ordinary))
               (let* (($names (gslt:names-list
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
           ($other (gslt:bad "expected a judgment image" $other))))
     (case $parts
       (((PortChoice $name $target $written)
         (if (gslt:is-none (gslt:lookup-type $images $name))
             (case (gslt:port-image $parser $items $before $after $name $target $written)
               (((Ok $image) (gslt:judgment-images $parser $items $before $after $rest
                               (LCons ($name $image) $images)))
                ($bad $bad)))
             (gslt:bad "a declaration has two images" $name)))
        ($bad $bad)))))

; Retain both checked telescopes for relation calls occurring
; inside computations. Unlike an inference on a judgment mode, a
; relation-table citation explicitly repeats the tuple's sort vector.
(= (gslt:query-signatures $places $readings LNil) LNil)
(= (gslt:query-signatures $places $readings (LCons ($name $image) $rest))
   (let $tail (gslt:query-signatures $places $readings $rest)
     (case $image
       (((PortImage $to $_ $_2 $_3 $_4)
         (let* (((some (JudgmentPorts $_5 $source $_6 $_7 $_8)) (gslt:judgment-ports $name $places))
                ((some (JudgmentPorts $_9 $target $_10 $_11 $_12)) (gslt:judgment-ports $to $readings)))
           (LCons ((QueryTypes $name) (Telescopes $source $target)) $tail)))
        ($_13 $tail)))))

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
   (gslt:format "(fresh (${} {}) {})"
     $name (gslt:transform-type $sort) (gslt:image-fresh $context $goal)))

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
              ($program (gslt:format "(native-binder lam)\n(mode distinctValues {})\n(infer Check {} --- {})\n(mode distinctFormals (in))\n(infer Formal {} --- (distinctFormals))\n"
                          (gslt:image-call "in" $args) $conditions $goal (gslt:image-fresh $context $goal))))
         (ImageTest $program))))

; A family asks for more than one carried proof. All proofs of a stage
; have to arrive, so the images of two values that an inference tells
; apart have to differ too. Nothing is left to check if the images of
; its two sides clash. Otherwise the map has to keep all values apart.
; It does if every image starts with an operator without laws, contains
; each argument below such operators only, and clashes with the image of
; any other operator. An operator with laws goes to one operator with
; the same argument and exactly the same laws. Other maps can still
; carry a single proof, whose comparisons run again.
(= (gslt:open-comparisons $map $target LNil) LNil)
(= (gslt:open-comparisons $map $target (LCons (dinference $name $context $premises $goal) $rest))
   (gslt:append
     (gslt:unclashed $target $name (gslt:image-apartness (gslt:edit-judgment-premises $map $premises)))
     (gslt:open-comparisons $map $target $rest)))

(= (gslt:unclashed $target $name LNil) LNil)
(= (gslt:unclashed $target $name (LCons $check $rest))
   (let $tail (gslt:unclashed $target $name $rest)
     (case $check
       (((opening $_ $_2 $body) (gslt:append (gslt:unclashed $target $name $body) $tail))
        ((proving $_ $_2 $_3 $left $right)
         (if (gslt:terms-clash $target $left $right) $tail
             (LCons (gslt:compared $name $left $right) $tail)))))))

(= (gslt:plain-operator $target $name)
   (case (gslt:rule-of $name (gslt:language-terms $target))
     (((some (grule $name $_ $_2 $algebra $_3)) (== (gslt:collection-law $algebra) (Law False none)))
      ($_4 False))))

; The arguments that can be read back from an image.
(= (gslt:fixed-arguments $target $term)
   (case $term
     (((fvar $name) (LCons $name LNil))
      ((apply $name $parts)
       (if (gslt:plain-operator $target $name) (gslt:fixed-arguments-in $target $parts) LNil))
      ((lambda $_ $body) (gslt:fixed-arguments $target $body))
      ((mlambda $_ $_2 $body) (gslt:fixed-arguments $target $body))
      ($_3 LNil))))
(= (gslt:fixed-arguments-in $target LNil) LNil)
(= (gslt:fixed-arguments-in $target (LCons $term $rest))
   (gslt:append (gslt:fixed-arguments $target $term) (gslt:fixed-arguments-in $target $rest)))

; Two terms clash if different operators without laws stand at the same
; place. No choice of the arguments makes them equal.
(= (gslt:terms-clash $target $left $right)
   (case (Pair $left $right)
     (((Pair (apply $f $xs) (apply $g $ys))
       (if (gslt:plain-operator $target $f)
           (if (gslt:plain-operator $target $g)
               (if (== $f $g) (gslt:some-clash $target $xs $ys) True)
               False)
           False))
      ((Pair (lambda $_ $x) (lambda $_2 $y)) (gslt:terms-clash $target $x $y))
      ((Pair (mlambda $_ $_2 $x) (mlambda $_3 $_4 $y)) (gslt:terms-clash $target $x $y))
      ($_5 False))))
(= (gslt:some-clash $target LNil $ys) False)
(= (gslt:some-clash $target (LCons $x $xs) LNil) False)
(= (gslt:some-clash $target (LCons $x $xs) (LCons $y $ys))
   (if (gslt:terms-clash $target $x $y) True (gslt:some-clash $target $xs $ys)))

(= (gslt:keeps-arguments $map $target $names $algebra $image)
   (let* (((Law $flatten $unit) (gslt:collection-law $algebra)) ($formals (gslt:formal-values $names)))
     (case $image
       (((apply $name $parts)
         (if (and (not $flatten) (== $unit none))
             (if (gslt:plain-operator $target $name)
                 (gslt:all-member $names (gslt:fixed-arguments-in $target $parts))
                 False)
             (if (== $parts $formals)
                 (== (gslt:law-of $name $target) (Law $flatten (gslt:unit-image $map $unit)))
                 False)))
        ($_ False)))))

(= (gslt:apart-from $target $name $parts LNil) True)
(= (gslt:apart-from $target $name $parts (LCons (apply $other $others) $rest))
   (if (if (== $name $other) (gslt:some-clash $target $parts $others) True)
       (gslt:apart-from $target $name $parts $rest)
       False))

; The first operator whose values could meet those of another one, or
; lose an argument.
(= (gslt:merging-operator $map $target LNil $seen) none)
(= (gslt:merging-operator $map $target (LCons (grule $head $sort $params $algebra $repr) $rest) $seen)
   (let $image (gslt:operator-image $map $head $params)
     (if (gslt:keeps-arguments $map $target (gslt:param-names $params) $algebra $image)
         (let (apply $name $parts) $image
           (if (gslt:apart-from $target $name $parts $seen)
               (gslt:merging-operator $map $target $rest (LCons $image $seen))
               (some $head)))
         (some $head))))

; A free name keeps its spelling and takes the image of its sort. Where
; S and T have one image, f:[S -> U] and f:[T -> U] become one name, and
; so can two values of sort U that contain them. A side without formals
; contains no such name.
(= (gslt:has-formal $term)
   (case $term
     (((fvar $_) True)
      ($_2 (if (and (== (get-metatype $term) Expression) (not (== $term ())))
               (gslt:some-formal (gslt:tuple-list $term))
               False)))))
(= (gslt:some-formal LNil) False)
(= (gslt:some-formal (LCons $term $rest))
   (if (gslt:has-formal $term) True (gslt:some-formal $rest)))

(= (gslt:merging-sort $map LNil $seen) none)
(= (gslt:merging-sort $map (LCons $sort $rest) $seen)
   (let $image (gslt:stage-lookup (gslt:interp-sorts $map) $sort)
     (if (gslt:member $image $seen) (some $sort)
         (gslt:merging-sort $map $rest (LCons $image $seen)))))

(= (gslt:check-sorts-kept $map $sorts LNil) (Ok))
(= (gslt:check-sorts-kept $map $sorts (LCons (gslt:compared $rule $left $right) $rest))
   (if (and (gslt:has-formal $left) (gslt:has-formal $right))
       (case (gslt:merging-sort $map $sorts LNil)
         (((some $sort) (TransportPending apartness-map ($rule (lbl sort $sort))))
          (none (Ok))))
       (gslt:check-sorts-kept $map $sorts $rest)))

; That a judgment has no answer is not kept by a map: the receiver can
; have an answer for it.
(= (gslt:absence-map $items)
   (case (gslt:first-absence $items)
     (((some $asking $judgment) (TransportPending absence-map ($asking $judgment))) ($none (Ok)))))
(= (gslt:check-values-kept $map $source $items $target)
   (case (gslt:absence-map $items)
     (((Ok) (gslt:check-comparisons-kept $map $source $items $target)) ($pending $pending))))
(= (gslt:check-comparisons-kept $map $source $items $target)
   (case (gslt:open-comparisons $map $target
           (gslt:declaration-bodies (gslt:declarations-of-kind inference $items)))
     (((LCons (gslt:compared $rule $left $right) $rest)
       (case (gslt:merging-operator $map $target (gslt:language-terms $source) LNil)
         (((some $head) (TransportPending apartness-map ($rule $head)))
          (none (gslt:check-sorts-kept $map (gslt:language-types $source)
                  (LCons (gslt:compared $rule $left $right) $rest))))))
      ($none (Ok)))))

; A check owns its fresh names. Opening them in the image rule itself
; would give the resulting proof function spurious extra arguments.
(= (gslt:image-test-status none $profile) (status answered))
(= (gslt:image-test-status (ImageTest $program) $profile)
   (gslt:image-proof-reading (gslt:tuple-list (gslt:run-stage-goal $program (query distinctFormals) $profile))))

(= (gslt:image-test-evidence none $evidence) $evidence)
(= (gslt:image-test-evidence (ImageTest $program) $evidence) (ConditionalImage $program $evidence))

; An authored label can have several typed occurrences. A replayed
; derivation identifies the exact one, including its carrier choices.
(= (gslt:checked-image $proofs $selector $args $profile)
   (case $selector
     (((occurrence $index $name)
       (case (gslt:nth $proofs $index)
         (((some ($name $proof)) (gslt:check-image-use $name (some $proof) $args $profile))
          ($other (gslt:bad "no image at this declaration position" $selector)))))
      ($name (gslt:check-image-use $name (gslt:lookup-type $proofs $name) $args $profile)))))

(= (gslt:check-image-use $site $image $args $profile)
   (case $image
     (((some (ImageWitness $family $count $proof (ConditionalImage $program $evidence)))
       (gslt:admit-instance $site $program (ImageWitness $family $count $proof $evidence) $args $profile))
      ((some (DeclaredInference $index $names $width $claim (ImageTest $program)))
       (gslt:admit-instance $site $program (DeclaredInference $index $names $width $claim none) $args $profile))
      ($other $other))))

(= (gslt:admit-instance $site $program $proof $args $profile)
   (let* (($goal (gslt:prepend-field query (cons-atom distinctValues $args)))
          ($trace (gslt:run-stage-goal $program $goal $profile)))
     (case (gslt:image-proof-reading (gslt:tuple-list $trace))
       (((status answered) (some $proof))
        ((status refused) (TransportPending collapsed-apartness $site))
        ($other (TransportPending apartness $site))))))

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

(= (gslt:image-observers $env $n LNil) (Ok LNil))
(= (gslt:image-observers $env $n (LCons $rule $rest))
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
               (case (gslt:image-observers $env (+ $n 1) $rest)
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
         (case (gslt:transform-theory-observing $language $target $choices)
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

; Every level of a selected proof costs work. An unresolved input can
; leave the family pending at every height, even after it stops growing.
; Bound this probe by its runner allowance and keep its failure open.
(= (gslt:image-rank-limit $profile)
   (case $profile
     (((ListedProfile $work $_) $work)
      ($plain (tcalc:profile-budget $plain)))))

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
   (case (gslt:image-test-status $test $profile)
     (((status answered)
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
      ((status refused) (gslt:bad "an image identifies terms required to be apart" $site))
      ($other (TransportPending apartness $site)))))

(= (gslt:judgment-port-names LNil) (LCons (builtin prove) LNil))
(= (gslt:judgment-port-names (LCons (JudgmentPorts $name $types $inputs $outputs $observation) $rest))
   (LCons $name (gslt:judgment-port-names $rest)))

(= (gslt:context-judgment-names $map LNil) LNil)
(= (gslt:context-judgment-names $map (LCons $name $rest))
   (LCons (if (== $name (builtin prove)) $name (gslt:judgment-image $map $name))
          (gslt:context-judgment-names $map $rest)))

; Widening a step premise can admit a proof that recomputes a
; witness already supplied by its caller. Use the original grades
; when the whole presentation has direct declaration images. A step
; derived through equations need not be usable as a raw premise.
(= (classes:direct-rules $comparison $map $source $target $text $profile LNil) True)
(= (classes:direct-rules $comparison $map $source $target $text $profile (LCons $rule $more))
   (let* (((Readings $frames $instances) (gslt:context-readings $source $rule))
          ($framed (if (== $frames LNil) True
                       (== (gslt:check-frame ~> $map $source $target $text $rule $profile) (Ok LNil))))
          ($plain (if (and (not (== $frames LNil)) (== $instances LNil)) True
                     (not (== (classes:find $comparison steps $map (SourceReading $source LNil)
                                 $text (drewrite $rule)) none)))))
     (if (and $framed $plain)
         (classes:direct-rules $comparison $map $source $target $text $profile $more) False)))

(= (classes:direct-laws $comparison $map $source $text LNil) True)
(= (classes:direct-laws $comparison $map $source $text (LCons $eq $more))
   (case (classes:find $comparison steps $map $source $text (dequation $eq))
     (((some $_) (classes:direct-laws $comparison $map $source $text $more))
      ($_2 False))))

(= (classes:would-widen LNil) False)
(= (classes:would-widen (LCons ($_ $_2 $_3 $premises $_4 $_5 $_6) $more))
   (if (== $premises (gslt:as-path-premises $premises)) (classes:would-widen $more) True))

(= (classes:direct-theory $comparison $map $source $structural $formations $language $text $profile)
   (let* (((language $_ $_2 $_3 $equations $_4) $structural)
          ((language $_5 $_6 $_7 $_8 $rules) $source))
     (if (or (classes:would-widen $equations) (classes:would-widen $rules))
         (and (classes:direct-laws $comparison $map (SourceReading $structural $formations) $text $equations)
              (classes:direct-rules $comparison $map $source $language $text $profile $rules))
         False)))

(= (gslt:derive-map-images $mode $declared $map $source-program $source-language $before $language $target $text $readings $profile)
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
          ((JudgmentClauses $target-lang $target-forms $target-rules $target-laws)
            (gslt:judgment-clauses $language $readings $items $inferences))
          ($targets (gslt:declaration-bodies (gslt:append $target-rules $target-laws)))
          ($comparison (classes:prepare $profile $prefix $map $source-program $structural $source-formations $text))
          ($job (MapProblem $map $source-program $source-language $source $source-readings $source-families
                    $structural $source-formations $language $target $text $targets $readings $families
                    $target-lang $target-rules $target-laws $prefix $comparison $profile))
          ($strength (gslt:observation-strength $declared $mode))
          ($required (== $strength steps))
          ($prefer (if (or $required (or (and (== $map (gslt:interp-empty)) (== $source-program $text))
                        (retained:observes-step (gslt:declaration-bodies (gslt:declarations-of-kind inference $before)))))
                      True
                      (classes:direct-theory $comparison $map $source-language $structural
                        $source-formations $language $text $profile))))
     (case (gslt:realize-map (if $prefer steps $strength) $job)
       (((TheoryMapWitnesses $a $b $p $ps) (TheoryMapWitnesses $a $b $p $ps))
        ($miss (if $required $miss
                  (if $prefer (gslt:realize-map $strength $job)
                      (case (gslt:realize-map steps $job)
                        (((TheoryMapWitnesses $a $b $p $ps) (TheoryMapWitnesses $a $b $p $ps))
                         ($_ $miss))))))))))

(= (gslt:realize-map $strength
      (MapProblem $map $source-program $source-language $source $source-readings $source-families
        $structural $source-formations $language $target $text $targets $readings $families
        $target-lang $target-rules $target-laws $prefix $comparison $profile))
   (let* (($mode (if (== $strength steps) steps paths))
          ($observers (gslt:image-observers (ObserverEnv $mode $map $language $readings $prefix $targets) 0 $source)))
     (case $observers
       (((Ok $plans)
         (let* (($compared (classes:with-receivers $mode $comparison $map $structural $language))
                ($first (gslt:length $targets))
                ($sites (apart:sites $target-lang $readings 0 (gslt:append $target-rules $target-laws)))
                ($table (GuardTable (gslt:language-terms $target-lang) $sites))
                ($declarations (gslt:image-family-declarations (gslt:image-families $plans)))
                ($operands (str:concat $prefix "Operands"))
                ($observer-text (gslt:image-observer-text $plans))
                ($suffix (if (== $observer-text "") ""
                          (format-args "(mode {} (in $values))\n(infer {} --- ({} $values))\n{}{}"
                            ($operands $operands $operands $declarations $observer-text))))
                ($program (str:concat $text $suffix))
                ($fallback (if (== $suffix "") none (gslt:observer-search $language $target $map $readings $suffix))))
           (case (gslt:equation-images $mode $map $structural $source-formations $language $text $compared $profile)
             (((Ok $laws)
               (case (gslt:rewrite-images $strength $map $source-language $language $text $compared $profile)
                 (((Ok $rewrites)
                   (case (gslt:replay-image-observers $program $fallback $table $plans (gslt:length $families) $profile)
                     (((Ok $proofs)
                       (let* (($computations (ComputationImages $laws (gslt:interp-judgments $map)
                                  (gslt:computation-modes $source-readings 0 (gslt:length $source))
                                  (gslt:computation-modes $readings 0 $first) $rewrites))
                              ($contexts (ContextImages
                                (gslt:extend-proof-positions
                                  (Positions (gslt:context-judgment-names $map (gslt:judgment-port-names $source-readings))
                                             (gslt:judgment-port-names $readings))
                                  (LCons (builtin prove) LNil))
                                (Positions (gslt:context-judgment-names $map $source-families) $families) $prefix))
                              ($boundary (ScopeBoundary (gslt:length $families) $first $contexts)))
                         (TheoryMapWitnesses (MapSource (gslt:with-bodies $map $language) $source-program $source $boundary $computations) $text $program $proofs)))
                      ($bad $bad))))
                  ($bad $bad))))
              ($bad $bad)))))
        ($bad $bad)))))

(= (gslt:check-map-interpretation $mode $map (MapTheory $source $original)
                                 (MapTheory $target $value) $readings $profile)
   (let (gvalue $before $e $o $b $d) $original
     (case (gslt:transform-theory $source $original)
       (((Compiled $rules $frames $text)
         (case (if (== ($source $original) ($target $value))
                   (Compiled $rules $frames $text)
                   (gslt:transform-theory $target $value))
           (((Compiled $_ $_2 $after)
             (gslt:form-map-images $mode $map $source $text $before $target $value $after $readings $profile))
            ($bad $bad))))
        ($bad $bad)))))

; A declaration observing a single reduction requires single reductions
; even when the caller only asks to transport reachability. Each source
; position in an operation context must still have a receiving position.
; A path certificate may fail because widening a premise to a path
; no longer justifies a call that needs a single step. A step map for
; the entire presentation also certifies every finite path.
(= (gslt:observation-strength LNil $mode) $mode)
(= (gslt:observation-strength (LCons (djudgment $_ $ports $_2 $kind) $rest) $mode)
   (if (== $kind "~>")
       (case $ports
         (((PortTelescope LNil (LCons $input $_3))
           (gslt:observation-strength $rest (grade:require (gslt:transform-type $input) $mode)))
          ($_4 steps)))
       (gslt:observation-strength $rest $mode)))

(= (gslt:form-map-images $mode $map $source $text $before $target $value $after $readings $profile)
   (let $declared (gslt:declaration-bodies (gslt:declarations-of-kind judgment $before))
     (case (gslt:check-operation-images $map $target (gslt:language-terms $source))
       ((ok
         (case (gslt:absence-map $before)
           (((Ok)
             (case (gslt:check-judgment-images $map $target $readings $declared)
               ((ok (gslt:derive-map-images $mode $declared $map $text $source $before
                       $target $value $after $readings $profile))
                ($bad $bad))))
            ($pending $pending))))
        ($bad2 $bad2)))))

; Read a finite presentation before matching its fields. A free
; variable is never a request to synthesize an interpretation.
(= (gslt:map-section $tag $section)
   (if (and (== (get-metatype $section) Expression) (not (== $section ())))
       (== (car-atom $section) $tag) False))

(= (gslt:read-interpretation $from $to $written)
   (if (gslt:closed-data $written)
       (let $parts (case $written
             (((interpret $s $ops $js) (Sections $s $ops $js))
              ((interpret $s $ops $js $rules) (Sections $s $ops $js))
              ($_ none)))
         (case $parts
           (((Sections $s $ops $js)
             (if (and (gslt:map-section sorts $s)
                      (and (gslt:map-section operators $ops) (gslt:map-section judgments $js)))
                 (gslt:interpret-sections $from $to $written)
                 (gslt:bad "expected sorts, operators and judgments in order" $written)))
            ($_2 (gslt:bad "expected an interpretation with three sections and optional rewrites" $written)))))
       (gslt:bad "expected a ground interpretation" $written)))

; A map can specify a direct receiving declaration when several
; contractions have the same typed action. Use the same rule field
; that carries declarations along an extension.
(= (gslt:interpret-sections (MapReading $from $scope) $to (interpret $s $ops $js $rules))
   (case (gslt:interpret-sections (MapReading $from $scope) $to (interpret $s $ops $js))
     (((Ok (Interpretation $sorts $heads $ports LNil $laws $cs) $readings)
       (if (and (gslt:closed-data $rules) (and (== (get-metatype $rules) Expression) (not (== $rules ()))))
           (let* (((MapTheory $_ (gvalue $before $_2 $_3 $_4 $_5)) $from)
                  ((MapTheory $_6 (gvalue $after $_7 $_8 $_9 $_10)) $to)
                  (($tag $pairs) (decons-atom $rules)))
             (if (== $tag rewrites)
                 (case (gslt:name-images (gslt:transform-rule-names (gslt:declarations-of-kind rewrite $before))
                         (RewriteTargets (gslt:transform-rule-names (gslt:declarations-of-kind rewrite $after)))
                         (gslt:tuple-list $pairs))
                   (((Ok $images) (Ok (Interpretation $sorts $heads $ports $images $laws $cs) $readings))
                    ($bad $bad)))
                 (gslt:bad "expected rewrite images" $rules)))
           (gslt:bad "expected ground rewrite images" $rules)))
      ($bad $bad))))

(= (gslt:interpret-sections (MapReading (MapTheory $source (gvalue $before $e $o $b $d)) $scope)
                            (MapTheory $target (gvalue $after $e2 $o2 $b2 $d2))
                            (interpret $sorts $operators $judgments))
   (let* ((($sort-tag $sort-pairs) (decons-atom $sorts))
          (($op-tag $operator-pairs) (decons-atom $operators))
          (($judgment-tag $judgment-pairs) (decons-atom $judgments))
          ($places (gslt:read-judgment-ports LNil
                     (gslt:declaration-bodies (gslt:declarations-of-kind judgment $before))))
          ($readings (gslt:read-judgment-ports LNil
                       (gslt:declaration-bodies (gslt:declarations-of-kind judgment $after))))
          ($sort-images (scheme:sort-images $source $before $target $after (gslt:tuple-list $sort-pairs) $scope)))
     (case $sort-images
       (((SortImages $s $_ $_2)
         (if (== ($sort-tag $op-tag $judgment-tag) (sorts operators judgments))
             (case (if (== ($operator-pairs $judgment-pairs) (() ()))
                       (gslt:reader none) (gslt:pattern-reader))
               (((gslt:reader $parser)
                 (let* (($result (gslt:operation-images $parser (gslt:language-terms $source) (Receiver $target $after)
                                   $sort-images (gslt:tuple-list $operator-pairs) LNil))
                        ($ports (gslt:judgment-images $parser $after $places $readings
                                  (gslt:tuple-list $judgment-pairs) LNil))
                        ($closed (if (== $parser none) True (langdef:close-authored-parser $parser))))
                   (case (Pair $result $ports)
                     (((Pair (Ok $ops) (Ok $j))
                       (case (gslt:literal-images
                               (Interpretation $s $ops $j LNil LNil (gslt:query-signatures $places $readings $j))
                               $before $after)
                         (((gslt:bad $reason $detail) (gslt:bad $reason $detail))
                          ($valid (Ok $valid $readings)))))
                      ((Pair (Ok $_3) $bad) $bad)
                      ((Pair $bad $_4) $bad)))))
                ($bad $bad)))
             (gslt:bad "the interpretation needs a target for each source sort" $sorts)))
        ($bad $bad)))))

(= (gslt:map-sort-names $map LNil) LNil)
(= (gslt:map-sort-names $map (LCons $sort $rest))
   (LCons (gslt:get-or (gslt:lookup-type $map $sort) $sort) (gslt:map-sort-names $map $rest)))

(= (gslt:check-transform-map $from $to $library $written $profile)
   (gslt:check-transform-map-in steps $from $to $library (gslt:given-data $written) $profile))
(= (gslt:check-transform-path-map $from $to $library $written $profile)
   (gslt:check-transform-map-in paths $from $to $library (gslt:given-data $written) $profile))

(= (gslt:check-transform-map-in $mode ($from-file $from) ($to-file $to) $library $written $profile)
   (let* (($source (gslt:map-reading $from-file $from $library))
          ($target (if (gslt:same ($from-file $from) ($to-file $to))
                       (case $source (((MapReading $presentation $_) $presentation) ($bad $bad)))
                       (gslt:map-theory $to-file $to $library)))
          ($result (case (Pair $source $target)
            (((Pair (MapReading $presentation $_2) (MapTheory $b $bv))
              (case (gslt:read-interpretation $source $target (gslt:given-data $written))
                (((Ok $map $readings) (gslt:check-map-interpretation $mode $map $presentation $target $readings $profile))
                 ($bad $bad))))
             ((Pair (gslt:refused $reason $detail) $other) (gslt:refused $reason $detail))
             ((Pair $first $bad) $bad)))))
     (gslt:map-result $result)))

(= (gslt:map-result $result)
   (case $result (((gslt:bad $reason $detail) (gslt:refused $reason $detail)) ($other $other))))

; Abstract the fresh formals of a witnessed inference. Existing bound indices
; retain their meaning. Transform applies the resulting abstraction to closed
; arguments, using its ordinary capture-avoiding substitution.
(= (gslt:proof-formals $first $count $depth)
   (if (> $count 0)
       (LCons ((parse (format-args "@{}" ($first))) (parse (gslt:format "^{}" (+ $depth (- $count 1)))))
         (gslt:proof-formals (+ $first 1) (- $count 1) $depth))
       LNil))

(= (gslt:abstract-proof $first $count $depth $term)
   (case (gslt:binder-form $term)
     (((some (Binder $head $label $body))
       (gslt:rebind $head (gslt:abstract-proof $first $count (+ $depth 1) $body)))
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

; A tail may still refer to a rigid parameter. Protect just the
; carrier of that splice. Closed siblings and nested values still
; need their ordinary bag ordering and set contraction after beta.
(= (gslt:protect-carrier $x)
   (case $x
     ((HashBag (ImageData HashBag)) (HashSet (ImageData HashSet))
      (Vec (ImageData Vec))
      ((HashBag $t) ((ImageData HashBag) $t))
      ((HashSet $t) ((ImageData HashSet) $t))
      ((Vec $t) ((ImageData Vec) $t))
      ($_ $x))))

; Escape the tag itself so input cannot imitate a protected head.
(= (gslt:protect-data $x)
   (if (and (== (get-metatype $x) Expression) (not (== $x ())))
       (let $parts (map-atom $x $part (gslt:protect-data $part))
         (case (gslt:reverse (gslt:tuple-list $parts))
           (((LCons (@rest $tail) $before)
             (gslt:prepend-field (gslt:protect-carrier (car-atom $parts)) (cdr-atom $parts)))
            ($_ $parts))))
       (if (== $x ImageData) (ImageData ImageData) $x)))

(= (gslt:recover-data $x)
   (case $x
     (((ImageData $v) $v)
      ($_ (if (== (get-metatype $x) Expression)
              (map-atom $x $part (gslt:recover-data $part))
              $x)))))

(= (gslt:evaluate-proof-application $body $function $args $profile)
   (let* (($apply (gslt:prepend-field @apply (cons-atom $function $args)))
          ($outer (gslt:free-index-depth $apply 0))
          ($closed (gslt:proof-lambdas (gslt:protect-data $apply) $outer))
          ($program (gslt:format "(native-binder lam)\n(mode instantiate (in) (out $proof))\n(infer Substitute --- (instantiate {}))\n" (repr $closed)))
          ($trace (gslt:run-stage-goal $program (query instantiate) $profile)))
     (case (gslt:tuple-list $trace)
       (((LCons (answer instantiate (arguments $value) $evidence) $rest)
         (gslt:strip-proof-lambdas (gslt:recover-data $value) $outer))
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
                                  (gslt:tagged parents $actual) (reads) (members)))
                        ($extended (gslt:append $board (LCons $image LNil))))
                   (gslt:insert-image $extended $first $premises $context
                     (gslt:append $positions (LCons (gslt:length $extended) LNil)) $rest))
                 (TransportPending image-reads $node)))
            ($other (TransportPending scoped-image $other))))
         (TransportPending scoped-image $sequent))))

(= (gslt:extend-transform-image $proofs $site $args $initial $citations $profile)
   (case (gslt:checked-image $proofs $site $args $profile)
     (((some (DeclaredInference $i $vars $width $body none))
       (retained:apply (DeclaredInference $i $vars $width $body none) $args $initial $citations $profile))
      ((some (ImageWitness $family $premises $proof (ImageEvidence $computations $proof-families)))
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
      ($other (gslt:derivation-failure "the target does not replay the image instance" $other)))))

(= (gslt:image-receipt $result)
   (case $result
     (((ProofAt $nodes $position)
       (Ok (gslt:tagged derivation (gslt:take $position $nodes))))
      ((ProofWithBodies $definitions $nodes $position)
       (let $proof (gslt:tagged derivation (gslt:take $position $nodes))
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
     (gslt:concrete-image
       (gslt:check-image-root $target (gslt:extend-transform-image $proofs $site $args
          (gslt:tuple-list $nodes) (gslt:tuple-list $parents) $profile) $profile))))

; A formal collection occupies one field in the declaration, while
; a bare carrier presents its members at the operation itself. Remember
; the receiving carrier at every occurrence of the whole collection.
(= (gslt:member-roles LNil) LNil)
(= (gslt:member-roles (LCons ($path $role) $rest))
   (let $item (case $role
                (((FreeSort (tcoll $_ $element) $_2) (Structural $element))
                 ($other $other)))
     (LCons ($path $item) (gslt:member-roles $rest))))

; A head applied to a permutation of the formals already has a
; constructor action. In particular a remainder travels with its port.
(= (gslt:ordinary-template $schema $names $term)
   (case $term
     (((apply $head $args)
       (case (gslt:variable-names $args)
         (((some $order)
           (if (and (== (get-type $head) String) (gslt:permutation $names $order))
               (Ctor $head (byname $names $order))
               (gslt:render-template $schema $names $term)))
          (none (gslt:render-template $schema $names $term)))))
      ($_ (gslt:render-template $schema $names $term)))))

(= (gslt:operation-template $target $plan $rule $names $term)
   (case (Pair $rule $term)
     (((Pair (grule $_ $_2 (LCons (psimple $x (tcoll $kind $_3)) LNil) $_4 $before)
             (apply $to (LCons (fvar $x) LNil)))
       (case (gslt:rule-of $to (gslt:language-terms $target))
         (((some (grule $to $sort (LCons (psimple $y (tcoll $kind $elem)) LNil) $laws $after))
           (if (or (== $before bare) (== $after bare))
               (let $dest (grule $to $sort (LCons (psimple $y (tcoll $kind $elem)) LNil) $laws $after)
                 (Ctor $to (gslt:carrier-change $rule $dest)))
               (Ctor $to (byname $names $names))))
          ($_5 (gslt:derived-template $target $plan $rule $names $term)))))
      ($_6 (gslt:derived-template $target $plan $rule $names $term)))))

; The target formation determines how each collection is represented,
; including literals introduced by an ordinary derived operation.
(= (gslt:derived-template $target $syntax $rule $names $term)
   (let* (((grule $head $result $params $algebra $_) $rule)
          ($context (gslt:edit-context $syntax (gslt:map-formals $params)))
          ($type (gslt:edit-annotation $syntax (gslt:operator-codomain $result $algebra)))
          ($choices (gslt:dedup (gslt:tuple-list (collapse
             (gslt:carrier-annotations $target $context LNil LNil $type $term))))))
     (case $choices
       (((LCons $roles LNil)
         (case (gslt:bare-carrier $rule)
           ((none (gslt:ordinary-template (formed object $roles) $names $term))
            ((some ($kind $element)) (MemberTemplate $kind $names $term (gslt:member-roles $roles))))))
        ($other (gslt:bad "an operator image needs one formation" $head))))))

(= (gslt:map-instance-arguments $syntax $bindings LNil) (Ok LNil))
(= (gslt:map-instance-arguments $syntax $bindings (LCons $name $rest))
   (case (gslt:lookup-type $bindings $name)
     (((some $term)
       (case (gslt:map-instance-arguments $syntax $bindings $rest)
         (((Ok $args) (Ok (LCons (gslt:stage-image $syntax $term LNil 0 False) $args))) ($bad $bad))))
      (none (TransportPending source-binding $name)))))

(= (gslt:observed-derivation $body $instances $premises $computations $definitions)
   (SourceDerivation (gslt:receipt-fields derivation $body)
     (gslt:receipt-fields instances $instances) (gslt:receipt-fields premises $premises)
     (gslt:receipt-fields computations $computations) $definitions))

(= (gslt:read-map-derivation $map $program $receipt $profile)
   (case (gslt:receipt-result (gslt:tuple-list (gslt:run-stage-goal $program
           (read-judgment $receipt (instances scopes computations citations occurrences (gslt:selection-request $map) definitions)) $profile)))
     ((((judgment-proof checked $claim) $instances $premises $computations $readings)
       (let (ReceiptParts $definitions $body) (gslt:receipt-parts $receipt)
         (ReadDerivation (gslt:observed-derivation $body $instances $premises $computations
           (SourceProofs $definitions (gslt:receipt-fields definitions $readings))))))
      (((judgment-proof incomplete)) (TransportPending source $receipt))
      (((judgment-proof undecided)) (TransportPending source $receipt))
      ($other (gslt:derivation-failure "the source derivation does not replay" $other)))))

; A requested proof instance fails when its required inequality is false.
; In an observation the same failure concerns only this choice of edge.
(= (gslt:concrete-image $result)
   (case $result
     (((TransportPending collapsed-apartness $site)
       (gslt:refused "an image identifies terms required to be apart" $site))
      ($other $other))))

(= (gslt:transport-theory-proof $action $derivation $profile)
   (gslt:concrete-image (gslt:proof-image $action (gslt:given-data $derivation) $profile)))

(= (gslt:proof-image (TheoryMapWitnesses (MapSource $map $source $rules $boundary $images)
                                       $target $observer $proofs)
                      $derivation $profile)
   (case (gslt:read-map-derivation $map $source $derivation $profile)
     (((ReadDerivation $reading)
       (case (gslt:bad-in (gslt:interp-ops $map))
         ((none (gslt:check-image-root $target
                  (gslt:compose-source-proof (ProofMap (gslt:for-replay $map $target) $rules $proofs $boundary $images)
                    $reading $profile) $profile))
          ((some (gslt:bad $why $detail)) (gslt:refused $why $detail)))))
      ($other $other))))
