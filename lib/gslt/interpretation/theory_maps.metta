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

; Use the same scoped comparison as an inference. The replay receiver
; supplies its own values. A successful check on distinct parameters
; alone cannot authorize an arbitrary substitution.
(= (gslt:image-test $context $checks)
   (if (== $checks LNil) none
       (let* (($fields (gslt:context-names $context))
              ($args (gslt:image-parameters $fields))
              ($head (form (LCons (token "distinctValues") $args)))
              ($scope (some (gslt:str-map-build (LCons ("distinctValues" (gslt:length $fields)) LNil))))
              ($clauses (LCons (GoalClause "Check" $fields $head $checks) LNil))
              ($body (gslt:direct-goals none (Resolution False direct False LNil) none $scope $clauses))
              ($program (gslt:format "(step one)\n(native-binder lam)\n{}{}{}"
                 (gslt:scope-steps $scope LNil False) (gslt:step-guard True LNil) (gslt:inference-text $body))))
         (ImageTest $program))))

(= (mapping:fresh $stem $n)
   (if (== $n 0) LNil
       (LCons (parse (gslt:format "{}{}" $stem $n)) (mapping:fresh $stem (- $n 1)))))
(= (mapping:opened $fields $profile)
   (let $depth (gslt:free-index-depth $fields 0)
     (if (== $depth 0) (Ok $fields)
         (let* (($fresh (image:unused (repr $fields) "boundSlot"))
                ($names (gslt:list-to-tuple (mapping:fresh $fresh $depth))))
           (gslt:evaluate-proof-application $fields (gslt:proof-lambdas $fields $depth) $names $profile)))))
(= (mapping:test none $site $args $profile) (Ok))
(= (mapping:test (ImageTest $program) $site $args $profile)
   (case (mapping:opened (cons-atom distinctValues $args) $profile)
     (((Ok $call)
       (let $source (gslt:format "{}\n(goal {} (@ (answer distinct)))\n" $program (repr $call))
         (case (stage:answer $source $profile)
           (((Found distinct $_ $_1) (Ok))
            ((Exhausted $_2) (TransportPending collapsed-apartness $site))
            ($other (TransportPending apartness $site))))))
      ($bad $bad))))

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
   (case (mapping:test (ImageTest $program) $site $args $profile)
     (((Ok) (some $proof)) ($bad $bad))))

(= (gslt:image-parameters LNil) LNil)
(= (gslt:image-parameters (LCons $name $rest))
   (LCons (token (format-args "${}" ($name))) (gslt:image-parameters $rest)))

(= (gslt:image-call $name $arguments) (gslt:transform-text (form (LCons (token $name) $arguments))))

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

; A direct rule keeps declaration identity. A derived rule supplies a
; checked proof function. In both cases the concrete receiver repeats
; any comparisons which depended on formal arguments.
(= (mapping:project $lang $page (dinference $site $ctx $ps $goal) $ports $targets $checks $profile)
   (let* (($sites (mapping:obligations $lang $ports $targets))
          ($base (Stability (gslt:language-terms $lang) (gslt:inference-names $ctx) $checks $profile))
          ($guard (if (mapping:unconditional $sites) none (CheckSites $base $sites)))
          ($asked (gslt:select-premises asked $ps))
          ($rule (dinference $site $ctx $asked $goal)))
     (if (mapping:flat $asked)
         (mapping:judge $lang $page $rule $guard $profile)
         (let* (($leaves (premise:leaves (gslt:context-names $ctx) LNil LNil LNil $asked LNil))
                ($synthesis (premise:program $lang $page $rule $leaves)))
           (premise:materialize $site $synthesis $guard $profile)))))

(= (mapping:prove $mode $map $language $page $ports $targets $rule $profile)
   (let* (($mapped (gslt:edit-declaration $map $rule))
          ((dinference $site $context $premises $conclusion) $mapped)
          ($candidate (if (== $mode paths)
                        (dinference $site $context (retained:paths $premises) $conclusion) $mapped))
          ($checks (gslt:read-judgment-premises unique $language $ports $context LNil
                     (gslt:image-apartness $premises))))
     (case (gslt:bad-in ($checks $mapped))
       (((some $bad) $bad)
        (none
         (case (retained:tree $mode $language $ports $targets $rule $candidate $checks)
           (((some $direct) (Ok ($site $direct)))
            (none
             (let* (($test (gslt:image-test $context $checks))
                    ($given (gslt:list-to-tuple (gslt:scope-name-list 0 (gslt:length $context)))))
               (case (mapping:test $test $site $given $profile)
                 (((Ok)
                   (case (mapping:project $language $page $mapped $ports $targets $checks $profile)
                     (((Ok $fn) (Ok ($site (if (== $test none) $fn (Conditional $test $fn)))))
                      ($bad $bad))))
                  ((TransportPending collapsed-apartness $_)
                   (gslt:bad "an image identifies terms required to be apart" $site))
                  ($other $other))))))))))))

(= (gslt:image-observers $env LNil) (Ok LNil))
(= (gslt:image-observers $env (LCons $rule $rest))
   (let (ObserverEnv $mode $map $language $page $readings $targets $profile) $env
     (case (mapping:prove $mode $map $language $page $readings $targets $rule $profile)
       (((Ok $first)
         (case (gslt:image-observers $env $rest)
           (((Ok $tail) (Ok (LCons $first $tail))) ($bad $bad))))
        ($bad $bad)))))

(= (gslt:image-proof-reading LNil) none)
(= (gslt:image-proof-reading (LCons $item $rest))
   (case $item
     (((queried $label $status) (status $status))
      ($other (if (== (get-metatype $item) Expression)
                  (if (== (car-atom $item) derivation) (some $item) (gslt:image-proof-reading $rest))
                  (gslt:image-proof-reading $rest))))))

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

(= (gslt:derive-map-images $request $declared $map $source-program $source-language $before $language $target $text $readings $profile)
   (let* (((Reading $format $mode)
           (case $request (((receipts $grade) (Reading indexed $grade)) ($grade (Reading tree $grade)))))
          ((gvalue $items $exports $origins $collections $bare) $target)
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
          ($comparison (classes:prepare $profile $prefix $map $source-program $structural $source-formations $text $target-lang $target-forms))
          ($job (MapProblem $format $map $source-program $source-language $source $source-readings $source-families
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

; A contraction can ask a judgment that, several premises later,
; compares an input with a fixed term or relies on an absence. Such a
; step on a fresh name alone is insufficient for an open rule image.
(= (mapping:depends-on-guards LNil) False)
(= (mapping:depends-on-guards (LCons (dinference $_ $_1 $ps $_2) $rest))
   (if (and (== (gslt:image-apartness $ps) LNil) (== (condition:absences $ps) LNil))
       (mapping:depends-on-guards $rest) True))
(= (mapping:rule-program indexed $text $_ $_1 $_2) $text)
(= (mapping:rule-program tree $text $lang $target $rules)
   (if (mapping:depends-on-guards $rules) (GuardedPage $text $lang $target) $text))

(= (gslt:realize-map $strength
      (MapProblem $format $map $source-program $source-language $source $source-readings $source-families
        $structural $source-formations $language $target $text $targets $readings $families
        $target-lang $target-rules $target-laws $prefix $comparison $profile))
   (let* (($mode (if (== $strength steps) steps paths))
          ($rules (mapping:rule-program $format $text $language $target $targets))
          ($env (ObserverEnv $mode $map $language $target $readings $targets $profile))
          ($compared (classes:with-receivers $mode $comparison $map $structural $language))
          ($first (gslt:length $targets)))
     (case (gslt:equation-images $mode $map $structural $source-formations $language $rules $compared $profile)
       (((Ok $laws)
         (case (gslt:rewrite-images $strength $map $source-language $language $rules $compared $profile)
           (((Ok $rewrites)
             (case (if (== $format indexed)
                       (receipt:images $text $env $source $target-lang (gslt:append $target-rules $target-laws) $families $prefix)
                       (case (gslt:image-observers $env $source)
                         (((Ok $entries) (Observed (Readings $mode) $entries)) ($bad $bad))))
               (((Observed $observer $proofs)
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
                   (TheoryMapWitnesses (MapSource (gslt:with-bodies $map $language)
                                           $source-program $source $boundary $computations)
                                       $text $observer $proofs)))
                ($bad $bad))))
            ($bad $bad))))
        ($bad $bad)))))

; Explicit receipts use the same source and guards. Keep the executable
; Transform program for checking the actual rule and context positions.
(= (mapping:page $mode $language $page)
   (case (gslt:compile-declarations $language $page LNil)
     (((Compiled $rules $frames $text)
       (case $mode
         (((receipts $_)
           (case (gslt:inference-program $language $page LNil)
             (((Compiled $_1 $_2 $program) (Ok (IndexedPage $text $program)))
              ($bad $bad))))
          ($plain (Ok $text)))))
      ($bad $bad))))
(= (mapping:actions-for $text $lang $page)
   (case $text
     (((IndexedPage $_ $program) $program)
      ($raw (StageActions $raw $lang $page "")))))

(= (gslt:check-map-interpretation $mode $map (MapTheory $source $original)
                                 (MapTheory $target $value) $readings $profile)
   (let (gvalue $before $e $o $b $d) $original
     (case (mapping:page $mode $source $original)
       (((Ok $text)
         (case (if (== ($source $original) ($target $value)) (Ok $text) (mapping:page $mode $target $value))
           (((Ok $after)
             (case (gslt:form-map-images $mode $map $source $text $before $target $value $after $readings $profile)
               (((TheoryMapWitnesses (MapSource $syntax $from $sites $ctx $images) $to $observer $proofs)
                 (TheoryMapWitnesses (MapSource $syntax (mapping:actions-for $from $source $original) $sites $ctx $images)
                    (mapping:actions-for $to $target $value) $observer $proofs))
                ($problem $problem))))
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

(= (gslt:check-inference-map $from $to $library $written $profile)
   (gslt:check-transform-map-in (receipts steps) $from $to $library (gslt:given-data $written) $profile))
(= (gslt:check-inference-path-map $from $to $library $written $profile)
   (gslt:check-transform-map-in (receipts paths) $from $to $library (gslt:given-data $written) $profile))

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
             ((Pair (gslt:invalid $reason $detail) $other) (gslt:invalid $reason $detail))
             ((Pair $first $bad) $bad)))))
     (gslt:map-result $result)))

(= (gslt:map-result $result)
   (case $result (((gslt:bad $reason $detail) (gslt:invalid $reason $detail)) ($other $other))))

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
      ((gslt:bad $why $detail) (gslt:invalid $why $detail))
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
       (gslt:invalid "an image identifies terms required to be apart" $site))
      ($other $other))))

(= (gslt:transport-theory-proof $action $derivation $profile)
   (gslt:concrete-image (gslt:proof-image $action (gslt:given-data $derivation) $profile)))

(= (gslt:proof-image (TheoryMapWitnesses (MapSource $map $source $rules $boundary $images)
                                       $target $observer $proofs)
                      $derivation $profile)
   (case $observer
     (((Readings $_)
       (gslt:map-result (mapping:send $map $rules $proofs $source $target $derivation $profile)))
      ($program
       (receipt:proof-image (TheoryMapWitnesses (MapSource $map $source $rules $boundary $images)
                                                  $target $program $proofs) $derivation $profile)))))
