; Stages are linked by applying a theory to the actual preceding value.
; Declaration origins relate the two presentations after elaboration.
!(import! &self "tcalc_gslt_transform.metta")
!(import! &self "tcalc_gslt_proof_arguments.metta")
!(import! &self tcalc)

(= (gslt:at-origin LNil $origin) none)
(= (gslt:at-origin (LCons (item $o $label $body) $items) $origin)
   (if (== $o $origin) (some $body) (gslt:at-origin $items $origin)))

; The source profile distinguishes two arguments of a binary operation
; from all members of an already elaborated collection.
(= (gslt:stage-packing $source $declaration)
   (case $declaration
     (((some (grule $label $sort (LCons (psimple $name (tcoll $kind $type)) LNil) $laws $representation))
       (let $shape (if (== $representation bare) bare
                       (wrapped (parse (gslt:transform-type (tcoll $kind $type)))))
         (if (== $source members) (members $shape) (collect $kind $shape))))
      ($other (gslt:bad "a collection image needs its elaborated carrier" $other)))))

(= (gslt:carrier-change $source $target)
   (if (gslt:uses-bare-collection $source)
       (gslt:stage-packing members (some $target))
       (case (gslt:bare-carrier $target)
         (((some ($kind $element))
           (members (splice (parse (gslt:transform-type (tcoll $kind $element))))))
          (none (gslt:bad "an operator image needs its collection carrier" $target))))))

(= (gslt:stage-arguments $old $new $source $target)
   (let* (($image (gslt:rule-of (gslt:rule-label $new) $target))
          ($original (gslt:get-or (gslt:rule-of (gslt:rule-label $old) $source) $old)))
     (if (gslt:uses-bare-collection $original)
         (gslt:stage-packing members $image)
         (case (gslt:argument-map $old $new)
           (((collect $kind) (gslt:stage-packing binary $image))
            ($map
             (case (Pair $original $image)
               (((Pair (grule $_ $_ (LCons (psimple $_ (tcoll $_ $_)) LNil) $_ wrapped) (some $dest))
                 (if (gslt:uses-bare-collection $dest) (gslt:carrier-change $original $dest) $map))
                ($_ $map)))))))))

(= (gslt:stage-has-equation $label LNil) False)
(= (gslt:stage-has-equation $label (LCons (equation $name $c $p $left $right $b) $rest))
   (if (== $label $name) True (gslt:stage-has-equation $label $rest)))

(= (gslt:stage-declaration $origin $source none $sourceTerms $terms $retained $map)
   (gslt:bad "the target theory lost a source declaration's origin" $origin))
(= (gslt:stage-declaration $origin $source (some $target) $sourceTerms $terms $retained (Interpretation $sorts $heads $judgments $rules $equations $collections))
   (case ($source $target)
     ((((dsort $old $c) (dsort $new $d))
       (Interpretation (LCons ($old $new) $sorts) $heads $judgments $rules $equations $collections))
      (((dterm $old) (dterm $new))
       (let* (($name (gslt:rule-label $old))
              ($image (Ctor (gslt:rule-label $new) (gslt:stage-arguments $old $new $sourceTerms $terms))))
         (Interpretation $sorts (LCons ($name $image) $heads) $judgments $rules $equations $collections)))
      (((drewrite (rewrite $old $c $p $l $r $b)) (drewrite (rewrite $new $d $q $s $t $a)))
       (Interpretation $sorts $heads $judgments (LCons ($old $new) $rules) $equations $collections))
      (((dequation (equation $old $c $p $l $r $b)) (dequation (equation $new $d $q $s $t $a)))
       (let $image (if (gslt:stage-has-equation $new $retained) $new structural)
         (Interpretation $sorts $heads $judgments $rules (LCons ($old $image) $equations) $collections)))
      (((djudgment $_ $_ $_ $_) (djudgment $_ $_ $_ $_)) (Interpretation $sorts $heads $judgments $rules $equations $collections))
      (((dformation $_ $_) (dformation $_ $_)) (Interpretation $sorts $heads $judgments $rules $equations $collections))
      (((dinference $_ $_ $_ $_) (dinference $_ $_ $_ $_)) (Interpretation $sorts $heads $judgments $rules $equations $collections))
      (((dgrammar $_) (dgrammar $_)) (Interpretation $sorts $heads $judgments $rules $equations $collections))
      ($different (gslt:bad "a declaration changed kind along the theory route" $origin)))))

(= (gslt:stage-declarations LNil $target $sourceTerms $terms $equations $map) $map)
(= (gslt:stage-declarations (LCons (item $origin $label $body) $rest) $target $sourceTerms $terms $equations $map)
   (case (gslt:stage-declaration $origin $body (gslt:at-origin $target $origin) $sourceTerms $terms $equations $map)
     (((Interpretation $s $h $j $r $e $c)
       (gslt:stage-declarations $rest $target $sourceTerms $terms $equations (Interpretation $s $h $j $r $e $c)))
      ($bad $bad))))

(= (gslt:stage-unordered LNil) LNil)
(= (gslt:stage-unordered (LCons $rule $rest))
   (let $tail (gslt:stage-unordered $rest)
     (case (gslt:bare-carrier $rule)
       (((some (bag $element)) (LCons ((gslt:rule-label $rule) bag) $tail))
        ((some (set $element)) (LCons ((gslt:rule-label $rule) set) $tail))
        ($other $tail)))))

; Positions are the orders consumed by the ordinary judgment reader.
(= (gslt:declaration-origins LNil) LNil)
(= (gslt:declaration-origins (LCons (item $origin $label $body) $rest))
   (LCons $origin (gslt:declaration-origins $rest)))

(= (gslt:judgment-origin $name LNil)
   (gslt:bad "the assumption family has no originating judgment" $name))
(= (gslt:judgment-origin $name (LCons (item $origin (lbl judgment $mode) $body) $rest))
   (if (== $name $mode) $origin (gslt:judgment-origin $name $rest)))

(= (gslt:family-origins $modes LNil) LNil)
(= (gslt:family-origins $modes (LCons $name $rest))
   (LCons (gslt:judgment-origin $name $modes) (gslt:family-origins $modes $rest)))

(= (gslt:computed-origins LNil) (LCons (builtin prove) LNil))
(= (gslt:computed-origins (LCons (item $origin $label (djudgment $j $args $results $observation)) $rest))
   (let $tail (gslt:computed-origins $rest)
     (if (== $observation ordinary) $tail (LCons (computed $origin) $tail))))

; A declaration can have more than one typed reading. Locate the
; transported occurrence by its entire image, including its indices
; and ordered premises. Inserting a new alternative can change a slot.
(= (gslt:inference-origin $map $origin $inference)
   (let (dinference $name $context $premises $conclusion)
        (if (== $map none) $inference (gslt:edit-declaration $map $inference))
     (Reading $origin $context $premises $conclusion)))

(= (gslt:inference-origins $map LNil) LNil)
(= (gslt:inference-origins $map (LCons (item $origin $label $inference) $rest))
   (LCons (gslt:inference-origin $map $origin $inference) (gslt:inference-origins $map $rest)))

(= (gslt:judgment-positions $map $lang $items (JudgmentPresentation $modes $rules $families))
   (let* (($readings (gslt:read-judgment-ports LNil (gslt:declaration-bodies $modes)))
          ((JudgmentClauses $reading $formations $ordinary $laws) (gslt:judgment-clauses $lang $readings $items $rules))
          ($permanent (gslt:inference-origins $map (gslt:append $ordinary $laws))))
   (JudgmentPositions (gslt:append (gslt:declaration-origins $modes) (LCons (builtin prove) LNil))
     (gslt:family-origins $modes $families)
     (gslt:append $permanent (gslt:computed-origins $modes)))))

(= (gslt:stage-judgments $map $before $source $after $target)
   (let* (((JudgmentPositions $beforeModes $beforeFamilies $beforeRules)
            (gslt:judgment-positions $map $before $source (gslt:judgment-presentation $source)))
          ((JudgmentPositions $afterModes $afterFamilies $afterRules)
            (gslt:judgment-positions none $after $target (gslt:judgment-presentation $target))))
     (Indexed (Positions $beforeModes $afterModes) (Positions $beforeFamilies $afterFamilies)
       (Positions $beforeRules $afterRules))))

; Atomic values map identically. Compare complete languages of words,
; since equivalent token expressions need not have the same spelling.
(= (gslt:literal-image $kind $target LNil) missing)
(= (gslt:literal-image $kind $target (LCons ($other $name) $rest))
   (if (== $target $name)
       (if (== $kind $other) included
           (case ($kind $other)
             ((((Regular $_) String) included)
              (((Regular $r) (Regular $s)) (tcalc:token-inclusion $r $s))
              ($_ different))))
       (gslt:literal-image $kind $target $rest)))

(= (gslt:carry-literals $map LNil $available) $map)
(= (gslt:carry-literals $map (LCons ($kind $sort) $rest) $available)
   (let $target (gslt:stage-lookup (gslt:interp-sorts $map) $sort)
     (case (gslt:literal-image $kind $target $available)
       ((included (gslt:carry-literals $map $rest $available))
        ($failure
         (let $reason "the target sort does not carry the source values"
           (case $kind
             (((Regular $_) (gslt:bad $reason ($sort $failure $target)))
              ($_ (gslt:bad $reason ($sort $kind $target)))))))))))

(= (gslt:literal-images $map $before $after)
   (case $map
     (((gslt:bad $reason $detail) (gslt:bad $reason $detail))
      ($valid
       (let* (($source (gslt:literal-carriers $before))
              ($target (gslt:literal-carriers $after)))
         (case (gslt:bad-in ($source $target))
           (((some $bad) $bad)
            (none (gslt:carry-literals $valid $source $target)))))))))

; A path derived at the root can later be placed under a binder.
; Retain the receiving domains alongside the carrier information.
(= (gslt:body-domains LNil $ports) $ports)
(= (gslt:body-domains (LCons (grule $head $_ $ps $_ $_) $rest) $ports)
   (gslt:body-domains $rest (gslt:body-fields $head 0 $ps $ports)))

(= (gslt:body-fields $head $i LNil $ports) $ports)
(= (gslt:body-fields $head $i (LCons $p $ps) $ports)
   (let $more (case $p
                (((psimple $_ $_) $ports)
                 ($_ (case (gslt:parameter-type $p)
                       (((some (tarrow $domain $_))
                         (LCons (("body" $head $i) (parse (gslt:transform-type $domain))) $ports))
                        ($_ $ports))))))
     (gslt:body-fields $head (+ $i 1) $ps $more)))

(= (gslt:with-bodies (Interpretation $s $ops $j $r $eqs $c) $language)
   (Interpretation $s $ops $j $r $eqs (gslt:body-domains (gslt:language-terms $language) $c)))

; Equation frames are stored inside out. Only the lambdas along the
; new path contribute sorts. The existing ambient context stays open.
(= (gslt:place-sorts $map LNil $sorts) (some $sorts))
(= (gslt:place-sorts $map (LCons (EquationFrame $head $_ $_) $rest) $sorts)
   (if (gslt:stage-binder-head $head)
       (case $rest
         (((LCons (EquationFrame $op $_ $i) $_)
           (case (gslt:lookup-type (gslt:interp-collections $map) ("body" $op $i))
             (((some $domain) (gslt:place-sorts $map $rest (LCons $domain $sorts)))
              (none none))))
          ($_ none)))
       (gslt:place-sorts $map $rest $sorts)))

; A binary context can become an ordinary conditional rule when its
; arguments are packed. Retain the source hole and the declaration
; implementing it. A corresponding term port alone cannot replay it.
(= (gslt:packed-frame $map $source $rule $tail)
   (case $rule
     (((rewrite $name $_ (LCons (step (fvar $x) (fvar $y)) LNil)
                (apply $head $xs) (apply $head $ys) none)
       (case (gslt:stage-constructor $map $head)
         (((some (Ctor $_ (collect $_ $_)))
           (case (gslt:transform-slot $x $y 0 (LCons $x (LCons $y LNil)) none $xs $ys)
             (((some ($i term))
               (case (gslt:frame-places $source $rule)
                 ((LNil $tail)
                  ($_ (let* (((some $op) (gslt:rule-of $head (gslt:language-terms $source)))
                             ((some $field) (gslt:nth (gslt:occurrence-params $op $xs) $i))
                             ((some $type) (gslt:parameter-type $field))
                             ($sort (gslt:stage-sort $map (parse (gslt:transform-type $type)))))
                        (LCons (("frame" $head $i) (FrameRule (gslt:stage-rule $map rewrite $name) $sort)) $tail))))))
              ($_ $tail))))
          ($_ $tail))))
      ($_ $tail))))

(= (gslt:packed-frames $map $source LNil) LNil)
(= (gslt:packed-frames $map $source (LCons $rule $rest))
   (gslt:packed-frame $map $source $rule (gslt:packed-frames $map $source $rest)))

(= (gslt:install-frames (Interpretation $s $ops $j $r $e $c) (language $name $types $terms $eqs $rules))
   (let $map (Interpretation $s $ops $j $r $e $c)
     (if (== (gslt:packed-heads $ops) LNil) $map
         (let $frames (gslt:packed-frames $map (language $name $types $terms $eqs $rules) $rules)
           (if (== $frames LNil) $map
               (gslt:with-bodies (Interpretation $s $ops $j $r $e (LCons (packed-frames $frames) $c))
                 (language $name $types $terms $eqs $rules)))))))

(= (gslt:compile-route-languages $source $sourceValue $target $targetValue)
   (let* (((language $targetName $types $terms $equations $targetRules) $target)
          ((gvalue $sourceItems $sx $so $sc $sb) $sourceValue)
          ((gvalue $targetItems $tx $to $tc $tb) $targetValue)
          ($sourceTerms (gslt:language-terms $source))
          ($empty (gslt:interp-stage LNil LNil LNil LNil (gslt:stage-unordered $sourceTerms)))
          ($syntax (gslt:stage-declarations $sourceItems $targetItems $sourceTerms $terms $equations $empty))
          ($map (gslt:literal-images $syntax $sourceItems $targetItems)))
     (case $map
       (((gslt:bad $reason $origin) (gslt:refused $reason $origin))
        ($actions
         (case (gslt:transform-theory $source $sourceValue)
           (((Compiled $rules $frames $before)
             (case (gslt:transform-theory $target $targetValue)
               (((Compiled $rules2 $frames2 $after)
                 (let $positions (gslt:stage-judgments $actions $source $sourceItems $target $targetItems)
                   (case (gslt:bad-in $positions)
                     ((none (CompiledRoute (gslt:install-frames (gslt:interp-with-judgments $actions $positions) $source) $before $after))
                      ((some (gslt:bad $reason $origin)) (gslt:refused $reason $origin))))))
                ($bad $bad))))
            ($bad $bad))))))))

(= (gslt:compile-route-values $sourceName $before $targetName $after $notation)
   (case (gslt:transform-presentation $sourceName $before $notation)
     (((Presentation $source $sourceValue)
       (case (gslt:transform-presentation $targetName $after $notation)
         (((Presentation $target $targetValue)
           (gslt:compile-route-languages $source $sourceValue $target $targetValue))
          ($refused $refused))))
      ($refused $refused))))

(= (gslt:compile-route-module $parser $library $key $module $from $to $notation)
   (case (gslt:theories-of $parser $library (genv LNil) $key $module 64)
     (((Scoped $env $scope)
       (let $path (gslt:tuple-list (str:split "." $to))
         (case (gslt:lookup-theory $scope $path)
           (((some $closure)
             (case (gslt:entry-of $module $from)
               (((gentry $entry $args)
                 (case (gslt:eval $env (gscope $scope LNil) 0 (eapply $entry $args) 0)
                   (((Val $before $next)
                     (case (gslt:run-closure $env $closure (LCons $before LNil) $next)
                       (((Val $after $end) (gslt:compile-route-values (gslt:path-text $entry) $before $to $after $notation))
                        ($bad $bad))))
                    ($bad $bad))))
                ($bad $bad))))
            (none (gslt:bad "an unknown target theory" $to))))))
      ($bad $bad))))

; FROM selects the module's entry when empty. TO takes the source value as its argument.
(= (gslt:compile-transform-route $path $from $to $library)
   (case (gslt:canonical-file $path)
     ((none (gslt:refused "no module file" $path))
      ((some $key)
       (case (gslt:module-parser)
         (((gslt:parser $parser)
           (let* (($result (case (gslt:parse-module-file $parser $key)
                            (((gslt:parsed $module)
                              (let (Selected $theory $notation) (gslt:selection $from)
                                (gslt:compile-route-module $parser $library $key $module $theory $to $notation)))
                             ($bad $bad))))
                  ($closed (langdef:close-authored-parser $parser)))
             (case $result
               (((gslt:bad $reason $detail) (gslt:refused $reason $detail)) ($answer $answer)))))
          ($refused $refused)))))))

(= (gslt:stage-lookup $entries $label)
   (gslt:get-or (gslt:lookup-type $entries $label) $label))

; A family application is a term of the universe. Its head and every
; index therefore use the same interpretation as ordinary terms. Sort
; formers such as Pi carry their binding context into nested families.
(= (gslt:stage-sort $map $type) (gslt:stage-sort-in $map LNil $type))
(= (gslt:stage-sort-in $map $binders $type)
   (if (and (== (get-metatype $type) Expression) (not (== $type ())))
       (let ($head $args) (decons-atom $type)
         (case (gslt:stage-constructor $map $head)
           (((some $_) (gslt:stage-image $map $type $binders 0 True))
            (none
             (let $under (if (gslt:stage-binder-head $head) (LCons $head $binders) $binders)
               (cons-atom (gslt:stage-lookup (gslt:interp-sorts $map) $head)
                 (map-atom $args $part (gslt:stage-sort-in $map $under $part))))))))
       (gslt:stage-lookup (gslt:interp-sorts $map) $type)))
(= (gslt:stage-sorts $map LNil) LNil)
(= (gslt:stage-sorts $map (LCons $sort $rest))
   (LCons (gslt:stage-sort $map $sort) (gslt:stage-sorts $map $rest)))

(= (gslt:rendered-action $entry)
   (case $entry (((OpTemplate $_ $_ $rendered) $rendered) ($action $action))))

(= (gslt:stage-constructor $map $head)
   (case (gslt:lookup-type (gslt:interp-ops $map) $head)
     (((some $op) (some (gslt:rendered-action $op)))
      ($other $other))))

(= (gslt:binder-label $head)
   (if (== $head lam) (some none)
       (if (== (get-metatype $head) Symbol)
           (let* (($text (repr $head))
                  ($len (str:byte-length $text)))
             (if (and (> $len 1) (str:ends-with $text "."))
                 (some (some (str:byte-slice $text 0 (- $len 1))))
                 none))
           none)))

(= (gslt:stage-binder-head $head)
   (case (gslt:binder-label $head) (((some $_) True) (none False))))

(= (gslt:binder-form $term)
   (if (and (== (get-metatype $term) Expression) (not (== $term ())))
       (let ($head $tail) (decons-atom $term)
         (if (and (not (== $tail ())) (== (cdr-atom $tail) ()))
             (case (gslt:binder-label $head)
               (((some $label) (some (Binder $head $label (car-atom $tail))))
                (none none)))
             none))
       none))

(= (gslt:binder-env-index $name LNil $index) none)
(= (gslt:binder-env-index $name (LCons (some $label) $rest) $index)
   (if (== $name $label) (some $index) (gslt:binder-env-index $name $rest (+ $index 1))))
(= (gslt:binder-env-index $name (LCons none $rest) $index)
   (gslt:binder-env-index $name $rest (+ $index 1)))

; Display labels on native binders are presentation only. Alpha-canonical
; comparison maps every native binder to anonymous de Bruijn form.
(= (gslt:alpha-canon-list $env LNil) LNil)
(= (gslt:alpha-canon-list $env (LCons $item $rest))
   (LCons (gslt:alpha-canon $env $item) (gslt:alpha-canon-list $env $rest)))

(= (gslt:alpha-canon $env $term)
   (case (gslt:binder-form $term)
     (((some (Binder $head $label $body))
       (lam (gslt:alpha-canon (LCons $label $env) $body)))
      (none
       (if (and (== (get-metatype $term) Expression) (not (== $term ())))
           (let ($head $tail) (decons-atom $term)
             (cons-atom (gslt:alpha-canon $env $head)
               (gslt:list-to-tuple (gslt:alpha-canon-list $env (gslt:tuple-list $tail)))))
           (if (== (get-metatype $term) Symbol)
               (case (gslt:binder-env-index (repr $term) $env 0)
                 (((some $index) (gslt:bound-index-atom $index))
                  (none $term)))
               $term))))))

(= (gslt:alpha-eq $left $right)
   (== (gslt:alpha-canon LNil $left) (gslt:alpha-canon LNil $right)))

; When extracting a subterm from inside walked binders, replace occurrences
; of those stripped binder names with their de Bruijn indices while keeping
; inner binder labels and shadowed inner variables intact.
(= (gslt:close-walked-list $env $inner LNil) LNil)
(= (gslt:close-walked-list $env $inner (LCons $item $rest))
   (LCons (gslt:close-walked-names $env $inner $item)
          (gslt:close-walked-list $env $inner $rest)))

(= (gslt:close-walked-names $env $inner $term)
   (if (== $env LNil) $term
       (case (gslt:binder-form $term)
         (((some (Binder $head $label $body))
           (cons-atom $head (cons-atom (gslt:close-walked-names (LCons $label $env) (+ $inner 1) $body) ())))
          (none
           (if (and (== (get-metatype $term) Expression) (not (== $term ())))
               (let ($head $tail) (decons-atom $term)
                 (cons-atom (gslt:close-walked-names $env $inner $head)
                   (gslt:list-to-tuple (gslt:close-walked-list $env $inner (gslt:tuple-list $tail)))))
               (if (== (get-metatype $term) Symbol)
                   (case (gslt:binder-env-index (repr $term) $env 0)
                     (((some $index) (if (< $index $inner) $term (gslt:bound-index-atom $index)))
                      (none $term)))
                   $term)))))))

(= (gslt:stage-arguments-image $map $binders $opened $ordered LNil) LNil)
(= (gslt:stage-arguments-image $map $binders $opened $ordered (LCons $term $rest))
   (LCons (gslt:stage-image $map $term $binders $opened $ordered)
          (gslt:stage-arguments-image $map $binders $opened $ordered $rest)))
(= (gslt:stage-term-arguments $map $binders $opened $args)
   (gslt:stage-arguments-image $map $binders $opened True $args))

(= (gslt:close-stage-member LNil $term) $term)
(= (gslt:close-stage-member (LCons $binder $rest) $term)
   (gslt:close-stage-member $rest (cons-atom $binder (cons-atom $term ()))))
(= (gslt:close-stage-members $binders LNil) LNil)
(= (gslt:close-stage-members $binders (LCons $member $rest))
   (LCons (gslt:close-stage-member $binders $member) (gslt:close-stage-members $binders $rest)))

(= (gslt:stage-order $args $binders $opened)
   (let $closures (gslt:list-to-tuple (gslt:close-stage-members $binders $args))
     (case (tcalc:collection-order $closures $opened)
       (((CollectionOrder $positions) (gslt:tuple-list $positions))
        ($other (gslt:bad "the collection order could not be read" $other))))))

(= (gslt:stage-arrange $args LNil) LNil)
(= (gslt:stage-arrange $args (LCons $i $rest))
   (let (some $arg) (gslt:nth $args $i)
     (LCons $arg (gslt:stage-arrange $args $rest))))
(= (gslt:stage-arrange $args (gslt:bad $reason $detail))
   (LCons (gslt:bad $reason $detail) LNil))

(= (gslt:stage-pack $head (splice $type) $args)
   (case $args
     (((LCons $field LNil)
       (if (and (== (get-metatype $field) Expression) (not (== $field ())))
           (if (== (car-atom $field) $type)
               (cons-atom $head (cdr-atom $field))
               (cons-atom $head (cons-atom (@rest $field) ())))
           (cons-atom $head (cons-atom (@rest $field) ()))))
      ($_ (gslt:bad "a collection wrapper needs one operand" $head)))))
(= (gslt:stage-pack $head bare $args)
   (cons-atom $head (gslt:list-to-tuple $args)))
(= (gslt:stage-pack $head (wrapped $type) $args)
   (cons-atom $head (cons-atom (cons-atom $type (gslt:list-to-tuple $args)) ())))

(= (gslt:apply-template $head $arity $body $args)
   (if (== (gslt:length $args) $arity)
       (if (== $arity 0) $body (cons-atom @apply (cons-atom $body (gslt:list-to-tuple $args))))
       (gslt:bad "a derived operation has the wrong number of operands" $head)))

(= (gslt:stage-application $map $head $args)
   (case (gslt:stage-constructor $map $head)
     (((some (Ctor $new (byname $before $after)))
       (if (gslt:fits-arguments (byname $before $after) $args)
           (cons-atom $new (gslt:list-to-tuple (if (== $before $after) $args
             (gslt:map-arguments (byname $before $after) $args))))
           (gslt:bad "a transported constructor occurrence has the wrong arity" $head)))
      ((some (Ctor $new (collect $kind $shape)))
       (if (gslt:fits-arguments (collect $kind $shape) $args)
           (gslt:stage-pack $new $shape $args)
           (gslt:bad "a transported binary constructor needs two operands" $head)))
      ((some (Ctor $new (members $shape))) (gslt:stage-pack $new $shape $args))
      ((some (Ctor $new $other)) (gslt:bad "this constructor replacement has no argument map" ($head $new)))
      ((some (DerivedTemplate $arity $body)) (gslt:apply-template $head $arity $body $args))
      ((some (MemberTemplate $kind $names $body $roles))
       (gslt:member-application $head $kind $names $body $roles $args))
      ((some (gslt:bad $why $detail)) (gslt:bad $why $detail))
      (none (cons-atom (if (== (get-metatype $head) Expression) (gslt:stage-sort $map $head) $head)
                       (gslt:list-to-tuple $args))))))

(= (gslt:stage-image $map $term $binders $opened $ordered)
   (case $term
     ((((Free $sort) $name) ((Free (gslt:stage-sort $map $sort)) $name))
      ($other
       (if (and (== (get-metatype $term) Expression) (not (== $term ())))
           (let* ((($head $args) (decons-atom $term))
                  ($under (if (gslt:stage-binder-head $head) (LCons $head $binders) $binders))
                  ($values (gslt:stage-arguments-image $map $under $opened $ordered (gslt:tuple-list $args)))
                  ($arranged (if $ordered
                                 (gslt:stage-members (gslt:stage-kind $map $head) $values $binders $opened)
                                 $values)))
             (gslt:stage-application $map $head $arranged))
           $term)))))

(= (gslt:stage-value $map $term $binders $opened)
   (gslt:stage-image $map $term $binders $opened True))

(= (gslt:stage-term $map $term) (gslt:stage-value $map $term LNil 0))

; A judgment retains the representative supplied by its caller. The
; computation inside the judgment addresses the ordered collection.
(= (gslt:stage-written-term $map $term) (gslt:stage-image $map $term LNil 0 False))

(= (gslt:stage-kind $map $head)
   (case $head
     (((HashBag $type) (some bag))
      ((HashSet $type) (some set))
      ; The lookup table also holds frame information and query types.
      ; Only a bare carrier may request a reordering of term arguments.
      ($other (case (gslt:lookup-type (gslt:interp-collections $map) $head)
                (((some bag) (some bag)) ((some set) (some set)) ($_ none)))))))

(= (gslt:stage-unordered-head $map $head) (not (== (gslt:stage-kind $map $head) none)))

; The carrier order places alpha-equivalent members together.
; Retain the first spelling in a set and every occurrence in a bag.
(= (gslt:stage-distinct $previous LNil) LNil)
(= (gslt:stage-distinct $previous (LCons $v $rest))
   (let $tail (gslt:stage-distinct (some $v) $rest)
     (case $previous
       ((none (LCons $v $tail))
        ((some $p) (if (gslt:alpha-eq $p $v) $tail (LCons $v $tail)))))))

(= (gslt:stage-members none $values $binders $opened) $values)
(= (gslt:stage-members (some $kind) $values $binders $opened)
   (let $ordered (gslt:stage-arrange $values (gslt:stage-order $values $binders $opened))
     (if (== $kind set) (gslt:stage-distinct none $ordered) $ordered)))

(= (gslt:stage-port $map $head $port)
   (case (gslt:stage-constructor $map $head)
     (((some (Ctor $new (byname $old $next)))
       (case (gslt:nth $old $port)
         (((some $name)
           (gslt:get-or (gslt:index-of $name $next 0)
             (gslt:bad "the target constructor lost a proof port" ($head $port))))
          (none (gslt:bad "the source constructor has no such proof port" ($head $port))))))
      ((some (Ctor $new (collect $kind $shape)))
       (if (or (== $port 0) (== $port 1)) $port
           (gslt:bad "the source binary constructor has no such proof port" ($head $port))))
      ((some (Ctor $new (members $shape))) $port)
      ((some (Ctor $new $other)) (gslt:bad "a constructor has no mapped positions" ($head $new)))
      (none $port))))

; The two permutations carry the same occurrences in their source order.
(= (gslt:stage-positions $map $args $binders $opened)
   (let* (($old (gslt:stage-term-arguments (gslt:interp-identity $map) $binders $opened $args))
          ($new (gslt:stage-term-arguments $map $binders $opened $args))
          ($orders (Positions (gslt:stage-order $old $binders $opened) (gslt:stage-order $new $binders $opened))))
     (case (gslt:bad-in $orders) (((some $bad) $bad) (none $orders)))))

(= (gslt:stage-position (Positions $old $new) $slot)
   (case (gslt:nth $old $slot)
     (((some $original)
       (case (gslt:index-of $original $new 0)
         (((some $image) (AtMember $original $image))
          (none (gslt:bad "the image lost a collection member" $original)))))
      (none (gslt:bad "the source has no such member" $slot)))))

(= (gslt:stage-selector $port False) $port)
(= (gslt:stage-selector $port True) (keep $port))

(= (gslt:stage-descend $map $args $original $selector $rest $binders $opened)
   (case (gslt:nth $args $original)
     (((some $child) (LCons $selector (gslt:stage-address $map $child $rest $binders $opened)))
      (none (LCons (gslt:bad "the source witness address has no such port" $original) LNil)))))

(= (gslt:stage-member-port $map $args $port $keeps $rest $binders $opened)
   (case (gslt:stage-positions $map $args $binders $opened)
     (((Positions $old $new)
       (case (gslt:stage-position (Positions $old $new) $port)
         (((AtMember $original $image)
           (gslt:stage-descend $map $args $original (gslt:stage-selector $image $keeps) $rest $binders $opened))
          ($bad (LCons $bad LNil)))))
      ($bad (LCons $bad LNil)))))

(= (gslt:stage-cut-insert $choice LNil) (LCons $choice LNil))
(= (gslt:stage-cut-insert (Selection $i $keeps) (LCons (Selection $j $kept) $rest))
   (if (< $i $j)
       (LCons (Selection $i $keeps) (LCons (Selection $j $kept) $rest))
       (LCons (Selection $j $kept) (gslt:stage-cut-insert (Selection $i $keeps) $rest))))

(= (gslt:stage-cut-choice $positions $port $keeps $rest)
   (case (gslt:stage-position $positions $port)
     (((AtMember $original $image) (gslt:stage-cut-insert (Selection $image $keeps) $rest))
      ($bad (LCons $bad LNil)))))

(= (gslt:stage-cut-choices $positions LNil) LNil)
(= (gslt:stage-cut-choices $positions (LCons $port $rest))
   (let $tail (gslt:stage-cut-choices $positions $rest)
     (case $port
       (((keep $i) (gslt:stage-cut-choice $positions $i True $tail))
        ($other (gslt:stage-cut-choice $positions $port False $tail))))))

(= (gslt:stage-cut-selectors LNil) LNil)
(= (gslt:stage-cut-selectors (LCons (Selection $port $keep) $rest))
   (LCons (gslt:stage-selector $port $keep) (gslt:stage-cut-selectors $rest)))

(= (gslt:stage-cut $map $args $ports $binders)
   (case (gslt:stage-positions $map $args $binders (gslt:length $binders))
     (((Positions $old $new)
       (cons-atom cut (gslt:list-to-tuple (gslt:stage-cut-selectors
         (gslt:stage-cut-choices (Positions $old $new) (gslt:tuple-list $ports))))))
      ($bad $bad))))

(= (gslt:stage-address $map $term LNil $binders $opened) LNil)
(= (gslt:stage-address $map $term (LCons $port $rest) $binders $opened)
   (if (and (== (get-metatype $term) Expression) (not (== $term ())))
       (let* ((($head $children) (decons-atom $term))
              ($args (gslt:tuple-list $children))
              ($under (if (gslt:stage-binder-head $head) (LCons $head $binders) $binders)))
         (case $port
           (((keep $i) (gslt:stage-member-port $map $args $i True $rest $under $opened))
            ((segment $start $width) (LCons $port LNil))
            ($other
             (if (== (get-metatype $port) Expression)
                 (let ($kind $parts) (decons-atom $port)
                   (LCons (gslt:stage-cut $map $args $parts $under) LNil))
                 (if (gslt:stage-unordered-head $map $head)
                     (gslt:stage-member-port $map $args $port False $rest $under $opened)
                     (gslt:stage-descend $map $args $port (gslt:stage-port $map $head $port) $rest $under $opened)))))))
       (LCons (gslt:bad "a proof address descends into a leaf" $term) LNil)))

(= (gslt:stage-rule $map $action $label)
   (gslt:stage-lookup (if (== $action rewrite) (gslt:interp-rules $map) (gslt:interp-equations $map)) $label))

(= (gslt:stage-packs LNil) False)
(= (gslt:stage-packs (LCons ($name $action) $rest))
   (case $action
     (((Ctor $_ (collect $_ $_)) True)
      ((Ctor $_ (members (wrapped $_))) True)
      ((Ctor $_ (members (splice $_))) True)
      ((OpTemplate $_ $_ (Ctor $_ (members $_))) True)
      ($_ (gslt:stage-packs $rest)))))

(= (gslt:stage-inner-ports $map $head $ports)
   (case (gslt:stage-constructor $map $head)
     (((some (Ctor $new (collect $_ (wrapped $type)))) (LCons 0 $ports))
      ((some (Ctor $new (members (wrapped $type)))) (LCons 0 $ports))
      ((some (Ctor $new (members (splice $type)))) (case $ports (((LCons 0 $inside) $inside) ($_ $ports))))
      ($other $ports))))

(= (gslt:stage-written-port $map $head $args $port $keeps $rest)
   (case (gslt:nth $args $port)
     (((some $child) (LCons (gslt:stage-selector (gslt:stage-port $map $head $port) $keeps)
                       (gslt:stage-written-path $map $child $rest)))
      (none (LCons (gslt:bad "the representative has no such port" $port) LNil)))))

(= (gslt:stage-written-path $map $term LNil) LNil)
(= (gslt:stage-written-path $map $term (LCons $port $rest))
   (let* ((($head $children) (decons-atom $term)) ($args (gslt:tuple-list $children))
          ($next (case $port
            (((keep $i) (gslt:stage-written-port $map $head $args $i True $rest))
             ($other (if (== (get-metatype $port) Expression) (LCons $port LNil)
                         (gslt:stage-written-port $map $head $args $port False $rest)))))))
     (gslt:stage-inner-ports $map $head $next)))

; An address can still name a place in a written representative after its
; grouping or member order disappears in the target normal form.
(= (gslt:stage-representative-place $map $written $ports $binders $opened)
   (LCons (in (gslt:stage-image $map $written $binders $opened False))
          (gslt:stage-written-path $map $written $ports)))

(= (gslt:stage-fixed-sorts LNil) True)
(= (gslt:stage-fixed-sorts (LCons ($old $new) $rest))
   (and (== $old $new) (gslt:stage-fixed-sorts $rest)))

; The fields of a named constructor can be permuted as whole
; subpatterns. Packing a new carrier can change the matching problem.
; A context may copy the whole input at several declared splices.
; Each copy still performs the local match under the receiving head.
(= (gslt:template-child $node LNil) $node)
(= (gslt:template-child $node (LCons $i $tail))
   (case $node
     (((apply $_ $children)
       (case (gslt:nth $children $i)
         (((some $next) (gslt:template-child $next $tail)) (none none))))
      ($_ none))))

(= (gslt:splice-heads $name $body LNil) LNil)
(= (gslt:splice-heads $name $body (LCons ($path $role) $rest))
   (let $tail (gslt:splice-heads $name $body $rest)
     (if (== $role splice)
         (case (gslt:template-child $body $path)
           (((apply $head (LCons (fvar $name) LNil)) (LCons $head $tail))
            ($_ (LCons none $tail))))
         $tail)))

(= (gslt:selection-action $action)
   (case (gslt:rendered-action $action)
     (((MemberTemplate $_ (LCons $name LNil) $body $roles)
       (case (gslt:dedup (gslt:splice-heads $name $body $roles))
         (((LCons $head LNil) (if (== $head none) changed (Ctor $head (members bare))))
          ($_ changed))))
      ($other $other))))

; A binary operation may acquire a collection match. Ask only for
; the argument positions of the constructors whose ports are packed.
(= (gslt:packed-heads LNil) LNil)
(= (gslt:packed-heads (LCons ($name $action) $rest))
   (let $tail (gslt:packed-heads $rest)
     (case (gslt:selection-action $action)
       (((Ctor $_ (collect $_ $_)) (LCons $name $tail))
        ($_ $tail)))))

(= (gslt:selection-request $map)
   (case (gslt:packed-heads (gslt:interp-ops $map))
     ((LNil selections)
      ($names (cons-atom selections (gslt:list-to-tuple $names))))))

(= (gslt:selection-layout LNil) fixed)
(= (gslt:selection-layout (LCons ($name $action) $rest))
   (let $tail (gslt:selection-layout $rest)
     (if (== $tail changed) changed
         (case (gslt:selection-action $action)
           (((Ctor $head (byname $before $after))
             (if (and (== $name $head) (== $before $after)) $tail reindex))
            ((Ctor $head (members bare)) (if (== $name $head) $tail reindex))
            ((Ctor $_ (members (wrapped $_))) reindex)
            ((Ctor $_ (members (splice $_))) reindex)
            ((Ctor $_ (collect $_ $_)) reindex)
            ((DerivedTemplate $_ $_) reindex)
            ($other changed))))))

(= (gslt:for-replay (Interpretation $s $h $j $r $e $c) $target)
   (Interpretation $s $h $j $r $e (LCons (receiving-program $target) $c)))

; A derived operation is applied by its template: the image of an
; occurrence with operands is the redex (@apply F a ...), which the
; receiving program reduces. The template's named binders take their
; operands all at once. Below a binder of the body an operand's free
; indices move one binder deeper, and a body binder whose name an
; operand mentions is renamed first, so nothing is captured. An index of
; the body that reaches a template binder takes its operand; one that
; reaches past them moves out by the number of binders removed.
(= (gslt:reduce-images LNil) LNil)
(= (gslt:reduce-images (LCons $term $rest))
   (LCons (gslt:reduce-image $term) (gslt:reduce-images $rest)))

(= (gslt:reduce-image $term)
   (if (and (== (get-metatype $term) Expression) (not (== $term ())))
       (let $parts (gslt:reduce-images (gslt:tuple-list $term))
         (case $parts
           (((LCons @apply (LCons $function $operands))
             (case (gslt:apply-binders $function $operands)
               (((some $reduct) (gslt:reduce-image $reduct))
                (none (gslt:list-to-tuple $parts)))))
            ($_ (gslt:list-to-tuple $parts)))))
       $term))

(= (gslt:apply-binders $function $operands)
   (case (gslt:template-parameters $function $operands LNil)
     (((some (TemplateParameters $params $body))
       (some (gslt:substitute-operands $params LNil 0 $body)))
      (none none))))

; The template's binders with their operands, innermost first: the
; binder an index 0 of the body reaches.
(= (gslt:template-parameters $function LNil $params)
   (some (TemplateParameters $params $function)))
(= (gslt:template-parameters $function (LCons $operand $rest) $params)
   (case (gslt:binder-form $function)
     (((some (Binder $_ (some $name) $body))
       (gslt:template-parameters $body $rest (LCons (TemplateParameter $name $operand) $params)))
      ($_ none))))

; $hidden holds the names that binders of the body rebind; $depth counts
; the binders of the body crossed so far.
(= (gslt:substitute-operands $params $hidden $depth $term)
   (case (gslt:binder-form $term)
     (((some (Binder $head (some $inner) $body))
       (let $shadow (LCons $inner $hidden)
         (if (gslt:operands-mention $inner $params)
             (let $fresh (gslt:fresh-operand-label $inner $params $body)
               (gslt:rebind (parse (str:concat $fresh "."))
                 (gslt:substitute-operands $params $shadow (+ $depth 1)
                   (gslt:rename-free $inner (parse $fresh) $body))))
             (gslt:rebind $head (gslt:substitute-operands $params $shadow (+ $depth 1) $body)))))
      ((some (Binder $head none $body))
       (gslt:rebind $head (gslt:substitute-operands $params $hidden (+ $depth 1) $body)))
      (none
       (if (and (== (get-metatype $term) Expression) (not (== $term ())))
           (gslt:list-to-tuple
             (gslt:substitute-operands-in $params $hidden $depth (gslt:tuple-list $term)))
           (case (gslt:evidence-index $term)
             (((some $index)
               (if (< $index $depth) $term
                   (gslt:operand-reached $params $depth (- $index $depth))))
              (none
               (if (and (== (get-metatype $term) Symbol)
                        (not (gslt:hidden-name (repr $term) $hidden)))
                   (case (gslt:operand-named (repr $term) $params)
                     (((some $value) (gslt:shift-free $depth 0 $value))
                      (none $term)))
                   $term)))))))))

(= (gslt:substitute-operands-in $params $hidden $depth LNil) LNil)
(= (gslt:substitute-operands-in $params $hidden $depth (LCons $term $rest))
   (LCons (gslt:substitute-operands $params $hidden $depth $term)
          (gslt:substitute-operands-in $params $hidden $depth $rest)))

(= (gslt:operand-reached LNil $depth $reach) (gslt:bound-index-atom (+ $depth $reach)))
(= (gslt:operand-reached (LCons (TemplateParameter $_ $value) $rest) $depth $reach)
   (if (== $reach 0) (gslt:shift-free $depth 0 $value)
       (gslt:operand-reached $rest $depth (- $reach 1))))

(= (gslt:operand-named $name LNil) none)
(= (gslt:operand-named $name (LCons (TemplateParameter $label $value) $rest))
   (if (== $label $name) (some $value) (gslt:operand-named $name $rest)))

(= (gslt:hidden-name $name LNil) False)
(= (gslt:hidden-name $name (LCons $label $rest))
   (if (== $label $name) True (gslt:hidden-name $name $rest)))

(= (gslt:operands-mention $name LNil) False)
(= (gslt:operands-mention $name (LCons (TemplateParameter $_ $value) $rest))
   (if (gslt:mentions-name $name $value) True (gslt:operands-mention $name $rest)))

; A fresh name occurs in no operand and nowhere in the body, not even as
; a binder, and is no template binder's name.
(= (gslt:fresh-operand-label $label $params $body)
   (let $next (str:concat $label "r")
     (if (or (gslt:operands-mention $next $params)
             (or (gslt:mentions-name $next $body)
                 (or (gslt:mentions-name (str:concat $next ".") $body)
                     (case (gslt:operand-named $next $params)
                       (((some $_) True) (none False))))))
         (gslt:fresh-operand-label $next $params $body)
         $next)))

; Rename the free occurrences of a name to one that occurs nowhere.
(= (gslt:rename-free $old $new $term)
   (case (gslt:binder-form $term)
     (((some (Binder $head (some $inner) $body))
       (if (== $inner $old) $term (gslt:rebind $head (gslt:rename-free $old $new $body))))
      ((some (Binder $head none $body)) (gslt:rebind $head (gslt:rename-free $old $new $body)))
      (none
       (if (and (== (get-metatype $term) Expression) (not (== $term ())))
           (gslt:list-to-tuple (gslt:rename-free-in $old $new (gslt:tuple-list $term)))
           (if (and (== (get-metatype $term) Symbol) (== (repr $term) $old)) $new $term))))))
(= (gslt:rename-free-in $old $new LNil) LNil)
(= (gslt:rename-free-in $old $new (LCons $term $rest))
   (LCons (gslt:rename-free $old $new $term) (gslt:rename-free-in $old $new $rest)))

(= (gslt:rebind $head $body) (cons-atom $head (cons-atom $body ())))

; A de Bruijn index counts every enclosing binder, named or anonymous.
(= (gslt:shift-free $by $cutoff $term)
   (case (gslt:binder-form $term)
     (((some (Binder $head $_ $body)) (gslt:rebind $head (gslt:shift-free $by (+ $cutoff 1) $body)))
      (none
       (if (and (== (get-metatype $term) Expression) (not (== $term ())))
           (gslt:list-to-tuple (gslt:shift-free-in $by $cutoff (gslt:tuple-list $term)))
           (case (gslt:evidence-index $term)
             (((some $index) (if (< $index $cutoff) $term (gslt:bound-index-atom (+ $index $by))))
              (none $term))))))))
(= (gslt:shift-free-in $by $cutoff LNil) LNil)
(= (gslt:shift-free-in $by $cutoff (LCons $term $rest))
   (LCons (gslt:shift-free $by $cutoff $term) (gslt:shift-free-in $by $cutoff $rest)))

(= (gslt:mentions-name $name $term)
   (if (and (== (get-metatype $term) Expression) (not (== $term ())))
       (gslt:mentions-name-in $name (gslt:tuple-list $term))
       (and (== (get-metatype $term) Symbol) (== (repr $term) $name))))
(= (gslt:mentions-name-in $name LNil) False)
(= (gslt:mentions-name-in $name (LCons $term $rest))
   (if (gslt:mentions-name $name $term) True (gslt:mentions-name-in $name $rest)))

(= (gslt:any-redex LNil) False)
(= (gslt:any-redex (LCons $term $rest))
   (if (gslt:redex-in $term) True (gslt:any-redex $rest)))
(= (gslt:redex-in $term)
   (if (and (== (get-metatype $term) Expression) (not (== $term ())))
       (if (== (car-atom $term) @apply) True (gslt:any-redex (gslt:tuple-list $term)))
       False))

; Map the original slots before the receiving carrier removes units,
; splices nested occurrences, orders its members and identifies set
; elements. Several slots can now have the same source or target. The
; carrier orders reduced members, so the images are reduced first; an
; image that stays a redex has no receiving order.
(= (gslt:selection-plan $projection $map $owner $opened (Carrier $head $args $binders))
   (let* (($images (gslt:reduce-images (gslt:stage-arguments-image $map $binders $opened False $args)))
          ($closed (if (gslt:any-redex $images) (gslt:bad choice-order $head)
                       (gslt:list-to-tuple (gslt:close-stage-members $binders $images))))
          ($mapped (case (gslt:stage-constructor $map $head)
                  (((some $op)
                    (case (gslt:selection-action $op)
                      (((Ctor $name (members bare)) $name)
                       ((Ctor $_ (members (wrapped $type))) $type)
                       ((Ctor $name (collect $_ bare)) $name)
                       ((Ctor $_ (collect $_ (wrapped $type))) $type)
                       ($_ (gslt:bad choice-order $head)))))
                   (none (if (== (get-metatype $head) Expression) (gslt:stage-sort $map $head) $head))
                   ($_ (gslt:bad choice-order $head)))))
          ($new (case $owner
                  ((none $mapped)
                   ((some $type $name) (if (== $mapped $type) $name (gslt:bad choice-order $head)))))))
     (case (gslt:lookup-type (gslt:interp-collections $map) receiving-program)
       (((some $program)
         (case (gslt:bad-in ($new $closed))
           ((none (case (tcalc:collection-order $closed
                      ($projection (scope $opened (- (gslt:length $binders) $opened)) $new $program))
                    (((FieldImage $kind $shape $modes $slots)
                      (Plan $kind $shape (gslt:tuple-list $modes) (gslt:tuple-list $slots)))
                     ((MatchImage $kind $form $modes $slots)
                      (MatchPlan $kind $form (gslt:tuple-list $modes) (gslt:tuple-list $slots)))
                     ($_ (gslt:bad choice-order $head)))))
            ((some $bad) $bad))))
        (none (gslt:bad choice-order $head))))))

; In a literal carrier the declaration fixes field order. An earlier
; answer can supply one of its fields. A singleton image then uses the
; receiving member's mode, and an empty or plural image uses a group.
(= (gslt:field-ranks LNil $uses) LNil)
(= (gslt:field-ranks (LCons (Slot $i $key) $tail) $uses)
   (let $ranks (gslt:field-ranks $tail $uses)
     (case (gslt:lookup-type $uses $i)
       ((none $ranks) ((some $_) (LCons $key $ranks))))))

(= (gslt:receiving-fields $modes $slots LNil) LNil)
(= (gslt:receiving-fields $modes $slots (LCons $step $tail))
   (let* ((($role $uses) (decons-atom $step))
          ($field (case $role
            (((supplied $_ $rest)
              (case (gslt:dedup (gslt:field-ranks $slots (gslt:tuple-list $uses)))
                (((LCons $rank LNil)
                  (let (some $mode) (gslt:nth $modes $rank)
                    (if (== $mode nested) (nested $rest) $mode)))
                 ($_ group))))
             ($_ $role)))))
     (LCons (cons-atom $field $uses) (gslt:receiving-fields $modes $slots $tail))))

(= (gslt:fixed-tail LNil) True)
(= (gslt:fixed-tail (LCons $field $tail))
   (and (== (car-atom $field) member) (gslt:fixed-tail $tail)))

; A fixed tail can force the width of a nested match. Otherwise the
; vector chooses a prefix. A bag or set offers member choices followed
; by a group branch when there are at least two member choices.
(= (gslt:receiving-mode $kind $field $tail $count)
   (case $field
     (((nested $rest)
       (if (and (not (== $kind set))
                (and (== $rest 0) (and (== $count (+ 1 (gslt:length $tail))) (gslt:fixed-tail $tail))))
           member
           (if (or (and (== $kind set) (> $count 0)) (and (== $kind bag) (> $count 1)))
               nested group)))
      ($_ $field))))

; Dispositions 0, 1, 2 mean skip, consume, select and retain. If
; source occurrences disagree, their single image belongs to both
; the selected group and the remainder.
(= (gslt:join-selection $key $action LNil) (LCons (AtKey $key $action) LNil))
(= (gslt:join-selection $key $action (LCons (AtKey $next $other) $rest))
   (if (== $key $next)
       (LCons (AtKey $key (if (== $action $other) $action 2)) $rest)
       (LCons (AtKey $key $action) (LCons (AtKey $next $other) $rest))))

(= (gslt:partition-selection LNil $uses) (Pair LNil LNil))
(= (gslt:partition-selection (LCons (Slot $i $key) $tail) $uses)
   (let* (((Pair $ordered $rest) (gslt:partition-selection $tail $uses))
          ($action (gslt:get-or (gslt:lookup-type $uses $i) 0)))
     (Pair (gslt:join-selection $key $action $ordered)
           (if (== $action 1) $rest (LCons (Slot $i $key) $rest)))))

; Read the mask and identify singleton groups. The latter have a
; dedicated branch when the nested pattern tries single members first.
(= (gslt:selection-mask LNil $i $hits $mask)
   (Mask $i $hits (gslt:reverse $mask)))
(= (gslt:selection-mask (LCons (AtKey $_ $action) $tail) $i $hits $mask)
   (gslt:selection-mask $tail (+ $i 1)
     (if (== $action 0) $hits (LCons (Selected $i $action) $hits))
     (LCons $action $mask)))

(= (gslt:selection-digits $kind $field (Mask $count $hits $mask))
   (let $miss (LCons (gslt:bad choice-order $mask) LNil)
     (if (== $kind vector)
         (if (== $field group)
             (if (> $count 0) (LCons (gslt:length $hits) LNil) LNil)
             (case $hits (((LCons (Selected 0 1) LNil) LNil) ($_ $miss))))
         (let $width (if (== $kind set) (* 2 $count) $count)
           (if (== $field group) $mask
               (case $hits
                 (((LCons (Selected $i $action) LNil)
                   (if (== $width 1) LNil
                       (LCons (if (== $kind set) (+ (* 2 $i) (- $action 1)) $i) LNil)))
                  ($_ (if (== $field nested) (LCons $width $mask) $miss)))))))))

(= (gslt:selection-fields $kind $slots LNil) LNil)
(= (gslt:selection-fields $kind $slots (LCons $step $tail))
   (let* ((($field $uses) (decons-atom $step))
          ((Pair $ordered $remaining) (gslt:partition-selection $slots (gslt:tuple-list $uses)))
          ($role (gslt:receiving-mode $kind $field $tail (gslt:length $ordered)))
          ($digits (gslt:selection-digits $kind $role (gslt:selection-mask $ordered 0 LNil LNil))))
     (gslt:append $digits (gslt:selection-fields $kind $remaining $tail))))

; An ordinary argument has exactly one source position. A flat
; image may turn that position into a whole group or its unit.
; A wrapped image matches one member per written field.
(= (gslt:operand-fields $shape LNil) LNil)
(= (gslt:operand-fields $shape (LCons $step $tail))
   (let* ((($role $uses) (decons-atom $step))
          ($mode (if (== $shape fixed) member (if (== $role member) (supplied member 0) $role))))
     (LCons (cons-atom $mode $uses) (gslt:operand-fields $shape $tail))))

(= (gslt:selection-block $map $owner $block)
   (let* ((($kind $parts) (decons-atom $block))
          (($opened $rest) (decons-atom $parts))
          (($value $fields) (decons-atom $rest))
          ($sequence (gslt:tuple-list $fields))
          ($projection (if (== $kind ordered) operands fields)))
     (case (gslt:selection-plan $projection $map $owner $opened (gslt:read-carrier $value))
       (((Plan $received $shape $modes $slots)
         (if (or (== $kind $received) (== $kind ordered))
             (let $source (if (== $kind ordered) (gslt:operand-fields $shape $sequence) $sequence)
               (gslt:selection-fields $received $slots (gslt:receiving-fields $modes $slots $source)))
             (LCons (gslt:bad choice-order $value) LNil)))
        ($bad (LCons $bad LNil))))))

; Read the preorder of the matching walk as a tree. A child of a
; supplied value belongs to the corresponding pattern slot, even when
; that slot moves, disappears or contributes several target members.
(= (gslt:match-tree LNil) (Visit none LNil))
(= (gslt:match-tree (LCons $block $rest))
   (let $tree (gslt:match-tree $rest)
     (case $block
       (((within $ports $body)
         (gslt:insert-visit (gslt:receipt-fields ports $ports) $body $tree))
        ($root (gslt:insert-visit LNil $root $tree))))))

(= (gslt:insert-visit LNil $body (Visit $_ $children)) (Visit (some $body) $children))
(= (gslt:insert-visit (LCons $port $path) $body (Visit $root $children))
   (case $children
     (((LCons ($port $child) $rest)
       (Visit $root (LCons ($port (gslt:insert-visit $path $body $child)) $rest)))
      ($_ (Visit $root (LCons ($port (gslt:insert-visit $path $body (Visit none LNil))) $children))))))

; The child order of an ordinary constructor follows the mapped ports.
; Inside a supplied value keep the old index until the parent is rebuilt.
(= (gslt:visit-port $map $part)
   (case $part
     (((field $head $i) (gslt:stage-port $map $head $i))
      ((element $_ $_ $i) $i)
      ($index (- $index 1)))))

(= (gslt:place-visit $i $node LNil) (LCons ($i $node) LNil))
(= (gslt:place-visit $i $node (LCons ($j $other) $rest))
   (if (< $i $j)
       (LCons ($i $node) (LCons ($j $other) $rest))
       (LCons ($j $other) (gslt:place-visit $i $node $rest))))

; A wrapped carrier occurs at port zero of its owner. When that
; wrapper disappears, apply the receiving owner's collection laws
; to this occurrence alone. Other carriers of the same type can
; still be wrapped.
(= (gslt:slot-carrier $map $port)
   (case $port
     (((field $head 0)
       (case (gslt:stage-constructor $map $head)
         (((some (Ctor $new (members (splice $type)))) (some $type $new))
          ($_ none))))
      ($_ none))))

(= (gslt:move-visits $map LNil) LNil)
(= (gslt:move-visits $map (LCons ($port $tree) $rest))
   (gslt:place-visit (gslt:visit-port $map $port)
     (gslt:move-visit $map (gslt:slot-carrier $map $port) $tree) (gslt:move-visits $map $rest)))

(= (gslt:visit-digits LNil) LNil)
(= (gslt:visit-digits (LCons ($_ $node) $rest))
   (gslt:append (gslt:match-digits $node) (gslt:visit-digits $rest)))

(= (gslt:identity-slots $i LNil) LNil)
(= (gslt:identity-slots $i (LCons $_ $rest))
   (LCons (Slot $i $i) (gslt:identity-slots (+ $i 1) $rest)))
(= (gslt:visit-fields LNil LNil) LNil)
(= (gslt:visit-fields (LCons $mode $modes) (LCons ($j $_) $rest))
   (LCons ($mode ($j 1)) (gslt:visit-fields $modes $rest)))

; A match at a normalized collection is a permutation of its slots
; paired with a match at each selected member. Keep this structure
; available until no enclosing carrier can absorb it by flattening.
(= (gslt:match-digits (Digits $ds)) $ds)
(= (gslt:match-digits (Aligned $kind $modes $edges))
   (gslt:append
     (gslt:selection-fields $kind (gslt:identity-slots 0 $modes)
       (gslt:visit-fields $modes $edges))
     (gslt:visit-digits $edges)))
(= (gslt:match-digits (gslt:bad $why $where)) (LCons (gslt:bad $why $where) LNil))

; A field of a supplied, closed value must point to its actual
; match. A positional image uses each original member once.
(= (gslt:match-indices LNil) LNil)
(= (gslt:match-indices (LCons $field $rest))
   (let $index (case $field ((($_ ($j 1)) $j) ($_ none)))
     (LCons $index (gslt:match-indices $rest))))

(= (gslt:receivers LNil) LNil)
(= (gslt:receivers (LCons (Contribution $i $part $rank) $rest))
   (LCons (($i $part) $rank) (gslt:receivers $rest)))

; A whole member carries its child match. A spliced member sends
; each part along that child's own permutation.
(= (gslt:move-contribution (Contribution $i $part $rank) $indices $children $dest)
   (let* (((some $j) (gslt:nth $indices $i))
          ($child (gslt:get-or (gslt:lookup-type $children $i) (Digits LNil)))
          ($choice (case $part
                     ((whole (some (whole $child)))
                      ($h (case $child
                            (((Aligned $_ $_ $edges) (gslt:nth $edges $h))
                             ($_ none))))))))
     (case $choice
       (((some ($offset $proof))
         (case (gslt:lookup-type $dest ($j $offset))
           (((some $k) (some ($k $proof)))
            (none none))))
        (none none)))))

; Equal ranks are consecutive. At a shared rank, all contributions
; must name the same target with the same descendant evidence.
(= (gslt:add-match $key $edge LNil) (some (LCons ($key $edge) LNil)))
(= (gslt:add-match $key $edge (LCons ($rank $old) $rest))
   (let $next (LCons ($rank $old) $rest)
     (if (== $key $rank)
         (if (== $edge $old) (some $next) none)
         (some (LCons ($key $edge) $next)))))

(= (gslt:move-contributions LNil $indices $children $dest) (some LNil))
(= (gslt:move-contributions (LCons (Contribution $i $part $key) $rest) $indices $children $dest)
   (case (gslt:move-contribution (Contribution $i $part $key) $indices $children $dest)
     (((some $edge)
       (case (gslt:move-contributions $rest $indices $children $dest)
         (((some $tail) (gslt:add-match $key $edge $tail))
          (none none))))
      (none none))))

(= (gslt:edge-list LNil) LNil)
(= (gslt:edge-list (LCons ($_ $edge) $rest)) (LCons $edge (gslt:edge-list $rest)))

(= (gslt:match-targets LNil) LNil)
(= (gslt:match-targets (LCons ($to $_) $rest))
   (LCons $to (gslt:match-targets $rest)))

(= (gslt:pack-match $kind empty LNil LNil) (Digits LNil))
(= (gslt:pack-match $kind singleton $modes (LCons (0 $child) LNil)) $child)
(= (gslt:pack-match $kind retained $modes $edges) (Aligned $kind $modes $edges))

(= (gslt:realize-match $head $kind $form $modes $slots $indices $children $dest)
   (let $miss (gslt:bad choice-order $head)
     (case (gslt:move-contributions $slots $indices $children (gslt:receivers $dest))
       (((some $table)
         (let* (($edges (gslt:edge-list $table))
                ($actual (gslt:match-targets $edges))
                ($expected (gslt:range-from 0 (gslt:length $modes))))
           (if (if (== $kind vector) (== $expected $actual) (gslt:permutation $expected $actual))
               (gslt:pack-match $kind $form $modes $edges)
               $miss)))
        (none $miss)))))

(= (gslt:instance-visit $map $owner $opened $pattern $block $children)
   (let* ((($kind $parts) (decons-atom $block))
          (($depth $rest) (decons-atom $parts))
          (($subject $fields) (decons-atom $rest))
          ((Carrier $head $args $binders) (gslt:read-carrier $pattern))
          ($indices (gslt:match-indices (gslt:tuple-list $fields)))
          ($miss (gslt:bad choice-order $head)))
     (if (gslt:permutation (gslt:range-from 0 (gslt:length $args)) $indices)
         (let* (($left (gslt:selection-plan matching $map $owner $opened (Carrier $head $args $binders)))
                ($right (if (== $pattern $subject) $left
                            (gslt:selection-plan matching $map $owner $depth (gslt:read-carrier $subject)))))
           (case (Pair $left $right)
             (((Pair (MatchPlan $result $form $modes $slots) (MatchPlan $result $form $modes $dest))
               (if (or (== $kind $result) (== $kind ordered))
                   (gslt:realize-match $head $result $form $modes $slots $indices $children $dest)
                   $miss))
              ($_ $miss))))
         $miss)))

(= (gslt:move-visit $map $owner (Visit $entry $subtrees))
   (let $children (gslt:move-visits $map $subtrees)
     (case $entry
       (((some (instance $opened $value $block))
         (gslt:instance-visit $map $owner $opened $value $block $children))
        ((some $block)
         (Digits (gslt:append (gslt:selection-block $map $owner $block) (gslt:visit-digits $children))))
        (none (Digits (gslt:visit-digits $children)))))))

(= (gslt:selection-image $map $blocks)
   (case (gslt:selection-layout (gslt:interp-ops $map))
     ((changed (gslt:bad choice-order $blocks))
      ($_ (let $image (gslt:move-visit $map none (gslt:match-tree $blocks))
            (cons-atom choose (gslt:list-to-tuple (gslt:match-digits $image))))))))

; When every slot disappears the image has no branch to select.
(= (gslt:with-choice $place $choice)
   (if (== $choice (choose)) $place (gslt:append $place (LCons $choice LNil))))
(= (gslt:matched-use $choice $use)
   (if (== $choice (choose)) $use (matched $choice $use)))

(= (gslt:stage-choice $map $choice)
   (case $choice
     (((choose $positions)
       (if (and (== (get-metatype $positions) Expression) (not (== $positions ())))
           (if (== (car-atom $positions) positions)
               (gslt:selection-image $map (gslt:receipt-fields positions $positions))
               (gslt:bad choice-order $choice))
           (gslt:raw-choice $map $choice)))
      ($other (gslt:raw-choice $map $choice)))))

(= (gslt:raw-choice $map $choice)
   (if (and (gslt:stage-fixed-sorts (gslt:interp-sorts $map))
            (== (gslt:selection-layout (gslt:interp-ops $map)) fixed))
       $choice
       (gslt:bad choice-order $choice)))

; A choice belongs to the match at the selected subterm. It follows
; the context path, including any cut or segment. Only the path is
; used to find the context of a separately proved image.
(= (gslt:split-choice $ports)
   (case (gslt:reverse $ports)
     (((LCons $last $earlier)
       (if (and (== (get-metatype $last) Expression) (not (== $last ())))
           (if (== (car-atom $last) choose)
               (Pair (gslt:reverse $earlier) (some $last))
               (Pair $ports none))
           (Pair $ports none)))
      (LNil (Pair LNil none)))))

(= (gslt:context-path $address)
   (let (Pair $path $_) (gslt:split-choice (gslt:receipt-fields at $address)) $path))

(= (gslt:stage-place $map $source $ports $binders $opened)
   (let* (((Pair $path $match) (gslt:split-choice $ports))
          ($place (gslt:stage-location $map $source $path $binders $opened)))
     (case $match
       ((none $place)
        ((some $choice) (gslt:with-choice $place (gslt:stage-choice $map $choice)))))))

(= (gslt:stage-location $map $source $ports $binders $opened)
   (case $ports
     (((LCons (in $written) $rest) (gslt:stage-representative-place $map $written $rest $binders $opened))
      ($other (if (gslt:stage-packs (gslt:interp-ops $map))
                  (gslt:stage-representative-place $map $source $ports $binders $opened)
                  (gslt:stage-address $map $source $ports $binders $opened))))))

; Find the outermost packed hole. The prefix still uses ordinary
; context descent. Its child gets the remaining address and its own
; choice of match, recursively even when another hole is packed.
(= (gslt:packed-hole $map $frames $s $t $prefix LNil $binders $stack) none)
(= (gslt:packed-hole $map $frames $s $t $prefix (LCons $i $tail) $binders $stack)
   (if (and (and (== (get-metatype $s) Expression) (not (== $s ())))
            (and (== (get-metatype $t) Expression) (not (== $t ()))))
       (let* ((($head $args) (decons-atom $s))
              ($index (case $i (((keep $k) $k) ($_ $i)))))
         (if (== (get-metatype $index) Grounded)
          (case (Pair (gslt:nth (gslt:tuple-list $args) $index)
                     (gslt:nth (gslt:tuple-list (cdr-atom $t)) $index))
           (((Pair (some $x) (some $y))
             (case (gslt:lookup-type $frames ("frame" $head $index))
               (((some (FrameRule $name $sort))
                 (case (gslt:place-sorts $map $stack LNil)
                   (((some $domains)
                     (Hole $name $sort $s $x $y (gslt:reverse $prefix) $tail $binders
                       (gslt:stage-sorts $map $domains)))
                    (none (gslt:bad choice-order $s)))))
                (none
                 (gslt:packed-hole $map $frames $x $y (LCons $i $prefix) $tail
                   (if (gslt:stage-binder-head $head) (LCons $head $binders) $binders)
                   (LCons (EquationFrame $head $args $index) $stack))))))
            ($_ none)))
          none))
       none))

(= (gslt:split-frame $map $action $source $target $ports $binders)
   (if (== $action rewrite)
       (case (gslt:lookup-type (gslt:interp-collections $map) packed-frames)
         ((none none)
          ((some $frames)
           (let* (((Pair $path $choice) (gslt:split-choice $ports))
                  ((Pair $term $fields) (case $path
                     (((LCons (in $written) $rest) (Pair $written $rest)) ($_ (Pair $source $path))))))
             (case (gslt:packed-hole $map $frames $term $target LNil $fields $binders LNil)
               ((none none) ((gslt:bad $why $where) (gslt:bad $why $where))
                ($found (Split $term $found $choice))))))))
       none))

; A new premise reopens the entire caller telescope, including
; domains already crossed before an earlier context became a rule.
; Keep a dependent telescope intact when appending local binder fields.
(= (gslt:with-caller (Interpretation $s $ops $j $r $e $c) $domains)
   (Interpretation $s $ops $j $r $e (LCons (caller-domains $domains) $c)))

(= (gslt:extend-caller $telescope LNil) $telescope)
(= (gslt:extend-caller $telescope (LCons $d $ds))
   (let $extra (LCons $d $ds)
     (case $telescope
       ((() (Pi $d (lam (gslt:extend-caller () $ds))))
        ((Pi $sort ($binder $remaining))
         (Pi $sort ($binder (gslt:extend-caller $remaining $extra))))
        ($sorts (cons-atom sorts (gslt:list-to-tuple
                  (gslt:append (gslt:receipt-fields sorts $sorts) $extra))))))))

(= (gslt:packed-premise LNil $telescope $claim) $claim)
(= (gslt:packed-premise (LCons $head $tail) $telescope $claim)
   (scope $telescope (gslt:close-stage-member (LCons $head $tail) $claim)))

(= (gslt:packed-edge $map $binders $label $target $premises $written
      (Hole $rule $sort $pair $x $y $prefix $rest $locals $domains) $choice)
   (let* (($opened (gslt:length $binders))
          ($caller (gslt:get-or (gslt:lookup-type (gslt:interp-collections $map) caller-domains) (sorts)))
          ($telescope (gslt:extend-caller $caller $domains))
          ($closed (gslt:close-stage-member $locals $pair))
          ($digits (gslt:selection-block $map none (ordered $opened $closed (group (0 1)) (group (1 1)))))
          ($place (gslt:stage-representative-place $map $written $prefix $binders $opened))
          ($outer (gslt:with-choice $place (cons-atom choose (gslt:list-to-tuple $digits))))
          ($child (case $choice ((none $rest) ((some $c) (gslt:with-choice $rest $c)))))
          ($proof (gslt:stage-edge (gslt:with-caller $map $telescope) $x rewrite $label
                    (cons-atom at (gslt:list-to-tuple $child))
                    $y $premises $locals))
          ($before (gslt:stage-image $map $x $locals $opened False))
          ($after (gslt:stage-image $map $y $locals $opened False)))
     (rewrite $rule (cons-atom at (gslt:list-to-tuple $outer))
       (gslt:stage-image $map $target $binders $opened False)
       (premises (gslt:packed-premise $locals $telescope (step $sort $before $after (witness $proof)))))))

(= (gslt:stage-edge $map $source $action $label $address $target $premises $binders)
   (case (gslt:split-frame $map $action $source $target (gslt:receipt-fields at $address) $binders)
     (((Split $written $hole $choice)
       (gslt:packed-edge $map $binders $label $target $premises $written $hole $choice))
      ((gslt:bad $why $where) (gslt:bad $why $where))
      (none (gslt:stage-direct-edge $map $source $action $label $address $target $premises $binders)))))

(= (gslt:stage-direct-edge $map $source $action $label $address $target $premises $binders)
   (let* ((($at $ports) (decons-atom $address))
          ($opened (gslt:length $binders))
          ($rule (gslt:stage-rule $map $action $label))
          ($place (gslt:stage-place $map $source (gslt:tuple-list $ports) $binders $opened))
          ($ordered (case $place (((LCons (in $written) $rest) False) ($other True))))
          ($image (gslt:stage-image $map $target $binders $opened $ordered)))
     (if (== $rule structural) (structural $image)
         (cons-atom $action (cons-atom $rule
           (cons-atom (cons-atom at (gslt:list-to-tuple $place))
             (cons-atom $image $premises)))))))

(= (gslt:stage-inverse $target $edge)
   (case $edge (((structural $term) (structural $target)) ($other (symmetry $target $edge)))))

(= (gslt:stage-edges $map $current LNil $binders) LNil)
(= (gslt:stage-edges $map $current (LCons $edge $rest) $binders)
   (case $edge
     (((symmetry $target $underlying)
       (let (LCons $image LNil) (gslt:stage-edges $map $target (LCons $underlying LNil) $binders)
         (LCons (gslt:stage-inverse (gslt:stage-value $map $target $binders (gslt:length $binders)) $image)
                (gslt:stage-edges $map $target $rest $binders))))
      ((structural $target)
       (LCons (structural (gslt:stage-value $map $target $binders (gslt:length $binders)))
              (gslt:stage-edges $map $target $rest $binders)))
      (($action $label $address $target)
       (LCons (gslt:stage-edge $map $current $action $label $address $target () $binders)
              (gslt:stage-edges $map $target $rest $binders)))
      (($action $label $address $target $premises)
       (LCons (gslt:stage-edge $map $current $action $label $address $target
                (cons-atom (gslt:stage-citation $map $premises LNil) ()) $binders)
              (gslt:stage-edges $map $target $rest $binders)))
      ($other (LCons (gslt:bad "an unrecognized proof edge" $edge) LNil)))))

(= (gslt:stage-witness $map $source $witness $binders)
   (cons-atom witness (gslt:list-to-tuple
     (gslt:stage-edges $map $source (gslt:receipt-fields witness $witness) $binders))))

(= (gslt:stage-citations $map $claims) (gslt:stage-claims $map LNil $claims))
(= (gslt:stage-claims $map $binders LNil) LNil)
(= (gslt:stage-claims $map $binders (LCons $claim $rest))
   (LCons (gslt:stage-citation $map $claim $binders) (gslt:stage-claims $map $binders $rest)))

(= (gslt:read-carrier $value)
   (case $value
     (((scope $sorts $closed) (gslt:read-carrier-body $closed LNil))
      ($whole (gslt:read-carrier-body $whole LNil)))))

(= (gslt:read-carrier-body $value $binders)
   (case (gslt:binder-form $value)
     (((some (Binder $head $label $body))
       (gslt:read-carrier-body $body (LCons $head $binders)))
      (none
       (let ($head $parts) (decons-atom $value)
         (Carrier $head (gslt:tuple-list $parts) $binders))))))

; A bag has one key per source occurrence. A set has one per image
; class. Keep all source keys for member selection, but visit each
; target class just once. The receiver checks the resulting citations.
(= (gslt:carrier-positions $head $args $images $binders $depth)
   (let* (($old (gslt:stage-order $args $binders $depth))
          ($new (gslt:stage-order $images $binders $depth))
          ($orders (Positions $old $new)))
     (case (gslt:bad-in $orders)
       (((some $bad) $bad)
        (none
         (case $head
           (((HashSet $type)
             (let $keys (gslt:alpha-canon-list LNil (gslt:close-stage-members $binders $images))
               (Positions (gslt:stage-arrange $keys $old)
                          (gslt:dedup (gslt:stage-arrange $keys $new)))))
            ($other $orders))))))))

(= (gslt:citation-positions $map $head $args $binders)
   (let $depth (gslt:length $binders)
     (gslt:carrier-positions $head
       (gslt:stage-term-arguments (gslt:interp-identity $map) $binders $depth $args)
       (gslt:stage-term-arguments $map $binders $depth $args) $binders $depth)))

; Read from the end to select the last representative of a merged class.
(= (gslt:citations-in $keys $uses LNil) LNil)
(= (gslt:citations-in $keys $uses (LCons $key $rest))
   (let* (((some $index) (gslt:index-of $key $keys 0))
          ((some $use) (gslt:nth $uses $index)))
     (LCons $use (gslt:citations-in $keys $uses $rest))))

(= (gslt:ordered-citations (Positions $old $new) $uses)
   (if (== (gslt:length $old) (gslt:length $uses))
       (cons-atom each-proof (gslt:list-to-tuple
         (gslt:citations-in (gslt:reverse $old) (gslt:reverse $uses) $new)))
       (gslt:bad "a collection premise needs evidence for every source member" $uses)))

(= (gslt:stage-member-citation $map (Carrier $head $args $binders) $slot)
   (if (gslt:stage-unordered-head $map $head)
       (case (gslt:citation-positions $map $head $args $binders)
         (((Positions $old $new)
           (case (gslt:stage-position (Positions $old $new) $slot)
             (((AtMember $original $image) (member-proof $image)) ($bad $bad))))
          ($bad $bad)))
       (member-proof $slot)))

(= (gslt:stage-each-citation $map (Carrier $head $args $binders) $uses)
   (let $images (gslt:stage-citations $map $uses)
     (if (gslt:stage-unordered-head $map $head)
         (case (gslt:citation-positions $map $head $args $binders)
           (((Positions $old $new) (gslt:ordered-citations (Positions $old $new) $images))
            ($bad $bad)))
         (cons-atom each-proof (gslt:list-to-tuple $images)))))

; A guarded relation and its fact use the same complete target tuple.
; A port template can change both the number and the types of its
; fields. The receiving judgment supplies the target telescope.
(= (gslt:query-sort-applications $scope $values LNil) LNil)
(= (gslt:query-sort-applications $scope $values (LCons $type $more))
   (let* (($text (gslt:transform-type-in $scope $type))
          ($closed (parse (gslt:transform-text (gslt:close-names $scope (token $text)))))
          ($sort (if (== $scope LNil) $closed (cons-atom @apply (cons-atom $closed $values)))))
     (LCons $sort (gslt:query-sort-applications $scope $values $more))))

(= (gslt:query-sorts (PortTelescope LNil $types) $values)
   (gslt:query-sort-applications LNil () $types))
(= (gslt:query-sorts (PortTelescope (LCons $first $rest) $types) $values)
   (let* (($tel (PortTelescope (LCons $first $rest) $types))
          ($instance (gslt:port-instance $tel (gslt:template-variables (gslt:length $values))))
          ($scope (gslt:premise-scope object LNil $instance)))
     (gslt:query-sort-applications $scope (gslt:list-to-tuple $values) $instance)))

(= (gslt:query-fields $map $name $sorts $arguments)
   (let $image (gslt:judgment-image $map $name)
     (case $image
       (((PortImage $target $_ $_ $_ $_)
         (case (gslt:lookup-type (gslt:interp-collections $map) (QueryTypes $name))
           (((some (Telescopes $_ $telescope))
             (let* (($values (gslt:render-image-fields $image $arguments))
                    ($types (gslt:query-sorts $telescope $values)))
               (QueryFields $target (cons-atom sorts (gslt:list-to-tuple $types)) (gslt:list-to-tuple $values))))
            (none (gslt:bad "a relation image needs its receiving telescope" $name)))))
        ($target (QueryFields $target (gslt:stage-sort $map $sorts) (gslt:list-to-tuple $arguments)))))))

(= (gslt:query-image $map $name $sorts $args)
   (case (gslt:query-fields $map $name $sorts
           (gslt:stage-arguments-image $map LNil 0 False (gslt:tuple-list $args)))
     (((QueryFields $label $types $fields)
       (cons-atom relation (cons-atom $label (cons-atom $types $fields))))
      ($bad $bad))))

(= (gslt:query-reply $map $name $sorts $tuple $binders)
   (let $fields (gslt:receipt-fields tuple $tuple)
     (case (gslt:query-fields $map $name $sorts
             (gslt:stage-term-arguments $map $binders (gslt:length $binders) $fields))
       (((QueryFields $label $types $values) (fact $label $types (cons-atom tuple $values)))
        ($bad $bad)))))

(= (gslt:stage-citation $map $claim $binders)
   (case $claim
     (((scope $sorts $body)
       (let $types (gslt:stage-sort $map $sorts)
         (scope $types (gslt:stage-citation (gslt:with-caller $map $types) $body LNil))))
      ((listed $positions $raw) (listed $positions (gslt:stage-citation $map $raw $binders)))
      ((matched $choice $use)
       (gslt:matched-use (gslt:stage-choice $map $choice) (gslt:stage-citation $map $use $binders)))
      ((step $sort $source $target $witness)
       (let $opened (gslt:length $binders)
         (step (gslt:stage-sort $map $sort)
           (gslt:stage-image $map $source $binders $opened False) (gslt:stage-image $map $target $binders $opened False)
           (gslt:stage-witness $map $source $witness $binders))))
      ((prove $sort $source $direction $target $witness)
       (let $opened (gslt:length $binders)
         (prove (gslt:stage-sort $map $sort) (gslt:stage-image $map $source $binders $opened False)
           $direction (gslt:stage-image $map $target $binders $opened False)
           (if (== $direction ~>*)
               (cons-atom witness (gslt:list-to-tuple
                 (gslt:stage-claims $map $binders (gslt:receipt-fields witness $witness))))
               (gslt:stage-witness $map $source $witness $binders)))))
      ((fact $name $sorts $tuple) (gslt:query-reply $map $name $sorts $tuple $binders))
      ((judgment $position) (judgment $position))
      ((inhabitant (scope $sorts $value))
       (inhabitant (scope (gslt:stage-sort $map $sorts) (gslt:stage-written-term $map $value))))
      ((inhabitant $value)
       (inhabitant (gslt:stage-image $map $value $binders (gslt:length $binders) False)))
      ((fresh-proof) (fresh-proof))
      ((proof-ref $id) (proof-ref $id))
      ((member-at $value $index) (gslt:stage-member-citation $map (gslt:read-carrier $value) $index))
      ($other
       (case (gslt:binder-form $claim)
         (((some (Binder $head $label $body))
           (cons-atom $head (cons-atom (gslt:stage-citation $map $body (LCons $head $binders)) ())))
          (none
           (let ($head $children) (decons-atom $claim)
             (case $head
               ((premises (cons-atom premises (gslt:list-to-tuple (gslt:stage-citations $map (gslt:tuple-list $children)))))
                (presented-fact (cons-atom presented-fact (gslt:list-to-tuple
                  (gslt:stage-claims $map $binders (gslt:tuple-list $children)))))
                (each-at (let ($value $uses) (decons-atom $children)
                           (gslt:stage-each-citation $map (gslt:read-carrier $value) (gslt:tuple-list $uses))))
                ($unknown (gslt:bad "an unrecognized premise reading" $claim))))))))))))

(= (gslt:run-stage-goal $program $goal $profile)
   (let* (((Pair $source $options)
           (case $profile
             (((ListedProfile $budget $listing)
               (Pair (format-args "{}\n{}\n" ($program (repr $listing)))
                     (format-args "budget={},internal=presented" ($budget))))
              ($plain (Pair $program $plain)))))
          ($text (format-args "{}{}\n" ($source (repr $goal)))))
     (tcalc:outcomes $text $options)))

(= (gslt:receipt-fields $head $tuple)
   (if (== $head $tuple) LNil (let ($label $fields) (decons-atom $tuple) (gslt:tuple-list $fields))))

(= (gslt:receipt-parts $receipt)
   (if (== (car-atom $receipt) with-lemmas)
       (let (LCons $body $definitions) (gslt:reverse (gslt:receipt-fields with-lemmas $receipt))
         (ReceiptParts (gslt:reverse $definitions) $body))
       (ReceiptParts LNil $receipt)))

(= (gslt:receipt-with-bodies LNil $body) $body)
(= (gslt:receipt-with-bodies (LCons $definition $rest) $body)
   (cons-atom with-lemmas (gslt:list-to-tuple (LCons $definition (gslt:append $rest (LCons $body LNil))))))

(= (gslt:receipt-result $items)
   (case $items
     (((LCons (parameter $name assumed) $rest) (gslt:receipt-result $rest))
      ((LCons (parameter $name checked) $rest) (gslt:receipt-result $rest))
      ((LCons (lemma $name checked) $rest) (gslt:receipt-result $rest))
      ($other (gslt:list-to-tuple $other)))))

(= (gslt:read-derivation-receipt $map $program $receipt $profile)
   (gslt:receipt-result (gslt:tuple-list
     (gslt:run-stage-goal $program (read-judgment $receipt (instances scopes computations citations (gslt:selection-request $map) definitions)) $profile))))

(= (gslt:receipt-body-pending $result)
   (case $result
     (((( $kind $name $status))
       (if (and (or (== $kind parameter) (== $kind lemma))
                (or (== $status needs-obligations) (or (== $status incomplete) (== $status undecided))))
           (some $name) none))
      ($other none))))

(= (gslt:definition-reading LNil $origin) none)
(= (gslt:definition-reading (LCons (definition $index $steps $premises $computations) $rest) $origin)
   (if (== $index $origin) (some ($steps $premises $computations)) (gslt:definition-reading $rest $origin)))

(= (gslt:checked-computation LNil $pos) none)
(= (gslt:checked-computation (LCons (computation $index $openings $proof) $rest) $pos)
   (if (== $index $pos) (some ($openings $proof)) (gslt:checked-computation $rest $pos)))

(= (gslt:stage-proof-reading $map (proof-graph $citations $goal))
   (ComputationReading (gslt:proof-definitions 0 (gslt:stage-citations $map (gslt:receipt-fields citations $citations)))
     (gslt:stage-citation $map $goal LNil)))

; Compatible closure belongs to the outer observation. All proof
; premises and equations keep the language's declared interpretation.
(= (view:wrap $frames $direction $body)
   (if (and (== $frames compatible) (not (== $direction =))) (compatible $body) $body))

(= (view:status $frames $direction)
   (if (and (== $frames compatible) (not (== $direction =))) compatible-proof proof))

; Each reduction segment of a compatible path carries its own marker
; on the wire. Equality segments and premises never acquire that marker.
; Check the input before removing markers for the common path action.
(= (view:segment $direction $edge)
   (case (Pair $direction $edge)
     (((Pair read (compatible $step)) $step)
      ((Pair write (prove $_ $_ ~> $_ $_)) (compatible $edge))
      ($other $edge))))

(= (view:path-body $direction $w)
   (Ok (if (== (car-atom $w) witness)
           (map-atom $w $item (view:segment $direction $item)) $w)))

(= (view:witness $direction $w)
   (let (Ok $body) (gslt:map-witness-body view:path-body $direction $w) $body))

(= (view:segments $direction $claim)
   (case $claim
     (((prove $s $x ~>* $y $w)
       (prove $s $x ~>* $y (view:witness $direction $w)))
      ($step $step))))

; Split the frame policy from the root while mapping a computation.
; Premises and shared citations have their own policies.
(= (view:unframe $item)
   (case $item (((compatible $body) (Pair compatible $body)) ($plain (Pair declared $plain)))))

(= (view:graph (proof-graph $citations $root))
   (let (Pair $frames $body) (view:unframe $root)
     (Pair $frames (proof-graph $citations (view:segments read $body)))))

(= (view:send declared $claim) $claim)
(= (view:send compatible $claim) (compatible (view:segments write $claim)))

; A rule may use judgments as premises. Such a proof carries its
; derivation, including the computed root and the ordered parent slots.
; Check the outer claim as well as the derivation's own conclusion.
(= (gslt:attached $goal)
   (case $goal
     (((prove $_ $_ $_ $_ $proof)
       (if (and (== (get-metatype $proof) Expression) (not (== $proof ())))
           (if (or (== (car-atom $proof) derivation) (== (car-atom $proof) with-lemmas))
               (some $proof) none)
           none))
      ($other none))))

; Only an invalid witness settles a replay negatively. Unknown inputs
; and exhausted work both leave it open. Preserve other native outcomes.
(= (gslt:replay-failure $side $claim $failure $result)
   (case $result
     (((($_ unfinished (work $_))) (TransportPending $side $claim))
      ((($_ undecided (work $_))) (TransportPending $side (undecided $claim)))
      ((($_ invalid-witness (work $_))) (gslt:refused $failure ($claim $result)))
      ($other $other))))

(= (gslt:claim-check $side $program $claim $profile $failure)
   (let* (((Pair $frames $_) (view:unframe $claim))
          ($done (view:status $frames ~>)))
     (case (gslt:run-stage-goal $program (check-proof $claim) $profile)
       (((($done checked (work $_))) (Ok))
        ($other (gslt:replay-failure $side $claim $failure $other))))))

; Retain the derivation as a context around the final computation.
; Replacing the root proof leaves all citations and definitions intact.
(= (gslt:computation-root $receipt)
   (let* (((ReceiptParts $defs $nodes) (gslt:receipt-parts $receipt))
          ($back (gslt:reverse (gslt:receipt-fields derivation $nodes))))
     (case $back
       (((LCons $node $previous)
         (if (== (car-atom $node) computed)
             (case (gslt:receipt-fields computed $node)
               (((LCons (sequent $mode (arguments $s $x $op $y) arguments (context))
                        (LCons $site (LCons $evidence $uses)))
                 (Root $s $x $op $y $evidence (Enclosing $defs $previous $mode $site $uses)))
                ($other (TransportPending computed-conclusion $node))))
             (TransportPending computed-conclusion $node)))
        ($other (TransportPending computed-conclusion $nodes))))))

(= (gslt:attach-image $target $result $profile)
   (case $result
     (((Transported $receipt)
       (case (gslt:computation-root $receipt)
         (((Root $s $x $direction $y $_ $_)
           (let* (((Pair $frames $op) (view:unframe $direction))
                  ($body (view:wrap $frames $op (prove $s $x $op $y $receipt))))
             (case (gslt:claim-check target $target $body $profile "the result does not prove its mapped endpoints")
               (((Ok) (Transported $body)) ($bad $bad)))))
          ($bad $bad))))
      ($bad $bad))))

(= (gslt:read-movement $map $mode $program $claim $profile $failure)
   (let (Pair $_ $body) (view:unframe $claim)
     (case (gslt:attached $body)
       (((some $receipt)
         (case (gslt:claim-check source $program $claim $profile $failure)
           (((Ok) (Attached $receipt)) ($bad $bad))))
        (none (gslt:read-plain-movement $map $mode $program $claim $profile $failure))))))

(= (gslt:read-plain-movement $map $mode $program $claim $profile $failure)
   (let $options (case $mode
          ((typed-selections (citations occurrences (gslt:selection-request $map)))
           (selections (citations (gslt:selection-request $map)))
           ($_ (citations))))
     (case (gslt:run-stage-goal $program (read-proof $claim $options) $profile)
       ((((proof-reading $graph) (proof checked (work $_)))
         (let (Pair $frames $body) (view:graph $graph) (Ok $frames $body)))
        ($other (gslt:replay-failure source $claim $failure $other))))))

(= (gslt:receive-movement $program $frames $reading $profile $failure)
   (let* (($claim (view:send $frames (gslt:reading-claim $reading)))
          ($done (view:status $frames ~>)))
     (case (gslt:run-stage-goal $program (check-proof $claim) $profile)
       (((($done checked (work $_))) (Transported $claim))
        ($other (gslt:replay-failure target $claim $failure $other))))))

; A transported claim is returned after replay on both presentations.
(= (gslt:transport-computation $map $source $target $goal $profile)
   (case (gslt:read-movement $map selections $source $goal $profile "the source proof does not replay")
     (((Attached $receipt)
       (gslt:attach-image $target (gslt:transport-derivation $map $source $target $receipt $profile) $profile))
      ((Ok $frames $graph)
       (let $reading (gslt:stage-proof-reading (gslt:for-replay $map $target) $graph)
         (case (gslt:bad-in $reading)
           ((none (gslt:receive-movement $target $frames $reading $profile
                    "the target does not replay the transported proof"))
            ((some (gslt:bad choice-order $choice)) (TransportPending choice-order $choice))
            ((some (gslt:bad $reason $detail)) (gslt:refused $reason $detail))))))
      ($bad $bad))))

(= (gslt:stage-judgment-position (Positions $old $new) $slot)
   (case (gslt:nth $old $slot)
     (((some $origin)
       (gslt:get-or (gslt:index-of (gslt:judgment-target $origin) $new 0)
         (gslt:bad "the target theory lost a cited declaration" $origin)))
      (none (gslt:bad "the source theory has no such declaration position" $slot)))))

(= (gslt:stage-judgment-input $map (Positions $old $new) $mode $input)
   (case (gslt:nth $old $mode)
     (((some (builtin prove))
       (let (arguments $sort $left $direction $right) $input
         (arguments (gslt:stage-sort $map $sort) (gslt:stage-written-term $map $left)
           $direction (gslt:stage-written-term $map $right))))
      ($ordinary (gslt:stage-written-term $map $input)))))

(= (gslt:stage-judgment-output $map (Positions $old $new) $mode $output)
   (case (gslt:nth $old $mode)
     (((some (protected-body $index $claim-mode))
       (let (arguments $input $result) $output
         (arguments (gslt:stage-judgment-input $map (Positions $old $new) $claim-mode $input)
                    (gslt:stage-written-term $map $result))))
      ($ordinary (gslt:stage-written-term $map $output)))))

; The declaration fixes a tuple order, whereas the receiver can choose
; different inputs from the sender. Construct the complete image tuple
; before projecting its two parts.
(= (gslt:argument-tuple LNil) arguments)
(= (gslt:argument-tuple (LCons $x $xs))
   (cons-atom arguments (gslt:list-to-tuple (LCons $x $xs))))
(= (gslt:project-arguments $inputs $outputs $values)
   (if (== (gslt:length $values) (+ (gslt:length $inputs) (gslt:length $outputs)))
       (Pair (gslt:argument-tuple (gslt:select-ports $inputs $values))
             (gslt:argument-tuple (gslt:select-ports $outputs $values)))
       (let $bad (gslt:bad "an argument tuple differs from the declared arity" $values)
         (Pair $bad $bad))))

(= (gslt:stage-ports $map (Positions $old $new) $mode $input $output)
   (case (gslt:nth $old $mode)
     (((some (PortImage $target $names $fields $ins $outs))
       (let* (($all (gslt:append (gslt:receipt-fields arguments $input) (gslt:receipt-fields arguments $output)))
              ($args (gslt:stage-arguments-image $map LNil 0 False $all))
              ($values (gslt:render-image-fields (PortImage $target $names $fields $ins $outs) $args)))
         (gslt:project-arguments $ins $outs $values)))
      ($plain
       (Pair (gslt:stage-judgment-input $map (Positions $old $new) $mode $input)
             (gslt:stage-judgment-output $map (Positions $old $new) $mode $output))))))

(= (gslt:stage-whole $map (Positions $old $new) $mode $arguments)
   (case (gslt:nth $old $mode)
     (((some (PortImage $target $names $fields $ins $outs))
       (let $args (gslt:stage-arguments-image $map LNil 0 False (gslt:receipt-fields arguments $arguments))
         (gslt:argument-tuple (gslt:render-image-fields (PortImage $target $names $fields $ins $outs) $args))))
      ($plain (gslt:stage-written-term $map $arguments)))))

(= (gslt:stage-hypotheses $map $modes $families LNil) LNil)
(= (gslt:stage-hypotheses $map $modes $families (LCons (binding $name $sort) $rest))
   (LCons (binding $name (gslt:stage-sort $map $sort))
          (gslt:stage-hypotheses $map $modes $families $rest)))
(= (gslt:stage-hypotheses $map $modes $families (LCons (hypothesis $family $mode $input $output) $rest))
   (let (Pair $in $out) (gslt:stage-ports $map $modes $mode $input $output)
     (LCons (hypothesis (gslt:stage-judgment-position $families $family) (gslt:stage-judgment-position $modes $mode)
                        $in $out)
            (gslt:stage-hypotheses $map $modes $families $rest))))
(= (gslt:stage-hypotheses $map $modes $families (LCons (hypothesis $family $mode $arguments) $rest))
   (LCons (hypothesis (gslt:stage-judgment-position $families $family) (gslt:stage-judgment-position $modes $mode)
                      (gslt:stage-whole $map $modes $mode $arguments))
          (gslt:stage-hypotheses $map $modes $families $rest)))

(= (gslt:stage-context $map $modes $families $context)
   (let ($head $hypotheses) (decons-atom $context)
     (cons-atom context (gslt:list-to-tuple (gslt:stage-hypotheses $map $modes $families (gslt:tuple-list $hypotheses))))))

(= (gslt:stage-sequent $map (sequent $mode $input $output $context))
   (let* (((Indexed $modes $families $rules) (gslt:interp-judgments $map))
          ((Pair $in $out) (gslt:stage-ports $map $modes $mode $input $output)))
     (sequent (gslt:stage-judgment-position $modes $mode) $in $out
       (gslt:stage-context $map $modes $families $context))))
(= (gslt:stage-sequent $map (sequent $mode $arguments $context))
   (let (Indexed $modes $families $rules) (gslt:interp-judgments $map)
     (sequent (gslt:stage-judgment-position $modes $mode) (gslt:stage-whole $map $modes $mode $arguments)
       (gslt:stage-context $map $modes $families $context))))

; A rule instance may include a partial substitution. The declaration
; identifies the formal. Only the supplied value is a language term.
(= (gslt:site-arguments $site)
   (if (== (get-metatype $site) Expression)
       (gslt:receipt-fields instance $site)
       (LCons $site LNil)))
(= (gslt:site-index $site)
   (let (LCons $i $args) (gslt:site-arguments $site) $i))
(= (gslt:stage-assignment $map LNil) LNil)
(= (gslt:stage-assignment $map (LCons ($formal $term) $rest))
   (LCons ($formal (gslt:stage-written-term $map $term)) (gslt:stage-assignment $map $rest)))
(= (gslt:stage-inference-site $map $rules $site)
   (let* (((LCons $i $args) (gslt:site-arguments $site))
          ($j (gslt:stage-judgment-position $rules $i)))
     (if (== $args LNil) $j
         (cons-atom instance (cons-atom $j (gslt:list-to-tuple (gslt:stage-assignment $map $args)))))))

; A judgment number in a witness is local to that computation. Its
; corresponding parent is a position in the enclosing derivation.
(= (gslt:connect-computation $node LNil) $node)
(= (gslt:connect-computation $node (LCons $parent $rest))
   (case $node
     (((computed $sequent $site $claim)
       (computed $sequent $site $claim (cons-atom parents (gslt:list-to-tuple (LCons $parent $rest)))))
      ($other $other))))

(= (gslt:stage-computation $map $computations $pos $sequent $site $children)
   (case (gslt:checked-computation $computations $pos)
     (((some ($openings $reading))
       (let* (((Indexed $modes $families $rules) (gslt:interp-judgments $map))
              ((Pair $frames $body) (view:graph $reading))
              ($translated (gslt:stage-proof-reading $map $body))
              ((Pair $image $parents) (gslt:link-reading $translated $children))
              ($claim (view:send $frames (gslt:reading-claim $image))))
         (gslt:connect-computation
           (computed (gslt:stage-sequent $map $sequent) (gslt:stage-judgment-position $rules $site) $claim)
           $parents)))
      (none (gslt:bad "the source computation could not be read" $pos)))))

(= (gslt:stage-derivation-node $map $computations $pos $node)
   (let (Indexed $modes $families $rules) (gslt:interp-judgments $map)
     (case $node
       (((inference $sequent $site $fresh $parents $reads $members)
         (if (and (== $reads (reads)) (== $members (members)))
             (inference (gslt:stage-sequent $map $sequent)
               (gslt:stage-inference-site $map $rules $site) $fresh $parents $reads $members)
             (gslt:bad "the theory route needs an image for a selected occurrence" ($reads $members))))
        ((assumption $sequent $slot)
         (assumption (gslt:stage-sequent $map $sequent) $slot))
        ((computed (sequent $mode proof-arguments $output $context) $site $binding)
         (computed (sequent (gslt:stage-judgment-position $modes $mode) proof-arguments
                      (gslt:stage-written-term $map $output) (gslt:stage-context $map $modes $families $context))
           (gslt:stage-judgment-position $rules $site) $binding))
        ((computed $sequent $site $claim $parents)
         (gslt:stage-computation $map $computations $pos $sequent $site
           (gslt:receipt-fields parents $parents)))
        ((computed $sequent $site $claim)
         (gslt:stage-computation $map $computations $pos $sequent $site LNil))
        ($other (gslt:bad "an unrecognized derivation node" $other))))))

(= (gslt:stage-derivation-nodes $map $computations $pos LNil) LNil)
(= (gslt:stage-derivation-nodes $map $computations $pos (LCons $node $rest))
   (LCons (gslt:stage-derivation-node $map $computations $pos $node)
          (gslt:stage-derivation-nodes $map $computations (+ $pos 1) $rest)))

(= (gslt:stage-derivation $map $computations $goal)
   (cons-atom derivation (gslt:list-to-tuple
     (gslt:stage-derivation-nodes $map $computations 1 (gslt:receipt-fields derivation $goal)))))

(= (gslt:attached-proof-origins LNil $index) LNil)
(= (gslt:attached-proof-origins (LCons (parameter $name $captures $context $claim $proof) $rest) $index)
   (let (LCons $mode $fields) (gslt:receipt-fields sequent $claim)
     (LCons (protected-body $index $mode) (gslt:attached-proof-origins $rest (+ $index 1)))))

(= (gslt:attached-use-origins LNil) LNil)
(= (gslt:attached-use-origins (LCons $body $rest))
   (LCons (proof-choice $body) (LCons (proof-return $body) (gslt:attached-use-origins $rest))))

(= (gslt:extend-proof-positions (Positions $old $new) $origins)
   (Positions (gslt:append $old $origins) (gslt:append $new $origins)))

(= (gslt:stage-attached-bodies $map $readings $index LNil) LNil)
(= (gslt:stage-attached-bodies $map $readings $index (LCons $body $rest))
   (case $body
     (((parameter $name $captures $context $claim $proof)
       (case (gslt:definition-reading $readings $index)
         (((some ($steps $premises $computations))
           (let (Indexed $modes $families $rules) (gslt:interp-judgments $map)
             (LCons (parameter $name $captures
                      (gslt:stage-context $map $modes $families $context)
                      (gslt:stage-sequent $map $claim)
                      (gslt:stage-derivation $map (gslt:receipt-fields computations $computations) $proof))
                    (gslt:stage-attached-bodies $map $readings (+ $index 1) $rest))))
          (none (LCons (gslt:bad "the attached proof could not be read" $name) LNil)))))
      ($other (LCons (gslt:bad "an attached proof needs a parameter declaration" $other) LNil)))))

(= (gslt:stage-receipt $map $computations $readings $goal)
   (let* (((Indexed $modes $families $rules) (gslt:interp-judgments $map))
          ((ReceiptParts $definitions $root) (gslt:receipt-parts $goal))
          ($bodies (gslt:attached-proof-origins $definitions 0))
          ($sites (gslt:append $bodies (gslt:attached-use-origins $bodies)))
          ($extended (gslt:interp-with-judgments $map
                       (Indexed (gslt:extend-proof-positions $modes $bodies)
                                (gslt:extend-proof-positions $families $bodies)
                                (gslt:extend-proof-positions $rules $sites))))
          ($transported (gslt:stage-attached-bodies $extended $readings 0 $definitions))
          ($proof (gslt:stage-derivation $extended $computations $root)))
     (gslt:receipt-with-bodies $transported $proof)))

(= (gslt:checked-derivation-image $map $computations $readings $target $goal $profile)
   (let $image (gslt:stage-receipt $map $computations $readings $goal)
     (case (gslt:bad-in $image)
       (((some (gslt:bad choice-order $choice)) (TransportPending choice-order $choice))
        ((some (gslt:bad $reason $detail)) (gslt:refused $reason $detail))
        (none
         (case (gslt:receipt-result (gslt:tuple-list (gslt:run-stage-goal $target (read-judgment $image) $profile)))
           ((((judgment-proof checked $claim)) (Transported $image))
            (((judgment-proof incomplete)) (TransportPending target $image))
            (((judgment-proof undecided)) (TransportPending target $image))
            ($other (case (gslt:receipt-body-pending $other)
                       (((some $name) (TransportPending scoped-proof-body $name))
                        (none (gslt:refused "the target does not replay the transported derivation" $other))))))))))))

(= (gslt:transport-derivation $map $source $target $goal $profile)
   (case (gslt:read-derivation-receipt $map $source $goal $profile)
     ((((judgment-proof checked $claim) $instances $frames $computations $definitions)
       (gslt:checked-derivation-image (gslt:for-replay $map $target) (gslt:receipt-fields computations $computations)
         (gslt:receipt-fields definitions $definitions) $target $goal $profile))
      (((judgment-proof incomplete)) (TransportPending source $goal))
      (((judgment-proof undecided)) (TransportPending source $goal))
      ($other (case (gslt:receipt-body-pending $other)
                 (((some $name) (TransportPending scoped-proof-body $name))
                  (none (gslt:refused "the source derivation does not replay" $other))))))))

(= (gslt:transport-transform-proof (CompiledRoute $map $source $target) $goal $profile)
   (if (or (== (car-atom $goal) derivation) (== (car-atom $goal) with-lemmas))
       (gslt:transport-derivation $map $source $target $goal $profile)
       (gslt:transport-computation $map $source $target $goal $profile)))
