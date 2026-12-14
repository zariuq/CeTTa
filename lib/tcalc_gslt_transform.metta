; Interpret an authored rewrite as one scoped Transform rule. A pure
; congruence rule declares a frame of the same step.
!(import! &self "tcalc_gslt_declared.metta")
!(import! &self "tcalc_gslt_inference.metta")

(= (gslt:transform-name $hint $scope)
   (case $hint
     (((some $name)
       (if (gslt:display-name $name)
           (gslt:unused-binder-name $name $scope)
           (gslt:transform-name none $scope)))
      (none (let $depth (gslt:length $scope)
              (gslt:unused-binder-name (format-args "x{}" ($depth)) $scope))))))

; The tree keeps tokens separate from compound terms until it is rendered.
(= (gslt:transform-text (token $text)) $text)
(= (gslt:transform-text (form $children))
   (let $contents (gslt:transform-join $children) (format-args "({})" ($contents))))
(= (gslt:transform-join LNil) "")
(= (gslt:transform-join (LCons $x LNil)) (gslt:transform-text $x))
(= (gslt:transform-join (LCons $x (LCons $y $ys)))
   (let* (($first (gslt:transform-text $x)) ($rest (gslt:transform-join (LCons $y $ys))))
     (format-args "{} {}" ($first $rest))))

(= (gslt:collection-type-name bag) "HashBag")
(= (gslt:collection-type-name set) "HashSet")
(= (gslt:collection-type-name vec) "Vec")

(= (gslt:transform-type $type) (gslt:transform-type-in LNil $type))
(= (gslt:transform-type-in $scope (tbase $sort)) (gslt:transform-sort-term $sort LNil $scope))
(= (gslt:transform-type-in $scope (tcoll $kind $element))
   (format-args "({} {})" ((gslt:collection-type-name $kind) (gslt:transform-type-in $scope $element))))
(= (gslt:transform-type-in $scope (tarrow $domain $codomain))
   (format-args "(Arrow {} {})" ((gslt:transform-type-in $scope $domain) (gslt:transform-type-in $scope $codomain))))
(= (gslt:transform-type-in $scope (tpi $name $domain $codomain))
   (let $binder (gslt:transform-name (some $name) $scope)
     (format-args "(Pi {} ({}. {}))" ((gslt:transform-type-in $scope $domain) $binder
       (gslt:transform-type-in (LCons $binder $scope) $codomain)))))
(= (gslt:transform-type-in $scope (tmulti $domain))
   (format-args "(Multi {})" ((gslt:transform-type-in $scope $domain))))

(= (gslt:sort-indices LNil $depth) LNil)
(= (gslt:sort-indices (LCons $name $rest) $depth)
   (LCons (bvar $depth) (gslt:sort-indices $rest (+ $depth 1))))

(= (gslt:transform-sort-term $sort $names $scope)
   (case $sort
     (((apply "HashBag" (LCons $e LNil)) (format-args "(HashBag {})" ((gslt:transform-sort-term $e $names $scope))))
      ((apply "HashSet" (LCons $e LNil)) (format-args "(HashSet {})" ((gslt:transform-sort-term $e $names $scope))))
      ((apply "Vec" (LCons $e LNil)) (format-args "(Vec {})" ((gslt:transform-sort-term $e $names $scope))))
      ((apply HashBag (LCons $e LNil)) (format-args "(HashBag {})" ((gslt:transform-sort-term $e $names $scope))))
      ((apply HashSet (LCons $e LNil)) (format-args "(HashSet {})" ((gslt:transform-sort-term $e $names $scope))))
      ((apply Vec (LCons $e LNil)) (format-args "(Vec {})" ((gslt:transform-sort-term $e $names $scope))))
      ($other
       (if (== (get-metatype $sort) Expression)
           (let $body (gslt:instantiate-data $names (gslt:sort-indices $names 0) $sort)
             (gslt:transform-text (gslt:transform-pattern inference right $scope LNil $body)))
           (repr $sort))))))

(= (gslt:bare-carriers $kind $type LNil) LNil)
(= (gslt:bare-carriers $kind $type (LCons $rule $rules))
   (let $tail (gslt:bare-carriers $kind $type $rules)
     (case (gslt:bare-element-type $rule $kind $type)
       (((some $element) (LCons (Carrier (repr (gslt:rule-label $rule)) $element) $tail))
        (none $tail)))))

; The sort of a literal selects its carrier. Computing this at each
; occurrence keeps a constructor's collection parameter separate from a
; homogeneous collection of the enclosing sort.
(= (gslt:transform-carrier $terms $kind $type)
   (case $type
     (((tcoll $kind $element) (Carrier (gslt:transform-type $type) $element))
      ((tbase $name)
       (case (gslt:bare-carriers $kind $type $terms)
         (((LCons $carrier LNil) $carrier) ($other (empty)))))
      ($other (empty)))))

(= (gslt:choose-formation LNil) (empty))
(= (gslt:choose-formation (LCons $first $rest)) (superpose ($first (gslt:choose-formation $rest))))

(= (gslt:bare-parameter-sorts $kind LNil) LNil)
(= (gslt:bare-parameter-sorts $kind (LCons $rule $rules))
   (let $tail (gslt:bare-parameter-sorts $kind $rules)
     (case (gslt:bare-carrier $rule)
       (((some ($kind $element)) (LCons (tcoll $kind $element) $tail)) ($other $tail)))))

; A lambda does not carry its domain. Read it under each sort supplied
; by the signature, its local context and any explicit observation. A
; newly supplied sort can extend this finite part of the presentation.
(= (gslt:sort-parts $type)
   (case $type
     (((tarrow $a $b) (LCons $type (gslt:append (gslt:sort-parts $a) (gslt:sort-parts $b))))
      ((tmulti $a) (gslt:sort-parts $a))
      ((tcoll $k $a) (LCons $type (gslt:sort-parts $a)))
      ($other (LCons $type LNil)))))
(= (gslt:sort-support LNil) LNil)
(= (gslt:sort-support (LCons $type $more))
   (gslt:append (gslt:sort-parts $type) (gslt:sort-support $more)))
(= (gslt:signature-sorts LNil) LNil)
(= (gslt:signature-sorts (LCons (grule $l $c $params $algebra $r) $more))
   (let $tail (gslt:signature-sorts $more)
     (case $algebra
       (((indexed $ns $ts $out) $tail)
        ($plain (gslt:append (gslt:argument-types $params) $tail))))))
(= (gslt:domain-sorts (language $name $types $terms $laws $rules) $context $bound)
   (let $local (gslt:append (scheme:values $context) $bound)
     (gslt:dedup (gslt:append (gslt:base-types $types)
          (gslt:sort-support (gslt:append $local (gslt:signature-sorts $terms)))))))
(= (gslt:abstraction-sort $lang $context $bound $mode $arity $body)
   (let* (($domain (gslt:choose-formation (gslt:domain-sorts $lang $context $bound)))
          ($local (gslt:replicate $arity $domain $bound))
          ($bodies (gslt:formation-candidates $lang $context $local $body))
          ($result (gslt:choose-formation (if (== $bodies LNil)
                        (gslt:domain-sorts $lang $context $local) $bodies))))
     (tarrow (if (== $mode multi) (tmulti $domain) $domain) $result)))

(= (gslt:collection-domains $kind LNil) LNil)
(= (gslt:collection-domains $kind (LCons $type $more))
   (let $tail (gslt:collection-domains $kind $more)
     (case $type (((tcoll $kind $element) (LCons $element $tail)) ($other $tail)))))

(= (gslt:formation-candidates $lang $context $bound $pattern)
   (case $pattern
     (((bvar $index) (gslt:option-list (gslt:bound-type $bound $index)))
      ((lambda $hint $body)
       (gslt:tuple-list (collapse (gslt:abstraction-sort $lang $context $bound single 1 $body))))
      ((mlambda $arity $hints $body)
       (gslt:tuple-list (collapse (gslt:abstraction-sort $lang $context $bound multi $arity $body))))
      ((apply invoke (LCons $function $arguments))
       (gslt:application-result-sorts (gslt:formation-candidates $lang $context $bound $function)
                                     $arguments))
      ((subst $body $value)
       (gslt:substitution-results $lang $context $bound $body $value
         (gslt:formation-candidates $lang $context $bound $value)))
      ((coll $kind $elements $rest)
       (let* (($terms (gslt:language-terms $lang))
              ($known (gslt:get-or (gslt:root-sorts $terms $context $pattern) LNil))
              ($seen (case $elements
                  ((LNil LNil) ((LCons $head $tail) (gslt:formation-candidates $lang $context $bound $head)))))
              ($fields (if (== $seen LNil)
                 (gslt:collection-domains $kind (gslt:root-types (gslt:language-types $lang))) $seen)))
         (gslt:dedup (gslt:append $known (gslt:append (gslt:bare-parameter-sorts $kind $terms)
                          (gslt:map-collection-type $kind $fields))))))
      ($other (gslt:get-or (gslt:root-sorts (gslt:language-terms $lang) $context $pattern) LNil)))))

(= (gslt:open-types LNil $argument) LNil)
(= (gslt:open-types (LCons $type $types) $argument)
   (LCons (gslt:open-type $type $argument) (gslt:open-types $types $argument)))
(= (gslt:substitution-results $lang $context $bound $body $value LNil) LNil)
(= (gslt:substitution-results $lang $context $bound $body $value (LCons $domain $domains))
   (gslt:append
     (gslt:open-types (gslt:formation-candidates $lang $context (LCons $domain $bound) $body) $value)
     (gslt:substitution-results $lang $context $bound $body $value $domains)))

(= (gslt:application-port $type $argument)
   (case $type
     (((tarrow $domain $codomain) (some ($domain $codomain)))
      ((tpi $name $domain $codomain) (some ($domain (gslt:open-type $codomain $argument))))
      ($other none))))
(= (gslt:application-ports $type LNil) (some (ApplicationTypes LNil $type)))
(= (gslt:application-ports $type (LCons $argument $arguments))
   (case (gslt:application-port $type $argument)
     (((some ($domain $codomain))
       (case (gslt:application-ports $codomain $arguments)
         (((some (ApplicationTypes $ports $result)) (some (ApplicationTypes (LCons $domain $ports) $result)))
          (none none))))
      (none none))))
(= (gslt:application-result-sorts LNil $arguments) LNil)
(= (gslt:application-result-sorts (LCons $type $types) $arguments)
   (let $tail (gslt:application-result-sorts $types $arguments)
     (case (gslt:application-ports $type $arguments)
       (((some (ApplicationTypes $ports $result)) (LCons $result $tail)) (none $tail)))))

(= (gslt:application-formation $lang $context $bound $path $expected $args)
   (case $args
     (((LCons $function $arguments)
       (let* (($type (gslt:choose-formation
                      (gslt:formation-candidates $lang $context $bound $function)))
              ((some (ApplicationTypes $ports $result)) (gslt:application-ports $type $arguments)))
         (if (gslt:same-type $result $expected)
             (gslt:formation-arguments $lang $context $bound $path 0 $args (LCons $type $ports))
             (empty))))
      (LNil (empty)))))

(= (gslt:base-types LNil) LNil)
(= (gslt:base-types (LCons $name $rest)) (LCons (tbase $name) (gslt:base-types $rest)))
(= (gslt:base-types (Supported $names $sorts $roots))
   (gslt:dedup (gslt:append (gslt:base-types $names) $sorts)))

; A query can determine a compound root sort for an unannotated
; variable rule. It does not declare every binder in the language
; to range over the newly inferred type.
(= (gslt:root-types $types)
   (case $types
     (((Supported $names $sorts $roots) (gslt:append $roots (gslt:base-types $types)))
      ($plain (gslt:base-types $plain)))))

(= (gslt:formation-arguments $lang $context $bound $path $index LNil LNil) LNil)
(= (gslt:formation-arguments $lang $context $bound $path $index (LCons $arg $args) (LCons $type $types))
   (let* (($slot (gslt:append $path (LCons $index LNil)))
          ($here (gslt:carrier-annotations $lang $context $bound $slot $type $arg))
          ($later (gslt:formation-arguments $lang $context $bound $path (+ $index 1) $args $types)))
     (gslt:append $here $later)))
(= (gslt:formation-arguments $lang $context $bound $path $index LNil (LCons $type $types)) (empty))
(= (gslt:formation-arguments $lang $context $bound $path $index (LCons $arg $args) LNil) (empty))

(= (gslt:carrier-annotations $lang $context $bound $path $type $pattern)
   (case $pattern
     (((apply $label $args)
       (if (== $label invoke)
           (gslt:application-formation $lang $context $bound $path $type $args)
           (let* (($terms (gslt:language-terms $lang))
                  ((some $rule) (gslt:find-rule $label $terms)))
             (if (gslt:member $type (gslt:categories-at $label $args $terms))
                 (let $fields (gslt:formation-arguments $lang $context $bound $path 0 $args
                                (gslt:argument-types (gslt:occurrence-params $rule $args)))
                   (if (gslt:uses-bare-collection $rule)
                       (LCons ($path splice) $fields) $fields))
                 (empty)))))
      ((bvar $index) (let (some $actual) (gslt:bound-type $bound $index)
                        (if (gslt:same-type $actual $type) LNil (empty))))
      ((fvar $name) (let (some $actual) (gslt:lookup-type $context $name)
                       (if (gslt:same-type $actual $type)
                           (LCons ($path (FreeSort $type $bound)) LNil) (empty))))
      ((lambda $hint $body)
       (case $type
         (((tarrow (tmulti $domain) $codomain) (empty))
          ((tarrow $domain $codomain)
           (gslt:carrier-annotations $lang $context (LCons $domain $bound) (gslt:append $path (LCons 0 LNil))
             (gslt:lift-type 0 1 $codomain) $body))
          ((tpi $name $domain $codomain)
           (gslt:carrier-annotations $lang $context (LCons $domain $bound) (gslt:append $path (LCons 0 LNil)) $codomain $body))
          ($other (empty)))))
      ((mlambda $arity $hints $body)
       (case $type
         (((tarrow (tmulti $domain) $codomain)
           (gslt:carrier-annotations $lang $context (gslt:replicate $arity $domain $bound)
             (gslt:append $path (LCons 0 LNil)) $codomain $body))
          ($other (empty)))))
      ((subst $body $value)
       (let* (($guesses (gslt:formation-candidates $lang $context $bound $value))
              ($domain (gslt:choose-formation
                         (gslt:dedup (gslt:append $guesses (gslt:base-types (gslt:language-types $lang))))))
              ($local (LCons $domain $bound))
              ($body-sorts (gslt:formation-candidates $lang $context $local $body))
              ($body-type (gslt:choose-formation (gslt:dedup (LCons (gslt:lift-type 0 1 $type) $body-sorts))))
              ($argument (gslt:carrier-annotations $lang $context $bound
                          (gslt:append $path (LCons 1 LNil)) $domain $value)))
         (if (== (gslt:open-type $body-type $value) $type)
             (gslt:append (gslt:carrier-annotations $lang $context $local
                            (gslt:append $path (LCons 0 LNil)) $body-type $body) $argument)
             (empty))))
      ((coll $kind $elements $rest)
       (let* (((Carrier $head $element) (gslt:transform-carrier (gslt:language-terms $lang) $kind $type))
              ($arity (gslt:length $elements))
              ($children (gslt:formation-arguments $lang $context $bound $path 0 $elements
                           (gslt:replicate $arity $element LNil)))
              ($tail (case $rest
                ((none LNil)
                 ((some $name) (gslt:carrier-annotations $lang $context $bound
                   (gslt:append $path (LCons $arity LNil)) (tcoll $kind $element) (fvar $name)))))))
         (LCons ($path $head) (gslt:append $children $tail))))
      ($other (empty)))))

(= (gslt:transform-mode (formed $mode $annotations)) $mode)
(= (gslt:transform-mode object) object)
(= (gslt:transform-mode inference) inference)
(= (gslt:transform-mode (schema $rule)) (schema $rule))
(= (gslt:transform-mode (lexical $parameter $name $locals $parent)) (lexical $parameter $name $locals $parent))

(= (gslt:lexical-names object) LNil)
(= (gslt:lexical-names inference) LNil)
(= (gslt:lexical-names (schema $rule)) LNil)
(= (gslt:lexical-names (lexical $parameter $name $locals $parent)) (LCons $name (gslt:lexical-names $parent)))
(= (gslt:scope-name $schema $hint $scope)
   (gslt:transform-name $hint (gslt:append $scope (gslt:lexical-names (gslt:transform-mode $schema)))))

(= (gslt:transform-collection-head (formed $mode $annotations) $path $kind)
   (case (gslt:lookup-type $annotations $path)
     (((some $head) (token $head)) (none (gslt:bad "missing collection formation" $path)))))
(= (gslt:transform-collection-head object $path $kind) (token (repr $kind)))
(= (gslt:transform-collection-head (schema $rule) $path $kind) (token (repr $kind)))

; A bare carrier applied to a whole collection consumes its elements.
; A literal already supplies those elements in the collection pattern.
(= (gslt:application-fields $schema $path $arguments $fields)
   (case $schema
     (((formed $mode $annotations)
       (if (== (gslt:lookup-type $annotations $path) (some splice))
           (case ($arguments $fields)
             ((((LCons (coll $kind $xs $tail) LNil) (LCons (form (LCons $head $items)) LNil)) $items)
              ($other (LCons (form (LCons (token "@rest") $fields)) LNil))))
           $fields))
      ($other $fields))))

(= (gslt:transform-pattern $schema $side $scope $path $pattern)
   (case $pattern
     (((apply $name $args)
       (form (LCons (token (if (== $name invoke) "@apply" (repr $name)))
               (gslt:application-fields $schema $path $args
                 (gslt:transform-arguments $schema $side $scope $path 0 $args)))))
      ((bvar $index)
       (case (gslt:nth $scope $index)
         (((some $name) (token $name)) (none (gslt:bad "unbound variable in rewrite" $index)))))
      ((fvar $name)
       (case $side
         (((use $port $bindings)
           (gslt:transform-use $schema $port $scope $path $name $bindings))
          ($other (gslt:transform-variable $schema $side $scope $path $name)))))
      ((lambda $hint $body)
       (gslt:transform-binder $schema $side $scope (gslt:append $path (LCons 0 LNil)) $hint $body))
      ((mlambda $arity $names $body)
       (let* (($path-in (gslt:append $path (LCons 0 LNil)))
              ($hints (if (== $names LNil) (gslt:replicate $arity none LNil) (gslt:somes $names))))
         (if (== (gslt:length $hints) $arity)
             (form (LCons (token "@bind") (LCons (token (repr $arity))
               (LCons (gslt:transform-telescope $schema $side $scope $path-in $hints $body) LNil))))
             (gslt:bad "binder telescope arity" $names))))
      ((subst $body $value)
       (form (LCons (token "@apply")
         (LCons (gslt:transform-binder $schema $side $scope (gslt:append $path (LCons 0 LNil)) none $body)
         (LCons (gslt:transform-pattern $schema $side $scope (gslt:append $path (LCons 1 LNil)) $value) LNil)))))
      ((sort-arrow $domain $result)
       (form (LCons (token "Arrow")
         (LCons (gslt:transform-pattern $schema $side $scope $path $domain)
         (LCons (gslt:transform-pattern $schema $side $scope $path $result) LNil)))))
      ((sort-pi $name $domain $result)
       (form (LCons (token "Pi")
         (LCons (gslt:transform-pattern $schema $side $scope $path $domain)
         (LCons (gslt:transform-binder $schema $side $scope $path (some $name) $result) LNil)))))
      ((coll $kind $elements $rest)
       (form (LCons (gslt:transform-collection-head $schema $path $kind)
         (gslt:append (gslt:transform-arguments $schema $side $scope $path 0 $elements)
           (gslt:transform-rest (gslt:transform-mode $schema) (gslt:use-port $side) $scope
                                (gslt:append $path (LCons (gslt:length $elements) LNil)) $rest)))))
      ($other (gslt:bad "scoped pattern form" $other)))))

(= (gslt:transform-binder $schema $side $scope $path $hint $body)
   (gslt:transform-telescope $schema $side $scope $path (LCons $hint LNil) $body))

(= (gslt:transform-telescope $schema $side $scope $path LNil $body)
   (gslt:transform-pattern $schema $side $scope $path $body))
(= (gslt:transform-telescope $schema $side $scope $path (LCons $hint $rest) $body)
   (let $name (gslt:scope-name $schema $hint $scope)
     (gslt:binder-form $name (gslt:transform-telescope $schema $side (LCons $name $scope) $path $rest $body))))

(= (gslt:binder-form $name $body)
   (form (LCons (token (format-args "{}." ($name))) (LCons $body LNil))))

(= (gslt:transform-arguments $schema $side $scope $path $index LNil) LNil)
(= (gslt:transform-arguments $schema $side $scope $path $index (LCons $arg $rest))
   (LCons (gslt:transform-pattern $schema $side $scope (gslt:append $path (LCons $index LNil)) $arg)
     (gslt:transform-arguments $schema $side $scope $path (+ $index 1) $rest)))

(= (gslt:transform-rest $schema $side $scope $path none) LNil)
(= (gslt:transform-rest object $side $scope $path (some $name))
   (LCons (gslt:bad "object contains a collection rest" $name) LNil))
(= (gslt:transform-rest inference $side $scope $path (some $name))
   (LCons (gslt:bad "a collection remainder in an inference needs a collection premise" $name) LNil))
(= (gslt:transform-rest (schema $rule) $side $scope $path (some $name))
   (LCons (form (LCons (token "@rest")
                       (LCons (gslt:transform-variable (schema $rule) $side $scope $path $name) LNil))) LNil))
(= (gslt:transform-rest (lexical $parameter $binder $locals $parent) $side $scope $path (some $name))
   (LCons (form (LCons (token "@rest")
     (LCons (gslt:transform-variable (lexical $parameter $binder $locals $parent) $side $scope $path $name) LNil))) LNil))

(= (gslt:spine-at $depth none) none)
(= (gslt:spine-at $depth (some $arity))
   (if (<= $arity $depth) (some (gslt:capture-spine $arity $depth)) none))

; Endpoint sites agree on a single telescope. A premise can also bind a
; value of its own, in which case its capture site supplies the depth.
(= (gslt:premise-dependencies $rule $name)
   (case $rule
     (((rewrite $label $types $premises $left $right (inputs $origin $bindings))
       (case (gslt:premise-dependencies (rewrite $label $types $premises $left $right $origin) $name)
         (((some $declared) (some $declared))
          (none (case (gslt:find-binding $name $bindings)
             (((some (binding $n $names $sorts $type)) (some $sorts)) (none none)))))))
      ((rewrite $label $types $premises $left $right (spec $deps $occurrences))
       (if (or (not (== (gslt:capture-depth $name 0 $left) none))
               (not (== (gslt:capture-depth $name 0 $right) none)))
           (gslt:dependencies? (spec $deps $occurrences) $name)
           none))
      ($other none))))

; Argument paths count from the root of their own field. Resolve written
; names here, before choosing fresh spellings for printed binders.
(= (gslt:site-scope $path LNil) none)
(= (gslt:site-scope $path (LCons (site $n $side $at $names) $rest))
   (if (== $at $path) (some $names) (gslt:site-scope $path $rest)))

(= (gslt:operand-spine $bindings $side $path $name $sorts $depth)
   (let $standard (gslt:spine-at $depth (some (gslt:length $sorts)))
     (case $side
       (((support $base $positions)
         (let* (($here (- $depth $base))
                ($n (gslt:length $sorts))
                ($needed (gslt:max (- $n $here) 0))
                ($end (gslt:get-or (gslt:lookup-type $positions $name) $base)))
           (some (gslt:append (gslt:capture-spine $needed (+ (- $depth $end) $needed))
                              (gslt:capture-spine (- $n $needed) $here)))))
        ((operand $sites)
         (case ((gslt:find-binding $name $bindings) (gslt:site-scope $path $sites))
           ((((some (binding $n $deps $types $result)) (some $names))
             (if (== $types $sorts)
                 (gslt:implicit-arguments $deps $names)
                 $standard))
            ($other $standard))))
        ($other $standard)))))

(= (gslt:transform-spine $rule $side $path $name $depth)
   (case $rule
     (((rewrite $label $types $premises $left $right none)
       (gslt:spine-at $depth (gslt:capture-depth $name 0 (gslt:capture-sites-of $left $premises))))
      ((rewrite $label $types $premises $left $right (spec $deps $occurrences))
       (if (== $side premise)
           (case (gslt:premise-dependencies $rule $name)
             (((some $sorts) (gslt:spine-at $depth (some (gslt:length $sorts))))
              (none (gslt:spine-at $depth (gslt:capture-depth $name 0 (gslt:capture-sites-of $left $premises))))))
           (gslt:arguments? $rule (spec $deps $occurrences) $name $side $path)))
      ((rewrite $label $types $premises $left $right (inputs $origin $bindings))
       (case (gslt:premise-dependencies $rule $name)
         (((some $sorts) (gslt:operand-spine $bindings $side $path $name $sorts $depth))
          (none (gslt:spine-at $depth (gslt:capture-depth $name 0 (gslt:capture-sites-of $left $premises)))))))
      ($other none))))

(= (gslt:transform-metavariable $name $rule)
   (if (and (not (== $name "")) (str:is-all-in word $name))
       (format-args "${}" ($name))
       (let* (($captures (gslt:capture-sites-of (gslt:side-pattern $rule left) (gslt:rule-premises $rule)))
              ($names (gslt:dedup (gslt:append (gslt:names $captures) (gslt:names (gslt:side-pattern $rule right)))))
              ($index (gslt:get-or (gslt:index-of $name $names 0) 0)))
         (format-args "$!{}" ($index)))))

; In a produced term an unassigned object name stays itself. A step
; premise can supply assignments from either endpoint of its proof.
(= (gslt:use-port $side) (case $side (((use $port $bindings) $port) ((operand $sites) premise) ((support $base $positions) premise) ($other $other))))
(= (gslt:transform-use (formed $schema $annotations) $port $scope $path $name $bindings)
   (if (== (gslt:find-binding $name $bindings) none)
       (gslt:transform-variable (formed object $annotations) $port $scope $path $name)
       (gslt:transform-variable (formed $schema $annotations) $port $scope $path $name)))

(= (gslt:transform-variable object $side $scope $path $name) (token (repr $name)))
(= (gslt:transform-variable inference $side $scope $path $name) (token (format-args "${}" ($name))))
(= (gslt:transform-variable (formed inference $annotations) $side $scope $path $name)
   (gslt:transform-variable inference $side $scope $path $name))
(= (gslt:transform-variable (formed object $annotations) $side $scope $path $name)
   (case (gslt:lookup-type $annotations $path)
     (((some (FreeSort $type $bound))
       (form (LCons (token (format-args "(Free {})" ((gslt:transform-type $type))))
                    (LCons (token (repr $name)) LNil))))
      ($other (gslt:bad "missing free-name formation" $name)))))
(= (gslt:transform-variable (formed (schema $rule) $annotations) $side $scope $path $name)
   (if (== (gslt:use-port $side) premise)
       (case (gslt:premise-dependencies $rule $name)
         (((some $sorts)
           (case ((gslt:lookup-type $annotations $path) (gslt:transform-spine $rule $side $path $name (gslt:length $scope)))
             ((((some (FreeSort $type $bound)) (some $args))
               (if (gslt:arguments-typed $bound $args $sorts)
                   (gslt:transform-variable (schema $rule) $side $scope $path $name)
                   (gslt:bad "a premise binder argument has the wrong sort" ($name $path))))
              ($other (gslt:bad "a premise needs a formed binding occurrence" ($name $path))))))
          (none (gslt:transform-variable (schema $rule) $side $scope $path $name))))
       (gslt:transform-variable (schema $rule) $side $scope $path $name)))
(= (gslt:transform-variable (formed (lexical $parameter $binder $locals $parent) $annotations) $side $scope $path $name)
   (gslt:lexical-variable $parameter $binder $locals (formed $parent $annotations) $side $scope $path $name))
(= (gslt:transform-variable (lexical $parameter $binder $locals $parent) $side $scope $path $name)
   (gslt:lexical-variable $parameter $binder $locals $parent $side $scope $path $name))
(= (gslt:lexical-variable $parameter $binder $locals $parent $side $scope $path $name)
   (if (== $parameter $name) (token $binder)
     (case (gslt:index-of $name $locals 0)
       (((some $i) (token (format-args "$!{}_{}" ($binder $i))))
        (none (gslt:transform-variable $parent $side $scope $path $name))))))
(= (gslt:transform-variable (schema $rule) $side $scope $path $name)
   (let $token (token (gslt:transform-metavariable $name $rule))
     (case (gslt:transform-spine $rule $side $path $name (gslt:length $scope))
       (((some LNil) $token)
        ((some $arguments)
         (form (LCons (token "@apply") (LCons $token
           (gslt:transform-arguments object $side $scope LNil 0 $arguments)))))
        (none (gslt:bad "undeclared binder dependency" $name))))))

; Frame extraction allows exactly a one-place transport. Other fields must
; be independent parameters. Inspecting them would be an additional guard.
(= (gslt:transform-hole $before $after $left $right)
   (if (and (== $left (fvar $before)) (== $right (fvar $after))) term
       (case ($left $right)
         ((((lambda $x (fvar $s)) (lambda $y (fvar $t)))
           (if (and (== $x $y) (and (== $s $before) (== $t $after))) binder none))
          ($other none)))))

(= (gslt:transform-slot $before $after $index $used $found LNil LNil) $found)
(= (gslt:transform-slot $before $after $index $used $found (LCons $x $xs) (LCons $y $ys))
   (case (gslt:transform-hole $before $after $x $y)
     ((none
       (case $x
         (((fvar $other)
           (if (and (== $x $y) (not (gslt:member $other $used)))
               (gslt:transform-slot $before $after (+ $index 1) (LCons $other $used) $found $xs $ys)
               none))
          ($blocked none))))
      ($hole
       (if (== $found none)
           (gslt:transform-slot $before $after (+ $index 1) $used (some ($index $hole)) $xs $ys)
           none)))))
(= (gslt:transform-slot $before $after $index $used $found LNil (LCons $y $ys)) none)
(= (gslt:transform-slot $before $after $index $used $found (LCons $x $xs) LNil) none)

(= (gslt:transform-frame $language $before $after $annotations (apply $head $xs) (apply $target $ys))
   (if (and (== $head $target) (not (== $before $after)))
       (let $label (repr $head)
         (case (gslt:transform-slot $before $after 0 (LCons $before (LCons $after LNil)) none $xs $ys)
           (((some ($port term)) (Frame (format-args "(context {} {})\n" ($label $port))))
            ((some ($port binder))
             (let* (((some $operator) (gslt:find-rule $head (gslt:language-terms $language)))
                    ((some $parameter) (gslt:nth (gslt:occurrence-params $operator $xs) $port))
                    ((some (tarrow $domain $codomain)) (gslt:parameter-type $parameter)))
               (Frame (format-args "(context {} {} (body {}))\n" ($label $port (gslt:transform-type $domain))))))
            (none none))))
       none))
; A vector consumes a prefix. Only independent parameters may precede
; the changed slot, and only the remainder may follow it. A bag or set
; selects one arbitrary member when the other members form the rest.
(= (gslt:collection-place vec $index $size)
   (if (== (+ $index 1) $size) (some (repr $index)) none))
(= (gslt:collection-place bag $index $size) (if (== $size 1) (some "each") none))
(= (gslt:collection-place set $index $size) (if (== $size 1) (some "each") none))
(= (gslt:transform-frame $language $before $after $annotations (coll $kind $xs (some $rest))
                                                               (coll $target $ys (some $tail)))
   (if (and (== $kind $target)
            (and (== $rest $tail)
                 (not (or (== $before $after) (or (== $before $rest) (== $after $rest))))))
       (let $used (LCons $before (LCons $after (LCons $rest LNil)))
         (case (gslt:transform-slot $before $after 0 $used none $xs $ys)
           (((some ($port term))
             (case ((gslt:lookup-type $annotations LNil) (gslt:collection-place $kind $port (gslt:length $xs)))
               ((((some $head) (some $place)) (Frame (format-args "(context {} {})\n" ($head $place))))
                ($other none))))
            ($other none)))) none))

(= (gslt:formation-pair homogeneous $left $right $base)
   (let $sort (gslt:choose-formation (gslt:dedup (gslt:append $left (gslt:append $right $base))))
     ($sort $sort)))
(= (gslt:formation-pair directional $left $right $base)
   (let* (($fallback (gslt:dedup (gslt:append $left (gslt:append $right $base))))
          ($source (gslt:choose-formation (if (== $left LNil) $fallback $left)))
          ($target (gslt:choose-formation (if (== $right LNil) $fallback $right))))
     ($source $target)))

(= (gslt:formation-context $terms $types $premises $bound $lhs $rhs)
   (gslt:reading-context (schema $types $premises $lhs $rhs)
     (gslt:append (gslt:occurrences $terms $bound unsorted $lhs)
                  (gslt:occurrences $terms $bound unsorted $rhs))))

; A variable that occurs only between two relation calls can get its sort
; from another rule of the presentation. Keep local readings when available.
(= (gslt:formation-contexts $mode (language $name $types $terms $laws $rules) $schema $occurrences)
   (let $local (gslt:oks (gslt:checked-readings $mode $terms LNil $schema $occurrences))
     (if (or (not (== $local LNil)) (== (gslt:schema-calls $schema) LNil)) $local
         (case (gslt:infer-signatures $terms (gslt:append $laws $rules))
           (((Ok $signatures) (gslt:oks (gslt:checked-readings $mode $terms $signatures $schema $occurrences)))
            ($other LNil))))))

(= (gslt:rule-formation $mode $calls $language $types $premises $bound $lhs $rhs)
   (let* (($terms (gslt:language-terms $language))
          ($left-sorts (gslt:formation-candidates $language $types $bound $lhs))
          ($right-sorts (gslt:formation-candidates $language $types $bound $rhs))
          ($seed (if (or (== $left-sorts LNil) (== $right-sorts LNil))
                     (gslt:formation-context $terms $types $premises $bound $lhs $rhs) $types))
          ($sources (gslt:dedup (if (== $left-sorts LNil)
                                    (gslt:formation-candidates $language $seed $bound $lhs) $left-sorts)))
          ($targets (gslt:dedup (if (== $right-sorts LNil)
                                    (gslt:formation-candidates $language $seed $bound $rhs) $right-sorts)))
          (($source $target) (gslt:formation-pair $mode $sources $targets
                              (gslt:root-types (gslt:language-types $language)))))
     (gslt:formation-at $calls $language $types $premises $bound $lhs $rhs $source $target)))

; Inferred and ascribed endpoints share one occurrence context. In
; particular the same free name cannot be assigned two different sorts.
(= (gslt:formation-at $calls $language $types $premises $bound $lhs $rhs $source $target)
   (let* (($terms (gslt:language-terms $language))
          ($occurrences (gslt:append (gslt:occurrences $terms $bound $source $lhs)
                                    (gslt:occurrences $terms $bound $target $rhs)))
          ($context (gslt:choose-formation (gslt:dedup
                      (gslt:formation-contexts $calls $language (schema $types $premises $lhs $rhs) $occurrences))))
          ($left (gslt:carrier-annotations $language $context $bound LNil $source $lhs))
          ($right (gslt:carrier-annotations $language $context $bound LNil $target $rhs)))
     (Formation $source $target $context $left $right)))

; Two appearances of a literal can choose their carriers independently
; in a directional judgment. A repeated formal still has a single sort
; in the joint context. Equations and context frames remain homogeneous.
(= (gslt:step-formation $language $types $premises $bound $lhs $rhs)
   (gslt:rule-formation directional directional $language $types $premises $bound $lhs $rhs))

(= (gslt:transform-endpoint-sorts $scope $source $target)
   (if (== $source $target) (gslt:transform-type-in $scope $source)
       (format-args "(sorts {} {})" ((gslt:transform-type-in $scope $source) (gslt:transform-type-in $scope $target)))))

; A tuple is one ordered sequence of input and output positions. Each
; field sees its own captures and those received in the earlier fields.
(= (gslt:transform-relation-args $language $context $schema $ambient $bindings LNil)
   (Arguments LNil LNil $bindings))
(= (gslt:transform-relation-args $language $context $schema ($bound $scope) $bindings (LCons $arg $rest))
   (let* (($candidates (gslt:formation-candidates $language $context $bound $arg))
          ($type (gslt:choose-formation $candidates))
          ($annotation (gslt:carrier-annotations $language $context $bound LNil $type $arg))
          ($sites (gslt:sites right (gslt:replicate (gslt:length $bound) positional LNil) LNil $arg))
          ($here (gslt:formed-first-bindings LNil $annotation $sites (gslt:dedup (gslt:site-names $sites))))
          ($after (gslt:bind-replies $bindings $here))
          ($port (gslt:premise-schema $schema (gslt:reply-spines $schema $after)))
          ($value (gslt:transform-pattern (formed $port $annotation) (operand $sites) $scope LNil $arg))
          ((Arguments $sorts $values $returns)
           (gslt:transform-relation-args $language $context $schema ($bound $scope) $after $rest)))
     (Arguments (LCons (token (gslt:transform-type-in $scope $type)) $sorts) (LCons $value $values) $returns)))

(= (gslt:premise-scope $schema $names LNil) $names)
(= (gslt:premise-scope $schema $names (LCons $sort $more))
   (gslt:premise-scope $schema (LCons (gslt:scope-name $schema none $names) $names) $more))

(= (gslt:close-names LNil $body) $body)
(= (gslt:close-names (LCons $name $rest) $body) (gslt:close-names $rest (gslt:binder-form $name $body)))

(= (gslt:scope-goal LNil $names $body) $body)
(= (gslt:scope-goal (LCons $sort $sorts) $names $body)
   (let $binders (LCons $sort $sorts)
     (form (LCons (token "scope")
       (LCons (form (LCons (token "sorts") (gslt:transform-sort-list (gslt:reverse $binders))))
       (LCons (gslt:close-names (gslt:take (gslt:length $binders) $names) $body) LNil))))))

; A formal first required by a call lives in the caller's context. A
; binder opened only for this premise cannot become one of its arguments.
(= (gslt:call-inputs $bindings LNil) $bindings)
(= (gslt:call-inputs $bindings (LCons (binding $n $names $sorts $type) $rest))
   (gslt:call-inputs
     (if (== (gslt:find-binding $n $bindings) none)
         (LCons (binding $n LNil LNil $type) $bindings) $bindings)
     $rest))

(= (gslt:conditions $ctx $clause LNil) (Conditions LNil LNil))
(= (gslt:conditions $ctx $clause (LCons $test $rest))
   (case (gslt:conditions $ctx $clause $rest)
     (((Conditions $calls $excluded)
       (let $keep (Conditions (LCons $test $calls) $excluded)
         (case $test
           (((fresh $name $p)
             (let $subjects (gslt:guarded-slots (gslt:context-names $ctx) $clause $name $p)
               (if (== $subjects LNil) $keep
                   (if (gslt:member $name (gslt:pattern-names $p))
                       (gslt:bad "a local freshness subject contains the name required to be absent" $name)
                       (Conditions $calls (LCons ((some $name) $subjects) $excluded))))))
            ($other $keep)))))
      ($bad $bad))))

(= (gslt:constrained $name LNil) False)
(= (gslt:constrained $name (LCons ($binder $subjects) $rest))
   (or (gslt:member $name $subjects) (gslt:constrained $name $rest)))
(= (gslt:excluded-slot $name $slot LNil) False)
(= (gslt:excluded-slot $name $slot (LCons ($binder $subjects) $rest))
   (or (and (== $slot $binder) (gslt:member $name $subjects)) (gslt:excluded-slot $name $slot $rest)))
(= (gslt:permitted-slots $mask $name LNil $types) (Slots LNil $types))
(= (gslt:permitted-slots $mask $name (LCons $n $ns) (LCons $t $ts))
   (let (Slots $names $types) (gslt:permitted-slots $mask $name $ns $ts)
     (if (gslt:excluded-slot $name $n $mask) (Slots $names $types)
         (Slots (LCons $n $names) (LCons $t $types)))))
(= (gslt:permitted-bindings $mask $values)
   (if (== $mask LNil) $values
       (case $values
         ((LNil LNil)
          ((LCons (binding $x $names $sorts $ty) $rest)
           (let (Slots $ns $ts) (gslt:permitted-slots $mask $x $names $sorts)
             (LCons (binding $x $ns $ts $ty) (gslt:permitted-bindings $mask $rest))))))))

; An implicit variable can only use binders visible at every occurrence.
; The common part is the outer end of the telescope (innermost first).
; Repeated variables are therefore independent of which field is read first.
(= (gslt:shared-depth $x $depth LNil) $depth)
(= (gslt:shared-depth $x $depth (LCons (spine $n $port $path $k) $rest))
   (gslt:shared-depth $x (if (and (== $x $n) (< $k $depth)) $k $depth) $rest))

; The caller already knows where each received value was bound.
; For laws these places come from both sides. Each step adds its own
; returned sites before the next premise reads them.
(= (gslt:binding-places LNil) LNil)
(= (gslt:binding-places (LCons (binding $n $names $sorts $type) $rest))
   (LCons (mlambda (gslt:length $sorts) LNil (fvar $n)) (gslt:binding-places $rest)))

(= (gslt:premise-support $sites $depth $p)
   (case $p
     (((fresh $name $term) (LCons (spine $name implicit LNil $depth) LNil))
      ((query $name $args) (gslt:spine-list implicit LNil $depth 0 $args))
      ((allof $collection $parameter $body)
       (let* (($opened (gslt:max $depth (gslt:in-place-depth $sites (fvar $collection))))
              ($inside (apply "" (LCons (mlambda $opened LNil (fvar $parameter)) (LCons $sites LNil)))))
         (gslt:outer-spines $parameter (gslt:premise-support $inside $opened $body))))
      ((step $s $t) (gslt:call-support (gslt:max $depth (gslt:in-place-depth $sites $s)) $s $t))
      ((path $s $t) (gslt:call-support (gslt:max $depth (gslt:in-place-depth $sites $s)) $s $t))
      ((scoped $b $ty $s $t) (gslt:call-support (+ $depth (gslt:length $b)) $s $t))
      ((scoped-path $b $ty $to $s $t) (gslt:call-support (+ $depth (gslt:length $b)) $s $t))
      ($other LNil))))

(= (gslt:outer-spines $name LNil) LNil)
(= (gslt:outer-spines $name (LCons (spine $n $p $path $k) $rest))
   (let $tail (gslt:outer-spines $name $rest)
     (if (== $n $name) $tail (LCons (spine $n $p $path $k) $tail))))
(= (gslt:call-support $depth $s $t)
   (gslt:spine-list implicit LNil $depth 0 (LCons $s (LCons $t LNil))))
(= (gslt:premises-support $sites LNil) LNil)
(= (gslt:premises-support $sites (LCons $p $ps))
   (gslt:append (gslt:premise-support $sites 0 $p) (gslt:premises-support $sites $ps)))

(= (gslt:scope-spines (lexical $p $b $locals $parent) $bindings)
   (gslt:scope-spines $parent $bindings))
(= (gslt:scope-spines (schema (rewrite $label $ctx $ps $lhs $rhs $kind)) $bindings)
   (let (Conditions $calls $mask) (gslt:conditions $ctx ($lhs none $ps) $ps)
     (gslt:apply-spines $lhs $rhs $calls $mask $bindings)))

(= (gslt:apply-spines $lhs $rhs $calls $mask $bindings)
   (let* (($allowed (gslt:permitted-bindings $mask $bindings))
          ($sites (gslt:capture-sites-of (apply "" (gslt:binding-places $allowed)) $calls))
          ($uses (gslt:append (gslt:call-support 0 $lhs $rhs) (gslt:premises-support $sites $calls))))
     (gslt:restrict-bindings $mask $uses $allowed)))

; Narrow only the dependency telescope. A premise which invokes a
; variable in place still opens the variable's original scope.
(= (gslt:restrict-bindings $mask $uses LNil) LNil)
(= (gslt:restrict-bindings $mask $uses (LCons (binding $x $names $sorts $type) $rest))
   (let* (($arity (gslt:length $sorts))
          ($depth (if (gslt:constrained $x $mask) $arity (gslt:shared-depth $x $arity $uses))))
     (LCons (if (== $depth $arity)
                (binding $x $names $sorts $type)
                (binding $x (gslt:replicate $depth positional LNil)
                  (gslt:reverse (gslt:take $depth (gslt:reverse $sorts))) $type))
            (gslt:restrict-bindings $mask $uses $rest))))

(= (gslt:has-local-bindings LNil) False)
(= (gslt:has-local-bindings (LCons (binding $x $names $sorts $type) $rest))
   (if (== $sorts LNil) (gslt:has-local-bindings $rest) True))
(= (gslt:reply-spines $schema $bindings)
   (if (gslt:has-local-bindings $bindings)
       (gslt:scope-spines $schema $bindings)
       $bindings))

(= (gslt:bind-replies $known LNil) $known)
(= (gslt:bind-replies $known (LCons (binding $n $names $sorts $type) $rest))
   (gslt:bind-replies
     (if (== (gslt:find-binding $n $known) none)
         (LCons (binding $n $names $sorts $type) $known)
         $known) $rest))

(= (gslt:render-transition-premise $head $schema $source $target $from $to $left $right $binders ($bound $scope) $dependencies $bindings)
   (let* (($names (gslt:premise-scope $schema $scope $binders))
          ($requests (gslt:sites left $dependencies LNil $from))
          ($inputs (gslt:formed-first-bindings $left LNil $requests (gslt:dedup (gslt:site-names $requests))))
          ($known (gslt:call-inputs $bindings $inputs))
          ($sites (gslt:sites right $dependencies LNil $to))
          ($returns (gslt:formed-first-bindings LNil $right $sites (gslt:dedup (gslt:site-names $sites))))
          ($after (gslt:bind-replies $known $returns))
          ($call (gslt:premise-schema $schema (gslt:reply-spines $schema $after)))
          ($input (gslt:transform-pattern (formed $call $left) (operand $requests) $names LNil $from))
          ($output (gslt:transform-pattern (formed $call $right) (operand $sites) $names LNil $to))
          ($body (form (LCons (token $head) (LCons (token (gslt:transform-endpoint-sorts $names $source $target))
                       (LCons $input (LCons $output LNil)))))))
     (Premise (gslt:scope-goal $binders $names $body) $after)))

(= (gslt:render-bound-transition $head $language $context $schema $source $target $input $output $binders ($bound $scope) $dependencies $bindings)
   (let* (($inside (gslt:append $binders $bound))
          ($left (gslt:carrier-annotations $language $context $inside LNil $source $input))
          ($right (gslt:carrier-annotations $language $context $inside LNil $target $output)))
     (gslt:render-transition-premise $head $schema $source $target $input $output $left $right $binders ($bound $scope) $dependencies $bindings)))

; An in-place premise returns in the source's named context. An explicit
; telescope names its dependencies by position, even under further binders.
(= (gslt:implicit-transition $head $language $context $schema $input $output $bindings ($ambient $scope) $captured $source $dependencies)
   (if (or (== $ambient LNil) (== $ambient $captured))
       (let* (($targets (gslt:formation-candidates $language $context $captured $output))
              ($target (if (== $targets LNil) $source (gslt:choose-formation $targets)))
              ($new (if (== $ambient LNil) $captured LNil)))
         (gslt:render-bound-transition $head $language $context $schema $source $target $input $output $new ($ambient $scope) $dependencies $bindings))
       (Premise (gslt:bad "incompatible local scopes in a step premise" $input) $bindings)))

(= (gslt:private-premise-names $bindings LNil) LNil)
(= (gslt:private-premise-names $bindings (LCons $name $rest))
   (let $tail (gslt:private-premise-names $bindings $rest)
     (if (== (gslt:find-binding $name $bindings) none) (LCons $name $tail) $tail)))

(= (gslt:render-each $language $context $schema $bindings ($bound $scope) $collection $parameter $body
                     (tcoll $kind $element) $captured)
   (if (or (== $bound LNil) (or (== $captured LNil) (== $bound $captured)))
       (let* (($new (if (== $bound LNil) $captured LNil))
              ($inside (gslt:append $new $bound))
              ($names (gslt:premise-scope $schema $scope $new))
              ($member (gslt:scope-name $schema (some $parameter) $names))
              ($locals (gslt:private-premise-names $bindings
                         (gslt:drop-name $parameter (gslt:dedup (gslt:premise-typed-variables $body)))))
              ($local-schema (lexical $parameter $member $locals $schema))
              ($local-context (LCons ($parameter $element) $context))
              ($local-bindings (LCons (binding $parameter LNil $inside $element) $bindings))
              ((Premise $goal $discarded)
                 (gslt:transform-premise $language $local-context $local-schema $local-bindings ($inside $names) $body))
              ($subject (gslt:transform-variable $schema premise $names LNil $collection))
              ($each (form (LCons (token "each") (LCons (token (gslt:transform-type (tcoll $kind $element)))
                           (LCons $subject (LCons (gslt:binder-form $member $goal) LNil)))))))
         (Premise (gslt:scope-goal $new $names $each) $bindings))
       (Premise (gslt:bad "incompatible local scopes in a collection premise" $collection) $bindings)))

(= (gslt:transform-transition-premise $head $language $context $schema $bindings ($bound $scope) $input $output)
   (let $capture (case $input (((fvar $name) (gslt:find-binding $name $bindings)) ($other none)))
     (case $capture
       (((some (binding $n $ns (LCons $sort $sorts) $type))
         (gslt:implicit-transition $head $language $context $schema $input $output $bindings ($bound $scope)
                                   (LCons $sort $sorts) $type $ns))
        ($root
         (let (Formation $source $target $ignored $left $right)
              (gslt:step-formation $language $context LNil $bound $input $output)
           (gslt:render-transition-premise $head $schema $source $target $input $output $left $right LNil ($bound $scope)
             (gslt:replicate (gslt:length $bound) positional LNil) $bindings)))))))

; Testing support does not force an open argument to be constant. Open
; the argument at fresh names of its own sorts. Repeated occurrences of
; the same metavariable use the same opening, including below a binder.
(= (gslt:support-ports $bindings $ambient $uses LNil $new $positions)
   (Openings $new $positions))
(= (gslt:support-ports $bindings $ambient $uses (LCons $x $rest) $new $positions)
   (case (gslt:find-binding $x $bindings)
     (((some (binding $x $deps $sorts $type))
       (let* (($arity (gslt:length $sorts))
              ($provided (gslt:shared-depth $x $arity $uses))
              ($extra (gslt:take (- $arity $provided) $sorts))
              ($outside (if (== $sorts $ambient) $new (gslt:append $extra $new)))
              ($offset (if (== $sorts $ambient) $arity (+ (gslt:length $ambient) (gslt:length $outside)))))
         (gslt:support-ports $bindings $ambient $uses $rest $outside (LCons ($x $offset) $positions))))
      (none (gslt:support-ports $bindings $ambient $uses $rest $new $positions)))))

(= (gslt:nominal-test $language $context $schema $bindings ($bound $scope) $name $subject)
   (let* (($free (gslt:dedup (gslt:pattern-names $subject)))
          ($captures (gslt:reply-spines $schema $bindings))
          ($uses (gslt:spine-occurrences premise LNil 0 $subject))
          ((Openings $new $positions) (gslt:support-ports $captures $bound $uses $free LNil LNil))
          ($inside (gslt:append $new $bound))
          ($names (gslt:premise-scope $schema $scope $new))
          ($type (gslt:choose-formation (gslt:formation-candidates $language $context $inside $subject)))
          ($annotation (gslt:carrier-annotations $language $context $inside LNil $type $subject))
          ($term (gslt:transform-pattern (formed $schema $annotation) (support (gslt:length $names) $positions) $names LNil $subject))
          ($atom (if (== (gslt:lookup-type $context $name) none)
                     (form (LCons (token "literal-name") (LCons (token (repr $name)) LNil)))
                     (gslt:transform-variable $schema premise $names LNil $name)))
          ($sort (token (gslt:transform-type-in $names $type)))
          ($body (form (LCons (token "fresh") (LCons $sort (LCons $atom (LCons $term LNil)))))))
     (Premise (gslt:scope-goal $new $names $body) $bindings)))

(= (gslt:transform-premise $language $context $schema $bindings ($bound $scope) $premise)
   (case $premise
     (((step $input $output)
       (gslt:transform-transition-premise "step" $language $context $schema $bindings ($bound $scope) $input $output))
      ((path $input $output)
       (gslt:transform-transition-premise "path" $language $context $schema $bindings ($bound $scope) $input $output))
      ((scoped $binders $type $input $output)
       (gslt:render-bound-transition "step" $language $context $schema $type $type $input $output $binders ($bound $scope)
         (gslt:replicate (+ (gslt:length $bound) (gslt:length $binders)) positional LNil) $bindings))
      ((scoped-path $binders $from $to $input $output)
       (gslt:render-bound-transition "path" $language $context $schema $from $to $input $output $binders ($bound $scope)
         (gslt:replicate (+ (gslt:length $bound) (gslt:length $binders)) positional LNil) $bindings))
      ((query $relation $args)
       (let (Arguments $sorts $values $returns) (gslt:transform-relation-args $language $context $schema ($bound $scope) $bindings $args)
         (Premise (form (LCons (token "relation") (LCons (token (repr $relation))
           (LCons (form (LCons (token "sorts") $sorts)) $values)))) $returns)))
      ((fresh $name $subject)
       (gslt:nominal-test $language $context $schema $bindings ($bound $scope) $name $subject))
      ((allof $collection $parameter $body)
       (case (gslt:find-binding $collection $bindings)
         (((some (binding $collection $names $captured (tcoll $kind $element)))
           (gslt:render-each $language $context $schema $bindings ($bound $scope) $collection $parameter $body
                            (tcoll $kind $element) $captured))
          ($other (Premise (gslt:bad "quantification needs a captured finite collection" $collection) $bindings)))))
      ($other (Premise (gslt:bad "a premise needs a scoped judgment" $other) $bindings)))))

(= (gslt:premise-schema (schema (rewrite $name $ctx $ps $l $r $binding)) $bindings)
   (let $origin (case $binding (((inputs $given $prior) $given) ($other $binding)))
     (schema (rewrite $name $ctx $ps $l $r (inputs $origin $bindings)))))
(= (gslt:premise-schema (lexical $parameter $binder $locals $parent) $bindings)
   (lexical $parameter $binder $locals (gslt:premise-schema $parent $bindings)))

(= (gslt:transform-premises $language $context $schema $bindings LNil) (Premises LNil $bindings))
(= (gslt:transform-premises $language $context $schema $bindings (LCons $premise $rest))
   (let* (($current (gslt:premise-schema $schema (gslt:reply-spines $schema $bindings)))
          ((Premise $goal $next) (gslt:transform-premise $language $context $current $bindings (LNil LNil) $premise))
          ((Premises $tail $returns) (gslt:transform-premises $language $context $schema $next $rest)))
     (Premises (LCons $goal $tail) $returns)))

(= (gslt:premise-suffix LNil) "")
(= (gslt:premise-suffix (LCons $goal $rest))
   (format-args " {}" ((gslt:transform-text (form (LCons (token "when") (LCons $goal $rest)))))))

(= (gslt:rewrite-instance $language (rewrite $name $types $premises $lhs $rhs $binding))
   (case (gslt:conditions $types ($lhs none $premises) $premises)
     (((Conditions $calls $mask) (gslt:form-rewrite $language (rewrite $name $types $premises $lhs $rhs $binding) $calls $mask))
      ($bad $bad))))

(= (gslt:form-rewrite $language (rewrite $name $types $premises $lhs $rhs $binding) $calls $mask)
   (let* (((Formation $source $target $context $left $right)
            (gslt:step-formation $language $types $premises LNil $lhs $rhs))
          ($schema (schema (rewrite $name $context $premises $lhs $rhs $binding)))
          ($captures (gslt:sites left LNil LNil $lhs))
          ($first (gslt:formed-first-bindings $left LNil $captures (gslt:dedup (gslt:site-names $captures))))
          ($initial (gslt:permitted-bindings $mask $first))
          ((Premises $goals $final) (gslt:transform-premises $language $context $schema $initial $calls))
          ($bindings (gslt:reply-spines $schema $final)))
     (case (gslt:formed-rewrite $mask (rewrite $name $context $calls $lhs $rhs $binding) $left $right $captures $bindings)
       (((Ok $declared) (gslt:render-rewrite $declared $source $target $left $right $goals
                          (if (== $binding none) (use right $bindings) right)))
        ($bad $bad)))))

(= (gslt:render-rewrite (rewrite $name $context $premises $lhs $rhs $binding) $source $target $left $right $goals $output)
   (let* (($schema (schema (rewrite $name $context $premises $lhs $rhs $binding)))
          ($from (gslt:transform-pattern (formed $schema $left) left LNil LNil $lhs))
          ($to (gslt:transform-pattern (formed $schema $right) $output LNil LNil $rhs)))
     (case (gslt:bad-in ($from $to $goals))
       ((none (Instance (gslt:transform-endpoint-sorts LNil $source $target) $from $to $goals
                (rewrite $name $context $premises $lhs $rhs $binding)))
        ((some $bad) $bad)))))

(= (gslt:transform-instance-text LNil) "")
(= (gslt:transform-instance-text (LCons (Instance $sort $lhs $rhs $premises $schema) $rest))
   (format-args " (at {} {} ~> {}{}){}" ($sort (gslt:transform-text $lhs) (gslt:transform-text $rhs)
      (gslt:premise-suffix $premises) (gslt:transform-instance-text $rest))))

(= (gslt:transform-rewrite-text (rewrite $name $types $premises $lhs $rhs $binding) $instances)
   (case $instances
     ((LNil
       (case (gslt:bad-in ((gslt:edit-pattern (CheckRule $types) 0 $lhs)
                           (gslt:edit-pattern (CheckRule $types) 0 $rhs)))
         (((some (gslt:bad $why $where)) (gslt:refused $why ($name $where)))
          (none (gslt:refused "the rewrite needs a source formation for its carrier occurrences" $name)))))
      ($cases
       (case (gslt:bad-in $cases)
         ((none (Rewrite (format-args "(rewrite {}{})\n" ((repr $name) (gslt:transform-instance-text $cases)))))
          ((some (gslt:bad $reason $detail)) (gslt:refused $reason ($name $detail)))))))))

(= (gslt:frame-instance $language $types $lhs $rhs $before $after)
   (let (Formation $type $same $context $left $right)
        (gslt:rule-formation homogeneous homogeneous $language $types (LCons (step (fvar $before) (fvar $after)) LNil) LNil $lhs $rhs)
     (case (gslt:transform-frame $language $before $after $left $lhs $rhs) (((Frame $frame) $frame) (none (empty))))))

(= (gslt:frame-text $body LNil) $body)
(= (gslt:frame-text $body (LCons $frame $rest))
   (gslt:frame-text (format-args "{}{}" ($body $frame)) $rest))

(= (gslt:compile-rewrite $language $rule)
   (gslt:transform-rewrite-text $rule
     (gslt:dedup (gslt:tuple-list (collapse (gslt:rewrite-instance $language $rule))))))

(= (gslt:emit-rewrite $language $rule $rest $body $rules $frames)
   (case (gslt:compile-rewrite $language $rule)
     (((Rewrite $text) (gslt:transform-rules $language $rest (format-args "{}{}" ($body $text)) (+ $rules 1) $frames))
      ($refused $refused))))

(= (gslt:transform-rules $language LNil $body $rules $frames)
   (Compiled $rules $frames (format-args "(step one)\n(native-binder lam)\n{}" ($body))))
(= (gslt:frame-places $language $rule)
   (case $rule
     (((rewrite $name $types (LCons (step (fvar $before) (fvar $after)) LNil) $lhs $rhs none)
       (gslt:dedup (gslt:tuple-list (collapse (gslt:frame-instance $language $types $lhs $rhs $before $after)))))
      ($other LNil))))

(= (gslt:transform-rules $language (LCons $rule $rest) $body $rules $frames)
   (let $places (gslt:frame-places $language $rule)
     (if (== $places LNil) (gslt:emit-rewrite $language $rule $rest $body $rules $frames)
         (gslt:transform-rules $language $rest (gslt:frame-text $body $places) $rules (+ $frames (gslt:length $places))))))

(= (gslt:transform-unit $terms $category none) (Unit ""))
(= (gslt:transform-unit $terms $category (some $label))
   (case (gslt:rule-of $label $terms)
     (((some (grule $label $category LNil $algebra $representation))
       (Unit (format-args " (unit ({}))" ((repr $label)))))
      ($other (gslt:refused "the carrier unit has a different result sort" $label)))))

; Declare the constructor and its parameter's structural collection as
; different carriers. Only the constructor receives its algebra.
(= (gslt:transform-carrier-options $all $category $element $algebra)
   (case $algebra
     (((algebra $flatten $unit)
       (if (== $element (tbase $category))
           (case (gslt:transform-unit $all $category $unit)
             (((Unit $suffix) (Options (format-args "{}{}" ((if $flatten " flatten" "") $suffix))))
              ($refused $refused)))
           (gslt:refused "the declared algebra needs a homogeneous carrier" $category)))
      ($other (Options "")))))

(= (gslt:transform-algebras $all LNil $body) (Algebras $body))
(= (gslt:transform-algebras $all (LCons (grule $label $category $params $algebra $representation) $rest) $body)
   (case (gslt:bare-carrier (grule $label $category $params $algebra $representation))
     (((some ($kind $element))
       (case (gslt:transform-carrier-options $all $category $element $algebra)
         (((Options $suffix)
           (gslt:transform-algebras $all $rest (format-args "{}(collection {} {} (rest {}) (sort {}){})\n"
             ($body (repr $label) $kind (gslt:transform-type (tcoll $kind $element)) (repr $category) $suffix))))
          ($refused $refused))))
      (none (case $algebra
        (((algebra $flatten $unit) (gslt:refused "a wrapped algebra needs a carrier declaration at its constructor" $label))
         ($other (gslt:transform-algebras $all $rest $body))))))))

(= (gslt:unary-constructor $terms $name)
   (case (gslt:rule-of $name $terms)
     (((some (grule $name $sort (LCons (psimple $arg (tbase $domain)) LNil) $algebra $representation))
       (Unary $domain $sort))
      ($other none))))

(= (gslt:typed-cancellation $terms $types $expanded $end)
   (case ($expanded $end)
     ((((apply $outer (LCons (apply $inner (LCons (fvar $x) LNil)) LNil)) (fvar $x))
       (case ((gslt:unary-constructor $terms $outer) (gslt:unary-constructor $terms $inner))
         ((((Unary $a $b) (Unary $b $a))
           (and (not (== $outer $inner)) (== (gslt:lookup-type $types $x) (some (tbase $b)))))
          ($other False))))
      ($other False))))

(= (gslt:transform-cancellation $terms $name $types $lhs $rhs $binding $body)
   (if (or (gslt:typed-cancellation $terms $types $lhs $rhs)
           (gslt:typed-cancellation $terms $types $rhs $lhs))
       (let* (($schema (schema (rewrite $name $types LNil $lhs $rhs $binding)))
              ($left (gslt:transform-pattern $schema left LNil LNil $lhs))
              ($right (gslt:transform-pattern $schema right LNil LNil $rhs)))
         (case (gslt:bad-in ($left $right))
           ((none (Equations (format-args "{}(equation {} {} = {})\n"
                    ($body (repr $name) (gslt:transform-text $left) (gslt:transform-text $right)))))
            ((some (gslt:bad $reason $detail)) (gslt:refused $reason ($name $detail))))))
       (gslt:refused "conversion requires search for typed equation witnesses" $name)))

(= (gslt:site-formation $left $right left $path) (gslt:lookup-type $left $path))
(= (gslt:site-formation $left $right right $path) (gslt:lookup-type $right $path))

(= (gslt:formed-first-bindings $left $right $sites LNil) LNil)
(= (gslt:formed-first-bindings $left $right $sites (LCons $name $rest))
   (let* (((some (site $n $side $path $names)) (gslt:first-site $name $sites))
          ((some (FreeSort $type $bound)) (gslt:site-formation $left $right $side $path)))
     (LCons (binding $name $names $bound $type) (gslt:formed-first-bindings $left $right $sites $rest))))

; Each parameter has one dependency telescope, shared by its occurrences.
(= (gslt:formed-binding-spec $context $occurrences $bindings none)
   (let (some $sites) (gslt:site-occurrences $bindings $occurrences)
     (spec (gslt:dependencies-of $context $bindings) $sites)))
(= (gslt:formed-binding-spec $context $occurrences $bindings (spec $deps $sites)) (spec $deps $sites))

(= (gslt:site-typing-error $lhs $rhs $left $right $deps LNil) none)
(= (gslt:site-typing-error $lhs $rhs $left $right $deps (LCons (occurrence $name $side $path $args) $rest))
   (let* (($pattern (if (== $side left) $lhs $rhs))
          ($occurrence (gslt:occurrence-at-path $pattern $path LNil))
          ($types ((gslt:site-formation $left $right $side $path)
                    (gslt:dependencies? (spec $deps LNil) $name) $occurrence)))
     (case $types
       ((((some (FreeSort $type $bound)) (some $sorts) (some ($name $scope)))
         (if (gslt:arguments-typed-in $scope $bound $args $sorts)
             (gslt:site-typing-error $lhs $rhs $left $right $deps $rest)
             (some ($name $side $path))))
        ($other (some ($name $side $path)))))))

; Recovering a binding from a higher-order pattern inverts its arguments.
; RuleBinding.variableSpine? needs distinct positions for that inverse.
; Instantiating a value already recovered need not invert anything.
(= (gslt:repeated-argument $side LNil) none)
(= (gslt:repeated-argument $side (LCons (occurrence $name $port $path $args) $rest))
   (if (and (== $side $port) (not (== (gslt:dedup $args) $args)))
       (some ($name $port $path))
       (gslt:repeated-argument $side $rest)))

; An exclusion refers to actual names in the telescope. Its other
; parameters must be used at their declared slots. Check written and
; inferred spines alike, including on the opposite side of an equation.
(= (gslt:respects-freshness $mask LNil $bindings $sites) True)
(= (gslt:respects-freshness $mask (LCons (site $x $side $path $names) $rest) $bindings $sites)
   (if (gslt:constrained $x $mask)
       (let (some (binding $x $deps $sorts $ty)) (gslt:find-binding $x $bindings)
         (case (gslt:arguments-from $deps 0 $names)
           (((some $args) (and (== (gslt:occurrences-at $x $side $path $sites) (LCons $args LNil))
                               (gslt:respects-freshness $mask $rest $bindings $sites)))
            (none False))))
       (gslt:respects-freshness $mask $rest $bindings $sites)))

(= (gslt:binding-error $mask $occurrences $bindings $kind $lhs $rhs $left $right $deps $sites)
   (if (if (== $mask LNil) True (gslt:respects-freshness $mask $occurrences $bindings $sites))
       (gslt:check-binding-sites $kind $lhs $rhs $left $right $deps $sites)
       (gslt:bad "a binder argument disagrees with a local freshness condition" $kind)))

(= (gslt:check-binding-sites $kind $lhs $rhs $left $right $deps $sites)
   (case (gslt:site-typing-error $lhs $rhs $left $right $deps $sites)
     (((some $site) (gslt:bad (if (== $kind equation) "an equation binder argument has the wrong sort"
                                                       "a rewrite binder argument has the wrong sort") $site))
      (none
       (case (gslt:repeated-argument left $sites)
         ((none none)
          ((some $site)
           (if (== $kind rewrite)
               (gslt:bad "a rewrite pattern repeats a binder argument" $site)
               (case (gslt:repeated-argument right $sites)
                 ((none none)
                  ((some $other) (gslt:bad "both equation patterns repeat binder arguments" ($site $other)))))))))))))

; The spine check concerns the substituted occurrences. A collection
; remainder still needs its whole value before it can be spliced.
(= (gslt:assignment-sites $bindings $right LNil) LNil)
(= (gslt:assignment-sites $bindings $right (LCons (site $n $side $path $scope) $more))
   (let $tail (gslt:assignment-sites $bindings $right $more)
     (case ((gslt:find-binding $n $bindings) (gslt:lookup-type $right $path))
       (((none (some (FreeSort (tbase $sort) $bound))) $tail)
        ($other (LCons (site $n $side $path $scope) $tail))))))

(= (gslt:formed-rewrite $mask (rewrite $name $context $premises $lhs $rhs $binding) $left $right $captures $bindings)
   (let* (($outputs (gslt:sites right LNil LNil $rhs))
          ($occurrences (gslt:append $captures (gslt:assignment-sites $bindings $right $outputs)))
          ($evidence (collapse (gslt:formed-binding-spec $context $occurrences $bindings $binding))))
     (case $evidence
       ((((spec $deps $sites))
         (case (gslt:binding-error $mask $occurrences $bindings rewrite $lhs $rhs $left $right $deps $sites)
           ((none (Ok (rewrite $name $context $premises $lhs $rhs (spec $deps $sites))))
            ($bad $bad))))
        ($other (gslt:bad "a rewrite needs a declared capture at every occurrence" $name))))))

; Either endpoint can introduce an implicit parameter. Pick a shortest
; typed telescope. Ties use the same ordering of local labels when the
; sides are exchanged. This choice never orients the equation.
(= (gslt:prefer-telescope (binding $n $ns $sorts $ty) (binding $x $xs $types $result))
   (let* (($a (gslt:length $sorts)) ($b (gslt:length $types)))
     (if (or (< $a $b) (and (== $a $b) (< (str:compare (repr ($ns $sorts)) (repr ($xs $types))) 0)))
         (binding $n $ns $sorts $ty) (binding $x $xs $types $result))))
(= (gslt:law-parameter $left $right $name LNil) none)
(= (gslt:law-parameter $left $right $name (LCons (site $n $side $path $names) $rest))
   (let $others (gslt:law-parameter $left $right $name $rest)
     (if (== $name $n)
         (let* (((some (FreeSort $type $bound)) (gslt:site-formation $left $right $side $path))
                ($here (binding $name $names $bound $type)))
           (case $others ((none (some $here)) ((some $then) (some (gslt:prefer-telescope $here $then))))))
         $others)))
(= (gslt:law-parameters $left $right $sites LNil) LNil)
(= (gslt:law-parameters $left $right $sites (LCons $name $more))
   (let (some $here) (gslt:law-parameter $left $right $name $sites)
     (LCons $here (gslt:law-parameters $left $right $sites $more))))

(= (gslt:equation-instance $language $name $types $premises $lhs $rhs $binding)
   (case (gslt:conditions $types ($lhs (some $rhs) $premises) $premises)
     (((Conditions $calls $mask) (gslt:form-equation $language $name $types $premises $lhs $rhs $binding $calls $mask))
      ($bad $bad))))

(= (gslt:form-equation $language $name $types $premises $lhs $rhs $binding $calls $mask)
   (let* (((Formation $type $same $context $left $right)
            (gslt:rule-formation homogeneous directional $language $types $premises LNil $lhs $rhs))
          ($occurrences (gslt:append (gslt:sites left LNil LNil $lhs) (gslt:sites right LNil LNil $rhs)))
          ($initial (gslt:law-parameters $left $right $occurrences (gslt:dedup (gslt:site-names $occurrences))))
          ($bindings (gslt:apply-spines $lhs $rhs $calls $mask $initial))
          ((spec $deps $sites) (gslt:formed-binding-spec $context $occurrences $bindings $binding)))
     (case (gslt:binding-error $mask $occurrences $bindings equation $lhs $rhs $left $right $deps $sites)
       ((none
         (let* (($schema (schema (rewrite $name $context $calls $lhs $rhs (spec $deps $sites))))
                ($from (gslt:transform-pattern (formed $schema $left) left LNil LNil $lhs))
                ($to (gslt:transform-pattern (formed $schema $right) right LNil LNil $rhs))
                ((Premises $goals $returns) (gslt:transform-premises $language $context $schema $bindings $calls)))
           (case (gslt:bad-in ($from $to $goals))
             ((none (EquationInstance $type $context $from $to $goals (rewrite $name $context $calls $lhs $rhs (spec $deps $sites))))
              ((some $bad) $bad)))))
        ($bad $bad)))))

(= (gslt:equation-instance-text LNil) "")
(= (gslt:equation-instance-text (LCons (EquationInstance $type $ctx $from $to $goals $schema) $rest))
   (format-args " (at {} {} = {}{}){}" ((gslt:transform-type $type)
     (gslt:transform-text $from) (gslt:transform-text $to) (gslt:premise-suffix $goals)
     (gslt:equation-instance-text $rest))))

(= (gslt:transform-equation-schemas $language LNil $body) (Equations $body))
(= (gslt:transform-equation-schemas $language (LCons (equation $name $types $premises $lhs $rhs $binding) $rest) $body)
   (let $instances (gslt:dedup (gslt:tuple-list (collapse
                       (gslt:equation-instance $language $name $types $premises $lhs $rhs $binding))))
     (case $instances
       ((LNil (gslt:refused "an equation needs a scoped formation" $name))
        ($cases
         (case (gslt:bad-in $cases)
           ((none (gslt:transform-equation-schemas $language $rest
                     (format-args "{}(equation {}{})\n" ($body (repr $name) (gslt:equation-instance-text $cases)))))
            ((some (gslt:bad $reason $detail)) (gslt:refused $reason ($name $detail))))))))))

(= (gslt:transform-equations $language $equations $body)
   (case $equations
     (((LCons (equation $name $types LNil $lhs $rhs $binding) LNil)
       (let $terms (gslt:language-terms $language)
         (if (or (gslt:typed-cancellation $terms $types $lhs $rhs)
                 (gslt:typed-cancellation $terms $types $rhs $lhs))
             (gslt:transform-cancellation $terms $name $types $lhs $rhs $binding $body)
             (gslt:transform-equation-schemas $language $equations $body))))
      ($other (gslt:transform-equation-schemas $language $equations $body)))))

(= (gslt:formation-for $formations (tbase $sort)) (gslt:lookup-type $formations $sort))
(= (gslt:formation-for $formations (tarrow $a $b)) none)
(= (gslt:formation-for $formations (tcoll $kind $element)) none)
(= (gslt:formation-for $formations (tmulti $type)) none)

(= (gslt:formed-equation-instances $formations LNil) LNil)
(= (gslt:formed-equation-instances $formations (LCons (EquationInstance $type $ctx $from $to $goals $schema) $rest))
   (let $tail (gslt:formed-equation-instances $formations $rest)
     (case (gslt:formation-for $formations $type)
       ((none $tail)
        ((some $conv) (LCons (FormedEquation $conv $schema) $tail))))))

; Read the selected binder spines as applications in the rule syntax.
; The same occurrence declarations drive the notation renderer and this
; reading into ordinary inference schemas.
(= (gslt:explicit-rule-pattern $rule $side $depth $path $term)
   (case $term
     (((fvar $name)
       (case (gslt:transform-spine $rule $side $path $name $depth)
         (((some LNil) (fvar $name))
          ((some $args) (apply invoke (LCons (fvar $name) $args)))
          (none (gslt:bad "undeclared binder dependency" $name)))))
      ((apply $head $args) (apply $head (gslt:explicit-rule-arguments $rule $side $depth $path 0 $args)))
      ((lambda $name $body)
       (lambda $name (gslt:explicit-rule-pattern $rule $side (+ $depth 1) (gslt:append $path (LCons 0 LNil)) $body)))
      ((mlambda $arity $names $body)
       (mlambda $arity $names (gslt:explicit-rule-pattern $rule $side (+ $depth $arity)
                         (gslt:append $path (LCons 0 LNil)) $body)))
      ((subst $body $value)
       (subst (gslt:explicit-rule-pattern $rule $side (+ $depth 1) (gslt:append $path (LCons 0 LNil)) $body)
              (gslt:explicit-rule-pattern $rule $side $depth (gslt:append $path (LCons 1 LNil)) $value)))
      ((coll $kind $members $rest)
       (coll $kind (gslt:explicit-rule-arguments $rule $side $depth $path 0 $members) $rest))
      ($other $term))))

(= (gslt:explicit-rule-arguments $rule $side $depth $path $port LNil) LNil)
(= (gslt:explicit-rule-arguments $rule $side $depth $path $port (LCons $term $rest))
   (LCons (gslt:explicit-rule-pattern $rule $side $depth (gslt:append $path (LCons $port LNil)) $term)
     (gslt:explicit-rule-arguments $rule $side $depth $path (+ $port 1) $rest)))

(= (gslt:spine-type LNil $type) $type)
(= (gslt:spine-type (LCons $argument $rest) $type)
   (tarrow $argument (gslt:spine-type $rest $type)))

(= (gslt:explicit-rule-context $spec LNil) LNil)
(= (gslt:explicit-rule-context $spec (LCons ($name $type) $rest))
   (LCons ($name (gslt:spine-type (gslt:get-or (gslt:dependencies? $spec $name) LNil) $type))
     (gslt:explicit-rule-context $spec $rest)))

(= (gslt:conversion-variables LNil) LNil)
(= (gslt:conversion-variables (LCons ($name $type) $rest))
   (LCons (fvar $name) (gslt:conversion-variables $rest)))

(= (gslt:formation-guard $language $context $rule $name $premise)
   (case $premise
     (((step $left $right)
       (let (Formation $from $to $inferred $a $b) (gslt:step-formation $language $context LNil LNil $left $right)
         (proving "~>" $from $to (gslt:explicit-rule-pattern $rule premise 0 LNil $left)
                                  (gslt:explicit-rule-pattern $rule premise 0 LNil $right))))
      ((path $left $right)
       (let (Formation $from $to $inferred $a $b) (gslt:step-formation $language $context LNil LNil $left $right)
         (proving "~>*" $from $to (gslt:explicit-rule-pattern $rule premise 0 LNil $left)
                                   (gslt:explicit-rule-pattern $rule premise 0 LNil $right))))
      ((query $head $args) (judgment $head (gslt:explicit-rule-arguments $rule premise 0 LNil 0 $args)))
      ($other (gslt:bad "this side condition of a formed equation needs an authored inference" ($name $other))))))

(= (gslt:formation-guards $language $context $rule $name LNil) LNil)
(= (gslt:formation-guards $language $context $rule $name (LCons $goal $rest))
   (LCons (gslt:formation-guard $language $context $rule $name $goal)
     (gslt:formation-guards $language $context $rule $name $rest)))

; A typed equation is a rule of the authored conversion. Both sides
; must be formed at the same indices before the rule can return.
(= (gslt:formation-equation $language (FormedEquation (Conversion $j $in $out $indices) $rule))
   (let* (((rewrite $name $context $premises $raw-left $raw-right $spec) $rule)
          ($left (gslt:explicit-rule-pattern $rule left 0 LNil $raw-left))
          ($right (gslt:explicit-rule-pattern $rule right 0 LNil $raw-right))
          ($formals (gslt:conversion-formals $indices 0 (gslt:context-names $context)))
          ($args (gslt:conversion-variables $formals))
          ($conditions (gslt:formation-guards $language $context $rule $name $premises))
          ($lhs (judgment $j (LCons $left (LCons $left $args))))
          ($rhs (judgment $j (LCons $right (LCons $right $args))))
          ($claim (judgment $j (LCons $left (LCons $right $args)))))
     (case (gslt:bad-in ($left $right $conditions))
       ((none (dinference $name (gslt:append (gslt:explicit-rule-context $spec $context) $formals) (gslt:append $conditions
                (LCons $lhs (LCons $rhs LNil))) $claim))
        ((some $bad) $bad)))))

(= (gslt:read-equation-laws $language $formations LNil) (EquationLaws LNil LNil))
(= (gslt:read-equation-laws $language $formations (LCons $rule $rest))
   (let* (((equation $name $types $premises $lhs $rhs $binding) $rule)
          ($cases (gslt:dedup (gslt:tuple-list (collapse
                    (gslt:equation-instance $language $name $types $premises $lhs $rhs $binding))))))
     (case (gslt:bad-in $cases)
       (((some (gslt:bad $reason $detail)) (gslt:refused $reason ($name $detail)))
        (none
         (case (gslt:read-equation-laws $language $formations $rest)
           (((EquationLaws $structural $typed)
             (case (gslt:formed-equation-instances $formations $cases)
               ((LNil (EquationLaws (LCons $rule $structural) $typed))
                ((LCons $formed LNil)
                 (if (== (gslt:length $cases) 1)
                     (case (gslt:formation-equation $language $formed)
                       (((gslt:bad $reason $detail) (gslt:refused $reason $detail))
                        ($inference (EquationLaws $structural (LCons $inference $typed)))))
                     (gslt:refused "the equation needs a unique formation judgment" $name)))
                ($other (gslt:refused "the equation needs a unique formation judgment" $name)))))
            ($other $other))))))))

(= (gslt:read-formation-equations $language LNil) (ConversionLaws $language LNil))
(= (gslt:read-formation-equations (language $name $types $terms $equations $rules) (LCons $f $fs))
   (case (gslt:read-equation-laws (language $name $types $terms $equations $rules)
           (LCons $f $fs) $equations)
     (((EquationLaws $structural $typed) (ConversionLaws (language $name $types $terms $structural $rules) $typed))
      ($refusal $refusal))))

(= (gslt:congruence-body $parameter $argument)
   (case $parameter
     (((psimple $name $type) "")
      ($binder (let (tarrow $domain $codomain) $argument
                 (format-args " (body {})" ((gslt:transform-type $domain))))))))

(= (gslt:formation-at-any LNil $formations) False)
(= (gslt:formation-at-any (LCons $sort $rest) $formations)
   (or (not (== (gslt:lookup-type $formations $sort) none))
       (gslt:formation-at-any $rest $formations)))

(= (gslt:transform-congruence-ports $formations $label $port LNil $body) $body)
(= (gslt:transform-congruence-ports $formations $label $port (LCons $parameter $rest) $body)
   (let* (((some $type) (gslt:parameter-type $parameter))
          ($text (if (gslt:formation-at-any (gslt:base-sorts $type) $formations)
                     $body
                     (format-args "{}(congruence {} {} {}{})\n"
                       ($body (repr $label) $port (gslt:transform-type $type) (gslt:congruence-body $parameter $type))))))
     (gslt:transform-congruence-ports $formations $label (+ $port 1) $rest $text)))

(= (gslt:transform-congruence $formations $rule $body)
   (case $rule
     (((grule $label $category $params (indexed $names $types $result) $representation) $body)
      ((grule $label $category $params $algebra $representation)
       (if (or (not (== (gslt:lookup-type $formations $category) none))
               (not (== (gslt:bare-carrier $rule) none)))
           $body
           (gslt:transform-congruence-ports $formations $label 0 $params $body))))))

(= (gslt:transform-constructor-telescope LNil LNil $result $written $scope)
   (format-args "(result {})" ((gslt:transform-sort-term $result $written $scope))))
(= (gslt:transform-constructor-telescope (LCons $name $names) (LCons $domain $domains) $result $written $scope)
   (let* (($chosen (gslt:transform-name (some $name) $scope))
          ($type (gslt:transform-sort-term $domain $written $scope))
          ($tail (gslt:transform-constructor-telescope $names $domains $result
                   (LCons $name $written) (LCons $chosen $scope))))
     (format-args "(Pi {} ({}. {}))" ($type $chosen $tail))))

(= (gslt:plain-constructor-telescope LNil $result $scope)
   (format-args "(result {})" ((repr $result))))
(= (gslt:plain-constructor-telescope (LCons $field $rest) $result $scope)
   (let* (($chosen (gslt:transform-name (some (gslt:param-name $field)) $scope))
          ((some $type) (gslt:parameter-type $field))
          ($tail (gslt:plain-constructor-telescope $rest $result (LCons $chosen $scope))))
     (format-args "(Pi {} ({}. {}))" ((gslt:transform-type $type) $chosen $tail))))

(= (gslt:constructor-formation $formations $label $category $params $body)
   (if (or (not (== (gslt:lookup-type $formations $category) none))
           (gslt:formation-at-any (gslt:params-sorts $params) $formations))
       (format-args "{}(telescope {} {})\n" ($body (repr $label)
         (gslt:plain-constructor-telescope $params $category LNil)))
       (format-args "{}(result-sort {} {})\n" ($body (repr $label) (repr $category)))))

(= (gslt:transform-result-sorts $formations LNil $body) $body)
(= (gslt:transform-result-sorts $formations (LCons (grule $label $category $params $algebra $representation) $rest) $body)
   (case $algebra
     (((indexed $names $types $result)
       (let $type (gslt:transform-constructor-telescope $names $types $result LNil LNil)
         (gslt:transform-result-sorts $formations $rest (format-args "{}(telescope {} {})\n" ($body (repr $label) $type)))))
      ($plain (gslt:transform-result-sorts $formations $rest (gslt:transform-congruence $formations
                (grule $label $category $params $algebra $representation)
                (gslt:constructor-formation $formations $label $category $params $body)))))))

(= (gslt:transform-language $language) (gslt:transform-language-at $language LNil LNil))
(= (gslt:supported $lang LNil) $lang)
(= (gslt:supported (language $name $types $terms $equations $rules) (Supply $sorts $roots))
   (let $new (if (and (== $sorts LNil) (== $roots LNil)) $types (Supported $types $sorts $roots))
     (language $name $new $terms $equations $rules)))
(= (gslt:transform-language-at (language $name $types $terms $equations $rules) $formations $support)
   (case (gslt:transform-algebras $terms $terms (gslt:transform-result-sorts $formations $terms ""))
     (((Algebras $body)
       (let $lang (gslt:supported (language $name $types $terms $equations $rules) $support)
         (case (gslt:transform-equations $lang $equations $body)
           (((Equations $declared) (gslt:transform-rules $lang $rules $declared 0 0))
            ($refused $refused)))))
      ($refused $refused))))

; Term notation has no independent formation. Its body reads in the context
; of its formals, and expansion uses the same capture-avoiding substitution
; as an indexed operation. Declared operators retain their formation.
(= (gslt:notation-definition LNil $name) none)
(= (gslt:notation-definition (LCons (definition $label $formals $body) $rest) $name)
   (if (== $name $label) (some ($formals $body)) (gslt:notation-definition $rest $name)))
(= (gslt:expand-notation $definitions $label $arguments)
   (case (if (== (get-type $label) String) (gslt:notation-definition $definitions $label) none)
     ((none (apply $label $arguments))
      ((some ($formals $body))
       (if (== (gslt:length $formals) (gslt:length $arguments))
           (gslt:instantiate-data $formals $arguments $body)
           (gslt:bad "a notation call has the wrong number of arguments" $label))))))
(= (gslt:read-term-template $parser $items $names $text $notations $label)
   (case (langdef:parse-authored-text $parser $text)
     (((LangDef:AuthoredParseAccepted $l $h1 $h2 ($tree))
       (let* (($written (gslt:resolve (gslt:value-nullaries $items) $names (gslt:pattern LNil $tree)))
              ($expanded (gslt:edit-pattern (ReadNotation $notations) 0 $written))
              ($body (gslt:edit-pattern (CheckNotation $names $items) 0 $expanded)))
         (case (gslt:bad-in $body) ((none (Ok $body)) ((some $bad) $bad)))))
      ($rejected (gslt:bad "a notation body does not parse" $label)))))
(= (gslt:read-notation $parser $items LNil $admitted) (Ok $admitted))
(= (gslt:read-notation $parser $items (LCons $entry $rest) $admitted)
   (case $entry
     (((definition $name $formals $text)
       (if (not (== (get-type $name) String))
           (gslt:bad "a notation head must be a constructor name" $name)
         (if (or (gslt:has-label $items (lbl term $name)) (gslt:has-label $items (lbl sort $name)))
           (gslt:bad "notation cannot replace a declared head" $name)
           (if (or (not (gslt:is-none (gslt:notation-definition $admitted $name)))
                   (or (not (== (get-metatype $formals) Expression))
                       (not (== (size-atom $formals) (size-atom (unique-atom $formals))))))
               (gslt:bad "notation uses distinct heads and formals" $name)
               (let $names (gslt:tuple-list $formals)
                 (case (gslt:read-term-template $parser $items $names $text $admitted $name)
                   (((Ok $body) (gslt:read-notation $parser $items $rest
                                  (LCons (definition $name $names $body) $admitted)))
                    ($bad $bad))))))))
      ($other (gslt:bad "expected a notation definition" $entry)))))

(= (gslt:expand-notation-items $edit LNil) LNil)
(= (gslt:expand-notation-items $edit (LCons (item $origin $label $body) $rest))
   (LCons (item $origin $label (gslt:edit-declaration $edit $body)) (gslt:expand-notation-items $edit $rest)))
(= (gslt:notation-theory (gvalue $items $exports $origins $collections $bare) $written)
   (if (== (get-metatype $written) Expression)
       (case (gslt:pattern-reader)
         (((gslt:reader $parser)
           (let* (($read (gslt:read-notation $parser $items (gslt:tuple-list $written) LNil))
                  ($closed (langdef:close-authored-parser $parser)))
             (case $read
               (((Ok $definitions) (Ok (gvalue (gslt:expand-notation-items (ReadNotation $definitions) $items)
                                         $exports $origins $collections $bare)))
                ($bad $bad)))))
          ($bad $bad)))
       (gslt:bad "expected a list of term notation definitions" $written)))

(= (gslt:compile-transform $path $theory $library)
   (gslt:compile-transform-observing $path $theory $library ()))

(= (gslt:compile-transform-using-notation $path $theory $library $notation)
   (gslt:compile-transform-in $path $theory $library () $notation))

; Observations are (judgment-name (zero-based input positions ...)) pairs.
; They choose a way to ask for a derivation of the same authored judgments.
(= (gslt:compile-transform-observing $path $theory $library $observations)
   (gslt:compile-transform-in $path $theory $library $observations ()))
(= (gslt:compile-transform-in $path $theory $library $observations $notation)
   (case (gslt:read-theory-in $path $theory $library)
     (((gslt:theory-document $name $value $blocks)
       (case (gslt:transform-presentation $name $value $notation)
         (((Presentation $language $named)
           (if (== (get-metatype $observations) Expression)
               (gslt:transform-theory-observing $language $named (gslt:tuple-list $observations))
               (gslt:refused "expected a list of judgment observations" $observations)))
          ($bad $bad))))
      ($refused $refused))))

; A caller inspecting the authored declarations can compile that very value.
(= (gslt:transform-presentation $name $value $notation)
   (case (if (== $notation ()) (Ok $value) (gslt:notation-theory $value $notation))
     (((Ok $interpreted) (gslt:formed-presentation $name (scheme:elaborate $interpreted)))
      ((gslt:bad $reason $detail) (gslt:refused $reason $detail))
      ($bad $bad))))
(= (gslt:formed-presentation $name $elaborated)
   (case $elaborated
     (((Ok $interpreted)
       (let $named (gslt:qualify-rule-names $interpreted)
         (case (gslt:check-presentation by-sort (gslt:language-of by-sort $name $named))
               (((gslt:language $language) (Presentation $language $named))
            ($bad $bad)))))
      ((gslt:bad $reason $detail) (gslt:refused $reason $detail))
      ($bad $bad))))

(= (gslt:transform-object $pattern)
   (let $term (gslt:transform-pattern object right LNil LNil $pattern)
     (case (gslt:bad-in $term)
       ((none (gslt:transform-text $term)) ((some $bad) $bad)))))

(= (gslt:transform-object-at $language $type $free $pattern)
   (let $objects (gslt:dedup (gslt:tuple-list (collapse
     (let* (($annotations (gslt:carrier-annotations $language $free LNil LNil $type $pattern))
            ($term (gslt:transform-pattern (formed object $annotations) right LNil LNil $pattern)))
       (case (gslt:bad-in $term)
         ((none (gslt:transform-text $term)) ((some $bad) $bad)))))))
     (case $objects
       (((LCons $object LNil) $object)
        (LNil (gslt:refused "the object needs a formation at the requested sort" $type))
        ($other (gslt:refused "the object has several carrier readings at its sort" $type))))))

(= (gslt:transform-sort-list LNil) LNil)
(= (gslt:transform-sort-list (LCons $type $types))
   (LCons (token (gslt:transform-type $type)) (gslt:transform-sort-list $types)))

(= (gslt:transform-tuple-fields $language $reader $free LNil LNil) LNil)
(= (gslt:transform-tuple-fields $language $reader $free (LCons $type $types) (LCons $field $fields))
   (let $value (gslt:transform-object-at $language $type $free (gslt:read-term $reader $language $field))
     (case $value
       (((gslt:refused $why $detail) (LCons (gslt:bad $why $detail) LNil))
        ($text (LCons (token $text) (gslt:transform-tuple-fields $language $reader $free $types $fields)))))))
(= (gslt:transform-tuple-fields $language $reader $free LNil (LCons $field $fields))
   (LCons (gslt:bad "a relation tuple has too many fields" $field) LNil))
(= (gslt:transform-tuple-fields $language $reader $free (LCons $type $types) LNil)
   (LCons (gslt:bad "a relation tuple is missing a field" $type) LNil))

(= (gslt:transform-tuples $language $reader $free $types LNil) LNil)
(= (gslt:transform-tuples $language $reader $free $types (LCons $tuple $tuples))
   (LCons (form (LCons (token "tuple") (gslt:transform-tuple-fields $language $reader $free $types $tuple)))
     (gslt:transform-tuples $language $reader $free $types $tuples)))

; Relation data belongs to the calling environment. Its tuples use the
; same term reader and formation as the input to a program.
(= (gslt:transform-relation-table $language $name $types $free $tuples)
   (let* (($rows (gslt:transform-tuples $language (gslt:pattern-reader) $free $types $tuples))
          ($sorts (form (LCons (token "sorts") (gslt:transform-sort-list $types))))
          ($table (form (LCons (token "relation-table") (LCons (token (repr $name)) (LCons $sorts $rows))))))
     (case (gslt:bad-in $table)
       ((none (gslt:transform-text $table))
        ((some (gslt:bad $why $detail)) (gslt:refused $why $detail))))))

; Claims use the same Pattern grammar and constructor occurrences as a rule.
; Attach their explicit instances to an ordinary Transform program. Closing
; the reader here lets a client submit a whole batch in one presentation.

(= (gslt:claim-term $reader $lang $text)
   (case (gslt:read-term $reader $lang $text)
     (((gslt:refused $why $where) (gslt:bad $why $where))
      ($term $term))))
(= (gslt:claim-terms $reader $lang LNil) LNil)
(= (gslt:claim-terms $reader $lang (LCons $text $rest))
   (LCons (gslt:claim-term $reader $lang $text) (gslt:claim-terms $reader $lang $rest)))
(= (gslt:read-claim $reader $lang $claim)
   (case $claim
     (((prove $s $op $t)
       (if (gslt:member $op (gslt:tuple-list ("~>" "~>*" "=")))
           (compare $op (gslt:claim-term $reader $lang $s) (gslt:claim-term $reader $lang $t))
           (gslt:bad "a proof uses ~>, ~>* or =" $op)))
      ((derive $j $args)
       (if (== (get-metatype $args) Expression)
           (judgment $j (gslt:claim-terms $reader $lang (gslt:tuple-list $args)))
           (gslt:bad "a judgment needs a list of arguments" $args)))
      ((outgoing $s) (observe "outgoing" (gslt:claim-term $reader $lang $s)))
      ((derivations $s) (observe "derivations" (gslt:claim-term $reader $lang $s)))
      ($other (gslt:bad "expected a proof, judgment or observation" $claim)))))

; A supplied sort is part of the mathematical question. Parse it with
; the same grammar as a declaration, then check it against that signature.
(= (gslt:claim-sort-in $types $type)
   (case $type
     (((tbase $name) (gslt:member $name $types))
      ((tarrow $a $b) (and (gslt:claim-sort-in $types $a) (gslt:claim-sort-in $types $b)))
      ((tmulti $t) (gslt:claim-sort-in $types $t))
      ((tcoll $k $t) (gslt:claim-sort-in $types $t))
      ($other False))))
(= (gslt:claim-sort-code none $lang $type)
   (if (gslt:claim-sort-in (gslt:language-types $lang) $type)
       $type (gslt:bad "undeclared sort in a claim" $type)))
(= (gslt:claim-sort-code (some (Signature $kind $ks $ops $js $outer)) $lang $type)
   (scheme:code $ks LNil $type))
(= (gslt:claim-sort $signature $lang $text)
   (if (== (get-type $text) String)
       (case (gslt:category-reader "TypeExpr")
         (((gslt:reader $parser)
           (let* (($result (langdef:parse-authored-text $parser $text))
                  ($closed (langdef:close-authored-parser $parser)))
             (case $result
               (((LangDef:AuthoredParseAccepted $id $h1 $h2 ($tree))
                 (gslt:claim-sort-code $signature $lang (gslt:type $tree)))
                ($other (gslt:bad "a claim sort does not parse" $text))))))
          ((gslt:refused $why $where) (gslt:bad $why $where))))
       (gslt:bad "a claim sort is written in the module notation" $text)))
(= (gslt:claim-sorts $signature $lang LNil) LNil)
(= (gslt:claim-sorts $signature $lang (LCons $text $more))
   (LCons (gslt:claim-sort $signature $lang $text) (gslt:claim-sorts $signature $lang $more)))

; The selected sorts restrict the endpoints. Extra sorts enlarge the
; finite supply for undetermined parameters, including those hidden
; inside an application. They never select a witness.
(= (gslt:request $reader $lang $sig $mode $extra $at $claim)
   (case $claim
     (((compatible $goal)
       (gslt:request $reader $lang $sig compatible $extra $at $goal))
      ((over $sorts $goal)
       (if (== (get-metatype $sorts) Expression)
           (gslt:request $reader $lang $sig $mode
              (gslt:append (gslt:claim-sorts $sig $lang (gslt:tuple-list $sorts)) $extra) $at $goal)
           (gslt:bad "over takes a list of sorts" $sorts)))
      ((at $type $goal)
       (if (== $at none)
           (let $pair (case $type
                  (((sorts $a $b) (Endpoints (gslt:claim-sort $sig $lang $a) (gslt:claim-sort $sig $lang $b)))
                   ($one (let $t (gslt:claim-sort $sig $lang $one) (Endpoints $t $t)))))
             (gslt:request $reader $lang $sig $mode $extra $pair $goal))
           (gslt:bad "a claim has one sort ascription" $goal)))
      ($ordinary (Request $mode $extra $at (gslt:read-claim $reader $lang $ordinary))))))

(= (gslt:requested-sorts none $extra) $extra)
(= (gslt:requested-sorts (Endpoints $a $b) $extra) (LCons $a (LCons $b $extra)))
(= (gslt:support-types none $codes) (gslt:sort-support $codes))
(= (gslt:support-types (some $sig) $codes) (gslt:sort-support (gslt:indexed-types $codes)))
(= (gslt:finite-root $term)
   (case $term
     (((apply invoke $args) False)
      ((apply $f $args) True)
      ((coll $k (LCons $first $more) $tail) (gslt:finite-root $first))
      ($other False))))
(= (gslt:plain-request none (compare $op $s $t))
   (let $finite (if (== $op "=") (or (gslt:finite-root $s) (gslt:finite-root $t))
                                  (and (gslt:finite-root $s) (gslt:finite-root $t)))
     (Answers $finite (LCons (compare $op $s $t) LNil))))
(= (gslt:plain-request none (observe $op $s))
   (Answers (gslt:finite-root $s) (LCons (observe $op $s) LNil)))
(= (gslt:plain-request none (judgment $j $args)) (Answers True (LCons (judgment $j $args) LNil)))
(= (gslt:plain-request (Endpoints $a $b) (compare $op $s $t))
   (Answers True (LCons (proving $op $a $b $s $t) LNil)))
(= (gslt:plain-request (Endpoints $a $b) (observe $op $s))
   (Answers True (LCons (at-sort $op $a $s) LNil)))

; Solve the signature constraints once. Every occurrence of a remaining
; parameter receives the same choice, including the copies in the result.
(= (gslt:ground-sorts LNil) LNil)
(= (gslt:ground-sorts (LCons ($name (Kind $code $arity)) $more))
   (let $rest (gslt:ground-sorts $more)
     (if (== $arity 0) (LCons (apply $code LNil) $rest) $rest)))
(= (gslt:implicit-sorts $term)
   (case $term
     (((LVar $id $level) (LCons $term LNil))
      ($other (if (and (== (get-metatype $term) Expression) (not (== $term ())))
                  (let ($head $tail) (decons-atom $term)
                    (gslt:append (gslt:implicit-sorts $head) (gslt:implicit-sorts $tail)))
                  LNil)))))
(= (gslt:sort-instances $over $value LNil $subst) (logic:walk-deep $subst $value))
(= (gslt:sort-instances $over $value (LCons $var $more) $subst)
   (let* (($choice (gslt:choose-formation $over))
          ((OkS $next $n) (logic:unify $var $choice $subst 0)))
     (gslt:sort-instances $over $value $more $next)))

(= (gslt:ascribe none $a $b $cs) $cs)
(= (gslt:ascribe (Endpoints $x $y) $a $b $cs) (LCons (same $a $x) (LCons (same $b $y) $cs)))
(= (gslt:claim-constraints $sig $at (compare $op $s $t))
   (let (Ends $a $b $lhs $rhs $cs) (scheme:endpoints $sig LNil LNil claim $s $t)
     (Constraint (apply (compare $op) (LCons $a (LCons $b (LCons $lhs (LCons $rhs LNil)))))
           (gslt:ascribe $at $a $b (LCons (scheme:endpoint-constraint $op $a $b) $cs)))))
(= (gslt:claim-constraints $sig $at (judgment $j $args))
   (let (Conditions (judgment $head $terms) $cs)
        (scheme:infer-call $sig claim $j (scheme:arguments $sig LNil LNil claim 0 $args))
     (Constraint (apply (judgment $head) $terms) $cs)))
(= (gslt:claim-constraints $sig $at (observe $op $term))
   (let (Typed $a $t $cs) (scheme:term $sig LNil LNil claim $term)
     (Constraint (apply (observe $op) (LCons $a (LCons $t LNil))) (gslt:ascribe $at $a $a $cs))))
(= (gslt:read-instance (apply (compare $op) (LCons $a (LCons $b (LCons $l (LCons $r LNil))))))
   (proving $op (gslt:indexed-type $a) (gslt:indexed-type $b) $l $r))
(= (gslt:read-instance (apply (judgment $j) $args)) (judgment $j $args))
(= (gslt:read-instance (apply (observe $op) (LCons $a (LCons $t LNil))))
   (at-sort $op (gslt:indexed-type $a) $t))
(= (gslt:proposals none $over $at $goal)
   (let $terms (case $goal
           (((compare $op $s $t) (LCons $s (LCons $t LNil)))
            ((observe $op $s) (LCons $s LNil))
            ((judgment $j $args) $args)))
     (case (gslt:bad-in (gslt:edit-patterns (CheckRule LNil) 0 $terms))
       (((some $error) $error)
        (none (gslt:plain-request $at $goal))))))
(= (gslt:proposals (some $sig) $over $at $goal)
   (let (Constraint $term $cs) (gslt:claim-constraints $sig $at $goal)
     (case (gslt:bad-in ($term $cs))
       (((some $why) $why)
        (none (case (scheme:solve $cs LNil)
          (((Ok $subst)
            (let $value (logic:walk-deep $subst $term)
              (if (logic:is-ground LNil $value)
                  (Answers True (LCons (gslt:read-instance $value) LNil))
                  (let* (((Signature $kind $ks $ops $js $outer) $sig)
                         ($support (gslt:dedup (gslt:append (gslt:ground-sorts $ks) $over)))
                         ($vars (gslt:dedup (gslt:implicit-sorts $value))))
                    (Answers False (gslt:tuple-list (collapse
                      (gslt:read-instance (gslt:sort-instances $support $value $vars LNil)))))))))
           ($bad $bad))))))))

; A single reading carries the context and both sets of carrier choices.
(= (gslt:claim-proof $op $s $t (Formation $a $b $ctx $l $r))
   (let* (($left (gslt:transform-pattern (formed object $l) right LNil LNil $s))
          ($right (gslt:transform-pattern (formed object $r) right LNil LNil $t)))
     (Question (LCons $a (LCons $b LNil))
       (form (LCons (token "prove") (LCons (token (gslt:transform-endpoint-sorts LNil $a $b))
         (LCons $left (LCons (token $op) (LCons $right LNil)))))))))
(= (gslt:claim-form $lang $declared (proving $op $a $b $s $t))
   (gslt:claim-proof $op $s $t (gslt:formation-at directional $lang LNil LNil LNil $s $t $a $b)))
(= (gslt:claim-form $lang $declared (judgment $j $args))
   (let $body (gslt:write-judgment-call-in readings $lang $declared LNil LNil True (judgment $j $args))
     (Question LNil (form (LCons (token "derive") (LCons $body LNil))))))
(= (gslt:claim-form $lang $declared (at-sort $op $type $value))
   (let* (($terms (gslt:language-terms $lang))
          ($names (gslt:occurrences $terms LNil $type $value))
          ($schema (schema LNil LNil $value $value))
          ($context (gslt:choose-formation (gslt:formation-contexts directional $lang $schema $names)))
          ($info (gslt:carrier-annotations $lang $context LNil LNil $type $value))
          ($term (gslt:transform-pattern (formed object $info) right LNil LNil $value)))
     (Question (LCons $type LNil)
       (form (LCons (token $op) (LCons (token (gslt:transform-type $type)) (LCons $term LNil)))))))
(= (gslt:claim-form $lang $declared (compare $op $s $t))
   (let $m (if (== $op "=") homogeneous directional)
     (gslt:claim-proof $op $s $t (gslt:rule-formation $m directional $lang LNil LNil LNil $s $t))))
(= (gslt:claim-form $lang $declared (observe $op $s))
   (let* (($types (gslt:formation-candidates $lang LNil LNil $s))
          ($type (gslt:choose-formation (if (== $types LNil)
                     (gslt:base-types (gslt:language-types $lang)) $types))))
     (gslt:claim-form $lang $declared (at-sort $op $type $s))))

; Only the outer observation sees the compatible closure. The selected
; reading of each premise retains its declared frames.
(= (gslt:request-error $mode $at $goal)
   (case $goal
     (((judgment $j $args)
       (if (== $mode compatible) (gslt:bad "compatible takes a reduction" $goal)
           (if (== $at none) none (gslt:bad "a judgment has its own telescope" $j))))
      ((compare "=" $s $t)
       (if (== $mode compatible) (gslt:bad "compatible takes a reduction" $goal)
           (gslt:single-sort $at)))
      ((observe $op $s) (gslt:single-sort $at))
      ($other none))))
(= (gslt:single-sort none) none)
(= (gslt:single-sort (Endpoints $a $b))
   (if (gslt:same-type $a $b) none (gslt:bad "expected a common sort" ($a $b))))
(= (gslt:observe-claim ordinary $form) $form)
(= (gslt:observe-claim compatible (Question $sorts $form))
   (Question $sorts (form (LCons (token "compatible") (LCons $form LNil)))))
(= (gslt:reading-types LNil) LNil)
(= (gslt:reading-types (LCons (Question $sorts $form) $more))
   (gslt:append $sorts (gslt:reading-types $more)))
(= (gslt:reading-texts LNil) LNil)
(= (gslt:reading-texts (LCons (Question $sorts $form) $more))
   (LCons (gslt:transform-text $form) (gslt:reading-texts $more)))

; Keep one group per source claim. Closed singleton groups have the
; ordinary observation text. Open groups are finite prefixes, even
; when no instance at the currently supplied sorts exists.
(= (gslt:group-readings False $forms $goal) (open-readings $forms))
(= (gslt:group-readings True LNil $goal) (gslt:bad "no formation for this claim" $goal))
(= (gslt:group-readings True (LCons $text LNil) $goal) $text)
(= (gslt:group-readings True (LCons $x (LCons $y $tail)) $goal)
   (readings (LCons $x (LCons $y $tail))))
(= (gslt:claim-forms $lang $declared $sig (Request $mode $extra $at $goal))
   (case (gslt:request-error $mode $at $goal)
     ((none
       (let* (($codes (gslt:requested-sorts $at $extra))
              ($support (gslt:dedup (gslt:support-types $sig $codes))))
         (case (gslt:proposals $sig $codes $at $goal)
           (((Answers $finite $items)
             (let* (($local (gslt:supported $lang (Supply $support LNil)))
                    ($forms (gslt:dedup (gslt:tuple-list (collapse
                      (gslt:observe-claim $mode
                       (gslt:claim-form $local $declared (gslt:choose-formation $items))))))))
               (case (gslt:bad-in $forms)
                 (((some $bad) $bad)
                  (none (Reading $support (gslt:reading-types $forms) (gslt:group-readings $finite
                           (gslt:dedup (gslt:reading-texts $forms)) $goal)))))))
            ($error $error)))))
      ($error $error))))
(= (gslt:write-claims $reader $lang $declared $sig LNil) (Ok LNil LNil LNil))
(= (gslt:write-claims $reader $lang $declared $sig (LCons $claim $rest))
   (let* (($req (gslt:request $reader $lang $sig ordinary LNil none $claim))
          ($result (case (gslt:bad-in $req)
            (((some $error) $error)
             (none (gslt:claim-forms $lang $declared $sig $req))))))
     (case (gslt:bad-in $result)
       (((some (gslt:bad $why $where)) (gslt:refused $why $where))
        (none (let (Reading $support $seen $item) $result
           (case (gslt:write-claims $reader $lang $declared $sig $rest)
             (((Ok $types $roots $more)
               (Ok (gslt:append $support $types) (gslt:append $seen $roots) (LCons $item $more)))
              ($bad $bad)))))))))

(= (gslt:attach-claims $lang $named $source $claims)
   (case (gslt:pattern-reader)
     (((gslt:reader $parser)
       (let* (((gvalue $items $exports $origins $collections $bare) $named)
              ((JudgmentPresentation $js $is $fs) (gslt:judgment-presentation $items))
              ($decls (gslt:read-judgment-ports LNil (gslt:declaration-bodies $js)))
              ($sig (if (scheme:active $source) (some (scheme:signature $source)) none))
              ($result (gslt:write-claims (gslt:reader $parser) $lang $decls $sig $claims))
              ($closed (langdef:close-authored-parser $parser)))
         (case $result
           (((Ok $types $roots $all)
             (case (gslt:transform-theory-at $lang $named LNil
                     (Supply (gslt:dedup $types) (gslt:dedup $roots)))
               (((Compiled $rules $frames $text) (Claims (Compiled $rules $frames $text) $all))
                ($bad $bad))))
            ($bad $bad)))))
      ($bad $bad))))

; Each observation runs separately against the same declarations.
(= (gslt:compile-claims $path $theory $library $claims)
   (case (gslt:read-theory-in $path $theory $library)
     (((gslt:theory-document $name $value $blocks)
       (case (gslt:transform-presentation $name $value ())
         (((Presentation $lang $named)
           (let (gvalue $source $ex $os $cs $b) $value
             (gslt:attach-claims $lang $named $source (gslt:tuple-list $claims))))
          ($bad $bad))))
      ($bad $bad))))

(= (gslt:compiled-goals $n $frames $text $goals)
   (let $goal (gslt:choose-formation $goals)
     (Compiled $n $frames (format-args "{}{}\n" ($text $goal)))))
(= (gslt:compile-claim $path $theory $library $claim)
   (case (gslt:compile-claims $path $theory $library ($claim))
     (((Claims (Compiled $n $frames $text) (LCons $group LNil))
       (case $group
         (((readings $goals) (gslt:compiled-goals $n $frames $text $goals))
          ((open-readings $goals)
           (superpose ((gslt:compiled-goals $n $frames $text $goals)
                       (gslt:pending "additional sorts can extend these readings" $claim))))
          ($goal (Compiled $n $frames (format-args "{}{}\n" ($text $goal)))))))
      ($bad $bad))))
