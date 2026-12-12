; Interpret an authored rewrite as one scoped Transform rule. A pure
; congruence rule declares a frame of the same step.
!(import! &self "tcalc_gslt_declared.metta")
!(import! &self "tcalc_gslt_inference.metta")

(= (gslt:transform-name $hint $scope)
   (case $hint
     (((some $name)
       (if (and (str:is-all-in word $name)
                (or (str:is-initial-in alpha $name) (str:starts-with $name "_")))
           (gslt:unused-binder-name $name $scope)
           (gslt:transform-name none $scope)))
      (none (let $depth (gslt:length $scope)
              (gslt:unused-binder-name (format-args "x{}" ($depth)) $scope))))))

(= (gslt:unused-binder-name $name $scope)
   (if (gslt:member $name $scope)
       (gslt:unused-binder-name (format-args "{}_" ($name)) $scope)
       $name))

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
   (if (== (get-metatype $sort) Expression)
       (let $body (gslt:instantiate-data $names (gslt:sort-indices $names 0) $sort)
         (gslt:transform-text (gslt:transform-pattern inference right $scope LNil $body)))
       (repr $sort)))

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

(= (gslt:formation-candidates $terms $context $bound $pattern)
   (case $pattern
     (((bvar $index) (gslt:option-list (gslt:bound-type $bound $index)))
      ((apply "$eval" (LCons $function $arguments))
       (gslt:application-result-sorts (gslt:formation-candidates $terms $context $bound $function)
                                     $arguments))
      ((subst $body $value)
       (gslt:substitution-results $terms $context $bound $body $value
         (gslt:formation-candidates $terms $context $bound $value)))
      ((coll $kind $elements $rest)
       (gslt:append (gslt:get-or (gslt:root-sorts $terms $context $pattern) LNil)
                    (gslt:bare-parameter-sorts $kind $terms)))
      ($other (gslt:get-or (gslt:root-sorts $terms $context $pattern) LNil)))))

(= (gslt:open-types LNil $argument) LNil)
(= (gslt:open-types (LCons $type $types) $argument)
   (LCons (gslt:open-type $type $argument) (gslt:open-types $types $argument)))
(= (gslt:substitution-results $terms $context $bound $body $value LNil) LNil)
(= (gslt:substitution-results $terms $context $bound $body $value (LCons $domain $domains))
   (gslt:append
     (gslt:open-types (gslt:formation-candidates $terms $context (LCons $domain $bound) $body) $value)
     (gslt:substitution-results $terms $context $bound $body $value $domains)))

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
                      (gslt:formation-candidates (gslt:language-terms $lang) $context $bound $function)))
              ((some (ApplicationTypes $ports $result)) (gslt:application-ports $type $arguments)))
         (if (gslt:same-type $result $expected)
             (gslt:formation-arguments $lang $context $bound $path 0 $args (LCons $type $ports))
             (empty))))
      (LNil (empty)))))

(= (gslt:base-types LNil) LNil)
(= (gslt:base-types (LCons $name $rest)) (LCons (tbase $name) (gslt:base-types $rest)))

(= (gslt:formation-arguments $lang $context $bound $path $index LNil LNil) LNil)
(= (gslt:formation-arguments $lang $context $bound $path $index (LCons $arg $args) (LCons $type $types))
   (let* (($slot (gslt:append $path (LCons $index LNil)))
          ($here (gslt:carrier-annotations $lang $context $bound $slot $type $arg))
          ($later (gslt:formation-arguments $lang $context $bound $path (+ $index 1) $args $types)))
     (gslt:append $here $later)))
(= (gslt:formation-arguments $lang $context $bound $path $index LNil (LCons $type $types)) (empty))
(= (gslt:formation-arguments $lang $context $bound $path $index (LCons $arg $args) LNil) (empty))

(= (gslt:argument-types LNil) LNil)
(= (gslt:argument-types (LCons $param $params))
   (let (some $type) (gslt:parameter-type $param)
     (LCons $type (gslt:argument-types $params))))

(= (gslt:carrier-annotations $lang $context $bound $path $type $pattern)
   (case $pattern
     (((apply $label $args)
       (if (== $label "$eval")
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
         (((tarrow $domain $codomain)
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
       (let* (($guesses (gslt:formation-candidates (gslt:language-terms $lang) $context $bound $value))
              ($domain (gslt:choose-formation
                         (gslt:dedup (gslt:append $guesses (gslt:base-types (gslt:language-types $lang))))))
              ($local (LCons $domain $bound))
              ($body-sorts (gslt:formation-candidates (gslt:language-terms $lang) $context $local $body))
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
(= (gslt:application-fields $schema $path $fields)
   (case $schema
     (((formed $mode $annotations)
       (if (== (gslt:lookup-type $annotations $path) (some splice))
           (LCons (form (LCons (token "@rest") $fields)) LNil) $fields))
      ($other $fields))))

(= (gslt:transform-pattern $schema $side $scope $path $pattern)
   (case $pattern
     (((apply $name $args)
       (form (LCons (token (if (== $name "$eval") "@apply" (repr $name)))
               (gslt:application-fields $schema $path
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
       (let $body-path (gslt:append $path (LCons 0 LNil))
         (case $names
           ((LNil (gslt:transform-telescope $schema $side $scope $body-path (gslt:replicate $arity none LNil) $body))
            ($written (if (== (gslt:length $written) $arity)
                          (gslt:transform-telescope $schema $side $scope $body-path (gslt:somes $written) $body)
                          (gslt:bad "binder telescope arity" $written)))))))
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
     (((rewrite $label $types $premises $left $right (inputs $bindings))
       (case (gslt:find-binding $name $bindings)
         (((some (binding $n $names $sorts $type)) (some $sorts)) (none none))))
      ((rewrite $label $types $premises $left $right (spec $deps $occurrences))
       (if (or (not (== (gslt:capture-depth $name 0 $left) none))
               (not (== (gslt:capture-depth $name 0 $right) none)))
           (gslt:dependencies? (spec $deps $occurrences) $name)
           none))
      ($other none))))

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
      ((rewrite $label $types $premises $left $right (inputs $bindings))
       (case (gslt:premise-dependencies $rule $name)
         (((some $sorts) (gslt:spine-at $depth (some (gslt:length $sorts))))
          (none (gslt:spine-at $depth (gslt:capture-depth $name 0 (gslt:capture-sites-of $left $premises)))))))
      ($other none))))

(= (gslt:transform-metavariable $name $rule)
   (if (and (not (== $name "")) (str:is-all-in word $name))
       (format-args "${}" ($name))
       (let* (($captures (gslt:capture-sites-of (gslt:side-pattern $rule left) (gslt:rule-premises $rule)))
              ($names (gslt:dedup (gslt:append (gslt:names $captures) (gslt:names (gslt:side-pattern $rule right)))))
              ($index (gslt:get-or (gslt:index-of $name $names 0) 0)))
         (format-args "$!{}" ($index)))))

; Instantiation reads the assignment accumulated so far. A free object
; name that has no assignment stays itself (ReferenceStep.applyBindingsMoved?).
; Only patterns on the left and the results of premises can bind it.
(= (gslt:use-port $side) (case $side (((use $port $bindings) $port) ($other $other))))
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
   (if (== $side premise)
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
          ($left-sorts (gslt:formation-candidates $terms $types $bound $lhs))
          ($right-sorts (gslt:formation-candidates $terms $types $bound $rhs))
          ($seed (if (or (== $left-sorts LNil) (== $right-sorts LNil))
                     (gslt:formation-context $terms $types $premises $bound $lhs $rhs) $types))
          ($sources (gslt:dedup (if (== $left-sorts LNil)
                                    (gslt:formation-candidates $terms $seed $bound $lhs) $left-sorts)))
          ($targets (gslt:dedup (if (== $right-sorts LNil)
                                    (gslt:formation-candidates $terms $seed $bound $rhs) $right-sorts)))
          (($source $target) (gslt:formation-pair $mode $sources $targets
                              (gslt:base-types (gslt:language-types $language))))
          ($occurrences (gslt:append (gslt:occurrences $terms $bound $source $lhs)
                                    (gslt:occurrences $terms $bound $target $rhs)))
          ($context (gslt:choose-formation (gslt:dedup
                      (gslt:formation-contexts $calls $language (schema $types $premises $lhs $rhs) $occurrences))))
          ($left (gslt:carrier-annotations $language $context $bound LNil $source $lhs))
          ($right (gslt:carrier-annotations $language $context $bound LNil $target $rhs)))
     (Formation $source $target $context $left $right)))

(= (gslt:same-sort-formations LNil) LNil)
(= (gslt:same-sort-formations (LCons (Formation $source $target $context $left $right) $rest))
   (let $tail (gslt:same-sort-formations $rest)
     (if (== $source $target)
         (LCons (Formation $source $target $context $left $right) $tail)
         $tail)))

; An implicit rewrite preserves a common reading when it has one.
; Multiple readings of a bare collection do not declare a cast.
(= (gslt:step-formation $language $types $premises $bound $lhs $rhs)
   (let $readings (gslt:tuple-list (collapse (gslt:rule-formation directional directional $language $types $premises $bound $lhs $rhs)))
     (case (gslt:same-sort-formations $readings)
       ((LNil (gslt:choose-formation $readings))
        ($uniform (gslt:choose-formation $uniform))))))

(= (gslt:transform-endpoint-sorts $scope $source $target)
   (if (== $source $target) (gslt:transform-type-in $scope $source)
       (format-args "(sorts {} {})" ((gslt:transform-type-in $scope $source) (gslt:transform-type-in $scope $target)))))

(= (gslt:transform-relation-args $language $context $schema $ambient LNil) (Arguments LNil LNil LNil))
(= (gslt:transform-relation-args $language $context $schema ($bound $scope) (LCons $arg $rest))
   (let* (($candidates (gslt:formation-candidates (gslt:language-terms $language) $context $bound $arg))
          ($type (gslt:choose-formation $candidates))
          ($annotation (gslt:carrier-annotations $language $context $bound LNil $type $arg))
          ($value (gslt:transform-pattern (formed $schema $annotation) premise $scope LNil $arg))
          ($sites (gslt:sites right LNil LNil $arg))
          ($here (gslt:formed-first-bindings LNil $annotation $sites (gslt:dedup (gslt:site-names $sites))))
          ((Arguments $sorts $values $returns) (gslt:transform-relation-args $language $context $schema ($bound $scope) $rest)))
     (Arguments (LCons (token (gslt:transform-type $type)) $sorts) (LCons $value $values)
                (gslt:append $here $returns))))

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

(= (gslt:render-transition-premise $head $schema $source $target $from $to $left $right $binders ($bound $scope) $dependencies $bindings)
   (let* (($names (gslt:premise-scope $schema $scope $binders))
          ($input (gslt:transform-pattern (formed $schema $left) (use premise $bindings) $names LNil $from))
          ($output (gslt:transform-pattern (formed $schema $right) premise $names LNil $to))
          ($body (form (LCons (token $head) (LCons (token (gslt:transform-endpoint-sorts $names $source $target))
                       (LCons $input (LCons $output LNil))))))
          ($sites (gslt:sites right $dependencies LNil $to))
          ($returns (gslt:formed-first-bindings LNil $right $sites (gslt:dedup (gslt:site-names $sites)))))
     (Premise (gslt:scope-goal $binders $names $body) (gslt:append $bindings $returns))))

(= (gslt:render-bound-transition $head $language $context $schema $source $target $input $output $binders ($bound $scope) $dependencies $bindings)
   (let* (($inside (gslt:append $binders $bound))
          ($left (gslt:carrier-annotations $language $context $inside LNil $source $input))
          ($right (gslt:carrier-annotations $language $context $inside LNil $target $output)))
     (gslt:render-transition-premise $head $schema $source $target $input $output $left $right $binders ($bound $scope) $dependencies $bindings)))

; An in-place premise returns in the source's named context. An explicit
; telescope names its dependencies by position, even under further binders.
(= (gslt:implicit-transition $head $language $context $schema $input $output $bindings ($ambient $scope) $captured $source $dependencies)
   (if (or (== $ambient LNil) (== $ambient $captured))
       (let* (($targets (gslt:formation-candidates (gslt:language-terms $language) $context $captured $output))
              ($target (if (or (== $targets LNil) (gslt:member $source $targets))
                          $source (gslt:choose-formation $targets)))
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
       (let (Arguments $sorts $values $returns) (gslt:transform-relation-args $language $context $schema ($bound $scope) $args)
         (Premise (form (LCons (token "relation") (LCons (token (repr $relation))
           (LCons (form (LCons (token "sorts") $sorts)) $values)))) (gslt:append $bindings $returns))))
      ((fresh $name $subject)
       (let* (((Arguments (LCons $sort LNil) $value $ignored)
                 (gslt:transform-relation-args $language $context $schema ($bound $scope) (LCons $subject LNil)))
              ($atom (if (== (gslt:lookup-type $context $name) none)
                         (form (LCons (token "literal-name") (LCons (token (repr $name)) LNil)))
                         (gslt:transform-variable $schema premise $scope LNil $name))))
         (Premise (form (LCons (token "fresh") (LCons $sort (LCons $atom $value)))) $bindings)))
      ((allof $collection $parameter $body)
       (case (gslt:find-binding $collection $bindings)
         (((some (binding $collection $names $captured (tcoll $kind $element)))
           (gslt:render-each $language $context $schema $bindings ($bound $scope) $collection $parameter $body
                            (tcoll $kind $element) $captured))
          ($other (Premise (gslt:bad "quantification needs a captured finite collection" $collection) $bindings)))))
      ($other (Premise (gslt:bad "a premise needs a scoped judgment" $other) $bindings)))))

(= (gslt:premise-schema (schema (rewrite $name $ctx $ps $l $r $binding)) $bindings)
   (schema (rewrite $name $ctx $ps $l $r (inputs $bindings))))

(= (gslt:transform-premises $language $context $schema $bindings LNil) (Premises LNil $bindings))
(= (gslt:transform-premises $language $context $schema $bindings (LCons $premise $rest))
   (let* (($current (gslt:premise-schema $schema $bindings))
          ((Premise $goal $next) (gslt:transform-premise $language $context $current $bindings (LNil LNil) $premise))
          ((Premises $tail $returns) (gslt:transform-premises $language $context $schema $next $rest)))
     (Premises (LCons $goal $tail) $returns)))

(= (gslt:premise-suffix LNil) "")
(= (gslt:premise-suffix (LCons $goal $rest))
   (format-args " {}" ((gslt:transform-text (form (LCons (token "when") (LCons $goal $rest)))))))

(= (gslt:rewrite-instance $language (rewrite $name $types $premises $lhs $rhs $binding))
   (let* (((Formation $source $target $context $left $right)
            (gslt:step-formation $language $types $premises LNil $lhs $rhs))
          ($rule (rewrite $name $context $premises $lhs $rhs $binding))
          ($captures (gslt:sites left LNil LNil $lhs))
          ($initial (gslt:formed-first-bindings $left LNil $captures (gslt:dedup (gslt:site-names $captures))))
          ((Premises $goals $bindings) (gslt:transform-premises $language $context (schema $rule) $initial $premises)))
     (case (gslt:formed-rewrite $rule $left $right $captures $bindings)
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

(= (gslt:binding-error $kind $lhs $rhs $left $right $deps $sites)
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

(= (gslt:formed-rewrite (rewrite $name $context $premises $lhs $rhs $binding) $left $right $captures $bindings)
   (let* (($outputs (gslt:sites right LNil LNil $rhs))
          ($occurrences (gslt:append $captures (gslt:assignment-sites $bindings $right $outputs)))
          ($evidence (collapse (gslt:formed-binding-spec $context $occurrences $bindings $binding))))
     (case $evidence
       ((((spec $deps $sites))
         (case (gslt:binding-error rewrite $lhs $rhs $left $right $deps $sites)
           ((none (Ok (rewrite $name $context $premises $lhs $rhs (spec $deps $sites))))
            ($bad $bad))))
        ($other (gslt:bad "a rewrite needs a declared capture at every occurrence" $name))))))

(= (gslt:equation-instance $language $name $types $premises $lhs $rhs $binding)
   (let* (((Formation $type $same $context $left $right)
            (gslt:rule-formation homogeneous directional $language $types $premises LNil $lhs $rhs))
          ($occurrences (gslt:append (gslt:sites left LNil LNil $lhs) (gslt:sites right LNil LNil $rhs)))
          ($bindings (gslt:formed-first-bindings $left $right $occurrences (gslt:dedup (gslt:site-names $occurrences))))
          ((spec $deps $sites) (gslt:formed-binding-spec $context $occurrences $bindings $binding)))
     (case (gslt:binding-error equation $lhs $rhs $left $right $deps $sites)
       ((none
         (let* (($schema (schema (rewrite $name $context $premises $lhs $rhs (spec $deps $sites))))
                ($from (gslt:transform-pattern (formed $schema $left) left LNil LNil $lhs))
                ($to (gslt:transform-pattern (formed $schema $right) right LNil LNil $rhs))
                ((Premises $goals $returns) (gslt:transform-premises $language $context $schema $bindings $premises)))
           (case (gslt:bad-in ($from $to $goals))
             ((none (EquationInstance $type $context $from $to $goals (rewrite $name $context $premises $lhs $rhs (spec $deps $sites))))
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
          ((some $args) (apply "$eval" (LCons (fvar $name) $args)))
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

(= (gslt:conversion-formals LNil $i $taken) LNil)
(= (gslt:conversion-formals (LCons $type $rest) $i $taken)
   (let $name (gslt:unused-binder-name (format-args "index{}" ($i)) $taken)
     (LCons ($name $type) (gslt:conversion-formals $rest (+ $i 1) (LCons $name $taken)))))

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

(= (gslt:transform-language $language) (gslt:transform-language-with-formation $language LNil))
(= (gslt:transform-language-with-formation (language $name $types $terms $equations $rules) $formations)
   (case (gslt:transform-algebras $terms $terms (gslt:transform-result-sorts $formations $terms ""))
     (((Algebras $body)
       (case (gslt:transform-equations (language $name $types $terms $equations $rules) $equations $body)
         (((Equations $declared) (gslt:transform-rules (language $name $types $terms $equations $rules) $rules $declared 0 0))
          ($refused $refused))))
      ($refused $refused))))

; Term notation has no independent formation. Its body reads in the context
; of its formals, and expansion uses the same capture-avoiding substitution
; as an indexed operation. Declared operators retain their formation.
(= (gslt:notation-definition LNil $name) none)
(= (gslt:notation-definition (LCons (definition $label $formals $body) $rest) $name)
   (if (== $name $label) (some ($formals $body)) (gslt:notation-definition $rest $name)))
(= (gslt:expand-notation $definitions $label $arguments)
   (case (gslt:notation-definition $definitions $label)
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
       (if (or (== $name "$eval")
               (or (gslt:has-label $items (lbl term $name)) (gslt:has-label $items (lbl sort $name))))
           (gslt:bad "notation cannot replace a declared head" $name)
           (if (or (not (gslt:is-none (gslt:notation-definition $admitted $name)))
                   (or (not (== (get-metatype $formals) Expression))
                       (not (== (size-atom $formals) (size-atom (unique-atom $formals))))))
               (gslt:bad "notation uses distinct heads and formals" $name)
               (let $names (gslt:tuple-list $formals)
                 (case (gslt:read-term-template $parser $items $names $text $admitted $name)
                   (((Ok $body) (gslt:read-notation $parser $items $rest
                                  (LCons (definition $name $names $body) $admitted)))
                    ($bad $bad)))))))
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
