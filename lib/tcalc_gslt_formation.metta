; Formation of a term at a sort is shared by the direct interpreter and
; by the readers of relation tables and observations.
!(import! &self "tcalc_gslt_read.metta")

(= (gslt:bare-parameter-sorts $kind LNil) LNil)
(= (gslt:bare-parameter-sorts $kind (LCons $rule $rules))
   (let $tail (gslt:bare-parameter-sorts $kind $rules)
     (case (gslt:bare-carrier $rule)
       (((some ($kind $element)) (LCons (tcoll $kind $element) $tail)) ($other $tail)))))
(= (gslt:bare-parameter-sorts $kind (TermIndex $map $has $bare $list))
   (gslt:bare-parameter-sorts $kind $bare))
(= (gslt:bare-parameter-sorts $kind (TermIndexRef $id $has $bare $nonstr $sigs))
   (gslt:bare-parameter-sorts $kind $bare))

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
(= (gslt:constructor-sorts LNil) LNil)
(= (gslt:constructor-sorts (LCons (grule $l $c $params $algebra $r) $more))
   (let $tail (gslt:constructor-sorts $more)
     (case $algebra
       (((indexed $ns $ts $out) $tail)
        ($plain (gslt:append (gslt:argument-types $params) $tail))))))
; Each stored domain predates the binder it introduces. View all of
; them at the current depth, also when inferring a missing body sort.
(= (gslt:ambient-domains LNil $depth) LNil)
(= (gslt:ambient-domains (LCons $type $more) $depth)
   (LCons (gslt:lift-type 0 $depth $type) (gslt:ambient-domains $more (+ $depth 1))))

(= (gslt:domain-sorts (language $name $types $terms $laws $rules) $context $bound)
   (let* (($local (gslt:append (scheme:values $context) (gslt:ambient-domains $bound 1)))
          ($all-terms (gslt:language-terms (language $name $types $terms $laws $rules))))
     (gslt:dedup (gslt:append (gslt:base-types $types)
          (gslt:sort-support (gslt:append $local (gslt:constructor-sorts $all-terms)))))))

; An arrow codomain has to weaken from the outer context. Lower only
; the indices past the opening and check by weakening back. A single
; abstraction can retain a genuine dependency as a product. A native
; @bind block has one fixed codomain for the whole homogeneous group.
(= (gslt:close-abstraction-sort $mode $arity $domain $result)
   (let $outer (gslt:lift-type $arity (- 0 $arity) $result)
     (if (gslt:same-type (gslt:lift-type 0 $arity $outer) $result)
         (tarrow (if (== $mode multi) (tmulti $domain) $domain) $outer)
         (case $mode
           (((single $hint) (tpi (gslt:get-or $hint "i") $domain $result))
            (multi (empty)))))))

(= (gslt:abstraction-sort $lang $context $bound $mode $arity $body)
   (let* (($domain (gslt:choose-formation (gslt:domain-sorts $lang $context $bound)))
          ($local (gslt:extend-domains $arity $domain $bound))
          ($bodies (gslt:formation-candidates $lang $context $local $body))
          ($result (gslt:choose-formation (if (== $bodies LNil)
                        (gslt:domain-sorts $lang $context $local) $bodies))))
     (gslt:close-abstraction-sort $mode $arity $domain $result)))

(= (gslt:collection-domains $kind LNil) LNil)
(= (gslt:collection-domains $kind (LCons $type $more))
   (let $tail (gslt:collection-domains $kind $more)
     (case $type (((tcoll $kind $element) (LCons $element $tail)) ($other $tail)))))

(= (gslt:formation-candidates $lang $context $bound $pattern)
   (case $pattern
     (((bvar $index) (gslt:option-list (gslt:bound-type $bound $index)))
      ((lambda $hint $body)
       (gslt:tuple-list (collapse (gslt:abstraction-sort $lang $context $bound (single $hint) 1 $body))))
      ((mlambda $arity $hints $body)
       (gslt:tuple-list (collapse (gslt:abstraction-sort $lang $context $bound multi $arity $body))))
      ((apply invoke (LCons $function $arguments))
       (gslt:application-result-sorts (gslt:formation-candidates $lang $context $bound $function)
                                     $arguments))
      ((subst $body $value)
       (gslt:substitution-results $lang $context $bound $body $value
         (gslt:formation-candidates $lang $context $bound $value)))
      ((coll $kind $elements $rest)
       (let* (($terms (gslt:language-term-index $lang))
              ($known (gslt:get-or (gslt:root-sorts $terms $context $pattern) LNil))
              ($seen (case $elements
                  ((LNil LNil) ((LCons $head $tail) (gslt:formation-candidates $lang $context $bound $head)))))
              ($fields (if (== $seen LNil)
                 (let $types (gslt:language-types $lang)
                   (gslt:append (gslt:collection-domains $kind (gslt:root-types $types)) (gslt:base-types $types)))
                 $seen)))
         (gslt:dedup (gslt:append $known (gslt:append (gslt:bare-parameter-sorts $kind $terms)
                          (gslt:map-collection-type $kind $fields))))))
      ($other (gslt:get-or (gslt:root-sorts (gslt:language-term-index $lang) $context $pattern) LNil)))))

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

; Generating constructors changes the term index. Keep the lexical
; ownership, judgment telescopes and support of the guest language.
(= (gslt:extend-sorts $types $added)
   (case $types
     (((PreparedTypes $raw $_index) (gslt:extend-sorts $raw $added))
      ((DeclaredTypes $raw $sites $calls)
       (DeclaredTypes (gslt:extend-sorts $raw $added) $sites $calls))
      ((Supported $raw $extra $roots)
       (Supported (gslt:extend-sorts $raw $added) $extra $roots))
      ($names (gslt:append $names $added)))))

(= (gslt:base-types (DeclaredTypes $names $_sites $_calls)) (gslt:base-types $names))
(= (gslt:base-types LNil) LNil)
(= (gslt:base-types (LCons $name $rest)) (LCons (tbase $name) (gslt:base-types $rest)))
(= (gslt:base-types (Supported $names $sorts $roots))
   (gslt:dedup (gslt:append (gslt:base-types $names) $sorts)))
(= (gslt:base-types (PreparedTypes $raw $_)) (gslt:base-types $raw))

; A query can determine a compound root sort for an unannotated
; variable rule. It does not declare every binder in the language
; to range over the newly inferred type.
(= (gslt:root-types $types)
   (case $types
     (((PreparedTypes $raw $_) (gslt:root-types $raw))
      ((Supported $names $sorts $roots) (gslt:append $roots (gslt:base-types $types)))
      ($plain (gslt:base-types $plain)))))

(= (gslt:formation-arguments $lang $context $bound $path $index LNil LNil) LNil)
(= (gslt:formation-arguments $lang $context $bound $path $index (LCons $arg $args) (LCons $type $types))
   (let* (($slot (gslt:append $path (LCons $index LNil)))
          ($here (gslt:carrier-annotations $lang $context $bound $slot $type $arg))
          ($later (gslt:formation-arguments $lang $context $bound $path (+ $index 1) $args $types)))
     (gslt:append $here $later)))
(= (gslt:formation-arguments $lang $context $bound $path $index LNil (LCons $type $types)) (empty))
(= (gslt:formation-arguments $lang $context $bound $path $index (LCons $arg $args) LNil) (empty))

; Record the declared telescope before substituting the preceding
; arguments. Instantiating a field's result cannot add new binders.
(= (gslt:constructor-view (grule $l $c $parameters $algebra $repr) $path $fields)
   (case $algebra
     (((indexed $names $types $result) (LCons ($path (Telescope $parameters)) $fields))
      ($other (if (gslt:uses-bare-collection (grule $l $c $parameters $algebra $repr))
                  (LCons ($path splice) $fields) $fields)))))

(= (gslt:carrier-annotations $lang $context $bound $path $type $pattern)
   (case $pattern
     (((apply $label $args)
       (if (== $label invoke)
           (gslt:application-formation $lang $context $bound $path $type $args)
           (let* (($terms (gslt:language-term-index $lang))
                  ($matches (gslt:rules-of-label $label $terms)))
             (case $matches
               (((LCons $rule $_)
                 (if (gslt:member $type (gslt:categories-at $label $args $matches))
                     (let $fields (gslt:formation-arguments $lang $context $bound $path 0 $args
                                    (gslt:argument-types (gslt:occurrence-params $rule $args)))
                       (gslt:constructor-view $rule $path $fields))
                     (empty)))
                (LNil (empty)))))))
      ((bvar $index) (if (gslt:bound-has-type $bound $index $type) LNil (empty)))
      ((fvar $name) (let (some $actual) (gslt:lookup-type $context $name)
                       (if (gslt:same-type $actual $type)
                           (LCons ($path (FreeSort $type $bound)) LNil) (empty))))
      ((lambda $hint $body)
       (let (Opened $local $result) (gslt:open-abstraction-sort $bound single $type)
         (gslt:carrier-annotations $lang $context $local (gslt:append $path (LCons 0 LNil)) $result $body)))
      ((mlambda $arity $hints $body)
       (let (Opened $local $result) (gslt:open-abstraction-sort $bound (multi $arity) $type)
         (gslt:carrier-annotations $lang $context $local (gslt:append $path (LCons 0 LNil)) $result $body)))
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
       (gslt:collection-annotations $lang $context $bound $path $kind $elements $rest
         (gslt:choose-formation (gslt:collection-roles (gslt:language-term-index $lang) $kind (some $type)))))
      ($other (empty)))))

(= (gslt:collection-annotations $lang $context $bound $path $kind $elements $rest $role)
   (let* (((some $element) (gslt:role-element $role))
          ($arity (gslt:length $elements))
          ($children (gslt:formation-arguments $lang $context $bound $path 0 $elements
                       (gslt:replicate $arity $element LNil)))
          ($tail (case $rest
            ((none LNil)
             ((some $name) (gslt:carrier-annotations $lang $context $bound
               (gslt:append $path (LCons $arity LNil)) (tcoll $kind $element) (fvar $name)))))))
     (LCons ($path $role) (gslt:append $children $tail))))
; A supplied field names one value. A rule can choose again at its
; next use, while every read of the same field observes the same value.
(= (gslt:unique-object $objects $type)
   (case $objects
     (((LCons $object LNil) $object)
      (LNil (gslt:refused "the object needs a formation at the requested sort" $type))
      ($other (gslt:refused "the object has several carrier readings at its sort" $type)))))

; Equal result sorts need not have equal parameter sorts. Test the
; elements before deciding whether a choice really remains. An open
; term keeps its possible readings until its free context is supplied.
(= (gslt:object-readings $reader $lang $type $text)
   (case (gslt:readings $reader $lang $type $text)
     (((LCons $value LNil) (LCons $value LNil))
      ($many
        (gslt:dedup (gslt:tuple-list (collapse
          (let $candidate (gslt:choose-formation $many)
            (if (== (gslt:pattern-names $candidate) LNil)
                (let $proof (gslt:carrier-annotations $lang LNil LNil LNil $type $candidate) $candidate)
                $candidate)))))))))

(= (gslt:read-value $reader $lang $type $text)
   (gslt:unique-object (gslt:object-readings $reader $lang $type $text) $type))
(= (gslt:read-object-at $reader $lang $type $text)
   (gslt:choose-formation (gslt:object-readings $reader $lang $type $text)))
