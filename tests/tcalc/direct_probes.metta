; Instantiate the source at distinct rigid parameters and empty remainders.
; Compute explicit substitutions here so the query contains the expected
; object term, while the interpreter must do its own higher-order matching.
(= (corpus:terms LNil) LNil)
(= (corpus:terms (LCons $arg $rest)) (LCons (corpus:term $arg) (corpus:terms $rest)))
(= (corpus:term $pattern)
   (case $pattern
     (((apply $name $args) (apply $name (corpus:terms $args)))
      ((coll $kind $args $rest) (coll $kind (corpus:terms $args) none))
      ((lambda $name $body) (lambda $name (corpus:term $body)))
      ((mlambda $arity $names $body) (mlambda $arity $names (corpus:term $body)))
      ((subst $body $value) (gslt:edit-pattern (SubstituteIndex (corpus:term $value)) 0 (corpus:term $body)))
      ($leaf $leaf))))

(= (corpus:probe-rule $language (rewrite $label $ctx LNil $lhs $rhs $binding))
   (let* (((Formation $from $to $context $left $right)
             (gslt:step-formation $language $ctx LNil LNil $lhs $rhs))
          ($env (gslt:rigid-environment $context))
          ($a (gslt:object-in $language $from $context $env (corpus:term $lhs)))
          ($b (gslt:object-in $language $to $context $env (corpus:term $rhs))))
     (if (and (== (get-type $a) String) (== (get-type $b) String))
         (Probe $label (gslt:formatted "(prove {} {} ~> {})" ((gslt:rigid-endpoint-sorts $env $from $to) $a $b)))
         (empty))))

(= (corpus:probe-rules $language LNil) none)
(= (corpus:probe-rules $language (LCons $rule $more))
   (case $rule
     (((rewrite $label $ctx LNil $lhs $rhs $binding)
       (case (collapse (corpus:probe-rule $language $rule))
         ((() (corpus:probe-rules $language $more))
          ($probes (car-atom $probes)))))
      ($other (corpus:probe-rules $language $more)))))

; Free inhabitants let a constructor with abstract argument sorts be checked
; even when the language supplies no closed constants of those sorts.
(= (corpus:inhabit (tarrow $domain $codomain) $index)
   (gslt:binder-form (format-args "x{}" ($index)) (corpus:inhabit $codomain (+ $index 1))))
(= (corpus:inhabit (tcoll $kind $type) $index)
   (token (gslt:formatted "({})" ((gslt:transform-type (tcoll $kind $type))))))
(= (corpus:inhabit (tbase $sort) $index)
   (token (gslt:formatted "((Free {}) \"p{}\")" ((repr $sort) $index))))
(= (corpus:arguments LNil $index) LNil)
(= (corpus:arguments (LCons $param $rest) $index)
   (let (some $type) (gslt:parameter-type $param)
     (LCons (corpus:inhabit $type $index)
       (corpus:arguments $rest (+ $index 1)))))

(= (corpus:constructor LNil) none)
(= (corpus:constructor (LCons (grule $label $sort $params $algebra $repr) $more))
   (let $rule (grule $label $sort $params $algebra $repr)
     (if (or (gslt:has-indexed (LCons $rule LNil)) (gslt:uses-bare-collection $rule))
         (corpus:constructor $more)
         (let $term (form (LCons (token (repr $label)) (corpus:arguments $params 0)))
           (Probe $label (gslt:formatted "(canonical {} {})" ((repr $sort) (gslt:transform-text $term))))))))

(= (corpus:sample (language $name $sorts $terms $equations $rules))
   (if (== $rules LNil)
       (case ($terms $sorts)
         (((LNil (LCons $sort $more))
           (Probe $sort (gslt:formatted "(canonical {} ((Free {}) \"p\"))" ((repr $sort) (repr $sort)))))
          ($other (corpus:constructor (gslt:reverse $terms)))))
       (corpus:probe-rules (language $name $sorts $terms $equations $rules) (gslt:reverse $rules))))

; Count a declaration as a context schema only when all its readings
; are frames. A mixed family contributes one contraction and its places.
(= (corpus:frames $language LNil $pure $mixed $places) ($pure $mixed $places))
(= (corpus:frames $language (LCons $head $tail) $pure $mixed $places)
   (let (Readings $sites $cases) (gslt:context-readings $language $head)
     (if (== $sites LNil) (corpus:frames $language $tail $pure $mixed $places)
         (corpus:frames $language $tail (+ $pure (if (== $cases LNil) 1 0))
           (+ $mixed (if (== $cases LNil) 0 1)) (+ $places (gslt:length $sites))))))

; The inputs say which arguments of a judgment a question gives. The others are answers.
(= (corpus:compile $source $selector $library $notation $inputs $destination)
   (case (gslt:read-theory-in $source $selector $library)
     (((gslt:theory-document $name $value $blocks)
       (case (gslt:transform-presentation $name $value $notation)
         (((Presentation $language $named)
           (let (gvalue $items $exports $origins $collections $bare) $named
             (case (gslt:transform-theory-observing $language $named (gslt:tuple-list $inputs))
               (((Compiled $rules $frames $text)
                 (let* (((language $n $sorts $terms $equations $schemas) $language)
                        (($contexts $mixed $places) (corpus:frames $language $schemas 0 0 0))
                        ($saved (fs:write $destination $text)))
                   (compiled (gslt:length (gslt:declarations-of-kind rewrite $items))
                             $rules $frames $contexts $mixed $places
                             (gslt:length (gslt:declarations-of-kind equation $items))
                             (gslt:length $equations)
                             (gslt:length (gslt:declarations-of-kind inference $items))
                             (corpus:sample $language))))
                ($bad (lowering $bad))))))
          ($bad (presentation $bad)))))
      ($bad (reader $bad)))))
