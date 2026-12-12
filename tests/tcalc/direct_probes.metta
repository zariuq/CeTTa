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
          ($a (gslt:transform-object-at $language $from $context (corpus:term $lhs)))
          ($b (gslt:transform-object-at $language $to $context (corpus:term $rhs))))
     (if (and (== (get-type $a) String) (== (get-type $b) String))
         (Probe $label (format-args "(prove {} {} ~> {})" ((gslt:transform-endpoint-sorts LNil $from $to) $a $b)))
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
   (token (format-args "({})" ((gslt:transform-type (tcoll $kind $type))))))
(= (corpus:inhabit (tbase $sort) $index)
   (token (format-args "((Free {}) \"p{}\")" ((repr $sort) $index))))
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
           (Probe $label (format-args "(canonical {} {})" ((repr $sort) (gslt:transform-text $term))))))))

(= (corpus:sample (language $name $sorts $terms $equations $rules))
   (if (== $rules LNil)
       (case ($terms $sorts)
         (((LNil (LCons $sort $more))
           (Probe $sort (format-args "(canonical {} ((Free {}) \"p\"))" ((repr $sort) (repr $sort)))))
          ($other (corpus:constructor (gslt:reverse $terms)))))
       (corpus:probe-rules (language $name $sorts $terms $equations $rules) (gslt:reverse $rules))))

; One context rule can describe several typed positions. Count the
; declaration once and check how many positions were actually emitted.
(= (corpus:frames $language LNil $rules $places) ($rules $places))
(= (corpus:frames $language (LCons $head $tail) $rules $places)
   (let $sites (gslt:frame-places $language $head)
     (corpus:frames $language $tail (+ $rules (if (== $sites LNil) 0 1)) (+ $places (gslt:length $sites)))))

(= (corpus:compile $source $selector $library $notation $destination)
   (case (gslt:read-theory-in $source $selector $library)
     (((gslt:theory-document $name $value $blocks)
       (case (gslt:transform-presentation $name $value $notation)
         (((Presentation $language $named)
           (let (gvalue $items $exports $origins $collections $bare) $named
             (case (gslt:transform-theory $language $named)
               (((Compiled $rules $frames $text)
                 (let* (((language $n $sorts $terms $equations $schemas) $language)
                        (($contexts $places) (corpus:frames $language $schemas 0 0))
                        ($saved (fs:write $destination $text)))
                   (compiled (gslt:length (gslt:declarations-of-kind rewrite $items))
                             $rules $frames $contexts $places
                             (gslt:length (gslt:declarations-of-kind equation $items))
                             (gslt:length $equations)
                             (gslt:length (gslt:declarations-of-kind inference $items))
                             (corpus:sample $language))))
                ($bad (lowering $bad))))))
          ($bad (presentation $bad)))))
      ($bad (reader $bad)))))
