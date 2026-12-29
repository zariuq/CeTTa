(= (gslt:template-variables $count)
   (if (> $count 0) (LCons (bvar (- $count 1)) (gslt:template-variables (- $count 1))) LNil))

; Operators and judgment arguments use the same lexical abstraction.
; Instantiation is an ordinary application in Transform.
(= (gslt:render-template $schema $formals $body)
   (let $count (gslt:length $formals)
     (gslt:render-open-template $schema $count
       (gslt:instantiate-data $formals (gslt:template-variables $count) $body))))

(= (gslt:render-open-template $schema $count $open)
   (let $template (gslt:transform-telescope $schema right LNil LNil (gslt:replicate $count none LNil) $open)
     (case (gslt:bad-in $template)
       ((none (DerivedTemplate $count (gslt:form-atom $template)))
        ((some $bad) $bad)))))

; Abstract over the individual members at their actual arity. The
; ordinary telescope handles capture, copying and unused operands.
(= (gslt:member-application $head $kind $names $body $roles $args)
   (let* (($n (gslt:length $args))
          ($collection (coll $kind (gslt:template-variables $n) none))
          ($open (gslt:instantiate-data $names (LCons $collection LNil) $body))
          ($image (gslt:render-open-template (formed object $roles) $n $open)))
     (case $image
       (((DerivedTemplate $n $function) (gslt:apply-template $head $n $function $args))
        ($bad $bad)))))

(= (gslt:render-field-list $names $args LNil) LNil)
(= (gslt:render-field-list $names $args (LCons $body $rest))
   (let $value (case (gslt:render-template object $names $body)
          (((DerivedTemplate $n $function)
            (if (== $n 0) $function (gslt:prepend-field @apply (gslt:tagged $function $args))))
           ($bad $bad)))
     (LCons $value (gslt:render-field-list $names $args $rest))))

(= (gslt:render-image-fields $image $args)
   (case $image
     (((PortImage $target $names $fields $_ $_2)
       (if (== (gslt:length $names) (gslt:length $args))
           (gslt:render-field-list $names $args $fields)
           (LCons (gslt:bad "an argument image needs the complete source telescope" $target) LNil)))
      ($plain $args))))

(= (gslt:proof-lambdas $body $count)
   (if (== $count 0) $body (gslt:proof-lambdas (lam $body) (- $count 1))))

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
          ($program (gslt:format "(step one)\n(native-binder lam)\n(apply)\n(transform Substitute (take (apply)) (make (answer {})))\n" (repr $closed))))
     (case (stage:answer $program $profile)
       (((Found $value $_ $work)
         (gslt:strip-proof-lambdas (gslt:recover-data $value) $outer))
        ((Pending $_1) (TransportPending image-substitution $body))
        ($other (gslt:bad "the image arguments need a closed substitution" $other))))))

(= (gslt:strip-equation-lambdas $term $count)
   (gslt:strip-equation-lambdas-in $term $count LNil))
(= (gslt:strip-equation-lambdas-in $term $count $env)
   (if (== $count 0) (Ok (gslt:close-walked-names $env 0 $term))
       (case (gslt:binder-form $term)
         (((some (Binder $head $label $body))
           (gslt:strip-equation-lambdas-in $body (- $count 1) (LCons $label $env)))
          (none (gslt:bad "the equation image lost a binder" $term))))))

(= (gslt:normalize-equation-term $term $ambient $profile)
   (let $body (gslt:proof-lambdas $term $ambient)
     (case (gslt:evaluate-proof-application $term (lam ^0) (cons-atom $body ()) $profile)
       (((Ok $value) (gslt:strip-equation-lambdas $value $ambient)) ($other $other)))))

; A collection pattern with a remainder is not a closed collection
; value. Normalize the individual applications in their lexical scope,
; retaining the surrounding pattern and its member positions.
(= (classes:applications $term $profile)
   (if (and (== (get-metatype $term) Expression) (not (== $term ())))
       (if (== (car-atom $term) @apply)
           (gslt:normalize-equation-term $term (gslt:free-index-depth $term 0) $profile)
           (case (classes:parts (gslt:tuple-list $term) $profile)
             (((Ok $parts) (Ok (gslt:list-to-tuple $parts))) ($bad $bad))))
       (Ok $term)))

(= (classes:parts LNil $profile) (Ok LNil))
(= (classes:parts (LCons $head $tail) $profile)
   (case (classes:applications $head $profile)
     (((Ok $first)
       (case (classes:parts $tail $profile)
         (((Ok $rest) (Ok (LCons $first $rest))) ($bad $bad))))
      ($bad $bad))))

(= (gslt:table-shape $telescope $values $profile)
   (let $types (gslt:query-sorts $telescope $values)
     (classes:applications (gslt:tagged sorts $types) $profile)))
