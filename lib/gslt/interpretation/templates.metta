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
