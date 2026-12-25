; A stage action operates on Transform data, including named binders
; and judgments. Keep that data separate from the host's own variables.
!(import! &self syntax)

; HE treats both fields of cons-atom as data. Use this operation
; when a field or the remaining tuple still needs to be computed.
(= (gslt:prepend-field $field $tail) (cons-atom $field $tail))

; format-args, repr and unique-atom take data in HE as well.
(= (gslt:formatted $template $fields) (format-args $template $fields))
(= (gslt:written $value) (repr $value))
(= (gslt:distinct $tuple) (unique-atom $tuple))
; Whether no field of a tuple occurs twice.
(= (gslt:all-distinct $tuple)
   (let $distinct (unique-atom $tuple) (== (size-atom $tuple) (size-atom $distinct))))

; Construct one labelled expression directly from its ordered fields.
; A field may itself contain repeated variables or binding syntax.
(= (gslt:tagged $label $fields)
   (gslt:list-to-tuple (LCons $label $fields)))

; Read an expression as data, without evaluating it. PeTTa's quote does the
; same, but in HE the quote stays in the value.
(: gslt:as-data (-> Atom Atom))
(= (gslt:as-data $v) $v)

; Whether a literal tuple is complete: it holds no variable and no call. Do
; not evaluate its head. PeTTa supplies a native groundness test and leaves a
; call in a datum alone. HE evaluates the value of a variable as an argument,
; so a call would run there and could add equations.
(: gslt:closed-data (-> Atom Bool))
(= (gslt:closed-data $v)
   (case (is-ground (quote $v))
     ((True True)
      (False False)
      ($_ (if (syntax:inert? $v) (gslt:closed-fields $v) False)))))

; A submitted record before its first use, or a refusal in its place.
(: gslt:given-data (-> Atom %Undefined%))
(= (gslt:given-data $v)
   (case (is-ground ())
     ((True $v)
      ($_ (if (syntax:inert? $v) $v (gslt:refused "a submitted record must not hold a call" record))))))

(: gslt:closed-fields (-> Atom Bool))
(= (gslt:closed-fields $v)
   (case (get-metatype $v)
     ((Variable False)
      (Expression
       (if (== (size-atom $v) 0) True
           (let ($x $xs) (decons-atom $v)
             (if (gslt:closed-fields $x) (gslt:closed-fields $xs) False))))
      ($_ True))))
