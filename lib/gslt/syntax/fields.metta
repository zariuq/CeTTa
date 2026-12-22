; A stage action operates on Transform data, including named binders
; and judgments. Keep that data separate from the host's own variables.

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

; Inspect a literal tuple without evaluating its head. PeTTa supplies
; a native groundness test. In HE inspect the fields structurally.
(: gslt:closed-data (-> Atom Bool))
(= (gslt:closed-data $v)
   (case (is-ground (quote $v))
     ((True True)
      (False False)
      ($_ (gslt:closed-fields $v)))))

(: gslt:closed-fields (-> Atom Bool))
(= (gslt:closed-fields $v)
   (case (get-metatype $v)
     ((Variable False)
      (Expression
       (if (== (size-atom $v) 0) True
           (let ($x $xs) (decons-atom $v)
             (if (gslt:closed-fields $x) (gslt:closed-fields $xs) False))))
      ($_ True))))
