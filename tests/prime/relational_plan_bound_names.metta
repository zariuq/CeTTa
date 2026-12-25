; A demanded bound name denotes its stored value, on every route a relation can
; take.  An unbound name remains ordinary data; merely resembling a reference
; cannot manufacture a value.
!(bind! &plan-bound-value (Tagged payload))
(= (plan-bound-read-value $value)
   (case $value
     (((Tagged $item) (Resolved $item))
      ($_ (Unresolved $value)))))
!(plan-bound-read-value &plan-bound-value)
!(plan-bound-read-value &plan-bound-unknown)

; It does so inside a tuple as well, and whether the call, an equation or a
; stored atom brings the name.
(= (plan-bound-read-pair $left $right)
   (case ($left $right)
     ((((Tagged $a) (Tagged $b)) (ResolvedPair $a $b))
      ($_ (UnresolvedPair $left $right)))))
!(plan-bound-read-pair &plan-bound-value &plan-bound-value)
!(plan-bound-read-pair &plan-bound-value &plan-bound-unknown)
(= (plan-bound-read-own $right)
   (plan-bound-read-pair &plan-bound-value $right))
!(plan-bound-read-own (Tagged other))
!(add-atom &self (plan-bound-stored &plan-bound-value))
(= (plan-bound-read-stored)
   (match &self (plan-bound-stored $value)
     (plan-bound-read-pair $value $value)))
!(plan-bound-read-stored)

; A let demands it as a case does, whether a pattern asks for its parts or a
; function answered it.
!(match &self (plan-bound-stored $value) (let (Tagged $item) $value $item))
(= (plan-bound-take) (match &self (plan-bound-stored $value) $value))
!(let $value (plan-bound-take) (plan-bound-read-value $value))

; To hand it on is no demand: an answer and a field of data keep the name.
!(plan-bound-take)
!(match &self (plan-bound-stored $value) (plan-bound-field $value))
