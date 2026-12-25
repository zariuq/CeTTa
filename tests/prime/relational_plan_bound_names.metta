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
