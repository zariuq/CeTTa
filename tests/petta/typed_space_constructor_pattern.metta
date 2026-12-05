; A constructor that only a declaration names is literal structure in a typed
; space's match pattern, never a call to elaborate: the atom value bound into
; the pattern is data, and its (* ...) is not evaluated.
(: Goal Type)
(: Record Type)
(: Call (-[det]-> $formula $arguments $result Goal))
(: &atoms (SpaceOf (Record Atom Atom Atom)))
!(add-atom &atoms (Call g (* (D 1) (D 2)) out))
!(let $args (quote (* (D 1) (D 2))) (collapse (match &atoms (Call g $args $r) $r)))
