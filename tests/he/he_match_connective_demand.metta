; HE match answer return-type demand on both query-space-targeting and
; non-query-space templates (must agree under both default and
; CETTA_HE_CANONICAL_EXECUTION=0 without mutating either space).
!(bind! &other (new-space))
(: f (-> Number))
(= (f) (match &self (, (item $x) (tag $x)) (add-atom &self (seen $x))))
(: g (-> Number))
(= (g) (match &self (, (item $x) (tag $x)) (add-atom &other (seen $x))))
(item 1)
(tag 1)
!(collapse (f))
!(seen-self (collapse (match &self (seen $x) $x)))
!(collapse (g))
!(seen-other (collapse (match &other (seen $x) $x)))
