; Scope changes preserve query cells; storage and access paths preserve atoms.
(= (scoped-prefix $space $key)
   (match $space (edge $key $value) $value))
(= (scoped-suffix $space $key)
   (match $space (edge $value $key) $value))
(= (scoped-diagonal $space)
   (match $space (edge $same $same) $same))

!(bind! &scoped-atoms (new-space pathmap))
!(add-atom &scoped-atoms (edge a b))
!(add-atom &scoped-atoms (edge b c))
!(add-atom &scoped-atoms (edge b c))
!(let $atoms (collapse (scoped-prefix &scoped-atoms a)) (sort-atom $atoms))
!(let $atoms (collapse (scoped-suffix &scoped-atoms c)) (sort-atom $atoms))
!(collapse (scoped-prefix &scoped-atoms missing))
!(collapse (scoped-diagonal &scoped-atoms))

; A stored variable restores the authoritative bidirectional matcher.
!(add-atom &scoped-atoms (edge $stored c))
!(let $atoms (collapse (scoped-suffix &scoped-atoms c)) (size-atom $atoms))
!(let $atoms (collapse (scoped-prefix &scoped-atoms a)) (sort-atom $atoms))
!(let $atoms (collapse (scoped-diagonal &scoped-atoms)) (size-atom $atoms))
