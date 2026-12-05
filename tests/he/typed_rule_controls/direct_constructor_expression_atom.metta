; A checked constructor's application is a value where HE's evaluation
; accepts it: through the constructor's function type.  A type atom on the
; application itself does not make ill-typed fields well typed, at the top
; level or nested, though get-type still reports the atom.
(: DirectAnnotatedBox (-> Number DirectAnnotatedRange))
(: (DirectAnnotatedBox "wrong-field") DirectAnnotatedRange)
!(collapse (DirectAnnotatedBox "wrong-field"))
!(get-type (DirectAnnotatedBox "wrong-field"))
(: wrap (-> DirectAnnotatedRange WrapRange))
!(collapse (wrap (DirectAnnotatedBox "wrong-field")))
; Positive controls: an atom the constructor's type agrees with, no atom, and
; an atom on an application whose head has no function type.
(: (DirectAnnotatedBox 1) DirectAnnotatedRange)
!(DirectAnnotatedBox 1)
!(DirectAnnotatedBox 2)
!(wrap (DirectAnnotatedBox 3))
(: c C)
(: d D)
(: (c d) (C D))
(: cd (-> (C D) Number))
(= (cd $x) 9)
!(cd (c d))
; The ill-typed build at the top level, last: HE stops at a top-level error.
!(DirectAnnotatedBox "wrong-field")
