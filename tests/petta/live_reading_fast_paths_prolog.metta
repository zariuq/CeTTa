; Needs the embedded Prolog engine: a name the engine serves from the moment
; a foreign function is imported is a call wherever it is reached, in an
; equation body translated before, and in a body the compiled route
; compiled before.
(= (succ29) (succ 1))
!(Before (succ29))
!(import_prolog_function succ)
!(After (succ29))
(= (plus30) (plus 1 2))
!(plus30)
!(import_prolog_function plus)
!(plus30)
