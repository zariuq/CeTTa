; The compiled route (CETTA_TCALC_EVAL) leaves a constructor with a type
; assignment to the interpreter, which checks its arguments where it is
; built: a string where a Number is declared is a type error on every route.
(: TCons (-> Number TList TList))
(= (typed-ok) (TCons 1 TNil))
!(typed-ok)
(= (typed-build) (TCons "a" TNil))
!(typed-build)
