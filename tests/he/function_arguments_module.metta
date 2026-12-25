; Functions that apply their parameters, imported by
; function_arguments_imported.metta.
(= (app-m $f $x) ($f $x))
(= (app2-m $f $x $y) ($f $x $y))
(= (pass-m $f $x) (app-m $f $x))
(= (both-m $f $x) (Both ($f $x) ($f $x)))
(= (times-m $f $n $x) (if (== $n 0) $x (times-m $f (- $n 1) ($f $x))))
(= (map-m $f Nil) Nil)
(= (map-m $f (Cons $x $rest)) (Cons ($f $x) (map-m $f $rest)))
(= (own $x) (* $x 2))
(= (own-twice $x) (app-m own (app-m own $x)))
(= (build-m $x) (app-m Made $x))
(: app-typed-m (-> (-> Number Number) Number Number))
(= (app-typed-m $f $x) ($f $x))
