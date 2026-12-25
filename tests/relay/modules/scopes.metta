; No list names this file. It declares a binder and what applies it, and the
; order in which a call evaluates its arguments.
(: terms (AbtSignatures (AbtNames (SymbolPrefix "?"))
   (AbtSignature Abs (Fields pat body) (BindPattern pat (Scope body)))
   (AbtSignature Use (Fields fn arg) Bind0)))
(= (Use (Abs ?x (ctx $body ?x)) $arg) (ctx $body $arg))
(= (twice $y) (Use (Abs ?x (pair ?x ?x)) $y))
(= (same) (== (quote (Abs ?x (g ?x))) (quote (Abs ?y (g ?y)))))
(= (identity) (quote (Abs ?x ?x)))
(: either (AbtSignature either (Fields one other) Bind0))
(: (Strategy either) (seq one))
(= (either $a $b) $a)
