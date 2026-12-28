; Sealed names are inert; a lift is still being built.
!(import! &self theory)
(= (ask $q) (theory:check Sealed $q 60000))
(= (next-code $t)
   (case (theory:infer Sealed (quote (step $t)) 60000)
     (((Inferred Sealed (step $src $next)) $next) ($other $other))))

!(ask (quote (closed (Abs (fn x (Seal x))))))
!(ask (quote (closed (Abs (fn x (Seal (Abs (fn y y))))))))
!(ask (quote (ready (Abs (fn x (Lift x))))))
; A late substitution could hide an illegal capture.
!(next-code (quote (Call (Abs (fn x (Seal x))) (Sym Start))))
; A legal lift keeps its argument. Then the closed value becomes a name.
!(let* (($build (quote (Call (Abs (fn x (Lift x))) (Sym Start))))
        ($value (next-code $build)) ($name (next-code $value)))
   (Route $value $name (next-code (Drop $name))))
; A redex is allowed *as written* in a sealed name.
!(let $redex (quote (Call (Abs (fn x x)) (Sym Start)))
   (Observe (next-code (Seal $redex)) (next-code (Drop (Seal $redex)))))
; Two steps are possible. The longer route still has to drop its name.
!(next-code (quote (Drop (Lift (Sym Start)))))
