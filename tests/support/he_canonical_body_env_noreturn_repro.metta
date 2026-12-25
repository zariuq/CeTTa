; Regression reproduction for HE canonical body-environment trimming on
; post-argument invocations that fall through with NoReturn or NotReducible
; (including single-typed, multi-equation, let, collapse-bind, indirect body
; variable, and indirect head variable forms).

; Case 1: Single typed equation falling through with NoReturn where head match
; binds $k -> 42 and body does not mention $k.
(: gen (-> %Undefined%))
(= (gen) $k)
(: f-typed (-> %Undefined% %Undefined%))
(= (f-typed 42) (function (eval (+ 1 1))))
!(println! (case1-typed-noreturn (collapse (f-typed (gen)))))
!(println! (case1-typed-cb (collapse-bind (f-typed (gen)))))

; Case 2: Multi-equation NoReturn under collapse-bind (preserve_bindings=true).
(= (f-multi 42) (function (eval (+ 1 1))))
(= (f-multi 99) (function (eval (+ 2 2))))
!(println! (case2-multi-cb (collapse-bind (f-multi (gen)))))

; Case 3: Multi-equation (function (return NotReducible)) under let:
; dropping $k -> 42 causes let to re-evaluate (f-nr $k) and fabricate duplicate ok.
(= (f-nr 42) (function (return NotReducible)))
(= (f-nr 99) ok)
!(println! (case3-let-notred (collapse (let $r (f-nr (gen)) $r))))
!(println! (case3-cb-notred (collapse-bind (f-nr (gen)))))

; Case 4: Indirect body via bound variable $b -> (function ...) and NotReducible.
(: f-vbody (-> %Undefined% Atom %Undefined%))
(= (f-vbody 42 $b) $b)
(= (f-vbody 99 $b) ok)
!(println! (case4-vbody-fn (collapse-bind (f-vbody (gen) (function (eval (+ 1 1)))))))
!(println! (case4-vbody-nr (collapse-bind (f-vbody (gen) NotReducible))))

; Case 5: Indirect body via variable head ($h ...) -> (function ...).
(: f-vhead (-> %Undefined% Atom %Undefined%))
(= (f-vhead 42 $h) ($h (eval (+ 1 1))))
(= (f-vhead 99 $h) ok)
!(println! (case5-vhead-fn (collapse-bind (f-vhead (gen) function))))
