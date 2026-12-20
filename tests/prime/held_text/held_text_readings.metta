; Whether held text runs by itself: an experimental switch.
;
; A parameter typed Atom, Data or (Data T) receives its argument as
; written, held.  `--prime-held-text <reading>`, or
; `(pragma! prime-held-text <reading>)`, selects what that text does where
; it would otherwise run by itself: an equation that returns it bare where
; the function's result runs, and held arithmetic at an argument that every
; equation of the callee takes apart.
;
;   runs   the default: it runs there;
;   stays  it stays held, a completed value; explicit evaluation runs it.
;
; HeldData and HeldCode are experimental annotations (working names) that
; hold as Data does and fix the reading where an equation returns their text
; bare, whatever the setting.  Held arithmetic that a callee takes apart
; follows the setting, annotated or not: the text does not carry the reading
; of the parameter it came from.  Run this same source under each reading.
; Neither alternative is the selected semantics.

(= (f a) 5)
(: held (-> Atom Proc))
(= (held $x) $x)
(: held-undefined (-> Atom %Undefined%))
(= (held-undefined $x) $x)
(: held-data-number (-> (Data Number) %Undefined%))
(= (held-data-number $x) $x)
(: first-part (-> Atom %Undefined%))
(= (first-part ($a $b)) $a)
(: mirror-held (-> Atom %Undefined%))
(= (mirror-held $x) (mirror $x))
(= (mirror ($op $a $b)) (swapped $op $b $a))
(: kept (-> Atom Atom))
(= (kept $x) $x)
(: run-it (-> Atom %Undefined%))
(= (run-it $x) (eval $x))
(: wrapped (-> Atom %Undefined%))
(= (wrapped $x) (wrap $x))
(: data-only (-> HeldData %Undefined%))
(= (data-only $x) $x)
(: code-only (-> HeldCode %Undefined%))
(= (code-only $x) $x)
(: code-number (-> (HeldCode Number) %Undefined%))
(= (code-number $x) $x)
(: code-into-callee (-> HeldCode %Undefined%))
(= (code-into-callee $x) (mirror $x))

; By reading: held text returned bare where the result runs, and held
; arithmetic that a callee takes apart.
!(held-undefined (+ 1 2))
!(held-undefined (f a))
!(held-data-number (f a))
!(first-part ((f a) (f b)))
!(mirror-held (- 10 3))

; A bare return to Proc or Atom preserves the argument in both readings.
; Explicit evaluation still runs the text that Proc returned.
!(held (+ 1 2))
!(eval (held (f a)))
!(kept (f a))
!(wrapped (f a))
!(run-it (f a))
!(eval (held-undefined (f a)))

; Every reading: a computed number handed to an Atom parameter is that
; number, and arithmetic written at the callee itself is computed.
!(let $v (+ 2 3) (held-undefined $v))
!(mirror (- 10 3))

; Every reading: the annotations fix the reading of a bare return.
!(data-only (f a))
!(code-only (f a))
!(code-number (f a))

; By reading, annotated or not: held arithmetic that a callee takes apart.
!(code-into-callee (- 10 3))
