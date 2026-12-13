; A call's result is checked against the type its argument types bind the
; codomain to before anything consumes it. With (: f (-> $t $t)) and an
; argument of type Expression, $t is Expression: 42 is not an expression,
; so neither the call nor a let that writes its result succeeds.
(: e Expression)
(: f (-> $t $t))
(= (f $x) 42)
!(collapse (f e))
!(collapse (let $r (f e) (add-atom &self (got $r))))
!(collapse (match &self (got $v) $v))
(: f-string (-> $t $t))
(= (f-string $x) "s")
!(collapse (f-string e))
; Only Expression written in the function type holds the result unchecked.
(: f-written (-> Expression Expression))
(= (f-written $x) 42)
!(collapse (f-written e))
; An expression, and a symbol of no declared type, meet the bound demand.
(: f-expression (-> $t $t))
(= (f-expression $x) (foo 1))
!(collapse (f-expression e))
(: f-symbol (-> $t $t))
(= (f-symbol $x) foo)
!(collapse (f-symbol e))
; A variable bound to another metatype checks its result the same way.
(: s Symbol)
(: f-number (-> $t $t))
(= (f-number $x) 42)
!(collapse (f-number s))
