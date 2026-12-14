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
; A return type variable bound to Expression checks the answers of the
; computation in HE-fixed. he-compat holds the body as an expression.
(: f-computed (-> $t $t))
(= (f-computed $x) (+ 1 1))
!(collapse (f-computed e))
!(collapse (let $r (f-computed e) (add-atom &self (computed $r))))
!(collapse (match &self (computed $v) $v))
; A bad alternative cannot reach the write or hide a good answer.
(: f-mixed (-> $t $t))
(= (f-mixed $x) (superpose ((+ 1 1) (foo 1))))
!(collapse (f-mixed e))
!(collapse (let $r (f-mixed e) (add-atom &self (mixed $r))))
!(collapse (match &self (mixed $v) $v))
; Keep duplicate answers and every error if there are no successes.
(: f-duplicates (-> $t $t))
(= (f-duplicates $x) (superpose (42 (foo 1) (foo 1))))
!(collapse (f-duplicates e))
(: f-invalid (-> $t $t))
(= (f-invalid $x) (superpose (42 43)))
!(collapse (f-invalid e))
(: f-empty (-> $t $t))
(= (f-empty $x) (empty))
!(collapse (let $r (f-empty e) (add-atom &self ran)))
!(collapse (match &self ran ran))
; An inferred Atom accepts every answer after evaluation.
(: a-atom Atom)
!(collapse (f-computed a-atom))
; A written Expression range imposes no check.
(: f-unchecked (-> Expression Expression))
(= (f-unchecked $x) (+ 1 1))
!(collapse (f-unchecked e))
; The numeric alternative fails its check. It cannot suppress the error
; that the body itself returned alongside it.
(: f-errors (-> $t $t))
(= (f-errors $x) (superpose ((Error fail my-err) 2)))
!(collapse (f-errors e))
; A rejected result prevents the caller's write. The computation itself
; ran exactly once in HE-fixed. he-compat holds the entire body.
(: f-effect (-> $t $t))
(= (f-effect $x) (let $y (add-atom &self tick) (+ 1 1)))
!(collapse (let $r (f-effect e) (add-atom &self consumed)))
!(collapse (match &self tick tick))
!(collapse (match &self consumed consumed))
; A later computation must not erase the earlier error. With two
; equations, the first body also has to keep both of its alternatives.
(: f-later (-> $t $t))
(= (f-later $x) (superpose ((Error fail my-err) (+ 1 1))))
!(collapse (f-later e))
(: f-several (-> $t $t))
(= (f-several $x) (superpose ((+ 1 1) (Error fail my-err))))
(= (f-several $x) (+ 2 3))
!(collapse (f-several e))
