; The same beta rule with two orders for App. Its field names come from
; the shared binding signature. The lambda body is a contextual unknown.
(= (App (lam (ctx $body (idx 0))) $x) (ctx $body $x))
(= (choices) (amb red blue))

; Visit only the function. The second operand is available as syntax.
!(add-atom &self (: (Strategy App) (seq function)))
!(App (lam Ok) (empty))
!(let (Pair $p $q) (App (lam (Pair (idx 0) (idx 0))) (choices))
   (Pair (run $p) (run $q)))

; Visit both operands. Every occurrence of the argument shares a value.
!(remove-atom &self (: (Strategy App) (seq function)))
!(add-atom &self (: (Strategy App) (seq function argument)))
!(count (reify (App (lam Ok) (empty))))
!(let (Pair $p $q) (App (lam (Pair (idx 0) (idx 0))) (choices))
   (Pair (run $p) (run $q)))

; delay also shares a result, and postpones the choice until the first force.
!(delay $cell (choices) (Pair (run (force $cell)) (run (force $cell))))
