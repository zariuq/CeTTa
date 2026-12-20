; Equation names cannot change a dialect-owned operation's interpretation
; merely because the call enters through a compiled producer.
(= (length $items) 77)
(= (last $items) 88)
(= (id $value) 99)
!(length (a b b))
!(let $items (a b b) (length $items))
!(last (a b b))
!(let $items (a b b) (last $items))
!(id token)
!(let $value token (id $value))

; Ordinary definitions, including their duplicate answers, stay relational.
(= (dispatch-count $items) (size-atom $items))
!(dispatch-count (a b b))
(= (dispatch-pick $items) same)
(= (dispatch-pick $items) same)
!(collapse (dispatch-pick (a b b)))

; Eight equations use the general selector. Adding a different head leaves
; its answers unchanged. Adding clauses for this head must admit new calls.
(= (dispatch-arity AppF 0) 0)
(= (dispatch-arity AppF 1) 0)
(= (dispatch-arity PiF  0) 0)
(= (dispatch-arity PiF  1) 1)
(= (dispatch-arity LamF 0) 0)
(= (dispatch-arity LamF 1) 1)
(= (dispatch-arity ArgsF 0) 0)
(= (dispatch-arity CasesF 0) 0)
(= (dispatch-sum $head)
    (let $b0 (dispatch-arity $head 0)
      (let $b1 (dispatch-arity $head 1)
        (+ $b0 $b1))))
!(dispatch-sum LamF)
(= (dispatch-unrelated) ok)
!(dispatch-sum LamF)
(= (dispatch-arity Other 0) 17)
(= (dispatch-arity Other 1) 2)
!(dispatch-sum Other)
