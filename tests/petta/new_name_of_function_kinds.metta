; A function whose name a text brings at run time, in spaces that keep their
; atoms in other ways, learnt from a transform, and learnt in a step that
; runs beside others.
;
; The new names of this file stand inside strings only: the reader numbers
; every other name of a file before the first form runs.
(= (learn $space $text) (let $rule (sread $text) (add-atom $space $rule)))
(= (forget $space $text) (let $rule (sread $text) (remove-atom $space $rule)))
(= (ask $space $text) (let $call (sread $text) (collapse (evalc $call $space))))

; A set keeps an equal rule once, and what is taken from it is gone.
!(bind! &set (new-space set))
!(learn &set "(= (in-set $x) (one $x))")
!(learn &set "(= (in-set $x) (one $x))")
!(learn &set "(= (in-set $x) (two $x))")
!(ask &set "(in-set 1)")
!(length (collapse (get-atoms &set)))
!(forget &set "(= (in-set $x) (one $x))")
!(ask &set "(in-set 1)")

; A queue keeps them in their order.
!(bind! &queue (new-space queue))
!(learn &queue "(= (in-queue $x) (one $x))")
!(learn &queue "(= (in-queue $x) (two $x))")
!(ask &queue "(in-queue 1)")
!(forget &queue "(= (in-queue $x) (one $x))")
!(ask &queue "(in-queue 1)")

; A transform makes the rule out of a text it takes.
!(bind! &letters (new-space))
!(add-atom &letters (letter "(= (by-letter $x) (read $x))"))
!(transform &letters (, (take (letter $text)) (let $rule (sread $text))) $rule &self)
!(ask &self "(by-letter 1)")

; Transactions beside each other, each with a function of its own.
!(msort (collapse (hyperpose
    ((transaction (let $ok (learn &self "(= (step-a $x) (a $x))") (ask &self "(step-a 1)")))
     (transaction (let $ok (learn &self "(= (step-b $x) (b $x))") (ask &self "(step-b 1)")))
     (transaction (let $ok (learn &self "(= (step-c $x) (c $x))") (ask &self "(step-c 1)")))))))
!(ask &self "((step-a 2) (step-b 2) (step-c 2))")
