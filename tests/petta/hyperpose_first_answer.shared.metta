; The first answer of branches that run side by side.  One of them never ends,
; so whoever waits for all of them never answers.
(= (never) (never))
(= (first) (once (hyperpose ((never) found))))

; As the body of an equation, below a let, as an operand, below collapse, as
; a directive.
!(first)
!(let $x (once (hyperpose ((never) found))) (got $x))
!(pair (once (hyperpose ((never) found))) 1)
!(assertEqual (once (hyperpose ((never) found))) found)
!(collapse (once (hyperpose ((never) found))))
!(once (hyperpose ((never) found)))
; A branch without an answer is no first answer.
!(let $x (once (hyperpose ((never) (empty) found))) (got $x))
; The right twin: without once all answers are wanted, and all branches end.
!(let $xs (collapse (hyperpose (found (empty) found))) (got $xs))
