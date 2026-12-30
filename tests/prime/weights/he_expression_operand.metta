; HE Expression-typed operands inside weight:read keep HE interpret semantics
; rather than eagerly evaluating the Expression argument under PeTTa plans,
; and car-atom / cdr-atom re-interpret their projected element on the weighted
; agenda just like plain HE.
(=w (rate $x) $x 2)
(=w (double $x) (+ $x $x) 3)
(: head-of (-> Expression %Undefined%))
(= (head-of $e) (car-atom $e))

; Positive: Expression-typed builtins and user functions hold their operand
; unevaluated under weight:read, matching plain HE evaluation.
!(car-atom (+ 1 2))
!(weight:read (algebra 0 1 + *) (car-atom (+ 1 2)))
!(car-atom (collapse (superpose ((rate 3) (double 4)))))
!(weight:read (algebra 0 1 + *) (car-atom (collapse (superpose ((rate 3) (double 4))))))
!(head-of (collapse (superpose ((rate 3) (double 4)))))
!(weight:read (algebra 0 1 + *) (head-of (collapse (superpose ((rate 3) (double 4))))))
!(get-metatype (+ 1 2))
!(weight:read (algebra 0 1 + *) (get-metatype (+ 1 2)))

; Projected weighted expressions re-evaluate on the weighted agenda.
!(car-atom ((rate 3) 8))
!(weight:read (algebra 0 1 + *) (car-atom ((rate 3) 8)))
!(cdr-atom (collapse (superpose ((rate 3) (double 4)))))
!(weight:read (algebra 0 1 + *) (cdr-atom (collapse (superpose ((rate 3) (double 4))))))

; Error expressions remain expressions when passed to car-atom.
!(car-atom (Error foo bar))
!(weight:read (algebra 0 1 + *) (car-atom (Error foo bar)))

; Control: ordinary evaluated operands and let-bound collections still evaluate
; and carry weights under weight:read.
!(weight:read (algebra 0 1 + *) (let $x (collapse (superpose ((rate 3) (double 4)))) (car-atom $x)))
!(weight:read (algebra 0 1 + *) (+ (rate 1) 2))
!(weight:read (algebra 0 1 + *) (superpose ((rate 3) (double 4))))

; Negative / boundary: empty and bad-type operands report HE errors matching plain HE.
!(case (weight:read (algebra 0 1 + *) (car-atom 5))
   (((Error (car-atom 5) (BadArgType 1 Expression Number)) bad-arg-type-ok)
    ($other $other)))
!(case (weight:read (algebra 0 1 + *) (car-atom ()))
   (((Error (car-atom ()) "car-atom expects a non-empty expression as an argument") empty-expr-ok)
    ($other $other)))
