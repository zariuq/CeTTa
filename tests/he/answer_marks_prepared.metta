; The prepared machine runs a call where HE's marks of its answers are
; decided.  HE's instructions and macro calls are read as the machine
; compiles them and as HE's instruction machine runs them.  A form the
; machine computes otherwise than HE keeps its canonical entry, which
; answers as HE does.

; A function's body.  A chain over one evaluation step continues in the
; returns of a function that step runs, and what the body returns is
; evaluated where the call answers.  A unify the syntax does not decide
; tests the operand that holds a value.
(= (add-ten $x) (function (return (+ $x 10))))
(= (via $x) (function (chain (eval (add-ten $x)) $r (return (pair $r $x)))))
(= (inc2 $x) (function (chain (eval (+ $x 1)) $y (chain (eval (+ $y 1)) $z (return $z)))))
(= (sign $x) (function (unify $x (s $k) (return (prev $k)) (return zero))))
!(via 5)
!(inc2 5)
!(sign (s 3))
!(sign (z))

; A macro call is its expansion: an argument of a %Undefined% parameter is
; evaluated, and an argument of an Expression parameter is taken as written.
(: arms (-> %Undefined% Expression %Undefined%))
(= (arms $atom $cases)
  (chain (decons-atom $cases) $ht
    (unify ($first $rest) $ht
      (unify ($pattern $template) $first
        (unify $atom $pattern $template (arms $atom $rest))
        (Error (arms $atom $cases) "pairs expected"))
      Empty)))
(= (tally $n $acc)
   (if (== $n 0) $acc (tally (- $n 1) (+ $acc (arms (% $n 3) ((0 1) (1 10) ($_ 100)))))))
!(tally 30 0)

; An application whose head a variable holds is data where that value is.
; A variable given to an Expression parameter holds an expression, and the
; head decons-atom takes from a value is a value.
(: my-car (-> Expression %Undefined%))
(= (my-car $atom)
  (chain (decons-atom $atom) $ht (unify ($head $_) $ht
    $head
    (Error (my-car $atom) "car-atom expects a non-empty expression as an argument") )))
(= (first-of $l) (my-car $l))
(= (mark $n) ($n (s $n)))
(= (sum-heads $n $acc)
   (if (== $n 0) $acc (sum-heads (- $n 1) (+ $acc (first-of ($n 0))))))
!(mark 3)
!(sum-heads 20 0)

; A definition whose range is Atom answers syntax, which a callee whose
; range is not Atom evaluates.
(: both-syntax (-> Atom Atom))
(= (both-syntax $x) (function (return (pair $x $x))))
(= (both $n) (id (both-syntax (+ $n 1))))
!(both 4)

; Controls.  A function a function's body runs returns to that body, which
; HE answers with NoReturn.
(= (nested-fn) (function (function (return 5))))
!(case (nested-fn) (((Error $call $why) $why) ($v (value $v))))
; Empty evaluated has no value, nor has an application with an Empty field.
(= (none) Empty)
(= (empty-field) (got Empty))
(= (empty-step) (function (chain (eval (none)) $x (return (got $x)))))
!(collapse (empty-field))
!(collapse (empty-step))
; The tail decons-atom answers is a new expression, which HE evaluates
; where the definition answers it.
(= (foo $x) 100)
(: my-cdr (-> Expression Expression))
(= (my-cdr $atom)
  (chain (decons-atom $atom) $ht (unify ($_ $tail) $ht
    $tail
    (Error (my-cdr $atom) "cdr-atom expects a non-empty expression as an argument") )))
!(my-cdr (1 foo 3))
; eval is one evaluation step, whose answer HE does not evaluate again.
(= (late $n) (+ $n 1))
(= (one-step) (eval (late 5)))
!(one-step)
