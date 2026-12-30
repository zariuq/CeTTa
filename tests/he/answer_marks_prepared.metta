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

; A comparison may arrive through a Boolean operation, a fresh local
; or a chain of helpers that return an argument. Follow the actual
; position even when the helpers reuse the same parameter spelling.
(= (receive $x $y) $y)
(= (send $y) (receive False $y))
(= (inside $x)
   (let $test (not (or (< $x 2) (> $x 5)))
       (if (send $test) (In $x) (Out $x))))
(= (range-tag $x) (if (and (>= $x 2) (<= $x 5)) inside outside))
(= (smaller $n $a) (if (send (<= $n 0)) $a (smaller (- $n 1) (+ $a 1))))
!(inside 2)
!(inside 6)
!(smaller 100 7)
!(range-tag 4)
!(range-tag 8)
!(range-tag unknown)

; A held answer keeps its marks across an edit. A new call sees the
; new definition. A matching variable or second definition adds an answer.
(= (at-key k0) (stored 0))
(= (at-key k1) (stored 1))
(= (at-key k2) (stored 2))
(= (at-key k3) (stored 3))
(= (at-key k4) (stored 4))
(= (at-key (pair k5 6)) (outer (stored 5)))
!(at-key k2)
!(at-key (pair k5 6))
!(let $before (at-key k2) (let $_ (add-atom &self (= (stored 2) live)) (both $before (at-key k2))))
!(remove-atom &self (= (stored 2) live))
!(at-key k2)
!(add-atom &self (= (at-key k2) (stored 22)))
!(let $bag (collapse (at-key k2)) (sort-atom $bag))
!(remove-atom &self (= (at-key k2) (stored 2)))
!(at-key k2)
!(add-atom &self (= (at-key $which) (more $which)))
!(let $bag (collapse (at-key k2)) (sort-atom $bag))
!(collapse (at-key missing))

; Only the matching right side runs. It can write even though the
; other rules of this function all return plain data.
(= (store 0) zero)
(= (store 1) one)
(= (store 2) two)
(= (store 3) three)
(= (store 4) four)
(= (store 5) (let $_ (add-atom &self (event wrote)) five))
!(store 0)
!(store 5)
!(collapse (match &self (event $x) $x))

; Even a matching pattern can have a computed argument or a typed key.
(= (take-key 0) zero)
(= (take-key 1) one)
(= (take-key 2) two)
(= (take-key 3) three)
(= (take-key 4) four)
(= (take-key key) literal)
(= key 3)
!(take-key key)
!(take-key (+ 2 2))
(: take-key (-> Number Symbol))
!(take-key 2)

; A path through a pattern proposes one candidate. The matcher still
; enforces repeated variables and substitutes the selected field.
(= (lookup-pair (pair 0 $x) $x) (found 0 $x))
(= (lookup-pair (pair 1 $x) $x) (found 1 $x))
(= (lookup-pair (pair 2 $x) $x) (found 2 $x))
(= (lookup-pair (pair 3 $x) $x) (found 3 $x))
(= (lookup-pair (pair 4 $x) $x) (found 4 $x))
!(lookup-pair (pair 2 leaf) leaf)
!(collapse (lookup-pair (pair 2 leaf) leaf))
!(reify (lookup-pair (pair 3 leaf) leaf))
!(lookup-pair (pair 2 leaf) other)
!(collapse (lookup-pair (pair 2 leaf) other))
!(add-atom &self (= (lookup-pair (pair 2 leaf) leaf) another))
; No ordered policy was requested. Compare both occurrences of the bag.
!(let $bag (collapse (lookup-pair (pair 2 leaf) leaf)) (sort-atom $bag))

; Duplicate occurrences, a miss and an effect among inert results.
; A failed direct collection must publish nothing before the usual call.
(= (copies a) (one a))
(= (copies b) (one b))
(= (copies c) (one c))
(= (copies d) (one d))
(= (copies e) (one e))
(= (copies e) (one e))
!(collapse (copies e))
!(collapse (copies f))
!(let $held (collapse (copies f)) (let $_ (add-atom &self (= (copies f) found)) ($held (copies f))))
!(add-atom &self (= (copies e) (let $_ (add-atom &self (copy-event visited)) (more e))))
!(let $bag (collapse (copies e)) (sort-atom $bag))
!(collapse (match &self (copy-event $x) $x))
; More answers than fit the inline collection must all be delivered.
(= (visits p) red)
(= (visits p) red)
(= (visits p) red)
(= (visits p) red)
(= (visits p) red)
(= (visits p) red)
(= (visits p) red)
(= (visits p) red)
(= (visits p) red)
!(let $hits (collapse (visits p)) (size-atom $hits))

; A raw operand is still syntax. Replacing a comparison by an arbitrary
; scalar must leave the ordinary type diagnostic intact.
(= (test-value $x) (if (send $x) yes no))
!(test-value True)
!(test-value False)
!(test-value 1)
