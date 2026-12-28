; Needs --profile extended: there an operation of PeTTa and a program's
; equations of the same name answer together, the operation first.  The
; equations also answer where the operation has no answer.
(= (decons $x) (own $x))
(= (implies $a $b) (own $a $b))
(= (reverse $x) (own $x))
(= (first $x) (own $x))

; Both answer.
!(collapse (decons (1 2)))
!(collapse (implies true false))
!(collapse (reverse (1 2)))
!(collapse (first (1 2)))

; What is no list has no parts, and what is no truth value implies nothing:
; the equations alone answer.
!(collapse (decons 1))
!(collapse (decons ()))
!(collapse (implies 1 2))
!(collapse (first 1))

; So it is wherever the call stands: in a body, behind a computed operand, and
; with the name in a variable.
(= (in-a-body $x) (seen (decons $x)))
!(collapse (in-a-body 1))
!(collapse (let $y (id 1) (decons $y)))
!(collapse (let $f implies ($f 1 2)))
!(collapse (map-atom (1 2) decons))

; With fewer operands the call is a partial application of the name.
!(implies true)
!(collapse ((implies true) false))

; Each arity of the space constructor contributes one space before the
; program's answer. Naming an actual set publishes it exactly once.
(= (new-space) (custom-zero))
(= (new-space $x) (custom-one $x))
(= (new-space $x $y) (custom-two $x $y))
(= (new-space $x $y $z) (custom-three $x $y $z))
!(collapse (let $r (new-space) (if (is-space $r) SPACE $r)))
!(collapse (let $r (new-space set) (if (is-space $r) SPACE $r)))
!(collapse (let $r (new-space map replace) (if (is-space $r) SPACE $r)))
!(collapse (let $r (new-space map refuse strict) (if (is-space $r) SPACE $r)))
!(collapse (let $f new-space (let $r ($f stack) (if (is-space $r) SPACE $r))))
!(collapse (bind! &s (new-space set)))
!(add-atom &s (k 1))
!(add-atom &s (k 1))
!(collapse (match &s (k $v) $v))
!(collapse (let $literal (quote (new-space set)) (bind! &held $literal)))

; Transaction scope, alias retention, inert authored names, and diagnostics
; must hold even when equations exist beside new-space.
!(transaction
  (let $_ (collapse (bind! &tx (new-space set)))
    (let $_ (add-atom &tx (k 1))
      (let $_ (add-atom &tx (k 1))
        (collapse (match &tx (k $v) $v))))))
!(collapse (match &tx (k $v) $v))
!(bind! &alias (new-space))
!(add-atom &alias (key 5))
!(bind! &old (new-state &alias))
!(in-txn (transaction
  (let $_ (collapse (bind! &alias (new-space)))
    (let $_ (add-atom &alias (key 6))
      (collapse (match &alias (key $x) $x))))))
!(out-alias (collapse (match &alias (key $x) $x)))
!(out-old (collapse (match (get-state &old) (key $x) $x)))
!(bind! &inert-fence (new-state 0))
!(collapse (bind! (let $_ (change-state! &inert-fence 1) &dyn) (new-space set)))
!(get-state &inert-fence)
!(collapse (bind! &bad (new-space invalid-kind)))
