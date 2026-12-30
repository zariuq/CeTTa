; Verification of `langdef/basis/BindState.module` (`BindStateOf`, `WrongBindStateOf`):
; - Expression-level `(bind! &k (new-state v))` writes state & returns `True`.
; - `(new-state 3)` alone stays ordinary data.
; - Non-`(new-state ...)` second operands yield empty `()`.
; - Curried partial `((bind! &k) (new-state v))` works.
; - Invalid state name `(bind! 5 (new-state 1))` raises `type_error atom`.
; - Exchanged control + `basis:same-theory` + pass count guard.
!(import! &self "../../../langdef/basis/basis_select.metta")
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self system)

!(gslt:define &self (gslt:to-metta "tests/langdef/basis/BindStatePrograms.module" "BindStateLang" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/BindStatePrograms.module" "ExchangedBind" LNil))

!(bind! &bspass (new-state 0))
!(bind! &bs-cells (new-space))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (let $_ (change-state! &bspass (+ (get-state &bspass) 1))
         (println! (PASS $name)))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (check-alpha $name $got $expected)
   (if (=alpha $got $expected)
       (let $_ (change-state! &bspass (+ (get-state &bspass) 1))
         (println! (PASS $name)))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (is-diff? $res) (case $res (((Difference $_r $_d) True) ($_ False))))
(= (z-of $n) (if (== $n 0) ("zZero") (if (> $n 0) ("zPos" (d-of $n)) ("zNeg" (d-of (- 0 $n))))))
(= (d-of $n) (if (== $n 0) ("Zero") (let $r (% $n 2) (if (== $r 0) ("Even" (d-of (/ $n 2))) ("Odd" (d-of (/ (- $n 1) 2)))))))
(= (n-term $n) ("Lit" ("Int" (z-of $n))))
(= (sym $s) ("Lit" ("Symbol" $s)))
(= (tlist $xs) (if (== $xs ()) ("Nil") (let ($h $t) (decons-atom $xs) ("Cons" $h (tlist $t)))))
(= (expr $xs) ("Expr" (tlist $xs)))
(= (qargs $xs) (if (== $xs ()) ("Nil") (let ($h $t) (decons-atom $xs) ("Cons" ("Quote" $h) (qargs $t)))))
(= (op1 $o $a) (expr (("Lit" ($o)) $a)))
(= (op2 $o $a $b) (expr (("Lit" ($o)) $a $b)))
(= (run $t) (collapse (BindStateLang:value $t)))

(= (valid-name? $x)
   (case $x ((("Lit" ("Symbol" $_)) True) ($_ False))))
(= (bs-set $name $val)
   (if (valid-name? $name)
       (let* (($_1 (collapse (match &bs-cells (cell $name $old) (remove-atom &bs-cells (cell $name $old)))))
              ($_2 (add-atom &bs-cells (cell $name $val))))
         True)
       (empty)))
(= (bs-get $name)
   (if (valid-name? $name)
       (match &bs-cells (cell $name $v) $v)
       (empty)))

!(gslt:define &self
   (Beside 14
     (LCons "(= (BindStateLang:isNewStateSym $h) (if (== $h (\"Lit\" (\"Symbol\" \"new-state\"))) True (empty)))"
     (LCons "(= (ExchangedBind:isNewStateSym $h) (if (== $h (\"Lit\" (\"Symbol\" \"new-state\"))) True (empty)))"
     (LCons "(= (BindStateLang:stateChanged $k $v) (bs-set $k $v))"
     (LCons "(= (BindStateLang:stateRead $k) (bs-get $k))"
     (LCons "(= (ExchangedBind:stateChanged $k $v) (bs-set $k $v))"
     (LCons "(= (BindStateLang:unknown (\"Nil\")) $any)"
     (LCons "(= (BindStateLang:errSym (\"TagError\")) (\"Lit\" (\"Symbol\" \"Error\")))"
     (LCons "(= (BindStateLang:errSym (\"TagContext\")) (\"Lit\" (\"Symbol\" \"context\")))"
     (LCons "(= (BindStateLang:errSym (\"TagColon\")) (\"Lit\" (\"Symbol\" \":\")))"
     (LCons "(= (BindStateLang:errSym (\"TagSystem\")) (\"Lit\" (\"Symbol\" \"system\")))"
     (LCons "(= (BindStateLang:errSym (\"TagSlash\")) (\"Lit\" (\"Symbol\" \"/\")))"
     (LCons "(= (BindStateLang:errSym (\"TagTypeError\")) (\"Lit\" (\"Symbol\" \"type_error\")))"
     (LCons "(= (BindStateLang:errSym (\"TagAtom\")) (\"Lit\" (\"Symbol\" \"atom\")))"
     (LCons "(= (BindStateLang:errSym (\"TagNbSetval\")) (\"Lit\" (\"Symbol\" \"nb_setval\")))"
            LNil))))))))))))))))

!(let* (($_01 (check-eq new-state-is-data
                (run (expr ((sym "new-state") (op2 "Plus" (n-term 1) (n-term 2)))))
                ((expr ((sym "new-state") (n-term 3))))))
        ($_02 (check-eq bind-new-state-ok
                (run (op2 "BindOp" (sym "&a") (expr ((sym "new-state") (n-term 42)))))
                (("True"))))
        ($_03 (check-eq bind-read-back
                (run (op1 "GetState" (sym "&a")))
                ((n-term 42))))
        ($_04 (check-eq bind-non-state-empty
                (run (op2 "BindOp" (sym "&a") (n-term 99)))
                ()))
        ($_05 (check-eq bind-curried
                (run (expr ((expr (("Lit" ("BindOp")) (sym "&b"))) (expr ((sym "new-state") (n-term 7))))))
                (("True"))))
        ($_06 (check-eq bind-curried-read
                (run (op1 "GetState" (sym "&b")))
                ((n-term 7))))
        ($_07 (check-eq bind-bad-name-no-call
                (run (op2 "BindOp" (n-term 5) (expr ((sym "new-state") (n-term 1)))))
                ()))
        ($_08 (check-alpha bind-bad-name-wrong
                (collapse (BindStateLang:wrong ("Lit" ("BindOp")) (qargs ((n-term 5) (expr ((sym "new-state") (n-term 1)))))))
                ((expr ((sym "Error")
                        (expr ((sym "type_error") (sym "atom") (n-term 5)))
                        (expr ((sym "context")
                               (expr ((sym ":") (sym "system") (expr ((sym "/") (sym "nb_setval") (n-term 2)))))
                               $u)))))))
        ($ref (gslt:read-theory-in "tests/langdef/basis/BindStatePrograms.module" "BindStateLang" LNil))
        ($ex  (gslt:read-theory-in "tests/langdef/basis/BindStatePrograms.module" "ExchangedBind" LNil))
        ($_09 (check-eq exchanged-bind-false
                (collapse (ExchangedBind:value (op2 "BindOp" (sym "&x") (expr ((sym "new-state") (n-term 1))))))
                (("False"))))
        ($_10 (check-eq same-bs-self (basis:same-theory $ref $ref ("call")) True))
        ($_11 (check-eq same-bs-rejects-exchanged (is-diff? (basis:same-theory $ex $ref ("call"))) True)))
   (println! (PART_1_BIND_STATE_OK)))

!(check-eq total-bs-pass-count (get-state &bspass) 11)
!(println! (BIND_STATE_PASSED))
