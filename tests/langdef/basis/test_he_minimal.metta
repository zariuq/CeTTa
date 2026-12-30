; Verification of `langdef/basis/HEMinimal.module` (`HEMinimalOf`) joined
; cleanly alongside `HEWordsAllOf` and `HETypesAllOf`:
; - `function` + `return` (unevaluated inside `function`, ordinary expression
;   outside `function`, `(let $r (return (+ 1 2)) (function $r))` -> `3`).
; - `NoReturn` on non-return value (`(+ 1 2)`, `(if ...)`, `(superpose ...)`),
;   on empty `minEval`, and `NotReducible` preservation on `(function (return NotReducible))`.
; - Native higher-order `chain` binder (`binding:scope` / `idx`): sequential
;   chaining, destination shadowing in nested `chain` and nested `function`,
;   simultaneous substitution, top-level `chain` over `superpose` and `empty`.
; - Single-step minimal `eval`: `(eval (+ 1 2))` -> `3`, `(eval (+ (+ 1 2) 3))`
;   -> `NotReducible`, `(eval (unknown 7))` -> `NotReducible`, `(eval 5)` ->
;   `NotReducible`, `(eval (empty))` -> `Empty`, `(eval (superpose ()))` ->
;   `Empty`, `(eval (superpose (1 2)))` -> `1`/`2`, `(eval (pick))` -> `A`/`B`,
;   `(eval (freeze 7))` -> `NotReducible`.
; - Minimal `unify` (leaving chosen branch unevaluated!), `cons-atom`, and
;   `decons-atom` (valid + `HEMsgDeconsExpect` error).
; - Exchanged control (`ExchangedHEMinimal`), `basis:same-theory` separation,
;   and explicit pass-count guard.
!(import! &self "../../../langdef/basis/basis_select.metta")
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self system)

!(gslt:define &self (gslt:to-metta "tests/langdef/basis/HEMinimalPrograms.module" "HEMinimalLang" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/HEMinimalPrograms.module" "ExchangedHEMinimal" LNil))

!(bind! &hmpass (new-state 0))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (let $_ (change-state! &hmpass (+ (get-state &hmpass) 1))
         (println! (PASS $name)))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (is-diff? $res)
   (case $res
     (((Difference $_r $_d) True)
      ($_ False))))

(= (z-of $n)
   (if (== $n 0) ("zZero")
       (if (> $n 0) ("zPos" (d-of $n)) ("zNeg" (d-of (- 0 $n))))))
(= (d-of $n)
   (if (== $n 0) ("Zero")
       (let $r (% $n 2) (if (== $r 0) ("Even" (d-of (/ $n 2))) ("Odd" (d-of (/ (- $n 1) 2)))))))
(= (n-term $n) ("Lit" ("Int" (z-of $n))))
(= (sym $s) ("Lit" ("Symbol" $s)))
(= (tlist $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs) ("Cons" $h (tlist $t)))))
(= (expr $xs) ("Expr" (tlist $xs)))
(= (op1 $o $a) (expr (("Lit" ($o)) $a)))
(= (op2 $o $a $b) (expr (("Lit" ($o)) $a $b)))
(= (ret $u) (expr ((sym "return") $u)))
(= (fn $b) ("MinFunction" $b))
(= (run $t) (collapse (HEMinimalLang:value $t)))

; Open host answers for `HEErrorsBaseOf`, `HETypes`, `HESpacesAndOutsideOf`, `HEMinimalOf`.
!(gslt:define &self
   (MeTTa 23
     (LCons "(= (HEMinimalLang:heErrSym (\"HEError\"))          (\"Lit\" (\"Symbol\" \"Error\")))"
     (LCons "(= (HEMinimalLang:heErrSym (\"HEBadArgType\"))     (\"Lit\" (\"Symbol\" \"BadArgType\")))"
     (LCons "(= (HEMinimalLang:heErrSym (\"HEIncorrectArity\")) (\"Lit\" (\"Symbol\" \"IncorrectNumberOfArguments\")))"
     (LCons "(= (HEMinimalLang:heErrSym (\"HEDivByZero\"))      (\"Lit\" (\"Symbol\" \"DivisionByZero\")))"
     (LCons "(= (HEMinimalLang:heErrSym (\"HENumberTy\"))       (\"Lit\" (\"Symbol\" \"Number\")))"
     (LCons "(= (HEMinimalLang:heErrSym (\"HEBoolTy\"))         (\"Lit\" (\"Symbol\" \"Bool\")))"
     (LCons "(= (HEMinimalLang:heErrSym (\"HEStringTy\"))       (\"Lit\" (\"Symbol\" \"String\")))"
     (LCons "(= (HEMinimalLang:heErrSym (\"HEExprTy\"))         (\"Lit\" (\"Symbol\" \"Expression\")))"
     (LCons "(= (HEMinimalLang:heErrSym (\"HEAtomTy\"))         (\"Lit\" (\"Symbol\" \"Atom\")))"
     (LCons "(= (HEMinimalLang:heErrSym (\"HEUndefTy\"))        (\"Lit\" (\"Symbol\" \"%Undefined%\")))"
     (LCons "(= (HEMinimalLang:heErrSym (\"HEArrowSym\"))       (\"Lit\" (\"Symbol\" \"->\")))"
     (LCons "(= (HEMinimalLang:heErrSym (\"HEGroundedMT\"))     (\"Lit\" (\"Symbol\" \"Grounded\")))"
     (LCons "(= (HEMinimalLang:heErrSym (\"HESymbolMT\"))       (\"Lit\" (\"Symbol\" \"Symbol\")))"
     (LCons "(= (HEMinimalLang:heErrSym (\"HEExprMT\"))         (\"Lit\" (\"Symbol\" \"Expression\")))"
     (LCons "(= (HEMinimalLang:heErrSym (\"HEVarMT\"))          (\"Lit\" (\"Symbol\" \"Variable\")))"
     (LCons "(= (HEMinimalLang:heIsVar $x) (if (is-var $x) True (empty)))"
     (LCons "(= (HEMinimalLang:heErrWithTerm (\"HEMsgDeconsExpect\") $t) (\"Lit\" (\"Str\" \"expected-decons\")))"
     (LCons "(= (HEMinimalLang:heErrWithTerm (\"HEMsgConsExpect\") $t)   (\"Lit\" (\"Str\" \"expected-cons\")))"
     (LCons "(= (HEMinimalLang:heMinSym (\"HENoReturn\"))     (\"Lit\" (\"Symbol\" \"NoReturn\")))"
     (LCons "(= (HEMinimalLang:heMinSym (\"HENotReducible\")) (\"Lit\" (\"Symbol\" \"NotReducible\")))"
     (LCons "(= (HEMinimalLang:heMinSym (\"HEEmptySym\"))     (\"Lit\" (\"Symbol\" \"Empty\")))"
     (LCons "(= (HEMinimalLang:heMinSym (\"HEReturnSym\"))    (\"Lit\" (\"Symbol\" \"return\")))"
     (LCons "(= (HEMinimalLang:heMinSym (\"HEFunctionSym\"))  (\"Lit\" (\"Symbol\" \"function\")))"
            LNil)))))))))))))))))))))))))

; ---- Part 1: `function` & `return` inside vs outside `function` -------------
!(let* (($_01 (check-eq fn-ret-7        (run (fn (ret (n-term 7)))) ((n-term 7))))
        ($_02 (check-eq fn-ret-uneval   (run (fn (ret (op2 "Plus" (n-term 1) (n-term 2)))))
                                        ((op2 "Plus" (n-term 1) (n-term 2)))))
        ($_03 (check-eq ret-outside     (run (ret (op2 "Plus" (n-term 1) (n-term 2))))
                                        ((ret (n-term 3)))))
        ($_04 (check-eq let-ret-fn      (run ("Bind" (ret (op2 "Plus" (n-term 1) (n-term 2)))
                                              (binding:scope (fn (idx 0)))))
                                        ((n-term 3))))
        ($_05 (check-eq fn-noreturn-add (run (fn (op2 "Plus" (n-term 1) (n-term 2))))
                                        ((expr ((sym "Error")
                                                (expr ((sym "function") (op2 "Plus" (n-term 1) (n-term 2))))
                                                (sym "NoReturn"))))))
        ($_06 (check-eq fn-noreturn-emp (run (fn ("Empty")))
                                        ((expr ((sym "Error")
                                                (expr ((sym "function") ("Empty")))
                                                (sym "NoReturn"))))))
        ($_07 (check-eq fn-ret-notred   (run (fn (ret (sym "NotReducible"))))
                                        ((expr ((sym "function") (ret (sym "NotReducible"))))))))
   (println! (PART_1_FUNCTION_AND_RETURN_OK)))

; ---- Part 2: Native HO `chain` & `eval` single-step semantics ---------------
!(let* (($_01 (check-eq chain-eval-add
                (run (fn ("MinChain" ("MinEval" (op2 "Plus" (n-term 1) (n-term 2)))
                           (binding:scope (ret (op2 "Plus" (idx 0) (n-term 1)))))))
                ((op2 "Plus" (n-term 3) (n-term 1)))))
        ($_02 (check-eq chain-eval-two
                (run (fn ("MinChain" ("MinEval" (op2 "Plus" (n-term 1) (n-term 2)))
                           (binding:scope
                             ("MinChain" ("MinEval" (op2 "Plus" (idx 0) (n-term 10)))
                               (binding:scope (ret (expr ((sym "pair") (idx 1) (idx 0))))))))))
                ((expr ((sym "pair") (n-term 3) (n-term 13))))))
        ($_03 (check-eq chain-eval-nested-notred
                (run (fn ("MinChain" ("MinEval" (op2 "Plus" (op2 "Plus" (n-term 1) (n-term 2)) (n-term 3)))
                           (binding:scope (ret (expr ((sym "raw") (idx 0))))))))
                ((expr ((sym "raw") (sym "NotReducible"))))))
        ($_04 (check-eq chain-eval-unknown
                (run (fn ("MinChain" ("MinEval" (expr ((sym "unknown") (n-term 7))))
                           (binding:scope (ret (expr ((sym "raw") (idx 0))))))))
                ((expr ((sym "raw") (sym "NotReducible"))))))
        ($_05 (check-eq chain-eval-int
                (run (fn ("MinChain" ("MinEval" (n-term 5))
                           (binding:scope (ret (expr ((sym "raw") (idx 0))))))))
                ((expr ((sym "raw") (sym "NotReducible"))))))
        ($_06 (check-eq chain-eval-empty
                (run (fn ("MinChain" ("MinEval" ("Empty"))
                           (binding:scope (ret (expr ((sym "raw") (idx 0))))))))
                ((expr ((sym "raw") (sym "Empty"))))))
        ($_07 (check-eq chain-eval-sup-empty
                (run (fn ("MinChain" ("MinEval" ("Superpose" ("Nil")))
                           (binding:scope (ret (expr ((sym "raw") (idx 0))))))))
                ((expr ((sym "raw") (sym "Empty"))))))
        ($_08 (check-eq chain-eval-sup
                (run (fn ("MinChain" ("MinEval" ("Superpose" (tlist ((n-term 1) (n-term 2)))))
                           (binding:scope (ret (expr ((sym "raw") (idx 0))))))))
                ((expr ((sym "raw") (n-term 1))) (expr ((sym "raw") (n-term 2))))))
        ($_09 (check-eq chain-eval-pick
                (run (fn ("MinChain" ("MinEval" (expr (("Lit" ("PickFn")))))
                           (binding:scope (ret (expr ((sym "raw") (idx 0))))))))
                ((expr ((sym "raw") ("Lit" ("PickAVal")))) (expr ((sym "raw") ("Lit" ("PickBVal")))))))
        ($_10 (check-eq chain-eval-freeze
                (run (fn ("MinChain" ("MinEval" (op1 "FreezeFn" (n-term 7)))
                           (binding:scope (ret (expr ((sym "raw") (idx 0))))))))
                ((expr ((sym "raw") (sym "NotReducible"))))))
        ($_11 (check-eq chain-passive-sup
                (run (fn ("MinChain" ("Superpose" (tlist ((n-term 1) (n-term 2))))
                           (binding:scope (ret (idx 0))))))
                (("Superpose" (tlist ((n-term 1) (n-term 2)))))))
        ($_12 (check-eq top-chain-sup
                (run ("MinChain" ("Superpose" (tlist ((n-term 1) (n-term 2))))
                       (binding:scope (op2 "Plus" (idx 0) (n-term 10)))))
                ((n-term 11) (n-term 12))))
        ($_13 (check-eq top-chain-empty
                (run ("MinChain" ("Empty") (binding:scope (expr ((sym "got") (idx 0))))))
                ()))
        ($_14 (check-eq top-eval-add
                (run ("MinEval" (op2 "Plus" (n-term 1) (n-term 2))))
                ((n-term 3)))))
   (println! (PART_2_CHAIN_AND_EVAL_OK)))

; ---- Part 3: Native HO shadowing, minimal `unify`, `cons-atom`, `decons-atom` ----
!(let* (($_01 (check-eq min-unify-uneval
                (run (fn ("MinChain"
                           ("UnifyForm" (sym "a") ("Is" (sym "a"))
                             ("Now" (op2 "Plus" (n-term 1) (n-term 2)))
                             (sym "nope"))
                           (binding:scope (ret (expr ((sym "raw") (idx 0))))))))
                ((expr ((sym "raw") (op2 "Plus" (n-term 1) (n-term 2)))))))
        ($_02 (check-eq min-unify-bind
                (run (fn ("MinChain"
                           ("UnifyForm" (expr ((sym "a") (sym "b")))
                             ("Parts" ("MorePatterns" ("Is" (sym "a")) ("MorePatterns" ("New") ("NoPatterns"))))
                             ("With" (binding:scope ("Now" (idx 0))))
                             (sym "nope"))
                           (binding:scope (ret (expr ((sym "got") (idx 0))))))))
                ((expr ((sym "got") (sym "b"))))))
        ($_03 (check-eq min-unify-miss
                (run (fn ("MinChain"
                           ("UnifyForm" (sym "a") ("Is" (sym "b"))
                             ("Now" (sym "yes"))
                             (sym "no"))
                           (binding:scope (ret (idx 0))))))
                ((sym "no"))))
        ($_04 (check-eq ho-nested-fn-shadow
                (run (fn ("MinChain"
                           ("UnifyForm" (sym "A") ("Is" (sym "A")) ("Now" (sym "A")) (sym "refused"))
                           (binding:scope
                             ("MinChain"
                               (fn ("MinChain"
                                     ("UnifyForm" (sym "C") ("Is" (sym "C")) ("Now" (sym "D")) (sym "refused"))
                                     (binding:scope (ret (idx 0)))))
                               (binding:scope (ret (expr ((sym "pair") (idx 0) (idx 1))))))))))
                ((expr ((sym "pair") (sym "D") (sym "A"))))))
        ($_05 (check-eq min-cons-uneval
                (run (fn ("MinChain"
                           (op2 "ConsAtom" (op2 "Plus" (n-term 1) (n-term 2)) (expr ((sym "b") (sym "c"))))
                           (binding:scope (ret (idx 0))))))
                ((expr ((op2 "Plus" (n-term 1) (n-term 2)) (sym "b") (sym "c"))))))
        ($_06 (check-eq min-decons-uneval
                (run (fn ("MinChain"
                           (op1 "DeconsAtom" (expr ((op2 "Plus" (n-term 1) (n-term 2)) (sym "b") (sym "c"))))
                           (binding:scope (ret (idx 0))))))
                ((expr ((op2 "Plus" (n-term 1) (n-term 2)) (expr ((sym "b") (sym "c"))))))))
        ($_07 (check-eq min-decons-empty-err
                (run (fn ("MinChain"
                           (op1 "DeconsAtom" (expr ()))
                           (binding:scope (ret (expr ((sym "raw") (idx 0))))))))
                ((expr ((sym "raw")
                        (expr ((sym "Error")
                               (op1 "DeconsAtom" (expr ()))
                               ("Lit" ("Str" "expected-decons"))))))))))
   (println! (PART_3_SHADOW_UNIFY_CONS_DECONS_OK)))

; ---- Part 4: Exchanged control, `basis:same-theory`, and count guard --------
!(let* (($ref (gslt:read-theory-in "tests/langdef/basis/HEMinimalPrograms.module" "HEMinimalLang" LNil))
        ($ex  (gslt:read-theory-in "tests/langdef/basis/HEMinimalPrograms.module" "ExchangedHEMinimal" LNil))
        ($_01 (check-eq exchanged-fn (collapse (ExchangedHEMinimal:value (fn (ret (n-term 7))))) ((expr ()))))
        ($_02 (check-eq same-hm-self (basis:same-theory $ref $ref ("value")) True))
        ($_03 (check-eq same-hm-rejects-exchanged (is-diff? (basis:same-theory $ex $ref ("value"))) True))
        ; Guard: 7 + 14 + 7 + 3 = 31 checks!
        ($_04 (check-eq total-hm-pass-count (get-state &hmpass) 31)))
   (println! (PART_4_EXCHANGED_AND_COUNT_OK)))

!(println! (HE_MINIMAL_PASSED))
