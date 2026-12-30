; Verification of `langdef/basis/HETypes.module` (`HECheckedCallsOf` and
; `HETypedHeadsOf`) joined onto `KeepingOf \/ HEWordsAllOf`, covering every HE
; declared-type case verified against both CeTTa `--lang he` and reference HE:
; - Part 1: Monomorphic operand `BadArgType` and codomain `BadType` (including
;   `evaluated_values_typed`, `typed_calls_prepared`, `typed_structural_heads`,
;   `fold_inversion_sum`, `kept` fallback when no equation matches).
; - Part 2: Root `%Undefined%` & symmetric `Atom` wildcards, rigid nested
;   `%Undefined%` (`undefined_nested_formal`, `type_policy_nested_wildcards`),
;   `Expression` codomain relaxation (`pcg-expr-lit`), and metatype parameters
;   (`Expression`, `Symbol`, `Grounded`).
; - Part 3: Multi-signature `Either` pruning (`nik_typed_applicability_pruning`,
;   `declared_type_order`) and all-failing multi-error reporting (`(g True)`).
; - Part 4: Error values (`ErrorType` in operands -> `BadArgType`, inner `Error`
;   result passthrough without wrapping in `BadType`).
; - Part 5: `HETypedHeadsOf` (`wrongArity` -> `IncorrectNumberOfArguments` on
;   functions & constructors, `heDeclBadArg` on typed constructors `(Box "a")`
;   and `(Cons "a" (Cons 1 Nil))`, and `heTypedHeadError` disjoint union).
; - Part 6: Exchanged control (`ExchangedHEChecked`), `basis:same-theory`
;   separation, and explicit pass-count guard.
!(import! &self "../../../langdef/basis/basis_select.metta")
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self system)

!(gslt:define &self (gslt:to-metta "tests/langdef/basis/HETypesPrograms.module" "HETypedLang" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/HETypesPrograms.module" "ExchangedHEChecked" LNil))

!(bind! &htpass (new-state 0))
!(bind! &ht-dec (new-space))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (let $_ (change-state! &htpass (+ (get-state &htpass) 1))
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
(= (s-term $s) ("Lit" ("Str" $s)))
(= (sym $s) ("Lit" ("Symbol" $s)))
(= (tlist $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs) ("Cons" $h (tlist $t)))))
(= (expr $xs) ("Expr" (tlist $xs)))
(= (qargs $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs) ("Cons" ("Quote" $h) (qargs $t)))))
(= (run $t) (collapse (HETypedLang:value $t)))
(= (err-term $c $r) (expr ((sym "Error") $c $r)))
(= (bad-arg $c $p $e $g) (err-term $c (expr ((sym "BadArgType") (n-term $p) $e $g))))
(= (bad-ty $v $e $g) (err-term $v (expr ((sym "BadType") $e $g))))
(= (bad-arity $c) (err-term $c (sym "IncorrectNumberOfArguments")))

(= (ty-num)   (sym "Number"))
(= (ty-str)   (sym "String"))
(= (ty-bool)  (sym "Bool"))
(= (ty-atom)  (sym "Atom"))
(= (ty-undef) (sym "%Undefined%"))
(= (ty-expr)  (sym "Expression"))
(= (ty-sym)   (sym "Symbol"))
(= (ty-gnd)   (sym "Grounded"))
(= (ty-err)   (sym "ErrorType"))
(= (ty-arr $xs) (expr (cons (sym "->") $xs)))

; Wire open `heErrSym`, `heTypeSym`, `heErrWithTerm`, and `declared` hooks.
!(let $suf "-normal"
   (gslt:define &self
     (MeTTa 19
       (LCons (gslt:formatted "(= (HETypedLang:heErrSym{} (\"HEError\"))           (\"Lit\" (\"Symbol\" \"Error\")))" ($suf))
       (LCons (gslt:formatted "(= (HETypedLang:heErrSym{} (\"HEBadArgType\"))      (\"Lit\" (\"Symbol\" \"BadArgType\")))" ($suf))
       (LCons (gslt:formatted "(= (HETypedLang:heErrSym{} (\"HEIncorrectArity\"))  (\"Lit\" (\"Symbol\" \"IncorrectNumberOfArguments\")))" ($suf))
       (LCons (gslt:formatted "(= (HETypedLang:heErrSym{} (\"HEDivByZero\"))       (\"Lit\" (\"Symbol\" \"DivisionByZero\")))" ($suf))
       (LCons (gslt:formatted "(= (HETypedLang:heErrSym{} (\"HENumberTy\"))        (\"Lit\" (\"Symbol\" \"Number\")))" ($suf))
       (LCons (gslt:formatted "(= (HETypedLang:heErrSym{} (\"HEBoolTy\"))          (\"Lit\" (\"Symbol\" \"Bool\")))" ($suf))
       (LCons (gslt:formatted "(= (HETypedLang:heErrSym{} (\"HEStringTy\"))        (\"Lit\" (\"Symbol\" \"String\")))" ($suf))
       (LCons (gslt:formatted "(= (HETypedLang:heErrSym{} (\"HEExprTy\"))          (\"Lit\" (\"Symbol\" \"Expression\")))" ($suf))
       (LCons (gslt:formatted "(= (HETypedLang:heErrSym{} (\"HEAtomTy\"))          (\"Lit\" (\"Symbol\" \"Atom\")))" ($suf))
       (LCons (gslt:formatted "(= (HETypedLang:heErrSym{} (\"HEUndefTy\"))         (\"Lit\" (\"Symbol\" \"%Undefined%\")))" ($suf))
       (LCons (gslt:formatted "(= (HETypedLang:heErrSym{} (\"HEArrowSym\"))        (\"Lit\" (\"Symbol\" \"->\")))" ($suf))
       (LCons (gslt:formatted "(= (HETypedLang:heErrSym{} (\"HEGroundedMT\"))      (\"Lit\" (\"Symbol\" \"Grounded\")))" ($suf))
       (LCons (gslt:formatted "(= (HETypedLang:heErrSym{} (\"HESymbolMT\"))        (\"Lit\" (\"Symbol\" \"Symbol\")))" ($suf))
       (LCons (gslt:formatted "(= (HETypedLang:heErrSym{} (\"HEExprMT\"))          (\"Lit\" (\"Symbol\" \"Expression\")))" ($suf))
       (LCons (gslt:formatted "(= (HETypedLang:heErrSym{} (\"HEVarMT\"))           (\"Lit\" (\"Symbol\" \"Variable\")))" ($suf))
       (LCons (gslt:formatted "(= (HETypedLang:heIsVar{} $x) (if (is-var $x) True (empty)))" ($suf))
       (LCons (gslt:formatted "(= (HETypedLang:heTypeSym{} (\"HEBadType\"))        (\"Lit\" (\"Symbol\" \"BadType\")))" ($suf))
       (LCons (gslt:formatted "(= (HETypedLang:heTypeSym{} (\"HEErrorType\"))      (\"Lit\" (\"Symbol\" \"ErrorType\")))" ($suf))
       (LCons (gslt:formatted "(= (HETypedLang:declared{} $x) (match &ht-dec (dec $x $ty) $ty))" ($suf))
              LNil))))))))))))))))))))))

; Populate type declarations covering the HE test suite cases.
(= (add-dec! $x $ty) (add-atom &ht-dec (dec $x $ty)))
!(let* (($_01 (add-dec! (sym "mk")              (ty-arr ((ty-sym) (sym "Foo")))))
        ($_02 (add-dec! (sym "a")               (sym "A")))
        ($_03 (add-dec! (sym "b")               (sym "B")))
        ($_04 (add-dec! (sym "Nil")             (sym "Bar")))
        ($_05 (add-dec! (sym "ConsFoo")         (ty-arr ((ty-num) (sym "Bar") (sym "Foo")))))
        ($_06 (add-dec! (sym "pcg-unknown")     (ty-atom)))
        ($_07 (add-dec! (sym "pcg-wrong")       (sym "Other")))
        ($_08 (add-dec! (sym "pcg-box-unknown") (expr ((sym "Box") (ty-undef)))))
        ($_09 (add-dec! (sym "list-str")        (expr ((sym "List") (ty-str)))))
        ($_10 (add-dec! (sym "list-num")        (expr ((sym "List") (ty-num)))))
        ($_11 (add-dec! (sym "Odd")             (sym "Other")))
        ($_12 (add-dec! (sym "BoxCtor")         (ty-arr ((ty-num) (sym "BoxT")))))
        ($_13 (add-dec! (sym "ConsNum")         (ty-arr ((ty-num) (expr ((sym "List") (ty-num))) (expr ((sym "List") (ty-num)))))))
        ($_14 (add-dec! (sym "f-partial")       (ty-arr ((ty-num) (ty-num)))))
        ($_15 (add-dec! (sym "mkbad")           (ty-arr ((ty-num) (sym "Tree")))))
        ($_16 (add-dec! (sym "g-over")          (ty-arr ((ty-num) (ty-num)))))
        ($_17 (add-dec! (sym "g-over")          (ty-arr ((ty-str) (ty-str))))))
   True)

; Define sample compiled typed user functions via `arity`/`applies`/`body`/`call`
; calling `HETypedLang:checked-normal` (exact shape emitted by `programs.metta`).
!(gslt:define &self
   (MeTTa 28
     ; `inc`: (-> Number Number), (= (inc $x) (+ $x 1))
     (LCons "(= (HETypedLang:arity-normal (\"Lit\" (\"Symbol\" \"inc\"))) (\"Operand\" (\"NoMore\")))"
     (LCons "(= (HETypedLang:applies-normal (\"Lit\" (\"Symbol\" \"inc\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) True)"
     (LCons "(= (HETypedLang:body-normal (\"Lit\" (\"Symbol\" \"inc\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) (HETypedLang:value-normal (\"Expr\" (\"Cons\" (\"Lit\" (\"Plus\")) (\"Cons\" (\"Quote\" $x) (\"Cons\" (\"Lit\" (\"Int\" (\"zPos\" (\"Odd\" (\"Zero\"))))) (\"Nil\")))))))"
     (LCons "(= (HETypedLang:call-normal (\"Lit\" (\"Symbol\" \"inc\")) $qs) (HETypedLang:checked-normal (\"Lit\" (\"Symbol\" \"inc\")) (\"Needs\" (\"Lit\" (\"Symbol\" \"Number\")) (\"Gives\" (\"Lit\" (\"Symbol\" \"Number\")))) $qs))"
     ; `f-partial`: (-> Number Number), (= (f-partial 1) 5)  -- no equation for 2 -> kept!
     (LCons "(= (HETypedLang:arity-normal (\"Lit\" (\"Symbol\" \"f-partial\"))) (\"Operand\" (\"NoMore\")))"
     (LCons "(= (HETypedLang:applies-normal (\"Lit\" (\"Symbol\" \"f-partial\")) (\"Cons\" (\"Quote\" (\"Lit\" (\"Int\" (\"zPos\" (\"Odd\" (\"Zero\")))))) (\"Nil\"))) True)"
     (LCons "(= (HETypedLang:body-normal (\"Lit\" (\"Symbol\" \"f-partial\")) (\"Cons\" (\"Quote\" (\"Lit\" (\"Int\" (\"zPos\" (\"Odd\" (\"Zero\")))))) (\"Nil\"))) (\"Lit\" (\"Int\" (\"zPos\" (\"Odd\" (\"Even\" (\"Odd\" (\"Zero\"))))))))"
     (LCons "(= (HETypedLang:call-normal (\"Lit\" (\"Symbol\" \"f-partial\")) $qs) (HETypedLang:checked-normal (\"Lit\" (\"Symbol\" \"f-partial\")) (\"Needs\" (\"Lit\" (\"Symbol\" \"Number\")) (\"Gives\" (\"Lit\" (\"Symbol\" \"Number\")))) $qs))"
     ; `f2`: (-> %Undefined% Number), (= (f2 $x) $x)  (`evaluated_values_typed`)
     (LCons "(= (HETypedLang:arity-normal (\"Lit\" (\"Symbol\" \"f2\"))) (\"Operand\" (\"NoMore\")))"
     (LCons "(= (HETypedLang:applies-normal (\"Lit\" (\"Symbol\" \"f2\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) True)"
     (LCons "(= (HETypedLang:body-normal (\"Lit\" (\"Symbol\" \"f2\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) $x)"
     (LCons "(= (HETypedLang:call-normal (\"Lit\" (\"Symbol\" \"f2\")) $qs) (HETypedLang:checked-normal (\"Lit\" (\"Symbol\" \"f2\")) (\"Skips\" (\"Gives\" (\"Lit\" (\"Symbol\" \"Number\")))) $qs))"
     ; `mkbad`: (-> Number Tree), (= (mkbad $n) Odd)  (`typed_structural_heads`)
     (LCons "(= (HETypedLang:arity-normal (\"Lit\" (\"Symbol\" \"mkbad\"))) (\"Operand\" (\"NoMore\")))"
     (LCons "(= (HETypedLang:applies-normal (\"Lit\" (\"Symbol\" \"mkbad\")) (\"Cons\" (\"Quote\" $n) (\"Nil\"))) True)"
     (LCons "(= (HETypedLang:body-normal (\"Lit\" (\"Symbol\" \"mkbad\")) (\"Cons\" (\"Quote\" $n) (\"Nil\"))) (\"Lit\" (\"Symbol\" \"Odd\")))"
     (LCons "(= (HETypedLang:call-normal (\"Lit\" (\"Symbol\" \"mkbad\")) $qs) (HETypedLang:checked-normal (\"Lit\" (\"Symbol\" \"mkbad\")) (\"Needs\" (\"Lit\" (\"Symbol\" \"Number\")) (\"Gives\" (\"Lit\" (\"Symbol\" \"Tree\")))) $qs))"
     ; `pcg-expr-lit`: (-> Number Expression), (= (pcg-expr-lit $x) 7)  (codomain Expression relaxed!)
     (LCons "(= (HETypedLang:arity-normal (\"Lit\" (\"Symbol\" \"pcg-expr-lit\"))) (\"Operand\" (\"NoMore\")))"
     (LCons "(= (HETypedLang:applies-normal (\"Lit\" (\"Symbol\" \"pcg-expr-lit\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) True)"
     (LCons "(= (HETypedLang:body-normal (\"Lit\" (\"Symbol\" \"pcg-expr-lit\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) (\"Lit\" (\"Int\" (\"zPos\" (\"Odd\" (\"Odd\" (\"Odd\" (\"Zero\"))))))))"
     (LCons "(= (HETypedLang:call-normal (\"Lit\" (\"Symbol\" \"pcg-expr-lit\")) $qs) (HETypedLang:checked-normal (\"Lit\" (\"Symbol\" \"pcg-expr-lit\")) (\"Needs\" (\"Lit\" (\"Symbol\" \"Number\")) (\"Gives\" (\"Lit\" (\"Symbol\" \"Expression\")))) $qs))"
     ; `pcg-sym`: (-> Number Symbol), (= (pcg-sym $x) $x)  (codomain Symbol checked!)
     (LCons "(= (HETypedLang:arity-normal (\"Lit\" (\"Symbol\" \"pcg-sym\"))) (\"Operand\" (\"NoMore\")))"
     (LCons "(= (HETypedLang:applies-normal (\"Lit\" (\"Symbol\" \"pcg-sym\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) True)"
     (LCons "(= (HETypedLang:body-normal (\"Lit\" (\"Symbol\" \"pcg-sym\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) $x)"
     (LCons "(= (HETypedLang:call-normal (\"Lit\" (\"Symbol\" \"pcg-sym\")) $qs) (HETypedLang:checked-normal (\"Lit\" (\"Symbol\" \"pcg-sym\")) (\"Needs\" (\"Lit\" (\"Symbol\" \"Number\")) (\"Gives\" (\"Lit\" (\"Symbol\" \"Symbol\")))) $qs))"
     ; `g-over`: Either (-> Number Number) (-> String String), (= (g-over $x) $x)
     (LCons "(= (HETypedLang:arity-normal (\"Lit\" (\"Symbol\" \"g-over\"))) (\"Operand\" (\"NoMore\")))"
     (LCons "(= (HETypedLang:applies-normal (\"Lit\" (\"Symbol\" \"g-over\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) True)"
     (LCons "(= (HETypedLang:body-normal (\"Lit\" (\"Symbol\" \"g-over\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) $x)"
     (LCons "(= (HETypedLang:call-normal (\"Lit\" (\"Symbol\" \"g-over\")) $qs) (HETypedLang:checked-normal (\"Lit\" (\"Symbol\" \"g-over\")) (\"Either\" (\"Needs\" (\"Lit\" (\"Symbol\" \"Number\")) (\"Gives\" (\"Lit\" (\"Symbol\" \"Number\")))) (\"Needs\" (\"Lit\" (\"Symbol\" \"String\")) (\"Gives\" (\"Lit\" (\"Symbol\" \"String\"))))) $qs))"
            LNil))))))))))))))))))))))))))))))

; Additional checked signatures exercised directly via `checked-normal`:
!(gslt:define &self
   (MeTTa 4
     (LCons "(= (HETypedLang:applies-normal (\"Lit\" (\"Symbol\" \"id-fn\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) True)"
     (LCons "(= (HETypedLang:body-normal (\"Lit\" (\"Symbol\" \"id-fn\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) $x)"
     (LCons "(= (HETypedLang:applies-normal (\"Lit\" (\"Symbol\" \"ret-err\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) True)"
     (LCons "(= (HETypedLang:body-normal (\"Lit\" (\"Symbol\" \"ret-err\")) (\"Cons\" (\"Quote\" $x) (\"Nil\"))) (\"Expr\" (\"Cons\" (\"Lit\" (\"Symbol\" \"Error\")) (\"Cons\" (\"Lit\" (\"Symbol\" \"inner\")) (\"Cons\" (\"Lit\" (\"Symbol\" \"Payload\")) (\"Nil\"))))))"
            LNil))))))

; ---- Part 1: Monomorphic `BadArgType`, `BadType`, and `kept` fallback -------
!(let* (($_01 (check-eq inc-ok        (run (expr ((sym "inc") (n-term 5)))) ((n-term 6))))
        ($_02 (check-eq inc-bad-str   (run (expr ((sym "inc") (s-term "s"))))
                                      ((bad-arg (expr ((sym "inc") (s-term "s"))) 1 (ty-num) (ty-str)))))
        ($_03 (check-eq inc-bad-bool  (run (expr ((sym "inc") ("True"))))
                                      ((bad-arg (expr ((sym "inc") ("True"))) 1 (ty-num) (ty-bool)))))
        ($_04 (check-eq fpart-hit     (run (expr ((sym "f-partial") (n-term 1)))) ((n-term 5))))
        ($_05 (check-eq fpart-kept    (run (expr ((sym "f-partial") (n-term 2)))) ((expr ((sym "f-partial") (n-term 2))))))
        ($_06 (check-eq fpart-bad     (run (expr ((sym "f-partial") (s-term "a"))))
                                      ((bad-arg (expr ((sym "f-partial") (s-term "a"))) 1 (ty-num) (ty-str)))))
        ($_07 (check-eq eval-val-ty   (run (expr ((sym "f2") (expr ((sym "mk") (sym "a"))))))
                                      ((bad-ty (expr ((sym "mk") (sym "a"))) (ty-num) (sym "Foo")))))
        ($_08 (check-eq eval-val-ok   (run (expr ((sym "f2") (n-term 7)))) ((n-term 7))))
        ($_09 (check-eq mkbad-badty   (run (expr ((sym "mkbad") (n-term 0))))
                                      ((bad-ty (sym "Odd") (sym "Tree") (sym "Other")))))
        ($_10 (check-eq fold-inv-bad  (collapse (HETypedLang:checked-normal (sym "g-fold")
                                        ("Needs" (sym "Foo") ("Gives" (ty-num))) (qargs ((sym "Nil")))))
                                      ((bad-arg (expr ((sym "g-fold") (sym "Nil"))) 1 (sym "Foo") (sym "Bar"))))))
   (println! (PART_1_MONOMORPHIC_BADARG_BADTYPE_OK)))

; ---- Part 2: Wildcards, rigid nested `%Undefined%`, codomain `Expression`, metatypes ----
!(let* (($_01 (check-eq atom-wild-ok   (run (expr ((sym "inc") (sym "pcg-unknown")))) ((expr (("Lit" ("Plus")) (sym "pcg-unknown") (n-term 1))))))
        ($_02 (check-eq atom-wild-bad  (collapse (HETypedLang:checked-normal (sym "id-fn")
                                         ("Needs" (ty-num) ("Gives" (ty-atom))) (qargs ((sym "pcg-wrong")))))
                                       ((bad-arg (expr ((sym "id-fn") (sym "pcg-wrong"))) 1 (ty-num) (sym "Other")))))
        ($_03 (check-eq undef-root-ok  (collapse (HETypedLang:checked-normal (sym "id-fn")
                                         ("Needs" (ty-num) ("Gives" (ty-num))) (qargs ((sym "untyped-sym")))))
                                       ((sym "untyped-sym"))))
        ($_04 (check-eq nested-u-id    (collapse (HETypedLang:checked-normal (sym "id-fn")
                                         ("Needs" (expr ((sym "Box") (ty-undef))) ("Gives" (ty-atom)))
                                         (qargs ((sym "pcg-box-unknown")))))
                                       ((sym "pcg-box-unknown"))))
        ($_05 (check-eq nested-u-rej1  (collapse (HETypedLang:checked-normal (sym "id-fn")
                                         ("Needs" (expr ((sym "Box") (ty-num))) ("Gives" (ty-atom)))
                                         (qargs ((sym "pcg-box-unknown")))))
                                       ((bad-arg (expr ((sym "id-fn") (sym "pcg-box-unknown")))
                                          1 (expr ((sym "Box") (ty-num))) (expr ((sym "Box") (ty-undef)))))))
        ($_06 (check-eq nested-u-rej2  (collapse (HETypedLang:checked-normal (sym "id-fn")
                                         ("Needs" (expr ((sym "List") (ty-undef))) ("Gives" (ty-num)))
                                         (qargs ((sym "list-str")))))
                                       ((bad-arg (expr ((sym "id-fn") (sym "list-str")))
                                          1 (expr ((sym "List") (ty-undef))) (expr ((sym "List") (ty-str)))))))
        ($_07 (check-eq codom-expr-ok  (run (expr ((sym "pcg-expr-lit") (n-term 6)))) ((n-term 7))))
        ($_08 (check-eq codom-sym-bad  (run (expr ((sym "pcg-sym") (n-term 6))))
                                       ((bad-ty (n-term 6) (ty-sym) (ty-num)))))
        ($_09 (check-eq meta-expr-ok   (collapse (HETypedLang:checked-normal (sym "id-fn")
                                         ("Needs" (ty-expr) ("GivesAny")) (qargs ((expr ((sym "a") (sym "b")))))))
                                       ((expr ((sym "a") (sym "b"))))))
        ($_10 (check-eq meta-expr-bad  (collapse (HETypedLang:checked-normal (sym "id-fn")
                                         ("Needs" (ty-expr) ("GivesAny")) (qargs ((n-term 7)))))
                                       ((bad-arg (expr ((sym "id-fn") (n-term 7))) 1 (ty-expr) (ty-num))))))
   (println! (PART_2_WILDCARDS_AND_METATYPES_OK)))

; ---- Part 3: Multi-signature `Either` pruning & multi-error reporting -------
!(let* (($_01 (check-eq either-hit-1   (run (expr ((sym "g-over") (n-term 1)))) ((n-term 1))))
        ($_02 (check-eq either-hit-2   (run (expr ((sym "g-over") (s-term "a")))) ((s-term "a"))))
        ($_03 (check-eq either-all-bad (run (expr ((sym "g-over") ("True"))))
                                       ((bad-arg (expr ((sym "g-over") ("True"))) 1 (ty-num) (ty-bool))
                                        (bad-arg (expr ((sym "g-over") ("True"))) 1 (ty-str) (ty-bool)))))
        ($_04 (check-eq either-order-1 (collapse (HETypedLang:checked-normal (sym "id-fn")
                                         ("Either" ("Needs" (sym "A") ("Gives" (ty-num)))
                                                   ("Needs" (ty-undef) ("Gives" (ty-str))))
                                         (qargs ((sym "a")))))
                                       ((bad-ty (sym "a") (ty-num) (sym "A")))))
        ($_05 (check-eq either-order-2 (collapse (HETypedLang:checked-normal (sym "id-fn")
                                         ("Either" ("Needs" (sym "A") ("Gives" (ty-num)))
                                                   ("Needs" (ty-undef) ("Gives" (ty-str))))
                                         (qargs ((sym "b")))))
                                       ((bad-ty (sym "b") (ty-str) (sym "B"))))))
   (println! (PART_3_EITHER_SIGNATURES_OK)))

; ---- Part 4: `ErrorType` operand & inner `Error` result passthrough ---------
!(let* (($e1 (err-term (sym "bad") (sym "Payload")))
        ($e2 (err-term (sym "inner") (sym "Payload")))
        ($_01 (check-eq err-arg-type   (run (expr ((sym "inc") $e1)))
                                       ((bad-arg (expr ((sym "inc") $e1)) 1 (ty-num) (ty-err)))))
        ($_02 (check-eq err-ret-pass   (collapse (HETypedLang:checked-normal (sym "ret-err")
                                         ("Needs" (ty-num) ("Gives" (ty-num))) (qargs ((n-term 1)))))
                                       ($e2))))
   (println! (PART_4_ERROR_VALUES_OK)))

; ---- Part 5: `HETypedHeadsOf` (`wrongArity` & typed constructors) -----------
!(let* (($_01 (check-eq wa-fn-over     (collapse (HETypedLang:wrongArity-normal (sym "f-partial") (tlist ((n-term 1) (n-term 2)))))
                                       ((bad-arity (expr ((sym "f-partial") (n-term 1) (n-term 2)))))))
        ($_02 (check-eq wa-fn-zero     (collapse (HETypedLang:wrongArity-normal (sym "f-partial") (tlist ())))
                                       ((bad-arity (expr ((sym "f-partial")))))))
        ($_03 (check-eq wa-ctor-over   (collapse (HETypedLang:wrongArity-normal (sym "BoxCtor") (tlist ((n-term 1) (n-term 2)))))
                                       ((bad-arity (expr ((sym "BoxCtor") (n-term 1) (n-term 2)))))))
        ($_04 (check-eq wa-ctor-under  (collapse (HETypedLang:wrongArity-normal (sym "ConsNum") (tlist ((n-term 1)))))
                                       ((bad-arity (expr ((sym "ConsNum") (n-term 1)))))))
        ($_05 (check-eq ctor-ok-none   (collapse (HETypedLang:heTypedHeadError-normal (sym "BoxCtor") (tlist ((n-term 1))))) ()))
        ($_06 (check-eq ctor-bad-arg1  (collapse (HETypedLang:heTypedHeadError-normal (sym "BoxCtor") (tlist ((s-term "a")))))
                                       ((bad-arg (expr ((sym "BoxCtor") (s-term "a"))) 1 (ty-num) (ty-str)))))
        ($_07 (check-eq ctor-bad-arg2  (collapse (HETypedLang:heTypedHeadError-normal (sym "ConsNum") (tlist ((n-term 1) (sym "list-str")))))
                                       ((bad-arg (expr ((sym "ConsNum") (n-term 1) (sym "list-str")))
                                          2 (expr ((sym "List") (ty-num))) (expr ((sym "List") (ty-str)))))))
        ($_08 (check-eq ctor-err-arg   (collapse (HETypedLang:heTypedHeadError-normal (sym "BoxCtor") (tlist ((err-term (sym "bad") (sym "Payload"))))))
                                       ((bad-arg (expr ((sym "BoxCtor") (err-term (sym "bad") (sym "Payload")))) 1 (ty-num) (ty-err)))))
        ($_09 (check-eq untyped-none   (collapse (HETypedLang:heTypedHeadError-normal (sym "plain-ctor") (tlist ((n-term 1) (s-term "a"))))) ())))
   (println! (PART_5_TYPED_HEADS_AND_ARITY_OK)))

; ---- Part 6: Exchanged control, `basis:same-theory`, and count guard --------
!(let* (($ref (gslt:read-theory-in "tests/langdef/basis/HETypesPrograms.module" "HETypedLang" LNil))
        ($ex  (gslt:read-theory-in "tests/langdef/basis/HETypesPrograms.module" "ExchangedHEChecked" LNil))
        ($_01 (check-eq same-hetypes-self (basis:same-theory $ref $ref ("checked")) True))
        ($_02 (check-eq same-hetypes-rejects-exchanged (is-diff? (basis:same-theory $ex $ref ("checked"))) True))
        ; Guard: 10 + 10 + 5 + 2 + 9 + 2 = 38 checks!
        ($_03 (check-eq total-ht-pass-count (get-state &htpass) 38)))
   (println! (PART_6_EXCHANGED_AND_COUNT_OK)))

!(println! (HE_TYPES_PASSED))
