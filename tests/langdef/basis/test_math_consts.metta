; Verification of `langdef/basis/MathConsts.module` (`MathConstsOf` and
; `WrongMathConstsOf`) across `pi`, `e`, `epsilon`, `inf`, `-inf`, and `nan`:
; - Exact arithmetic, comparisons, rounding, `isnan-math`, `isinf-math`,
;   `min`/`max` preserving symbolic operands (`(min pi 4) = pi`, `(max 2 inf) = inf`,
;   `(min nan -0.0) = nan`, `(max -0.0 nan) = nan`), and `min-atom`/`max-atom`.
; - Mutual exclusion & exact error classification in `WrongMathConstsOf`:
;   `(/ inf 0)` -> `zero_divisor`, `(/ nan 0)` -> `undefined`,
;   `(sqrt-math -inf)` -> `undefined`, and zero `type_error evaluable` on any
;   symbolic math constant while unknown symbols (`a`) still raise `type_error`.
; - Exchanged control (`ExchangedMathConsts`), `basis:same-theory` separation,
;   and explicit pass-count guard.
!(import! &self "../../../langdef/basis/basis_select.metta")
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self system)

!(gslt:define &self (gslt:to-metta "tests/langdef/basis/MathConstsPrograms.module" "MathConstsLang" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/MathConstsPrograms.module" "ExchangedMathConsts" LNil))

!(bind! &mcpass (new-state 0))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (let $_ (change-state! &mcpass (+ (get-state &mcpass) 1))
         (println! (PASS $name)))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (check-alpha $name $got $expected)
   (if (=alpha $got $expected)
       (let $_ (change-state! &mcpass (+ (get-state &mcpass) 1))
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
(= (f-fin $sign $sig $exp) ("Lit" ("Float" ("fFinite" ($sign) (d-of $sig) (z-of $exp)))))
(= (f-zero)   ("Lit" ("Float" ("fZero"))))
(= (f-nzero)  ("Lit" ("Float" ("fNegZero"))))
(= (f-posinf) ("Lit" ("Float" ("fPosInf"))))
(= (f-neginf) ("Lit" ("Float" ("fNegInf"))))
(= (f-nan)    ("Lit" ("Float" ("fNaN"))))
(= (sym $s) ("Lit" ("Symbol" $s)))
(= (tlist $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs) ("Cons" $h (tlist $t)))))
(= (expr $xs) ("Expr" (tlist $xs)))
(= (qargs $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs) ("Cons" ("Quote" $h) (qargs $t)))))
(= (op1 $o $a) (expr (("Lit" ($o)) $a)))
(= (op2 $o $a $b) (expr (("Lit" ($o)) $a $b)))
(= (run $t) (collapse (MathConstsLang:value $t)))
(= (mc-wrong $o $args) (collapse (MathConstsLang:wrong ("Lit" ($o)) (qargs $args))))
(= (mc-call  $o $args) (collapse (MathConstsLang:call  ("Lit" ($o)) (qargs $args))))

; Exact binary64 encodings of `pi`, `e`, `epsilon`, `inf`, `-inf`, `nan`.
(= (mc-val "pi")      ("fFinite" ("fPlus") (d-of 7074237752028440) (z-of -51)))
(= (mc-val "e")       ("fFinite" ("fPlus") (d-of 6121026514868073) (z-of -51)))
(= (mc-val "epsilon") ("fFinite" ("fPlus") (d-of 4503599627370496) (z-of -104)))
(= (mc-val "inf")     ("fPosInf"))
(= (mc-val "-inf")    ("fNegInf"))
(= (mc-val "nan")     ("fNaN"))
(= (mc-val $_)        (empty))

!(gslt:define &self
   (Beside 14
     (LCons "(= (MathConstsLang:unknown (\"Nil\")) $any)"
     (LCons "(= (MathConstsLang:mathConst $s) (mc-val $s))"
     (LCons "(= (ExchangedMathConsts:mathConst $s) (mc-val $s))"
     (LCons "(= (MathConstsLang:errSym (\"TagError\"))     (\"Lit\" (\"Symbol\" \"Error\")))"
     (LCons "(= (MathConstsLang:errSym (\"TagContext\"))   (\"Lit\" (\"Symbol\" \"context\")))"
     (LCons "(= (MathConstsLang:errSym (\"TagTypeError\")) (\"Lit\" (\"Symbol\" \"type_error\")))"
     (LCons "(= (MathConstsLang:errSym (\"TagEvalError\")) (\"Lit\" (\"Symbol\" \"evaluation_error\")))"
     (LCons "(= (MathConstsLang:errSym (\"TagEvaluable\")) (\"Lit\" (\"Symbol\" \"evaluable\")))"
     (LCons "(= (MathConstsLang:errSym (\"TagZeroDiv\"))   (\"Lit\" (\"Symbol\" \"zero_divisor\")))"
     (LCons "(= (MathConstsLang:errSym (\"TagUndefined\")) (\"Lit\" (\"Symbol\" \"undefined\")))"
     (LCons "(= (MathConstsLang:errSym (\"TagSlash\"))     (\"Lit\" (\"DivOp\")))"
     (LCons "(= (MathConstsLang:errSym (\"TagNumMin\"))    (\"Lit\" (\"Symbol\" \"num_min\")))"
     (LCons "(= (MathConstsLang:errSym (\"TagNumMax\"))    (\"Lit\" (\"Symbol\" \"num_max\")))"
     (LCons "(= (MathConstsLang:errSym (\"TagPow\"))       (\"Lit\" (\"Symbol\" \"**\")))"
            LNil))))))))))))))))

; ---- Part 1: Arithmetic, comparisons, rounding, predicates ------------------
!(let* (($_01 (check-eq pi-gt-3        (run (op2 "Less" (n-term 3) (op2 "Plus" (sym "pi") (n-term 0)))) (("True"))))
        ($_02 (check-eq e-gt-2         (run (op2 "Greater" (op2 "Plus" (sym "e") (n-term 0)) (n-term 2))) (("True"))))
        ($_03 (check-eq eps-gt-0       (run (op2 "Greater" (op2 "Plus" (sym "epsilon") (n-term 0)) (n-term 0))) (("True"))))
        ($_04 (check-eq div-1-inf      (run (op2 "DivOp" (n-term 1) (sym "inf"))) ((f-zero))))
        ($_05 (check-eq lt-1-inf       (run (op2 "Less" (n-term 1) (sym "inf"))) (("True"))))
        ($_06 (check-eq lt-1-nan       (run (op2 "Less" (n-term 1) (sym "nan"))) (("False"))))
        ($_07 (check-eq isinf-inf      (run (op1 "IsInfMath" (sym "inf"))) (("True"))))
        ($_08 (check-eq isinf-neginf   (run (op1 "IsInfMath" (sym "-inf"))) (("True"))))
        ($_09 (check-eq isinf-pi       (run (op1 "IsInfMath" (sym "pi"))) (("False"))))
        ($_10 (check-eq isnan-nan      (run (op1 "IsNaNMath" (sym "nan"))) (("True"))))
        ($_11 (check-eq isnan-inf      (run (op1 "IsNaNMath" (sym "inf"))) (("False"))))
        ($_12 (check-eq floor-pi       (run (op1 "FloorMath" (sym "pi"))) ((n-term 3))))
        ($_13 (check-eq ceil-pi        (run (op1 "CeilMath" (sym "pi"))) ((n-term 4))))
        ($_14 (check-eq round-e        (run (op1 "RoundMath" (sym "e"))) ((n-term 3))))
        ($_15 (check-eq abs-neginf     (run (op1 "AbsMath" (sym "-inf"))) ((f-posinf)))))
   (println! (PART_1_ARITH_AND_PREDS_OK)))

; ---- Part 2: `min`/`max` preserving symbolic operands & `min-atom`/`max-atom` ----
!(let* (($_01 (check-eq min-pi-4       (run (op2 "MinOp" (sym "pi") (n-term 4))) ((sym "pi"))))
        ($_02 (check-eq min-4-pi       (run (op2 "MinOp" (n-term 4) (sym "pi"))) ((sym "pi"))))
        ($_03 (check-eq max-e-1        (run (op2 "MaxOp" (sym "e") (n-term 1))) ((sym "e"))))
        ($_04 (check-eq min-inf-1      (run (op2 "MinOp" (sym "inf") (n-term 1))) ((n-term 1))))
        ($_05 (check-eq max-neginf-m1  (run (op2 "MaxOp" (sym "-inf") (n-term -1))) ((n-term -1))))
        ($_06 (check-eq max-2-inf      (run (op2 "MaxOp" (n-term 2) (sym "inf"))) ((sym "inf"))))
        ($_07 (check-eq min-nan-nz     (run (op2 "MinOp" (sym "nan") (f-nzero))) ((sym "nan"))))
        ($_08 (check-eq max-nz-nan     (run (op2 "MaxOp" (f-nzero) (sym "nan"))) ((sym "nan"))))
        ($_09 (check-eq min-atom-nan   (run (op1 "MinAtom" (expr ((n-term 2) (sym "nan") (n-term 1))))) ((sym "nan"))))
        ($_10 (check-eq max-atom-inf   (run (op1 "MaxAtom" (expr ((n-term 2) (sym "inf") (n-term 1))))) ((sym "inf"))))
        ($_11 (check-eq eq-pi-sym      (run (op2 "Equal" (sym "pi") (op2 "MinOp" (sym "pi") (n-term 4)))) (("True"))))
        ($_12 (check-eq eq-pi-flt      (run (op2 "Equal" (sym "pi") (op2 "Plus" (sym "pi") (n-term 0)))) (("False")))))
   (println! (PART_2_MIN_MAX_SYMBOL_PRESERVATION_OK)))

; ---- Part 3: `WrongMathConstsOf` error classification & mutual exclusion ----
!(let* (($_01 (check-eq wrong-inf-div0-call     (mc-call  "DivOp" ((sym "inf") (n-term 0))) ()))
        ($_02 (check-alpha wrong-inf-div0-err   (mc-wrong "DivOp" ((sym "inf") (n-term 0)))
                                                ((expr ((sym "Error")
                                                        (expr ((sym "evaluation_error") (sym "zero_divisor")))
                                                        (expr ((sym "context") (expr (("Lit" ("DivOp")) ("Lit" ("DivOp")) (n-term 2))) $u02)))))))
        ($_03 (check-eq wrong-nan-div0-call     (mc-call  "DivOp" ((sym "nan") (n-term 0))) ()))
        ($_04 (check-alpha wrong-nan-div0-err   (mc-wrong "DivOp" ((sym "nan") (n-term 0)))
                                                ((expr ((sym "Error")
                                                        (expr ((sym "evaluation_error") (sym "undefined")))
                                                        (expr ((sym "context") (expr (("Lit" ("DivOp")) ("Lit" ("DivOp")) (n-term 3))) $u04)))))))
        ($_05 (check-alpha wrong-sqrt-ninf-err  (mc-wrong "SqrtMath" ((sym "-inf")))
                                                ((expr ((sym "Error")
                                                        (expr ((sym "evaluation_error") (sym "undefined")))
                                                        (expr ((sym "context") (expr (("Lit" ("DivOp")) ("Lit" ("SqrtMath")) (n-term 2))) $u05)))))))
        ($_06 (check-eq no-wrong-isinf-inf      (mc-wrong "IsInfMath" ((sym "inf"))) ()))
        ($_07 (check-eq no-wrong-plus-pi        (mc-wrong "Plus" ((sym "pi") (n-term 0))) ()))
        ($_08 (check-eq still-wrong-sym-a       (length (mc-wrong "Plus" ((sym "a") (n-term 0)))) 1)))
   (println! (PART_3_WRONG_MATH_CONSTS_OK)))

; ---- Part 4: Exchanged control, `basis:same-theory`, and count guard --------
!(let* (($ref (gslt:read-theory-in "tests/langdef/basis/MathConstsPrograms.module" "MathConstsLang" LNil))
        ($ex  (gslt:read-theory-in "tests/langdef/basis/MathConstsPrograms.module" "ExchangedMathConsts" LNil))
        ($_01 (check-eq exchanged-isinf (collapse (ExchangedMathConsts:value (op1 "IsInfMath" (sym "inf")))) (("False"))))
        ($_02 (check-eq same-mc-self (basis:same-theory $ref $ref ("call")) True))
        ($_03 (check-eq same-mc-rejects-exchanged (is-diff? (basis:same-theory $ex $ref ("call"))) True))
        ; Guard: 15 + 12 + 8 + 3 = 38 checks!
        ($_04 (check-eq total-mc-pass-count (get-state &mcpass) 38)))
   (println! (PART_4_EXCHANGED_AND_COUNT_OK)))

!(println! (MATH_CONSTS_PASSED))
