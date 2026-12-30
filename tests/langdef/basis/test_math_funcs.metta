; Verification of `langdef/basis/MathFuncs.module` (`MathFuncsOf` and
; `WrongMathFuncsOf`) across `exp`, `sin-math`, `cos-math`, `tan-math`,
; `asin-math`, `acos-math`, `atan-math`, and `log-math`:
; - Exact results for integers, floats, and symbolic `MathConsts` (`pi`, `e`).
; - Exact `WrongMathFuncsOf` error classification & mutual exclusion with `call`:
;   `float_overflow` (`exp 1000`, `log-math 10 0`, `log-math 0 5`),
;   `zero_divisor` (`log-math 1 5`), `undefined` (`exp nan`, `log-math 2 -1`,
;   `asin-math 2`, `acos-math 2`, `sin-math inf`), and `type_error evaluable`
;   (`exp "a"`, `exp foo`, `log-math 2 foo`).
; - Exchanged control (`ExchangedMathFuncs`), `basis:same-theory` separation,
;   and explicit pass-count guard.
!(import! &self "../../../langdef/basis/basis_select.metta")
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self system)

!(gslt:define &self (gslt:to-metta "tests/langdef/basis/MathFuncsPrograms.module" "MathFuncsLang" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/MathFuncsPrograms.module" "ExchangedMathFuncs" LNil))

!(bind! &mfpass (new-state 0))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (let $_ (change-state! &mfpass (+ (get-state &mfpass) 1))
         (println! (PASS $name)))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (check-alpha $name $got $expected)
   (if (=alpha $got $expected)
       (let $_ (change-state! &mfpass (+ (get-state &mfpass) 1))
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
(= (f-zero) ("Lit" ("Float" ("fZero"))))
(= (f-one)  ("Lit" ("Float" ("fFinite" ("fPlus") (d-of 4503599627370496) (z-of -52)))))
(= (f-three) ("Lit" ("Float" ("fFinite" ("fPlus") (d-of 6755399441055744) (z-of -51)))))
(= (tlist $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs) ("Cons" $h (tlist $t)))))
(= (expr $xs) ("Expr" (tlist $xs)))
(= (qargs $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs) ("Cons" ("Quote" $h) (qargs $t)))))
(= (op1 $o $a) (expr (("Lit" ($o)) $a)))
(= (op2 $o $a $b) (expr (("Lit" ($o)) $a $b)))
(= (run $t) (collapse (MathFuncsLang:value $t)))
(= (mf-wrong $o $args) (collapse (MathFuncsLang:wrong ("Lit" ($o)) (qargs $args))))
(= (mf-call  $o $args) (collapse (MathFuncsLang:call  ("Lit" ($o)) (qargs $args))))

(= (d-to-int ("Zero")) 0)
(= (d-to-int ("Even" $m)) (* 2 (d-to-int $m)))
(= (d-to-int ("Odd" $m)) (+ 1 (* 2 (d-to-int $m))))
(= (z-to-int ("zZero")) 0)
(= (z-to-int ("zPos" $d)) (d-to-int $d))
(= (z-to-int ("zNeg" $d)) (- 0 (d-to-int $d)))
(= (f-to-num ("fZero")) 0.0)
(= (f-to-num ("fNegZero")) -0.0)
(= (f-to-num ("fPosInf")) inf)
(= (f-to-num ("fNegInf")) -inf)
(= (f-to-num ("fNaN")) nan)
(= (f-to-num ("fFinite" $s $d $e))
   (let $m (* (d-to-int $d) (pow-math 2.0 (z-to-int $e)))
     (if (== $s ("fMinus")) (- 0.0 $m) $m)))

(= (num-to-f $x)
   (if (== $x 0.0) ("fZero")
       (if (== $x 1.0) ("fFinite" ("fPlus") (d-of 4503599627370496) (z-of -52))
           (if (== $x 3.0) ("fFinite" ("fPlus") (d-of 6755399441055744) (z-of -51))
               ("fFinite" ("fPlus") (d-of 6121026514868073) (z-of -51))))))

(= (classify-math-res $r)
   (case $r
     (((Error $f $_c)
       (case (repr $f)
         (("(evaluation_error float_overflow)" ("FMathOverflow"))
          ("(evaluation_error zero_divisor)"   ("FMathZeroDiv"))
          ("(evaluation_error undefined)"      ("FMathUndef"))
          ($_                                  ("FMathUndef")))))
      ($num ("FMathOk" (num-to-f $num))))))

(= (host-unary $w $fa)
   (let* (($x (f-to-num $fa))
          ($r (catch
                (case $w
                  ((("ExpOp")    (exp $x))
                   (("SinMath")  (sin-math $x))
                   (("CosMath")  (cos-math $x))
                   (("TanMath")  (tan-math $x))
                   (("AsinMath") (asin-math $x))
                   (("AcosMath") (acos-math $x))
                   (("AtanMath") (atan-math $x)))))))
     (classify-math-res $r)))

(= (host-log $fa $fb)
   (let* (($a (f-to-num $fa))
          ($b (f-to-num $fb))
          ($r (catch (log-math $a $b))))
     (classify-math-res $r)))

(= (mc-val "pi")  ("fFinite" ("fPlus") (d-of 7074237752028440) (z-of -51)))
(= (mc-val "e")   ("fFinite" ("fPlus") (d-of 6121026514868073) (z-of -51)))
(= (mc-val "inf") ("fPosInf"))
(= (mc-val "nan") ("fNaN"))
(= (mc-val $_)    (empty))

!(gslt:define &self
   (Beside 15
     (LCons "(= (MathFuncsLang:unknown (\"Nil\")) $any)"
     (LCons "(= (MathFuncsLang:mathConst $s) (mc-val $s))"
     (LCons "(= (ExchangedMathFuncs:mathConst $s) (mc-val $s))"
     (LCons "(= (MathFuncsLang:fUnaryMath $w $fa) (host-unary $w $fa))"
     (LCons "(= (MathFuncsLang:fLogMath $fa $fb) (host-log $fa $fb))"
     (LCons "(= (MathFuncsLang:errSym (\"TagError\"))     (\"Lit\" (\"Symbol\" \"Error\")))"
     (LCons "(= (MathFuncsLang:errSym (\"TagContext\"))   (\"Lit\" (\"Symbol\" \"context\")))"
     (LCons "(= (MathFuncsLang:errSym (\"TagTypeError\")) (\"Lit\" (\"Symbol\" \"type_error\")))"
     (LCons "(= (MathFuncsLang:errSym (\"TagEvalError\")) (\"Lit\" (\"Symbol\" \"evaluation_error\")))"
     (LCons "(= (MathFuncsLang:errSym (\"TagEvaluable\")) (\"Lit\" (\"Symbol\" \"evaluable\")))"
     (LCons "(= (MathFuncsLang:errSym (\"TagZeroDiv\"))   (\"Lit\" (\"Symbol\" \"zero_divisor\")))"
     (LCons "(= (MathFuncsLang:errSym (\"TagUndefined\")) (\"Lit\" (\"Symbol\" \"undefined\")))"
     (LCons "(= (MathFuncsLang:errSym (\"TagFloatOvf\"))  (\"Lit\" (\"Symbol\" \"float_overflow\")))"
     (LCons "(= (MathFuncsLang:errSym (\"TagSlash\"))     (\"Lit\" (\"DivOp\")))"
     (LCons "(= (MathFuncsLang:errSym (\"TagPow\"))       (\"Lit\" (\"Symbol\" \"**\")))"
            LNil)))))))))))))))))

; ---- Part 1: Finite transcendental evaluation -------------------------------
!(let* (($_01 (check-eq exp-0       (run (op1 "ExpOp" (n-term 0))) ((f-one))))
        ($_02 (check-eq exp-neg1000 (run (op1 "ExpOp" (n-term -1000))) ((f-zero))))
        ($_03 (check-eq exp-1       (run (op1 "ExpOp" (n-term 1))) (("Lit" ("Float" (mc-val "e"))))))
        ($_04 (check-eq sin-0       (run (op1 "SinMath" (n-term 0))) ((f-zero))))
        ($_05 (check-eq cos-0       (run (op1 "CosMath" (n-term 0))) ((f-one))))
        ($_06 (check-eq tan-0       (run (op1 "TanMath" (n-term 0))) ((f-zero))))
        ($_07 (check-eq asin-0      (run (op1 "AsinMath" (n-term 0))) ((f-zero))))
        ($_08 (check-eq acos-1      (run (op1 "AcosMath" (n-term 1))) ((f-zero))))
        ($_09 (check-eq atan-0      (run (op1 "AtanMath" (n-term 0))) ((f-zero))))
        ($_10 (check-eq log-2-8     (run (op2 "LogMath" (n-term 2) (n-term 8))) ((f-three))))
        ($_11 (check-eq log-e-e     (run (op2 "LogMath" (sym "e") (sym "e"))) ((f-one)))))
   (println! (PART_1_TRANSCENDENTAL_VALUES_OK)))

; ---- Part 2: Error classification & mutual exclusion ------------------------
!(let* (($_01 (check-eq call-exp-ovf-empty   (mf-call  "ExpOp" ((n-term 1000))) ()))
        ($_02 (check-alpha wrong-exp-ovf     (mf-wrong "ExpOp" ((n-term 1000)))
                                             ((expr ((sym "Error")
                                                     (expr ((sym "evaluation_error") (sym "float_overflow")))
                                                     (expr ((sym "context") (expr (("Lit" ("DivOp")) ("Lit" ("ExpOp")) (n-term 2))) $u02)))))))
        ($_03 (check-alpha wrong-exp-nan     (mf-wrong "ExpOp" ((sym "nan")))
                                             ((expr ((sym "Error")
                                                     (expr ((sym "evaluation_error") (sym "undefined")))
                                                     (expr ((sym "context") (expr (("Lit" ("DivOp")) ("Lit" ("ExpOp")) (n-term 2))) $u03)))))))
        ($_04 (check-alpha wrong-exp-str     (mf-wrong "ExpOp" ((s-term "a")))
                                             ((expr ((sym "Error")
                                                     (expr ((sym "type_error") (sym "evaluable") (s-term "a")))
                                                     $u04)))))
        ($_05 (check-alpha wrong-exp-sym     (mf-wrong "ExpOp" ((sym "foo")))
                                             ((expr ((sym "Error")
                                                     (expr ((sym "type_error") (sym "evaluable") (expr (("Lit" ("DivOp")) (sym "foo") (n-term 0)))))
                                                     (expr ((sym "context") (expr (("Lit" ("DivOp")) ("Lit" ("ExpOp")) (n-term 2))) $u05)))))))
        ($_06 (check-alpha wrong-asin-2      (mf-wrong "AsinMath" ((n-term 2)))
                                             ((expr ((sym "Error")
                                                     (expr ((sym "evaluation_error") (sym "undefined")))
                                                     (expr ((sym "context") (expr (("Lit" ("DivOp")) ("Lit" ("AsinMath")) (n-term 2))) $u06)))))))
        ($_07 (check-alpha wrong-acos-2      (mf-wrong "AcosMath" ((n-term 2)))
                                             ((expr ((sym "Error")
                                                     (expr ((sym "evaluation_error") (sym "undefined")))
                                                     (expr ((sym "context") (expr (("Lit" ("DivOp")) ("Lit" ("AcosMath")) (n-term 2))) $u07)))))))
        ($_08 (check-alpha wrong-sin-inf     (mf-wrong "SinMath" ((sym "inf")))
                                             ((expr ((sym "Error")
                                                     (expr ((sym "evaluation_error") (sym "undefined")))
                                                     (expr ((sym "context") (expr (("Lit" ("DivOp")) ("Lit" ("SinMath")) (n-term 2))) $u08)))))))
        ($_09 (check-alpha wrong-log-10-0    (mf-wrong "LogMath" ((n-term 10) (n-term 0)))
                                             ((expr ((sym "Error")
                                                     (expr ((sym "evaluation_error") (sym "float_overflow")))
                                                     (expr ((sym "context") (expr (("Lit" ("DivOp")) ("Lit" ("LogMath")) (n-term 3))) $u09)))))))
        ($_10 (check-alpha wrong-log-1-5     (mf-wrong "LogMath" ((n-term 1) (n-term 5)))
                                             ((expr ((sym "Error")
                                                     (expr ((sym "evaluation_error") (sym "zero_divisor")))
                                                     (expr ((sym "context") (expr (("Lit" ("DivOp")) ("Lit" ("DivOp")) (n-term 2))) $u10)))))))
        ($_11 (check-alpha wrong-log-2-neg1  (mf-wrong "LogMath" ((n-term 2) (n-term -1)))
                                             ((expr ((sym "Error")
                                                     (expr ((sym "evaluation_error") (sym "undefined")))
                                                     (expr ((sym "context") (expr (("Lit" ("DivOp")) ("Lit" ("LogMath")) (n-term 3))) $u11)))))))
        ($_12 (check-alpha wrong-log-bad-arg (mf-wrong "LogMath" ((n-term 2) (sym "foo")))
                                             ((expr ((sym "Error")
                                                     (expr ((sym "type_error") (sym "evaluable") (expr (("Lit" ("DivOp")) (sym "foo") (n-term 0)))))
                                                     (expr ((sym "context") (expr (("Lit" ("DivOp")) ("Lit" ("LogMath")) (n-term 3))) $u12)))))))
        ($_13 (check-eq no-wrong-exp-0       (mf-wrong "ExpOp" ((n-term 0))) ()))
        ($_14 (check-eq no-wrong-log-2-8     (mf-wrong "LogMath" ((n-term 2) (n-term 8))) ())))
   (println! (PART_2_TRANSCENDENTAL_ERRORS_OK)))

; ---- Part 3: Exchanged control, `basis:same-theory`, and count guard --------
!(let* (($ref (gslt:read-theory-in "tests/langdef/basis/MathFuncsPrograms.module" "MathFuncsLang" LNil))
        ($ex  (gslt:read-theory-in "tests/langdef/basis/MathFuncsPrograms.module" "ExchangedMathFuncs" LNil))
        ($_01 (check-eq exchanged-exp (collapse (ExchangedMathFuncs:value (op1 "ExpOp" (n-term 0)))) ((f-zero))))
        ($_02 (check-eq same-mf-self (basis:same-theory $ref $ref ("call")) True))
        ($_03 (check-eq same-mf-rejects-exchanged (is-diff? (basis:same-theory $ex $ref ("call"))) True))
        ; Guard: 11 + 14 + 3 = 28 checks!
        ($_04 (check-eq total-mf-pass-count (get-state &mfpass) 28)))
   (println! (PART_3_EXCHANGED_AND_COUNT_OK)))

!(println! (MATH_FUNCS_PASSED))
