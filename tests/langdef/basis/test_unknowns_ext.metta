; Verification of `UnknownsExt.module` (`is-var`, `is-alpha-member`, `sealed`,
; integer constraints `#+`..`#\=`) and `Testing.module` (`test`, `assert`),
; plus exchanged-inference control (`ExchangedClpDiv`) and `basis:same-theory`.
!(import! &self "../../../langdef/basis/basis_select.metta")
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self system)

!(gslt:define &self (gslt:to-metta "tests/langdef/basis/UnknownsExtPrograms.module" "UnknownsExtLang" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/UnknownsExtPrograms.module" "ExchangedClpDiv" LNil))

!(bind! &upass (new-state 0))
!(bind! &u-seq (new-state 0))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (let $_ (change-state! &upass (+ (get-state &upass) 1))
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
(= (run $t) (collapse (UnknownsExtLang:value $t)))

; Runtime unknown tokens: `(expr ((sym "Unknown") (n-term k)))`.
(= (mk-unknown!)
   (let* (($k (+ (get-state &u-seq) 1))
          ($_ (change-state! &u-seq $k)))
     (expr ((sym "Unknown") (n-term $k)))))
(= (is-unk? $x)
   (case $x
     ((("Expr" ("Cons" ("Lit" ("Symbol" "Unknown")) ("Cons" $_ ("Nil")))) True)
      ($_ (empty)))))
(= (alpha-ok? $p $x)
   (if (binding:same $p $x) True
       (if (and (== (collapse (is-unk? $p)) (True)) (== (collapse (is-unk? $x)) (True)))
           True
           (empty))))
(= (clp-open $op $a $b) (expr ((sym "ClpDeferred") (sym (car-atom $op)) $a $b)))
(= (test-hook $a $b) (if (binding:same $a $b) True (empty)))
(= (assert-hook $c) (if (binding:same $c ("True")) True (empty)))

!(let $suf (if (== (gslt:dialect) he) "-raw" "")
   (gslt:define &self
     (Beside 7
       (LCons (gslt:formatted "(= (UnknownsExtLang:unknown{} (\"Nil\")) (mk-unknown!))" ($suf))
       (LCons (gslt:formatted "(= (UnknownsExtLang:isUnknown{} $x) (is-unk? $x))" ($suf))
       (LCons (gslt:formatted "(= (UnknownsExtLang:clpIsUnknown{} $x) (is-unk? $x))" ($suf))
       (LCons (gslt:formatted "(= (UnknownsExtLang:alphaMatch{} $p $x) (alpha-ok? $p $x))" ($suf))
       (LCons (gslt:formatted "(= (UnknownsExtLang:clpBin{} $op $a $b) (clp-open $op $a $b))" ($suf))
       (LCons (gslt:formatted "(= (UnknownsExtLang:tested{} $a $b) (test-hook $a $b))" ($suf))
       (LCons (gslt:formatted "(= (UnknownsExtLang:asserted{} $c) (assert-hook $c))" ($suf))
              LNil))))))))))

; ---- Part 1: `IsVarOf` (`is-var`) & `SealedOf` (`sealed`) -------------------
!(let* (($_01 (check-eq isvar-int    (run (op1 "IsVarOp" (n-term 5))) (("False"))))
        ($_02 (check-eq isvar-sym    (run (op1 "IsVarOp" (sym "a"))) (("False"))))
        ($_03 (check-eq isvar-true   (run (op1 "IsVarOp" ("True"))) (("False"))))
        ($_04 (check-eq isvar-expr   (run (op1 "IsVarOp" (expr ((sym "a") (n-term 1))))) (("False"))))
        ($_05 (check-eq isvar-some   (run ("Some" (binding:scope (op1 "IsVarOp" (idx 0))))) (("True"))))
        ($_06 (check-eq sealed-isvar (run ("Sealed" ("SealBind" (binding:scope ("SealNow" (op1 "IsVarOp" (idx 0))))))) (("True"))))
        ($_07 (check-eq sealed-keeps-outer
                (let $res (run ("Bind" (n-term 10)
                                 (binding:scope ("Sealed" ("SealBind" (binding:scope ("SealNow"
                                   (expr ((sym "pair") (idx 1) (op1 "IsVarOp" (idx 0)))))))))))
                  $res)
                ((expr ((sym "pair") (n-term 10) ("True"))))))
        ($_08 (check-eq sealed-two-distinct
                (run ("Sealed" ("SealBind" (binding:scope ("SealBind" (binding:scope ("SealNow"
                       (op2 "Equal" (idx 1) (idx 0)))))))))
                (("False")))))
   (println! (PART_1_ISVAR_AND_SEALED_OK)))

; ---- Part 2: `AlphaMemberOf` (`is-alpha-member`) ----------------------------
!(let* (($u1 (expr ((sym "Unknown") (n-term 90))))
        ($u2 (expr ((sym "Unknown") (n-term 91))))
        ($_01 (check-eq alpha-hit-exact  (run (op2 "IsAlphaMemberOp" (n-term 2) (expr ((n-term 1) (n-term 2) (n-term 2))))) (("True"))))
        ($_02 (check-eq alpha-miss       (run (op2 "IsAlphaMemberOp" (n-term 9) (expr ((n-term 1) (n-term 2))))) (("False"))))
        ($_03 (check-eq alpha-var-var    (run (op2 "IsAlphaMemberOp" $u1 (expr ((n-term 1) $u2)))) (("True"))))
        ($_04 (check-eq alpha-var-ground (run (op2 "IsAlphaMemberOp" $u1 (expr ((n-term 1) (n-term 2))))) (("False"))))
        ($_05 (check-eq alpha-nonlist    (run (op2 "IsAlphaMemberOp" (n-term 1) (n-term 5))) (("False")))))
   (println! (PART_2_ALPHA_MEMBER_OK)))

; ---- Part 3: `IntConstraintsOf` (`#+`..`#\=`) -------------------------------
!(let* (($u (expr ((sym "Unknown") (n-term 77))))
        ($_01 (check-eq clp-plus        (run (op2 "ClpPlusOp"     (n-term 2)  (n-term 3)))  ((n-term 5))))
        ($_02 (check-eq clp-minus       (run (op2 "ClpMinusOp"    (n-term 2)  (n-term 3)))  ((n-term -1))))
        ($_03 (check-eq clp-times       (run (op2 "ClpTimesOp"    (n-term 2)  (n-term 3)))  ((n-term 6))))
        ($_04 (check-eq clp-div-floor   (run (op2 "ClpDivOp"      (n-term -7) (n-term 2)))  ((n-term -4))))
        ($_05 (check-eq clp-div-exact   (run (op2 "ClpDivOp"      (n-term -6) (n-term 2)))  ((n-term -3))))
        ($_06 (check-eq clp-div-zero    (run (op2 "ClpDivOp"      (n-term 7)  (n-term 0)))  ()))
        ($_07 (check-eq clp-trunc-div   (run (op2 "ClpTruncDivOp" (n-term -7) (n-term 2)))  ((n-term -3))))
        ($_08 (check-eq clp-mod         (run (op2 "ClpModOp"      (n-term -7) (n-term 2)))  ((n-term 1))))
        ($_09 (check-eq clp-min         (run (op2 "ClpMinOp"      (n-term 2)  (n-term 3)))  ((n-term 2))))
        ($_10 (check-eq clp-max         (run (op2 "ClpMaxOp"      (n-term 2)  (n-term 3)))  ((n-term 3))))
        ($_11 (check-eq clp-lt-t        (run (op2 "ClpLtOp"       (n-term 2)  (n-term 3)))  (("True"))))
        ($_12 (check-eq clp-gt-f        (run (op2 "ClpGtOp"       (n-term 2)  (n-term 3)))  (("False"))))
        ($_13 (check-eq clp-eq-t        (run (op2 "ClpEqOp"       (n-term 2)  (n-term 2)))  (("True"))))
        ($_14 (check-eq clp-eq-f        (run (op2 "ClpEqOp"       (n-term 2)  (n-term 3)))  (("False"))))
        ($_15 (check-eq clp-neq-f       (run (op2 "ClpNeqOp"      (n-term 2)  (n-term 2)))  (("False"))))
        ($_16 (check-eq clp-neq-t       (run (op2 "ClpNeqOp"      (n-term 2)  (n-term 3)))  (("True"))))
        ($_17 (check-eq clp-open-left   (run (op2 "ClpPlusOp"     $u          (n-term 3)))  ((expr ((sym "ClpDeferred") (sym "OpClpPlus") $u (n-term 3))))))
        ($_18 (check-eq clp-open-right  (run (op2 "ClpLtOp"       (n-term 3)  $u))          ((expr ((sym "ClpDeferred") (sym "OpClpLt") (n-term 3) $u))))))
   (println! (PART_3_INT_CONSTRAINTS_OK)))

; ---- Part 4: `TestingOf` (`test`, `assert`) ---------------------------------
!(let* (($_01 (check-eq test-pass    (run (op2 "TestOp"   (op2 "Plus" (n-term 1) (n-term 2)) (n-term 3))) (("True"))))
        ($_02 (check-eq test-fail    (run (op2 "TestOp"   (n-term 3) (n-term 4))) ()))
        ($_03 (check-eq assert-true  (run (op1 "AssertOp" ("True"))) (("True"))))
        ($_04 (check-eq assert-false (run (op1 "AssertOp" ("False"))) ())))
   (println! (PART_4_TESTING_OK)))

; ---- Part 5: Exchanged control, `basis:same-theory`, and count guard --------
!(let* (($ref (gslt:read-theory-in "tests/langdef/basis/UnknownsExtPrograms.module" "UnknownsExtLang" LNil))
        ($ex  (gslt:read-theory-in "tests/langdef/basis/UnknownsExtPrograms.module" "ExchangedClpDiv" LNil))
        ($_01 (check-eq exchanged-clp-div
                (collapse (ExchangedClpDiv:value (op2 "ClpDivOp" (n-term -7) (n-term 2))))
                ((n-term -3))))
        ($_02 (check-eq same-uext-self (basis:same-theory $ref $ref ("call")) True))
        ($_03 (check-eq same-uext-rejects-exchanged (is-diff? (basis:same-theory $ex $ref ("call"))) True))
        ; Guard against silent `(empty)`: 8 + 5 + 18 + 4 + 3 = 38 checks!
        ($_04 (check-eq total-uext-pass-count (get-state &upass) 38)))
   (println! (PART_5_EXCHANGED_AND_COUNT_OK)))

!(println! (UNKNOWNS_EXT_AND_TESTING_PASSED))
