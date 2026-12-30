; Verification of `langdef/basis/ExtraOps.module`:
; - `TermOrderOf`: `@<`, `@>`, `@<=`, `@>=` across integers, floats (`1.0 @< 1`),
;   `()`, symbols, compound expressions, curried partial application, and
;   negative controls.
; - `AlphaUniqueOf`: `alpha-unique-atom` (lists, alpha-equivalent open variants,
;   distinct variable-sharing partitions, non-lists -> `()`) and `alpha-unique`
;   nondeterministic stream deduplication.
; - `TraceOf`: `trace!` prints each label answer once before body choices
;   without replaying on body branches, prints before `(empty)`, skips body on
;   empty label, and preserves order under `once`.
; - `DeconsOf`: `decons` splits `(a b c)` and `(a)`, empty on `()` and atoms.
; - Exchanged control (`ExchangedTermOrder`), `basis:same-theory` separation,
;   and explicit pass-count guard.
!(import! &self "../../../langdef/basis/basis_select.metta")
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self system)

!(gslt:define &self (gslt:to-metta "tests/langdef/basis/ExtraOpsPrograms.module" "ExtraOpsLang" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/ExtraOpsPrograms.module" "ExchangedTermOrder" LNil))

!(bind! &eopass (new-state 0))
!(bind! &trlog  (new-state ()))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (let $_ (change-state! &eopass (+ (get-state &eopass) 1))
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
(= (f-one) ("Lit" ("Float" ("fFinite" ("fPlus") (d-of 4503599627370496) (z-of -52)))))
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
(= (run $t) (collapse (ExtraOpsLang:value $t)))
(= (eo-call $o $args) (collapse (ExtraOpsLang:call ("Lit" ($o)) (qargs $args))))

(= (log-print $m)
   (let $_ (change-state! &trlog (append (get-state &trlog) ($m))) True))
(= (reset-log) (change-state! &trlog ()))

(= (to-list-t ("Bag" $xs)) (tlist $xs))

; Open host answers for `Sorting` (`nameLess`/`boolName`/`valName`),
; `PlainWords.AlphaEqOf` (`alphaSame`), `Listing` (`listed`), `Outside` (`printed`).
!(gslt:define &self
   (Beside 10
     (LCons "(= (ExtraOpsLang:nameLess $a $b) (if (@< $a $b) True (empty)))"
     (LCons "(= (ExchangedTermOrder:nameLess $a $b) (if (@< $a $b) True (empty)))"
     (LCons "(= (ExtraOpsLang:boolName (\"False\")) \"false\")"
     (LCons "(= (ExtraOpsLang:boolName (\"True\")) \"true\")"
     (LCons "(= (ExchangedTermOrder:boolName (\"False\")) \"false\")"
     (LCons "(= (ExchangedTermOrder:boolName (\"True\")) \"true\")"
     (LCons "(= (ExtraOpsLang:valName (\"TermLt\")) \"@<\")"
     (LCons "(= (ExtraOpsLang:alphaSame $a $b) (if (=alpha $a $b) True (empty)))"
     (LCons "(= (ExtraOpsLang:listed $b) (to-list-t $b))"
     (LCons "(= (ExtraOpsLang:printed $m) (log-print $m))"
            LNil))))))))))))

; ---- Part 1: `TermOrderOf` (`@<`, `@>`, `@<=`, `@>=`) -----------------------
!(let* (($_01 (check-eq lt-1-2        (run (op2 "TermLt" (n-term 1) (n-term 2))) (("True"))))
        ($_02 (check-eq gt-2-1        (run (op2 "TermGt" (n-term 2) (n-term 1))) (("True"))))
        ($_03 (check-eq le-1-1        (run (op2 "TermLe" (n-term 1) (n-term 1))) (("True"))))
        ($_04 (check-eq ge-1-1        (run (op2 "TermGe" (n-term 1) (n-term 1))) (("True"))))
        ($_05 (check-eq lt-1-1-f      (run (op2 "TermLt" (n-term 1) (n-term 1))) (("False"))))
        ($_06 (check-eq gt-1-1-f      (run (op2 "TermGt" (n-term 1) (n-term 1))) (("False"))))
        ($_07 (check-eq lt-flt-int    (run (op2 "TermLt" (f-one) (n-term 1))) (("True"))))
        ($_08 (check-eq lt-int-flt-f  (run (op2 "TermLt" (n-term 2) (f-one))) (("False"))))
        ($_09 (check-eq lt-int-nil    (run (op2 "TermLt" (n-term 1) (expr ()))) (("True"))))
        ($_10 (check-eq lt-nil-sym    (run (op2 "TermLt" (expr ()) (sym "a"))) (("True"))))
        ($_11 (check-eq lt-sym-expr   (run (op2 "TermLt" (sym "a") (expr ((sym "a"))))) (("True"))))
        ($_12 (check-eq lt-expr-lex   (run (op2 "TermLt" (expr ((sym "a") (n-term 2))) (expr ((sym "a") (n-term 10))))) (("True"))))
        ($_13 (check-eq gt-expr-lex   (run (op2 "TermGt" (expr ((sym "b") (n-term 0))) (expr ((sym "a") (n-term 100))))) (("True"))))
        ($_14 (check-eq curried-lt    (run (expr ((expr (("Lit" ("TermLt")) (n-term 1))) (n-term 2)))) (("True"))))
        ($_15 (check-eq curried-ge    (run (expr ((expr (("Lit" ("TermGe")) (n-term 2))) (n-term 1)))) (("True")))))
   (println! (PART_1_TERM_ORDER_OK)))

; ---- Part 2: `AlphaUniqueOf` (`alpha-unique-atom` and `alpha-unique`) -------
; Open-variable terms are passed directly as values to `call` (matching
; `Quote`-held values at run time) so `value` does not unify raw unbound vars.
!(let* (($p1 (expr ((sym "pair") $x1 $x1)))
        ($p2 (expr ((sym "pair") $y1 $y1)))
        ($p3 (expr ((sym "pair") $u1 $v1)))
        ($r1 (eo-call "AlphaUniqueAtom" ((expr ($p1 $p2 $p3)))))
        ($_01 (check-eq au-atom-variants (=alpha $r1 ((expr ((expr ((sym "pair") $a $a)) (expr ((sym "pair") $b $c)))))) True))
        ($_02 (check-eq au-atom-ground   (run (op1 "AlphaUniqueAtom" (expr ((sym "a") (sym "b") (sym "a") (sym "c") (sym "b")))))
                                         ((expr ((sym "a") (sym "b") (sym "c"))))))
        ($_03 (check-eq au-atom-empty    (run (op1 "AlphaUniqueAtom" (expr ()))) ((expr ()))))
        ($_04 (check-eq au-atom-nonlist  (run (op1 "AlphaUniqueAtom" (n-term 5))) ((expr ()))))
        ($_05 (check-eq au-atom-sym      (run (op1 "AlphaUniqueAtom" (sym "foo"))) ((expr ()))))
        ($sr1 (run ("AlphaUniqueStream" ("Superpose" (tlist ((sym "a") (sym "b") (sym "a") (sym "c")))))))
        ($_06 (check-eq au-stream-ground $sr1 ((sym "a") (sym "b") (sym "c"))))
        ($sr2 (run ("AlphaUniqueStream" ("Superpose" (tlist (("Quote" (expr ((sym "f") $q1)))
                                                             ("Quote" (expr ((sym "f") $q2)))
                                                             ("Quote" (expr ((sym "g") $q3)))))))))
        ($_07 (check-eq au-stream-vars   (=alpha $sr2 ((expr ((sym "f") $a)) (expr ((sym "g") $b)))) True))
        ($_08 (check-eq au-stream-empty  (run ("AlphaUniqueStream" ("Empty"))) ())))
   (println! (PART_2_ALPHA_UNIQUE_OK)))

; ---- Part 3: `TraceOf` (`trace!`) -------------------------------------------
!(let* (($_r1 (reset-log))
        ($t1  (run ("TraceForm" (sym "before-two") ("Superpose" (tlist ((n-term 1) (n-term 2) (n-term 1)))))))
        ($l1  (get-state &trlog))
        ($_01 (check-eq trace-body-vals $t1 ((n-term 1) (n-term 2) (n-term 1))))
        ($_02 (check-eq trace-once-log  $l1 ((sym "before-two"))))
        ($_r2 (reset-log))
        ($t2  (run ("TraceForm" (sym "before-empty") ("Empty"))))
        ($l2  (get-state &trlog))
        ($_03 (check-eq trace-empty-val $t2 ()))
        ($_04 (check-eq trace-empty-log $l2 ((sym "before-empty"))))
        ($_r3 (reset-log))
        ($t3  (run ("TraceForm" ("Empty") ("TraceForm" (sym "forbidden") (n-term 9)))))
        ($l3  (get-state &trlog))
        ($_05 (check-eq trace-skip-val  $t3 ()))
        ($_06 (check-eq trace-skip-log  $l3 ()))
        ($_r4 (reset-log))
        ($t4  (run ("TraceForm" ("Superpose" (tlist ((sym "m1") (sym "m2"))))
                                ("Superpose" (tlist ((sym "v1") (sym "v2")))))))
        ($l4  (get-state &trlog))
        ($_07 (check-eq trace-multi-val $t4 ((sym "v1") (sym "v2") (sym "v1") (sym "v2"))))
        ($_08 (check-eq trace-multi-log $l4 ((sym "m1") (sym "m2"))))
        ($_r5 (reset-log))
        ($t5  (run ("Once" ("TraceForm" (sym "before-once") ("Superpose" (tlist ((sym "a") (sym "b"))))))))
        ($l5  (get-state &trlog))
        ($_09 (check-eq trace-once-val  $t5 ((sym "a"))))
        ($_10 (check-eq trace-once-only $l5 ((sym "before-once")))))
   (println! (PART_3_TRACE_OK)))

; ---- Part 4: `DeconsOf` -----------------------------------------------------
!(let* (($_01 (check-eq decons-list    (run (op1 "DeconsOp" (expr ((sym "a") (sym "b") (sym "c")))))
                                       ((expr ((sym "a") (expr ((sym "b") (sym "c"))))))))
        ($_02 (check-eq decons-single  (run (op1 "DeconsOp" (expr ((sym "a")))))
                                       ((expr ((sym "a") (expr ()))))))
        ($_03 (check-eq decons-nil     (run (op1 "DeconsOp" (expr ()))) ()))
        ($_04 (check-eq decons-atom    (run (op1 "DeconsOp" (n-term 5))) ())))
   (println! (PART_4_DECONS_OK)))

; ---- Part 5: Exchanged control, `basis:same-theory`, and count guard --------
!(let* (($ref (gslt:read-theory-in "tests/langdef/basis/ExtraOpsPrograms.module" "ExtraOpsLang" LNil))
        ($ex  (gslt:read-theory-in "tests/langdef/basis/ExtraOpsPrograms.module" "ExchangedTermOrder" LNil))
        ($_01 (check-eq exchanged-lt (collapse (ExchangedTermOrder:value (op2 "TermLt" (n-term 1) (n-term 2)))) (("False"))))
        ($_02 (check-eq same-eo-self (basis:same-theory $ref $ref ("call")) True))
        ($_03 (check-eq same-eo-rejects-exchanged (is-diff? (basis:same-theory $ex $ref ("call"))) True))
        ; Guard: 15 + 8 + 10 + 4 + 3 = 40 checks!
        ($_04 (check-eq total-eo-pass-count (get-state &eopass) 40)))
   (println! (PART_5_EXCHANGED_AND_COUNT_OK)))

!(println! (EXTRA_OPS_PASSED))
