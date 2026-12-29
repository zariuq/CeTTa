; HE dialect specification for the shared lib/lang_core.metta + lib/lang.metta shim.
; Verifies all 6 HE lang-dialect:* hooks, .module notation, portable package
; admission/compile routing, zero unevaluated car-atom/cdr-atom/cons-atom
; or Atom-constructor leaks, and live HE MeTTa-IL execution (FullLambda,
; absent_judgments, and bounded_plans).
!(import! &self lang)

(= (he-check $label $got $expected)
   (if (== $got $expected)
     (println! (PASS $label))
     (let $_ (println! (FAIL $label got $got expected $expected))
       (Error he-check-failed $label))))

; ---- 1. Hook #1: lang-dialect:resolve-state & lang:use state binding ----
!(lang:use arith_h "langdef/definitions/ho/BinArithText.module" "ArithText")

!(he-check resolve-state-bound
   (case (lang-dialect:resolve-state arith_h)
     (((LangDefinitionV1 (LangPageV1 $n "arith_h" "langdef/definitions/ho/BinArithText.module" "ArithText" any)) ok)
      ($other (bad $other))))
   ok)

!(he-check resolve-state-symbol
   (lang-dialect:resolve-state NotAStateSymbol)
   NotAStateSymbol)

!(he-check resolve-state-grounded-nonstate
   (lang-dialect:resolve-state 42)
   42)

!(he-check language-presets
   ((lang-internal:language MeTTaIL) (lang-internal:language CHR) (lang-internal:language Datalog))
   (MeTTaIL CHR Datalog))

; ---- 2. .module notation via lang:load / lang:use / lang:at / parse / repr / show ----
!(he-check parse-zero
   (lang:parse (lang:at arith_h ("Digits")) "Zero")
   ("Zero"))

!(he-check repr-zero
   (lang:repr (lang:at arith_h ("Digits")) ("Zero"))
   "Zero")

!(he-check parse-odd-zero
   (lang:parse (lang:at arith_h ("Digits")) "Odd Zero")
   ("Odd" ("Zero")))

!(he-check repr-odd-zero
   (lang:repr (lang:at arith_h ("Digits")) ("Odd" ("Zero")))
   "Odd Zero")

!(he-check quasiquote-zero
   arith_h#"Zero"#
   ("Zero"))

!(he-check show-term
   (let $shown (lang:show (lang:at arith_h ("Digits")) (result ("Zero")))
     (repr $shown))
   "(result arith_h#\"Zero\"#)")

!(lang:use prog_h "tests/langdef/notation/lists.module" "Program")
!(he-check lists-roundtrip
   (let* (($stmt (lang:at prog_h ("Statement")))
          ($t (lang:parse $stmt r#"print 1, 1 then print 1"#))
          ($s (lang:repr $stmt $t)))
     (== (lang:parse $stmt $s) $t))
   True)

; ---- 3. Hook #2: lang-dialect:compile-native + portable package lang:def ----
!(he-check lang-def-invalid
   (case (lang:def NotAPackage)
     (((LangDefinitionUnadmittedV1 NotAPackage $why) ok)
      ($other (bad $other))))
   ok)

!(he-check compile-native-hook
   (case (lang:compile (LangDefinitionUnadmittedV1 bad test) "x")
     (((Error __cetta_lib_module_compile_language_v1 $msg) ok)
      ($other (bad $other))))
   ok)

!(he-check admit-report-unadmitted-non-mil
   (case (lang:admit-report (LangDefinitionUnadmittedV1 bad test))
     (((MilAdmitReportV1 Unadmitted ((LangDefinitionUnadmittedV1 bad test))) ok)
      ($other (bad $other))))
   ok)

; ---- 4. Hook #3: lang-dialect:try-import-mil installed in HE shim ----
!(he-check try-import-mil-defined
   (collapse (match &self (= (lang-dialect:try-import-mil) $body) $body))
   ((import! &self metta_il)))

; ---- 5. Hook #4: lang-dialect:try-parse (valid + HE Error caught by case) ----
!(he-check try-parse-valid
   (lang-dialect:try-parse "(apply 0)")
   (apply 0))

!(he-check try-parse-symbol
   (lang-dialect:try-parse "show")
   show)

!(he-check try-parse-malformed
   (case (lang-dialect:try-parse "(")
     (((Error $call ParseFailed) ok)
      ($other (bad $other))))
   ok)

; ---- 6. Hook #5: lang-dialect:init-compiler-space (distinct $_1/$_2, no duplicate $_) ----
!(he-check init-compiler-space-distinct-vars
   (collapse (match &self (= (lang-dialect:init-compiler-space $s) $body)
               (== (get-metatype $body) Expression)))
   (True))

!(he-check init-compiler-space-fresh-space-guard
   (case (lang-dialect:init-compiler-space (new-space))
     (((Error $call $reason) ok)
      ($other (bad $other))))
   ok)

; ---- 7. All 15+ fixed HE Atom-arg primitive & constructor evaluation sites ----
!(he-check strict-cadr
   (lang-internal:cadr (alpha beta gamma))
   beta)

!(he-check strict-cons
   (lang-internal:cons (+ 1 2) (lang-internal:cons (+ 3 4) ()))
   (3 7))

!(he-check stats-entry-finished-false
   (lang-internal:stats-entry-incomplete? (finished false))
   True)

!(he-check stats-entry-cycle-true
   (lang-internal:stats-entry-incomplete? (cycle true))
   True)

!(he-check stats-entry-finished-true
   (lang-internal:stats-entry-incomplete? (finished true))
   False)

!(he-check stats-list-incomplete
   (lang-internal:stats-incomplete? (stats (work 10) (finished false) (cycle false)))
   True)

!(he-check stats-list-complete
   (lang-internal:stats-incomplete? (stats (work 10) (finished true) (cycle false)))
   False)

!(he-check guard-completion-unfinished
   (case (lang-internal:guard-completion
           (MilCompleteV1 (a) (stats (work 1) (finished false) (cycle false)))
           retry-token)
     (((MilPendingV1 retry-token (a) $s) ok)
      ($other (bad $other))))
   ok)

!(he-check guard-completion-finished
   (case (lang-internal:guard-completion
           (MilCompleteV1 (a) (stats (work 1) (finished true) (cycle false)))
           retry-token)
     (((MilCompleteV1 (a) $s) ok)
      ($other (bad $other))))
   ok)

!(he-check unquote-atom-quoted
   (lang-internal:unquote-atom (quote (add-rule foo)))
   (add-rule foo))

!(he-check unquote-atom-plain
   (lang-internal:unquote-atom plain-atom)
   plain-atom)

!(he-check number-items-no-cons-leak
   (lang-internal:number-items (alpha beta gamma) 0)
   ((0 alpha) (1 beta) (2 gamma)))

!(he-check show-numbered-steps-no-cons-leak
   (let $steps (lang-internal:show-numbered-steps
                 (lang:at arith_h ("Digits"))
                 ((0 ("Zero")) (1 ("Odd" ("Zero")))))
     (repr $steps))
   "((0 arith_h#\"Zero\"#) (1 arith_h#\"Odd Zero\"#))")

!(he-check snoc-list-no-cons-leak
   (lang-internal:snoc-list (a b) c)
   (a b c))

!(he-check reverse-list-no-cons-leak
   (lang-internal:reverse-list (a b c))
   (c b a))

!(he-check explore-render-list-no-cons-leak
   (lang-internal:explore-render-list arith_h "Digits" (("Zero") ("Odd" ("Zero"))))
   ("Zero" "Odd Zero"))

!(he-check freeze-inputs-decons-no-cons-leak
   (lang-internal:freeze-inputs ((edge "a" 1) flag ()))
   ((SourceCapturedInputV1 "edge" "(edge \"a\" 1)\n")
    (SourceCapturedInputV1 "flag" "flag\n")
    SourceUnrelatedOccurrenceV1))

!(he-check host-atoms-decons-no-cons-leak
   (lang-internal:host-atoms
     ((JsonObject ((JsonPair "symbol" "foo")))
      (JsonObject ((JsonPair "string" "bar")))))
   (LangValuesV1 (foo "bar")))

!(he-check output-symbol-cons-no-leak
   (lang-internal:output
     (JsonObject
       ((JsonPair "relation" "edge")
        (JsonPair "values" (JsonArray ((JsonObject ((JsonPair "kind" "string") (JsonPair "value" "a")))))))))
   (LangValueV1 (edge "a")))

; ---- 8. Pure explorer commands & script (zero Atom-constructor eval leaks in HE) ----
!(he-check explore-script-he-no-leaks
   (let* (($s0 (LangExplorerV1 arith_h "Digits" ("Zero") ()))
          ($run (lang:explore-script $s0 (show term history back (unknown-cmd 1)))))
     (case $run
       (((LangExploreScriptV1
           ("Zero" ("Zero") ("Zero") (LangExploreAtRootV1) (LangExploreUnknownCmdV1 (unknown-cmd 1)))
           (LangExplorerV1 $l "Digits" ("Zero") ())) ok)
        ($other (bad $other)))))
   ok)

; ---- 9. REPL fault preservation & print ----
!(he-check repl-print-empty
   (lang-internal:repl-print ())
   ())

!(he-check repl-results-error-as-data
   (collapse (lang-internal:repl-results (Error call boom)))
   (()))

; ---- 10. Hook #6: lang-dialect:is-space? in HE ----
!(he-check is-space-self
   (lang-dialect:is-space? &self)
   True)

!(he-check is-space-new
   (lang-dialect:is-space? (new-space))
   True)

!(he-check is-space-nonspace-expr
   (lang-dialect:is-space? ("Ok"))
   False)

!(he-check is-space-nonspace-number
   (lang-dialect:is-space? 200)
   False)

!(he-check is-space-nonspace-state
   (lang-dialect:is-space? arith_h)
   False)

; ---- 11. Live HE MeTTa-IL execution: FullLambda (native-R4-ho), absent_judgments (native-R2), BoundedPlans ----
!(let* (($fl (lang:load "tests/tcalc/modules/gslt/FullLambda.module" "FullLambda"))
        ($term (lang:parse $fl "(lam x. x) ok"))
        ($steps (lang:steps $fl $term))
        ($ev2 (lang:eval $fl $term))
        ($ev3 (lang:eval $fl $term 200))
        ($_1 (he-check full-lambda-steps-he $steps ((0 ("Ok")))))
        ($_2 (he-check full-lambda-eval-2arg-he
               (case $ev2
                 (((MilCompleteV1 (("Ok")) (stats (lane native-R4-ho) (work $w1) (finished true) (cycle false))) ok)
                  ($o1 (bad $o1))))
               ok))
        ($_3 (he-check full-lambda-eval-3arg-he
               (case $ev3
                 (((MilCompleteV1 (("Ok")) (stats (lane native-R4-ho) (work $w2) (finished true) (cycle false))) ok)
                  ($o2 (bad $o2))))
               ok)))
   ok)

!(let* (($aj (lang:load "tests/tcalc/absent_judgments.module" "Table"))
        ($qa (lang:query $aj all 200 (kindOf ("A") $k1)))
        ($qc (lang:query $aj all 200 (kindOf ("C") $k2)))
        ($_1 (he-check absent-judgments-listed-he
               (case $qa
                 (((MilCompleteV1 (("One")) (stats (lane native-R2) (work $w1) (finished true) (cycle false))) ok)
                  ($o1 (bad $o1))))
               ok))
        ($_2 (he-check absent-judgments-default-he
               (case $qc
                 (((MilCompleteV1 (("Other")) (stats (lane native-R2) (work $w2) (finished true) (cycle false))) ok)
                  ($o2 (bad $o2))))
               ok)))
   ok)

!(let* (($bp (lang:load "tests/metta_il/fixtures/bounded_plans.module" "Plans"))
        ($once-0 (lang:query $bp once 0 (plans _)))
        ($once-2 (lang:resume $once-0 2))
        ($at2-0 (lang:query $bp (at-most 2) 0 (plans _)))
        ($at2-2 (lang:resume $at2-0 2))
        ($all-0 (lang:query $bp all 0 (plans _)))
        ($all-2 (lang:resume $all-0 2))
        ($all-50 (lang:resume $all-2 50))
        ($_1 (he-check bounded-plans-once-resume-he
               (case $once-2
                 (((MilCompleteV1 $a1 $s1) (== (size-atom $a1) 1))
                  ($o1 (bad $o1))))
               True))
        ($_2 (he-check bounded-plans-at-most-2-resume-he
               (case $at2-2
                 (((MilCompleteV1 $a2 $s2) (== (size-atom $a2) 2))
                  ($o2 (bad $o2))))
               True))
        ($_3 (he-check bounded-plans-all-pending-at-2-he
               (case $all-2
                 (((MilPendingV1 $c3 $p3 $s3) (lang-internal:stats-incomplete? $s3))
                  ($o3 (bad $o3))))
               True))
        ($_4 (he-check bounded-plans-all-complete-at-50-he
               (case $all-50
                 (((MilCompleteV1 $a4 $s4) (== (size-atom $a4) 8))
                  ($o4 (bad $o4))))
               True)))
   ok)

; ---- 12. Shared cursor-alias forwarding in HE (w10 Catch #8) ----
!(lang:use planset_h "tests/metta_il/fixtures/bounded_plans.module" "Plans")
!(let* (($p (lang:query planset_h (at-most 5) 0 (plans $x)))
        ($q (lang:resume $p 2))
        ($s-mid (lang:resume $p 0))
        ($r (lang:resume $q 50))
        ($s (lang:resume $p 0))
        ($_1 (he-check alias-p-pending-0-he
               (case $p
                 (((MilPendingV1 $c1 $p1 $st1) (size-atom $p1))
                  ($o1 (bad $o1))))
               0))
        ($_2 (he-check alias-q-pending-3-he
               (case $q
                 (((MilPendingV1 $c2 $p2 $st2) (size-atom $p2))
                  ($o2 (bad $o2))))
               3))
        ($_3 (he-check alias-p-mid-0-latest-3-he
               (case $s-mid
                 (((MilPendingV1 $c3 $p3 $st3) (size-atom $p3))
                  ($o3 (bad $o3))))
               3))
        ($_4 (he-check alias-r-complete-5-he
               (case $r
                 (((MilCompleteV1 $a4 $st4) (size-atom $a4))
                  ($o4 (bad $o4))))
               5))
        ($_5 (he-check alias-p-after-complete-0-he
               (case $s
                 (((MilCompleteV1 $a5 $st5) (size-atom $a5))
                  ($o5 (bad $o5))))
               5))
        ($_6 (he-check alias-r-eq-s-he (== $r $s) True)))
   ok)

; ---- 13. Explicit input space on MIL refuses honestly in HE (never silently dropped) ----
!(let* (($fl (lang:load "tests/tcalc/modules/gslt/FullLambda.module" "FullLambda"))
        ($term (lang:parse $fl "(lam x. x) ok"))
        ($in (new-space))
        ($_add (add-atom $in (Fact 1)))
        ($out (new-space))
        ($_e3 (he-check mil-eval-explicit-in-3arg-he
                (case (lang:eval $fl $in $term)
                  (((MilUnadmittedV1 (UnsupportedExplicitInputSpace lang:eval $sp)) ok)
                   ($other (bad $other))))
                ok))
        ($_e4 (he-check mil-eval-explicit-in-4arg-he
                (case (lang:eval $fl $in 200 $term)
                  (((MilUnadmittedV1 (UnsupportedExplicitInputSpace lang:eval $sp)) ok)
                   ($other (bad $other))))
                ok))
        ($_r4 (he-check mil-run-explicit-in-4arg-he
                (case (lang:run $fl $in $out $term)
                  (((MilUnadmittedV1 (UnsupportedExplicitInputSpace lang:run $sp)) ok)
                   ($other (bad $other))))
                ok))
        ($_r5 (he-check mil-run-explicit-in-5arg-he
                (case (lang:run $fl $in $out 200 $term)
                  (((MilUnadmittedV1 (UnsupportedExplicitInputSpace lang:run $sp)) ok)
                   ($other (bad $other))))
                ok))
        ($_empty (he-check mil-run-explicit-in-out-empty-he (collapse (get-atoms $out)) ())))
   ok)
