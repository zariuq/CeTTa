; HE dialect specification for the shared lib/lang_core.metta + lib/lang.metta shim.
; Verifies all 5 HE lang-dialect:* hooks, .module notation, portable package
; admission/compile routing, and zero unevaluated car-atom/cdr-atom/cons-atom
; or Atom-constructor leaks.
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
   ((lang-internal:language CHR) (lang-internal:language Datalog))
   (CHR Datalog))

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

; ---- 4. Hook #3: lang-dialect:try-parse (valid + HE Error caught by case) ----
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

; ---- 5. Hook #4: lang-dialect:init-compiler-space (distinct $_1/$_2, no duplicate $_) ----
!(he-check init-compiler-space-distinct-vars
   (collapse (match &self (= (lang-dialect:init-compiler-space $s) $body)
               (== (get-metatype $body) Expression)))
   (True))

!(he-check init-compiler-space-fresh-space-guard
   (case (lang-dialect:init-compiler-space (new-space))
     (((Error $call $reason) ok)
      ($other (bad $other))))
   ok)

; ---- 6. Fixed HE Atom-arg primitive & constructor evaluation sites ----
!(he-check strict-cadr
   (lang-internal:cadr (alpha beta gamma))
   beta)

!(he-check strict-cons
   (lang-internal:cons (+ 1 2) (lang-internal:cons (+ 3 4) ()))
   (3 7))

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

; ---- 7. REPL fault preservation & print ----
!(he-check repl-print-empty
   (lang-internal:repl-print ())
   ())

!(he-check repl-results-error-as-data
   (collapse (lang-internal:repl-results (Error call boom)))
   (()))

; ---- 8. Hook #5: lang-dialect:is-space? in HE ----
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
