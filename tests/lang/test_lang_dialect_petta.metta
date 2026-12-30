; PeTTa dialect specification for the shared lib/lang_core.metta + lib/petta/lang.metta shim.
; Verifies all 5 PeTTa lang-dialect:* hooks, portable CHR compilation/execution,
; .module notation, strict helpers, and fault handling.
!(import! &self lang)

; ---- 1. Hook #1: lang-dialect:resolve-state & lang:use state binding ----
!(lang:use arith_p "langdef/definitions/ho/BinArithText.module" "ArithText")

!(test
  (case (lang-dialect:resolve-state arith_p)
    (((LangDefinitionV1 (LangPageV1 $n "arith_p" "langdef/definitions/ho/BinArithText.module" "ArithText" any)) ok)
     ($other (bad $other))))
  ok)

!(test (lang-dialect:resolve-state NotAStateSymbol) NotAStateSymbol)
!(test (lang-dialect:resolve-state 42) 42)
!(test (lang-internal:language CHR) CHR)
!(test (lang-internal:language Datalog) Datalog)

; ---- 2. .module notation via lang:use + lang:at + lang:parse/repr/show ----
!(test (lang:parse (lang:at arith_p ("Digits")) "Zero") ("Zero"))
!(test (lang:repr (lang:at arith_p ("Digits")) ("Zero")) "Zero")
!(test (lang:parse (lang:at arith_p ("Digits")) "Odd Zero") ("Odd" ("Zero")))
!(test (lang:repr (lang:at arith_p ("Digits")) ("Odd" ("Zero"))) "Odd Zero")
!(test arith_p#"Zero"# ("Zero"))
!(test (repr (lang:show (lang:at arith_p ("Digits")) (result ("Zero")))) "(result arith_p#\"Zero\"#)")

; ---- 3. Hook #2 & #4: lang-dialect:compile-native + init-compiler-space via CHR ----
!(test (lang-dialect:init-compiler-space (new-space)) ())

!(let* (($chr (lang:load CHR))
        ($prog (lang:compile $chr "chr_constraint a/0, b/0. a <=> b."))
        ($in (new-space))
        ($_ (add-atom $in a))
        ($res (lang:eval $chr $in 200 $prog)))
   (test
     (case ($prog $res)
       ((((LangProgramV1 $plan) (LangCompleteV1 (b))) ok)
        ($other (bad $other))))
     ok))

; ---- 4. Hook #3: lang-dialect:try-parse (valid + malformed syntax recovery) ----
!(test (lang-dialect:try-parse "(apply 0)") (apply 0))
!(test (lang-dialect:try-parse "show") show)
!(test
  (case (lang-dialect:try-parse "(")
    (((Error $c $r) caught-parse-error)
     ($other (bad $other))))
  caught-parse-error)

; ---- 5. Hook #5: lang-dialect:is-space? ----
!(test (lang-dialect:is-space? &self) True)
!(test (lang-dialect:is-space? (new-space)) True)
!(test (lang-dialect:is-space? 42) False)

; ---- 6. Shared strict helpers & decons-based list operations ----
!(test (lang-internal:cadr (alpha beta gamma)) beta)
!(test (lang-internal:cons (+ 1 2) (lang-internal:cons (+ 3 4) ())) (3 7))
!(test (lang-internal:freeze-inputs ((edge "a" 1) flag ()))
       ((SourceCapturedInputV1 "edge" "(edge \"a\" 1)\n")
        (SourceCapturedInputV1 "flag" "flag\n")
        SourceUnrelatedOccurrenceV1))
!(test (lang-internal:host-atoms
         ((JsonObject ((JsonPair "symbol" "foo")))
          (JsonObject ((JsonPair "string" "bar")))))
       (LangValuesV1 (foo "bar")))
!(test (lang-internal:output
         (JsonObject
           ((JsonPair "relation" "edge")
            (JsonPair "values" (JsonArray ((JsonObject ((JsonPair "kind" "string") (JsonPair "value" "a")))))))))
       (LangValueV1 (edge "a")))

; ---- 7. REPL helper sanity ----
!(test (lang-internal:repl-print ()) ())
