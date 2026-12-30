; The allowlist combines unscoped names with file-qualified counts.
; The temporary project keeps the enum-use suffix for path matching.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")
!(import! &self "table_cases.metta")

(= (enum:allow)
   "# Dialect branch allowlist
evasions.c:direct_eq 3  # inline comment
macro_hidden 2
enum-use/evasions.c:cast_and_alias 4
evasions.c:truthiness 2
evasions.c:switches 4
unrelated_other.c:other_fn 99\n")

(= (enum:fixtures $dir)
   (let* (($files ("langs.data" "langs.export" "helper.h" "clean.c" "evasions.c" "no_enum.c"))
          ($_copies (map-atom $files $name (table:copy $dir "enum-use" $name)))
          ($spec (fixture:path $dir "langs.export"))
          ($header (fixture:path $dir "langs.h"))
          ($_exported (table:run ("export-header" $spec "-o" $header)))
          ($_allow (fixture:save $dir "allow.txt" (enum:allow)))
          ($_loose (fixture:save $dir "loose.txt" (ct:replace-once (enum:allow) "direct_eq 3" "direct_eq 4"))))
     (fixture:save $dir "tight.txt" (ct:replace-once (enum:allow) "switches 4" "switches 3"))))

(= (enum:compile $cc $dir $name)
   (let* (($unit (fixture:path $dir (str:concat $name ".c")))
          ($out (fixture:path $dir (format-args "{}-{}.o" ($name $cc))))
          ($flags (cons-atom $cc (table:flags))))
     (ct:run (append $flags ("-I" $dir "-c" $unit "-o" $out)) 0)))

(= (enum:argv $cc $dir $unit $mode $options)
   (let* (($source (fixture:path $dir $unit))
          ($include (str:concat "-I" $dir))
          ($args (append ("enum-use" $mode "TestLangId") $options)))
     (append $args ("--cc" $cc "-std=c11" $include $source))))

(= (enum:inventory $cc $dir)
   (let* (($opts ("--enclosing" "--branch-context"))
          ($clean (table:run (enum:argv $cc $dir "clean.c" "--forbid-enum-compare"
                                         (append $opts ("--require-enum")))))
          ($_safe (table:need clean $clean
                   ("(declared true) (sites 1) (comparisons 0)"
                    "(site value \"LANG_HE\" (fn \"clean_caller\") (context call-arg)")))
          ($headers (table:run (enum:argv $cc $dir "clean.c" "--enum" (append $opts ("--include-headers")))))
          ($_headers (table:need headers $headers
                      ("(fn \"lang_bool_repr\")" "(fn \"lang_is_relational\")" "(comparisons 6)")))
          ($inventory (table:run (enum:argv $cc $dir "evasions.c" "--enum" $opts)))
          ($_caught (table:need evasions $inventory
            ("(declared true) (sites 15) (comparisons 15)"
             "(site compare-eq \"LANG_PETTA\" (fn \"macro_hidden\") (context if-cond)"
             "(macro \"IS_PETTA\")"
             "(site compare-bool \"<enum-expr>\" (fn \"macro_hidden\") (context if-cond)"
             "(macro \"IS_HE_NEG\")"
             "(site switch-case \"<int-case>\" (fn \"switches\") (context switch-case)"
             "(site switch \"<enum-expr>\" (fn \"switches\") (context switch-cond)"
             "(site switch-case \"LANG_PRIME\" (fn \"switches\") (context switch-case)")))
          ($errors (table:reject (enum:argv $cc $dir "evasions.c" "--forbid-enum-compare" ("--quiet"))))
          ($functions ("direct_eq" "macro_hidden" "cast_and_alias" "truthiness" "switches"))
          ($messages (map-atom $functions $fn (format-args "forbidden TestLangId comparison in {}:" ($fn)))))
     (table:need forbidden $errors $messages)))

(= (enum:policy $cc $dir $name $extra)
   (let $path (fixture:path $dir $name)
     (enum:argv $cc $dir "evasions.c" "--forbid-enum-compare" (append ("--allowlist" $path "--quiet") $extra))))

(= (enum:compiler $cc $dir)
   (let* (($_units (map-atom ("clean" "evasions" "no_enum") $name (enum:compile $cc $dir $name)))
          ($_sites (enum:inventory $cc $dir))
          ($_exact (table:run (enum:policy $cc $dir "allow.txt" ("--ratchet"))))
          ($_relaxed (table:run (enum:policy $cc $dir "loose.txt" ())))
          ($over (table:reject (enum:policy $cc $dir "loose.txt" ("--ratchet"))))
          ($_ratchet (table:need loose $over ("ratchet: direct_eq")))
          ($under (table:reject (enum:policy $cc $dir "tight.txt" ())))
          ($_limit (table:need tight $under ("forbidden TestLangId comparison in switches: found 4, allowed 3")))
          ($none (fixture:path $dir "no_enum.c"))
          ($base ("enum-use" "--forbid-enum-compare" "TestLangId"))
          ($tail ("--quiet" "--cc" $cc "-std=c11" $none))
          ($_optional (table:run (append $base $tail)))
          ($_required (table:reject (append $base (cons-atom "--require-enum" $tail)))))
     $cc))

(= (enum:bad-allowlists)
   (("missing-count" "fn_only\n") ("negative-count" "fn -1\n") ("non-numeric" "fn abc\n")
    ("extra-token" "fn 1 2\n") ("empty-file" ":fn 1\n") ("empty-fn" "a.c: 1\n")
    ("duplicate" "a.c:fn 1\na.c:fn 2\n")))

(= (enum:refuse $dir $source ($name $text))
   (let $file (fixture:save $dir (format-args "bad-allow-{}.txt" ($name)) $text)
     (table:reject ("enum-use" "--forbid-enum-compare" "DirectTag" "--allowlist" $file "--quiet" $source))))

(= (enum:preprocessed $dir)
   (let* (($source (fixture:save $dir "direct.c"
                    "enum DirectTag { DT_A = 0, DT_B = 1 };\nint f(enum DirectTag t) { return t == DT_B ? 1 : 0; }\n"))
          ($sites (table:run ("enum-use" "--enum" "DirectTag" "--enclosing" "--branch-context" $source)))
          ($_seen (table:need direct $sites ("(declared true) (sites 1) (comparisons 1)"
                                "(site compare-eq \"DT_B\" (fn \"f\") (context ternary-cond)")))
          ($_forbidden (table:reject ("enum-use" "--forbid-enum-compare" "DirectTag" "--quiet" $source)))
          ($bad (map-atom (enum:bad-allowlists) $row (enum:refuse $dir $source $row)))
          ($allow (fixture:path $dir "allow.txt"))
          ($_ratchet (table:reject ("enum-use" "--ratchet" $source)))
          ($_allow (table:reject ("enum-use" "--enum" "DirectTag" "--allowlist" $allow $source)))
          ($_ambiguous (table:reject ("enum-use" "--enum" "A" "--forbid-enum-compare" "B" $source)))
          ($_complete (ct:require (== (size-atom $bad) 7) (MissingAllowlistChecks $bad))))
     (size-atom $bad)))

(= (enum:suite)
   (let* (($dir (fixture:dir "enum-use"))
          ($_prepared (enum:fixtures $dir))
          ($compilers (map-atom ("gcc" "clang") $cc (enum:compiler $cc $dir)))
          ($count (enum:preprocessed $dir))
          ($checks ("table-accessor header exemption" "macro-hidden comparisons" "cast & typedef evasion"
                    "boolean truthiness" "switch/case + raw int case + default-only switch"
                    "nested unrelated switch" "shadowed locals & comments & #if 0"
                    "FILE:FUNC allowlist & ratchet" "require-enum" "preprocessed mode"))
          ($report (JsonObject ((JsonPair "compilers" (JsonArray $compilers)) (JsonPair "evasions_caught" 15)
                                (JsonPair "allowlist_refusals" $count) (JsonPair "checks" (JsonArray $checks)))))
          ($_summary (ct:summary "enum-use/summary.json" $report)))
     (Passed "Cesta enum-use caught 15 comparison sites, cleared the clean caller and rejected seven malformed allowlists")))

!(ct:begin "enum-use")
!(ct:check (collapse (enum:suite)))
