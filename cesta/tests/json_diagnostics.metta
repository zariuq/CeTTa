; Structured diagnostics must identify the relevant ownership decision,
; source location and both sides of a failed contract.
!(import! &self "cesta_test.metta")

!(import! &self "diagnostic_test.metta")

(= (diag:at $doc $file)
   (ct:require (and (str:ends-with (diag:field $doc "file") $file)
                    (> (diag:number $doc "line") 0))
               (ExpectedLocation $file $doc)))

(= (diag:source $name $body $contract $include)
   (let* (($path (ct:file (str:concat $name ".cesta")))
          ($extra (if (== $contract "") "" (str:concat "\n      " $contract)))
          ($header (if (== $include "") "" (format-args "    (include {})\n" ((json:stringify $include)))))
          ($unit (str:join "" ("(cesta native-c/1 compact-c/2\n"
                               "  (unit\n"
                               "    (ownership (check-all)" $extra ")\n"
                               $header
                               "    (native " (json:stringify $body) ")))\n")))
          ($_write (ct:write $path $unit)))
     $path))

(= (diag:diagnostics $source $flags $exit)
   (let* (($head ((ct:cesta) "cc" "--json-diagnostics" "--cc" "gcc" "-std=c11"))
          ($command (append $head (append $flags ("-fsyntax-only" $source))))
          (($_out $err) (ct:run $command $exit)))
     $err))

(= (diag:error $path $flags $kind)
   (let* (($err (diag:diagnostics $path $flags nonzero))
          ($lines (filter-atom (str:split "\n" $err) $line (not (== (str:trim $line) ""))))
          ($_present (ct:require (> (size-atom $lines) 0) (NoDiagnostic $path)))
          ($all (map-atom $lines $line (diag:object $line)))
          ($first (car-atom $all))
          ($_error (diag:fields $first (("severity" "error") ("kind" $kind)))))
     $first))

(= (diag:loans)
   (let* (($source (diag:source "conflict"
              "int mutate(int *x) {\n    const int *r = x;\n    *x = 7;\n    return *r;\n}\n" "" ""))
          ($d (diag:error $source () "loan-conflict"))
          ($_write (diag:fields $d (("function" "mutate") ("permission" "exclusive"))))
          ($_loan (diag:number $d "loan"))
          ($_region (diag:number $d "region"))
          ($_here (diag:at $d "conflict.cesta"))
          ($range (diag:field $d "range"))
          ((JsonObject $pairs) $range)
          ($_size (ct:require (== (size-atom $pairs) 3) (UnexpectedRange $range)))
          ($_fields (map-atom ("root" "first" "count") $key (diag:field $range $key)))
          ($other (diag:field $d "conflict"))
          ($_shared (diag:fields $other (("permission" "shared"))))
          ($_borrow (diag:number $other "loan")))
     (diag:at $other "conflict.cesta")))

(= (diag:ownership)
   (let* (($_loan (diag:loans))
          ($call (diag:source "unchecked_call"
             "extern int mystery(int v);\nint caller(int v) { return mystery(v); }\n" "" ""))
          ($foreign (diag:error $call () "unchecked-call"))
          ($_call (diag:fields $foreign (("function" "caller") ("symbol" "mystery"))))
          ($body (str:join "" ("#include <stdlib.h>\nint bad_uaf(void) {\n"
                              "    int *p = (int *)malloc(sizeof(int));\n    if (!p) return 0;\n"
                              "    *p = 3;\n    free(p);\n    return *p;\n}\n")))
          ($release (diag:source "use_after_release" $body
                      "(allocator heap malloc free (obligation \"Standard heap allocator.\"))" ""))
          ($move (diag:error $release () "use-after-move"))
          ($_move (diag:fields $move (("function" "bad_uaf"))))
          ($_inc (ct:mkdir (ct:file "inc")))
          ($_header (ct:write (ct:file "inc/bad.h") "int f(int *p);\n"))
          ($_bad (ct:write (ct:file "inc/bad.h.ownership") "(cesta ownership-interface/1\n  (bogus-clause f))\n"))
          ($include (diag:source "bad_iface" "int f(int *p) { return *p; }\n" "" "bad.h"))
          ($d (diag:error $include ((str:concat "-I" (ct:file "inc"))) "contract-error"))
          ($_origin (diag:at $d "bad.h.ownership"))
          ($_line (diag:fields $d (("line" 2))))
          ($valid (diag:source "good" "int add_one(int *p) { *p += 1; return *p; }\n" "" ""))
          ($err (diag:diagnostics $valid () 0)))
     (ct:require (== (str:trim $err) "") (UnexpectedWarning $err))))

(= (diag:checked)
   (let* (($check ((ct:cesta) "checked" "check" "--json"))
          ($example (ct:source "checked/examples/CopySpan.cesta"))
          (($yes $_e) (ct:run (append $check ($example)) 0))
          ($good (diag:object $yes))
          ($_clean (diag:fields $good (("format" "cesta.checked.v1") ("ok" true) ("diagnostics" (JsonArray ())))))
          ($_count (ct:require (> (diag:number $good "functions") 0) (MissingFunctions $good)))
          ($file (ct:file "bad_checked.cesta"))
          ($_write (ct:write $file (str:join "" (
              "(cesta checked-c/1\n  (module bad\n    (fn bad_write ((src (read u8))) u8\n"
              "      (store src 0 1)\n      (return 0))))\n"))))
          (($no $_why) (ct:run (append $check ($file)) nonzero))
          ($bad (diag:object $no))
          ($_refused (diag:fields $bad (("format" "cesta.checked.v1") ("ok" false))))
          ($single (diag:one $bad))
          ($_severity (diag:fields $single (("severity" "error")))))
     (diag:at $single "bad_checked.cesta")))

(= (diag:contracts $name $body $contract $include)
   (let* (($label (str:concat "lc/" $name))
          ($source (diag:source $label $body $contract $include))
          ($path (ct:file (str:concat $label ".contracts")))
          ($options (if (== $include "") () ((str:concat "-I" (ct:file "lc")))))
          ($head ((ct:cesta) "cc" "--cc" "gcc" "--contracts" $path "-std=c11"))
          ($_check (ct:run (append $head (append $options ("-fsyntax-only" $source))) 0)))
     $path))

(= (diag:link $def $use $accept)
   (let* (($args ((ct:cesta) "link-check" "--json" "--program" "demo" $def $use))
          (($out $_error) (ct:run $args (if $accept 0 nonzero)))
          ($doc (diag:object $out))
          ($_format (diag:fields $doc (("format" "cesta.link-check.v1") ("ok" $accept) ("program" "demo")))))
     $doc))

(= (diag:links)
   (let* (($_dir (ct:mkdir (ct:file "lc")))
          ($_h (ct:write (ct:file "lc/api.h") "const int *peek(const int *x);\nvoid reset_u(int *x);\n"))
          ($_ownership (ct:write (ct:file "lc/api.h.ownership") (str:join "" (
               "(cesta ownership-interface/1\n  (function peek (returns-borrow 0 nullable))\n"
               "  (unchecked reset_u (obligation \"Writes zero.\")))\n"))))
          ($def (diag:contracts "def"
             "const int *peek(const int *x) { return x; }\nvoid reset_u(int *x) { *x = 0; }\n" "" "api.h"))
          ($use (diag:contracts "use"
             "int run(int *x) { const int *p = peek(x); int v = p ? *p : 0; reset_u(x); return v; }\n" "" "api.h"))
          ($ok (diag:link $def $use true))
          ($_clear (diag:fields $ok (("diagnostics" (JsonArray ())))))
          ($_units (diag:fields (diag:field $ok "summary")
                       (("units" 2) ("checked_calls" 1) ("unchecked" 1) ("mismatches" 0))))

          ($bad (diag:contracts "bad_use"
             "const int *peek(const int *x);\nint run(int *x) { const int *p = peek(x); return *p; }\n"
             "(foreign peek (returns-borrow 0) (obligation \"Non-null peek.\"))" ""))
          ($no (diag:link $def $bad false))
          ($_mismatch (diag:fields (diag:field $no "summary") (("mismatches" 1))))
          ($d (diag:one $no))
          ($_failed (diag:fields $d (("severity" "error") ("kind" "link-contract-mismatch")
                                     ("symbol" "peek") ("what" "ownership contract"))))
          ($_site (ct:require (str:ends-with (diag:field (diag:field $d "call") "file") "bad_use.cesta") $d))
          ($_def (ct:require (str:ends-with (diag:field (diag:field $d "definition") "file") "def.cesta") $d))

          ($warn (diag:contracts "warn_use"
             "void reset_u(int *x);\nvoid run(int *x) { reset_u(x); }\n"
             "(foreign reset_u (nullable 0) (obligation \"Ignores null.\"))" ""))
          ($advice (diag:link $def $warn true))
          ($_difference (diag:fields (diag:field $advice "summary") (("differing" 1))))
          ((JsonArray (cons $warning $_rest)) (diag:field $advice "diagnostics")))
     (diag:fields $warning (("severity" "warning") ("kind" "link-unchecked-difference") ("symbol" "reset_u")))))

(= (diag:main)
   (let* (($_ownership (diag:ownership))
          ($_checked (diag:checked))
          ($_linked (diag:links)))
     (Passed "Structured JSON diagnostics passed ownership, checked C and cross-unit contract controls.")))

!(ct:begin "json-diagnostics")
!(ct:check (collapse (diag:main)))
