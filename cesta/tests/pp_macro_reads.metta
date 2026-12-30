; Phase four observes a name even when expansion writes no tokens.
; A definition alone and an unreachable conditional do not read it.
!(import! &self "cesta_test.metta")

(= (reads:header)
   (str:join "\n" ("#ifndef CONFIG_H"
                   "#define CONFIG_H"
                   "#define CONFIG_USED_VAL 7"
                   "#define CONFIG_UNUSED_FLAG 0"
                   "#define CONFIG_EMPTY"
                   "#define CONFIG_PASTED 42"
                   "#define CONFIG_OPT_PYTHON 0"
                   "#define CONFIG_OPT_EMPTY"
                   "#define CONFIG_OPT_PASTED 99"
                   "#endif" "")))

(= (reads:unit)
   (str:join "\n" ("#include \"config.h\""
                   "#define JOIN(a, b) a ## b"
                   "#define EXPAND_JOIN(a, b) JOIN(a, b)"
                   "#ifdef CONFIG_UNSET_IFDEF"
                   "int never_a = 1;"
                   "#endif"
                   "#ifndef CONFIG_UNSET_IFNDEF"
                   "int taken_b = CONFIG_USED_VAL;"
                   "#endif"
                   "#if defined(CONFIG_UNSET_DEFINED) || CONFIG_IF_UNDEF"
                   "int never_c = 2;"
                   "#elif 0 && CONFIG_SHORT_CIRCUIT"
                   "int never_d = 3;"
                   "#endif"
                   "#if 0"
                   "#  ifdef CONFIG_SKIPPED_INNER"
                   "int never_e = CONFIG_SKIPPED_EXP;"
                   "#  endif"
                   "#  if CONFIG_SKIPPED_IF"
                   "#  endif"
                   "#endif"
                   "CONFIG_EMPTY"
                   "int pasted(void) { return EXPAND_JOIN(CONFIG_, PASTED); }" "")))

(= (reads:seen)
   (("CONFIG_EMPTY" "expanded" 1)
    ("CONFIG_H" "tested" 0)
    ("CONFIG_IF_UNDEF" "if-undef" 0)
    ("CONFIG_PASTED" "expanded" 1)
    ("CONFIG_UNSET_DEFINED" "tested" 0)
    ("CONFIG_UNSET_IFDEF" "tested" 0)
    ("CONFIG_UNSET_IFNDEF" "tested" 0)
    ("CONFIG_USED_VAL" "expanded" 1)))

(= (reads:absent)
   ("CONFIG_UNUSED_FLAG" "CONFIG_OPT_PYTHON" "CONFIG_OPT_EMPTY" "CONFIG_OPT_PASTED"
    "CONFIG_SKIPPED_INNER" "CONFIG_SKIPPED_EXP" "CONFIG_SKIPPED_IF" "CONFIG_SHORT_CIRCUIT"))

(= (reads:examples)
   (("unset_ifdef" "CONFIG_OPT_UNSET" "tested"
       "#ifdef CONFIG_OPT_UNSET\nint x;\n#endif\nint ok(void){return 0;}\n")
    ("if_defined_zero" "CONFIG_OPT_PYTHON" "expanded"
       "#include \"config.h\"\n#if CONFIG_OPT_PYTHON\nint x;\n#endif\nint ok(void){return 0;}\n")
    ("empty_macro_expand" "CONFIG_OPT_EMPTY" "expanded"
       "#include \"config.h\"\nCONFIG_OPT_EMPTY\nint ok(void){return 0;}\n")
    ("token_paste_rescan" "CONFIG_OPT_PASTED" "expanded"
       "#include \"config.h\"\n#define J(a,b) a##b\n#define EJ(a,b) J(a,b)\nint ok(void){return EJ(CONFIG_OPT_, PASTED);}\n")
    ("if_undef" "CONFIG_OPT_UNDEF_VAL" "if-undef"
       "#if CONFIG_OPT_UNDEF_VAL\nint x;\n#endif\nint ok(void){return 0;}\n")))

(= (reads:request $cc $extra $path)
   (let $include (str:concat "-I" (ct:work))
     (append ((ct:cesta) "pp") (append $extra ("--cc" $cc "-std=c11" $include $path)))))

(= (reads:guard $cc $path)
   (reads:request $cc ("--no-output" "--forbid-macro-prefix" "CONFIG_OPT_") $path))

(= (reads:audit $cc $source)
   (let* (($opts ("--no-output" "--macro-reads" "-" "--macro-prefix" "CONFIG_"))
          (($out $_warning) (ct:run (reads:request $cc $opts $source) 0))
          ($_seen (map-atom (reads:seen) ($name $kind $defined)
                   (let $entry (format-args "(macro {} (kinds {}) (defined {})" ($name $kind $defined))
                     (ct:require (ct:contains $out $entry) (MissingRead $cc $entry $out)))))
          ($_absent (map-atom (reads:absent) $name
                     (ct:require (not (ct:contains $out $name)) (UnexpectedRead $cc $name $out)))))
     (ct:run (reads:guard $cc $source) 0)))

(= (reads:negative ($label $name $kind $body))
   (let* (($file (ct:file (format-args "leak_{}.c" ($label))))
          ($_file (ct:write $file $body)))
     (map-atom ("gcc" "clang") $cc
       (let $err (ct:refuse (reads:guard $cc $file) "forbidden macro read")
         (ct:require (and (ct:contains $err $name) (ct:contains $err $kind)) ($cc $label $err))))))

(= (reads:main)
   (let* (($source (ct:file "audit_case.c"))
          ($_config (ct:write (ct:file "config.h") (reads:header)))
          ($_unit (ct:write $source (reads:unit)))
          ($_positives (map-atom ("gcc" "clang") $cc (reads:audit $cc $source)))
          ($_negatives (map-atom (reads:examples) $case (reads:negative $case)))
          ($out (ct:file "out.i"))
          ($report (ct:file "reads.sexp"))
          ($args ("-P" "-o" $out "--macro-reads" $report "--macro-prefix" "CONFIG_USED_"))
          ($_both (ct:run (reads:request "gcc" $args $source) 0))
          ($listed (ct:read $report))
          ($_expanded (ct:require (ct:contains (ct:read $out) "return 42;") "pasted macro did not expand"))
          ($_used (ct:require (ct:contains $listed "CONFIG_USED_VAL") $listed))
          ($_prefix (ct:require (not (ct:contains $listed "CONFIG_PASTED")) $listed)))
     (Passed "Phase-four macro reads, filtered reports and five forbidden-prefix cases passed with GCC and Clang.")))

!(ct:begin "pp-macro-reads")
!(ct:check (collapse (reads:main)))
