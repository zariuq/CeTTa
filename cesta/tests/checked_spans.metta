; Check the six typed span ABIs, including descriptors, ownership,
; imported calls, allocator identity and failure behavior.
!(import! &self "cesta_test.metta")
!(import! &self "checked_test.metta")
!(import! &self "span_test.metta")

(= (span:cases)
   (("call_element" "(array x u16 2) (call target x) (return)")
    ("borrow_element" "(array x u16 2) (borrow b (span u32 read) x) (return)")
    ("store_element" "(array x u16 2) (put x (usize 0) (u32 1)) (return)")
    ("write_read" "(array x u32 2) (borrow b (span u32 read) x) (call target b) (return)")
    ("alias" "(array x u32 2) (borrow a (span u32 write) x) (borrow b (span u32 read) x) (return)")
    ("double_move" "(array x u32 2) (move a x) (move b x) (return)")
    ("copy_owner" "(array x bool 2) (copy a x) (return)")
    ("ended_view" "(array x u64 2) (borrow a (span u64 read) x) (end a) (let v u64 (at a (usize 0))) (return)")
    ("free_borrowed" "(array x u32 2) (borrow a (span u32 read) x) (drop x) (return)")
    ("array_size_overflow" "(array x u64 1152921504606846976) (return)")
    ("unsupported_element" "(array x f32 2) (return)")
    ("unsupported_mode" "(borrow a (span u32 exclusive) missing) (return)")
    ("guard_namespace" "(array CESTA_CHECKED_u32_SPANS_DEFINED u32 2) (return)")
    ("nested_mode" "(array x u32 2) (borrow a (span u32 (span u8 read)) x) (return)")))

(= (span:reject $name $functions)
   (let $path (ck:save (format-args "bad-{}.cesta" ($name)) (span:document $functions))
     (ct:run ((ct:cesta) "checked" "check" $path) nonzero)))

(= (span:controls)
   (let* (($target "(fn target (params (x (span u32 write))) (returns unit) (effects) (body (return)))")
          ($bad (map-atom (span:cases) ($name $body)
                 (span:reject $name (str:join "" ($target "(fn test (params) (returns unit) (effects) (body " $body "))")))))
          ($returns (("escape" "(array x u32 2) (borrow local_view (span u32 read) x) (return local_view)")
                     ("return_element" "(return b)")))
          ($lifetime (map-atom $returns ($name $body)
                     (span:reject $name (str:join "" (
                       "(fn test (params (a (span u32 read)) (b (span u16 read)))\n"
                       "          (returns (span u32 read) from a) (effects) (body " $body "))")))))
          ($count (+ (size-atom $bad) (size-atom $lifetime)))
          ($_checked (ct:require (== $count 16) (MissingSpanControls $count))))
     $count))

(= (span:declaration ($e $_c $_value))
   (str:join "" ("(view " (span:descriptor $e) " data len read " $e ") "
                 "(foreign spans_first_" $e " (obligation \"Reads the typed initialized span; retains no pointer.\"))")))

(= (span:statement ($e $c $_value))
   (span:fill (str:join "" (
       "{c} data_{e}[2]={0,1}; {desc} view_{e}={data_{e},2}; "
       "{desc} copy_{e}={view_{e}.data,view_{e}.len}; "
       "if(spans_first_{e}(copy_{e})!=0)return 1;"))
      (("{e}" $e) ("{c}" $c) ("{desc}" (span:descriptor $e)))))

(= (span:native $include $contracts $code)
   (str:join "" ("(cesta native-c/1 compact-c/2 (unit " $include "(ownership (check-all) "
                 $contracts ") (native " (json:stringify $code) ")))")))

(= (span:mutants $prefix $text $extra $mutations)
   (map-atom $mutations ($name $old $new)
     (let* (($_match (ct:require (ct:contains $text $old) (UnknownMutation $prefix $name)))
            ($path (ck:save (format-args "{}-{}.cesta" ($prefix $name)) (ct:replace $text $old $new)))
            ($cmd (append ((ct:cesta) "cc" "--cc" "gcc" "-std=c11") (append $extra ("-fsyntax-only" $path)))))
       (ct:run $cmd nonzero))))

(= (span:views $export)
   (let* (($declarations (str:join " " (map-atom (span:elements) $e (span:declaration $e))))
          ($statements (str:join " " (map-atom (span:elements) $e (span:statement $e))))
          ($code (str:join "" ("int native_test(void){" $statements "return 0;}")))
          ($native (span:native "(include \"spans.h\") " $declarations $code))
          ($src (ck:save "native.cesta" $native))
          ($host (ck:save "native-host.c" (str:join "" (
                  "#include <stdlib.h>\nint native_test(void);\n"
                  "void spans_failure(void){_Exit(73);}\nvoid *spans_allocate(size_t n){return malloc(n);}\n"
                  "void spans_release(void *p){free(p);}\nint main(void){return native_test();}\n"))))
          ($_builds (map-atom ("gcc" "clang") $cc
                    (let* (($bin (ct:file (str:concat "native-" $cc)))
                           ($_build (ck:compile ((ct:cesta) "cc" "--cc" $cc) ("-std=c11" "-O2")
                                       ($src $export) $host $bin)))
                       (ct:run ($bin) 0)))))
     (span:mutants "native" $native ("-I" (ct:work))
       (("extent" "view_u32={data_u32,2}" "view_u32={data_u32,3}")
        ("overflow" "view_u64={data_u64,2}" "view_u64={data_u64,SIZE_MAX}")
        ("element" "cesta_read_u32_span data len read u32" "cesta_read_u32_span data len read u16")))))

(= (span:imported $export)
   (let* (($functions (str:join "" (
              "(fn forward (params (values (span u32 read))) (returns u32) (effects)\n"
              "   (body (return (call All_first_u32 values))))\n"
              "(fn transfer (params (values (span u32 own))) (returns (span u32 own)) (effects)\n"
              "   (body (return (call All_identity_u32 values))))")))
          ($text (span:module "relay" "(import \"spans.cesta\" as All)" $functions))
          ($file (ck:save "relay.cesta" $text))
          ($_h (ck:output $file "header" "relay.h"))
          ($c (ct:file "relay.c"))
          ($_c (ct:run ((ct:cesta) "export-c" $file "-o" $c) 0))
          ($host (ck:copy "span_import.c"))
          ($_both (map-atom ("gcc" "clang") $cc
                   (let* (($bin (ct:file (str:concat "relay-" $cc)))
                          ($_build (ck:compile ($cc) ("-std=c11" "-O2" "-Wall" "-Wextra" "-Werror")
                                              ($export $c) $host $bin)))
                     (ct:run ($bin) 0))))
          ($wrong (("element" "values (span u32 read)" "values (span u16 read)")
                   ("allocator" "(allocator spans_allocate spans_release)" "(allocator different_allocate different_release)"))))
     (map-atom $wrong ($name $old $new)
       (let $bad (ck:save (format-args "relay-{}.cesta" ($name)) (ct:replace-once $text $old $new))
         (ct:run ((ct:cesta) "checked" "check" $bad) nonzero)))))

(= (span:owners)
   (let* (($contract (str:join "" (
            "(allocator heap span_reserve span_dispose (obligation \"Fresh aligned allocation and matching release; null is permitted.\"))\n"
            "      (view WordBuffer data len write u32 (owns heap))")))
          ($text (span:native "" $contract (ct:read (ck:fixture "span_owner.c"))))
          ($file (ck:save "native-owner.cesta" $text))
          ($host (ck:save "native-allocator.c" (str:join "" (
            "#include <stdlib.h>\nvoid *span_reserve(size_t n){return malloc(n);}\n"
            "void span_dispose(void *p){free(p);}\n"))))
          ($_runs (map-atom ("gcc" "clang") $cc
                   (let* (($bin (ct:file (str:concat "native-owner-" $cc)))
                          ($_link (ct:run ((ct:cesta) "cc" "--cc" $cc "-std=c11" "-O2" $file $host "-o" $bin) 0)))
                     (ct:run ($bin) 0)))))
     (span:mutants "native-owner" $text ()
       (("double-move" "span_dispose(moved.data);"
                       "WordBuffer copied = buffer; span_dispose(copied.data); span_dispose(moved.data);")
        ("short-owner" "{data, 3}" "{data, 2}")))))

(= (span:checks $template ($e $ctype $n))
   (let* (($v (if (== $e "bool") "true" (format-args "UINT64_C({})" ($n))))
          ($fields (("{e}" $e) ("{ctype}" $ctype) ("{desc}" (span:descriptor $e)) ("{value}" $v)))
          ($expanded (span:fill $template $fields)))
     (ct:replace (ct:replace $expanded "{{" "{") "}}" "}")))

(= (span:host)
   (let* (($template (ct:read (ck:fixture "span_checks.c.inc")))
          ($checks (str:join "\n" (map-atom (span:elements) $e (span:checks $template $e))))
          ($source (ct:read (ck:fixture "spans_main.c"))))
     (ck:save "host.c" (ct:replace-once $source "/* Checks for each scalar element. */" $checks))))

(= (span:build $cc $driver $file $host $name)
   (let* (($output (ct:file (str:concat $cc $name)))
          ($_built (ck:compile $driver ("-std=c11" "-O2" "-Wall" "-Wextra" "-Werror")
                               ($file) $host $output))
          ($_runs (ck:execute $output ("bounds" "null" "extent" "slice") 73 (ck:sanitizer-env))))
     $output))

(= (span:sanitized $cc $export $host)
   (let* (($exe (ct:file (str:concat $cc "-san")))
          ($flags (append ("-std=c11" "-O1" "-g") (append (ck:sanitize) ("-fno-pie" "-no-pie"))))
          ($_link (ck:compile ($cc) $flags ($export) $host $exe))
          ($_run (ct:run-options ($exe) (ck:sanitizer-env) 0)))
     1))

(= (span:compiler $cc $source $export $host $san)
   (let* (($native (span:build $cc ($cc) $export $host "-export"))
          ($authored (span:build $cc ((ct:cesta) "cc" "--cc" $cc) $source $host "-authored"))
          ($_same (ct:same-bytes $native $authored)))
     (+ 2 (if $san (span:sanitized $cc $export $host) 0))))

(= (span:main)
   (let* (($san (ck:sanitizers))
          ($input (span:source))
          ($export (ct:file "spans.c"))
          ($plan (ct:file "spans.plan"))
          ($_check (ct:run ((ct:cesta) "checked" "check" $input) 0))
          ($_h (ck:output $input "header" "spans.h"))
          ($_export (ct:run ((ct:cesta) "export-c" $input "--plan" $plan "-o" $export "--") 0))
          ($_version (ct:require (ct:contains (ct:read $plan) "\"cesta-permissions/2\"") "wrong span plan"))
          ($host (span:host))
          ($refused (span:controls))
          ($views (span:views $export))
          ($imports (span:imported $export))
          ($owners (span:owners))
          ($bad (+ (size-atom $views) (+ (size-atom $imports) (size-atom $owners))))
          ($_mutants (ct:require (== $bad 7) (MissingSpanMutants $bad)))
          ($builds (foldl-atom ("gcc" "clang") 0 $n $cc (+ $n (span:compiler $cc $input $export $host $san))))
          ($_builds (ct:require (== $builds (if $san 6 4)) (MissingSpanBuilds $builds)))
          ($types (map-atom (span:elements) ($e $_c $_n) $e))
          ($_summary (ct:summary "checked-spans-metta/summary.json" (JsonObject (
                (JsonPair "types" (JsonArray $types)) (JsonPair "builds" $builds) (JsonPair "refused" $refused))))))
     (Passed (format-args "Six scalar span types passed {} native and authored builds, {} refusals, seven interface changes and allocation checks."
                          ($builds $refused)))))

!(ct:begin "checked-spans")
!(ct:check (collapse (span:main)))
