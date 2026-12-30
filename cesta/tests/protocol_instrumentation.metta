; Checked calls, saturating decline counters and the disabled-object
; comparison share the source interpreter and the ordinary host.
!(import! &self "protocol_controls.metta")

(= (inst:validators)
   (str:join "\n"
     (""
      "static inline bool admission_has_exact_arity(AdmissionContext *s) { return s->exact && s->fault != 4; }"
      "static inline bool admission_is_ready(AdmissionContext *s) { return s->ready; }"
      "static inline bool admission_owns_arguments(AdmissionContext *s) { return s->owned; }"
      "#define admission_run_COUNT_DECLINE(ctx, reason) admission_run_count_decline((ctx)->counts, reason)"
      "")))
(= (inst:counters)
   (str:join "\n"
     (""
      "  admission_run_counters counts = {0}; s.counts = &counts;"
      "  s.fault = (unsigned)strtoul(argv[2], NULL, 10); s.owned = s.fault == 1;"
      "  if (strtoul(argv[3], NULL, 10)) for (unsigned i = 0; i < admission_run_decline_count; ++i) counts.declines[i] = UINT64_MAX;"
      "  unsigned result = admission_run(&s);")))
(= (inst:footer)
   (str:join "\n"
     (""
      "  for (unsigned i = 0; i < admission_run_decline_count; ++i)"
      "    printf(\"%llu%c\", (unsigned long long)counts.declines[i], i + 1 == admission_run_decline_count ? '\\n' : ' ');"
      "  return 0;")))
(= (inst:baseline)
   (str:join "\n"
     (""
      "typedef enum { admission_run_declined, admission_run_answered, admission_run_done,"
      " admission_run_raised, admission_run_suspended, admission_run_resource_failure,"
      " admission_run_engine_failure } admission_run_outcome;"
      "static inline admission_run_outcome admission_run(AdmissionContext *ctx) {"
      " if (!admission_arity(ctx)) return admission_run_declined;"
      " if (!admission_acquire(ctx)) return admission_run_resource_failure;"
      " if (!admission_prepare(ctx)) { admission_release(ctx); return admission_run_declined; }"
      " if (admission_execute(ctx)) { admission_release(ctx); return admission_run_answered; }"
      " admission_release(ctx); return admission_run_raised;"
      "}"
      "")))

(= (inst:host $source)
   (let* (($file (pt:include "instrumented.h"))
          ($changes
            (("size_t len; }" "size_t len; bool exact, ready, owned; unsigned fault; struct admission_run_counters *counts; }")
             ("  unsigned reply =" "  if (s->fault) fprintf(stderr, \"CALL %s\\n\", name);\n  unsigned reply =")
             ("return event(s, \"admission_arity\", true);"
              "s->exact = event(s, \"admission_arity\", true); return s->exact;")
             ("return event(s, \"admission_prepare\", true);"
              "s->ready = event(s, \"admission_prepare\", true); return s->ready;")
             ("return event(s, \"admission_acquire\", true);"
              "bool result = event(s, \"admission_acquire\", true); s->owned = s->fault == 2 ? true : result; return result;")
             ("(void)event(s, \"admission_release\", false);"
              "(void)event(s, \"admission_release\", false); if (s->fault != 3) s->owned = false;")
             ($file (str:concat (inst:validators) $file))
             ("if (argc != 2)" "if (argc != 4)")
             ("  unsigned result = admission_run(&s);" (inst:counters))
             ("  return 0;" (inst:footer)))))
     (foldl-atom $changes $source $text $edit
       (let ($old $new) $edit (ct:replace-once $text $old $new)))))

(= (inst:cc $cc $options) (cons-atom $cc (append (pt:flags) $options)))
(= (inst:observe $exe $bits $saturated $trace $counts)
   (let* ((($out $_err) (ct:run ($exe (str:number->string $bits) "0" $saturated) 0))
          (($actual $row "") (str:split "\n" $out))
          ($values (map-atom (str:split-whitespace $row) $word (str:string->number $word)))
          ($_trace (ct:require (== $actual $trace) (Trace $exe $bits $trace $actual)))
          ($_count (ct:require (== $values $counts) (Declines $exe $bits $values $counts))))
     1))
(= (inst:count $exe $data $bits)
   (let* (($expected (pt:trace $data $bits 0))
          ($prepare (if (== (% $bits 8) 3) 1 0))
          ($arity (if (== (% $bits 2) 0) 1 0))
          ($max 18446744073709551615))
     (+ (inst:observe $exe $bits "0" $expected ($prepare $arity))
        (inst:observe $exe $bits "1" $expected ($max $max)))))

; abort() is the generated default check failure. A random nonzero exit
; cannot stand in for that signal, the diagnostic and the exact call prefix.
(= (inst:faults)
   (("0" "1" "own arguments must be false" ())
    ("1" "2" "own arguments must be false" ("admission_arity" "admission_acquire"))
    ("15" "3" "own arguments must be false"
       ("admission_arity" "admission_acquire" "admission_prepare" "admission_execute" "admission_release"))
    ("1" "4" "fact exact_arity must be true" ("admission_arity"))))
(= (inst:fault $exe ($bits $fault $message $calls))
   (let $reply (proc:run ($exe $bits $fault "0") ((cwd (ct:work))))
     (case $reply
       (((proc:result (proc:signaled $signal) proc:normal $_out $err
           (proc:capture $oc $oc $ec $ec proc:eof proc:eof (proc:input 0 0)))
         (let* (($_signal (ct:require (== $signal (proc:abort-signal)) (Signal $signal $message $err)))
                ($_message (ct:require (ct:contains $err $message) (Diagnostic $message $err)))
                ($seen (filter-atom (str:split "\n" $err) $line (str:starts-with $line "CALL ")))
                ($expected (map-atom $calls $fn (str:concat "CALL " $fn)))
                ($_trace (ct:require (== $seen $expected) (GuardOrder $exe $fault $seen $expected))))
           1))
        ($_ (ct:fail (MissingAbort $fault $reply)))))))

(= (inst:matrix) (("gcc" "-O0") ("gcc" "-O2") ("clang" "-O0") ("clang" "-O2")))
(= (inst:execute ($cc $opt) $probe $data)
   (let* (($exe (ct:file (str:join "" ($cc $opt "-checked"))))
          ($_build (ct:run (inst:cc $cc ($opt "-DNDEBUG" "-Dadmission_run_CHECKED=1" $probe "-o" $exe)) 0))
          ($runs (foldl-atom (list:range 16) 0 $n $bits (+ $n (inst:count $exe $data $bits))))
          ($refused (foldl-atom (inst:faults) 0 $n $fault (+ $n (inst:fault $exe $fault)))))
     ($runs $refused)))

(= (inst:objects ($cc $opt) $header $generated $plain)
   (let* (($actual (ct:file "instrumented.o")) ($reference (ct:file "ordinary.o"))
          ($_write (ct:write $header $generated))
          ($_actual (ct:run (inst:cc $cc ($opt "-c" $plain "-o" $actual)) 0))
          ($_change (ct:write $header (inst:baseline)))
          ($_reference (ct:run (inst:cc $cc ($opt "-c" $plain "-o" $reference)) 0))
          ($_exact (ct:same-bytes $actual $reference))
          ($_restore (ct:write $header $generated)))
      1))

(= (inst:variants)
   (("arity_true" (Call arity (Return declined) (Return done)) ((0 0) (1 1)))
    ("acquire_false"
      (Call arity (Acquire arguments (Release arguments (Return done)) (Return declined)) (Return done))
      ((0 0) (1 1) (3 0)))))
(= (inst:variant $name $data $header $text ($reason $body $cases))
   (let* (($value (pt:set $data (6 1) $body))
          ($stem (str:concat "reason-" $reason))
          ($path (pt:write $stem $name $value))
          ($_export (pt:export $path $header))
          ($tag (str:concat "admission_run_declined_after_admission_" $reason))
          ($_named (ct:require (ct:contains (ct:read $header) $tag) (MissingReason $tag)))
          ($hooks (admission_arity admission_prepare admission_execute admission_acquire admission_release
                   admission_has_exact_arity admission_is_ready admission_owns_arguments))
          ($references (map-atom $hooks $fn (format-args "  (void){};\n" ($fn))))
          ($result "  unsigned result = admission_run(&s);")
          ($source (ct:file (str:concat $stem ".c")))
          ($_write (ct:write $source (ct:replace-once $text $result (str:concat (str:join "" $references) $result)))))
     (foldl-atom ("gcc" "clang") 0 $n $cc
       (let* (($exe (ct:file (str:join "-" ($stem $cc))))
              ($_cc (ct:run (inst:cc $cc ("-O2" "-Dadmission_run_CHECKED=1" $source "-o" $exe)) 0)))
         (foldl-atom $cases $n $m $row
           (let ($bits $expected) $row
             (+ $m (inst:observe $exe $bits "0" (pt:trace $value $bits 0) ($expected)))))))))

(= (inst:invalid $name $p)
   (("duplicate" (pt:add $p (7) (pt:get $p (7 1))))
    ("unknown" (pt:set $p (7 1 1) absent))
    ("kind" (pt:set $p (7 1 0) Guard))
    ("keyword" (pt:set $p (7 1 2) while))
    ("native-collision" (pt:set $p (7 1 2) (pt:get $p (3 1 2))))
    ("generated-collision" (pt:set $p (7 1 2) (sread (str:concat $name "_counters"))))
    ("reason-collision" (pt:set $p (2 1) (sread (str:concat $name "_declined_after_admission_arity_false"))))
    ("config-collision" (pt:set $p (3 1 2) (sread (str:concat $name "_CHECKED"))))))
(= (inst:refuse $name $data $header $probe)
   (let* (($legacy (pt:write "legacy" $name (list:take 7 $data)))
          ($_export (pt:export $legacy $header))
          ($rejected (foldl-atom ("gcc" "clang") 0 $n $cc
                       (let $_ (ct:refuse (inst:cc $cc ("-Dadmission_run_CHECKED=1" "-fsyntax-only" $probe))
                                          "requires validators") (+ $n 1))))
          ($invalid (foldl-atom (inst:invalid $name $data) $rejected $n $row
                       (let* ((($label $value) $row)
                              ($_ (ct:run (pt:mutant $name $label $data $value) nonzero)))
                         (+ $n 1)))))
     (foldl-atom (stderr printf abort malloc uint64_t UINT64_MAX) $invalid $n $native
       (let* (($label (str:concat "prelude-" $native))
              ($bad (pt:set $data (7 1 2) $native))
              ($_ (ct:refuse (pt:mutant $name $label $data $bad) "standard-header declaration")))
         (+ $n 1)))))

(= (inst:simple $data $header $outcome)
   (let* (($p (pt:set (list:take 7 $data) (2) (Context SimpleContext)))
          ($q (pt:set (pt:set $p (3) (Hooks)) (4) (Resources)))
          ($value (pt:set $q (6) (Body (Return $outcome))))
          ($stem (str:concat "simple-" $outcome))
          ($path (pt:write $stem "simple" $value))
          ($_export (pt:export $path $header))
          ($code (str:join "\n"
                  ("struct simple_counters; typedef struct { struct simple_counters *counts; } SimpleContext;"
                   "#define simple_COUNT_DECLINE(ctx, reason) simple_count_decline((ctx)->counts, reason)"
                   "#define simple_CHECKED 1" "#include \"instrumented.h\""
                   "int main(void) { simple_counters counts = {0}; SimpleContext ctx = {&counts};"
                   (str:concat (str:concat "if (simple(&ctx) != simple_" $outcome) ") return 1;")
                   (if (== $outcome declined) "return counts.declines[simple_declined_at_entry] != 1;" "return 0;")
                   "}" "")))
          ($source (ct:file (str:concat $stem ".c")))
          ($_source (ct:write $source $code)))
     (foldl-atom ("gcc" "clang") 0 $n $cc
       (let* (($exe (ct:file (str:join "-" ($cc $stem))))
              ($_cc (ct:run (inst:cc $cc ("-O0" $source "-o" $exe)) 0))
              ($_run (ct:run ($exe) 0)))
         (+ $n 1)))))

(= (inst:controls)
   (let* ((($name $data) (pt:declaration "Admission"))
          ($header (ct:file "instrumented.h"))
          ($_export (pt:export (pt:source "Admission") $header))
          ($generated (ct:read $header))
          ($original (pt:harness $name $data "instrumented.h"))
          ($text (inst:host $original))
          ($probe (ct:file "instrumentation.c"))
          ($_probe (ct:write $probe $text))
          ($rows (map-atom (inst:matrix) $mode (inst:execute $mode $probe $data)))
          ($plain (ct:file "plain.c")) ($_plain (ct:write $plain $original))
          ($objects (foldl-atom (inst:matrix) 0 $n $mode (+ $n (inst:objects $mode $header $generated $plain))))
          ($runs (foldl-atom $rows 0 $n $pair (+ $n (car-atom $pair))))
          ($denied (foldl-atom $rows 0 $n $pair (+ $n (index-atom $pair 1))))
          ($more (foldl-atom (inst:variants) $runs $n $variant
                    (+ $n (inst:variant $name $data $header $text $variant))))
          ($_restore (ct:write $header $generated))
          ($invalid (inst:refuse $name $data $header $probe))
          ($simple (foldl-atom (declined done) $more $n $outcome (+ $n (inst:simple $data $header $outcome)))))
     ($simple (+ $denied $invalid) $objects)))
