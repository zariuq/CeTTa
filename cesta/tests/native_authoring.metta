; A compact translation unit is checked against both its expansion and
; handwritten C, then used in mixed-source and incremental projects.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")

(= (author:body)
   (fixture:document
     "(include <stdio.h>) (include <stddef.h>)
      (define HEADER \"\\\"local.h\\\"\") (include HEADER)
      (define (CAT a b) \"a ## b\") (define (STR x) \"#x\")
      (define (PRINT ...) \"printf(__VA_ARGS__)\")
      (define SCRATCH 77) (undef SCRATCH)
      (comment \"Keep this comment and the source order.\")
      (cpp-if \"0\" (then (native \"not valid C ! @\"))
        (elif \"defined(SCRATCH)\" (native \"also not valid C\")))
      (cpp-if \"VALUE > 5\" (then (var int high 1))
        (elif \"VALUE > 2\" (var int high 2)) (else (var int high 3)))
      (fn int answer () (return (+ (native \"1 + 2\") VALUE)))
      (fn int main () (var size_t n 3)
        (cpp-if \"defined(QUIET)\" (then (return (!= n 3)))
          (else (call PRINT \"%s %d %d %lu\\n\" (call STR hi)
                  (native \"CAT(ans,wer)()\") high (cast (unsigned long) n)) (return 0))))"))

(= (author:handwritten)
   "#include <stdio.h>
#include <stddef.h>
#define HEADER \"local.h\"
#include HEADER
#define CAT(a,b) a ## b
#define STR(x) #x
#define PRINT(...) printf(__VA_ARGS__)
#define SCRATCH 77
#undef SCRATCH
/* Keep this comment and the source order. */
#if 0
not valid C ! @
#elif defined(SCRATCH)
also not valid C
#endif
#if VALUE > 5
int high = 1;
#elif VALUE > 2
int high = 2;
#else
int high = 3;
#endif
int answer(void) { return (1 + 2) + VALUE; }
int main(void) { size_t n = 3;
#ifdef QUIET
return n != 3;
#else
PRINT(\"%s %d %d %lu\\n\", STR(hi), CAT(ans,wer)(), high, (unsigned long)n);
return 0;
#endif
}\n")

(= (author:bad-forms)
   (("wrong-sort" "(fn int (native \"main\") () (return 0))")
    ("bad-include" "(include \"x\\\"\\n#error injected\")")
    ("bad-comment" "(comment \"closed */ int x;\")")
    ("else-order" "(cpp-if \"1\" (then) (else) (elif \"0\"))")
    ("missing-then" "(cpp-if \"1\" (else))")
    ("bad-define" "(define N \"1\\n#error injected\")")
    ("bad-variadic" "(define (F ... x) \"x\")")
    ("empty-define-name" "(define () \"\")")
    ("missing-native-string" "(native 123)")
    ("unknown-compact-form" "(invent-a-function x)")))

(= (author:reject $name $text)
   (let* (($path (fixture:save (ct:work) (str:concat $name ".cesta") $text))
          ($tool (ct:cesta))
          ($err (fixture:refuse (ct:work) ($tool "expand" $path) $path)))
     (ct:require (ct:contains $err ":") (MissingSourceLocation $name $err))))

(= (author:invalid $body)
   (let* (($_extra (author:reject "extra-document" (str:concat $body $body)))
          ($_version (author:reject "bad-version" (ct:replace-once $body "native-c/1" "native-c/99")))
          ($results (map-atom (author:bad-forms) $row
                       (let ($name $form) $row (author:reject $name (fixture:document $form)))))
          ($_count (ct:require (== (size-atom $results) 10) (MissedForms $results))))
     (+ 2 (size-atom $results))))

(= (author:flags) ("-std=c11" "-O2" "-g0" "-Wall" "-Wextra" "-Werror"))

(= (author:expand $dir $source)
   (let* (($tool (ct:cesta))
          ($text (fixture:run $dir ($tool "expand" $source)))
          ($_header (ct:require (ct:contains $text "#include HEADER") (LostHeader $source)))
          ($_paste (ct:require (ct:contains $text "#define CAT(a,b) a ## b") (LostCAT $source)))
          ($_comment (ct:require (ct:contains $text "/*Keep this comment and the source order.*/")
                                 (LostComment $source)))
          ($undef (str:find-index "#undef SCRATCH" $text))
          ($branch (str:find-index "#if 0" $text))
          ($_order (ct:require (and (>= $undef 0) (< $undef $branch)) (SourceOrder $source))))
     (fixture:save $dir "program.c" $text)))

(= (author:deps $where $text)
   (ct:require (and (and (ct:contains $text "program.cesta") (ct:contains $text "local.h"))
                    (not (ct:contains $text "cesta-generated")))
               (WrongDependencies $where $text)))

(= (author:objects $dir $cc $source $native)
   (let* (($flags (author:flags))
          ($reference (fixture:path $dir "reference.o"))
          ($actual (fixture:path $dir "actual.o"))
          ($_cc (fixture:run $dir (append (cons-atom $cc $flags) ("-c" $native "-o" $reference))))
          ($_cesta (fixture:run $dir (fixture:cc $cc $flags ("-MMD" "-MP" "-c" $source "-o" $actual))))
          ($_expanded (ct:same-bytes $actual $reference))
          ($manual (fixture:path $dir "handwritten"))
          ($_mkdir (ct:mkdir $manual))
          ($_header (fixture:save $manual "local.h" "#define VALUE 7\n"))
          ($_source (fixture:save $manual "program.c" (author:handwritten)))
          ($_ref (fixture:run $manual (append (cons-atom $cc $flags) ("-c" "program.c" "-o" "handwritten.o"))))
          ($_manual (ct:same-bytes $actual (fixture:path $manual "handwritten.o")))
          ($deps (ct:read (fixture:path $dir "actual.d")))
          ($_deps (author:deps $actual $deps))
          ($_no-system (ct:require (not (ct:contains $deps "stdio.h")) (SystemHeaderInMMD $cc)))
          ($exe (fixture:path $dir "program"))
          ($_link (fixture:run $dir ($cc $actual "-o" $exe)))
          ($output (fixture:run $dir ($exe)))
          ($_out (ct:require (== $output "hi 10 1 3\n") (ProgramOutput $cc $output))))
     $actual))

(= (author:response $dir $cc $instructions)
   (let $_saved (fixture:save $dir "flags.rsp" $instructions)
     (fixture:run $dir (fixture:cc $cc () ("@flags.rsp")))))

(= (author:responses $dir $cc $actual)
   (let* (($plain "#include <stddef.h>\n#define N 3\n#if N > 2\n/* keep */ int plain(void){typeof_unqual(1) x=N;return x;}\n#endif\n")
          ($source (fixture:save $dir "plain.c" $plain))
          ($_plain (author:response $dir $cc "-std=c23 -O2 -g0 -c plain.c -o plain.o\n"))
          ($_ref (fixture:run $dir ($cc "-std=c23" "-O2" "-g0" "-c" $source "-o" "plain-reference.o")))
          ($_bytes (ct:same-bytes (fixture:path $dir "plain.o") (fixture:path $dir "plain-reference.o")))
          ($_original (ct:require (== (ct:read $source) $plain) (PlainSourceChanged $cc)))
          ($_inner (fixture:save $dir "compact-inner.rsp" "\"program.cesta\" -o \"response compact.o\"\n"))
          ($_nested (author:response $dir $cc "-std=c11 -O2 -g0 -c @compact-inner.rsp\n"))
          ($_compiled (ct:same-bytes (fixture:path $dir "response compact.o") $actual))
          ($_quoted (fixture:save $dir "quoted argument.cesta" (fixture:document
                     "(include <string.h>) (fn int main () (return (call strcmp MESSAGE \"hello world\")))")))
          ($_spaced (author:response $dir $cc
            "-std=c11 -O2 -g0 -DMESSAGE=\\\"hello\\ world\\\" \"quoted argument.cesta\" -o \"quoted program\"\n"))
          ($_exe (fixture:run $dir ("./quoted program")))
          ($_cycle (fixture:save $dir "cyclic.rsp" "program.cesta @cyclic.rsp\n")))
     (fixture:refuse $dir (fixture:cc $cc () ("@cyclic.rsp")) "recursive compiler response file")))

(= (author:unit $dir $name $value)
   (let* (($unit (fixture:path $dir $name))
          ($_mkdir (ct:mkdir $unit))
          ($_header (fixture:save $unit "local.h" (format-args "#define VALUE {}\n" ($value))))
          ($forms (format-args "(include \"local.h\") (fn int {} () (return VALUE))" ($name))))
     (fixture:save $unit "part.cesta" (fixture:document $forms))))

(= (author:mixed $dir $cc)
   (let* (($_one (author:unit $dir "one" 11))
          ($_two (author:unit $dir "two" 23))
          ($_main (fixture:save $dir "mixed.c"
                    "int one(void),two(void);int main(void){return one()!=11||two()!=23;}\n"))
          ($_compiled (fixture:run $dir (fixture:cc $cc (author:flags)
                      ("mixed.c" "one/part.cesta" "two/part.cesta" "-o" "mixed")))))
     (fixture:run $dir ("./mixed"))))

(= (author:dependency $dir $cc $source $mode)
   (let* (($text (fixture:run $dir (fixture:cc $cc () ($mode "-MQ" "target space.o" $source))))
          ($_target (ct:require (ct:contains $text "target\\ space.o:") (MQ $cc $mode $text))))
     (author:deps $mode $text)))

(= (author:preprocess $dir $cc $source $native $actual)
   (let* (($_c23 (fixture:run $dir (fixture:cc $cc () ("-std=c23" "-c" $source "-o" "c23.o"))))
          ($poison (fixture:save $dir "poison.cesta"
                     (fixture:document "(native \"#pragma GCC poison forbidden\\nint forbidden;\\n\")")))
          ($_poison (fixture:refuse $dir (fixture:cc $cc () ("-c" $poison "-o" "poison.o")) "poison"))
          ($_m (author:dependency $dir $cc $source "-M"))
          ($_mm (author:dependency $dir $cc $source "-MM"))
          ($_mf (fixture:run $dir (fixture:cc $cc () ("-MM" "-MF" "explicit.d" $source))))
          ($explicit (ct:read (fixture:path $dir "explicit.d")))
          ($_source-name (ct:require (ct:contains $explicit "program.cesta") (MF $cc $explicit)))
          ($stdout (fixture:run $dir (fixture:cc $cc (author:flags)
                     ("-MMD" "-MF" "-" "-c" $source "-o" "stdout-deps.o"))))
          ($_stdout (author:deps stdout $stdout))
          ($_match (ct:same-bytes (fixture:path $dir "stdout-deps.o") $actual))
          ($cesta (fixture:run $dir (fixture:cc $cc () ("-E" "-P" $source))))
          ($plain (fixture:run $dir ($cc "-E" "-P" $native))))
     (ct:require (== $cesta $plain) (PreprocessingChanged $cc))))

; Collect all process owners first and join every owner before validating
; any output, so a failed sibling cannot remove a live compiler's inputs.
(= (author:start $dir $cc $source ($name $extra $expected))
   (let* (($exe (fixture:path $dir $name))
          ($flags (append (author:flags) $extra))
          ($cmd (fixture:cc $cc $flags ($source "-o" $exe)))
          ($owner (proc:spawn $cmd ((cwd $dir)))))
     ($owner $exe $expected)))

(= (author:join ($owner $exe $expected))
   (let* (($result (proc:await $owner)) ($_closed (proc:close $owner)))
     ($result $exe $expected)))

(= (author:parallel-output $dir ($result $exe $expected))
   (case $result
     (((proc:result (proc:exited 0) proc:normal $_out $_err
                   (proc:capture $n $n $m $m proc:eof proc:eof (proc:input $ic $ic)))
       (let $output (fixture:run $dir ($exe))
         (ct:require (== $output $expected) (ParallelOutput $exe $output))))
      ($_ (ct:fail (ParallelCompile $exe $result))))))

(= (author:parallel $dir $cc $source)
   (let* (($configs (("parallel-0" () "hi 10 1 3\n") ("parallel-1" ("-DQUIET") "")
                     ("parallel-2" () "hi 10 1 3\n") ("parallel-3" ("-DQUIET") "")))
          ($owners (map-atom $configs $case (author:start $dir $cc $source $case)))
          ($finished (map-atom $owners $pending (author:join $pending)))
          ($results (map-atom $finished $job (author:parallel-output $dir $job))))
     (ct:require (== $results (true true true true)) (IncompleteParallelBuild $cc $results))))

(= (author:make $dir $cc)
   (let* (($file (str:join ""
                   (".DEFAULT_GOAL := made\nCFLAGS := -std=c11 -O2 -g0 -Wall -Wextra -Werror\n"
                    "CPPFLAGS := -MMD -MP\ninclude " (ct:source "cesta.mk")
                    "\nmade: program.o\n\t$(CC) program.o -o made\n-include program.d\n")))
          ($_makefile (fixture:save $dir "Makefile" $file))
          ($compiler (str:concat "CC=" $cc))
          ($tool (str:concat "CESTA=" (ct:cesta)))
          ($cmd ("make" "-s" $compiler $tool))
          ($_initial (fixture:run $dir $cmd))
          ($stamp (fixture:run $dir ("stat" "-c" "%y" "program.o")))
          ($_again (fixture:run $dir $cmd))
          ($after (fixture:run $dir ("stat" "-c" "%y" "program.o")))
          ($_unchanged (ct:require (== $stamp $after) (RebuiltUnchangedFile $cc)))
          ($_edit (fixture:save $dir "local.h" "#define VALUE 8\n"))
          ($_rebuilt (fixture:run $dir $cmd))
          ($new (fixture:run $dir ("stat" "-c" "%y" "program.o")))
          ($_changed (ct:require (not (== $stamp $new)) (MissedHeaderEdit $cc)))
          ($output (fixture:run $dir ("./made"))))
     (ct:require (== $output "hi 11 1 3\n") (StaleProgram $cc $output))))

(= (author:compiler $cc $body)
   (let* (($dir (fixture:dir $cc))
          ($source (fixture:save $dir "program.cesta" $body))
          ($_header (fixture:save $dir "local.h" "#define VALUE 7\n"))
          ($native (author:expand $dir $source))
          ($actual (author:objects $dir $cc $source $native))
          ($_preprocessed (author:preprocess $dir $cc $source $native $actual))
          ($_response (author:responses $dir $cc $actual))
          ($_mixed (author:mixed $dir $cc))
          ($_parallel (author:parallel $dir $cc $source))
          ($_make (author:make $dir $cc))
          ($hash (ct:sha256 $actual)))
     (JsonObject ((JsonPair "compiler" $cc) (JsonPair "object_sha256" $hash)
                  (JsonPair "mixed_include_contexts" true) (JsonPair "native_preprocessing" true)
                  (JsonPair "parallel_configurations" 4) (JsonPair "incremental_make" true)
                  (JsonPair "plain_C_response_file" true) (JsonPair "native_C23" true)))))

(= (author:suite)
   (let* (($body (author:body))
          ($refusals (author:invalid $body))
          ($records (map-atom ("gcc" "clang") $cc (author:compiler $cc $body)))
          ($_saved (fixture:summary "native-authoring-tests" $records ((JsonPair "refusals" $refusals)))))
     (Passed "Cesta native authoring passed 12 syntax refusals and GCC/Clang object, response file, header, parallel and Make checks")))

!(ct:begin "native-authoring")
!(ct:check (collapse (author:suite)))
