; C11 section 6.10 and implementation-specific preprocessing, compared
; at the level of phase 1-3 tokens with both native preprocessors.
!(import! &self "cesta_test.metta")

(= (pp:cases) (ct:source "tests/pp"))
(= (pp:ccs) ("gcc" "clang"))

(= (pp:standards)
   (("standard-hash-hash.c" "char p[] = \"x ## y\";")
    ("standard-rescan-order.c" "2*9*g")
    ("standard-example-3.c" (str:join "" (
      "f(2 * (y+1)) + f(2 * (f(2 * (z[0])))) % f(2 * (0)) + t(1);\n"
      "f(2 * (2+(3,4)-0,1)) | f(2 * (~ 5)) & f(2 * (0,1))^m(0,1);\n"
      "int i[] = { 1, 23, 4, 5, };\n"
      "char c[2][6] = { \"hello\", \"\" };")))
    ("standard-example-4.c" (str:join "" (
      "printf(\"x\" \"1\" \"= %d, x\" \"2\" \"= %s\", x1, x2);\n"
      "fputs(\"strncmp(\\\"abc\\\\0d\\\", \\\"abc\\\", '\\\\4') == 0\" \": @\\n\", s);\n"
      "int included_vers2;\n\"hello\";\n\"hello\" \", world\"")))
    ("standard-example-5.c" "int j[] = { 123, 45, 67, 89, 10, 11, 12, };")
    ("standard-example-7.c" (str:join "" (
      "fprintf(stderr, \"Flag\" );\n"
      "fprintf(stderr, \"X = %d\\n\", x );\n"
      "puts( \"The first, second, and third items.\" );\n"
      "((x>y)?puts(\"x>y\"): printf(\"x is %d but y is %d\", x, y));")))
    ("standard-pragma-operator.c" "#pragma listing on \"..\\listing.dir\"")))

(= (pp:files $path) (ct:files $path ".c"))

; GNU line markers describe the output and do not belong to the program.
(= (pp:marker $line)
   (if (str:starts-with $line "# ")
       (str:is-initial-in digit (str:byte-slice $line 2 (str:byte-length $line))) false))

(= (pp:tokens $text)
   (let* (($file (ct:file "tokens.i"))
          ($lines (filter-atom (str:split "\n" $text) $s (not (pp:marker $s))))
          ($plain (str:join "\n" $lines))
          ($_write (ct:write $file (if (str:ends-with $plain "\n") $plain (str:concat $plain "\n"))))
          (($tokens $_err) (ct:run-options ((ct:cesta) "source" "--tokens" $file) ((cwd (pp:cases))) 0)))
     $tokens))

(= (pp:expected $file)
   (case (filter-atom (pp:standards) ($name $_text) (== $name $file))
     ((() none)
      ((($_name $text)) (pp:tokens $text))
      ($_ (ct:fail (RepeatedExample $file))))))

(= (pp:difference $xs $ys $i)
   (case ($xs $ys)
     ((((cons $a $more) (cons $b $rest))
        (if (== $a $b) (pp:difference $more $rest (+ $i 1)) (Token $i $a $b)))
      ($_ (Length $i (size-atom $xs) (size-atom $ys))))))

(= (pp:equal $a $b $test)
   (if (== $a $b) true
       (ct:fail ($test (pp:difference (str:split "\n" $a) (str:split "\n" $b) 0)))))

(= (pp:pair $cc $name $flags $expected $extra $options $code)
   (let* (($cwd ((cwd (pp:cases))))
          ($reference (cons-atom $cc (append $flags ("-E" "-P" $name))))
          ($driver (append ((ct:cesta) "pp" "--cc" $cc) (append $flags (append $extra ($name)))))
          (($native $_cc) (ct:run-options $reference $cwd $code))
          (($ours $_pp) (ct:run-options $driver (append $cwd $options) $code)))
     (if (== $code nonzero) (0 1)
         (let* (($ref (pp:tokens $native))
                ($actual (pp:tokens $ours))
                ($_same (pp:equal $ref $actual (Preprocessor $cc $name)))
                ($_std (if (== $expected none) true (pp:equal $expected $ref (Standard $cc $name)))))
           (1 0)))))

(= (pp:sum ($x $y) ($a $b)) ((+ $x $a) (+ $y $b)))

(= (pp:case $name $error)
   (let* (($file (if $error (str:concat "errors/" $name) $name))
          ($standard (if (and (not $error) (str:ends-with $name "-c11.c")) "-std=c11" "-std=gnu11"))
          ($flags ($standard "-Iinclude" "-Iinclude/b"))
          ($want (if $error none (pp:expected $name))))
     (foldl-atom (pp:ccs) (0 0) $total $cc
       (let $refuse (or $error (and (== $cc "clang") (str:ends-with $name "-gcc.c")))
         (pp:sum $total (pp:pair $cc $file $flags $want () () (if $refuse nonzero 0)))))))

(= (pp:both $file $flags $options)
   (foldl-atom (pp:ccs) (0 0) $total $cc
     (pp:sum $total (pp:pair $cc $file $flags none ("-P") $options 0))))

(= (pp:double $numbers)
   (let $n (size-atom $numbers) (append $numbers (map-atom $numbers $i (+ $i $n)))))

(= (pp:csv $prefix $numbers)
   (str:join "," (map-atom $numbers $i (str:concat $prefix (repr $i)))))

(= (pp:wide)
   (let* (($file (ct:file "wide.c"))
          ($fixed (foldl-atom (1 2 3 4 5 6 7 8) (0) $xs $_i (pp:double $xs)))
          ($all (pp:double $fixed))
          ($_width (ct:require (== (size-atom $all) 512) "macro parameter count"))
          ($source (str:join "" (
             "#define WIDE(" (pp:csv "p" $all) ") (p0+p511)\n"
             "#define VAR(" (pp:csv "p" $fixed) ",...) (p0+p255+__VA_ARGS__)\n"
             "_Static_assert(WIDE(" (pp:csv "" $all) ")==511,\"wide\");\n"
             "_Static_assert(VAR(" (pp:csv "" (append $fixed (256))) ")==511,\"variadic boundary\");\n")))
          ($_save (ct:write $file $source)))
     (pp:both $file ("-std=c11") ())))

(= (pp:probe-source)
   (str:join "" (
     "#define USED_SRC_MACRO 1\n"
     "#ifdef __CESTA_PP_Q_0\nint leaked_internal_probe_macro = 1;\n#endif\n"
     "#if defined(__has_attribute)\n"
     "#  if __has_attribute(__visibility__) && __has_attribute(__visibility__)\n"
     "int has_vis = USED_SRC_MACRO;\n#  else\nint has_vis = 0;\n#  endif\n"
     "#  if __has_attribute(__cesta_definitely_fake_attr__)\n"
     "int has_fake = 1;\n#  else\nint has_fake = 0;\n#  endif\n#endif\n")))

(= (pp:trap $file $env $output)
   (let* (($options (append ((cwd (pp:cases)) (timeout-ms 10000)) $env))
          ($path (ct:file "trap.i"))
          ($flags (if $output ("-o" $path $file) ($file)))
          ($cmd (append ((ct:cesta) "pp" "--cc" "/bin/false" "-std=c11") $flags))
          ($_trap (ct:run-options $cmd $options nonzero))
          ($_absent (ct:require (not (fs:exists $path)) "failed compiler created preprocessed output")))
     (0 1)))

; In the Linux test process make both pipe constructors ask for a
; single page. A compiler probe must drain its output while sending input.
(= (pp:capacity-source)
   (str:join "" (
      "#define _GNU_SOURCE\n#include <dlfcn.h>\n#include <fcntl.h>\n#include <unistd.h>\n"
      "int pipe(int fd[2]) {\n"
      "    static int (*real_pipe)(int[2]) = 0;\n"
      "    if (!real_pipe) real_pipe = dlsym(RTLD_NEXT, \"pipe\");\n"
      "    int r = real_pipe(fd);\n"
      "    if (r == 0) fcntl(fd[0], F_SETPIPE_SZ, 4096);\n"
      "    return r;\n}\n"
      "int pipe2(int fd[2], int flags) {\n"
      "    static int (*real_pipe2)(int[2], int) = 0;\n"
      "    if (!real_pipe2) real_pipe2 = dlsym(RTLD_NEXT, \"pipe2\");\n"
      "    int r = real_pipe2(fd, flags);\n"
      "    if (r == 0) fcntl(fd[0], F_SETPIPE_SZ, 4096);\n"
      "    return r;\n}\n")))

(= (pp:capacity $file $flags)
   (let* (($source (ct:file "smallpipe.c"))
          ($object (ct:file "smallpipe.so"))
          ($_file (ct:write $source (pp:capacity-source)))
          (($code $_out $err) (ct:status ("gcc" "-shared" "-fPIC" $source "-o" $object "-ldl") ())))
     (if (== $code 0)
         (let* (($prior (system:getenv-or-default "LD_PRELOAD" ""))
                ($value (if (== $prior "") $object (str:join ":" ($object $prior))))
                ($others (filter-atom (system:environ) ($name $_) (not (== $name "LD_PRELOAD"))))
                ($env (cons-atom ("LD_PRELOAD" $value) $others))
                ($answers (pp:both $file $flags ((timeout-ms 10000) (env $env))))
                ($refusal (pp:trap $file ((env $env)) false)))
           (pp:sum $answers $refusal))
         (let $_reason (system:write stderr (str:concat "Small-pipe control unavailable. " $err)) (0 0)))))

(= (pp:strict)
   (let* (($file (ct:file "probe_controls.c"))
          ($flags ("-std=c11" "-Wundef" "-Wunused-macros" "-Werror"))
          ($_source (ct:write $file (pp:probe-source)))
          ($regular (pp:both $file $flags ()))
          ($trap (pp:trap $file () true))
          ($linux (== (car-atom (system:uname)) "Linux"))
          ($extra (if (and $linux (not (ct:contains (ct:read (ct:cesta)) "__asan_init")))
                     (pp:capacity $file $flags) (0 0))))
     (pp:sum (pp:sum $regular $trap) $extra)))

(= (pp:main)
   (let* (($units (pp:files (pp:cases)))
          ($bad (pp:files (str:concat (pp:cases) "/errors")))
          ($_standards (map-atom (pp:standards) ($example $_answer)
                       (ct:require (fs:exists (str:join "/" ((pp:cases) $example))) (MissingExample $example))))
          ($ok (foldl-atom $units (0 0) $totals $file (pp:sum $totals (pp:case $file false))))
          ($both (foldl-atom $bad $ok $totals $file (pp:sum $totals (pp:case $file true))))
          ($wide (pp:wide))
          (($compared $refused) (pp:sum (pp:sum $both $wide) (pp:strict)))
          ($examples (size-atom (pp:standards))))
     (Passed (format-args "{} token comparisons with GCC and Clang, {} standard examples and {} expected refusals."
                          ($compared $examples $refused)))))

!(ct:begin "pp-core")
!(ct:check (collapse (pp:main)))
