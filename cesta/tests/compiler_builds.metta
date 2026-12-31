; Build the production driver at both optimization levels with GCC and
; Clang. Use the same embedded language data in all four builds.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")
!(import! &self "presentation_cases.metta")

(= (production:inputs)
   (let* (($dir (ct:work))
          ($source (fixture:save $dir "portable.c"
                    "/* source and expansion are both exercised */\n#define TWICE(x) ((x) + (x))\n_Static_assert(TWICE(3) == 6, \"expansion\");\nunsigned f(unsigned x) { return TWICE(x); }\n"))
          ($foreign (fixture:save $dir "foreign.cesta"
                     "(cesta checked-c/1 (module boundary) (failure boundary_failure)
      (foreign mix native_mix (params (a (span u32 read) data) (b (span u32 write) data_len))
        (returns unit) (effects) (obligation \"Reads a and writes b; retains no pointer.\"))
      (fn call_mix (params (a (span u32 read)) (b (span u32 write)))
        (returns unit) (effects) (body (call mix a b) (return))))"))
          ($control (fixture:save $dir "control.cesta"
                     "(cesta native-c/1 compact-c/2 (unit (ownership (check-all))
      (native \"int f(int n){int value;do{value=n+1;if(n)goto done;}while(0);done:return value;}\")))"))
          ($callback (fixture:save $dir "callback.cesta"
                      "(cesta native-c/1 compact-c/2 (unit
      (ownership (check-all)
        (callback ReadNext (field Reader read) (returns-borrow 0))
        (record Reader (field context (borrow read)) (field read (callback ReadNext)))
        (function current (returns-borrow 0)))
      (native \"typedef struct Reader {const unsigned *context; const unsigned *(*read)(const unsigned *);} Reader;
      const unsigned *current(const unsigned *p) {return p;}
      unsigned apply(Reader r) {return *r.read(r.context);}
      unsigned f(void) {const unsigned n=7;Reader r={&n,current};return apply(r);}\")))"))
          ($bad (ct:replace-once (ct:read $callback) "return p;" "return 0;"))
          ($invalid (fixture:save $dir "invalid-callback.cesta" $bad)))
     ($source $foreign $control $callback $invalid)))

; This recipe has simple, unquoted arguments. Select exactly the
; production command and replace only its final output argument.
(= (production:command $cc $opt $binary)
   (let* (($compiler (str:concat "CC=" $cc))
          ($flags (format-args "CFLAGS={} -g0" ($opt)))
          ($dry (fixture:run (ct:root) ("make" "-s" "-n" "-B" "build/cesta" $compiler $flags)))
          ($logical (ct:replace $dry "\\\n" " "))
          ($matches (filter-atom (str:split "\n" $logical) $line (ct:contains $line "-DCE_BUILTIN_LANGUAGES")))
          ($_single (ct:require (== (size-atom $matches) 1) (ExpectedProductionRecipe $matches)))
          ($line (car-atom $matches))
          ($words (str:split-whitespace $line))
          (($target $before) (decons-atom (reverse $words)))
          ($_driver (ct:require (and (== (car-atom $words) $cc) (and (== (car-atom $before) "-o")
                                  (== $target "build/cesta"))) (WrongBuildCommand $line)))
          ($_flags (front:markers production $line ($opt "build/language-data.c" "src/main.c"))))
     (reverse (cons-atom $binary $before))))

(= (production:control $cc $binary $source)
   (let* (($path (str:concat $binary "-control.plan"))
          ($out (fixture:run (ct:root) ($binary "export-c" $source "--cc" $cc "--std=c11" "--plan" $path)))
          ($plan (ct:read $path))
          ($_post-test (front:markers $binary $plan ("cesta-ownership/6" "(once (first"))))
     ($plan $out)))

(= (production:callback $cc $binary $source $invalid)
   (let* (($plan (str:concat $binary "-callback.plan"))
          ($_export (ct:run ($binary "export-c" $source "--cc" $cc "--std=c11" "--plan" $plan) 0))
          ($text (ct:read $plan))
          ($_targets (front:markers $binary $text ("cesta-ownership/7" "(ReadNext current)")))
          ($links (str:concat $binary "-callback.contracts"))
          ($_compile (ct:run ($binary "cc" "--cc" $cc "-std=c11" "--contracts" $links "-fsyntax-only" $source) 0))
          ($_link (front:markers $binary (ct:read $links) ("link-contracts/1" "(open)")))
          (($_out $err) (ct:run ($binary "export-c" $invalid "--cc" $cc "--std=c11") 1))
          ($_refused (front:markers $binary $err ("ownership"))))
     $text))

(= (production:build $cc $opt ($source $foreign $control $callback $invalid))
   (let* (($binary (ct:file (str:concat $cc $opt)))
          ($dir (ct:root))
          ($command (production:command $cc $opt $binary))
          ($_built (fixture:run $dir $command))
          ($types (fixture:run $dir ($binary "types" "--cc" $cc "-std=gnu11" $source)))
          ($_provenance (front:markers $binary $types ("(types" "(from \"TWICE\"")))
          ($copy-contract (fixture:run $dir ($binary "checked" "contract" "checked/examples/CopySpan.cesta")))
          ($foreign-contract (fixture:run $dir ($binary "checked" "contract" $foreign)))
          ($foreign-c (fixture:run $dir ($binary "export-c" $foreign)))
          ($_abi (front:markers $binary $foreign-c ("void native_mix(const uint32_t *, uint32_t *, size_t);")))
          (($plan $body) (production:control $cc $binary $control))
          ($implementation (production:callback $cc $binary $callback $invalid)))
     (Profile $types $plan (Shared $body $copy-contract $foreign-contract $implementation))))

(= (production:compiler $cc $inputs)
   (let* (($first (production:build $cc "-O0" $inputs))
          ($second (production:build $cc "-O2" $inputs))
          ($_types (front:exact (AnalysisChanged $cc) (index-atom $first 1) (index-atom $second 1)))
          ($_admission (front:exact (ControlPlanChanged $cc) (index-atom $first 2) (index-atom $second 2)))
          ($shared (index-atom $first 3))
          ($_output (front:exact (OptimizationChangedContract $cc) $shared (index-atom $second 3))))
     $shared))

(= (production:suite)
   (let* (($inputs (production:inputs))
          ($gcc (production:compiler "gcc" $inputs))
          ($clang (production:compiler "clang" $inputs))
          ($_cross (front:exact HostChangedContracts $gcc $clang)))
     (Passed "Four Cesta production builds agreed on span contracts, exported control flow and callback admission with typed macro provenance")))

!(ct:begin "compiler-builds")
!(ct:check (collapse (production:suite)))
