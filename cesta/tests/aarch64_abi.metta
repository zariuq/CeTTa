; The generated C advertises the ABI it needs. A signed-char target must
; reject this AAPCS64 unit, and an unknown target must fail at export.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")
!(import! &self "presentation_cases.metta")

(= (arm:source)
   "(cesta native-c/1 compact-c/2
      (unit
        (ownership (check-all))
        (native \"struct Pair { char tag; long value; long double weight; };
int score(struct Pair *p) { p->value += p->tag; return (int)p->value; }
\")))\n")

(= (arm:generate $tool $module)
   (let* (($file (ct:file "unit.c"))
          ($plan (ct:file "unit.plan"))
          ($target "--target=aarch64-none-elf")
          ($_exported (ct:run ($tool "export-c" $module "--cc" "clang" "--std=c11" "--plan"
                               $plan "-o" $file "--" $target) 0))
          ($_contract (front:markers arm-output (ct:read $file) ("AArch64 AAPCS64" "(char)-1 > 0")))
          ($_function (front:markers arm-plan (ct:read $plan) ("(function score ")))
          ($_checked (ct:run ("clang" $target "-std=c11" "-fsyntax-only" $file) 0))
          ($_signed (ct:refuse ("clang" $target "-fsigned-char" "-std=c11" "-fsyntax-only" $file)
                               "AArch64 AAPCS64"))
          ($x86 (ct:file "x86.c"))
          ($_host (ct:run ($tool "export-c" $module "--cc" "gcc" "--std=c11" "-o" $x86 "--") 0))
          ($_valid (ct:run ("gcc" "-std=c11" "-fsyntax-only" $x86) 0))
          ($riscv (ct:file "riscv.c")))
     (ct:refuse ($tool "export-c" $module "--cc" "clang" "--std=c11" "-o" $riscv "--"
                  "--target=riscv64-none-elf") "no ABI model")))

(= (arm:suite)
   (let* (($tool (ct:cesta))
          ($module (fixture:save (ct:work) "unit.cesta" (arm:source)))
          ($_verified (arm:generate $tool $module))
          ($plain (fixture:save (ct:work) "plain.c"
              "struct Pair { char tag; long value; long double weight; }; int size(void){return sizeof(struct Pair);}\n"))
          ($object (ct:file "plain.o"))
          (($_out $warnings) (ct:run ($tool "cc" "--read-warnings" "--cc" "clang" "--target=aarch64-none-elf"
                                      "-Werror" "-c" $plain "-o" $object) 0))
          ($_admitted (front:markers census $warnings ("syntax and types admitted (aarch64-aapcs64-lp64)")))
          ($tables (front:tool ("abi-tables" "--abi=aarch64-aapcs64-lp64")))
          ($_abi (front:markers abi $tables ("(abi-tables aarch64-aapcs64-lp64"))))
     (Passed "Cesta AAPCS64 ownership, export and census passed, including signed-char and unknown-target refusals")))

!(ct:begin "aarch64-abi")
!(ct:check (collapse (arm:suite)))
