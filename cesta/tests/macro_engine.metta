; Effects and local names in module-defined macros are compared with
; independently authored C. Invalid signatures and expansions must fail
; for the indicated reason under both native compilers.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")

(= (engine:definitions)
   (("WrongRepeat" "occurrence count")
    ("MissingBinder" "no binder")
    ("MissingDeclaration" "not declared")
    ("WrongNamespace" "different C namespace")))

(= (engine:edits)
   (let $body "(Template (\"+\" (Argument x) (Argument x)))"
     (("version" "\"cesta-macro/1\"" "\"cesta-macro/99\"" "contract")
      ("category" "\"addressable-modifiable\"" "\"fictional-category\"" "value category")
      ("profile" "\"gnu11\"" "\"fictional-profile\"" "profile")
      ("undefined-hole" "(Argument x)" "(Argument absent)" "unknown macro argument")
      ("wrong-hole-sort" $body "(Template (\"+\" (Argument x) (return 0)))" "sort")
      ("hidden-free-name" $body "(Template (\"+\" (Argument x) hidden_caller))" "LocalRef")
      ("bad-type-slot" "(CType int)" "(CType int (\"*\" missing))" "TypeSlot")
      ("head-collision" "\"twice-once\"" "\"+\"" "existing compact form")
      ("opaque-template" $body "(Template (native \"x + x\"))" "opaque source"))))

(= (engine:mutant $tool $text ($name $old $new $diagnostic))
   (let* (($path (ct:file (str:concat $name ".module")))
          ($_edited (ct:write $path (ct:replace-once $text $old $new)))
          ($_refused (ct:refuse ($tool "check-macros" $path "Arithmetic") $diagnostic)))
     $name))

(= (engine:metadata $module)
   (let* (($tool (ct:cesta))
          (($data $_err) (ct:run ($tool "check-macros" $module "Arithmetic") 0))
          ($_contract (ct:require (and (ct:contains $data "(macros cesta-macro/1")
                                      (and (ct:contains $data "Evaluation") (ct:contains $data "LocalRef")))
                                  (IncompleteMacroMetadata $data)))
          ($refused (map-atom (engine:definitions) $row
                      (let ($theory $marker) $row
                        (ct:refuse ($tool "check-macros" $module $theory) $marker))))
          ($text (ct:read $module))
          ($mutants (map-atom (engine:edits) $edit (engine:mutant $tool $text $edit)))
          ($_count (ct:require (and (== (size-atom $refused) 4) (== (size-atom $mutants) 9))
                               (MissingDefinitionChecks $mutants))))
     ((JsonPair "definition_mutants" 9) (JsonPair "negative_theories" 4))))

(= (engine:program)
   "(native \"int sequence; int tick(int x) { sequence = sequence * 10 + x; return x; }\")
    (fn int main ()
      (var int i 3) (var int tmp 90) (var int cesta_macro_0 200) (var int count 0)
      (var int a (twice-once (post++ i)))
      (var int b (ordered-sum (call tick 1) (call tick 2)))
      (var int lazy (choose-lazy 0 (post++ i) (post++ i)))
      (var int repeated (repeat-twice (post++ i)))
      (var int owned (local-plus-one tmp))
      (var int updated (increment-place i))
      (var int nested (twice-once (local-plus-one tmp)))
      (var int nested_effect (twice-once (twice-once (post++ i))))
      (when 1 (+= count 1))
      (return (! (&& (&& (&& (&& (&& (&& (&& (&& (&& (== a 6) (== b 3))
        (== sequence 12)) (== lazy 4)) (== repeated 6)) (== owned 91)) (== updated 8))
        (== i 9)) (== tmp 90)) (&& (&& (== nested 182) (== nested_effect 32))
        (&& (== cesta_macro_0 200) (== count 1)))))))")

(= (engine:handwritten)
   "int sequence; int tick(int x) { sequence = sequence * 10 + x; return x; }
int main(void) {
    int i=3, tmp=90, cesta_macro_0=200, count=0;
    int saved=i++; int a=saved+saved;
    int left=tick(1); int right=tick(2); int b=left+right;
    int condition=0; int lazy=condition ? i++ : i++;
    int repeated=(i++,i++); int owned=tmp+1; int updated=(i+=1);
    int nested=2*(tmp+1); int saved_nested=i++; int inner=saved_nested+saved_nested;
    int nested_effect=inner+inner;
    if (1) count+=1;
    return !(a==6 && b==3 && sequence==12 && lazy==4 && repeated==6 && owned==91 &&
             updated==8 && i==9 && tmp==90 && nested==182 && nested_effect==32 &&
             cesta_macro_0==200 && count==1);
}\n")

(= (engine:source $dir $name $module $theory $body)
   (let $text (str:concat (fixture:use $module $theory) $body)
     (fixture:save $dir (str:concat $name ".cesta") (fixture:document $text))))

(= (engine:flags) ("-std=gnu11" "-O2" "-g0" "-Wall" "-Wextra" "-Werror"))

(= (engine:object $cc $dir $module $source $manual)
   (let* (($obj (fixture:path $dir "program.o"))
          ($ref (fixture:path $manual (str:concat $cc ".o")))
          ($exe (fixture:path $dir "program"))
          ($flags (engine:flags))
          ($_built (fixture:run (ct:work) (fixture:cc $cc $flags ("-MMD" "-MP" "-c" $source "-o" $obj))))
          ($_other (fixture:run $manual (append (cons-atom $cc $flags) ("-c" "program.c" "-o" $ref))))
          ($_same (ct:same-bytes $obj $ref))
          ($_linked (fixture:run $dir ($cc $obj "-o" $exe)))
          ($_ran (fixture:run $dir ($exe)))
          ($deps (ct:read (fixture:path $dir "program.d")))
          ($listed (fixture:run $dir (fixture:cc $cc () ("-MM" $source))))
          ($_deps (ct:require (and (ct:contains $deps $module) (ct:contains $listed $module))
                              (MissingMacroDependency $cc $module))))
     (ct:sha256 $obj)))

(= (engine:bad-calls)
   (("wrong-type" "(fn int main () (return (twice-once 1.0)))" ("Cesta macro argument type"))
    ("not-modifiable" "(fn int main () (return (increment-place 2)))" ("lvalue" "rvalue"))
    ("opaque-argument" "(fn int main () (return (twice-once (native \"2\"))))" ("opaque native"))
    ("wrong-arity" "(fn int main () (return (twice-once 1 2)))" ("requires 1"))))

(= (engine:refuse $cc $dir $module ($name $body $markers))
   (let* (($source (engine:source $dir $name $module "Arithmetic" $body))
          ($object (fixture:path $dir (str:concat $name ".o")))
          ($argv (fixture:cc $cc (engine:flags) ("-c" $source "-o" $object)))
          (($_out $err) (ct:run-options $argv ((cwd $dir)) nonzero))
          ($hits (filter-atom $markers $marker (ct:contains $err $marker))))
     (ct:require (> (size-atom $hits) 0) (WrongDiagnostic $cc $name $err))))

(= (engine:user-module)
   "Module User { Theory Macros() { Empty Terms {
      User . Expr ::= \"(\" \"user-plus\" Expr \")\";
    } Equations {
      (User x) == (Macro \"cesta-macro/1\" (Profile \"gnu11\")
        (Arguments (Arg x (CType int) \"value\" (Evaluation \"once\")))
        (Result (CType int) \"value\") (Locals) (Template (\"+\" (Argument x) 5)));
    } } }\n")

; Rebuilding an unchanged project must leave user.o alone. Changing the
; macro definition alone must rebuild it and change the program's exit.
(= (engine:make $cc $dir)
   (let* (($text (engine:user-module))
          ($module (fixture:save $dir "user.module" $text))
          ($_user (engine:source $dir "user" $module "Macros"
                   "(fn int main () (return (!= (user-plus 2) 7)))"))
          ($file (str:join ""
                   (".DEFAULT_GOAL := user\nCFLAGS := -std=gnu11 -O2 -g0 -Wall -Wextra -Werror\n"
                    "CPPFLAGS := -MMD -MP\ninclude " (ct:source "cesta.mk")
                    "\nuser: user.o\n\t$(CC) user.o -o user\n-include user.d\n")))
          ($_make (fixture:save $dir "Makefile" $file))
          ($compiler (str:concat "CC=" $cc))
          ($tool (str:concat "CESTA=" (ct:cesta)))
          ($cmd ("make" "-s" $compiler $tool))
          ($_built (fixture:run $dir $cmd))
          ($_ran (fixture:run $dir ("./user")))
          ($stamp (fixture:run $dir ("stat" "-c" "%y" "user.o")))
          ($_again (fixture:run $dir $cmd))
          ($steady (fixture:run $dir ("stat" "-c" "%y" "user.o")))
          ($_stable (ct:require (== $stamp $steady) (RebuiltUnchangedMacro $cc)))
          ($_edit (ct:write $module (ct:replace-once $text "(Argument x) 5" "(Argument x) 6")))
          ($_rebuilt (fixture:run $dir $cmd))
          ($changed (fixture:run $dir ("stat" "-c" "%y" "user.o")))
          ($_different (ct:require (not (== $stamp $changed)) (MissedModuleEdit $cc))))
     (ct:run-options ("./user") ((cwd $dir)) 1)))

(= (engine:compiler $cc $module $source $manual)
   (let* (($dir (fixture:dir $cc))
          ($hash (engine:object $cc $dir $module $source $manual))
          ($portable (engine:source $dir "portable" $module "Arithmetic"
                      "(fn int main (void) (var int n 0) (when 1 (+= n 1)) (return (!= n 1)))"))
          ($_strict (fixture:compile-run $dir $cc ("-std=c11" "-pedantic-errors" "-Wall" "-Wextra" "-Werror")
                     $portable "portable"))
          ($bad (map-atom (engine:bad-calls) $row (engine:refuse $cc $dir $module $row)))
          ($_refused (ct:require (== $bad (true true true true)) (MissingCallRefusals $cc)))
          ($_made (engine:make $cc $dir)))
     (JsonObject ((JsonPair "compiler" $cc) (JsonPair "object_sha256" $hash)
                  (JsonPair "portable_statement" true) (JsonPair "user_module_dependency" true)))))

(= (engine:suite)
   (let* (($module (ct:source "tests/modules/MacroControls.module"))
          ($definitions (engine:metadata $module))
          ($source (engine:source (ct:work) "program" $module "Arithmetic" (engine:program)))
          ($manual (fixture:dir "handwritten"))
          ($_native (fixture:save $manual "program.c" (engine:handwritten)))
          ($rows (map-atom ("gcc" "clang") $cc (engine:compiler $cc $module $source $manual)))
          ($digest (ct:sha256 $module))
          ($extra (append $definitions ((JsonPair "module_sha256" $digest))))
          ($_saved (fixture:summary "macro-engine-tests" $rows $extra)))
     (Passed "Cesta macros passed 13 definition and eight invocation refusals, handwritten object comparisons and incremental module edits")))

!(ct:begin "macro-engine")
!(ct:check (collapse (engine:suite)))
