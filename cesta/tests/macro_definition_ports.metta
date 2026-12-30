; A definition-site function or object can have the same spelling as a
; caller variable and a preprocessor alias. Each must keep its own meaning.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")

(= (ports:flags) ("-std=gnu11" "-O2" "-g0" "-Wall" "-Wextra" "-Werror"))

(= (ports:source $dir $name $prefix $module $theory $body)
   (let $forms (str:join " " ($prefix (fixture:use $module $theory) $body))
     (fixture:save $dir (str:concat $name ".cesta") (fixture:document $forms))))

(= (ports:handwritten)
   "#include <stdlib.h>
#define abs(x) 900
#pragma push_macro(\"abs\")
#undef abs
typedef int fn(int);
static fn *const owned = &abs;
#pragma pop_macro(\"abs\")
int main(void) {
    int abs=333, n=-7; int got=owned(n++);
    return !(got==7 && n==-6 && abs==333 && abs(1)==900);
}\n")

(= (ports:function $dir $cc $module)
   (let* (($source (ports:source $dir "program" "(include <stdlib.h>) (define (abs x) \"900\")"
                    $module "NativeFunctions"
                    "(fn int main (void) (var int abs 333) (var int n (- 7))
                      (var int got (native-abs (post++ n)))
                      (return (! (&& (&& (== got 7) (== n (- 6))) (&& (== abs 333) (== (call abs 1) 900))))))"))
          ($manual (fixture:path $dir "reference"))
          ($_dir (ct:mkdir $manual))
          ($_file (fixture:save $manual "program.c" (ports:handwritten)))
          ($obj (fixture:path $dir "actual.o"))
          ($ref (fixture:path $manual "reference.o"))
          ($flags (ports:flags))
          ($_built (fixture:run $dir (fixture:cc $cc $flags ("-c" $source "-o" $obj))))
          ($_other (fixture:run $manual (append (cons-atom $cc $flags) ("-c" "program.c" "-o" $ref))))
          ($_same (ct:same-bytes $obj $ref))
          ($_linked (fixture:run $dir ($cc $obj "-o" "program")))
          ($_ran (fixture:run $dir ("./program")))
          ($tool (ct:cesta))
          ($expanded (fixture:run $dir ($tool "expand" "--cc" $cc $source)))
          ($_unused (ct:require (not (ct:contains $expanded "provider.h")) (UnusedPort $cc))))
     (ct:sha256 $obj)))

(= (ports:custom $dir $cc $module)
   (let* (($_header (fixture:save $dir "provider.h"
                     "#ifndef PROVIDER_H\n#define PROVIDER_H\nstatic inline int provider(int x) { return x+10; }\n#endif\n"))
          ($source (ports:source $dir "custom" "(include \"provider.h\") (define provider \"caller_provider\")"
                    $module "NativeFunctions"
                    "(fn int main (void) (var int provider 99) (var int n 2)
                      (var int got (apply-native (post++ n)))
                      (return (! (&& (== got 12) (&& (== n 3) (== provider 99))))))")))
     (fixture:compile-run $dir $cc (append (ports:flags) ("-I" $dir)) $source "custom")))

(= (ports:object $dir $cc $module)
   (let* (($_header (fixture:save $dir "object_provider.h" "extern int state;\n"))
          ($source (ports:source $dir "object"
                    "(include \"object_provider.h\") (var int state 4)
                     (native \"int observed_state(void) { return state; }\")"
                    $module "NativeObjects"
                    "(fn int main (void) (var int state 77) (var int n 3)
                      (var int got (add-native-state (post++ n)))
                      (return (! (&& (&& (== got 7) (== n 4)) (&& (== state 77) (== (call observed_state) 7))))))")))
     (fixture:compile-run $dir $cc (append (ports:flags) ("-I" $dir)) $source "object")))

(= (ports:wrong $dir $cc $module)
   (let* (($text (ct:replace-once (ct:read $module)
                  "(CType int (\"function\" TypeSlot int))" "(CType long (\"function\" TypeSlot int))"))
          ($bad (fixture:save $dir "wrong.module" $text))
          ($source (ports:source $dir "wrong" "" $bad "NativeFunctions"
                    "(fn int main (void) (return (native-abs 1)))")))
     ; No warning-as-error flag here. The port type is a hard assertion.
     (fixture:refuse $dir (fixture:cc $cc () ("-std=gnu11" "-c" $source "-o" "wrong.o"))
                     "Cesta native port type")))

(= (ports:compiler $cc $module)
   (let* (($dir (fixture:dir $cc))
          ($hash (ports:function $dir $cc $module))
          ($_call (ports:custom $dir $cc $module))
          ($_value (ports:object $dir $cc $module))
          ($_wrong (ports:wrong $dir $cc $module)))
     (JsonObject ((JsonPair "compiler" $cc) (JsonPair "object_sha256" $hash)
                  (JsonPair "caller_shadowing" true) (JsonPair "CPP_restoration" true)
                  (JsonPair "hard_type_refusal" true)))))

(= (ports:suite)
   (let* (($tool (ct:cesta))
          ($module (ct:source "tests/modules/MacroPorts.module"))
          (($metadata $_err) (ct:run ($tool "check-macros" $module "NativeFunctions") 0))
          ($_ports (ct:require (and (ct:contains $metadata "cesta-macro/2")
                                    (ct:contains $metadata "DefinitionRef")) (MissingPortMetadata $module)))
          ($_negative (ct:refuse ($tool "check-macros" $module "MissingPort") "no native symbol port"))
          ($records (map-atom ("gcc" "clang") $cc (ports:compiler $cc $module)))
          ($_summary (fixture:summary "macro-definition-port-tests" $records ())))
     (Passed "Cesta native ports passed GCC/Clang function, object, CPP restoration and type-refusal checks")))

!(ct:begin "macro-definition-port")
!(ct:check (collapse (ports:suite)))
