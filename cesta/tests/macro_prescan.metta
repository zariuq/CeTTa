; A duplicated check must not duplicate a preprocessor effect. The
; repeat-twice case separately counts the two ordinary C calls.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")

(= (prescan:body)
   "Module Body { Theory Macros() { Empty Terms {
      Counter . Expr ::= \"(\" \"counter-body\" \")\";
    } Equations {
      (Counter) == (Macro \"cesta-macro/1\" (Profile \"gnu11\") (Arguments)
        (Result (CType int) \"value\") (Locals)
        (Template (Capture \"ordinary\" \"__COUNTER__\")));
    } } }\n")

(= (prescan:cases $controls $body)
   (("once" "(twice-once __COUNTER__)" 0 0 $controls "Arithmetic")
    ("repeat" "(repeat-twice (call tick (& n) __COUNTER__))" 0 2 $controls "Arithmetic")
    ("deferred" "(choose-lazy 0 __COUNTER__ __COUNTER__)" 1 0 $controls "Arithmetic")
    ("nested" "(twice-once (twice-once __COUNTER__))" 0 0 $controls "Arithmetic")
    ("body" "(counter-body)" 0 0 $body "Macros")))

(= (prescan:one $dir $cc ($name $expr $expected $calls $definitions $theory))
   (let* (($forms (str:join "" ((fixture:use $definitions $theory)
            "(native \"int tick(int *n,int value) {++*n;return value;}\") "
            "(fn int main (void) (var int n 0) "
            (format-args "(return (! (&& (== {} {}) (== n {})))))" ($expr $expected $calls)))))
          ($source (fixture:save $dir (str:concat $name ".cesta") (fixture:document $forms)))
          ; The host reader independently checks the generated document.
          ($_parsed (case (parse (ct:read $source))
                      (((cesta native-c/1 compact-c/2 (unit (use-macros $_module $_theory)
                            (native $_body) (fn int main (void) $_var $_return))) true)
                       ($_ (ct:fail (InvalidSource $source))))))
          ($_ran (fixture:compile-run $dir $cc ("-std=gnu11" "-O2" "-Wall" "-Wextra" "-Werror")
                                      $source $name)))
     $name))

(= (prescan:compiler $cc $cases)
   (let* (($dir (fixture:dir $cc))
          ($done (map-atom $cases $row (prescan:one $dir $cc $row)))
          ($_checked (ct:require (== $done ("once" "repeat" "deferred" "nested" "body"))
                                 (MissingCases $cc $done))))
     (JsonObject ((JsonPair "compiler" $cc) (JsonPair "cases" (JsonArray $done))))))

(= (prescan:suite)
   (let* (($body (fixture:save (ct:work) "body.module" (prescan:body)))
          ($cases (prescan:cases (ct:source "tests/modules/MacroControls.module") $body))
          ($results (map-atom ("gcc" "clang") $cc (prescan:compiler $cc $cases)))
          ($_saved (fixture:summary "macro-prescan-tests" $results ())))
     (Passed "Cesta macro prescan passed all five counter and call-count checks under GCC and Clang")))

!(ct:begin "macro-prescan")
!(ct:check (collapse (prescan:suite)))
