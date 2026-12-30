; Name admission must see the compiler's header and flag environment.
; The exported program must still contain the authored include and call.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")

(= (names:headers)
   (let $ordinary "int cesta_macro_1 = 123;\n#define HIDDEN_VALUE() cesta_macro_1\n"
     (("hidden-variable" $ordinary)
      ("pasted-variable" "int cesta_macro_1 = 123;
#define CAT0(a,b) a ## b
#define CAT(a,b) CAT0(a,b)
#define HIDDEN_VALUE() CAT(cesta_macro_,1)\n")
      ("cpp-name" (str:concat "#define cesta_macro_0 ignored_cpp_name\n" $ordinary))
      ("early-undef" $ordinary)
      ("flag-branch" "#ifdef SELECT_OTHER
int cesta_macro_3=123;
#define HIDDEN_VALUE() cesta_macro_3
#else
int cesta_macro_1=123;
#define HIDDEN_VALUE() cesta_macro_1
#endif\n"))))

(= (names:source $name $header)
   (fixture:document (str:join ""
     ((format-args "(include {}) " ((json:stringify $header)))
      (fixture:use (ct:source "tests/modules/MacroControls.module") "Arithmetic")
      "(fn int main (void) (return (!= (ordered-sum 8 (call HIDDEN_VALUE)) 131))) "
      (if (== $name "early-undef") "(undef HIDDEN_VALUE)" "")))))

(= (names:one $cc $dir ($name $definition))
   (let* (($tool (ct:cesta))
          ($header (str:concat $name ".h"))
          ($_file (fixture:save $dir $header $definition))
          ($source (fixture:save $dir (str:concat $name ".cesta") (names:source $name $header)))
          ($extra (if (== $name "flag-branch") ("-DSELECT_OTHER") ()))
          ($flags (append ("-std=gnu11" "-O2" "-Wall" "-Wextra" "-Werror") $extra))
          ($_direct (fixture:compile-run $dir $cc (append $flags ("-MMD" "-MP")) $source $name))
          ($plain (fixture:path $dir (str:concat $name ".c")))
          ($_expand (fixture:run $dir (append ($tool "expand" "--cc" $cc $source "-o" $plain "--") $flags)))
          ($exe (fixture:path $dir (str:concat $name "-exported")))
          ($_link (fixture:run $dir (append (cons-atom $cc $flags) ($plain "-o" $exe))))
          ($_exported (fixture:run $dir ($exe)))
          ($text (ct:read $plain))
          ($include (format-args "#include \"{}\"" ($header)))
          ($_kept-header (ct:require (ct:contains $text $include) (MissingHeader $plain $include)))
          ($_kept-call (ct:require (ct:contains $text "HIDDEN_VALUE") (MissingCall $plain)))
          ($_clean (ct:require (not (ct:contains $text "#define __GNUC__")) (LeakedPredefines $plain))))
     (JsonObject ((JsonPair "compiler" $cc) (JsonPair "case" $name) (JsonPair "exported_C" true)))))

(= (names:compiler $cc)
   (let $dir (fixture:dir $cc)
     (map-atom (names:headers) $row (names:one $cc $dir $row))))

(= (names:suite)
   (let* (($gcc (names:compiler "gcc"))
          ($clang (names:compiler "clang"))
          ($records (append $gcc $clang))
          ($_count (ct:require (== (size-atom $records) 10) (MissedNativeNameCases $records)))
          ($_saved (fixture:summary "macro-native-name-tests" $records ())))
     (Passed "Cesta preserved hidden names across headers, pasting, undef and flags in 10 native and 10 exported builds")))

!(ct:begin "macro-native-names")
!(ct:check (collapse (names:suite)))
