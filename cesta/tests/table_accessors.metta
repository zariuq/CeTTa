; Field enums, key inference, defaults and parameter hygiene of table APIs.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")
!(import! &self "table_cases.metta")

(= (accessor:export)
   (let* (($dir (ct:work))
          ($data (table:copy $dir "accessors" "dialects.data"))
          ($_ok (table:run ("tables" "check" $data)))
          ($spec (table:copy $dir "accessors" "dialects.export"))
          ($plan (ct:file "dialects.plan"))
          ($header (ct:file "dialects.h"))
          ($args ("export-header" "--plan" $plan $spec "-o" $header))
          ($_export (table:run $args))
          ($first (ct:read $header))
          ($_other (table:run $args))
          ($_same (ct:require (== $first (ct:read $header)) (RegenerationChanged $header)))
          ($_fields (table:need $plan (ct:read $plan)
                    ("(cesta-table-field-enum/1 Languages bool_repr TestBoolRepr"
                     "(cesta-table-accessor/1 lang_bool_repr Languages (Key code) (Column bool_repr) (Default he)")))
          ($_native (table:copy $dir "accessors" "harness.c")))
     (table:builds $dir "harness")))

(= (accessor:guards)
   (let* (($peer (fixture:save (ct:work) "macro_collision.c"
                  "#define lang_bool_repr 123\n#include \"dialects.h\"\nint main(void) { return 0; }\n"))
          ($_collision (map-atom ("gcc" "clang") $cc (ct:refuse ($cc "-std=c11" "-fsyntax-only" $peer)
                                                        "lang_bool_repr")))
          ($spec (fixture:save (ct:work) "override.export"
                 "(cesta-export/1 (header OVERRIDE_H) (profile c11)
                   (table-field-enum \"dialects.data\" Modes mode (enum M) (prefix M_) (case exact))
                   (table-accessor \"dialects.data\" Modes (fn mode_id) (key mode) (column mode) (default fast)
                    (key-type M) (key-prefix M_) (key-case exact) (return M) (prefix M_) (case exact)))\n"))
          ($header (ct:file "override.h"))
          ($_ok (table:run ("export-header" $spec "-o" $header)))
          ($_caller (fixture:save (ct:work) "override.c"
                    "#include \"override.h\"\nint main(void) { return mode_id(M_safe) != M_safe; }\n")))
     (map-atom ("gcc" "clang") $cc (table:compile (ct:work) "override" $cc ()))))

(= (accessor:refusals)
   (let* (($data (fixture:save (ct:work) "case_clash.data"
                 "(cesta-tables/1
                   (Table Clash
                    (Columns (Column k (Enum foo Foo)) (Column kw (Enum if else)) (Column flag Bool))
                    (Key k) (Rows (Row foo if true) (Row Foo else false))))\n"))
          ($_valid (table:run ("tables" "check" $data)))
          ($cases (json:array-items (json:parse (table:fixture "accessors/refusals.json"))))
          ($results (map-atom $cases $row
                       (let ($name $source) (json:array-items $row)
                         (table:deny-header (ct:work) (str:concat "bad-" $name) (str:concat $source "\n")))))
          ($_checked (ct:require (== (size-atom $results) 23) (MissingAccessorCases $results))))
     (size-atom $results)))

(= (accessor:suite)
   (let* (($builds (accessor:export))
          ($_guards (accessor:guards))
          ($refusals (accessor:refusals))
          ($checks ("table-field-enum" "table-accessor" "type inference" "Ref key/value"
                    "Nat/Bool/Text/Enum accessors" "where filter" "empty filter"
                    "parameter macro hygiene" "exported macro collision guard" "determinism"))
          ($result (JsonObject ((JsonPair "builds" $builds) (JsonPair "refusals" $refusals)
                                (JsonPair "checks" (JsonArray $checks)))))
          ($_report (ct:summary "table-accessors/summary.json" $result)))
     (Passed "Cesta table accessors passed 23 refusals, inferred and explicit types, filter defaults and macro hygiene")))

!(ct:begin "table-accessors")
!(ct:check (collapse (accessor:suite)))
