; Preserve the normalized source order, projection columns and header
; bytes even after a failed regeneration.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")
!(import! &self "table_cases.metta")

(= (tables:mutations)
   (("duplicate-table" "(Table Languages" "(Table Profiles" once)
    ("duplicate-column" "(Column code Identifier)" "(Column id Identifier)" all)
    ("missing-primary" "(Key id)" "(Unique id)" once)
    ("empty-key" "(Key id)" "(Key)" once)
    ("duplicate-key-column" "(Key id)" "(Key id id)" once)
    ("missing-key-column" "(Key id)" "(Key absent)" once)
    ("wrong-arity" "(Row 7 he he" "(Row 7 he" all)
    ("wrong-bool" "true pure" "maybe pure" all)
    ("wrong-text" "\"HE\"" "HE" all)
    ("wrong-enum" "true pure" "true absent" all)
    ("empty-enum" "(Enum pure reads writes unknown)" "(Enum)" all)
    ("duplicate-enum" "(Enum pure reads writes unknown)" "(Enum pure pure)" all)
    ("leading-zero" "(Row 7 " "(Row 07 " all)
    ("negative-id" "(Row 7 " "(Row -1 " all)
    ("overflow-id" "(Row 7 " "(Row 18446744073709551616 " all)
    ("repeated-id" "(Row 19 " "(Row 7 " all)
    ("repeated-unique" "extended petta \"extended\"" "extended he \"he\"" all)
    ("dangling-reference" "(Row 7 he he " "(Row 7 he absent " all)
    ("unknown-target" "(Ref Languages id)" "(Ref Missing id)" all)
    ("unknown-target-column" "(Ref Languages id)" "(Ref Languages absent)" all)
    ("non-key-target" "(Ref Languages id)" "(Ref Languages label)" all)
    ("dense-sparse-ids" "(Key id) (Unique language label)" "(Key id) (Unique language label) (Dense id)" all)
    ("dense-text" "(Key id) (Unique label)" "(Key id) (Unique label) (Dense id)" all)
    ("extra-section" "(Key id) (Unique label)" "(Key id) (Unique label) (Bogus)" all)))

(= (tables:refuse $header $before $name $text)
   (let* (($file (fixture:save (ct:work) (str:concat $name ".data") $text))
          ($_check (table:reject ("tables" "check" $file)))
          ($_export (table:reject ("tables" "header" $file "-o" $header))))
     (ct:require (== $before (ct:read $header)) (DamagedHeader $name))))

(= (tables:mutate $header $before $source ($name $old $new $mode))
   (let* (($text (if (== $mode once) (ct:replace-once $source $old $new) (ct:replace $source $old $new)))
          ($_different (ct:require (not (== $text $source)) (MissingMutation $name))))
     (tables:refuse $header $before $name $text)))

(= (tables:registry)
   (let* (($original (ct:source "tests/tables/Registry.data"))
          ($source (ct:read $original))
          ($normalized (table:run ("tables" "check" $original)))
          ($file (fixture:save (ct:work) "normalized.data" $normalized))
          ($second (table:run ("tables" "check" $file)))
          ($_roundtrip (ct:require (== $normalized $second) TableRoundtrip))
          ($projection (table:run ("tables" "rows" $file "Profiles" "label" "id")))
          ($_order (table:need $file $projection ("(Row \"he\" 7) (Row \"extended\" 19)" "(Columns label id)")))
          ($header (ct:file "rows.h"))
          ($args ("tables" "header" $file "-o" $header))
          ($_generated (table:run $args))
          ($before (ct:read $header))
          ($_again (table:run $args))
          ($_same (ct:require (== (ct:read $header) $before) (RegenerationChanged $header)))
          ($failed (map-atom (tables:mutations) $row (tables:mutate $header $before $source $row)))
          ($_extra (tables:refuse $header $before "extra-document" (str:concat $source "\n(cesta-tables/1)\n")))
          ($_missing (table:reject ("tables" "rows" $file "Profiles" "missing")))
          ($_all (ct:require (== (size-atom $failed) 24) (MissingRegistryMutations $failed))))
     (+ 2 (size-atom $failed))))

(= (tables:edge-data)
   "(cesta-tables/1
     (Table Flags (Columns (Column flag Bool)) (Key flag) (Rows (Row true) (Row false)))
     (Table Text (Columns (Column key Text)) (Key key) (Rows (Row \"a\\x01f??=é\")))
     (Table Edges (Columns (Column id Nat) (Column symbol Identifier) (Column text (Ref Text key))
                           (Column flag (Ref Flags flag))) (Key id)
       (Rows (Row 18446744073709551615 cesta_table_apply_0 \"a\\x01f??=é\" true))))")

(= (tables:edge-c)
   "#include \"edge.h\"
#include <string.h>
#define CELL(id, symbol, text, flag) static const unsigned char payload[] = text; \\
    _Static_assert(id == UINT64_MAX, \"explicit id changed\"); \\
    _Static_assert(flag == 1, \"reference scalar type changed\"); \\
    static const char name[] = #symbol;
CESTA_TABLE_Edges_ROWS(CELL)
int main(void) {
    static const unsigned char expected[] = {97, 1, 102, 63, 63, 61, 195, 169, 0};
    return sizeof(payload) != sizeof(expected) || memcmp(payload, expected, sizeof(expected)) ||
           strcmp(name, \"cesta_table_apply_0\");
}\n")

(= (tables:edge)
   (let* (($data (fixture:save (ct:work) "edge.data" (tables:edge-data)))
          ($header (ct:file "edge.h"))
          ($_header (table:run ("tables" "header" $data "-o" $header)))
          ($_source (fixture:save (ct:work) "native.c" (tables:edge-c))))
     (table:builds (ct:work) "native")))

(= (tables:spec)
   "(cesta-export/1 (header REGISTRY_H) (profile c11)
      (table-enum \"normalized.data\" Profiles (enum ProfileId) (prefix PROFILE_) (id id) (name code))
      (table-rows \"normalized.data\" Profiles (macro ENABLED_PROFILES)
        (columns id code label) (where enabled true)))\n")

(= (tables:projection)
   "#include \"registry.h\"
_Static_assert(PROFILE_he == 7 && PROFILE_extended == 19, \"IDs changed\");
#define SUM_ID(id, code, label) + id
_Static_assert((0 ENABLED_PROFILES(SUM_ID)) == UINT64_C(7), \"Nat row changed\");
#define ROW(id, code, label) + 1
enum { enabled = 0 ENABLED_PROFILES(ROW) };
int main(void) { return enabled != 1; }\n")

(= (tables:export $header-name $spec $caller $text)
   (let* (($dir (ct:work))
          ($file (fixture:save $dir (str:concat $header-name ".export") $spec))
          ($plan (ct:file (str:concat $header-name ".plan")))
          ($header (ct:file (str:concat $header-name ".h")))
          ($_made (table:run ("export-header" "--plan" $plan $file "-o" $header)))
          ($_test (fixture:save $dir (str:concat $caller ".c") $text)))
     (map-atom ("gcc" "clang") $cc (table:compile $dir $caller $cc ()))))

(= (tables:bad-projections)
   (("(where enabled true)" "(where enabled maybe)")
    ("(columns id code label)" "(columns absent)")
    ("(id id)" "(id absent)")
    ("(enum ProfileId)" "(enum ProfileId) (enum Other)")
    ("(enum ProfileId)" "(enum ProfileId) (count PROFILE_he)")
    ("(enum ProfileId)" "(enum if)")
    ("(enum ProfileId)" "(enum PROFILE_he)")
    ("(enum ProfileId)" "(enum ProfileId) (count ProfileId)")
    ("(enum ProfileId)" "(enum ProfileId) (where code absent)")
    ("(macro ENABLED_PROFILES)" "(macro if)")
    ("(macro ENABLED_PROFILES)" "(macro ENABLED_PROFILES) (count IGNORED)")
    ("(columns id code label) (where enabled true)" "(columns absent) (where enabled false)")))

(= (tables:bad-spec $spec $i ($old $new))
   (let* (($name (format-args "bad-projection-{}" ($i)))
          ($text (ct:replace-once $spec $old $new)))
     (table:deny-header (ct:work) $name $text)))

(= (tables:projections)
   (let* (($spec (tables:spec))
          ($_projection (tables:export "registry" $spec "projection" (tables:projection)))
          ($edits (tables:bad-projections))
          ($bad (map-atom (list:range 12) $i (tables:bad-spec $spec $i (index-atom $edits $i))))
          ($_cases (ct:require (== (size-atom $bad) 12) (MissingProjectionCases $bad)))
          ($empty (ct:replace-once $spec "(enum ProfileId)" "(enum ProfileId) (where code absent) (count EMPTY_COUNT)"))
          ($_filtered (tables:export "empty" $empty "empty" "#include \"empty.h\"\nint main(void) { return EMPTY_COUNT; }\n"))
          ($dupe (ct:replace-once $spec "(macro ENABLED_PROFILES)" "(macro PROFILE_he)")))
     (table:deny-header (ct:work) "duplicate" $dupe)))

(= (tables:empty-names)
   (let* (($_empty (fixture:save (ct:work) "empty-names.data"
            "(cesta-tables/1 (Table Empty (Columns (Column id Nat) (Column name Text)) (Key id) (Dense id) (Rows)))\n"))
          ($options ("(array names) (id id) (text name) (count COUNT)"
                     "(array names) (id id) (count COUNT)" "(array names) (text name) (count COUNT)")))
     (map-atom $options $fields
       (let $spec (format-args "(cesta-export/1 (header NAMES_H) (profile c11)
                                 (table-names \"empty-names.data\" Empty {}))\n" ($fields))
         (table:deny-header (ct:work) "empty-names" $spec)))))

(= (tables:keywords)
   (let* (($data (fixture:save (ct:work) "keywords.data"
                     "(cesta-tables/1 (Table Keywords (Columns (Column id Nat)
                        (Column code Identifier)) (Key id) (Rows (Row 7 if))))\n"))
          ($_valid (table:run ("tables" "check" $data)))
          ($spec "(cesta-export/1 (header KEYWORDS_H) (profile c11)
                    (table-enum \"keywords.data\" Keywords (enum Keyword) (id id) (name code)))\n")
          ($_invalid (table:deny-header (ct:work) "keywords" $spec))
          ($safe (ct:replace-once $spec "(enum Keyword)" "(enum Keyword) (prefix SAFE_)")))
     (tables:export "keywords" $safe "keywords" "#include \"keywords.h\"\nint main(void) { return SAFE_if != 7; }\n")))

(= (tables:suite)
   (let* (($count (tables:registry))
          ($_projection (tables:projections))
          ($_names (tables:empty-names))
          ($_keywords (tables:keywords))
          ($builds (tables:edge))
          ($checks ("roundtrip" "ordered projections" "sparse IDs" "references" "formal hygiene" "C literal bytes"
                    "refusal preserves output"))
          ($report (JsonObject ((JsonPair "refusals" $count) (JsonPair "builds" $builds)
                                (JsonPair "checks" (JsonArray $checks)))))
          ($_summary (ct:summary "tables/summary.json" $report)))
     (Passed "Cesta tables passed 26 registry refusals, projection failures, sparse IDs, exact literal bytes and row hygiene")))

!(ct:begin "tables")
!(ct:check (collapse (tables:suite)))
