; Counter declarations and spelling literals for the native fixture.
; The public enumeration and names must agree with handwritten C.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")
!(import! &self "table_cases.metta")

(= (counter:flags) ("-std=c11" "-g0" "-Wall" "-Wextra" "-Werror" "-pedantic"))

(= (counter:export $dir $name)
   (let* (($file (fixture:path $dir (str:concat $name ".export")))
          ($first (fixture:path $dir (str:concat $name ".h")))
          ($second (str:concat $first ".again"))
          ($_made (table:run ("export-header" $file "-o" $first)))
          ($_again (table:run ("export-header" $file "-o" $second))))
     (ct:same-bytes $first $second)))

(= (counter:pair $dir)
   (map-atom ("counters" "counter-names") $spec (counter:export $dir $spec)))

(= (counter:uses)
   "const char *const *table_names(void) { return PROBE_COUNTER_NAMES; }
int table_count(void) { return PROBE_COUNTER_COUNT; }
const char *table_name(ProbeCounter c) { return c < PROBE_COUNTER_COUNT ? PROBE_COUNTER_NAMES[c] : \"unknown-counter\"; }\n")

(= (counter:assert ($id $name $_spelling))
   (format-args "_Static_assert(PROBE_COUNTER_{} == {}, \"{}\");\n" ($name $id $name)))

(= (counter:fixture)
   (let* (($files ("counters.data" "counters.export" "counter-names.export"))
          ($_copied (map-atom $files $name
                      (fixture:save (ct:work) $name (ct:read (ct:source (str:concat "tests/export/" $name))))))
          ($_headers (counter:pair (ct:work)))
          ($source (parse (ct:read (ct:file "counters.data"))))
          ($rows (case $source
                   (((cesta-counters/1 (enum ProbeCounter) (prefix PROBE_COUNTER_) (count COUNT)
                      (names PROBE_COUNTER_NAMES) (profile dense) $table) (cdr-atom $table))
                    ($_ (ct:fail BadCounterFixture)))))
          ($checks (str:join "" (map-atom $rows $row (counter:assert $row))))
          ($manual (fixture:dir "ref"))
          ($gen (fixture:dir "gen"))
          ($reference (ct:read (ct:source "tests/export/counters-reference.c")))
          ($_manual (fixture:save $manual "table.c" (str:join "\n" ($reference (counter:uses)))))
          ($_gen (fixture:save $gen "table.c" (str:join ""
                 ("#include \"../counters.h\"\n#include \"../counter-names.h\"\n" $checks (counter:uses)))))
          ($_all (ct:require (== (size-atom $rows) 4) (CounterRows $rows))))
     (size-atom $rows)))

(= (counter:compile $cc $opt $side)
   (let* (($dir (ct:file $side))
          ($object (ct:file (format-args "{}-{}{}.o" ($side $cc $opt))))
          ($base (cons-atom $cc (counter:flags)))
          ($_built (fixture:run $dir (append $base ($opt "-c" "table.c" "-o" $object)))))
     $object))

(= (counter:objects $cc)
   (map-atom ("-O0" "-O2") $opt
     (let* (($ref (counter:compile $cc $opt "ref"))
            ($gen (counter:compile $cc $opt "gen"))
            ($_same (ct:same-bytes $ref $gen))
            ($hash (ct:sha256 $gen)))
       (JsonObject ((JsonPair "compiler" $cc) (JsonPair "optimization" $opt) (JsonPair "sha256" $hash))))))

(= (counter:invalid)
   (("gap" "dense" "(0 A \"a\") (2 B \"b\")" "dense table expects ID 1")
    ("order" "dense" "(1 A \"a\") (0 B \"b\")" "dense table expects ID 0")
    ("duplicate-name" "dense" "(0 A \"a\") (1 A \"b\")" "duplicate row name")
    ("duplicate-spelling" "dense" "(0 A \"a\") (1 B \"a\")" "duplicate row spelling")
    ("identifier" "dense" "(0 9A \"a\")" "row name must be a C identifier")
    ("count-collision" "dense" "(0 COUNT \"a\")" "row name collides with the count")
    ("spelling" "dense" "(0 A \"a\\\\b\")" "printable ASCII")
    ("leading-zero" "dense" "(00 A \"a\")" "decimal natural number")
    ("sparse" "sparse" "(0 A \"a\")" "dense profile")))

(= (counter:data $profile $rows)
   (format-args "(cesta-counters/1 (enum T) (prefix P_) (count COUNT) (names N) (profile {}) (rows {}))\n"
                ($profile $rows)))

(= (counter:reject ($name $profile $body $marker))
   (let* (($tool (ct:cesta))
          ($_data (fixture:save (ct:work) (str:concat $name ".data") (counter:data $profile $body)))
          ($spec (format-args "(cesta-export/1 (header H) (counters \"{}.data\"))\n" ($name)))
          ($file (fixture:save (ct:work) (str:concat $name ".export") $spec))
          ($header (ct:file (str:concat $name ".h")))
          ($_refused (ct:refuse ($tool "export-header" $file "-o" $header) $marker)))
     (ct:require (not (fs:exists $header)) (WroteInvalidHeader $name))))

(= (counter:spellings)
   (let* (($codes (map-atom (list:range 95) $i (+ 32 $i)))
          ($printable (filter-atom $codes $v (not (or (== $v 34) (== $v 92)))))
          ($all (str:from-codepoints $printable)))
     ("??=" "??/" "??'" "??(" "??)" "??!" "??<" "??>" "??-" "???=" "?" $all)))

; Expected bytes are emitted as integers. No reference literal is exposed
; to the C frontend's own trigraph or escape processing.
(= (counter:bytes $i $spelling)
   (let* (($bytes (append (str:byte-values $spelling) (0)))
          ($numbers (str:join ", " (map-atom $bytes $v (str:number->string $v)))))
     (str:join "" ((format-args "static const unsigned char expected{}[] = " ($i))
                   "{" $numbers "};\n"))))

(= (counter:literals $dir)
   (let* (($words (counter:spellings))
          ($indices (list:range (size-atom $words)))
          ($rows (map-atom $indices $i
                   (format-args "({} S{} {})" ($i $i (json:stringify (index-atom $words $i))))))
          ($_data (fixture:save $dir "counters.data" (counter:data "dense" (str:join " " $rows))))
          ($_enum (fixture:save $dir "counters.export"
                  "(cesta-export/1 (header H_COUNTERS) (counters \"counters.data\"))\n"))
          ($_names (fixture:save $dir "counter-names.export"
                   "(cesta-export/1 (header H_COUNTER_NAMES) (counter-names \"counters.data\"))\n"))
          ($_headers (counter:pair $dir))
          ($expected (map-atom $indices $i (counter:bytes $i (index-atom $words $i))))
          ($checks (map-atom $indices $i
                    (format-args "    if (strcmp(N[{}], (const char *)expected{})) return {};\n" ($i $i (+ 1 $i)))))
          ($text (str:join "" ("#include <string.h>\n#include \"counters.h\"\n#include \"counter-names.h\"\n"
                                (str:join "" $expected) "int main(void) {\n" (str:join "" $checks)
                                "    return 0;\n}\n")))
          ($_saved (fixture:save $dir "literals.c" $text)))
     (size-atom $words)))

(= (counter:profile $dir $cc $standard $opt)
   (let* (($exe (fixture:path $dir (format-args "{}-{}{}" ($cc $standard $opt))))
          ($flags (cons-atom $cc (counter:flags)))
          ($std (str:concat "-std=" $standard))
          ($_built (fixture:run $dir (append $flags ($std $opt "literals.c" "-o" $exe)))))
     (fixture:run $dir ($exe))))

(= (counter:exercise)
   (let* (($dir (fixture:dir "spellings"))
          ($count (counter:literals $dir))
          ($_runs (map-atom ("gcc" "clang") $cc (map-atom ("c11" "gnu11") $std
                    (map-atom ("-O0" "-O2") $opt (counter:profile $dir $cc $std $opt))))))
     (JsonObject ((JsonPair "literals" $count) (JsonPair "compiler_profiles" 8) (JsonPair "all_trigraphs" true)))))

(= (counter:suite)
   (let* (($rows (counter:fixture))
          ($gcc (counter:objects "gcc"))
          ($clang (counter:objects "clang"))
          ($objects (append $gcc $clang))
          ($negative (map-atom (counter:invalid) $row (counter:reject $row)))
          ($_complete (ct:require (== (size-atom $negative) 9) MissingInvalidCounters))
          ($literals (counter:exercise))
          ($digest (ct:sha256 (ct:cesta)))
          ($summary (JsonObject ((JsonPair "rows" $rows) (JsonPair "objects" (JsonArray $objects))
                                 (JsonPair "negative_controls" 9) (JsonPair "spelling_literals" $literals)
                                 (JsonPair "binary_sha256" $digest))))
          ($_reported (ct:summary "export-counters/summary.json" $summary)))
     (Passed "Cesta counters matched four reference objects, nine refusals and 12 spelling literals across eight native profiles")))

!(ct:begin "export-counters")
!(ct:check (collapse (counter:suite)))
