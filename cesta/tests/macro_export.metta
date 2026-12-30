; Export each header twice and test the resulting public C API both in
; isolation and in programs with conflicting macros and repeated includes.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")

(= (header:program)
   "
#include <limits.h>
#include <stdlib.h>
#include \"sizes.h\"
#include \"narrowing.h\"
#include \"worklists.h\"
#include \"probes.h\"
#ifndef STATS
#define STATS 0
#endif
static int sunk; static uint64_t sunk_delta;
static void sink(uint64_t delta) { ++sunk; sunk_delta = delta; }
static void *grow(void *old, size_t bytes) { return realloc(old, bytes); }
static void *refuse(void *old, size_t bytes) { (void)old; (void)bytes; return NULL; }
int main(void) {
    size_t out = 99; uint32_t small = 99;
    if (!ct_pair_bytes_u32(UINT32_MAX, &out) || out != (size_t)UINT32_MAX * sizeof(Pair)) return 1;
    out = 99; if (!ct_pair_bytes_u64(SIZE_MAX / sizeof(Pair), &out)) return 2;
    out = 99; if (ct_pair_bytes_u64(SIZE_MAX / sizeof(Pair) + 1, &out) || out != 99) return 3;
    small = 99; if (!ct_doubled_capacity_u32(8u, 0u, &small) || small != 8) return 4;
    small = 99; if (!ct_doubled_capacity_u32(8u, UINT32_MAX / 2, &small) || small != UINT32_MAX - 1) return 5;
    small = 99; if (ct_doubled_capacity_u32(8u, UINT32_MAX / 2 + 1, &small) || small != 99) return 6;
    small = 99; if (!ct_narrow_u64_u32(UINT32_MAX, &small) || small != UINT32_MAX) return 7;
    small = 99; if (ct_narrow_u64_u32((uint64_t)UINT32_MAX + 1, &small) || small != 99) return 8;
    int *items = NULL; size_t length = 0, capacity = 0;
    for (int i = 0; i < 100; ++i) if (!ct_worklist_push_int(grow, &items, &length, &capacity, i)) return 9;
    if (length != 100 || capacity < 100 || items[99] != 99 || items[0] != 0) return 10;
    int *before = items; size_t full = capacity; length = capacity;
    if (ct_worklist_push_int(refuse, &items, &length, &capacity, 7) || items != before || capacity != full) return 11;
    free(items);
    uint64_t hits = 0;
    for (int i = 0; i < 5; ++i) { if (i == 3) break; if (i) ct_probe(STATS, ++hits); else ct_probe(STATS, hits += 2); }
    ct_probe(STATS, sink(hits));
    if (STATS ? (hits != 4 || sunk != 1 || sunk_delta != 4) : (hits != 0 || sunk != 0)) return 12;
    return 0;
}
")

(= (header:shadowed)
   "
#define bytes broken_bytes
#define out broken_out
#define capacity broken_capacity
#define next broken_next
#include \"sizes.h\"
#include \"sizes.h\"
int other(void);
int main(void) {
    int broken_out = 3; size_t place = 0;
    if (!ct_pair_bytes_u32(4u, &place) || place != 4 * sizeof(Pair)) return 1;
    return out == 3 && other() == 0 ? 0 : 2;
}
")

(= (header:specs)
   (("sizes" ("static inline int ct_pair_bytes_u32" "__builtin_mul_overflow"))
    ("narrowing" ("static inline int ct_narrow_u64_u32"))
    ("worklists" ("static inline int ct_worklist_push_int"))
    ("probes" ("#define ct_probe(enabled, effect)"))))

(= (header:generate $name $output)
   (let* (($tool (ct:cesta))
          ($spec (str:concat $name ".export")))
     (fixture:run (ct:work) ($tool "export-header" $spec "-o" $output))))

(= (header:prepare ($name $parts))
   (let* (($work (ct:work))
          ($filename (str:concat $name ".export"))
          ($fixture (ct:source (str:concat "tests/export/" $filename)))
          ($spec (ct:replace (ct:read $fixture) "../../macros/" (ct:source "macros/")))
          ($_spec (fixture:save $work $filename $spec))
          ($first (ct:file (str:concat $name ".h")))
          ($other (ct:file (str:concat $name ".again.h")))
          ($_first (header:generate $name $first))
          ($_other (header:generate $name $other))
          ($_same (ct:same-bytes $first $other))
          ($text (ct:read $first))
          ($avoid ("cesta_macro_" (ct:root) "/home/" "_Generic" "__VA_ARGS__"))
          ($found (filter-atom $avoid $marker (ct:contains $text $marker)))
          ($missing (filter-atom $parts $part (not (ct:contains $text $part))))
          ($long (filter-atom (str:split "\n" $text) $line (> (str:byte-length $line) 160)))
          ($_clean (ct:require (== $found ()) (PrivateTextInHeader $name $found)))
          ($_present (ct:require (== $missing ()) (MissingPublicAPI $name $missing)))
          ($_length (ct:require (== $long ()) (OverlongHeader $name $long)))
          ($hash (ct:sha256 $first)))
     (JsonPair $name $hash)))

(= (header:cc $cc $args)
   (fixture:run (ct:work) (append ($cc "-std=gnu11" "-Wall" "-Wextra" "-Werror" "-pedantic" "-g0") $args)))

(= (header:standalone $cc ($name $_parts))
   (let* (($text (str:join "" ("#include \"" $name ".h\"\nint main(void) { return 0; }\n")))
          ($path (fixture:save (ct:work) (str:concat $name "-alone.c") $text)))
     (header:cc $cc ("-fsyntax-only" $path))))

(= (header:run $cc $name $args)
   (let* (($target (ct:file (str:concat $cc $name)))
          ($_cc (header:cc $cc (append $args ("-o" $target)))))
     (fixture:run (ct:work) ($target))))

(= (header:programs $cc $stats)
   (let $flag (str:concat "-DSTATS=" $stats)
     (map-atom ("-O0" "-O2" "-O3") $opt
       (header:run $cc (format-args "{}-stats{}" ($opt $stats)) ($opt $flag "program.c")))))

(= (header:compiler $cc)
   (let* (($units (map-atom (header:specs) $spec (header:standalone $cc $spec)))
          ($off (header:programs $cc "0"))
          ($on (header:programs $cc "1"))
          ($runs (append $off $on))
          ($_shadow (header:run $cc "-shadowed" ("-O2" "shadowed.c" "other.c")))
          ($_check (ct:require (and (== (size-atom $units) 4) (== (size-atom $runs) 6))
                               (MissingHeaderChecks $cc))))
     (JsonObject ((JsonPair "compiler" $cc) (JsonPair "standalone_headers" 4)
                  (JsonPair "behaviour_profiles" 6) (JsonPair "caller_macro_shadowing" true)
                  (JsonPair "two_translation_units" true)))))

(= (header:invalid)
   (("unknown-constructor" "(function ct_x Missing)" "unknown constructor")
    ("missing-type" "(function ct_x ArrayBytes (element Pair) (count uint32_t))" "missing type parameter size")
    ("unknown-type" "(function ct_x DoubledCapacity (count uint32_t) (width int))" "unknown type parameter")
    ("duplicate-name"
      "(function ct_x DoubledCapacity (count uint32_t)) (function ct_x DoubledCapacity (count uint64_t))"
      "duplicate exported name")
    ("invalid-name" "(function 9x DoubledCapacity (count uint32_t))" "export requires a C name")
    ("value-as-type"
      "(function ct_x ArrayBytes (element Pair) (count uint32_t) (size size_t) (length int))"
      "is not a type parameter")))

(= (header:reject $name $spec $marker)
   (let* (($tool (ct:cesta))
          ($source (fixture:save (ct:work) (str:concat $name ".export") $spec))
          ($output (ct:file (str:concat $name ".h")))
          ($_diagnostic (fixture:refuse (ct:work) ($tool "export-header" $source "-o" $output) $marker))
          ($_empty (ct:require (not (fs:exists $output)) (WroteRefusedHeader $output))))
     $name))

(= (header:negative $module ($name $body $marker))
   (let $spec (format-args "(cesta-export/1 (header CT_N_H) (include \"pair.h\") (use {} Checked) {})\n"
                          ((json:stringify $module) $body))
     (header:reject $name $spec $marker)))

(= (header:once-spec $module $body)
   (format-args "(cesta-export/1 (header CT_ONCE_H) (use {} Arithmetic) {})\n"
                ((json:stringify $module) $body)))

(= (header:once $module)
   (let* (($spec (header:once-spec $module "(function ct_twice Twice)"))
          ($_file (fixture:save (ct:work) "once.export" $spec))
          ($_header (header:generate "once" (ct:file "once.h")))
          ($_source (fixture:save (ct:work) "once.c"
                   "#include \"once.h\"\nstatic int calls; static int tick(void) { ++calls; return 3; }\nint main(void) { int n = ct_twice(tick()); return n == 6 && calls == 1 ? 0 : 1; }\n")))
     (map-atom ("gcc" "clang") $cc
       (map-atom ("-O0" "-O2") $opt (header:run $cc (str:concat $opt "-once") ($opt "once.c"))))))

(= (header:boundaries)
   (let* (($sizes (ct:source "macros/Sizes.module"))
          ($bad (map-atom (header:invalid) $row (header:negative $sizes $row)))
          ($probes (json:stringify (ct:source "macros/Probes.module")))
          ($spec (format-args "(cesta-export/1 (header CT_P_H) (use {} Switched) (function ct_probe Probe))\n"
                              ($probes)))
          ($_probe (header:reject "probe-function" $spec "exported as a macro"))
          ($controls (ct:source "tests/modules/MacroControls.module"))
          ($evaluated ("Twice" "Ordered" "Increment" "Lazy" "Repeated"))
          ($refused (map-atom $evaluated $name
                     (let $body (format-args "(macro ct_bad {})" ($name))
                       (header:reject $name (header:once-spec $controls $body) "has evaluated arguments"))))
          ($_verified (ct:require (and (== (size-atom $bad) 6) (== $refused $evaluated))
                                  (MissingExportRefusals $bad $refused)))
          ($_once (header:once $controls)))
     $refused))

(= (header:suite)
   (let* (($work (ct:work))
          ($_pair (fixture:save $work "pair.h" (ct:read (ct:source "tests/export/pair.h"))))
          ($headers (map-atom (header:specs) $row (header:prepare $row)))
          ($_program (fixture:save $work "program.c" (header:program)))
          ($_shadow (fixture:save $work "shadowed.c" (header:shadowed)))
          ($_other (fixture:save $work "other.c"
                   "#include \"sizes.h\"\nint other(void) { size_t b = 0; return ct_pair_bytes_u32(1u, &b) && b == sizeof(Pair) ? 0 : 1; }\n"))
          ($records (map-atom ("gcc" "clang") $cc (header:compiler $cc)))
          ($refused (header:boundaries))
          ($extra ((JsonPair "headers" (JsonObject $headers)) (JsonPair "negative_controls" 12)
                   (JsonPair "evaluated_macro_refusals" (JsonArray $refused))
                   (JsonPair "function_argument_evaluated_once" true)))
          ($_report (fixture:summary "macro-export-tests" $records $extra)))
     (Passed "Cesta header export passed four reproducible headers, 12 refusals, shadowing, repeated inclusion and single evaluation")))

!(ct:begin "macro-export")
!(ct:check (collapse (header:suite)))
