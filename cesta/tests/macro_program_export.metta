; A use in a short-circuit operand, loop condition or sizeof must stay in
; its evaluation context when exported to plain C.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")
!(import! &self "macro_library.metta")

(= (program:checks)
   "
static int order, input_calls, output_calls, boom_calls, sunk; static uint32_t cell; static uint64_t ticks = 3;
uint64_t input(void) { order = order * 10 + 1; ++input_calls; return 17; }
uint32_t *output(void) { order = order * 10 + 2; ++output_calls; return &cell; }
uint64_t countdown(void) { return ticks == 0 ? 300 : ticks--; }
uint64_t boom(void) { ++boom_calls; return 0; }
int first(void) { order = order * 10 + 3; return 1; }
int second(void) { order = order * 10 + 4; return 2; }
void sink(uint64_t delta) { (void)delta; ++sunk; }
void *grow(void *old, size_t bytes) { return realloc(old, bytes); }
int main(void) {
    uint32_t out = 99; size_t bytes = 0;
    if (!narrow64(UINT32_MAX, &out) || out != UINT32_MAX) return 1;
    out = 99; if (narrow64((uint64_t)UINT32_MAX + 1, &out) || out != 99) return 2;
    order = 0; if (!ordered() || order != 12 || cell != 17) return 3;
    input_calls = 0; if (guarded(0, &out) || input_calls != 0) return 4;
    if (!guarded(1, &out) || input_calls != 1) return 5;
    input_calls = 0; if (chosen(0, &out) != 7 || input_calls != 0) return 6;
    if (looped() != 3) return 7;
    if (unevaluated(&out) != sizeof(int) || boom_calls != 0) return 8;
    if (!nested(&out) || out != 17) return 9;
    out = 0; if (!shadowed(5, &out) || out != 5) return 10;
    if (!pair_bytes(4u, &bytes) || bytes != 4 * sizeof(Pair)) return 11;
    uint32_t next = 0; if (!doubled(0u, &next) || next != 8) return 12;
    int *items = NULL; size_t length = 0, capacity = 0;
    for (int i = 0; i < 20; ++i) if (!push(&items, &length, &capacity, i)) return 13;
    if (length != 20 || items[19] != 19) return 14;
    free(items);
    probed(1); if (STATS ? sunk != 1 : sunk != 0) return 15;
    order = 0; if (sum() != 3 || order != 34) return 16;
    return 0;
}
")

(= (program:prefix)
   "#ifndef STATS\n#define STATS 0\n#endif\nuint64_t input(void); uint32_t *output(void); uint64_t countdown(void); uint64_t boom(void);\nint first(void); int second(void); void sink(uint64_t);\nvoid *grow(void *old, size_t bytes);\ntypedef struct { uint64_t left, right; } Pair;")

(= (program:forms)
   "(fn int narrow64 ((uint64_t value) (uint32_t (* out)))
      (return (try-narrow uint64_t uint32_t value (* out))))
    (fn int ordered (void)
      (return (try-narrow uint64_t uint32_t (call input) (* (call output)))))
    (fn int guarded ((int n) (uint32_t (* out)))
      (return (&& (> n 0) (try-narrow uint64_t uint32_t (call input) (* out)))))
    (fn int chosen ((int flag) (uint32_t (* out)))
      (return (?: flag (try-narrow uint64_t uint32_t (call input) (* out)) 7)))
    (fn int looped (void) (block (var uint8_t small 0) (var int iterations 0)
      (while (try-narrow uint64_t uint8_t (call countdown) small) (++ iterations)) (return iterations)))
    (fn size_t unevaluated ((uint32_t (* out)))
      (return (sizeof (try-narrow uint64_t uint32_t (call boom) (* out)))))
    (fn int nested ((uint32_t (* out))) (block (var uint64_t wide 0)
      (return (try-narrow uint64_t uint32_t (?: (try-narrow uint64_t uint64_t (call input) wide) wide 0) (* out)))))
    (fn int shadowed ((uint64_t accepted) (uint32_t (* converted)))
      (return (try-narrow uint64_t uint32_t accepted (* converted))))
    (fn int pair_bytes ((uint32_t length) (size_t (* bytes)))
      (return (array-bytes Pair uint32_t size_t length (* bytes))))
    (fn int doubled ((uint32_t capacity) (uint32_t (* next)))
      (return (doubled-capacity uint32_t 8u capacity (* next))))
    (fn int push ((int (** buffer)) (size_t (* length)) (size_t (* capacity)) (int value))
      (return (worklist-push int size_t grow (* buffer) (* length) (* capacity) value)))
    (fn void probed ((uint64_t n)) (block (var uint64_t hits 0)
      (if n (probe STATS (++ hits)) (probe STATS (+= hits 2))) (probe STATS (call sink hits))))
    (fn int sum (void) (return (ordered-sum (call first) (call second))))")

(= (program:unit)
   (fixture:document (str:join ""
     ("(include <stdint.h>) (include <stddef.h>) (include <stdlib.h>) "
      (fixture:use (ct:source "macros/Narrowing.module") "Checked")
      (fixture:use (ct:source "macros/Sizes.module") "Checked")
      (fixture:use (ct:source "macros/Worklists.module") "Growable")
      (fixture:use (ct:source "macros/Probes.module") "Switched")
      (fixture:use (ct:source "tests/modules/MacroControls.module") "Arithmetic")
      "(native " (json:stringify (program:prefix)) ") "
      (program:forms)
      " (native " (json:stringify (program:checks)) ")"))))

(= (program:invalid)
   (let* (($controls (fixture:use (ct:source "tests/modules/MacroControls.module") "Arithmetic"))
          ($probes (fixture:use (ct:source "macros/Probes.module") "Switched")))
     (("deferred" $controls "(fn int f ((int c)) (return (choose-lazy c 1 2)))" "deferred or repeated")
      ("repeated" $controls "(fn int f ((int c)) (return (repeat-twice c)))" "deferred or repeated")
      ("c11-statement" $controls "(fn void f ((int c)) (when c (return)))" "gnu11 profile")
      ("positional-copy" $probes "(fn void f ((int c)) (probe __LINE__ (++ c)))" "preprocessor counter"))))

(= (program:reject ($name $use $body $marker))
   (let* (($tool (ct:cesta))
          ($doc (fixture:document (str:concat $use $body)))
          ($source (fixture:save (ct:work) (str:concat $name ".cesta") $doc))
          ($output (ct:file (str:concat $name ".c")))
          ($_rejected (ct:refuse ($tool "export-c" "--cc" "gcc" $source "-o" $output) $marker)))
     $name))

(= (program:compile $cc $expanded $exported $opt)
   (let* (($extra (if (== $cc "clang") ("-Wno-unevaluated-expression") ()))
          ($flags (append (library:flags $opt) $extra))
          ($stem (str:concat $cc $opt))
          ($plain (ct:file (str:concat $stem "-exported.o")))
          ($direct (ct:file (str:concat $stem "-expanded.o")))
          ($_exported (fixture:run $exported
                         (append (cons-atom $cc $flags) ("-c" "program.c" "-o" $plain))))
          ($_expanded (fixture:run $expanded (fixture:cc $cc $flags ("-c" "program.cesta" "-o" $direct))))
          ($_same (ct:same-bytes $plain $direct))
          ($_switches (map-atom ("0" "1") $stats
            (let* (($exe (ct:file (format-args "{}-stats{}" ($stem $stats))))
                   ($switch (str:concat "-DSTATS=" $stats))
                   ($cmd (append (cons-atom $cc $flags) ($switch "program.c" "-o" $exe)))
                   ($_built (fixture:run $exported $cmd)))
              (fixture:run (ct:work) ($exe)))))
          ($hash (ct:sha256 $plain)))
     (JsonObject ((JsonPair "optimization" $opt) (JsonPair "sha256" $hash)))))

(= (program:compiler $cc $source $expanded $exported)
   (let* (($tool (ct:cesta))
          ($first (fixture:path $exported "program.c"))
          ($second (ct:file (str:concat $cc "-again.c")))
          ($_generated (fixture:run (ct:work) ($tool "export-c" "--cc" $cc $source "-o" $first)))
          ($_again (fixture:run (ct:work) ($tool "export-c" "--cc" $cc $source "-o" $second)))
          ($_same (ct:same-bytes $first $second))
          ($text (ct:read $first))
          ($avoid ("cesta_macro_" "MacroNativeArgument" "__VA_ARGS__" "#pragma"))
          ($leaks (filter-atom $avoid $marker (ct:contains $text $marker)))
          ($_checked (ct:require (== $leaks ()) (LeakedHelpers $cc $leaks)))
          ($objects (map-atom ("-O0" "-O2") $opt (program:compile $cc $expanded $exported $opt))))
     (JsonObject ((JsonPair "compiler" $cc) (JsonPair "objects_identical_to_expansion" (JsonArray $objects))))))

(= (program:suite)
   (let* (($expanded (fixture:dir "expanded"))
          ($exported (fixture:dir "exported"))
          ($source (fixture:save $expanded "program.cesta" (program:unit)))
          ($rows (map-atom ("gcc" "clang") $cc (program:compiler $cc $source $expanded $exported)))
          ($rejected (map-atom (program:invalid) $row (program:reject $row)))
          ($_cases (ct:require (== (size-atom $rejected) 4) (MissingRefusals $rejected)))
          ($_summary (fixture:summary "macro-program-export-tests" $rows ((JsonPair "refusals" 4)))))
     (Passed "Cesta program export passed deterministic regeneration, four object comparisons, eight native runs and four refusals")))

!(ct:begin "macro-program-export")
!(ct:check (collapse (program:suite)))
