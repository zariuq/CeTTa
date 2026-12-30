; A disabled probe still typechecks. The optimized object must be the
; same as a separately authored version with every probe removed.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")
!(import! &self "macro_library.metta")

(= (probe:header)
   "#include <stdint.h>
#include <stddef.h>
#ifndef STATS
#define STATS 0
#endif
void sink(int counter, uint64_t delta);\n")

(= (probe:count)
   "(fn size_t count_live (((const unsigned char) (* s)) (size_t n))
     (block (var size_t live 0) (var uint64_t trimmed 0)
      (for (var size_t i 0) (< i n) (++ i)
        (if ([] s i) (++ live) (probe STATS (++ trimmed))))
      (probe STATS (+= trimmed 0))
      (probe STATS (call sink 3 trimmed)) (return live)))")

(= (probe:checks)
   "
static int calls, last_counter; static uint64_t last_delta;
void sink(int counter, uint64_t delta) { ++calls; last_counter=counter; last_delta=delta; }
int main(void) {
    static const unsigned char bytes[] = {1, 0, 2, 0, 0, 3};
    if (count_live(bytes, sizeof bytes) != 3) return 1;
    if (STATS) { if (calls!=1 || last_counter!=3 || last_delta!=3) return 2; }
    else if (calls!=0) return 3;
    return 0;
}
")

(= (probe:reference)
   (str:join ""
     ((probe:header)
      "#define PROBE(E,x) { _Static_assert(__builtin_constant_p(E), \"probe switch must be a constant expression\"); (E) ? (void)(x) : (void)0; }
size_t count_live(const unsigned char *s, size_t n) {
  size_t live = 0; uint64_t trimmed = 0;
  for (size_t i = 0; i < n; ++i) if (s[i]) ++live; else PROBE(STATS, ++trimmed)
  PROBE(STATS, trimmed += 0)
  PROBE(STATS, sink(3, trimmed))
  return live;
}\n"
      (probe:checks))))

(= (probe:without)
   (str:concat (probe:header)
     "size_t count_live(const unsigned char *s, size_t n) {
  size_t live = 0;
  for (size_t i = 0; i < n; ++i) if (s[i]) ++live;
  return live;
}\n"))

(= (probe:source $dir $name $module $body)
   (let $forms (str:join ""
     ("(native " (json:stringify (probe:header)) ") "
      (fixture:use $module "Switched") $body))
     (fixture:save $dir (str:concat $name ".cesta") (fixture:document $forms))))

(= (probe:flags $opt $switch)
   (append (library:flags $opt) ((str:concat "-DSTATS=" $switch))))

(= (probe:objects $cc $dir $source $manual $bare ($switch $opt))
   (let* (($flags (probe:flags $opt $switch))
          ($stem (format-args "{}-stats{}" ($opt $switch)))
          ($hash (library:compare $cc $dir $source $manual $stem $flags))
          ($unit (fixture:path $bare (format-args "{}{}.o" ($cc $stem))))
          ($_compiled (fixture:run $bare (fixture:cc $cc $flags ("-c" "count.cesta" "-o" $unit))))
          ($symbols (fixture:run $bare ("nm" $unit)))
          ($_linked (ct:require (== (ct:contains $symbols " U sink") (== $switch "1"))
                               (UnexpectedSinkReference $cc $opt $switch $symbols))))
     (JsonObject ((JsonPair "stats" $switch) (JsonPair "optimization" $opt) (JsonPair "sha256" $hash)))))

(= (probe:disabled $cc $bare)
   (let* (($flags (probe:flags "-O2" "0"))
          ($without (fixture:path $bare "without"))
          ($off (fixture:path $bare (str:concat $cc "-off.o")))
          ($plain (fixture:path $without (str:concat $cc ".o")))
          ($_checked (fixture:run $bare (fixture:cc $cc $flags ("-c" "count.cesta" "-o" $off))))
          ($_reference (fixture:run $without (append (cons-atom $cc $flags) ("-c" "count.c" "-o" $plain)))))
     (ct:same-bytes $off $plain)))

(= (probe:invalid)
   (("variable-switch"
     "(fn int main (void) (var int enabled 0) (var int hits 0)
       (probe enabled (++ hits)) (return hits))"
     ("probe switch must be a constant expression"))
    ("ill-typed-when-off"
     "(native \"struct box {int v;};\") (fn int main (void) (var (struct box) b)
       (probe STATS (call sink 3 b)) (return 0))"
     ("incompatible" "struct box"))
    ("undeclared-when-off"
     "(fn int main (void) (probe STATS (call missing_sink 3 1)) (return 0))"
     ("missing_sink"))))

(= (probe:reject $dir $cc $module ($name $body $markers))
   (let $path (probe:source $dir $name $module $body)
     (library:reject $dir $cc $name $path ("-Werror" "-DSTATS=0") $markers)))

(= (probe:compiler $cc $module $source $manual $bare)
   (let* (($dir (fixture:dir $cc))
          ($settings (("0" "-O0") ("0" "-O2") ("1" "-O0") ("1" "-O2")))
          ($objects (map-atom $settings $row (probe:objects $cc $dir $source $manual $bare $row)))
          ($_disabled (probe:disabled $cc $bare))
          ($plain (library:expanded $cc $dir $source))
          ($_off (library:export-run $cc $dir $plain "exported0" ("-DSTATS=0")))
          ($_on (library:export-run $cc $dir $plain "exported1" ("-DSTATS=1")))
          ($refused (map-atom (probe:invalid) $row (probe:reject $dir $cc $module $row)))
          ($_complete (ct:require (and (== (size-atom $objects) 4) (== $refused (true true true)))
                                 (MissingProbeCases $cc))))
     (JsonObject ((JsonPair "compiler" $cc) (JsonPair "objects" (JsonArray $objects))
                  (JsonPair "disabled_equals_unprobed" true) (JsonPair "checked_when_off" true)
                  (JsonPair "exported_native" true) (JsonPair "negative_controls" 3)))))

(= (probe:suite)
   (let* (($module (ct:source "macros/Probes.module"))
          ($body (str:join "" ((probe:count) " (native " (json:stringify (probe:checks)) ")")))
          ($source (probe:source (ct:work) "program" $module $body))
          ($manual (fixture:dir "handwritten"))
          ($_file (fixture:save $manual "program.c" (probe:reference)))
          ($bare (fixture:dir "bare"))
          ($_minimal (probe:source $bare "count" $module (probe:count)))
          ($without (fixture:path $bare "without"))
          ($_dir (ct:mkdir $without))
          ($_plain (fixture:save $without "count.c" (probe:without)))
          ($rows (map-atom ("gcc" "clang") $cc (probe:compiler $cc $module $source $manual $bare)))
          ($_saved (library:summary "macro-probes-tests" $rows $module)))
     (Passed "Cesta probes passed eight on/off object checks, disabled code equality, four exported runs and six refusals")))

!(ct:begin "macro-probes")
!(ct:check (collapse (probe:suite)))
