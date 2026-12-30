; A bounded count should optimize to unchecked multiplication. The wider
; count must retain its reachable overflow branch.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")
!(import! &self "macro_library.metta")

(= (sizes:checks)
   "
static int order, length_calls, place_calls;
static size_t cells[2];
uint64_t length(void) { order=order*10+1; ++length_calls; return 3; }
size_t *place(void) { order=order*10+2; ++place_calls; return &cells[1]; }
int main(void) {
    size_t out=99; uint32_t small=99;
    if (!bytes32(UINT32_MAX,&out) || out!=(size_t)UINT32_MAX*sizeof(Pair)) return 1;
    out=99; if (!bytes64(SIZE_MAX/sizeof(Pair),&out) || out!=SIZE_MAX/sizeof(Pair)*sizeof(Pair)) return 2;
    out=99; if (bytes64(SIZE_MAX/sizeof(Pair)+1,&out) || out!=99) return 3;
    out=99; if (bytes_signed(-1,&out) || out!=99) return 4;
    if (!bytes_signed(5,&out) || out!=5*sizeof(Pair)) return 5;
    small=99; if (!bytes_narrow(UINT32_MAX/sizeof(Pair),&small) || small!=UINT32_MAX/sizeof(Pair)*sizeof(Pair)) return 6;
    small=99; if (bytes_narrow(UINT32_MAX/sizeof(Pair)+1,&small) || small!=99) return 7;
    small=99; if (!grow(0,&small) || small!=8) return 8;
    small=99; if (!grow(5,&small) || small!=10) return 9;
    small=99; if (!grow(UINT32_MAX/2,&small) || small!=UINT32_MAX-1) return 10;
    small=99; if (grow(UINT32_MAX/2+1,&small) || small!=99) return 11;
    if (!ordered() || order!=12 || length_calls!=1 || place_calls!=1 || cells[1]!=3*sizeof(Pair)) return 12;
    return 0;
}
")

(= (sizes:source $dir $name $module $body)
   (let $forms (str:join ""
     ("(include <stdint.h>) (include <stddef.h>) (include <stdlib.h>) "
      (fixture:use $module "Checked")
      "(native \"typedef struct { uint64_t left, right; } Pair;\") " $body))
     (fixture:save $dir (str:concat $name ".cesta") (fixture:document $forms))))

(= (sizes:program)
   (str:join ""
     ("(fn int bytes32 ((uint32_t length) (size_t (* out)))
        (return (array-bytes Pair uint32_t size_t length (* out))))
       (fn int bytes64 ((uint64_t length) (size_t (* out)))
        (return (array-bytes Pair uint64_t size_t length (* out))))
       (fn int bytes_signed (((long long) length) (size_t (* out)))
        (return (array-bytes Pair (long long) size_t length (* out))))
       (fn int bytes_narrow ((uint32_t length) (uint32_t (* out)))
        (return (array-bytes Pair uint32_t uint32_t length (* out))))
       (fn int grow ((uint32_t capacity) (uint32_t (* out)))
        (return (doubled-capacity uint32_t 8u capacity (* out))))
       (native \"uint64_t length(void); size_t *place(void);\")
       (fn int ordered (void) (return (array-bytes Pair uint64_t size_t (call length) (* (call place)))))
       (native " (json:stringify (sizes:checks)) ")")))

(= (sizes:header)
   "#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
typedef struct { uint64_t left, right; } Pair;\n")

(= (sizes:reference)
   (str:join ""
     ((sizes:header)
      "#define ARRAY_BYTES(E,C,S,x,y) __extension__ ({ C saved=(x); S *target=&(y); __extension__ ({ S bytes; int accepted=0; if (!__builtin_mul_overflow(saved,sizeof(E),&bytes)) {*target=bytes;accepted=1;} accepted; }); })
#define DOUBLED(C,i,c,y) __extension__ ({ C first=(i); C saved=(c); C *target=&(y); __extension__ ({ _Static_assert((C)-1>0,\"doubled-capacity count must be unsigned\"); C next=first; int accepted=1; if (saved) if (__builtin_add_overflow(saved,saved,&next)) accepted=0; if (accepted) *target=next; accepted; }); })
int bytes32(uint32_t length,size_t *out) {return ARRAY_BYTES(Pair,uint32_t,size_t,length,*out);}
int bytes64(uint64_t length,size_t *out) {return ARRAY_BYTES(Pair,uint64_t,size_t,length,*out);}
int bytes_signed(long long length,size_t *out) {return ARRAY_BYTES(Pair,long long,size_t,length,*out);}
int bytes_narrow(uint32_t length,uint32_t *out) {return ARRAY_BYTES(Pair,uint32_t,uint32_t,length,*out);}
int grow(uint32_t capacity,uint32_t *out) {return DOUBLED(uint32_t,8u,capacity,*out);}
uint64_t length(void); size_t *place(void);
int ordered(void) {return ARRAY_BYTES(Pair,uint64_t,size_t,length(),*place());}\n"
      (sizes:checks))))

(= (sizes:pair $type)
   (format-args "(fn size_t pair_bytes (({} length)) (block (var size_t bytes)
                  (if (! (array-bytes Pair {} size_t length bytes)) (call abort)) (return bytes)))"
                ($type $type)))

(= (sizes:prepare $module)
   (let* (($fold (fixture:dir "fold"))
          ($plain (fixture:path $fold "unchecked"))
          ($_dir (ct:mkdir $plain))
          ($_small (sizes:source $fold "pair" $module (sizes:pair "uint32_t")))
          ($_big (sizes:source $fold "kept" $module (sizes:pair "uint64_t")))
          ($_unchecked (fixture:save $plain "pair.c" (str:concat (sizes:header)
             "size_t pair_bytes(uint32_t length) {return (size_t)length*sizeof(Pair);}\n"))))
     $fold))

(= (sizes:fold $cc $dir $opt)
   (let* (($flags (library:flags $opt))
          ($unchecked (fixture:path $dir "unchecked"))
          ($stem (str:concat $cc $opt))
          ($checked (fixture:path $dir (str:concat $stem ".o")))
          ($plain (fixture:path $unchecked (str:concat $stem ".o")))
          ($kept (fixture:path $dir (str:concat $stem "-kept.o")))
          ($_small (fixture:run $dir (fixture:cc $cc $flags ("-c" "pair.cesta" "-o" $checked))))
          ($_unchecked (fixture:run $unchecked (append (cons-atom $cc $flags) ("-c" "pair.c" "-o" $plain))))
          ($_identical (ct:same-bytes $checked $plain))
          ($_big (fixture:run $dir (fixture:cc $cc $flags ("-c" "kept.cesta" "-o" $kept))))
          ($symbols (fixture:run $dir ("nm" $kept)))
          ($_kept (ct:require (ct:contains $symbols "abort") (LostOverflowCheck $cc $opt))))
     $opt))

(= (sizes:invalid)
   (("wrong-length"
     "(fn int main (void) (var size_t out 7) (return (array-bytes Pair uint32_t size_t 3 out)))"
     ("Cesta macro argument type"))
    ("wrong-out"
     "(fn int main (void) (var int out 7) (return (array-bytes Pair uint32_t size_t 3u out)))"
     ("Cesta macro argument type"))
    ("const-out"
     "(fn int main (void) (var (const size_t) out 7) (return (array-bytes Pair uint32_t size_t 3u out)))"
     ("Cesta macro argument type"))
    ("incomplete-element"
     "(native \"struct opaque;\") (fn int main (void) (var size_t out 7)
       (return (array-bytes (struct opaque) uint32_t size_t 3u out)))"
     ("incomplete"))
    ("signed-capacity"
     "(fn int main (void) (var int out 7) (return (doubled-capacity int 8 4 out)))"
     ("doubled-capacity count must be unsigned"))
    ("builtin-capture"
     "(define (__builtin_mul_overflow x y p) \"0\")
      (fn int main (void) (var size_t out 0) (return (array-bytes Pair uint32_t size_t 3u out)))"
     ("Cesta_macro_name_is_a_preprocessor_macro"))))

(= (sizes:reject $dir $cc $module ($name $body $markers))
   (let $path (sizes:source $dir $name $module $body)
     (library:reject $dir $cc $name $path () $markers)))

(= (sizes:compiler $cc $module $source $manual $fold)
   (let* (($dir (fixture:dir $cc))
          ($objects (library:objects $cc $dir $source $manual))
          ($folded (map-atom ("-O1" "-O2") $opt (sizes:fold $cc $fold $opt)))
          ($plain (library:expanded $cc $dir $source))
          ($_exported (library:export-run $cc $dir $plain "exported" ()))
          ($refused (map-atom (sizes:invalid) $row (sizes:reject $dir $cc $module $row)))
          ($_checked (ct:require (and (== (size-atom $refused) 6) (== $folded ("-O1" "-O2")))
                                (MissingSizeChecks $cc))))
     (JsonObject ((JsonPair "compiler" $cc) (JsonPair "objects" (JsonArray $objects))
                  (JsonPair "folded_where_impossible" (JsonArray $folded))
                  (JsonPair "check_kept_where_reachable" true)
                  (JsonPair "failure_preserves_destination" true)
                  (JsonPair "ordered_once" true) (JsonPair "exported_native" true)
                  (JsonPair "negative_controls" 6)))))

(= (sizes:suite)
   (let* (($module (ct:source "macros/Sizes.module"))
          ($source (sizes:source (ct:work) "program" $module (sizes:program)))
          ($manual (fixture:dir "handwritten"))
          ($_file (fixture:save $manual "program.c" (sizes:reference)))
          ($fold (sizes:prepare $module))
          ($rows (map-atom ("gcc" "clang") $cc (sizes:compiler $cc $module $source $manual $fold)))
          ($_saved (library:summary "macro-sizes-tests" $rows $module)))
     (Passed "Cesta array sizes passed overflow and effect checks, four folding comparisons, two exports and 12 refusals")))

!(ct:begin "macro-sizes")
!(ct:check (collapse (sizes:suite)))
