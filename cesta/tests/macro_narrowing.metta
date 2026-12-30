; Every accepted conversion commits exactly once, in source order. Every
; rejected conversion leaves the destination unchanged.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")
!(import! &self "macro_library.metta")

(= (narrow:checks)
   "
static int order, value_calls, place_calls;
static uint64_t cells[2];
uint64_t input(void) { order=order*10+1; ++value_calls; return 17; }
uint64_t *output(void) { order=order*10+2; ++place_calls; return &cells[1]; }
int main(void) {
    uint32_t u=99; signed char s=11; unsigned char c=22;
    if (!narrow64(UINT32_MAX,&u) || u!=UINT32_MAX) return 1;
    u=99; if (narrow64((uint64_t)UINT32_MAX+1,&u) || u!=99) return 2;
    for (long long n=-300;n<=300;++n) {
        s=11; int signed_ok=narrow_signed(n,&s);
        if (signed_ok!=(n>=-128 && n<=127) || (signed_ok ? s!=n : s!=11)) return 3;
        c=22; int unsigned_ok=narrow_unsigned(n,&c);
        if (unsigned_ok!=(n>=0 && n<=255) || (unsigned_ok ? c!=n : c!=22)) return 4;
    }
    s=11; if (narrow_wide(UINT64_MAX,&s) || s!=11) return 5;
    if (!ordered() || order!=12 || value_calls!=1 || place_calls!=1 || cells[1]!=17) return 6;
    return 0;
}\n")

(= (narrow:program)
   (str:join ""
     ("(fn int narrow64 ((uint64_t value) (uint32_t (* out)))
        (return (try-narrow uint64_t uint32_t value (* out))))
       (fn int narrow_signed (((long long) value) ((signed char) (* out)))
        (return (try-narrow (long long) (signed char) value (* out))))
       (fn int narrow_unsigned (((long long) value) ((unsigned char) (* out)))
        (return (try-narrow (long long) (unsigned char) value (* out))))
       (fn int narrow_wide ((uint64_t value) ((signed char) (* out)))
        (return (try-narrow uint64_t (signed char) value (* out))))
       (native \"uint64_t input(void); uint64_t *output(void);\")
       (fn int ordered (void) (return (try-narrow uint64_t uint64_t (call input) (* (call output)))))
       (native " (json:stringify (narrow:checks)) ")")))

(= (narrow:source $dir $name $module $body)
   (let $forms (str:join "" ("(include <stdint.h>) " (fixture:use $module "Checked") $body))
     (fixture:save $dir (str:concat $name ".cesta") (fixture:document $forms))))

(= (narrow:reference)
   (str:concat
     "#include <stdint.h>
#define TRY_NARROW(S,T,x,y) __extension__ ({ S saved=(x); T *place=&(y); __extension__ ({ T converted; int accepted=0; if (!__builtin_add_overflow(saved,0,&converted)) {*place=converted;accepted=1;} accepted; }); })
int narrow64(uint64_t value,uint32_t *out) {return TRY_NARROW(uint64_t,uint32_t,value,*out);}
int narrow_signed(long long value,signed char *out) {return TRY_NARROW(long long,signed char,value,*out);}
int narrow_unsigned(long long value,unsigned char *out) {return TRY_NARROW(long long,unsigned char,value,*out);}
int narrow_wide(uint64_t value,signed char *out) {return TRY_NARROW(uint64_t,signed char,value,*out);}
uint64_t input(void); uint64_t *output(void);
int ordered(void) {return TRY_NARROW(uint64_t,uint64_t,input(),*output());}\n"
     (narrow:checks)))

(= (narrow:negatives)
   (("wrong-input"
     "(fn int main (void) (var int out 7) (return (try-narrow (long long) int 3 out)))"
     ("Cesta macro argument type"))
    ("wrong-place" "(fn int main (void) (return (try-narrow int int 3 0)))"
     ("lvalue" "rvalue" "address"))
    ("float-target"
     "(fn int main (void) (var double out 7.0) (return (try-narrow int double 3 out)))"
     ("integer" "integral" "floating" "double"))
    ("float-input"
     "(fn int main (void) (var int out 7) (return (try-narrow double int 3.0 out)))"
     ("integer" "integral" "floating" "double"))
    ("const-place"
     "(fn int main (void) (var (const int) out 7) (return (try-narrow int int 3 out)))"
     ("Cesta macro argument type"))
    ("bit-field"
     "(native \"struct bits {unsigned value:3;};\")
      (fn int main (void) (var (struct bits) record)
       (return (try-narrow int (unsigned int) 3 (. record value))))"
     ("bit-field" "bit field"))
    ("builtin-capture"
     "(define (__builtin_add_overflow x y p) \"0\")
      (fn int main (void) (var int out 0) (return (try-narrow int int 3 out)))"
     ("Cesta_macro_name_is_a_preprocessor_macro"))))

(= (narrow:reject $dir $cc $module ($name $body $markers))
   (let $source (narrow:source $dir $name $module $body)
     (library:reject $dir $cc $name $source () $markers)))

(= (narrow:compiler $cc $source $manual $module)
   (let* (($dir (fixture:dir $cc))
          ($objects (library:objects $cc $dir $source $manual))
          ($plain (library:expanded $cc $dir $source))
          ($_exported (library:export-run $cc $dir $plain "exported" ()))
          ($refused (map-atom (narrow:negatives) $row (narrow:reject $dir $cc $module $row)))
          ($_count (ct:require (and (== (size-atom $refused) 7) (== (size-atom $objects) 2))
                              (MissingNarrowingCases $cc))))
     (JsonObject ((JsonPair "compiler" $cc) (JsonPair "objects" (JsonArray $objects))
                  (JsonPair "signed_boundaries" 601) (JsonPair "unsigned_boundaries" 601)
                  (JsonPair "failure_preserves_destination" true) (JsonPair "ordered_once" true)
                  (JsonPair "exported_native" true) (JsonPair "negative_controls" 7)))))

(= (narrow:suite)
   (let* (($module (ct:source "macros/Narrowing.module"))
          ($source (narrow:source (ct:work) "program" $module (narrow:program)))
          ($manual (fixture:dir "handwritten"))
          ($_file (fixture:save $manual "program.c" (narrow:reference)))
          ($rows (map-atom ("gcc" "clang") $cc (narrow:compiler $cc $source $manual $module)))
          ($_saved (library:summary "macro-narrowing-tests" $rows $module)))
     (Passed "Cesta narrowing passed signed and unsigned boundaries, effect order, four object comparisons, two exports and 14 refusals")))

!(ct:begin "macro-narrowing")
!(ct:check (collapse (narrow:suite)))
