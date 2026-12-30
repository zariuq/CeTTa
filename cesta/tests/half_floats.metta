; Verify both formats under two data models, including pairwise
; arithmetic conversions, compound expressions and native vector headers.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")
!(import! &self "presentation_cases.metta")

(= (half:unit)
   "
_Float16 h; __bf16 b; float f; double d; long double l; int i; unsigned long u; _Bool z;
_Float16 hs[3]; __bf16 *bp; _Complex _Float16 ch; _Float16 const _Complex cc;
_Float16 take(_Float16 x, __bf16 y) { return x + (_Float16)y; }
int pass(int n, ...);
struct record { _Float16 half; __bf16 brain; char tail; };
_Static_assert(sizeof(_Float16) == 2 && _Alignof(_Float16) == 2, \"binary16\");
_Static_assert(sizeof(__bf16) == 2 && _Alignof(__bf16) == 2, \"bfloat16\");
_Static_assert(sizeof(struct record) == 6, \"record\");
void use(void) {
    (void)(h + h); (void)(h + i); (void)(h + u); (void)(h + z); (void)(h + f); (void)(h + d); (void)(h + l);
    (void)(b + b); (void)(b + i); (void)(b + f); (void)(b + d); (void)(h + b); (void)(b * h);
    (void)(i ? h : b); (void)(i ? b : f); (void)(-h); (void)(+b); (void)(!h); (void)(h < b);
    (void)(1.5f16 * h); (void)(0.0F16 + i); (void)(0x1.8p1f16 + b); (void)(h += 1); (void)(b *= f);
    (void)(hs[1] + *bp); (void)(ch + h); (void)(cc * f); (void)take(h, b); (void)take(1, 2.5); (void)pass(2, h, b);
    (void)(_Float16)d; (void)(__bf16)i; (void)(int)h; (void)sizeof(h + b);
}
")

(= (half:probe $cc $source $abi $machine)
   (let* (($tool (ct:cesta))
          ($name (format-args "half-{}{}" ($cc (car-atom $machine))))
          ($flags (append ($cc "-std=gnu11") $machine))
          (($preprocessed $_diag) (ct:run (append $flags ("-E" "-P" $source)) 0))
          ($unit (fixture:save (ct:work) (str:concat $name ".i") $preprocessed))
          ($dialect (str:concat "--dialect=" $cc))
          ($target (str:concat "--abi=" $abi))
          (($data $summary) (ct:run ($tool "probe" "--std=gnu11" $dialect $target $unit) 0))
          ($file (fixture:save (ct:work) (str:concat $name ".probe.c") $data))
          ($_checked (ct:run (append $flags ("-Werror" "-fsyntax-only" $file)) 0))
          ($reported (index-atom (str:split "probes: " $summary) 1))
          ($typed (str:string->number (car-atom (str:split " typed" $reported))))
          ($_count (ct:require (>= $typed 150) (MissingExpressions $cc $abi $summary))))
     (JsonObject ((JsonPair "compiler" $cc) (JsonPair "abi" $abi) (JsonPair "typed_expressions" $typed)))))

(= (half:compiler $cc $source)
   (let* (($wide (half:probe $cc $source "x86_64-sysv-lp64" ("-m64")))
          ($small (half:probe $cc $source "i386-sysv-ilp32" ("-m32" "-msse2"))))
     ($wide $small)))

(= (half:vectors)
   (let* (($dir (ct:work))
          ($printed (fixture:dir "printed-gcc"))
          ($name "intrinsics-gcc.c")
          ($source (fixture:save $dir $name
             "#include <immintrin.h>\n_Float16 scale(_Float16 x, __bf16 y) { return x * (_Float16)y + 1.5f16; }\n__m128 add(__m128 a, __m128 b) { return _mm_add_ps(a, b); }\n"))
          ($tree (front:tool ("read" "--cc" "gcc" "-std=gnu11" "-O2" $source)))
          ($ast (fixture:save $dir "intrinsics-gcc.sexp" $tree))
          ($_emitted (fixture:save $printed $name (front:write "--std=gnu11" $ast)))
          ($a (ct:file "original.o"))
          ($b (ct:file "printed.o"))
          ($_native (fixture:run $dir ("gcc" "-std=gnu11" "-O2" "-c" $name "-o" $a)))
          ($_printed (fixture:run $printed ("gcc" "-std=gnu11" "-O2" "-c" $name "-o" $b)))
          ($_same (ct:same-bytes $a $b))
          ($size (str:byte-length $tree)))
     (JsonObject ((JsonPair "compiler" "gcc") (JsonPair "header" "immintrin.h")
                  (JsonPair "tree_bytes" $size) (JsonPair "object_identical" true)))))

(= (half:reject $declaration)
   (let* (($tool (ct:cesta))
          ($file (fixture:save (ct:work) "refused.c" (str:concat $declaration "\n")))
          (($_out $err) (ct:run ($tool "types" "--std=gnu11" $file) nonzero))
          ($_why (ct:require (or (ct:contains $err "invalid type specifier combination")
                                  (ct:contains $err "syntax")) (UnexpectedFailure $file $err))))
     (map-atom ("gcc" "clang") $cc (ct:run ($cc "-std=gnu11" "-fsyntax-only" $file) nonzero))))

(= (half:absent $type)
   (let* (($tool (ct:cesta))
          ($source (fixture:save (ct:work) (format-args "absent-{}.c" ($type)) (str:concat $type " x;\n"))))
     (ct:refuse ($tool "types" "--std=gnu11" "--abi=x86_64-windows-llp64" $source)
                "is not available on this target")))

(= (half:suite)
   (let* (($source (fixture:save (ct:work) "half.c" (half:unit)))
          ($gcc (half:compiler "gcc" $source))
          ($header (half:vectors))
          ($clang (half:compiler "clang" $source))
          ($rows (append $gcc (cons-atom $header $clang)))
          ($invalid ("_Complex __bf16 x;" "long _Float16 x;" "unsigned _Float16 x;"
                     "_Float16 _Float16 x;" "_Float16 float x;"))
          ($_negative (map-atom $invalid $decl (half:reject $decl)))
          ($_absent (map-atom ("_Float16" "__bf16") $type (half:absent $type)))
          ($_report (ct:summary "half-float-tests/summary.json" (JsonObject ((JsonPair "records" (JsonArray $rows)))))))
     (Passed "Cesta half floats passed x86-64/i386 expression probes, GCC vector header object identity and target/type refusals")))

!(ct:begin "half-floats")
!(ct:check (collapse (half:suite)))
