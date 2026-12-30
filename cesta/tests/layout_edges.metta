; Word boundaries, long interfaces, name hygiene and header guards.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")
!(import! &self "table_cases.metta")

(= (edges:body "Widths")
   "uint64_t x = UINT64_MAX;
    if (!Raw64_valid(x) || Raw64_encode(x) != x || Raw64_value(x) != x) return 1;
    if (End64_empty(x) != 0 || End64_set_empty(x, 9) != x) return 2;
    if (End64_encode(x, 0) != x || End64_admits(x, 1)) return 3;")

(= (edges:body "Many")
   (let $args (str:join ", " (cons-atom "37" (map-atom (list:range 64) $_i "0")))
     (format-args "if (!ManyFields_admits({})) return 1;
    if (ManyFields_encode({}) != 37 || ManyFields_f0(37) != 37) return 2;
    if (ManyFields_set_f64(37, 9) != 37) return 3;" ($args $args))))

(= (edges:body "Deep")
   "uint64_t x = UINT64_C(0x9e3779b97f4a7c15);
    for (unsigned i = 0; i < 10000; ++i) {
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        if (!DeepPrefix_valid(x) || DeepPrefix_value(x) != x || DeepPrefix_encode(x) != x) return 1;
    }
    if (DeepPrefix_value(UINT64_MAX) != UINT64_MAX || DeepPrefix_encode(UINT64_MAX) != UINT64_MAX) return 2;")

(= (edges:header $module $theory $name)
   (let $out (ct:file (str:concat $name ".h"))
     (table:run ("layout" "header" $module $theory "-o" $out))))

(= (edges:theory $module $name)
   (let* (($_check (table:run ("layout" "check" $module $name)))
          ($_functions (table:run ("layout" "functions" $module $name)))
          ($_header (edges:header $module $name $name))
          ($source (str:join "" ("#include \"" $name ".h\"\nint main(void) {\n    "
                                 (edges:body $name) "\n    return 0;\n}\n")))
          ($_write (fixture:save (ct:work) (str:concat $name ".c") $source)))
     (map-atom ("gcc" "clang") $cc (table:compile (ct:work) $name $cc ("-O2")))))

(= (edges:names)
   (let* (($_header (edges:header (ct:source "tests/layouts/Symbols.module") "Names" "Names"))
          ($_file (fixture:save (ct:work) "names.c"
              "#include \"Names.h\"
inline uint64_t bridge(uint64_t input) {
 return CESTA_LAYOUT_Names_encode_BODY(input, 2, 3, 4, 5, 6, 7, 8);
}
extern uint64_t bridge(uint64_t input);
int main(void) {
 uint64_t word = Names_encode(1, 2, 3, 4, 5, 6, 7, 8);
 return bridge(1) != word || Names_UINT64_C(word) != 1 ||
        Names_uint64_t(word) != 2 || Names_bool(word) != 4;
}\n")))
     (table:builds (ct:work) "names")))

(= (edges:layout $name $field $location)
   (format-args "({}) == (Layout \"cesta-layout/1\" (Word 8) (Fields (Field {} \"value\"))
                 (Case (Place {} (Bits 0 8))) (Location \"{}\"));" ($name $field $field $location)))

(= (edges:module $name $equations)
   (let $text (str:join "" ("Module " $name " { Theory Same() { Empty Equations { " $equations " } } }\n"))
     (fixture:save (ct:work) (str:concat $name ".module") $text)))

(= (edges:shared-guard)
   (let* (($_made (map-atom ("First" "Second") $name
                    (let $file (edges:module $name (edges:layout $name "value" "immutable"))
                      (edges:header $file "Same" $name))))
          ($_file (fixture:save (ct:work) "headers.c"
            "#include \"First.h\"\n#include \"Second.h\"\nint main(void) { return First_value(9) != Second_value(9); }\n")))
     (map-atom ("gcc" "clang") $cc (table:compile (ct:work) "headers" $cc ()))))

(= (edges:collisions)
   (let* (($tool (ct:cesta))
          ($two (str:join " " ((edges:layout "A" "b_c" "immutable") (edges:layout "A_b" "c" "immutable"))))
          ($collision (edges:module "Collision" $two))
          ($atomic (edges:module "Atomic" (edges:layout "A" "atomic_load" "atomic")))
          ($_same (ct:refuse ($tool "layout" "check" $collision "Same") "same C name A_b_c")))
     (ct:refuse ($tool "layout" "check" $atomic "Same") "same C name A_atomic_load")))

(= (edges:suite)
   (let* (($module (ct:source "tests/layouts/Edges.module"))
          ($_word (map-atom ("Widths" "Many" "Deep") $theory (edges:theory $module $theory)))
          ($_names (edges:names))
          ($_headers (edges:shared-guard))
          ($_collisions (edges:collisions)))
     (Passed "Cesta layouts passed 64-bit words and prefixes, empty slots, 65 fields, independent guards and two collision refusals")))

!(ct:begin "layout-edges")
!(ct:check (collapse (edges:suite)))
