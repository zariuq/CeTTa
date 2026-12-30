; Build the same project through Cesta and its plain C export. Both
; executables must exercise the generated field visitor exactly once.
!(import! &self "cesta_test.metta")
!(import! &self "standalone_test.metta")

(= (user:files $dir $cc)
   (let* (($_header (ct:write (str:concat $dir "/words.h")
                     "#include <stdint.h>\n#include <stddef.h>\n#include <stdbool.h>\ntypedef struct Words {const uint32_t *data;} Words;\ntypedef struct TraceContext {unsigned calls;} TraceContext;\nbool touch(TraceContext *,const uint32_t *);\n"))
          ($_schema (ct:write (str:concat $dir "/words.records")
                     (str:join "\n"
                       ("(cesta record-visitors/1 (owner words)"
                        "  (visitor read_word (owner words) (type \"const uint32_t *\")"
                        "    (call touch) (argument value) (effects read)"
                        "    (obligation \"Reads its borrowed word and retains no pointer.\"))"
                        "  (record \"Words\" (function inspect_words) (context \"TraceContext\") (receiver read)"
                        "    (field data (borrow read) (owner words) (visit read_word))))"))))
          ($body (str:join "\n" ("uint32_t first(Words words){return *words.data;}"
                    "bool touch(TraceContext *ctx,const uint32_t *data){++ctx->calls;return *data==7;}"
                    "int main(void){uint32_t data=7;Words words={&data};TraceContext ctx={0};"
                    "return first(words)!=7 || !inspect_words(&ctx,&words) || ctx.calls!=1;}" "")))
          ($_source (ct:write (str:concat $dir "/app.cesta")
                     (str:join "\n" ("(cesta native-c/1 compact-c/2 (unit"
                       "  (ownership (check-all) (record Words (field data (borrow read))))"
                       "  (include \"words.h\") (include \"visitor.h\")"
                       (format-args "  (native {})))" ((json:stringify $body))))))))
     (ct:write (str:concat $dir "/cesta.project")
        (str:join "\n" ((format-args "(cesta project/1 (compiler {}) (out \"out\")" ($cc))
          "  (profile hosted (flags \"-std=c11\" \"-O2\" \"-g0\"))"
          "  (target app (profile hosted) (sources \"app.cesta\") (include \".\")))")))))

(= (user:compiler $cc $env)
   (let* (($tool (ct:cesta))
          ($dir (ct:file $cc))
          ($_dir (ct:mkdir $dir))
          ($_files (user:files $dir $cc))
          ($_visitor (standalone:run $dir $env ($tool "record-visitor" "--schema" "words.records"
                            "-o" "visitor.h" "--cc" $cc "-std=c11" "words.h")))
          ($export (str:concat $dir "/exported"))
          ($_build (standalone:run $dir $env ($tool "build" "app")))
          ($_export (standalone:run $dir $env ($tool "build" "--export-c" $export "app")))
          ($direct (str:concat $dir "/out/app/app"))
          ($_direct (standalone:run $dir $env ($direct)))
          ($_plan (standalone:run $dir $env ($tool "export-c" "app.cesta" "--cc" $cc
                                "--plan" "app.plan" "-o" "app.c" "--" "-I.")))
          ($_owner (ct:require (ct:contains (ct:read (str:concat $dir "/app.plan")) "Ownership")
                              (MissingOwnership $cc)))
          ($_fields (standalone:run $dir $env ($tool "bind" "--fields" "--json-lines" "--cc"
                                              $cc "-std=c11" "-I." "app.c")))
          ($recipe (ct:read (str:concat $export "/GNUmakefile")))
          ($_plain (ct:require (not (ct:contains $recipe $tool)) (ExportUsesCesta $cc)))
          ($_build2 (standalone:run $export $env ("make" "-s" (str:concat "CC=" $cc))))
          ($plain (str:concat $export "/out/app/app"))
          ($_execute (standalone:run $dir $env ($plain))))
     (ct:same-bytes $direct $plain)))

(= (user:main)
   (let* (($_start (ct:begin "user"))
          ($env (standalone:environment))
          ($_gcc (user:compiler "gcc" $env))
          ($_clang (user:compiler "clang" $env))
          ($_independent (standalone:check)))
     (Passed "GCC and Clang built identical direct and exported executables with checked record visitors.")))
!(ct:check (collapse (user:main)))
