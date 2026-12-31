; Long arena paths and a second read of the same va_list must survive
; optimized, ASan and UBSan builds. The two failures have distinct errors.
!(import! &self "cesta_test.metta")

(= (formatting:program)
   "#include \"cesta.h\"
#include <assert.h>
#include <locale.h>
#include <string.h>
#include <wchar.h>

static void repeat(CeArena *arena, const char *format, ...) {
    va_list arguments;
    va_start(arguments, format);
    char *first = ce_vformat(arena, format, arguments);
    char *second = ce_vformat(arena, format, arguments);
    va_end(arguments);
    assert(strcmp(first, \"field:17:4294967295\") == 0);
    assert(strcmp(first, second) == 0);
}

int main(int argc, char **argv) {
    CeArena arena = {0};
    assert(setlocale(LC_CTYPE, \"C\"));
    if (argc == 2 && strcmp(argv[1], \"null\") == 0) {
        ce_format(&arena, NULL);
        return 1;
    }
    if (argc == 2 && strcmp(argv[1], \"encoding\") == 0) {
        ce_format(&arena, \"%lc\", (wint_t)0x100);
        return 1;
    }
    char prefix[8193];
    memset(prefix, 'x', sizeof(prefix)-1);
    prefix[sizeof(prefix)-1] = 0;
    char *path = ce_format(&arena, \"%s/%u.%s\", prefix, 17u, \"c\");
    assert(memcmp(path, prefix, sizeof(prefix)-1) == 0);
    assert(strcmp(path+sizeof(prefix)-1, \"/17.c\") == 0);
    assert(strcmp(ce_format(&arena, \"%s\", \"\"), \"\") == 0);
    assert(strcmp(ce_format(&arena, \"%s.XXXXXX\", \"a % b\"), \"a % b.XXXXXX\") == 0);
    assert(memcmp(ce_format(&arena, \"%cX\", 0), \"\\0X\\0\", 3) == 0);
    repeat(&arena, \"%s:%u:%u\", \"field\", 17u, 4294967295u);
    ce_arena_free(&arena);
    return 0;
}\n")

(= (formatting:reject $exe $mode $marker)
   (let ($_out $err) (ct:run ($exe $mode) 2)
     (ct:require (ct:contains $err $marker) (WrongDiagnostic $exe $mode $err))))

(= (formatting:build $source $cc $sanitize)
   (let* (($opts (if $sanitize ("-O1" "-fsanitize=address,undefined" "-fno-sanitize-recover=all"
                                "-fno-omit-frame-pointer") ("-O2")))
          ($exe (ct:file (if $sanitize (str:concat $cc "-sanitize") $cc)))
          ($args (append (cons-atom $cc $opts)
                         ("-g0" "-std=c11" "-Wall" "-Wextra" "-Wpedantic" "-Werror"
                          "-Isrc" "src/base.c" $source "-o" $exe)))
          ($_built (ct:run $args 0))
          ($_ran (ct:clean-run ($exe)))
          ($_null (formatting:reject $exe "null" "cesta: null format string")))
     (formatting:reject $exe "encoding" "cesta: cannot format text")))

(= (formatting:suite)
   (let* (($source (ct:file "formatting.c"))
          ($_write (ct:write $source (formatting:program)))
          ($rows (map-atom ("gcc" "clang") $cc
                  (map-atom (false true) $sanitize (formatting:build $source $cc $sanitize))))
          ($_verified (ct:require (== $rows ((true true) (true true))) (MissingRoutes $rows))))
     (Passed "Cesta formatting passed four GCC/Clang routes and eight explicit failure controls")))

!(ct:begin "formatting")
!(ct:check (collapse (formatting:suite)))
