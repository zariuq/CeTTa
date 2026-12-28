/* Differential test of temporary libraries. Each decoder owns its
 * expressions. Only public observations cross from one side to the other. */
#include "lean_library.h"
#include "symbol.h"

#include <stdio.h>
#include <string.h>

#define REQUIRE(x) do { if (!(x)) { fprintf(stderr, "failed line %d: %s\n", __LINE__, #x); return false; } } while (0)

static bool compare(const char *path) {
    CettaLeanCliOpts opts = {.max_steps = CETTA_LEAN_DECLARATION_WORK, .per_declaration = true,
                             .profile = CETTA_LEAN_PROFILE_OPEN};
    const char *why = NULL;
    LeanHistory *shared = lean_history_new(&opts, &why);
    LeanLibrary *other = lean_library_new(&opts, &why);
    REQUIRE(shared && other);
    /* Two reads starting with an empty prefix, a publication, then a
     * rejected duplicate over that retained prefix. */
    size_t kept = 0;
    for (unsigned round = 0; round < 4; ++round) {
        bool extend = round == 2;
        LeanObservation a = {0}, b = {0};
        FILE *input = fopen(path, "rb");
        REQUIRE(input);
        LeanVerdict x = lean_history_check(shared, input, extend, &a);
        REQUIRE(!fseek(input, 0, SEEK_SET));
        LeanVerdict y = lean_library_read(other, input, extend, true, &b);
        REQUIRE(!fclose(input));
        REQUIRE(x == y);
        REQUIRE(a.added == b.added);
        if (round == 3) {
            REQUIRE(x == LEAN_REFUSE && !a.added);
        } else {
            REQUIRE(x == LEAN_ACCEPT && a.added);
            REQUIRE(a.root.name && b.root.name && !strcmp(a.root.name, b.root.name));
            REQUIRE(!strcmp(a.root.kind, b.root.kind));
            REQUIRE(a.root.type == b.root.type && a.root.has_proof == b.root.has_proof);
            REQUIRE(!a.root.has_proof || a.root.proof == b.root.proof);
            REQUIRE(a.naxioms == b.naxioms);
            for (size_t i = 0; i < a.naxioms; ++i) REQUIRE(!strcmp(a.axioms[i], b.axioms[i]));
            if (extend) kept = a.added;
        }
        REQUIRE(lean_history_info(shared).size == kept && lean_library_info(other).size == kept);
        lean_observation_free(&a);
        lean_observation_free(&b);
    }
    lean_history_free(shared);
    lean_library_free(other);
    return true;
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    SymbolTable syms;
    symbol_table_init(&syms);
    symbol_table_init_builtins(&syms, &g_builtin_syms);
    g_symbols = &syms;
    bool ok = compare(argv[1]);
    g_symbols = NULL;
    symbol_table_free(&syms);
    if (ok) puts("PASS temporary, published and repeated libraries");
    return !ok;
}
