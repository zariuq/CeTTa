/* Ordered candidate selection for a service registry. Each query has a
 * concrete endpoint and optionally a fallback for all clients of its service.
 * Measure a cold run separately by passing zero repetitions. */
#include "atom.h"
#include "parser.h"
#include "space.h"
#include "symbol.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static Atom *parse(Arena *arena, const char *text) {
    Atom **forms = NULL;
    int count = parse_metta_text(text, arena, &forms);
    if (count != 1) abort();
    Atom *term = forms[0];
    free(forms);
    return term;
}

static size_t read_registry(Space *space, Atom *pattern, Arena *scratch, size_t expected) {
    SpaceOccurrenceCursor cursor;
    if (!space_occurrence_cursor_init(space, pattern, &cursor)) abort();
    size_t visited = 0;
    CettaIndex at = 0, prior = 0;
    AtomId id;
    SpaceOccurrenceCursorStep status;
    while ((status = space_occurrence_cursor_next_id(&cursor, &at, &id)) == SPACE_OCCURRENCE_CURSOR_ITEM) {
        if (space_is_map(space) && visited && at <= prior) abort();
        prior = at;
        ++visited;
    }
    space_occurrence_cursor_release(&cursor);
    if (status != SPACE_OCCURRENCE_CURSOR_END) abort();

    ArenaMark mark = arena_mark(scratch);
    SubstMatchSet answers;
    smset_init(&answers);
    space_subst_query(space, scratch, pattern, &answers);
    size_t matches = 0;
    for (CettaIndex i = 0; i < answers.len; ++i) {
        Bindings bindings;
        bindings_init(&bindings);
        if (space_subst_match_with_seed(space, pattern, &answers.items[i], NULL, scratch, &bindings))
            ++matches;
        bindings_free(&bindings);
    }
    smset_free(&answers);
    arena_reset(scratch, mark);
    if (matches != expected) {
        fprintf(stderr, "expected %zu answers, received %zu\n", expected, matches);
        exit(1);
    }
    return visited;
}

int main(int argc, char **argv) {
    if (argc != 5) {
        fputs("usage: bench_map_registry full|strict|ordinary SIZE FALLBACKS READS\n", stderr);
        return 2;
    }
    bool ordinary = strcmp(argv[1], "ordinary") == 0;
    bool strict = strcmp(argv[1], "strict") == 0;
    unsigned long count = strtoul(argv[2], NULL, 10);
    unsigned long open = strtoul(argv[3], NULL, 10);
    unsigned long rounds = strtoul(argv[4], NULL, 10);
    if ((!ordinary && !strict && strcmp(argv[1], "full")) || count <= open ||
        count > UINT32_MAX || rounds > UINT32_MAX) return 2;
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    Arena arena, scratch;
    arena_init(&arena);
    arena_init(&scratch);
    TermUniverse universe;
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &arena);
    Space space;
    space_init_with_universe(&space, &universe);
    if (!ordinary) {
        space.kind = SPACE_KIND_MAP;
        space_set_map_policy(&space, SPACE_MAP_REPLACE);
        space_set_strict(&space, strict);
    }
    for (unsigned long i = 0; i < count; ++i) {
        char text[96];
        if (i < open)
            snprintf(text, sizeof(text), "((service api%lu $client) fallback)", i);
        else
            snprintf(text, sizeof(text), "((service api0 client%lu) assigned)", i - open);
        size_t pos = 0;
        AtomId id = parse_sexpr_to_id(&universe, text, &pos);
        if (id == CETTA_ATOM_ID_NONE) abort();
        space_add_atom_id(&space, id);
    }
    if (space_length64(&space) != count) abort();
    Atom *query = parse(&arena, "((service api0 client0) $route)");
    Atom *current = parse(&arena, "((service api0 client0) assigned)");
    Atom *replacement = parse(&arena, "((service api0 client0) edited)");
    size_t expected = 1u + (open != 0u);
    size_t visits = read_registry(&space, query, &scratch, expected);
    if (!ordinary && !strict && count > MATCH_TRIE_THRESHOLD && visits != open + 1u) abort();
    clock_t start = clock();
    for (unsigned long i = 0; i < rounds; ++i)
        if (read_registry(&space, query, &scratch, expected) != visits) abort();
    clock_t after_reads = clock();
    if (ordinary && !space_remove(&space, current)) abort();
    space_add(&space, replacement);
    if (!space_remove(&space, replacement)) abort();
    space_add(&space, current);
    clock_t after_edit = clock();
    read_registry(&space, query, &scratch, expected);
    printf("%s %lu %lu %lu candidates=%zu answers=%zu read_us=%.2f edit_us=%.2f repair_us=%.2f\n",
           argv[1], count, open, rounds, visits, expected,
           (after_reads - start) * 1e6 / CLOCKS_PER_SEC,
           (after_edit - after_reads) * 1e6 / CLOCKS_PER_SEC,
           (clock() - after_edit) * 1e6 / CLOCKS_PER_SEC);
    space_free(&space);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&arena);
    g_symbols = NULL;
    symbol_table_free(&symbols);
    return 0;
}
