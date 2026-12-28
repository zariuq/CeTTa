#include <assert.h>
#include <stdio.h>
#include "space_source.h"
#include "space_file.h"

static Atom *fact(Arena *a, const char *x) {
    return atom_expr2(a, atom_symbol(a, "edge"), atom_symbol(a, x));
}

static uint64_t pull(SpaceOccurrenceCursor *reader, CettaIndex expected, Atom *term) {
    CettaIndex row;
    AtomId id;
    assert(space_occurrence_cursor_next_id(reader, &row, &id) == SPACE_OCCURRENCE_CURSOR_ITEM);
    assert(row == expected);
    assert(id != CETTA_ATOM_ID_NONE);
    assert(atom_eq(term_universe_get_atom(space_occurrence_cursor_universe(reader), id), term));
    assert(atom_eq(space_occurrence_cursor_atom(reader, row), term));
    uint64_t number = space_occurrence_cursor_number(reader);
    assert(number);
    return number;
}

static void ended(SpaceOccurrenceCursor *reader) {
    CettaIndex row;
    Atom *term;
    assert(space_occurrence_cursor_next(reader, &row, &term) == SPACE_OCCURRENCE_CURSOR_END);
    space_occurrence_cursor_release(reader);
}

int main(int argc, char **argv) {
    assert(argc == 2);
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;

    Arena persistent, scratch;
    arena_init(&persistent);
    arena_init(&scratch);
    TermUniverse u;
    term_universe_init(&u);
    term_universe_set_persistent_arena(&u, &persistent);
    Space base, view;
    space_init_with_universe(&base, &u);
    space_init_with_universe(&view, &u);
    const char *why;
    view.kind = SPACE_KIND_SET;
    assert(!space_open_file_overlay(&view, &base, argv[1], &why) && why);
    assert(!space_length64(&base) && !space_length64(&view));
    view.kind = SPACE_KIND_ATOM;
    assert(space_open_file_overlay(&view, &base, argv[1], &why));
    CettaCount size = space_length64(&base);
    assert(size > 4096 && size == space_length64(&view));
    assert(space_source_materialized(base.source) == 0);

    SpaceOccurrenceCursor a, before, boundary, live;
    Atom *x = fact(&scratch, "x"), *y = fact(&scratch, "y");
    Atom *end = fact(&scratch, "tail");
    Atom *many = atom_expr2(&scratch, atom_symbol(&scratch, "edge"), atom_var(&scratch, "k"));
    assert(space_occurrence_cursor_init(&view, fact(&scratch, "missing"), &a));
    ended(&a);
    uint64_t count, examined;
    assert(space_match_count_flat_linear64(&view, &scratch, many, &count, &examined));
    assert(count == 3 && !examined);
    assert(space_match_count_flat_linear64(&view, &scratch, x, &count, &examined));
    assert(count == 2 && !examined);
    assert(space_source_materialized(base.source) == 0);
    assert(space_occurrence_cursor_init(&view, x, &a));
    assert(space_occurrence_cursor_offer(&a) == 2);
    uint64_t first = pull(&a, size-3, x);
    uint64_t second = pull(&a, size-1, x);
    assert(first != second);
    ended(&a);
    assert(space_source_materialized(base.source) == 2);
    space_add(&view, end);
    assert(space_length64(&view) == size+1);
    assert(space_occurrence_cursor_init(&view, many, &a));
    assert(space_occurrence_cursor_clone_unstarted(&a, &before));
    assert(pull(&a, size-3, x) == first);
    assert(space_remove(&view, x));
    assert(!space_read_token_matches_live_space(a.read, &view));
    assert(space_match_count_flat_linear64(&view, &scratch, many, &count, &examined));
    assert(count == 3);
    assert(space_match_count_flat_linear64(&view, &scratch, x, &count, &examined));
    assert(count == 1);
    uint64_t middle = pull(&a, size-2, y);
    assert(pull(&a, size-1, x) == second);
    assert(space_occurrence_cursor_clone(&a, &boundary));
    assert(space_occurrence_cursor_init_in_slot_order(&view, many, &live));
    assert(pull(&live, size-3, y) == middle);
    assert(pull(&live, size-2, x) == second);
    uint64_t tail = pull(&live, size-1, end);
    ended(&live);
    assert(first != tail && second != tail && middle != tail);
    assert(space_remove(&view, x));
    assert(space_remove(&view, end));
    space_add(&view, x);
    assert(space_occurrence_cursor_init(&view, many, &live));
    assert(pull(&live, size-3, y) == middle);
    uint64_t added = pull(&live, size-2, x);
    assert(added != first && added != middle && added != second && added != tail);
    ended(&live);
    /* Match, removal and re-add never interned the other records. */
    assert(space_source_materialized(base.source) == 3);
    space_free(&view);
    space_free(&base);
    TermUniverseCollectionReport report = {0};
    assert(term_universe_collect(&u, &report));
    assert(pull(&before, size-3, x) == first);
    assert(pull(&before, size-2, y) == middle);
    assert(pull(&before, size-1, x) == second);
    assert(pull(&before, size, end) == tail);
    ended(&before);
    assert(pull(&boundary, size, end) == tail);
    ended(&boundary);
    assert(pull(&a, size, end) == tail);
    ended(&a);
    term_universe_free(&u);
    arena_free(&scratch);
    arena_free(&persistent);
    symbol_table_free(&symbols);
    puts("PASS: file-backed cuts retain selected copies across erase, append, clone, teardown and collection");
    return 0;
}
