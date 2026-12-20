#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include "atom.h"
#include "space.h"
#include "space_match_scan.h"
#include "symbol.h"

static int compare_index(const void *left, const void *right) {
    CettaIndex a = *(const CettaIndex *)left, b = *(const CettaIndex *)right;
    return (a > b) - (a < b);
}

static void compare(Space *space, Arena *arena, Atom **parts, CettaExprLen len) {
    Atom *query = atom_expr(arena, parts, len);
    assert(query);
    CettaIndex *ordinary = NULL, *borrowed = NULL;
    CettaIndex expected = space_match_candidates64(space, query, &ordinary), actual = 0;
    ArenaMark mark = arena_mark(arena);
    assert(space_match_candidates_expression_coordinates64(space, parts, len, &borrowed, &actual));
    assert(arena_at_mark(arena, mark));
    /* The index offers its atoms in its own order: the candidates that match
     * are exactly the atoms a scan matches, each once. */
    CettaIndex *kept = malloc(sizeof(*kept) * (actual ? actual : 1u));
    CettaIndex kept_len = 0u;
    for (CettaIndex i = 0u; i < actual; i++) {
        Bindings trial; bindings_init(&trial);
        if (match_atoms_atom_id_epoch(query, space->native.universe,
                space_get_atom_id_at64(space, borrowed[i]), &trial, arena, (CettaFrameIdentity){334u}))
            kept[kept_len++] = borrowed[i];
        bindings_free(&trial);
    }
    qsort(kept, kept_len, sizeof(*kept), compare_index);
    CettaIndex matched = 0u;
    for (CettaIndex position = 0u; position < space_length64(space); position++) {
        Bindings reference; bindings_init(&reference);
        bool succeeds = match_atoms_atom_id_epoch(query, space->native.universe,
            space_get_atom_id_at64(space, position), &reference, arena, (CettaFrameIdentity){333u});
        bindings_free(&reference);
        if (succeeds)
            assert(matched < kept_len && kept[matched++] == position);
    }
    assert(matched == kept_len);
    free(kept);
    assert(expected == actual);
    for (CettaIndex i = 0; i < expected; i++) assert(ordinary[i] == borrowed[i]);
    AtomExprBorrowedView view;
    assert(atom_expr_borrowed_view_init(&view, parts, len));
    assert(atom_eq(&view.root, query));
    assert(atom_has_vars(&view.root) == atom_has_vars(query));
    assert(!(view.root.flags & ATOM_FLAG_ARENA_CLOSED));
    assert(!(view.root.structural_facts & ATOM_STRUCTURAL_OWNER_CLOSED));
    free(ordinary); free(borrowed);
}

/* Equal values on either side of the import boundary still have
 * distinct coordinates, regardless of how each cursor enumerates them. */
static void check_module_positions(Space *space, Arena *arena, Atom **parts) {
    CettaIndex imported = space_length64(space);
    assert(imported > 32u && space_mark_imported_prefix(space));
    for (CettaIndex i = 0u; i < 32u; ++i)
        space_add_atom_id(space, space_get_atom_id_at64(space, i));
    CettaIndex *slots = NULL, count = 0u;
    assert(space_match_candidates_expression_coordinates64(space, parts, 3u, &slots, &count));
    qsort(slots, count, sizeof *slots, compare_index);
    assert(count == imported + 32u);
    Atom *query = atom_expr(arena, parts, 3u);
    SpaceMatchScan scan;
    assert(space_match_scan_open(&scan, space, arena, query,
        SPACE_MATCH_SCAN_MODULE_ORDER, NULL) == SPACE_MATCH_CURSOR_READY);
    SpaceMatchScanOccurrence occurrence;
    for (CettaIndex i = 0u; i < count; ++i) {
        assert(space_match_scan_next_occurrence(&scan, &occurrence) == SPACE_MATCH_SCAN_OCCURRENCE);
        assert(slots[i] == i);
        assert(occurrence.index == (i < 32u ? imported + i : i - 32u));
    }
    assert(space_match_scan_next_occurrence(&scan, &occurrence) == SPACE_MATCH_SCAN_END);
    space_match_scan_release(&scan);
    free(slots);
}

int main(void) {
    SymbolTable symbols; symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms); g_symbols = &symbols;
    Arena arena; arena_init(&arena);
    TermUniverse universe; term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &arena);
    Space storage; Space *space = &storage; space_init_with_universe(space, &universe);
    Atom *head = atom_symbol(&arena, "view-atom");
    Atom *x = atom_var_with_id(&arena, "x", var_id_from_base(1201)), *y = atom_var_with_id(&arena, "y", var_id_from_base(1202));
    for (int i = 0; i < 100; i++) {
        Atom *atom = atom_expr3(&arena, head, atom_int(&arena, i % 17), atom_int(&arena, i % 17));
        AtomId id = term_universe_store_atom_id(&universe, NULL, atom);
        assert(id != CETTA_ATOM_ID_NONE); space_add_atom_id(space, id);
    }
    Atom *open[] = {head, x, y}, *repeated[] = {head, x, x};
    Atom *rigid[] = {head, atom_int(&arena, 7), y};
    Atom *missing[] = {head, atom_int(&arena, 999), y};
    Atom *nested[] = {head, atom_expr2(&arena, x, atom_int(&arena, 4)), y};
    for (int i = 0; i < 5; i++) {
        compare(space, &arena, open, 3); compare(space, &arena, repeated, 3);
        compare(space, &arena, rigid, 3); compare(space, &arena, missing, 3);
        compare(space, &arena, nested, 3);
    }
    for (int i = 0; i < 20; i++) {
        rigid[1] = atom_int(&arena, i % 17);
        compare(space, &arena, rigid, 3);
    }
    Atom *deep = atom_int(&arena, 42);
    for (int i = 0; i < 128; i++) { Atom *one[] = {deep}; deep = atom_expr(&arena, one, 1u); }
    Atom *deep_parts[] = {head, deep, atom_symbol(&arena, "deep")};
    AtomId deep_id = term_universe_store_atom_id(&universe, NULL,
        atom_expr(&arena, deep_parts, 3));
    assert(deep_id != CETTA_ATOM_ID_NONE); space_add_atom_id(space, deep_id);
    compare(space, &arena, deep_parts, 3);
    /* Each query owner is released after the synchronous read. Subsequent
     * queries must not read coordinates retained from an earlier owner. */
    for (int iteration = 0; iteration < 1000; iteration++) {
        Arena temporary; arena_init(&temporary);
        Atom *parts[] = {
            atom_symbol(&temporary, "view-atom"),
            atom_int(&temporary, iteration % 17),
            atom_var_with_id(&temporary, "temporary", var_id_from_base(5000u + iteration)),
        };
        compare(space, &temporary, parts, 3);
        arena_free(&temporary);
    }
    AtomExprBorrowedView invalid = {0};
    assert(!atom_expr_borrowed_view_init(NULL, open, 3));
    assert(!atom_expr_borrowed_view_init(&invalid, NULL, 3));
    Atom *null_part[] = {head, NULL}; assert(!atom_expr_borrowed_view_init(&invalid, null_part, 2));
    CettaIndex *unchanged = (CettaIndex *)&invalid, count = 123;
    assert(!space_match_candidates_expression_coordinates64(NULL, open, 3, &unchanged, &count));
    assert(unchanged == (CettaIndex *)&invalid && count == 123);
    check_module_positions(space, &arena, open);
    space_free(space);term_universe_free(&universe);arena_free(&arena);symbol_table_free(&symbols);
    puts("PASS: borrowed candidate coordinates preserve ordered occurrences against a full scan, repeated variables, changed coordinates, deep/nested patterns and allocation marks");
}
