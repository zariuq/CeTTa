#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "space.h"
#include "space_match_backend.h"
#include "shared_transition.h"
#include "stats.h"
#include "symbol.h"

/* A cursor over a space with dependencies reads as match composes the space:
 * its own facts, then each dependency's own facts (past its imported prefix),
 * in import order.  Each dependency is pinned when the cursor opens, so a fact
 * added to one later is not read; an index lent reads back its fact while the
 * cursor lives; a clone continues from its source's place, and a rewound
 * clone reads from the start.  Every cursor over one state of the store names
 * a dependency's fact alike, whatever its pattern selects among the facts the
 * space's relations hold. */

typedef struct {
    CettaIndex index;
    Atom *atom;
} Lent;

static Atom *fact(Arena *arena, const char *head, int64_t value) {
    Atom *items[2] = {atom_symbol(arena, head), atom_int(arena, value)};
    return atom_expr(arena, items, 2u);
}

static Atom *pair(Arena *arena, const char *head, int64_t left, int64_t right) {
    Atom *items[3] = {atom_symbol(arena, head), atom_int(arena, left),
                      atom_int(arena, right)};
    return atom_expr(arena, items, 3u);
}

static AtomId store(TermUniverse *universe, Atom *atom) {
    AtomId id = term_universe_store_atom_id(universe, NULL, atom);
    assert(id != CETTA_ATOM_ID_NONE);
    return id;
}

static int64_t column(const Atom *atom, uint32_t k) {
    assert(atom && atom->kind == ATOM_EXPR && k < atom->expr.len);
    return atom->expr.elems[k]->ground.ival;
}

/* Every item of CURSOR, each read back through its index as it is lent and
 * again once the cursor has ended. */
static size_t drain(SpaceOccurrenceCursor *cursor, Lent *out, size_t cap) {
    size_t n = 0u;
    for (;;) {
        CettaIndex index = 0u;
        Atom *atom = NULL;
        SpaceOccurrenceCursorStep step =
            space_occurrence_cursor_next(cursor, &index, &atom);
        if (step == SPACE_OCCURRENCE_CURSOR_END)
            break;
        assert(step == SPACE_OCCURRENCE_CURSOR_ITEM);
        assert(atom && n < cap);
        assert(atom_eq(space_occurrence_cursor_atom(cursor, index), atom));
        out[n++] = (Lent){index, atom};
    }
    for (size_t i = 0u; i < n; i++)
        assert(atom_eq(space_occurrence_cursor_atom(cursor, out[i].index),
                       out[i].atom));
    return n;
}

static void expect(const Lent *lent, size_t n, const int64_t *values,
                   const CettaIndex *indexes, size_t want) {
    assert(n == want);
    for (size_t i = 0u; i < n; i++) {
        assert(column(lent[i].atom, 1u) == values[i]);
        assert(lent[i].index == indexes[i]);
    }
}

/* The index lent for the fact (e LEFT RIGHT). */
static CettaIndex index_of(const Lent *lent, size_t n, int64_t left,
                           int64_t right) {
    for (size_t i = 0u; i < n; i++) {
        if (lent[i].atom->expr.len == 3u &&
            column(lent[i].atom, 1u) == left &&
            column(lent[i].atom, 2u) == right)
            return lent[i].index;
    }
    assert(!"the fact was not lent");
    return 0u;
}

/* The relation's facts among the facts lent: (e i 1000+i). */
static size_t facts_lent(const Lent *lent, size_t n) {
    size_t facts = 0u;
    for (size_t i = 0u; i < n; i++)
        facts += lent[i].atom->expr.len == 3u &&
                 column(lent[i].atom, 2u) >= 1000;
    return facts;
}

int main(void) {
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    g_hashcons = NULL;
    g_var_intern = NULL;
    Arena persistent, scratch;
    arena_init(&persistent);
    arena_init(&scratch);
    TermUniverse universe;
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);

    /* The space: (p 1) (p 2) (p 3).  A module: (p 90) imported into it
     * before it was linked, then its own (p 9) (p 8) (p 10).  A second
     * module: (p 20).  Small spaces read every fact: the cursor lends each
     * fact as a candidate, in fact order. */
    Space self, module, second;
    space_init_with_universe(&module, &universe);
    space_init_with_universe(&second, &universe);
    /* The imported guards rank below the owner. Opening the joined view
     * must discover and acquire this set before taking maintenance locks. */
    space_init_with_universe(&self, &universe);
    space_add_atom_id(&self, store(&universe, fact(&scratch, "p", 1)));
    space_add_atom_id(&self, store(&universe, fact(&scratch, "p", 2)));
    space_add_atom_id(&self, store(&universe, fact(&scratch, "p", 3)));
    space_add_atom_id(&module, store(&universe, fact(&scratch, "p", 90)));
    assert(space_mark_imported_prefix(&module));
    space_add_atom_id(&module, store(&universe, fact(&scratch, "p", 9)));
    space_add_atom_id(&module, store(&universe, fact(&scratch, "p", 8)));
    space_add_atom_id(&module, store(&universe, fact(&scratch, "p", 10)));
    space_add_atom_id(&second, store(&universe, fact(&scratch, "p", 20)));
    assert(space_add_dependency(&self, &module));
    assert(space_add_dependency(&self, &second));

    Atom *items[2] = {atom_symbol(&scratch, "p"), atom_var(&scratch, "x")};
    Atom *pattern = atom_expr(&scratch, items, 2u);

    Lent lent[16];
    SpaceOccurrenceCursor cursor;
    cetta_shared_transition_scope_enter();
    space_occurrence_cursor_init_empty(&cursor);
    assert(space_occurrence_cursor_init(&self, pattern, &cursor));
    /* own (p 1) (p 2) (p 3); the module's own facts after the space's three;
     * the second module's (p 20) after the module's three own facts.  The
     * module's imported (p 90) is not read through it. */
    const int64_t all_values[] = {1, 2, 3, 9, 8, 10, 20};
    const CettaIndex all_indexes[] = {0u, 1u, 2u, 3u, 4u, 5u, 6u};
    expect(lent, drain(&cursor, lent, 16u), all_values, all_indexes, 7u);
    space_occurrence_cursor_release(&cursor);

    /* A clone made inside the first module continues where its source is. */
    space_occurrence_cursor_init_empty(&cursor);
    assert(space_occurrence_cursor_init(&self, pattern, &cursor));
    for (int i = 0; i < 4; i++) {
        CettaIndex index = 0u;
        Atom *atom = NULL;
        assert(space_occurrence_cursor_next(&cursor, &index, &atom) ==
               SPACE_OCCURRENCE_CURSOR_ITEM);
    }
    SpaceOccurrenceCursor clone, rewound;
    space_occurrence_cursor_init_empty(&clone);
    space_occurrence_cursor_init_empty(&rewound);
    assert(space_occurrence_cursor_clone(&cursor, &clone));
    const int64_t rest_values[] = {8, 10, 20};
    const CettaIndex rest_indexes[] = {4u, 5u, 6u};
    expect(lent, drain(&clone, lent, 16u), rest_values, rest_indexes, 3u);
    expect(lent, drain(&cursor, lent, 16u), rest_values, rest_indexes, 3u);
    space_occurrence_cursor_release(&clone);
    space_occurrence_cursor_release(&cursor);

    /* An unstarted clone of an unstarted cursor reads everything. */
    space_occurrence_cursor_init_empty(&cursor);
    assert(space_occurrence_cursor_init(&self, pattern, &cursor));
    assert(space_occurrence_cursor_clone_unstarted(&cursor, &rewound));
    expect(lent, drain(&rewound, lent, 16u), all_values, all_indexes, 7u);
    space_occurrence_cursor_release(&rewound);
    space_occurrence_cursor_release(&cursor);

    /* A space without dependencies has no composition. */
    space_occurrence_cursor_init_empty(&cursor);
    assert(space_occurrence_cursor_init(&second, pattern, &cursor));
    assert(cursor.composition == NULL);
    const int64_t second_values[] = {20};
    const CettaIndex second_indexes[] = {0u};
    expect(lent, drain(&cursor, lent, 16u), second_values, second_indexes, 1u);
    space_occurrence_cursor_release(&cursor);

    /* Facts added to the dependencies after the cursor opened are not read
     * by it; a cursor opened after them reads them in their places. */
    space_occurrence_cursor_init_empty(&cursor);
    assert(space_occurrence_cursor_init(&self, pattern, &cursor));
    space_add_atom_id(&second, store(&universe, fact(&scratch, "p", 30)));
    space_add_atom_id(&module, store(&universe, fact(&scratch, "p", 31)));
    expect(lent, drain(&cursor, lent, 16u), all_values, all_indexes, 7u);
    space_occurrence_cursor_release(&cursor);
    space_occurrence_cursor_init_empty(&cursor);
    assert(space_occurrence_cursor_init(&self, pattern, &cursor));
    const int64_t grown_values[] = {1, 2, 3, 9, 8, 10, 31, 20, 30};
    const CettaIndex grown_indexes[] = {0u, 1u, 2u, 3u, 4u, 5u, 6u, 7u, 8u};
    expect(lent, drain(&cursor, lent, 16u), grown_values, grown_indexes, 9u);
    space_occurrence_cursor_release(&cursor);
    cetta_shared_transition_scope_leave();

    /* A space of (f 0) imports a module whose relation holds (e 0 1000)
     * (e 1 1001) (e 2 1002) beside its fact (f 1), then a module of (e 0 5)
     * (f 2).  A cursor for (f $x) leaves the relation as it is; one for
     * (e $x $y), opened after it, gives the relation back to facts.  Both
     * name (e 0 5) alike, past every index the first module's facts and
     * facts can take. */
    SymbolId e = symbol_intern_cstr(g_symbols, "e");
    AtomId e_head = store(&universe, atom_symbol_id(&scratch, e));
    AtomId columns[6];
    for (int64_t i = 0; i < 3; i++) {
        columns[2 * i] = store(&universe, atom_int(&scratch, i));
        columns[2 * i + 1] = store(&universe, atom_int(&scratch, i + 1000));
    }
    Space composed, related, after;
    space_init_with_universe(&composed, &universe);
    space_init_with_universe(&related, &universe);
    space_init_with_universe(&after, &universe);
    /* The fact first: from then on the space takes its facts as relations. */
    space_add_atom_id(&related, store(&universe, fact(&scratch, "f", 1)));
    related.dense_from_first = true;
    assert(space_add_dense_tuples(&related, e, e_head, 2u, columns, 3u));
    assert(space_dense_facts(&related) == 3u);
    space_add_atom_id(&after, store(&universe, pair(&scratch, "e", 0, 5)));
    space_add_atom_id(&after, store(&universe, fact(&scratch, "f", 2)));
    space_add_atom_id(&composed, store(&universe, fact(&scratch, "f", 0)));
    assert(space_add_dependency(&composed, &related));
    assert(space_add_dependency(&composed, &after));
    Atom *f_items[2] = {atom_symbol(&scratch, "f"), atom_var(&scratch, "x")};
    Atom *e_items[3] = {atom_symbol_id(&scratch, e), atom_var(&scratch, "x"),
                        atom_var(&scratch, "y")};
    Atom *f_pattern = atom_expr(&scratch, f_items, 2u);
    Atom *e_pattern = atom_expr(&scratch, e_items, 3u);
    SpaceOccurrenceCursor by_f, by_e;
    space_occurrence_cursor_init_empty(&by_f);
    space_occurrence_cursor_init_empty(&by_e);
    assert(space_occurrence_cursor_init(&composed, f_pattern, &by_f));
    assert(space_dense_facts(&related) == 3u);
    assert(space_occurrence_cursor_init(&composed, e_pattern, &by_e));
    assert(space_dense_facts(&related) == 0u);
    Lent f_lent[16], e_lent[16];
    size_t f_n = drain(&by_f, f_lent, 16u);
    size_t e_n = drain(&by_e, e_lent, 16u);
    assert(facts_lent(e_lent, e_n) == 3u && facts_lent(f_lent, f_n) == 0u);
    CettaIndex in_f = index_of(f_lent, f_n, 0, 5);
    CettaIndex in_e = index_of(e_lent, e_n, 0, 5);
    assert(in_f == in_e);
    assert(in_f >= by_f.ceiling + space_length64(&related));
    space_occurrence_cursor_release(&by_f);
    space_occurrence_cursor_release(&by_e);

    /* Regression B.1: dropping a data row inside a module's imported prefix
     * resets imported_len to 0, promoting previously imported type declarations
     * into the module's own declarations. The replacement must advance
     * declaration/equation revisions so importers do not keep stale cached
     * negative answers in space_head_declares_stored_type. */
    {
        SymbolId promoted = symbol_intern_cstr(g_symbols, "promoted_head");
        Atom *decl_items[3] = {atom_symbol(&scratch, ":"),
                               atom_symbol_id(&scratch, promoted),
                               atom_symbol(&scratch, "PromotedType")};
        Atom *decl = atom_expr(&scratch, decl_items, 3u);
        Space dep, importer;
        space_init_with_universe(&dep, &universe);
        space_init_with_universe(&importer, &universe);
        space_add_atom_id(&dep, store(&universe, fact(&scratch, "marker", 1)));
        space_add_atom_id(&dep, store(&universe, decl));
        assert(space_mark_imported_prefix(&dep));
        assert(dep.imported_len == 2u);
        assert(space_add_dependency(&importer, &dep));
        /* Warm the importer's negative head-declaration cache while the
         * declaration still sits inside dep's imported prefix. */
        assert(!space_head_declares_stored_type(&importer, promoted));
        uint64_t before_decl_rev = space_declaration_revision(&importer);
        /* Replace dep with contents that drop (marker 1) from index 0, so
         * dep's imported prefix no longer matches and imported_len drops to 0. */
        Space rebuilt;
        space_init_with_universe(&rebuilt, &universe);
        space_add_atom_id(&rebuilt, store(&universe, decl));
        assert(space_replace_contents(&dep, &rebuilt));
        assert(dep.imported_len == 0u);
        assert(space_declaration_revision(&importer) > before_decl_rev);
        assert(space_head_declares_stored_type(&importer, promoted));
        space_free(&rebuilt);
        space_free(&importer);
        space_free(&dep);
    }

    /* Regression E.1: replacing a native space with a native overlay over a
     * subtype-declaring base must preserve dst->declares_subtypes (including
     * when that space is later replaced into another native space). */
    {
        Atom *sub_items[3] = {atom_symbol(&scratch, ":<"),
                              atom_symbol(&scratch, "SubA"),
                              atom_symbol(&scratch, "SuperA")};
        Atom *sub = atom_expr(&scratch, sub_items, 3u);
        Space sub_base, ov, dst, dst2, imp;
        space_init_with_universe(&sub_base, &universe);
        space_add_atom_id(&sub_base, store(&universe, sub));
        assert(sub_base.declares_subtypes);
        space_init_overlay(&ov, &sub_base);
        assert(!ov.declares_subtypes);
        space_init_with_universe(&dst, &universe);
        space_init_with_universe(&imp, &universe);
        assert(space_add_dependency(&imp, &dst));
        SpaceReplacement rep = {.destination = &dst, .source = &ov,
                                .overlay_base = &sub_base};
        assert(space_prepare_replacements(&rep, 1u, NULL, NULL));
        space_commit_replacement(&rep);
        assert(dst.declares_subtypes);
        assert(space_declares_subtypes(&dst));
        assert(space_declares_subtypes(&imp));
        /* A second replacement from dst (carrying its overlay_base) keeps
         * declares_subtypes intact on the new destination as well. */
        space_init_with_universe(&dst2, &universe);
        SpaceReplacement rep2 = {.destination = &dst2, .source = &dst,
                                 .overlay_base = &sub_base};
        assert(space_prepare_replacements(&rep2, 1u, NULL, NULL));
        space_commit_replacement(&rep2);
        assert(dst2.declares_subtypes);
        assert(space_declares_subtypes(&dst2));
        space_free(&imp);
        space_free(&dst2);
        space_free(&dst);
        space_free(&ov);
        space_free(&sub_base);
    }

    /* Regression D: an unsynced non-native bridge backend (bridge_active &&
     * !native_shadow_synced, even with ty_idx_dirty == false) must not answer
     * negative declaration-index shortcuts from its empty native shadow. */
    {
        SymbolId probe = symbol_intern_cstr(g_symbols, "unsynced_probe");
        Space unsynced;
        space_init_with_universe(&unsynced, &universe);
        assert(space_type_atoms_type_no_expression_of(&unsynced, probe));
        unsynced.match_backend.kind = SPACE_ENGINE_PATHMAP;
        unsynced.match_backend.pathmap.bridge.bridge_active = true;
        unsynced.match_backend.pathmap.bridge.native_shadow_synced = false;
        unsynced.native.ty_idx_dirty = false;
        assert(!space_type_atoms_type_no_expression_of(&unsynced, probe));
        assert(!space_type_atoms_only_declare(&unsynced, probe));
        unsynced.match_backend.pathmap.bridge.bridge_active = false;
        unsynced.match_backend.kind = SPACE_ENGINE_NATIVE;
        space_free(&unsynced);
    }

    space_free(&composed);
    space_free(&related);
    space_free(&after);
    space_free(&self);
    space_free(&module);
    space_free(&second);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
    printf("PASS: a cursor over a space with dependencies reads its own facts, "
           "then each dependency's own facts as they were when it opened, "
           "names them alike whatever its pattern, and clones keep their "
           "place\n");
    return 0;
}
