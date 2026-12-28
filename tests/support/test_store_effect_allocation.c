#include "space.h"
#include "symbol.h"

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static bool refuse_allocation;
static unsigned refuse_after;
static bool refuse_fallible_allocation;
static Space *refuse_growth;

void *__real_cetta_realloc(void *ptr, size_t bytes);
void *__wrap_cetta_realloc(void *ptr, size_t bytes) {
    Space *s = refuse_growth;
    if (s && s->native.len == s->native.cap && ptr == s->native.atom_ids &&
        bytes == (size_t)s->native.cap * 2u * (s->native.atom_id_width_bits / 8u)) {
        refuse_growth = NULL;
        return NULL;
    }
    return __real_cetta_realloc(ptr, bytes);
}

static void check_declaration_replay(SpaceKind kind, TermUniverse *u, Arena *a) {
    Space s;
    space_init_with_universe(&s, u);
    s.kind = kind;
    space_set_strict(&s, space_kind_plans[kind].strict);
    space_add_atom_id(&s, tu_intern_int(u, 0));
    CettaCount cap = s.native.cap;
    assert(cap >= 2u && cap <= 1024u);
    for (CettaIndex i = 1u; i + 1u < cap; i++)
        space_add_atom_id(&s, tu_intern_int(u, (int64_t)i));
    assert(s.native.len == cap - 1u);
    AtomId declarations[3];
    for (size_t i = 0u; i < 3u; i++) {
        Atom *items[] = {atom_symbol(a, ":"), atom_int(a, (int64_t)i), atom_symbol(a, "ReplayType")};
        declarations[i] = term_universe_store_atom_id(u, NULL, atom_expr(a, items, 3u));
        assert(declarations[i] != CETTA_ATOM_ID_NONE);
    }
    refuse_growth = &s;
    assert(!space_add_atom_ids_batch(&s, declarations, 3u));
    assert(!refuse_growth && space_length64(&s) == cap);
    for (CettaIndex i = 0u; i + 1u < cap; i++)
        assert(space_get_atom_id_at64(&s, i) == tu_intern_int(u, (int64_t)i));
    assert(space_get_atom_id_at64(&s, cap - 1u) == declarations[0]);
    assert(space_add_atom_ids_batch(&s, declarations + 1, 2u));
    assert(space_length64(&s) == cap + 2u);
    for (size_t i = 0u; i < 3u; i++)
        assert(space_get_atom_id_at64(&s, cap - 1u + i) == declarations[i]);
    space_free(&s);
}

void *__real_cetta_fallible_malloc(size_t bytes);
void *__wrap_cetta_fallible_malloc(size_t bytes) {
    if (refuse_fallible_allocation) {
        refuse_fallible_allocation = false;
        return NULL;
    }
    return __real_cetta_fallible_malloc(bytes);
}

void *__real_malloc(size_t bytes);
void *__wrap_malloc(size_t bytes) {
    if (refuse_allocation || (refuse_after && !--refuse_after)) {
        refuse_allocation = false;
        return NULL;
    }
    return __real_malloc(bytes);
}

/* A failed attempt leaves the sequence intact. A successful one is
 * visible exactly once, even if subsequent compaction had to wait. */
static void check_stable_erasure(TermUniverse *u, SpaceKind kind) {
    for (unsigned fault = 1; fault <= 5; ++fault) {
        Space s;
        space_init_with_universe(&s, u);
        s.kind = kind;
        space_set_strict(&s, true);
        for (int i = 0; i < 8; ++i)
            space_add_atom_id(&s, tu_intern_int(u, i / 2));
        CettaIndex positions[] = {1, 2, 4, 7};
        refuse_after = fault;
        bool removed = space_remove_logical_positions(&s, positions, 4);
        refuse_after = 0;
        if (!removed) {
            assert(space_length64(&s) == 8);
            for (int i = 0; i < 8; ++i)
                assert(space_get_at64(&s, i)->ground.ival == i / 2);
            assert(space_remove_logical_positions(&s, positions, 4));
        }
        assert(space_length64(&s) == 4);
        for (int i = 0; i < 4; ++i)
            assert(space_get_at64(&s, i)->ground.ival == i);
        space_add_atom_id(&s, tu_intern_int(u, 4));
        space_settle_marks(&s);
        assert(space_length64(&s) == 5);
        for (int i = 0; i < 5; ++i)
            assert(space_get_at64(&s, i)->ground.ival == i);
        space_free(&s);
    }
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
    check_declaration_replay(SPACE_KIND_ATOM, &universe, &scratch);
    check_declaration_replay(SPACE_KIND_SET, &universe, &scratch);
    check_stable_erasure(&universe, SPACE_KIND_ATOM);
    check_stable_erasure(&universe, SPACE_KIND_QUEUE);
    Space space;
    space_init_with_universe(&space, &universe);
    Atom *a_atom = atom_symbol(&scratch, "store-effect-allocation-a");
    Atom *b_atom = atom_symbol(&scratch, "store-effect-allocation-b");
    AtomId a = term_universe_store_atom_id(&universe, NULL, a_atom);
    AtomId b = term_universe_store_atom_id(&universe, NULL, b_atom);
    assert(a != CETTA_ATOM_ID_NONE && b != CETTA_ATOM_ID_NONE);
    space_add_atom_id(&space, a);

    /* Receipt reservation fails before the selected atom can be published. */
    uint8_t *mask = cetta_malloc(1u);
    mask[0] = 1u;
    SpaceStoreEffect effect;
    SpaceStoreReceipt receipt;
    space_store_effect_init(&effect);
    space_store_receipt_init(&receipt);
    uint64_t revision = space_revision(&space);
    refuse_allocation = true;
    bool prepared = space_store_effect_prepare_remove_mask(
        &effect, &space, mask, 1u, 1u, NULL, &receipt);
    assert(!refuse_allocation && !prepared);
    assert(space_length64(&space) == 1u && space_revision(&space) == revision);
    assert(space_get_atom_id_at64(&space, 0u) == a && receipt.len == 0u);
    /* Failed preparation left mask ownership with the caller. */
    free(mask);
    space_store_effect_dispose(&effect);
    space_store_receipt_dispose(&receipt);

    /* An append after preparation needs a larger mask.  Its allocation also
     * finishes before publication, so failure leaves both atoms intact. */
    mask = cetta_malloc(1u);
    mask[0] = 1u;
    space_store_effect_init(&effect);
    assert(space_store_effect_prepare_remove_mask(
        &effect, &space, mask, 1u, 1u, NULL, NULL));
    space_add_atom_id(&space, b);
    revision = space_revision(&space);
    refuse_allocation = true;
    CettaCount removed = 99u;
    assert(space_store_effect_publish(&effect, NULL, &removed) ==
           SPACE_STORE_PUBLISH_ERROR);
    assert(!refuse_allocation && removed == 0u);
    assert(space_length64(&space) == 2u && space_revision(&space) == revision);
    assert(space_get_atom_id_at64(&space, 0u) == a &&
           space_get_atom_id_at64(&space, 1u) == b);
    space_store_effect_dispose(&effect);

    /* Physical-atom preparation likewise refuses before either atom changes. */
    CettaIndex selected_position = 0u;
    space_store_effect_init(&effect);
    revision = space_revision(&space);
    refuse_allocation = true;
    prepared = space_store_effect_prepare_remove_positions(
        &effect, &space, &selected_position, 1u, NULL, NULL);
    assert(!refuse_allocation && !prepared);
    assert(space_length64(&space) == 2u && space_revision(&space) == revision);
    assert(space_get_atom_id_at64(&space, 0u) == a &&
           space_get_atom_id_at64(&space, 1u) == b);
    space_store_effect_dispose(&effect);

    /* Immediate mixed removal finishes its fallible atom preparation before
     * either the relation fact or its equal atom copy can disappear. */
    Space mixed;
    space_init_with_universe(&mixed, &universe);
    mixed.dense_from_first = true;
    Atom *edge_head_atom = atom_symbol(&scratch, "store-effect-allocation-edge");
    SymbolId edge = atom_symbol_current_id(edge_head_atom);
    AtomId edge_head = term_universe_store_atom_id(&universe, NULL, edge_head_atom);
    Atom *atom = atom_expr3(&scratch, edge_head_atom, a_atom, b_atom);
    AtomId atom_id = term_universe_store_atom_id(&universe, NULL, atom);
    AtomId columns[2] = {a, b};
    assert(edge_head != CETTA_ATOM_ID_NONE && atom_id != CETTA_ATOM_ID_NONE);
    assert(space_add_dense_tuples(&mixed, edge, edge_head, 2u, columns, 1u));
    space_add_atom_id(&mixed, atom_id);
    assert(space_dense_facts(&mixed) == 1u && space_length64(&mixed) == 2u);
    revision = space_revision(&mixed);
    refuse_fallible_allocation = true;
    CettaCount atom_count = 99u;
    assert(!space_remove_exact_ids_immediate(
        &mixed, edge, &atom_id, 1u, atom, &removed, &atom_count));
    assert(!refuse_fallible_allocation && removed == 0u && atom_count == 0u);
    assert(space_dense_facts(&mixed) == 1u && space_length64(&mixed) == 2u &&
           space_revision(&mixed) == revision);
    assert(space_remove_exact_ids_immediate(
        &mixed, edge, &atom_id, 1u, atom, &removed, &atom_count));
    assert(removed == 2u && atom_count == 1u &&
           space_dense_facts(&mixed) == 0u && space_length64(&mixed) == 0u);
    space_free(&mixed);

    space_free(&space);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
    g_symbols = NULL;
    symbol_table_free(&symbols);
    puts("PASS: erasure keeps the committed order and multiplicity through allocation refusal");
    puts("PASS: store-effect allocation refusal publishes no selected, appended, positioned, or immediate mixed update");
    return 0;
}
