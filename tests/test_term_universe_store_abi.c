#define _POSIX_C_SOURCE 200809L

#include <assert.h>
#include <math.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

#include "cetta_stdlib.h"
#include "parser.h"
#include "space.h"
#include "integer_payload.h"
#include "stats.h"
#include "symbol.h"
/* The matching Make target enables CETTA_RUNTIME_STATS_IMPL for every linked
 * translation unit; this header supplies the standalone counter definitions. */
#include "tests/test_runtime_stats_stubs.h"

static void init_test_symbols(SymbolTable *symbols);
static CettaTermUniverseDiagnostics
snapshot_term_universe_witnesses(const TermUniverse *universe);

static void reset_test_counters(void) {
    test_runtime_stats_reset_counters();
}

static uint64_t test_counter(CettaRuntimeCounter counter) {
    return test_runtime_stats_counter(counter);
}

static size_t test_term_entry_align_up(size_t n) {
    return (n + 7u) & ~(size_t)7u;
}

static uint64_t test_intern_probe_tail_limit(size_t table_capacity) {
    /* The table uses linear probing at at most 70% occupancy. Independent
     * uniform home slots give an interval of k slots with at least k homes
     * Chernoff bound (alpha * exp(1-alpha))^k. Sum over interval lengths and
     * starting slots, and over geometrically growing tables (total capacity
     * less than twice the final capacity). A lookup may also visit the empty
     * slot after a cluster. This is a distribution-quality regression check,
     * conditional on the uniform-home model, not a worst-case hash guarantee.
     * The double-hashing bound alpha^k does not apply to these clusters. */
    const long double decay = 0.7L * expl(0.3L);
    long double tail_bound = 2.0L * (long double)table_capacity / (1.0L - decay);
    const long double risk_budget = 1.0L / 1048576.0L;
    uint64_t limit = 1u;
    while (tail_bound > risk_budget) {
        tail_bound *= decay;
        limit++;
    }
    return limit;
}

static void test_arena_accounting_saturation_contract(void) {
    Arena arena = {0};
    ArenaMark mark = {0};

    assert(arena_accounted_live_bytes(NULL) == 0u);
    arena.live_bytes = 11u;
    arena.external_bytes = 7u;
    arena.persistent_bytes = 5u;
    assert(arena_accounted_live_bytes(&arena) == 23u);
    arena.live_bytes = SIZE_MAX - 3u;
    arena.external_bytes = 4u;
    arena.persistent_bytes = 0u;
    assert(arena_accounted_live_bytes(&arena) == SIZE_MAX);
    arena.live_bytes = SIZE_MAX - 7u;
    arena.external_bytes = 4u;
    arena.persistent_bytes = 5u;
    assert(arena_accounted_live_bytes(&arena) == SIZE_MAX);

    mark.live_bytes = 13u;
    mark.external_bytes = 3u;
    mark.persistent_bytes = 2u;
    assert(arena_mark_accounted_live_bytes(mark) == 18u);
    mark.live_bytes = SIZE_MAX - 1u;
    mark.external_bytes = 2u;
    mark.persistent_bytes = 0u;
    assert(arena_mark_accounted_live_bytes(mark) == SIZE_MAX);
    mark.live_bytes = SIZE_MAX - 4u;
    mark.external_bytes = 2u;
    mark.persistent_bytes = 3u;
    assert(arena_mark_accounted_live_bytes(mark) == SIZE_MAX);
}

static void assert_bigint_fact_atom(Atom *atom) {
    assert(atom != NULL);
    assert(atom->kind == ATOM_EXPR);
    assert(atom->expr.len == 2);
    assert(atom_is_symbol(atom->expr.elems[0], "n"));
    assert(atom->expr.elems[1]->kind == ATOM_GROUNDED);
    assert(atom->expr.elems[1]->ground.gkind == GV_BIGINT);
    assert(strcmp(atom_bigint_cstr(atom->expr.elems[1]),
                  "354224848179261915075") == 0);
}

static void reset_term_universe_witnesses(TermUniverse *universe) {
    reset_test_counters();
    term_universe_diag_reset(universe);
}

static void test_store_format_contract(void) {
    assert(sizeof(CettaAtomId) == 8);
    assert(sizeof(AtomId) == sizeof(CettaAtomId));
    assert(CETTA_ATOM_ID_NONE == UINT64_MAX);
    assert(CETTA_ATOM_ID_MAX == (AtomId)(UINT64_MAX - 1u));
    assert(CETTA_ATOM_ID_MAX < CETTA_ATOM_ID_NONE);

    TermUniverse universe;
    term_universe_init(&universe);
    assert(term_universe_store_format(&universe) ==
           TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1);
    assert(strcmp(term_universe_store_format_name(
                      term_universe_store_format(&universe)),
                  "Compact32V1") == 0);
    assert(term_universe_store_format_version(
               term_universe_store_format(&universe)) == 1u);
    assert(term_universe_store_format_atom_id_width_bits(
               term_universe_store_format(&universe)) == 32u);
    assert(term_universe_atom_id_capacity(&universe) == (uint64_t)UINT32_MAX);
    term_universe_free(&universe);

    assert(term_universe_init_with_store_format(
        &universe, TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1));
    assert(term_universe_store_format(&universe) ==
           TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1);
    assert(strcmp(term_universe_store_format_name(
                      term_universe_store_format(&universe)),
                  "Wide64V1") == 0);
    assert(term_universe_store_format_atom_id_width_bits(
               term_universe_store_format(&universe)) == 64u);
    assert(term_universe_atom_id_capacity(&universe) == UINT64_MAX);
    term_universe_free(&universe);
}

static void test_root_token_generation_contract(void) {
    Arena first_persistent;
    Arena second_persistent;
    Arena scratch;
    TermUniverse universe;

    arena_init(&first_persistent);
    arena_init(&second_persistent);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(
        &universe, &first_persistent);

    AtomId root_id = term_universe_store_atom_id(
        &universe, NULL, atom_symbol(&scratch, "root-token"));
    TermUniverseRootToken token = {0};
    assert(root_id != CETTA_ATOM_ID_NONE);
    assert(term_universe_root_token_capture(
        &universe, root_id, &token));
    Atom *root = term_universe_root_token_resolve(
        token, &universe);
    assert(root && atom_is_symbol(root, "root-token"));

    /* Store-format migration preserves logical roots and decoded pointers. */
    assert(term_universe_migrate_store_format(
        &universe, TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1));
    assert(term_universe_root_token_resolve(
        token, &universe) == root);

    /* Replacing storage starts a new generation.  The old capability must
     * fail closed before its former root address can be consulted. */
    term_universe_set_persistent_arena(
        &universe, &second_persistent);
    assert(!term_universe_root_token_matches_live_universe(
        token, &universe));
    assert(term_universe_root_token_resolve(
        token, &universe) == NULL);

    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&second_persistent);
    arena_free(&first_persistent);
}

static void test_structural_variable_name_store_contract(void) {
    Arena persistent;
    Arena scratch;
    TermUniverse universe;

    arena_init(&persistent);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);

    Atom *key = atom_expr3(
        &scratch, atom_symbol(&scratch, "agent"),
        atom_symbol(&scratch, "Max"), atom_symbol(&scratch, "Botnick"));
    Atom *named = atom_var_with_name_key(&scratch, key, var_id_from_base(77u));
    AtomId named_id = term_universe_store_atom_id(
        &universe, &scratch, named);
    assert(named_id != CETTA_ATOM_ID_NONE);
    assert(var_id_eq(tu_var_id(&universe, named_id), var_id_from_base(77u)));
    assert(tu_sym(&universe, named_id) == SYMBOL_ID_NONE);
    AtomId key_id = tu_var_name_key_id(&universe, named_id);
    assert(key_id != CETTA_ATOM_ID_NONE);
    assert(!tu_has_vars(&universe, key_id));

    char *text = term_universe_atom_to_parseable_string(
        &scratch, &universe, named_id);
    assert(strcmp(text, "$@(agent Max Botnick)") == 0);
    Atom *copy = term_universe_copy_atom(&universe, &scratch, named_id);
    assert(copy && copy->kind == ATOM_VAR && var_id_eq(copy->var_id, var_id_from_base(77u)));
    assert(copy->name_key && atom_eq(copy->name_key, key));

    Atom *fresh = atom_freshen_epoch(&scratch, named, (CettaFrameIdentity){23u});
    assert(fresh && fresh->kind == ATOM_VAR);
    assert(var_epoch_suffix(fresh->var_id).word == 23u);
    assert(fresh->name_key && atom_eq(fresh->name_key, key));
    Atom *renamed = rename_vars(&scratch, named, (CettaFrameIdentity){31u});
    assert(renamed && renamed->kind == ATOM_VAR);
    assert(var_epoch_suffix(renamed->var_id).word == 31u);
    assert(renamed->name_key && atom_eq(renamed->name_key, key));

    Bindings bindings;
    bindings_init(&bindings);
    Atom *payload = atom_symbol(&scratch, "payload");
    assert(bindings_add_var(&bindings, named, payload));
    assert(bindings.len == 1u);
    assert(bindings.entries[0].name_key);
    assert(atom_eq(bindings.entries[0].name_key, key));
    Atom *encoded_bindings = bindings_to_atom(&scratch, &bindings);
    assert(encoded_bindings);
    Bindings decoded_bindings;
    assert(bindings_from_atom(encoded_bindings, &decoded_bindings));
    assert(decoded_bindings.len == 1u);
    assert(decoded_bindings.entries[0].name_key);
    assert(atom_eq(decoded_bindings.entries[0].name_key, key));
    bindings_free(&decoded_bindings);
    bindings_free(&bindings);

    assert(term_universe_migrate_store_format(
        &universe, TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1));
    assert(tu_var_name_key_id(&universe, named_id) == key_id);
    char *wide_text = term_universe_atom_to_parseable_string(
        &scratch, &universe, named_id);
    assert(strcmp(wide_text, "$@(agent Max Botnick)") == 0);

    Atom *seen_named = atom_expr2(
        &scratch, atom_symbol(&scratch, "seen"), named);
    AtomId seen_named_id = term_universe_store_atom_id(
        &universe, &scratch, seen_named);
    assert(seen_named_id != CETTA_ATOM_ID_NONE);
    SubstTree stree;
    stree_init(&stree);
    assert(stree_insert_id(&stree, &universe, seen_named_id, 91u));
    Atom *seen_value = atom_expr2(
        &scratch, atom_symbol(&scratch, "seen"),
        atom_symbol(&scratch, "value"));
    /* The tree selects the atom by position alone; the reader's match,
     * renamed apart, binds the named variable. */
    CettaIndex *atom_indices = NULL;
    CettaIndex natoms = 0u, catoms = 0u;
    stree_query_bucket(
        &stree.buckets[stree_head_hash(
            tu_head_sym(&universe, seen_named_id))],
        &scratch, seen_value, &atom_indices, &natoms, &catoms);
    assert(natoms == 1u && atom_indices[0] == 91u);
    free(atom_indices);
    Bindings matched;
    bindings_init(&matched);
    assert(match_atoms_atom_id_epoch(seen_value, &universe, seen_named_id,
                                     &matched, &scratch,
                                     (CettaFrameIdentity){41u}));
    size_t current_count = 0u;
    assert(bindings_current_binding_count(&matched, &current_count));
    assert(current_count == 1u);
    /* Current values may live only in frame slots. Inspect the exported
     * substitution rather than requiring a chronological binding atom. */
    Atom *matched_bindings = bindings_to_atom(&scratch, &matched);
    assert(matched_bindings && matched_bindings->kind == ATOM_EXPR &&
           matched_bindings->expr.len == 3u);
    Atom *assignments = matched_bindings->expr.elems[1];
    assert(assignments->kind == ATOM_EXPR && assignments->expr.len == 1u);
    Atom *assignment = assignments->expr.elems[0];
    assert(assignment->kind == ATOM_EXPR && assignment->expr.len == 2u);
    Atom *matched_variable = assignment->expr.elems[0];
    assert(matched_variable->kind == ATOM_VAR && matched_variable->name_key);
    assert(atom_eq(matched_variable->name_key, key));
    assert(atom_is_symbol(assignment->expr.elems[1], "value"));
    Bindings matched_view;
    assert(bindings_from_atom(matched_bindings, &matched_view));
    assert(bindings_current_binding_count(&matched_view, &current_count));
    assert(current_count == 1u);
    assert(atom_is_symbol(bindings_apply(&matched_view, &scratch,
                                        matched_variable), "value"));
    bindings_free(&matched_view);
    bindings_free(&matched);
    stree_free(&stree);

    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
}

/* Grow the decoded pointer index across several load thresholds.
 * Each published pointer must still name its original id after a
 * resize and after either change of storage width. */
/* More independent owners than bits in the arena summary. Equal
 * syntax in scratch acquires no stored identity through a collision. */
static void test_fallback_pointer_identity(void) {
    enum { COUNT = 80 };
    Arena persistent, scratch;
    TermUniverse universe;
    arena_init(&persistent);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    Space payload;
    space_init_with_universe(&payload, &universe);
    Atom *kept = atom_space(&scratch, &payload);
    assert(kept);
    Atom *box = atom_expr2(&scratch, atom_symbol(&scratch, "box"), kept);
    AtomId ids[COUNT];
    Atom *roots[COUNT];
    for (unsigned i = 0u; i < COUNT; i++) {
        ids[i] = term_universe_store_atom_id(&universe, NULL, box);
        assert(ids[i] != CETTA_ATOM_ID_NONE);
        roots[i] = term_universe_decoded_atom_at(&universe, ids[i]);
        assert(roots[i] && roots[i] != box);
        assert(i == 0u || ids[i] != ids[i - 1u]);
    }
    for (unsigned pass = 0u; pass < 2u; pass++) {
        if (pass)
            assert(term_universe_migrate_store_format(
                &universe, TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1));
        assert(term_universe_lookup_atom_id(&universe, box) == CETTA_ATOM_ID_NONE);
        for (unsigned i = 0u; i < COUNT; i++) {
            assert(term_universe_lookup_atom_id(&universe, roots[i]) == ids[i]);
            assert(term_universe_store_atom_id(&universe, NULL, roots[i]) == ids[i]);
        }
    }
    space_free(&payload);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
}

static void test_decoded_pointer_growth(void) {
    enum { COUNT = 3072 };
    Arena arena;
    TermUniverse universe;
    arena_init(&arena);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &arena);
    AtomId ids[COUNT];
    Atom *decoded[COUNT];
    size_t mask = 0u;
    unsigned grows = 0u;
    for (unsigned i = 0u; i < COUNT; i++) {
        ids[i] = tu_intern_int(&universe, 1000000 + (int64_t)i);
        assert(ids[i] != CETTA_ATOM_ID_NONE);
        decoded[i] = term_universe_get_atom(&universe, ids[i]);
        assert(decoded[i] && universe.ptr_used == i + 1u);
        if (universe.ptr_mask != mask) {
            assert(universe.ptr_mask > mask);
            mask = universe.ptr_mask;
            grows++;
            for (unsigned j = 0u; j <= i; j++)
                assert(term_universe_lookup_atom_id(&universe, decoded[j]) == ids[j]);
        }
    }
    assert(grows > 1u);
    for (unsigned pass = 0u; pass < 3u; pass++) {
        if (pass)
            assert(term_universe_migrate_store_format(&universe, pass == 1u
                ? TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1 : TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1));
        for (unsigned i = COUNT; i > 0u; i--) {
            unsigned j = i - 1u;
            assert(term_universe_get_atom(&universe, ids[j]) == decoded[j]);
            assert(term_universe_lookup_atom_id(&universe, decoded[j]) == ids[j]);
        }
        Atom *missing = atom_int(&arena, -1000000);
        assert(term_universe_lookup_atom_id(&universe, missing) == CETTA_ATOM_ID_NONE);
        assert(universe.ptr_used == COUNT);
    }
    term_universe_free(&universe);
    arena_free(&arena);
}

static void test_store_format_migration_contract(void) {
    Arena persistent;
    Arena scratch;
    TermUniverse universe;

    arena_init(&persistent);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);

    SymbolId pair_sym = symbol_intern_cstr(g_symbols, "pair");
    SymbolId a_sym = symbol_intern_cstr(g_symbols, "A");
    SymbolId b_sym = symbol_intern_cstr(g_symbols, "B");
    Atom *expr_items[3] = {
        atom_symbol_id(&scratch, pair_sym),
        atom_symbol_id(&scratch, a_sym),
        atom_symbol_id(&scratch, b_sym),
    };
    Atom *expr = atom_expr(&scratch, expr_items, 3);
    AtomId expr_id = term_universe_store_atom_id(&universe, NULL, expr);
    assert(expr_id != CETTA_ATOM_ID_NONE);
    assert(term_universe_record_bytes_of(&universe, expr_id) ==
           test_term_entry_align_up(sizeof(CettaTermHdr) + 3u * sizeof(uint32_t)));

    assert(term_universe_migrate_store_format(
        &universe, TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1));
    assert(term_universe_store_format(&universe) ==
           TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1);
    assert(term_universe_record_bytes_of(&universe, expr_id) ==
           test_term_entry_align_up(sizeof(CettaTermHdr) + 3u * sizeof(uint64_t)));
    Atom *wide_expr = term_universe_get_atom(&universe, expr_id);
    assert(wide_expr != NULL);
    assert(atom_eq(wide_expr, expr));

    assert(term_universe_migrate_store_format(
        &universe, TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1));
    assert(term_universe_store_format(&universe) ==
           TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1);
    assert(term_universe_record_bytes_of(&universe, expr_id) ==
           test_term_entry_align_up(sizeof(CettaTermHdr) + 3u * sizeof(uint32_t)));
    Atom *compact_expr = term_universe_get_atom(&universe, expr_id);
    assert(compact_expr != NULL);
    assert(atom_eq(compact_expr, expr));

    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
}

static void test_compact_ceiling_migrate_then_continue_witness(void) {
    Arena persistent;
    Arena scratch;
    TermUniverse universe;

    arena_init(&persistent);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    term_universe_diag_set_atom_id_capacity_override(&universe, 4);

    for (int i = 0; i < 3; i++) {
        AtomId id = term_universe_store_atom_id(&universe, NULL,
                                                atom_int(&scratch, i));
        assert(id != CETTA_ATOM_ID_NONE);
    }
    assert(term_universe_store_format(&universe) ==
           TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1);
    AtomId widened =
        term_universe_store_atom_id(&universe, NULL, atom_int(&scratch, 3));
    assert(widened != CETTA_ATOM_ID_NONE);
    assert(widened == 3u);
    assert(term_universe_store_format(&universe) ==
           TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1);
    assert(term_universe_last_error_code(&universe) ==
           TERM_UNIVERSE_ERROR_NONE);
    CettaTermUniverseDiagnostics diag =
        snapshot_term_universe_witnesses(&universe);
    assert(diag.store_format_migrations == 1u);

    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
}

static void test_compact_ceiling_migrate_on_expr_insert_witness(void) {
    Arena persistent;
    Arena scratch;
    TermUniverse universe;

    arena_init(&persistent);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    term_universe_diag_set_atom_id_capacity_override(&universe, 4);

    SymbolId head_sym = symbol_intern_cstr(g_symbols, "threshold-expr");
    AtomId head_id = tu_intern_symbol(&universe, head_sym);
    AtomId one_id = tu_intern_int(&universe, 1);
    AtomId two_id = tu_intern_int(&universe, 2);
    AtomId child_ids[3] = {head_id, one_id, two_id};

    assert(head_id != CETTA_ATOM_ID_NONE);
    assert(one_id != CETTA_ATOM_ID_NONE);
    assert(two_id != CETTA_ATOM_ID_NONE);
    assert(term_universe_store_format(&universe) ==
           TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1);

    AtomId expr_id = tu_expr_from_ids(&universe, child_ids, 3);
    assert(expr_id != CETTA_ATOM_ID_NONE);
    assert(term_universe_store_format(&universe) ==
           TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1);
    assert(term_universe_last_error_code(&universe) ==
           TERM_UNIVERSE_ERROR_NONE);
    assert(tu_kind(&universe, expr_id) == ATOM_EXPR);
    assert(tu_arity(&universe, expr_id) == 3);
    assert(tu_child(&universe, expr_id, 0) == head_id);
    assert(tu_child(&universe, expr_id, 1) == one_id);
    assert(tu_child(&universe, expr_id, 2) == two_id);

    Atom *roundtrip = term_universe_get_atom(&universe, expr_id);
    Atom *roundtrip_again = term_universe_get_atom(&universe, expr_id);
    Atom *expr_elems[3] = {
        atom_symbol_id(&scratch, head_sym),
        atom_int(&scratch, 1),
        atom_int(&scratch, 2),
    };
    Atom *expr = atom_expr(&scratch, expr_elems, 3);
    assert(roundtrip != NULL);
    assert(roundtrip_again == roundtrip);
    assert(atom_eq(roundtrip, expr));

    CettaTermUniverseDiagnostics diag =
        snapshot_term_universe_witnesses(&universe);
    assert(diag.store_format_migrations == 1u);

    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
}

static void test_wide_logical_id_gt_u32_round_trip_witness(void) {
    Arena persistent;
    Arena scratch;
    TermUniverse universe;
    Space space;

    arena_init(&persistent);
    arena_init(&scratch);
    assert(term_universe_init_with_store_format(
        &universe, TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1));
    term_universe_set_persistent_arena(&universe, &persistent);
    term_universe_diag_set_logical_atom_id_base_override(
        &universe, (uint64_t)UINT32_MAX + 17u);

    SymbolId pair_sym = symbol_intern_cstr(g_symbols, "pair-wide");
    Atom *items[2] = {
        atom_symbol_id(&scratch, pair_sym),
        atom_int(&scratch, 42),
    };
    Atom *expr = atom_expr(&scratch, items, 2);
    AtomId expr_id = term_universe_store_atom_id(&universe, NULL, expr);
    assert(expr_id > (uint64_t)UINT32_MAX);
    assert(term_universe_atom_id_eq(&universe, expr_id, expr));
    Atom *roundtrip = term_universe_get_atom(&universe, expr_id);
    assert(roundtrip != NULL);
    assert(atom_eq(roundtrip, expr));

    space_init_with_universe(&space, &universe);
    space.kind = SPACE_KIND_HASH;
    space_add_atom_id(&space, expr_id);
    assert(space.native.atom_id_width_bits == 64u);
    assert(space.native.len == 1u);
    assert(space.native.atom_ids != NULL);
    assert(cetta_atom_id_storage_load_bits(space.native.atom_ids,
                                           space.native.atom_id_width_bits) ==
           expr_id);
    assert(space_get_atom_id_at64(&space, 0u) == expr_id);
    assert(space_contains_atom_id(&space, expr_id));
    Atom *space_atom = space_get_at64(&space, 0);
    assert(space_atom != NULL);
    assert(atom_eq(space_atom, expr));
    Space *clone = space_heap_clone_shallow(&space);
    assert(clone != NULL);
    assert(space_contains_atom_id(clone, expr_id));
    assert(space_remove_atom_id(clone, expr_id));
    assert(space_length64(clone) == 0);
    space_free(clone);
    free(clone);
    space_free(&space);

    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
}

static void test_space_atom_id_storage_migrates_with_universe(void) {
    Arena persistent;
    Arena scratch;
    TermUniverse universe;
    Space space;
    AtomId ids[4] = {
        CETTA_ATOM_ID_NONE,
        CETTA_ATOM_ID_NONE,
        CETTA_ATOM_ID_NONE,
        CETTA_ATOM_ID_NONE,
    };
    Atom *cached = NULL;

    arena_init(&persistent);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    term_universe_diag_set_atom_id_capacity_override(&universe, 4);

    space_init_with_universe(&space, &universe);
    space.kind = SPACE_KIND_HASH;

    for (int i = 0; i < 3; i++) {
        ids[i] = term_universe_store_atom_id(&universe, NULL,
                                             atom_int(&scratch, i));
        assert(ids[i] != CETTA_ATOM_ID_NONE);
        space_add_atom_id(&space, ids[i]);
    }
    assert(term_universe_store_format(&universe) ==
           TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1);
    assert(space.native.atom_id_width_bits == 32u);
    assert(universe.integer_slots != NULL);

    cached = term_universe_get_atom(&universe, ids[0]);
    assert(cached != NULL);
    assert(universe.ptr_slots != NULL);
    assert(universe.ptr_used > 0u);

    ids[3] = term_universe_store_atom_id(&universe, NULL, atom_int(&scratch, 3));
    assert(ids[3] != CETTA_ATOM_ID_NONE);
    assert(term_universe_store_format(&universe) ==
           TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1);
    assert(space.native.atom_id_width_bits == 64u);
    assert(universe.integer_slots != NULL);
    assert(universe.ptr_slots != NULL);
    assert(universe.ptr_used > 0u);

    for (int i = 0; i < 3; i++) {
        assert(space_get_atom_id_at64(&space, (uint64_t)i) == ids[i]);
        assert(term_universe_atom_id_eq(&universe, ids[i], atom_int(&scratch, i)));
    }
    assert(term_universe_store_atom_id(&universe, NULL, atom_int(&scratch, 1)) ==
           ids[1]);
    assert(term_universe_lookup_atom_id(&universe, cached) == ids[0]);

    space_add_atom_id(&space, ids[3]);
    assert(space_get_atom_id_at64(&space, 3u) == ids[3]);
    assert(term_universe_atom_id_eq(&universe, ids[3], atom_int(&scratch, 3)));

    space_free(&space);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
}

static void test_expr_arity_storage_limit_is_loud(void) {
    TermUniverse universe;
    AtomId dummy_child = CETTA_ATOM_ID_NONE;
    CettaExprLen overflow_arity = ((CettaExprLen)0x7fffffffu) + 1u;

    term_universe_init(&universe);
    term_universe_clear_error(&universe);
    assert(tu_expr_from_ids(&universe, &dummy_child, overflow_arity) ==
           CETTA_ATOM_ID_NONE);
    assert(term_universe_last_error_code(&universe) ==
           TERM_UNIVERSE_ERROR_STORAGE_TOO_LARGE);
    term_universe_free(&universe);
}

static void test_atom_id_exhaustion_contract(void) {
    Arena persistent;
    Arena scratch;
    TermUniverse universe;
    Space space;

    arena_init(&persistent);
    arena_init(&scratch);
    assert(term_universe_init_with_store_format(
        &universe, TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1));
    term_universe_set_persistent_arena(&universe, &persistent);

    universe.len = SIZE_MAX;
    AtomId id = term_universe_store_atom_id(&universe, NULL,
                                            atom_int(&scratch, 123));
    assert(id == CETTA_ATOM_ID_NONE);
    assert(term_universe_last_error_code(&universe) ==
           TERM_UNIVERSE_ERROR_ATOM_ID_EXHAUSTED);
    assert(strcmp(term_universe_error_name(term_universe_last_error_code(&universe)),
                  "TermUniverseAtomIdExhausted") == 0);

    term_universe_clear_error(&universe);
    assert(term_universe_last_error_code(&universe) ==
           TERM_UNIVERSE_ERROR_NONE);

    space_init_with_universe(&space, &universe);
    universe.len = SIZE_MAX;
    assert(!space_admit_atom(&space, &scratch, atom_int(&scratch, 456)));
    assert(space_term_universe_last_error_code(&space) ==
           TERM_UNIVERSE_ERROR_ATOM_ID_EXHAUSTED);
    space_free(&space);

    universe.len = 0;
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
}

static CettaTermUniverseDiagnostics
snapshot_term_universe_witnesses(const TermUniverse *universe) {
    CettaTermUniverseDiagnostics out;
    term_universe_diag_snapshot(universe, &out);
    return out;
}

static void test_file_ingress_workload_witness(void) {
    const char *path = "benchmarks/bench_matchjoin8_he.metta";
    Arena persistent;
    Arena scratch;
    TermUniverse universe;
    Space workload_space;
    AtomId *atom_ids = NULL;
    uint32_t loaded_atoms = 0;
    uint32_t bang_pairs = 0;

    arena_init(&persistent);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    space_init_with_universe(&workload_space, &universe);
    workload_space.kind = SPACE_KIND_HASH;

    reset_term_universe_witnesses(&universe);
    int n = parse_metta_file_ids(path, &universe, &atom_ids);
    assert(n > 0);
    for (int i = 0; i < n; i++) {
        if (tu_kind(&universe, atom_ids[i]) == ATOM_SYMBOL &&
            tu_sym(&universe, atom_ids[i]) == g_builtin_syms.bang &&
            i + 1 < n) {
            bang_pairs++;
            i++;
            continue;
        }
        space_add_atom_id(&workload_space, atom_ids[i]);
        loaded_atoms++;
    }

    CettaTermUniverseDiagnostics load_diag =
        snapshot_term_universe_witnesses(&universe);
    assert(space_length64(&workload_space) == loaded_atoms);
    assert(loaded_atoms > 0);
    assert(bang_pairs == 1);
    assert(load_diag.legacy_top_down_stable_admissions == 0);
    assert(load_diag.lazy_decode_count == 0);
    assert(load_diag.legacy_hash_recompute_count == 0);

    reset_term_universe_witnesses(&universe);
    workload_space.eq_idx_dirty = true;
    SymbolId threehop8_sym = symbol_intern_cstr(g_symbols, "threehop8");
    Atom *query = atom_expr(&scratch,
                            (Atom *[]){atom_symbol_id(&scratch, threehop8_sym)}, 1);
    QueryResults eq_results;
    query_results_init(&eq_results);
    query_equations(&workload_space, query, &scratch, &eq_results);
    CettaTermUniverseDiagnostics query_diag =
        snapshot_term_universe_witnesses(&universe);
    assert(eq_results.len == 1);
    assert(test_counter(CETTA_RUNTIME_COUNTER_EQ_INDEX_REBUILD) <= 1);
    assert(query_diag.direct_constructor_leaf_hits == 0);
    assert(query_diag.direct_constructor_expr_hits == 0);
    assert(query_diag.legacy_top_down_stable_admissions == 0);
    assert(query_diag.lazy_decode_count == 0);
    assert(query_diag.legacy_hash_recompute_count == 0);
    query_results_free(&eq_results);

    free(atom_ids);
    space_free(&workload_space);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
}

void space_match_backend_init(Space *s) {
    memset(&s->match_backend, 0, sizeof(s->match_backend));
    s->match_backend.kind = SPACE_ENGINE_NATIVE;
}

/* This standalone fixture does not provide native cursor execution. */
bool space_match_backend_has_native_occurrences(const Space *space) {
    (void)space;
    return false;
}

bool space_match_native_try_cold_candidates(
    Space *space, Atom *pattern, CettaIndex **out, CettaIndex *count,
    CettaIndex *capacity) {
    (void)space; (void)pattern; (void)out; (void)count; (void)capacity;
    return false;
}

void space_match_native_ensure_trie(Space *s) {
    (void)s;
    assert(false && "unexpected native cursor execution in standalone fixture");
}

void space_match_native_pin_trie(Space *s) {
    (void)s;
    assert(false && "unexpected native cursor pin in standalone fixture");
}

void space_match_native_unpin_trie(Space *s) {
    (void)s;
    assert(false && "unexpected native cursor release in standalone fixture");
}

void space_match_backend_free(Space *s) {
    (void)s;
}

bool space_match_backend_try_set(Space *s, SpaceEngine kind) {
    if (s)
        s->match_backend.kind = kind;
    return true;
}

bool space_match_backend_needs_atom_on_add(const Space *s, AtomId atom_id) {
    (void)s;
    (void)atom_id;
    return false;
}

void space_match_backend_note_add(Space *s, AtomId atom_id, Atom *atom,
                                  CettaIndex atom_idx) {
    (void)s;
    (void)atom_id;
    (void)atom;
    (void)atom_idx;
}

void space_match_backend_note_native_shadow_add(Space *s, AtomId atom_id,
                                                CettaIndex atom_idx) {
    (void)s;
    (void)atom_id;
    (void)atom_idx;
}

void space_match_backend_note_remove(Space *s) {
    (void)s;
}

void space_match_backend_note_replace(Space *s, CettaIndex raw,
                                      AtomId old_id, AtomId new_id) {
    (void)s;
    (void)raw;
    (void)old_id;
    (void)new_id;
}

void space_match_backend_note_swap_remove(Space *s, CettaIndex removed_atom,
                                          AtomId removed_id,
                                          CettaIndex moved_from,
                                          AtomId moved_id) {
    (void)s;
    (void)removed_atom;
    (void)removed_id;
    (void)moved_from;
    (void)moved_id;
}

void space_match_native_note_indexed_query(Space *space) {
    (void)space;
}

void space_query_conjunction(Space *s, Arena *a, Atom **patterns,
                             CettaExprLen npatterns, const Bindings *seed,
                             BindingSet *out) {
    (void)s;
    (void)a;
    (void)patterns;
    (void)npatterns;
    (void)seed;
    binding_set_init(out);
}

CettaIndex space_match_backend_candidates64(Space *s, Atom *pattern,
                                            CettaIndex **out) {
    (void)s;
    (void)pattern;
    if (out)
        *out = NULL;
    return 0;
}

uint32_t space_match_backend_candidates(Space *s, Atom *pattern, uint32_t **out) {
    (void)s;
    (void)pattern;
    if (out)
        *out = NULL;
    return 0;
}

CettaIndex space_match_candidates64(Space *s, Atom *pattern, CettaIndex **out) {
    return space_match_backend_candidates64(s, pattern, out);
}

CettaIndex space_view_candidates64(Space *s, Atom *pattern, CettaIndex **out) {
    return space_match_backend_candidates64(s, pattern, out);
}

Atom *space_match_candidate_at64(const Space *s, CettaIndex idx) {
    (void)s;
    (void)idx;
    return NULL;
}

AtomId space_match_candidate_atom_id_at64(const Space *s, CettaIndex idx) {
    (void)s;
    (void)idx;
    return CETTA_ATOM_ID_NONE;
}

bool space_match_backend_ground_exact_exists_frontier(
    Space *s, Atom *pattern, bool *out_found) {
    (void)s;
    (void)pattern;
    if (out_found)
        *out_found = false;
    return false;
}

bool space_match_ground_pattern_matches_by_identity(const Atom *pattern) {
    (void)pattern;
    return true;
}

bool space_match_native_exact_occurrences(Space *s, Atom *pattern,
                                          CettaIndex **out, CettaIndex *count) {
    (void)s;
    (void)pattern;
    (void)out;
    (void)count;
    return false;
}

void space_match_backend_query(Space *s, Arena *a, Atom *query, SubstMatchSet *out) {
    (void)s;
    (void)a;
    (void)query;
    if (out) {
        out->items = NULL;
        out->len = 0;
        out->cap = 0;
    }
}

void space_match_backend_query_conjunction(Space *s, Arena *a, Atom **patterns,
                                           uint32_t npatterns,
                                           const Bindings *seed, BindingSet *out) {
    (void)s;
    (void)a;
    (void)patterns;
    (void)npatterns;
    (void)seed;
    if (out) {
        out->items = NULL;
        out->len = 0;
        out->cap = 0;
    }
}

const char *space_match_backend_name(const Space *s) {
    (void)s;
    return "stub";
}

bool space_match_backend_supports_direct_bindings(const Space *s) {
    (void)s;
    return false;
}

const char *space_match_backend_kind_name(SpaceEngine kind) {
    (void)kind;
    return "stub";
}

bool space_match_backend_kind_from_name(const char *name, SpaceEngine *out) {
    (void)name;
    if (out)
        *out = SPACE_ENGINE_NATIVE;
    return true;
}

const char *space_match_backend_unavailable_reason(SpaceEngine kind) {
    (void)kind;
    return NULL;
}

bool space_match_backend_attach_act_file(Space *s, const char *path,
                                         uint64_t *out_loaded) {
    (void)s;
    (void)path;
    if (out_loaded)
        *out_loaded = 0;
    return false;
}

bool space_match_backend_materialize_attached(Space *s, Arena *persistent_arena) {
    (void)s;
    (void)persistent_arena;
    return true;
}

bool space_match_backend_materialize_native_storage(Space *s,
                                                    Arena *persistent_arena) {
    (void)s;
    (void)persistent_arena;
    return true;
}

SpaceBackendBatchResult
space_match_backend_transport_stable_occurrence_coordinates(
        Space *s, const SpaceStableOccurrenceTransport *transport) {
    (void)s;
    (void)transport;
    return SPACE_BACKEND_BATCH_UNSUPPORTED;
}

bool space_match_backend_require_logical_order(Space *s,
                                               Arena *persistent_arena) {
    (void)persistent_arena;
    return s != NULL;
}

bool space_match_backend_store_atom_id_direct(Space *s, AtomId atom_id,
                                              Atom *atom) {
    (void)s;
    (void)atom_id;
    (void)atom;
    return false;
}

bool space_match_backend_store_atom_direct(Space *s, Atom *atom) {
    (void)s;
    (void)atom;
    return false;
}

bool space_match_backend_contains_atom_structural_direct(
    Space *s, Atom *atom, bool *out_found) {
    (void)s;
    (void)atom;
    if (out_found)
        *out_found = false;
    return false;
}

SpaceBackendBatchResult space_match_backend_store_atom_ids_batch_direct(
    Space *s, const AtomId *atom_ids, CettaCount atom_count,
    uint64_t *out_added) {
    (void)s;
    (void)atom_ids;
    (void)atom_count;
    if (out_added)
        *out_added = 0;
    return SPACE_BACKEND_BATCH_UNSUPPORTED;
}

bool space_match_backend_remove_atom_id_direct(Space *s, AtomId atom_id) {
    (void)s;
    (void)atom_id;
    return false;
}

bool space_match_backend_remove_atom_direct(Space *s, Atom *atom) {
    (void)s;
    (void)atom;
    return false;
}

SpaceBackendBatchResult space_match_backend_remove_atom_ids_batch_direct(
    Space *s, const AtomId *atom_ids, CettaCount atom_count,
    uint64_t *out_removed) {
    (void)s;
    (void)atom_ids;
    (void)atom_count;
    if (out_removed)
        *out_removed = 0;
    return SPACE_BACKEND_BATCH_UNSUPPORTED;
}

bool space_match_backend_truncate_direct(Space *s, uint32_t new_len) {
    (void)s;
    (void)new_len;
    return false;
}

bool space_match_backend_truncate_direct64(Space *s, uint64_t new_len) {
    if (new_len > UINT32_MAX)
        return false;
    return space_match_backend_truncate_direct(s, (uint32_t)new_len);
}

bool space_match_backend_load_sexpr_chunk(Space *s, Arena *persistent_arena,
                                          const uint8_t *text, size_t len,
                                          uint64_t *out_added) {
    (void)s;
    (void)persistent_arena;
    (void)text;
    (void)len;
    if (out_added)
        *out_added = 0;
    return false;
}

bool space_match_backend_remove_sexpr_chunk(Space *s, Arena *persistent_arena,
                                            const uint8_t *text, size_t len,
                                            uint64_t *out_removed) {
    (void)s;
    (void)persistent_arena;
    (void)text;
    (void)len;
    if (out_removed)
        *out_removed = 0;
    return false;
}

bool space_match_backend_step(Space *s, Arena *persistent_arena,
                              uint64_t steps, uint64_t *out_performed) {
    (void)s;
    (void)persistent_arena;
    (void)steps;
    if (out_performed)
        *out_performed = 0;
    return false;
}

bool space_match_backend_is_attached_compiled(const Space *s) {
    (void)s;
    return false;
}

bool space_match_backend_bridge_space(Space *s, CettaMorkSpaceHandle **out_bridge) {
    (void)s;
    if (out_bridge)
        *out_bridge = NULL;
    return false;
}

uint64_t space_match_backend_logical_len64(const Space *s) {
    return s ? s->len : 0;
}

static AtomId test_space_native_atom_id_at(const Space *s, uint64_t idx) {
    if (!s || !s->atom_ids || idx >= s->len)
        return CETTA_ATOM_ID_NONE;
    return cetta_atom_id_storage_load_bits(
        s->atom_ids +
            ((size_t)(s->start + idx) *
             cetta_atom_id_storage_width_bytes_from_bits(
                 s->atom_id_width_bits)),
        s->atom_id_width_bits);
}

AtomId space_match_backend_get_atom_id_at(const Space *s, uint32_t idx) {
    return test_space_native_atom_id_at(s, idx);
}

AtomId space_match_backend_get_atom_id_at64(const Space *s, uint64_t idx) {
    return test_space_native_atom_id_at(s, idx);
}

Atom *space_match_backend_get_at(const Space *s, uint32_t idx) {
    AtomId atom_id = space_match_backend_get_atom_id_at(s, idx);
    if (!s || atom_id == CETTA_ATOM_ID_NONE)
        return NULL;
    return term_universe_get_atom(s->native.universe, atom_id);
}

Atom *space_match_backend_get_at64(const Space *s, uint64_t idx) {
    if (idx > UINT32_MAX)
        return NULL;
    return space_match_backend_get_at(s, (uint32_t)idx);
}

bool space_match_backend_mork_query_bindings_direct(
    CettaMorkSpaceHandle *bridge, Arena *a, Atom *query, BindingSet *out) {
    (void)bridge;
    (void)a;
    (void)query;
    if (out) {
        out->items = NULL;
        out->len = 0;
        out->cap = 0;
    }
    return false;
}

bool space_match_backend_mork_query_conjunction_direct(
    CettaMorkSpaceHandle *bridge, Arena *a, Atom **patterns,
    CettaExprLen npatterns, const Bindings *seed, BindingSet *out) {
    (void)bridge;
    (void)a;
    (void)patterns;
    (void)npatterns;
    (void)seed;
    if (out) {
        out->items = NULL;
        out->len = 0;
        out->cap = 0;
    }
    return false;
}

void space_match_backend_print_inventory(FILE *out) {
    (void)out;
}

static void init_test_symbols(SymbolTable *symbols) {
    symbol_table_init(symbols);
    symbol_table_init_builtins(symbols, &g_builtin_syms);
    g_symbols = symbols;
    g_hashcons = NULL;
    g_var_intern = NULL;
}

static void test_query_results_capacity_failure_is_loud(void) {
    int diagnostics[2];
    assert(pipe(diagnostics) == 0);
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        close(diagnostics[0]);
        assert(dup2(diagnostics[1], STDERR_FILENO) >= 0);
        close(diagnostics[1]);
        Arena child_arena;
        QueryResults results;
        Bindings bindings;
        arena_init(&child_arena);
        query_results_init(&results);
        bindings_init(&bindings);
        query_results_diag_set_capacity_limit_override(1);
        assert(query_results_push(&results, atom_symbol(&child_arena, "first"),
                                  &bindings));
        (void)query_results_push(&results, atom_symbol(&child_arena, "second"),
                                 &bindings);
        _exit(0);
    }
    close(diagnostics[1]);
    char message[256];
    FILE *stream = fdopen(diagnostics[0], "r");
    assert(stream != NULL);
    size_t length = fread(message, 1u, sizeof(message) - 1u, stream);
    assert(fclose(stream) == 0);
    message[length] = '\0';
    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    assert((WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT) ||
           (WIFEXITED(status) && WEXITSTATUS(status) != 0));
    assert(strstr(message, "query result capacity exhausted") != NULL);
}

static void test_atom_deep_copy_preserves_pointer_dag(void) {
    Arena src_arena;
    Arena dst_arena;
    arena_init(&src_arena);
    arena_init(&dst_arena);

    SymbolId wrap_sym = symbol_intern_cstr(g_symbols, "copy-dag-wrap");
    SymbolId leaf_sym = symbol_intern_cstr(g_symbols, "copy-dag-leaf");
    Atom *child_items[2] = {
        atom_symbol_id(&src_arena, leaf_sym),
        atom_int(&src_arena, 42),
    };
    Atom *shared_child = atom_expr(&src_arena, child_items, 2);
    Atom *root_items[4] = {
        atom_symbol_id(&src_arena, wrap_sym),
        shared_child,
        shared_child,
        shared_child,
    };
    Atom *root = atom_expr(&src_arena, root_items, 4);

    Atom *copy = atom_deep_copy(&dst_arena, root);
    assert(copy != NULL);
    assert(copy != root);
    assert(copy->kind == ATOM_EXPR);
    assert(copy->expr.len == 4);
    assert(copy->expr.elems[1] != shared_child);
    assert(copy->expr.elems[1] == copy->expr.elems[2]);
    assert(copy->expr.elems[2] == copy->expr.elems[3]);
    assert(copy->expr.elems[1]->kind == ATOM_EXPR);
    assert(copy->expr.elems[1]->expr.len == 2);
    assert(atom_is_symbol_id(copy->expr.elems[1]->expr.elems[0], leaf_sym));

    Atom *var_child_items[2] = {
        atom_symbol_id(&src_arena, leaf_sym),
        atom_var_with_spelling(&src_arena, leaf_sym, var_id_from_base(7)),
    };
    Atom *shared_var_child = atom_expr(&src_arena, var_child_items, 2);
    Atom *var_root_items[4] = {
        atom_symbol_id(&src_arena, wrap_sym),
        shared_var_child,
        shared_var_child,
        shared_var_child,
    };
    Atom *var_root = atom_expr(&src_arena, var_root_items, 4);
    Atom *fresh = atom_freshen_epoch(&dst_arena, var_root, (CettaFrameIdentity){55});
    assert(fresh != NULL);
    assert(fresh->kind == ATOM_EXPR);
    assert(fresh->expr.len == 4);
    assert(fresh->expr.elems[1] != shared_var_child);
    assert(fresh->expr.elems[1] == fresh->expr.elems[2]);
    assert(fresh->expr.elems[2] == fresh->expr.elems[3]);
    assert(fresh->expr.elems[1]->expr.elems[1]->kind == ATOM_VAR);
    assert(var_epoch_suffix(fresh->expr.elems[1]->expr.elems[1]->var_id).word == 55);

    arena_free(&dst_arena);
    arena_free(&src_arena);
}

static void test_exact_payload_coordinate_collision(void) {
    Arena persistent;
    TermUniverse universe;
    arena_init_detached(&persistent);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    /* Distinct byte payloads with the same actual intern-table coordinate.
     * Both payloads also retain their complete lengths across embedded NULs. */
    static const char first[] = {94, 86, 34, 32, 0, 0, 0, 0};
    static const char second[] = {39, 77, 39, 32, 0, 0, 0, 0};
    AtomId left = tu_intern_string_n(&universe, first, sizeof first);
    AtomId right = tu_intern_string_n(&universe, second, sizeof second);
    assert(left != CETTA_ATOM_ID_NONE && right != CETTA_ATOM_ID_NONE);
    assert(term_universe_coordinate_of(&universe, left) ==
           term_universe_coordinate_of(&universe, right));
    assert(left != right);
    assert(tu_string_len(&universe, left) == sizeof first);
    assert(tu_string_len(&universe, right) == sizeof second);
    assert(tu_intern_string_n(&universe, first, sizeof first) == left);
    assert(tu_intern_string_n(&universe, second, sizeof second) == right);
    assert(!memcmp(tu_string_cstr(&universe, left), first, sizeof first));
    assert(!memcmp(tu_string_cstr(&universe, right), second, sizeof second));
    term_universe_free(&universe);
    arena_free(&persistent);
}

static void test_structural_slot_hash_collision_family(void) {
    Arena persistent;
    TermUniverse universe;
    arena_init(&persistent);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);

    AtomId m = tu_intern_symbol(
        &universe, symbol_intern_cstr(g_symbols, "M"));
    AtomId w = tu_intern_symbol(
        &universe, symbol_intern_cstr(g_symbols, "W"));
    AtomId c = tu_intern_symbol(
        &universe, symbol_intern_cstr(g_symbols, "C"));
    AtomId num = tu_intern_symbol(
        &universe, symbol_intern_cstr(g_symbols, "num"));
    AtomId z = tu_intern_symbol(
        &universe, symbol_intern_cstr(g_symbols, "Z"));
    assert(m != CETTA_ATOM_ID_NONE);
    assert(w != CETTA_ATOM_ID_NONE);
    assert(c != CETTA_ATOM_ID_NONE);
    assert(num != CETTA_ATOM_ID_NONE);
    assert(z != CETTA_ATOM_ID_NONE);

    AtomId *frontier = malloc(sizeof(*frontier));
    assert(frontier != NULL);
    frontier[0] = z;
    size_t frontier_len = 1u;
    reset_term_universe_witnesses(&universe);

    for (unsigned depth = 0; depth < 10u; depth++) {
        AtomId *next = malloc(sizeof(*next) * frontier_len * 2u);
        assert(next != NULL);
        for (size_t i = 0; i < frontier_len; i++) {
            AtomId m_children[2] = {m, frontier[i]};
            AtomId w_children[2] = {w, frontier[i]};
            AtomId c_children[2] = {c, frontier[i]};
            AtomId m_term = tu_expr_from_ids(
                &universe, m_children, 2u);
            AtomId w_term = tu_expr_from_ids(
                &universe, w_children, 2u);
            AtomId c_term = tu_expr_from_ids(
                &universe, c_children, 2u);
            assert(m_term != CETTA_ATOM_ID_NONE);
            assert(w_term != CETTA_ATOM_ID_NONE);
            assert(c_term != CETTA_ATOM_ID_NONE);

            AtomId num_m_children[2] = {num, m_term};
            AtomId num_w_children[2] = {num, w_term};
            AtomId num_c_children[2] = {num, c_term};
            assert(tu_expr_from_ids(
                       &universe, num_m_children, 2u) !=
                   CETTA_ATOM_ID_NONE);
            assert(tu_expr_from_ids(
                       &universe, num_w_children, 2u) !=
                   CETTA_ATOM_ID_NONE);
            assert(tu_expr_from_ids(
                       &universe, num_c_children, 2u) !=
                   CETTA_ATOM_ID_NONE);
            next[2u * i] = m_term;
            next[2u * i + 1u] = w_term;
        }
        free(frontier);
        frontier = next;
        frontier_len *= 2u;
    }

    AtomId duplicate_children[2] = {m, z};
    AtomId duplicate_a = tu_expr_from_ids(
        &universe, duplicate_children, 2u);
    AtomId duplicate_b = tu_expr_from_ids(
        &universe, duplicate_children, 2u);
    assert(duplicate_a != CETTA_ATOM_ID_NONE);
    assert(duplicate_a == duplicate_b);

    CettaTermUniverseDiagnostics diag =
        snapshot_term_universe_witnesses(&universe);
    uint64_t lookups =
        diag.direct_lookup_hits + diag.direct_lookup_misses;
    assert(lookups > 6000u);
    assert(diag.direct_lookup_probes <= lookups * 8u);
    assert(diag.direct_lookup_max_probe <=
           test_intern_probe_tail_limit(universe.intern_mask + 1u));

    free(frontier);
    term_universe_free(&universe);
    arena_free(&persistent);
}

static void test_hashcons_structural_slot_collision_family(void) {
    Arena arena;
    HashConsTable hashcons;
    arena_init(&arena);
    hashcons_init(&hashcons);
    g_hashcons = &hashcons;
    arena_set_hashcons(&arena, &hashcons);

    Atom *m = atom_symbol(&arena, "M");
    Atom *w = atom_symbol(&arena, "W");
    Atom *c = atom_symbol(&arena, "C");
    Atom *num = atom_symbol(&arena, "num");
    Atom *z = atom_symbol(&arena, "Z");
    assert(m && w && c && num && z);

    Atom **frontier = malloc(sizeof(*frontier));
    assert(frontier != NULL);
    frontier[0] = z;
    size_t frontier_len = 1u;

    for (unsigned depth = 0; depth < 10u; depth++) {
        Atom **next = malloc(sizeof(*next) * frontier_len * 2u);
        assert(next != NULL);
        for (size_t i = 0; i < frontier_len; i++) {
            Atom *m_term = atom_expr2(&arena, m, frontier[i]);
            Atom *w_term = atom_expr2(&arena, w, frontier[i]);
            Atom *c_term = atom_expr2(&arena, c, frontier[i]);
            assert(m_term && w_term && c_term);
            assert(atom_expr2(&arena, num, m_term));
            assert(atom_expr2(&arena, num, w_term));
            assert(atom_expr2(&arena, num, c_term));
            next[2u * i] = m_term;
            next[2u * i + 1u] = w_term;
        }
        free(frontier);
        frontier = next;
        frontier_len *= 2u;
    }

    Atom *duplicate_a = atom_expr2(&arena, m, z);
    Atom *duplicate_b = atom_expr2(&arena, m, z);
    assert(duplicate_a == duplicate_b);
    assert(hashcons.lookup_count > 6000u);
    assert(hashcons.lookup_probes <= hashcons.lookup_count * 8u);
    assert(hashcons.maximum_lookup_probe <= 64u);

    free(frontier);
    arena_set_hashcons(&arena, NULL);
    g_hashcons = NULL;
    hashcons_free(&hashcons);
    arena_free(&arena);
}

static void test_source_arena_id_memo_contract(void) {
    Arena persistent;
    Arena source;
    Arena other;
    TermUniverse universe;

    arena_init(&persistent);
    arena_init(&source);
    arena_init(&other);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);

    /* A shallow expression has no reusable expression child.  Admission
       must stay on the ordinary structural path without allocating or
       probing the thread-local source memo. */
    Atom *shallow = atom_expr3(
        &source, atom_symbol(&source, "source-memo-shallow"),
        atom_int(&source, 1), atom_int(&source, 2));
    reset_test_counters();
    AtomId shallow_id = term_universe_store_atom_id_from_source_arena(
        &universe, &persistent, &source, shallow);
    assert(shallow_id != CETTA_ATOM_ID_NONE);
    assert(term_universe_atom_id_eq(&universe, shallow_id, shallow));
    assert(test_counter(
               CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_SOURCE_MEMO_LOOKUP) == 0u);
    assert(test_counter(
               CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_SOURCE_MEMO_HIT) == 0u);
    assert(test_counter(
               CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_SOURCE_MEMO_STORE) == 0u);

    Atom *tail = atom_symbol(&source, "source-memo-tail");
    for (uint32_t i = 0; i < 128u; i++)
        tail = atom_expr2(&source, atom_symbol(&source, "source-memo-step"),
                          tail);
    Atom *left = atom_expr2(
        &source, atom_symbol(&source, "source-memo-left"), tail);
    Atom *right = atom_expr2(
        &source, atom_symbol(&source, "source-memo-right"), tail);

    reset_test_counters();
    AtomId left_id = term_universe_store_atom_id_from_source_arena(
        &universe, &persistent, &source, left);
    AtomId right_id = term_universe_store_atom_id_from_source_arena(
        &universe, &persistent, &source, right);
    assert(left_id != CETTA_ATOM_ID_NONE);
    assert(right_id != CETTA_ATOM_ID_NONE);
    assert(term_universe_atom_id_eq(&universe, left_id, left));
    assert(term_universe_atom_id_eq(&universe, right_id, right));

    /* A caller may identify the wrong source arena.  The accelerator must
       decline that atom while the authoritative structural store still works. */
    Atom *foreign = atom_expr2(
        &other, atom_symbol(&other, "source-memo-foreign"),
        atom_int(&other, 7));
    reset_test_counters();
    AtomId foreign_id = term_universe_store_atom_id_from_source_arena(
        &universe, &persistent, &source, foreign);
    assert(foreign_id != CETTA_ATOM_ID_NONE);
    assert(term_universe_atom_id_eq(&universe, foreign_id, foreign));
    assert(test_counter(
               CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_SOURCE_MEMO_LOOKUP) == 0u);
    assert(test_counter(
               CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_SOURCE_MEMO_HIT) == 0u);
    assert(test_counter(
               CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_SOURCE_MEMO_STORE) == 0u);

    /* Arena reset may reuse the same address for a different term.  The reset
       epoch must invalidate every pointer-derived entry before that reuse. */
    ArenaMark reuse_mark = arena_mark(&source);
    Atom *before_reset_child = atom_expr2(
        &source, atom_symbol(&source, "source-memo-child"),
        atom_int(&source, 11));
    Atom *before_reset = atom_expr2(
        &source, atom_symbol(&source, "source-memo-before-reset"),
        before_reset_child);
    AtomId before_reset_id = term_universe_store_atom_id_from_source_arena(
        &universe, &persistent, &source, before_reset);
    assert(before_reset_id != CETTA_ATOM_ID_NONE);
    arena_reset(&source, reuse_mark);
    Atom *after_reset_child = atom_expr2(
        &source, atom_symbol(&source, "source-memo-child"),
        atom_int(&source, 13));
    Atom *after_reset = atom_expr2(
        &source, atom_symbol(&source, "source-memo-after-reset"),
        after_reset_child);
    reset_test_counters();
    AtomId after_reset_id = term_universe_store_atom_id_from_source_arena(
        &universe, &persistent, &source, after_reset);
    assert(after_reset_id != CETTA_ATOM_ID_NONE);
    assert(after_reset_id != before_reset_id);
    assert(term_universe_atom_id_eq(&universe, after_reset_id, after_reset));
    assert(test_counter(
               CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_SOURCE_MEMO_HIT) == 0u);

    /* Reinitializing a TermUniverse at the same address must likewise prevent
       stale AtomIds from the prior universe lifetime from being observed. */
    term_universe_free(&universe);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    assert(term_universe_store_atom_id(
               &universe, &persistent,
               atom_symbol(&source, "source-memo-new-universe-filler")) !=
           CETTA_ATOM_ID_NONE);
    reset_test_counters();
    AtomId reinitialized_id =
        term_universe_store_atom_id_from_source_arena(
            &universe, &persistent, &source, after_reset);
    assert(reinitialized_id != CETTA_ATOM_ID_NONE);
    assert(term_universe_atom_id_eq(
        &universe, reinitialized_id, after_reset));
    assert(test_counter(
               CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_SOURCE_MEMO_HIT) == 0u);

    /* Free ends the arena's incarnation and its owner reopens it.  The
       reopened arena may take back the same identity, but then under a reset
       epoch above every epoch the ended incarnation used, so a free/reopen
       cycle can never meet a memo entry of the incarnation that ended. */
    uint32_t before_free_identity = source.identity;
    uint64_t before_free_epoch = source.reset_epoch;
    arena_free(&source);
    arena_init(&source);
    assert(source.identity != before_free_identity ||
           source.reset_epoch > before_free_epoch + 1u);
    Atom *after_free = atom_expr2(
        &source, atom_symbol(&source, "source-memo-after-free"),
        atom_int(&source, 17));
    reset_test_counters();
    AtomId after_free_id = term_universe_store_atom_id_from_source_arena(
        &universe, &persistent, &source, after_free);
    assert(after_free_id != CETTA_ATOM_ID_NONE);
    assert(term_universe_atom_id_eq(&universe, after_free_id, after_free));
    assert(test_counter(
               CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_SOURCE_MEMO_HIT) == 0u);

    term_universe_free(&universe);
    arena_free(&other);
    arena_free(&source);
    arena_free(&persistent);
}

static void test_shallow_ground_admit_shares_structure_keeps_occurrences(void) {
    Arena persistent;
    Arena scratch;
    TermUniverse universe;
    Space space;
    ArenaMark reuse_mark;

    arena_init(&persistent);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    space_init_with_universe(&space, &universe);
    space.kind = SPACE_KIND_HASH;

    Atom *first = atom_expr3(
        &scratch, atom_symbol(&scratch, "shallow-ground-atom"),
        atom_int(&scratch, 7), atom_int(&scratch, 70));
    Atom *second = atom_expr3(
        &scratch, atom_symbol(&scratch, "shallow-ground-atom"),
        atom_int(&scratch, 7), atom_int(&scratch, 70));
    assert(first && second && first != second);
    assert(space_admit_atom(&space, &persistent, first));
    assert(space_admit_atom(&space, &persistent, second));
    assert(space_length64(&space) == 2u);

    AtomId first_id = space_get_atom_id_at64(&space, 0u);
    AtomId second_id = space_get_atom_id_at64(&space, 1u);
    assert(first_id != CETTA_ATOM_ID_NONE);
    assert(first_id == second_id);
    assert(term_universe_atom_id_eq(&universe, first_id, first));
    assert(term_universe_atom_id_eq(&universe, second_id, second));
    assert(space_get_at64(&space, 0u) != NULL);
    assert(space_get_at64(&space, 1u) != NULL);

    reuse_mark = arena_mark(&scratch);
    Atom *before_reset = atom_expr3(
        &scratch, atom_symbol(&scratch, "shallow-ground-reset"),
        atom_int(&scratch, 1), atom_int(&scratch, 2));
    AtomId before_reset_id = term_universe_store_atom_id_from_source_arena(
        &universe, &persistent, &scratch, before_reset);
    assert(before_reset_id != CETTA_ATOM_ID_NONE);
    arena_reset(&scratch, reuse_mark);
    Atom *after_reset = atom_expr3(
        &scratch, atom_symbol(&scratch, "shallow-ground-reset-other"),
        atom_int(&scratch, 3), atom_int(&scratch, 4));
    AtomId after_reset_id = term_universe_store_atom_id_from_source_arena(
        &universe, &persistent, &scratch, after_reset);
    assert(after_reset_id != CETTA_ATOM_ID_NONE);
    assert(after_reset_id != before_reset_id);
    assert(term_universe_atom_id_eq(&universe, after_reset_id, after_reset));

    space_free(&space);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
}

typedef struct {
    TermUniverse *universe;
    AtomId id;
    pthread_barrier_t *barrier;
    const CettaTermVariableSupport *observed;
    bool ok;
} VariableSupportRaceArg;

static void *variable_support_race_worker(void *opaque) {
    VariableSupportRaceArg *arg = opaque;
    int barrier_status = pthread_barrier_wait(arg->barrier);
    assert(barrier_status == 0 || barrier_status == PTHREAD_BARRIER_SERIAL_THREAD);
    arg->ok = term_universe_variable_support(
        arg->universe, arg->id, &arg->observed);
    return NULL;
}

static void assert_variable_support_ids(
    const CettaTermVariableSupport *support,
    const uint32_t *expected, size_t expected_len) {
    assert(support != NULL);
    assert(support->count == expected_len);
    CettaTermVariableSupportIterator iterator;
    cetta_term_variable_support_iterator_init(&iterator, support);
    uint64_t actual = 0u;
    for (size_t i = 0u; i < expected_len; i++) {
        assert(cetta_term_variable_support_iterator_next(
            &iterator, &actual));
        assert(actual == expected[i]);
    }
    assert(!cetta_term_variable_support_iterator_next(
        &iterator, &actual));
}

static void test_intrinsic_variable_support_contract(void) {
    Arena persistent;
    Arena scratch;
    TermUniverse universe;
    arena_init(&persistent);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);

    SymbolId tuple_sym =
        symbol_intern_cstr(g_symbols, "support-contract-tuple");
    SymbolId var_sym =
        symbol_intern_cstr(g_symbols, "support-contract-var");
    Atom *dense_items[4] = {
        atom_symbol_id(&scratch, tuple_sym),
        atom_var_with_spelling(&scratch, var_sym, var_id_from_base(2u)),
        atom_var_with_spelling(&scratch, var_sym, var_id_from_base(5u)),
        atom_var_with_spelling(&scratch, var_sym, var_id_from_base(2u)),
    };
    Atom *dense_atom = atom_expr(&scratch, dense_items, 4u);
    AtomId dense_id =
        term_universe_store_atom_id(&universe, NULL, dense_atom);
    assert(dense_id != CETTA_ATOM_ID_NONE);
    /* Different qualified variables can share a source slot even when
     * neither frame is live. Two occurrences of one variable stay tied. */
    VarId slot = var_id_from_base(29u);
    AtomId x = tu_intern_var(&universe, var_sym,
        var_epoch_id(slot, (CettaFrameIdentity){17u}));
    AtomId y = tu_intern_var(&universe, var_sym,
        var_epoch_id(slot, (CettaFrameIdentity){29u}));
    assert(x != CETTA_ATOM_ID_NONE && y != CETTA_ATOM_ID_NONE && x != y);
    AtomId tied = tu_expr_from_ids(&universe, (AtomId[]){x, x}, 2u);
    AtomId apart = tu_expr_from_ids(&universe, (AtomId[]){x, y}, 2u);
    assert(tied != CETTA_ATOM_ID_NONE && apart != CETTA_ATOM_ID_NONE);
    assert(!term_universe_needs_frame_slots(&universe, tied));
    assert(term_universe_needs_frame_slots(&universe, apart));
    const CettaTermVariableSupport *dense_support = NULL;
    assert(term_universe_variable_support(
        &universe, dense_id, &dense_support));
    const uint32_t dense_expected[2] = {2u, 5u};
    assert(dense_support->representation ==
           CETTA_TERM_VARIABLE_SUPPORT_DENSE64);
    assert_variable_support_ids(
        dense_support, dense_expected, 2u);

    Atom *sparse_items[3] = {
        atom_symbol_id(&scratch, tuple_sym),
        atom_var_with_spelling(&scratch, var_sym, var_id_from_base(1u)),
        atom_var_with_spelling(&scratch, var_sym, var_id_from_base(1000u)),
    };
    AtomId sparse_id = term_universe_store_atom_id(
        &universe, NULL, atom_expr(&scratch, sparse_items, 3u));
    assert(sparse_id != CETTA_ATOM_ID_NONE);
    const CettaTermVariableSupport *sparse_support = NULL;
    assert(term_universe_variable_support(
        &universe, sparse_id, &sparse_support));
    const uint32_t sparse_expected[2] = {1u, 1000u};
    assert(sparse_support->representation ==
           CETTA_TERM_VARIABLE_SUPPORT_SPARSE64);
    assert_variable_support_ids(
        sparse_support, sparse_expected, 2u);

    AtomId ground_id = term_universe_store_atom_id(
        &universe, NULL, atom_symbol(&scratch, "support-ground"));
    const CettaTermVariableSupport *ground_support = dense_support;
    assert(term_universe_variable_support(
        &universe, ground_id, &ground_support));
    assert(ground_support == NULL);

    Space left_space;
    Space right_space;
    space_init_with_universe(&left_space, &universe);
    space_init_with_universe(&right_space, &universe);
    Atom *canonical_dense =
        term_universe_get_atom(&universe, dense_id);
    assert(canonical_dense != NULL);
    assert(space_admit_atom(&left_space, NULL, canonical_dense));
    assert(space_admit_atom(&right_space, NULL, canonical_dense));
    space_add(&left_space, atom_symbol(&scratch, "left-revision-bump"));
    space_add(&right_space, atom_symbol(&scratch, "right-revision-bump-a"));
    space_add(&right_space, atom_symbol(&scratch, "right-revision-bump-b"));
    assert(space_revision(&left_space) != space_revision(&right_space));
    assert(space_get_atom_id_at(&left_space, 0u) == dense_id);
    assert(space_get_atom_id_at(&right_space, 0u) == dense_id);
    const CettaTermVariableSupport *left_support = NULL;
    const CettaTermVariableSupport *right_support = NULL;
    assert(term_universe_variable_support(
        &universe, space_get_atom_id_at(&left_space, 0u),
        &left_support));
    assert(term_universe_variable_support(
        &universe, space_get_atom_id_at(&right_space, 0u),
        &right_support));
    assert(left_support == dense_support);
    assert(right_support == dense_support);

    assert(term_universe_migrate_store_format(
        &universe, TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1));
    const CettaTermVariableSupport *migrated_support = NULL;
    assert(term_universe_variable_support(
        &universe, dense_id, &migrated_support));
    assert(migrated_support == dense_support);

    Atom *race_items[3] = {
        atom_symbol_id(&scratch, tuple_sym),
        atom_var_with_spelling(&scratch, var_sym, var_id_from_base(17u)),
        atom_var_with_spelling(&scratch, var_sym, var_id_from_base(91u)),
    };
    AtomId race_id = term_universe_store_atom_id(
        &universe, NULL, atom_expr(&scratch, race_items, 3u));
    assert(race_id != CETTA_ATOM_ID_NONE);
    enum { RACE_THREADS = 8 };
    pthread_barrier_t barrier;
    assert(pthread_barrier_init(&barrier, NULL, RACE_THREADS) == 0);
    pthread_t threads[RACE_THREADS];
    VariableSupportRaceArg args[RACE_THREADS] = {0};
    for (size_t i = 0u; i < RACE_THREADS; i++) {
        args[i] = (VariableSupportRaceArg){
            .universe = &universe,
            .id = race_id,
            .barrier = &barrier,
        };
        assert(pthread_create(
            &threads[i], NULL, variable_support_race_worker,
            &args[i]) == 0);
    }
    for (size_t i = 0u; i < RACE_THREADS; i++) {
        assert(pthread_join(threads[i], NULL) == 0);
        assert(args[i].ok);
        assert(args[i].observed != NULL);
        assert(args[i].observed == args[0].observed);
    }
    assert(pthread_barrier_destroy(&barrier) == 0);
    const uint32_t race_expected[2] = {17u, 91u};
    assert_variable_support_ids(
        args[0].observed, race_expected, 2u);

    space_free(&right_space);
    space_free(&left_space);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
}

static void handle_id_test_retain(void *owner) {
    ++*(unsigned *)owner;
}

static void handle_id_test_release(void *owner) {
    assert(*(unsigned *)owner > 0);
    --*(unsigned *)owner;
}

static void test_native_handle_id_retention(void) {
    Arena source, persistent, result;
    TermUniverse universe;
    unsigned holders = 0;
    arena_init_detached(&source);
    arena_init_detached(&persistent);
    arena_init_detached(&result);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    Atom *identifier = atom_native_handle_identifier(
        &source, 17, &holders, handle_id_test_retain, handle_id_test_release);
    Atom *handle = atom_expr3(&source, atom_symbol(&source, "NativeHandle"),
                             atom_string(&source, "test.resource"), identifier);
    assert(holders == 1);
    assert(!term_universe_atom_is_stable(identifier));
    assert(!term_universe_atom_is_stable(handle));
    assert(term_universe_atom_is_stable(atom_int(&source, 17)));
    assert(tu_intern_int(&universe, 17) != CETTA_ATOM_ID_NONE);
    assert(term_universe_lookup_atom_id(&universe, identifier) == CETTA_ATOM_ID_NONE);
    assert(term_universe_lookup_atom_id(&universe, handle) == CETTA_ATOM_ID_NONE);
    AtomId id = term_universe_store_atom_id(&universe, &persistent, handle);
    assert(id != CETTA_ATOM_ID_NONE && holders > 1);
    arena_free(&source);
    Atom *copy = term_universe_copy_atom(&universe, &result, id);
    assert(copy && copy->expr.elems[2]->ground.ival == 17);
    term_universe_free(&universe);
    arena_free(&persistent);
    assert(holders == 1);
    assert(atom_int_copy(&result, copy->expr.elems[2]));
    arena_free(&result);
    assert(holders == 0);
}

static void test_deep_term_universe_copy(void) {
    Arena persistent, result;
    TermUniverse universe;
    arena_init_detached(&persistent);
    arena_init_detached(&result);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    SymbolId name = symbol_intern_cstr(g_symbols, "deep-copy-variable");
    VarId variable = var_id_from_base(42u);
    AtomId leaf = tu_intern_var(&universe, name, variable);
    AtomId root = leaf;
    const size_t depth = 50000u;
    for (size_t i = 0; i < depth; ++i) {
        AtomId children[2] = {root, root};
        root = tu_expr_from_ids(&universe, children, 2u);
        assert(root != CETTA_ATOM_ID_NONE);
    }
    CettaFrameIdentity epoch = {99u};
    Atom *plain = term_universe_copy_atom(&universe, &result, root);
    Atom *fresh = term_universe_copy_atom_epoch(
        &universe, &result, root, epoch);
    assert(plain && fresh && plain != fresh);
    for (size_t i = 0; i < depth; ++i) {
        assert(plain->kind == ATOM_EXPR && plain->expr.len == 2u);
        assert(fresh->kind == ATOM_EXPR && fresh->expr.len == 2u);
        assert(plain->expr.elems[0] == plain->expr.elems[1]);
        assert(fresh->expr.elems[0] == fresh->expr.elems[1]);
        plain = plain->expr.elems[0];
        fresh = fresh->expr.elems[0];
    }
    assert(plain->kind == ATOM_VAR && fresh->kind == ATOM_VAR);
    assert(var_id_eq(plain->var_id, tu_var_id(&universe, leaf)));
    assert(var_id_eq(fresh->var_id, var_epoch_id(plain->var_id, epoch)));
    assert(var_id_eq(tu_var_id(&universe, leaf), plain->var_id));
    assert(term_universe_copy_atom(&universe, &result, CETTA_ATOM_ID_NONE) == NULL);
    term_universe_free(&universe);
    arena_free(&result);
    arena_free(&persistent);
}

/* A term comes back from the store however deeply it is nested, and a part
 * that two places share comes back once. */
static void test_deep_copies(void) {
    enum { DEPTH = 200000 };
    Arena source, persistent, result;
    TermUniverse universe;
    arena_init_detached(&source);
    arena_init_detached(&persistent);
    arena_init_detached(&result);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    Atom *head = atom_symbol(&source, "f"), *variable = atom_var(&source, "x");
    Atom *term = variable;
    for (unsigned level = 0u; level < DEPTH; level++)
        term = atom_expr3(&source, head, term, term);
    AtomId id = term_universe_store_atom_id(&universe, &persistent, term);
    assert(id != CETTA_ATOM_ID_NONE);
    const CettaFrameIdentity frame = {23u};
    Atom *copies[] = {
        term_universe_copy_atom(&universe, &result, id),
        term_universe_copy_atom_epoch(&universe, &result, id, frame),
    };
    for (unsigned renamed = 0u; renamed < 2u; renamed++) {
        Atom *at = copies[renamed];
        for (unsigned level = 0u; level < DEPTH; level++) {
            assert(at && at->kind == ATOM_EXPR && at->expr.len == 3u);
            assert(atom_is_symbol(at->expr.elems[0], "f"));
            assert(at->expr.elems[1] == at->expr.elems[2]);
            at = at->expr.elems[1];
        }
        assert(at->kind == ATOM_VAR);
        assert(var_id_eq(at->var_id, renamed ? var_epoch_id(variable->var_id, frame)
                                             : variable->var_id));
    }
    term_universe_free(&universe);
    arena_free(&result);
    arena_free(&persistent);
    arena_free(&source);
}

/* Immutable callable tags retain their public role through both term-store
 * formats. Authored head spellings have no such role. */
static void test_callable_value_store_contract(void) {
    Arena source, persistent, copy;
    TermUniverse universe;
    arena_init(&source);
    arena_init(&persistent);
    arena_init(&copy);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    Atom *body = atom_symbol(&source, "body");
    Atom *domain = atom_expr2(&source,
        atom_internal_tag(&source, CETTA_INTERNAL_TAG_PETTA_CALLABLE_IDENTITY),
        atom_int(&source, 71));
    Atom *capture_items[] = {atom_int(&source, 3)};
    Atom *captures = atom_expr(&source, capture_items, 1u);
    Atom *values[] = {
        atom_expr3(&source, atom_symbol(&source, "Lam"), domain, body),
        atom_expr3(&source,
            atom_internal_tag(&source, CETTA_INTERNAL_TAG_PETTA_NULLARY_CALLABLE),
            atom_int(&source, 72), body),
        atom_expr3(&source, atom_internal_tag(&source, CETTA_INTERNAL_TAG_PETTA_PARTIAL),
            atom_symbol(&source, "fn"), captures),
        atom_expr3(&source, atom_symbol(&source, "partial"),
            atom_symbol(&source, "fn"), captures),
        atom_expr3(&source, atom_symbol(&source, "Lam"),
            atom_expr2(&source, atom_symbol(&source, "PeTTa.CallableV1"),
                       atom_int(&source, 71)), body),
    };
    PeTTaValueRepresentation expected[] = {
        PETTA_VALUE_REGISTERED_CALLABLE, PETTA_VALUE_REGISTERED_CALLABLE,
        PETTA_VALUE_COMPOUND, PETTA_VALUE_ORDINARY, PETTA_VALUE_ORDINARY,
    };
    for (size_t i = 0u; i < sizeof(values) / sizeof(values[0]); i++) {
        AtomId id = term_universe_store_atom_id(&universe, NULL, values[i]);
        assert(id != CETTA_ATOM_ID_NONE);
        assert(atom_petta_value_representation(values[i]) == expected[i]);
        assert(tu_petta_value_representation(&universe, id) == expected[i]);
        Atom *retained = term_universe_copy_atom(&universe, &copy, id);
        assert(retained && atom_eq(retained, values[i]));
        assert(atom_petta_value_representation(retained) == expected[i]);
        assert(term_universe_migrate_store_format(
            &universe, TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1));
        assert(tu_petta_value_representation(&universe, id) == expected[i]);
        assert(term_universe_migrate_store_format(
            &universe, TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1));
        assert(tu_petta_value_representation(&universe, id) == expected[i]);
        for (size_t j = 0u; j < sizeof(values) / sizeof(values[0]); j++) {
            Bindings bindings;
            bindings_init(&bindings);
            CETTA_FRAME_IDENTITY_SCOPE(scope);
            CettaFrameIdentity epoch = CETTA_FRAME_IDENTITY_NONE;
            assert(cetta_frame_identity_scope_try(&scope, &epoch));
            assert(match_atoms_atom_id_epoch(values[j], &universe, id,
                                             &bindings, &copy, epoch) == (i == j));
            bindings_free(&bindings);
        }
    }
    assert(!atom_petta_decomposition_compatible(values[2], values[3]));
    assert(!atom_petta_decomposition_compatible(values[0], values[4]));
    term_universe_free(&universe);
    arena_free(&copy);
    arena_free(&persistent);
    arena_free(&source);
}

static void test_batched_integer_identity(void) {
    Arena persistent, scratch;
    TermUniverse universe;
    arena_init(&persistent);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    AtomId existing = tu_intern_int(&universe, 42);
    int64_t values[1100];
    AtomId ids[1100];
    for (size_t i = 0u; i < 1100u; i++)
        values[i] = (int64_t)(i % 550u) * INT64_C(0x100000003) - 700;
    values[17] = values[817] = 42;
    values[31] = INT64_MIN;
    values[32] = INT64_MAX;
    assert(tu_intern_ints(&universe, values, 1100u, ids));
    assert(ids[17] == existing && ids[817] == existing);
    for (size_t i = 0u; i < 1100u; i++) {
        assert(ids[i] != CETTA_ATOM_ID_NONE);
        assert(tu_int(&universe, ids[i]) == values[i]);
        assert(term_universe_store_atom_id(
            &universe, NULL, atom_int(&scratch, values[i])) == ids[i]);
        assert(term_universe_decoded_atom_at(&universe, ids[i]) == NULL);
    }
    assert(ids[31] != ids[32]);
    assert(ids[1] == ids[551]);
    int64_t dense_values[1024];
    AtomId dense_ids[1024];
    for (size_t i = 0u; i < 1024u; i++)
        dense_values[i] = (int64_t)i - 512;
    assert(tu_intern_ints(&universe, dense_values, 1024u, dense_ids));
    assert(term_universe_migrate_store_format(&universe,
        TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1));
    for (size_t i = 0u; i < 1024u; i++) {
        assert(tu_intern_int(&universe, dense_values[i]) == dense_ids[i]);
        assert(term_universe_lookup_atom_id(&universe,
            atom_int(&scratch, dense_values[i])) == dense_ids[i]);
    }
    for (size_t i = 0u; i < 1100u; i++)
        assert(tu_intern_int(&universe, values[i]) == ids[i]);
    assert(term_universe_lookup_atom_id(&universe,
        atom_int(&scratch, INT64_MIN + 1)) == CETTA_ATOM_ID_NONE);
    assert(tu_intern_ints(&universe, NULL, 0u, NULL));
    term_universe_set_persistent_arena(&universe, NULL);
    assert(universe.integer_slots == NULL && universe.integer_used == 0u);
    term_universe_set_persistent_arena(&universe, &persistent);
    AtomId reset_id = tu_intern_int(&universe, INT64_MAX);
    assert(reset_id != CETTA_ATOM_ID_NONE && tu_int(&universe, reset_id) == INT64_MAX);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
}

static void test_compact_hashcons_identity_across_growth(void) {
    HashConsTable table;
    Arena owner;
    hashcons_init_compact(&table);
    arena_init_detached(&owner);
    arena_set_hashcons(&owner, &table);
    Atom *values[512];
    Atom *head = atom_symbol(&owner, "compact-owner-value");
    uint32_t initial = table.size;
    for (size_t i = 0u; i < 512u; i++)
        values[i] = atom_expr2(&owner, head,
            hashcons_get(&table, atom_int(&owner, (int64_t)i + 1000000)));
    assert(table.size > initial);
    for (size_t i = 0u; i < 512u; i++) {
        Atom *again = atom_expr2(&owner,
            atom_symbol(&owner, "compact-owner-value"),
            hashcons_get(&table, atom_int(&owner, (int64_t)i + 1000000)));
        assert(again == values[i]);
        if (i > 0u)
            assert(!atom_eq(again, values[i - 1u]));
    }
    Atom *left = atom_var_with_id(&owner, "same-name", var_id_from_base(991u));
    Atom *right = atom_var_with_id(&owner, "same-name", var_id_from_base(992u));
    assert(!atom_eq(left, right));
    arena_free(&owner);
    hashcons_free(&table);
}

static void test_batched_expression_identity(void) {
    for (unsigned wide = 0u; wide < 2u; wide++) {
        Arena arenas[2];
        TermUniverse universes[2];
        AtomId children[2][81][3], results[2][81];
        bool present[81];
        SymbolId head = symbol_intern_cstr(g_symbols, "batch-expression");
        for (size_t side = 0u; side < 2u; side++) {
            arena_init(&arenas[side]);
            assert(term_universe_init_with_store_format(&universes[side], wide
                ? TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1
                : TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1));
            term_universe_set_persistent_arena(&universes[side], &arenas[side]);
            AtomId head_id = tu_intern_symbol(&universes[side], head);
            AtomId variable = tu_intern_var(&universes[side], head, var_id_from_base(42u));
            for (size_t atom_index = 0u; atom_index < 81u; atom_index++) {
                children[side][atom_index][0] = head_id;
                children[side][atom_index][1] = tu_intern_int(&universes[side], atom_index % 39u);
                children[side][atom_index][2] = atom_index % 7u ? head_id : variable;
                present[atom_index] = atom_index != 31u && atom_index != 47u;
            }
            children[side][31][0] = CETTA_ATOM_ID_NONE;
            children[side][47][0] = CETTA_ATOM_ID_NONE;
        }
        assert(tu_exprs_from_ids(&universes[0], children[0][0], 81u, 3u,
                                 present, results[0]));
        for (size_t atom_index = 0u; atom_index < 81u; atom_index++) {
            results[1][atom_index] = present[atom_index]
                ? tu_expr_from_ids(&universes[1], children[1][atom_index], 3u)
                : CETTA_ATOM_ID_NONE;
            assert(results[0][atom_index] == results[1][atom_index]);
            if (!present[atom_index])
                continue;
            assert(tu_has_vars(&universes[0], results[0][atom_index]) == (atom_index % 7u == 0u));
            assert(tu_head_sym(&universes[0], results[0][atom_index]) == head);
            for (size_t col = 0u; col < 3u; col++)
                assert(tu_child(&universes[0], results[0][atom_index], col) ==
                       children[0][atom_index][col]);
        }
        assert(results[0][1] == results[0][40]);
        assert(universes[0].len == universes[1].len);
        assert(term_universe_migrate_store_format(&universes[0], wide
            ? TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1
            : TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1));
        AtomId rerun[81];
        assert(tu_exprs_from_ids(&universes[0], children[0][0], 81u, 3u,
                                 present, rerun));
        assert(memcmp(results[0], rerun, sizeof(rerun)) == 0);
        assert(tu_exprs_from_ids(&universes[0], NULL, 0u, 3u, NULL, NULL));
        AtomId empty[3];
        assert(tu_exprs_from_ids(&universes[0], NULL, 3u, 0u, NULL, empty));
        assert(empty[0] == empty[1] && empty[1] == empty[2]);
        /* Invalid coordinates stop admission at that occurrence. Later atoms
         * must not become published identities, even in a prepared window. */
        AtomId bad[3][3] = {
            {children[0][0][0], tu_intern_int(&universes[0], 999), children[0][0][0]},
            {children[0][0][0], CETTA_ATOM_ID_NONE, children[0][0][0]},
            {children[0][0][0], tu_intern_int(&universes[0], 1000), children[0][0][0]}};
        AtomId prefix[3];
        size_t before = universes[0].len;
        assert(!tu_exprs_from_ids(&universes[0], bad[0], 3u, 3u, NULL, prefix));
        assert(prefix[0] != CETTA_ATOM_ID_NONE);
        assert(prefix[1] == CETTA_ATOM_ID_NONE && prefix[2] == CETTA_ATOM_ID_NONE);
        assert(universes[0].len == before + 1u);
        assert(tu_expr_from_ids(&universes[0], bad[0], 3u) == prefix[0]);
        for (size_t side = 0u; side < 2u; side++) {
            term_universe_free(&universes[side]);
            arena_free(&arenas[side]);
        }
    }
}

/* A reader may publish a new record before deciding to keep a symbol.
 * The copy must observe later children and the original symbol even if
 * the complete record pool has moved. */
typedef struct {
    TermUniverse *universe;
    SymbolId name;
    unsigned reads;
} GrowingReader;

static Atom *grow_during_symbol_read(void *context, SymbolId id) {
    GrowingReader *reader = context;
    assert(id == reader->name);
    reader->reads++;
    TermUniverse *u = reader->universe;
    size_t before = u->blob_cap;
    char *bytes = malloc(before);
    assert(before && bytes);
    memset(bytes, 'w', before);
    AtomId published = tu_intern_string_n(u, bytes, before);
    free(bytes);
    assert(published != CETTA_ATOM_ID_NONE && u->blob_cap > before);
    return NULL;
}

static void test_copy_across_record_growth(void) {
    for (unsigned wide = 0u; wide < 2u; ++wide) {
        Arena output, persistent;
        TermUniverse u;
        arena_init_detached(&output);
        arena_init_detached(&persistent);
        term_universe_init(&u);
        term_universe_set_persistent_arena(&u, &persistent);
        if (wide)
            assert(term_universe_migrate_store_format(
                &u, TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1));
        GrowingReader reader = {&u, symbol_intern_cstr(g_symbols, "grow-on-read"), 0u};
        AtomId word = tu_intern_symbol(&u, reader.name);
        AtomId children[] = {word, tu_intern_int(&u, INT64_MIN), tu_intern_float(&u, -0.5),
                             tu_intern_bool(&u, true), tu_intern_bool(&u, false), word};
        AtomId id = tu_expr_from_ids(&u, children, 6u);
        assert(id != CETTA_ATOM_ID_NONE);
        Atom *copy = term_universe_copy_atom_read_symbols(
            &u, &output, id, grow_during_symbol_read, &reader);
        assert(reader.reads == 1u && copy && copy->kind == ATOM_EXPR &&
               copy->expr.len == 6u);
        Atom **items = copy->expr.elems;
        assert(items[0] == items[5] && atom_is_symbol_id(items[0], reader.name));
        assert(atom_eq(items[1], atom_int(&output, INT64_MIN)));
        assert(atom_eq(items[2], atom_float(&output, -0.5)));
        assert(atom_eq(items[3], atom_bool(&output, true)));
        assert(atom_eq(items[4], atom_bool(&output, false)));
        term_universe_free(&u);
        arena_free(&output);
        arena_free(&persistent);
    }
}

static Atom *read_test_symbol(void *context, SymbolId symbol) {
    return registry_lookup_id(context, symbol);
}

static void test_copy_reads_symbols_once_with_owned_values(void) {
    for (unsigned own_symbols = 0u; own_symbols < 2u; own_symbols++) {
        Arena persistent, source, output;
        TermUniverse universe;
        Registry names;
        Space module;
        arena_init(&persistent);
        arena_init(&source);
        arena_init(&output);
        arena_set_own_symbols(&output, own_symbols);
        ArenaMark origin = arena_mark(&source);
        term_universe_init(&universe);
        term_universe_set_persistent_arena(&universe, &persistent);
        space_init_with_universe(&module, &universe);
        registry_init(&names);
        Atom *word = atom_symbol(&source, "read-token");
        Atom *later = atom_symbol(&source, "read-later");
        Atom *value = atom_expr2(&source, atom_symbol(&source, "pair"), later);
        registry_bind_id(&names, atom_symbol_current_id(word), value);
        registry_bind_id(&names, atom_symbol_current_id(later), atom_int(&source, 99));
        Atom *form = atom_expr3(&source, atom_symbol(&source, "form"), word, word);
        AtomId id = term_universe_store_atom_id(&universe, NULL, form);
        assert(id != CETTA_ATOM_ID_NONE && tu_hdr(&universe, id));
        Atom *read = term_universe_copy_atom_read_symbols(
            &universe, &output, id, read_test_symbol, &names);
        assert(read && read->expr.elems[1] == read->expr.elems[2]);
        assert(atom_eq(read->expr.elems[1], value));
        assert(!atom_eq(read->expr.elems[1]->expr.elems[1], atom_int(&output, 99)));
        assert(arena_owns_atom(&output, read->expr.elems[1]));
        Atom *copied_leaf = read->expr.elems[1]->expr.elems[1];
        if (own_symbols)
            assert(arena_owns_atom(&output, copied_leaf));
        else
            assert(copied_leaf == atom_symbol_canonical(atom_symbol_current_id(later)));
        assert(atom_eq(term_universe_get_atom(&universe, id)->expr.elems[1], word));
        assert(atom_eq(term_universe_copy_atom_read_symbols(
                           &universe, &output, id, NULL, NULL), form));

        Atom *variable = atom_var_with_name_key(&source, word, var_id_from_base(17u));
        AtomId variable_id = term_universe_store_atom_id(&universe, NULL, variable);
        Atom *read_variable = term_universe_copy_atom_read_symbols(
            &universe, &output, variable_id, read_test_symbol, &names);
        assert(read_variable && read_variable->kind == ATOM_VAR);
        assert(atom_eq(read_variable->name_key, word));

        Atom *opaque = atom_expr3(&source, atom_symbol(&source, "form"),
                                  atom_space(&source, &module), word);
        AtomId opaque_id = term_universe_store_atom_id(&universe, NULL, opaque);
        assert(opaque_id != CETTA_ATOM_ID_NONE && !tu_hdr(&universe, opaque_id));
        Atom *read_opaque = term_universe_copy_atom_read_symbols(
            &universe, &output, opaque_id, read_test_symbol, &names);
        assert(read_opaque && read_opaque->expr.elems[1]->ground.ptr == &module);
        assert(atom_eq(read_opaque->expr.elems[2], value));
        registry_free(&names);
        arena_reset(&source, origin);
        Atom *expected = atom_expr2(&output, atom_symbol(&output, "pair"),
                                    atom_symbol(&output, "read-later"));
        assert(atom_eq(read->expr.elems[1], expected));
        assert(atom_eq(read_opaque->expr.elems[2], expected));
        space_free(&module);
        term_universe_free(&universe);
        arena_free(&output);
        arena_free(&source);
        arena_free(&persistent);
    }
}

/* A stored variable record spells its activation's epoch, so the universe
 * holds that epoch live for as long as the record: one hold per record,
 * however often the variable is interned again. */
static void test_variable_record_holds_epoch_once(void) {
    Arena persistent;
    TermUniverse universe;
    arena_init(&persistent);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    SymbolId spelling = symbol_intern_cstr(g_symbols, "held");
    AtomId name = tu_intern_symbol(&universe, spelling);
    assert(name != CETTA_ATOM_ID_NONE);
    CettaFrameIdentity epoch = CETTA_FRAME_IDENTITY_NONE;
    {
        CETTA_FRAME_IDENTITY_SCOPE(scope);
        assert(cetta_frame_identity_scope_try(&scope, &epoch));
        VarId x = var_epoch_id(var_id_from_base(41u), epoch), y = var_epoch_id(var_id_from_base(43u), epoch);
        AtomId first = tu_intern_var(&universe, spelling, x);
        assert(first != CETTA_ATOM_ID_NONE);
        for (int i = 0; i < 1000; i++)
            assert(tu_intern_var(&universe, spelling, x) == first);
        assert(universe.frame_identities.len == 1u);
        /* Another variable of the same activation is another record. */
        AtomId second = tu_intern_var(&universe, spelling, y);
        assert(second != CETTA_ATOM_ID_NONE && second != first);
        assert(tu_intern_var(&universe, spelling, y) == second);
        assert(universe.frame_identities.len == 2u);
        AtomId named = tu_intern_named_var(&universe, name, x);
        assert(named != CETTA_ATOM_ID_NONE && named != first);
        for (int i = 0; i < 1000; i++)
            assert(tu_intern_named_var(&universe, name, x) == named);
        assert(universe.frame_identities.len == 3u);
    }
    /* The activation's own hold is gone; the records keep the epoch live. */
    assert(cetta_frame_identity_retain(epoch));
    cetta_frame_identity_release(epoch);
    /* A variable whose activation has ended is stored without a hold. */
    CettaFrameIdentity ended = CETTA_FRAME_IDENTITY_NONE;
    {
        CETTA_FRAME_IDENTITY_SCOPE(scope);
        assert(cetta_frame_identity_scope_try(&scope, &ended));
    }
    assert(tu_intern_var(&universe, spelling, var_epoch_id(var_id_from_base(47u), ended)) !=
           CETTA_ATOM_ID_NONE);
    assert(universe.frame_identities.len == 3u);
    term_universe_free(&universe);
    /* Freeing the records returns every hold: the incarnation is over. */
    assert(!cetta_frame_identity_retain(epoch));
    arena_free(&persistent);
}

/* A universe record's hash32 is its atom's structural hash, a computed zero
 * spelled alike: a leaf and an expression whose hashes fold to zero, a
 * string, floats (a NaN, the two zeros, floats whose low halves agree),
 * integers whose low halves agree and nested expressions are each found
 * again by their atoms, and a view of a record, which takes the record's
 * hash as its own, hashes as the atom.  A number's hash reads both halves
 * of its bits, so numbers whose low halves agree hash apart. */
static uint32_t test_integer_hashing_to(uint32_t target) {
    /* An integer below 2^32 hashes as ((prefix ^ low32) * 33) ^ 0; 33's
     * inverse modulo 2^32 undoes the last step. */
    uint32_t h = 5381u;
    h = (h * 33u) ^ (uint32_t)ATOM_GROUNDED;
    h = (h * 33u) ^ (uint32_t)GV_INT;
    return (h * 33u) ^ (target * UINT32_C(0x3e0f83e1));
}

/* The inverse of the finish an expression's hash takes after its fold. */
static uint32_t hash_unfinish(uint32_t h) {
    h ^= h >> 16;
    h *= 0x7ed1b41du;
    h ^= (h >> 13) ^ (h >> 26);
    h *= 0xa5cb9243u;
    h ^= h >> 16;
    return h;
}

static void test_record_hash_is_atom_hash(void) {
    Arena arena, persistent;
    arena_init(&arena);
    arena_init(&persistent);
    TermUniverse universe;
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    Atom *zero = atom_int(&arena, (int64_t)test_integer_hashing_to(0u));
    Atom *f = atom_symbol(&arena, "f");
    Atom *probe = atom_expr2(&arena, f, atom_int(&arena, 7));
    uint32_t x = hash_unfinish(atom_hash(probe)) ^
        atom_hash(probe->expr.elems[1]);
    Atom *zero_expr = atom_expr2(
        &arena, f, atom_int(&arena, (int64_t)test_integer_hashing_to(x)));
    assert(atom_hash(zero) == ATOM_HASH_ZERO_SPELLING);
    assert(atom_hash(zero_expr) == ATOM_HASH_ZERO_SPELLING);
    Atom *atoms[] = {
        zero, zero_expr,
        atom_expr2(&arena, atom_symbol(&arena, "g"), zero_expr),
        atom_string(&arena, "a message"),
        atom_float(&arena, 1.5), atom_float(&arena, 0.5),
        atom_float(&arena, 0.0), atom_float(&arena, -0.0),
        atom_float(&arena, NAN), atom_float(&arena, 1e-300),
        atom_expr2(&arena, f, atom_float(&arena, 1.5)),
        atom_expr2(&arena, atom_symbol(&arena, "g"),
                   atom_expr2(&arena, f, atom_float(&arena, -0.0))),
        atom_float(&arena, 1.0), atom_float(&arena, 2.0),
        atom_float(&arena, 3.0),
        atom_int(&arena, 1), atom_int(&arena, (int64_t)1 + ((int64_t)1 << 32)),
        atom_int(&arena, -1), atom_int(&arena, (int64_t)UINT32_MAX),
        atom_int(&arena, INT64_MIN), atom_int(&arena, INT64_MAX),
    };
    enum { RECORDS = sizeof(atoms) / sizeof(atoms[0]) };
    AtomId ids[RECORDS];
    for (size_t i = 0u; i < RECORDS; i++) {
        AtomId id = term_universe_store_atom_id(&universe, NULL, atoms[i]);
        assert(id != CETTA_ATOM_ID_NONE);
        assert(tu_hash32(&universe, id) == atom_hash(atoms[i]));
        assert(term_universe_lookup_atom_id(&universe, atoms[i]) == id);
        Atom *view = term_universe_view_atom(&universe, &arena, id);
        assert(view && atom_hash(view) == atom_hash(atoms[i]));
        ids[i] = id;
    }
    /* 1.0, 2.0 and 3.0 share their low halves (zero), as do 1 and
     * 1 + 2^32, and -1 and 2^32 - 1: their records hash apart. */
    const size_t apart[][2] = {
        {RECORDS - 9u, RECORDS - 8u}, {RECORDS - 9u, RECORDS - 7u},
        {RECORDS - 8u, RECORDS - 7u}, {RECORDS - 6u, RECORDS - 5u},
        {RECORDS - 4u, RECORDS - 3u},
    };
    for (size_t i = 0u; i < sizeof(apart) / sizeof(apart[0]); i++)
        assert(tu_hash32(&universe, ids[apart[i][0]]) !=
               tu_hash32(&universe, ids[apart[i][1]]));
    term_universe_free(&universe);
    arena_free(&persistent);
    arena_free(&arena);
}

static void test_readonly_lookup_coordinates(void) {
    Arena source, persistent;
    TermUniverse universe;
    arena_init_detached(&source);
    arena_init_detached(&persistent);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    Atom *head = atom_symbol(&source, "lookup-coordinate");
    AtomId head_id = tu_intern_symbol(&universe, atom_symbol_current_id(head));
    Atom *value = atom_int(&source, 23);
    AtomId value_id = tu_intern_int(&universe, 23);
    const unsigned depths[] = {0u, 1u, 2u, 3u, 64u, 96u};
    unsigned depth = 0u;
    for (size_t index = 0u; index < sizeof(depths) / sizeof(*depths); index++) {
        while (depth < depths[index]) {
            AtomId children[] = {head_id, value_id};
            value_id = tu_expr_from_ids(&universe, children, 2u);
            value = atom_expr2(&source, head, value);
            depth++;
        }
        size_t before = universe.len;
        assert(value_id != CETTA_ATOM_ID_NONE);
        assert(term_universe_lookup_atom_id(&universe, value) == value_id);
        assert(universe.len == before);
    }
    Atom *wide_children[32];
    AtomId wide_ids[32];
    for (unsigned index = 0u; index < 32u; index++) {
        wide_children[index] = value;
        wide_ids[index] = value_id;
    }
    AtomId wide_id = tu_expr_from_ids(&universe, wide_ids, 32u);
    Atom *wide = atom_expr(&source, wide_children, 32u);
    AtomId empty_id = tu_expr_from_ids(&universe, NULL, 0u);
    size_t before = universe.len;
    assert(term_universe_lookup_atom_id(&universe, wide) == wide_id);
    assert(term_universe_lookup_atom_id(&universe,
        atom_expr(&source, NULL, 0u)) == empty_id);
    assert(term_universe_lookup_atom_id(&universe, head) == head_id);
    Atom *missing = atom_symbol(&source, "lookup-missing-coordinate");
    assert(term_universe_lookup_atom_id(&universe, missing) == CETTA_ATOM_ID_NONE);
    assert(term_universe_lookup_atom_id(&universe,
        atom_expr2(&source, head, missing)) == CETTA_ATOM_ID_NONE);
    assert(universe.len == before);
    term_universe_free(&universe);
    arena_free(&persistent);
    arena_free(&source);
}

/* A random term over symbols, integers, spelled and named variables, and
 * expressions headed by a symbol, an integer or a variable. */
static Atom *alpha_key_random_term(Arena *arena, uint64_t *state,
                                   uint32_t depth) {
    *state = *state * 6364136223846793005ull + 1442695040888963407ull;
    uint32_t pick = (uint32_t)(*state >> 33);
    static const char *const names[] = {"a", "b", "c"};
    static const char *const spellings[] = {"x", "y", "z"};
    if (depth == 0u || pick % 5u < 2u) {
        switch (pick % 7u) {
        case 0u:
        case 1u:
            return atom_symbol(arena, names[(pick >> 3) % 3u]);
        case 2u:
            return atom_int(arena, (int64_t)((pick >> 3) % 4u));
        case 3u: {
            Atom *key = atom_expr2(arena, atom_symbol(arena, "k"),
                                   atom_int(arena, (int64_t)((pick >> 3) % 2u)));
            return atom_var_with_name_key(
                arena, key, var_id_from_base(10u + (pick >> 3) % 2u));
        }
        default:
            return atom_var_with_spelling(
                arena, symbol_intern_cstr(g_symbols,
                                          spellings[(pick >> 3) % 3u]),
                var_id_from_base(1u + (pick >> 5) % 4u));
        }
    }
    uint32_t arity = 1u + (pick >> 3) % 4u;
    Atom *elems[5];
    for (uint32_t index = 0u; index < arity; index++)
        elems[index] = alpha_key_random_term(arena, state, depth - 1u);
    return atom_expr(arena, elems, arity);
}

/* An open record's alpha key read from the record is the key the decoded
 * atom's canonical copy stores; alpha-variants share it, other terms do
 * not; a term with more variables than a record walk renames declines. */
static void test_alpha_key_id_law(void) {
    Arena persistent;
    Arena scratch;
    TermUniverse universe;
    arena_init(&persistent);
    arena_init_detached(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);

    uint64_t state = 20261029u;
    uint32_t open = 0u;
    for (uint32_t trial = 0u; trial < 2000u; trial++) {
        Atom *term = alpha_key_random_term(&scratch, &state, 4u);
        AtomId id = term_universe_store_atom_id(&universe, &scratch, term);
        assert(id != CETTA_ATOM_ID_NONE);
        AtomId key = term_universe_alpha_key_id(&universe, id);
        Atom *decoded = term_universe_get_atom(&universe, id);
        assert(decoded);
        Atom *canonical =
            term_universe_alpha_canonicalize_atom(&scratch, decoded);
        AtomId expected =
            term_universe_store_atom_id(&universe, &scratch, canonical);
        assert(expected != CETTA_ATOM_ID_NONE);
        assert(key == expected);
        open += atom_has_vars(term) ? 1u : 0u;
    }
    assert(open > 500u);

    /* A term's alpha key stored directly is its canonical copy, stored. */
    state = 20261031u;
    for (uint32_t trial = 0u; trial < 1000u; trial++) {
        Atom *term = alpha_key_random_term(&scratch, &state, 4u);
        AtomId direct = term_universe_store_alpha_key(&universe, term);
        Atom *canonical =
            term_universe_alpha_canonicalize_atom(&scratch, term);
        assert(direct != CETTA_ATOM_ID_NONE);
        assert(direct == term_universe_store_atom_id(&universe, &scratch,
                                                     canonical));
    }

    /* Unstored terms' keys are looked up as their canonical copies are,
     * missing before their keys are stored and found after. */
    state = 20261030u;
    for (uint32_t trial = 0u; trial < 1000u; trial++) {
        Atom *term = alpha_key_random_term(&scratch, &state, 4u);
        bool declined = true;
        AtomId found = term_universe_alpha_key_lookup(&universe, term,
                                                      &declined);
        Atom *canonical =
            term_universe_alpha_canonicalize_atom(&scratch, term);
        assert(!declined);
        assert(found == term_universe_lookup_atom_id(&universe, canonical));
        AtomId stored = term_universe_store_atom_id(&universe, &scratch,
                                                    canonical);
        assert(stored != CETTA_ATOM_ID_NONE);
        assert(term_universe_alpha_key_lookup(&universe, term, &declined) ==
               stored);
        assert(!declined);
    }

    Atom *f = atom_symbol(&scratch, "f");
    Atom *x = atom_var_with_spelling(
        &scratch, symbol_intern_cstr(g_symbols, "x"), var_id_from_base(1u));
    Atom *y = atom_var_with_spelling(
        &scratch, symbol_intern_cstr(g_symbols, "y"), var_id_from_base(2u));
    Atom *u = atom_var_with_spelling(
        &scratch, symbol_intern_cstr(g_symbols, "u"), var_id_from_base(7u));
    AtomId xy = term_universe_store_atom_id(
        &universe, &scratch, atom_expr3(&scratch, f, x, y));
    AtomId ux = term_universe_store_atom_id(
        &universe, &scratch, atom_expr3(&scratch, f, u, x));
    AtomId xx = term_universe_store_atom_id(
        &universe, &scratch, atom_expr3(&scratch, f, x, x));
    assert(xy != ux);
    assert(term_universe_alpha_key_id(&universe, xy) ==
           term_universe_alpha_key_id(&universe, ux));
    assert(term_universe_alpha_key_id(&universe, xx) !=
           term_universe_alpha_key_id(&universe, xy));

    Atom *many[66];
    many[0] = f;
    for (uint32_t index = 1u; index < 66u; index++)
        many[index] = atom_var_with_spelling(
            &scratch, symbol_intern_cstr(g_symbols, "v"),
            var_id_from_base(100u + index));
    AtomId wide = term_universe_store_atom_id(
        &universe, &scratch, atom_expr(&scratch, many, 66u));
    assert(wide != CETTA_ATOM_ID_NONE);
    assert(term_universe_alpha_key_id(&universe, wide) == CETTA_ATOM_ID_NONE);

    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
}

/* A ground view names the entry it was read from: looking it up or storing
 * it gives that entry's id.  What is made from a view (a header copy, a
 * suffix, a deep copy, an expression over it) names nothing, and a
 * collection ends the name. */
/* A ground term of symbols and integers, nested up to `depth`. */
static Atom *view_origin_random_ground_term(Arena *arena, uint64_t *state,
                                            uint32_t depth) {
    *state = *state * 6364136223846793005ull + 1442695040888963407ull;
    uint32_t pick = (uint32_t)(*state >> 33);
    static const char *const names[] = {"a", "b", "c"};
    if (depth == 0u || pick % 5u < 2u)
        return pick % 3u == 0u
            ? atom_int(arena, (int64_t)((pick >> 3) % 4u))
            : atom_symbol(arena, names[(pick >> 3) % 3u]);
    uint32_t arity = 1u + (pick >> 3) % 4u;
    Atom *elems[5];
    for (uint32_t index = 0u; index < arity; index++)
        elems[index] = view_origin_random_ground_term(arena, state, depth - 1u);
    return atom_expr(arena, elems, arity);
}

static void test_view_origin_law(void) {
    Arena persistent;
    Arena scratch;
    Arena reader;
    TermUniverse universe;
    arena_init(&persistent);
    arena_init_detached(&scratch);
    arena_init_detached(&reader);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);

    uint64_t state = 20261101u;
    uint32_t named = 0u;
    Atom *kept = NULL;
    AtomId kept_id = CETTA_ATOM_ID_NONE;
    for (uint32_t trial = 0u; trial < 2000u; trial++) {
        Atom *term = trial % 4u == 3u
            ? alpha_key_random_term(&scratch, &state, 4u)
            : view_origin_random_ground_term(&scratch, &state, 4u);
        AtomId id = term_universe_store_atom_id(&universe, &scratch, term);
        assert(id != CETTA_ATOM_ID_NONE);
        Atom *view = term_universe_view_atom(&universe, &reader, id);
        assert(view);
        AtomId origin = term_universe_view_origin(&universe, view);
        assert(origin == CETTA_ATOM_ID_NONE || origin == id);
        if (origin == CETTA_ATOM_ID_NONE)
            continue;
        named++;
        assert(!atom_has_vars(view));
        assert(term_universe_lookup_atom_id(&universe, view) == id);
        assert(term_universe_store_atom_id(&universe, &scratch, view) == id);
        Atom copy;
        atom_header_copy(&copy, view);
        assert(term_universe_view_origin(&universe, &copy) ==
               CETTA_ATOM_ID_NONE);
        Atom *deep = atom_deep_copy(&scratch, view);
        assert(deep && term_universe_view_origin(&universe, deep) ==
               CETTA_ATOM_ID_NONE);
        Atom *over = atom_expr2(&scratch, atom_symbol(&scratch, "over"), view);
        assert(term_universe_view_origin(&universe, over) ==
               CETTA_ATOM_ID_NONE);
        if (view->expr.len > 1u) {
            Atom *suffix = atom_expr_suffix(&scratch, view, 1u);
            assert(!suffix || term_universe_view_origin(&universe, suffix) ==
                              CETTA_ATOM_ID_NONE);
        }
        kept = view;
        kept_id = id;
    }
    assert(named > 300u);
    assert(term_universe_view_origin(&universe, kept) == kept_id);
    /* A fresh parent has no stored identity of its own. Its decoded child
     * still names the original entry on the first walk and on a later
     * structural lookup from an independent root. */
    Atom *head = atom_symbol(&scratch, "fresh-root-with-decoded-child");
    Atom *fresh = atom_expr2(&scratch, head, kept);
    assert(term_universe_lookup_atom_id(&universe, fresh) == CETTA_ATOM_ID_NONE);
    AtomId parent = term_universe_store_atom_id(&universe, &scratch, fresh);
    assert(parent != CETTA_ATOM_ID_NONE && parent != kept_id);
    assert(tu_child(&universe, parent, 1u) == kept_id);
    Atom *same = atom_expr2(&reader, head, kept);
    assert(same != fresh && term_universe_lookup_atom_id(&universe, same) == parent);
    assert(term_universe_store_atom_id_from_source_arena(
        &universe, &scratch, &reader, same) == parent);
    universe.collection_epoch++;
    assert(term_universe_view_origin(&universe, kept) == CETTA_ATOM_ID_NONE);
    universe.collection_epoch--;
    universe.storage_epoch++;
    assert(term_universe_view_origin(&universe, kept) == CETTA_ATOM_ID_NONE);
    universe.storage_epoch--;

    term_universe_free(&universe);
    arena_free(&reader);
    arena_free(&scratch);
    arena_free(&persistent);
}

#if CETTA_BUILD_WITH_GMP
typedef struct {
    pthread_barrier_t *barrier;
    Atom *decimal, *binary;
    mpz_srcptr number;
    const char *text;
} BigIntRead;

static void *read_bigint_views(void *data) {
    BigIntRead *read = data;
    int wait = pthread_barrier_wait(read->barrier);
    assert(wait == 0 || wait == PTHREAD_BARRIER_SERIAL_THREAD);
    read->number = atom_bigint_mpz_view(read->decimal);
    read->text = atom_bigint_cstr(read->binary);
    return NULL;
}

/* First use of either view can race in different publication arenas. */
static void test_bigint_views(Atom *decimal, const char *digits) {
    Arena arithmetic, pending;
    arena_init_detached(&arithmetic);
    arena_init_detached(&pending);
    mpz_t expected, value;
    assert(mpz_init_set_str(expected, digits, 10) == 0);
    mpz_init_set(value, expected);
    Atom *moved = atom_bigint_take_mpz(&arithmetic, value);
    assert(moved && mpz_sgn(value) == 0);
    Atom *binary = atom_bigint_copy(&pending, moved);
    arena_free(&arithmetic);

    enum { READERS = 4 };
    BigIntRead reads[READERS];
    pthread_t workers[READERS];
    pthread_barrier_t barrier;
    assert(pthread_barrier_init(&barrier, NULL, READERS) == 0);
    for (unsigned i = 0; i < READERS; i++) {
        reads[i] = (BigIntRead){.barrier = &barrier, .decimal = decimal, .binary = binary};
        assert(pthread_create(&workers[i], NULL, read_bigint_views, &reads[i]) == 0);
    }
    for (unsigned i = 0; i < READERS; i++) {
        assert(pthread_join(workers[i], NULL) == 0);
        assert(reads[i].number && mpz_cmp(reads[i].number, expected) == 0);
        assert(reads[i].text && strcmp(reads[i].text, digits) == 0);
        assert(reads[i].number == reads[0].number && reads[i].text == reads[0].text);
    }
    assert(pthread_barrier_destroy(&barrier) == 0);
    assert(atom_bigint_get_mpz(decimal, value));
    assert(mpz_cmp(value, expected) == 0);
    assert(atom_bigint_equal(decimal, binary) && atom_eq(decimal, binary));
    assert(atom_hash(decimal) == atom_hash(binary));
    mpz_add_ui(value, value, 1u);
    Atom *next = atom_bigint_from_mpz(&pending, value);
    assert(!atom_bigint_equal(binary, next) && !atom_bigint_equal(decimal, next));
    assert(mpz_cmp(atom_bigint_mpz_view(decimal), expected) == 0);
    mpz_clears(value, expected, NULL);
    arena_free(&pending);
}
#endif

#if CETTA_BUILD_WITH_GMP
/* A decimal import, a limb-backed result and a decoded copy must name
 * exactly the same integer through both record layouts. */
/* A numeric result in the receiving arena must stay exact after the
 * producing universe reclaims the original and uses its space again. */
static void test_recycled_integer_values(void) {
    TermUniverse u;
    Arena stored, values, receiver;
    arena_init(&stored);
    arena_init_detached(&values);
    arena_init_detached(&receiver);
    term_universe_init(&u);
    term_universe_set_persistent_arena(&u, &stored);
    term_universe_set_collection_mode(&u, TERM_UNIVERSE_COLLECTION_RECLAIM);
    assert(term_universe_collect(&u, NULL) && u.counting);
    mpz_t number;
    mpz_init(number);
    Atom *saved = NULL;
    for (unsigned j = 0; j < 80u; ++j) {
        mpz_set_ui(number, 71u + j);
        mpz_setbit(number, (mp_bitcnt_t)(32768u + j % 17u));
        if (j & 1u) mpz_neg(number, number);
        Atom *value = atom_bigint_from_mpz(&values, number);
        AtomId id = term_universe_store_atom_id(&u, NULL, value);
        assert(id != CETTA_ATOM_ID_NONE);
        assert(term_universe_lookup_atom_id(&u, value) == id);
        assert(term_universe_atom_id_eq(&u, id, value));
        if (saved) {
            assert(!match_stored_grounded_equal(saved, &u, id));
            assert(term_universe_lookup_atom_id(&u, saved) == CETTA_ATOM_ID_NONE);
        }
        Atom *copy = term_universe_copy_atom_epoch(
            &u, &receiver, id, (CettaFrameIdentity){j+1u});
        assert(copy && atom_bigint_equal(copy, value));
        if (!j) saved = copy;
        TermUniverseCollectionReport report;
        assert(term_universe_collect(&u, &report) && report.reclaimed == 1u);
        assert(term_universe_lookup_atom_id(&u, value) == CETTA_ATOM_ID_NONE);
        assert(atom_bigint_equal(copy, value));
    }
    term_universe_free(&u);
    arena_free(&stored);
    arena_free(&values);
    mpz_set_ui(number, 71u);
    mpz_setbit(number, 32768u);
    assert(mpz_cmp(atom_bigint_mpz_view(saved), number) == 0);
    mpz_clear(number);
    arena_free(&receiver);
}

/* A compact copy can outlive its originating store. Equal lengths
 * and equal leading limbs alone do not identify an integer. */
#if CETTA_PACK_NUMERALS
static void test_integer_images(void) {
    TermUniverse u;
    Arena stored, values, reader;
    arena_init(&stored);
    arena_init_detached(&values);
    arena_init_detached(&reader);
    term_universe_init(&u);
    term_universe_set_persistent_arena(&u, &stored);
    term_universe_set_collection_mode(&u, TERM_UNIVERSE_COLLECTION_RECLAIM);
    assert(term_universe_collect(&u, NULL) && u.counting);
    mpz_t number, result;
    mpz_inits(number, result, NULL);
    Atom *escaped[2][4];
    for (unsigned sign = 0; sign < 2; ++sign) {
        AtomId ids[4];
        for (unsigned j = 0; j < 4; ++j) {
            mpz_set_ui(number, 0);
            mpz_setbit(number, 32768);
            if (j == 3) {
                mpz_setbit(number, 63);
                mpz_setbit(number, 64);
                mpz_setbit(number, 4095);
                mpz_setbit(number, 4096);
            } else {
                mpz_sub_ui(number, number, j ? 99 : 100);
                if (j == 2) mpz_clrbit(number, 523);
            }
            if (sign) mpz_neg(number, number);
            Atom *n = atom_bigint_from_mpz(&values, number);
            ids[j] = term_universe_store_atom_id(&u, NULL, n);
            assert(ids[j] != CETTA_ATOM_ID_NONE);
            for (unsigned k = 0; k < j; ++k)
                assert(ids[k] != ids[j] && !term_universe_atom_id_eq(&u, ids[k], n));
            Atom *saved = term_universe_copy_atom_epoch(
                &u, &reader, ids[j], (CettaFrameIdentity){17});
            assert(saved && atom_bigint_equal(saved, n));
            assert(atom_bigint_is_compact(saved) == (j == 1 || j == 3));
            assert(atom_bigint_get_mpz(saved, result) && mpz_cmp(result, number) == 0);
            assert(atom_hash(saved) == atom_hash(n));
            assert(term_universe_lookup_atom_id(&u, saved) == ids[j]);
            escaped[sign][j] = saved;
        }
        TermUniverseCollectionReport report;
        assert(term_universe_collect(&u, &report) && report.reclaimed == 4u);
        for (unsigned j = 0; j < 4; ++j)
            assert(term_universe_lookup_atom_id(&u, escaped[sign][j]) == CETTA_ATOM_ID_NONE);
    }
    term_universe_free(&u);
    arena_free(&stored);
    arena_free(&values);
    for (unsigned sign = 0; sign < 2; ++sign) {
        mpz_set_ui(number, 0);
        mpz_setbit(number, 32768);
        mpz_sub_ui(number, number, 99);
        if (sign) mpz_neg(number, number);
        Atom *child = escaped[sign][1];
        assert(mpz_cmp(atom_bigint_mpz_view(child), number) == 0);
        assert(mpz_set_str(result, atom_bigint_cstr(child), 10) == 0);
        assert(mpz_cmp(result, number) == 0);
        assert(!atom_bigint_equal(child, escaped[sign][2]));
        assert(!atom_bigint_equal(child, escaped[!sign][1]));
    }
    mpz_clears(number, result, NULL);
    arena_free(&reader);
}
#endif

static void test_integer_payloads(void) {
    TermUniverse u;
    Arena stored, values;
    arena_init(&stored);
    arena_init(&values);
    term_universe_init(&u);
    term_universe_set_persistent_arena(&u, &stored);
    static const unsigned bits[] = {77, 8190, 8191, 8192, 8193, 8446, 16455, 65537};
    mpz_t number;
    mpz_init(number);
    for (size_t j = 0; j < sizeof(bits) / sizeof(*bits); ++j) {
        AtomId pair[2];
        for (int negative = 0; negative < 2; ++negative) {
            mpz_set_ui(number, 37);
            mpz_setbit(number, bits[j]);
            if (negative) mpz_neg(number, number);
            Atom *value = atom_bigint_from_mpz(&values, number);
            uint32_t hash = atom_hash(value);
            AtomId id = term_universe_store_atom_id(&u, NULL, value);
            pair[negative] = id;
            assert(id != CETTA_ATOM_ID_NONE);
            Atom *word = atom_int(&values, negative ? INT64_MIN : INT64_MAX);
            AtomId small = term_universe_store_atom_id(&u, NULL, word);
            assert(small != CETTA_ATOM_ID_NONE);
            term_universe_diag_reset(&u);
            assert(!match_stored_grounded_equal(word, &u, id));
            assert(!match_stored_grounded_equal(value, &u, small));
            if (atom_ground_kind_has_exact_key(GV_BIGINT))
                assert(snapshot_term_universe_witnesses(&u).lazy_decode_count == 0);
            const char *digits = atom_bigint_cstr(value);
            assert(tu_intern_bigint(&u, digits) == id);
            Atom *literal = atom_bigint(&values, digits);
            assert(atom_hash(literal) == hash);
            for (unsigned pass = 0; pass < 3; ++pass) {
                if (pass) assert(term_universe_migrate_store_format(&u,
                    pass == 1 ? TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1
                              : TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1));
                const CettaTermHdr *hdr = tu_hdr(&u, id);
                assert(hdr && hdr->hash32 == hash);
                assert(term_universe_lookup_atom_id(&u, value) == id);
                assert(term_universe_lookup_atom_id(&u, literal) == id);
                assert(term_universe_atom_id_eq(&u, id, value));
                assert(match_stored_grounded_equal(literal, &u, id));
                assert(!strcmp(tu_bigint_cstr(&u, id), digits));
                Atom *copy = term_universe_copy_atom_epoch(
                    &u, &values, id, (CettaFrameIdentity){17});
                assert(copy && atom_bigint_equal(copy, value) && atom_hash(copy) == hash);
            }
            mpz_add_ui(number, number, 1);
            Atom *other = atom_bigint_from_mpz(&values, number);
            assert(!term_universe_atom_id_eq(&u, id, other));
            assert(!match_stored_grounded_equal(other, &u, id));
        }
        assert(pair[0] != pair[1]);
    }
    mpz_clear(number);
    term_universe_free(&u);
    arena_free(&values);
    arena_free(&stored);
    puts("PASS: arithmetic and decimal integers agree across size, sign, copying and record migration");
}
#endif

/* A copied integer may outlive its decoding epoch and the entire store. */
static void test_bigint_epochs(void) {
    Arena persistent, receiver;
    TermUniverse universe;
    arena_init(&persistent);
    arena_init_detached(&receiver);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    assert(setenv("CETTA_DECODE_EPOCHS", "1", 1) == 0);
    assert(setenv("CETTA_DECODE_EPOCH_KB", "1", 1) == 0);
    assert(setenv("CETTA_DECODE_EPOCH_POISON", "1", 1) == 0);
    assert(term_universe_enable_decode_epochs(&universe));

    char input[8192 + 5] = "+000";
    char *digits = input + 4;
    for (size_t i = 0; i < 8192; i++)
        digits[i] = (char)('1' + i % 9);
    assert(tu_intern_bigint(&universe, "123x") == CETTA_ATOM_ID_NONE);
    assert(tu_intern_bigint(&universe, "-") == CETTA_ATOM_ID_NONE);
    assert(tu_intern_bigint(&universe, "-000") == tu_intern_int(&universe, 0));
    assert(tu_intern_bigint(&universe, "+09223372036854775807") ==
           tu_intern_int(&universe, INT64_MAX));
    assert(tu_intern_bigint(&universe, "-09223372036854775808") ==
           tu_intern_int(&universe, INT64_MIN));
    AtomId positive = tu_intern_bigint(&universe, input);
    assert(positive != CETTA_ATOM_ID_NONE && positive == tu_intern_bigint(&universe, digits));
    input[0] = '-';
    AtomId negative = tu_intern_bigint(&universe, input);
    assert(negative != CETTA_ATOM_ID_NONE && negative != positive);
    Atom *saved;
    uint32_t first;
    {
        TERM_UNIVERSE_DECODE_RUN_SCOPE(holder);
        Atom *view = term_universe_get_atom(&universe, positive);
        assert(view && term_universe_identity_is_decoded(view->arena_id));
        first = view->arena_id;
        saved = atom_bigint_copy(&receiver, view);
        assert(saved && saved != view && atom_eq(saved, view));
        ArenaMark mark = arena_mark(&receiver);
        Atom *repeat = atom_bigint_copy(&receiver, saved);
        Atom *opposite = term_universe_get_atom(&universe, negative);
        assert(opposite && opposite->arena_id != first);
        assert(!atom_eq(repeat, opposite));
        assert(atom_eq(opposite, atom_bigint(&receiver, input)));
        arena_reset(&receiver, mark);
    }
    /* What the run read is its reader's until that reader begins anew.  Then
     * the first epoch can go; the next one to open may have its name. */
    assert(term_universe_identity_is_decoded(first));
    term_universe_decode_base_clear();
    assert(!term_universe_identity_is_decoded(first));
    term_universe_decode_top_level_begin(&universe);
    term_universe_decode_epochs_release();
    assert(strcmp(atom_bigint_cstr(saved), digits) == 0);
    assert(term_universe_lookup_atom_id(&universe, saved) == positive);
    assert(term_universe_store_atom_id(&universe, NULL, saved) == positive);
    Atom *pinned = term_universe_get_pinned_atom(&universe, positive);
    assert(pinned && atom_eq(saved, pinned));
    term_universe_free(&universe);
    arena_free(&persistent);
    assert(strcmp(atom_bigint_cstr(saved), digits) == 0);
#if CETTA_BUILD_WITH_GMP
    test_bigint_views(saved, digits);
#endif
    arena_free(&receiver);
}

int main(void) {
    SymbolTable symbols;
    VarInternTable var_intern;
    Arena persistent;
    Arena scratch;
    TermUniverse universe;

    init_test_symbols(&symbols);
    var_intern_init(&var_intern);
    g_var_intern = &var_intern;
    test_deep_term_universe_copy();
    test_compact_hashcons_identity_across_growth();
    test_batched_integer_identity();
    test_batched_expression_identity();
    test_native_handle_id_retention();
    test_deep_copies();
    test_callable_value_store_contract();
    test_variable_record_holds_epoch_once();
    test_arena_accounting_saturation_contract();
    test_store_format_contract();
    test_record_hash_is_atom_hash();
    test_readonly_lookup_coordinates();
    test_root_token_generation_contract();
    test_structural_variable_name_store_contract();
    test_decoded_pointer_growth();
    test_fallback_pointer_identity();
    test_store_format_migration_contract();
    test_compact_ceiling_migrate_then_continue_witness();
    test_compact_ceiling_migrate_on_expr_insert_witness();
    test_wide_logical_id_gt_u32_round_trip_witness();
    test_space_atom_id_storage_migrates_with_universe();
    test_expr_arity_storage_limit_is_loud();
    test_atom_id_exhaustion_contract();
    test_file_ingress_workload_witness();
    test_query_results_capacity_failure_is_loud();
    test_atom_deep_copy_preserves_pointer_dag();
    test_structural_slot_hash_collision_family();
    test_exact_payload_coordinate_collision();
    test_hashcons_structural_slot_collision_family();
    test_source_arena_id_memo_contract();
    test_shallow_ground_admit_shares_structure_keeps_occurrences();
    test_intrinsic_variable_support_contract();
    test_copy_reads_symbols_once_with_owned_values();
    test_copy_across_record_growth();
    test_alpha_key_id_law();
    test_view_origin_law();
    arena_init(&persistent);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);

    SymbolId pair_sym = symbol_intern_cstr(g_symbols, "pair");
    SymbolId var_sym = symbol_intern_cstr(g_symbols, "V");
    SymbolId box_sym = symbol_intern_cstr(g_symbols, "box");
    SymbolId alpha_sym = symbol_intern_cstr(g_symbols, "alpha");
    SymbolId tag_sym = symbol_intern_cstr(g_symbols, "Tag");

    Atom *sym = atom_symbol_id(&scratch, pair_sym);
    Atom *var = atom_var_with_spelling(&scratch, var_sym, var_id_from_base(42));
    Atom *ival = atom_int(&scratch, 17);
    Atom *fval = atom_float(&scratch, 3.5);
    Atom *truth = atom_bool(&scratch, true);
    Atom *str = atom_string(&scratch, "hello");

    reset_test_counters();
    AtomId sym_id = term_universe_store_atom_id(&universe, NULL, sym);
    AtomId var_id = term_universe_store_atom_id(&universe, NULL, var);
    AtomId int_id = term_universe_store_atom_id(&universe, NULL, ival);
    AtomId float_id = term_universe_store_atom_id(&universe, NULL, fval);
    AtomId bool_id = term_universe_store_atom_id(&universe, NULL, truth);
    AtomId str_id = term_universe_store_atom_id(&universe, NULL, str);

    assert(sym_id != CETTA_ATOM_ID_NONE);
    assert(var_id != CETTA_ATOM_ID_NONE);
    assert(int_id != CETTA_ATOM_ID_NONE);
    assert(float_id != CETTA_ATOM_ID_NONE);
    assert(bool_id != CETTA_ATOM_ID_NONE);
    assert(str_id != CETTA_ATOM_ID_NONE);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_INSERT) == 6);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_BYTE_ENTRY) == 6);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_FALLBACK_ENTRY) == 0);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LAZY_DECODE) == 0);

    assert(term_universe_decoded_atom_at(&universe, sym_id) == NULL);
    assert(term_universe_decoded_atom_at(&universe, str_id) == NULL);
    assert(tu_kind(&universe, sym_id) == ATOM_SYMBOL);
    assert(tu_kind(&universe, var_id) == ATOM_VAR);
    assert(tu_kind(&universe, int_id) == ATOM_GROUNDED);
    assert(tu_sym(&universe, sym_id) == pair_sym);
    assert(tu_sym(&universe, var_id) == var_sym);
    assert(var_id_eq(tu_var_id(&universe, var_id), var_id_from_base(42)));
    assert(!tu_has_vars(&universe, sym_id));
    assert(tu_has_vars(&universe, var_id));
    assert(tu_ground_kind(&universe, int_id) == GV_INT);
    assert(tu_ground_kind(&universe, float_id) == GV_FLOAT);
    assert(tu_ground_kind(&universe, bool_id) == GV_BOOL);
    assert(tu_ground_kind(&universe, str_id) == GV_STRING);
    assert(tu_int(&universe, int_id) == 17);
    assert(strcmp(tu_string_cstr(&universe, str_id), "hello") == 0);
    assert(strcmp(term_universe_atom_to_parseable_string(&scratch, &universe, str_id),
                  "\"hello\"") == 0);
    AtomId sym_id_direct = tu_intern_symbol(&universe, pair_sym);
    AtomId var_id_direct = tu_intern_var(&universe, var_sym, var_id_from_base(42));
    AtomId int_id_direct = tu_intern_int(&universe, 17);
    AtomId float_id_direct = tu_intern_float(&universe, 3.5);
    AtomId bool_id_direct = tu_intern_bool(&universe, true);
    AtomId str_id_direct = tu_intern_string(&universe, "hello");
    assert(sym_id_direct == sym_id);
    assert(var_id_direct == var_id);
    assert(int_id_direct == int_id);
    assert(float_id_direct == float_id);
    assert(bool_id_direct == bool_id);
    assert(str_id_direct == str_id);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_INSERT) == 6);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_BYTE_ENTRY) == 6);

    Atom *expr_elems[4] = {sym, ival, str, var};
    Atom *expr = atom_expr(&scratch, expr_elems, 4);
    AtomId expr_id = term_universe_store_atom_id(&universe, NULL, expr);
    assert(expr_id != CETTA_ATOM_ID_NONE);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_INSERT) == 7);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_BYTE_ENTRY) == 7);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_FALLBACK_ENTRY) == 0);
    assert(term_universe_decoded_atom_at(&universe, expr_id) == NULL);
    assert(tu_kind(&universe, expr_id) == ATOM_EXPR);
    assert(tu_arity(&universe, expr_id) == 4);
    assert(tu_head_sym(&universe, expr_id) == pair_sym);
    assert(tu_has_vars(&universe, expr_id));
    assert(tu_child(&universe, expr_id, 0) == sym_id);
    assert(tu_child(&universe, expr_id, 1) == int_id);
    assert(tu_child(&universe, expr_id, 2) == str_id);
    assert(tu_child(&universe, expr_id, 3) == var_id);
    AtomId expr_children[4] = {sym_id, int_id, str_id, var_id};
    AtomId expr_id_direct = tu_expr_from_ids(&universe, expr_children, 4);
    assert(expr_id_direct == expr_id);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_INSERT) == 7);

    Space box_space;
    space_init_with_universe(&box_space, &universe);
    Atom *box_elems[2] = {
        atom_symbol_id(&scratch, box_sym),
        atom_space(&scratch, &box_space),
    };
    assert(box_elems[1]);
    Atom *boxed = atom_expr(&scratch, box_elems, 2);
    AtomId boxed_id = term_universe_store_atom_id(&universe, NULL, boxed);
    assert(boxed_id != CETTA_ATOM_ID_NONE);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_INSERT) == 8);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_BYTE_ENTRY) == 7);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_FALLBACK_ENTRY) == 1);
    assert(tu_hdr(&universe, boxed_id) == NULL);
    assert(term_universe_decoded_atom_at(&universe, boxed_id) != NULL);
    assert(term_universe_get_atom(&universe, boxed_id) ==
           term_universe_decoded_atom_at(&universe, boxed_id));
    AtomId bad_children[2] = {sym_id, boxed_id};
    assert(tu_expr_from_ids(&universe, bad_children, 2) == CETTA_ATOM_ID_NONE);

    reset_test_counters();
    AtomId empty_direct = tu_expr_from_ids(&universe, NULL, 0);
    assert(empty_direct != CETTA_ATOM_ID_NONE);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_INSERT) == 1);
    Atom *empty_expr = atom_expr(&scratch, NULL, 0);
    AtomId empty_legacy = term_universe_store_atom_id(&universe, NULL, empty_expr);
    assert(empty_legacy == empty_direct);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_INSERT) == 1);

    reset_test_counters();
    SymbolId direct_head_sym = symbol_intern_cstr(&symbols, "direct-first");
    AtomId direct_head_id = tu_intern_symbol(&universe, direct_head_sym);
    AtomId direct_expr_children[2] = {direct_head_id, int_id};
    AtomId direct_expr_id = tu_expr_from_ids(&universe, direct_expr_children, 2);
    assert(direct_head_id != CETTA_ATOM_ID_NONE);
    assert(direct_expr_id != CETTA_ATOM_ID_NONE);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_INSERT) == 2);
    Atom *direct_expr_elems[2] = {
        atom_symbol_id(&scratch, direct_head_sym),
        atom_int(&scratch, 17),
    };
    Atom *direct_expr = atom_expr(&scratch, direct_expr_elems, 2);
    AtomId direct_expr_legacy =
        term_universe_store_atom_id(&universe, NULL, direct_expr);
    assert(direct_expr_legacy == direct_expr_id);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_INSERT) == 2);

    reset_test_counters();
    Atom *bigint = atom_bigint(&scratch, "000354224848179261915075");
    assert(bigint != NULL);
    assert(bigint->kind == ATOM_GROUNDED);
    assert(bigint->ground.gkind == GV_BIGINT);
#if CETTA_BUILD_WITH_GMP
    mpz_t cached_bigint;
    mpz_t expected_bigint;
    mpz_inits(cached_bigint, expected_bigint, NULL);
    assert(atom_bigint_get_mpz(bigint, cached_bigint));
    assert(mpz_set_str(expected_bigint, "354224848179261915075", 10) == 0);
    assert(mpz_cmp(cached_bigint, expected_bigint) == 0);
    Atom *bigint_from_mpz = atom_bigint_from_mpz(&scratch, cached_bigint);
    assert(bigint_from_mpz->kind == ATOM_GROUNDED);
    assert(bigint_from_mpz->ground.gkind == GV_BIGINT);
    assert(strcmp(atom_bigint_cstr(bigint_from_mpz),
                  "354224848179261915075") == 0);
    mpz_clears(cached_bigint, expected_bigint, NULL);
#endif
    AtomId bigint_id = term_universe_store_atom_id(&universe, NULL, bigint);
    assert(bigint_id != CETTA_ATOM_ID_NONE);
    assert(tu_ground_kind(&universe, bigint_id) == GV_BIGINT);
    assert(strcmp(tu_bigint_cstr(&universe, bigint_id),
                  "354224848179261915075") == 0);
    assert(strcmp(term_universe_atom_to_parseable_string(&scratch, &universe,
                                                         bigint_id),
                  "354224848179261915075") == 0);
    AtomId bigint_id_direct =
        tu_intern_bigint(&universe, "354224848179261915075");
    assert(bigint_id_direct == bigint_id);
    assert(tu_intern_bigint(&universe, "17") == int_id);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_INSERT) == 1);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_BYTE_ENTRY) == 1);

    reset_term_universe_witnesses(&universe);
    SymbolId diag_head_sym = symbol_intern_cstr(&symbols, "diag-head");
    AtomId diag_head_id = tu_intern_symbol(&universe, diag_head_sym);
    AtomId diag_int_id = tu_intern_int(&universe, 4242);
    AtomId diag_children[2] = {diag_head_id, diag_int_id};
    AtomId diag_expr_id = tu_expr_from_ids(&universe, diag_children, 2);
    CettaTermUniverseDiagnostics diag =
        snapshot_term_universe_witnesses(&universe);
    assert(diag_head_id != CETTA_ATOM_ID_NONE);
    assert(diag_int_id != CETTA_ATOM_ID_NONE);
    assert(diag_expr_id != CETTA_ATOM_ID_NONE);
    assert(diag.direct_constructor_leaf_hits == 2);
    assert(diag.direct_constructor_expr_hits == 1);
    assert(diag.legacy_top_down_stable_admissions == 0);
    assert(diag.direct_lookup_hits == 0);
    assert(diag.direct_lookup_misses == 3);
    assert(diag.lazy_decode_count == 0);
    assert(diag.legacy_hash_recompute_count == 0);

    Atom *diag_expr_elems[2] = {
        atom_symbol_id(&scratch, diag_head_sym),
        atom_int(&scratch, 4242),
    };
    Atom *diag_expr = atom_expr(&scratch, diag_expr_elems, 2);
    AtomId diag_expr_legacy =
        term_universe_store_atom_id(&universe, NULL, diag_expr);
    diag = snapshot_term_universe_witnesses(&universe);
    assert(diag_expr_legacy == diag_expr_id);
    assert(diag.direct_constructor_leaf_hits == 4);
    assert(diag.direct_constructor_expr_hits == 2);
    assert(diag.legacy_top_down_stable_admissions == 1);
    assert(diag.direct_lookup_hits == 3);
    assert(diag.direct_lookup_misses == 3);
    assert(diag.lazy_decode_count == 0);
    assert(diag.legacy_hash_recompute_count == 0);

    Space stdlib_space;
    space_init_with_universe(&stdlib_space, &universe);
    reset_term_universe_witnesses(&universe);
    stdlib_load(&stdlib_space, &persistent);
    CettaTermUniverseDiagnostics stdlib_diag =
        snapshot_term_universe_witnesses(&universe);
    assert(space_length64(&stdlib_space) > 0);
    assert(stdlib_diag.legacy_top_down_stable_admissions == 0);
    assert(stdlib_diag.lazy_decode_count == 0);
    assert(stdlib_diag.legacy_hash_recompute_count == 0);

#if CETTA_BUILD_WITH_TERM_UNIVERSE_DIAGNOSTICS
    {
        static const unsigned char scoped_blob[] = {
            'C','S','T','D',
            0x01,0x00,
            0x01,0x00,
            0x02,0x00,0x00,0x00,
            'x',0x00,
            0x02,0x00,
            0x03,0x02,0x00, 0x02,0x00,0x00, 0x02,0x00,0x00,
            0x03,0x02,0x00, 0x02,0x00,0x00, 0x02,0x00,0x00,
        };
        Space scoped_space;
        space_init_with_universe(&scoped_space, &universe);
        reset_term_universe_witnesses(&universe);
        assert(stdlib_load_blob_bytes(&scoped_space, &persistent,
                                      scoped_blob, sizeof(scoped_blob)));
        assert(space_length64(&scoped_space) == 2);
        AtomId scoped0 = space_get_atom_id_at(&scoped_space, 0);
        AtomId scoped1 = space_get_atom_id_at(&scoped_space, 1);
        assert(scoped0 != CETTA_ATOM_ID_NONE);
        assert(scoped1 != CETTA_ATOM_ID_NONE);
        assert(scoped0 != scoped1);
        Atom *scoped_atom0 = space_get_at(&scoped_space, 0);
        Atom *scoped_atom1 = space_get_at(&scoped_space, 1);
        assert(scoped_atom0 && scoped_atom0->kind == ATOM_EXPR &&
               scoped_atom0->expr.len == 2);
        assert(scoped_atom1 && scoped_atom1->kind == ATOM_EXPR &&
               scoped_atom1->expr.len == 2);
        assert(scoped_atom0->expr.elems[0]->kind == ATOM_VAR);
        assert(scoped_atom0->expr.elems[1]->kind == ATOM_VAR);
        assert(scoped_atom1->expr.elems[0]->kind == ATOM_VAR);
        assert(scoped_atom1->expr.elems[1]->kind == ATOM_VAR);
        assert(var_id_eq(scoped_atom0->expr.elems[0]->var_id,
                         scoped_atom0->expr.elems[1]->var_id));
        assert(var_id_eq(scoped_atom1->expr.elems[0]->var_id,
                         scoped_atom1->expr.elems[1]->var_id));
        assert(!var_id_eq(scoped_atom0->expr.elems[0]->var_id,
                          scoped_atom1->expr.elems[0]->var_id));
        space_free(&scoped_space);
    }
    {
        static const unsigned char bigint_blob[] = {
            'C','S','T','D',
            0x01,0x00,
            0x02,0x00,
            0x18,0x00,0x00,0x00,
            'n',0x00,
            '3','5','4','2','2','4','8','4','8','1','7','9','2','6','1','9','1','5','0','7','5',0x00,
            0x01,0x00,
            0x03,0x02,0x00, 0x01,0x00,0x00, 0x08,0x02,0x00,
        };
        Space bigint_blob_space;
        space_init_with_universe(&bigint_blob_space, &universe);
        reset_term_universe_witnesses(&universe);
        assert(stdlib_load_blob_bytes(&bigint_blob_space, &persistent,
                                      bigint_blob, sizeof(bigint_blob)));
        assert(space_length64(&bigint_blob_space) == 1);
        assert_bigint_fact_atom(space_get_at(&bigint_blob_space, 0));
        space_free(&bigint_blob_space);
    }
#endif

    term_universe_diag_reset(&universe);
    cetta_runtime_stats_set(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LAZY_DECODE, 0);
    Atom *sym_load = term_universe_get_atom(&universe, sym_id);
    assert(sym_load == term_universe_decoded_atom_at(&universe, sym_id));
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LAZY_DECODE) <= 1);
    assert(term_universe_get_atom(&universe, sym_id) == sym_load);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LAZY_DECODE) <= 1);
    diag = snapshot_term_universe_witnesses(&universe);
    assert(diag.lazy_decode_count == 1);

    Atom *var_load = term_universe_get_atom(&universe, var_id);
    Atom *int_load = term_universe_get_atom(&universe, int_id);
    Atom *str_load = term_universe_get_atom(&universe, str_id);
    assert(var_load != NULL);
    assert(int_load != NULL);
    assert(str_load != NULL);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LAZY_DECODE) <= 4);

    Atom *expr_load = term_universe_get_atom(&universe, expr_id);
    assert(expr_load == term_universe_decoded_atom_at(&universe, expr_id));
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LAZY_DECODE) <= 5);
    assert(term_universe_get_atom(&universe, expr_id) == expr_load);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LAZY_DECODE) <= 5);
    diag = snapshot_term_universe_witnesses(&universe);
    assert(diag.lazy_decode_count == 5);
    assert(expr_load->expr.elems[0] == sym_load);
    assert(expr_load->expr.elems[1] == int_load);
    assert(expr_load->expr.elems[2] == str_load);
    assert(expr_load->expr.elems[3] == var_load);

    Atom *epoch_var = atom_var_with_spelling(&scratch, var_sym, var_epoch_id(var_id_from_base(42), (CettaFrameIdentity){7}));
    Atom *epoch_items[3] = {sym, epoch_var, epoch_var};
    Atom *epoch_expr = atom_expr(&scratch, epoch_items, 3);
    AtomId epoch_id = term_universe_store_atom_id(&universe, NULL, epoch_expr);
    assert(epoch_id != CETTA_ATOM_ID_NONE);
    Atom *epoch_loaded = term_universe_get_atom(&universe, epoch_id);
    assert(epoch_loaded != NULL);
    assert(epoch_loaded->kind == ATOM_EXPR);
    assert(epoch_loaded->expr.len == 3);
    assert(epoch_loaded->expr.elems[1]->kind == ATOM_VAR);
    assert(cetta_frame_identity_is_none(var_epoch_suffix(epoch_loaded->expr.elems[1]->var_id)));
    assert(var_id_eq(epoch_loaded->expr.elems[1]->var_id, epoch_loaded->expr.elems[2]->var_id));
    uint64_t epoch_canonical_base = var_base_id(epoch_loaded->expr.elems[1]->var_id);
    assert(epoch_canonical_base != 0);
    assert(epoch_canonical_base != 42);
    Atom *epoch_copy = term_universe_copy_atom_epoch(&universe, &scratch, epoch_id, (CettaFrameIdentity){99});
    assert(epoch_copy != NULL);
    assert(var_epoch_suffix(epoch_copy->expr.elems[1]->var_id).word == 99);
    assert(var_base_id(epoch_copy->expr.elems[1]->var_id) == epoch_canonical_base);

    AtomId shared_child_ids[2] = {sym_id, var_id};
    AtomId shared_child_id = tu_expr_from_ids(&universe, shared_child_ids, 2);
    assert(shared_child_id != CETTA_ATOM_ID_NONE);
    AtomId shared_root_ids[4] = {
        sym_id,
        shared_child_id,
        shared_child_id,
        shared_child_id,
    };
    AtomId shared_root_id = tu_expr_from_ids(&universe, shared_root_ids, 4);
    assert(shared_root_id != CETTA_ATOM_ID_NONE);
    reset_test_counters();
    Atom *shared_copy =
        term_universe_copy_atom_epoch(&universe, &scratch, shared_root_id, (CettaFrameIdentity){123});
    assert(shared_copy != NULL);
    assert(shared_copy->kind == ATOM_EXPR);
    assert(shared_copy->expr.len == 4);
    assert(shared_copy->expr.elems[1] == shared_copy->expr.elems[2]);
    assert(shared_copy->expr.elems[2] == shared_copy->expr.elems[3]);
    Atom *copied_child = shared_copy->expr.elems[1];
    assert(copied_child->kind == ATOM_EXPR);
    assert(copied_child->expr.len == 2);
    assert(copied_child->expr.elems[1]->kind == ATOM_VAR);
    assert(var_epoch_suffix(copied_child->expr.elems[1]->var_id).word == 123);
    assert(var_base_id(copied_child->expr.elems[1]->var_id) ==
           var_base_id(var_load->var_id));
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_COPY_CALL) <= 1);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_COPY_NODE) <= 4);

    Space space;
    space_init_with_universe(&space, &universe);
    Atom *fresh = atom_symbol(&scratch, "fresh-space-add");
    reset_test_counters();
    space_add(&space, fresh);
    AtomId fresh_id = space_get_atom_id_at(&space, 0);
    assert(fresh_id != CETTA_ATOM_ID_NONE);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_INSERT) == 1);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_BYTE_ENTRY) == 1);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LAZY_DECODE) == 0);
    assert(term_universe_decoded_atom_at(&universe, fresh_id) == NULL);
    Atom *fresh_loaded = space_get_at(&space, 0);
    assert(fresh_loaded != NULL);
    assert(fresh_loaded == term_universe_decoded_atom_at(&universe, fresh_id));
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LAZY_DECODE) <= 1);

    Space hash_space;
    space_init_with_universe(&hash_space, &universe);
    hash_space.kind = SPACE_KIND_HASH;
    reset_test_counters();
    Atom *seen_head = atom_symbol(&scratch, "seen");
    Atom *seen_alpha = atom_symbol(&scratch, "alpha");
    Atom *seen_items[2] = {seen_head, seen_alpha};
    Atom *seen_atom = atom_expr(&scratch, seen_items, 2);
    space_add(&hash_space, seen_atom);
    AtomId seen_id = space_get_atom_id_at(&hash_space, 0);
    assert(seen_id != CETTA_ATOM_ID_NONE);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_BYTE_ENTRY) == 3);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LAZY_DECODE) == 0);
    term_universe_diag_reset(&universe);
    AtomId lookup_id = term_universe_lookup_atom_id(&universe, seen_atom);
    CettaTermUniverseDiagnostics lookup_diag =
        snapshot_term_universe_witnesses(&universe);
    assert(lookup_id == seen_id);
    assert(term_universe_lookup_expression_coordinates(
               &universe, seen_atom->expr.elems,
               seen_atom->expr.len) == seen_id);
    Atom *missing_seen_coordinates[2] = {
        seen_head,
        atom_symbol(&scratch, "missing-seen-coordinate"),
    };
    assert(term_universe_lookup_expression_coordinates(
               &universe, missing_seen_coordinates, 2u) ==
           CETTA_ATOM_ID_NONE);
    assert(term_universe_atom_id_eq(&universe, seen_id, seen_atom));
    assert(tu_hash32(&universe, seen_id) == atom_hash(seen_atom));
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LAZY_DECODE) == 0);
    assert(lookup_diag.lazy_decode_count == 0);
    /* Both leaves are symbols, found by their record header: no legacy
     * hash is recomputed. */
    assert(lookup_diag.legacy_hash_recompute_count == 0);

    Space admit_space;
    space_init_with_universe(&admit_space, &universe);
    Atom *seen_cached = term_universe_get_atom(&universe, seen_id);
    assert(seen_cached != NULL);
    reset_term_universe_witnesses(&universe);
    assert(space_admit_atom(&admit_space, NULL, seen_cached));
    CettaTermUniverseDiagnostics admit_diag =
        snapshot_term_universe_witnesses(&universe);
    assert(space_get_atom_id_at(&admit_space, 0) == seen_id);
    assert(admit_diag.direct_constructor_leaf_hits == 0);
    assert(admit_diag.direct_constructor_expr_hits == 0);
    assert(admit_diag.legacy_top_down_stable_admissions == 0);
    assert(admit_diag.direct_lookup_hits == 0);
    assert(admit_diag.direct_lookup_misses == 0);
    assert(admit_diag.lazy_decode_count == 0);
    assert(admit_diag.legacy_hash_recompute_count == 0);

    DiscNode *disc = disc_node_new();
    assert(disc_insert_id(disc, &universe, seen_id, 77));
    CettaIndex *disc_matches = NULL;
    CettaIndex disc_nmatches = 0;
    CettaIndex disc_cap = 0;
    disc_lookup(disc, seen_atom, &disc_matches, &disc_nmatches, &disc_cap);
    assert(disc_nmatches == 1);
    assert(disc_cap >= disc_nmatches);
    assert(disc_matches != NULL);
    assert(disc_matches[0] == 77);
    free(disc_matches);
    disc_matches = NULL;
    disc_nmatches = 0u;
    disc_cap = 0u;
    assert(seen_atom->kind == ATOM_EXPR);
    disc_lookup_expression_coordinates(
        disc, seen_atom->expr.elems, seen_atom->expr.len,
        &disc_matches, &disc_nmatches, &disc_cap);
    assert(disc_nmatches == 1u);
    assert(disc_matches != NULL);
    assert(disc_matches[0] == 77u);
    free(disc_matches);
    disc_node_free(disc);

    /* A rigid path can be summarized by its occurrence-bearing leaf without
     * materializing a candidate vector.  Duplicate atoms remain duplicate
     * occurrences, a missing rigid edge is an exact zero, and any overlapping
     * stored wildcard makes the aggregate conservatively decline. */
    DiscNode *rigid_count_disc = disc_node_new();
    disc_insert(rigid_count_disc, seen_atom, 3u);
    disc_insert(rigid_count_disc, seen_atom, 9u);
    CettaIndex rigid_count = 0u;
    assert(disc_count_rigid_exact_path(
        rigid_count_disc, seen_atom, &rigid_count));
    assert(rigid_count == 2u);
    assert(disc_count_rigid_exact_expression_coordinates(
        rigid_count_disc, seen_atom->expr.elems,
        seen_atom->expr.len, &rigid_count));
    assert(rigid_count == 2u);
    Atom *missing_items[2] = {
        seen_head,
        atom_symbol(&scratch, "missing-rigid-path"),
    };
    Atom *missing_rigid = atom_expr(&scratch, missing_items, 2u);
    assert(disc_count_rigid_exact_path(
        rigid_count_disc, missing_rigid, &rigid_count));
    assert(rigid_count == 0u);
    assert(disc_count_rigid_exact_expression_coordinates(
        rigid_count_disc, missing_rigid->expr.elems,
        missing_rigid->expr.len, &rigid_count));
    assert(rigid_count == 0u);
    Atom *wildcard_items[2] = {
        seen_head,
        atom_var(&scratch, "$wildcard"),
    };
    disc_insert(
        rigid_count_disc,
        atom_expr(&scratch, wildcard_items, 2u), 12u);
    assert(!disc_count_rigid_exact_path(
        rigid_count_disc, seen_atom, &rigid_count));
    assert(!disc_count_rigid_exact_expression_coordinates(
        rigid_count_disc, seen_atom->expr.elems,
        seen_atom->expr.len, &rigid_count));
    disc_node_free(rigid_count_disc);

    /* A trie position may begin as any singleton coordinate and later promote
     * to a heterogeneous branch set.  Exact queries must continue to include
     * a stored variable branch, while a query variable observes every stored
     * occurrence.  Stable-coordinate transport preserves that behavior after
     * both renumbering and removal. */
    DiscNode *mixed_disc = disc_node_new();
    Atom *mixed_symbol = atom_symbol(&scratch, "mixed-symbol");
    Atom *mixed_expression_item = atom_symbol(&scratch, "mixed-child");
    Atom *mixed_expression_items[1] = {mixed_expression_item};
    Atom *mixed_expression = atom_expr(
        &scratch, mixed_expression_items, 1u);
    Atom *mixed_integer = atom_int(&scratch, 41);
    Atom *mixed_variable = atom_var(&scratch, "$mixed");
    Atom *mixed_coordinates[4] = {
        mixed_symbol,
        mixed_expression,
        mixed_integer,
        mixed_variable,
    };
    for (CettaIndex first = 0u; first < 4u; first++) {
        DiscNode *promotion_disc = disc_node_new();
        for (CettaIndex offset = 0u; offset < 4u; offset++) {
            CettaIndex coordinate = (first + offset) % 4u;
            disc_insert(
                promotion_disc, mixed_coordinates[coordinate],
                31u + coordinate);
        }
        CettaIndex *promotion_matches = NULL;
        CettaIndex promotion_match_count = 0u;
        CettaIndex promotion_match_cap = 0u;
        disc_lookup(
            promotion_disc, atom_var(&scratch, "$promotion-query"),
            &promotion_matches, &promotion_match_count,
            &promotion_match_cap);
        assert(promotion_match_count == 4u);
        bool promotion_seen[4] = {false, false, false, false};
        for (CettaIndex index = 0u;
             index < promotion_match_count; index++) {
            assert(promotion_matches[index] >= 31u &&
                   promotion_matches[index] < 35u);
            promotion_seen[promotion_matches[index] - 31u] = true;
        }
        for (CettaIndex index = 0u; index < 4u; index++)
            assert(promotion_seen[index]);
        free(promotion_matches);
        disc_node_free(promotion_disc);
    }
    disc_insert(mixed_disc, mixed_symbol, 21u);
    disc_insert(mixed_disc, mixed_expression, 22u);
    disc_insert(mixed_disc, mixed_integer, 23u);
    disc_insert(mixed_disc, mixed_variable, 24u);

    CettaIndex *mixed_matches = NULL;
    CettaIndex mixed_match_count = 0u;
    CettaIndex mixed_match_cap = 0u;
    disc_lookup(mixed_disc, mixed_symbol, &mixed_matches,
                &mixed_match_count, &mixed_match_cap);
    assert(mixed_match_count == 2u);
    bool saw_mixed_symbol = false;
    bool saw_mixed_variable = false;
    for (CettaIndex i = 0u; i < mixed_match_count; i++) {
        saw_mixed_symbol = saw_mixed_symbol || mixed_matches[i] == 21u;
        saw_mixed_variable = saw_mixed_variable || mixed_matches[i] == 24u;
    }
    assert(saw_mixed_symbol && saw_mixed_variable);
    free(mixed_matches);

    mixed_matches = NULL;
    mixed_match_count = 0u;
    mixed_match_cap = 0u;
    disc_lookup(mixed_disc, atom_var(&scratch, "$query"),
                &mixed_matches, &mixed_match_count, &mixed_match_cap);
    assert(mixed_match_count == 4u);
    free(mixed_matches);

    CettaIndex mixed_transport[25];
    for (CettaIndex i = 0u; i < 25u; i++)
        mixed_transport[i] = SPACE_OCCURRENCE_COORDINATE_REMOVED;
    mixed_transport[21] = 3u;
    mixed_transport[23] = 1u;
    mixed_transport[24] = 2u;
    assert(disc_transport_stable_coordinates(
               mixed_disc, mixed_transport, 25u) == 1u);

    mixed_matches = NULL;
    mixed_match_count = 0u;
    mixed_match_cap = 0u;
    disc_lookup(mixed_disc, mixed_expression, &mixed_matches,
                &mixed_match_count, &mixed_match_cap);
    assert(mixed_match_count == 1u && mixed_matches[0] == 2u);
    free(mixed_matches);

    mixed_matches = NULL;
    mixed_match_count = 0u;
    mixed_match_cap = 0u;
    disc_lookup(mixed_disc, mixed_integer, &mixed_matches,
                &mixed_match_count, &mixed_match_cap);
    assert(mixed_match_count == 2u);
    bool saw_mixed_integer = false;
    saw_mixed_variable = false;
    for (CettaIndex i = 0u; i < mixed_match_count; i++) {
        saw_mixed_integer = saw_mixed_integer || mixed_matches[i] == 1u;
        saw_mixed_variable = saw_mixed_variable || mixed_matches[i] == 2u;
    }
    assert(saw_mixed_integer && saw_mixed_variable);
    free(mixed_matches);
    disc_node_free(mixed_disc);

    /* Integer discrimination promotes from a small linear branch set to an
     * open-addressed table.  Exercise positive, negative, duplicate, extreme,
     * and wildcard observations across several resize/collision regimes. */
    DiscNode *integer_disc = disc_node_new();
    for (int64_t value = 0; value < 256; value++) {
        Atom *integer = atom_int(&scratch, value);
        AtomId integer_id = term_universe_store_atom_id(
            &universe, NULL, integer);
        assert(integer_id != CETTA_ATOM_ID_NONE);
        assert(disc_insert_id(
            integer_disc, &universe, integer_id, (CettaIndex)value));
    }
    Atom *minimum_integer = atom_int(&scratch, INT64_MIN);
    Atom *maximum_integer = atom_int(&scratch, INT64_MAX);
    AtomId minimum_integer_id = term_universe_store_atom_id(
        &universe, NULL, minimum_integer);
    AtomId maximum_integer_id = term_universe_store_atom_id(
        &universe, NULL, maximum_integer);
    assert(disc_insert_id(
        integer_disc, &universe, minimum_integer_id, 256u));
    assert(disc_insert_id(
        integer_disc, &universe, maximum_integer_id, 257u));
    AtomId duplicate_integer_id = term_universe_store_atom_id(
        &universe, NULL, atom_int(&scratch, 17));
    assert(disc_insert_id(
        integer_disc, &universe, duplicate_integer_id, 258u));

    CettaIndex integer_rigid_count = 0u;
    assert(disc_count_rigid_exact_path(
        integer_disc, atom_int(&scratch, 17), &integer_rigid_count));
    assert(integer_rigid_count == 2u);
    assert(disc_count_rigid_exact_path(
        integer_disc, atom_int(&scratch, -1), &integer_rigid_count));
    assert(integer_rigid_count == 0u);
    assert(!disc_count_rigid_exact_path(
        integer_disc, atom_var(&scratch, "$rigid-count-open"),
        &integer_rigid_count));

    for (int64_t value = 0; value < 256; value++) {
        CettaIndex *integer_matches = NULL;
        CettaIndex integer_match_count = 0u;
        CettaIndex integer_match_cap = 0u;
        disc_lookup(integer_disc, atom_int(&scratch, value),
                    &integer_matches, &integer_match_count,
                    &integer_match_cap);
        assert(integer_match_count == (value == 17 ? 2u : 1u));
        bool saw_primary = false;
        bool saw_duplicate = false;
        for (CettaIndex i = 0u; i < integer_match_count; i++) {
            saw_primary = saw_primary ||
                integer_matches[i] == (CettaIndex)value;
            saw_duplicate = saw_duplicate ||
                integer_matches[i] == 258u;
        }
        assert(saw_primary);
        assert(saw_duplicate == (value == 17));
        free(integer_matches);
    }
    CettaIndex *integer_matches = NULL;
    CettaIndex integer_match_count = 0u;
    CettaIndex integer_match_cap = 0u;
    disc_lookup(integer_disc, atom_int(&scratch, INT64_MIN),
                &integer_matches, &integer_match_count,
                &integer_match_cap);
    assert(integer_match_count == 1u && integer_matches[0] == 256u);
    free(integer_matches);
    integer_matches = NULL;
    integer_match_count = 0u;
    integer_match_cap = 0u;
    disc_lookup(integer_disc, atom_int(&scratch, INT64_MAX),
                &integer_matches, &integer_match_count,
                &integer_match_cap);
    assert(integer_match_count == 1u && integer_matches[0] == 257u);
    free(integer_matches);
    integer_matches = NULL;
    integer_match_count = 0u;
    integer_match_cap = 0u;
    disc_lookup(integer_disc, atom_int(&scratch, -1),
                &integer_matches, &integer_match_count,
                &integer_match_cap);
    assert(integer_match_count == 0u);
    free(integer_matches);
    integer_matches = NULL;
    integer_match_count = 0u;
    integer_match_cap = 0u;
    disc_lookup(integer_disc, atom_var(&scratch, "$integer"),
                &integer_matches, &integer_match_count,
                &integer_match_cap);
    assert(integer_match_count == 259u);
    free(integer_matches);
    disc_node_free(integer_disc);

    SubstTree stree;
    stree_init(&stree);
    assert(stree_insert_id(&stree, &universe, seen_id, 88));
    CettaIndex *direct_atoms = NULL;
    CettaIndex ndirect = 0u, cdirect = 0u;
    stree_query_bucket(&stree.buckets[stree_head_hash(tu_head_sym(&universe, seen_id))],
                       &scratch, seen_atom, &direct_atoms, &ndirect, &cdirect);
    assert(ndirect == 1u && direct_atoms[0] == 88u);
    free(direct_atoms);
    stree_free(&stree);

    hash_space.exact_idx_dirty = true;
    cetta_runtime_stats_set(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LAZY_DECODE, 0);
    uint32_t *matches = NULL;
    uint32_t nmatches = space_exact_match_indices(&hash_space, seen_atom, &matches);
    assert(nmatches == 1);
    assert(matches != NULL);
    assert(matches[0] == 0);
    free(matches);
    assert(test_counter(CETTA_RUNTIME_COUNTER_HASH_SPACE_EXACT_LOOKUP) == 1);
    assert(test_counter(CETTA_RUNTIME_COUNTER_HASH_SPACE_EXACT_HIT) == 1);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LAZY_DECODE) == 0);

    Space typed_space;
    space_init_with_universe(&typed_space, &universe);
    typed_space.kind = SPACE_KIND_HASH;
    Atom *annotation_items[3] = {
        atom_symbol_id(&scratch, g_builtin_syms.colon),
        atom_symbol_id(&scratch, alpha_sym),
        atom_symbol_id(&scratch, tag_sym),
    };
    Atom *annotation = atom_expr(&scratch, annotation_items, 3);
    reset_test_counters();
    space_add(&typed_space, annotation);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LAZY_DECODE) == 0);
    typed_space.ty_idx_dirty = true;
    reset_test_counters();
    Atom **typed_results = NULL;
    uint32_t ntyped = get_atom_types(&typed_space, &scratch,
                                     atom_symbol_id(&scratch, alpha_sym),
                                     &typed_results);
    assert(ntyped == 1);
    assert(typed_results != NULL);
    assert(atom_is_symbol_id(typed_results[0], tag_sym));
    free(typed_results);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TY_INDEX_REBUILD) <= 1);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LAZY_DECODE) == 0);

    SymbolId foo_sym = symbol_intern_cstr(&symbols, "foo");
    SymbolId a_sym = symbol_intern_cstr(&symbols, "A");
    SymbolId b_sym = symbol_intern_cstr(&symbols, "B");
    Space equation_space;
    space_init_with_universe(&equation_space, &universe);
    equation_space.kind = SPACE_KIND_HASH;
    Atom *lhs_items[2] = {
        atom_symbol_id(&scratch, foo_sym),
        atom_symbol_id(&scratch, a_sym),
    };
    Atom *lhs_atom = atom_expr(&scratch, lhs_items, 2);
    Atom *equation_items[3] = {
        atom_symbol_id(&scratch, g_builtin_syms.equals),
        lhs_atom,
        atom_symbol_id(&scratch, b_sym),
    };
    Atom *equation = atom_expr(&scratch, equation_items, 3);
    reset_test_counters();
    space_add(&equation_space, equation);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LAZY_DECODE) == 0);
    equation_space.eq_idx_dirty = true;
    reset_test_counters();
    assert(space_equations_may_match_known_head(&equation_space, foo_sym));
    assert(test_counter(CETTA_RUNTIME_COUNTER_EQ_INDEX_REBUILD) <= 1);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LAZY_DECODE) == 0);
    QueryResults eq_results;
    query_results_init(&eq_results);
    reset_test_counters();
    query_equations(&equation_space, lhs_atom, &scratch, &eq_results);
    assert(eq_results.len == 1);
    assert(atom_is_symbol_id(eq_results.items[0].result, b_sym));
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LAZY_DECODE) == 0);
    query_results_free(&eq_results);

    /* Membership of a ground atom is answered by the exact index. */
    bool coordinate_existence_applicable = false;
    assert(space_match_exists_ground_exact(
        &hash_space, seen_atom, &coordinate_existence_applicable));
    assert(coordinate_existence_applicable);
    Atom *seen_arguments[1] = {seen_alpha};
    assert(term_universe_lookup_symbol_application(
               &universe, atom_symbol_current_id(seen_head), seen_arguments, 1u) == seen_id);
    assert(space_contains_exact_symbol_application(
        &hash_space, atom_symbol_current_id(seen_head), seen_arguments, 1u,
        &coordinate_existence_applicable));
    assert(coordinate_existence_applicable);
    Atom *missing_seen_arguments[1] = {missing_seen_coordinates[1]};
    assert(!space_contains_exact_symbol_application(
        &hash_space, atom_symbol_current_id(seen_head), missing_seen_arguments, 1u,
        &coordinate_existence_applicable));
    assert(coordinate_existence_applicable);
    Atom *open_seen_arguments[1] = {
        atom_var(&scratch, "$open-seen-argument"),
    };
    assert(!space_contains_exact_symbol_application(
        &hash_space, atom_symbol_current_id(seen_head), open_seen_arguments, 1u,
        &coordinate_existence_applicable));
    assert(!coordinate_existence_applicable);
    assert(!space_match_exists_ground_exact(
        &hash_space, atom_expr(&scratch, missing_seen_coordinates, 2u),
        &coordinate_existence_applicable));
    assert(coordinate_existence_applicable);
    /* A present atom matches its own occurrence, whatever atoms with
     * variables the space also holds. */
    Atom *open_seen_items[2] = {
        seen_head,
        atom_var(&scratch, "$stored-seen-value"),
    };
    space_add(&hash_space, atom_expr(&scratch, open_seen_items, 2u));
    assert(space_match_exists_ground_exact(
        &hash_space, seen_atom, &coordinate_existence_applicable));
    assert(coordinate_existence_applicable);

    /* A term the universe keeps without a record is decoded and filed: the
     * trie offers it to a query of its own shape. */
    DiscNode *fallback_disc = disc_node_new();
    assert(disc_insert_id(fallback_disc, &universe, boxed_id, 99));
    CettaIndex *fallback_found = NULL;
    CettaIndex fallback_len = 0u, fallback_cap = 0u;
    disc_lookup(fallback_disc, boxed, &fallback_found, &fallback_len,
                &fallback_cap);
    assert(fallback_len == 1u && fallback_found[0] == 99u);
    free(fallback_found);
    disc_node_free(fallback_disc);

    SubstTree fallback_stree;
    stree_init(&fallback_stree);
    assert(!stree_insert_id(&fallback_stree, &universe, boxed_id, 99));
    stree_free(&fallback_stree);

    space_free(&equation_space);
    space_free(&typed_space);
    space_free(&admit_space);
    space_free(&hash_space);
    space_free(&space);
    space_free(&stdlib_space);
    space_free(&box_space);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
    test_bigint_epochs();
#if CETTA_BUILD_WITH_GMP
    test_integer_payloads();
    test_recycled_integer_values();
#if CETTA_PACK_NUMERALS
    test_integer_images();
#endif
#endif
    g_var_intern = NULL;
    var_intern_free(&var_intern);
    g_symbols = NULL;
    symbol_table_free(&symbols);

    puts("PASS: term universe store abi");
    return 0;
}
