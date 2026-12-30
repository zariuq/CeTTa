#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "space.h"
#include "space_match_backend.h"
#include "space_path_index.h"
#include "stats.h"
#include "symbol.h"

static void init_symbols(SymbolTable *symbols) {
    symbol_table_init(symbols);
    symbol_table_init_builtins(symbols, &g_builtin_syms);
    g_symbols = symbols;
    g_hashcons = NULL;
    g_var_intern = NULL;
}

static Atom *binary(Arena *arena, SymbolId head, Atom *left, Atom *right) {
    Atom *items[3] = {
        atom_symbol_id(arena, head),
        left,
        right,
    };
    return atom_expr(arena, items, 3u);
}

static Atom *edge_value(Arena *arena, SymbolId edge, int64_t value) {
    return binary(arena, edge, atom_int(arena, value),
                  atom_int(arena, value + 1000));
}

static AtomId store_atom(TermUniverse *universe, Atom *atom) {
    AtomId id = term_universe_store_atom_id(universe, NULL, atom);
    assert(id != CETTA_ATOM_ID_NONE);
    return id;
}

static void assert_atom_ids(const Space *space, const AtomId *expected,
                            CettaCount expected_len) {
    assert(space_length64(space) == expected_len);
    for (CettaIndex i = 0u; i < expected_len; i++)
        assert(space_get_atom_id_at64(space, i) == expected[i]);
}

static void assert_query_indices_and_integer_bindings(
        Space *space, Arena *scratch, Atom *query,
        const CettaIndex *expected, CettaIndex expected_len,
        Atom *variable, const int64_t *values) {
    SubstMatchSet matches;
    space_match_backend_query(space, scratch, query, &matches);
    CettaIndex completed = 0u;
    for (CettaIndex i = 0u; i < matches.len; i++) {
        /* A backend can return deferred candidate atoms. Complete them by
         * the public consumer contract before comparing answer occurrences. */
        Bindings bindings;
        bindings_init(&bindings);
        if (!space_subst_match_with_seed(
                space, query, &matches.items[i], NULL, scratch, &bindings)) {
            bindings_free(&bindings);
            continue;
        }
        assert(completed < expected_len);
        assert(matches.items[i].atom_idx == expected[completed]);
        assert(matches.items[i].atom_idx < space_length64(space));
        if (variable) {
            Atom *value = bindings_apply(&bindings, scratch, variable);
            assert(value && value->kind == ATOM_GROUNDED &&
                   value->ground.gkind == GV_INT &&
                   value->ground.ival == values[completed]);
        }
        completed++;
        bindings_free(&bindings);
    }
    assert(completed == expected_len);
    smset_free(&matches);
}

static void assert_query_indices(Space *space, Arena *scratch, Atom *query,
                                 const CettaIndex *expected,
                                 CettaIndex expected_len) {
    assert_query_indices_and_integer_bindings(
        space, scratch, query, expected, expected_len, NULL, NULL);
}

static void realize_both_indexes(Space *space, Arena *scratch, Atom *query) {
    space_match_native_ensure_trie(space);
    CettaIndex *candidates = NULL;
    CettaIndex candidate_len =
        space_match_backend_candidates64(space, query, &candidates);
    assert(candidate_len != 0u);
    for (CettaIndex i = 0u; i < candidate_len; i++)
        assert(candidates[i] < space_length64(space));
    free(candidates);

    /* The substitution tree is rented: queries answer from the trie's
     * candidates until those have cost as many matches as the space has
     * atoms, and then it is built.  A space of an ordered kind answers every
     * query from candidates in its order and never reads the tree, so the
     * trie is its one index.  The bags below are hash spaces, which read
     * the tree and keep no facts as dense relations. */
    CettaCount atom_count = space_length64(space);
    for (CettaCount query_count = 0u;
         query_count <= atom_count && !space->match_backend.native.stree;
         query_count++) {
        SubstMatchSet matches;
        space_match_backend_query(space, scratch, query, &matches);
        smset_free(&matches);
    }
    assert(space->match_backend.native.match_trie != NULL);
    assert(!space->match_backend.native.match_trie_dirty);
    if (space_is_ordered(space)) {
        assert(space->match_backend.native.stree == NULL);
        return;
    }
    assert(space->match_backend.native.stree != NULL);
    assert(!space->match_backend.native.stree_dirty);
}

static void test_duplicate_order_and_open_patterns(
        TermUniverse *universe, Arena *scratch) {
    Space space;
    SymbolId edge = symbol_intern_cstr(g_symbols, "transport-edge");
    SymbolId open = symbol_intern_cstr(g_symbols, "transport-open");
    SymbolId a = symbol_intern_cstr(g_symbols, "transport-a");
    SymbolId b = symbol_intern_cstr(g_symbols, "transport-b");
    SymbolId tail = symbol_intern_cstr(g_symbols, "transport-tail");
    SymbolId x_spelling = symbol_intern_cstr(g_symbols, "transport-x");
    AtomId source[24];

    for (CettaIndex i = 0u; i < 20u; i++) {
        int64_t value = (i == 2u || i == 3u) ? 7 : (int64_t)(100u + i);
        source[i] = store_atom(universe, edge_value(scratch, edge, value));
    }
    Atom *x = atom_var_with_spelling(scratch, x_spelling, var_id_from_base(UINT64_C(70001)));
    source[20] = store_atom(universe, binary(scratch, open, x, x));
    source[21] = store_atom(
        universe, binary(scratch, open, x, atom_symbol_id(scratch, tail)));
    source[22] = store_atom(
        universe, binary(scratch, open, atom_symbol_id(scratch, a),
                         atom_symbol_id(scratch, a)));
    source[23] = store_atom(
        universe, binary(scratch, open, atom_symbol_id(scratch, a),
                         atom_symbol_id(scratch, b)));

    space_init_with_universe(&space, universe);
    space.kind = SPACE_KIND_HASH;
    for (CettaIndex i = 0u; i < 24u; i++)
        space_add_atom_id(&space, source[i]);

    Atom *edge7 = edge_value(scratch, edge, 7);
    realize_both_indexes(&space, scratch, edge7);

    uint8_t remove_mask[24] = {0};
    remove_mask[1] = 1u;
    remove_mask[2] = 1u;
    remove_mask[5] = 1u;
    remove_mask[21] = 1u;
    CettaCount removed = 0u;
    assert(space_remove_occurrence_mask_stable(
        &space, remove_mask, 24u, &removed));
    assert(removed == 4u);

    AtomId expected[20];
    CettaIndex target = 0u;
    for (CettaIndex source_index = 0u; source_index < 24u; source_index++) {
        if (remove_mask[source_index] == 0u)
            expected[target++] = source[source_index];
    }
    assert(target == 20u);
    assert_atom_ids(&space, expected, 20u);
    assert(space.match_backend.native.match_trie != NULL);
    assert(!space.match_backend.native.match_trie_dirty);
    assert(space.match_backend.native.match_trie_stale_occurrences == 4u);
    assert(space.match_backend.native.stree != NULL);
    assert(!space.match_backend.native.stree_dirty);
    assert(space.match_backend.native.stree_stale_occurrences == 4u);

    CettaIndex edge7_indices[] = {1u};
    assert_query_indices(&space, scratch, edge7, edge7_indices, 1u);
    Atom *open_aa = binary(
        scratch, open, atom_symbol_id(scratch, a),
        atom_symbol_id(scratch, a));
    CettaIndex open_aa_indices[] = {17u, 18u};
    assert_query_indices(&space, scratch, open_aa, open_aa_indices, 2u);

    CettaIndex *candidates = NULL;
    CettaIndex candidate_len =
        space_match_backend_candidates64(&space, edge7, &candidates);
    assert(candidate_len == 1u);
    assert(candidates[0] == 1u);
    free(candidates);

    uint8_t retain_all[20] = {0};
    uint64_t revision = space.revision;
    removed = 99u;
    assert(space_remove_occurrence_mask_stable(
        &space, retain_all, 20u, &removed));
    assert(removed == 0u);
    assert(space.revision == revision);
    assert_atom_ids(&space, expected, 20u);

    CettaIndex invalid_map[20];
    for (CettaIndex i = 0u; i < 20u; i++)
        invalid_map[i] = i;
    invalid_map[0] = 1u;
    invalid_map[1] = 0u;
    SpaceStableOccurrenceTransport invalid = {
        .source_to_target = invalid_map,
        .source_len = 20u,
        .target_len = 20u,
    };
    assert(space_match_backend_transport_stable_occurrence_coordinates(
               &space, &invalid) == SPACE_BACKEND_BATCH_ERROR);
    assert_query_indices(&space, scratch, edge7, edge7_indices, 1u);

    space_free(&space);
}

static void test_remove_all_releases_small_indexes(
        TermUniverse *universe, Arena *scratch) {
    Space space;
    SymbolId edge = symbol_intern_cstr(g_symbols, "transport-all-edge");
    Atom *query = edge_value(scratch, edge, 3);
    space_init_with_universe(&space, universe);
    space.kind = SPACE_KIND_HASH;
    for (CettaIndex i = 0u; i < 24u; i++)
        space_add_atom_id(
            &space, store_atom(universe, edge_value(scratch, edge, (int64_t)i)));
    realize_both_indexes(&space, scratch, query);

    uint8_t remove_all[24];
    memset(remove_all, 1, sizeof(remove_all));
    CettaCount removed = 0u;
    assert(space_remove_occurrence_mask_stable(
        &space, remove_all, 24u, &removed));
    assert(removed == 24u);
    assert(space_length64(&space) == 0u);
    assert(space.match_backend.native.match_trie == NULL);
    assert(!space.match_backend.native.match_trie_dirty);
    assert(space.match_backend.native.stree == NULL);
    assert(!space.match_backend.native.stree_dirty);
    space_free(&space);
}

static void test_queue_linearization(
        TermUniverse *universe, Arena *scratch) {
    Space space;
    SymbolId edge = symbol_intern_cstr(g_symbols, "transport-queue-edge");
    AtomId source[24];
    space_init_with_universe(&space, universe);
    space.kind = SPACE_KIND_QUEUE;
    for (CettaIndex i = 0u; i < 24u; i++) {
        source[i] = store_atom(
            universe, edge_value(scratch, edge, (int64_t)i));
        space_add_atom_id(&space, source[i]);
    }
    Atom *discarded = NULL;
    assert(space_pop(&space, &discarded));
    assert(space.native.start == 1u);
    Atom *query = edge_value(scratch, edge, 13);
    realize_both_indexes(&space, scratch, query);

    uint8_t remove_mask[23] = {0};
    remove_mask[2] = 1u;
    remove_mask[11] = 1u;
    remove_mask[22] = 1u;
    CettaCount removed = 0u;
    assert(space_remove_occurrence_mask_stable(
        &space, remove_mask, 23u, &removed));
    assert(removed == 3u);
    assert(space.native.start == 0u);

    AtomId expected[20];
    CettaIndex target = 0u;
    for (CettaIndex logical = 0u; logical < 23u; logical++) {
        if (remove_mask[logical] == 0u)
            expected[target++] = source[logical + 1u];
    }
    assert_atom_ids(&space, expected, 20u);
    CettaIndex query_indices[] = {10u};
    assert_query_indices(&space, scratch, query, query_indices, 1u);
    space_free(&space);
}

static void test_partial_remove_releases_small_indexes(
        TermUniverse *universe, Arena *scratch) {
    Space space;
    SymbolId edge = symbol_intern_cstr(g_symbols, "partial-small-edge");
    space_init_with_universe(&space, universe);
    space.kind = SPACE_KIND_HASH;
    for (int64_t i = 0; i < 24; i++)
        space_add_atom_id(&space, store_atom(universe, edge_value(scratch, edge, i)));
    Atom *remaining = edge_value(scratch, edge, 23);
    realize_both_indexes(&space, scratch, remaining);
    uint8_t mask[24];
    memset(mask, 1, sizeof(mask));
    mask[23] = 0;
    CettaCount removed = 0;
    assert(space_remove_occurrence_mask_stable(&space, mask, 24, &removed));
    assert(removed == 23 && space_length64(&space) == 1);
    assert(space.match_backend.native.match_trie == NULL);
    assert(space.match_backend.native.stree == NULL);
    CettaIndex expected[] = {0};
    assert_query_indices(&space, scratch, remaining, expected, 1);
    space_free(&space);
}

static Atom *shared_tree(Arena *arena, unsigned depth, unsigned width, Atom *leaf) {
    assert(width <= 32u);
    Atom *items[33];
    items[0] = atom_symbol(arena, "bounded-index-node");
    for (unsigned level = 0; level < depth; level++) {
        for (unsigned i = 1; i <= width; i++)
            items[i] = leaf;
        leaf = atom_expr(arena, items, width + 1u);
    }
    return leaf;
}

static void test_bounded_graph_index(TermUniverse *universe, Arena *scratch) {
    /* Depth and total expansion are independent controls: 32^6 occurrences
     * cannot be bounded by a depth cutoff of eight alone. */
    const unsigned depths[] = {18u, 6u};
    const unsigned widths[] = {2u, 32u};
    for (unsigned specimen = 0; specimen < 2u; specimen++) {
        Space space;
        space_init_with_universe(&space, universe);
        space.kind = SPACE_KIND_QUEUE;
        Atom *shared = shared_tree(scratch, depths[specimen], widths[specimen],
                                  atom_symbol(scratch, "bounded-index-leaf"));
        SymbolId head = symbol_intern_cstr(g_symbols, "bounded-index-atom");
        SymbolId end = symbol_intern_cstr(g_symbols, "bounded-index-end");
        Atom *wanted = binary(scratch, head, shared,
                             binary(scratch, end,
                               shared_tree(scratch, 2u, 32u, atom_int(scratch, 7)),
                               atom_int(scratch, 8)));
        for (int64_t i = 0; i < 24; i++) {
            Atom *atom = (i == 2 || i == 17) ? wanted :
                binary(scratch, head, shared,
                       binary(scratch, end,
                         shared_tree(scratch, 2u, 32u, atom_int(scratch, i + 100)),
                         atom_int(scratch, 8)));
            AtomId id = term_universe_store_atom_id_from_source_arena(
                universe, NULL, scratch, atom);
            assert(id != CETTA_ATOM_ID_NONE);
            space_add_atom_id(&space, id);
        }
        space_match_native_ensure_trie(&space);
        CettaIndex *candidates = NULL;
        CettaIndex count = space_match_backend_candidates64(&space, wanted, &candidates);
        bool first = false, second = false;
        for (CettaIndex i = 0; i < count; i++) {
            if (i) assert(candidates[i - 1] < candidates[i]);
            first |= candidates[i] == 2u;
            second |= candidates[i] == 17u;
        }
        assert(first && second);
        /* The wide graph exhausts the budget before the final discriminator.
         * False candidates must be filtered, never counted as answers. */
        if (specimen == 1u) assert(count > 2u);
        free(candidates);
        CettaIndex expected[] = {2u, 17u};
        assert_query_indices(&space, scratch, wanted, expected, 2u);
        uint64_t answers = UINT64_MAX;
        CettaIndex examined = 0;
        assert(!space_match_count_flat_linear64(&space, scratch, wanted, &answers, &examined));
        CettaIndex direct_count = UINT64_MAX;
        assert(!disc_count_rigid_exact_path(space.match_backend.native.match_trie,
                                           wanted, &direct_count));
        space_free(&space);
    }
}

static void test_repeated_churn_is_amortized(
        TermUniverse *universe, Arena *scratch) {
    Space space;
    SymbolId edge = symbol_intern_cstr(g_symbols, "transport-churn-edge");
    AtomId expected[24];
    space_init_with_universe(&space, universe);
    space.kind = SPACE_KIND_HASH;
    for (CettaIndex i = 0u; i < 24u; i++) {
        expected[i] = store_atom(
            universe, edge_value(scratch, edge, (int64_t)i));
        space_add_atom_id(&space, expected[i]);
    }
    realize_both_indexes(
        &space, scratch, edge_value(scratch, edge, 23));

    for (CettaIndex round = 0u; round < 72u; round++) {
        uint8_t remove_first[24] = {0};
        remove_first[0] = 1u;
        CettaCount removed = 0u;
        assert(space_remove_occurrence_mask_stable(
            &space, remove_first, 24u, &removed));
        assert(removed == 1u);
        memmove(expected, expected + 1u, sizeof(expected[0]) * 23u);

        int64_t value = (int64_t)(1000u + round);
        Atom *latest = edge_value(scratch, edge, value);
        expected[23] = store_atom(universe, latest);
        space_add_atom_id(&space, expected[23]);
        assert_atom_ids(&space, expected, 24u);

        CettaIndex latest_index[] = {23u};
        assert_query_indices(
            &space, scratch, latest, latest_index, 1u);
        CettaIndex *candidates = NULL;
        CettaIndex candidate_len =
            space_match_backend_candidates64(&space, latest, &candidates);
        assert(candidate_len == 1u);
        assert(candidates[0] == 23u);
        free(candidates);
        assert(!space.match_backend.native.match_trie_dirty);
        assert(!space.match_backend.native.stree_dirty);
        assert(space.match_backend.native.match_trie_stale_occurrences <
               space_length64(&space));
        assert(space.match_backend.native.stree_stale_occurrences <
               space_length64(&space));
    }
    assert_atom_ids(&space, expected, 24u);
    space_free(&space);
}

static void assert_trie_matches_ground_atoms(
        DiscNode *trie, Atom *const *atoms, CettaIndex len,
        Atom *const *queries, CettaIndex query_count) {
    for (CettaIndex q = 0u; q < query_count; q++) {
        CettaIndex *actual = NULL, count = 0u, capacity = 0u;
        disc_lookup(trie, queries[q], &actual, &count, &capacity);
        CettaIndex found = 0u;
        for (CettaIndex i = 0u; i < len; i++) {
            if (!atom_eq(atoms[i], queries[q]))
                continue;
            assert(found < count && actual[found] == i);
            found++;
        }
        assert(found == count);
        CettaIndex counted = UINT64_MAX;
        assert(disc_count_rigid_exact_path(trie, queries[q], &counted));
        assert(counted == found);
        free(actual);
    }
}

static void test_leaf_registry_against_ground_atoms(Arena *scratch) {
    enum { QUERY_COUNT = 128, ATOM_CAPACITY = 256 };
    Atom *queries[QUERY_COUNT];
    for (unsigned i = 0u; i < QUERY_COUNT; i++) {
        if (i % 4u == 0u) {
            queries[i] = atom_int(scratch, (int64_t)i);
        } else if (i % 4u == 1u) {
            char name[64];
            snprintf(name, sizeof(name), "coordinate-registry-symbol-%u", i);
            queries[i] = atom_symbol(scratch, name);
        } else {
            Atom *items[8];
            unsigned arity = i % 4u == 2u ? 2u : 1u + (i / 4u) % 7u;
            items[0] = atom_int(scratch, (int64_t)i);
            for (unsigned j = 1u; j < arity; j++)
                items[j] = atom_int(scratch, (int64_t)(i + j));
            queries[i] = atom_expr(scratch, items, arity);
        }
    }
    for (unsigned initially_empty = 0u; initially_empty < 2u; initially_empty++) {
        DiscNode *trie = disc_node_new();
        if (initially_empty)
            assert(disc_transport_stable_coordinates(trie, NULL, 0u) == 0u);
        Atom *atoms[ATOM_CAPACITY];
        CettaIndex len = 0u;
        for (unsigned i = 0u; i < 110u; i++) {
            atoms[len] = queries[i < 104u ? i : 0u];
            disc_insert(trie, atoms[len], len);
            len++;
        }
        for (unsigned round = 0u; round < 16u; round++) {
            CettaIndex coordinates[ATOM_CAPACITY], target = 0u;
            Atom *erased = queries[(round * 7u) % QUERY_COUNT];
            for (CettaIndex i = 0u; i < len; i++) {
                if ((i + round) % 5u == 0u || atom_eq(atoms[i], erased)) {
                    coordinates[i] = SPACE_OCCURRENCE_COORDINATE_REMOVED;
                } else {
                    coordinates[i] = target;
                    atoms[target++] = atoms[i];
                }
            }
            assert(disc_transport_stable_coordinates(trie, coordinates, len)
                   == len - target);
            len = target;
            assert_trie_matches_ground_atoms(trie, atoms, len, queries, QUERY_COUNT);

            /* Reuse both inline and array leaves after their last occurrence
             * disappears, and create fresh branches after cache preparation. */
            Atom *inserted[] = {erased, erased, queries[104u + round]};
            for (unsigned i = 0u; i < 3u; i++) {
                assert(len < ATOM_CAPACITY);
                atoms[len] = inserted[i];
                disc_insert(trie, atoms[len], len);
                len++;
            }
            assert_trie_matches_ground_atoms(trie, atoms, len, queries, QUERY_COUNT);
        }
        CettaIndex remove_all[ATOM_CAPACITY];
        for (CettaIndex i = 0u; i < len; i++)
            remove_all[i] = SPACE_OCCURRENCE_COORDINATE_REMOVED;
        assert(disc_transport_stable_coordinates(trie, remove_all, len) == len);
        assert_trie_matches_ground_atoms(trie, atoms, 0u, queries, QUERY_COUNT);
        disc_node_free(trie);
    }
    puts("PASS: leaf registry preserves 8448 ground lookup/count observations through lazy preparation, erasure, reuse and new branches");
}

static void test_occurrence_cursor_exact_clone(
        TermUniverse *universe, Arena *scratch) {
    Space space;
    space_init_with_universe(&space, universe);
    space.kind = SPACE_KIND_QUEUE;
    for (int64_t value = 0; value < 4; value++) {
        space_add_atom_id(
            &space, store_atom(universe, atom_int(scratch, value)));
    }

    Atom *query = atom_var_with_spelling(
        scratch, symbol_intern_cstr(g_symbols, "cursor-clone-x"),
        var_id_from_base(UINT64_C(81001)));
    SpaceOccurrenceCursor source;
    SpaceOccurrenceCursor clone;
    assert(space_occurrence_cursor_init(&space, query, &source));
    CettaIndex index = UINT64_MAX;
    assert(space_occurrence_cursor_next(&source, &index, NULL) ==
           SPACE_OCCURRENCE_CURSOR_ITEM);
    assert(index == 0u);

    /* Later appends are outside both logical-update ceilings. */
    space_add_atom_id(
        &space, store_atom(universe, atom_int(scratch, 99)));
    assert(space_occurrence_cursor_clone(&source, &clone));
    for (CettaIndex expected = 1u; expected < 4u; expected++) {
        CettaIndex source_index = UINT64_MAX;
        CettaIndex clone_index = UINT64_MAX;
        assert(space_occurrence_cursor_next(&source, &source_index, NULL) ==
               SPACE_OCCURRENCE_CURSOR_ITEM);
        assert(space_occurrence_cursor_next(&clone, &clone_index, NULL) ==
               SPACE_OCCURRENCE_CURSOR_ITEM);
        assert(source_index == expected);
        assert(clone_index == expected);
    }
    assert(space_occurrence_cursor_next(&source, &index, NULL) ==
           SPACE_OCCURRENCE_CURSOR_END);
    assert(space_occurrence_cursor_next(&clone, &index, NULL) ==
           SPACE_OCCURRENCE_CURSOR_END);
    space_occurrence_cursor_release(&clone);

    /* A cursor whose pinned prefix is no longer authoritative cannot be
     * cloned into a continuation. */
    uint64_t prefix_epoch = source.prefix_epoch;
    source.prefix_epoch++;
    assert(!space_occurrence_cursor_clone(&source, &clone));
    source.prefix_epoch = prefix_epoch;
    space_occurrence_cursor_release(&source);
    space_free(&space);
}

static void test_occurrence_cursor_fused_delivery(void) {
    for (unsigned format = 0u; format < 2u; format++)
    for (unsigned backend = 0u; backend < 2u; backend++)
    for (unsigned query_kind = 0u; query_kind < 4u; query_kind++)
    for (unsigned marked = 0u; marked < 2u; marked++) {
        Arena persistent, scratch;
        arena_init(&persistent);
        arena_init(&scratch);
        TermUniverse universe;
        assert(term_universe_init_with_store_format(&universe, format
            ? TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1
            : TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1));
        term_universe_set_persistent_arena(&universe, &persistent);
        Space space;
        space_init_with_universe(&space, &universe);
        assert(space_match_backend_try_set(&space, backend
            ? SPACE_ENGINE_NATIVE_CANDIDATE_EXACT : SPACE_ENGINE_NATIVE));
        SymbolId edge = symbol_intern_cstr(g_symbols, "fused-edge");
        AtomId ids[80];
        Atom *expected[80];
        CettaCount visible = 0u;
        for (unsigned i = 0u; i < 80u; i++) {
            ids[i] = store_atom(&universe,
                edge_value(&scratch, edge, i == 17u ? 7 : (int64_t)i));
            space_add_atom_id(&space, ids[i]);
            if (!marked || (i != 3u && i != 6u))
                expected[visible++] = term_universe_get_atom(&universe, ids[i]);
        }
        if (marked) {
            CettaIndex removed[] = {3u, 6u};
            assert(space_remove_logical_positions(&space, removed, 2u));
            assert(space_has_marks(&space));
        }
        Atom *x = atom_var_with_id(&scratch, "fused-x", fresh_var_id());
        Atom *y = atom_var_with_id(&scratch, "fused-y", fresh_var_id());
        Atom *query = query_kind == 0u ? x
            : query_kind == 1u ? binary(&scratch, edge, x, y)
            : query_kind == 2u ? edge_value(&scratch, edge, 7)
            : binary(&scratch, edge, atom_int(&scratch, 7), y);
        SpaceOccurrenceCursor source, reference;
        assert(space_occurrence_cursor_init(&space, query, &source));
        bool cloned = space_occurrence_cursor_clone(&source, &reference);
        if (!cloned)
            fprintf(stderr, "fused cursor clone: format=%u backend=%u query=%u marked=%u prefix=%llu current=%llu ceiling=%llu atoms=%llu\n",
                format, backend, query_kind, marked,
                (unsigned long long)source.prefix_epoch,
                (unsigned long long)space.prefix_epoch,
                (unsigned long long)source.ceiling,
                (unsigned long long)space.native.len);
        assert(cloned);
        CettaIndex index = UINT64_MAX;
        Atom *atom = expected[0];
        uint64_t epoch = source.prefix_epoch;
        source.prefix_epoch++;
        assert(space_occurrence_cursor_next(&source, &index, &atom) ==
               SPACE_OCCURRENCE_CURSOR_INVALIDATED && !atom && index == 0u);
        source.prefix_epoch = epoch;
        assert(space_occurrence_cursor_next(NULL, &index, &atom) ==
               SPACE_OCCURRENCE_CURSOR_INVALIDATED && !atom);
        unsigned received = 0u;
        for (;;) {
            CettaIndex reference_index = UINT64_MAX;
            SpaceOccurrenceCursorStep wanted =
                space_occurrence_cursor_next(&reference, &reference_index, NULL);
            SpaceOccurrenceCursorStep actual =
                space_occurrence_cursor_next(&source, &index, &atom);
            assert(actual == wanted && index == reference_index);
            if (actual != SPACE_OCCURRENCE_CURSOR_ITEM) {
                assert(actual == SPACE_OCCURRENCE_CURSOR_END && !atom);
                break;
            }
            assert(index < visible && atom);
            assert(atom_eq(atom, expected[index]));
            assert(atom_eq(atom, space_occurrence_cursor_atom(&reference, reference_index)));
            assert(source.last_occurrence == reference.last_occurrence);
            assert(source.last_logical == reference.last_logical);
            if (received++ == 0u) {
                space_add_atom_id(&space, store_atom(&universe,
                    edge_value(&scratch, edge, 999)));
                CettaIndex removed = 5u;
                assert(space_remove_logical_positions(&space, &removed, 1u));
                assert(atom_eq(atom, expected[index]));
            }
        }
        assert(received >= 2u);
        space_occurrence_cursor_release(&reference);
        space_occurrence_cursor_release(&source);
        atom = expected[0];
        assert(space_occurrence_cursor_next(&source, &index, &atom) ==
               SPACE_OCCURRENCE_CURSOR_INVALIDATED && !atom);
        space_free(&space);
        term_universe_free(&universe);
        arena_free(&scratch);
        arena_free(&persistent);
    }
}

static void test_atom_id_removal_preserves_pinned_view(
        TermUniverse *universe, Arena *scratch) {
    Space space;
    AtomId atom_ids[3];
    space_init_with_universe(&space, universe);
    space.kind = SPACE_KIND_QUEUE;
    for (int64_t value = 0; value < 3; value++) {
        atom_ids[value] = store_atom(universe, atom_int(scratch, value));
        space_add_atom_id(&space, atom_ids[value]);
    }

    Atom *query = atom_var_with_spelling(
        scratch, symbol_intern_cstr(g_symbols, "cursor-remove-x"),
        var_id_from_base(UINT64_C(81002)));
    SpaceOccurrenceCursor before_remove;
    SpaceOccurrenceCursor after_remove;
    assert(space_occurrence_cursor_init(
        &space, query, &before_remove));
    CettaIndex index = UINT64_MAX;
    assert(space_occurrence_cursor_next(&before_remove, &index, NULL) ==
           SPACE_OCCURRENCE_CURSOR_ITEM);
    assert(index == 0u);

    uint64_t pinned_prefix = before_remove.prefix_epoch;
    assert(space_remove_atom_id(&space, atom_ids[1]));
    assert(space.prefix_epoch != pinned_prefix);
    assert(before_remove.prefix_epoch == pinned_prefix);
    assert(!space_remove_atom_id(&space, atom_ids[1]));

    SpaceOccurrenceCursor detached_clone;
    assert(space_occurrence_cursor_clone(&before_remove, &detached_clone));

    /* The old cursor owns the pre-removal view.  A cursor opened afterward
     * reads the compacted live atoms, with coordinates local to that view. */
    assert(space_occurrence_cursor_init(
        &space, query, &after_remove));
    assert(space_occurrence_cursor_next(&after_remove, &index, NULL) ==
           SPACE_OCCURRENCE_CURSOR_ITEM);
    assert(index == 0u);
    assert(atom_eq(space_occurrence_cursor_atom(&after_remove, index),
                   term_universe_get_atom(universe, atom_ids[0])));
    assert(space_occurrence_cursor_next(&after_remove, &index, NULL) ==
           SPACE_OCCURRENCE_CURSOR_ITEM);
    assert(index == 1u);
    assert(atom_eq(space_occurrence_cursor_atom(&after_remove, index),
                   term_universe_get_atom(universe, atom_ids[2])));
    assert(space_occurrence_cursor_next(&after_remove, &index, NULL) ==
           SPACE_OCCURRENCE_CURSOR_END);

    assert(space_occurrence_cursor_next(&before_remove, &index, NULL) ==
           SPACE_OCCURRENCE_CURSOR_ITEM);
    assert(index == 1u);
    assert(atom_eq(space_occurrence_cursor_atom(&before_remove, index),
                   term_universe_get_atom(universe, atom_ids[1])));
    assert(space_occurrence_cursor_next(&before_remove, &index, NULL) ==
           SPACE_OCCURRENCE_CURSOR_ITEM);
    assert(index == 2u);
    assert(atom_eq(space_occurrence_cursor_atom(&before_remove, index),
                   term_universe_get_atom(universe, atom_ids[2])));
    assert(space_occurrence_cursor_next(&before_remove, &index, NULL) ==
           SPACE_OCCURRENCE_CURSOR_END);

    space_occurrence_cursor_release(&after_remove);
    space_occurrence_cursor_release(&before_remove);
    for (CettaIndex expected = 1u; expected < 3u; expected++) {
        assert(space_occurrence_cursor_next(&detached_clone, &index, NULL) ==
               SPACE_OCCURRENCE_CURSOR_ITEM);
        assert(index == expected);
        assert(atom_eq(space_occurrence_cursor_atom(&detached_clone, index),
                       term_universe_get_atom(universe, atom_ids[expected])));
    }
    assert(space_occurrence_cursor_next(&detached_clone, &index, NULL) ==
           SPACE_OCCURRENCE_CURSOR_END);
    space_occurrence_cursor_release(&detached_clone);
    AtomId expected[] = {atom_ids[0], atom_ids[2]};
    assert_atom_ids(&space, expected, 2u);
    space_free(&space);
}

static void test_cold_candidate_cursor(TermUniverse *universe, Arena *scratch) {
    Space space;
    space_init_with_universe(&space, universe);
    SymbolId edge = symbol_intern_cstr(g_symbols, "cold-edge");
    SymbolId other = symbol_intern_cstr(g_symbols, "cold-other");
    AtomId atom_ids[23];
    for (CettaIndex i = 0u; i < 20u; i++)
        atom_ids[i] = store_atom(universe, edge_value(scratch, edge, (int64_t)i));
    atom_ids[20] = atom_ids[7];
    Atom *variable = atom_var_with_spelling(scratch,
        symbol_intern_cstr(g_symbols, "cold-x"), var_id_from_base(UINT64_C(91001)));
    atom_ids[21] = store_atom(universe, binary(scratch, edge, variable, variable));
    atom_ids[22] = store_atom(universe, binary(scratch, other, variable, variable));
    uint64_t revision = space.revision;
    assert(space_add_atom_ids_batch(&space, atom_ids, 23u));
    assert(space.native.len == 23u && space.revision == revision + 1u);
    Atom *query = binary(scratch, edge, atom_int(scratch, 7),
        atom_var_with_spelling(scratch,
            symbol_intern_cstr(g_symbols, "cold-y"), var_id_from_base(UINT64_C(91002))));
    SpaceOccurrenceCursor cursor, clone;
    assert(space_occurrence_cursor_init(&space, query, &cursor));
    assert(cursor.flat_mode && cursor.node_len == 0u);
    assert(space.match_backend.native.match_trie == NULL);
    assert(space_occurrence_cursor_clone(&cursor, &clone));
    /* The encoded selector rejects the other rigid head, while preserving
     * both duplicate occurrences and this head's correlated open atom. */
    const CettaIndex candidates[] = {7u, 20u, 21u};
    const CettaIndex matches[] = {7u, 20u, 21u};
    const int64_t values[] = {1007, 1007, 7};
    assert_query_indices_and_integer_bindings(
        &space, scratch, query, matches, 3u, query->expr.elems[2], values);
    /* The repeated stored variable cannot be both 7 and 1007. Deferred
     * candidates therefore need canonical completion, not a count waiver. */
    const CettaIndex rigid_matches[] = {7u, 20u};
    assert_query_indices(&space, scratch, edge_value(scratch, edge, 7),
                          rigid_matches, 2u);
    assert(space_remove_atom_id(&space, atom_ids[7]));
    AtomId appended[] = {atom_ids[7], atom_ids[7]};
    assert(space_add_atom_ids_batch(&space, appended, 2u));
    for (size_t i = 0u; i < sizeof(candidates) / sizeof(*candidates); i++) {
        CettaIndex index = UINT64_MAX, cloned = UINT64_MAX;
        assert(space_occurrence_cursor_next(&cursor, &index, NULL) == SPACE_OCCURRENCE_CURSOR_ITEM);
        assert(space_occurrence_cursor_next(&clone, &cloned, NULL) == SPACE_OCCURRENCE_CURSOR_ITEM);
        assert(index == candidates[i] && cloned == index);
        assert(atom_eq(space_occurrence_cursor_atom(&cursor, index),
                       term_universe_get_atom(universe, atom_ids[index])));
    }
    CettaIndex end = UINT64_MAX;
    assert(space_occurrence_cursor_next(&cursor, &end, NULL) == SPACE_OCCURRENCE_CURSOR_END);
    assert(space_occurrence_cursor_next(&clone, &end, NULL) == SPACE_OCCURRENCE_CURSOR_END);
    space_occurrence_cursor_release(&clone);
    space_occurrence_cursor_release(&cursor);
    /* Exhausting the startup scan allowance returns to a maintained access
     * path: here the bound field's position index, which covers every atom
     * and keeps the open atom of this head as an uncertain candidate. */
    for (unsigned i = 0u; i < 5u; i++) {
        CettaIndex *selected = NULL;
        (void)space_match_backend_candidates64(&space, query, &selected);
        free(selected);
    }
    CettaSpacePathIndexInfo info = {0};
    assert(space_path_indexes_info(&space, &info));
    /* The index holds every occurrence: it files the open atom of each
     * rigid head under that head, so it counts both open atoms, and a query
     * of this head is offered only this head's open atom. */
    assert(info.index_count == 1u && info.uncertain_occurrences == 2u &&
           info.source_occurrences == space_length64(&space));
    CettaIndex *offered = NULL;
    const CettaIndex offered_positions[] = {20u, 21u, 22u, 23u};
    assert(space_match_backend_candidates64(&space, query, &offered) == 4u);
    assert(offered && memcmp(offered, offered_positions,
                             sizeof offered_positions) == 0);
    free(offered);
    assert(space_add_atom_ids_batch(&space, appended, 2u));
    const CettaIndex later_matches[] = {20u, 21u, 22u, 23u, 24u, 25u};
    const int64_t later_values[] = {1007, 7, 1007, 1007, 1007, 1007};
    assert_query_indices_and_integer_bindings(
        &space, scratch, query, later_matches, 6u,
        query->expr.elems[2], later_values);
    space_free(&space);
}

static void test_reset_releases_storage_after_readers(
        TermUniverse *universe, Arena *scratch) {
    enum { ATOMS = 257, EPISODES = 24 };
    AtomId values[2] = {
        store_atom(universe, atom_int(scratch, 17)),
        store_atom(universe, atom_int(scratch, 29)),
    };
    uint8_t mask[ATOMS];
    memset(mask, 1, sizeof(mask));
    Atom *query = atom_var(scratch, "reset-retained-reader");
    for (unsigned episode = 0u; episode < EPISODES; episode++) {
        Space space;
        space_init_with_universe(&space, universe);
        space.kind = SPACE_KIND_QUEUE;
        for (CettaIndex atom_index = 0u; atom_index < ATOMS; atom_index++)
            space_add_atom_id(&space, values[atom_index % 2u]);
        space_match_native_ensure_trie(&space);
        SpaceOccurrenceCursor first, second;
        assert(space_occurrence_cursor_init(&space, query, &first));
        assert(space_occurrence_cursor_clone(&first, &second));
        SpaceReadToken token = space_read_token(&space);
        uint64_t identity = space.instance_id;
#if CETTA_BUILD_WITH_RUNTIME_STATS
        CettaRuntimeStats before, after;
        cetta_runtime_stats_snapshot(&before);
        size_t retained_bytes = ATOMS *
            cetta_atom_id_storage_width_bytes_from_bits(space.native.atom_id_width_bits);
#endif
        CettaCount removed = 0u;
        assert(space_remove_occurrence_mask_stable(&space, mask, ATOMS, &removed));
        assert(removed == ATOMS && space_length64(&space) == 0u);
        assert(space.native.atom_ids == NULL && space.native.cap == 0u);
        assert(space.match_backend.native.match_trie == NULL);
        assert(space.match_backend.native.stree == NULL);
        assert(space.instance_id == identity);
        assert(!space_read_token_matches_live_space(token, &space));
        space_add_atom_id(&space, values[1]);
        assert(space_length64(&space) == 1u);
        /* Cancelling one reader does not retire the other reader's view. */
        space_occurrence_cursor_release(&first);
#if CETTA_BUILD_WITH_RUNTIME_STATS
        cetta_runtime_stats_snapshot(&after);
        assert(after.counters[CETTA_RUNTIME_COUNTER_SPACE_RETIRED_OCCURRENCE_RELEASE_BYTES] ==
               before.counters[CETTA_RUNTIME_COUNTER_SPACE_RETIRED_OCCURRENCE_RELEASE_BYTES]);
#endif
        space_free(&space);
        for (CettaIndex expected = 0u; expected < ATOMS; expected++) {
            CettaIndex index = UINT64_MAX;
            assert(space_occurrence_cursor_next(&second, &index, NULL) ==
                   SPACE_OCCURRENCE_CURSOR_ITEM);
            assert(index == expected);
            assert(atom_eq(space_occurrence_cursor_atom(&second, index),
                term_universe_get_atom(universe, values[expected % 2u])));
        }
        CettaIndex end = UINT64_MAX;
        assert(space_occurrence_cursor_next(&second, &end, NULL) == SPACE_OCCURRENCE_CURSOR_END);
        space_occurrence_cursor_release(&second);
#if CETTA_BUILD_WITH_RUNTIME_STATS
        cetta_runtime_stats_snapshot(&after);
        assert(after.counters[CETTA_RUNTIME_COUNTER_SPACE_RETIRED_OCCURRENCE_RELEASE_BYTES] ==
               before.counters[CETTA_RUNTIME_COUNTER_SPACE_RETIRED_OCCURRENCE_RELEASE_BYTES] +
               retained_bytes);
#endif
    }
}

static void test_small_frontier_retains_live_index(
        TermUniverse *universe, Arena *scratch) {
    enum { ATOMS = 96, REMOVED = 5, KEPT = 8 };
    Space space;
    space_init_with_universe(&space, universe);
    Atom *head = atom_symbol(scratch, "narrow-frontier");
    Atom *wanted = atom_symbol(scratch, "wanted");
    Atom *unrelated = atom_symbol(scratch, "unrelated");
    AtomId atom_ids[ATOMS];
    for (CettaIndex atom_index = 0u; atom_index < ATOMS; atom_index++) {
        Atom *parts[] = {head, atom_index == REMOVED || atom_index == KEPT ? wanted : unrelated,
                         atom_int(scratch, (int64_t)atom_index), atom_unit(scratch)};
        atom_ids[atom_index] = store_atom(universe, atom_expr(scratch, parts, 4u));
    }
    assert(space_add_atom_ids_batch(&space, atom_ids, ATOMS));
    space_match_native_ensure_trie(&space);
    DiscNode *trie = space.match_backend.native.match_trie;
    assert(trie);
    Atom *fields[] = {head, wanted, atom_var(scratch, "narrow-payload"),
                      atom_var(scratch, "narrow-tail")};
    Atom *query = atom_expr(scratch, fields, 4u);
    SpaceOccurrenceCursor old, live;
    assert(space_occurrence_cursor_init(&space, query, &old));
    assert(old.flat_mode && !old.index_reader && old.flat_len == 2u);
    CettaIndex removal = REMOVED;
    assert(space_remove_logical_positions(&space, &removal, 1u));
    assert(space.match_backend.native.match_trie == trie);
    assert(space.native.marked == 1u);
    assert(space_occurrence_cursor_init(&space, query, &live));
    AtomId id;
    CettaIndex logical;
    assert(space_occurrence_cursor_next_id(&live, &logical, &id) ==
           SPACE_OCCURRENCE_CURSOR_ITEM);
    assert(id == atom_ids[KEPT] && logical == KEPT - 1u);
    assert(space_occurrence_cursor_next_id(&live, NULL, NULL) ==
           SPACE_OCCURRENCE_CURSOR_END);
    assert(space_occurrence_cursor_next_id(&old, &logical, &id) ==
           SPACE_OCCURRENCE_CURSOR_ITEM);
    assert(id == atom_ids[REMOVED] && logical == REMOVED);
    assert(space_occurrence_cursor_next_id(&old, &logical, &id) ==
           SPACE_OCCURRENCE_CURSOR_ITEM);
    assert(id == atom_ids[KEPT] && logical == KEPT);
    assert(space_occurrence_cursor_next_id(&old, NULL, NULL) ==
           SPACE_OCCURRENCE_CURSOR_END);
    space_occurrence_cursor_release(&live);
    space_occurrence_cursor_release(&old);
    space_free(&space);
}

static void test_lazy_merge_and_independent_clones(
        TermUniverse *universe, Arena *scratch) {
    enum { ATOMS = 257, KEYS = 7, PREFIX = 3 };
    Space space;
    space_init_with_universe(&space, universe);
    space.kind = SPACE_KIND_QUEUE;
    SymbolId edge = symbol_intern_cstr(g_symbols, "merge-edge");
    AtomId atom_ids[ATOMS];
    for (CettaIndex atom_index = 0u; atom_index < ATOMS; atom_index++) {
        int64_t key = (int64_t)((atom_index * 5u) % KEYS);
        atom_ids[atom_index] = store_atom(universe, edge_value(scratch, edge, key));
    }
    assert(space_add_atom_ids_batch(&space, atom_ids, ATOMS));
    /* Leave one unrelated occurrence outside the selected frontier, so this
     * test exercises the lazy branch merge rather than full coverage. */
    space_add_atom_id(&space, store_atom(universe, atom_int(scratch, -1)));
    space_match_native_ensure_trie(&space);
    Atom *query = binary(scratch, edge, atom_var(scratch, "merge-x"),
                         atom_var(scratch, "merge-y"));
    SpaceOccurrenceCursor source, exact, rewind, scan, refused;
    assert(space_occurrence_cursor_init(&space, query, &source));
    assert(source.node_len == KEYS && source.heap_len == KEYS);
    assert(source.heap && !source.flat_mode && !source.flat);
    for (uint32_t node = 0u; node < source.node_len; node++)
        assert(source.leaf_pos[node] == 0u);
    for (CettaIndex expected = 0u; expected < PREFIX; expected++) {
        CettaIndex index;
        assert(space_occurrence_cursor_next(&source, &index, NULL) ==
               SPACE_OCCURRENCE_CURSOR_ITEM);
        assert(index == expected);
    }
    assert(!space_occurrence_cursor_clone(&source, &source));
    assert(!space_occurrence_cursor_clone_unstarted(&source, &source));
    assert(source.pinned && source.heap);
    assert(space_occurrence_cursor_clone(&source, &exact));
    assert(space_occurrence_cursor_clone_unstarted(&source, &rewind));
    assert(space_occurrence_cursor_clone(&source, &scan));
    assert(exact.heap != source.heap && exact.leaf_pos != source.leaf_pos);
    assert(exact.occurrences == source.occurrences);
    /* The allocation-refusal route preserves the same retained positions. */
    free(scan.heap);
    scan.heap = NULL;
    scan.heap_len = 0u;

    space_add_atom_id(&space, atom_ids[0]);
    assert(!space_occurrence_cursor_clone_unstarted(&source, &refused));
    assert(space_remove_atom_id(&space, atom_ids[0]));
    assert(!space_occurrence_cursor_clone_unstarted(&source, &refused));
    /* Detachment keeps the old trie and atoms alive after the live space goes. */
    space_free(&space);
    CettaIndex next;
    assert(space_occurrence_cursor_next(&source, &next, NULL) ==
           SPACE_OCCURRENCE_CURSOR_ITEM);
    assert(next == PREFIX);
    space_occurrence_cursor_release(&source);

    SpaceOccurrenceCursor *cursors[] = {&exact, &rewind, &scan};
    for (size_t reader = 0u; reader < 3u; reader++) {
        CettaIndex first = reader == 1u ? 0u : PREFIX;
        for (CettaIndex expected = first; expected < ATOMS; expected++) {
            CettaIndex index;
            assert(space_occurrence_cursor_next(cursors[reader], &index, NULL) ==
                   SPACE_OCCURRENCE_CURSOR_ITEM);
            assert(index == expected);
            assert(atom_eq(space_occurrence_cursor_atom(cursors[reader], index),
                           term_universe_get_atom(universe, atom_ids[expected])));
        }
        assert(space_occurrence_cursor_next(cursors[reader], NULL, NULL) ==
               SPACE_OCCURRENCE_CURSOR_END);
        assert(space_occurrence_cursor_next(cursors[reader], NULL, NULL) ==
               SPACE_OCCURRENCE_CURSOR_END);
        space_occurrence_cursor_release(cursors[reader]);
    }
}

static void test_full_frontier_sequence(TermUniverse *universe, Arena *scratch) {
    enum { ATOMS = 33, PREFIX = 3 };
    Space space;
    space_init_with_universe(&space, universe);
    space.kind = SPACE_KIND_QUEUE;
    SymbolId edge = symbol_intern_cstr(g_symbols, "full-frontier-edge");
    AtomId atom_ids[ATOMS];
    for (CettaIndex atom_index = 0u; atom_index < ATOMS - 2u; atom_index++)
        atom_ids[atom_index] = store_atom(universe, edge_value(scratch, edge, (int64_t)(atom_index % 5u)));
    Atom *stored = atom_var(scratch, "full-frontier-stored");
    atom_ids[ATOMS - 2u] = store_atom(universe, binary(scratch, edge, stored, stored));
    atom_ids[ATOMS - 1u] = store_atom(universe, atom_var(scratch, "full-frontier-whole"));
    assert(space_add_atom_ids_batch(&space, atom_ids, ATOMS));
    space_match_native_ensure_trie(&space);
    Atom *query = binary(scratch, edge, atom_var(scratch, "full-frontier-x"),
                         atom_var(scratch, "full-frontier-y"));
    SpaceOccurrenceCursor source, exact, rewind, partial;
    assert(space_occurrence_cursor_init(&space, query, &source));
    assert(source.full_scan && source.node_len == 0u && !source.heap && !source.flat);
    for (CettaIndex expected = 0u; expected < PREFIX; expected++) {
        CettaIndex index;
        assert(space_occurrence_cursor_next(&source, &index, NULL) == SPACE_OCCURRENCE_CURSOR_ITEM);
        assert(index == expected);
    }
    assert(space_occurrence_cursor_clone(&source, &exact));
    assert(space_occurrence_cursor_clone_unstarted(&source, &rewind));
    assert(exact.full_next == PREFIX && rewind.full_next == 0u);
    assert(exact.occurrences == source.occurrences);

    /* The new live frontier is partial. Old readers still own their exact
     * ceiling, so the appended nonmatch is invisible to them. */
    space_add_atom_id(&space, store_atom(universe, atom_int(scratch, -1)));
    assert(space_occurrence_cursor_init(&space, query, &partial));
    assert(!partial.full_scan && partial.node_len > 0u);
    for (CettaIndex expected = 0u; expected < ATOMS; expected++) {
        CettaIndex index;
        assert(space_occurrence_cursor_next(&partial, &index, NULL) == SPACE_OCCURRENCE_CURSOR_ITEM);
        assert(index == expected);
    }
    assert(space_occurrence_cursor_next(&partial, NULL, NULL) == SPACE_OCCURRENCE_CURSOR_END);
    space_occurrence_cursor_release(&partial);
    assert(space_remove_atom_id(&space, atom_ids[0]));
    space_occurrence_cursor_release(&source);
    space_free(&space);
    SpaceOccurrenceCursor *readers[] = {&exact, &rewind};
    for (size_t reader = 0u; reader < 2u; reader++) {
        for (CettaIndex expected = reader ? 0u : PREFIX; expected < ATOMS; expected++) {
            CettaIndex index;
            assert(space_occurrence_cursor_next(readers[reader], &index, NULL) == SPACE_OCCURRENCE_CURSOR_ITEM);
            assert(index == expected);
            assert(atom_eq(space_occurrence_cursor_atom(readers[reader], index),
                           term_universe_get_atom(universe, atom_ids[expected])));
        }
        assert(space_occurrence_cursor_next(readers[reader], NULL, NULL) == SPACE_OCCURRENCE_CURSOR_END);
        space_occurrence_cursor_release(readers[reader]);
    }
    puts("PASS: full frontier uses a pinned occurrence sequence; partial frontiers keep branch selection, clones preserve position and duplicate atoms survive removal and cancellation");
}

static void assert_equations_match_rebuild(Space *space, Arena *scratch,
                                           SymbolId head, Atom *query) {
    Space reference;
    space_init_with_universe(&reference, space->native.universe);
    for (CettaIndex i = 0u; i < space_length64(space); i++)
        space_add_atom_id(&reference, space_get_atom_id_at64(space, i));
    /* Force the reference to derive its index from all surviving atoms. */
    space_mark_derived_state_dirty(&reference);
    const unsigned forms[] = {CETTA_RULE_SYNTAX_ORDINARY,
        CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_DIRECTIONAL};
    for (unsigned mode = 0u; mode < 2u; mode++) {
        SpaceEquationCursor actual, expected;
        assert(space_rule_cursor_init(space, head, forms[mode], &actual));
        assert(space_rule_cursor_init(&reference, head, forms[mode], &expected));
        for (;;) {
            SpaceEquationOccurrenceId left, right;
            SpaceEquationCursorStep step = space_equation_cursor_next(&actual, &left);
            assert(step == space_equation_cursor_next(&expected, &right));
            if (step == SPACE_EQUATION_CURSOR_END)
                break;
            assert(step == SPACE_EQUATION_CURSOR_ITEM);
            assert(left.logical_index == right.logical_index);
            assert(space_get_atom_id_at64(space, left.logical_index) ==
                   space_get_atom_id_at64(&reference, right.logical_index));
        }
    }
    QueryResults actual, expected;
    query_results_init(&actual);
    query_results_init(&expected);
    query_equations(space, query, scratch, &actual);
    query_equations(&reference, query, scratch, &expected);
    assert(actual.len == expected.len && actual.len > 1u);
    for (CettaIndex i = 0u; i < actual.len; i++)
        assert(atom_eq(actual.items[i].result, expected.items[i].result));
    query_results_free(&actual);
    query_results_free(&expected);
    space_free(&reference);
}

static void check_marked_equation_receipts(TermUniverse *u, Arena *a) {
    Space s;
    space_init_with_universe(&s, u);
    s.kind = SPACE_KIND_STACK;
    SymbolId head = symbol_intern_cstr(g_symbols, "live-equation-position");
    Atom *var = atom_var(a, "live-equation-argument");
    Atom *args[] = {atom_symbol_id(a, head), var};
    Atom *lhs = atom_expr(a, args, 2u);
    AtomId ordinary = store_atom(u, binary(a, g_builtin_syms.equals, lhs, var));
    AtomId directional = store_atom(u, binary(a, g_builtin_syms.equals_percent, lhs, var));
    for (unsigned i = 0u; i < 96u; i++)
        space_add_atom_id(&s, i == 16u ? ordinary : i == 48u ? directional :
                          store_atom(u, atom_int(a, i)));
    assert(space_remove_logical_positions(&s, (CettaIndex[]){1u}, 1u));
    assert(space_has_marks(&s));
    SpacePreparedEquation plan;
    assert(space_prepare_single_equation(&s, head, CETTA_LANGUAGE_HE, &plan));
    assert(plan.occurrence.logical_index == 15u);
    SpaceEquationOccurrence resolved;
    assert(space_equation_occurrence_resolve(plan.occurrence, &resolved));
    assert(resolved.equation == plan.equation);
    const unsigned forms[] = {CETTA_RULE_SYNTAX_ORDINARY,
                               CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_DIRECTIONAL};
    SpaceEquationCursor before[2];
    for (unsigned i = 0u; i < 2u; ++i)
        assert(space_rule_cursor_init(&s, head, forms[i], &before[i]));
    space_add_atom_id(&s, ordinary);
    for (unsigned i = 0u; i < 2u; ++i) {
        SpaceEquationCursor after;
        assert(space_rule_cursor_init(&s, head, forms[i], &after));
        SpaceEquationCursor *readers[] = {&before[i], &after};
        for (unsigned j = 0u; j < 2u; ++j) {
            SpaceEquationOccurrenceId item;
            CettaIndex positions[] = {15u, i ? 47u : 95u, 95u};
            for (unsigned k = 0; k < 1u+i+j; ++k) {
                assert(space_equation_cursor_next(readers[j], &item) == SPACE_EQUATION_CURSOR_ITEM);
                assert(item.logical_index == positions[k]);
                assert(space_get_atom_id_at64(&s, item.logical_index) ==
                       (positions[k] == 47u ? directional : ordinary));
            }
            assert(space_equation_cursor_next(readers[j], &item) == SPACE_EQUATION_CURSOR_END);
        }
    }
    space_free(&s);
}

static void test_equation_coordinate_retention(void) {
    for (unsigned format = 0u; format < 2u; format++) {
        for (unsigned warm = 0u; warm < 2u; warm++) {
            for (unsigned backend = 0u; backend < 2u; backend++) {
                Arena persistent, scratch;
                arena_init(&persistent);
                arena_init(&scratch);
                TermUniverse universe;
                assert(term_universe_init_with_store_format(&universe, format
                    ? TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1
                    : TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1));
                term_universe_set_persistent_arena(&universe, &persistent);
                Space space;
                space_init_with_universe(&space, &universe);
                assert(space_match_backend_try_set(&space, backend
                    ? SPACE_ENGINE_NATIVE_CANDIDATE_EXACT : SPACE_ENGINE_NATIVE));
                SymbolId head = symbol_intern_cstr(g_symbols, "retained-eq-head");
                Atom *query = binary(&scratch, head, atom_int(&scratch, 7),
                                     atom_int(&scratch, 8));
                Atom *equation = binary(&scratch, g_builtin_syms.equals,
                                        query, atom_int(&scratch, 42));
                for (CettaIndex i = 0u; i < 96u; i++) {
                    Atom *atom = i % 2u ? equation : atom_int(&scratch, (int64_t)i);
                    if (i == 11u)
                        atom = binary(&scratch, g_builtin_syms.equals,
                            atom_var(&scratch, "retained-open-lhs"), atom_int(&scratch, 91));
                    if (i == 27u)
                        atom = binary(&scratch, g_builtin_syms.equals_percent,
                                     query, atom_int(&scratch, 93));
                    if (i == 43u)
                        atom = binary(&scratch, g_builtin_syms.equals,
                            binary(&scratch, head, atom_int(&scratch, 99),
                                   atom_int(&scratch, 8)), atom_int(&scratch, 94));
                    space_add_atom_id(&space, store_atom(&universe, atom));
                }
                assert_equations_match_rebuild(&space, &scratch, head, query);
                if (!warm)
                    space_mark_derived_state_dirty(&space);
                for (unsigned phase = 0u; phase < 4u; phase++) {
                    uint8_t mask[97] = {0};
                    CettaCount len = space_length64(&space);
                    bool selected = false;
                    for (CettaIndex i = 0u; i < len; i++) {
                        Atom *atom = space_get_at64(&space, i);
                        bool data = atom->kind == ATOM_GROUNDED &&
                            atom->ground.gkind == GV_INT;
                        bool ordinary = atom->kind == ATOM_EXPR &&
                            atom_is_symbol_id(atom->expr.elems[0], g_builtin_syms.equals);
                        bool directional = atom->kind == ATOM_EXPR &&
                            atom_is_symbol_id(atom->expr.elems[0], g_builtin_syms.equals_percent);
                        if (!selected && ((phase == 1u && ordinary) ||
                            (phase == 2u && directional) ||
                            ((phase == 0u || phase == 3u) && data))) {
                            mask[i] = 1u;
                            selected = true;
                        }
                    }
                    assert(selected);
                    bool was_dirty = space.native.eq_idx_dirty;
                    uint64_t revision = space.equation_revision;
                    CettaCount removed = 0u;
                    assert(space_remove_occurrence_mask_stable(&space, mask, len, &removed));
                    assert(removed == 1u);
                    bool changed_equations = phase == 1u || phase == 2u;
                    /* The unifying index can withdraw one occurrence at
                     * a repeated key. A directional rule still rebuilds. */
                    bool rebuild = phase == 2u;
                    assert(space.native.eq_idx_dirty == (was_dirty || rebuild));
                    assert(space.equation_revision == revision + (changed_equations ? 1u : 0u));
                    assert_equations_match_rebuild(&space, &scratch, head, query);
                    if (phase == 2u)
                        space_add_atom_id(&space, store_atom(&universe, equation));
                }
                space_free(&space);
                term_universe_free(&universe);
                arena_free(&scratch);
                arena_free(&persistent);
            }
        }
    }
    puts("PASS: retained and rebuilt equation indexes preserve order, duplicates and open patterns");
}

static bool atom_has_form(Atom *atom, SymbolId head) {
    return atom->kind == ATOM_EXPR && atom->expr.len == 3u &&
        atom_is_symbol_id(atom->expr.elems[0], head);
}

/* An atom a declaration query may meet: a declaration, or an open atom, a
 * variable or an expression headed by one, which may stand for one. */
static bool atom_may_declare(Atom *atom) {
    return atom_has_form(atom, g_builtin_syms.colon) || atom->kind == ATOM_VAR ||
           (atom->kind == ATOM_EXPR && atom->expr.len > 0u &&
            atom->expr.elems[0]->kind == ATOM_VAR);
}

static void test_single_erasure_equation_retention(void) {
    const SpaceKind kinds[] = {SPACE_KIND_ATOM, SPACE_KIND_STACK, SPACE_KIND_QUEUE};
    for (unsigned variant = 0u; variant < 48u; variant++) {
        unsigned format = variant % 2u;
        unsigned warm = variant / 2u % 2u;
        unsigned backend = variant / 4u % 2u;
        unsigned kind = variant / 8u % 3u;
        unsigned atom_api = variant / 24u;
        Arena persistent, scratch;
        arena_init(&persistent);
        arena_init(&scratch);
        TermUniverse universe;
        assert(term_universe_init_with_store_format(&universe, format
            ? TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1
            : TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1));
        term_universe_set_persistent_arena(&universe, &persistent);
        Space space;
        space_init_with_universe(&space, &universe);
        space.kind = kinds[kind];
        assert(space_match_backend_try_set(&space, backend
            ? SPACE_ENGINE_NATIVE_CANDIDATE_EXACT : SPACE_ENGINE_NATIVE));
        SymbolId head = symbol_intern_cstr(g_symbols, "single-erase-equation");
        Atom *query = binary(&scratch, head, atom_int(&scratch, 7), atom_int(&scratch, 8));
        Atom *equation = binary(&scratch, g_builtin_syms.equals, query, atom_int(&scratch, 42));
        AtomId expected[100];
        CettaCount len = 96u;
        for (CettaIndex i = 0u; i < len; i++) {
            Atom *atom = i % 2u ? equation : atom_int(&scratch, (int64_t)i);
            if (i == 11u)
                atom = binary(&scratch, g_builtin_syms.equals,
                    atom_var(&scratch, "single-erase-open"), atom_int(&scratch, 91));
            if (i == 27u)
                atom = binary(&scratch, g_builtin_syms.equals_percent, query, atom_int(&scratch, 93));
            if (i == 42u)
                atom = binary(&scratch, g_builtin_syms.colon,
                    atom_symbol(&scratch, "single-erase-subject"), atom_symbol(&scratch, "Type"));
            expected[i] = store_atom(&universe, atom);
            space_add_atom_id(&space, expected[i]);
        }
        for (unsigned phase = 0u; phase < 8u; phase++) {
            if (phase >= 5u) {
                expected[len] = store_atom(&universe, phase == 5u
                    ? equation : atom_int(&scratch, 1000 + (int64_t)phase));
                space_add_atom_id(&space, expected[len++]);
            }
            assert_equations_match_rebuild(&space, &scratch, head, query);
            if (!warm)
                space_mark_derived_state_dirty(&space);
            CettaIndex removed = len;
            for (CettaIndex i = 0u; i < len; i++) {
                Atom *atom = term_universe_get_atom(&universe, expected[i]);
                bool selected = phase == 2u ? atom_has_form(atom, g_builtin_syms.equals) :
                    phase == 3u ? atom_has_form(atom, g_builtin_syms.equals_percent) :
                    phase == 4u ? atom_has_form(atom, g_builtin_syms.colon) :
                    phase == 7u ? i + 1u == len : atom->kind == ATOM_GROUNDED;
                if (selected) { removed = i; break; }
            }
            assert(removed < len);
            Atom *removed_atom = term_universe_get_atom(&universe, expected[removed]);
            Atom *tail = term_universe_get_atom(&universe, expected[len - 1u]);
            bool moved_tail = kind == 0u && removed + 1u < len;
            bool equation_change = atom_has_form(removed_atom, g_builtin_syms.equals) ||
                atom_has_form(removed_atom, g_builtin_syms.equals_percent) ||
                (moved_tail && (atom_has_form(tail, g_builtin_syms.equals) ||
                               atom_has_form(tail, g_builtin_syms.equals_percent)));
            uint64_t revision = space.equation_revision;
            bool ok = atom_api ? space_remove(&space, removed_atom) :
                                 space_remove_atom_id(&space, expected[removed]);
            assert(ok);
            if (kind == 0u)
                expected[removed] = expected[len - 1u];
            else
                memmove(expected + removed, expected + removed + 1u,
                        (size_t)(len - removed - 1u) * sizeof(*expected));
            len--;
            assert_atom_ids(&space, expected, len);
            /* Both an ordinary rule and a fact replaced by the last
             * ordinary rule can keep the index. The published revision
             * still changes, including for duplicate keys. */
            bool followed = atom_has_form(removed_atom, g_builtin_syms.equals) ||
                (moved_tail && removed_atom->kind == ATOM_GROUNDED &&
                 atom_has_form(tail, g_builtin_syms.equals));
            assert(space.native.eq_idx_dirty == (!warm || (equation_change && !followed)));
            assert(space.equation_revision == revision + (equation_change ? 1u : 0u));
            assert_equations_match_rebuild(&space, &scratch, head, query);
        }
        space_free(&space);
        term_universe_free(&universe);
        arena_free(&scratch);
        arena_free(&persistent);
    }
    puts("PASS: 384 single erasures preserve or rebuild equations against independent ordered atoms across APIs, store formats, backends and layouts");
}

/* The logical position of a live occurrence of S, counted from its mark bits
 * alone: an index holds occurrences, and an occurrence marked before another
 * moves that one's logical position, not its occurrence.  An unmarked rebuild
 * holds each occurrence at its logical position. */
static CettaIndex reference_position(Space *s, CettaIndex occurrence) {
    assert(occurrence < s->native.len);
    if (!space_has_marks(s))
        return occurrence;
    CettaIndex position = occurrence;
    for (CettaIndex i = 0u; i < occurrence && i < s->native.mark_occurrences; i++)
        position -= (s->native.marks[i >> 6] >> (i & 63u)) & 1u;
    assert(occurrence >= s->native.mark_occurrences ||
           ((s->native.marks[occurrence >> 6] >> (occurrence & 63u)) & 1u) == 0u);
    return position;
}

/* A head's chain reads the same atoms, in the same order, in both indexes. */
static void assert_head_chain_reads_equal(Space *s, const SpaceHeadChains *left,
                                          const SpaceHeadChain *left_chain,
                                          const SpaceHeadChains *right,
                                          const SpaceHeadChain *right_chain) {
    assert(left_chain->count == right_chain->count);
    uint32_t left_atom = left_chain->first, right_atom = right_chain->first;
    for (uint32_t k = 0u; k < left_chain->count; k++) {
        assert(reference_position(s, left->atom_indices[left_atom]) ==
               right->atom_indices[right_atom]);
        assert(left->atom_ids[left_atom] == right->atom_ids[right_atom]);
        left_atom = left->next[left_atom];
        right_atom = right->next[right_atom];
    }
}

static void assert_declarations_match_atoms(Space *space, Arena *scratch,
                                           Atom **subjects, size_t subject_count) {
    Space rebuilt;
    space_init_with_universe(&rebuilt, space->native.universe);
    for (CettaIndex i = 0u; i < space_length64(space); i++)
        space_add_atom_id(&rebuilt, space_get_atom_id_at64(space, i));
    space_mark_derived_state_dirty(&rebuilt);
    for (size_t subject = 0u; subject < subject_count; subject++) {
        Atom **types = NULL, **reference = NULL;
        uint32_t count = space_declared_types(
            space, SPACE_TYPES_SCHEMATIC_IN_ORDER, scratch, subjects[subject], &types);
        uint32_t rebuilt_count = space_declared_types(
            &rebuilt, SPACE_TYPES_SCHEMATIC_IN_ORDER, scratch, subjects[subject], &reference);
        uint32_t found = 0u;
        /* Independently scan the authored declarations in current atom order. */
        for (CettaIndex i = 0u; i < space_length64(space); i++) {
            Atom *atom = space_get_at64(space, i);
            if (!atom_has_form(atom, g_builtin_syms.colon) ||
                !atom_eq(atom->expr.elems[1], subjects[subject]))
                continue;
            assert(found < count && found < rebuilt_count);
            assert(atom_alpha_eq(types[found], atom->expr.elems[2]));
            assert(atom_alpha_eq(types[found], reference[found]));
            found++;
        }
        assert(found == count && count == rebuilt_count);
        free(reference);
        free(types);
    }
    assert(space->native.ty_idx.has_open_occurrences == rebuilt.native.ty_idx.has_open_occurrences);
    assert(space->native.ty_idx.has_non_symbol_subjects == rebuilt.native.ty_idx.has_non_symbol_subjects);
    const SpaceHeadChains *actual = &space->native.ty_idx.chains;
    const SpaceHeadChains *reference = &rebuilt.native.ty_idx.chains;
    assert(actual->len == reference->len);
    for (CettaIndex j = 0u; j < actual->len; j++) {
        assert(reference_position(space, actual->atom_indices[j]) ==
               reference->atom_indices[j]);
        assert(actual->atom_ids[j] == reference->atom_ids[j]);
    }
    assert_head_chain_reads_equal(space, actual, &actual->headless,
                                  reference, &reference->headless);
    assert(actual->chain_len == reference->chain_len);
    for (uint32_t slot = 0u; slot < actual->chain_cap; slot++) {
        const SpaceHeadChain *chain = &actual->chains[slot];
        if (chain->head == SYMBOL_ID_NONE)
            continue;
        const SpaceHeadChain *twin = NULL;
        for (uint32_t other = 0u; !twin && other < reference->chain_cap; other++)
            if (reference->chains[other].head == chain->head)
                twin = &reference->chains[other];
        assert(twin);
        assert_head_chain_reads_equal(space, actual, chain, reference, twin);
    }
    space_free(&rebuilt);
}

static void test_declaration_retention(void) {
    const SpaceKind kinds[] = {SPACE_KIND_ATOM, SPACE_KIND_STACK, SPACE_KIND_QUEUE};
    for (unsigned variant = 0u; variant < 72u; variant++) {
        unsigned warm = variant / 2u % 2u, kind = variant / 8u % 3u;
        unsigned api = variant / 24u;
        Arena persistent, scratch;
        arena_init(&persistent); arena_init(&scratch);
        TermUniverse universe;
        assert(term_universe_init_with_store_format(&universe, variant % 2u
            ? TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1 : TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1));
        term_universe_set_persistent_arena(&universe, &persistent);
        Space space;
        space_init_with_universe(&space, &universe);
        space.kind = kinds[kind];
        assert(space_match_backend_try_set(&space, variant / 4u % 2u
            ? SPACE_ENGINE_NATIVE_CANDIDATE_EXACT : SPACE_ENGINE_NATIVE));
        Atom *subject = atom_symbol(&scratch, "retained-type-subject");
        Atom *compound = binary(&scratch, symbol_intern_cstr(g_symbols, "retained-type-box"),
                                atom_int(&scratch, 7), atom_int(&scratch, 8));
        Atom *subjects[] = {subject, compound, atom_symbol(&scratch, "retained-type-absent")};
        Atom *declaration = binary(&scratch, g_builtin_syms.colon,
                                   subject, atom_symbol(&scratch, "RetainedBasic"));
        AtomId expected[100];
        CettaCount len = 96u;
        for (CettaIndex i = 0u; i < len; i++) {
            Atom *atom = i % 2u ? declaration : atom_int(&scratch, (int64_t)i);
            if (i == 11u)
                atom = binary(&scratch, g_builtin_syms.colon, subject,
                             atom_symbol(&scratch, "RetainedOther"));
            if (i == 27u) {
                Atom *variable = atom_var(&scratch, "retained-type-parameter");
                atom = binary(&scratch, g_builtin_syms.colon, subject,
                    binary(&scratch, symbol_intern_cstr(g_symbols, "RetainedParam"), variable, variable));
            }
            if (i == 41u)
                atom = binary(&scratch, g_builtin_syms.colon, compound,
                             atom_symbol(&scratch, "RetainedCompound"));
            if (i == 63u)
                atom = binary(&scratch, g_builtin_syms.equals,
                             atom_symbol(&scratch, "retained-type-rule"), atom_int(&scratch, 19));
            expected[i] = store_atom(&universe, atom);
            space_add_atom_id(&space, expected[i]);
        }
        for (unsigned phase = 0u; phase < 9u; phase++) {
            if (phase == 3u || phase == 5u || phase == 7u) {
                Atom *atom = phase == 3u ? atom_var(&scratch, "retained-type-open-atom") :
                    phase == 5u ? declaration : atom_int(&scratch, 1007);
                expected[len] = store_atom(&universe, atom);
                space_add_atom_id(&space, expected[len++]);
            }
            assert_declarations_match_atoms(&space, &scratch, subjects, 3u);
            bool had_open_atoms = space.native.ty_idx.has_open_occurrences;
            if (!warm) space_mark_derived_state_dirty(&space);
            CettaIndex removed = len;
            for (CettaIndex i = 0u; i < len; i++) {
                Atom *atom = term_universe_get_atom(&universe, expected[i]);
                bool selected = phase == 2u ? atom_has_form(atom, g_builtin_syms.colon) :
                    phase == 4u ? atom->kind == ATOM_VAR :
                    phase == 6u ? atom_has_form(atom, g_builtin_syms.colon) &&
                                     atom_eq(atom->expr.elems[1], compound) :
                    phase == 8u ? atom_has_form(atom, g_builtin_syms.equals) :
                    phase == 7u ? i + 1u == len : atom->kind == ATOM_GROUNDED;
                if (selected) { removed = i; break; }
            }
            assert(removed < len);
            Atom *atom = term_universe_get_atom(&universe, expected[removed]);
            Atom *tail = term_universe_get_atom(&universe, expected[len - 1u]);
            bool ordered = api == 2u || kind != 0u;
            /* Removing an atom that may declare changes the declarations, and
             * so does moving one into the removed atom's place. */
            bool declaration_change = atom_may_declare(atom) ||
                (!ordered && removed + 1u < len && atom_may_declare(tail));
            uint64_t revision = space.declaration_revision;
            if (api == 2u) {
                uint8_t mask[100] = {0}; mask[removed] = 1u;
                CettaCount count = 0u;
                assert(space_remove_occurrence_mask_stable(&space, mask, len, &count));
                assert(count == 1u);
            } else {
                assert(api ? space_remove(&space, atom) : space_remove_atom_id(&space, expected[removed]));
            }
            if (ordered)
                memmove(expected + removed, expected + removed + 1u,
                        (size_t)(len - removed - 1u) * sizeof(*expected));
            else
                expected[removed] = expected[len - 1u];
            len--;
            assert_atom_ids(&space, expected, len);
            /* Marking data leaves every indexed declaration at its old
             * occurrence, even with an open occurrence.  A queue's front pop
             * advances its physical origin instead, which moves every
             * occurrence the index holds. */
            bool front_pop = api == 2u && space.kind == SPACE_KIND_QUEUE && removed == 0u;
            assert(space.native.ty_idx_dirty ==
                   (!warm || declaration_change || front_pop ||
                    (had_open_atoms && !space_has_marks(&space))));
            assert(space.declaration_revision == revision + (declaration_change ? 1u : 0u));
            assert_declarations_match_atoms(&space, &scratch, subjects, 3u);
        }
        space_free(&space); term_universe_free(&universe);
        arena_free(&scratch); arena_free(&persistent);
    }
    puts("PASS: 648 declaration-index removals preserve ordered types, duplicate declarations, coordinates and open-fact certificates against independent scans");
}

/* Every read owns a cut. Removing a position in the middle moves the
 * last physical tuple, and a subsequent insertion can repeat its value.
 * Both cuts and a partially read clone must survive that change, a table
 * shrink, relocation of the head directory and final settlement. */
static void test_packed_entry_views(TermUniverse *universe, Arena *a) {
    enum { COUNT = 5000 };
    Space s;
    space_init_with_universe(&s, universe);
    s.dense_from_first = true;
    SymbolId tag = symbol_intern_cstr(g_symbols, "kept-position");
    Atom *head = atom_symbol_id(a, tag);
    AtomId head_id = store_atom(universe, head);
    Atom *variable = atom_var_with_spelling(
        a, symbol_intern_cstr(g_symbols, "kept-x"), var_id_from_base(89001));
    Atom *query = atom_expr(a, (Atom *[]){head, variable}, 2u);
    AtomId *values = malloc(sizeof(*values) * COUNT);
    assert(values);
    for (unsigned j = 0; j < COUNT; ++j)
        values[j] = store_atom(universe, atom_int(a, j));
    assert(space_add_dense_tuples(&s, tag, head_id, 1, values, COUNT));
    assert(space_dense_facts(&s) == COUNT);
    SpaceOccurrenceCursor first, part, recent;
    assert(space_occurrence_cursor_init(&s, query, &first));
    assert(space_occurrence_cursor_lends_kept(&first));
    CettaIndex at;
    Atom *fact;
    assert(space_occurrence_cursor_next(&first, &at, &fact) == SPACE_OCCURRENCE_CURSOR_ITEM);
    assert(fact && atom_eq(fact->expr.elems[1], atom_int(a, 0)));
    assert(space_occurrence_cursor_clone(&first, &part));
    for (unsigned j = 1; j < COUNT - 2; ++j) {
        Atom *f = atom_expr(a, (Atom *[]){head, atom_int(a, j)}, 2u);
        assert(space_dense_remove_ground(&s, f) == 1u);
    }
    assert(space_add_dense_tuples(&s, tag, head_id, 1, values + 1, 1));
    assert(space_occurrence_cursor_init(&s, query, &recent));
    assert(space_dense_facts(&s) == 4u);
    for (unsigned j = 0; j < 17; ++j) {
        char name[64];
        snprintf(name, sizeof(name), "other-dense-%u", j);
        SymbolId other = symbol_intern_cstr(g_symbols, name);
        AtomId id = store_atom(universe, atom_symbol_id(a, other));
        assert(space_add_dense_tuples(&s, other, id, 1, values, 1));
    }
    for (unsigned j = 1; j < COUNT; ++j) {
        if (j == 530) space_dense_settle(&s, tag);
        assert(space_occurrence_cursor_next(&first, &at, &fact) == SPACE_OCCURRENCE_CURSOR_ITEM);
        assert(fact && atom_eq(fact->expr.elems[1], atom_int(a, j)));
        assert(atom_eq(fact, space_occurrence_cursor_atom(&first, at)));
    }
    assert(space_occurrence_cursor_next(&first, NULL, NULL) == SPACE_OCCURRENCE_CURSOR_END);
    space_occurrence_cursor_release(&first);
    for (unsigned j = 1; j < COUNT; ++j) {
        assert(space_occurrence_cursor_next(&part, NULL, &fact) == SPACE_OCCURRENCE_CURSOR_ITEM);
        assert(fact && atom_eq(fact->expr.elems[1], atom_int(a, j)));
    }
    space_occurrence_cursor_release(&part);
    const unsigned wanted[] = {0, COUNT - 2, COUNT - 1, 1};
    for (size_t j = 0; j < 4; ++j) {
        assert(space_occurrence_cursor_next(&recent, NULL, &fact) == SPACE_OCCURRENCE_CURSOR_ITEM);
        assert(fact && atom_eq(fact->expr.elems[1], atom_int(a, wanted[j])));
    }
    assert(space_occurrence_cursor_next(&recent, NULL, NULL) == SPACE_OCCURRENCE_CURSOR_END);
    space_occurrence_cursor_release(&recent);
    space_free(&s);
    free(values);
}

static Atom *one_column(Arena *a, Atom *head, unsigned n) {
    return atom_expr(a, (Atom *[]){head, atom_int(a, n)}, 2u);
}

/* Every survivor keeps its publication number even when the same
 * atom also occurs on the other side of a gap. The mask can remove
 * a prefix, a single middle occurrence, many runs, or the suffix. */
static void test_occurrence_runs(TermUniverse *universe, Arena *arena) {
    enum { ROWS = 193 };
    Space s;
    space_init_with_universe(&s, universe);
    Atom *tag = atom_symbol(arena, "occurrence-run");
    Atom *query = atom_expr2(arena, tag, atom_var(arena, "slot"));
    uint64_t numbers[ROWS];
    unsigned values[ROWS];
    unsigned n = ROWS;
    for (unsigned i = 0u; i < n; i++) {
        values[i] = i % 11u;
        space_add(&s, one_column(arena, tag, values[i]));
    }
    for (unsigned pass = 0u; pass < 6u; pass++) {
        SpaceOccurrenceCursor cursor;
        assert(space_occurrence_cursor_init(&s, query, &cursor));
        for (unsigned i = 0u; i < n; i++) {
            Atom *atom = NULL;
            assert(space_occurrence_cursor_next(&cursor, NULL, &atom) ==
                   SPACE_OCCURRENCE_CURSOR_ITEM);
            assert(atom_eq(atom, one_column(arena, tag, values[i])));
            uint64_t id = space_occurrence_cursor_number(&cursor);
            assert(id);
            if (!pass)
                numbers[i] = id;
            else
                assert(id == numbers[i]);
        }
        assert(space_occurrence_cursor_next(&cursor, NULL, NULL) ==
               SPACE_OCCURRENCE_CURSOR_END);
        space_occurrence_cursor_release(&cursor);
        if (pass == 5u)
            break;
        uint8_t mask[ROWS] = {0};
        unsigned kept = 0u;
        for (unsigned i = 0u; i < n; i++) {
            bool erase = pass == 0u ? i == 0u :
                         pass == 1u ? i == n / 2u :
                         pass == 2u ? i % 17u < 5u :
                         pass == 3u ? i % 2u :
                                      i + 7u >= n;
            if (erase)
                mask[i] = 1u;
            else {
                values[kept] = values[i];
                numbers[kept++] = numbers[i];
            }
        }
        CettaCount removed;
        assert(space_remove_occurrence_mask_stable(&s, mask, n, &removed));
        assert(removed == n - kept && space_length64(&s) == kept);
        n = kept;
    }
    space_free(&s);
}

/* An occurrence's number follows it across a dense migration, the
 * last-row swap, a physical contraction, and a return to native slots. */
static void test_occurrence_numbers(TermUniverse *u, Arena *a) {
    enum { LAST = 4098 };
    Space s;
    space_init_with_universe(&s, u);
    SymbolId tag = symbol_intern_cstr(g_symbols, "retained-identity");
    Atom *head = atom_symbol_id(a, tag);
    Atom *variable = atom_var_with_spelling(
        a, symbol_intern_cstr(g_symbols, "ticket-x"), var_id_from_base(89003));
    Atom *query = atom_expr(a, (Atom *[]){head, variable}, 2u);
    for (unsigned j = 0; j < LAST - 3; ++j)
        space_add(&s, one_column(a, head, j));
    uint64_t *numbers = calloc(LAST, sizeof(*numbers));
    assert(numbers);
    SpaceOccurrenceCursor r;
    assert(space_occurrence_cursor_init(&s, query, &r));
    assert(!space_occurrence_cursor_number(&r));
    Atom *fact;
    unsigned count = 0;
    while (space_occurrence_cursor_next(&r, NULL, &fact) == SPACE_OCCURRENCE_CURSOR_ITEM) {
        uint64_t id = space_occurrence_cursor_number(&r);
        assert(id && count < LAST - 3);
        assert(atom_eq(fact, one_column(a, head, count)));
        numbers[count++] = id;
    }
    assert(count == LAST - 3);
    space_occurrence_cursor_release(&r);
    for (unsigned j = LAST - 3; j < LAST; ++j)
        space_add(&s, one_column(a, head, j));
    assert(space_dense_facts(&s) == LAST);
    assert(space_occurrence_cursor_init(&s, query, &r));
    for (unsigned j = 0; j < LAST; ++j) {
        assert(space_occurrence_cursor_next(&r, NULL, &fact) == SPACE_OCCURRENCE_CURSOR_ITEM);
        uint64_t id = space_occurrence_cursor_number(&r);
        assert(id && atom_eq(fact, one_column(a, head, j)));
        if (numbers[j]) assert(id == numbers[j]);
        numbers[j] = id;
    }
    assert(space_dense_remove_ground(&s, one_column(a, head, 0)) == 1u);
    space_add(&s, one_column(a, head, 0));
    SpaceOccurrenceCursor fresh;
    assert(space_occurrence_cursor_init(&s, query, &fresh));
    for (unsigned j = 1; j <= LAST; ++j) {
        assert(space_occurrence_cursor_next(&fresh, NULL, &fact) == SPACE_OCCURRENCE_CURSOR_ITEM);
        assert(atom_eq(fact, one_column(a, head, j % LAST)));
        uint64_t id = space_occurrence_cursor_number(&fresh);
        if (j < LAST) assert(id == numbers[j]);
        else {
            assert(id && id != numbers[0]);
            numbers[0] = id;
        }
    }
    space_occurrence_cursor_release(&fresh);
    space_dense_settle(&s, tag);
    assert(space_dense_facts(&s) == 0);
    space_occurrence_cursor_release(&r);
    /* Ask by exact value even though settlement may permute the bag. */
    const unsigned probes[] = {0, 1, 1200, LAST - 1};
    for (unsigned j = 0; j < sizeof(probes) / sizeof(*probes); ++j) {
        unsigned n = probes[j];
        Atom *target = one_column(a, head, n);
        assert(space_occurrence_cursor_init(&s, target, &r));
        bool seen = false;
        while (space_occurrence_cursor_next(&r, NULL, &fact) == SPACE_OCCURRENCE_CURSOR_ITEM)
            if (atom_eq(fact, target)) {
                assert(space_occurrence_cursor_number(&r) == numbers[n] && !seen);
                seen = true;
            }
        assert(seen);
        space_occurrence_cursor_release(&r);
    }
    space_free(&s);
    free(numbers);
}

static void test_ordinary_numbering(TermUniverse *u, Arena *a) {
    for (unsigned queue = 0; queue < 2; ++queue) {
        Space s;
        space_init_with_universe(&s, u);
        s.kind = queue ? SPACE_KIND_QUEUE : SPACE_KIND_ATOM;
        AtomId id[3];
        for (unsigned j = 0; j < 3; ++j) {
            id[j] = store_atom(u, atom_int(a, j));
            space_add_atom_id(&s, id[j]);
        }
        Atom *any = atom_var_with_spelling(
            a, symbol_intern_cstr(g_symbols, "slot-x"), var_id_from_base(89004));
        SpaceOccurrenceCursor r;
        assert(space_occurrence_cursor_init(&s, any, &r));
        uint64_t numbers[3] = {0};
        for (unsigned j = 0; j < 3; ++j) {
            AtomId item;
            assert(space_occurrence_cursor_next_id(&r, NULL, &item) == SPACE_OCCURRENCE_CURSOR_ITEM);
            assert(item == id[j]);
            numbers[j] = space_occurrence_cursor_number(&r);
            assert(numbers[j] && (!j || numbers[j] > numbers[j - 1]));
        }
        space_occurrence_cursor_release(&r);
        assert(space_remove_atom_id(&s, id[0]));
        space_linearize(&s);
        space_add_atom_id(&s, id[2]);
        assert(space_occurrence_cursor_init(&s, any, &r));
        bool one = false, two = false, again = false;
        for (unsigned j = 0; j < 3; ++j) {
            AtomId item;
            assert(space_occurrence_cursor_next_id(&r, NULL, &item) == SPACE_OCCURRENCE_CURSOR_ITEM);
            uint64_t n = space_occurrence_cursor_number(&r);
            if (item == id[1]) { assert(n == numbers[1]); one = true; }
            else if (item == id[2] && n == numbers[2]) two = true;
            else { assert(item == id[2] && n > numbers[2]); again = true; }
        }
        assert(one && two && again);
        space_occurrence_cursor_release(&r);
        space_free(&s);
    }
}

/* Every selector of a relation must agree on occurrence identity,
 * even when a fixed second column chooses another posting than a
 * fixed first column. Follow the old entry view across swaps and
 * reuse of the very same values under fresh numbers. */
static void test_column_identities(TermUniverse *u, Arena *a) {
    enum { COUNT = 2500 };
    Space s;
    space_init_with_universe(&s, u);
    s.dense_from_first = true;
    SymbolId tag = symbol_intern_cstr(g_symbols, "column-ids");
    Atom *head = atom_symbol_id(a, tag);
    Atom *x = atom_var_with_spelling(a, symbol_intern_cstr(g_symbols, "key1"),
                                     var_id_from_base(89011));
    Atom *y = atom_var_with_spelling(a, symbol_intern_cstr(g_symbols, "key2"),
                                     var_id_from_base(89012));
    Atom *z = atom_var_with_spelling(a, symbol_intern_cstr(g_symbols, "key3"),
                                     var_id_from_base(89013));
    Atom *all = atom_expr(a, (Atom *[]){head, x, y, z}, 4);
    Atom *odds = atom_expr(a, (Atom *[]){head, x, atom_int(a, 1), z}, 4);
    Atom *first = atom_expr(a, (Atom *[]){head, atom_int(a, 3), y, z}, 4);
    Atom *cross = atom_expr(a, (Atom *[]){head, atom_int(a, 3), atom_int(a, 1), z}, 4);
    Atom **facts = malloc(COUNT * sizeof(*facts));
    uint64_t *numbers = malloc(COUNT * sizeof(*numbers));
    assert(facts && numbers);
    for (unsigned j = 0; j < COUNT; ++j) {
        facts[j] = atom_expr(a, (Atom *[]){head, atom_int(a, j % 7), atom_int(a, j % 2),
                                           atom_int(a, j)}, 4);
        space_add(&s, facts[j]);
    }
    assert(space_dense_facts(&s) == COUNT);
    SpaceOccurrenceCursor r;
    Atom *fact;
    const unsigned start[] = {0, 1, 3, 1, 3, 3};
    const unsigned stride[] = {1, 2, 7, 2, 7, 14};
    Atom *queries[] = {all, odds, first, odds, first, cross};
    for (unsigned k = 0; k < sizeof(queries) / sizeof(*queries); ++k) {
        assert(space_occurrence_cursor_init(&s, queries[k], &r));
        for (unsigned j = start[k]; j < COUNT; j += stride[k]) {
            assert(space_occurrence_cursor_next(&r, NULL, &fact) == SPACE_OCCURRENCE_CURSOR_ITEM);
            assert(atom_eq(facts[j], fact));
            uint64_t id = space_occurrence_cursor_number(&r);
            if (!k) { assert(id); numbers[j] = id; }
            else assert(id == numbers[j]);
        }
        assert(space_occurrence_cursor_next(&r, NULL, NULL) == SPACE_OCCURRENCE_CURSOR_END);
        space_occurrence_cursor_release(&r);
    }
    assert(space_occurrence_cursor_init(&s, cross, &r));
    SpaceOccurrenceCursor pinned;
    assert(space_occurrence_cursor_init(&s, facts[3], &pinned));
    for (unsigned j = 3; j < COUNT; j += 14) {
        assert(space_dense_remove_ground(&s, facts[j]) == 1);
        space_add(&s, facts[j]);
    }
    assert(space_occurrence_cursor_next(&pinned, NULL, &fact) == SPACE_OCCURRENCE_CURSOR_ITEM);
    assert(atom_eq(fact, facts[3]));
    assert(space_occurrence_cursor_number(&pinned) == numbers[3]);
    space_occurrence_cursor_release(&pinned);
    for (unsigned j = 3; j < COUNT; j += 14) {
        assert(space_occurrence_cursor_next(&r, NULL, &fact) == SPACE_OCCURRENCE_CURSOR_ITEM);
        assert(atom_eq(fact, facts[j]) && space_occurrence_cursor_number(&r) == numbers[j]);
    }
    assert(space_occurrence_cursor_next(&r, NULL, NULL) == SPACE_OCCURRENCE_CURSOR_END);
    space_occurrence_cursor_release(&r);
    for (unsigned j = 3; j < COUNT; j += 14) {
        assert(space_occurrence_cursor_init(&s, cross, &r));
        assert(space_occurrence_cursor_next(&r, NULL, &fact) == SPACE_OCCURRENCE_CURSOR_ITEM);
        assert(atom_eq(fact, facts[j]) && space_occurrence_cursor_number(&r) != numbers[j]);
        space_occurrence_cursor_release(&r);
        assert(space_dense_remove_ground(&s, facts[j]) == 1);
    }
    assert(space_occurrence_cursor_init(&s, cross, &r));
    assert(space_occurrence_cursor_next(&r, NULL, NULL) == SPACE_OCCURRENCE_CURSOR_END);
    space_occurrence_cursor_release(&r);
    space_free(&s);
    free(facts);
    free(numbers);
}

static void test_store_effect_contract(TermUniverse *universe, Arena *scratch) {
    Space space;
    space_init_with_universe(&space, universe);
    Atom *a_atom = atom_symbol(scratch, "store-effect-a");
    Atom *b_atom = atom_symbol(scratch, "store-effect-b");
    Atom *c_atom = atom_symbol(scratch, "store-effect-c");
    Atom *d_atom = atom_symbol(scratch, "store-effect-d");
    AtomId a = store_atom(universe, a_atom);
    AtomId b = store_atom(universe, b_atom);
    AtomId c = store_atom(universe, c_atom);
    AtomId d = store_atom(universe, d_atom);
    const AtomId initial[] = {a, b, a, c};
    for (size_t i = 0u; i < sizeof(initial) / sizeof(initial[0]); i++)
        space_add_atom_id(&space, initial[i]);

    /* Duplicate takes retain their positions and values.  An unrelated append
     * after preparation neither stales the selection nor becomes selected. */
    uint8_t *mask = cetta_malloc(4u);
    mask[0] = 1u; mask[1] = 0u; mask[2] = 1u; mask[3] = 0u;
    SpaceStoreEffect effect;
    SpaceStoreReceipt receipt;
    space_store_effect_init(&effect);
    space_store_receipt_init(&receipt);
    assert(space_store_effect_prepare_remove_mask(
        &effect, &space, mask, 4u, 2u, NULL, &receipt));
    space_add_atom_id(&space, d);
    CettaCount removed = 0u;
    assert(space_store_effect_publish(&effect, &receipt, &removed) ==
           SPACE_STORE_PUBLISH_PUBLISHED);
    assert(removed == 2u && receipt.len == 2u);
    assert(receipt.positions[0] == 0u && receipt.positions[1] == 2u);
    assert(atom_eq(receipt.items[0], a_atom) && atom_eq(receipt.items[1], a_atom));
    const AtomId survivors[] = {b, c, d};
    assert_atom_ids(&space, survivors, 3u);
    /* Publication is one-shot: replay cannot consume another equal atom. */
    assert(space_store_effect_publish(&effect, NULL, NULL) ==
           SPACE_STORE_PUBLISH_ERROR);
    assert_atom_ids(&space, survivors, 3u);
    space_store_effect_dispose(&effect);
    assert(space_remove_atom_id(&space, b));
    /* The retained receipt owns its atoms after publication and later mutation. */
    assert(receipt.len == 2u && atom_eq(receipt.items[0], a_atom));
    space_store_receipt_dispose(&receipt);

    /* A rewritten prefix is stale/retry, not no-match and not a partial take. */
    mask = cetta_malloc(1u);
    mask[0] = 1u;
    space_store_effect_init(&effect);
    space_store_receipt_init(&receipt);
    assert(space_store_effect_prepare_remove_mask(
        &effect, &space, mask, 1u, 1u, NULL, &receipt));
    assert(space_remove_atom_id(&space, c));
    assert(space_store_effect_publish(&effect, &receipt, &removed) ==
           SPACE_STORE_PUBLISH_STALE);
    assert(removed == 0u && receipt.len == 0u && receipt.committed_revision == 0u);
    assert_atom_ids(&space, &d, 1u);
    space_store_effect_dispose(&effect);
    space_store_receipt_dispose(&receipt);

    /* No occurrence is a successful empty observation with no success receipt. */
    space_store_effect_init(&effect);
    space_store_receipt_init(&receipt);
    assert(space_store_effect_prepare_remove_one(
        &effect, &space, a_atom, a, &receipt));
    assert(space_store_effect_publish(&effect, &receipt, &removed) ==
           SPACE_STORE_PUBLISH_NO_MATCH);
    assert(removed == 0u && receipt.len == 0u && space_length64(&space) == 1u);
    space_store_effect_dispose(&effect);
    space_store_receipt_dispose(&receipt);

    /* A make receipt outlives both the source arena and the stored atom. */
    Arena source;
    arena_init(&source);
    Atom *e_atom = atom_symbol(&source, "store-effect-e");
    space_store_effect_init(&effect);
    space_store_receipt_init(&receipt);
    assert(space_store_effect_prepare_add(
        &effect, &space, NULL, &source, e_atom, &receipt));
    assert(space_store_effect_publish(&effect, &receipt, NULL) ==
           SPACE_STORE_PUBLISH_PUBLISHED);
    assert(receipt.len == 1u && space_length64(&space) == 2u);
    space_store_effect_dispose(&effect);
    arena_free(&source);
    AtomId stored_e = space_get_atom_id_at64(&space, 1u);
    assert(space_remove_atom_id(&space, stored_e));
    assert(receipt.len == 1u &&
           atom_is_symbol(receipt.items[0], "store-effect-e"));
    space_store_receipt_dispose(&receipt);

    /* An idempotent set admission has no make in its requested receipt. */
    Space set;
    space_init_with_universe(&set, universe);
    set.kind = SPACE_KIND_SET;
    space_add_atom_id(&set, d);
    space_store_effect_init(&effect);
    space_store_receipt_init(&receipt);
    assert(space_store_effect_prepare_add(
        &effect, &set, NULL, NULL, d_atom, &receipt));
    assert(space_store_effect_publish(&effect, &receipt, NULL) ==
           SPACE_STORE_PUBLISH_PUBLISHED);
    assert(receipt.len == 0u && space_length64(&set) == 1u);
    space_store_effect_dispose(&effect);
    space_store_receipt_dispose(&receipt);
    space_free(&set);

    /* Rejected repreparation leaves the pending operation untouched. */
    Space lifecycle;
    space_init_with_universe(&lifecycle, universe);
    space_add_atom_id(&lifecycle, a);
    space_store_effect_init(&effect);
    assert(space_store_effect_prepare_add(
        &effect, &lifecycle, NULL, NULL, b_atom, NULL));
    assert(effect.preparation_id == 0u); /* no receipt, no shared id work */
    SpaceStoreEffectKind pending_kind = effect.kind;
    uint64_t pending_preparation = effect.preparation_id;
    assert(!space_store_effect_prepare_remove_one(
        &effect, &lifecycle, a_atom, a, NULL));
    assert(effect.kind == pending_kind &&
           effect.preparation_id == pending_preparation);
    assert(space_store_effect_publish(&effect, NULL, &removed) ==
           SPACE_STORE_PUBLISH_PUBLISHED);
    assert(removed == 0u && space_length64(&lifecycle) == 2u);
    space_store_effect_dispose(&effect);

    /* Receipts are preparation-bound and survive an effect's structural move.
     * A foreign receipt is rejected before a write and remains usable by its
     * own preparation; neither operation is consumed by the mismatch. */
    SpaceStoreEffect other;
    SpaceStoreReceipt other_receipt;
    space_store_effect_init(&effect);
    space_store_effect_init(&other);
    space_store_receipt_init(&receipt);
    space_store_receipt_init(&other_receipt);
    assert(space_store_effect_prepare_remove_one(
        &effect, &lifecycle, a_atom, a, &receipt));
    assert(space_store_effect_prepare_remove_one(
        &other, &lifecycle, b_atom, b, &other_receipt));
    assert(receipt.preparation_id != other_receipt.preparation_id);
    SpaceStoreEffect moved = effect;
    space_store_effect_init(&effect); /* ownership moved with the structure */
    assert(space_store_effect_publish(&moved, &other_receipt, &removed) ==
           SPACE_STORE_PUBLISH_ERROR);
    assert(removed == 0u && space_length64(&lifecycle) == 2u);
    assert(other_receipt.len == 1u &&
           atom_is_symbol(other_receipt.items[0], "store-effect-b"));
    assert(space_store_effect_publish(&moved, &receipt, &removed) ==
           SPACE_STORE_PUBLISH_PUBLISHED);
    assert(removed == 1u && space_length64(&lifecycle) == 1u &&
           atom_is_symbol(space_get_at64(&lifecycle, 0u), "store-effect-b"));
    assert(space_store_effect_publish(&other, &other_receipt, &removed) ==
           SPACE_STORE_PUBLISH_PUBLISHED);
    assert(removed == 1u && space_length64(&lifecycle) == 0u);
    space_store_effect_dispose(&effect);
    space_store_effect_dispose(&moved);
    space_store_effect_dispose(&other);
    space_store_receipt_dispose(&receipt);
    space_store_receipt_dispose(&other_receipt);
    space_free(&lifecycle);

    /* Exact removal selects a relation-backed fact and its equal atom copy as
     * one effect.  An unrelated append survives and does not join the take. */
    SymbolId edge = symbol_intern_cstr(g_symbols, "store-effect-edge");
    AtomId edge_head = store_atom(universe, atom_symbol_id(scratch, edge));
    Atom *edge_atoms[3];
    AtomId edge_ids[3], columns[6];
    for (int64_t i = 0; i < 3; i++) {
        edge_atoms[i] = edge_value(scratch, edge, i);
        edge_ids[i] = store_atom(universe, edge_atoms[i]);
        columns[2 * i] = store_atom(universe, atom_int(scratch, i));
        columns[2 * i + 1] = store_atom(universe, atom_int(scratch, i + 1000));
    }
    Space dense;
    space_init_with_universe(&dense, universe);
    dense.dense_from_first = true;
    assert(space_add_dense_tuples(&dense, edge, edge_head, 2u, columns, 3u));
    space_add_atom_id(&dense, edge_ids[1]);
    space_add_atom_id(&dense, d);
    assert(space_dense_facts(&dense) == 3u && space_length64(&dense) == 5u);
    space_store_effect_init(&effect);
    space_store_receipt_init(&receipt);
    assert(space_store_effect_prepare_remove_exact(
        &effect, &dense, edge, &edge_ids[1], 1u, edge_atoms[1], &receipt));
    assert(effect.selected_len == 2u && space_length64(&dense) == 5u);
    space_add_atom_id(&dense, c);
    removed = 0u;
    assert(space_store_effect_publish(&effect, &receipt, &removed) ==
           SPACE_STORE_PUBLISH_PUBLISHED);
    assert(removed == 2u && receipt.len == 2u);
    assert(space_dense_facts(&dense) == 2u && space_length64(&dense) == 4u);
    size_t selected_seen = 0u, edge0_seen = 0u, edge2_seen = 0u;
    size_t c_seen = 0u, d_seen = 0u;
    for (CettaIndex i = 0u; i < space_length64(&dense); i++) {
        AtomId id = space_get_atom_id_at64(&dense, i);
        selected_seen += id == edge_ids[1];
        edge0_seen += id == edge_ids[0];
        edge2_seen += id == edge_ids[2];
        c_seen += id == c;
        d_seen += id == d;
    }
    assert(selected_seen == 0u && edge0_seen == 1u && edge2_seen == 1u &&
           c_seen == 1u && d_seen == 1u);
    assert(atom_eq(receipt.items[0], edge_atoms[1]) &&
           atom_eq(receipt.items[1], edge_atoms[1]));
    assert(space_store_effect_publish(&effect, NULL, NULL) ==
           SPACE_STORE_PUBLISH_ERROR);
    space_store_effect_dispose(&effect);
    space_store_receipt_dispose(&receipt);

    /* Batched dense ids record their own flags before publication.  Repeated
     * ids select one relation fact, not an impossible second physical copy. */
    Space batched;
    space_init_with_universe(&batched, universe);
    batched.dense_from_first = true;
    assert(space_add_dense_tuples(&batched, edge, edge_head, 2u, columns, 3u));
    AtomId distinct_ids[] = {edge_ids[0], edge_ids[1]};
    space_store_effect_init(&effect);
    space_store_receipt_init(&receipt);
    assert(space_store_effect_prepare_remove_exact(
        &effect, &batched, edge, distinct_ids, 2u, NULL, &receipt));
    assert(effect.selected_len == 2u && receipt.len == 2u &&
           receipt.preparation_id == effect.preparation_id);
    assert(atom_eq(receipt.items[0], edge_atoms[0]) &&
           atom_eq(receipt.items[1], edge_atoms[1]));
    assert(space_store_effect_publish(&effect, &receipt, &removed) ==
           SPACE_STORE_PUBLISH_PUBLISHED);
    assert(removed == 2u && receipt.len == 2u &&
           space_dense_facts(&batched) == 1u && space_length64(&batched) == 1u);
    space_store_effect_dispose(&effect);
    space_store_receipt_dispose(&receipt);

    AtomId repeated_ids[] = {edge_ids[2], edge_ids[2]};
    space_store_effect_init(&effect);
    space_store_receipt_init(&receipt);
    assert(space_store_effect_prepare_remove_exact(
        &effect, &batched, edge, repeated_ids, 2u, NULL, &receipt));
    assert(effect.selected_len == 1u && receipt.len == 1u &&
           atom_eq(receipt.items[0], edge_atoms[2]));
    assert(space_store_effect_publish(&effect, &receipt, &removed) ==
           SPACE_STORE_PUBLISH_PUBLISHED);
    assert(removed == 1u && receipt.len == 1u &&
           space_dense_facts(&batched) == 0u && space_length64(&batched) == 0u);
    space_store_effect_dispose(&effect);
    space_store_receipt_dispose(&receipt);
    /* Immediate exact removal uses the same completed selection without a
     * retained effect.  Pure dense removal needs no preliminary membership
     * query; mixed removal publishes every equal atom and the relation fact. */
    Space immediate;
    space_init_with_universe(&immediate, universe);
    immediate.dense_from_first = true;
    assert(space_add_dense_tuples(&immediate, edge, edge_head, 2u, columns, 3u));
    CettaCount immediate_atoms = 99u;
    assert(space_remove_exact_ids_immediate(
        &immediate, edge, &edge_ids[1], 1u, edge_atoms[1],
        &removed, &immediate_atoms));
    assert(removed == 1u && immediate_atoms == 0u &&
           space_dense_facts(&immediate) == 2u &&
           space_length64(&immediate) == 2u);
    space_add_atom_id(&immediate, edge_ids[0]);
    space_add_atom_id(&immediate, edge_ids[0]);
    assert(space_remove_exact_ids_immediate(
        &immediate, edge, &edge_ids[0], 1u, edge_atoms[0],
        &removed, &immediate_atoms));
    assert(removed == 3u && immediate_atoms == 2u &&
           space_dense_facts(&immediate) == 1u &&
           space_length64(&immediate) == 1u &&
           space_get_atom_id_at64(&immediate, 0u) == edge_ids[2]);
    assert(space_remove_exact_ids_immediate(
        &immediate, edge, &edge_ids[1], 1u, edge_atoms[1],
        &removed, &immediate_atoms));
    assert(removed == 0u && immediate_atoms == 0u &&
           space_length64(&immediate) == 1u);
    space_free(&immediate);

    space_free(&batched);
    space_free(&dense);

    /* The general mask owns the same dense selection after representation
     * settlement; it is not a second dense-then-mask publication. */
    Space folded;
    space_init_with_universe(&folded, universe);
    folded.dense_from_first = true;
    assert(space_add_dense_tuples(&folded, edge, edge_head, 2u, columns, 2u));
    space_add_atom_id(&folded, edge_ids[0]);
    assert(space_dense_facts(&folded) == 2u && space_length64(&folded) == 3u);
    mask = cetta_malloc(3u);
    mask[0] = 1u; mask[1] = 0u; mask[2] = 0u;
    space_store_effect_init(&effect);
    space_store_receipt_init(&receipt);
    assert(space_store_effect_prepare_remove_mask(
        &effect, &folded, mask, 3u, 1u, edge_atoms[0], &receipt));
    assert(effect.selected_len == 2u && space_dense_facts(&folded) == 0u);
    removed = 0u;
    assert(space_store_effect_publish(&effect, &receipt, &removed) ==
           SPACE_STORE_PUBLISH_PUBLISHED);
    assert(removed == 2u && receipt.len == 2u && space_length64(&folded) == 1u);
    assert(space_get_atom_id_at64(&folded, 0u) == edge_ids[1]);
    space_store_effect_dispose(&effect);
    space_store_receipt_dispose(&receipt);
    space_free(&folded);

    space_free(&space);
    puts("PASS: prepared store effects preserve duplicates, dense/exact/mask publication, append/stale boundaries and owned receipts");
}

/* A declaration forces singular replay. It keeps its successful prefix,
 * reports the refused input and never attempts the suffix. */
static void check_refused_replay(TermUniverse *universe, Arena *arena, SpaceKind kind) {
    Space s;
    space_init_with_universe(&s, universe);
    s.kind = kind;
    space_set_strict(&s, space_kind_plans[kind].strict);
    AtomId prefix = store_atom(universe, binary(arena, symbol_intern_cstr(g_symbols, "="),
        atom_symbol(arena, "replay-left"), atom_symbol(arena, "replay-right")));
    AtomId suffix = store_atom(universe, atom_symbol(arena, "unreached"));
    AtomId request[] = {prefix, CETTA_ATOM_ID_NONE, suffix};
    assert(!space_add_atom_ids_batch(&s, request, 3u));
    assert_atom_ids(&s, &prefix, 1u);
    assert(space_add_atom_ids_batch(&s, &suffix, 1u));
    assert_atom_ids(&s, (AtomId[]){prefix, suffix}, 2u);
    space_free(&s);
}

/* A cursor can outlive the representation that lent it its facts.
 * Leave a row retired before the first index is built and another after.
 * Hold the older reader while the owner sheds the relation. */
static void test_nested_snapshots(bool settle) {
    enum { N = 325 };
    Arena arena, persistent;
    TermUniverse u;
    arena_init(&arena);
    arena_init(&persistent);
    term_universe_init(&u);
    term_universe_set_persistent_arena(&u, &persistent);
    term_universe_set_collection_mode(&u, TERM_UNIVERSE_COLLECTION_RECLAIM);
    assert(term_universe_collect(&u, NULL) && u.counting);
    Space s;
    space_init_with_universe(&s, &u);
    s.dense_from_first = true;
    SymbolId tag = symbol_intern_cstr(g_symbols, "retained-branch");
    Atom *inner = atom_symbol(&arena, "twig");
    Atom *v = atom_var_with_spelling(&arena, symbol_intern_cstr(g_symbols, "twig-index"),
                                     var_id_from_base(89091));
    Atom *q = binary(&arena, tag, one_column(&arena, inner, 1),
                     atom_expr(&arena, (Atom *[]){inner, v}, 2u));
    Atom *fact[N];
    for (unsigned j = 0; j < N; ++j) {
        fact[j] = binary(&arena, tag, one_column(&arena, inner, j % 2),
                         one_column(&arena, inner, j));
        space_add(&s, fact[j]);
    }
    assert(space_dense_facts(&s) >= N-1);
    /* The occurrence that established the shape may still be in the
     * ordinary prefix. Isolate the packed reader for this test. */
    if (s.native.len) {
        assert(s.native.len == 1);
        assert(space_remove_atom_id(&s, store_atom(&u, fact[0])));
    }
    const CettaCount size = space_dense_facts(&s);
    assert(size == space_length64(&s));
    SpaceOccurrenceCursor old, current, other;
    assert(space_occurrence_cursor_init(&s, q, &old));
    assert(space_occurrence_cursor_lends_kept(&old));
    assert(space_dense_remove_ground(&s, fact[3]) == 1);
    assert(term_universe_collect(&u, NULL));
    for (unsigned k = 0; k < 2; ++k) {
        assert(space_occurrence_cursor_init(&s, q, &current));
        for (unsigned j = 1; j < N; j += 2) {
            if (j == 3) continue;
            Atom *value = NULL;
            assert(space_occurrence_cursor_next(&current, NULL, &value) ==
                   SPACE_OCCURRENCE_CURSOR_ITEM);
            assert(value && atom_eq(fact[j], value));
        }
        assert(space_occurrence_cursor_next(&current, NULL, NULL) ==
               SPACE_OCCURRENCE_CURSOR_END);
        space_occurrence_cursor_release(&current);
    }
    assert(space_occurrence_cursor_init(&s, q, &other));
    assert(space_dense_remove_ground(&s, fact[5]) == 1);
    if (settle) {
        space_dense_settle(&s, tag);
        assert(!space_dense_facts(&s) && space_length64(&s) == size-2);
        assert(term_universe_collect(&u, NULL));
    }
    space_free(&s);
    assert(term_universe_collect(&u, NULL));
    uint64_t numbers[N] = {0};
    for (unsigned k = 0; k < 2; ++k) {
        SpaceOccurrenceCursor *reader = k ? &other : &old;
        for (unsigned j = 1; j < N; j += 2) {
            if (k && j == 3) continue;
            size_t kept = SIZE_MAX;
            AtomId id = CETTA_ATOM_ID_NONE;
            assert(space_occurrence_cursor_next_kept(reader, NULL, &id, &kept) ==
                   SPACE_OCCURRENCE_CURSOR_ITEM);
            assert(kept != SIZE_MAX);
            uint64_t n = space_occurrence_cursor_number(reader);
            assert(n && (!k || n == numbers[j]));
            numbers[j] = n;
            if (j == 5) assert(term_universe_collect(&u, NULL));
            id = space_occurrence_cursor_lend_kept(reader, kept);
            assert(id != CETTA_ATOM_ID_NONE);
            Atom *value = term_universe_copy_atom(&u, &arena, id);
            assert(value && atom_eq(fact[j], value));
        }
        assert(space_occurrence_cursor_next(reader, NULL, NULL) == SPACE_OCCURRENCE_CURSOR_END);
        space_occurrence_cursor_release(reader);
        assert(term_universe_collect(&u, NULL));
    }
    term_universe_free(&u);
    arena_free(&arena);
    arena_free(&persistent);
}

int main(void) {
    SymbolTable symbols;
    Arena persistent;
    Arena scratch;
    TermUniverse universe;

    init_symbols(&symbols);
    arena_init(&persistent);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);

    check_refused_replay(&universe, &scratch, SPACE_KIND_ATOM);
    check_refused_replay(&universe, &scratch, SPACE_KIND_SET);
    check_refused_replay(&universe, &scratch, SPACE_KIND_MAP);

#if CETTA_BUILD_WITH_RUNTIME_STATS
    cetta_runtime_stats_reset();
    cetta_runtime_stats_enable();
#endif

    test_cold_candidate_cursor(&universe, &scratch);
    test_duplicate_order_and_open_patterns(&universe, &scratch);
    test_remove_all_releases_small_indexes(&universe, &scratch);
    test_partial_remove_releases_small_indexes(&universe, &scratch);
    test_bounded_graph_index(&universe, &scratch);
    test_queue_linearization(&universe, &scratch);
    test_repeated_churn_is_amortized(&universe, &scratch);
    test_leaf_registry_against_ground_atoms(&scratch);
    test_occurrence_cursor_exact_clone(&universe, &scratch);
    test_occurrence_cursor_fused_delivery();
    test_atom_id_removal_preserves_pinned_view(&universe, &scratch);
    test_reset_releases_storage_after_readers(&universe, &scratch);
    test_small_frontier_retains_live_index(&universe, &scratch);
    test_lazy_merge_and_independent_clones(&universe, &scratch);
    test_full_frontier_sequence(&universe, &scratch);
    check_marked_equation_receipts(&universe, &scratch);
    test_equation_coordinate_retention();
    test_single_erasure_equation_retention();
    test_declaration_retention();
    test_nested_snapshots(false);
    test_nested_snapshots(true);
    test_column_identities(&universe, &scratch);
    test_occurrence_runs(&universe, &scratch);
    test_occurrence_numbers(&universe, &scratch);
    test_ordinary_numbering(&universe, &scratch);
    test_packed_entry_views(&universe, &scratch);
    test_store_effect_contract(&universe, &scratch);

#if CETTA_BUILD_WITH_RUNTIME_STATS
    CettaRuntimeStats stats;
    cetta_runtime_stats_snapshot(&stats);
    uint64_t attempts = stats.counters[
        CETTA_RUNTIME_COUNTER_SPACE_STABLE_COORDINATE_TRANSPORT_ATTEMPT];
    uint64_t commits = stats.counters[
        CETTA_RUNTIME_COUNTER_SPACE_STABLE_COORDINATE_TRANSPORT_COMMIT];
    uint64_t declines = stats.counters[
        CETTA_RUNTIME_COUNTER_SPACE_STABLE_COORDINATE_TRANSPORT_DECLINE];
    uint64_t errors = stats.counters[
        CETTA_RUNTIME_COUNTER_SPACE_STABLE_COORDINATE_TRANSPORT_ERROR];
    assert(attempts == commits + declines + errors);
    assert(commits > 0u);
    assert(declines == 0u);
    assert(errors == 1u);
    assert(stats.counters[
        CETTA_RUNTIME_COUNTER_SPACE_STABLE_COORDINATE_TRANSPORT_REMOVED_LEAF]
        > 0u);
    assert(stats.counters[
        CETTA_RUNTIME_COUNTER_SPACE_STABLE_COORDINATE_TRANSPORT_RETAINED_MOVE]
        > 0u);
    assert(stats.counters[
        CETTA_RUNTIME_COUNTER_NATIVE_STALE_INDEX_AMORTIZED_REBUILD] > 0u);
    assert(stats.counters[
        CETTA_RUNTIME_COUNTER_NATIVE_STALE_INDEX_SMALL_SPACE_RELEASE] > 0u);
    cetta_runtime_stats_disable();
#endif

    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
    g_symbols = NULL;
    symbol_table_free(&symbols);
    puts("PASS: stable occurrence coordinate transport");
    return 0;
}
