#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "parser.h"
#include "eval_completion.h"
#include "shared_transition.h"
#include "space.h"
#include "stats.h"
#include "symbol.h"
#include "tests/test_runtime_stats_stubs.h"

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
    /* The fixture owns no backend indexes. Its native atoms can contract
     * once the caller supplies the surviving coordinates in order. */
    assert(s && transport && transport->source_len == s->native.len);
    assert(!s->match_backend.native.match_trie && !s->match_backend.native.stree);
    CettaIndex target = 0u;
    for (CettaIndex source = 0u; source < transport->source_len; source++) {
        CettaIndex mapped = transport->source_to_target[source];
        if (mapped != SPACE_OCCURRENCE_COORDINATE_REMOVED)
            assert(mapped == target++);
    }
    assert(target == transport->target_len);
    return SPACE_BACKEND_BATCH_APPLIED;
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
    return s ? s->native.len - s->native.marked : 0u;
}

static AtomId test_space_native_atom_id_at(const Space *s, uint64_t idx) {
    if (!s || !s->atom_ids || idx >= space_match_backend_logical_len64(s))
        return CETTA_ATOM_ID_NONE;
    idx = space_marks_select(s, idx);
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

/* A generated builtin classification belongs to the symbol-table instance:
 * the same numeric id can name an inert symbol in the next session. */
static void test_generated_effect_symbol_instances(void) {
    SymbolId old_writer = SYMBOL_ID_NONE;
    for (unsigned instance = 0u; instance < 2u; instance++) {
        SymbolTable symbols;
        symbol_table_init(&symbols);
        if (instance != 0u) {
            for (SymbolId id = 1u; id <= old_writer; id++) {
                char name[64];
                snprintf(name, sizeof(name), "effect-instance-padding-%u", id);
                assert(symbol_intern_cstr(&symbols, name) == id);
            }
        }
        symbol_table_init_builtins(&symbols, &g_builtin_syms);
        g_symbols = &symbols;
        Arena persistent;
        arena_init(&persistent);
        TermUniverse universe;
        term_universe_init(&universe);
        term_universe_set_persistent_arena(&universe, &persistent);
        Space space;
        space_init_with_universe(&space, &universe);
        space.kind = SPACE_KIND_STACK;
        if (instance == 0u) {
            old_writer = g_builtin_syms.println_bang;
        } else {
            assert((space_query_effect_for_head(&space, old_writer, CETTA_RULE_SYNTAX_ORDINARY, NULL) &
                    CETTA_GSLT_QUERY_EFFECT_WORLD_WRITE) == 0u);
        }
        assert(space_query_effect_for_head(
            &space, g_builtin_syms.println_bang, CETTA_RULE_SYNTAX_ORDINARY, NULL) ==
            CETTA_GSLT_QUERY_EFFECT_WORLD_WRITE);
        assert(space_query_effect_for_head(&space,
            symbol_intern_cstr(g_symbols, "tf:prepare-view"),
            CETTA_RULE_SYNTAX_ORDINARY, NULL) &
            CETTA_GSLT_QUERY_EFFECT_WORLD_WRITE);
        space_free(&space);
        term_universe_free(&universe);
        arena_free(&persistent);
        g_symbols = NULL;
        symbol_table_free(&symbols);
    }
}

static Atom *make_pair(Arena *a, SymbolId pair_sym, int64_t lhs, int64_t rhs) {
    Atom *elems[3] = {
        atom_symbol_id(a, pair_sym),
        atom_int(a, lhs),
        atom_int(a, rhs),
    };
    return atom_expr(a, elems, 3);
}

static Atom *make_pair_var(Arena *a, SymbolId pair_sym) {
    Atom *elems[3] = {
        atom_symbol_id(a, pair_sym),
        atom_var_with_id(a, "x", var_id_from_base(1)),
        atom_int(a, 2),
    };
    return atom_expr(a, elems, 3);
}

static Atom *make_boxed_space(Arena *a, SymbolId box_sym, Space *space) {
    Atom *elems[2] = {
        atom_symbol_id(a, box_sym),
        atom_space(a, space),
    };
    return atom_expr(a, elems, 2);
}

static void reset_test_counters(void) {
    test_runtime_stats_reset_counters();
}

static uint64_t test_counter(CettaRuntimeCounter counter) {
    return test_runtime_stats_counter(counter);
}

static void assert_exact_match_one(Space *space, Atom *query, CettaIndex want) {
    uint32_t *matches = NULL;
    uint32_t nmatches = space_exact_match_indices(space, query, &matches);
    assert(nmatches == 1);
    assert(matches != NULL);
    assert(matches[0] == want);
    free(matches);
}

static void assert_exact_match_none(Space *space, Atom *query) {
    uint32_t *matches = NULL;
    uint32_t nmatches = space_exact_match_indices(space, query, &matches);
    assert(nmatches == 0);
    assert(matches == NULL);
}

static void assert_space_mutation_receipts_follow_tokens(
        bool read_changed, bool equation_projection_changed) {
    uint64_t data_only = test_counter(
        CETTA_RUNTIME_COUNTER_SPACE_MUTATION_PUBLISH_DATA_ONLY);
    uint64_t equation = test_counter(
        CETTA_RUNTIME_COUNTER_SPACE_MUTATION_PUBLISH_EQUATION);
    uint64_t opaque = test_counter(
        CETTA_RUNTIME_COUNTER_SPACE_MUTATION_PUBLISH_OPAQUE);
    assert(test_counter(CETTA_RUNTIME_COUNTER_SPACE_REVISION_BUMP) ==
           data_only + equation + opaque);
    assert(test_counter(
               CETTA_RUNTIME_COUNTER_SPACE_EQUATION_REVISION_BUMP) ==
           equation + opaque);
    assert((data_only + equation + opaque != 0u) == read_changed);
    assert((equation + opaque != 0u) == equation_projection_changed);
}

/* The program projection (equations and `:` declarations) is what
   callability, named arity, and effect classification read.  Its token must
   ignore data-only mutations, advance on either kind of program occurrence,
   and leave the equation-occurrence token untouched by a declaration. */
static void test_space_program_projection_tokens(void) {
    Arena persistent;
    Arena scratch;
    TermUniverse universe;
    Space ordered;

    arena_init(&persistent);
    arena_set_runtime_kind(
        &persistent, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    space_init_with_universe(&ordered, &universe);
    ordered.kind = SPACE_KIND_STACK;

    SymbolId head = symbol_intern_cstr(
        g_symbols, "program-token-head");
    Atom *lhs_elems[1] = { atom_symbol_id(&scratch, head) };
    Atom *lhs = atom_expr(&scratch, lhs_elems, 1u);
    Atom *equation = atom_expr3(
        &scratch,
        atom_symbol_id(&scratch, g_builtin_syms.equals),
        lhs, atom_int(&scratch, 1));
    Atom *declaration = atom_expr3(
        &scratch,
        atom_symbol_id(&scratch, g_builtin_syms.colon),
        atom_symbol_id(&scratch, head),
        atom_symbol(&scratch, "Number"));
    /* A `:` form of the wrong arity is data, not a declaration. */
    Atom *colon_data_elems[2] = {
        atom_symbol_id(&scratch, g_builtin_syms.colon),
        atom_symbol_id(&scratch, head),
    };
    Atom *colon_data = atom_expr(&scratch, colon_data_elems, 2u);
    Atom *data = atom_symbol(&scratch, "program-token-data");

    /* Data-only mutation: read token moves, program token does not. */
    SpaceReadToken read0 = space_read_token(&ordered);
    SpaceTheoryToken program0 = space_theory_token(&ordered);
    reset_test_counters();
    space_add(&ordered, data);
    assert(!space_read_token_matches_live_space(read0, &ordered));
    assert(space_theory_token_eq(program0, space_theory_token(&ordered)));
    assert(space_theory_token_is_current(program0));
    assert(space_theory_token_matches_live_space(program0, &ordered));
    assert(test_counter(
               CETTA_RUNTIME_COUNTER_SPACE_DECLARATION_REVISION_BUMP) == 0u);
    assert(test_counter(
               CETTA_RUNTIME_COUNTER_SPACE_EQUATION_REVISION_BUMP) == 0u);

    /* Equation: program token moves through the equation clock only. */
    SpaceTheoryToken program1 = space_theory_token(&ordered);
    reset_test_counters();
    space_add(&ordered, equation);
    SpaceTheoryToken program2 = space_theory_token(&ordered);
    assert(!space_theory_token_eq(program1, program2));
    assert(!space_theory_token_is_current(program1));
    assert(!space_theory_token_matches_live_space(program1, &ordered));
    assert(space_theory_token_is_current(program2));
    assert(program2.equation_revision == program1.equation_revision + 1u);
    assert(program2.declaration_revision == program1.declaration_revision);
    assert(test_counter(
               CETTA_RUNTIME_COUNTER_SPACE_EQUATION_REVISION_BUMP) == 1u);
    assert(test_counter(
               CETTA_RUNTIME_COUNTER_SPACE_DECLARATION_REVISION_BUMP) == 0u);

    /* Declaration: program token moves through the declaration clock only,
       and the equation-occurrence token stays current. */
    SpaceEquationToken equations_before_declaration =
        space_equation_token(&ordered);
    SpaceTheoryToken program3 = space_theory_token(&ordered);
    reset_test_counters();
    space_add(&ordered, declaration);
    SpaceTheoryToken program4 = space_theory_token(&ordered);
    assert(!space_theory_token_eq(program3, program4));
    assert(program4.equation_revision == program3.equation_revision);
    assert(program4.declaration_revision ==
           program3.declaration_revision + 1u);
    assert(space_equation_token_matches_live_space(
        equations_before_declaration, &ordered));
    assert(test_counter(
               CETTA_RUNTIME_COUNTER_SPACE_DECLARATION_REVISION_BUMP) == 1u);
    assert(test_counter(
               CETTA_RUNTIME_COUNTER_SPACE_EQUATION_REVISION_BUMP) == 0u);
    assert(test_counter(
               CETTA_RUNTIME_COUNTER_SPACE_MUTATION_PUBLISH_DATA_ONLY) == 1u);

    /* Negative canary: a two-element `:` form is ordinary data. */
    SpaceTheoryToken program5 = space_theory_token(&ordered);
    space_add(&ordered, colon_data);
    assert(space_theory_token_eq(program5, space_theory_token(&ordered)));

    /* Removals follow the same partition. */
    SpaceTheoryToken program6 = space_theory_token(&ordered);
    assert(space_remove(&ordered, data));
    assert(space_theory_token_eq(program6, space_theory_token(&ordered)));
    SpaceTheoryToken program7 = space_theory_token(&ordered);
    assert(space_remove(&ordered, declaration));
    SpaceTheoryToken program8 = space_theory_token(&ordered);
    assert(!space_theory_token_eq(program7, program8));
    assert(program8.declaration_revision ==
           program7.declaration_revision + 1u);
    assert(program8.equation_revision == program7.equation_revision);

    space_free(&ordered);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
}

typedef struct {
    Space *theory;
    Space *data;
    const SpaceRegionGuard *cached_count;
    const SpaceRegionGuard *cached_presence;
    _Atomic bool stop;
    _Atomic uint64_t invalidations_seen;
    _Atomic uint64_t checks_run;
} ConcurrentGuardCheckCtx;

static void *concurrent_guard_check_thread(void *arg) {
    ConcurrentGuardCheckCtx *ctx = (ConcurrentGuardCheckCtx *)arg;
    while (!atomic_load_explicit(&ctx->stop, memory_order_acquire)) {
        (void)space_global_mutation_epoch();
        bool count_ok = space_region_guard_valid(
            ctx->cached_count, SPACE_OBSERVER_COUNT,
            ctx->theory, ctx->data, NULL);
        if (!count_ok) {
            atomic_fetch_add_explicit(&ctx->invalidations_seen, 1u,
                                      memory_order_relaxed);
        }
        bool presence_ok = space_region_guard_valid(
            ctx->cached_presence, SPACE_OBSERVER_PRESENCE,
            ctx->theory, ctx->data, NULL);
        /* Append-only data writes must never invalidate positive PRESENCE. */
        assert(presence_ok);
        atomic_fetch_add_explicit(&ctx->checks_run, 1u, memory_order_relaxed);
    }
    return NULL;
}

static void test_space_view_and_observers(void) {
    Arena persistent;
    Arena scratch;
    TermUniverse universe;
    Space primary;
    Space unrelated;

    arena_init(&persistent);
    arena_set_runtime_kind(
        &persistent, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    space_init_with_universe(&primary, &universe);
    space_init_with_universe(&unrelated, &universe);

    SymbolId f_sym = symbol_intern_cstr(g_symbols, "theory-view-f");
    SymbolId g_sym = symbol_intern_cstr(g_symbols, "theory-view-g");
    Atom *f_call = atom_expr2(&scratch, atom_symbol_id(&scratch, f_sym),
                              atom_int(&scratch, 1));
    Atom *eq_atom = atom_expr3(&scratch,
                              atom_symbol_id(&scratch, g_builtin_syms.equals),
                              f_call, atom_int(&scratch, 2));
    Atom *dir_atom = atom_expr3(&scratch,
                               atom_symbol_id(&scratch, g_builtin_syms.equals_percent),
                               f_call, atom_int(&scratch, 3));
    Atom *decl_sym_atom = atom_expr3(&scratch,
                                    atom_symbol_id(&scratch, g_builtin_syms.colon),
                                    atom_symbol_id(&scratch, f_sym),
                                    atom_symbol(&scratch, "Number"));
    Atom *decl_compound_atom = atom_expr3(&scratch,
                                         atom_symbol_id(&scratch, g_builtin_syms.colon),
                                         f_call,
                                         atom_symbol(&scratch, "Number"));
    Atom *sub_atom = atom_expr3(&scratch,
                               atom_symbol_id(&scratch, g_builtin_syms.subtype),
                               atom_symbol_id(&scratch, f_sym),
                               atom_symbol_id(&scratch, g_sym));
    Atom *data_atom = atom_symbol(&scratch, "theory-view-plain-data");

    /* Atom classifier checks across all 5 non-equation roles. */
    SymbolId head = SYMBOL_ID_NONE;
    bool compound = true;
    assert(space_theory_classify_atom(data_atom, &head, &compound) ==
           SPACE_THEORY_ATOM_DATA);
    assert(head == SYMBOL_ID_NONE && !compound);
    assert(space_theory_classify_atom(eq_atom, &head, &compound) ==
           SPACE_THEORY_ATOM_DEFINITION);
    assert(head == f_sym && !compound);
    assert(space_theory_classify_atom(dir_atom, &head, &compound) ==
           SPACE_THEORY_ATOM_DIRECTIONAL_DEFINITION);
    assert(head == f_sym && !compound);
    assert(space_theory_classify_atom(decl_sym_atom, &head, &compound) ==
           SPACE_THEORY_ATOM_TYPE_ASSIGNMENT);
    assert(head == f_sym && !compound);
    assert(space_theory_classify_atom(decl_compound_atom, &head, &compound) ==
           SPACE_THEORY_ATOM_TYPE_ASSIGNMENT);
    assert(head == f_sym && compound);
    assert(space_theory_classify_atom(sub_atom, &head, &compound) ==
           SPACE_THEORY_ATOM_SUBTYPE_ASSIGNMENT);

    /* SpaceView + clock guards: data mutation keeps them current;
     * unrelated-space equation moves the global clock and re-arms cleanly;
     * watched-space equation invalidates them. */
    SpaceView view = space_view(&primary);
    assert(space_theory_token_cacheable(view.token));
    assert(space_view_current(&view));

    SpaceTheoryClockGuard guard = {0};
    space_theory_clock_guard_capture(&guard, &primary);
    SpaceTheoryAtomicClockGuard atomic_guard = {0};
    space_theory_atomic_clock_guard_capture(&atomic_guard, &primary);

    uint64_t c0 = space_global_program_epoch();
    assert(space_theory_clock_guard_fast_current(&guard, &primary, c0));
    assert(space_theory_atomic_clock_guard_is_current(&atomic_guard));

    /* Pure data write leaves program clock and theory token intact. */
    space_add(&primary, data_atom);
    assert(space_view_current(&view));
    assert(space_theory_clock_guard_fast_current(
        &guard, &primary, space_global_program_epoch()));
    assert(space_theory_atomic_clock_guard_is_current(&atomic_guard));

    /* Unrelated-space equation bumps global clock; guards re-arm cleanly. */
    space_add(&unrelated, eq_atom);
    uint64_t c1 = space_global_program_epoch();
    assert(c1 != c0);
    assert(!space_theory_clock_guard_fast_current(&guard, &primary, c1));
    assert(space_theory_clock_guard_rearm(&guard, &primary, c1));
    assert(space_theory_clock_guard_fast_current(&guard, &primary, c1));
    assert(space_theory_atomic_clock_guard_is_current(&atomic_guard));
    assert(space_view_current(&view));

    /* Watched-space equation invalidates guards and view, while declaration
     * currency remains valid until a declaration changes. */
    SpaceTheoryToken before_eq = space_theory_token(&primary);
    space_add(&primary, eq_atom);
    uint64_t c2 = space_global_program_epoch();
    assert(!space_theory_clock_guard_rearm(&guard, &primary, c2));
    assert(!space_theory_atomic_clock_guard_is_current(&atomic_guard));
    assert(!space_view_current(&view));
    assert(space_theory_token_declarations_current(before_eq, &primary));
    space_add(&primary, decl_sym_atom);
    assert(!space_theory_token_declarations_current(before_eq, &primary));

    /* Complete 49-pair observation coarsening check across all 7 demands. */
    static const bool k_expected_49[7][7] = {
        /* timed    */ {true,  true,  true,  true,  true,  true,  true},
        /* ordered  */ {false, true,  true,  true,  true,  true,  true},
        /* bag      */ {false, false, true,  true,  false, true,  true},
        /* count    */ {false, false, false, true,  false, true,  true},
        /* first    */ {false, false, false, false, true,  true,  true},
        /* presence */ {false, false, false, false, false, true,  true},
        /* absence  */ {false, false, false, false, false, true,  true},
    };
    for (unsigned p = 0u; p < SPACE_OBSERVER_COUNT_KINDS; p++) {
        for (unsigned r = 0u; r < SPACE_OBSERVER_COUNT_KINDS; r++) {
            assert(space_observer_licenses((SpaceObserverKind)p,
                                           (SpaceObserverKind)r) ==
                   k_expected_49[p][r]);
        }
    }

    /* Fuel budget promotes observer demand to TIMED (declining macro-step
     * COUNT shortcuts). */
    assert(space_observer_from_fuel(SPACE_OBSERVER_COUNT, -1) ==
           SPACE_OBSERVER_COUNT);
    assert(space_observer_from_fuel(SPACE_OBSERVER_COUNT, 0) ==
           SPACE_OBSERVER_TIMED);
    assert(space_observer_from_fuel(SPACE_OBSERVER_COUNT, 100) ==
           SPACE_OBSERVER_TIMED);
    assert(!space_observer_licenses(
        SPACE_OBSERVER_COUNT,
        space_observer_from_fuel(SPACE_OBSERVER_COUNT, 10)));

    /* Two-axis SpaceRegionGuard checks across snapshots:
     * (1) THEORY_ONLY survives data writes, invalidates on definition/type edits. */
    SpaceRegionGuard theory_guard = space_region_guard_for_theory(
        SPACE_OBSERVER_ORDERED, &primary);
    assert(space_region_guard_valid(
        &theory_guard, SPACE_OBSERVER_COUNT, &primary, NULL, NULL));
    assert(!space_region_guard_valid(
        &theory_guard, SPACE_OBSERVER_TIMED, &primary, NULL, NULL));
    space_add(&primary, data_atom);
    assert(space_region_guard_valid(
        &theory_guard, SPACE_OBSERVER_ORDERED, &primary, NULL, NULL));
    space_add(&primary, eq_atom);
    assert(!space_region_guard_valid(
        &theory_guard, SPACE_OBSERVER_ORDERED, &primary, NULL, NULL));

    /* (2) THEORY_AND_DATA over distinct spaces (theory=&primary, data=&unrelated):
     * survives unrelated data write to &primary, invalidates immediately on
     * data write to &unrelated for COUNT/ABSENCE/BAG/FIRST, while positive
     * PRESENCE survives append-only growth on &unrelated and invalidates on
     * removal. */
    Space discovery;
    space_init_with_universe(&discovery, &universe);
    SpaceRegionGuard count_guard = space_region_guard_with_discovery(
        space_region_guard_for_data(
            SPACE_OBSERVER_COUNT, &primary, &unrelated, true),
        &discovery);
    SpaceRegionGuard empty_count_guard = space_region_guard_for_data(
        SPACE_OBSERVER_COUNT, &primary, &unrelated, false);
    SpaceRegionGuard mixed_count_guard = space_region_guard_for_head(
        SPACE_OBSERVER_COUNT, &primary, SPACE_THEORY_ROLE_RULES,
        &unrelated, 0u, f_sym, true);
    assert(space_region_guard_valid(
        &mixed_count_guard, SPACE_OBSERVER_COUNT, &primary, &unrelated, NULL));
    assert(!space_region_guard_valid(
        &mixed_count_guard, SPACE_OBSERVER_COUNT, &primary, &discovery, NULL));

    assert(space_region_guard_valid(
        &count_guard, SPACE_OBSERVER_COUNT, &primary, &unrelated, &discovery));
    assert(space_region_guard_valid(
        &count_guard, SPACE_OBSERVER_PRESENCE, &primary, &unrelated, &discovery));
    assert(space_region_guard_valid(
        &count_guard, SPACE_OBSERVER_ABSENCE, &primary, &unrelated, &discovery));
    assert(!space_region_guard_valid(
        &count_guard, SPACE_OBSERVER_BAG, &primary, &unrelated, &discovery));
    assert(!space_region_guard_valid(
        &count_guard, SPACE_OBSERVER_FIRST, &primary, &unrelated, &discovery));

    /* Pure data write to theory space (&primary) leaves count over &unrelated valid. */
    space_add(&primary, data_atom);
    assert(space_region_guard_valid(
        &count_guard, SPACE_OBSERVER_COUNT, &primary, &unrelated, &discovery));

    /* Append-only data write to &unrelated invalidates COUNT and negative/absence
     * checks, while preserving positive PRESENCE. */
    Atom *item_atom = atom_symbol(&scratch, "theory-view-item");
    space_add(&unrelated, item_atom);
    assert(!space_region_guard_valid(
        &count_guard, SPACE_OBSERVER_COUNT, &primary, &unrelated, &discovery));
    assert(!space_region_guard_valid(
        &count_guard, SPACE_OBSERVER_ABSENCE, &primary, &unrelated, &discovery));
    assert(space_region_guard_valid(
        &count_guard, SPACE_OBSERVER_PRESENCE, &primary, &unrelated, &discovery));
    assert(!space_region_guard_valid(
        &empty_count_guard, SPACE_OBSERVER_PRESENCE, &primary, &unrelated, NULL));
    assert(!space_region_guard_valid(
        &mixed_count_guard, SPACE_OBSERVER_COUNT, &primary, &unrelated, NULL));
    assert(space_region_guard_valid(
        &mixed_count_guard, SPACE_OBSERVER_PRESENCE, &primary, &unrelated, NULL));

    /* A data source has its own equational theory even when its old
     * occurrence prefix is still intact. */
    Atom *alias = atom_expr3(
        &scratch, atom_symbol_id(&scratch, g_builtin_syms.equals_e),
        atom_symbol_id(&scratch, f_sym), atom_symbol_id(&scratch, g_sym));
    space_add(&unrelated, alias);
    assert(space_read_token_prefix_intact(count_guard.data));
    assert(!space_region_guard_valid(
        &count_guard, SPACE_OBSERVER_PRESENCE, &primary, &unrelated, &discovery));
    assert(!space_region_guard_valid(
        &mixed_count_guard, SPACE_OBSERVER_PRESENCE, &primary, &unrelated, NULL));
    assert(space_remove(&unrelated, alias));

    /* Removing an atom from &unrelated invalidates even positive PRESENCE. */
    count_guard = space_region_guard_with_discovery(
        space_region_guard_for_data(
            SPACE_OBSERVER_COUNT, &primary, &unrelated, true),
        &discovery);
    assert(space_remove(&unrelated, item_atom));
    assert(!space_region_guard_valid(
        &count_guard, SPACE_OBSERVER_PRESENCE, &primary, &unrelated, &discovery));

    /* Discovery-space edit invalidates any guard that discovered its data
     * space through &discovery. */
    SpaceRegionGuard disc_guard = space_region_guard_with_discovery(
        space_region_guard_for_data(
            SPACE_OBSERVER_COUNT, &primary, &unrelated, true),
        &discovery);
    assert(space_region_guard_valid(
        &disc_guard, SPACE_OBSERVER_COUNT, &primary, &unrelated, &discovery));
    space_add(&discovery, item_atom);
    assert(!space_region_guard_valid(
        &disc_guard, SPACE_OBSERVER_COUNT, &primary, &unrelated, &discovery));

    /* Concurrent TSan verification: validate a cached THEORY_AND_DATA
     * SpaceRegionGuard on a checking thread while a writer runs space_add. */
    {
        SpaceRegionGuard cached_count = space_region_guard_for_data(
            SPACE_OBSERVER_COUNT, &primary, &unrelated, true);
        SpaceRegionGuard cached_presence = space_region_guard_for_data(
            SPACE_OBSERVER_PRESENCE, &primary, &unrelated, true);
        ConcurrentGuardCheckCtx ctx = {
            .theory = &primary,
            .data = &unrelated,
            .cached_count = &cached_count,
            .cached_presence = &cached_presence,
        };
        atomic_init(&ctx.stop, false);
        atomic_init(&ctx.invalidations_seen, 0u);
        atomic_init(&ctx.checks_run, 0u);
        pthread_t checker;
        assert(pthread_create(&checker, NULL, concurrent_guard_check_thread,
                              &ctx) == 0);
        for (int i = 0; i < 1000; i++) {
            Atom *atom = atom_int(&scratch, 90000 + i);
            space_add(&unrelated, atom);
        }
        while (atomic_load_explicit(&ctx.checks_run, memory_order_relaxed) < 64u) {
            /* Let checker execute at least a handful of post-write validations. */
        }
        atomic_store_explicit(&ctx.stop, true, memory_order_release);
        assert(pthread_join(checker, NULL) == 0);
        assert(!space_region_guard_valid(
            &cached_count, SPACE_OBSERVER_COUNT, &primary, &unrelated, NULL));
        assert(space_region_guard_valid(
            &cached_presence, SPACE_OBSERVER_PRESENCE, &primary, &unrelated,
            NULL));
    }

    space_free(&discovery);

    space_free(&unrelated);
    space_free(&primary);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
}

typedef struct {
    Atom *items[16];
    size_t len;
} AliasTestCollect;

static bool alias_test_collect_visitor(Atom *result, const Bindings *bindings,
                                       void *ctx) {
    (void)bindings;
    AliasTestCollect *c = (AliasTestCollect *)ctx;
    if (c->len < 16u)
        c->items[c->len++] = result;
    return true;
}

static void test_space_alias_scoped_equations(void) {
    Arena persistent;
    Arena scratch;
    TermUniverse universe;
    Space s;

    arena_init(&persistent);
    arena_set_runtime_kind(&persistent, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    space_init_with_universe(&s, &universe);

    /* Fresh space has equational_revision == 0 and no active equations. */
    assert(space_equational_revision(&s) == 0u);
    assert(!space_has_active_equations(&s));

    SymbolId probe_sym = symbol_intern_cstr(g_symbols, "alias-probe");
    SymbolId other_sym = symbol_intern_cstr(g_symbols, "alias-other");
    SymbolId id_sym = symbol_intern_cstr(g_symbols, "alias-id");
    SymbolId pet_sym = symbol_intern_cstr(g_symbols, "alias-Pet");
    SymbolId comp_sym = symbol_intern_cstr(g_symbols, "alias-Companion");
    Atom *cold = atom_symbol(&scratch, "alias-Cold");
    Atom *warm = atom_symbol(&scratch, "alias-Warm");
    Atom *p1 = atom_symbol(&scratch, "alias-p1");
    Atom *p2 = atom_symbol(&scratch, "alias-p2");
    Atom *p3 = atom_symbol(&scratch, "alias-p3");
    Atom *fido = atom_symbol(&scratch, "alias-Fido");
    Atom *fido_lo = atom_symbol(&scratch, "alias-fido");

    Atom *eq_e_cw = atom_expr3(&scratch,
        atom_symbol_id(&scratch, g_builtin_syms.equals_e), cold, warm);
    assert(space_theory_classify_atom(eq_e_cw, NULL, NULL) ==
           SPACE_THEORY_ATOM_EQUATION);

    /* Rules for probe: Cold:p1, Warm:p2, Cold:p3 (preserving order & duplicates). */
    Atom *r1 = atom_expr3(&scratch, atom_symbol_id(&scratch, g_builtin_syms.equals),
        atom_expr2(&scratch, atom_symbol_id(&scratch, probe_sym), cold), p1);
    Atom *r2 = atom_expr3(&scratch, atom_symbol_id(&scratch, g_builtin_syms.equals),
        atom_expr2(&scratch, atom_symbol_id(&scratch, probe_sym), warm), p2);
    Atom *r3 = atom_expr3(&scratch, atom_symbol_id(&scratch, g_builtin_syms.equals),
        atom_expr2(&scratch, atom_symbol_id(&scratch, probe_sym), cold), p3);
    Atom *r_other = atom_expr3(&scratch, atom_symbol_id(&scratch, g_builtin_syms.equals),
        atom_expr2(&scratch, atom_symbol_id(&scratch, other_sym), atom_int(&scratch, 7)),
        atom_int(&scratch, 8));
    Atom *x_var = atom_var(&scratch, "x");
    Atom *r_id = atom_expr3(&scratch, atom_symbol_id(&scratch, g_builtin_syms.equals),
        atom_expr2(&scratch, atom_symbol_id(&scratch, id_sym), x_var), x_var);

    space_add(&s, r1);
    space_add(&s, r2);
    space_add(&s, r3);
    space_add(&s, r_other);
    space_add(&s, r_id);

    SpaceTheoryToken before_eq_e = space_theory_token(&s);
    SpaceEquationToken eq_before_eq_e = space_equation_token(&s);
    assert(space_equational_revision(&s) == 0u);

    /* Install (=e Cold Warm): bumps equational_revision to 1, invalidates
     * prior SpaceTheoryToken and SpaceEquationToken, while leaving
     * declaration-only currency intact. */
    space_add(&s, eq_e_cw);
    assert(space_equational_revision(&s) == 1u);
    assert(!space_theory_token_is_current(before_eq_e));
    assert(!space_equation_token_is_current(eq_before_eq_e));
    assert(space_theory_token_declarations_current(before_eq_e, &s));
    assert(space_has_active_equations(&s));

    /* Unaffected head & unrelated terms bypass normalization with zero
     * allocations (exact pointer identity). */
    assert(space_alias_head_affected(&s, probe_sym));
    assert(!space_alias_head_affected(&s, other_sym));
    Atom *unrelated_call = atom_expr2(&scratch,
        atom_symbol_id(&scratch, other_sym), atom_int(&scratch, 7));
    assert(!space_alias_term_touches_carrier(&s, unrelated_call));
    assert(space_alias_normalize_atom(&s, &scratch, unrelated_call) ==
           unrelated_call);

    /* Querying (probe Warm) under (=e Cold Warm) must return p1, p2, p3 in
     * exact source order, matching definitions written with either spelling. */
    unsigned ext_forms = CETTA_RULE_SYNTAX_ORDINARY |
        CETTA_RULE_SYNTAX_DIRECTIONAL | CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS;
    Atom *query_warm = atom_expr2(&scratch,
        atom_symbol_id(&scratch, probe_sym), warm);
    Atom **rules = NULL;
    size_t rule_count = 0u;
    assert(space_alias_collect_head_rules(&s, probe_sym, ext_forms,
                                          &rules, &rule_count));
    assert(rule_count == 3u);
    AliasTestCollect collected = {0};
    for (size_t i = 0u; i < rule_count; i++) {
        (void)space_alias_query_equation_visit(
            &s, rules[i], query_warm, ext_forms, &scratch,
            alias_test_collect_visitor, &collected);
    }
    free(rules);
    assert(collected.len == 3u);
    assert(atom_eq(collected.items[0], p1));
    assert(atom_eq(collected.items[1], p2));
    assert(atom_eq(collected.items[2], p3));

    /* Pattern variable binds raw caller syntax (`Warm`), not rewritten rep. */
    AliasTestCollect id_collected = {0};
    Atom *id_warm = atom_expr2(&scratch,
        atom_symbol_id(&scratch, id_sym), warm);
    assert(space_alias_query_equation_visit(
               &s, r_id, id_warm, ext_forms, &scratch,
               alias_test_collect_visitor, &id_collected) == 1u);
    assert(id_collected.len == 1u && atom_eq(id_collected.items[0], warm));

    /* Removing (=e Cold Warm) advances equational_revision to 2 and returns
     * the equation table to inactive. */
    assert(space_remove(&s, eq_e_cw));
    assert(space_equational_revision(&s) == 2u);
    assert(!space_has_active_equations(&s));
    assert(!space_alias_head_affected(&s, probe_sym));

    /* Compound ground alias: (=e AI:UnitRange (Range Float 0 1)) normalizes
     * strictly to smaller AI:UnitRange and preserves congruence inside exprs. */
    Atom *unit_range = atom_symbol(&scratch, "AI:UnitRange");
    Atom *range_expr = atom_expr(&scratch, (Atom *[]){
        atom_symbol(&scratch, "Range"),
        atom_symbol(&scratch, "Float"),
        atom_int(&scratch, 0),
        atom_int(&scratch, 1),
    }, 4u);
    space_add(&s, atom_expr3(&scratch,
        atom_symbol_id(&scratch, g_builtin_syms.equals_e),
        unit_range, range_expr));
    assert(space_has_active_equations(&s));
    assert(atom_eq(space_alias_normalize_atom(&s, &scratch, range_expr),
                   unit_range));
    assert(atom_eq(space_alias_normalize_atom(&s, &scratch, unit_range),
                   unit_range));
    Atom *schema_a = atom_expr2(&scratch, atom_symbol(&scratch, "Schema"), unit_range);
    Atom *schema_b = atom_expr2(&scratch, atom_symbol(&scratch, "Schema"), range_expr);
    assert(space_alias_same(&s, &scratch, schema_a, schema_b));

    /* Head alias + indexed eq:match with duplicates. */
    space_add(&s, atom_expr3(&scratch,
        atom_symbol_id(&scratch, g_builtin_syms.equals_e),
        atom_symbol_id(&scratch, pet_sym), atom_symbol_id(&scratch, comp_sym)));
    space_add(&s, atom_expr3(&scratch,
        atom_symbol_id(&scratch, g_builtin_syms.equals_e), fido, fido_lo));
    space_add(&s, atom_expr3(&scratch,
        atom_symbol_id(&scratch, g_builtin_syms.equals),
        atom_expr2(&scratch, atom_symbol_id(&scratch, pet_sym), fido),
        atom_symbol(&scratch, "good-dog")));
    assert(space_alias_head_has_rules(&s, comp_sym, ext_forms));
    Atom **comp_rules = NULL;
    size_t comp_count = 0u;
    assert(space_alias_collect_head_rules(&s, comp_sym, ext_forms,
                                          &comp_rules, &comp_count));
    assert(comp_count == 1u);
    AliasTestCollect comp_res = {0};
    Atom *comp_call = atom_expr2(&scratch,
        atom_symbol_id(&scratch, comp_sym), fido_lo);
    assert(space_alias_query_equation_visit(
               &s, comp_rules[0], comp_call, ext_forms, &scratch,
               alias_test_collect_visitor, &comp_res) == 1u);
    assert(comp_res.len == 1u &&
           atom_eq(comp_res.items[0], atom_symbol(&scratch, "good-dog")));
    free(comp_rules);

    /* A ground atom equal modulo the aliases.  eq:match's candidate atoms come
     * from the space's own cursor, which this standalone fixture does not
     * run; their order, duplicates and raw syntax are checked end to end by
     * test-scoped-equational-alias-differential and -v1. */
    Atom *dog_fido = atom_expr2(&scratch, atom_symbol(&scratch, "Dog"), fido);
    Atom *dog_fido_lo = atom_expr2(&scratch, atom_symbol(&scratch, "Dog"), fido_lo);
    assert(space_alias_same(&s, &scratch, dog_fido, dog_fido_lo));
    Bindings dog_env;
    bindings_init(&dog_env);
    assert(space_alias_match_pattern(&s, &scratch, dog_fido_lo, dog_fido, &dog_env));
    bindings_free(&dog_env);

    space_free(&s);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
}

typedef struct {
    Space *space;
    Space *importer;
    Space *module;
    SymbolId watched_head;
    SymbolId other_head;
    SymbolId mod_head;
    AtomId noise_id;
    AtomId watched_id;
    AtomId alias_id;
    pthread_barrier_t start;
    _Atomic bool writer_done;
    _Atomic uint64_t reader_checks;
} HeadClocksTsanCtx;

static void *head_clocks_tsan_reader(void *opaque) {
    HeadClocksTsanCtx *ctx = (HeadClocksTsanCtx *)opaque;
    cetta_shared_transition_scope_enter();
    int st = pthread_barrier_wait(&ctx->start);
    assert(st == 0 || st == PTHREAD_BARRIER_SERIAL_THREAD);
    uint64_t checks = 0u;
    while (!atomic_load_explicit(&ctx->writer_done, memory_order_acquire) ||
           checks < 256u) {
        assert(space_theory_watch_head(ctx->space, ctx->watched_head));
        assert(space_theory_watch_head(ctx->space, ctx->other_head));
        SpaceRegionGuard guard = space_region_guard_for_head(
            SPACE_OBSERVER_COUNT, ctx->space, SPACE_THEORY_ROLE_RULES,
            ctx->space, SPACE_THEORY_ROLE_DATA, ctx->watched_head, false);
        (void)space_region_guard_valid(
            &guard, SPACE_OBSERVER_COUNT, ctx->space, ctx->space, NULL);
        SymbolId set_heads[2] = {ctx->watched_head, ctx->other_head};
        SpaceHeadSetStamp set_stamp = {0};
        if (space_theory_head_set_clock_capture(
                ctx->space, set_heads, 2u,
                SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_DECLS |
                    SPACE_THEORY_ROLE_ALIAS,
                &set_stamp)) {
            (void)space_theory_head_set_clock_current(
                ctx->space, set_heads, 2u, &set_stamp);
        }
        (void)space_theory_head_sealed_mask(ctx->space, ctx->watched_head);
        (void)space_theory_import_protects_head(
            ctx->importer, ctx->module, ctx->mod_head,
            SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_ALIAS);
        checks++;
    }
    atomic_fetch_add_explicit(&ctx->reader_checks, checks, memory_order_relaxed);
    cetta_shared_transition_scope_leave();
    return NULL;
}

static void *head_clocks_tsan_writer(void *opaque) {
    HeadClocksTsanCtx *ctx = (HeadClocksTsanCtx *)opaque;
    cetta_shared_transition_scope_enter();
    int st = pthread_barrier_wait(&ctx->start);
    assert(st == 0 || st == PTHREAD_BARRIER_SERIAL_THREAD);
    for (unsigned i = 0u; i < 400u; i++) {
        {
            CETTA_SCOPED_SPACE_WRITE(w, ctx->space);
            space_add_atom_id(ctx->space, ctx->noise_id);
        }
        {
            CETTA_SCOPED_SPACE_WRITE(w, ctx->space);
            space_add_atom_id(ctx->space, ctx->watched_id);
        }
        {
            CETTA_SCOPED_SPACE_WRITE(w, ctx->space);
            (void)space_remove_atom_id(ctx->space, ctx->watched_id);
        }
        if ((i & 15u) == 0u) {
            {
                CETTA_SCOPED_SPACE_WRITE(w, ctx->space);
                space_add_atom_id(ctx->space, ctx->alias_id);
            }
            {
                CETTA_SCOPED_SPACE_WRITE(w, ctx->space);
                (void)space_remove_atom_id(ctx->space, ctx->alias_id);
            }
        }
        {
            CETTA_SCOPED_SPACE_WRITE(w, ctx->space);
            (void)space_remove_atom_id(ctx->space, ctx->noise_id);
        }
    }
    atomic_store_explicit(&ctx->writer_done, true, memory_order_release);
    cetta_shared_transition_scope_leave();
    return NULL;
}

static bool read_rule_sample(void *context, SpaceRulePosting *posting, const void **identity) {
    size_t *left = context;
    const void *const *rows = posting->table;
    while (posting->i < posting->end) {
        if (!*left) return false;
        --*left;
        *identity = rows[posting->i++];
        if (*identity) return true;
    }
    *identity = NULL;
    return true;
}

/* A local posting followed by a fixed imported tail. */
typedef struct {
    size_t local;
    const void *rows[5];
} RuleSample;

static bool sample_insertion(const void *from, const void *to, size_t *begin, size_t *end) {
    const RuleSample *a = from, *b = to;
    if (a->local > b->local || a->rows[a->local] != b->rows[b->local] ||
        memcmp(a->rows, b->rows, a->local * sizeof *a->rows)) return false;
    *begin = a->local;
    *end = b->local;
    return true;
}

typedef struct {
    CettaEvalEpisode episode;
    size_t probes;
} SampleVisit;

static bool metered_sample(void *context, SpaceRulePosting *posting, const void **identity) {
    SampleVisit *visit = context;
    const RuleSample *sample = posting->table;
    while (posting->i < posting->end) {
        if (!cetta_eval_episode_step(&visit->episode, 1)) return false;
        ++visit->probes;
        *identity = sample->rows[posting->i++];
        if (*identity) return true;
    }
    *identity = NULL;
    return true;
}

static void test_space_theory_head_clocks_and_sealing(void) {
    Arena persistent;
    Arena scratch;
    TermUniverse universe;
    Space s;

    arena_init(&persistent);
    arena_set_runtime_kind(&persistent, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    space_init_with_universe(&s, &universe);

    SymbolId rel_sym = symbol_intern_cstr(g_symbols, "hc-rel");
    SymbolId noise_sym = symbol_intern_cstr(g_symbols, "hc-noise");
    SymbolId other_sym = symbol_intern_cstr(g_symbols, "hc-other");
    SymbolId foreign_d = symbol_intern_cstr(g_symbols, "hc-foreign-D");
    SymbolId foreign_e = symbol_intern_cstr(g_symbols, "hc-foreign-E");
    SymbolId target_x = symbol_intern_cstr(g_symbols, "hc-target-X");
    SymbolId inspect_sym = symbol_intern_cstr(g_symbols, "hc-Inspect");
    SymbolId next_sym = symbol_intern_cstr(g_symbols, "hc-Next");
    SymbolId a_sym = symbol_intern_cstr(g_symbols, "hc-A");
    SymbolId alias_sym = symbol_intern_cstr(g_symbols, "hc-alias");
    SymbolId mod_f = symbol_intern_cstr(g_symbols, "hc-mod-f");
    SymbolId mod_g = symbol_intern_cstr(g_symbols, "hc-mod-g");

    Atom *rel_1 = atom_expr2(&scratch, atom_symbol_id(&scratch, rel_sym),
                             atom_int(&scratch, 1));
    Atom *rel_2 = atom_expr2(&scratch, atom_symbol_id(&scratch, rel_sym),
                             atom_int(&scratch, 2));
    Atom *noise_1 = atom_expr2(&scratch, atom_symbol_id(&scratch, noise_sym),
                               atom_int(&scratch, 1));
    Atom *noise_2 = atom_expr2(&scratch, atom_symbol_id(&scratch, noise_sym),
                               atom_int(&scratch, 2));
    Atom *x_var = atom_var_with_id(&scratch, "hc-x", var_id_from_base(7701u));
    Atom *open_expr = atom_expr2(&scratch, x_var, atom_int(&scratch, 1));
    Atom *eq_rel = atom_expr3(&scratch,
        atom_symbol_id(&scratch, g_builtin_syms.equals),
        atom_expr2(&scratch, atom_symbol_id(&scratch, rel_sym), x_var), x_var);
    Atom *dir_other = atom_expr3(&scratch,
        atom_symbol_id(&scratch, g_builtin_syms.equals_percent),
        atom_expr2(&scratch, atom_symbol_id(&scratch, other_sym), x_var), x_var);
    Atom *decl_rel = atom_expr3(&scratch,
        atom_symbol_id(&scratch, g_builtin_syms.colon),
        atom_symbol_id(&scratch, rel_sym), atom_symbol(&scratch, "Number"));
    Atom *decl_other = atom_expr3(&scratch,
        atom_symbol_id(&scratch, g_builtin_syms.colon),
        atom_symbol_id(&scratch, other_sym), atom_symbol(&scratch, "Number"));
    Atom *sub_atom = atom_expr3(&scratch,
        atom_symbol_id(&scratch, g_builtin_syms.subtype),
        atom_symbol_id(&scratch, rel_sym), atom_symbol_id(&scratch, other_sym));
    Atom *alias_atom = atom_expr3(&scratch,
        atom_symbol_id(&scratch, g_builtin_syms.equals_e),
        atom_symbol_id(&scratch, rel_sym), atom_symbol_id(&scratch, alias_sym));
    Atom *alias_right = atom_expr3(&scratch,
        atom_symbol_id(&scratch, g_builtin_syms.equals_e_right),
        atom_symbol_id(&scratch, rel_sym), atom_symbol_id(&scratch, alias_sym));
    Atom *alias_left = atom_expr3(&scratch,
        atom_symbol_id(&scratch, g_builtin_syms.equals_e_left),
        atom_symbol_id(&scratch, rel_sym), atom_symbol_id(&scratch, alias_sym));

    /* A. Single atom classifier equivalence across all 6 atom kinds + open atoms. */
    assert(space_theory_is_theory_head(g_builtin_syms.equals));
    assert(space_theory_is_theory_head(g_builtin_syms.equals_percent));
    assert(space_theory_is_theory_head(g_builtin_syms.colon));
    assert(space_theory_is_theory_head(g_builtin_syms.subtype));
    assert(space_theory_is_theory_head(g_builtin_syms.equals_e));
    assert(space_theory_is_theory_head(g_builtin_syms.equals_e_right));
    assert(space_theory_is_theory_head(g_builtin_syms.equals_e_left));
    assert(!space_theory_is_theory_head(rel_sym));
    assert(space_theory_atom_is_guaranteed_data(rel_1));
    assert(!space_theory_atom_is_guaranteed_data(x_var));
    assert(!space_theory_atom_is_guaranteed_data(open_expr));
    assert(!space_theory_atom_is_guaranteed_data(eq_rel));
    assert(!space_theory_atom_is_guaranteed_data(dir_other));
    assert(!space_theory_atom_is_guaranteed_data(decl_rel));
    assert(!space_theory_atom_is_guaranteed_data(sub_atom));
    assert(!space_theory_atom_is_guaranteed_data(alias_atom));
    assert(!space_theory_atom_is_guaranteed_data(alias_right));
    assert(!space_theory_atom_is_guaranteed_data(alias_left));

    const struct {
        Atom *atom;
        SpaceTheoryAtomKind kind;
        SymbolId expected_head;
        bool expected_open;
    } hdr_cases[] = {
        {rel_1, SPACE_THEORY_ATOM_DATA, rel_sym, false},
        {x_var, SPACE_THEORY_ATOM_DATA, SYMBOL_ID_NONE, true},
        {open_expr, SPACE_THEORY_ATOM_DATA, SYMBOL_ID_NONE, true},
        {eq_rel, SPACE_THEORY_ATOM_DEFINITION, rel_sym, false},
        {dir_other, SPACE_THEORY_ATOM_DIRECTIONAL_DEFINITION, other_sym, false},
        {decl_rel, SPACE_THEORY_ATOM_TYPE_ASSIGNMENT, rel_sym, false},
        {sub_atom, SPACE_THEORY_ATOM_SUBTYPE_ASSIGNMENT, SYMBOL_ID_NONE, true},
        {alias_atom, SPACE_THEORY_ATOM_EQUATION, SYMBOL_ID_NONE, false},
        {alias_right, SPACE_THEORY_ATOM_EQUATION, SYMBOL_ID_NONE, false},
        {alias_left, SPACE_THEORY_ATOM_EQUATION, SYMBOL_ID_NONE, false},
    };
    for (size_t i = 0u; i < sizeof(hdr_cases) / sizeof(hdr_cases[0]); i++) {
        AtomId id = term_universe_store_atom_id(&universe, NULL, hdr_cases[i].atom);
        assert(id != CETTA_ATOM_ID_NONE);
        const CettaTermHdr *hdr = tu_hdr(&universe, id);
        assert(hdr != NULL);
        SymbolId got_head = SYMBOL_ID_NONE;
        bool got_open = false;
        assert(space_theory_classify_header(&universe, id, hdr, &got_head,
                                            &got_open) == hdr_cases[i].kind);
        assert(got_head == hdr_cases[i].expected_head);
        assert(got_open == hdr_cases[i].expected_open);
        assert(space_theory_classify_atom(hdr_cases[i].atom, NULL, NULL) ==
               hdr_cases[i].kind);
    }

    /* B. Lazy SpaceHeadClocks: NULL until first watch or seal. */
    space_add(&s, rel_1);
    space_add(&s, noise_1);
    assert(s.head_clocks == NULL);

    /* C. Per-head version-counter isolation across data, definitions, types,
     * open atoms, and =e equations. */
    SpaceRegionGuard rel_data_guard = space_region_guard_for_head(
        SPACE_OBSERVER_COUNT, &s, SPACE_THEORY_ROLE_RULES,
        &s, SPACE_THEORY_ROLE_DATA, rel_sym, true);
    assert(s.head_clocks != NULL);
    assert(space_region_guard_valid(&rel_data_guard, SPACE_OBSERVER_COUNT,
                                    &s, &s, NULL));
    /* Finite fuel -> TIMED must be refused even when counters are current. */
    assert(!space_region_guard_valid(&rel_data_guard, SPACE_OBSERVER_TIMED,
                                     &s, &s, NULL));

    /* Unrelated data, definition, and type assignment leave rel valid. */
    space_add(&s, noise_2);
    space_add(&s, dir_other);
    space_add(&s, decl_other);
    assert(space_region_guard_valid(&rel_data_guard, SPACE_OBSERVER_COUNT,
                                    &s, &s, NULL));

    /* Same-head add invalidates COUNT/ABSENCE while keeping positive PRESENCE
     * on append-only growth; removal invalidates PRESENCE too. */
    space_add(&s, rel_2);
    assert(!space_region_guard_valid(&rel_data_guard, SPACE_OBSERVER_COUNT,
                                     &s, &s, NULL));
    assert(!space_region_guard_valid(&rel_data_guard, SPACE_OBSERVER_ABSENCE,
                                     &s, &s, NULL));
    assert(space_region_guard_valid(&rel_data_guard, SPACE_OBSERVER_PRESENCE,
                                    &s, &s, NULL));
    assert(space_remove(&s, rel_2));
    assert(!space_region_guard_valid(&rel_data_guard, SPACE_OBSERVER_PRESENCE,
                                     &s, &s, NULL));

    /* Role separation: definition edit on rel invalidates RULES but not DATA-only stamp. */
    SpaceHeadClockStamp rel_data_only = {0};
    SpaceHeadClockStamp rel_rules_only = {0};
    SpaceHeadClockStamp rel_decls_only = {0};
    assert(space_theory_head_clock_capture(&s, rel_sym, SPACE_THEORY_ROLE_DATA,
                                           &rel_data_only));
    assert(space_theory_head_clock_capture(&s, rel_sym, SPACE_THEORY_ROLE_RULES,
                                           &rel_rules_only));
    assert(space_theory_head_clock_capture(&s, rel_sym, SPACE_THEORY_ROLE_DECLS,
                                           &rel_decls_only));
    space_add(&s, eq_rel);
    assert(space_theory_head_clock_current(&s, &rel_data_only));
    assert(!space_theory_head_clock_current(&s, &rel_rules_only));
    assert(space_theory_head_clock_current(&s, &rel_decls_only));

    space_add(&s, decl_rel);
    assert(space_theory_head_clock_current(&s, &rel_data_only));
    assert(!space_theory_head_clock_current(&s, &rel_decls_only));

    /* Open atom invalidates ALL roles (DATA, RULES, DECLS) and latches
     * conservative declares_subtypes on the space. */
    assert(!space_declares_subtypes(&s));
    assert(space_theory_head_clock_capture(&s, rel_sym, SPACE_THEORY_ROLE_DATA,
                                           &rel_data_only));
    assert(space_theory_head_clock_capture(&s, rel_sym, SPACE_THEORY_ROLE_RULES,
                                           &rel_rules_only));
    space_add(&s, open_expr);
    assert(!space_theory_head_clock_current(&s, &rel_data_only));
    assert(!space_theory_head_clock_current(&s, &rel_rules_only));
    assert(space_remove(&s, open_expr));

    /* D. Live SpaceView lookups (definitions, type assignments, equations). */
    {
        unsigned ext_forms = CETTA_RULE_SYNTAX_ORDINARY |
            CETTA_RULE_SYNTAX_DIRECTIONAL | CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS;
        assert(space_head_may_have_rules(&s, rel_sym, ext_forms));
        assert(space_head_may_have_rules(&s, other_sym, ext_forms));
        assert(!space_head_may_have_rules(&s, noise_sym, ext_forms));
        assert(space_head_declares_type(&s, rel_sym));
        assert(!space_head_declares_type(&s, noise_sym));
        assert(space_type_subjects_are_symbols(&s));
        assert(space_declares_subtypes(&s));

        Atom **collected_rules = NULL;
        size_t collected_count = 0u;
        bool via_alias = true;
        assert(space_collect_head_rules(
            &s, rel_sym, ext_forms, &collected_rules, &collected_count,
            &via_alias));
        assert(collected_count == 1u && !via_alias);
        free(collected_rules);

        space_add(&s, alias_atom);
        SpaceTheoryEquationCache eq_cache = {0};
        Atom **eq_atoms = NULL;
        size_t eq_count = 0u;
        assert(space_collect_aliases(
            &s, &eq_cache, &eq_atoms, &eq_count));
        assert(eq_count == 1u);
        free(eq_atoms);
        assert(space_head_may_have_rules(&s, alias_sym, ext_forms));
        assert(space_collect_head_rules(
            &s, alias_sym, ext_forms, &collected_rules,
            &collected_count, &via_alias));
        assert(collected_count == 1u && via_alias);
        free(collected_rules);
        space_theory_equation_cache_free(&eq_cache);
        assert(space_remove(&s, alias_atom));
    }

    /* E. Unordered removal with a wildcard atom:
     * In a space holding (hc-foreign-D 1), (hc-target-X 1), and ($hc-x 1),
     * removing (hc-foreign-D 1) can reorder ($hc-x 1) ahead of (hc-target-X 1),
     * changing the first match for (hc-target-X $v); the FIRST validity guard
     * for hc-target-X must invalidate.  When the third atom is concrete on an
     * unrelated head (hc-foreign-E 2), the guard for hc-target-X stays valid. */
    {
        Space swap_wild, swap_safe;
        space_init_with_universe(&swap_wild, &universe);
        space_init_with_universe(&swap_safe, &universe);
        Atom *atom_d = atom_expr2(&scratch, atom_symbol_id(&scratch, foreign_d),
                                  atom_int(&scratch, 1));
        Atom *atom_x = atom_expr2(&scratch, atom_symbol_id(&scratch, target_x),
                                  atom_int(&scratch, 1));
        Atom *atom_e = atom_expr2(&scratch, atom_symbol_id(&scratch, foreign_e),
                                  atom_int(&scratch, 2));

        space_add(&swap_wild, atom_d);
        space_add(&swap_wild, atom_x);
        space_add(&swap_wild, open_expr);
        SpaceRegionGuard first_wild = space_region_guard_for_head(
            SPACE_OBSERVER_FIRST, &swap_wild, SPACE_THEORY_ROLE_RULES,
            &swap_wild, SPACE_THEORY_ROLE_DATA, target_x, true);
        assert(space_region_guard_valid(
            &first_wild, SPACE_OBSERVER_FIRST, &swap_wild, &swap_wild, NULL));
        assert(space_remove(&swap_wild, atom_d));
        assert(!space_region_guard_valid(
            &first_wild, SPACE_OBSERVER_FIRST, &swap_wild, &swap_wild, NULL));

        space_add(&swap_safe, atom_d);
        space_add(&swap_safe, atom_x);
        space_add(&swap_safe, atom_e);
        SpaceRegionGuard first_safe = space_region_guard_for_head(
            SPACE_OBSERVER_FIRST, &swap_safe, SPACE_THEORY_ROLE_RULES,
            &swap_safe, SPACE_THEORY_ROLE_DATA, target_x, true);
        assert(space_region_guard_valid(
            &first_safe, SPACE_OBSERVER_FIRST, &swap_safe, &swap_safe, NULL));
        assert(space_remove(&swap_safe, atom_d));
        assert(space_region_guard_valid(
            &first_safe, SPACE_OBSERVER_FIRST, &swap_safe, &swap_safe, NULL));

        space_free(&swap_safe);
        space_free(&swap_wild);
    }

    /* F. Cyclic equation invalidating a negative match:
     * With (= (hc-Inspect (hc-Next hc-A)) OK) in the space, (hc-Inspect hc-A)
     * has no match until (=e hc-A (hc-Next hc-A)) is added.  Adding that
     * equation makes (hc-Inspect hc-A) match OK with no edit to hc-Inspect's
     * own definition, so the ABSENCE guard for hc-Inspect must invalidate and
     * its equation seal must clear. */
    {
        Space neg_s;
        space_init_with_universe(&neg_s, &universe);
        Atom *a_atom = atom_symbol_id(&scratch, a_sym);
        Atom *next_a = atom_expr2(&scratch, atom_symbol_id(&scratch, next_sym),
                                  a_atom);
        Atom *inspect_rule = atom_expr3(&scratch,
            atom_symbol_id(&scratch, g_builtin_syms.equals),
            atom_expr2(&scratch, atom_symbol_id(&scratch, inspect_sym), next_a),
            atom_symbol(&scratch, "OK"));
        Atom *cyclic_alias = atom_expr3(&scratch,
            atom_symbol_id(&scratch, g_builtin_syms.equals_e), a_atom, next_a);
        space_add(&neg_s, inspect_rule);
        assert(space_theory_seal_head(
            &neg_s, inspect_sym,
            SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_ALIAS));
        SpaceRegionGuard miss_guard = space_region_guard_for_head(
            SPACE_OBSERVER_ABSENCE, &neg_s, SPACE_THEORY_ROLE_RULES,
            NULL, 0u, inspect_sym, false);
        assert(space_region_guard_valid(
            &miss_guard, SPACE_OBSERVER_ABSENCE, &neg_s, NULL, NULL));

        space_add(&neg_s, cyclic_alias);
        assert(!space_region_guard_valid(
            &miss_guard, SPACE_OBSERVER_ABSENCE, &neg_s, NULL, NULL));
        assert((space_theory_head_sealed_mask(&neg_s, inspect_sym) &
                SPACE_THEORY_ROLE_ALIAS) == 0u);
        assert((space_theory_head_sealed_mask(&neg_s, inspect_sym) &
                SPACE_THEORY_ROLE_RULES) != 0u);
        space_free(&neg_s);
    }

    /* A live fork can inspect a different application of the same
     * operation. The join must remember both inputs, even on failure. */
    {
        SpaceRuleHistory root = {0};
        SpaceTheoryReads all;
        space_rule_history_add(&scratch, &root, &s, rel_1, rel_2);
        space_rule_history_advance(&root, &persistent, &scratch);
        assert(!root.reviewed_at);
        space_rule_history_advance(&root, &s, &persistent);
        SpaceRuleHistory child = root;
        space_rule_history_advance(&child, &persistent, &scratch);
        assert(root.reviewed_at == &persistent && child.reviewed_at == &scratch);
        space_rule_history_add(&scratch, &child, &s, rel_2, rel_2);
        assert(!child.reviewed_at);
        assert(root.count == 1 && child.count == 2);
        assert(root.uses->written == rel_1 && root.uses->effective == rel_2);
        space_rule_history_merge(&scratch, &root, &child);
        assert(!root.reviewed_at);
        assert(root.count == 2 && root.uses->previous == child.uses->previous);
        space_rule_history_names(&root, &all);
        assert(all.count == 1 && all.heads[0] == rel_sym && !all.broad);
        space_rule_history_forget_inputs(&root);
        assert(!root.uses && root.count == 0 && root.fixed.count == 1);
        assert(child.count == 2 && child.fixed.count == 0);
        for (int i = 0; i < 80; ++i) {
            Atom *call = atom_expr2(&scratch, atom_symbol_id(&scratch, other_sym), atom_int(&scratch, i));
            space_rule_history_add(&scratch, &child, &s, call, call);
        }
        assert(!child.uses && child.fixed.count == 2);
        assert(child.fixed.heads[0] == other_sym && child.fixed.heads[1] == rel_sym);
        space_rule_history_add(&scratch, &child, &s, noise_1, noise_1);
        assert(child.count == 1 && child.uses->written == noise_1);
        space_rule_history_merge(&scratch, &root, &child);
        assert(root.fixed.count == 2 && root.count == 1 && root.uses->written == noise_1);
    }

    /* Compare by occurrence, not by set. Interrupt between the two
     * reads of a pair and among rows with no match on either side. */
    {
        const void *before[] = {NULL, rel_1, rel_2, NULL, rel_1};
        const void *after[][6] = {
            {rel_1, NULL, NULL, rel_2, rel_1, NULL},
            {rel_1, rel_2},
            {rel_1, rel_2, rel_1, rel_1},
            {rel_1, rel_1, rel_2},
            {NULL}
        };
        for (size_t trial = 0; trial < sizeof after / sizeof *after; ++trial) {
            for (size_t grant = 1; grant <= 11; ++grant) {
                SpaceRuleComparison pair = {
                    .before = {.table = before, .end = 5},
                    .after = {.table = after[trial], .end = 6}
                };
                SpaceRuleAgreement verdict;
                do {
                    size_t left = grant;
                    size_t seen = pair.before.i + pair.after.i;
                    verdict = space_rule_compare(&pair, read_rule_sample, &left, NULL);
                    assert(pair.before.i + pair.after.i == seen + grant - left);
                    if (verdict == SPACE_RULE_UNDECIDED) assert(!left && seen < 11);
                } while (verdict == SPACE_RULE_UNDECIDED);
                assert(verdict == (trial ? SPACE_RULE_DIFFERENT : SPACE_RULE_SAME));
                if (!trial) assert(pair.matched && pair.before.i == 5 && pair.after.i == 6);
            }
        }
        SpaceRuleComparison empty = {.before = {.table = before, .end = 1}};
        size_t left = 1;
        assert(space_rule_compare(&empty, read_rule_sample, &left, NULL) == SPACE_RULE_SAME);
        assert(!empty.matched && left == 0);
    }

    /* Two misses have already been checked. The third row is new.
     * Compare physical probes, charged work and cursors after every cut.
     * An intervening replacement cannot authorize skipping the prefix. */
    {
        const RuleSample old = {1, {rel_1, rel_2}};
        const RuleSample checked = {3, {rel_1, NULL, NULL, rel_2}};
        const RuleSample replaced = {3, {noise_1, NULL, NULL, rel_2}};
        const RuleSample *versions[] = {NULL, &checked, &replaced};
        for (size_t hit = 0; hit < 2; ++hit) {
            const RuleSample now = {4, {rel_1, NULL, NULL, hit ? rel_1 : NULL, rel_2}};
            for (size_t v = 0; v < 3; ++v) {
                for (int grant = 0; grant <= 3; ++grant) {
                    SpaceRuleComparison pair = {
                        .before = {.table = &old, .end = 2},
                        .after = {.table = &now, .end = 5}
                    };
                    space_rule_restrict_insertion(&pair, sample_insertion, versions[v]);
                    SampleVisit visit = {.episode = cetta_eval_episode_begin(NULL, grant)};
                    SpaceRuleAgreement verdict =
                        space_rule_compare(&pair, metered_sample, &visit, &visit.episode);
                    assert(pair.after.i == (size_t)grant + 1);
                    assert(visit.episode.steps_spent == (uint64_t)grant);
                    assert(visit.probes == (v == 1 ? (size_t)(grant == 3) : (size_t)grant));
                    if (grant < 3) {
                        assert(verdict == SPACE_RULE_UNDECIDED);
                        assert(visit.episode.completion == CETTA_EVAL_INCOMPLETE_FUEL);
                        visit.episode = cetta_eval_episode_begin(NULL, 3 - grant);
                        verdict = space_rule_compare(&pair, metered_sample, &visit, &visit.episode);
                        assert(visit.episode.steps_spent == (uint64_t)(3 - grant));
                    }
                    assert(verdict == (hit ? SPACE_RULE_DIFFERENT : SPACE_RULE_SAME));
                    assert(visit.probes == (v == 1 ? 1u : 3u));
                }
            }
        }
    }

    /* G. Compact multi-head SpaceHeadSetStamp: survives disjoint rules/decls/data
     * and invalidates on any member head edit, subtype, alias, or space reuse. */
    {
        Space set_s;
        space_init_with_universe(&set_s, &universe);
        SymbolId watched[2] = {rel_sym, other_sym};
        SpaceTheoryReads reads = {0};
        space_theory_reads_note(&reads, rel_sym);
        space_theory_reads_note(&reads, other_sym);
        space_theory_reads_capture(&reads, space_view(&set_s));
        assert(space_theory_reads_current(&reads, &set_s));
        SpaceTheoryToken at_start = space_theory_token(&set_s);
        SpaceRuleGuard *rules = space_rule_guard_capture(&scratch, &set_s, at_start, &reads);
        SpaceRuleGuard *all = space_rule_guard_capture(&scratch, &set_s, at_start,
                                                       &(SpaceTheoryReads){.broad = true});
        assert(space_rule_guard_current(rules, &set_s));
        assert(space_rule_guard_current(all, &set_s));
        SpaceHeadSetStamp set_stamp = {0};
        assert(space_theory_head_set_clock_capture(
            &set_s, watched, 2u,
            SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_DECLS |
                SPACE_THEORY_ROLE_ALIAS,
            &set_stamp));
        assert(set_stamp.active && set_stamp.head_count == 2u);
        assert(space_theory_head_set_clock_current(&set_s, watched, 2u, &set_stamp));

        /* Unrelated data + unrelated rule + unrelated decl preserve stamp. */
        space_add(&set_s, noise_1);
        space_add(&set_s, atom_expr3(&scratch,
            atom_symbol_id(&scratch, g_builtin_syms.equals),
            atom_expr2(&scratch, atom_symbol_id(&scratch, noise_sym), atom_int(&scratch, 1)),
            atom_int(&scratch, 2)));
        space_add(&set_s, atom_expr3(&scratch,
            atom_symbol_id(&scratch, g_builtin_syms.colon),
            atom_symbol_id(&scratch, noise_sym), atom_symbol(&scratch, "Number")));
        assert(space_theory_head_set_clock_current(&set_s, watched, 2u, &set_stamp));

        /* Rule on 2nd watched head invalidates stamp. */
        assert(space_rule_guard_current(rules, &set_s));
        assert(!space_rule_guard_current(all, &set_s));
        assert(space_theory_reads_current(&reads, &set_s));
        space_add(&set_s, dir_other);
        assert(!space_rule_guard_current(rules, &set_s));
        /* Taking a stamp after an edit cannot legitimize the old read. */
        assert(!space_rule_guard_current(
            space_rule_guard_capture(&scratch, &set_s, at_start, &reads), &set_s));
        assert(!space_theory_reads_current(&reads, &set_s));
        assert(!space_theory_head_set_clock_current(&set_s, watched, 2u, &set_stamp));

        /* Re-capture; decl on 1st watched head invalidates stamp. */
        rules = space_rule_guard_capture(&scratch, &set_s, space_theory_token(&set_s), &reads);
        assert(space_theory_head_set_clock_capture(
            &set_s, watched, 2u,
            SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_DECLS |
                SPACE_THEORY_ROLE_ALIAS,
            &set_stamp));
        space_add(&set_s, decl_rel);
        assert(!space_theory_head_set_clock_current(&set_s, watched, 2u, &set_stamp));
        assert(space_rule_guard_current(rules, &set_s));
        assert(!space_theory_token_declarations_current(rules->token, &set_s));

        /* Re-capture; alias invalidates stamp. */
        assert(space_theory_head_set_clock_capture(
            &set_s, watched, 2u,
            SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_DECLS |
                SPACE_THEORY_ROLE_ALIAS,
            &set_stamp));
        space_add(&set_s, alias_atom);
        assert(!space_theory_head_set_clock_current(&set_s, watched, 2u, &set_stamp));
        assert(!space_rule_guard_current(rules, &set_s));

        /* Address reuse invalidates via fresh table_id. */
        rules = space_rule_guard_capture(&scratch, &set_s, space_theory_token(&set_s), &reads);
        assert(space_theory_head_set_clock_capture(
            &set_s, watched, 2u,
            SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_DECLS |
                SPACE_THEORY_ROLE_ALIAS,
            &set_stamp));
        space_free(&set_s);
        space_init_with_universe(&set_s, &universe);
        assert(space_theory_watch_head(&set_s, rel_sym));
        assert(space_theory_watch_head(&set_s, other_sym));
        assert(!space_theory_head_set_clock_current(&set_s, watched, 2u, &set_stamp));
        assert(!space_rule_guard_current(rules, &set_s));
        space_free(&set_s);
    }

    /* A stable erasure shifts physical positions but keeps the order
     * and multiplicity of the surviving rule posting. A deletion in
     * that posting must still invalidate its own reader. */
    {
        Space stable;
        space_init_with_universe(&stable, &universe);
        Atom *noise_rule = atom_expr3(&scratch, atom_symbol_id(&scratch, g_builtin_syms.equals),
            atom_expr2(&scratch, atom_symbol_id(&scratch, noise_sym), atom_int(&scratch, 1)),
            atom_int(&scratch, 2));
        space_add(&stable, noise_rule);
        space_add(&stable, dir_other);
        space_add(&stable, noise_rule);
        space_add(&stable, dir_other);
        uint64_t first = space_occurrence_number_at64(&stable, 1);
        uint64_t second = space_occurrence_number_at64(&stable, 3);
        assert(first && second && first != second);
        assert(!space_occurrence_number_at64(&stable, 4));
        SpaceTheoryReads reads = {0};
        space_theory_reads_note(&reads, other_sym);
        SpaceRuleGuard *rules = space_rule_guard_capture(
            &scratch, &stable, space_theory_token(&stable), &reads);
        SpaceReadToken prefix = space_read_token(&stable);
        CettaCount removed = 0;
        assert(space_remove_occurrence_mask_stable(
            &stable, (uint8_t[]){1,0,1,0}, 4, &removed) && removed == 2);
        assert(!space_read_token_prefix_intact(prefix));
        assert(space_rule_guard_current(rules, &stable));
        assert(space_occurrence_number_at64(&stable, 0) == first);
        assert(space_occurrence_number_at64(&stable, 1) == second);
        assert(space_remove_occurrence_mask_stable(
            &stable, (uint8_t[]){0,1}, 2, &removed) && removed == 1);
        assert(!space_rule_guard_current(rules, &stable));
        assert(space_occurrence_number_at64(&stable, 0) == first);
        assert(!space_occurrence_number_at64(&stable, 1));
        space_add(&stable, dir_other);
        uint64_t replacement = space_occurrence_number_at64(&stable, 1);
        assert(replacement && replacement != first && replacement != second);
        space_free(&stable);
    }

    /* G. Sealing, protecting imports, and cross-importer head-clock propagation. */
    {
        Space mod_a, mod_b, imp;
        space_init_with_universe(&mod_a, &universe);
        space_init_with_universe(&mod_b, &universe);
        space_init_with_universe(&imp, &universe);

        Atom *rule_f = atom_expr3(&scratch,
            atom_symbol_id(&scratch, g_builtin_syms.equals),
            atom_expr2(&scratch, atom_symbol_id(&scratch, mod_f), x_var),
            atom_int(&scratch, 10));
        Atom *rule_f_override = atom_expr3(&scratch,
            atom_symbol_id(&scratch, g_builtin_syms.equals),
            atom_expr2(&scratch, atom_symbol_id(&scratch, mod_f),
                       atom_int(&scratch, 0)),
            atom_int(&scratch, 99));
        Atom *rule_g = atom_expr3(&scratch,
            atom_symbol_id(&scratch, g_builtin_syms.equals),
            atom_expr2(&scratch, atom_symbol_id(&scratch, mod_g), x_var),
            atom_int(&scratch, 20));
        Atom *alias_f = atom_expr3(&scratch,
            atom_symbol_id(&scratch, g_builtin_syms.equals_e),
            atom_symbol_id(&scratch, mod_f), atom_symbol_id(&scratch, alias_sym));

        space_add(&mod_a, rule_f);
        SpaceTheoryReads imported_reads = {0};
        space_theory_reads_note(&imported_reads, mod_f);
        space_theory_reads_capture(&imported_reads, space_view(&imp));
        assert(space_theory_seal_head(
            &mod_a, mod_f, SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_ALIAS));
        assert(space_add_dependency(&imp, &mod_a));

        assert(!space_theory_reads_current(&imported_reads, &imp));
        space_theory_reads_capture(&imported_reads, space_view(&imp));
        assert(space_theory_reads_current(&imported_reads, &imp));
        space_add(&mod_a, rule_f_override);
        assert(!space_theory_reads_current(&imported_reads, &imp));
        space_remove(&mod_a, rule_f_override);
        {
            Space reader, first, replacement;
            space_init_with_universe(&reader, &universe);
            space_init_with_universe(&first, &universe);
            space_init_with_universe(&replacement, &universe);
            space_add(&first, rule_f);
            space_add(&replacement, rule_f_override);
            assert(space_add_dependency(&reader, &first));
            SpaceTheoryReads watched = {0};
            space_theory_reads_note(&watched, mod_f);
            space_theory_reads_capture(&watched, space_view(&reader));
            space_add(&first, rule_g);
            space_add(&reader, rule_g);
            assert(space_theory_reads_current(&watched, &reader));
            space_add(&first, rule_f_override);
            assert(!space_theory_reads_current(&watched, &reader));
            space_theory_reads_capture(&watched, space_view(&reader));
            /* Same number of links, different module. No receipt owns it. */
            space_free(&first);
            assert(space_add_dependency(&reader, &replacement));
            assert(!space_theory_reads_current(&watched, &reader));
            space_theory_reads_capture(&watched, space_view(&reader));
            assert(space_theory_reads_current(&watched, &reader));
            /* The atom still exists, but it no longer belongs to the suffix
             * that clients of this module see. */
            assert(space_mark_imported_prefix(&replacement));
            assert(!space_theory_reads_current(&watched, &reader));
            /* A reader with a nested import uses the broad version. Changing
             * which atoms the inner module exposes must invalidate that too. */
            Space inner;
            space_init_with_universe(&inner, &universe);
            assert(space_add_dependency(&replacement, &inner));
            space_add(&replacement, rule_f);
            space_theory_reads_capture(&watched, space_view(&reader));
            assert(space_theory_reads_current(&watched, &reader));
            assert(space_mark_imported_prefix(&replacement));
            assert(!space_theory_reads_current(&watched, &reader));
            space_free(&reader);
            space_free(&replacement);
            space_free(&inner);
        }
        /* Declarations live in the imported space. Neither the presence
         * test nor the value read may silently consult only local atoms. */
        {
            Atom *child = atom_symbol(&scratch, "DeclaredChild");
            Atom *parent = atom_symbol(&scratch, "DeclaredParent");
            Atom *name = atom_symbol(&scratch, "declared-example");
            Atom *relation = atom_expr3(&scratch, atom_symbol_id(&scratch, g_builtin_syms.subtype),
                                        child, parent);
            Atom **values = NULL;
            assert(!space_declares_subtypes(&imp));
            space_add(&mod_a, relation);
            space_add(&mod_a, atom_expr3(&scratch, atom_symbol_id(&scratch, g_builtin_syms.colon),
                                        name, child));
            assert(space_declares_subtypes(&imp));
            /* The matcher is stubbed in this storage fixture. The module
             * law checks the returned supertypes with the real matcher. */
            assert(space_declared_types(&imp, SPACE_TYPES_SCHEMATIC_IN_ORDER, &scratch, name, &values) == 1u);
            assert(atom_eq(values[0], child)); free(values);
            assert(space_remove(&mod_a, relation));
        }
        assert(space_theory_seal_head(
            &mod_a, mod_f, SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_ALIAS));

        /* Unrelated rule/data in importer preserves protecting import. */
        space_add(&imp, noise_1);
        space_add(&imp, rule_g);
        assert(space_theory_import_protects_head(
            &imp, &mod_a, mod_f,
            SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_ALIAS));

        /* Adding =e in importer breaks ALIAS-sensitive protecting import! */
        space_add(&imp, alias_f);
        assert(!space_theory_import_protects_head(
            &imp, &mod_a, mod_f,
            SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_ALIAS));
        assert(space_remove(&imp, alias_f));
        assert(space_theory_import_protects_head(
            &imp, &mod_a, mod_f,
            SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_ALIAS));

        /* Adding a local rule for mod_f breaks protecting import. */
        space_add(&imp, rule_f_override);
        assert(!space_theory_import_protects_head(
            &imp, &mod_a, mod_f, SPACE_THEORY_ROLE_RULES));
        assert(space_remove(&imp, rule_f_override));
        assert(space_theory_import_protects_head(
            &imp, &mod_a, mod_f, SPACE_THEORY_ROLE_RULES));

        /* Per-head version-counter propagation through module imports: unrelated
         * write to mod_a keeps imp's rel validity guard valid; rel write to
         * mod_a invalidates imp's rel validity guard. */
        SpaceRegionGuard imp_rel = space_region_guard_for_head(
            SPACE_OBSERVER_COUNT, &imp, SPACE_THEORY_ROLE_RULES,
            &imp, SPACE_THEORY_ROLE_DATA, rel_sym, false);
        space_add(&mod_a, noise_2);
        assert(space_region_guard_valid(
            &imp_rel, SPACE_OBSERVER_COUNT, &imp, &imp, NULL));
        space_add(&mod_a, rel_1);
        assert(!space_region_guard_valid(
            &imp_rel, SPACE_OBSERVER_COUNT, &imp, &imp, NULL));

        /* Sibling dependency defining mod_f breaks protecting import. */
        space_add(&mod_b, rule_f_override);
        assert(space_add_dependency(&imp, &mod_b));
        assert(!space_theory_import_protects_head(
            &imp, &mod_a, mod_f, SPACE_THEORY_ROLE_RULES));

        /* Mutating mod_a on sealed mod_f clears mod_a's seal. */
        space_add(&mod_a, rule_f_override);
        assert((space_theory_head_sealed_mask(&mod_a, mod_f) &
                SPACE_THEORY_ROLE_RULES) == 0u);

        /* H. Concurrent TSan stress over SpaceHeadClocks & protecting imports. */
        Space tsan_s, tsan_mod, tsan_imp;
        space_init_with_universe(&tsan_s, &universe);
        space_init_with_universe(&tsan_mod, &universe);
        space_init_with_universe(&tsan_imp, &universe);
        space_add(&tsan_mod, rule_f);
        assert(space_theory_seal_head(
            &tsan_mod, mod_f, SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_ALIAS));
        assert(space_add_dependency(&tsan_imp, &tsan_mod));
        HeadClocksTsanCtx tctx = {
            .space = &tsan_s,
            .importer = &tsan_imp,
            .module = &tsan_mod,
            .watched_head = rel_sym,
            .other_head = other_sym,
            .mod_head = mod_f,
            .noise_id = term_universe_store_atom_id(&universe, NULL, noise_1),
            .watched_id = term_universe_store_atom_id(&universe, NULL, rel_1),
            .alias_id = term_universe_store_atom_id(&universe, NULL, alias_atom),
        };
        atomic_init(&tctx.writer_done, false);
        atomic_init(&tctx.reader_checks, 0u);
        assert(pthread_barrier_init(&tctx.start, NULL, 3) == 0);
        pthread_t r1, r2, w;
        assert(pthread_create(&r1, NULL, head_clocks_tsan_reader, &tctx) == 0);
        assert(pthread_create(&r2, NULL, head_clocks_tsan_reader, &tctx) == 0);
        assert(pthread_create(&w, NULL, head_clocks_tsan_writer, &tctx) == 0);
        assert(pthread_join(r1, NULL) == 0);
        assert(pthread_join(r2, NULL) == 0);
        assert(pthread_join(w, NULL) == 0);
        assert(pthread_barrier_destroy(&tctx.start) == 0);
        assert(atomic_load_explicit(&tctx.reader_checks, memory_order_relaxed) >=
               512u);

        space_free(&tsan_imp);
        space_free(&tsan_mod);
        space_free(&tsan_s);
        space_free(&imp);
        space_free(&mod_b);
        space_free(&mod_a);
    }

    space_free(&s);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
    puts("PASS: atom classifier, SpaceView, per-head version counters, sealing & TSan");
}

static void test_space_equation_projection_tokens(void) {
    Arena persistent;
    Arena scratch;
    TermUniverse universe;
    Space ordered;

    arena_init(&persistent);
    arena_set_runtime_kind(
        &persistent, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    space_init_with_universe(&ordered, &universe);
    ordered.kind = SPACE_KIND_STACK;

    SymbolId exact_head = symbol_intern_cstr(
        g_symbols, "equation-token-exact");
    Atom *exact_lhs_elems[1] = {
        atom_symbol_id(&scratch, exact_head),
    };
    Atom *exact_lhs = atom_expr(&scratch, exact_lhs_elems, 1u);
    Atom *exact_equation = atom_expr3(
        &scratch,
        atom_symbol_id(&scratch, g_builtin_syms.equals),
        exact_lhs, atom_int(&scratch, 1));
    Atom *wildcard_equation = atom_expr3(
        &scratch,
        atom_symbol_id(&scratch, g_builtin_syms.equals),
        atom_var_with_id(&scratch, "equation-token-head", var_id_from_base(9001u)),
        atom_int(&scratch, 2));
    Atom *data = atom_symbol(&scratch, "equation-token-data");

    SpaceReadToken initial_read = space_read_token(&ordered);
    SpaceEquationToken initial_equations = space_equation_token(&ordered);
    reset_test_counters();
    space_add(&ordered, data);
    bool data_read_changed =
        !space_read_token_matches_live_space(initial_read, &ordered);
    bool data_equation_changed = !space_equation_token_matches_live_space(
        initial_equations, &ordered);
    assert(data_read_changed);
    assert(!data_equation_changed);
    assert_space_mutation_receipts_follow_tokens(
        data_read_changed, data_equation_changed);

    SpaceEquationToken before_exact = space_equation_token(&ordered);
    SpaceReadToken before_exact_read = space_read_token(&ordered);
    reset_test_counters();
    space_add(&ordered, exact_equation);
    bool exact_read_changed =
        !space_read_token_matches_live_space(before_exact_read, &ordered);
    bool exact_equation_changed = !space_equation_token_matches_live_space(
        before_exact, &ordered);
    assert(exact_read_changed);
    assert(exact_equation_changed);
    assert_space_mutation_receipts_follow_tokens(
        exact_read_changed, exact_equation_changed);

    SpaceEquationToken before_wildcard = space_equation_token(&ordered);
    space_add(&ordered, wildcard_equation);
    assert(!space_equation_token_matches_live_space(
        before_wildcard, &ordered));

    SpaceEquationToken before_data_remove = space_equation_token(&ordered);
    assert(space_remove(&ordered, data));
    assert(space_equation_token_matches_live_space(
        before_data_remove, &ordered));

    SpaceEquationToken before_equation_remove =
        space_equation_token(&ordered);
    assert(space_remove(&ordered, exact_equation));
    assert(!space_equation_token_matches_live_space(
        before_equation_remove, &ordered));
    space_free(&ordered);

    /* Negative canary: an unordered removal may swap a tail equation ahead
       of another equation even when the removed occurrence is data. */
    Space unordered;
    space_init_with_universe(&unordered, &universe);
    space_add(&unordered, data);
    space_add(&unordered, exact_equation);
    space_add(&unordered, wildcard_equation);
    SpaceEquationToken before_tail_transport =
        space_equation_token(&unordered);
    assert(space_remove(&unordered, data));
    assert(!space_equation_token_matches_live_space(
        before_tail_transport, &unordered));
    space_free(&unordered);

    /* Stable contraction and truncation preserve the key exactly when their
       removed occurrence family contains data only. */
    Space contracted;
    space_init_with_universe(&contracted, &universe);
    contracted.kind = SPACE_KIND_STACK;
    space_add(&contracted, atom_symbol(&scratch, "contract-left-data"));
    space_add(&contracted, exact_equation);
    space_add(&contracted, atom_symbol(&scratch, "contract-right-data"));
    SpaceEquationToken before_data_contraction =
        space_equation_token(&contracted);
    uint8_t remove_data_mask[3] = {1u, 0u, 1u};
    CettaCount removed = 0u;
    assert(space_remove_occurrence_mask_stable(
        &contracted, remove_data_mask, 3u, &removed));
    assert(removed == 2u);
    assert(space_equation_token_matches_live_space(
        before_data_contraction, &contracted));
    SpaceEquationToken before_equation_contraction =
        space_equation_token(&contracted);
    uint8_t remove_equation_mask[1] = {1u};
    assert(space_remove_occurrence_mask_stable(
        &contracted, remove_equation_mask, 1u, &removed));
    assert(removed == 1u);
    assert(!space_equation_token_matches_live_space(
        before_equation_contraction, &contracted));
    space_free(&contracted);

    Space truncated;
    space_init_with_universe(&truncated, &universe);
    truncated.kind = SPACE_KIND_STACK;
    space_add(&truncated, exact_equation);
    space_add(&truncated, atom_symbol(&scratch, "truncate-data-a"));
    space_add(&truncated, atom_symbol(&scratch, "truncate-data-b"));
    SpaceEquationToken before_data_truncate =
        space_equation_token(&truncated);
    assert(space_truncate64(&truncated, 1u));
    assert(space_equation_token_matches_live_space(
        before_data_truncate, &truncated));
    space_add(&truncated, atom_symbol(&scratch, "truncate-data-c"));
    space_add(&truncated, wildcard_equation);
    SpaceEquationToken before_equation_truncate =
        space_equation_token(&truncated);
    assert(space_truncate64(&truncated, 1u));
    assert(!space_equation_token_matches_live_space(
        before_equation_truncate, &truncated));
    space_free(&truncated);

    /* An overlay has two authorities: its local publication coordinate and
       the live base prefix on which it depends.  Append-only data edits in
       either place retain the equation token, and an unrelated Space cannot
       invalidate it.  A destructive base edit rejects both direct and nested
       overlays even though neither overlay's own revision moves. */
    Space overlay_base;
    Space overlay;
    Space nested_overlay;
    Space unrelated;
    space_init_with_universe(&overlay_base, &universe);
    overlay_base.kind = SPACE_KIND_STACK;
    space_add(&overlay_base, exact_equation);
    space_add(&overlay_base, data);
    space_init_overlay(&overlay, &overlay_base);
    space_init_overlay(&nested_overlay, &overlay);
    space_init_with_universe(&unrelated, &universe);
    unrelated.kind = SPACE_KIND_STACK;
    SpaceEquationToken overlay_equations = space_equation_token(&overlay);
    SpaceEquationToken nested_equations =
        space_equation_token(&nested_overlay);
    SpaceTheoryToken overlay_program = space_theory_token(&overlay);
    SpaceTheoryToken nested_program =
        space_theory_token(&nested_overlay);
    space_add(&overlay, atom_symbol(&scratch, "overlay-local-data"));
    space_add(&overlay_base, atom_symbol(&scratch, "overlay-base-data"));
    space_add(&unrelated, wildcard_equation);
    SpaceReadToken nested_read = space_read_token(&nested_overlay);
    uint64_t expected_epoch = 0u;
    const Space *bases[] = {&overlay, &overlay_base};
    for (size_t i = 0; i < 2; ++i) {
        uint64_t prefix = space_prefix_epoch(bases[i]);
        uint64_t module = space_module_dependency_epoch(bases[i]);
        if (prefix > expected_epoch) expected_epoch = prefix;
        if (module > expected_epoch) expected_epoch = module;
    }
    assert(nested_read.base_dependency_epoch == expected_epoch);
    assert(space_remove(&unrelated, wildcard_equation));
    assert(space_equation_token_matches_live_space(
        overlay_equations, &overlay));
    assert(space_equation_token_matches_live_space(
        nested_equations, &nested_overlay));
    assert(space_theory_token_matches_live_space(
        overlay_program, &overlay));
    assert(space_theory_token_matches_live_space(
        nested_program, &nested_overlay));
    assert(space_read_token_matches_live_space(nested_read, &nested_overlay));
    uint64_t overlay_revision = space_revision(&overlay);
    uint64_t nested_revision = space_revision(&nested_overlay);
    assert(space_remove(&overlay_base, exact_equation));
    assert(space_revision(&overlay) == overlay_revision);
    assert(space_revision(&nested_overlay) == nested_revision);
    assert(!space_equation_token_matches_live_space(
        overlay_equations, &overlay));
    assert(!space_equation_token_matches_live_space(
        nested_equations, &nested_overlay));
    assert(!space_theory_token_matches_live_space(
        overlay_program, &overlay));
    assert(!space_theory_token_matches_live_space(
        nested_program, &nested_overlay));
    assert(!space_read_token_matches_live_space(nested_read, &nested_overlay));
    assert(space_read_token(&nested_overlay).base_dependency_epoch > expected_epoch);

    /* A cycle has no finite footprint. Even a token from this same malformed
       chain carries the invalid marker and cannot license a read. */
    overlay_base.overlay_base = &nested_overlay;
    SpaceReadToken cycle = space_read_token(&nested_overlay);
    assert(cycle.base_dependency_epoch == UINT64_MAX);
    assert(!space_read_token_is_current(cycle));
    assert(!space_read_token_matches_live_space(cycle, &nested_overlay));
    overlay_base.overlay_base = NULL;
    space_free(&unrelated);
    space_free(&nested_overlay);
    space_free(&overlay);
    space_free(&overlay_base);

    /* Ordered overlays preserve the base kind's removal order. A queue takes
       its first visible occurrence, whether that occurrence comes from the
       base or the local suffix; a stack takes the local tail. */
    Space queue_base, queue_overlay;
    space_init_with_universe(&queue_base, &universe);
    queue_base.kind = SPACE_KIND_QUEUE;
    Atom *queue_first = atom_symbol(&scratch, "queue-base-first");
    Atom *queue_second = atom_symbol(&scratch, "queue-base-second");
    Atom *queue_tail = atom_symbol(&scratch, "queue-local-tail");
    space_add(&queue_base, queue_first);
    space_add(&queue_base, queue_second);
    space_init_overlay(&queue_overlay, &queue_base);
    queue_overlay.kind = SPACE_KIND_QUEUE;
    space_add(&queue_overlay, queue_tail);
    Atom *ordered_popped = NULL;
    assert(space_pop(&queue_overlay, &ordered_popped));
    assert(atom_eq(ordered_popped, queue_first));
    assert(space_length64(&queue_overlay) == 2u);
    assert(atom_eq(space_get_at64(&queue_overlay, 0u), queue_second));
    assert(atom_eq(space_get_at64(&queue_overlay, 1u), queue_tail));
    assert(space_length64(&queue_base) == 2u);
    space_free(&queue_overlay);
    space_free(&queue_base);

    Space local_queue_base, local_queue_overlay;
    space_init_with_universe(&local_queue_base, &universe);
    local_queue_base.kind = SPACE_KIND_QUEUE;
    space_init_overlay(&local_queue_overlay, &local_queue_base);
    local_queue_overlay.kind = SPACE_KIND_QUEUE;
    Atom *local_first = atom_symbol(&scratch, "queue-local-first");
    Atom *local_second = atom_symbol(&scratch, "queue-local-second");
    space_add(&local_queue_overlay, local_first);
    space_add(&local_queue_overlay, local_second);
    ordered_popped = NULL;
    assert(space_pop(&local_queue_overlay, &ordered_popped));
    assert(atom_eq(ordered_popped, local_first));
    assert(space_length64(&local_queue_overlay) == 1u);
    assert(atom_eq(space_get_at64(&local_queue_overlay, 0u), local_second));
    space_free(&local_queue_overlay);
    space_free(&local_queue_base);

    Space stack_base, stack_overlay;
    space_init_with_universe(&stack_base, &universe);
    stack_base.kind = SPACE_KIND_STACK;
    space_init_overlay(&stack_overlay, &stack_base);
    stack_overlay.kind = SPACE_KIND_STACK;
    Atom *stack_first = atom_symbol(&scratch, "stack-local-first");
    Atom *stack_second = atom_symbol(&scratch, "stack-local-second");
    space_add(&stack_overlay, stack_first);
    space_add(&stack_overlay, stack_second);
    ordered_popped = NULL;
    assert(space_pop(&stack_overlay, &ordered_popped));
    assert(atom_eq(ordered_popped, stack_second));
    assert(space_length64(&stack_overlay) == 1u);
    assert(atom_eq(space_get_at64(&stack_overlay, 0u), stack_first));
    space_free(&stack_overlay);
    space_free(&stack_base);

    /* A backend transition without a projection receipt must decline to
       classify and invalidate conservatively. */
    Space external;
    space_init_with_universe(&external, &universe);
    space_add(&external, data);
    SpaceEquationToken before_external = space_equation_token(&external);
    SpaceReadToken before_external_read = space_read_token(&external);
    reset_test_counters();
    space_note_external_backend_mutation(&external);
    bool external_read_changed = !space_read_token_matches_live_space(
        before_external_read, &external);
    bool external_equation_changed = !space_equation_token_matches_live_space(
        before_external, &external);
    assert(external_read_changed);
    assert(external_equation_changed);
    assert_space_mutation_receipts_follow_tokens(
        external_read_changed, external_equation_changed);
    space_free(&external);

    /* Opaque replacement must conservatively reject an old token even when
       both concrete states happen to contain data only. */
    Space replacement_target;
    Space replacement_source;
    space_init_with_universe(&replacement_target, &universe);
    space_init_with_universe(&replacement_source, &universe);
    space_add(&replacement_target, atom_int(&scratch, 10));
    space_add(&replacement_source, atom_int(&scratch, 11));
    SpaceEquationToken before_opaque =
        space_equation_token(&replacement_target);
    SpaceReadToken before_opaque_read =
        space_read_token(&replacement_target);
    reset_test_counters();
    space_replace_contents(&replacement_target, &replacement_source);
    bool opaque_read_changed = !space_read_token_matches_live_space(
        before_opaque_read, &replacement_target);
    bool opaque_equation_changed = !space_equation_token_matches_live_space(
        before_opaque, &replacement_target);
    assert(opaque_read_changed);
    assert(opaque_equation_changed);
    assert_space_mutation_receipts_follow_tokens(
        opaque_read_changed, opaque_equation_changed);

    SpaceEquationToken old_lifetime =
        space_equation_token(&replacement_target);
    space_free(&replacement_target);
    space_init_with_universe(&replacement_target, &universe);
    assert(!space_equation_token_matches_live_space(
        old_lifetime, &replacement_target));
    space_free(&replacement_target);
    space_free(&replacement_source);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
    puts("PASS: equation-projection tokens preserve data-only reuse and reject changed, opaque, transported, and stale lifetimes");
}

static Atom *prefix_test_atom(Arena *a, const char *text) {
    size_t pos = 0u;
    Atom *atom = parse_sexpr(a, text, &pos);
    assert(atom);
    return atom;
}

static bool prefix_test_types_are(Space *s, Arena *a, const char *subject,
                                  const char *first, const char *second) {
    Atom **types = NULL;
    uint32_t count = space_declared_types(
        s, SPACE_TYPES_SCHEMATIC_IN_ORDER, a, prefix_test_atom(a, subject), &types);
    bool ok = count == 2u &&
        atom_eq(types[0], prefix_test_atom(a, first)) &&
        atom_eq(types[1], prefix_test_atom(a, second));
    free(types);
    return ok;
}

/* A space whose first atoms belong to an imported module (HE's standard
 * library): own atoms answer first; imported atoms are neither removable nor
 * truncatable through the space; copies, replacements and overlays keep the
 * prefix, and a moved-from space does not. */
static void test_space_imported_prefix(void) {
    Arena persistent;
    Arena scratch;
    TermUniverse universe;
    Space s;
    arena_init(&persistent);
    arena_set_runtime_kind(&persistent, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    space_init_with_universe(&s, &universe);

    space_add(&s, prefix_test_atom(&scratch, "(: prefix-f (-> A A))"));
    space_add(&s, prefix_test_atom(&scratch, "(= (prefix-g) lib)"));
    assert(space_imported_length(&s) == 0u);
    assert(space_mark_imported_prefix(&s));
    assert(space_imported_length(&s) == 2u);
    space_add(&s, prefix_test_atom(&scratch, "(: prefix-f (-> B B))"));
    space_add(&s, prefix_test_atom(&scratch, "(= (prefix-g) own)"));

    /* Own declarations answer before imported ones. */
    assert(prefix_test_types_are(&s, &scratch, "prefix-f",
                                 "(-> B B)", "(-> A A)"));
    /* So do own equations, through the known-head cursor. */
    SymbolId g_head = symbol_intern_cstr(g_symbols, "prefix-g");
    SpaceEquationCursor cursor;
    SpaceEquationOccurrenceId occurrence;
    assert(space_equation_cursor_init(&s, g_head, &cursor));
    assert(space_equation_cursor_next(&cursor, &occurrence) ==
           SPACE_EQUATION_CURSOR_ITEM);
    assert(occurrence.logical_index == 3u);
    assert(space_equation_cursor_next(&cursor, &occurrence) ==
           SPACE_EQUATION_CURSOR_ITEM);
    assert(occurrence.logical_index == 1u);
    assert(space_equation_cursor_next(&cursor, &occurrence) ==
           SPACE_EQUATION_CURSOR_END);

    /* Imported atoms are not removable through the space. */
    Atom *imported = prefix_test_atom(&scratch, "(: prefix-f (-> A A))");
    assert(!space_remove(&s, imported));
    assert(!space_remove_atom_id(
        &s, term_universe_lookup_atom_id(&universe, imported)));
    assert(space_length64(&s) == 4u);
    /* An own copy of an imported atom is; the imported one stays. */
    space_add(&s, imported);
    assert(space_length64(&s) == 5u);
    assert(space_remove(&s, imported));
    assert(space_length64(&s) == 4u);
    assert(atom_eq(space_get_at64(&s, 0u), imported));
    assert(!space_truncate64(&s, 1u));
    assert(space_length64(&s) == 4u);

    /* A copy keeps the prefix; a replacement with the same leading atoms
     * keeps it, and the moved-from source is an empty space without one. */
    Space *copy = space_heap_clone_shallow(&s);
    assert(copy && space_imported_length(copy) == 2u);
    space_replace_contents(&s, copy);
    assert(space_imported_length(&s) == 2u);
    assert(space_length64(copy) == 0u);
    assert(space_imported_length(copy) == 0u);
    assert(space_truncate64(copy, 0u));
    space_free(copy);
    free(copy);
    /* A replacement with other leading atoms drops it. */
    Space other;
    space_init_with_universe(&other, &universe);
    space_add(&other, prefix_test_atom(&scratch, "(unrelated atom)"));
    space_add(&other, prefix_test_atom(&scratch, "(= (prefix-g) lib)"));
    Space keep;
    space_init_with_universe(&keep, &universe);
    space_replace_contents(&keep, &s);
    assert(space_imported_length(&keep) == 2u);
    space_replace_contents(&keep, &other);
    assert(space_imported_length(&keep) == 0u);
    space_free(&keep);
    space_free(&other);

    /* Overlays, nested too, see the root's prefix and cannot remove it. */
    Space root;
    space_init_with_universe(&root, &universe);
    space_add(&root, prefix_test_atom(&scratch, "(: prefix-f (-> A A))"));
    assert(space_mark_imported_prefix(&root));
    space_add(&root, prefix_test_atom(&scratch, "(own atom)"));
    Space overlay;
    Space nested;
    space_init_overlay(&overlay, &root);
    space_init_overlay(&nested, &overlay);
    assert(space_imported_length(&overlay) == 1u);
    assert(space_imported_length(&nested) == 1u);
    assert(!space_mark_imported_prefix(&overlay));
    assert(!space_remove(&nested, imported));
    assert(!space_remove(&overlay, imported));
    assert(space_remove(&nested, prefix_test_atom(&scratch, "(own atom)")));
    assert(space_length64(&root) == 2u);
    space_free(&nested);
    space_free(&overlay);
    space_free(&root);

    /* Only a plain atom space carries a prefix. */
    Space stack;
    space_init_with_universe(&stack, &universe);
    stack.kind = SPACE_KIND_STACK;
    assert(!space_mark_imported_prefix(&stack));
    space_free(&stack);

    space_free(&s);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
    printf("PASS: imported atoms answer after own ones and survive "
           "removal, truncation, copies and overlays\n");
}

static void test_runtime_symbol_membership(void) {
    Arena persistent, scratch;
    TermUniverse universe;
    Space space;
    arena_init(&persistent);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    space_init_with_universe(&space, &universe);

    Atom *head = atom_symbol(&scratch, "runtime-membership-head");
    space.kind = SPACE_KIND_STACK;
    const char bytes[] = {'r', 0, (char)0xff, 'a'};
    const char different[] = {'r', 0, (char)0xff, 'b'};
    Atom *value = atom_symbol_data_n(&scratch, bytes, sizeof(bytes));
    Atom *fact = atom_expr2(&scratch, head, value);
    Atom *other = atom_expr2(&scratch, head,
        atom_symbol_data_n(&scratch, different, sizeof(different)));
    space_add(&space, fact);
    space_add(&space, other);
    space_add(&space, atom_deep_copy(&scratch, fact));
    Atom *query = atom_deep_copy(&scratch, fact);
    Atom *prefix_query = atom_expr2(&scratch, head,
        atom_symbol_data_n(&scratch, bytes, 1u));
    assert(query != space_get_at64(&space, 0u));

    SymbolTableStats before, after;
    symbol_table_stats_snapshot(g_symbols, &before);
    CettaIndex *matches = NULL;
    assert(space_exact_match_indices64(&space, query, &matches) == 2u);
    assert(matches[0] == 0u && matches[1] == 2u);
    free(matches);
    assert(space_contains_exact(&space, query));
    assert(space_contains_for_add_nodup(&space, query));
    assert(!space_contains_exact(&space, prefix_query));
    bool applicable = false;
    assert(space_match_exists_ground_exact(&space, query, &applicable));
    assert(applicable);
    symbol_table_stats_snapshot(g_symbols, &after);
    assert(before.owned_count == after.owned_count &&
           before.data_count == after.data_count);

    /* A strict space answers the same question without an exact index.
     * The query can be a fresh spelling with no id of its own. */
    Space strict;
    space_init_with_universe(&strict, &universe);
    space_set_strict(&strict, true);
    for (CettaIndex i = 0u; i < 3u; i++)
        space_add_atom_id(&strict, space_get_atom_id_at64(&space, i));
    assert(space_contains_exact(&strict, query));
    assert(!space_contains_exact(&strict, prefix_query));
    assert(space_exact_match_indices64(&strict, query, &matches) == 2u);
    assert(matches[0] == 0u && matches[1] == 2u);
    free(matches);
    space_free(&strict);

    /* A spelling retained before registration still matches numbered values.
       Duplicate rows may use both representations, in authored order. */
    SymbolId registered = atom_symbol_register_id(value);
    Atom *numbered = atom_expr2(&scratch, head,
        atom_symbol_id(&scratch, registered));
    assert(space_contains_exact(&space, numbered));
    assert(space_contains_for_add_nodup(&space, numbered));
    bool canonical_applicable = false;
    bool canonical_found = space_contains_canonical(
        &space, numbered, &canonical_applicable);
#if CETTA_MANAGED_SYMBOLS
    assert(!canonical_found && !canonical_applicable);
    assert(space.native.id_present_incomplete);
#else
    assert(canonical_found && canonical_applicable);
#endif
    space_add(&space, numbered);
    assert(space_exact_match_indices64(&space, numbered, &matches) == 3u);
    assert(matches[0] == 0u && matches[1] == 2u && matches[2] == 3u);
    free(matches);
    assert(space_exact_match_indices64(&space, query, &matches) == 3u);
    assert(matches[0] == 0u && matches[1] == 2u && matches[2] == 3u);
    free(matches);

    /* Numeric-only coordinate accelerators must decline an incomplete view. */
    Atom *arguments[] = {numbered->expr.elems[1]};
    bool coordinate_found = space_contains_exact_symbol_application(
        &space, atom_symbol_current_id(head), arguments, 1u, &applicable);
#if CETTA_MANAGED_SYMBOLS
    assert(!coordinate_found && !applicable);
#else
    assert(coordinate_found && applicable);
#endif
    coordinate_found = space_match_exists_ground_exact_expression_coordinates(
        &space, numbered->expr.elems, numbered->expr.len, &applicable);
#if CETTA_MANAGED_SYMBOLS
    assert(!coordinate_found && !applicable);
#else
    assert(coordinate_found && applicable);
#endif

    /* Content equality also composes through nested expressions and overlays. */
    Atom *nested = atom_expr2(&scratch, head, query);
    space_add(&space, nested);
    assert_exact_match_one(&space, atom_deep_copy(&scratch, nested), 4u);
    Space overlay;
    space_init_overlay(&overlay, &space);
    assert(space_contains_exact(&overlay, atom_deep_copy(&scratch, nested)));
    space_free(&overlay);

    assert(space_remove(&space, numbered));
    assert(space_exact_match_indices64(&space, numbered, &matches) == 2u);
    assert(matches[0] == 1u && matches[1] == 2u);
    free(matches);
    assert(space_truncate64(&space, 0u));
    assert(!space_contains_exact(&space, numbered));
    assert(!space.native.id_present_incomplete);
    space_add(&space, numbered);
    assert(space_contains_exact_symbol_application(
        &space, atom_symbol_current_id(head), arguments, 1u, &applicable));
    assert(applicable);
    space_free(&space);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
    puts("PASS: runtime spelling membership, mixed keys, duplicates and mutation");
}

static void test_unregistered_head_lookup(void) {
    Arena scratch;
    arena_init(&scratch);

#if CETTA_MANAGED_SYMBOLS
    /* A dynamically read, unknown head remains a spelled symbol. In a
     * hashed trie, its absent number must not select an empty hash slot's
     * uninitialized child. Stored wildcards must still match that head. */
    DiscNode *unknown_head_disc = disc_node_new();
    for (CettaIndex i = 0u; i < 64u; i++) {
        char head_name[64];
        snprintf(head_name, sizeof(head_name), "hashed-known-head-%llu",
                 (unsigned long long)i);
        Atom *known_head = atom_symbol(&scratch, head_name);
        (void)atom_symbol_register_id(known_head);
        disc_insert(unknown_head_disc,
                    atom_expr2(&scratch, known_head, atom_int(&scratch, 1)), i);
    }
    Atom *unknown_head = atom_symbol_data(&scratch, "hashed-unregistered-head");
    assert(atom_symbol_current_id(unknown_head) == SYMBOL_ID_NONE);
    Atom *unknown_query = atom_expr2(
        &scratch, unknown_head, atom_var(&scratch, "$unknown-head-value"));
    CettaIndex *unknown_matches = NULL;
    CettaIndex unknown_count = 0u, unknown_capacity = 0u;
    disc_lookup(unknown_head_disc, unknown_query, &unknown_matches,
                &unknown_count, &unknown_capacity);
    assert(unknown_count == 0u);
    free(unknown_matches);
    disc_insert(unknown_head_disc,
                atom_expr2(&scratch, atom_var(&scratch, "$any-head"),
                           atom_int(&scratch, 1)), 64u);
    disc_lookup(unknown_head_disc, unknown_query, &unknown_matches,
                &unknown_count, &unknown_capacity);
    assert(unknown_count == 1u && unknown_matches[0] == 64u);
    free(unknown_matches);
    disc_node_free(unknown_head_disc);
#endif
    arena_free(&scratch);
}

/* A snapshot preserves distinct nodes, while an exact query can be a
 * freshly parsed equal term. An independent interned key must not hide a
 * matching occurrence in the snapshot. */
static void test_snapshot_membership(void) {
    for (unsigned strict = 0u; strict < 2u; ++strict) {
        Arena source, persistent, query;
        arena_init_detached(&source);
        arena_init_detached(&persistent);
        arena_init_detached(&query);
        TermUniverse universe;
        term_universe_init(&universe);
        term_universe_set_persistent_arena(&universe, &persistent);
        Space space;
        space_init_with_universe(&space, &universe);
        space_set_strict(&space, strict != 0u);
        Atom *item = atom_expr2(&source, atom_symbol(&source, "Item"), atom_symbol(&source, "B"));
        AtomDeepCopySession *session = atom_deep_copy_session_new(&persistent);
        assert(session && atom_deep_copy_session_set_snapshot(session));
        Atom *copy = atom_deep_copy_session_copy(session, item);
        assert(copy && copy != item);
        AtomId captured = term_universe_store_snapshot_image(&universe, session, item);
        assert(captured != CETTA_ATOM_ID_NONE);
        space_add_atom_id(&space, captured);
        atom_deep_copy_session_free(session);
        arena_free(&source);
        Atom *equal = atom_expr2(&query, atom_symbol(&query, "Item"), atom_symbol(&query, "B"));
        Atom *missing = atom_expr2(&query, atom_symbol(&query, "Item"), atom_symbol(&query, "C"));
        assert(atom_eq(copy, equal) && copy != equal);
        assert(term_universe_lookup_atom_id(&universe, equal) == captured);
        assert(space_contains_exact(&space, equal) && !space_contains_exact(&space, missing));
        CettaIndex *rows = NULL;
        assert(space_exact_match_indices64(&space, equal, &rows) == 1u && rows[0] == 0u);
        free(rows);
        AtomId numbered = term_universe_store_atom_id(&universe, &query, equal);
        assert(numbered != CETTA_ATOM_ID_NONE);
        assert(space_contains_exact(&space, equal));
        space_add_atom_id(&space, numbered);
        assert(space_exact_match_indices64(&space, equal, &rows) == 2u &&
               rows[0] == 0u && rows[1] == 1u);
        free(rows);
        assert(!space_contains_exact(&space, missing));
        space_free(&space);
        term_universe_free(&universe);
        arena_free(&persistent);
        arena_free(&query);
    }
    puts("PASS: snapshot and structural rows answer exact queries with multiplicity");
}

int main(int argc, char **argv) {
    SymbolTable symbols;
    Arena persistent;
    Arena scratch_a;
    Arena scratch_b;
    Arena scratch_c;
    Arena scratch_d;
    Arena scratch_e;
    TermUniverse universe;
    Space left;
    Space right;

    init_test_symbols(&symbols);
    test_unregistered_head_lookup();
    if (argc == 2 && strcmp(argv[1], "--unregistered-head") == 0) {
        g_symbols = NULL;
        symbol_table_free(&symbols);
        puts("PASS: unregistered symbol lookup and stored wildcard");
        return 0;
    }
    test_snapshot_membership();
    test_runtime_symbol_membership();
    test_space_imported_prefix();
    test_space_equation_projection_tokens();
    test_space_program_projection_tokens();
    test_space_view_and_observers();
    test_space_alias_scoped_equations();
    test_space_theory_head_clocks_and_sealing();

    {
        Arena equation_persistent;
        Arena equation_scratch;
        TermUniverse equation_universe;
        Space equation_space;
        char name[64];

        arena_init(&equation_persistent);
        arena_init(&equation_scratch);
        term_universe_init(&equation_universe);
        term_universe_set_persistent_arena(&equation_universe,
                                           &equation_persistent);
        space_init_with_universe(&equation_space, &equation_universe);

        SymbolId source_head =
            symbol_intern_cstr(g_symbols, "equation-head-source");
        for (uint32_t i = 0; i < 255; i++) {
            snprintf(name, sizeof(name), "equation-head-filler-a-%u", i);
            (void)symbol_intern_cstr(g_symbols, name);
        }
        SymbolId colliding_head =
            symbol_intern_cstr(g_symbols, "equation-head-collision");
        for (uint32_t i = 0; i < 255; i++) {
            snprintf(name, sizeof(name), "equation-head-filler-b-%u", i);
            (void)symbol_intern_cstr(g_symbols, name);
        }
        SymbolId absent_colliding_head =
            symbol_intern_cstr(g_symbols, "equation-head-absent-collision");
        assert(colliding_head - source_head == 256);
        assert(absent_colliding_head - colliding_head == 256);

        Atom *source_lhs_elems[1] = {
            atom_symbol_id(&equation_scratch, source_head),
        };
        Atom *source_lhs = atom_expr(&equation_scratch, source_lhs_elems, 1);
        Atom *source_equation =
            atom_expr3(&equation_scratch,
                       atom_symbol_id(&equation_scratch,
                                      g_builtin_syms.equals),
                       source_lhs, atom_true(&equation_scratch));
        space_add(&equation_space, source_equation);
        assert(space_single_linear_equation(&equation_space, source_head) ==
               space_get_at64(&equation_space, 0));
        assert(space_equations_may_match_known_head(&equation_space,
                                                    source_head));
        assert(!space_equations_may_match_known_head(&equation_space,
                                                     colliding_head));
        assert(!space_equations_may_match_known_head(&equation_space,
                                                     absent_colliding_head));

        space_begin_secondary_index_deferral(&equation_space);
        Atom *second_source_equation =
            atom_expr3(&equation_scratch,
                       atom_symbol_id(&equation_scratch,
                                      g_builtin_syms.equals),
                       source_lhs, atom_false(&equation_scratch));
        space_add(&equation_space, second_source_equation);
        assert(space_single_linear_equation(&equation_space, source_head) ==
               NULL);
        space_end_secondary_index_deferral(&equation_space);
        assert(space_remove(&equation_space, second_source_equation));
        assert(space_single_linear_equation(&equation_space, source_head) ==
               space_get_at64(&equation_space, 0));

        Atom *wildcard_equation =
            atom_expr3(&equation_scratch,
                       atom_symbol_id(&equation_scratch,
                                      g_builtin_syms.equals),
                       atom_var_with_id(&equation_scratch, "wildcard", var_id_from_base(1)),
                       atom_true(&equation_scratch));
        space_add(&equation_space, wildcard_equation);
        assert(space_single_linear_equation(&equation_space, source_head) ==
               NULL);
        assert(space_remove(&equation_space, wildcard_equation));
        assert(space_single_linear_equation(&equation_space, source_head) ==
               space_get_at64(&equation_space, 0));

        SpaceEquationOccurrenceId cursor_id;
        Atom *callable_head = atom_expr2(
            &equation_scratch,
            atom_symbol(&equation_scratch, "equation-callable"),
            atom_symbol(&equation_scratch, "captured"));
        Atom *callable_lhs = atom_expr2(
            &equation_scratch, callable_head,
            atom_var_with_id(&equation_scratch, "input", var_id_from_base(2)));
        Atom *callable_equation = atom_expr3(
            &equation_scratch,
            atom_symbol_id(&equation_scratch, g_builtin_syms.equals),
            callable_lhs, atom_true(&equation_scratch));
        space_add(&equation_space, callable_equation);
        reset_test_counters();
        assert(space_single_linear_equation(&equation_space, source_head) ==
               space_get_at64(&equation_space, 0));
        assert(!space_equations_may_match_known_head(&equation_space,
                                                     colliding_head));
        reset_test_counters();
        SpaceEquationCursor structured_disjoint_cursor;
        assert(space_equation_cursor_init(
            &equation_space, source_head, &structured_disjoint_cursor));
        assert(space_equation_cursor_next(
                   &structured_disjoint_cursor, &cursor_id) ==
               SPACE_EQUATION_CURSOR_ITEM);
        assert(cursor_id.logical_index == 0u);
        assert(space_equation_cursor_next(
                   &structured_disjoint_cursor, &cursor_id) ==
               SPACE_EQUATION_CURSOR_END);
        assert(space_remove(&equation_space, callable_equation));

        Atom *colliding_lhs_elems[1] = {
            atom_symbol_id(&equation_scratch, colliding_head),
        };
        Atom *colliding_lhs =
            atom_expr(&equation_scratch, colliding_lhs_elems, 1);
        space_add(&equation_space,
                  atom_expr3(&equation_scratch,
                             atom_symbol_id(&equation_scratch,
                                            g_builtin_syms.equals),
                             colliding_lhs, atom_true(&equation_scratch)));
        assert(space_equations_may_match_known_head(&equation_space,
                                                    source_head));
        assert(space_equations_may_match_known_head(&equation_space,
                                                    colliding_head));
        assert(!space_equations_may_match_known_head(&equation_space,
                                                     absent_colliding_head));

        space_add(&equation_space, wildcard_equation);
        reset_test_counters();
        assert(space_single_linear_equation(&equation_space, source_head) ==
               NULL);
        assert(space_equations_may_match_known_head(&equation_space,
                                                    absent_colliding_head));

        Atom *second_source_after_wildcard =
            atom_expr3(&equation_scratch,
                       atom_symbol_id(&equation_scratch,
                                      g_builtin_syms.equals),
                       source_lhs, atom_false(&equation_scratch));
        space_add(&equation_space, second_source_after_wildcard);

        SpaceEquationCursor source_cursor;
        reset_test_counters();
        assert(space_equation_cursor_init(
            &equation_space, source_head, &source_cursor));
        assert(space_equation_cursor_next(&source_cursor, &cursor_id) ==
               SPACE_EQUATION_CURSOR_ITEM);
        assert(cursor_id.logical_index == 0u);
        assert(space_equation_cursor_next(&source_cursor, &cursor_id) ==
               SPACE_EQUATION_CURSOR_ITEM);
        assert(cursor_id.logical_index == 2u);
        assert(space_equation_cursor_next(&source_cursor, &cursor_id) ==
               SPACE_EQUATION_CURSOR_ITEM);
        assert(cursor_id.logical_index == 3u);
        assert(space_equation_cursor_next(&source_cursor, &cursor_id) ==
               SPACE_EQUATION_CURSOR_END);

        SpaceEquationCursor collision_cursor;
        assert(space_equation_cursor_init(
            &equation_space, colliding_head, &collision_cursor));
        assert(space_equation_cursor_next(&collision_cursor, &cursor_id) ==
               SPACE_EQUATION_CURSOR_ITEM);
        assert(cursor_id.logical_index == 1u);
        assert(space_equation_cursor_next(&collision_cursor, &cursor_id) ==
               SPACE_EQUATION_CURSOR_ITEM);
        assert(cursor_id.logical_index == 2u);
        assert(space_equation_cursor_next(&collision_cursor, &cursor_id) ==
               SPACE_EQUATION_CURSOR_END);

        SpaceEquationCursor invalidated_cursor;
        assert(space_equation_cursor_init(
            &equation_space, source_head, &invalidated_cursor));
        space_add(&equation_space,
                  atom_symbol(&equation_scratch, "cursor-mutation"));
        /* Appending preserves the captured prefix and its occurrence ceiling. */
        assert(space_equation_cursor_next(
                   &invalidated_cursor, &cursor_id) ==
               SPACE_EQUATION_CURSOR_ITEM);
        assert(cursor_id.logical_index == 0u);
        assert(space_remove(&equation_space,
                            atom_symbol(&equation_scratch, "cursor-mutation")));
        assert(space_equation_cursor_next(
                   &invalidated_cursor, &cursor_id) ==
               SPACE_EQUATION_CURSOR_INVALIDATED);

        Space overlay_cursor_space;
        space_init_overlay(&overlay_cursor_space, &equation_space);
        space_add(&overlay_cursor_space, source_equation);
        SpaceEquationCursor overlay_cursor;
        assert(space_equation_cursor_init(
            &overlay_cursor_space, source_head, &overlay_cursor));
        CettaIndex previous_index = 0u;
        uint32_t overlay_matches = 0u;
        SpaceEquationCursorStep overlay_step;
        while ((overlay_step = space_equation_cursor_next(
                    &overlay_cursor, &cursor_id)) ==
               SPACE_EQUATION_CURSOR_ITEM) {
            if (overlay_matches > 0u)
                assert(cursor_id.logical_index > previous_index);
            previous_index = cursor_id.logical_index;
            overlay_matches++;
        }
        assert(overlay_step == SPACE_EQUATION_CURSOR_END);
        assert(overlay_matches == 4u);
        assert(!space_has_graded_equations(&overlay_cursor_space));
        space_free(&overlay_cursor_space);

        /* Overlay grade presence follows visible physical rows, rather than
         * interpreting every transactional payload as a weighted program. */
        Space grade_base, grade_overlay, grade_nested;
        space_init_with_universe(&grade_base, &equation_universe);
        space_add(&grade_base, source_equation);
        space_init_overlay(&grade_overlay, &grade_base);
        assert(!space_has_graded_equations(&grade_base));
        assert(!space_has_graded_equations(&grade_overlay));
        Atom *grade_parts[] = {atom_symbol(&equation_scratch, "=w"),
            source_lhs, atom_true(&equation_scratch), atom_int(&equation_scratch, 2)};
        Atom *grade_row = atom_expr(&equation_scratch, grade_parts, 4u);
        Space rule_filter;
        space_init_with_universe(&rule_filter, &equation_universe);
        Atom *guard_parts[] = {atom_symbol(&equation_scratch, "admit"),
            atom_true(&equation_scratch)};
        Atom *guard = atom_expr(&equation_scratch, guard_parts, 2u);
        Atom *guarded_parts[] = {grade_parts[0], source_lhs, grade_parts[2],
            grade_parts[3], guard};
        Atom *where_parts[] = {atom_symbol(&equation_scratch, "where"), grade_parts[3]};
        Atom *where_row[] = {atom_symbol(&equation_scratch, "="), source_lhs,
            grade_parts[2], atom_expr(&equation_scratch, where_parts, 2u)};
        space_add(&rule_filter, source_equation);
        space_add(&rule_filter, grade_row);
        space_add(&rule_filter, atom_expr(&equation_scratch, guarded_parts, 5u));
        space_add(&rule_filter, atom_expr(&equation_scratch, where_row, 4u));
        Atom *data_parts[] = {atom_symbol(&equation_scratch, "NotARule"),
            source_lhs, grade_parts[2], grade_parts[3]};
        space_add(&rule_filter, atom_expr(&equation_scratch, data_parts, 4u));
        for (CettaIndex i = 0u; i < 4u; i++)
            assert(space_occurrence_may_be_rule(&rule_filter, i));
        assert(!space_occurrence_may_be_rule(&rule_filter, 4u));
        space_free(&rule_filter);
        space_add(&grade_overlay, grade_row);
        space_add(&grade_overlay, grade_row);
        assert(space_has_graded_equations(&grade_overlay));
        assert(!space_has_graded_equations(&grade_base));
        space_init_overlay(&grade_nested, &grade_overlay);
        assert(space_has_graded_equations(&grade_nested));
        SpaceReadToken grade_read = space_read_token(&grade_nested);
        assert(space_remove(&grade_nested, grade_row));
        assert(!space_read_token_is_current(grade_read));
        assert(space_has_graded_equations(&grade_nested));
        assert(space_remove(&grade_nested, grade_row));
        assert(!space_has_graded_equations(&grade_nested));
        assert(space_has_graded_equations(&grade_overlay));
        /* A later base append is outside the nested overlay's captured
         * prefix; a local append is visible and removal refreshes metadata. */
        space_add(&grade_overlay, grade_row);
        assert(!space_has_graded_equations(&grade_nested));
        space_add(&grade_nested, grade_row);
        assert(space_has_graded_equations(&grade_nested));
        assert(space_remove(&grade_nested, grade_row));
        assert(!space_has_graded_equations(&grade_nested));
        space_free(&grade_nested);
        space_free(&grade_overlay);
        space_free(&grade_base);

        Space occurrence_space;
        space_init_with_universe(&occurrence_space, &equation_universe);
        space_add(&occurrence_space, source_equation);
        space_add(&occurrence_space, source_equation);
        assert(space_length64(&occurrence_space) == 2);
        SpaceReadToken occurrence_read = space_read_token(&occurrence_space);
        uint64_t occurrence_instance =
            space_instance_id(&occurrence_space);
        assert(space_read_token_is_current(occurrence_read));
        assert(space_read_token_matches_live_space(
            occurrence_read, &occurrence_space));
        assert(!space_read_token_matches_live_space(
            occurrence_read, &equation_space));
        SpaceEquationOccurrence first_occurrence;
        SpaceEquationOccurrence second_occurrence;
        SpaceEquationOccurrenceId first_id = {
            .read = occurrence_read,
            .logical_index = 0,
        };
        SpaceEquationOccurrenceId second_id = {
            .read = occurrence_read,
            .logical_index = 1,
        };
        assert(space_equation_occurrence_resolve(first_id,
                                                 &first_occurrence));
        assert(space_equation_occurrence_resolve(second_id,
                                                 &second_occurrence));
        assert(first_occurrence.id.logical_index !=
               second_occurrence.id.logical_index);
        assert(atom_eq(first_occurrence.equation,
                       second_occurrence.equation));
        assert(atom_eq(first_occurrence.lhs, source_lhs));
        assert(first_occurrence.rhs->kind == ATOM_GROUNDED);
        assert(first_occurrence.rhs->ground.gkind == GV_BOOL);
        assert(first_occurrence.rhs->ground.bval);

        space_add(&occurrence_space,
                  atom_symbol(&equation_scratch, "not-an-equation"));
        assert(!space_read_token_is_current(occurrence_read));
        assert(!space_read_token_matches_live_space(
            occurrence_read, &occurrence_space));
        assert(space_equation_occurrence_resolve(first_id,
                                                 &first_occurrence));
        assert(atom_eq(first_occurrence.equation, source_equation));
        SpaceReadToken current_read = space_read_token(&occurrence_space);
        SpaceEquationOccurrenceId non_equation_id = {
            .read = current_read,
            .logical_index = 2,
        };
        assert(!space_equation_occurrence_resolve(non_equation_id,
                                                  &first_occurrence));
        SpaceEquationOccurrenceId out_of_range_id = {
            .read = current_read,
            .logical_index = 3,
        };
        assert(!space_equation_occurrence_resolve(out_of_range_id,
                                                  &first_occurrence));
        assert(space_remove(&occurrence_space, source_equation));
        assert(!space_equation_occurrence_resolve(first_id,
                                                  &first_occurrence));
        assert(first_occurrence.equation == NULL);
        space_free(&occurrence_space);
        space_init_with_universe(&occurrence_space, &equation_universe);
        assert(space_instance_id(&occurrence_space) != occurrence_instance);
        assert(!space_read_token_is_current(current_read));
        assert(!space_read_token_matches_live_space(
            current_read, &occurrence_space));
        space_free(&occurrence_space);

        {
            Space prepared_space;
            space_init_with_universe(&prepared_space, &equation_universe);
            SymbolId prepared_head =
                symbol_intern_cstr(g_symbols, "prepared-equation-head");
            SymbolId result_head =
                symbol_intern_cstr(g_symbols, "prepared-equation-result");
            Atom *x = atom_var_with_id(&equation_scratch, "x", var_id_from_base(7001u));
            Atom *y = atom_var_with_id(&equation_scratch, "y", var_id_from_base(7002u));
            Atom *lhs_elems[3] = {
                atom_symbol_id(&equation_scratch, prepared_head), x, y,
            };
            Atom *rhs_elems[4] = {
                atom_symbol_id(&equation_scratch, result_head), x, x, y,
            };
            Atom *prepared_equation = atom_expr3(
                &equation_scratch,
                atom_symbol_id(&equation_scratch, g_builtin_syms.equals),
                atom_expr(&equation_scratch, lhs_elems, 3u),
                atom_expr(&equation_scratch, rhs_elems, 4u));
            SpacePreparedEquation plan;
            assert(!space_prepare_single_equation(
                &prepared_space, prepared_head, CETTA_LANGUAGE_HE, &plan));
            space_add(&prepared_space, prepared_equation);

            assert(space_prepare_single_equation(
                &prepared_space, prepared_head, CETTA_LANGUAGE_HE, &plan));
            assert(plan.arity == 2u);
            assert(cetta_gslt_prepared_equation_plan_admitted(
                plan.evidence));
            SpacePreparedEquation repeated_plan;
            assert(space_prepare_single_equation(
                &prepared_space, prepared_head, CETTA_LANGUAGE_HE, &repeated_plan));
            assert(repeated_plan.equation == plan.equation);
            assert(repeated_plan.occurrence.read.instance_id ==
                   plan.occurrence.read.instance_id);
            assert(repeated_plan.occurrence.read.revision ==
                   plan.occurrence.read.revision);
            assert(repeated_plan.evidence == plan.evidence);

            /* Aliased arguments and a register used twice on the RHS retain
             * one immutable value identity; no ownership is duplicated. */
            Atom *shared = atom_int(&equation_scratch, 73);
            Atom *call_elems[3] = {
                atom_symbol_id(&equation_scratch, prepared_head),
                shared, shared,
            };
            Atom *instantiated =
                space_prepared_equation_instantiate_ground(
                    &plan,
                    atom_expr(&equation_scratch, call_elems, 3u),
                    &equation_scratch);
            assert(instantiated && instantiated->kind == ATOM_EXPR);
            assert(instantiated->expr.len == 4u);
            assert(instantiated->expr.elems[1] == shared);
            assert(instantiated->expr.elems[2] == shared);
            assert(instantiated->expr.elems[3] == shared);

            /* A non-ground call stays on the general matcher path. */
            Atom *variable_call_elems[3] = {
                atom_symbol_id(&equation_scratch, prepared_head),
                atom_var_with_id(&equation_scratch, "query", var_id_from_base(8001u)),
                shared,
            };
            assert(!space_prepared_equation_instantiate_ground(
                &plan,
                atom_expr(&equation_scratch, variable_call_elems, 3u),
                &equation_scratch));

            /* HE sees the declaration at every arity. PeTTa only asks about
             * the two-input call, even when it shares the same Space. */
            Atom *unary_type = atom_expr3(
                &equation_scratch,
                atom_symbol_id(&equation_scratch, g_builtin_syms.arrow),
                atom_symbol(&equation_scratch, "Number"),
                atom_symbol(&equation_scratch, "Number"));
            Atom *declaration = atom_expr3(
                &equation_scratch,
                atom_symbol_id(&equation_scratch, g_builtin_syms.colon),
                atom_symbol_id(&equation_scratch, prepared_head), unary_type);
            space_add(&prepared_space, declaration);
            assert(!space_prepare_single_equation(
                &prepared_space, prepared_head, CETTA_LANGUAGE_HE, &repeated_plan));
            assert(space_prepare_single_equation(
                &prepared_space, prepared_head, CETTA_LANGUAGE_PETTA, &repeated_plan));
            assert(!space_prepare_single_equation(
                &prepared_space, prepared_head, CETTA_LANGUAGE_HE, &repeated_plan));
            assert(space_remove(&prepared_space, declaration));
            assert(space_prepare_single_equation(
                &prepared_space, prepared_head, CETTA_LANGUAGE_HE, &plan));

            /* The read token is part of admission: adding a second equation
             * invalidates the compiled singleton before its next use. */
            Atom *second_equation = atom_expr3(
                &equation_scratch,
                atom_symbol_id(&equation_scratch, g_builtin_syms.equals),
                atom_expr(&equation_scratch, lhs_elems, 3u),
                atom_false(&equation_scratch));
            space_add(&prepared_space, second_equation);
            assert(!space_prepared_equation_instantiate_ground(
                &plan,
                atom_expr(&equation_scratch, call_elems, 3u),
                &equation_scratch));
            assert(!space_prepare_single_equation(
                &prepared_space, prepared_head, CETTA_LANGUAGE_HE, &plan));
            space_free(&prepared_space);
            space_init_with_universe(
                &prepared_space, &equation_universe);
            assert(!space_prepare_single_equation(
                &prepared_space, prepared_head, CETTA_LANGUAGE_HE, &plan));
            space_free(&prepared_space);
        }

        {
            /* The generated register instruction uses simultaneous slot
             * assignment: aliases in the call and repeated RHS register use
             * cannot observe an already-overwritten accumulator. */
            Space register_space;
            space_init_with_universe(&register_space, &equation_universe);
            SymbolId loop_head =
                symbol_intern_cstr(g_symbols, "prepared-register-loop");
            Atom *n = atom_var_with_id(&equation_scratch, "n", var_id_from_base(7101u));
            Atom *a = atom_var_with_id(&equation_scratch, "a", var_id_from_base(7102u));
            Atom *b = atom_var_with_id(&equation_scratch, "b", var_id_from_base(7103u));
            Atom *zero = atom_int(&equation_scratch, 0);
            Atom *one = atom_int(&equation_scratch, 1);
            Atom *guard_elems[3] = {
                atom_symbol_id(&equation_scratch, g_builtin_syms.op_eq),
                n, zero,
            };
            Atom *minus_elems[3] = {
                atom_symbol_id(&equation_scratch, g_builtin_syms.op_minus),
                n, one,
            };
            Atom *plus_elems[3] = {
                atom_symbol_id(&equation_scratch, g_builtin_syms.op_plus),
                a, b,
            };
            Atom *tail_elems[4] = {
                atom_symbol_id(&equation_scratch, loop_head),
                atom_expr(&equation_scratch, minus_elems, 3u),
                b,
                atom_expr(&equation_scratch, plus_elems, 3u),
            };
            Atom *body_elems[4] = {
                atom_symbol_id(&equation_scratch, g_builtin_syms.if_text),
                atom_expr(&equation_scratch, guard_elems, 3u),
                a,
                atom_expr(&equation_scratch, tail_elems, 4u),
            };
            Atom *lhs_elems[4] = {
                atom_symbol_id(&equation_scratch, loop_head), n, a, b,
            };
            Atom *equation = atom_expr3(
                &equation_scratch,
                atom_symbol_id(&equation_scratch, g_builtin_syms.equals),
                atom_expr(&equation_scratch, lhs_elems, 4u),
                atom_expr(&equation_scratch, body_elems, 4u));
            space_add(&register_space, equation);

            SpacePreparedEquation plan;
            assert(space_prepare_single_equation(
                &register_space, loop_head, CETTA_LANGUAGE_HE, &plan));
            uint32_t runtime_evidence =
                plan.evidence | CETTA_GSLT_EVIDENCE_GROUND_CALL;
            assert(cetta_gslt_prepared_register_step_admitted(
                runtime_evidence));

            Atom *call_elems[4] = {
                atom_symbol_id(&equation_scratch, loop_head),
                atom_int(&equation_scratch, 10), zero, one,
            };
            Atom *result = NULL;
            assert(space_prepared_equation_run_register_loop(
                       &plan,
                       atom_expr(&equation_scratch, call_elems, 4u),
                       &equation_scratch, 64u, &result) ==
                   SPACE_PREPARED_REGISTER_VALUE);
            assert(result && result->kind == ATOM_GROUNDED &&
                   result->ground.gkind == GV_INT &&
                   result->ground.ival == 55);

            Atom *shared = atom_int(&equation_scratch, 7);
            Atom *alias_elems[4] = {
                atom_symbol_id(&equation_scratch, loop_head),
                one, shared, shared,
            };
            result = NULL;
            assert(space_prepared_equation_run_register_loop(
                       &plan,
                       atom_expr(&equation_scratch, alias_elems, 4u),
                       &equation_scratch, 8u, &result) ==
                   SPACE_PREPARED_REGISTER_VALUE);
            assert(result && result->kind == ATOM_GROUNDED &&
                   result->ground.gkind == GV_INT &&
                   result->ground.ival == 7);

            Atom *open_elems[4] = {
                atom_symbol_id(&equation_scratch, loop_head),
                atom_symbol(&equation_scratch, "not-an-integer"),
                zero, one,
            };
            result = NULL;
            assert(space_prepared_equation_run_register_loop(
                       &plan,
                       atom_expr(&equation_scratch, open_elems, 4u),
                       &equation_scratch, 8u, &result) ==
                   SPACE_PREPARED_REGISTER_NOT_APPLICABLE);

            result = NULL;
            assert(space_prepared_equation_run_register_loop(
                       &plan,
                       atom_expr(&equation_scratch, call_elems, 4u),
                       &equation_scratch, 1u, &result) ==
                   SPACE_PREPARED_REGISTER_TAIL_CALL);
            assert(result && result->kind == ATOM_EXPR &&
                   result->expr.len == 4u);
            space_add(&register_space, atom_expr3(
                &equation_scratch,
                atom_symbol_id(&equation_scratch, g_builtin_syms.equals),
                atom_expr(&equation_scratch, lhs_elems, 4u),
                atom_false(&equation_scratch)));
            Atom *stale_result = NULL;
            assert(space_prepared_equation_run_register_loop(
                       &plan, result, &equation_scratch, 8u,
                       &stale_result) ==
                   SPACE_PREPARED_REGISTER_NOT_APPLICABLE);
            assert(stale_result == NULL);
            space_free(&register_space);
        }

        {
            /* A generated pure-register program with two recursive calls is
             * evaluated by explicit machine frames, not the native C stack. */
            Space recursive_space;
            space_init_with_universe(&recursive_space, &equation_universe);
            SymbolId recursive_head =
                symbol_intern_cstr(g_symbols, "prepared-register-recursive-fib");
            Atom *n = atom_var_with_id(
                &equation_scratch, "recursive-n", var_id_from_base(7201u));
            Atom *zero = atom_int(&equation_scratch, 0);
            Atom *one = atom_int(&equation_scratch, 1);
            Atom *two = atom_int(&equation_scratch, 2);
            Atom *guard_elems[3] = {
                atom_symbol_id(&equation_scratch, g_builtin_syms.op_lt),
                n, two,
            };
            Atom *minus_one_elems[3] = {
                atom_symbol_id(&equation_scratch, g_builtin_syms.op_minus),
                n, one,
            };
            Atom *minus_two_elems[3] = {
                atom_symbol_id(&equation_scratch, g_builtin_syms.op_minus),
                n, two,
            };
            Atom *left_call_elems[2] = {
                atom_symbol_id(&equation_scratch, recursive_head),
                atom_expr(&equation_scratch, minus_one_elems, 3u),
            };
            Atom *right_call_elems[2] = {
                atom_symbol_id(&equation_scratch, recursive_head),
                atom_expr(&equation_scratch, minus_two_elems, 3u),
            };
            Atom *sum_elems[3] = {
                atom_symbol_id(&equation_scratch, g_builtin_syms.op_plus),
                atom_expr(&equation_scratch, left_call_elems, 2u),
                atom_expr(&equation_scratch, right_call_elems, 2u),
            };
            Atom *body_elems[4] = {
                atom_symbol_id(&equation_scratch, g_builtin_syms.if_text),
                atom_expr(&equation_scratch, guard_elems, 3u),
                n,
                atom_expr(&equation_scratch, sum_elems, 3u),
            };
            Atom *lhs_elems[2] = {
                atom_symbol_id(&equation_scratch, recursive_head), n,
            };
            Atom *equation = atom_expr3(
                &equation_scratch,
                atom_symbol_id(&equation_scratch, g_builtin_syms.equals),
                atom_expr(&equation_scratch, lhs_elems, 2u),
                atom_expr(&equation_scratch, body_elems, 4u));
            space_add(&recursive_space, equation);

            SpacePreparedEquation plan;
            assert(space_prepare_single_equation(
                &recursive_space, recursive_head, CETTA_LANGUAGE_HE, &plan));
            assert(cetta_gslt_prepared_register_recursion_admitted(
                plan.evidence | CETTA_GSLT_EVIDENCE_GROUND_CALL));

            Atom *call_elems[2] = {
                atom_symbol_id(&equation_scratch, recursive_head),
                atom_int(&equation_scratch, 10),
            };
            Atom *call = atom_expr(
                &equation_scratch, call_elems, 2u);
            Atom *result = NULL;
#if CETTA_BUILD_WITH_GMP
            assert(space_prepared_equation_run_register_recursion(
                       &plan, call, &equation_scratch, 512u, &result) ==
                   SPACE_PREPARED_REGISTER_VALUE);
            assert(result && result->kind == ATOM_GROUNDED &&
                   result->ground.gkind == GV_INT &&
                   result->ground.ival == 55);
#else
            /* This exact-register specialization uses GMP cells. A portable
             * build declines it so callers retain ordinary evaluation; it
             * must not publish a value or error on behalf of that fallback. */
            assert(space_prepared_equation_run_register_recursion(
                       &plan, call, &equation_scratch, 512u, &result) ==
                   SPACE_PREPARED_REGISTER_NOT_APPLICABLE);
            assert(result == NULL);
#endif

            Atom *noninteger_elems[2] = {
                atom_symbol_id(&equation_scratch, recursive_head),
                atom_symbol(&equation_scratch, "not-an-integer"),
            };
            result = NULL;
            assert(space_prepared_equation_run_register_recursion(
                       &plan,
                       atom_expr(&equation_scratch, noninteger_elems, 2u),
                       &equation_scratch, 512u, &result) ==
                   SPACE_PREPARED_REGISTER_NOT_APPLICABLE);
            assert(result == NULL);

            result = NULL;
            assert(space_prepared_equation_run_register_recursion(
                       &plan, call, &equation_scratch, 1u, &result) ==
                   SPACE_PREPARED_REGISTER_NOT_APPLICABLE);
            assert(result == NULL);

            space_add(&recursive_space, atom_expr3(
                &equation_scratch,
                atom_symbol_id(&equation_scratch, g_builtin_syms.equals),
                atom_expr(&equation_scratch, lhs_elems, 2u), zero));
            result = NULL;
            assert(space_prepared_equation_run_register_recursion(
                       &plan, call, &equation_scratch, 512u, &result) ==
                   SPACE_PREPARED_REGISTER_NOT_APPLICABLE);
            assert(result == NULL);
            space_free(&recursive_space);
        }

        {
            /* An existential RHS variable is not a positional register and
             * must never be captured by the direct continuation. */
            Space existential_space;
            space_init_with_universe(&existential_space,
                                     &equation_universe);
            SymbolId head =
                symbol_intern_cstr(g_symbols, "prepared-existential-head");
            Atom *lhs_var =
                atom_var_with_id(&equation_scratch, "lhs", var_id_from_base(9001u));
            Atom *rhs_var =
                atom_var_with_id(&equation_scratch, "rhs", var_id_from_base(9002u));
            Atom *lhs_elems[2] = {
                atom_symbol_id(&equation_scratch, head), lhs_var,
            };
            space_add(
                &existential_space,
                atom_expr3(
                    &equation_scratch,
                    atom_symbol_id(&equation_scratch,
                                   g_builtin_syms.equals),
                    atom_expr(&equation_scratch, lhs_elems, 2u), rhs_var));
            SpacePreparedEquation rejected;
            assert(!space_prepare_single_equation(
                &existential_space, head, CETTA_LANGUAGE_HE, &rejected));
            space_free(&existential_space);
        }

        {
            /* User-defined relational effects are the least fixed point over
             * equation dependencies, not merely a scan for builtin heads in
             * the outer template. */
            Space effect_space;
            space_init_with_universe(&effect_space, &equation_universe);
            SymbolId leaf =
                symbol_intern_cstr(g_symbols, "effect-lfp-leaf");
            SymbolId middle =
                symbol_intern_cstr(g_symbols, "effect-lfp-middle");
            SymbolId root =
                symbol_intern_cstr(g_symbols, "effect-lfp-root");
            SymbolId pure_left =
                symbol_intern_cstr(g_symbols, "effect-lfp-pure-left");
            SymbolId pure_right =
                symbol_intern_cstr(g_symbols, "effect-lfp-pure-right");
            SymbolId higher =
                symbol_intern_cstr(g_symbols, "effect-lfp-higher");
            SymbolId mutable_leaf =
                symbol_intern_cstr(g_symbols, "effect-lfp-mutable-leaf");
            SymbolId mutable_root =
                symbol_intern_cstr(g_symbols, "effect-lfp-mutable-root");
            SymbolId opaque_quote =
                symbol_intern_cstr(g_symbols, "effect-lfp-opaque-quote");
            SymbolId opaque_colon =
                symbol_intern_cstr(g_symbols, "effect-lfp-opaque-colon");
            SymbolId opaque_arrow =
                symbol_intern_cstr(g_symbols, "effect-lfp-opaque-arrow");
            SymbolId inert =
                symbol_intern_cstr(g_symbols, "effect-lfp-inert-value");
            Atom *x = atom_var_with_id(
                &equation_scratch, "effect-x", var_id_from_base(9101u));
            Atom *function = atom_var_with_id(
                &equation_scratch, "effect-function", var_id_from_base(9102u));

#define EFFECT_CALL1(head_id, argument) \
    atom_expr2(&equation_scratch, \
               atom_symbol_id(&equation_scratch, (head_id)), (argument))
#define EFFECT_EQUATION1(head_id, argument, body) \
    atom_expr3(&equation_scratch, \
               atom_symbol_id(&equation_scratch, g_builtin_syms.equals), \
               EFFECT_CALL1((head_id), (argument)), (body))

            Atom *match_body_elems[4] = {
                atom_symbol_id(&equation_scratch, g_builtin_syms.match),
                atom_symbol_id(&equation_scratch, g_builtin_syms.self),
                x,
                x,
            };
            Atom *match_body = atom_expr(
                &equation_scratch, match_body_elems, 4u);
            space_add(&effect_space,
                      EFFECT_EQUATION1(leaf, x, match_body));
            space_add(&effect_space,
                      EFFECT_EQUATION1(middle, x,
                                       EFFECT_CALL1(leaf, x)));
            space_add(&effect_space,
                      EFFECT_EQUATION1(root, x,
                                       EFFECT_CALL1(middle, x)));
            assert(space_query_effect_for_head(
                       &effect_space, leaf, CETTA_RULE_SYNTAX_ORDINARY, NULL) ==
                   CETTA_GSLT_QUERY_EFFECT_RELATIONAL_QUERY);
            assert(space_query_effect_for_head(
                       &effect_space, middle, CETTA_RULE_SYNTAX_ORDINARY, NULL) ==
                   CETTA_GSLT_QUERY_EFFECT_RELATIONAL_QUERY);
            assert(space_query_effect_for_head(
                       &effect_space, root, CETTA_RULE_SYNTAX_ORDINARY, NULL) ==
                   CETTA_GSLT_QUERY_EFFECT_RELATIONAL_QUERY);

            /* These heads construct syntax/data.  Expression-shaped children
             * are not evaluation positions, even when they would be
             * effectful if evaluated directly. */
            space_add(&effect_space,
                      EFFECT_EQUATION1(
                          opaque_quote, x,
                          EFFECT_CALL1(g_builtin_syms.quote, match_body)));
            Atom *colon_body = atom_expr3(
                &equation_scratch,
                atom_symbol_id(&equation_scratch, g_builtin_syms.colon),
                x, match_body);
            space_add(&effect_space,
                      EFFECT_EQUATION1(opaque_colon, x, colon_body));
            Atom *arrow_body = atom_expr3(
                &equation_scratch,
                atom_symbol_id(&equation_scratch, g_builtin_syms.arrow),
                x, match_body);
            space_add(&effect_space,
                      EFFECT_EQUATION1(opaque_arrow, x, arrow_body));
            assert(space_query_effect_for_head(
                       &effect_space, opaque_quote, CETTA_RULE_SYNTAX_ORDINARY, NULL) ==
                   CETTA_GSLT_QUERY_EFFECT_PURE);
            assert(space_query_effect_for_head(
                       &effect_space, opaque_colon, CETTA_RULE_SYNTAX_ORDINARY, NULL) ==
                   CETTA_GSLT_QUERY_EFFECT_PURE);
            assert(space_query_effect_for_head(
                       &effect_space, opaque_arrow, CETTA_RULE_SYNTAX_ORDINARY, NULL) ==
                   CETTA_GSLT_QUERY_EFFECT_PURE);

            /* A recursive component with no relational seed remains the
             * least element rather than becoming effectful merely for being
             * recursive. */
            space_add(&effect_space,
                      EFFECT_EQUATION1(pure_left, x,
                                       EFFECT_CALL1(pure_right, x)));
            space_add(&effect_space,
                      EFFECT_EQUATION1(pure_right, x,
                                       EFFECT_CALL1(pure_left, x)));
            assert(space_query_effect_for_head(
                       &effect_space, pure_left, CETTA_RULE_SYNTAX_ORDINARY, NULL) ==
                   CETTA_GSLT_QUERY_EFFECT_PURE);
            assert(space_query_effect_for_head(
                       &effect_space, pure_right, CETTA_RULE_SYNTAX_ORDINARY, NULL) ==
                   CETTA_GSLT_QUERY_EFFECT_PURE);

            /* Variable/higher-order heads fail closed. */
            Atom *higher_body_elems[2] = {function, x};
            Atom *higher_body = atom_expr(
                &equation_scratch, higher_body_elems, 2u);
            space_add(&effect_space,
                      EFFECT_EQUATION1(higher, function, higher_body));
            assert(space_query_effect_for_head(
                       &effect_space, higher, CETTA_RULE_SYNTAX_ORDINARY, NULL) ==
                   CETTA_GSLT_QUERY_EFFECT_UNCERTAIN_HEAD);

            /* A symbol with no equation is inert at this exact revision. */
            assert(space_query_effect_for_head(
                       &effect_space, inert, CETTA_RULE_SYNTAX_ORDINARY, NULL) ==
                   CETTA_GSLT_QUERY_EFFECT_INERT_SYMBOL);

            /* Mutation must invalidate the transitive cached answer. */
            space_add(&effect_space,
                      EFFECT_EQUATION1(mutable_leaf, x,
                                       EFFECT_CALL1(inert, x)));
            space_add(&effect_space,
                      EFFECT_EQUATION1(mutable_root, x,
                                       EFFECT_CALL1(mutable_leaf, x)));
            assert(space_query_effect_for_head(
                       &effect_space, mutable_root, CETTA_RULE_SYNTAX_ORDINARY, NULL) ==
                   CETTA_GSLT_QUERY_EFFECT_PURE);
            space_add(&effect_space,
                      EFFECT_EQUATION1(mutable_leaf, x, match_body));
            assert(space_query_effect_for_head(
                       &effect_space, mutable_root, CETTA_RULE_SYNTAX_ORDINARY, NULL) ==
                   CETTA_GSLT_QUERY_EFFECT_RELATIONAL_QUERY);

            /* A generated program commonly has hundreds of relation heads.
             * Retain every revision-pinned result beyond the old fixed memo
             * size, then prove that a later mutation invalidates the full
             * scalable table rather than reviving a stale pure judgment. */
            enum { EFFECT_STRESS_HEADS = 257 };
            SymbolId stress_heads[EFFECT_STRESS_HEADS];
            for (size_t index = 0u;
                 index < EFFECT_STRESS_HEADS; index++) {
                char name[48];
                int written = snprintf(
                    name, sizeof(name), "effect-cache-stress-%zu", index);
                assert(written > 0 && (size_t)written < sizeof(name));
                stress_heads[index] = symbol_intern_cstr(g_symbols, name);
                space_add(
                    &effect_space,
                    EFFECT_EQUATION1(
                        stress_heads[index], x,
                        EFFECT_CALL1(inert, x)));
            }
            for (size_t index = 0u;
                 index < EFFECT_STRESS_HEADS; index++) {
                assert(space_query_effect_for_head(
                           &effect_space, stress_heads[index], CETTA_RULE_SYNTAX_ORDINARY, NULL) ==
                       CETTA_GSLT_QUERY_EFFECT_PURE);
            }
            space_add(
                &effect_space,
                EFFECT_EQUATION1(stress_heads[128u], x, match_body));
            assert(space_query_effect_for_head(
                       &effect_space, stress_heads[0u], CETTA_RULE_SYNTAX_ORDINARY, NULL) ==
                   CETTA_GSLT_QUERY_EFFECT_PURE);
            assert(space_query_effect_for_head(
                       &effect_space, stress_heads[128u], CETTA_RULE_SYNTAX_ORDINARY, NULL) ==
                   CETTA_GSLT_QUERY_EFFECT_RELATIONAL_QUERY);
            assert(space_query_effect_for_head(
                       &effect_space,
                       stress_heads[EFFECT_STRESS_HEADS - 1u], CETTA_RULE_SYNTAX_ORDINARY, NULL) ==
                   CETTA_GSLT_QUERY_EFFECT_PURE);

            /* The same heads and revision can be read under different rule
             * forms. A write reachable only through an imported directional
             * definition must stay visible through both a caller and an alias. */
            Space effects_module;
            space_init_with_universe(&effects_module, &equation_universe);
            assert(space_add_dependency(&effect_space, &effects_module));
            SymbolId target = symbol_intern_cstr(g_symbols, "profile-effect-target");
            SymbolId alias = symbol_intern_cstr(g_symbols, "profile-effect-alias");
            SymbolId caller = symbol_intern_cstr(g_symbols, "profile-effect-caller");
            Atom *write = atom_expr3(
                &equation_scratch,
                atom_symbol_id(&equation_scratch, g_builtin_syms.add_atom),
                atom_symbol_id(&equation_scratch, g_builtin_syms.self), x);
            Atom *directed = atom_expr3(
                &equation_scratch,
                atom_symbol_id(&equation_scratch, g_builtin_syms.equals_percent),
                EFFECT_CALL1(target, x), write);
            Atom *equated = atom_expr3(
                &equation_scratch,
                atom_symbol_id(&equation_scratch, g_builtin_syms.equals_e),
                atom_symbol_id(&equation_scratch, alias),
                atom_symbol_id(&equation_scratch, target));
            unsigned extended = CETTA_RULE_SYNTAX_FORMS | CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS;
            space_add(&effect_space, EFFECT_EQUATION1(caller, x, EFFECT_CALL1(alias, x)));
            assert(space_query_effect_for_head(&effect_space, caller, extended, NULL) ==
                   CETTA_GSLT_QUERY_EFFECT_PURE);
            space_add(&effects_module, directed);
            space_add(&effects_module, equated);
            bool defined = false;
            assert(space_query_effect_for_head(&effect_space, target, extended, &defined) ==
                   CETTA_GSLT_QUERY_EFFECT_WORLD_WRITE && defined);
            assert(space_query_effect_for_head(&effect_space, alias, extended, &defined) ==
                   CETTA_GSLT_QUERY_EFFECT_WORLD_WRITE && defined);
            assert(space_query_effect_for_head(&effect_space, caller, extended, &defined) ==
                   CETTA_GSLT_QUERY_EFFECT_WORLD_WRITE && defined);
            assert(space_query_effect_for_head(
                      &effect_space, alias, CETTA_RULE_SYNTAX_ORDINARY, &defined) ==
                   CETTA_GSLT_QUERY_EFFECT_INERT_SYMBOL && !defined);
            assert(space_query_effect_for_head(
                      &effect_space, caller, CETTA_RULE_SYNTAX_ORDINARY, &defined) ==
                   CETTA_GSLT_QUERY_EFFECT_PURE && defined);
            assert(space_query_effect_for_head(&effect_space, caller, extended, NULL) ==
                   CETTA_GSLT_QUERY_EFFECT_WORLD_WRITE);
            assert(space_remove(&effects_module, directed));
            assert(space_query_effect_for_head(&effect_space, caller, extended, NULL) ==
                   CETTA_GSLT_QUERY_EFFECT_PURE);

#undef EFFECT_EQUATION1
#undef EFFECT_CALL1
            space_free(&effect_space);
            space_free(&effects_module);
        }

        /* Removing the final exact equation must remove its head from the
         * rebuilt presence index.  A wildcard remains conservative until it
         * too is removed. */
        assert(space_remove(&equation_space, source_equation));
        assert(space_remove(&equation_space,
                            second_source_after_wildcard));
        assert(space_equations_may_match_known_head(&equation_space,
                                                    source_head));
        assert(space_remove(&equation_space, wildcard_equation));
        assert(!space_equations_may_match_known_head(&equation_space,
                                                     source_head));
        assert(space_equations_may_match_known_head(&equation_space,
                                                    colliding_head));

        space_free(&equation_space);
        term_universe_free(&equation_universe);
        arena_free(&equation_scratch);
        arena_free(&equation_persistent);
    }

    arena_init(&persistent);
    arena_init(&scratch_a);
    arena_init(&scratch_b);
    arena_init(&scratch_c);
    arena_init(&scratch_d);
    arena_init(&scratch_e);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    space_init_with_universe(&left, &universe);
    space_init_with_universe(&right, &universe);

    SymbolId pair_sym = symbol_intern_cstr(g_symbols, "pair");
    SymbolId box_sym = symbol_intern_cstr(g_symbols, "box");

    {
        Arena exact_persistent;
        Arena exact_scratch_a;
        Arena exact_scratch_b;
        Arena exact_scratch_c;
        TermUniverse exact_universe;
        Space exact_match_space;
        SymbolId relation =
            symbol_intern_cstr(g_symbols, "exact-match-existence");

        arena_init(&exact_persistent);
        arena_init(&exact_scratch_a);
        arena_init(&exact_scratch_b);
        arena_init(&exact_scratch_c);
        term_universe_init(&exact_universe);
        term_universe_set_persistent_arena(
            &exact_universe, &exact_persistent);
        Atom *present = atom_expr2(
            &exact_scratch_a,
            atom_symbol_id(&exact_scratch_a, relation),
            atom_symbol(&exact_scratch_a, "present"));
        Atom *missing = atom_expr2(
            &exact_scratch_b,
            atom_symbol_id(&exact_scratch_b, relation),
            atom_symbol(&exact_scratch_b, "missing"));
        Atom *open = atom_expr2(
            &exact_scratch_c,
            atom_symbol_id(&exact_scratch_c, relation),
            atom_var_with_id(&exact_scratch_c, "x", var_id_from_base(991u)));
        bool applicable = false;

        space_init_with_universe(&exact_match_space, &exact_universe);
        space_add(&exact_match_space, present);
        assert(space_match_exists_ground_exact(
            &exact_match_space, present, &applicable));
        assert(applicable);
        assert(!space_match_exists_ground_exact(
            &exact_match_space, missing, &applicable));
        assert(applicable);

        /* A stored-side variable makes ground match existence broader than
           structural membership, so the exact fragment must decline. */
        space_add(&exact_match_space, open);
        applicable = true;
        assert(!space_match_exists_ground_exact(
            &exact_match_space, missing, &applicable));
        assert(!applicable);
        applicable = true;
        assert(!space_match_exists_ground_exact(
            &exact_match_space, open, &applicable));
        assert(!applicable);
        space_free(&exact_match_space);
        term_universe_free(&exact_universe);
        arena_free(&exact_scratch_c);
        arena_free(&exact_scratch_b);
        arena_free(&exact_scratch_a);
        arena_free(&exact_persistent);
    }

    {
        Arena alpha_persistent;
        Arena alpha_scratch_a;
        Arena alpha_scratch_b;
        Arena alpha_scratch_c;
        TermUniverse alpha_universe;
        Space alpha_space;
        SymbolId rel_sym = symbol_intern_cstr(g_symbols, "alpha-key-rel");

        arena_init(&alpha_persistent);
        arena_init(&alpha_scratch_a);
        arena_init(&alpha_scratch_b);
        arena_init(&alpha_scratch_c);
        term_universe_init(&alpha_universe);
        term_universe_set_persistent_arena(&alpha_universe,
                                           &alpha_persistent);
        Atom *stored_elems[4] = {
            atom_symbol_id(&alpha_scratch_a, rel_sym),
            atom_var_with_id(&alpha_scratch_a, "x", var_id_from_base(101u)),
            atom_var_with_id(&alpha_scratch_a, "y", var_id_from_base(102u)),
            atom_var_with_id(&alpha_scratch_a, "x", var_id_from_base(101u)),
        };
        Atom *variant_elems[4] = {
            atom_symbol_id(&alpha_scratch_b, rel_sym),
            atom_var_with_id(&alpha_scratch_b, "a",
                             var_epoch_id(var_id_from_base(201u), (CettaFrameIdentity){17u})),
            atom_var_with_id(&alpha_scratch_b, "b",
                             var_epoch_id(var_id_from_base(202u), (CettaFrameIdentity){17u})),
            atom_var_with_id(&alpha_scratch_b, "a",
                             var_epoch_id(var_id_from_base(201u), (CettaFrameIdentity){17u})),
        };
        Atom *different_partition_elems[4] = {
            atom_symbol_id(&alpha_scratch_c, rel_sym),
            atom_var_with_id(&alpha_scratch_c, "a",
                             var_epoch_id(var_id_from_base(301u), (CettaFrameIdentity){29u})),
            atom_var_with_id(&alpha_scratch_c, "b",
                             var_epoch_id(var_id_from_base(302u), (CettaFrameIdentity){29u})),
            atom_var_with_id(&alpha_scratch_c, "b",
                             var_epoch_id(var_id_from_base(302u), (CettaFrameIdentity){29u})),
        };
        Atom *stored = atom_expr(&alpha_scratch_a, stored_elems, 4u);
        Atom *variant = atom_expr(&alpha_scratch_b, variant_elems, 4u);
        Atom *different_partition =
            atom_expr(&alpha_scratch_c, different_partition_elems, 4u);
        bool applicable = false;

        space_init_with_universe(&alpha_space, &alpha_universe);
        space_add(&alpha_space, stored);
        assert(space_contains_canonical(&alpha_space, variant, &applicable));
        assert(applicable);
        assert(!space_contains_canonical(&alpha_space, different_partition,
                                         &applicable));
        assert(applicable);
        assert(!alpha_space.native.id_present_dirty);
        space_begin_secondary_index_deferral(&alpha_space);
        assert(!alpha_space.native.id_present_dirty);
        space_add(&alpha_space, different_partition);
        assert(space_contains_canonical(&alpha_space, different_partition,
                                        &applicable));
        assert(applicable);
        space_end_secondary_index_deferral(&alpha_space);
        assert(space_remove(&alpha_space, variant));
        assert(!space_contains_canonical(&alpha_space, stored, &applicable));
        assert(applicable);
        assert(space_contains_canonical(&alpha_space, different_partition,
                                        &applicable));
        assert(applicable);

        Space alpha_overlay;
        space_init_overlay(&alpha_overlay, &alpha_space);
        assert(space_contains_canonical(&alpha_overlay,
                                        different_partition, &applicable));
        assert(applicable);
        assert(space_remove(&alpha_overlay, different_partition));
        assert(!space_contains_canonical(&alpha_overlay,
                                         different_partition, &applicable));
        assert(applicable);
        assert(space_contains_canonical(&alpha_space,
                                        different_partition, &applicable));
        space_add(&alpha_overlay, different_partition);
        assert(space_contains_canonical(&alpha_overlay,
                                        different_partition, &applicable));
        space_free(&alpha_overlay);

        /* A hidden base atom creates a gap between overlay-logical and base-raw
         * indices.  Unique-alpha removal must retain which index domain the
         * match came from; otherwise raw index 1 is reinterpreted as visible
         * index 1 and the following atom is removed instead. */
        Space alpha_hole_base;
        Space alpha_hole_overlay;
        Atom *hole = atom_symbol(
            &alpha_scratch_a, "alpha-overlay-hidden-prefix");
        space_init_with_universe(&alpha_hole_base, &alpha_universe);
        space_add(&alpha_hole_base, hole);
        space_add(&alpha_hole_base, stored);
        space_add(&alpha_hole_base, different_partition);
        space_init_overlay(&alpha_hole_overlay, &alpha_hole_base);
        assert(space_remove(&alpha_hole_overlay, hole));
        assert(space_remove(&alpha_hole_overlay, variant));
        assert(!space_contains_canonical(&alpha_hole_overlay, stored,
                                         &applicable));
        assert(applicable);
        assert(space_contains_canonical(&alpha_hole_overlay,
                                        different_partition, &applicable));
        assert(applicable);
        space_free(&alpha_hole_overlay);
        space_free(&alpha_hole_base);

        /* Mutable grounded payloads have pointer-backed, not structural,
           TermUniverse identity.  The canonical accelerator must decline this
           fragment so the alpha-scan oracle remains authoritative. */
        Space mutable_payload;
        Space unstable_alpha_space;
        space_init_with_universe(&mutable_payload, &alpha_universe);
        space_init_with_universe(&unstable_alpha_space, &alpha_universe);
        Atom *unstable_stored =
            atom_expr3(&alpha_scratch_a,
                       atom_symbol_id(&alpha_scratch_a, rel_sym),
                       atom_var_with_id(&alpha_scratch_a, "u", var_id_from_base(401u)),
                       atom_space(&alpha_scratch_a, &mutable_payload));
        Atom *unstable_variant =
            atom_expr3(&alpha_scratch_b,
                       atom_symbol_id(&alpha_scratch_b, rel_sym),
                       atom_var_with_id(&alpha_scratch_b, "v",
                                        var_epoch_id(var_id_from_base(501u), (CettaFrameIdentity){31u})),
                       atom_space(&alpha_scratch_b, &mutable_payload));
        assert(atom_alpha_eq(unstable_stored, unstable_variant));
        space_add(&unstable_alpha_space, unstable_stored);
        applicable = true;
        assert(!space_contains_canonical(&unstable_alpha_space,
                                         unstable_variant, &applicable));
        assert(!applicable);
        assert(space_remove(&unstable_alpha_space, unstable_variant));
        assert(space_length64(&unstable_alpha_space) == 0u);
        space_free(&unstable_alpha_space);
        space_free(&mutable_payload);

        space_free(&alpha_space);
        term_universe_free(&alpha_universe);
        arena_free(&alpha_scratch_c);
        arena_free(&alpha_scratch_b);
        arena_free(&alpha_scratch_a);
        arena_free(&alpha_persistent);
    }

    Atom *pair_a = make_pair(&scratch_a, pair_sym, 1, 2);
    Atom *pair_b = make_pair(&scratch_b, pair_sym, 1, 2);
    space_add(&left, pair_a);
    assert(universe.len == 4);
    assert(left.atom_ids != NULL);
    assert(test_space_native_atom_id_at(&left, 0) != CETTA_ATOM_ID_NONE);
    AtomId pair_id = test_space_native_atom_id_at(&left, 0);
    assert(tu_hdr(&universe, pair_id) != NULL);
    assert(tu_kind(&universe, pair_id) == ATOM_EXPR);
    assert(tu_arity(&universe, pair_id) == 3);
    assert(tu_head_sym(&universe, pair_id) == pair_sym);
    AtomId pair_head_id = tu_child(&universe, pair_id, 0);
    AtomId pair_lhs_id = tu_child(&universe, pair_id, 1);
    AtomId pair_rhs_id = tu_child(&universe, pair_id, 2);
    assert(tu_kind(&universe, pair_head_id) == ATOM_SYMBOL);
    assert(tu_sym(&universe, pair_head_id) == pair_sym);
    assert(term_universe_get_atom(&universe, pair_lhs_id)->ground.ival == 1);
    assert(term_universe_get_atom(&universe, pair_rhs_id)->ground.ival == 2);
    assert(space_length64(&left) == 1);
    assert(space_match_backend_logical_len64(&left) == 1);
    assert(space_get_atom_id_at64(&left, 0) == pair_id);
    assert(space_match_backend_get_atom_id_at64(&left, 0) == pair_id);
    assert(space_get_at(&left, 0) ==
           term_universe_get_atom(&universe, pair_id));
    assert(space_get_at64(&left, 0) == space_get_at(&left, 0));
    assert(space_match_backend_get_at64(&left, 0) == space_get_at(&left, 0));
    assert(space_get_at64(&left, (CettaIndex)UINT32_MAX + 1u) == NULL);
    assert(space_match_backend_get_at64(&left, (uint64_t)UINT32_MAX + 1u) == NULL);

    reset_test_counters();
    left.exact_idx_dirty = true;
    assert_exact_match_one(&left, pair_a, 0);
    assert(test_counter(CETTA_RUNTIME_COUNTER_HASH_SPACE_EXACT_LOOKUP) == 1);
    assert(test_counter(CETTA_RUNTIME_COUNTER_HASH_SPACE_EXACT_HIT) == 1);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LAZY_DECODE) == 0);

    assert(term_universe_lookup_atom_id(&universe, pair_b) == pair_id);
    reset_test_counters();
    left.exact_idx_dirty = true;
    assert_exact_match_one(&left, pair_b, 0);
    assert(test_counter(CETTA_RUNTIME_COUNTER_HASH_SPACE_EXACT_LOOKUP) == 1);
    assert(test_counter(CETTA_RUNTIME_COUNTER_HASH_SPACE_EXACT_HIT) == 1);
    assert(test_counter(CETTA_RUNTIME_COUNTER_TERM_UNIVERSE_LAZY_DECODE) == 0);

    Atom *absent_pair = make_pair(&scratch_d, pair_sym, 1, 3);
    assert(term_universe_lookup_atom_id(&universe, absent_pair) ==
           CETTA_ATOM_ID_NONE);
    reset_test_counters();
    left.exact_idx_dirty = true;
    assert_exact_match_none(&left, absent_pair);
    assert(test_counter(CETTA_RUNTIME_COUNTER_HASH_SPACE_EXACT_LOOKUP) == 1);
    assert(test_counter(CETTA_RUNTIME_COUNTER_HASH_SPACE_EXACT_HIT) == 0);

    Atom *var_pair = make_pair_var(&scratch_e, pair_sym);
    reset_test_counters();
    assert_exact_match_none(&left, var_pair);
    assert(test_counter(CETTA_RUNTIME_COUNTER_HASH_SPACE_EXACT_LOOKUP) == 0);

    space_add(&right, pair_b);
    assert(universe.len == 4);
    assert(test_space_native_atom_id_at(&right, 0) ==
           test_space_native_atom_id_at(&left, 0));
    assert(space_get_at(&right, 0) == space_get_at(&left, 0));

    Atom *boxed_space = make_boxed_space(&scratch_c, box_sym, &left);
    reset_test_counters();
    assert_exact_match_none(&left, boxed_space);
    assert(test_counter(CETTA_RUNTIME_COUNTER_HASH_SPACE_EXACT_LOOKUP) == 0);

    Atom *stored_boxed = space_store_atom(&left, &persistent, boxed_space);
    AtomId boxed_id = term_universe_store_atom_id(&universe, NULL, stored_boxed);
    assert(boxed_id != CETTA_ATOM_ID_NONE);
    assert(universe.len == 5);
    assert(tu_hdr(&universe, boxed_id) == NULL);
    space_add(&left, stored_boxed);
    assert(universe.len == 5);
    assert(test_space_native_atom_id_at(&left, 1) == boxed_id);
    assert(space_get_at(&left, 1) == stored_boxed);
    assert(space_length64(&left) == 2);
    assert(space_get_atom_id_at64(&left, 1) == boxed_id);

    Space *clone = space_heap_clone_shallow(&left);
    assert(clone != NULL);
    assert(clone->universe == &universe);
    assert(clone->atom_ids != NULL);
    assert(clone->len == left.len);
    assert(test_space_native_atom_id_at(clone, 0) ==
           test_space_native_atom_id_at(&left, 0));
    assert(test_space_native_atom_id_at(clone, 1) ==
           test_space_native_atom_id_at(&left, 1));
    assert(space_get_at(clone, 0) == space_get_at(&left, 0));
    assert(space_get_at(clone, 1) == space_get_at(&left, 1));
    assert(space_truncate64(clone, 1));
    assert(space_length64(clone) == 1);
    assert(space_get_atom_id_at64(clone, 0) ==
           test_space_native_atom_id_at(&left, 0));
    assert(!space_truncate64(clone, (CettaCount)UINT32_MAX + 1u));
    assert(!space_match_backend_truncate_direct64(clone, (uint64_t)UINT32_MAX + 1u));

    space_free(clone);
    free(clone);

    {
        Arena wide_persistent;
        Arena wide_scratch;
        TermUniverse wide_universe;
        Space wide_space;

        arena_init(&wide_persistent);
        arena_init(&wide_scratch);
        assert(term_universe_init_with_store_format(
            &wide_universe, TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1));
        term_universe_set_persistent_arena(&wide_universe, &wide_persistent);
        space_init_with_universe(&wide_space, &wide_universe);

        Atom *wide_pair = make_pair(&wide_scratch, pair_sym, 7, 8);
        AtomId wide_pair_id =
            term_universe_store_atom_id(&wide_universe, NULL, wide_pair);
        assert(wide_pair_id != CETTA_ATOM_ID_NONE);
        space_add_atom_id(&wide_space, wide_pair_id);
        assert(space_contains_atom_id(&wide_space, wide_pair_id));
        assert(space_get_atom_id_at64(&wide_space, 0) == wide_pair_id);

        Space *wide_clone = space_heap_clone_shallow(&wide_space);
        assert(wide_clone != NULL);
        assert(space_contains_atom_id(wide_clone, wide_pair_id));
        assert(space_remove_atom_id(wide_clone, wide_pair_id));
        assert(space_length64(wide_clone) == 0);
        space_free(wide_clone);
        free(wide_clone);

        space_free(&wide_space);
        term_universe_free(&wide_universe);
        arena_free(&wide_scratch);
        arena_free(&wide_persistent);
    }

    {
        enum { OVERLAY_BASE_COUNT = 512, OVERLAY_REMOVE_COUNT = 171 };
        Space overlay_base;
        Space overlay;
        AtomId ids[OVERLAY_BASE_COUNT];
        bool removed[OVERLAY_BASE_COUNT] = {false};

        space_init_with_universe(&overlay_base, &universe);
        for (uint32_t i = 0; i < OVERLAY_BASE_COUNT; i++) {
            Atom *value = atom_int(&scratch_d, 10000 + (int64_t)i);
            ids[i] = term_universe_store_atom_id(&universe, NULL, value);
            assert(ids[i] != CETTA_ATOM_ID_NONE);
            space_add_atom_id(&overlay_base, ids[i]);
        }
        space_init_overlay(&overlay, &overlay_base);
        uint64_t epoch_before = space_global_mutation_epoch();
        for (uint32_t i = 0; i < OVERLAY_REMOVE_COUNT; i++) {
            uint32_t raw = (i * 73u) % OVERLAY_BASE_COUNT;
            removed[raw] = true;
            assert(space_remove_atom_id(&overlay, ids[raw]));
        }
        assert(space_global_mutation_epoch() >=
               epoch_before + OVERLAY_REMOVE_COUNT);
        assert(space_length64(&overlay) ==
               OVERLAY_BASE_COUNT - OVERLAY_REMOVE_COUNT);
        assert(overlay.overlay_removed_base_len <= OVERLAY_REMOVE_COUNT);
        assert(overlay.overlay_base_visible_len -
                   overlay.overlay_removed_base_len ==
               space_length64(&overlay));
        for (CettaIndex i = 1; i < overlay.overlay_removed_base_len; i++) {
            assert(overlay.overlay_removed_base_indices[i - 1u] <
                   overlay.overlay_removed_base_indices[i]);
        }
        CettaIndex logical = 0;
        for (uint32_t raw = 0; raw < OVERLAY_BASE_COUNT; raw++) {
            if (removed[raw])
                continue;
            assert(space_get_atom_id_at64(&overlay, logical) == ids[raw]);
            logical++;
        }
        assert(logical == space_length64(&overlay));
        space_free(&overlay);
        space_free(&overlay_base);
    }

    {
        Space replace_target;
        Space replace_source;
        space_init_with_universe(&replace_target, &universe);
        space_init_with_universe(&replace_source, &universe);
        space_add(&replace_target, atom_int(&scratch_d, 20001));
        space_add(&replace_source, atom_int(&scratch_d, 20002));
        uint64_t target_instance = space_instance_id(&replace_target);
        uint64_t source_instance = space_instance_id(&replace_source);
        SpaceReadToken before_replace = space_read_token(&replace_target);
        SpaceReadToken source_before_replace = space_read_token(&replace_source);
        uint64_t epoch_before = space_global_mutation_epoch();
        space_replace_contents(&replace_target, &replace_source);
        assert(space_instance_id(&replace_target) == target_instance);
        assert(!space_read_token_is_current(before_replace));
        assert(space_instance_id(&replace_source) != 0u);
        assert(space_instance_id(&replace_source) != source_instance);
        assert(!space_read_token_is_current(source_before_replace));
        assert(space_global_mutation_epoch() == epoch_before + 1u);
        assert(space_length64(&replace_target) == 1u);
        assert(space_get_at64(&replace_target, 0)->ground.ival == 20002);
        /* The moved-from source is a complete empty Space, not a half-valid
           shell: it has a fresh lifetime and may be reused normally. */
        assert(space_length64(&replace_source) == 0u);
        space_add(&replace_source, atom_int(&scratch_d, 20003));
        assert(space_length64(&replace_source) == 1u);
        assert(space_get_at64(&replace_source, 0)->ground.ival == 20003);
        space_free(&replace_source);
        space_free(&replace_target);
    }

    /* Relational type exclusion must retain open declarations and lose its
     * negative answers after mutation or reuse of the Space address. */
    {
        Space declarations;
        space_init_with_universe(&declarations, &universe);
        Space *theory = &declarations;
        Atom *head = atom_symbol(&scratch_d, "type-exclusion-subject");
        Atom *subject = atom_expr2(&scratch_d, head, atom_int(&scratch_d, 7));
        Atom *annotation = atom_expr3(&scratch_d,
            atom_symbol_id(&scratch_d, g_builtin_syms.colon), subject,
            atom_symbol(&scratch_d, "TypeExclusionResult"));
        assert(!space_declaration_may_match_subject(theory, head));
        assert(!space_declaration_may_match_subject(theory, subject));
        assert(space_type_subjects_are_symbols(theory));
        space_add(&declarations, annotation);
        assert(!space_type_subjects_are_symbols(theory));
        assert(space_declaration_may_match_subject(theory, subject));
        /* A key is conservative: equal heads retain both outer kinds. */
        assert(space_declaration_may_match_subject(theory, head));
        assert(!space_declaration_may_match_subject(theory,
            atom_symbol(&scratch_d, "unrelated-type-subject")));
        space_truncate64(&declarations, 0u);
        assert(!space_declaration_may_match_subject(theory, subject));
        assert(space_type_subjects_are_symbols(theory));
        Atom *open = atom_var(&scratch_d, "open-type-subject");
        space_add(&declarations, atom_expr3(&scratch_d,
            atom_symbol_id(&scratch_d, g_builtin_syms.colon), open,
            atom_symbol(&scratch_d, "UniversalType")));
        assert(space_declaration_may_match_subject(theory, head));
        assert(space_declaration_may_match_subject(theory, subject));
        assert(!space_type_subjects_are_symbols(theory));
        space_truncate64(&declarations, 0u);
        space_add(&declarations, open);
        assert(space_declaration_may_match_subject(theory, subject));
        space_free(&declarations);
        space_init_with_universe(&declarations, &universe);
        theory = &declarations;
        assert(!space_declaration_may_match_subject(theory, subject));
        AtomId open_id = term_universe_store_atom_id(&universe, NULL, open);
        assert(space_add_atom_ids_batch(&declarations, &open_id, 1u));
        assert(space_declaration_may_match_subject(theory, subject));
        space_truncate64(&declarations, 0u);
        assert(!space_declaration_may_match_subject(theory, subject));
        space_add(&declarations, atom_expr3(&scratch_d, open, head,
            atom_symbol(&scratch_d, "OpenTagType")));
        assert(space_declaration_may_match_subject(theory, head));
        space_free(&declarations);
    }

    /* An own-storage view is live, keeps occurrence multiplicity and owns
     * neither the module nor its dependencies. Existing revision tokens
     * must notice mutations through either alias. */
    {
        Space owner, dependency, own;
        space_init_with_universe(&owner, &universe);
        space_init_with_universe(&dependency, &universe);
        Atom *prefix = atom_int(&scratch_d, 100);
        assert(!atom_is_symbol(NULL, "rho:nil"));
        assert(!atom_is_symbol(prefix, "rho:nil"));
        assert(!atom_is_symbol(atom_string(&scratch_d, "rho:nil"), "rho:nil"));
        assert(atom_is_symbol(atom_symbol(&scratch_d, "rho:nil"), "rho:nil"));
        assert(!atom_is_symbol(atom_symbol(&scratch_d, "rho:cost:nil"), "rho:nil"));
        _Alignas(16) static const char nearby_literals[] = "view-a\0view-b";
        Atom *literal_a = atom_symbol(&scratch_d, nearby_literals);
        Atom *literal_b = atom_symbol(&scratch_d, nearby_literals + 7u);
        for (uint32_t i = 0u; i < 20u; i++) {
            assert(atom_is_symbol(literal_a, nearby_literals));
            assert(atom_is_symbol(literal_b, nearby_literals + 7u));
            assert(!atom_is_symbol(literal_a, nearby_literals + 7u));
        }
        Atom *first = atom_int(&scratch_d, 17);
        Atom *second = atom_int(&scratch_d, 19);
        Atom *added = atom_int(&scratch_d, 13);
        space_add(&owner, prefix);
        assert(space_mark_imported_prefix(&owner));
        space_add(&owner, first);
        space_add(&owner, first);
        space_add(&owner, second);
        space_add(&dependency, atom_int(&scratch_d, 97));
        assert(space_add_dependency(&owner, &dependency));
        assert(space_init_module_own_view(&own, &owner));
        assert(space_view_length64(&owner) == 5u);
        assert(space_length64(&own) == 3u);
        assert(space_view_length64(&own) == 3u);
        assert(space_dependency_count(&own) == 0u);
        assert(space_imported_length(&own) == 0u);
        assert(atom_eq(space_get_at64(&own, 0u), first));
        assert(atom_eq(space_get_at64(&own, 1u), first));
        assert(!space_add_dependency(&own, &dependency));
        SpaceReadToken read = space_read_token(&own);
        SpaceTheoryToken program = space_theory_token(&own);
        space_add(&owner, added);
        assert(space_length64(&own) == 4u);
        assert(!space_read_token_is_current(read));
        assert(space_read_token_prefix_intact(read));
        space_add(&own, atom_expr3(&scratch_d,
            atom_symbol_id(&scratch_d, g_builtin_syms.colon),
            atom_symbol(&scratch_d, "own-view-subject"),
            atom_symbol(&scratch_d, "OwnViewType")));
        assert(!space_theory_token_is_current(program));
        assert(space_length64(&owner) == 6u);
        Space *outer_work = space_heap_clone_shallow(&owner);
        assert(outer_work);
        assert(space_module_own_view_select(&own, outer_work));
        space_add(&own, atom_int(&scratch_d, 23));
        assert(space_length64(&owner) == 6u);
        assert(space_length64(&own) == 6u);
        Space *inner_work = space_heap_clone_shallow(outer_work);
        assert(inner_work);
        Space nested_own;
        space_init_overlay(&nested_own, &own);
        SpaceReadToken before_rebase = space_read_token(&nested_own);
        assert(space_read_token_matches_live_space(before_rebase, &nested_own));
        assert(space_module_own_view_select(&own, inner_work));
        /* The two clones still hold the same atoms. The ancestry changed
         * below the pinned outer space. */
        assert(space_read_token(&nested_own).base_dependency_epoch >
               before_rebase.base_dependency_epoch);
        assert(!space_read_token_matches_live_space(before_rebase, &nested_own));
        SpaceReadToken after_rebase = space_read_token(&nested_own);
        assert(space_read_token_matches_live_space(after_rebase, &nested_own));
        read = space_read_token(&own);
        space_add(&own, atom_int(&scratch_d, 29));
        assert(!space_read_token_is_current(read));
        assert(space_length64(&own) == 7u);
        assert(space_module_own_view_select(&own, outer_work));
        assert(!space_read_token_matches_live_space(before_rebase, &nested_own));
        assert(!space_read_token_matches_live_space(after_rebase, &nested_own));
        space_free(&nested_own);
        space_module_own_view_release(&own, inner_work);
        space_free(inner_work);
        free(inner_work);
        assert(space_length64(&own) == 6u);
        assert(space_module_own_view_select(&own, &owner));
        space_module_own_view_release(&own, outer_work);
        space_free(outer_work);
        free(outer_work);
        assert(space_length64(&own) == 5u);
        assert(space_dependency_count(&own) == 0u);
        /* Lifetime cleanup must also unwind a selected temporary storage
           without exposing the remaining observation links as imports. */
        outer_work = space_heap_clone_shallow(&owner);
        assert(outer_work && space_module_own_view_select(&own, outer_work));
        space_add(&own, atom_int(&scratch_d, 23));
        inner_work = space_heap_clone_shallow(outer_work);
        assert(inner_work && space_module_own_view_select(&own, inner_work));
        space_add(&own, atom_int(&scratch_d, 29));
        read = space_read_token(&own);
        space_free(inner_work);
        free(inner_work);
        assert(!space_read_token_is_current(read));
        assert(own.overlay_base == outer_work);
        assert(space_length64(&own) == 6u);
        assert(space_dependency_count(&own) == 0u);
        assert(space_dependency_at(&own, 0u) == NULL);
        space_free(outer_work);
        free(outer_work);
        assert(own.overlay_base == &owner);
        assert(space_length64(&own) == 5u);
        assert(space_dependency_count(&own) == 0u);
        assert(space_remove(&own, first));
        assert(space_length64(&own) == 4u);
        uint32_t first_count = 0u, second_count = 0u;
        uint8_t mask[4] = {0};
        for (CettaIndex i = 0u; i < space_length64(&own); i++) {
            Atom *atom = space_get_at64(&own, i);
            first_count += atom_eq(atom, first);
            if (atom_eq(atom, second)) {
                second_count++;
                mask[i] = 1u;
            }
        }
        assert(first_count == 1u && second_count == 1u);
        assert(!space_remove(&own, prefix));
        CettaCount removed = 0u;
        assert(space_remove_occurrence_mask_stable(
            &own, mask, sizeof(mask), &removed));
        assert(removed == 1u && space_length64(&own) == 3u);
        assert(atom_eq(space_get_at64(&owner, 0u), prefix));
        Atom *retained = space_get_at64(&own, 0u);
        assert(space_truncate64(&own, 1u));
        assert(space_length64(&own) == 1u);
        assert(space_length64(&owner) == 2u);
        Atom *popped = NULL;
        assert(space_pop(&own, &popped) && atom_eq(popped, retained));
        assert(!space_pop(&own, &popped));
        assert(space_length64(&owner) == 1u);
        space_free(&owner);
        assert(own.overlay_base == NULL);
        assert(space_length64(&own) == 0u);
        assert(!space_admit_atom(&own, &scratch_d, added));
        space_add(&own, added);
        assert(space_length64(&own) == 0u);
        space_free(&own);
        space_free(&dependency);
    }

    /* A nullary arrow supplies the source call's result type without
     * evaluating its body, just as a non-nullary signature does. */
    {
        Space declarations;
        space_init_with_universe(&declarations, &universe);
        Atom *subject = atom_symbol(&scratch_d, "own-view-zero");
        Atom *number = atom_symbol(&scratch_d, "Number");
        space_add(&declarations, atom_expr3(&scratch_d,
            atom_symbol_id(&scratch_d, g_builtin_syms.colon), subject,
            atom_expr2(&scratch_d,
                atom_symbol_id(&scratch_d, g_builtin_syms.arrow), number)));
        Atom **types = NULL;
        uint32_t count = get_atom_types(&declarations, &scratch_d,
            atom_expr(&scratch_d, &subject, 1u), &types);
        assert(count == 1u && atom_eq(types[0], number));
        free(types);
        space_free(&declarations);
    }

    /* Fixed grounded types retain the original values while their literal
     * spellings reuse the symbol cache. Mutable state content is not cached. */
    {
        const struct { GroundedKind kind; const char *name; } scalars[] = {
            {GV_INT, "Number"}, {GV_BIGINT, "Number"},
            {GV_RATIONAL, "Number"}, {GV_FLOAT, "Number"},
            {GV_BOOL, "Bool"}, {GV_STRING, "String"},
            {GV_BINDINGS, "Bindings"}, {GV_FOREIGN, "Foreign"},
            {GV_TERM_GRAPH, "Expression"},
            {GV_PRIME_NEED_CAPABILITY, "PrimeNeedCapability"},
            {GV_PRIME_CONTEXT, "context"},
        };
        for (size_t i = 0u; i < sizeof(scalars) / sizeof(scalars[0]); i++) {
            Atom value = {.kind = ATOM_GROUNDED};
            value.ground.gkind = scalars[i].kind;
            Atom *expected = atom_symbol(&scratch_d, scalars[i].name);
            assert(atom_eq(get_grounded_type(&scratch_d, &value), expected));
            assert(atom_eq(get_grounded_type(&scratch_d, &value), expected));
        }
        assert(!atom_eq(get_grounded_type(&scratch_d, atom_int(&scratch_d, 3)),
                        get_grounded_type(&scratch_d, atom_bool(&scratch_d, true))));
        StateCell state = {.content_type = atom_undefined_type(&scratch_d)};
        Atom *state_value = atom_state(&scratch_d, &state);
        assert(atom_eq(get_grounded_type(&scratch_d, state_value),
                       atom_symbol(&scratch_d, "State")));
        state.content_type = atom_symbol(&scratch_d, "Number");
        assert(atom_eq(get_grounded_type(&scratch_d, state_value),
            atom_expr2(&scratch_d, atom_symbol(&scratch_d, "StateMonad"),
                       state.content_type)));
        state.content_type = atom_symbol(&scratch_d, "Bool");
        assert(atom_eq(get_grounded_type(&scratch_d, state_value),
            atom_expr2(&scratch_d, atom_symbol(&scratch_d, "StateMonad"),
                       state.content_type)));
        Space typed_space;
        space_init_with_universe(&typed_space, &universe);
        Atom *space_value = atom_space(&scratch_d, &typed_space);
        assert(atom_eq(get_grounded_type(&scratch_d, space_value),
            atom_expr2(&scratch_d, atom_symbol(&scratch_d, "Space"),
                       atom_symbol(&scratch_d, "atom"))));
        const struct { SpaceKind kind; const char *name; } kinds[] = {
            {SPACE_KIND_STACK, "stack"}, {SPACE_KIND_QUEUE, "queue"},
            {SPACE_KIND_HASH, "hash"},
        };
        for (size_t i = 0u; i < sizeof(kinds) / sizeof(kinds[0]); i++) {
            typed_space.kind = kinds[i].kind;
            assert(atom_eq(get_grounded_type(&scratch_d, space_value),
                atom_expr2(&scratch_d, atom_symbol(&scratch_d, "Space"),
                           atom_symbol(&scratch_d, kinds[i].name))));
        }
        typed_space.kind = SPACE_KIND_ATOM;
        typed_space.match_backend.kind = SPACE_ENGINE_PATHMAP;
        assert(atom_eq(get_grounded_type(&scratch_d, space_value),
            atom_expr2(&scratch_d, atom_symbol(&scratch_d, "Space"),
                       atom_symbol(&scratch_d, "pathmap"))));
        typed_space.match_backend.kind = SPACE_ENGINE_MORK;
        assert(atom_eq(get_grounded_type(&scratch_d, space_value),
            atom_expr2(&scratch_d, atom_symbol(&scratch_d, "Space"),
                       atom_symbol(&scratch_d, "pathmap"))));
        typed_space.match_backend.kind = SPACE_ENGINE_NATIVE;
        space_free(&typed_space);
        assert(atom_eq(get_grounded_type(&scratch_d,
                                         atom_capture(&scratch_d, NULL)),
            atom_expr3(&scratch_d, atom_symbol(&scratch_d, "->"),
                       atom_atom_type(&scratch_d), atom_atom_type(&scratch_d))));
        assert(atom_eq(get_grounded_type(&scratch_d,
                                        atom_symbol(&scratch_d, "not-grounded")),
                       atom_undefined_type(&scratch_d)));
    }

    space_free(&right);
    space_free(&left);
    term_universe_free(&universe);
    arena_free(&scratch_e);
    arena_free(&scratch_d);
    arena_free(&scratch_c);
    arena_free(&scratch_b);
    arena_free(&scratch_a);
    arena_free(&persistent);
    g_symbols = NULL;
    symbol_table_free(&symbols);

    test_generated_effect_symbol_instances();
    puts("PASS: space term universe membership");
    return 0;
}
