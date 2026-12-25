#define _POSIX_C_SOURCE 200809L
#include "atom.h"
#include "term_universe.h"

#include "space.h"
#include "eval.h"
#include "fallible_alloc.h"
#include "lang.h"
#include "mm2_lower.h"
#include "mork_space_bridge_runtime.h"
#include "parser.h"
#include "shared_transition.h"
#include "native_cost.h"
#include "storage_census.h"
#include "space_match_scan.h"
#include "stats.h"
#include "space_path_index.h"
#include "space_source_snapshot.h"
#include "generated/cetta_execution_contracts.generated.h"
#include <inttypes.h>
#include <ctype.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <time.h>

#define IMPORTED_COREF_LIMIT 144
#define IMPORTED_MORK_QUERY_ONLY_V2_MAGIC 0x43544252u
#define IMPORTED_MORK_QUERY_ONLY_V2_VERSION 5u
#define IMPORTED_MORK_MULTI_REF_V3_VERSION 6u
#define IMPORTED_MORK_CONTEXTUAL_ATOMS_WIRE_VERSION 10u
#define IMPORTED_MORK_CONTEXTUAL_INDEXED_ATOMS_WIRE_VERSION 11u
#define IMPORTED_MORK_CONTEXTUAL_EXACT_ATOMS_FLAGS 0x0000u
#define IMPORTED_MORK_CONTEXTUAL_QUERY_ATOMS_FLAGS 0x0000u
#define IMPORTED_MORK_CONTEXTUAL_INDEXED_QUERY_ATOMS_FLAGS 0x0001u
#define IMPORTED_MORK_OPEN_REF_EXACT 0u
#define IMPORTED_MORK_OPEN_REF_QUERY_SLOT 1u
#define IMPORTED_MORK_OPEN_REF_MATCHED_EXACT 2u
#define IMPORTED_MORK_OPEN_REF_MATCHED_INSTANCE 3u
#define IMPORTED_MORK_QUERY_ONLY_V2_FLAG_QUERY_KEYS_ONLY 0x0001u
#define IMPORTED_MORK_QUERY_ONLY_V2_FLAG_RAW_EXPR_BYTES 0x0002u
#define IMPORTED_MORK_MULTI_REF_V3_FLAG_MULTI_REF_GROUPS 0x0004u
#define IMPORTED_MORK_MULTI_REF_V3_FLAG_DIRECT_MULTIPLICITIES 0x0008u
#define IMPORTED_MORK_QUERY_ONLY_V2_FLAG_WIDE_TOKENS 0x0010u
#define IMPORTED_MORK_TAG_VARREF_MASK 0xC0u
#define IMPORTED_MORK_TAG_VARREF_PREFIX 0x80u
#define IMPORTED_MORK_TAG_SYMBOL_PREFIX 0xC0u
#define IMPORTED_MORK_TAG_NEWVAR 0xC0u
#define IMPORTED_MORK_WIDE_TAG_ARITY 0x00u
#define IMPORTED_MORK_WIDE_TAG_SYMBOL 0x01u
#define IMPORTED_MORK_WIDE_TAG_NEWVAR 0x02u
#define IMPORTED_MORK_WIDE_TAG_VARREF 0x03u
#define IMPORTED_CONJUNCTION_PATTERN_LIMIT 32u
#define IMPORTED_MORK_CURSOR_EXPR_ATOM_BATCH_ATOMS 65536u
#define IMPORTED_MORK_CURSOR_EXPR_ATOM_BATCH_BYTES (8u * 1024u * 1024u)
#define IMPORTED_MORK_QUERY_ATOM_BATCH_ATOMS 65536u
#define IMPORTED_MORK_QUERY_ATOM_BATCH_BYTES (8u * 1024u * 1024u)

static uint64_t pathmap_monotonic_ns(void) {
    struct timespec now;
    if (clock_gettime(CLOCK_MONOTONIC, &now) != 0)
        return 0;
    return (uint64_t)now.tv_sec * 1000000000ull + (uint64_t)now.tv_nsec;
}

static void pathmap_record_elapsed(CettaRuntimeCounter counter,
                                   uint64_t started_ns) {
    uint64_t finished_ns;
    (void)counter;
    if (started_ns == 0)
        return;
    finished_ns = pathmap_monotonic_ns();
    if (finished_ns >= started_ns)
        cetta_runtime_stats_add(counter, finished_ns - started_ns);
}

typedef enum {
    PATHMAP_QUERY_INDEX_MODE_UNKNOWN = -1,
    PATHMAP_QUERY_INDEX_MODE_OFF = 0,
    PATHMAP_QUERY_INDEX_MODE_AUTO = 1,
    PATHMAP_QUERY_INDEX_MODE_FORCED = 2,
} PathmapQueryIndexMode;

static PathmapQueryIndexMode pathmap_indexed_query_mode(void) {
    static _Thread_local PathmapQueryIndexMode mode =
        PATHMAP_QUERY_INDEX_MODE_UNKNOWN;
    if (mode == PATHMAP_QUERY_INDEX_MODE_UNKNOWN) {
        const char *value = getenv("CETTA_PATHMAP_QUERY_INDEX");
        if (!value || !*value) {
            mode = PATHMAP_QUERY_INDEX_MODE_AUTO;
        } else if (strcmp(value, "0") == 0 ||
                   strcmp(value, "false") == 0 ||
                   strcmp(value, "off") == 0 ||
                   strcmp(value, "no") == 0) {
            mode = PATHMAP_QUERY_INDEX_MODE_OFF;
        } else {
            mode = PATHMAP_QUERY_INDEX_MODE_FORCED;
        }
    }
    return mode;
}

static bool pathmap_indexed_query_enabled(void) {
    return pathmap_indexed_query_mode() != PATHMAP_QUERY_INDEX_MODE_OFF;
}

/* A suffix query can reuse the ordinary candidate service over a scoped
 * native view. Reserve the separate Rust catalog for multi-factor planning
 * and explicitly forced one-factor experiments. A bound prefix still uses
 * direct counted-trie traversal while no native view is resident. */
static bool pathmap_single_factor_prefers_native_selection(
    const Atom *query) {
    return pathmap_indexed_query_mode() == PATHMAP_QUERY_INDEX_MODE_AUTO &&
           query && space_path_index_leads(query) &&
           space_path_index_may_select(query);
}

static bool pathmap_indexed_single_factor_enabled(void) {
    return pathmap_indexed_query_mode() == PATHMAP_QUERY_INDEX_MODE_FORCED;
}

static bool pathmap_indexed_factor_count_enabled(CettaExprLen factor_count) {
    return factor_count > 1u ? pathmap_indexed_query_enabled()
                             : pathmap_indexed_single_factor_enabled();
}

static bool pathmap_batch_mutation_enabled(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *value = getenv("CETTA_PATHMAP_BATCH_MUTATION");
        enabled = !value || !*value ||
                  (strcmp(value, "0") != 0 &&
                   strcmp(value, "false") != 0 &&
                   strcmp(value, "off") != 0 &&
                   strcmp(value, "no") != 0);
    }
    return enabled != 0;
}

static bool pathmap_local_visit_bindings_indexed(
    Space *s,
    Arena *a,
    Atom *query,
    CettaMorkBindingsVisitor visitor,
    void *ctx,
    bool *out_attempted);
static SpaceMatchPullVisitResult
pathmap_local_visit_conjunction_indexed(
    Space *s,
    Arena *a,
    Atom **patterns,
    CettaExprLen npatterns,
    const Bindings *seed,
    CettaMorkBindingsVisitor visitor,
    void *ctx);

static bool pathmap_indexed_cursor_stat(
    const CettaMorkQueryCursorHandle *cursor,
    CettaMorkIndexedCursorStat stat,
    CettaRuntimeCounter counter) {
    uint64_t value = 0;
    if (!cetta_mork_bridge_query_cursor_indexed_stat(cursor, stat, &value))
        return false;
    cetta_runtime_stats_add(counter, value);
    return true;
}

static bool pathmap_indexed_cursor_is_pure_residual(
    const CettaMorkQueryCursorHandle *cursor,
    bool *out_pure_residual) {
    uint64_t has_residual = 0u;
    uint64_t has_exact_partition = 0u;
    if (!cursor || !out_pure_residual ||
        !cetta_mork_bridge_query_cursor_indexed_stat(
            cursor, CETTA_MORK_INDEXED_CURSOR_STAT_HAS_RESIDUAL,
            &has_residual) ||
        !cetta_mork_bridge_query_cursor_indexed_stat(
            cursor, CETTA_MORK_INDEXED_CURSOR_STAT_HAS_EXACT_PARTITION,
            &has_exact_partition)) {
        return false;
    }
    *out_pure_residual = has_residual != 0u && has_exact_partition == 0u;
    return true;
}

static bool pathmap_indexed_cursor_atoms_available(
    const CettaMorkQueryCursorHandle *cursor,
    bool *out_atoms_available) {
    uint64_t atoms_available = 0u;
    if (!cursor || !out_atoms_available ||
        !cetta_mork_bridge_query_cursor_indexed_stat(
            cursor, CETTA_MORK_INDEXED_CURSOR_STAT_ATOMS_AVAILABLE,
            &atoms_available)) {
        return false;
    }
    *out_atoms_available = atoms_available != 0u;
    return true;
}

static void pathmap_record_indexed_query_stats(
    const CettaMorkQueryCursorHandle *cursor) {
    if (!cursor || !cetta_runtime_stats_is_enabled())
        return;

    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PATHMAP_INDEXED_QUERY);
    bool ok = true;
    ok &= pathmap_indexed_cursor_stat(
        cursor, CETTA_MORK_INDEXED_CURSOR_STAT_HAS_RESIDUAL,
        CETTA_RUNTIME_COUNTER_PATHMAP_INDEXED_RESIDUAL_QUERY);
    ok &= pathmap_indexed_cursor_stat(
        cursor, CETTA_MORK_INDEXED_CURSOR_STAT_CATALOG_BUILDS,
        CETTA_RUNTIME_COUNTER_PATHMAP_INDEXED_CATALOG_BUILD);
    ok &= pathmap_indexed_cursor_stat(
        cursor, CETTA_MORK_INDEXED_CURSOR_STAT_CATALOG_ATOMS_SCANNED,
        CETTA_RUNTIME_COUNTER_PATHMAP_INDEXED_CATALOG_ENTRY_SCAN);
    ok &= pathmap_indexed_cursor_stat(
        cursor, CETTA_MORK_INDEXED_CURSOR_STAT_ACCESS_PATH_BUILDS,
        CETTA_RUNTIME_COUNTER_PATHMAP_INDEXED_ACCESS_PATH_BUILD);
    ok &= pathmap_indexed_cursor_stat(
        cursor, CETTA_MORK_INDEXED_CURSOR_STAT_ACCESS_PATH_ATOMS_INDEXED,
        CETTA_RUNTIME_COUNTER_PATHMAP_INDEXED_ACCESS_PATH_ENTRY);
    ok &= pathmap_indexed_cursor_stat(
        cursor, CETTA_MORK_INDEXED_CURSOR_STAT_PLAN_BUILDS,
        CETTA_RUNTIME_COUNTER_PATHMAP_INDEXED_PLAN_BUILD);
    ok &= pathmap_indexed_cursor_stat(
        cursor, CETTA_MORK_INDEXED_CURSOR_STAT_PLAN_CACHE_HITS,
        CETTA_RUNTIME_COUNTER_PATHMAP_INDEXED_PLAN_CACHE_HIT);
    ok &= pathmap_indexed_cursor_stat(
        cursor, CETTA_MORK_INDEXED_CURSOR_STAT_TRIE_SEEKS,
        CETTA_RUNTIME_COUNTER_PATHMAP_INDEXED_TRIE_SEEK);
    ok &= pathmap_indexed_cursor_stat(
        cursor, CETTA_MORK_INDEXED_CURSOR_STAT_TRIE_DESCENTS,
        CETTA_RUNTIME_COUNTER_PATHMAP_INDEXED_TRIE_DESCENT);
    ok &= pathmap_indexed_cursor_stat(
        cursor, CETTA_MORK_INDEXED_CURSOR_STAT_ATOMS_EMITTED,
        CETTA_RUNTIME_COUNTER_PATHMAP_INDEXED_SOLUTION_EMIT);
    ok &= pathmap_indexed_cursor_stat(
        cursor, CETTA_MORK_INDEXED_CURSOR_STAT_ATOMS_AGGREGATED,
        CETTA_RUNTIME_COUNTER_PATHMAP_INDEXED_SOLUTION_AGGREGATE);
    ok &= pathmap_indexed_cursor_stat(
        cursor, CETTA_MORK_INDEXED_CURSOR_STAT_REPLAY_HIT,
        CETTA_RUNTIME_COUNTER_PATHMAP_INDEXED_REPLAY_HIT);

    uint64_t frame_cells = 0;
    ok &= cetta_mork_bridge_query_cursor_indexed_stat(
        cursor, CETTA_MORK_INDEXED_CURSOR_STAT_MAX_FRAME_CELLS,
        &frame_cells);
    cetta_runtime_stats_update_max(
        CETTA_RUNTIME_COUNTER_PATHMAP_INDEXED_FRAME_CELL_PEAK, frame_cells);
    if (!ok)
        space_match_backend_clear_error();
}

static bool pathmap_local_ensure_bridge_space(PathmapLocalState *st);
static bool mork_imported_ensure_bridge_space(MorkImportedState *st);
static bool backend_rebuild_bridge(Space *s);
static uint64_t imported_logical_len(const Space *s);
static bool pathmap_local_count_conjunction(
    Space *s, Arena *a, Atom **patterns, CettaExprLen npatterns,
    const Bindings *seed, uint64_t *out_count);
static void native_candidate_exact_query(Space *s, Arena *a, Atom *query,
                                         SubstMatchSet *out);
static void imported_epoch_query_candidates(Space *s, Arena *a, Atom *query,
                                            SubstMatchSet *out);
static bool imported_bridge_query_conjunction_fast(Space *s, Arena *a,
                                                   Atom **patterns, CettaExprLen npatterns,
                                                   const Bindings *seed,
                                                   BindingSet *out,
                                                   bool indexed_only);
static bool mork_query_collect_bindings(const Bindings *bindings, void *ctx);
static bool mork_visit_collected_bindings(const BindingSet *set,
                                          CettaMorkBindingsVisitor visitor,
                                          void *ctx);
static bool imported_bridge_query_text_has_internal_vars(const char *text);
static bool imported_text_may_contain_vars(const uint8_t *text, size_t len);
static bool imported_materialize_bridge_space(Space *dst,
                                              Arena *persistent_arena,
                                              CettaMorkSpaceHandle *bridge,
                                              uint64_t *out_loaded);
static void space_query_conjunction_default(Space *s, Arena *a,
                                            Atom **patterns, CettaExprLen npatterns,
                                            const Bindings *seed,
                                            BindingSet *out);
static void imported_projection_clear(ImportedBridgeState *st);
static bool imported_storage_ensure_projection(Space *s);
static bool imported_shadow_refresh_from_projection(Space *s);
static bool bridge_space_logical_len64(const ImportedBridgeState *st,
                                       uint64_t *out_logical);
static bool pathmap_local_ensure_bridge_live(Space *s);
static bool atom_contains_he_promotable_number(const Atom *atom);
static void imported_mark_bridge_untrusted(Space *s);
static bool pathmap_local_apply_text_chunk_direct(Space *s,
                                                  const uint8_t *text,
                                                  size_t len,
                                                  bool remove_atoms,
                                                  uint64_t *out_changed);
static bool imported_bridge_packet_count_ok(uint64_t count);
static bool imported_bridge_packet_count_sum_ok(uint64_t total,
                                                uint64_t add);
static AtomId space_match_backend_candidate_atom_id_at64(
    const Space *s, CettaIndex idx);

/* The length of the ascending run of `items` that starts at `from`. */
static CettaIndex cetta_index_run_end(const CettaIndex *items, CettaIndex from,
                                      CettaIndex len) {
    CettaIndex end = from + 1u;
    while (end < len && items[end - 1u] <= items[end])
        end++;
    return end;
}

/* Candidates arrive as ascending runs, one per trie leaf: merge neighbouring
 * runs pass by pass, so k candidates in r runs cost k log r, and a sorted
 * list one scan. */
static void cetta_index_merge_runs(CettaIndex *items, CettaIndex len) {
    if (cetta_index_run_end(items, 0u, len) == len)
        return;
    if (len > SIZE_MAX / sizeof(*items))
        cetta_oom(SIZE_MAX);
    CettaIndex *spare = cetta_malloc((size_t)len * sizeof(*items));
    CettaIndex *from = items, *to = spare;
    for (;;) {
        CettaIndex runs = 0u;
        for (CettaIndex start = 0u; start < len; runs++) {
            CettaIndex middle = cetta_index_run_end(from, start, len);
            CettaIndex end = middle < len
                ? cetta_index_run_end(from, middle, len) : len;
            CettaIndex left = start, right = middle, out = start;
            while (left < middle && right < end)
                to[out++] = from[right] < from[left] ? from[right++]
                                                     : from[left++];
            while (left < middle)
                to[out++] = from[left++];
            while (right < end)
                to[out++] = from[right++];
            start = end;
        }
        CettaIndex *merged = to;
        to = from;
        from = merged;
        if (runs == 1u)
            break;
    }
    if (from != items)
        memcpy(items, from, (size_t)len * sizeof(*items));
    free(spare);
}

static CettaIndex sort_unique_cetta_index(CettaIndex *items, CettaIndex len) {
    if (!items || len <= 1)
        return len;
    cetta_index_merge_runs(items, len);
    CettaIndex w = 1;
    for (CettaIndex r = 1; r < len; r++) {
        if (items[r] != items[r - 1])
            items[w++] = items[r];
    }
    return w;
}

static void reverse_positions(CettaIndex *positions, CettaIndex count) {
    for (CettaIndex i = 0u; i < count / 2u; ++i) {
        CettaIndex other = count - i - 1u;
        CettaIndex saved = positions[i];
        positions[i] = positions[other];
        positions[other] = saved;
    }
}

/* The candidate positions of a space of an ordered kind, each once, in the
 * order its plan reads them: a priority space's by rank, a log's by
 * insertion, the oldest first or, for a stack, the newest first. */
static CettaIndex native_atoms_in_kind_order(Space *s, CettaIndex *atom_indices,
                                            CettaIndex len) {
    if (space_is_priority(s)) {
        space_priority_order_positions(s, atom_indices, len);
        return len;
    }
    len = sort_unique_cetta_index(atom_indices, len);
    if (atom_indices && space_reads_newest_first(s))
        reverse_positions(atom_indices, len);
    return len;
}

static bool imported_bridge_packet_count_ok(uint64_t count) {
    if (count > space_match_backend_packet_materialization_limit()) {
        space_match_backend_set_error(SPACE_MATCH_BACKEND_ERROR_PACKET_TOO_LARGE);
        return false;
    }
    return true;
}

static bool imported_bridge_packet_count_sum_ok(uint64_t total,
                                                uint64_t add) {
    uint64_t limit = space_match_backend_packet_materialization_limit();
    if (total > limit || add > limit - total) {
        space_match_backend_set_error(SPACE_MATCH_BACKEND_ERROR_PACKET_TOO_LARGE);
        return false;
    }
    return true;
}

static bool backend_uses_bridge_adapter(const Space *s) {
    return s && s->match_backend.kind == SPACE_ENGINE_MORK;
}

static ImportedBridgeState *backend_bridge_state(Space *s) {
    if (!s)
        return NULL;
    switch (s->match_backend.kind) {
    case SPACE_ENGINE_PATHMAP:
        return &s->match_backend.pathmap.bridge;
    case SPACE_ENGINE_MORK:
        return &s->match_backend.mork.bridge;
    default:
        return NULL;
    }
}

static const ImportedBridgeState *backend_bridge_state_const(const Space *s) {
    if (!s)
        return NULL;
    switch (s->match_backend.kind) {
    case SPACE_ENGINE_PATHMAP:
        return &s->match_backend.pathmap.bridge;
    case SPACE_ENGINE_MORK:
        return &s->match_backend.mork.bridge;
    default:
        return NULL;
    }
}

static MorkImportedState *mork_imported_state(Space *s) {
    return s ? &s->match_backend.mork : NULL;
}

static const MorkImportedState *mork_imported_state_const(const Space *s) {
    return s ? &s->match_backend.mork : NULL;
}

static SymbolId atom_head_sym(Atom *a) {
    if (a->kind == ATOM_SYMBOL) return atom_symbol_current_id(a);
    if (a->kind == ATOM_EXPR && a->expr.len > 0 &&
        a->expr.elems[0]->kind == ATOM_SYMBOL)
        return atom_symbol_current_id(a->expr.elems[0]);
    return SYMBOL_ID_NONE;
}

/* The atom id stored at an atom, marked or not: indexes are kept over atoms. */
static AtomId native_slot_atom_id(const Space *s, CettaIndex atom_index) {
    if (s->native.marked == 0u)
        return space_is_transaction_layer(s)
            ? space_match_backend_get_atom_id_at64(s, atom_index)
            : space_match_backend_candidate_atom_id_at64(s, atom_index);
    if (atom_index >= s->native.len)
        return CETTA_ATOM_ID_NONE;
    return cetta_atom_id_storage_load_bits(
        s->native.atom_ids +
            ((size_t)atom_index * cetta_atom_id_storage_width_bytes_from_bits(
                s->native.atom_id_width_bits)),
        s->native.atom_id_width_bits);
}

static void native_insert_match_trie_entry(Space *s, CettaIndex atom_idx) {
    SpaceMatchNativeState *st = &s->match_backend.native;
    disc_insert_id(st->match_trie, s->native.universe,
                   native_slot_atom_id(s, atom_idx), atom_idx);
}

static void native_insert_stree_entry(Space *s, CettaIndex atom_idx) {
    SpaceMatchNativeState *st = &s->match_backend.native;
    /* Ground-term sharing (doctrine: inner loops speak IDs, not copies): build
     * the discrimination tree directly from the interned atom_id, walking the
     * universe's compact storage, instead of materialising a fresh decoded Atom
     * per fact.  The tree only reads structure (it stores discrimination nodes,
     * not the atom), so this is byte-for-byte the same tree.  Guarded to spaces
     * without an overlay base, whose atoms would belong to a different universe
     * than s->native.universe. */
    if (s->overlay_base == NULL) {
        AtomId atom_id = native_slot_atom_id(s, atom_idx);
        if (atom_id != CETTA_ATOM_ID_NONE &&
            stree_insert_id(st->stree, s->native.universe, atom_id, atom_idx))
            return;
    }
    AtomId stored = native_slot_atom_id(s, atom_idx);
    /* The tree copies what it keeps of the atom. */
    Atom *atom = term_universe_peek_atom(s->native.universe, stored);
    if (atom)
        stree_insert(st->stree, atom, atom_idx);
}

static __attribute__((unused)) bool imported_atom_has_vars(const Atom *atom) {
    if (!atom)
        return false;
    switch (atom->kind) {
    case ATOM_VAR:
        return true;
    case ATOM_EXPR:
        for (CettaExprIndex i = 0; i < atom->expr.len; i++) {
            if (imported_atom_has_vars(atom->expr.elems[i]))
                return true;
        }
        return false;
    default:
        return false;
    }
}

static bool imported_atom_has_epoch_vars(const Atom *atom) {
    if (!atom)
        return false;
    switch (atom->kind) {
    case ATOM_VAR:
        return !cetta_frame_identity_is_none(var_epoch_suffix(atom->var_id));
    case ATOM_EXPR:
        for (CettaExprIndex i = 0; i < atom->expr.len; i++) {
            if (imported_atom_has_epoch_vars(atom->expr.elems[i]))
                return true;
        }
        return false;
    default:
        return false;
    }
}

static bool imported_atom_has_bridge_vars(const Atom *atom) {
    const char *text;
    if (!atom)
        return false;
    switch (atom->kind) {
    case ATOM_VAR:
    case ATOM_SYMBOL: {
        text = atom_symbol_bytes(atom);
        return text &&
               (strncmp(text, "$__mork_", 8) == 0 ||
                strncmp(text, "$$__mork_", 9) == 0);
    }
    case ATOM_EXPR:
        for (CettaExprIndex i = 0; i < atom->expr.len; i++) {
            if (imported_atom_has_bridge_vars(atom->expr.elems[i]))
                return true;
        }
        return false;
    default:
        return false;
    }
}

static bool imported_bridge_internal_var(const Atom *atom) {
    const char *text;
    if (!atom || atom->kind != ATOM_VAR)
        return false;
    text = atom_symbol_bytes(atom);
    return text &&
           (strncmp(text, "$__mork_", 8) == 0 ||
            strncmp(text, "$$__mork_", 9) == 0);
}

/* An atom named by its coordinate alone, as the substitution tree names its
 * leaves: the consumer matches it into its own frame. */
static void subst_matchset_push_atom(SubstMatchSet *out, CettaIndex atom_idx);

static bool subst_match_same(const SubstMatch *a, const SubstMatch *b) {
    return a->atom_idx == b->atom_idx &&
           cetta_frame_identity_eq(a->epoch, b->epoch) &&
           a->exact == b->exact &&
           bindings_eq((Bindings *)&a->bindings, (Bindings *)&b->bindings);
}

static void subst_matchset_push(SubstMatchSet *out, CettaIndex atom_idx,
                                CettaFrameIdentity epoch, const Bindings *bindings,
                                bool exact) {
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_SMSET_SOLUTIONS);
    if (out->len >= out->cap) {
        if (out->cap > UINT64_MAX / 2u) {
            fputs("CeTTa: substitution match-set capacity exhausted\n",
                  stderr);
            abort();
        }
        CettaIndex next_cap = out->cap ? out->cap * 2 : 8;
        if (next_cap > SIZE_MAX / sizeof(SubstMatch)) {
            fputs("CeTTa: substitution match-set capacity exhausted\n",
                  stderr);
            abort();
        }
        if (out->items == out->inline_items) {
            SubstMatch *next =
                cetta_malloc(sizeof(SubstMatch) * (size_t)next_cap);
            if (!next) return;
            if (out->len > 0) {
                memcpy(next, out->items,
                       sizeof(SubstMatch) * (size_t)out->len);
            }
            out->items = next;
        } else {
            SubstMatch *next = cetta_realloc(out->items, sizeof(SubstMatch) * (size_t)next_cap);
            if (!next) return;
            out->items = next;
        }
        out->cap = next_cap;
    }
    out->items[out->len].atom_idx = atom_idx;
    out->items[out->len].epoch = epoch;
    if (!bindings_clone(&out->items[out->len].bindings, bindings))
        return;
    out->items[out->len].owns_identity = cetta_frame_identity_retain(epoch);
    out->items[out->len].exact = exact;
    out->len++;
}

static void subst_matchset_push_atom(SubstMatchSet *out, CettaIndex atom_idx) {
    Bindings empty;
    bindings_init(&empty);
    subst_matchset_push(out, atom_idx, CETTA_FRAME_IDENTITY_NONE, &empty, false);
    bindings_free(&empty);
}

static void subst_match_move(SubstMatch *dst, SubstMatch *src) {
    dst->atom_idx = src->atom_idx;
    dst->epoch = src->epoch;
    dst->owns_identity = src->owns_identity;
    src->owns_identity = false;
    bindings_move(&dst->bindings, &src->bindings);
    dst->exact = src->exact;
}

static inline bool subst_match_order_le(const SubstMatch *a,
                                        const SubstMatch *b) {
    if (a->atom_idx != b->atom_idx)
        return a->atom_idx < b->atom_idx;
    return a->epoch.word <= b->epoch.word;  /* ties keep left-run order (stable) */
}

/* Stable O(n log n) sort by (atom_idx, epoch) via bottom-up merge, using the
 * ownership-transferring subst_match_move so Bindings resources are never
 * duplicated or dropped.  Replaces an insertion sort that was O(n^2) whenever
 * the discrimination-tree walk did not already emit atoms in index order --
 * which stopped holding once high-fan-out int children became hash-indexed, and
 * was never guaranteed for any match that visits variable branches. */
static void subst_matchset_sort(SubstMatch *items, CettaIndex len,
                                SubstMatch *tmp) {
    SubstMatch *src = items;
    SubstMatch *dst = tmp;
    for (CettaIndex width = 1; width < len;) {
        for (CettaIndex i = 0; i < len;) {
            CettaIndex left_len = len - i < width ? len - i : width;
            CettaIndex mid = i + left_len;
            CettaIndex right_len = len - mid < width ? len - mid : width;
            CettaIndex end = mid + right_len;
            CettaIndex a = i, b = mid, w = i;
            while (a < mid && b < end) {
                if (subst_match_order_le(&src[a], &src[b]))
                    subst_match_move(&dst[w++], &src[a++]);
                else
                    subst_match_move(&dst[w++], &src[b++]);
            }
            while (a < mid) subst_match_move(&dst[w++], &src[a++]);
            while (b < end) subst_match_move(&dst[w++], &src[b++]);
            i = end;
        }
        SubstMatch *t = src; src = dst; dst = t;
        if (width > len / 2u)
            break;
        width *= 2u;
    }
    if (src != items)
        for (CettaIndex i = 0; i < len; i++)
            subst_match_move(&items[i], &src[i]);
}

static void subst_matchset_normalize(SubstMatchSet *out) {
    if (out->len <= 1)
        return;
    if (out->len > SIZE_MAX / sizeof(SubstMatch)) {
        fputs("CeTTa: substitution match-set capacity exhausted\n", stderr);
        abort();
    }
    SubstMatch *tmp =
        cetta_malloc(sizeof(SubstMatch) * (size_t)out->len);
    if (!tmp) return;
    subst_matchset_sort(out->items, out->len, tmp);
    free(tmp);
    CettaIndex w = 1;
    for (CettaIndex r = 1; r < out->len; r++) {
        /* Compare with the last RETAINED atom, not the previous source atom.
         * Once an earlier duplicate has been removed, moving a later unique
         * atom left empties its source Bindings; r-1 is then no longer a valid
         * representative for the next duplicate run. */
        if (!subst_match_same(&out->items[r], &out->items[w - 1u])) {
            if (w != r)
                subst_match_move(&out->items[w], &out->items[r]);
            w++;
        } else {
            bindings_free(&out->items[r].bindings);
            if (out->items[r].owns_identity) {
                cetta_frame_identity_release(out->items[r].epoch);
                out->items[r].owns_identity = false;
            }
        }
    }
    out->len = w;
}

void space_match_backend_diag_normalize_subst_matches(SubstMatchSet *matches) {
    if (matches)
        subst_matchset_normalize(matches);
}

static void native_rebuild_match_trie(Space *s) {
    space_settle_marks(s);
    SpaceMatchNativeState *st = &s->match_backend.native;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_NATIVE_PATTERN_INDEX_DIRTY_REBUILD);
    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_NATIVE_PATTERN_INDEX_BUILD_OCCURRENCE,
        s->native.len);
    disc_node_free(st->match_trie);
    st->match_trie = disc_node_new();
    for (CettaIndex i = 0; st->match_trie && i < s->native.len; i++) {
        native_insert_match_trie_entry(s, i);
        if (cetta_native_memory_failed && cetta_native_memory_failed()) break;
    }
    if (cetta_native_memory_failed && cetta_native_memory_failed()) {
        disc_node_free(st->match_trie); st->match_trie = NULL;
        st->match_trie_dirty = true; return;
    }
    st->match_trie_dirty = false;
    st->match_trie_stale_occurrences = 0u;
}

static void native_ensure_match_trie(Space *s) {
    SpaceMatchNativeState *st = &s->match_backend.native;
    if (st->match_trie && !st->match_trie_dirty)
        return;
    /* A reader builds the trie under the space's maintenance lock, and
     * marks it dirty while it does, so no other reader begins in it. */
    SPACE_MAINTAIN(maintenance, s);
    /* A dirty trie holds the coordinates of atoms as they stood, so no
     * reader may begin in it, whatever pins it.  The cursors that read its
     * leaves take it with their view's atoms; every other pin is a cursor of
     * atoms or of another index, which never reads it.  It is then built
     * again for the reader that asks. */
    if (st->match_trie && st->match_trie_dirty) {
        if (st->match_trie_pins > 0u && space_pinned_index_readers(s))
            space_pinned_occurrences_detach(s);
        if (st->match_trie) {
            native_rebuild_match_trie(s);
            return;
        }
    }
    if (!st->match_trie) {
        space_settle_marks(s);
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_NATIVE_PATTERN_INDEX_COLD_BUILD);
        cetta_runtime_stats_add(
            CETTA_RUNTIME_COUNTER_NATIVE_PATTERN_INDEX_BUILD_OCCURRENCE,
            s->native.len);
        st->match_trie_dirty = true;
        st->match_trie = disc_node_new();
        for (CettaIndex i = 0; st->match_trie && i < s->native.len; i++) {
            native_insert_match_trie_entry(s, i);
            if (cetta_native_memory_failed && cetta_native_memory_failed()) break;
        }
        if (cetta_native_memory_failed && cetta_native_memory_failed()) {
            disc_node_free(st->match_trie); st->match_trie = NULL;
            st->match_trie_dirty = true; return;
        }
        st->match_trie_dirty = false;
        st->match_trie_stale_occurrences = 0u;
        /* The trie descends every bound prefix: indexes of prefixes kept
         * until now would only be maintained beside it. */
        space_path_indexes_retire_prefixes(s);
    }
}

void space_match_native_ensure_trie(Space *s) {
    if (!s || (s->overlay_base && !space_is_transaction_layer(s)) ||
        (s->match_backend.kind != SPACE_ENGINE_NATIVE &&
         s->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT))
        return;
    native_ensure_match_trie(s);
}

void space_match_native_pin_trie(Space *s) {
    if (!s)
        return;
    s->match_backend.native.match_trie_pins++;
}

void space_match_native_unpin_trie(Space *s) {
    if (!s || s->match_backend.native.match_trie_pins == 0u)
        return;
    SPACE_MAINTAIN(maintenance, s);
    SpaceMatchNativeState *st = &s->match_backend.native;
    st->match_trie_pins--;
    /* Retired head indexes wait for the last cursor that may read them. */
    if (st->match_trie_pins == 0u && st->stale_head_indexes) {
        space_head_index_free(st->stale_head_indexes);
        st->stale_head_indexes = NULL;
    }
}

static void native_ensure_stree(Space *s) {
    space_settle_marks(s);
    SpaceMatchNativeState *st = &s->match_backend.native;
    if (st->stree && !st->stree_dirty)
        return;
    SPACE_MAINTAIN(maintenance, s);
    if (!st->stree) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_NATIVE_SUBSTITUTION_INDEX_COLD_BUILD);
        cetta_runtime_stats_add(
            CETTA_RUNTIME_COUNTER_NATIVE_SUBSTITUTION_INDEX_BUILD_OCCURRENCE,
            s->native.len);
        st->stree_dirty = true;
        st->stree = cetta_malloc(sizeof(SubstTree));
        stree_init(st->stree);
        for (CettaIndex i = 0; i < s->native.len; i++)
            native_insert_stree_entry(s, i);
        st->stree_dirty = false;
        st->stree_stale_occurrences = 0u;
    } else if (st->stree_dirty) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_NATIVE_SUBSTITUTION_INDEX_DIRTY_REBUILD);
        cetta_runtime_stats_add(
            CETTA_RUNTIME_COUNTER_NATIVE_SUBSTITUTION_INDEX_BUILD_OCCURRENCE,
            s->native.len);
        stree_free(st->stree);
        stree_init(st->stree);
        for (CettaIndex i = 0; i < s->native.len; i++)
            native_insert_stree_entry(s, i);
        st->stree_dirty = false;
        st->stree_stale_occurrences = 0u;
    }
}

static void native_free(Space *s) {
    SpaceMatchNativeState *st = &s->match_backend.native;
    if (st->path_indexes || st->path_directory)
        space_path_indexes_retire(s);
    if (st->frozen || st->pinned)
        space_pinned_occurrences_detach(s);
    if (st->mark_stamps)
        space_frozen_state_free(s);
    if (st->head_index)
        space_head_index_retire(s);
    if (st->match_trie) {
        disc_node_free(st->match_trie);
        st->match_trie = NULL;
    }
    st->match_trie_dirty = false;
    st->match_trie_stale_occurrences = 0u;
    st->match_trie_pins = 0u;
    if (st->stree) {
        stree_free(st->stree);
        free(st->stree);
        st->stree = NULL;
    }
    st->stree_dirty = false;
    st->stree_stale_occurrences = 0u;
}

static void native_note_add(Space *s, AtomId atom_id, Atom *atom,
                            CettaIndex atom_idx) {
    SpaceMatchNativeState *st = &s->match_backend.native;
    if (st->path_indexes)
        space_path_indexes_note_add(s, atom_id, atom_idx);
    if (st->head_index)
        space_head_index_note_add(s, atom_id, atom_idx);
    if (st->match_trie && !st->match_trie_dirty) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_NATIVE_PATTERN_INDEX_INCREMENTAL_ADD);
        disc_insert_id(st->match_trie, s->native.universe, atom_id,
                       atom_idx);
    }
    if (st->stree && !st->stree_dirty) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_NATIVE_SUBSTITUTION_INDEX_INCREMENTAL_ADD);
        if (atom) {
            stree_insert(st->stree, atom, atom_idx);
        } else {
            /* Stable AtomId appends, including synchronized PathMap shadow
             * appends, can extend the live tree without rebuilding it. */
            native_insert_stree_entry(s, atom_idx);
        }
    }
}

static void native_note_remove(Space *s) {
    SpaceMatchNativeState *st = &s->match_backend.native;
    space_path_indexes_retire(s);
    space_head_index_retire(s);
    (void)s;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_NATIVE_MATCH_INDEX_REMOVE_NOTE);
    if ((st->match_trie && !st->match_trie_dirty) ||
        (st->stree && !st->stree_dirty)) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_NATIVE_MATCH_INDEX_REMOVE_DIRTY_TRANSITION);
    }
    st->match_trie_dirty = true;
    st->stree_dirty = true;
    st->match_trie_stale_occurrences = 0u;
    st->stree_stale_occurrences = 0u;
}

static bool stable_occurrence_transport_is_valid(
        const SpaceStableOccurrenceTransport *transport) {
    if (!transport ||
        (!transport->source_to_target && transport->source_len != 0u) ||
        transport->target_len > transport->source_len) {
        return false;
    }
    CettaIndex next_target = 0u;
    for (CettaIndex source = 0u;
         source < transport->source_len; source++) {
        CettaIndex target = transport->source_to_target[source];
        if (target == SPACE_OCCURRENCE_COORDINATE_REMOVED)
            continue;
        if (target != next_target)
            return false;
        next_target++;
    }
    return next_target == transport->target_len;
}

static bool native_stale_index_requires_rebuild(
        CettaCount stale, CettaCount removed, CettaCount target_len) {
    if (removed > UINT64_MAX - stale)
        return true;
    return stale + removed >= target_len;
}

static SpaceBackendBatchResult
native_transport_stable_occurrence_coordinates(
        Space *s, const SpaceStableOccurrenceTransport *transport) {
    if (!s || !stable_occurrence_transport_is_valid(transport) ||
        transport->source_len != s->native.len) {
        return SPACE_BACKEND_BATCH_ERROR;
    }

    SpaceMatchNativeState *st = &s->match_backend.native;
    CettaCount removed = transport->source_len - transport->target_len;
    /* Candidate cursors own their positions and pinned atoms. A prefix
     * contraction retires only the live derived path indexes. */
    space_path_indexes_transport(s, transport->source_to_target,
                                 transport->source_len, transport->target_len);
    /* The head index is rebuilt by its next reader: a contraction comes once
     * per as many removals as the atoms it keeps. */
    space_head_index_retire(s);

    /* Small spaces are queried linearly.  Releasing an old realized tree is
     * both exact and better than retaining dead structural branches that no
     * future small-space query would visit. */
    if (transport->target_len <= MATCH_TRIE_THRESHOLD &&
        st->match_trie_pins == 0u) {
        if (st->match_trie) {
            disc_node_free(st->match_trie);
            st->match_trie = NULL;
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_NATIVE_STALE_INDEX_SMALL_SPACE_RELEASE);
        }
        st->match_trie_dirty = false;
        st->match_trie_stale_occurrences = 0u;
        if (st->stree) {
            stree_free(st->stree);
            free(st->stree);
            st->stree = NULL;
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_NATIVE_STALE_INDEX_SMALL_SPACE_RELEASE);
        }
        st->stree_dirty = false;
        st->stree_stale_occurrences = 0u;
        return SPACE_BACKEND_BATCH_APPLIED;
    }

    if (st->match_trie && !st->match_trie_dirty &&
        st->match_trie_pins == 0u) {
        if (native_stale_index_requires_rebuild(
                st->match_trie_stale_occurrences, removed,
                transport->target_len)) {
            st->match_trie_dirty = true;
            st->match_trie_stale_occurrences = 0u;
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_NATIVE_STALE_INDEX_AMORTIZED_REBUILD);
        } else {
            CettaCount removed_leaves = disc_transport_stable_coordinates(
                st->match_trie, transport->source_to_target,
                transport->source_len);
            st->match_trie_stale_occurrences += removed_leaves;
            cetta_runtime_stats_add(
                CETTA_RUNTIME_COUNTER_SPACE_STABLE_COORDINATE_TRANSPORT_REMOVED_LEAF,
                removed_leaves);
        }
    }

    if (st->stree && !st->stree_dirty) {
        if (native_stale_index_requires_rebuild(
                st->stree_stale_occurrences, removed,
                transport->target_len)) {
            st->stree_dirty = true;
            st->stree_stale_occurrences = 0u;
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_NATIVE_STALE_INDEX_AMORTIZED_REBUILD);
        } else {
            CettaCount removed_leaves = stree_transport_stable_coordinates(
                st->stree, transport->source_to_target,
                transport->source_len);
            st->stree_stale_occurrences += removed_leaves;
            cetta_runtime_stats_add(
                CETTA_RUNTIME_COUNTER_SPACE_STABLE_COORDINATE_TRANSPORT_REMOVED_LEAF,
                removed_leaves);
        }
    }
    return SPACE_BACKEND_BATCH_APPLIED;
}

/* Whether a stored coordinate meets a query atom, as match decides: the
 * interned atom, kind-strict so interning does not collapse 1 and 1.0, or
 * a number of another kind equal by the matcher's rule.  Counts read it as
 * the answer, so it is exact, never a candidate test. */
static bool native_stored_coordinate_matches(const TermUniverse *universe,
                                            AtomId stored, Atom *query) {
    /* A float meets by value as the matcher compares it, where interned
     * identity parts from value: -0.0 is 0.0 though interned apart, and a
     * NaN, identical to itself, meets nothing. */
    if (query && query->kind == ATOM_GROUNDED &&
        query->ground.gkind == GV_FLOAT)
        return universe && tu_kind(universe, stored) == ATOM_GROUNDED &&
            match_stored_grounded_equal(query, universe, stored);
    if (term_universe_atom_id_eq(universe, stored, query))
        return true;
    /* Representation inequality cannot refute an opaque resource viewed
     * through a private world. Scalar index coordinates keep their fast
     * comparison; other closed coordinates use the same view as matching. */
    if (universe && query && !space_atom_is_exact_indexable(query)) {
        Atom *candidate = term_universe_peek_atom(universe, stored);
        return candidate && atom_eq_with_resolved_spaces(query, candidate);
    }
    return (universe && query && query->kind == ATOM_GROUNDED &&
         tu_kind(universe, stored) == ATOM_GROUNDED &&
         tu_ground_kind(universe, stored) != query->ground.gkind &&
         match_stored_grounded_equal(query, universe, stored));
}

static bool match_space_atom_epoch(Space *s, CettaIndex atom_idx, Atom *query,
                                   Bindings *b, Arena *a, CettaFrameIdentity epoch) {
    if (!s || !query || !b || atom_idx >= s->native.len)
        return false;
    /* The selector names a local candidate atom. An overlay offset or the
     * bridge's public iteration order may name a different occurrence. */
    AtomId atom_id = space_match_backend_candidate_atom_id_at64(s, atom_idx);
    return match_atoms_atom_id_epoch(query, s->native.universe, atom_id, b, a, epoch);
}

/* Match QUERY against atom IDX and keep the atom, if it matches, with its
 * bindings marked final.  A consumer that matched the same pair again would
 * repeat the work and could reject a value this match bound atomically: a
 * NaN, unequal to itself in HE, met again as its own occurrence. */
static void native_push_matched_atom(Space *s, Arena *a, Atom *query,
                                    CettaIndex idx, SubstMatchSet *out) {
    CETTA_FRAME_IDENTITY_SCOPE(frame_identity_scope);
    CettaFrameIdentity epoch = cetta_frame_identity_scope_fresh(&frame_identity_scope);
    Bindings b;
    bindings_init(&b);
    if (match_space_atom_epoch(s, idx, query, &b, a, epoch))
        subst_matchset_push(out, idx, epoch, &b, true);
    bindings_free(&b);
}

static bool imported_bridge_add_atom_bytes(CettaMorkSpaceHandle *bridge_space,
                                           const uint8_t *expr_bytes,
                                           size_t expr_len) {
    return bridge_space && expr_bytes &&
           cetta_mork_bridge_space_add_expr_bytes(bridge_space, expr_bytes,
                                                  expr_len, NULL);
}

static bool imported_bridge_add_atom_structural(Arena *scratch,
                                                CettaMorkSpaceHandle *bridge_space,
                                                const TermUniverse *universe,
                                                AtomId atom_id,
                                                Atom *fallback_atom) {
    uint8_t *packet = NULL;
    size_t packet_len = 0;
    uint8_t *expr_bytes = NULL;
    size_t expr_len = 0;
    const char *encode_error = NULL;
    bool ok = false;

    if (bridge_space && universe && tu_hdr(universe, atom_id)) {
        ok = cetta_mm2_atom_id_to_bridge_expr_packet(
            scratch, universe, atom_id, &packet, &packet_len, &encode_error);
    } else if (bridge_space && fallback_atom) {
        ok = cetta_mm2_atom_to_bridge_expr_packet(
            scratch, fallback_atom, &packet, &packet_len, &encode_error);
    } else if (bridge_space && universe && atom_id != CETTA_ATOM_ID_NONE) {
        Atom *decoded = term_universe_peek_atom(universe, atom_id);
        if (decoded) {
            ok = cetta_mm2_atom_to_bridge_expr_packet(
                scratch, decoded, &packet, &packet_len, &encode_error);
        }
    }

    if (ok) {
        ok = cetta_mork_bridge_space_normalize_expr_packet(
            bridge_space, packet, packet_len, &expr_bytes, &expr_len);
    }
    free(packet);
    if (ok && imported_bridge_add_atom_bytes(
                  bridge_space, expr_bytes, expr_len)) {
        cetta_mork_bridge_bytes_free(expr_bytes, expr_len);
        return true;
    }
    cetta_mork_bridge_bytes_free(expr_bytes, expr_len);
    return false;
}

static bool imported_bridge_add_atom_contextual_exact(Arena *scratch,
                                                      CettaMorkSpaceHandle *bridge_space,
                                                      const TermUniverse *universe,
                                                      AtomId atom_id) {
    uint8_t *packet = NULL;
    size_t packet_len = 0;
    uint8_t *expr_bytes = NULL;
    uint8_t *context_bytes = NULL;
    size_t expr_len = 0;
    size_t context_len = 0;
    const char *encode_error = NULL;
    bool ok = false;

    if (!bridge_space || !universe || !tu_hdr(universe, atom_id))
        return false;

    ok = cetta_mm2_atom_id_to_contextual_bridge_expr_packet(
        scratch, universe, atom_id, &packet, &packet_len, &context_bytes,
        &context_len, &encode_error);
    if (ok) {
        ok = cetta_mork_bridge_space_normalize_expr_packet(
            bridge_space, packet, packet_len, &expr_bytes, &expr_len);
    }
    free(packet);
    if (ok) {
        ok = cetta_mork_bridge_space_add_contextual_exact_expr_bytes(
            bridge_space, expr_bytes, expr_len, context_bytes, context_len, NULL);
    }
    cetta_mork_bridge_bytes_free(expr_bytes, expr_len);
    free(context_bytes);
    return ok;
}

static bool imported_bridge_add_atom_contextual_exact_atom(
    Arena *scratch,
    CettaMorkSpaceHandle *bridge_space,
    Atom *atom) {
    uint8_t *packet = NULL;
    size_t packet_len = 0;
    uint8_t *expr_bytes = NULL;
    uint8_t *context_bytes = NULL;
    size_t expr_len = 0;
    size_t context_len = 0;
    const char *encode_error = NULL;
    bool ok = false;

    if (bridge_space && atom) {
        ok = cetta_mm2_atom_to_contextual_bridge_expr_packet(
            scratch, atom, &packet, &packet_len, &context_bytes,
            &context_len, &encode_error);
    }
    if (ok) {
        ok = cetta_mork_bridge_space_normalize_expr_packet(
            bridge_space, packet, packet_len, &expr_bytes, &expr_len);
    }
    free(packet);

    if (ok && cetta_mork_bridge_space_add_contextual_exact_expr_bytes(
                  bridge_space, expr_bytes, expr_len, context_bytes,
                  context_len, NULL)) {
        cetta_mork_bridge_bytes_free(expr_bytes, expr_len);
        free(context_bytes);
        return true;
    }
    cetta_mork_bridge_bytes_free(expr_bytes, expr_len);
    free(context_bytes);
    return false;
}

static bool imported_bridge_remove_atom_structural(Arena *scratch,
                                                   CettaMorkSpaceHandle *bridge_space,
                                                   const TermUniverse *universe,
                                                   AtomId atom_id,
                                                   Atom *fallback_atom,
                                                   uint64_t *out_removed) {
    uint8_t *packet = NULL;
    size_t packet_len = 0;
    uint8_t *expr_bytes = NULL;
    size_t expr_len = 0;
    const char *encode_error = NULL;
    bool ok = false;

    if (bridge_space && universe && tu_hdr(universe, atom_id)) {
        ok = cetta_mm2_atom_id_to_bridge_expr_packet(
            scratch, universe, atom_id, &packet, &packet_len, &encode_error);
    } else if (bridge_space && fallback_atom) {
        ok = cetta_mm2_atom_to_bridge_expr_packet(
            scratch, fallback_atom, &packet, &packet_len, &encode_error);
    } else if (bridge_space && universe && atom_id != CETTA_ATOM_ID_NONE) {
        Atom *decoded = term_universe_peek_atom(universe, atom_id);
        if (decoded) {
            ok = cetta_mm2_atom_to_bridge_expr_packet(
                scratch, decoded, &packet, &packet_len, &encode_error);
        }
    }

    if (ok) {
        ok = cetta_mork_bridge_space_normalize_expr_packet(
            bridge_space, packet, packet_len, &expr_bytes, &expr_len);
    }
    free(packet);
    if (ok && cetta_mork_bridge_space_remove_expr_bytes(
                  bridge_space, expr_bytes, expr_len, out_removed)) {
        cetta_mork_bridge_bytes_free(expr_bytes, expr_len);
        return true;
    }
    cetta_mork_bridge_bytes_free(expr_bytes, expr_len);
    return false;
}

static Atom *imported_opening_restore_source_vars(Arena *a, Atom *atom,
                                                  bool *changed);

static bool imported_bridge_remove_atom_contextual_exact(Arena *scratch,
                                                         CettaMorkSpaceHandle *bridge_space,
                                                         const TermUniverse *universe,
                                                         AtomId atom_id,
                                                         uint64_t *out_removed) {
    uint8_t *packet = NULL;
    size_t packet_len = 0;
    uint8_t *expr_bytes = NULL;
    uint8_t *context_bytes = NULL;
    size_t expr_len = 0;
    size_t context_len = 0;
    const char *encode_error = NULL;
    bool ok = false;

    if (bridge_space && universe && tu_hdr(universe, atom_id)) {
        Atom *decoded = term_universe_get_atom(universe, atom_id);
        bool restored = false;
        Atom *source_atom = decoded
            ? imported_opening_restore_source_vars(
                  scratch, decoded, &restored)
            : NULL;
        if (!source_atom) {
            ok = false;
        } else if (restored) {
            ok = cetta_mm2_atom_to_contextual_bridge_expr_packet(
                scratch, source_atom, &packet, &packet_len, &context_bytes,
                &context_len, &encode_error);
        } else {
            ok = cetta_mm2_atom_id_to_contextual_bridge_expr_packet(
                scratch, universe, atom_id, &packet, &packet_len,
                &context_bytes, &context_len, &encode_error);
        }
    }

    if (ok) {
        ok = cetta_mork_bridge_space_normalize_expr_packet(
            bridge_space, packet, packet_len, &expr_bytes, &expr_len);
    }
    free(packet);
    if (ok && cetta_mork_bridge_space_remove_contextual_exact_expr_bytes(
                  bridge_space, expr_bytes, expr_len, context_bytes,
                  context_len, out_removed)) {
        cetta_mork_bridge_bytes_free(expr_bytes, expr_len);
        free(context_bytes);
        return true;
    }
    cetta_mork_bridge_bytes_free(expr_bytes, expr_len);
    free(context_bytes);
    return false;
}

static bool imported_bridge_remove_atom_contextual_exact_atom(Arena *scratch,
                                                              CettaMorkSpaceHandle *bridge_space,
                                                              Atom *atom,
                                                              uint64_t *out_removed) {
    uint8_t *packet = NULL;
    size_t packet_len = 0;
    uint8_t *expr_bytes = NULL;
    uint8_t *context_bytes = NULL;
    size_t expr_len = 0;
    size_t context_len = 0;
    const char *encode_error = NULL;
    bool ok = false;

    if (bridge_space && atom) {
        bool restored = false;
        Atom *source_atom = imported_opening_restore_source_vars(
            scratch, atom, &restored);
        if (!source_atom)
            return false;
        ok = cetta_mm2_atom_to_contextual_bridge_expr_packet(
            scratch, source_atom, &packet, &packet_len, &context_bytes,
            &context_len, &encode_error);
    }
    if (ok) {
        ok = cetta_mork_bridge_space_normalize_expr_packet(
            bridge_space, packet, packet_len, &expr_bytes, &expr_len);
    }
    free(packet);

    if (ok && cetta_mork_bridge_space_remove_contextual_exact_expr_bytes(
                  bridge_space, expr_bytes, expr_len, context_bytes,
                  context_len, out_removed)) {
        cetta_mork_bridge_bytes_free(expr_bytes, expr_len);
        free(context_bytes);
        return true;
    }
    cetta_mork_bridge_bytes_free(expr_bytes, expr_len);
    free(context_bytes);
    return false;
}

static bool imported_bridge_contains_atom_structural(Arena *scratch,
                                                     CettaMorkSpaceHandle *bridge_space,
                                                     Atom *atom,
                                                     bool *out_found) {
    uint8_t *packet = NULL;
    size_t packet_len = 0;
    uint8_t *expr_bytes = NULL;
    size_t expr_len = 0;
    const char *encode_error = NULL;
    bool ok = false;

    if (out_found)
        *out_found = false;
    if (!scratch || !bridge_space || !atom)
        return false;

    ok = cetta_mm2_atom_to_bridge_expr_packet(
        scratch, atom, &packet, &packet_len, &encode_error);
    if (ok) {
        ok = cetta_mork_bridge_space_normalize_expr_packet(
            bridge_space, packet, packet_len, &expr_bytes, &expr_len);
    }
    free(packet);
    if (!ok) {
        cetta_mork_bridge_bytes_free(expr_bytes, expr_len);
        return false;
    }

    ok = cetta_mork_bridge_space_contains_expr_bytes(
        bridge_space, expr_bytes, expr_len, out_found);
    cetta_mork_bridge_bytes_free(expr_bytes, expr_len);
    return ok;
}

static void imported_binding_set_to_exact_matches(SubstMatchSet *out,
                                                  const BindingSet *matches) {
    smset_init(out);
    if (!matches)
        return;
    for (CettaIndex i = 0; i < matches->len; i++)
        subst_matchset_push(out, 0, CETTA_FRAME_IDENTITY_NONE, &matches->items[i], true);
}

static bool native_cold_flat_candidates(
    Space *space, Atom *pattern, CettaIndex **out, CettaIndex *count,CettaIndex *allocated);

static bool native_head_candidates(Space *s, Atom *pattern, CettaIndex **out, CettaIndex *count) {
    CettaSpaceHeadCursor cursor;
    if (!space_head_index_open(s, pattern, &cursor)) return false;
    CettaIndex *rows = NULL, length = 0u, capacity = 0u, row;
    while (space_head_index_next(&cursor, s->native.len, NULL, 0u, &row)) {
        if (length == capacity) {
            if (capacity > SIZE_MAX / sizeof(*rows) / 2u) { free(rows); return false; }
            capacity = capacity ? capacity * 2u : 16u;
            rows = cetta_realloc(rows, (size_t)capacity * sizeof(*rows));
        }
        rows[length++] = row;
    }
    *out = rows;
    *count = length;
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_CANDIDATES, length);
    return true;
}

static CettaIndex native_candidates(Space *s, Atom *pattern, CettaIndex **out);
static CettaIndex native_candidates_atoms(Space *s, Atom *pattern,
                                         CettaIndex **out);

bool space_match_native_exact_occurrences(Space *s, Atom *pattern,
                                          CettaIndex **out, CettaIndex *count) {
    space_dense_settle_for_pattern(s, pattern);
    if (!s || !pattern || !out || !count || pattern->kind != ATOM_EXPR ||
        atom_has_vars(pattern) || !space_atom_is_exact_indexable(pattern) ||
        !space_match_ground_pattern_matches_by_identity(pattern))
        return false;
    /* The certificate and the occurrences read one state of the space. */
    CETTA_SCOPED_SPACE_MATCHES(exact_occurrences, s, pattern);
    if (!space_exact_frontier_certified(s, pattern))
        return false;
    *count = space_exact_index_occurrences64(s, pattern, out);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_EXACT_OCCURRENCES);
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_CANDIDATES,
                            *count);
    return true;
}

/* Candidates while atoms are marked: the match trie answers atoms, so marked
 * atoms are dropped and the rest renumbered to logical positions.  The exact
 * index follows the marks and answers physical slots alike; the cold
 * and path selectors, which answer atoms of their own snapshot, wait for the
 * marks to be settled. */
static __attribute__((noinline)) CettaIndex native_candidates_marked(
    Space *s, Atom *pattern, CettaIndex **out) {
    SpaceMatchNativeState *st = &s->match_backend.native;
    CettaIndex live = s->native.len - s->native.marked;
    if ((pattern && pattern->kind == ATOM_VAR) ||
        space_match_reads_occurrences(s, live)) {
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_CANDIDATES,
                                live);
        *out = cetta_malloc(sizeof(CettaIndex) * (live ? live : 1));
        for (CettaIndex i = 0; i < live; i++) (*out)[i] = i;
        return live;
    }
    CettaIndex exact_count = 0u;
    if (space_match_native_exact_occurrences(s, pattern, out, &exact_count))
        return space_marks_physical_to_logical(s, *out, exact_count);
    /* A position index already serving this shape answers before the trie
     * is asked for: it may still hold atoms marked since, which the
     * contraction to logical positions drops; a trie gone stale is rebuilt
     * from atoms read in place, which settles the marks first. */
    CettaIndex path_count = 0u;
    if (space_has_marks(s) &&
        space_path_index_existing_candidates(s, pattern, out, &path_count)) {
        path_count = space_marks_physical_to_logical(s, *out, path_count);
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_CANDIDATES,
                                path_count);
        return path_count;
    }
    native_ensure_match_trie(s);
    if (!space_has_marks(s))
        return native_candidates_atoms(s, pattern, out);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_TRIE_LOOKUP);
    CettaIndex ncand = 0, ccand = 0;
    disc_lookup(st->match_trie, pattern, out, &ncand, &ccand);
    if (ncand > 1 && space_occurrences_in_kind_order(s)) {
        ncand = sort_unique_cetta_index(*out, ncand);
    }
    ncand = space_marks_physical_to_logical(s, *out, ncand);
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_CANDIDATES, ncand);
    return ncand;
}

/* The logical positions a pattern may match.  A priority space finds them
 * by its order, where it can search for the pattern, or by an index that
 * hands over fewer (space_priority_candidates); any other kind as its index
 * has them. */
static CettaIndex native_candidates(Space *s, Atom *pattern, CettaIndex **out) {
    CettaIndex count = 0u;
    if (space_is_priority(s) && out &&
        space_priority_candidates(s, pattern, out, &count))
        return count;
    /* Ground lookups include the open keys in their original order. */
    if (space_is_map(s) && out &&
        !space_match_reads_occurrences(s, s->native.len - s->native.marked) &&
        space_map_candidates(s, pattern, out, &count))
        return count;
    return native_candidates_atoms(s, pattern, out);
}

static CettaIndex native_candidates_atoms(Space *s, Atom *pattern,
                                         CettaIndex **out) {
    SpaceMatchNativeState *st = &s->match_backend.native;
    if (__builtin_expect(s->native.marked != 0u, 0))
        return native_candidates_marked(s, pattern, out);
    /* A root variable matches every visible occurrence.  Its complete
       candidate frontier is therefore the space itself; discrimination can
       neither prune that frontier nor replace duplicate occurrences with a
       representative. */
    if ((pattern && pattern->kind == ATOM_VAR) ||
        space_match_reads_occurrences(s, s->native.len)) {
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_CANDIDATES,
                                s->native.len);
        *out = cetta_malloc(sizeof(CettaIndex) * (s->native.len ? s->native.len : 1));
        for (CettaIndex i = 0; i < s->native.len; i++) (*out)[i] = i;
        return s->native.len;
    }
    CettaIndex exact_count = 0u;
    if (space_match_native_exact_occurrences(s, pattern, out, &exact_count))
        return exact_count;
    CettaIndex cold_count = 0u;
    if (s->native.len > MATCH_TRIE_THRESHOLD &&
        native_head_candidates(s, pattern, out, &cold_count))
        return cold_count;
    bool leads = space_path_index_leads(pattern);
    if (leads && space_path_index_may_select(pattern) &&
        space_path_index_candidates(s, pattern, out, &cold_count)) {
        space_match_native_note_indexed_query(s);
        return cold_count;
    }
    if (space_match_native_try_cold_candidates(s, pattern, out, &cold_count, NULL))
        return cold_count;
    if (!leads && space_path_index_may_select(pattern) &&
        space_path_index_candidates(s, pattern, out, &cold_count))
        return cold_count;
    /* A pattern that binds a prefix after its head reads the index of that
     * prefix over the head's atoms, where the trie would hold every atom of
     * the space to descend it; a space that has its trie keeps reading it. */
    if (!st->match_trie &&
        space_path_index_prefix_candidates(s, pattern, true, out, &cold_count)) {
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_CANDIDATES,
                                cold_count);
        return cold_count;
    }
    native_ensure_match_trie(s);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_TRIE_LOOKUP);
    CettaIndex ncand = 0, ccand = 0;
    disc_lookup(st->match_trie, pattern, out, &ncand, &ccand);
    if (ncand > 1 && space_occurrences_in_kind_order(s)) {
        ncand = sort_unique_cetta_index(*out, ncand);
    }
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_CANDIDATES, ncand);
    return ncand;
}

static bool native_pattern_is_flat_linear(Atom *pattern) {
    if (!pattern || pattern->kind != ATOM_EXPR ||
        pattern->expr.len == 0u) {
        return false;
    }
    if ((size_t)pattern->expr.len >
        SIZE_MAX / sizeof(VarId)) {
        return false;
    }
    VarId *seen = cetta_malloc(
        (size_t)pattern->expr.len * sizeof(*seen));
    if (!seen) return false;
    size_t seen_len = 0u;
    bool admissible = true;
    for (CettaExprIndex index = 0u;
         index < pattern->expr.len; index++) {
        Atom *item = pattern->expr.elems[index];
        if (!item) {
            admissible = false;
            break;
        }
        if (item->kind != ATOM_VAR) {
            if (atom_has_vars(item) ||
                !stree_query_within_expansion_budget(item)) {
                admissible = false;
                break;
            }
            continue;
        }
        for (size_t previous = 0u;
             previous < seen_len; previous++) {
            if (var_id_eq(seen[previous], item->var_id)) {
                admissible = false;
                break;
            }
        }
        if (!admissible)
            break;
        seen[seen_len++] = item->var_id;
    }
    free(seen);
    return admissible;
}

/* A cold selective flat query need not retain an index of every term in
 * the space. This is only a refutation filter: correlated stored variables
 * and opaque representations remain candidates for the canonical matcher.
 * Occurrences keep their source order, including repeated immutable ids. */
static bool native_cold_flat_candidates(
    Space *space, Atom *pattern, CettaIndex **out, CettaIndex *count,CettaIndex *allocated) {
    if (!space || !pattern || !out || !count || !space->native.universe ||
        space->overlay_base || atom_structural_may_have_list_carrier(pattern) ||
        !native_pattern_is_flat_linear(pattern))
        return false;
    bool rigid = false;
    for (CettaExprIndex column = 0u; column < pattern->expr.len; column++) {
        Atom *item = pattern->expr.elems[column];
        if (item->kind == ATOM_VAR)
            continue;
        if (item->kind != ATOM_SYMBOL &&
            (item->kind != ATOM_GROUNDED ||
             (item->ground.gkind != GV_INT && item->ground.gkind != GV_FLOAT &&
              item->ground.gkind != GV_BOOL && item->ground.gkind != GV_STRING)))
            return false;
        rigid = true;
    }
    if (!rigid)
        return false;
    /* A symbol's record is made once, so a stored part is the symbol
     * exactly when it is that record: each fixed symbol's id, found once,
     * decides its column, and one the universe never made matches no
     * ground atom. */
    enum { NATIVE_COLD_ID_COLUMNS = 32u };
    AtomId symbol_ids[NATIVE_COLD_ID_COLUMNS];
    for (CettaExprIndex column = 0u;
         column < pattern->expr.len && column < NATIVE_COLD_ID_COLUMNS; column++) {
        Atom *item = pattern->expr.elems[column];
        symbol_ids[column] = item->kind == ATOM_SYMBOL
            ? term_universe_lookup_atom_id(space->native.universe, item)
            : CETTA_ATOM_ID_NONE;
    }
    CettaIndex *indices = NULL;
    CettaIndex length = 0u, capacity = 0u;
    const TermUniverse *universe = space->native.universe;
    for (CettaIndex position = 0u; position < space->native.len; position++) {
        AtomId id = space_get_atom_id_at64(space, position);
        const CettaTermHdr *header = tu_hdr(universe, id);
        /* An atom holding variables is read as a ground atom is, a stored
         * variable or private carrier in a column standing for anything;
         * a variable atom, an atom without a stored header, or one whose head
         * is a carrier spelling another shape is offered unread. */
        bool open = !header || (header->aux32 & CETTA_TERM_HDR_HAS_VARS);
        bool candidate = !header || header->tag == ATOM_VAR ||
            (open && header->tag == ATOM_EXPR &&
             (header->aux32 & CETTA_TERM_HDR_DATA_MASK) != 0u &&
             tu_internal_tag(universe,
                             tu_child_from_header(universe, header, 0u)) != 0);
        if (!candidate && header->tag == ATOM_EXPR &&
            (header->aux32 & CETTA_TERM_HDR_DATA_MASK) == pattern->expr.len) {
            candidate = true;
            for (CettaExprIndex column = 0u; column < pattern->expr.len; column++) {
                Atom *item = pattern->expr.elems[column];
                if (item->kind == ATOM_VAR)
                    continue;
                AtomId child = tu_child_from_header(universe, header, column);
                if (open && child != CETTA_ATOM_ID_NONE) {
                    const CettaTermHdr *part = tu_hdr(universe, child);
                    if (!part || part->tag == ATOM_VAR ||
                        tu_internal_tag(universe, child) != 0)
                        continue;
                }
                if (child == CETTA_ATOM_ID_NONE ||
                    (item->kind == ATOM_SYMBOL && column < NATIVE_COLD_ID_COLUMNS
                         ? child != symbol_ids[column]
                         : !native_stored_coordinate_matches(universe, child,
                                                              item))) {
                    candidate = false;
                    break;
                }
            }
        }
        if (!candidate)
            continue;
        if (length == capacity) {
            if (capacity > SIZE_MAX / sizeof(*indices) / 2u) {
                free(indices);
                return false;
            }
            capacity = capacity ? capacity * 2u : 16u;
            CettaIndex *grown = cetta_realloc(indices, (size_t)capacity * sizeof(*indices));
            if (!grown) { free(indices); return false; }
            indices = grown;
        }
        indices[length++] = position;
    }
    *out = indices;
    *count = length;
    if(allocated)*allocated=capacity;
    return true;
}

enum { NATIVE_COLD_FLAT_SCAN_LIMIT = 4u };

bool space_match_native_try_cold_candidates(
    Space *space, Atom *pattern, CettaIndex **out, CettaIndex *count,CettaIndex *capacity) {
    space_dense_settle_for_pattern(space, pattern);
    if (!space || !out || !count ||
        (space->match_backend.kind != SPACE_ENGINE_NATIVE &&
         space->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT))
        return false;
    SpaceMatchNativeState *state = &space->match_backend.native;
    if (state->match_trie || state->cold_flat_scans >= NATIVE_COLD_FLAT_SCAN_LIMIT ||
        !native_cold_flat_candidates(space, pattern, out, count,capacity))
        return false;
    state->cold_flat_scans++;
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_CANDIDATES, *count);
    return true;
}

/* A query read from a position index before any cold scan spends the cold
 * allowance as that scan would have: aggregate views share the allowance and
 * decide by it when the space has become warm. */
void space_match_native_note_indexed_query(Space *space) {
    if (!space || (space->match_backend.kind != SPACE_ENGINE_NATIVE &&
                   space->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT))
        return;
    SpaceMatchNativeState *state = &space->match_backend.native;
    if (!state->match_trie && state->cold_flat_scans < NATIVE_COLD_FLAT_SCAN_LIMIT)
        state->cold_flat_scans++;
}

/* Aggregate views and ordinary matches share the same cold-scan allowance.
 * A one-shot fold retains its compact scan; repeated bound probes demand the
 * maintained access path instead of rescanning the entire space per binding. */
static bool native_count_index_ready(Space *space, bool has_rigid_coordinate) {
    SpaceMatchNativeState *state = &space->match_backend.native;
    if (state->match_trie && !state->match_trie_dirty)
        return true;
    if (!has_rigid_coordinate ||
        space_match_reads_occurrences(space, space->native.len))
        return false;
    if (!state->match_trie && state->cold_flat_scans < NATIVE_COLD_FLAT_SCAN_LIMIT) {
        state->cold_flat_scans++;
        return false;
    }
    native_ensure_match_trie(space);
    return state->match_trie && !state->match_trie_dirty;
}

static bool native_count_rigid_occurrences(
        SpaceMatchNativeState *state, const Atom *pattern,
        uint64_t *count, CettaIndex *examined) {
    CettaIndex occurrences = 0u;
    if (!state || !state->match_trie || state->match_trie_dirty ||
        !pattern || atom_has_vars(pattern) ||
        !disc_count_rigid_exact_path(
            state->match_trie, pattern, &occurrences)) {
        return false;
    }
    *count = (uint64_t)occurrences;
    /* The leaf multiplicity is consumed as one aggregate; no candidate atom is
     * decoded or matched individually. */
    *examined = 0u;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_MATCH_NATIVE_TRIE_LOOKUP);
    return true;
}

static bool native_count_rigid_expression_coordinates(
        SpaceMatchNativeState *state, Atom *const *coordinates,
        CettaExprLen coordinate_count,
        uint64_t *count, CettaIndex *examined) {
    CettaIndex occurrences = 0u;
    if (!state || !state->match_trie || state->match_trie_dirty ||
        !coordinates || coordinate_count == 0u ||
        !disc_count_rigid_exact_expression_coordinates(
            state->match_trie, coordinates, coordinate_count,
            &occurrences)) {
        return false;
    }
    *count = (uint64_t)occurrences;
    *examined = 0u;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_MATCH_NATIVE_TRIE_LOOKUP);
    return true;
}

static bool native_count_flat_expression_coordinates(
        SpaceMatchNativeState *state, Atom *const *coordinates,
        CettaExprLen coordinate_count,
        uint64_t *count, CettaIndex *examined) {
    CettaIndex occurrences = 0u;
    if (!state || !state->match_trie || state->match_trie_dirty ||
        !disc_count_flat_expression_coordinates(
            state->match_trie, coordinates, coordinate_count, &occurrences))
        return false;
    *count = occurrences;
    /* No AtomId atom was examined. Trie branch visits are still real work. */
    *examined = 0u;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_TRIE_LOOKUP);
    return true;
}

/*
 * For a flat linear query and a ground stored expression, matching reduces
 * to positional equality at every non-variable column.  Variables are
 * independent wildcards, so the exact bag count can be obtained from stored
 * AtomIds without allocating bindings, fresh variables, or decoded atoms.
 *
 * The uncommon variable-bearing and fallback-encoded candidates still use
 * the ordinary matcher individually.  Thus stored-side correlations and
 * contextual grounded values remain exact without forcing every ordinary
 * ground atom through binding construction.
 */
static bool native_count_suffix_candidates(
    Space *space, Atom *pattern, CettaIndex **candidates, CettaIndex *count) {
    return !space_has_marks(space) &&
        (space->match_backend.native.match_trie ||
         space->match_backend.native.cold_flat_scans >= NATIVE_COLD_FLAT_SCAN_LIMIT) &&
        !space_match_reads_occurrences(space, space->native.len) &&
        space_path_index_leads(pattern) && space_path_index_may_select(pattern) &&
        space_path_index_candidates(space, pattern, candidates, count);
}

static bool native_count_flat_linear(
    Space *s, Arena *scratch, Atom *pattern,
    uint64_t *count, CettaIndex *examined) {
    if (count)
        *count = 0u;
    if (examined)
        *examined = 0u;
    if (!s || !scratch || !pattern || !count || !examined ||
        s->overlay_base ||
        (s->match_backend.kind != SPACE_ENGINE_NATIVE &&
         s->match_backend.kind !=
             SPACE_ENGINE_NATIVE_CANDIDATE_EXACT) ||
        !s->native.universe ||
        !native_pattern_is_flat_linear(pattern)) {
        return false;
    }
    /*
     * A cold one-shot aggregate must not build and decode the complete
     * discrimination trie merely to avoid a compact AtomId scan.  Reuse a
     * clean index when one already exists; otherwise scan the authoritative
     * logical sequence. Repeated probes share ordinary matching's demand
     * for an index, through the same maintained access path.
     */
    SpaceMatchNativeState *state =
        &s->match_backend.native;
    bool rigid = false;
    for (CettaExprIndex column = 0u; column < pattern->expr.len; column++)
        rigid |= pattern->expr.elems[column]->kind != ATOM_VAR;
    /* Warm aggregates use the same selective suffix access as ordinary
     * matching. A trie count must not bypass a bound column after a free
     * one merely because it can avoid materializing candidate atoms. */
    CettaIndex *candidates = NULL;
    CettaIndex candidate_len = 0u;
    bool warm = rigid &&
        state->cold_flat_scans >= NATIVE_COLD_FLAT_SCAN_LIMIT &&
        !space_match_reads_occurrences(s, s->native.len);
    /* A priority space's order finds the atoms a pattern with a ground
     * front may match, in either profile, as its reads find them; a count
     * reads no order, so the atoms it hands over are counted as they come. */
    bool selected = space_is_priority(s) &&
        space_priority_candidates(s, pattern, &candidates, &candidate_len);
    if (!selected)
        selected = native_count_suffix_candidates(
            s, pattern, &candidates, &candidate_len);
    if (!selected && warm && !state->match_trie)
        selected = space_path_index_prefix_candidates(
            s, pattern, true, &candidates, &candidate_len);
    bool indexed = selected || native_count_index_ready(s, rigid);
    /* The trie holds live atoms only, so its counts and candidates need no
     * contraction; a scan reads atoms by logical position and does. */
    if (!indexed)
        space_settle_marks(s);
    if (!selected && indexed && native_count_rigid_occurrences(
            state, pattern, count, examined)) {
        return true;
    }
    if (!selected && indexed && native_count_flat_expression_coordinates(
            state, pattern->expr.elems, pattern->expr.len, count, examined))
        return true;
    if (!selected)
        candidate_len = indexed
            ? native_candidates(s, pattern, &candidates)
            : s->native.len;
    if (!indexed) {
        cetta_runtime_stats_add(
            CETTA_RUNTIME_COUNTER_MATCH_NATIVE_CANDIDATES,
            candidate_len);
    }
    uint64_t matches = 0u;
    bool supported = true;
    /* An atom's cell meets a nested expression of the pattern as the list it
     * spells, which only PeTTa's unifier reads: such an atom declines. */
    bool nested = false;
    for (CettaExprIndex column = 0u; !nested && column < pattern->expr.len;
         column++)
        nested = pattern->expr.elems[column]->kind == ATOM_EXPR;
    for (CettaIndex position = 0u;
         position < candidate_len; position++) {
        CettaIndex logical_index = indexed
            ? candidates[position] : position;
        if (logical_index >= s->native.len) {
            supported = false;
            break;
        }
        AtomId candidate_id =
            space_get_atom_id_at64(s, logical_index);
        /* A carrier (cons cells, a list pattern) is counted by no reading
         * of its encoding, and an atom holding one meets a nested expression
         * of the pattern as the list it spells, which only PeTTa's unifier
         * reads: the count declines to the matcher. */
        if (tu_is_carrier(s->native.universe, candidate_id) ||
            (nested && atom_structural_may_have_list_carrier(
                 term_universe_peek_atom(s->native.universe, candidate_id)))) {
            supported = false;
            break;
        }
        const CettaTermHdr *header =
            tu_hdr(s->native.universe, candidate_id);
        if (!header) {
            CETTA_FRAME_IDENTITY_SCOPE(frame_identity_scope);
            Atom *candidate =
                space_get_at64(s, logical_index);
            Bindings bindings;
            bindings_init(&bindings);
            bool matched = candidate &&
                match_atoms_epoch(
                    pattern, candidate, &bindings,
                    scratch, cetta_frame_identity_scope_fresh(&frame_identity_scope));
            bindings_free(&bindings);
            if (matched) {
                if (matches == UINT64_MAX) {
                    supported = false;
                    break;
                }
                matches++;
            }
            continue;
        }
        if (tu_kind(s->native.universe, candidate_id) !=
                ATOM_EXPR ||
            tu_arity(s->native.universe, candidate_id) !=
                pattern->expr.len) {
            if (tu_kind(s->native.universe, candidate_id) == ATOM_VAR ||
                (tu_has_vars(s->native.universe, candidate_id) &&
                 tu_kind(s->native.universe, candidate_id) == ATOM_EXPR &&
                 (tu_head_sym(s->native.universe, candidate_id) == SYMBOL_ID_NONE ||
                  tu_petta_value_representation(s->native.universe, candidate_id) !=
                      PETTA_VALUE_ORDINARY))) {
                supported = false;
                break;
            }
            continue;
        }

        if (tu_has_vars(s->native.universe, candidate_id)) {
            CETTA_FRAME_IDENTITY_SCOPE(frame_identity_scope);
            Bindings bindings;
            bindings_init(&bindings);
            bool matched = match_atoms_atom_id_epoch(
                pattern, s->native.universe, candidate_id,
                &bindings, scratch, cetta_frame_identity_scope_fresh(&frame_identity_scope));
            bindings_free(&bindings);
            if (matched) {
                if (matches == UINT64_MAX) {
                    supported = false;
                    break;
                }
                matches++;
            }
            continue;
        }

        bool matches_candidate = true;
        for (CettaExprIndex index = 0u;
             index < pattern->expr.len; index++) {
            Atom *item = pattern->expr.elems[index];
            if (item->kind == ATOM_VAR)
                continue;
            AtomId child = tu_child(
                s->native.universe, candidate_id, index);
            if (child == CETTA_ATOM_ID_NONE ||
                !native_stored_coordinate_matches(
                    s->native.universe, child, item)) {
                matches_candidate = false;
                break;
            }
        }
        if (matches_candidate) {
            if (matches == UINT64_MAX) {
                supported = false;
                break;
            }
            matches++;
        }
    }
    free(candidates);
    if (!supported)
        return false;
    *count = matches;
    *examined = candidate_len;
    return true;
}

/* Prepare only the immediate coordinates required by the native flat-count
 * consumer.  This is a bounded projection of a term view, not a second term:
 * rigid coordinates remain borrowed and distinct open variables remain
 * wildcards.  Nested open structure declines to materialization. */
static bool native_prepare_flat_linear_view(
    const CettaGsltTermViewV1 *view,
    CettaGsltTermViewOpenBindingObservationV1 open_bindings,
    Atom **columns, CettaExprLen column_count) {
    return cetta_gslt_term_view_project_expression_coordinates_v1(
        view, open_bindings, columns, column_count);
}

typedef enum {
    NATIVE_FLAT_VIEW_ATOM_DECLINE = 0,
    NATIVE_FLAT_VIEW_ATOM_MISMATCH,
    NATIVE_FLAT_VIEW_ATOM_MATCH,
} NativeFlatViewAtomResult;

enum { NATIVE_FLAT_VIEW_INLINE_COLUMNS = 16u };

typedef struct {
    Atom *inline_columns[NATIVE_FLAT_VIEW_INLINE_COLUMNS];
    VarId inline_stored_variables[NATIVE_FLAT_VIEW_INLINE_COLUMNS];
    Atom *inline_stored_values[NATIVE_FLAT_VIEW_INLINE_COLUMNS];
    Atom **columns;
    VarId *stored_variables;
    Atom **stored_values;
} NativeFlatViewWorkspace;

static bool native_flat_view_workspace_init(
        NativeFlatViewWorkspace *workspace,
        CettaExprLen column_count) {
    if (!workspace || column_count == 0u ||
        (size_t)column_count > SIZE_MAX / sizeof(Atom *) ||
        (size_t)column_count > SIZE_MAX / sizeof(VarId)) {
        return false;
    }
    if (column_count <= NATIVE_FLAT_VIEW_INLINE_COLUMNS) {
        workspace->columns = workspace->inline_columns;
        workspace->stored_variables = workspace->inline_stored_variables;
        workspace->stored_values = workspace->inline_stored_values;
        return true;
    }
    workspace->columns = malloc(
        (size_t)column_count * sizeof(*workspace->columns));
    workspace->stored_variables = malloc(
        (size_t)column_count * sizeof(*workspace->stored_variables));
    workspace->stored_values = malloc(
        (size_t)column_count * sizeof(*workspace->stored_values));
    return workspace->columns && workspace->stored_variables &&
        workspace->stored_values;
}

static void native_flat_view_workspace_cleanup(
        NativeFlatViewWorkspace *workspace) {
    if (!workspace)
        return;
    if (workspace->columns != workspace->inline_columns)
        free(workspace->columns);
    if (workspace->stored_variables !=
            workspace->inline_stored_variables) {
        free(workspace->stored_variables);
    }
    if (workspace->stored_values != workspace->inline_stored_values)
        free(workspace->stored_values);
}

/* Count-only observation existentially erases bindings produced by a stored
 * atom.  On the flat encoded fragment, only equality between repeated stored
 * root variables remains observable: rigid query columns constrain those
 * variables, while dead open query columns impose no constraint.  Nested
 * stored variables retain the ordinary matcher as the authority. */
static NativeFlatViewAtomResult native_flat_view_variable_atom_matches(
    const TermUniverse *universe, AtomId candidate_id,
    Atom *const *columns, CettaExprLen column_count,
    VarId *stored_variables, Atom **stored_values) {
    if (!universe || !columns || !stored_variables || !stored_values ||
        !tu_hdr(universe, candidate_id) ||
        tu_kind(universe, candidate_id) != ATOM_EXPR ||
        tu_arity(universe, candidate_id) != column_count) {
        return NATIVE_FLAT_VIEW_ATOM_DECLINE;
    }

    CettaExprLen assignment_count = 0u;
    for (CettaExprIndex index = 0u; index < column_count; index++) {
        Atom *query = columns[index];
        if (!query)
            return NATIVE_FLAT_VIEW_ATOM_DECLINE;
        if (query->kind == ATOM_VAR)
            continue;

        AtomId stored = tu_child(universe, candidate_id, index);
        if (stored == CETTA_ATOM_ID_NONE || !tu_hdr(universe, stored))
            return NATIVE_FLAT_VIEW_ATOM_DECLINE;
        if (tu_kind(universe, stored) != ATOM_VAR) {
            if (tu_has_vars(universe, stored))
                return NATIVE_FLAT_VIEW_ATOM_DECLINE;
            if (!native_stored_coordinate_matches(universe, stored, query))
                return NATIVE_FLAT_VIEW_ATOM_MISMATCH;
            continue;
        }

        VarId variable = tu_var_id(universe, stored);
        if (var_id_is_none(variable))
            return NATIVE_FLAT_VIEW_ATOM_DECLINE;
        bool assigned = false;
        for (CettaExprIndex previous = 0u;
             previous < assignment_count; previous++) {
            if (!var_id_eq(stored_variables[previous], variable))
                continue;
            assigned = true;
            if (!atom_eq_with_resolved_spaces(stored_values[previous], query))
                return NATIVE_FLAT_VIEW_ATOM_MISMATCH;
            break;
        }
        if (!assigned) {
            stored_variables[assignment_count] = variable;
            stored_values[assignment_count] = query;
            assignment_count++;
        }
    }
    return NATIVE_FLAT_VIEW_ATOM_MATCH;
}

static bool native_count_flat_linear_view(
    Space *s, Arena *scratch, const CettaGsltTermViewV1 *view,
    CettaGsltTermViewOpenBindingObservationV1 open_bindings,
    uint64_t *count,
    CettaIndex *examined) {
    if (count)
        *count = 0u;
    if (examined)
        *examined = 0u;
    if (!s || !scratch || !view || !count || !examined ||
        s->overlay_base ||
        (s->match_backend.kind != SPACE_ENGINE_NATIVE &&
         s->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT) ||
        !s->native.universe) {
        return false;
    }

    CettaExprLen column_count = view->source->kind == ATOM_EXPR
        ? view->source->expr.len : 0u;
    __attribute__((cleanup(native_flat_view_workspace_cleanup)))
    NativeFlatViewWorkspace workspace = {0};
    if (!native_flat_view_workspace_init(&workspace, column_count))
        return false;
    Atom **columns = workspace.columns;
    if (!native_prepare_flat_linear_view(
            view, open_bindings, columns, column_count)) {
        return false;
    }

    SpaceMatchNativeState *state = &s->match_backend.native;
    bool rigid = false;
    bool complete = column_count != 0u;
    for (CettaExprIndex column = 0u; column < column_count; column++) {
        rigid |= columns[column] && columns[column]->kind != ATOM_VAR;
        complete = complete && columns[column];
    }
    /* Without a trie, a bound column after the head that a path index keys
     * (a symbol, an integer or a ground symbolic term) counts its key's atoms,
     * and a head over variables its head's atoms from the head index: the
     * trie would hold every atom's term, and every atom added thereafter. */
    CettaIndex *keyed_atoms = NULL;
    CettaIndex keyed_len = 0u;
    AtomExprBorrowedView probe_view;
    Atom *probe = rigid && complete && atom_expr_borrowed_view_init(
        &probe_view, columns, column_count) ? &probe_view.root : NULL;
    /* A closed pattern names one atom, which a match finds at once; a count
     * by its leading column would read every atom that shares the column.  A
     * small space is read whole either way. */
    if (probe && !atom_has_vars(probe) &&
        !space_match_reads_occurrences(s, s->native.len))
        return false;
    /* A priority space's order finds the atoms a pattern with a ground
     * front may match, as its reads find them (native_count_flat_linear). */
    bool keyed = probe && space_is_priority(s) &&
        space_priority_candidates(s, probe, &keyed_atoms, &keyed_len);
    if (!keyed)
        keyed = probe && native_count_suffix_candidates(
            s, probe, &keyed_atoms, &keyed_len);
    bool by_head = false;
    bool scan_head = false;
    CettaSpaceHeadCursor head_cursor;
    /* A space with marked atoms counts by the trie, which leaves them out, as
     * it did: these indexes are read by atom, and settling the marks for them
     * would read the whole space at every count after a removal. */
    if (!keyed && probe && !space_occurrences_in_kind_order(s) && !state->match_trie &&
        !space_has_marks(s)) {
        /* An index the queries keep serves at once; counts that keep coming
         * build one once the cold allowance is spent, as they would the trie. */
        /* A prefix of two columns or more is keyed whole, which selects at
         * least as well as either column; a prefix the lead column cannot
         * key, such as a term holding numbers, counts by its index too. */
        bool spent = state->cold_flat_scans >= NATIVE_COLD_FLAT_SCAN_LIMIT;
        bool prefix_first = probe && space_path_index_prefix_bound(probe) >= 2u;
        keyed = prefix_first && space_path_index_prefix_candidates(
            s, probe, spent, &keyed_atoms, &keyed_len);
        if (!keyed)
            keyed = probe && space_path_index_lead_candidates(
                s, probe, spent, &keyed_atoms, &keyed_len);
        if (!keyed && probe && !prefix_first)
            keyed = space_path_index_prefix_candidates(
                s, probe, spent, &keyed_atoms, &keyed_len);
        /* A first count of a head over variables scans; a second count of
         * the same head reads the head index, which it builds once. */
        if (!keyed && probe && space_head_index_admits(probe)) {
            SymbolId head = atom_symbol_current_id(probe->expr.elems[0]);
            if (!state->head_index && state->head_count_scanned != head) {
                state->head_count_scanned = head;
                scan_head = true;
            } else {
                by_head = space_head_index_open(s, probe, &head_cursor);
            }
        }
    }
    bool indexed = !keyed && !by_head && !scan_head &&
        native_count_index_ready(s, rigid);

    /* A cold count view can scan the same authoritative AtomId sequence as
     * the materialized-pattern count. Repeated probes demand the shared trie.
     * The trie holds live atoms only; a scan reads atoms by logical position,
     * which needs the marked ones contracted. */
    if (!indexed && !keyed && !by_head)
        space_settle_marks(s);

    CettaIndex *candidates = keyed ? keyed_atoms : NULL;
    CettaIndex candidate_len = keyed ? keyed_len : s->native.len;
    if (indexed) {
        CettaIndex candidate_cap = 0u;
        if (native_count_rigid_expression_coordinates(
                state, columns, column_count, count, examined))
            return true;
        if (native_count_flat_expression_coordinates(
                state, columns, column_count, count, examined))
            return true;
        disc_lookup_expression_coordinates(
            state->match_trie, columns, column_count,
            &candidates, &candidate_len, &candidate_cap);
        if (candidate_len > 1u && space_occurrences_in_kind_order(s))
            candidate_len = sort_unique_cetta_index(
                candidates, candidate_len);
        /* Trie leaves are atoms; the reads below take logical positions. */
        candidate_len = space_marks_physical_to_logical(
            s, candidates, candidate_len);
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_MATCH_NATIVE_TRIE_LOOKUP);
    }
    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_MATCH_NATIVE_CANDIDATES,
        candidate_len);

    uint64_t matches = 0u;
    CettaIndex head_atoms = 0u;
    for (CettaIndex position = 0u;; position++) {
        CettaIndex logical_index;
        if (by_head) {
            if (!space_head_index_next(&head_cursor, s->native.len, NULL, 0u,
                                       &logical_index))
                break;
            head_atoms++;
        } else {
            if (position >= candidate_len)
                break;
            logical_index = indexed || keyed ? candidates[position] : position;
        }
        if (logical_index >= s->native.len) {
            free(candidates);
            return false;
        }
        AtomId candidate_id = space_get_atom_id_at64(
            s, logical_index);
        if (!tu_hdr(s->native.universe, candidate_id)) {
            free(candidates);
            return false;
        }
        if (tu_kind(s->native.universe, candidate_id) != ATOM_EXPR ||
            tu_arity(s->native.universe, candidate_id) != column_count) {
            if (tu_kind(s->native.universe, candidate_id) == ATOM_VAR ||
                (tu_has_vars(s->native.universe, candidate_id) &&
                 tu_kind(s->native.universe, candidate_id) == ATOM_EXPR &&
                 (tu_head_sym(s->native.universe, candidate_id) == SYMBOL_ID_NONE ||
                  tu_petta_value_representation(s->native.universe, candidate_id) !=
                      PETTA_VALUE_ORDINARY))) {
                free(candidates);
                return false;
            }
            continue;
        }

        if (tu_has_vars(s->native.universe, candidate_id)) {
            NativeFlatViewAtomResult atom =
                native_flat_view_variable_atom_matches(
                    s->native.universe, candidate_id,
                    columns, column_count,
                    workspace.stored_variables,
                    workspace.stored_values);
            if (atom == NATIVE_FLAT_VIEW_ATOM_DECLINE) {
                free(candidates);
                return false;
            }
            if (atom == NATIVE_FLAT_VIEW_ATOM_MISMATCH)
                continue;
            if (matches == UINT64_MAX) {
                free(candidates);
                return false;
            }
            matches++;
            continue;
        }

        bool matches_candidate = true;
        for (CettaExprIndex index = 0u;
             index < column_count; index++) {
            if (columns[index]->kind == ATOM_VAR)
                continue;
            AtomId child = tu_child(
                s->native.universe, candidate_id, index);
            if (child == CETTA_ATOM_ID_NONE ||
                !native_stored_coordinate_matches(
                    s->native.universe, child, columns[index])) {
                matches_candidate = false;
                break;
            }
        }
        if (matches_candidate) {
            if (matches == UINT64_MAX) {
                free(candidates);
                return false;
            }
            matches++;
        }
    }
    free(candidates);
    *count = matches;
    *examined = by_head ? head_atoms : candidate_len;
    return true;
}

/* A conjunction observed only through cardinality is a fold, not a request
 * for a resident BindingSet.  Walk one binding path at a time and add its
 * terminal unit.  Whenever a leg is already rigid under the current
 * environment, its occurrence count is a multiplicative factor and the
 * continuation is evaluated once.  The final leg may additionally erase
 * open bindings because no downstream consumer can observe them.
 *
 * This realizes the backend-neutral count_conjunction operation for native
 * storage.  It deliberately remains a conservative fragment: overlays and
 * impractically deep conjunctions use the materializing oracle. */
enum { NATIVE_CONJUNCTION_COUNT_PATTERN_LIMIT = 1024u };

static bool native_count_conjunction_suffix(
    Space *s, Arena *scratch, Atom **patterns,
    CettaExprLen npatterns, CettaExprIndex index,
    const Bindings *environment, uint64_t *out_count) {
    if (!s || !scratch || !patterns || !environment || !out_count ||
        index > npatterns) {
        return false;
    }
    if (index == npatterns) {
        *out_count = 1u;
        return true;
    }

    Atom *source_pattern = patterns[index];
    if (!source_pattern)
        return false;

    bool final_leg = index + 1u == npatterns;
    CettaGsltTermViewV1 view = bindings_term_view_v1(
        source_pattern, environment);
    uint64_t factor = 0u;
    CettaIndex examined = 0u;
    if (native_count_flat_linear_view(
            s, scratch, &view,
            final_leg
                ? CETTA_GSLT_TERM_VIEW_OPEN_BINDINGS_DEAD_V1
                : CETTA_GSLT_TERM_VIEW_OPEN_BINDINGS_OBSERVED_V1,
            &factor, &examined)) {
        if (final_leg || factor == 0u) {
            *out_count = factor;
            return true;
        }
        uint64_t continuation = 0u;
        if (!native_count_conjunction_suffix(
                s, scratch, patterns, npatterns, index + 1u,
                environment, &continuation) ||
            (continuation != 0u && factor > UINT64_MAX / continuation)) {
            return false;
        }
        *out_count = factor * continuation;
        return true;
    }

    ArenaMark level_mark = arena_mark(scratch);
    Atom *pattern = bindings_apply_if_vars(
        environment, scratch, source_pattern);
    if (!pattern) {
        arena_reset(scratch, level_mark);
        return false;
    }

    /* A rigid nested pattern may lie outside the borrowed flat-view fragment
     * while remaining inside the older exact counter. */
    if (!atom_has_vars(pattern) &&
        native_count_flat_linear(
            s, scratch, pattern, &factor, &examined)) {
        uint64_t continuation = 1u;
        bool ok = final_leg || factor == 0u ||
            native_count_conjunction_suffix(
                s, scratch, patterns, npatterns, index + 1u,
                environment, &continuation);
        if (!ok ||
            (continuation != 0u && factor > UINT64_MAX / continuation)) {
            arena_reset(scratch, level_mark);
            return false;
        }
        *out_count = factor * continuation;
        arena_reset(scratch, level_mark);
        return true;
    }

    CettaIndex *candidates = NULL;
    CettaIndex candidate_count = native_candidates(
        s, pattern, &candidates);
    uint64_t total = 0u;
    bool supported = true;
    for (CettaIndex candidate = 0u;
         candidate < candidate_count; candidate++) {
             CETTA_FRAME_IDENTITY_SCOPE(frame_identity_scope);
        CettaIndex logical_index = candidates[candidate];
        if (logical_index >= s->native.len) {
            supported = false;
            break;
        }

        ArenaMark branch_mark = arena_mark(scratch);
        Bindings next;
        if (!bindings_clone(&next, environment)) {
            supported = false;
            arena_reset(scratch, branch_mark);
            break;
        }
        bool matched = match_space_atom_epoch(
                s, logical_index, pattern, &next, scratch,
                cetta_frame_identity_scope_fresh(&frame_identity_scope));
        if (matched) {
            uint64_t contribution = 0u;
            if (!native_count_conjunction_suffix(
                    s, scratch, patterns, npatterns, index + 1u,
                    &next, &contribution) ||
                contribution > UINT64_MAX - total) {
                supported = false;
            } else {
                total += contribution;
            }
        }
        bindings_free(&next);
        arena_reset(scratch, branch_mark);
        if (!supported)
            break;
    }
    free(candidates);
    arena_reset(scratch, level_mark);
    if (!supported)
        return false;
    *out_count = total;
    return true;
}

static bool native_count_conjunction(
    Space *s, Arena *scratch, Atom **patterns,
    CettaExprLen npatterns, const Bindings *seed,
    uint64_t *out_count) {
    if (out_count)
        *out_count = 0u;
    if (!s || !scratch || !patterns || !out_count ||
        s->overlay_base || npatterns == 0u ||
        (s->match_backend.kind != SPACE_ENGINE_NATIVE &&
         s->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT) ||
        !s->native.universe) {
        return false;
    }

    if (npatterns >= 3u && space_native_relational_count(
            s, scratch, patterns, (size_t)npatterns, seed, out_count))
        return true;
    if (npatterns > NATIVE_CONJUNCTION_COUNT_PATTERN_LIMIT)
        return false;

    Bindings empty;
    if (!seed) {
        bindings_init(&empty);
        seed = &empty;
    }
    return native_count_conjunction_suffix(
        s, scratch, patterns, npatterns, 0u, seed, out_count);
}


static void native_query_atoms(Space *s, Arena *a, Atom *query,
                              SubstMatchSet *out);

/* The atoms of a space of an ordered kind a pattern may match, in the order
 * its reads answer them, whichever index found them (native_candidates: a
 * priority space's order where it finds them, any other index otherwise):
 * a priority space's by rank, a stack's from the newest, a queue's from the
 * oldest.  They are named for the consumer to match by logical position,
 * which the order gives through the space's marks: no atom is read by
 * position, so the marks need not be settled. */
static bool native_query_in_kind_order(Space *s, Atom *query,
                                       SubstMatchSet *out) {
    CettaIndex *positions = NULL;
    CettaIndex count = native_candidates(s, query, &positions);
    count = native_atoms_in_kind_order(s, positions, count);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_PROBE);
    smset_init(out);
    for (CettaIndex next = 0u; next < count; next++)
        subst_matchset_push_atom(out, positions[next]);
    free(positions);
    return true;
}

static void native_query(Space *s, Arena *a, Atom *query, SubstMatchSet *out) {
    /* Only a space of an ordered kind has an order to keep: the test is
     * made here, so a query of any other space makes no call for it. */
    if (space_is_ordered(s) && native_query_in_kind_order(s, query, out))
        return;
    native_query_atoms(s, a, query, out);
}


static void native_query_atoms(Space *s, Arena *a, Atom *query,
                              SubstMatchSet *out) {
    SpaceMatchNativeState *st = &s->match_backend.native;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_PROBE);
    smset_init(out);
    if (s->native.len == 0) return;
    if (space_match_reads_occurrences(s, s->native.len)) {
        for (CettaIndex i = 0; i < s->native.len; i++)
            native_push_matched_atom(s, a, query, i, out);
        return;
    }
    /* A rigid coordinate after an unbound field can prune the occurrence
     * frontier before traversal. The index retains uncertain stored values;
     * canonical matching still decides numeric promotion and correlations. */
    if (space_path_index_may_select(query)) {
        CettaIndex *positions = NULL;
        CettaIndex count = 0u;
        if (space_path_index_candidates(s, query, &positions, &count)) {
            /* A match reads its atoms in slot order, whichever index found
             * them (space_match_scan's module order). */
            count = sort_unique_cetta_index(positions, count);
            for (CettaIndex next = 0u; next < count; next++)
                subst_matchset_push_atom(out, positions[next]);
            free(positions);
            return;
        }
    }
    if (!stree_query_within_expansion_budget(query)) {
        native_candidate_exact_query(s, a, query, out);
        return;
    }
    /* The substitution tree indexes every atom. Until it exists, a query's
     * candidates come from the space's candidate service (cold scans, then
     * the maintained match trie) and are named as atoms for the consumer to
     * match; the tree is built only once the trie's candidates have cost as
     * many matches as it would atoms: its build is paid by the queries that
     * would use it. A cold scan is a one-shot read and charges nothing. */
    if (!st->stree && st->stree_rent < s->native.len) {
        CettaIndex *positions = NULL;
        CettaIndex count = native_candidates(s, query, &positions);
        if (st->match_trie)
            st->stree_rent += count + 1u;
        /* The trie lends its nodes' atoms one node after another: a match
         * reads them in slot order, as the tree that follows answers them. */
        count = sort_unique_cetta_index(positions, count);
        for (CettaIndex next = 0u; next < count; next++)
            subst_matchset_push_atom(out, positions[next]);
        free(positions);
        return;
    }
    native_ensure_stree(s);

    SymbolId head = SYMBOL_ID_NONE;
    if (query->kind == ATOM_SYMBOL) head = atom_symbol_current_id(query);
    else if (query->kind == ATOM_EXPR && query->expr.len > 0 &&
             query->expr.elems[0]->kind == ATOM_SYMBOL)
        head = atom_symbol_current_id(query->expr.elems[0]);

    /* The tree only selects atoms, named here as the other indexes name
     * theirs: the consumer renames each apart and matches it, once per use.
     * An atom met twice in one derivation -- by two conjuncts, or by a read
     * nested in another -- is so renamed apart each time, as the equation
     * index's query_bucket renames its candidates.  An atom and a query have
     * at most one most general unifier, so an atom is named once. */
    CettaIndex *atom_indices = NULL;
    CettaIndex natoms = 0u, catoms = 0u;
    if (head != SYMBOL_ID_NONE) {
        stree_query_bucket(&st->stree->buckets[stree_head_hash(head)],
                           a, query, &atom_indices, &natoms, &catoms);
    } else {
        for (uint32_t i = 0; i < STREE_BUCKETS; i++)
            stree_query_bucket(&st->stree->buckets[i], a, query,
                               &atom_indices, &natoms, &catoms);
    }
    stree_query_bucket(&st->stree->wildcard, a, query, &atom_indices, &natoms, &catoms);
    for (CettaIndex next = 0u; next < natoms; next++)
        subst_matchset_push_atom(out, atom_indices[next]);
    free(atom_indices);

    subst_matchset_normalize(out);
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_SUBST_TREE_OCCURRENCE,
                            out->len);
}

typedef struct {
    ImportedFlatToken *items;
    CettaIndex len, cap;
} ImportedFlatBuilder;

typedef struct {
    VarId var_id;
    SymbolId spelling;
    CettaIndex idx;
    CettaIndex span;
    Atom *origin;
} ImportedCorefRef;

typedef struct {
    ImportedCorefRef query[IMPORTED_COREF_LIMIT];
    uint32_t nquery;
    ImportedCorefRef indexed[IMPORTED_COREF_LIMIT];
    uint32_t nindexed;
    ImportedCorefRef indexed_value[IMPORTED_COREF_LIMIT];
    uint32_t nindexed_value;
} ImportedCorefState;

typedef struct {
    VarId var_id;
    SymbolId spelling;
} ImportedBridgeVarSlot;

typedef struct {
    ImportedBridgeVarSlot *items;
    uint32_t len, cap;
} ImportedBridgeVarMap;

typedef struct {
    uint8_t index;
    VarId var_id;
    SymbolId spelling;
} ImportedBridgeExprVarSlot;

typedef struct {
    ImportedBridgeExprVarSlot *items;
    uint32_t len;
    uint32_t cap;
} ImportedBridgeExprVarMap;

typedef struct {
    uint16_t slot;
    uint8_t kind;
    uint8_t source_env;
    uint32_t opening_instance;
    uint16_t source_slot;
    VarId var_id;
    SymbolId spelling;
    uint16_t query_slot;
} ImportedOpeningExactEntry;

typedef struct {
    uint32_t context_id;
    ImportedOpeningExactEntry *entries;
    uint32_t len;
} ImportedOpeningContext;

typedef struct {
    uint32_t opening_instance;
    uint64_t source_identity;
    VarId source_var_id;
    VarId opened_var_id;
} ImportedOpeningVarSlot;

typedef struct {
    VarId opened_var_id;
    VarId source_var_id;
} ImportedOpeningReverseSlot;

typedef struct {
    ImportedOpeningVarSlot *slots;
    size_t cap;
    size_t len;
    ImportedOpeningReverseSlot *reverse_slots;
    size_t reverse_cap;
    size_t reverse_len;
} ImportedOpeningVarMap;

typedef struct ImportedOpeningScope {
    const ImportedOpeningVarMap *vars;
    const struct ImportedOpeningScope *previous;
} ImportedOpeningScope;

static __thread const ImportedOpeningScope *g_imported_opening_scope = NULL;

typedef enum {
    IMPORTED_BRIDGE_EXPR_DECODE_ERROR = 0,
    IMPORTED_BRIDGE_EXPR_DECODE_OK = 1,
    IMPORTED_BRIDGE_EXPR_DECODE_NEEDS_TEXT_FALLBACK = 2,
} ImportedBridgeExprDecodeResult;

typedef struct {
    uint64_t hash;
    size_t len;
    uint8_t *bytes;
    AtomId atom_id;
    ImportedBridgeExprDecodeResult result;
    bool occupied;
} ImportedBridgeExprMemoSlot;

typedef struct {
    ImportedBridgeExprMemoSlot *slots;
    CettaIndex cap;
    CettaIndex used;
} ImportedBridgeExprMemo;

typedef struct {
    uint8_t side;
    uint8_t index;
    const uint8_t *text;
    uint32_t text_len;
} ImportedBridgeBindingEntry;

typedef struct {
    uint16_t query_slot;
    uint8_t value_env;
    uint8_t value_flags;
    const uint8_t *expr;
    uint32_t expr_len;
} ImportedBridgeBindingEntryV2;

typedef struct {
    uint8_t value_env;
    uint8_t value_index;
    VarId var_id;
    SymbolId spelling;
} ImportedBridgeValueVar;

typedef struct {
    ImportedBridgeValueVar *items;
    uint32_t len;
    uint32_t cap;
    uint64_t spelling_nonce;
} ImportedBridgeValueVarMap;

static void imported_bridge_varmap_init(ImportedBridgeVarMap *map);
static void imported_bridge_varmap_free(ImportedBridgeVarMap *map);
static ImportedBridgeVarSlot *imported_bridge_varmap_lookup(ImportedBridgeVarMap *map,
                                                            uint32_t query_slot);
static bool imported_bridge_collect_vars(Atom *atom, ImportedBridgeVarMap *map);
static Atom *imported_bridge_alpha_canonicalize_query(
    Arena *a, Atom *atom, const ImportedBridgeVarMap *map);
static bool imported_bridge_query_var_slots_contextual_ok(
    const ImportedBridgeVarMap *map,
    bool set_error);
static void imported_bridge_expr_varmap_init(ImportedBridgeExprVarMap *map);
static void imported_bridge_expr_varmap_free(ImportedBridgeExprVarMap *map);
static bool imported_bridge_read_u32(const uint8_t *packet, size_t len, size_t *off,
                                     uint32_t *out);
static bool imported_bridge_read_u16(const uint8_t *packet, size_t len, size_t *off,
                                     uint16_t *out);
static bool imported_bridge_read_u8(const uint8_t *packet, size_t len, size_t *off,
                                    uint8_t *out);
static bool imported_bridge_read_u64(const uint8_t *packet, size_t len, size_t *off,
                                     uint64_t *out);
static bool imported_bridge_read_var_id(const uint8_t *packet, size_t len,
                                        size_t *off, VarId *out);
static Atom *imported_bridge_parse_token_bytes(Arena *a,
                                               const uint8_t *bytes,
                                               uint32_t len,
                                               bool exact_len_reliable,
                                               bool *ok);
static bool imported_bridge_parse_integer_token_id(TermUniverse *universe,
                                                   const char *tok,
                                                   AtomId *out_id);
static Atom *imported_bridge_parse_integer_token_atom(Arena *a,
                                                      const char *tok);
static ImportedBridgeExprDecodeResult imported_bridge_expr_to_atom_id(
    TermUniverse *universe,
    Arena *scratch,
    const uint8_t *expr,
    size_t expr_len,
    AtomId *out_id);
static ImportedBridgeExprDecodeResult imported_bridge_packet_expr_to_atom_id(
    TermUniverse *universe,
    Arena *scratch,
    const uint8_t *expr,
    size_t expr_len,
    AtomId *out_id);
static Atom *imported_bridge_parse_value_raw_query_only_v2(
    Arena *a,
    const uint8_t *expr,
    uint32_t expr_len,
    uint8_t value_env,
    uint8_t value_flags,
    bool wide_tokens,
    bool *value_ok);
static void imported_bridge_value_varmap_init(ImportedBridgeValueVarMap *map);
static void imported_bridge_value_varmap_free(ImportedBridgeValueVarMap *map);
static Atom *imported_bridge_parse_value_raw_multi_ref_v3(
    Arena *a,
    const uint8_t *expr,
    uint32_t expr_len,
    uint8_t value_env,
    uint8_t value_flags,
    bool wide_tokens,
    ImportedBridgeValueVarMap *vars,
    bool *value_ok);
static char *imported_bridge_build_conjunction_text(Arena *a, Atom **patterns,
                                                    CettaExprLen npatterns);
static void imported_bridge_expr_memo_init(ImportedBridgeExprMemo *memo);
static void imported_bridge_expr_memo_free(ImportedBridgeExprMemo *memo);
static ImportedBridgeExprDecodeResult imported_bridge_expr_to_atom_id_cached(
    TermUniverse *universe,
    Arena *scratch,
    ImportedBridgeExprMemo *memo,
    const uint8_t *expr,
    size_t expr_len,
    AtomId *out_id);
static ImportedBridgeExprDecodeResult imported_bridge_packet_expr_to_atom_id_cached(
    TermUniverse *universe,
    Arena *scratch,
    ImportedBridgeExprMemo *memo,
    const uint8_t *expr,
    size_t expr_len,
    AtomId *out_id);

typedef enum {
    IMPORTED_COREF_FAIL = 0,
    IMPORTED_COREF_EXACT = 1,
    IMPORTED_COREF_NEEDS_FALLBACK = 2,
} ImportedCorefVerdict;

static void imported_bucket_free(ImportedFlatBucket *bucket) {
    for (uint32_t i = 0; i < bucket->len; i++)
        free(bucket->entries[i].tokens);
    free(bucket->entries);
    bucket->entries = NULL;
    bucket->len = 0;
    bucket->cap = 0;
}

static void imported_projection_clear(ImportedBridgeState *st) {
    if (!st)
        return;
    free(st->projected_atom_ids);
    st->projected_atom_ids = NULL;
    st->projected_len = 0;
    st->projected_atom_id_width_bits = 0;
    st->projection_valid = false;
}

static void imported_flat_state_clear(ImportedBridgeState *st) {
    if (st->buckets) {
        for (uint32_t i = 0; i < STREE_BUCKETS; i++)
            imported_bucket_free(&st->buckets[i]);
        free(st->buckets);
        st->buckets = NULL;
    }
    if (!st->flat_has_entries)
        return;
    imported_bucket_free(&st->wildcard);
    st->flat_has_entries = false;
}

/* The headed bucket a row is filed in; the array is allocated with the
 * first one (all buckets empty). */
static ImportedFlatBucket *imported_headed_bucket(ImportedBridgeState *st,
                                                  SymbolId head) {
    if (!st->buckets) {
        st->buckets = cetta_malloc(sizeof(*st->buckets) * STREE_BUCKETS);
        memset(st->buckets, 0, sizeof(*st->buckets) * STREE_BUCKETS);
    }
    return &st->buckets[stree_head_hash(head)];
}

static void imported_state_free(ImportedBridgeState *st) {
    imported_projection_clear(st);
    imported_flat_state_clear(st);
    if (st->bridge_space) {
        cetta_mork_bridge_space_free((CettaMorkSpaceHandle *)st->bridge_space);
        st->bridge_space = NULL;
    }
    st->bridge_active = false;
    st->bridge_unavailable = false;
    st->built = false;
    st->dirty = false;
    st->native_shadow_synced = false;
    st->preserve_logical_order = false;
    st->omitted_open_occurrences = false;
}

static uint64_t imported_logical_len(const Space *s) {
    const MorkImportedState *mork = mork_imported_state_const(s);
    const ImportedBridgeState *st = backend_bridge_state_const(s);
    if (backend_uses_bridge_adapter(s) && mork && mork->attached_compiled)
        return mork->attached_count;
    if (s && s->match_backend.kind == SPACE_ENGINE_PATHMAP && st) {
        if (st->projection_valid)
            return st->projected_len;
        {
            uint64_t logical = 0;
            if (bridge_space_logical_len64(st, &logical))
                return logical;
            if (st->bridge_active && st->bridge_space)
                return s->native.len;
        }
    }
    return s->native.len;
}

static uint64_t shadow_storage_logical_len(const Space *s) {
    return s ? s->native.len - s->native.marked : 0;
}

static AtomId imported_projected_atom_id_at(const ImportedBridgeState *st,
                                            CettaIndex idx) {
    size_t width = 0;
    if (!st || !st->projected_atom_ids || idx >= st->projected_len)
        return CETTA_ATOM_ID_NONE;
    width = cetta_atom_id_storage_width_bytes_from_bits(
        st->projected_atom_id_width_bits);
    if (width == 0)
        return CETTA_ATOM_ID_NONE;
    return cetta_atom_id_storage_load_bits(
        st->projected_atom_ids + ((size_t)idx * width),
        st->projected_atom_id_width_bits);
}

static bool imported_projected_pack_atom_ids(
    const TermUniverse *universe,
    const AtomId *atom_ids,
    CettaCount len,
    uint8_t **out_storage,
    uint8_t *out_bits) {
    uint32_t bits = 0;
    size_t width = 0;
    uint8_t *storage = NULL;
    if (out_storage)
        *out_storage = NULL;
    if (out_bits)
        *out_bits = 0;
    if (!universe || !out_storage || !out_bits)
        return false;
    bits = term_universe_store_format_atom_id_width_bits(
        term_universe_store_format(universe));
    width = cetta_atom_id_storage_width_bytes_from_bits(bits);
    if (width == 0)
        return false;
    if (len == 0) {
        *out_bits = (uint8_t)bits;
        return true;
    }
    if ((size_t)len > SIZE_MAX / width)
        return false;
    storage = cetta_malloc((size_t)len * width);
    if (!storage)
        return false;
    for (CettaIndex i = 0; i < len; i++) {
        if (!cetta_atom_id_storage_store_bits(
                storage + ((size_t)i * width), bits, atom_ids[i])) {
            free(storage);
            return false;
        }
    }
    *out_storage = storage;
    *out_bits = (uint8_t)bits;
    return true;
}

static bool imported_projected_pack_space_atom_ids(const Space *space,
                                                   uint8_t **out_storage,
                                                   uint8_t *out_bits) {
    AtomId *scratch_ids = NULL;
    bool ok = false;
    if (out_storage)
        *out_storage = NULL;
    if (out_bits)
        *out_bits = 0;
    if (!space || !space->native.universe || !out_storage || !out_bits)
        return false;
    /* Every atom the space holds: the facts its relations keep follow its
     * stored occurrences, at the logical positions after them. */
    CettaCount len = space_length64(space);
    if (len == 0) {
        *out_bits = (uint8_t)term_universe_store_format_atom_id_width_bits(
            term_universe_store_format(space->native.universe));
        return true;
    }
    scratch_ids = cetta_malloc(sizeof(*scratch_ids) * (size_t)len);
    if (!scratch_ids)
        return false;
    for (CettaIndex i = 0; i < len; i++)
        scratch_ids[i] = space_get_atom_id_at64(space, i);
    ok = imported_projected_pack_atom_ids(space->native.universe, scratch_ids,
                                          len, out_storage, out_bits);
    free(scratch_ids);
    return ok;
}

/* A logical position of a space with marked atoms: its atom. */
static __attribute__((noinline)) AtomId shadow_storage_get_atom_id_marked(
        const Space *s, uint64_t idx) {
    if (idx >= s->native.len - s->native.marked)
        return CETTA_ATOM_ID_NONE;
    return cetta_atom_id_storage_load_bits(
        s->native.atom_ids +
            ((size_t)space_marks_select(s, idx) *
             cetta_atom_id_storage_width_bytes_from_bits(
                 s->native.atom_id_width_bits)),
        s->native.atom_id_width_bits);
}

static inline AtomId shadow_storage_get_atom_id_at_direct(
        const Space *s, uint64_t idx) {
    if (!s || idx >= s->native.len)
        return CETTA_ATOM_ID_NONE;
    if (idx > (uint64_t)SIZE_MAX)
        return CETTA_ATOM_ID_NONE;
    if (__builtin_expect(s->native.marked != 0u, 0))
        return shadow_storage_get_atom_id_marked(s, idx);
    /* Only a queue moves its start; every other space starts at atom 0. */
    size_t physical_idx = (size_t)(s->native.start + idx);
    return cetta_atom_id_storage_load_bits(
        s->native.atom_ids +
            (physical_idx *
             cetta_atom_id_storage_width_bytes_from_bits(
                 s->native.atom_id_width_bits)),
        s->native.atom_id_width_bits);
}

static AtomId shadow_storage_get_atom_id_at(const Space *s, uint64_t idx) {
    return shadow_storage_get_atom_id_at_direct(s, idx);
}

static Atom *shadow_storage_get_at(const Space *s, uint64_t idx) {
    AtomId atom_id = shadow_storage_get_atom_id_at_direct(s, idx);
    return term_universe_get_atom(s ? s->native.universe : NULL, atom_id);
}

static uint64_t imported_storage_logical_len(const Space *s) {
    if (s && s->match_backend.kind == SPACE_ENGINE_PATHMAP &&
        s->match_backend.pathmap.bridge.preserve_logical_order)
        return shadow_storage_logical_len(s);
    return imported_logical_len(s);
}

static bool bridge_space_logical_len64(const ImportedBridgeState *st,
                                       uint64_t *out_logical) {
    uint64_t logical = 0;
    if (out_logical)
        *out_logical = 0;
    if (!out_logical || !st || !st->bridge_active || !st->bridge_space)
        return false;
    if (!cetta_mork_bridge_space_size(
            (const CettaMorkSpaceHandle *)st->bridge_space, &logical))
        return false;
    *out_logical = logical;
    return true;
}

static bool bridge_handle_logical_len64(CettaMorkSpaceHandle *bridge,
                                        uint64_t *out_logical) {
    uint64_t logical = 0;
    if (out_logical)
        *out_logical = 0;
    if (!out_logical || !bridge)
        return false;
    if (!cetta_mork_bridge_space_size(bridge, &logical))
        return false;
    *out_logical = logical;
    return true;
}

/* Transitional pathmap/mork projection moves through an explicit
   backend-derived snapshot when possible, falling back to the legacy shadow
   only while the ownership migration is still incomplete. */
static AtomId imported_storage_get_atom_id_at(const Space *s, uint64_t idx) {
    Space *mutable_space = (Space *)s;
    ImportedBridgeState *st = backend_bridge_state(mutable_space);
    if (st && s->match_backend.kind == SPACE_ENGINE_PATHMAP &&
        st->preserve_logical_order)
        return shadow_storage_get_atom_id_at(s, idx);
    if (st && imported_storage_ensure_projection(mutable_space)) {
        if (idx >= st->projected_len)
            return CETTA_ATOM_ID_NONE;
        return imported_projected_atom_id_at(st, (CettaIndex)idx);
    }
    return shadow_storage_get_atom_id_at(s, idx);
}

static Atom *imported_storage_get_at(const Space *s, uint64_t idx) {
    AtomId atom_id = imported_storage_get_atom_id_at(s, idx);
    return term_universe_get_atom(s ? s->native.universe : NULL, atom_id);
}

static bool imported_parse_text_atoms_into_space(Space *s,
                                                 Arena *persistent_arena,
                                                 const uint8_t *bytes,
                                                 size_t len,
                                                 bool remove_atoms,
                                                 uint64_t *out_changed) {
    Arena *dst = persistent_arena ? persistent_arena : eval_current_persistent_arena();
    if (!dst)
        return false;
    if (out_changed)
        *out_changed = 0;

    char *text = cetta_malloc(len + 1);
    memcpy(text, bytes, len);
    text[len] = '\0';

    if (s && s->native.universe) {
        AtomId *atom_ids = NULL;
        int n = parse_metta_text_ids(text, s->native.universe, &atom_ids);
        if (n < 0) {
            free(text);
            return false;
        }
        for (int i = 0; i < n; i++) {
            bool changed = remove_atoms ?
                space_remove_atom_id(s, atom_ids[i]) :
                (space_add_atom_id(s, atom_ids[i]), true);
            if (changed && out_changed)
                (*out_changed)++;
        }
        free(atom_ids);
        free(text);
        return true;
    }

    size_t pos = 0;
    while (text[pos]) {
        size_t before = pos;
        Atom *atom = parse_sexpr(dst, text, &pos);
        if (!atom) {
            while (text[pos] && isspace((unsigned char)text[pos]))
                pos++;
            if (text[pos] == '\0')
                break;
            free(text);
            return false;
        }
        if (pos == before) {
            free(text);
            return false;
        }
        if (remove_atoms) {
            /* Legacy text-only fallback for callers outside the canonical
               universe-backed PATHMAP seam. */
            if (space_remove(s, atom) && out_changed)
                (*out_changed)++;
        } else {
            if (s && s->native.universe) {
                if (!space_admit_atom(s, dst, atom)) {
                    free(text);
                    return false;
                }
            } else {
                /* Legacy text-only fallback; structural PATHMAP materialization
                   still assumes a live TermUniverse. */
                space_add(s, atom);
            }
            if (out_changed)
                (*out_changed)++;
        }
    }

    free(text);
    return true;
}

static bool imported_parse_dump_text_into_space(Space *s,
                                                Arena *persistent_arena,
                                                const uint8_t *bytes,
                                                size_t len) {
    return imported_parse_text_atoms_into_space(s, persistent_arena, bytes, len,
                                                false, NULL);
}
static uint64_t imported_bridge_expr_hash_bytes(const uint8_t *bytes, size_t len) {
    uint64_t h = 1469598103934665603ULL;
    for (size_t i = 0; i < len; i++) {
        h ^= (uint64_t)bytes[i];
        h *= 1099511628211ULL;
    }
    return h ? h : 1ULL;
}

static void imported_bridge_expr_memo_init(ImportedBridgeExprMemo *memo) {
    if (!memo)
        return;
    memo->slots = NULL;
    memo->cap = 0;
    memo->used = 0;
}

static void imported_bridge_expr_memo_free(ImportedBridgeExprMemo *memo) {
    if (!memo)
        return;
    for (CettaIndex i = 0; i < memo->cap; i++) {
        if (memo->slots[i].occupied)
            free(memo->slots[i].bytes);
    }
    free(memo->slots);
    memo->slots = NULL;
    memo->cap = 0;
    memo->used = 0;
}

static bool imported_bridge_expr_memo_matches(const ImportedBridgeExprMemoSlot *slot,
                                              const uint8_t *expr,
                                              size_t expr_len,
                                              uint64_t hash) {
    return slot && slot->occupied && slot->hash == hash &&
           slot->len == expr_len &&
           (expr_len == 0 || memcmp(slot->bytes, expr, expr_len) == 0);
}

static ImportedBridgeExprMemoSlot *imported_bridge_expr_memo_probe(
    ImportedBridgeExprMemo *memo,
    const uint8_t *expr,
    size_t expr_len,
    uint64_t hash,
    bool *found) {
    if (found)
        *found = false;
    if (!memo || memo->cap == 0)
        return NULL;

    CettaIndex idx = (CettaIndex)(hash & (uint64_t)(memo->cap - 1u));
    for (;;) {
        ImportedBridgeExprMemoSlot *slot = &memo->slots[idx];
        if (!slot->occupied)
            return slot;
        if (imported_bridge_expr_memo_matches(slot, expr, expr_len, hash)) {
            if (found)
                *found = true;
            return slot;
        }
        idx = (idx + 1u) & (memo->cap - 1u);
    }
}

static bool imported_bridge_expr_memo_resize(ImportedBridgeExprMemo *memo,
                                             CettaIndex new_cap) {
    CettaIndex i = 0;
    ImportedBridgeExprMemoSlot *new_slots =
        cetta_malloc(sizeof(ImportedBridgeExprMemoSlot) * (size_t)new_cap);
    memset(new_slots, 0, sizeof(ImportedBridgeExprMemoSlot) * (size_t)new_cap);

    if (memo->slots) {
        for (i = 0; i < memo->cap; i++) {
            ImportedBridgeExprMemoSlot old = memo->slots[i];
            if (!old.occupied)
                continue;
            CettaIndex idx = (CettaIndex)(old.hash & (uint64_t)(new_cap - 1u));
            while (new_slots[idx].occupied)
                idx = (idx + 1u) & (new_cap - 1u);
            new_slots[idx] = old;
        }
        free(memo->slots);
    }

    memo->slots = new_slots;
    memo->cap = new_cap;
    return true;
}

static bool imported_bridge_expr_memo_reserve(ImportedBridgeExprMemo *memo,
                                              CettaIndex needed) {
    CettaIndex new_cap;
    CettaIndex limit;
    if (!memo)
        return false;
    if (memo->cap > 0 &&
        needed <= (memo->cap / 2u) + (memo->cap / 4u))
        return true;

    limit = (CettaIndex)(SIZE_MAX / sizeof(ImportedBridgeExprMemoSlot));
    if (needed > limit)
        return false;
    new_cap = memo->cap ? memo->cap : 16u;
    while (needed > (new_cap / 2u) + (new_cap / 4u)) {
        if (new_cap > limit / 2u)
            new_cap = limit;
        else
            new_cap *= 2u;
        if (new_cap < needed)
            return false;
        if (new_cap == limit)
            break;
    }
    if (new_cap < needed)
        return false;
    while ((new_cap & (new_cap - 1u)) != 0u) {
        if (new_cap > limit / 2u)
            return false;
        new_cap *= 2u;
    }
    return imported_bridge_expr_memo_resize(memo, new_cap);
}

static bool imported_bridge_expr_memo_lookup(ImportedBridgeExprMemo *memo,
                                             const uint8_t *expr,
                                             size_t expr_len,
                                             AtomId *out_id,
                                             ImportedBridgeExprDecodeResult *out_result) {
    bool found = false;
    uint64_t hash = imported_bridge_expr_hash_bytes(expr, expr_len);
    ImportedBridgeExprMemoSlot *slot =
        imported_bridge_expr_memo_probe(memo, expr, expr_len, hash, &found);
    if (!slot || !found)
        return false;
    if (out_id)
        *out_id = slot->atom_id;
    if (out_result)
        *out_result = slot->result;
    return true;
}

static bool imported_bridge_expr_memo_store(ImportedBridgeExprMemo *memo,
                                            const uint8_t *expr,
                                            size_t expr_len,
                                            AtomId atom_id,
                                            ImportedBridgeExprDecodeResult result) {
    bool found = false;
    uint64_t hash = imported_bridge_expr_hash_bytes(expr, expr_len);
    if (!imported_bridge_expr_memo_reserve(memo, memo->used + 1u))
        return false;

    ImportedBridgeExprMemoSlot *slot =
        imported_bridge_expr_memo_probe(memo, expr, expr_len, hash, &found);
    if (!slot)
        return false;
    if (found) {
        slot->atom_id = atom_id;
        slot->result = result;
        return true;
    }

    slot->bytes = NULL;
    if (expr_len > 0) {
        slot->bytes = cetta_malloc(expr_len);
        memcpy(slot->bytes, expr, expr_len);
    }
    slot->hash = hash;
    slot->len = expr_len;
    slot->atom_id = atom_id;
    slot->result = result;
    slot->occupied = true;
    memo->used++;
    return true;
}

static ImportedBridgeExprDecodeResult imported_bridge_expr_to_atom_id_cached(
    TermUniverse *universe,
    Arena *scratch,
    ImportedBridgeExprMemo *memo,
    const uint8_t *expr,
    size_t expr_len,
    AtomId *out_id) {
    ImportedBridgeExprDecodeResult result = IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
    AtomId atom_id = CETTA_ATOM_ID_NONE;

    if (memo && imported_bridge_expr_memo_lookup(memo, expr, expr_len,
                                                 &atom_id, &result)) {
        if (out_id)
            *out_id = atom_id;
        return result;
    }

    result = imported_bridge_expr_to_atom_id(universe, scratch, expr, expr_len,
                                             &atom_id);
    if (memo && (result == IMPORTED_BRIDGE_EXPR_DECODE_OK ||
                 result == IMPORTED_BRIDGE_EXPR_DECODE_NEEDS_TEXT_FALLBACK)) {
        if (!imported_bridge_expr_memo_store(memo, expr, expr_len,
                                             atom_id, result)) {
            if (out_id)
                *out_id = CETTA_ATOM_ID_NONE;
            return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
        }
    }
    if (out_id)
        *out_id = atom_id;
    return result;
}

static ImportedBridgeExprDecodeResult imported_bridge_packet_expr_to_atom_id_cached(
    TermUniverse *universe,
    Arena *scratch,
    ImportedBridgeExprMemo *memo,
    const uint8_t *expr,
    size_t expr_len,
    AtomId *out_id) {
    ImportedBridgeExprDecodeResult result = IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
    AtomId atom_id = CETTA_ATOM_ID_NONE;

    if (memo && imported_bridge_expr_memo_lookup(memo, expr, expr_len,
                                                 &atom_id, &result)) {
        if (out_id)
            *out_id = atom_id;
        return result;
    }

    result = imported_bridge_packet_expr_to_atom_id(universe, scratch, expr,
                                                   expr_len, &atom_id);
    if (memo && result == IMPORTED_BRIDGE_EXPR_DECODE_OK) {
        if (!imported_bridge_expr_memo_store(memo, expr, expr_len,
                                             atom_id, result)) {
            if (out_id)
                *out_id = CETTA_ATOM_ID_NONE;
            return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
        }
    }
    if (out_id)
        *out_id = atom_id;
    return result;
}

static bool imported_bridge_parse_integer_token_id(TermUniverse *universe,
                                                   const char *tok,
                                                   AtomId *out_id) {
    if (!universe || !tok || !out_id)
        return false;

    char *canonical = cetta_bigint_canonicalize_owned(tok);
    if (!canonical)
        return false;

    int64_t small = 0;
    if (cetta_bigint_text_fits_i64(canonical, &small))
        *out_id = tu_intern_int(universe, small);
    else
        *out_id = tu_intern_bigint(universe, canonical);
    free(canonical);
    return *out_id != CETTA_ATOM_ID_NONE;
}

static Atom *imported_bridge_parse_integer_token_atom(Arena *a,
                                                      const char *tok) {
    if (!a || !tok)
        return NULL;

    char *canonical = cetta_bigint_canonicalize_owned(tok);
    if (!canonical)
        return NULL;

    int64_t small = 0;
    Atom *out = cetta_bigint_text_fits_i64(canonical, &small)
        ? atom_int(a, small)
        : atom_bigint(a, canonical);
    free(canonical);
    return out;
}

static bool imported_bridge_parse_rational_token_id(TermUniverse *universe,
                                                    const char *tok,
                                                    AtomId *out_id) {
    if (!universe || !tok || !out_id)
        return false;
    AtomId id = tu_intern_rational(universe, tok);
    if (id == CETTA_ATOM_ID_NONE)
        return false;
    *out_id = id;
    return true;
}

static Atom *imported_bridge_parse_rational_token_atom(Arena *a,
                                                       const char *tok) {
    if (!a || !tok)
        return NULL;
    return atom_rational(a, tok);
}

static ImportedBridgeExprDecodeResult imported_bridge_token_to_atom_id(
    TermUniverse *universe,
    Arena *scratch,
    const uint8_t *bytes,
    uint32_t len,
    AtomId *out_id) {
    if (!universe || !scratch || !bytes || !out_id || len == 0)
        return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;

    *out_id = CETTA_ATOM_ID_NONE;

    /* Bridge tokens use 6-bit lengths. A 63-byte token is a semantic boundary:
       the transport does not distinguish "exactly 63 bytes" from a longer token
       that had to be truncated upstream, so the structural importer must defer
       to the text path there. */
    if (len == 63)
        return IMPORTED_BRIDGE_EXPR_DECODE_NEEDS_TEXT_FALLBACK;

    char *tok = arena_alloc(scratch, (size_t)len + 1u);
    memcpy(tok, bytes, len);
    tok[len] = '\0';

    if (tok[0] == '"' && len >= 2 && tok[len - 1] == '"') {
        size_t pos = 0;
        AtomId parsed = parse_sexpr_to_id(universe, tok, &pos);
        if (parsed == CETTA_ATOM_ID_NONE || pos != len)
            return IMPORTED_BRIDGE_EXPR_DECODE_NEEDS_TEXT_FALLBACK;
        *out_id = parsed;
        return IMPORTED_BRIDGE_EXPR_DECODE_OK;
    }

    if (strcmp(tok, "True") == 0) {
        *out_id = tu_intern_bool(universe, true);
        return IMPORTED_BRIDGE_EXPR_DECODE_OK;
    }
    if (strcmp(tok, "False") == 0) {
        *out_id = tu_intern_bool(universe, false);
        return IMPORTED_BRIDGE_EXPR_DECODE_OK;
    }
    if (strcmp(tok, "PI") == 0) {
        *out_id = tu_intern_float(universe, 3.14159265358979323846);
        return IMPORTED_BRIDGE_EXPR_DECODE_OK;
    }
    if (strcmp(tok, "EXP") == 0) {
        *out_id = tu_intern_float(universe, 2.71828182845904523536);
        return IMPORTED_BRIDGE_EXPR_DECODE_OK;
    }
    if (strcmp(tok, "NaN") == 0) {
        *out_id = tu_intern_float(universe, NAN);
        return IMPORTED_BRIDGE_EXPR_DECODE_OK;
    }
    if (strcmp(tok, "inf") == 0) {
        *out_id = tu_intern_float(universe, INFINITY);
        return IMPORTED_BRIDGE_EXPR_DECODE_OK;
    }
    if (strcmp(tok, "-inf") == 0) {
        *out_id = tu_intern_float(universe, -INFINITY);
        return IMPORTED_BRIDGE_EXPR_DECODE_OK;
    }

    if (imported_bridge_parse_integer_token_id(universe, tok, out_id))
        return IMPORTED_BRIDGE_EXPR_DECODE_OK;

    if (strchr(tok, '/') &&
        imported_bridge_parse_rational_token_id(universe, tok, out_id))
        return IMPORTED_BRIDGE_EXPR_DECODE_OK;

    if (strpbrk(tok, ".eE")) {
        char *fendp = NULL;
        /* Past the float range: the nearest float, as the parser reads it. */
        double fval = strtod(tok, &fendp);
        if (*fendp == '\0') {
            *out_id = tu_intern_float(universe, fval);
            return IMPORTED_BRIDGE_EXPR_DECODE_OK;
        }
    }

    /* These are encoded symbol bytes, after source parsing. Reapplying
     * namespace sugar would change literal and evaluator-owned symbols. */
    *out_id = tu_intern_symbol(universe, symbol_intern_cstr(g_symbols, tok));
    return IMPORTED_BRIDGE_EXPR_DECODE_OK;
}

static ImportedBridgeExprVarSlot *imported_bridge_expr_varmap_get_or_add(
    ImportedBridgeExprVarMap *vars,
    uint8_t index) {
    if (!vars)
        return NULL;
    for (uint32_t i = 0; i < vars->len; i++) {
        if (vars->items[i].index == index)
            return &vars->items[i];
    }
    if (vars->len >= vars->cap) {
        vars->cap = vars->cap ? vars->cap * 2u : 8u;
        vars->items = cetta_realloc(
            vars->items, sizeof(ImportedBridgeExprVarSlot) * vars->cap);
    }
    char name[32];
    snprintf(name, sizeof(name), "$__mork_p%u", (unsigned)index);
    vars->items[vars->len] = (ImportedBridgeExprVarSlot){
        .index = index,
        /* Bridge variable numbers are local to one decoded expression. */
        .var_id = fresh_var_id(),
        .spelling = symbol_intern_cstr(g_symbols, name),
    };
    return &vars->items[vars->len++];
}

static ImportedBridgeExprDecodeResult imported_bridge_expr_to_atom_id_rec(
    TermUniverse *universe,
    Arena *scratch,
    const uint8_t *expr,
    size_t expr_len,
    size_t *off,
    ImportedBridgeExprVarMap *vars,
    uint8_t *introduced_vars,
    AtomId *out_id) {
    if (!universe || !scratch || !expr || !off || !out_id ||
        !vars || !introduced_vars || *off >= expr_len)
        return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
    *out_id = CETTA_ATOM_ID_NONE;

    uint8_t tag = expr[*off];
    if (tag == IMPORTED_MORK_TAG_NEWVAR) {
        ImportedBridgeExprVarSlot *slot =
            imported_bridge_expr_varmap_get_or_add(vars, *introduced_vars);
        if (!slot)
            return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
        (*introduced_vars)++;
        (*off)++;
        *out_id = tu_intern_var(universe, slot->spelling, slot->var_id);
        return *out_id != CETTA_ATOM_ID_NONE ? IMPORTED_BRIDGE_EXPR_DECODE_OK
                                             : IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
    }
    if ((tag & IMPORTED_MORK_TAG_VARREF_MASK) == IMPORTED_MORK_TAG_VARREF_PREFIX) {
        uint8_t ref = (uint8_t)(tag & 0x3Fu);
        ImportedBridgeExprVarSlot *slot =
            imported_bridge_expr_varmap_get_or_add(vars, ref);
        if (!slot)
            return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
        (*off)++;
        *out_id = tu_intern_var(universe, slot->spelling, slot->var_id);
        return *out_id != CETTA_ATOM_ID_NONE ? IMPORTED_BRIDGE_EXPR_DECODE_OK
                                             : IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
    }

    if ((tag & IMPORTED_MORK_TAG_VARREF_MASK) == IMPORTED_MORK_TAG_SYMBOL_PREFIX) {
        uint32_t sym_len = (uint32_t)(tag & 0x3Fu);
        if (sym_len == 0 || *off + 1u + sym_len > expr_len)
            return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
        ImportedBridgeExprDecodeResult result =
            imported_bridge_token_to_atom_id(universe, scratch, expr + *off + 1u,
                                             sym_len, out_id);
        if (result != IMPORTED_BRIDGE_EXPR_DECODE_OK)
            return result;
        *off += 1u + sym_len;
        return IMPORTED_BRIDGE_EXPR_DECODE_OK;
    }

    uint32_t arity = (uint32_t)(tag & 0x3Fu);
    (*off)++;
    AtomId *children = arity ? cetta_malloc(sizeof(AtomId) * arity) : NULL;
    for (uint32_t i = 0; i < arity; i++) {
        ImportedBridgeExprDecodeResult child_result =
            imported_bridge_expr_to_atom_id_rec(universe, scratch, expr, expr_len,
                                                off, vars, introduced_vars,
                                                &children[i]);
        if (child_result != IMPORTED_BRIDGE_EXPR_DECODE_OK) {
            free(children);
            return child_result;
        }
    }
    *out_id = tu_expr_from_ids(universe, children, arity);
    free(children);
    return *out_id != CETTA_ATOM_ID_NONE ? IMPORTED_BRIDGE_EXPR_DECODE_OK
                                         : IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
}

static ImportedBridgeExprDecodeResult imported_bridge_expr_to_atom_id(
    TermUniverse *universe,
    Arena *scratch,
    const uint8_t *expr,
    size_t expr_len,
    AtomId *out_id) {
    size_t off = 0;
    uint8_t introduced_vars = 0;
    ImportedBridgeExprVarMap vars;
    imported_bridge_expr_varmap_init(&vars);
    ImportedBridgeExprDecodeResult result =
        imported_bridge_expr_to_atom_id_rec(universe, scratch, expr, expr_len,
                                            &off, &vars, &introduced_vars, out_id);
    if (result != IMPORTED_BRIDGE_EXPR_DECODE_OK) {
        imported_bridge_expr_varmap_free(&vars);
        return result;
    }
    if (off != expr_len) {
        imported_bridge_expr_varmap_free(&vars);
        return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
    }
    imported_bridge_expr_varmap_free(&vars);
    return *out_id != CETTA_ATOM_ID_NONE
        ? IMPORTED_BRIDGE_EXPR_DECODE_OK
        : IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
}

static ImportedBridgeExprDecodeResult imported_bridge_packet_expr_to_atom_id_rec(
    Arena *scratch,
    const uint8_t *expr,
    size_t expr_len,
    size_t *off,
    ImportedBridgeExprVarMap *vars,
    uint8_t *introduced_vars,
    Atom **out_atom) {
    if (!scratch || !expr || !off || !out_atom ||
        !vars || !introduced_vars || *off >= expr_len)
        return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;

    uint8_t tag = expr[(*off)++];
    switch (tag) {
    case IMPORTED_MORK_WIDE_TAG_NEWVAR: {
        ImportedBridgeExprVarSlot *slot =
            imported_bridge_expr_varmap_get_or_add(vars, *introduced_vars);
        if (!slot)
            return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
        (*introduced_vars)++;
        *out_atom = atom_var_with_spelling(scratch, slot->spelling, slot->var_id);
        return *out_atom ? IMPORTED_BRIDGE_EXPR_DECODE_OK
                         : IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
    }
    case IMPORTED_MORK_WIDE_TAG_VARREF: {
        if (*off >= expr_len)
            return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
        ImportedBridgeExprVarSlot *slot =
            imported_bridge_expr_varmap_get_or_add(vars, expr[(*off)++]);
        if (!slot)
            return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
        *out_atom = atom_var_with_spelling(scratch, slot->spelling, slot->var_id);
        return *out_atom ? IMPORTED_BRIDGE_EXPR_DECODE_OK
                         : IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
    }
    case IMPORTED_MORK_WIDE_TAG_SYMBOL: {
        uint32_t sym_len = 0;
        bool ok = true;
        if (!imported_bridge_read_u32(expr, expr_len, off, &sym_len) ||
            sym_len == 0 || *off + sym_len > expr_len)
            return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
        *out_atom = imported_bridge_parse_token_bytes(
            scratch, expr + *off, sym_len, true, &ok);
        if (!ok || !*out_atom)
            return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
        *off += sym_len;
        return IMPORTED_BRIDGE_EXPR_DECODE_OK;
    }
    case IMPORTED_MORK_WIDE_TAG_ARITY: {
        uint32_t arity = 0;
        if (!imported_bridge_read_u32(expr, expr_len, off, &arity))
            return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
        Atom **children = arity ? arena_alloc(scratch, sizeof(Atom *) * arity) : NULL;
        for (uint32_t i = 0; i < arity; i++) {
            ImportedBridgeExprDecodeResult child_result =
                imported_bridge_packet_expr_to_atom_id_rec(
                    scratch, expr, expr_len, off, vars, introduced_vars,
                    &children[i]);
            if (child_result != IMPORTED_BRIDGE_EXPR_DECODE_OK)
                return child_result;
        }
        *out_atom = atom_expr(scratch, children, arity);
        return *out_atom ? IMPORTED_BRIDGE_EXPR_DECODE_OK
                         : IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
    }
    default:
        return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
    }
}

static ImportedBridgeExprDecodeResult imported_bridge_packet_expr_to_atom_id(
    TermUniverse *universe,
    Arena *scratch,
    const uint8_t *expr,
    size_t expr_len,
    AtomId *out_id) {
    if (!universe || !scratch || !expr || !out_id || expr_len == 0)
        return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;

    size_t off = 0;
    uint8_t introduced_vars = 0;
    Atom *atom = NULL;
    ImportedBridgeExprVarMap vars;
    imported_bridge_expr_varmap_init(&vars);
    ImportedBridgeExprDecodeResult result =
        imported_bridge_packet_expr_to_atom_id_rec(
            scratch, expr, expr_len, &off, &vars, &introduced_vars, &atom);
    if (result != IMPORTED_BRIDGE_EXPR_DECODE_OK) {
        imported_bridge_expr_varmap_free(&vars);
        return result;
    }
    if (off != expr_len) {
        imported_bridge_expr_varmap_free(&vars);
        return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
    }
    *out_id = term_universe_store_atom_id(universe, NULL, atom);
    imported_bridge_expr_varmap_free(&vars);
    return *out_id != CETTA_ATOM_ID_NONE
        ? IMPORTED_BRIDGE_EXPR_DECODE_OK
        : IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
}

static void imported_opening_contexts_free(ImportedOpeningContext *contexts,
                                           uint32_t count) {
    if (!contexts)
        return;
    for (uint32_t i = 0; i < count; i++) {
        free(contexts[i].entries);
        contexts[i].entries = NULL;
        contexts[i].len = 0;
    }
    free(contexts);
}

static ImportedOpeningContext *imported_opening_context_lookup(
    ImportedOpeningContext *contexts,
    uint32_t count,
    uint32_t context_id) {
    for (uint32_t i = 0; i < count; i++) {
        if (contexts[i].context_id == context_id)
            return &contexts[i];
    }
    return NULL;
}

static ImportedOpeningExactEntry *imported_opening_context_slot(
    ImportedOpeningContext *context,
    uint16_t slot) {
    if (!context)
        return NULL;
    for (uint32_t i = 0; i < context->len; i++) {
        if (context->entries[i].slot == slot)
            return &context->entries[i];
    }
    return NULL;
}

static void imported_opening_var_map_free(ImportedOpeningVarMap *map) {
    if (!map)
        return;
    free(map->slots);
    free(map->reverse_slots);
    map->slots = NULL;
    map->cap = 0u;
    map->len = 0u;
    map->reverse_slots = NULL;
    map->reverse_cap = 0u;
    map->reverse_len = 0u;
}

static size_t imported_opening_mix64(uint64_t value) {
    value ^= value >> 30;
    value *= UINT64_C(0xbf58476d1ce4e5b9);
    value ^= value >> 27;
    value *= UINT64_C(0x94d049bb133111eb);
    value ^= value >> 31;
    return (size_t)value;
}

static size_t imported_opening_var_hash(uint32_t opening_instance,
                                        uint64_t source_identity) {
    return imported_opening_mix64(
        source_identity ^ ((uint64_t)opening_instance << 32));
}

static size_t imported_opening_reverse_hash(VarId opened_var_id) {
    return imported_opening_mix64(var_id_mix(opened_var_id));
}

static bool imported_opening_var_map_grow(ImportedOpeningVarMap *map) {
    size_t next_cap;
    ImportedOpeningVarSlot *next;

    if (!map)
        return false;
    next_cap = map->cap ? map->cap * 2u : 16u;
    if (next_cap < map->cap ||
        next_cap > SIZE_MAX / sizeof(*map->slots)) {
        return false;
    }
    next = cetta_malloc(next_cap * sizeof(*next));
    memset(next, 0, next_cap * sizeof(*next));
    for (size_t i = 0; i < map->cap; i++) {
        ImportedOpeningVarSlot slot = map->slots[i];
        if (slot.opening_instance == 0u)
            continue;
        size_t pos = imported_opening_var_hash(
            slot.opening_instance, slot.source_identity) & (next_cap - 1u);
        while (next[pos].opening_instance != 0u)
            pos = (pos + 1u) & (next_cap - 1u);
        next[pos] = slot;
    }
    free(map->slots);
    map->slots = next;
    map->cap = next_cap;
    return true;
}

static bool imported_opening_reverse_map_grow(ImportedOpeningVarMap *map) {
    size_t next_cap;
    ImportedOpeningReverseSlot *next;

    if (!map)
        return false;
    next_cap = map->reverse_cap ? map->reverse_cap * 2u : 16u;
    if (next_cap < map->reverse_cap ||
        next_cap > SIZE_MAX / sizeof(*map->reverse_slots)) {
        return false;
    }
    next = cetta_malloc(next_cap * sizeof(*next));
    memset(next, 0, next_cap * sizeof(*next));
    for (size_t i = 0; i < map->reverse_cap; i++) {
        ImportedOpeningReverseSlot slot = map->reverse_slots[i];
        if (var_id_is_none(slot.opened_var_id))
            continue;
        size_t pos = imported_opening_reverse_hash(slot.opened_var_id) &
                     (next_cap - 1u);
        while (!var_id_is_none(next[pos].opened_var_id))
            pos = (pos + 1u) & (next_cap - 1u);
        next[pos] = slot;
    }
    free(map->reverse_slots);
    map->reverse_slots = next;
    map->reverse_cap = next_cap;
    return true;
}

static bool imported_opening_var_map_get(
    ImportedOpeningVarMap *map,
    uint32_t opening_instance,
    uint64_t source_identity,
    VarId source_var_id,
    VarId *out_var_id) {
    size_t pos;

    if (!map || !out_var_id || opening_instance == 0u ||
        var_id_is_none(source_var_id))
        return false;
    if (map->cap == 0u || (map->len + 1u) * 2u > map->cap) {
        if (!imported_opening_var_map_grow(map))
            return false;
    }
    pos = imported_opening_var_hash(opening_instance, source_identity) &
          (map->cap - 1u);
    for (;;) {
        ImportedOpeningVarSlot *slot = &map->slots[pos];
        if (slot->opening_instance == 0u) {
            size_t reverse_pos;
            VarId fresh = fresh_var_id();
            if (var_id_is_none(fresh))
                return false;
            if (map->reverse_cap == 0u ||
                (map->reverse_len + 1u) * 2u > map->reverse_cap) {
                if (!imported_opening_reverse_map_grow(map))
                    return false;
            }
            reverse_pos = imported_opening_reverse_hash(fresh) &
                          (map->reverse_cap - 1u);
            while (!var_id_is_none(map->reverse_slots[reverse_pos].opened_var_id)) {
                if (var_id_eq(map->reverse_slots[reverse_pos].opened_var_id, fresh))
                    return false;
                reverse_pos = (reverse_pos + 1u) & (map->reverse_cap - 1u);
            }
            *slot = (ImportedOpeningVarSlot){
                .opening_instance = opening_instance,
                .source_identity = source_identity,
                .source_var_id = source_var_id,
                .opened_var_id = fresh,
            };
            map->reverse_slots[reverse_pos] = (ImportedOpeningReverseSlot){
                .opened_var_id = fresh,
                .source_var_id = source_var_id,
            };
            map->len++;
            map->reverse_len++;
            *out_var_id = fresh;
            return true;
        }
        if (slot->opening_instance == opening_instance &&
            slot->source_identity == source_identity) {
            if (!var_id_eq(slot->source_var_id, source_var_id))
                return false;
            *out_var_id = slot->opened_var_id;
            return true;
        }
        pos = (pos + 1u) & (map->cap - 1u);
    }
}

static bool imported_opening_source_var_id(VarId opened_var_id,
                                           VarId *out_source_var_id) {
    if (var_id_is_none(opened_var_id) || !out_source_var_id)
        return false;
    for (const ImportedOpeningScope *scope = g_imported_opening_scope;
         scope; scope = scope->previous) {
        const ImportedOpeningVarMap *map = scope->vars;
        size_t pos;
        if (!map || map->reverse_cap == 0u)
            continue;
        pos = imported_opening_reverse_hash(opened_var_id) &
              (map->reverse_cap - 1u);
        while (!var_id_is_none(map->reverse_slots[pos].opened_var_id)) {
            if (var_id_eq(map->reverse_slots[pos].opened_var_id, opened_var_id)) {
                *out_source_var_id = map->reverse_slots[pos].source_var_id;
                return true;
            }
            pos = (pos + 1u) & (map->reverse_cap - 1u);
        }
    }
    return false;
}

static Atom *imported_opening_restore_source_vars(Arena *a, Atom *atom,
                                                  bool *changed) {
    if (!a || !atom || !changed)
        return NULL;
    if (atom->kind == ATOM_VAR) {
        VarId source_var_id = VAR_ID_NONE;
        if (!imported_opening_source_var_id(atom->var_id, &source_var_id))
            return atom;
        *changed = true;
        return atom_var_like(a, atom, source_var_id);
    }
    if (atom->kind != ATOM_EXPR)
        return atom;

    Atom **children = atom->expr.len
        ? arena_alloc(a, sizeof(*children) * atom->expr.len)
        : NULL;
    bool child_changed = false;
    for (CettaExprIndex i = 0; i < atom->expr.len; i++) {
        bool this_changed = false;
        children[i] = imported_opening_restore_source_vars(
            a, atom->expr.elems[i], &this_changed);
        if (!children[i])
            return NULL;
        child_changed = child_changed || this_changed;
    }
    if (!child_changed)
        return atom;
    *changed = true;
    return atom_expr(a, children, atom->expr.len);
}

Atom *space_match_backend_restore_opening_provenance(Arena *a, Atom *atom) {
    bool changed = false;
    return imported_opening_restore_source_vars(a, atom, &changed);
}

static bool imported_opening_context_add_entry(ImportedOpeningContext *context,
                                               uint16_t slot,
                                               VarId var_id,
                                               SymbolId spelling) {
    if (!context || var_id_is_none(var_id) || spelling == SYMBOL_ID_NONE)
        return false;
    if (imported_opening_context_slot(context, slot))
        return false;
    context->entries = cetta_realloc(
        context->entries, sizeof(ImportedOpeningExactEntry) * (context->len + 1u));
    context->entries[context->len++] = (ImportedOpeningExactEntry){
        .slot = slot,
        .kind = IMPORTED_MORK_OPEN_REF_EXACT,
        .source_env = 0,
        .opening_instance = 0,
        .source_slot = 0,
        .var_id = var_id,
        .spelling = spelling,
        .query_slot = 0,
    };
    return true;
}

static bool imported_opening_context_add_query_slot_entry(
    ImportedOpeningContext *context,
    uint16_t slot,
    uint16_t query_slot) {
    if (!context)
        return false;
    if (imported_opening_context_slot(context, slot))
        return false;
    context->entries = cetta_realloc(
        context->entries, sizeof(ImportedOpeningExactEntry) * (context->len + 1u));
    context->entries[context->len++] = (ImportedOpeningExactEntry){
        .slot = slot,
        .kind = IMPORTED_MORK_OPEN_REF_QUERY_SLOT,
        .source_env = 0,
        .opening_instance = 0,
        .source_slot = 0,
        .var_id = VAR_ID_NONE,
        .spelling = SYMBOL_ID_NONE,
        .query_slot = query_slot,
    };
    return true;
}

static bool imported_opening_context_add_matched_entry(
    ImportedOpeningContext *context,
    uint16_t slot,
    uint8_t source_env,
    VarId var_id,
    SymbolId spelling) {
    if (!context || source_env == 0 || var_id_is_none(var_id) ||
        spelling == SYMBOL_ID_NONE)
        return false;
    if (imported_opening_context_slot(context, slot))
        return false;
    context->entries = cetta_realloc(
        context->entries, sizeof(ImportedOpeningExactEntry) * (context->len + 1u));
    context->entries[context->len++] = (ImportedOpeningExactEntry){
        .slot = slot,
        .kind = IMPORTED_MORK_OPEN_REF_MATCHED_EXACT,
        .source_env = source_env,
        .opening_instance = 0,
        .source_slot = 0,
        .var_id = var_id,
        .spelling = spelling,
        .query_slot = 0,
    };
    return true;
}

static bool imported_opening_context_add_matched_instance_entry(
    ImportedOpeningContext *context,
    uint16_t slot,
    uint32_t opening_instance,
    uint16_t source_slot,
    VarId var_id,
    SymbolId spelling) {
    if (!context || opening_instance == 0u || var_id_is_none(var_id) ||
        spelling == SYMBOL_ID_NONE)
        return false;
    if (imported_opening_context_slot(context, slot))
        return false;
    context->entries = cetta_realloc(
        context->entries, sizeof(ImportedOpeningExactEntry) * (context->len + 1u));
    context->entries[context->len++] = (ImportedOpeningExactEntry){
        .slot = slot,
        .kind = IMPORTED_MORK_OPEN_REF_MATCHED_INSTANCE,
        .source_env = 0,
        .opening_instance = opening_instance,
        .source_slot = source_slot,
        .var_id = var_id,
        .spelling = spelling,
        .query_slot = 0,
    };
    return true;
}

static bool imported_bridge_read_contextual_opening_contexts(
    const uint8_t *packet,
    size_t packet_len,
    size_t *off,
    uint32_t context_count,
    bool allow_query_refs,
    ImportedOpeningContext **out_contexts) {
    ImportedOpeningContext *contexts = NULL;
    uint64_t total_entries = 0;

    if (out_contexts)
        *out_contexts = NULL;
    if (!packet || !off || !out_contexts)
        return false;
    if (!imported_bridge_packet_count_ok(context_count))
        return false;
    if (context_count) {
        contexts = cetta_malloc(sizeof(ImportedOpeningContext) * context_count);
        memset(contexts, 0, sizeof(ImportedOpeningContext) * context_count);
    }

    for (uint32_t i = 0; i < context_count; i++) {
        uint32_t context_id = 0;
        uint32_t entry_count = 0;
        if (!imported_bridge_read_u32(packet, packet_len, off, &context_id) ||
            !imported_bridge_read_u32(packet, packet_len, off, &entry_count) ||
            imported_opening_context_lookup(contexts, i, context_id))
            goto fail;
        if (!imported_bridge_packet_count_sum_ok(total_entries, entry_count))
            goto fail;
        total_entries += entry_count;
        contexts[i].context_id = context_id;
        for (uint32_t entry_idx = 0; entry_idx < entry_count; entry_idx++) {
            uint16_t slot = 0;
            uint8_t kind = 0;
            uint8_t reserved = 0;
            if (!imported_bridge_read_u16(packet, packet_len, off, &slot) ||
                !imported_bridge_read_u8(packet, packet_len, off, &kind) ||
                !imported_bridge_read_u8(packet, packet_len, off, &reserved) ||
                reserved != 0)
                goto fail;

            if (kind == IMPORTED_MORK_OPEN_REF_EXACT) {
                VarId var_id = VAR_ID_NONE;
                uint32_t spelling_len = 0;
                SymbolId spelling = SYMBOL_ID_NONE;
                if (!imported_bridge_read_var_id(packet, packet_len, off, &var_id) ||
                    !imported_bridge_read_u32(packet, packet_len, off, &spelling_len) ||
                    spelling_len == 0 ||
                    *off + (size_t)spelling_len > packet_len)
                    goto fail;
                spelling = symbol_intern_bytes(g_symbols, packet + *off, spelling_len);
                *off += spelling_len;
                if (!imported_opening_context_add_entry(
                        &contexts[i], slot, var_id, spelling))
                    goto fail;
            } else if (kind == IMPORTED_MORK_OPEN_REF_QUERY_SLOT && allow_query_refs) {
                uint16_t query_slot = 0;
                if (!imported_bridge_read_u16(packet, packet_len, off, &query_slot) ||
                    !imported_opening_context_add_query_slot_entry(
                        &contexts[i], slot, query_slot))
                    goto fail;
            } else if (kind == IMPORTED_MORK_OPEN_REF_MATCHED_EXACT &&
                       allow_query_refs) {
                uint8_t source_env = 0;
                uint8_t matched_reserved = 0;
                VarId var_id = VAR_ID_NONE;
                uint32_t spelling_len = 0;
                SymbolId spelling = SYMBOL_ID_NONE;
                if (!imported_bridge_read_u8(packet, packet_len, off, &source_env) ||
                    !imported_bridge_read_u8(packet, packet_len, off,
                                             &matched_reserved) ||
                    source_env == 0 || matched_reserved != 0 ||
                    !imported_bridge_read_var_id(packet, packet_len, off, &var_id) ||
                    !imported_bridge_read_u32(packet, packet_len, off,
                                              &spelling_len) ||
                    spelling_len == 0 ||
                    *off + (size_t)spelling_len > packet_len)
                    goto fail;
                spelling = symbol_intern_bytes(g_symbols, packet + *off,
                                               spelling_len);
                *off += spelling_len;
                if (!imported_opening_context_add_matched_entry(
                        &contexts[i], slot, source_env, var_id,
                        spelling))
                    goto fail;
            } else if (kind == IMPORTED_MORK_OPEN_REF_MATCHED_INSTANCE &&
                       allow_query_refs) {
                uint32_t opening_instance = 0;
                uint16_t source_slot = 0;
                VarId var_id = VAR_ID_NONE;
                uint32_t spelling_len = 0;
                SymbolId spelling = SYMBOL_ID_NONE;
                if (!imported_bridge_read_u32(packet, packet_len, off,
                                              &opening_instance) ||
                    opening_instance == 0u ||
                    !imported_bridge_read_u16(packet, packet_len, off,
                                              &source_slot) ||
                    !imported_bridge_read_var_id(packet, packet_len, off, &var_id) ||
                    !imported_bridge_read_u32(packet, packet_len, off,
                                              &spelling_len) ||
                    spelling_len == 0 ||
                    *off + (size_t)spelling_len > packet_len)
                    goto fail;
                spelling = symbol_intern_bytes(g_symbols, packet + *off,
                                               spelling_len);
                *off += spelling_len;
                if (!imported_opening_context_add_matched_instance_entry(
                        &contexts[i], slot, opening_instance, source_slot,
                        var_id, spelling))
                    goto fail;
            } else {
                goto fail;
            }
        }
    }

    *out_contexts = contexts;
    return true;

fail:
    imported_opening_contexts_free(contexts, context_count);
    return false;
}

static ImportedBridgeExprDecodeResult imported_bridge_packet_expr_to_atom_id_exact_rec(
    Arena *scratch,
    const uint8_t *expr,
    size_t expr_len,
    size_t *off,
    ImportedOpeningContext *context,
    uint16_t *introduced_vars,
    Atom **out_atom) {
    if (!scratch || !expr || !off || !out_atom || !introduced_vars ||
        *off >= expr_len)
        return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;

    uint8_t tag = expr[(*off)++];
    switch (tag) {
    case IMPORTED_MORK_WIDE_TAG_NEWVAR: {
        ImportedOpeningExactEntry *entry =
            imported_opening_context_slot(context, *introduced_vars);
        (*introduced_vars)++;
        if (!entry || entry->kind != IMPORTED_MORK_OPEN_REF_EXACT)
            return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
        *out_atom = atom_var_with_spelling(scratch, entry->spelling, entry->var_id);
        return *out_atom ? IMPORTED_BRIDGE_EXPR_DECODE_OK
                         : IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
    }
    case IMPORTED_MORK_WIDE_TAG_VARREF: {
        uint8_t slot = 0;
        if (!imported_bridge_read_u8(expr, expr_len, off, &slot))
            return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
        ImportedOpeningExactEntry *entry =
            imported_opening_context_slot(context, slot);
        if (!entry || entry->kind != IMPORTED_MORK_OPEN_REF_EXACT)
            return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
        *out_atom = atom_var_with_spelling(scratch, entry->spelling, entry->var_id);
        return *out_atom ? IMPORTED_BRIDGE_EXPR_DECODE_OK
                         : IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
    }
    case IMPORTED_MORK_WIDE_TAG_SYMBOL: {
        uint32_t sym_len = 0;
        bool ok = true;
        if (!imported_bridge_read_u32(expr, expr_len, off, &sym_len) ||
            sym_len == 0 || *off + sym_len > expr_len)
            return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
        *out_atom = imported_bridge_parse_token_bytes(
            scratch, expr + *off, sym_len, true, &ok);
        if (!ok || !*out_atom)
            return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
        *off += sym_len;
        return IMPORTED_BRIDGE_EXPR_DECODE_OK;
    }
    case IMPORTED_MORK_WIDE_TAG_ARITY: {
        uint32_t arity = 0;
        if (!imported_bridge_read_u32(expr, expr_len, off, &arity))
            return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
        Atom **children = arity ? arena_alloc(scratch, sizeof(Atom *) * arity) : NULL;
        for (uint32_t i = 0; i < arity; i++) {
            ImportedBridgeExprDecodeResult child_result =
                imported_bridge_packet_expr_to_atom_id_exact_rec(
                    scratch, expr, expr_len, off, context, introduced_vars,
                    &children[i]);
            if (child_result != IMPORTED_BRIDGE_EXPR_DECODE_OK)
                return child_result;
        }
        *out_atom = atom_expr(scratch, children, arity);
        return *out_atom ? IMPORTED_BRIDGE_EXPR_DECODE_OK
                         : IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
    }
    default:
        return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
    }
}

static ImportedBridgeExprDecodeResult imported_bridge_packet_expr_to_atom_id_exact(
    TermUniverse *universe,
    Arena *scratch,
    const uint8_t *expr,
    size_t expr_len,
    ImportedOpeningContext *context,
    AtomId *out_id) {
    if (!universe || !scratch || !expr || !out_id || expr_len == 0)
        return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;

    size_t off = 0;
    uint16_t introduced_vars = 0;
    Atom *atom = NULL;
    ImportedBridgeExprDecodeResult result =
        imported_bridge_packet_expr_to_atom_id_exact_rec(
            scratch, expr, expr_len, &off, context, &introduced_vars, &atom);
    if (result != IMPORTED_BRIDGE_EXPR_DECODE_OK || off != expr_len)
        return IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
    *out_id = term_universe_store_atom_id(universe, NULL, atom);
    return *out_id != CETTA_ATOM_ID_NONE
        ? IMPORTED_BRIDGE_EXPR_DECODE_OK
        : IMPORTED_BRIDGE_EXPR_DECODE_ERROR;
}

static Atom *imported_bridge_parse_value_contextual_rec(
    Arena *a,
    const uint8_t *expr,
    size_t len,
    size_t *off,
    ImportedOpeningContext *context,
    ImportedBridgeVarMap *query_vars,
    ImportedOpeningVarMap *atom_openings,
    ImportedOpeningVarMap *cursor_openings,
    uint16_t *introduced_vars,
    bool *ok) {
    if (!a || !expr || !off || !context || !query_vars || !atom_openings ||
        !introduced_vars || !ok || !*ok || *off >= len) {
        if (ok) *ok = false;
        return NULL;
    }

    uint8_t tag = expr[(*off)++];
    switch (tag) {
    case IMPORTED_MORK_WIDE_TAG_NEWVAR: {
        ImportedOpeningExactEntry *entry =
            imported_opening_context_slot(context, *introduced_vars);
        (*introduced_vars)++;
        if (!entry) {
            *ok = false;
            return NULL;
        }
        if (entry->kind == IMPORTED_MORK_OPEN_REF_EXACT) {
            return atom_var_with_spelling(a, entry->spelling, entry->var_id);
        }
        if (entry->kind == IMPORTED_MORK_OPEN_REF_QUERY_SLOT) {
            ImportedBridgeVarSlot *slot =
                imported_bridge_varmap_lookup(query_vars, entry->query_slot);
            if (!slot) {
                *ok = false;
                return NULL;
            }
            return atom_var_with_spelling(a, slot->spelling, slot->var_id);
        }
        if (entry->kind == IMPORTED_MORK_OPEN_REF_MATCHED_EXACT) {
            VarId opened_var_id = VAR_ID_NONE;
            if (!imported_opening_var_map_get(
                    atom_openings, entry->source_env,
                    var_id_mix(entry->var_id), entry->var_id,
                    &opened_var_id)) {
                *ok = false;
                return NULL;
            }
            return atom_var_with_spelling(
                a, entry->spelling, opened_var_id);
        }
        if (entry->kind == IMPORTED_MORK_OPEN_REF_MATCHED_INSTANCE) {
            VarId opened_var_id = VAR_ID_NONE;
            if (!imported_opening_var_map_get(
                    cursor_openings, entry->opening_instance,
                    (uint64_t)entry->source_slot, entry->var_id,
                    &opened_var_id)) {
                *ok = false;
                return NULL;
            }
            return atom_var_with_spelling(
                a, entry->spelling, opened_var_id);
        }
        *ok = false;
        return NULL;
    }
    case IMPORTED_MORK_WIDE_TAG_VARREF: {
        uint8_t slot_idx = 0;
        if (!imported_bridge_read_u8(expr, len, off, &slot_idx)) {
            *ok = false;
            return NULL;
        }
        ImportedOpeningExactEntry *entry =
            imported_opening_context_slot(context, slot_idx);
        if (!entry) {
            *ok = false;
            return NULL;
        }
        if (entry->kind == IMPORTED_MORK_OPEN_REF_EXACT) {
            return atom_var_with_spelling(a, entry->spelling, entry->var_id);
        }
        if (entry->kind == IMPORTED_MORK_OPEN_REF_QUERY_SLOT) {
            ImportedBridgeVarSlot *slot =
                imported_bridge_varmap_lookup(query_vars, entry->query_slot);
            if (!slot) {
                *ok = false;
                return NULL;
            }
            return atom_var_with_spelling(a, slot->spelling, slot->var_id);
        }
        if (entry->kind == IMPORTED_MORK_OPEN_REF_MATCHED_EXACT) {
            VarId opened_var_id = VAR_ID_NONE;
            if (!imported_opening_var_map_get(
                    atom_openings, entry->source_env,
                    var_id_mix(entry->var_id), entry->var_id,
                    &opened_var_id)) {
                *ok = false;
                return NULL;
            }
            return atom_var_with_spelling(
                a, entry->spelling, opened_var_id);
        }
        if (entry->kind == IMPORTED_MORK_OPEN_REF_MATCHED_INSTANCE) {
            VarId opened_var_id = VAR_ID_NONE;
            if (!imported_opening_var_map_get(
                    cursor_openings, entry->opening_instance,
                    (uint64_t)entry->source_slot, entry->var_id,
                    &opened_var_id)) {
                *ok = false;
                return NULL;
            }
            return atom_var_with_spelling(
                a, entry->spelling, opened_var_id);
        }
        *ok = false;
        return NULL;
    }
    case IMPORTED_MORK_WIDE_TAG_SYMBOL: {
        uint32_t sym_len = 0;
        if (!imported_bridge_read_u32(expr, len, off, &sym_len) ||
            sym_len == 0 || *off + sym_len > len) {
            *ok = false;
            return NULL;
        }
        Atom *atom = imported_bridge_parse_token_bytes(
            a, expr + *off, sym_len, true, ok);
        if (!*ok)
            return NULL;
        *off += sym_len;
        return atom;
    }
    case IMPORTED_MORK_WIDE_TAG_ARITY: {
        uint32_t arity = 0;
        if (!imported_bridge_read_u32(expr, len, off, &arity)) {
            *ok = false;
            return NULL;
        }
        Atom **elems = arity ? arena_alloc(a, sizeof(Atom *) * arity) : NULL;
        for (uint32_t i = 0; i < arity; i++) {
            elems[i] = imported_bridge_parse_value_contextual_rec(
                a, expr, len, off, context, query_vars, atom_openings,
                cursor_openings,
                introduced_vars, ok);
            if (!*ok)
                return NULL;
        }
        return atom_expr(a, elems, arity);
    }
    default:
        *ok = false;
        return NULL;
    }
}

static Atom *imported_bridge_parse_value_contextual(
    Arena *a,
    const uint8_t *expr,
    uint32_t expr_len,
    uint32_t value_flags,
    ImportedOpeningContext *context,
    ImportedBridgeVarMap *query_vars,
    ImportedOpeningVarMap *atom_openings,
    ImportedOpeningVarMap *cursor_openings,
    bool *ok) {
    size_t off = 0;
    uint16_t introduced_vars = 0;
    if (!ok || !*ok || !expr || expr_len == 0 || !context || !query_vars ||
        !atom_openings || value_flags != 0) {
        if (ok) *ok = false;
        return NULL;
    }
    Atom *value = imported_bridge_parse_value_contextual_rec(
        a, expr, expr_len, &off, context, query_vars, atom_openings,
        cursor_openings,
        &introduced_vars, ok);
    if (!*ok || off != expr_len) {
        *ok = false;
        return NULL;
    }
    return value;
}

static bool imported_bridge_visit_contextual_query_atoms_packet(
    Arena *a,
    const uint8_t *packet,
    size_t packet_len,
    uint64_t atom_count,
    ImportedBridgeVarMap *query_vars,
    const Bindings *seed,
    bool repeat_multiplicity,
    ImportedOpeningVarMap *cursor_openings,
    CettaMorkBindingsVisitor visitor,
    void *ctx) {
    size_t off = 0;
    uint32_t magic = 0;
    uint16_t version = 0;
    uint16_t flags = 0;
    uint64_t parsed_atoms = 0;
    uint32_t context_count = 0;
    ImportedOpeningContext *contexts = NULL;
    bool success = true;
    bool direct_multiplicity = false;

    if (!a || !packet || !query_vars || !visitor)
        return false;

    if (!imported_bridge_read_u32(packet, packet_len, &off, &magic) ||
        !imported_bridge_read_u16(packet, packet_len, &off, &version) ||
        !imported_bridge_read_u16(packet, packet_len, &off, &flags) ||
        !imported_bridge_read_u64(packet, packet_len, &off, &parsed_atoms) ||
        !imported_bridge_read_u32(packet, packet_len, &off, &context_count))
        return false;
    direct_multiplicity =
        version == IMPORTED_MORK_CONTEXTUAL_INDEXED_ATOMS_WIRE_VERSION &&
        flags == IMPORTED_MORK_CONTEXTUAL_INDEXED_QUERY_ATOMS_FLAGS;
    if (magic != IMPORTED_MORK_QUERY_ONLY_V2_MAGIC ||
        !((version == IMPORTED_MORK_CONTEXTUAL_ATOMS_WIRE_VERSION &&
           flags == IMPORTED_MORK_CONTEXTUAL_QUERY_ATOMS_FLAGS) ||
          direct_multiplicity) ||
        parsed_atoms != atom_count)
        return false;
    if (!imported_bridge_packet_count_ok(parsed_atoms))
        return false;

    if (!imported_bridge_read_contextual_opening_contexts(
            packet, packet_len, &off, context_count, true, &contexts))
        return false;

    for (uint64_t atom_index = 0; atom_index < parsed_atoms && success; atom_index++) {
        uint64_t multiplicity = 1u;
        uint32_t binding_count = 0;
        ImportedOpeningVarMap atom_openings = {0};
        Bindings merged;
        bool merged_inited = false;

        if ((direct_multiplicity &&
             (!imported_bridge_read_u64(packet, packet_len, &off,
                                        &multiplicity) ||
              multiplicity == 0u)) ||
            !imported_bridge_read_u32(packet, packet_len, &off, &binding_count)) {
            success = false;
            break;
        }
        if (!imported_bridge_packet_count_ok(binding_count)) {
            success = false;
            break;
        }

        if (seed) {
            if (!bindings_clone(&merged, seed)) {
                success = false;
                break;
            }
        } else {
            bindings_init(&merged);
        }
        merged_inited = true;

        for (uint32_t bi = 0; bi < binding_count && success; bi++) {
            uint16_t query_slot = 0;
            uint32_t value_context_id = 0;
            uint32_t value_flags = 0;
            uint32_t expr_len = 0;

            if (!imported_bridge_read_u16(packet, packet_len, &off, &query_slot) ||
                !imported_bridge_read_u32(packet, packet_len, &off, &value_context_id) ||
                !imported_bridge_read_u32(packet, packet_len, &off, &value_flags) ||
                !imported_bridge_read_u32(packet, packet_len, &off, &expr_len) ||
                off + expr_len > packet_len) {
                success = false;
                break;
            }

            ImportedBridgeVarSlot *key_slot =
                imported_bridge_varmap_lookup(query_vars, query_slot);
            ImportedOpeningContext *value_context =
                imported_opening_context_lookup(contexts, context_count,
                                                value_context_id);
            if (!key_slot || !value_context) {
                success = false;
                break;
            }

            bool value_ok = true;
            Atom *value = imported_bridge_parse_value_contextual(
                a, packet + off, expr_len, value_flags, value_context, query_vars,
                &atom_openings, cursor_openings, &value_ok);
            off += expr_len;
            if (!value_ok ||
                !bindings_add_id(&merged, key_slot->var_id,
                                 key_slot->spelling, value)) {
                success = false;
                break;
            }
        }

        if (success) {
            uint64_t repeats = repeat_multiplicity ? multiplicity : 1u;
            ImportedOpeningScope opening_scope = {
                .vars = cursor_openings,
                .previous = g_imported_opening_scope,
            };
            if (cursor_openings)
                g_imported_opening_scope = &opening_scope;
            for (uint64_t rep = 0u; rep < repeats; rep++) {
                if (!visitor(&merged, ctx)) {
                    success = false;
                    break;
                }
            }
            if (cursor_openings)
                g_imported_opening_scope = opening_scope.previous;
        }
        if (merged_inited)
            bindings_free(&merged);
        imported_opening_var_map_free(&atom_openings);
    }

    if (success && off != packet_len)
        success = false;
    imported_opening_contexts_free(contexts, context_count);
    return success;
}

static bool imported_bridge_contextual_exact_atoms_append_atom(AtomId **items,
                                                              CettaCount *len,
                                                              CettaCount *cap,
                                                              AtomId atom_id,
                                                              uint32_t multiplicity) {
    CettaCount limit;
    CettaCount needed;
    CettaCount next;
    if (!items || !len || !cap || atom_id == CETTA_ATOM_ID_NONE ||
        multiplicity == 0)
        return false;
    limit = (CettaCount)space_match_backend_packet_materialization_limit();
    if (*len > limit || (CettaCount)multiplicity > limit - *len) {
        space_match_backend_set_error(SPACE_MATCH_BACKEND_ERROR_PACKET_TOO_LARGE);
        return false;
    }
    needed = *len + (CettaCount)multiplicity;
    if (needed > *cap) {
        next = *cap ? *cap : 8u;
        while (next < needed) {
            if (next > limit / 2u)
                next = needed;
            else
                next *= 2u;
        }
        if (next > limit)
            next = limit;
        if (next < needed) {
            space_match_backend_set_error(SPACE_MATCH_BACKEND_ERROR_PACKET_TOO_LARGE);
            return false;
        }
        *items = cetta_realloc(*items, sizeof(AtomId) * (size_t)next);
        *cap = next;
    }
    for (uint32_t i = 0; i < multiplicity; i++)
        (*items)[(*len)++] = atom_id;
    return true;
}

static bool imported_bridge_decode_contextual_exact_atoms(
    TermUniverse *universe,
    Arena *scratch,
    ImportedBridgeExprMemo *memo,
    const uint8_t *packet,
    size_t packet_len,
    AtomId **out_items,
    CettaCount *out_len) {
    size_t off = 0;
    uint32_t magic = 0;
    uint16_t version = 0;
    uint16_t flags = 0;
    uint64_t atom_count = 0;
    uint32_t context_count = 0;
    ImportedOpeningContext *contexts = NULL;
    AtomId *items = NULL;
    CettaCount len = 0;
    CettaCount cap = 0;
    uint64_t total_entries = 0;
    bool ok = false;
    (void)memo;

    if (out_items)
        *out_items = NULL;
    if (out_len)
        *out_len = 0;
    if (!universe || !scratch || !memo || !packet || !out_items || !out_len)
        return false;

    if (!imported_bridge_read_u32(packet, packet_len, &off, &magic) ||
        !imported_bridge_read_u16(packet, packet_len, &off, &version) ||
        !imported_bridge_read_u16(packet, packet_len, &off, &flags) ||
        !imported_bridge_read_u64(packet, packet_len, &off, &atom_count) ||
        !imported_bridge_read_u32(packet, packet_len, &off, &context_count))
        goto done;

    if (magic != IMPORTED_MORK_QUERY_ONLY_V2_MAGIC ||
        version != IMPORTED_MORK_CONTEXTUAL_ATOMS_WIRE_VERSION ||
        flags != IMPORTED_MORK_CONTEXTUAL_EXACT_ATOMS_FLAGS)
        goto done;
    if (!imported_bridge_packet_count_ok(atom_count)) {
        goto done;
    }
    if ((atom_count == 0 && context_count != 0) ||
        (atom_count != 0 && context_count == 0))
        goto done;
    if (!imported_bridge_packet_count_ok(context_count))
        goto done;

    if (context_count) {
        contexts = cetta_malloc(sizeof(ImportedOpeningContext) * context_count);
        memset(contexts, 0, sizeof(ImportedOpeningContext) * context_count);
    }
    for (uint32_t i = 0; i < context_count; i++) {
        uint32_t context_id = 0;
        uint32_t entry_count = 0;
        if (!imported_bridge_read_u32(packet, packet_len, &off, &context_id) ||
            !imported_bridge_read_u32(packet, packet_len, &off, &entry_count) ||
            imported_opening_context_lookup(contexts, i, context_id))
            goto done;
        if (!imported_bridge_packet_count_sum_ok(total_entries, entry_count))
            goto done;
        total_entries += entry_count;
        contexts[i].context_id = context_id;
        for (uint32_t entry_idx = 0; entry_idx < entry_count; entry_idx++) {
            uint16_t slot = 0;
            uint8_t kind = 0;
            uint8_t reserved = 0;
            VarId var_id = VAR_ID_NONE;
            uint32_t spelling_len = 0;
            SymbolId spelling = SYMBOL_ID_NONE;
            if (!imported_bridge_read_u16(packet, packet_len, &off, &slot) ||
                !imported_bridge_read_u8(packet, packet_len, &off, &kind) ||
                !imported_bridge_read_u8(packet, packet_len, &off, &reserved) ||
                kind != IMPORTED_MORK_OPEN_REF_EXACT ||
                reserved != 0 ||
                !imported_bridge_read_var_id(packet, packet_len, &off, &var_id) ||
                !imported_bridge_read_u32(packet, packet_len, &off, &spelling_len) ||
                spelling_len == 0 ||
                off + (size_t)spelling_len > packet_len)
                goto done;
            spelling = symbol_intern_bytes(g_symbols, packet + off, spelling_len);
            off += spelling_len;
            if (!imported_opening_context_add_entry(
                    &contexts[i], slot, var_id, spelling))
                goto done;
        }
    }

    for (uint64_t atom_index = 0; atom_index < atom_count; atom_index++) {
        ArenaMark scratch_mark = arena_mark(scratch);
        uint32_t context_id = 0;
        uint32_t multiplicity = 0;
        uint32_t expr_len = 0;
        AtomId atom_id = CETTA_ATOM_ID_NONE;
        ImportedBridgeExprDecodeResult result;
        ImportedOpeningContext *context = NULL;

        if (!imported_bridge_read_u32(packet, packet_len, &off, &context_id) ||
            !imported_bridge_read_u32(packet, packet_len, &off, &multiplicity) ||
            !imported_bridge_read_u32(packet, packet_len, &off, &expr_len) ||
            multiplicity == 0 ||
            off + (size_t)expr_len > packet_len) {
            arena_reset(scratch, scratch_mark);
            goto done;
        }
        context = imported_opening_context_lookup(contexts, context_count, context_id);
        if (!context) {
            arena_reset(scratch, scratch_mark);
            goto done;
        }

        result = imported_bridge_packet_expr_to_atom_id_exact(
            universe, scratch, packet + off, expr_len, context, &atom_id);
        off += expr_len;
        if (result != IMPORTED_BRIDGE_EXPR_DECODE_OK ||
            !imported_bridge_contextual_exact_atoms_append_atom(&items, &len, &cap,
                                                    atom_id, multiplicity)) {
            arena_reset(scratch, scratch_mark);
            goto done;
        }
        arena_reset(scratch, scratch_mark);
    }

    if (off != packet_len)
        goto done;

    *out_items = items;
    *out_len = len;
    items = NULL;
    ok = true;

done:
    imported_opening_contexts_free(contexts, context_count);
    free(items);
    return ok;
}

static bool imported_bridge_decode_expr_atom_packet_append(
    TermUniverse *universe,
    Arena *scratch,
    ImportedBridgeExprMemo *memo,
    const uint8_t *packet,
    size_t packet_len,
    uint64_t packet_atoms,
    AtomId **items,
    CettaCount *len,
    CettaCount *cap) {
    size_t off = 0;
    uint64_t decoded_atoms = 0;
    uint64_t limit = space_match_backend_packet_materialization_limit();

    if (!universe || !scratch || !memo || !items || !len || !cap)
        return false;
    if (packet_atoms == 0)
        return packet_len == 0;
    if (!packet)
        return false;
    if ((uint64_t)*len > limit || packet_atoms > limit - (uint64_t)*len) {
        space_match_backend_set_error(SPACE_MATCH_BACKEND_ERROR_PACKET_TOO_LARGE);
        return false;
    }

    while (off < packet_len) {
        ArenaMark scratch_mark = arena_mark(scratch);
        AtomId atom_id = CETTA_ATOM_ID_NONE;
        uint32_t expr_len = 0;
        ImportedBridgeExprDecodeResult result;

        if (!imported_bridge_read_u32(packet, packet_len, &off, &expr_len) ||
            off + expr_len > packet_len) {
            arena_reset(scratch, scratch_mark);
            return false;
        }
        result = imported_bridge_packet_expr_to_atom_id_cached(
            universe, scratch, memo, packet + off, expr_len, &atom_id);
        off += expr_len;
        if (result != IMPORTED_BRIDGE_EXPR_DECODE_OK ||
            atom_id == CETTA_ATOM_ID_NONE ||
            !imported_bridge_contextual_exact_atoms_append_atom(
                items, len, cap, atom_id, 1)) {
            arena_reset(scratch, scratch_mark);
            return false;
        }
        decoded_atoms++;
        arena_reset(scratch, scratch_mark);
    }

    return decoded_atoms == packet_atoms;
}

static bool imported_bridge_decode_expr_atoms_from_cursor(
    TermUniverse *universe,
    Arena *scratch,
    ImportedBridgeExprMemo *memo,
    CettaMorkSpaceHandle *bridge,
    AtomId **out_items,
    CettaCount *out_len) {
    CettaMorkCursorHandle *cursor = NULL;
    AtomId *items = NULL;
    CettaCount len = 0;
    CettaCount cap = 0;
    bool ok = true;

    if (out_items)
        *out_items = NULL;
    if (out_len)
        *out_len = 0;
    if (!universe || !scratch || !memo || !bridge || !out_items || !out_len)
        return false;

    cursor = cetta_mork_bridge_cursor_new(bridge);
    if (!cursor)
        return false;

    while (ok) {
        uint8_t *packet = NULL;
        size_t packet_len = 0;
        uint64_t packet_atoms = 0;

        ok = cetta_mork_bridge_cursor_next_expr_atoms(
            cursor,
            IMPORTED_MORK_CURSOR_EXPR_ATOM_BATCH_ATOMS,
            IMPORTED_MORK_CURSOR_EXPR_ATOM_BATCH_BYTES,
            &packet, &packet_len, &packet_atoms);
        if (ok && packet_atoms == 0) {
            ok = packet_len == 0;
            cetta_mork_bridge_bytes_free(packet, packet_len);
            break;
        }
        if (ok) {
            ok = imported_bridge_decode_expr_atom_packet_append(
                universe, scratch, memo, packet, packet_len, packet_atoms,
                &items, &len, &cap);
        }
        cetta_mork_bridge_bytes_free(packet, packet_len);
    }

    cetta_mork_bridge_cursor_free(cursor);
    if (!ok) {
        free(items);
        return false;
    }

    *out_items = items;
    *out_len = len;
    return true;
}

static bool imported_bridge_decode_expr_atoms_from_dump(
    TermUniverse *universe,
    Arena *scratch,
    ImportedBridgeExprMemo *memo,
    CettaMorkSpaceHandle *bridge,
    AtomId **out_items,
    CettaCount *out_len) {
    uint8_t *packet = NULL;
    size_t packet_len = 0;
    uint64_t packet_atoms = 0;
    AtomId *items = NULL;
    CettaCount len = 0;
    CettaCount cap = 0;
    bool ok = false;

    if (out_items)
        *out_items = NULL;
    if (out_len)
        *out_len = 0;
    if (!universe || !scratch || !memo || !bridge || !out_items || !out_len)
        return false;

    if (!cetta_mork_bridge_space_dump_expr_atoms(
            bridge, &packet, &packet_len, &packet_atoms))
        return false;

    ok = imported_bridge_decode_expr_atom_packet_append(
        universe, scratch, memo, packet, packet_len, packet_atoms,
        &items, &len, &cap);
    cetta_mork_bridge_bytes_free(packet, packet_len);
    if (!ok) {
        free(items);
        return false;
    }

    *out_items = items;
    *out_len = len;
    return true;
}

static bool imported_bridge_visit_atoms_dump(
    CettaMorkSpaceHandle *bridge,
    TermUniverse *universe,
    Arena *scratch,
    CettaMorkAtomVisitor visitor,
    void *ctx) {
    uint8_t *packet = NULL;
    size_t packet_len = 0;
    uint64_t packet_atoms = 0;
    char *text = NULL;
    size_t pos = 0;
    uint64_t decoded_atoms = 0;
    bool ok = false;

    if (!bridge || !universe || !scratch || !visitor)
        return false;
    if (!cetta_mork_bridge_space_dump(bridge, &packet, &packet_len, &packet_atoms))
        return false;
    if (packet_atoms == 0) {
        cetta_mork_bridge_bytes_free(packet, packet_len);
        return packet_len == 0;
    }
    if (!packet || packet_len == 0) {
        cetta_mork_bridge_bytes_free(packet, packet_len);
        return false;
    }

    text = arena_alloc(scratch, packet_len + 1u);
    memcpy(text, packet, packet_len);
    text[packet_len] = '\0';
    cetta_mork_bridge_bytes_free(packet, packet_len);
    packet = NULL;

    while (text[pos]) {
        size_t before = pos;
        AtomId atom_id = parse_sexpr_to_id(universe, text, &pos);
        Atom *atom = NULL;

        if (atom_id == CETTA_ATOM_ID_NONE) {
            while (text[pos] && isspace((unsigned char)text[pos]))
                pos++;
            ok = (text[pos] == '\0');
            return ok && decoded_atoms == packet_atoms;
        }
        if (pos == before)
            return false;

        atom = term_universe_get_atom(universe, atom_id);
        if (!atom || !visitor(atom, ctx))
            return false;
        decoded_atoms++;
    }

    return decoded_atoms == packet_atoms;
}

typedef enum {
    IMPORTED_BRIDGE_PACKET_VISIT_ERROR = 0,
    IMPORTED_BRIDGE_PACKET_VISIT_COMPLETE = 1,
    IMPORTED_BRIDGE_PACKET_VISIT_STOPPED = 2,
} ImportedBridgePacketVisitResult;

static ImportedBridgePacketVisitResult imported_bridge_visit_expr_atom_packet(
    TermUniverse *universe,
    Arena *scratch,
    ImportedBridgeExprMemo *memo,
    const uint8_t *packet,
    size_t packet_len,
    uint64_t packet_atoms,
    CettaMorkAtomVisitor visitor,
    void *ctx) {
    size_t off = 0;
    uint64_t decoded_atoms = 0;

    if (!universe || !scratch || !memo || !visitor)
        return IMPORTED_BRIDGE_PACKET_VISIT_ERROR;
    if (packet_atoms == 0)
        return packet_len == 0
            ? IMPORTED_BRIDGE_PACKET_VISIT_COMPLETE
            : IMPORTED_BRIDGE_PACKET_VISIT_ERROR;
    if (!packet)
        return IMPORTED_BRIDGE_PACKET_VISIT_ERROR;

    while (off < packet_len) {
        ArenaMark scratch_mark = arena_mark(scratch);
        AtomId atom_id = CETTA_ATOM_ID_NONE;
        Atom *atom = NULL;
        uint32_t expr_len = 0;
        ImportedBridgeExprDecodeResult result;

        if (!imported_bridge_read_u32(packet, packet_len, &off, &expr_len) ||
            off + expr_len > packet_len) {
            arena_reset(scratch, scratch_mark);
            return IMPORTED_BRIDGE_PACKET_VISIT_ERROR;
        }
        result = imported_bridge_packet_expr_to_atom_id_cached(
            universe, scratch, memo, packet + off, expr_len, &atom_id);
        off += expr_len;
        if (result != IMPORTED_BRIDGE_EXPR_DECODE_OK ||
            atom_id == CETTA_ATOM_ID_NONE) {
            arena_reset(scratch, scratch_mark);
            return IMPORTED_BRIDGE_PACKET_VISIT_ERROR;
        }
        atom = term_universe_get_atom(universe, atom_id);
        arena_reset(scratch, scratch_mark);
        if (!atom)
            return IMPORTED_BRIDGE_PACKET_VISIT_ERROR;
        if (!visitor(atom, ctx))
            return IMPORTED_BRIDGE_PACKET_VISIT_STOPPED;
        decoded_atoms++;
    }

    return decoded_atoms == packet_atoms
        ? IMPORTED_BRIDGE_PACKET_VISIT_COMPLETE
        : IMPORTED_BRIDGE_PACKET_VISIT_ERROR;
}

static SpaceMatchPullVisitResult imported_bridge_visit_atoms_cursor(
    CettaMorkSpaceHandle *bridge,
    TermUniverse *universe,
    Arena *scratch,
    CettaMorkAtomVisitor visitor,
    void *ctx) {
    CettaMorkCursorHandle *cursor = NULL;
    ImportedBridgeExprMemo memo;
    SpaceMatchPullVisitResult result = SPACE_MATCH_PULL_VISIT_COMPLETE;

    if (!bridge || !universe || !scratch || !visitor)
        return SPACE_MATCH_PULL_VISIT_DECLINED;
    cursor = cetta_mork_bridge_cursor_new(bridge);
    if (!cursor)
        return SPACE_MATCH_PULL_VISIT_DECLINED;

    imported_bridge_expr_memo_init(&memo);
    for (;;) {
        uint8_t *packet = NULL;
        size_t packet_len = 0;
        uint64_t packet_atoms = 0;
        ImportedBridgePacketVisitResult packet_result;

        if (!cetta_mork_bridge_cursor_next_expr_atoms(
                cursor, IMPORTED_MORK_CURSOR_EXPR_ATOM_BATCH_ATOMS,
                IMPORTED_MORK_CURSOR_EXPR_ATOM_BATCH_BYTES,
                &packet, &packet_len, &packet_atoms)) {
            result = SPACE_MATCH_PULL_VISIT_TERMINATED;
            cetta_mork_bridge_bytes_free(packet, packet_len);
            break;
        }
        if (packet_atoms == 0) {
            result = packet_len == 0
                ? SPACE_MATCH_PULL_VISIT_COMPLETE
                : SPACE_MATCH_PULL_VISIT_TERMINATED;
            cetta_mork_bridge_bytes_free(packet, packet_len);
            break;
        }
        packet_result = imported_bridge_visit_expr_atom_packet(
            universe, scratch, &memo, packet, packet_len, packet_atoms,
            visitor, ctx);
        cetta_mork_bridge_bytes_free(packet, packet_len);
        if (packet_result != IMPORTED_BRIDGE_PACKET_VISIT_COMPLETE) {
            result = SPACE_MATCH_PULL_VISIT_TERMINATED;
            break;
        }
    }

    imported_bridge_expr_memo_free(&memo);
    cetta_mork_bridge_cursor_free(cursor);
    return result;
}

bool space_match_backend_mork_visit_atoms_direct(
    CettaMorkSpaceHandle *bridge,
    TermUniverse *universe,
    Arena *scratch,
    CettaMorkAtomVisitor visitor,
    void *ctx) {
    SpaceMatchPullVisitResult result = imported_bridge_visit_atoms_cursor(
        bridge, universe, scratch, visitor, ctx);
    if (result == SPACE_MATCH_PULL_VISIT_COMPLETE)
        return true;
    if (result == SPACE_MATCH_PULL_VISIT_TERMINATED)
        return false;
    return imported_bridge_visit_atoms_dump(
        bridge, universe, scratch, visitor, ctx);
}

SpaceBridgeImportResult space_match_backend_import_bridge_space(
    Space *dst,
    CettaMorkSpaceHandle *bridge,
    uint64_t *out_loaded) {
    space_settle_marks(dst);
    Arena scratch;
    ImportedBridgeExprMemo memo;
    CettaMorkCursorHandle *cursor = NULL;
    /* The atoms decoded, in the bridge's order, which DST takes once every
     * one is decoded.  They wait as their ids: a space holding them would
     * keep their facts in relations, apart from the occurrences its storage
     * lists.  Collection waits with them, since no space holds them. */
    AtomId *items = NULL;
    CettaCount items_len = 0;
    CettaCount items_cap = 0;
    TermUniverse *universe = NULL;
    SpaceBridgeImportResult outcome = SPACE_BRIDGE_IMPORT_ERROR;

    if (out_loaded)
        *out_loaded = 0;
    if (!dst || !bridge)
        return SPACE_BRIDGE_IMPORT_ERROR;
    if (!dst->native.universe)
        return SPACE_BRIDGE_IMPORT_NEEDS_TEXT_FALLBACK;
    universe = dst->native.universe;

    arena_init(&scratch);
    imported_bridge_expr_memo_init(&memo);
    term_universe_collection_inhibit_enter(universe);
    cursor = cetta_mork_bridge_cursor_new(bridge);
    if (!cursor) {
        if (!imported_bridge_decode_expr_atoms_from_dump(
                universe, &scratch, &memo, bridge, &items, &items_len)) {
            goto done;
        }
        goto commit;
    }

    for (;;) {
        ArenaMark scratch_mark = arena_mark(&scratch);
        bool moved = false;
        uint8_t *bytes = NULL;
        size_t len = 0;
        AtomId atom_id = CETTA_ATOM_ID_NONE;

        if (!cetta_mork_bridge_cursor_next_val(cursor, &moved))
            goto done;
        if (!moved)
            break;
        if (!cetta_mork_bridge_cursor_path_bytes(cursor, &bytes, &len)) {
            cetta_mork_bridge_bytes_free(bytes, len);
            goto done;
        }

        ImportedBridgeExprDecodeResult result =
            imported_bridge_expr_to_atom_id_cached(universe, &scratch, &memo,
                                                   bytes, len, &atom_id);
        cetta_mork_bridge_bytes_free(bytes, len);
        if (result == IMPORTED_BRIDGE_EXPR_DECODE_NEEDS_TEXT_FALLBACK) {
            arena_reset(&scratch, scratch_mark);
            outcome = SPACE_BRIDGE_IMPORT_NEEDS_TEXT_FALLBACK;
            goto done;
        }
        if (result != IMPORTED_BRIDGE_EXPR_DECODE_OK ||
            atom_id == CETTA_ATOM_ID_NONE ||
            !imported_bridge_contextual_exact_atoms_append_atom(
                &items, &items_len, &items_cap, atom_id, 1)) {
            arena_reset(&scratch, scratch_mark);
            goto done;
        }
        arena_reset(&scratch, scratch_mark);
    }

commit:
    for (CettaCount i = 0; i < items_len; i++)
        space_add_atom_id(dst, items[i]);
    outcome = SPACE_BRIDGE_IMPORT_OK;

done:
    term_universe_collection_inhibit_leave(universe);
    if (cursor)
        cetta_mork_bridge_cursor_free(cursor);
    free(items);
    imported_bridge_expr_memo_free(&memo);
    arena_free(&scratch);
    if (outcome == SPACE_BRIDGE_IMPORT_OK && out_loaded)
        *out_loaded = items_len;
    return outcome;
}

static bool imported_materialize_bridge_space(Space *dst,
                                              Arena *persistent_arena,
                                              CettaMorkSpaceHandle *bridge,
                                              uint64_t *out_loaded) {
    SpaceTransferEndpoint dst_endpoint = {
        .kind = SPACE_TRANSFER_ENDPOINT_SPACE,
        .space = dst,
    };
    SpaceTransferEndpoint src_endpoint = {
        .kind = SPACE_TRANSFER_ENDPOINT_MORK_BRIDGE,
        .bridge = bridge,
    };

    if (out_loaded)
        *out_loaded = 0;
    SpaceTransferResult result =
        space_match_backend_transfer_resolved_result(
            dst_endpoint, src_endpoint, persistent_arena, out_loaded);
    if (result == SPACE_TRANSFER_OK)
        return true;
    if (result != SPACE_TRANSFER_NEEDS_TEXT_FALLBACK)
        return false;

    uint8_t *packet = NULL;
    size_t packet_len = 0;
    uint64_t atom_count = 0;
    bool ok = cetta_mork_bridge_space_dump(bridge, &packet, &packet_len, &atom_count) &&
              imported_parse_dump_text_into_space(dst, persistent_arena, packet, packet_len);
    cetta_mork_bridge_bytes_free(packet, packet_len);
    (void)atom_count;
    if (ok && out_loaded)
        *out_loaded = dst->native.len;
    return ok;
}
bool space_match_backend_attach_act_file(Space *s, const char *path, uint64_t *out_loaded) {
    MorkImportedState *mst;
    ImportedBridgeState *st;
    uint64_t loaded = 0;
    if (out_loaded)
        *out_loaded = 0;
    if (!s || !path)
        return false;
    if (s->match_backend.kind != SPACE_ENGINE_MORK)
        return false;
    if (space_is_ordered(s) || space_match_backend_logical_len64(s) != 0)
        return false;

    mst = mork_imported_state(s);
    st = mst ? &mst->bridge : NULL;
    if (!st)
        return false;
    imported_projection_clear(st);
    imported_flat_state_clear(st);
    st->built = false;
    st->dirty = false;
    st->bridge_active = false;
    mst->attached_compiled = false;
    mst->attached_count = 0;

    if (!mork_imported_ensure_bridge_space(mst))
        return false;
    if (!cetta_mork_bridge_space_clear((CettaMorkSpaceHandle *)st->bridge_space)) {
        imported_mark_bridge_untrusted(s);
        return false;
    }
    if (!cetta_mork_bridge_space_load_act_file((CettaMorkSpaceHandle *)st->bridge_space,
                                               (const uint8_t *)path, strlen(path),
                                               &loaded)) {
        return false;
    }
    st->bridge_active = true;
    mst->attached_compiled = true;
    mst->attached_count = loaded;
    st->built = true;
    st->dirty = false;
    space_discard_native_logical_view(s);
    space_note_external_backend_mutation(s);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ATTACHED_ACT_OPEN);
    if (out_loaded)
        *out_loaded = loaded;
    return true;
}

static bool native_materialize_native_storage(Space *s, Arena *persistent_arena) {
    (void)s;
    (void)persistent_arena;
    return true;
}

static bool pathmap_materialize_native_storage(Space *s, Arena *persistent_arena) {
    ImportedBridgeState *st;
#if CETTA_BUILD_WITH_RUNTIME_STATS
    uint64_t logical = 0;
#endif
    bool ok;

    if (!s)
        return false;
    (void)persistent_arena;
    st = s->match_backend.kind == SPACE_ENGINE_PATHMAP
        ? &s->match_backend.pathmap.bridge
        : NULL;
    if (!st)
        return false;
    if (!st->bridge_active)
        return true;
    if (st->native_shadow_synced)
        return true;
#if CETTA_BUILD_WITH_RUNTIME_STATS
    logical = imported_logical_len(s);
#endif
    ok = imported_shadow_refresh_from_projection(s);
    if (ok) {
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PATHMAP_MATERIALIZE_NATIVE);
#if CETTA_BUILD_WITH_RUNTIME_STATS
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_PATHMAP_MATERIALIZE_NATIVE_ATOMS,
                                logical);
#endif
    }
    return ok;
}

static bool mork_materialize_native_storage(Space *s, Arena *persistent_arena) {
    MorkImportedState *mst;
    ImportedBridgeState *st;
    Space *fresh = NULL;
#if CETTA_BUILD_WITH_RUNTIME_STATS
    uint64_t logical_count = 0;
#endif
    bool ok = false;

    if (!s)
        return false;
    mst = mork_imported_state(s);
    st = mst ? &mst->bridge : NULL;
    if (!st)
        return false;
    if (!mst->attached_compiled)
        return true;
    if (!st->bridge_active || !st->bridge_space)
        return false;
#if CETTA_BUILD_WITH_RUNTIME_STATS
    logical_count = mst->attached_count;
#endif
    fresh = cetta_malloc(sizeof(Space));
    space_init_inner(fresh, s ? s->native.universe : NULL);
    fresh->kind = s->kind;
    space_set_strict(fresh, s->strict);
    if (!space_match_backend_try_set(fresh, s->match_backend.kind)) {
        goto done;
    }
    ok = imported_materialize_bridge_space(
        fresh,
        persistent_arena,
        (CettaMorkSpaceHandle *)st->bridge_space,
        NULL);
    if (!ok)
        goto done;

    SpaceReplacement replacement = {.destination = s, .source = fresh};
    ok = space_prepare_replacements(&replacement, 1, NULL, NULL);
    if (!ok) {
        space_discard_replacement(&replacement);
        goto done;
    }
    imported_flat_state_clear(st);
    st->built = false;
    st->dirty = false;
    st->bridge_active = false;
    mst->attached_compiled = false;
    mst->attached_count = 0;
    if (st->bridge_space)
        (void)cetta_mork_bridge_space_clear((CettaMorkSpaceHandle *)st->bridge_space);

    space_commit_replacement(&replacement);
    space_discard_replacement(&replacement);
    if (ok) {
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ATTACHED_ACT_MATERIALIZE);
#if CETTA_BUILD_WITH_RUNTIME_STATS
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_ATTACHED_ACT_MATERIALIZE_ATOMS,
                                logical_count);
#endif
    }

done:
    if (fresh) {
        space_free(fresh);
        free(fresh);
    }
    return ok;
}

bool space_match_backend_materialize_native_storage(Space *s,
                                                    Arena *persistent_arena) {
    if (!s)
        return false;
    if (s->match_backend.ops && s->match_backend.ops->materialize_native_storage)
        return s->match_backend.ops->materialize_native_storage(s, persistent_arena);
    return true;
}

bool space_match_backend_materialize_attached(Space *s, Arena *persistent_arena) {
    if (!s)
        return false;
    if (s->match_backend.kind != SPACE_ENGINE_MORK)
        return true;
    if (!space_match_backend_is_attached_compiled(s))
        return true;
    return space_match_backend_materialize_native_storage(s, persistent_arena);
}

bool space_match_backend_is_attached_compiled(const Space *s) {
    const MorkImportedState *mst = mork_imported_state_const(s);
    return s && backend_uses_bridge_adapter(s) && mst && mst->attached_compiled;
}

bool space_match_backend_bridge_space(Space *s,
                                      CettaMorkSpaceHandle **out_bridge) {
    MorkImportedState *mst;
    ImportedBridgeState *st;

    if (out_bridge)
        *out_bridge = NULL;
    if (!s || !backend_uses_bridge_adapter(s) ||
        space_is_ordered(s)) {
        return false;
    }

    mst = mork_imported_state(s);
    st = mst ? &mst->bridge : NULL;
    if (!st)
        return false;
    if (mst->attached_compiled) {
        if (!st->bridge_space)
            return false;
        if (out_bridge)
            *out_bridge = (CettaMorkSpaceHandle *)st->bridge_space;
        return true;
    }

    if (!st->bridge_active && !backend_rebuild_bridge(s))
        return false;
    if (!st->bridge_active || !st->bridge_space)
        return false;
    if (out_bridge)
        *out_bridge = (CettaMorkSpaceHandle *)st->bridge_space;
    return true;
}

bool space_match_backend_snapshot_clone(Space *dst, Space *src) {
    if (src && src->match_backend.kind == SPACE_ENGINE_SOURCE)
        return space_source_snapshot_init(dst,src);
    space_dense_settle(src, SYMBOL_ID_NONE);
    CettaMorkSpaceHandle *source_bridge = NULL;
    CettaMorkSpaceHandle *snapshot_bridge = NULL;
    ImportedBridgeState *snapshot_state = NULL;

    if (!dst || !src ||
        src->match_backend.kind != SPACE_ENGINE_PATHMAP ||
        space_is_ordered(src) ||
        src->match_backend.pathmap.bridge.preserve_logical_order) {
        return false;
    }
    if (!pathmap_local_ensure_bridge_live(src)) {
        return false;
    }
    source_bridge =
        (CettaMorkSpaceHandle *)src->match_backend.pathmap.bridge.bridge_space;
    if (!source_bridge)
        return false;
    snapshot_bridge = cetta_mork_bridge_space_clone(source_bridge);
    if (!snapshot_bridge)
        return false;
    if (!space_match_backend_try_set(dst, SPACE_ENGINE_PATHMAP)) {
        cetta_mork_bridge_space_free(snapshot_bridge);
        return false;
    }

    snapshot_state = &dst->match_backend.pathmap.bridge;
    snapshot_state->bridge_space = snapshot_bridge;
    snapshot_state->bridge_active = true;
    snapshot_state->bridge_unavailable = false;
    snapshot_state->built = true;
    snapshot_state->dirty = false;
    dst->native.has_non_exact_atoms = src->native.has_non_exact_atoms;
    dst->native.has_non_exact_atoms_dirty = src->native.has_non_exact_atoms_dirty;
    dst->revision = space_revision(src);
    dst->equation_revision = space_equation_revision(src);
    space_read_view_invalidate(dst);
    return true;
}

bool space_match_backend_index_forced_without_atoms(const Space *s) {
    return s && s->match_backend.kind == SPACE_ENGINE_PATHMAP &&
        pathmap_indexed_query_mode() == PATHMAP_QUERY_INDEX_MODE_FORCED &&
        !s->match_backend.pathmap.bridge.native_shadow_synced;
}

bool space_match_backend_require_logical_order(Space *s,
                                               Arena *persistent_arena) {
    ImportedBridgeState *st;

    if (!s || s->match_backend.kind != SPACE_ENGINE_PATHMAP)
        return s != NULL;
    st = &s->match_backend.pathmap.bridge;
    if (st->preserve_logical_order)
        return true;
    if (!space_match_backend_materialize_native_storage(s, persistent_arena))
        return false;
    st->preserve_logical_order = true;
    return true;
}

bool space_match_backend_store_atom_id_direct(Space *s, AtomId atom_id,
                                              Atom *atom) {
    if (!s || !s->match_backend.ops || !s->match_backend.ops->store_atom_id_direct)
        return false;
    return s->match_backend.ops->store_atom_id_direct(s, atom_id, atom);
}

bool space_match_backend_store_atom_direct(Space *s, Atom *atom) {
    if (!s || !s->match_backend.ops || !s->match_backend.ops->store_atom_direct)
        return false;
    return s->match_backend.ops->store_atom_direct(s, atom);
}

SpaceBackendBatchResult space_match_backend_store_atom_ids_batch_direct(
    Space *s, const AtomId *atom_ids, CettaCount atom_count,
    uint64_t *out_added) {
    if (out_added)
        *out_added = 0;
    if (!s || !s->match_backend.ops ||
        !s->match_backend.ops->store_atom_ids_batch_direct) {
        return SPACE_BACKEND_BATCH_UNSUPPORTED;
    }
    return s->match_backend.ops->store_atom_ids_batch_direct(
        s, atom_ids, atom_count, out_added);
}

bool space_match_backend_remove_atom_id_direct(Space *s, AtomId atom_id) {
    if (!s || !s->match_backend.ops || !s->match_backend.ops->remove_atom_id_direct)
        return false;
    return s->match_backend.ops->remove_atom_id_direct(s, atom_id);
}

bool space_match_backend_remove_atom_direct(Space *s, Atom *atom) {
    if (!s || !s->match_backend.ops || !s->match_backend.ops->remove_atom_direct)
        return false;
    return s->match_backend.ops->remove_atom_direct(s, atom);
}

SpaceBackendBatchResult space_match_backend_remove_atom_ids_batch_direct(
    Space *s, const AtomId *atom_ids, CettaCount atom_count,
    uint64_t *out_removed) {
    if (out_removed)
        *out_removed = 0;
    if (!s || !s->match_backend.ops ||
        !s->match_backend.ops->remove_atom_ids_batch_direct) {
        return SPACE_BACKEND_BATCH_UNSUPPORTED;
    }
    return s->match_backend.ops->remove_atom_ids_batch_direct(
        s, atom_ids, atom_count, out_removed);
}

bool space_match_backend_truncate_direct(Space *s, uint32_t new_len) {
    return space_match_backend_truncate_direct64(s, new_len);
}

bool space_match_backend_truncate_direct64(Space *s, uint64_t new_len) {
    if (!s || !s->match_backend.ops || !s->match_backend.ops->truncate_direct)
        return false;
    return s->match_backend.ops->truncate_direct(s, new_len);
}

bool space_match_backend_contains_atom_structural_direct(Space *s,
                                                         Atom *atom,
                                                         bool *out_found) {
    ImportedBridgeState *st;
    CettaMorkSpaceHandle *bridge_space = NULL;
    Arena scratch;
    bool ok = false;

    if (out_found)
        *out_found = false;
    if (!s || !atom || space_is_ordered(s) ||
        !space_engine_uses_pathmap(s->match_backend.kind)) {
        return false;
    }

    st = backend_bridge_state(s);
    if (!st)
        return false;

    /* An order-pinned PathMap bridge is a filtered accelerator, not a complete
       membership view: authored equations and type declarations remain only in
       the authoritative native shadow.  Decline rather than turn an incomplete
       bridge miss into a false negative. */
    if (s->match_backend.kind == SPACE_ENGINE_PATHMAP &&
        st->preserve_logical_order)
        return false;

    switch (s->match_backend.kind) {
    case SPACE_ENGINE_PATHMAP:
        if (!(st->bridge_active && st->bridge_space) &&
            !pathmap_local_ensure_bridge_live(s)) {
            return false;
        }
        bridge_space = (CettaMorkSpaceHandle *)st->bridge_space;
        break;
    case SPACE_ENGINE_MORK:
        if (!space_match_backend_bridge_space(s, &bridge_space))
            return false;
        break;
    default:
        return false;
    }

    if (!bridge_space)
        return false;

    arena_init(&scratch);
    ok = imported_bridge_contains_atom_structural(
        &scratch, bridge_space, atom, out_found);
    arena_free(&scratch);
    return ok;
}

bool space_match_backend_logical_len_u32_checked(const Space *s, uint32_t *out_len) {
    return space_match_backend_u32_bound_checked(
        space_match_backend_logical_len64(s),
        SPACE_MATCH_BACKEND_ERROR_NATIVE_SPACE_TOO_LARGE, out_len);
}

/* The atoms, then the facts kept in relations (space.c): a read past the
 * atoms gives the relations back to the atoms first, at the positions their
 * facts had. */
static uint64_t space_match_backend_atom_len64(const Space *s) {
    if (s->match_backend.ops && s->match_backend.ops->logical_len)
        return s->match_backend.ops->logical_len(s);
    return shadow_storage_logical_len(s);
}

static void space_match_backend_settle_past_atoms(const Space *s,
                                                 uint64_t idx) {
    if (space_dense_facts(s) != 0u && idx >= space_match_backend_atom_len64(s))
        space_dense_settle((Space *)s, SYMBOL_ID_NONE);
}

uint64_t space_match_backend_logical_len64(const Space *s) {
    if (!s)
        return 0;
    space_guard_expect(s, CETTA_GUARD_READ);
    return space_match_backend_atom_len64(s) + space_dense_facts(s);
}

AtomId space_match_backend_get_atom_id_at(const Space *s, uint32_t idx) {
    if (!s)
        return CETTA_ATOM_ID_NONE;
    space_guard_expect(s, CETTA_GUARD_READ);
    space_match_backend_settle_past_atoms(s, idx);
    if (s->match_backend.kind == SPACE_ENGINE_NATIVE ||
        s->match_backend.kind == SPACE_ENGINE_NATIVE_CANDIDATE_EXACT) {
        return shadow_storage_get_atom_id_at_direct(s, idx);
    }
    if (s->match_backend.ops && s->match_backend.ops->get_atom_id_at)
        return s->match_backend.ops->get_atom_id_at(s, idx);
    return shadow_storage_get_atom_id_at(s, idx);
}

AtomId space_match_backend_get_atom_id_at64(const Space *s, uint64_t idx) {
    if (!s)
        return CETTA_ATOM_ID_NONE;
    space_guard_expect(s, CETTA_GUARD_READ);
    space_match_backend_settle_past_atoms(s, idx);
    if (s->match_backend.kind == SPACE_ENGINE_NATIVE ||
        s->match_backend.kind == SPACE_ENGINE_NATIVE_CANDIDATE_EXACT) {
        return shadow_storage_get_atom_id_at_direct(s, idx);
    }
    if (s->match_backend.ops && s->match_backend.ops->get_atom_id_at)
        return s->match_backend.ops->get_atom_id_at(s, idx);
    return shadow_storage_get_atom_id_at(s, idx);
}

Atom *space_match_backend_get_at(const Space *s, uint32_t idx) {
    if (!s)
        return NULL;
    space_guard_expect(s, CETTA_GUARD_READ);
    space_match_backend_settle_past_atoms(s, idx);
    if (s->match_backend.kind == SPACE_ENGINE_NATIVE ||
        s->match_backend.kind == SPACE_ENGINE_NATIVE_CANDIDATE_EXACT) {
        AtomId atom_id = shadow_storage_get_atom_id_at_direct(s, idx);
        return term_universe_get_atom(s->native.universe, atom_id);
    }
    if (s->match_backend.ops && s->match_backend.ops->get_at)
        return s->match_backend.ops->get_at(s, idx);
    return shadow_storage_get_at(s, idx);
}

Atom *space_match_backend_get_at64(const Space *s, uint64_t idx) {
    if (!s)
        return NULL;
    space_guard_expect(s, CETTA_GUARD_READ);
    space_match_backend_settle_past_atoms(s, idx);
    if (s->match_backend.kind == SPACE_ENGINE_NATIVE ||
        s->match_backend.kind == SPACE_ENGINE_NATIVE_CANDIDATE_EXACT) {
        AtomId atom_id = shadow_storage_get_atom_id_at_direct(s, idx);
        return term_universe_get_atom(s->native.universe, atom_id);
    }
    if (s->match_backend.ops && s->match_backend.ops->get_at)
        return s->match_backend.ops->get_at(s, idx);
    return shadow_storage_get_at(s, idx);
}

static bool imported_bridge_visit_query_only_v2_packet(
    Arena *a,
    const uint8_t *packet,
    size_t packet_len,
    uint64_t atom_count,
    ImportedBridgeVarMap *query_vars,
    CettaMorkBindingsVisitor visitor,
    void *ctx) {
    size_t off = 0;
    uint32_t magic = 0;
    uint16_t version = 0;
    uint16_t flags = 0;
    uint64_t parsed_atoms = 0;
    bool wide_tokens = false;

    if (!a || !packet || !query_vars || !visitor)
        return false;
    if (!imported_bridge_read_u32(packet, packet_len, &off, &magic) ||
        !imported_bridge_read_u16(packet, packet_len, &off, &version) ||
        !imported_bridge_read_u16(packet, packet_len, &off, &flags) ||
        !imported_bridge_read_u64(packet, packet_len, &off, &parsed_atoms)) {
        return false;
    }
    if (magic != IMPORTED_MORK_QUERY_ONLY_V2_MAGIC ||
        version != IMPORTED_MORK_QUERY_ONLY_V2_VERSION ||
        parsed_atoms != atom_count) {
        return false;
    }
    wide_tokens =
        (flags & IMPORTED_MORK_QUERY_ONLY_V2_FLAG_WIDE_TOKENS) != 0;
    if ((flags & ~(IMPORTED_MORK_QUERY_ONLY_V2_FLAG_QUERY_KEYS_ONLY |
                   IMPORTED_MORK_QUERY_ONLY_V2_FLAG_RAW_EXPR_BYTES |
                   IMPORTED_MORK_QUERY_ONLY_V2_FLAG_WIDE_TOKENS)) != 0 ||
        (flags & (IMPORTED_MORK_QUERY_ONLY_V2_FLAG_QUERY_KEYS_ONLY |
                  IMPORTED_MORK_QUERY_ONLY_V2_FLAG_RAW_EXPR_BYTES)) !=
            (IMPORTED_MORK_QUERY_ONLY_V2_FLAG_QUERY_KEYS_ONLY |
             IMPORTED_MORK_QUERY_ONLY_V2_FLAG_RAW_EXPR_BYTES)) {
        return false;
    }

    for (uint64_t atom_index = 0; atom_index < parsed_atoms; atom_index++) {
        uint32_t ref_count = 0;
        uint32_t binding_count = 0;
        Bindings atom_bindings;
        bool atom_ok = true;
        bindings_init(&atom_bindings);

        if (!imported_bridge_read_u32(packet, packet_len, &off, &ref_count) ||
            off + (size_t)ref_count * 4u > packet_len) {
            bindings_free(&atom_bindings);
            return false;
        }
        if (!imported_bridge_packet_count_ok(ref_count)) {
            bindings_free(&atom_bindings);
            return false;
        }
        off += (size_t)ref_count * 4u;

        if (!imported_bridge_read_u32(packet, packet_len, &off, &binding_count)) {
            bindings_free(&atom_bindings);
            return false;
        }
        if (!imported_bridge_packet_count_ok(binding_count)) {
            bindings_free(&atom_bindings);
            return false;
        }

        for (uint32_t bi = 0; bi < binding_count && atom_ok; bi++) {
            uint16_t query_slot = 0;
            uint8_t value_env = 0;
            uint8_t value_flags = 0;
            uint32_t expr_len = 0;
            if (!imported_bridge_read_u16(packet, packet_len, &off, &query_slot) ||
                off + 2 > packet_len) {
                atom_ok = false;
                break;
            }
            value_env = packet[off++];
            value_flags = packet[off++];
            if (!imported_bridge_read_u32(packet, packet_len, &off, &expr_len) ||
                off + expr_len > packet_len) {
                atom_ok = false;
                break;
            }
            ImportedBridgeVarSlot *key_slot =
                imported_bridge_varmap_lookup(query_vars, query_slot);
            if (!key_slot) {
                atom_ok = false;
                break;
            }
            bool value_ok = true;
            Atom *value = imported_bridge_parse_value_raw_query_only_v2(
                a, packet + off, expr_len, value_env, value_flags,
                wide_tokens, &value_ok);
            off += expr_len;
            if (!value_ok ||
                !bindings_add_id(&atom_bindings, key_slot->var_id,
                                 key_slot->spelling, value)) {
                atom_ok = false;
                break;
            }
        }

        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_BINDINGS_LOOP_CALL_MORK_DIRECT_SOLUTION);
        SpaceMatchDecodedSolutionVisitResult atom_result =
            space_match_backend_visit_decoded_solution(
                atom_ok, &atom_bindings, visitor, ctx);
        if (atom_result != SPACE_MATCH_DECODED_SOLUTION_CONTINUE) {
            bindings_free(&atom_bindings);
            return false;
        }
        bindings_free(&atom_bindings);
    }

    return off == packet_len;
}

SpaceMatchDecodedSolutionVisitResult space_match_backend_visit_decoded_solution(
    bool decoded, Bindings *solution, CettaMorkBindingsVisitor visitor, void *ctx) {
    bool cyclic = decoded && solution && bindings_has_loop(solution);
    CettaGsltSolutionDisposition disposition = cetta_gslt_classify_streamed_solution(
        decoded && solution && visitor, cyclic);

    switch (disposition) {
    case CETTA_GSLT_SOLUTION_ADDITIVE_ZERO:
        return SPACE_MATCH_DECODED_SOLUTION_CONTINUE;
    case CETTA_GSLT_SOLUTION_TRANSPORT_FAULT:
        return SPACE_MATCH_DECODED_SOLUTION_FAULT;
    case CETTA_GSLT_SOLUTION_CONTRIBUTE:
        return visitor(solution, ctx)
            ? SPACE_MATCH_DECODED_SOLUTION_CONTINUE
            : SPACE_MATCH_DECODED_SOLUTION_STOP;
    case CETTA_GSLT_SOLUTION_CONSUMER_STOP:
        return SPACE_MATCH_DECODED_SOLUTION_STOP;
    }
    return SPACE_MATCH_DECODED_SOLUTION_FAULT;
}

static bool imported_bridge_visit_bindings_materialized(
    CettaMorkSpaceHandle *bridge,
    Arena *a,
    Atom *query,
    CettaMorkBindingsVisitor visitor,
    void *ctx) {
    Arena persistent;
    TermUniverse universe;
    Space staged;
    SubstMatchSet matches;
    bool space_inited = false;
    bool ok = false;

    if (!bridge || !a || !query || !visitor)
        return false;

    arena_init(&persistent);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    space_init_inner(&staged, &universe);
    smset_init(&matches);
    space_inited = true;

    if (!imported_materialize_bridge_space(&staged, &persistent, bridge, NULL))
        goto done;

    space_match_backend_clear_error();
    space_subst_query(&staged, a, query, &matches);
    for (CettaIndex i = 0; i < matches.len; i++) {
        Bindings merged;
        bindings_init(&merged);
        if (space_subst_match_with_seed(&staged, query, &matches.items[i],
                                        NULL, a, &merged)) {
            if (!visitor(&merged, ctx)) {
                bindings_free(&merged);
                goto done;
            }
        }
        bindings_free(&merged);
    }

    ok = true;
    space_match_backend_clear_error();

done:
    smset_free(&matches);
    if (space_inited)
        space_free(&staged);
    term_universe_free(&universe);
    arena_free(&persistent);
    return ok;
}

static bool imported_bridge_visit_conjunction_materialized(
    CettaMorkSpaceHandle *bridge,
    Arena *a,
    Atom **patterns,
    CettaExprLen npatterns,
    const Bindings *seed,
    CettaMorkBindingsVisitor visitor,
    void *ctx) {
    Arena persistent;
    TermUniverse universe;
    Space staged;
    BindingSet collected;
    bool space_inited = false;
    bool ok = false;

    if (!bridge || !a || !patterns || !visitor)
        return false;

    binding_set_init(&collected);
    arena_init(&persistent);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    space_init_inner(&staged, &universe);
    space_inited = true;

    if (!imported_materialize_bridge_space(&staged, &persistent, bridge, NULL))
        goto done;

    space_match_backend_clear_error();
    space_query_conjunction(&staged, a, patterns, npatterns, seed, &collected);
    if (space_match_backend_last_error_code() != SPACE_MATCH_BACKEND_ERROR_NONE)
        goto done;

    ok = mork_visit_collected_bindings(&collected, visitor, ctx);
    if (ok)
        space_match_backend_clear_error();

done:
    binding_set_free(&collected);
    if (space_inited)
        space_free(&staged);
    term_universe_free(&universe);
    arena_free(&persistent);
    return ok;
}

bool space_match_backend_mork_visit_bindings_direct(
    CettaMorkSpaceHandle *bridge,
    Arena *a,
    Atom *query,
    CettaMorkBindingsVisitor visitor,
    void *ctx) {
    Arena scratch;
    uint8_t *packet = NULL;
    size_t packet_len = 0;
    uint64_t atom_count = 0;
    CettaMorkQueryCursorHandle *query_cursor = NULL;
    ImportedBridgeVarMap query_vars;
    bool success = true;

    if (!bridge || !a || !query || !visitor)
        return false;

    arena_init(&scratch);
    /*
     * Canonical query variables use a private presentation over compact
     * temporary VarIds.  Variable equality intentionally ignores spelling,
     * so a global hash-cons table could otherwise return an unrelated
     * same-VarId variable and silently restore its old presentation.
     */
    arena_set_hashcons(&scratch, NULL);
    imported_bridge_varmap_init(&query_vars);
    if (!imported_bridge_collect_vars(query, &query_vars)) {
        imported_bridge_varmap_free(&query_vars);
        arena_free(&scratch);
        space_match_backend_clear_error();
        return imported_bridge_visit_bindings_materialized(
            bridge, a, query, visitor, ctx);
    }
    if (!imported_bridge_query_var_slots_contextual_ok(&query_vars, false)) {
        imported_bridge_varmap_free(&query_vars);
        arena_free(&scratch);
        space_match_backend_clear_error();
        return imported_bridge_visit_bindings_materialized(
            bridge, a, query, visitor, ctx);
    }
    Atom *canonical_query = imported_bridge_alpha_canonicalize_query(
        &scratch, query, &query_vars);
    char *pattern_text = canonical_query
        ? atom_to_parseable_string(&scratch, canonical_query)
        : NULL;
    if (!pattern_text ||
        imported_bridge_query_text_has_internal_vars(pattern_text)) {
        imported_bridge_varmap_free(&query_vars);
        arena_free(&scratch);
        space_match_backend_clear_error();
        return imported_bridge_visit_bindings_materialized(
            bridge, a, query, visitor, ctx);
    }
    if (cetta_mork_bridge_space_query_contextual_solutions(
            bridge, (const uint8_t *)pattern_text, strlen(pattern_text),
            &packet, &packet_len, &atom_count)) {
        BindingSet collected;
        binding_set_init(&collected);
        arena_free(&scratch);
        success = imported_bridge_visit_contextual_query_atoms_packet(
            a, packet, packet_len, atom_count, &query_vars, NULL,
            true, NULL, mork_query_collect_bindings, &collected);
        imported_bridge_varmap_free(&query_vars);
        cetta_mork_bridge_bytes_free(packet, packet_len);
        if (success) {
            success = mork_visit_collected_bindings(&collected, visitor, ctx);
            binding_set_free(&collected);
            if (success)
                space_match_backend_clear_error();
            return success;
        }
        binding_set_free(&collected);
        space_match_backend_clear_error();
        return imported_bridge_visit_bindings_materialized(
            bridge, a, query, visitor, ctx);
    }
    cetta_mork_bridge_bytes_free(packet, packet_len);
    packet = NULL;
    packet_len = 0;
    atom_count = 0;

    if (cetta_mork_bridge_query_cursor_new_query_only_v2(
            bridge, (const uint8_t *)pattern_text, strlen(pattern_text),
            &query_cursor)) {
        arena_free(&scratch);
        while (success) {
            packet = NULL;
            packet_len = 0;
            atom_count = 0;
            if (!cetta_mork_bridge_query_cursor_next(
                    query_cursor, IMPORTED_MORK_QUERY_ATOM_BATCH_ATOMS,
                    IMPORTED_MORK_QUERY_ATOM_BATCH_BYTES, &packet, &packet_len,
                    &atom_count)) {
                success = false;
                cetta_mork_bridge_bytes_free(packet, packet_len);
                break;
            }
            if (atom_count == 0) {
                success = packet_len == 0;
                cetta_mork_bridge_bytes_free(packet, packet_len);
                break;
            }
            success = imported_bridge_visit_query_only_v2_packet(
                a, packet, packet_len, atom_count, &query_vars, visitor, ctx);
            cetta_mork_bridge_bytes_free(packet, packet_len);
        }
        cetta_mork_bridge_query_cursor_free(query_cursor);
        imported_bridge_varmap_free(&query_vars);
        return success;
    }

    /* Cursor construction already tried to encode the complete result. If
       the constructor exists but declined, replaying the same query through
       the packet API cannot make its atoms encodable. The packet route remains
       the compatibility path for bridges without the optional constructor. */
    if (cetta_mork_bridge_supports_query_only_v2_cursor()) {
        imported_bridge_varmap_free(&query_vars);
        arena_free(&scratch);
        return imported_bridge_visit_bindings_materialized(
            bridge, a, query, visitor, ctx);
    }

    bool ok = cetta_mork_bridge_space_query_bindings_query_only_v2(
        bridge, (const uint8_t *)pattern_text, strlen(pattern_text),
        &packet, &packet_len, &atom_count);
    arena_free(&scratch);
    if (!ok) {
        imported_bridge_varmap_free(&query_vars);
        return imported_bridge_visit_bindings_materialized(
            bridge, a, query, visitor, ctx);
    }

    success = imported_bridge_visit_query_only_v2_packet(
        a, packet, packet_len, atom_count, &query_vars, visitor, ctx);
    imported_bridge_varmap_free(&query_vars);
    cetta_mork_bridge_bytes_free(packet, packet_len);
    if (!success)
        return false;
    space_match_backend_clear_error();
    return true;
}

static bool mork_query_collect_bindings(const Bindings *bindings, void *ctx) {
    BindingSet *set = (BindingSet *)ctx;
    if (!set)
        return false;
    if (set->len >= CETTA_BINDING_SET_MAX_SOLUTIONS) {
        space_match_backend_set_error(SPACE_MATCH_BACKEND_ERROR_PACKET_TOO_LARGE);
        return false;
    }
    return binding_set_push(set, bindings);
}

static bool imported_bridge_visit_multi_ref_v3_packet(
    Arena *a,
    const uint8_t *packet,
    size_t packet_len,
    uint64_t atom_count,
    uint32_t expected_factor_count,
    ImportedBridgeVarMap *query_vars,
    const Bindings *seed,
    bool repeat_multiplicity,
    CettaMorkBindingsVisitor visitor,
    void *ctx,
    bool count_direct_atoms) {
    size_t off = 0;
    uint32_t magic = 0;
    uint16_t version = 0;
    uint16_t flags = 0;
    uint32_t factor_count = 0;
    uint64_t parsed_atoms = 0;
    bool multi_ref_groups = false;
    bool direct_multiplicities = false;
    bool wide_tokens = false;

    if (!a || !packet || !query_vars || !visitor)
        return false;
    if (!imported_bridge_read_u32(packet, packet_len, &off, &magic) ||
        !imported_bridge_read_u16(packet, packet_len, &off, &version) ||
        !imported_bridge_read_u16(packet, packet_len, &off, &flags) ||
        !imported_bridge_read_u32(packet, packet_len, &off, &factor_count) ||
        !imported_bridge_read_u64(packet, packet_len, &off, &parsed_atoms)) {
        return false;
    }
    if (magic != IMPORTED_MORK_QUERY_ONLY_V2_MAGIC ||
        version != IMPORTED_MORK_MULTI_REF_V3_VERSION) {
        return false;
    }
    multi_ref_groups =
        (flags & IMPORTED_MORK_MULTI_REF_V3_FLAG_MULTI_REF_GROUPS) != 0;
    direct_multiplicities =
        (flags & IMPORTED_MORK_MULTI_REF_V3_FLAG_DIRECT_MULTIPLICITIES) != 0;
    wide_tokens =
        (flags & IMPORTED_MORK_QUERY_ONLY_V2_FLAG_WIDE_TOKENS) != 0;
    if ((flags & (IMPORTED_MORK_QUERY_ONLY_V2_FLAG_QUERY_KEYS_ONLY |
                  IMPORTED_MORK_QUERY_ONLY_V2_FLAG_RAW_EXPR_BYTES)) !=
            (IMPORTED_MORK_QUERY_ONLY_V2_FLAG_QUERY_KEYS_ONLY |
             IMPORTED_MORK_QUERY_ONLY_V2_FLAG_RAW_EXPR_BYTES) ||
        (flags & ~(IMPORTED_MORK_QUERY_ONLY_V2_FLAG_QUERY_KEYS_ONLY |
                   IMPORTED_MORK_QUERY_ONLY_V2_FLAG_RAW_EXPR_BYTES |
                   IMPORTED_MORK_MULTI_REF_V3_FLAG_MULTI_REF_GROUPS |
                   IMPORTED_MORK_MULTI_REF_V3_FLAG_DIRECT_MULTIPLICITIES |
                   IMPORTED_MORK_QUERY_ONLY_V2_FLAG_WIDE_TOKENS)) != 0 ||
        multi_ref_groups == direct_multiplicities ||
        factor_count != expected_factor_count ||
        parsed_atoms != atom_count) {
        return false;
    }
    if (!imported_bridge_packet_count_ok(parsed_atoms) ||
        !imported_bridge_packet_count_ok(factor_count)) {
        return false;
    }

    for (uint64_t atom_index = 0; atom_index < parsed_atoms; atom_index++) {
        uint64_t multiplicity = 1;
        ImportedBridgeValueVarMap value_vars;
        bool merged_inited = false;
        Bindings merged;
        imported_bridge_value_varmap_init(&value_vars);

        for (uint32_t fi = 0; fi < factor_count; fi++) {
            uint64_t factor_multiplicity = 1;
            if (direct_multiplicities) {
                uint32_t count = 0;
                if (!imported_bridge_read_u32(packet, packet_len, &off, &count) ||
                    count == 0) {
                    imported_bridge_value_varmap_free(&value_vars);
                    return false;
                }
                factor_multiplicity = count;
            } else {
                uint32_t ref_count = 0;
                if (!imported_bridge_read_u32(packet, packet_len, &off, &ref_count) ||
                    off + (size_t)ref_count * 4u > packet_len ||
                    (repeat_multiplicity && ref_count == 0)) {
                    imported_bridge_value_varmap_free(&value_vars);
                    return false;
                }
                if (!imported_bridge_packet_count_ok(ref_count)) {
                    imported_bridge_value_varmap_free(&value_vars);
                    return false;
                }
                factor_multiplicity = ref_count ? ref_count : 1u;
                off += (size_t)ref_count * 4u;
            }
            if (repeat_multiplicity) {
                if (multiplicity > UINT64_MAX / factor_multiplicity) {
                    imported_bridge_value_varmap_free(&value_vars);
                    return false;
                }
                multiplicity *= factor_multiplicity;
            }
        }

        uint32_t binding_count = 0;
        if (!imported_bridge_read_u32(packet, packet_len, &off, &binding_count)) {
            imported_bridge_value_varmap_free(&value_vars);
            return false;
        }
        if (!imported_bridge_packet_count_ok(binding_count)) {
            imported_bridge_value_varmap_free(&value_vars);
            return false;
        }

        if (seed) {
            if (!bindings_clone(&merged, seed)) {
                imported_bridge_value_varmap_free(&value_vars);
                return false;
            }
        } else {
            bindings_init(&merged);
        }
        merged_inited = true;

        for (uint32_t bi = 0; bi < binding_count; bi++) {
            uint16_t query_slot = 0;
            uint8_t value_env = 0;
            uint8_t value_flags = 0;
            uint32_t expr_len = 0;
            if (!imported_bridge_read_u16(packet, packet_len, &off, &query_slot) ||
                off + 2 > packet_len) {
                if (merged_inited)
                    bindings_free(&merged);
                imported_bridge_value_varmap_free(&value_vars);
                return false;
            }
            value_env = packet[off++];
            value_flags = packet[off++];
            if (!imported_bridge_read_u32(packet, packet_len, &off, &expr_len) ||
                off + expr_len > packet_len) {
                if (merged_inited)
                    bindings_free(&merged);
                imported_bridge_value_varmap_free(&value_vars);
                return false;
            }
            ImportedBridgeVarSlot *slot =
                imported_bridge_varmap_lookup(query_vars, query_slot);
            if (!slot) {
                if (merged_inited)
                    bindings_free(&merged);
                imported_bridge_value_varmap_free(&value_vars);
                return false;
            }
            bool value_ok = true;
            Atom *value = imported_bridge_parse_value_raw_multi_ref_v3(
                a, packet + off, expr_len, value_env, value_flags,
                wide_tokens, &value_vars, &value_ok);
            off += expr_len;
            if (!value_ok ||
                !bindings_add_id(&merged, slot->var_id, slot->spelling, value)) {
                if (merged_inited)
                    bindings_free(&merged);
                imported_bridge_value_varmap_free(&value_vars);
                return false;
            }
        }

        if (repeat_multiplicity) {
            for (uint64_t rep = 0; rep < multiplicity; rep++) {
                if (!visitor(&merged, ctx)) {
                    bindings_free(&merged);
                    imported_bridge_value_varmap_free(&value_vars);
                    return false;
                }
            }
        } else if (!visitor(&merged, ctx)) {
            bindings_free(&merged);
            imported_bridge_value_varmap_free(&value_vars);
            return false;
        }
        if (merged_inited)
            bindings_free(&merged);
        imported_bridge_value_varmap_free(&value_vars);
    }

    return off == packet_len;
}

static bool imported_bridge_visit_indexed_cursor_packet(
    Arena *a,
    const uint8_t *packet,
    size_t packet_len,
    uint64_t atom_count,
    uint32_t expected_factor_count,
    ImportedBridgeVarMap *query_vars,
    const Bindings *seed,
    bool repeat_multiplicity,
    ImportedOpeningVarMap *opening_vars,
    CettaMorkBindingsVisitor visitor,
    void *ctx,
    bool count_direct_atoms) {
    size_t off = 0u;
    uint32_t magic = 0u;
    uint16_t version = 0u;

    if (!packet ||
        !imported_bridge_read_u32(packet, packet_len, &off, &magic) ||
        !imported_bridge_read_u16(packet, packet_len, &off, &version) ||
        magic != IMPORTED_MORK_QUERY_ONLY_V2_MAGIC) {
        return false;
    }
    if (version == IMPORTED_MORK_MULTI_REF_V3_VERSION) {
        return imported_bridge_visit_multi_ref_v3_packet(
            a, packet, packet_len, atom_count, expected_factor_count,
            query_vars, seed, repeat_multiplicity, visitor, ctx,
            count_direct_atoms);
    }
    if (version == IMPORTED_MORK_CONTEXTUAL_INDEXED_ATOMS_WIRE_VERSION) {
        return imported_bridge_visit_contextual_query_atoms_packet(
            a, packet, packet_len, atom_count, query_vars, seed,
            true, opening_vars, visitor, ctx);
    }
    return false;
}

bool space_match_backend_mork_query_bindings_direct(
    CettaMorkSpaceHandle *bridge,
    Arena *a,
    Atom *query,
    BindingSet *out) {
    if (!out)
        return false;
    binding_set_init(out);
    if (space_match_backend_mork_visit_bindings_direct(
            bridge, a, query, mork_query_collect_bindings, out)) {
        return true;
    }
    binding_set_free(out);
    binding_set_init(out);
    return false;
}

bool space_match_backend_can_try_visit_atoms_direct(Space *s) {
    return s && !space_is_ordered(s) && s->native.universe &&
           s->match_backend.kind == SPACE_ENGINE_PATHMAP &&
           !s->match_backend.pathmap.bridge.preserve_logical_order &&
           space_contains_only_exact_atoms(s);
}

SpaceMatchPullVisitResult space_match_backend_try_visit_atoms_direct(
    Space *s,
    Arena *scratch,
    CettaMorkAtomVisitor visitor,
    void *ctx) {
    space_dense_settle(s, SYMBOL_ID_NONE);
    CETTA_SCOPED_SPACE_OBSERVE(shared_read, s);
    ImportedBridgeState *st;

    if (!scratch || !visitor ||
        !space_match_backend_can_try_visit_atoms_direct(s)) {
        return SPACE_MATCH_PULL_VISIT_DECLINED;
    }
    if (imported_logical_len(s) == 0)
        return SPACE_MATCH_PULL_VISIT_COMPLETE;

    st = &s->match_backend.pathmap.bridge;
    if (st->bridge_unavailable)
        return SPACE_MATCH_PULL_VISIT_DECLINED;
    if (!(st->bridge_active && st->bridge_space) &&
        !pathmap_local_ensure_bridge_live(s)) {
        return SPACE_MATCH_PULL_VISIT_DECLINED;
    }
    return imported_bridge_visit_atoms_cursor(
        (CettaMorkSpaceHandle *)st->bridge_space,
        s->native.universe, scratch, visitor, ctx);
}

bool space_match_backend_visit_bindings_direct(
    Space *s,
    Arena *a,
    Atom *query,
    CettaMorkBindingsVisitor visitor,
    void *ctx) {
    if (!space_prepare_proof_read(s, query)) return false;
    space_dense_settle_for_pattern(s, query);
    CETTA_SCOPED_SPACE_MATCHES(shared_read, s, query);
    ImportedBridgeState *st;
    CettaMorkSpaceHandle *bridge = NULL;
    SpaceMatchPullVisitResult indexed_result;

    /* A module space's query composes its imports; one backend's bridge
       sees only its own atoms. */
    if (!s || !a || !query || !visitor || space_is_ordered(s) ||
        space_has_dependencies(s))
        return false;

    /* The native occurrence query performs this read under its own snapshot.
     * Decline before calling the receiver; a hint must publish no partial atom. */
    if (s->match_backend.kind == SPACE_ENGINE_PATHMAP &&
        pathmap_single_factor_prefers_native_selection(query))
        return false;

    indexed_result = space_match_backend_try_visit_bindings_indexed(
        s, a, query, visitor, ctx);
    if (indexed_result != SPACE_MATCH_PULL_VISIT_DECLINED) {
        return indexed_result == SPACE_MATCH_PULL_VISIT_COMPLETE;
    }
    space_match_backend_clear_error();

    switch (s->match_backend.kind) {
    case SPACE_ENGINE_PATHMAP:
        st = &s->match_backend.pathmap.bridge;
        if (st->preserve_logical_order)
            return false;
        if (imported_logical_len(s) == 0)
            return true;
        if (imported_atom_has_bridge_vars(query)) {
            return false;
        }
        /* Ground queries can bind stored-side variables too. The query-only
           bridge route cannot certify that relational frontier; an indexed
           exact/residual cursor above or the authoritative matcher can. */
        if (s->overlay_base || s->native.has_non_exact_atoms ||
            (s->native.has_non_exact_atoms_dirty &&
             !space_contains_only_exact_atoms(s)))
            return false;
        if (st->bridge_unavailable)
            return false;
        if (!(st->bridge_active && st->bridge_space) &&
            !pathmap_local_ensure_bridge_live(s)) {
            return false;
        }
        bridge = (CettaMorkSpaceHandle *)st->bridge_space;
        break;
    case SPACE_ENGINE_MORK:
        if (!space_match_backend_bridge_space(s, &bridge))
            return false;
        break;
    default:
        return false;
    }

    return bridge &&
           space_match_backend_mork_visit_bindings_direct(bridge, a, query,
                                                          visitor, ctx);
}

bool space_match_backend_can_try_visit_bindings_indexed(
    const Space *s,
    const Atom *query) {
    /* This is a syntactic hint, not admission authority. In particular it
     * does not refresh a space summary or certify stored-side variables. */
    return s && query && !space_is_ordered(s) &&
           !space_has_dependencies(s) &&
           s->match_backend.kind == SPACE_ENGINE_PATHMAP &&
           !s->match_backend.pathmap.bridge.preserve_logical_order &&
           pathmap_indexed_single_factor_enabled() &&
           !imported_atom_has_bridge_vars((Atom *)query);
}

SpaceMatchPullVisitResult
space_match_backend_try_visit_bindings_indexed(
    Space *s,
    Arena *a,
    Atom *query,
    CettaMorkBindingsVisitor visitor,
    void *ctx) {
    CETTA_SCOPED_SPACE_MATCHES(shared_read, s, query);
    bool attempted = false;
    bool ok;

    if (!a || !visitor ||
        !space_match_backend_can_try_visit_bindings_indexed(s, query)) {
        return SPACE_MATCH_PULL_VISIT_DECLINED;
    }
    /* Frame coordinates only rename query cells on an exact frontier.
     * Check that current frontier under the physical read transition; a
     * preflight result must not outlive mutations or grant this authority. */
    if (imported_atom_has_epoch_vars(query) &&
        !space_contains_only_exact_atoms(s)) {
        return SPACE_MATCH_PULL_VISIT_DECLINED;
    }
    if (imported_logical_len(s) == 0)
        return SPACE_MATCH_PULL_VISIT_COMPLETE;

    ok = pathmap_local_visit_bindings_indexed(
        s, a, query, visitor, ctx, &attempted);
    if (!attempted)
        return SPACE_MATCH_PULL_VISIT_DECLINED;
    return ok ? SPACE_MATCH_PULL_VISIT_COMPLETE
              : SPACE_MATCH_PULL_VISIT_TERMINATED;
}

SpaceMatchPullVisitResult
space_match_backend_try_visit_conjunction_indexed(
    Space *s,
    Arena *a,
    Atom **patterns,
    CettaExprLen npatterns,
    const Bindings *seed,
    CettaMorkBindingsVisitor visitor,
    void *ctx) {
    CETTA_SCOPED_SPACE_MATCHES_EACH(shared_read, s, patterns, (size_t)npatterns);
    if (space_has_dependencies(s))
        return SPACE_MATCH_PULL_VISIT_DECLINED;
    return pathmap_local_visit_conjunction_indexed(
        s, a, patterns, npatterns, seed, visitor, ctx);
}

static bool mork_visit_collected_bindings(const BindingSet *set,
                                          CettaMorkBindingsVisitor visitor,
                                          void *ctx) {
    if (!set || !visitor)
        return false;
    for (CettaIndex i = 0; i < set->len; i++) {
        if (!visitor(&set->items[i], ctx))
            return false;
    }
    return true;
}

static bool mork_query_conjunction_iterative(
    CettaMorkSpaceHandle *bridge,
    Arena *a,
    Atom **patterns,
    CettaExprLen npatterns,
    const Bindings *seed,
    BindingSet *out) {
    if (!bridge || !a || !patterns || !out)
        return false;
    binding_set_init(out);
    if (npatterns == 0) {
        if (seed)
            return binding_set_push(out, seed);
        Bindings unit;
        bindings_init(&unit);
        bool ok = binding_set_push(out, &unit);
        bindings_free(&unit);
        return ok;
    }

    BindingSet cur;
    binding_set_init(&cur);
    if (seed) {
        if (!binding_set_push(&cur, seed)) {
            binding_set_free(&cur);
            return false;
        }
    } else {
        Bindings empty;
        bindings_init(&empty);
        if (!binding_set_push(&cur, &empty)) {
            bindings_free(&empty);
            binding_set_free(&cur);
            return false;
        }
        bindings_free(&empty);
    }

    for (CettaExprIndex pi = 0; pi < npatterns; pi++) {
        bool success = true;
        BindingSet next;
        binding_set_init(&next);
        for (CettaIndex bi = 0; bi < cur.len; bi++) {
            Atom *grounded = bindings_apply_if_vars(&cur.items[bi], a, patterns[pi]);
            BindingSet matches;
            binding_set_init(&matches);
            if (!space_match_backend_mork_query_bindings_direct(
                    bridge, a, grounded, &matches)) {
                binding_set_free(&matches);
                success = false;
                break;
            }
            for (CettaIndex mi = 0; mi < matches.len; mi++) {
                Bindings merged;
                bindings_init(&merged);
                if (!bindings_try_merge_live(&merged, &cur.items[bi]) ||
                    !bindings_try_merge_live(&merged, &matches.items[mi])) {
                    bindings_free(&merged);
                    success = false;
                    break;
                }
                if (!binding_set_push_move(&next, &merged)) {
                    space_match_backend_set_error(SPACE_MATCH_BACKEND_ERROR_PACKET_TOO_LARGE);
                    success = false;
                    bindings_free(&merged);
                    break;
                }
                bindings_free(&merged);
            }
            binding_set_free(&matches);
            if (!success)
                break;
        }
        binding_set_free(&cur);
        if (!success) {
            binding_set_free(&next);
            binding_set_free(out);
            binding_set_init(out);
            return false;
        }
        cur = next;
        if (cur.len == 0)
            break;
    }

    *out = cur;
    return true;
}

bool space_match_backend_mork_visit_conjunction_direct(
    CettaMorkSpaceHandle *bridge,
    Arena *a,
    Atom **patterns,
    CettaExprLen npatterns,
    const Bindings *seed,
    CettaMorkBindingsVisitor visitor,
    void *ctx) {
    if (!bridge || !a || !patterns || !visitor)
        return false;
    if (npatterns == 0) {
        if (seed)
            return visitor(seed, ctx);
        Bindings unit;
        bindings_init(&unit);
        bool ok = visitor(&unit, ctx);
        bindings_free(&unit);
        return ok;
    }
    if (npatterns > IMPORTED_CONJUNCTION_PATTERN_LIMIT) {
        BindingSet collected;
        if (!mork_query_conjunction_iterative(bridge, a, patterns, npatterns,
                                              seed, &collected)) {
            return false;
        }
        bool ok = mork_visit_collected_bindings(&collected, visitor, ctx);
        binding_set_free(&collected);
        return ok;
    }

    Arena scratch;
    arena_init(&scratch);
    arena_set_hashcons(&scratch, NULL);
    Atom **grounded = arena_alloc(&scratch, sizeof(Atom *) * npatterns);
    ImportedBridgeVarMap query_vars;
    imported_bridge_varmap_init(&query_vars);

    bool success = true;
    uint8_t *packet = NULL;
    size_t packet_len = 0;
    uint64_t atom_count = 0;
    CettaMorkQueryCursorHandle *query_cursor = NULL;
    ImportedOpeningVarMap opening_vars = {0};

    for (CettaExprIndex i = 0; i < npatterns; i++) {
        grounded[i] = seed ? bindings_apply_if_vars(seed, &scratch, patterns[i])
                           : patterns[i];
        if (!imported_bridge_collect_vars(grounded[i], &query_vars)) {
            success = false;
            goto cleanup;
        }
    }
    if (!imported_bridge_query_var_slots_contextual_ok(&query_vars, false)) {
        imported_bridge_varmap_free(&query_vars);
        arena_free(&scratch);
        BindingSet collected;
        if (!mork_query_conjunction_iterative(bridge, a, patterns, npatterns,
                                              seed, &collected)) {
            return false;
        }
        bool ok = mork_visit_collected_bindings(&collected, visitor, ctx);
        binding_set_free(&collected);
        return ok;
    }

    for (CettaExprIndex i = 0; i < npatterns; i++) {
        grounded[i] = imported_bridge_alpha_canonicalize_query(
            &scratch, grounded[i], &query_vars);
        if (!grounded[i]) {
            success = false;
            goto cleanup;
        }
    }
    char *query_text = imported_bridge_build_conjunction_text(&scratch, grounded, npatterns);
    if (!query_text) {
        success = false;
        goto cleanup;
    }
    if (imported_bridge_query_text_has_internal_vars(query_text)) {
        imported_bridge_varmap_free(&query_vars);
        arena_free(&scratch);
        BindingSet collected;
        if (!mork_query_conjunction_iterative(bridge, a, patterns, npatterns,
                                              seed, &collected)) {
            return false;
        }
        bool ok = mork_visit_collected_bindings(&collected, visitor, ctx);
        binding_set_free(&collected);
        return ok;
    }
    if (pathmap_indexed_factor_count_enabled(npatterns) &&
        cetta_mork_bridge_query_cursor_new_indexed_multi_ref_v4(
            bridge, (const uint8_t *)query_text, strlen(query_text),
            &query_cursor)) {
        bool atoms_available = false;
        if (!pathmap_indexed_cursor_atoms_available(
                query_cursor, &atoms_available) || !atoms_available) {
            pathmap_record_indexed_query_stats(query_cursor);
            cetta_mork_bridge_query_cursor_free(query_cursor);
            query_cursor = NULL;
            space_match_backend_clear_error();
        } else {
            while (success) {
                packet = NULL;
                packet_len = 0;
                atom_count = 0;
                if (!cetta_mork_bridge_query_cursor_next(
                        query_cursor, IMPORTED_MORK_QUERY_ATOM_BATCH_ATOMS,
                        IMPORTED_MORK_QUERY_ATOM_BATCH_BYTES, &packet, &packet_len,
                        &atom_count)) {
                    success = false;
                    cetta_mork_bridge_bytes_free(packet, packet_len);
                    break;
                }
                if (atom_count == 0) {
                    success = packet_len == 0;
                    cetta_mork_bridge_bytes_free(packet, packet_len);
                    break;
                }
                success = imported_bridge_visit_indexed_cursor_packet(
                    a, packet, packet_len, atom_count, npatterns, &query_vars, seed,
                    false, &opening_vars, visitor, ctx, true);
                cetta_mork_bridge_bytes_free(packet, packet_len);
            }
            pathmap_record_indexed_query_stats(query_cursor);
            cetta_mork_bridge_query_cursor_free(query_cursor);
            query_cursor = NULL;
            goto cleanup;
        }
    }
    space_match_backend_clear_error();

    if (cetta_mork_bridge_space_query_contextual_solutions(
            bridge, (const uint8_t *)query_text, strlen(query_text),
            &packet, &packet_len, &atom_count)) {
        BindingSet contextual;
        binding_set_init(&contextual);
        success = imported_bridge_visit_contextual_query_atoms_packet(
            a, packet, packet_len, atom_count, &query_vars, seed,
            true, NULL, mork_query_collect_bindings, &contextual);
        cetta_mork_bridge_bytes_free(packet, packet_len);
        packet = NULL;
        packet_len = 0;
        atom_count = 0;
        if (success) {
            success = mork_visit_collected_bindings(&contextual, visitor, ctx);
            binding_set_free(&contextual);
            goto cleanup;
        }
        binding_set_free(&contextual);
        space_match_backend_clear_error();
    }

    if (cetta_mork_bridge_query_cursor_new_multi_ref_v3(
            bridge, (const uint8_t *)query_text, strlen(query_text),
            &query_cursor)) {
        while (success) {
            packet = NULL;
            packet_len = 0;
            atom_count = 0;
            if (!cetta_mork_bridge_query_cursor_next(
                    query_cursor, IMPORTED_MORK_QUERY_ATOM_BATCH_ATOMS,
                    IMPORTED_MORK_QUERY_ATOM_BATCH_BYTES, &packet, &packet_len,
                    &atom_count)) {
                success = false;
                cetta_mork_bridge_bytes_free(packet, packet_len);
                break;
            }
            if (atom_count == 0) {
                success = packet_len == 0;
                cetta_mork_bridge_bytes_free(packet, packet_len);
                break;
            }
            success = imported_bridge_visit_multi_ref_v3_packet(
                a, packet, packet_len, atom_count, npatterns, &query_vars, seed,
                false, visitor, ctx, true);
            cetta_mork_bridge_bytes_free(packet, packet_len);
        }
        cetta_mork_bridge_query_cursor_free(query_cursor);
        goto cleanup;
    }

    if (!cetta_mork_bridge_space_query_bindings_multi_ref_v3(
            bridge, (const uint8_t *)query_text, strlen(query_text),
            &packet, &packet_len, &atom_count)) {
        imported_bridge_varmap_free(&query_vars);
        arena_free(&scratch);
        BindingSet collected;
        if (!mork_query_conjunction_iterative(bridge, a, patterns, npatterns,
                                              seed, &collected)) {
            return false;
        }
        bool ok = mork_visit_collected_bindings(&collected, visitor, ctx);
        binding_set_free(&collected);
        return ok;
    }

    success = imported_bridge_visit_multi_ref_v3_packet(
        a, packet, packet_len, atom_count, npatterns, &query_vars, seed, false,
        visitor, ctx, true);
    if (!success) {
        imported_bridge_varmap_free(&query_vars);
        cetta_mork_bridge_bytes_free(packet, packet_len);
        arena_free(&scratch);
        space_match_backend_clear_error();
        return imported_bridge_visit_conjunction_materialized(
            bridge, a, patterns, npatterns, seed, visitor, ctx);
    }

cleanup:
    imported_opening_var_map_free(&opening_vars);
    imported_bridge_varmap_free(&query_vars);
    cetta_mork_bridge_bytes_free(packet, packet_len);
    arena_free(&scratch);
    return success;
}

bool space_match_backend_mork_query_conjunction_direct(
    CettaMorkSpaceHandle *bridge,
    Arena *a,
    Atom **patterns,
    CettaExprLen npatterns,
    const Bindings *seed,
    BindingSet *out) {
    if (!out)
        return false;
    binding_set_init(out);
    if (space_match_backend_mork_visit_conjunction_direct(
            bridge, a, patterns, npatterns, seed,
            mork_query_collect_bindings, out)) {
        return true;
    }
    binding_set_free(out);
    binding_set_init(out);
    return false;
}

static void imported_builder_push(ImportedFlatBuilder *b, ImportedFlatToken tok) {
    if (b->len >= b->cap) {
        b->cap = b->cap ? b->cap * 2 : 16;
        b->items = cetta_realloc(b->items, sizeof(ImportedFlatToken) * b->cap);
    }
    b->items[b->len++] = tok;
}

static void imported_flatten_atom(ImportedFlatBuilder *b, Atom *atom) {
    CettaIndex start = b->len;
    ImportedFlatToken tok = {0};
    tok.origin = atom;
    tok.origin_id = CETTA_ATOM_ID_NONE;
    tok.span = 1;
    switch (atom->kind) {
    case ATOM_SYMBOL:
        tok.kind = IMPORTED_FLAT_SYMBOL;
        tok.sym_id = atom_symbol_current_id(atom);
        imported_builder_push(b, tok);
        return;
    case ATOM_VAR:
        tok.kind = IMPORTED_FLAT_VAR;
        tok.sym_id = atom_symbol_current_id(atom);
        tok.var_id = atom->var_id;
        imported_builder_push(b, tok);
        return;
    case ATOM_GROUNDED:
        if (atom->ground.gkind == GV_INT) {
            tok.kind = IMPORTED_FLAT_INT;
            tok.ival = atom->ground.ival;
        } else if (atom->ground.gkind == GV_FLOAT) {
            tok.kind = IMPORTED_FLAT_FLOAT;
            tok.fval = atom->ground.fval;
        } else if (atom->ground.gkind == GV_BOOL) {
            tok.kind = IMPORTED_FLAT_BOOL;
            tok.bval = atom->ground.bval;
        } else if (atom->ground.gkind == GV_STRING) {
            tok.kind = IMPORTED_FLAT_STRING;
            tok.sym_id = symbol_intern_bytes(
                g_symbols, (const uint8_t *)atom->ground.sval,
                atom->ground.slen);
        } else if (atom->ground.gkind == GV_BIGINT) {
            tok.kind = IMPORTED_FLAT_BIGINT;
            tok.sym_id = symbol_intern_cstr(g_symbols, atom_bigint_cstr(atom));
        } else if (atom->ground.gkind == GV_RATIONAL) {
            tok.kind = IMPORTED_FLAT_RATIONAL;
            tok.sym_id = symbol_intern_cstr(g_symbols, atom_rational_cstr(atom));
        } else {
            tok.kind = IMPORTED_FLAT_GROUNDED_OTHER;
        }
        imported_builder_push(b, tok);
        return;
    case ATOM_EXPR:
        if (atom_is_list_form(atom)) {
            tok.kind = IMPORTED_FLAT_LIST;
            imported_builder_push(b, tok);
            return;
        }
        tok.kind = IMPORTED_FLAT_EXPR;
        tok.arity = atom->expr.len;
        imported_builder_push(b, tok);
        for (CettaExprIndex i = 0; i < atom->expr.len; i++)
            imported_flatten_atom(b, atom->expr.elems[i]);
        b->items[start].span = b->len - start;
        return;
    }
}

static bool imported_flatten_atom_id(ImportedFlatBuilder *b,
                                     const TermUniverse *universe,
                                     AtomId atom_id) {
    if (!b || !universe || atom_id == CETTA_ATOM_ID_NONE || !tu_hdr(universe, atom_id))
        return false;
    CettaIndex start = b->len;
    ImportedFlatToken tok = {0};
    tok.origin = NULL;
    tok.origin_id = atom_id;
    tok.span = 1;
    switch (tu_kind(universe, atom_id)) {
    case ATOM_SYMBOL:
        tok.kind = IMPORTED_FLAT_SYMBOL;
        tok.sym_id = tu_sym(universe, atom_id);
        imported_builder_push(b, tok);
        return true;
    case ATOM_VAR:
        tok.kind = IMPORTED_FLAT_VAR;
        tok.sym_id = tu_sym(universe, atom_id);
        tok.var_id = tu_var_id(universe, atom_id);
        imported_builder_push(b, tok);
        return true;
    case ATOM_GROUNDED:
        switch (tu_ground_kind(universe, atom_id)) {
        case GV_INT:
            tok.kind = IMPORTED_FLAT_INT;
            tok.ival = tu_int(universe, atom_id);
            break;
        case GV_FLOAT:
            tok.kind = IMPORTED_FLAT_FLOAT;
            tok.fval = tu_float(universe, atom_id);
            break;
        case GV_BOOL:
            tok.kind = IMPORTED_FLAT_BOOL;
            tok.bval = tu_bool(universe, atom_id);
            break;
        case GV_STRING:
            tok.kind = IMPORTED_FLAT_STRING;
            tok.sym_id = symbol_intern_bytes(
                g_symbols, (const uint8_t *)tu_string_cstr(universe, atom_id),
                tu_string_len(universe, atom_id));
            break;
        case GV_BIGINT:
            tok.kind = IMPORTED_FLAT_BIGINT;
            tok.sym_id = symbol_intern_cstr(g_symbols, tu_bigint_cstr(universe, atom_id));
            break;
        case GV_RATIONAL:
            tok.kind = IMPORTED_FLAT_RATIONAL;
            tok.sym_id = symbol_intern_cstr(g_symbols, tu_rational_cstr(universe, atom_id));
            break;
        case GV_SPACE:
        case GV_STATE:
        case GV_CAPTURE:
        case GV_BINDINGS:
        case GV_TENSOR:
        case GV_FOREIGN:
        case GV_STRUCTURAL:
        case GV_SEAL:
        case GV_TERM_GRAPH:
        case GV_PRIME_NEED_CAPABILITY:
        case GV_PRIME_CONTEXT:
        case GV_INTERNAL_TAG:
            return false;
        }
        imported_builder_push(b, tok);
        return true;
    case ATOM_EXPR:
        if (tu_arity(universe, atom_id) > 0u &&
            cetta_internal_tag_is_list(tu_internal_tag(
                universe, tu_child(universe, atom_id, 0u)))) {
            tok.kind = IMPORTED_FLAT_LIST;
            imported_builder_push(b, tok);
            return true;
        }
        tok.kind = IMPORTED_FLAT_EXPR;
        tok.arity = tu_arity(universe, atom_id);
        imported_builder_push(b, tok);
        for (CettaExprIndex i = 0; i < tok.arity; i++) {
            if (!imported_flatten_atom_id(b, universe, tu_child(universe, atom_id, i)))
                return false;
        }
        b->items[start].span = b->len - start;
        return true;
    }
    return false;
}

static Atom *imported_token_atom(const ImportedFlatToken *tok,
                                 const TermUniverse *universe) {
    if (!tok)
        return NULL;
    if (tok->origin)
        return tok->origin;
    if (tok->origin_id != CETTA_ATOM_ID_NONE)
        return term_universe_get_atom(universe, tok->origin_id);
    return NULL;
}

static Atom *imported_token_copy_epoch(Arena *a, const ImportedFlatToken *tok,
                                       const TermUniverse *universe,
                                       CettaFrameIdentity epoch) {
    if (!tok)
        return NULL;
    if (tok->origin_id != CETTA_ATOM_ID_NONE && universe)
        return term_universe_copy_atom_epoch(universe, a, tok->origin_id, epoch);
    if (tok->origin)
        return atom_freshen_epoch(a, tok->origin, epoch);
    return NULL;
}

static bool imported_token_equal(const ImportedFlatToken *lhs,
                                 const ImportedFlatToken *rhs) {
    if (lhs->kind != rhs->kind) return false;
    switch (lhs->kind) {
    case IMPORTED_FLAT_SYMBOL:
        if (lhs->origin && rhs->origin)
            return atom_symbols_equal(lhs->origin, rhs->origin);
        return lhs->sym_id == rhs->sym_id;
    case IMPORTED_FLAT_VAR:
        return var_id_eq(lhs->var_id, rhs->var_id);
    case IMPORTED_FLAT_EXPR:
        return lhs->arity == rhs->arity;
    case IMPORTED_FLAT_INT:
        return lhs->ival == rhs->ival;
    case IMPORTED_FLAT_FLOAT:
        return lhs->fval == rhs->fval;
    case IMPORTED_FLAT_BOOL:
        return lhs->bval == rhs->bval;
    case IMPORTED_FLAT_STRING:
        return (lhs->sym_id == rhs->sym_id);
    case IMPORTED_FLAT_BIGINT:
        return (lhs->sym_id == rhs->sym_id);
    case IMPORTED_FLAT_RATIONAL:
        return (lhs->sym_id == rhs->sym_id);
    case IMPORTED_FLAT_GROUNDED_OTHER:
    case IMPORTED_FLAT_LIST:
        if (lhs->origin_id != CETTA_ATOM_ID_NONE &&
            rhs->origin_id != CETTA_ATOM_ID_NONE) {
            return lhs->origin_id == rhs->origin_id;
        }
        if (!lhs->origin || !rhs->origin)
            return false;
        return atom_eq(lhs->origin, rhs->origin);
    }
    return false;
}

static bool imported_flat_equal(const ImportedFlatToken *lhs, CettaIndex li,
                                const ImportedFlatToken *rhs, CettaIndex ri) {
    if (lhs[li].span != rhs[ri].span) return false;
    for (CettaIndex off = 0; off < lhs[li].span; off++) {
        if (!imported_token_equal(&lhs[li + off], &rhs[ri + off]))
            return false;
    }
    return true;
}

static void imported_bridge_varmap_init(ImportedBridgeVarMap *map) {
    map->items = NULL;
    map->len = 0;
    map->cap = 0;
}

static void imported_bridge_expr_varmap_init(ImportedBridgeExprVarMap *map) {
    map->items = NULL;
    map->len = 0;
    map->cap = 0;
}

static void imported_bridge_varmap_free(ImportedBridgeVarMap *map) {
    free(map->items);
    map->items = NULL;
    map->len = 0;
    map->cap = 0;
}

static void imported_bridge_expr_varmap_free(ImportedBridgeExprVarMap *map) {
    free(map->items);
    map->items = NULL;
    map->len = 0;
    map->cap = 0;
}

static ImportedBridgeVarSlot *imported_bridge_varmap_lookup(ImportedBridgeVarMap *map,
                                                            uint32_t index) {
    if (!map || index >= map->len)
        return NULL;
    return &map->items[index];
}

static bool imported_bridge_varmap_add(ImportedBridgeVarMap *map,
                                       VarId var_id,
                                       SymbolId spelling) {
    for (uint32_t i = 0; i < map->len; i++) {
        if (var_id_eq(map->items[i].var_id, var_id))
            return true;
    }
    if (map->len >= map->cap) {
        map->cap = map->cap ? map->cap * 2 : 8;
        map->items = cetta_realloc(map->items, sizeof(ImportedBridgeVarSlot) * map->cap);
    }
    map->items[map->len++] = (ImportedBridgeVarSlot){
        .var_id = var_id,
        .spelling = spelling,
    };
    return true;
}

static bool imported_bridge_collect_vars(Atom *atom, ImportedBridgeVarMap *map) {
    if (!atom)
        return true;
    switch (atom->kind) {
    case ATOM_VAR:
        /* The contextual bridge packet identifies variables by text slots.
           A structural name must keep its Name key, so use the
           materialized C matcher instead of reducing it to SymbolId 0. */
        if (atom->name_key)
            return false;
        if (imported_bridge_internal_var(atom))
            return true;
        return imported_bridge_varmap_add(map, atom->var_id, atom_symbol_current_id(atom));
    case ATOM_EXPR:
        for (CettaExprIndex i = 0; i < atom->expr.len; i++) {
            if (!imported_bridge_collect_vars(atom->expr.elems[i], map))
                return false;
        }
        return true;
    default:
        return true;
    }
}

typedef struct {
    const ImportedBridgeVarMap *map;
} ImportedBridgeAlphaCanonCtx;

static bool imported_bridge_varmap_find(
    const ImportedBridgeVarMap *map, VarId var_id, uint32_t *out_index) {
    if (!map)
        return false;
    for (uint32_t i = 0; i < map->len; i++) {
        if (var_id_eq(map->items[i].var_id, var_id)) {
            if (out_index)
                *out_index = i;
            return true;
        }
    }
    return false;
}

static Atom *imported_bridge_rewrite_alpha_query_var(
    Arena *a, Atom *src_var, void *ctx_ptr) {
    ImportedBridgeAlphaCanonCtx *ctx = ctx_ptr;
    uint32_t index = 0;
    char name[64];
    int written;

    if (!a || !src_var || src_var->kind != ATOM_VAR || !ctx ||
        imported_bridge_internal_var(src_var) ||
        !imported_bridge_varmap_find(ctx->map, src_var->var_id, &index)) {
        return NULL;
    }
    written = snprintf(
        name, sizeof(name), "__cetta_query_v%u", index);
    if (written < 0 || (size_t)written >= sizeof(name))
        return NULL;
    /*
     * The bridge parser assigns query slots from textual variable names,
     * whereas CeTTa variable identity is VarId.  Rewrite presentation at the
     * boundary so equal VarIds share one slot and distinct VarIds never alias.
     * The original VarId/spelling map remains authoritative for decoded atoms.
     */
    return atom_var_with_spelling(
        a, symbol_intern_cstr(g_symbols, name), var_id_from_base((uint64_t)index + 1u));
}

static Atom *imported_bridge_alpha_canonicalize_query(
    Arena *a, Atom *atom, const ImportedBridgeVarMap *map) {
    ImportedBridgeAlphaCanonCtx ctx = {
        .map = map,
    };
    if (!a || !atom || !map)
        return NULL;
    return cetta_atom_rewrite_vars(
        a, atom, imported_bridge_rewrite_alpha_query_var, &ctx, true);
}

static bool imported_bridge_query_var_slots_contextual_ok(
    const ImportedBridgeVarMap *map,
    bool set_error
) {
    if (!map)
        return false;
    if ((uint64_t)map->len > space_match_backend_contextual_query_slot_limit()) {
        if (set_error)
            space_match_backend_set_error(SPACE_MATCH_BACKEND_ERROR_PACKET_TOO_LARGE);
        return false;
    }
    return true;
}

static bool imported_bridge_query_text_has_internal_vars(const char *text) {
    if (!text)
        return false;
    return strstr(text, "$__mork_") != NULL ||
           strstr(text, "$$__mork_") != NULL;
}

static bool imported_text_may_contain_vars(const uint8_t *text, size_t len) {
    if (!text)
        return false;
    for (size_t i = 0; i < len; i++) {
        if (text[i] == '$')
            return true;
    }
    return false;
}

static bool imported_bridge_read_u32(const uint8_t *packet, size_t len, size_t *off,
                                     uint32_t *out) {
    if (*off + 4 > len)
        return false;
    *out = ((uint32_t)packet[*off] << 24) |
           ((uint32_t)packet[*off + 1] << 16) |
           ((uint32_t)packet[*off + 2] << 8) |
           (uint32_t)packet[*off + 3];
    *off += 4;
    return true;
}

static bool imported_bridge_read_u16(const uint8_t *packet, size_t len, size_t *off,
                                     uint16_t *out) {
    if (*off + 2 > len)
        return false;
    *out = (uint16_t)(((uint16_t)packet[*off] << 8) |
                      (uint16_t)packet[*off + 1]);
    *off += 2;
    return true;
}

static bool imported_bridge_read_u8(const uint8_t *packet, size_t len, size_t *off,
                                    uint8_t *out) {
    if (*off + 1 > len)
        return false;
    *out = packet[*off];
    *off += 1;
    return true;
}

static bool imported_bridge_read_u64(const uint8_t *packet, size_t len, size_t *off,
                                     uint64_t *out) {
    if (*off + 8 > len)
        return false;
    *out = ((uint64_t)packet[*off] << 56) |
           ((uint64_t)packet[*off + 1] << 48) |
           ((uint64_t)packet[*off + 2] << 40) |
           ((uint64_t)packet[*off + 3] << 32) |
           ((uint64_t)packet[*off + 4] << 24) |
           ((uint64_t)packet[*off + 5] << 16) |
           ((uint64_t)packet[*off + 6] << 8) |
           (uint64_t)packet[*off + 7];
    *off += 8;
    return true;
}

/* A VarId on the wire: its base word, then its epoch word, big-endian. */
static bool imported_bridge_read_var_id(const uint8_t *packet, size_t len,
                                        size_t *off, VarId *out) {
    uint64_t base = 0u;
    uint64_t epoch = 0u;
    if (!imported_bridge_read_u64(packet, len, off, &base) ||
        !imported_bridge_read_u64(packet, len, off, &epoch))
        return false;
    *out = (VarId){base, {epoch}};
    return true;
}

static Atom *imported_bridge_parse_token_bytes(Arena *a,
                                               const uint8_t *bytes,
                                               uint32_t len,
                                               bool exact_len_reliable,
                                               bool *ok) {
    if (!ok || !*ok) {
        if (ok)
            *ok = false;
        return NULL;
    }
    char *tok = arena_alloc(a, (size_t)len + 1);
    memcpy(tok, bytes, len);
    tok[len] = '\0';

    /* Raw bridge expr bytes encode token lengths in 6 bits. Once a token hits
       63 bytes, CeTTa cannot distinguish "exactly 63 bytes" from "truncated
       longer token", so the imported fast path must refuse it and fall back.
       Wide packet atoms carry an explicit u32 length and can accept the token. */
    if (!exact_len_reliable && len == 63) {
        *ok = false;
        return NULL;
    }

    if (len > 0 && (tok[0] == '"' || tok[len - 1] == '"')) {
        size_t pos = 0;
        Atom *parsed = parse_sexpr(a, tok, &pos);
        if (parsed && pos == len &&
            parsed->kind == ATOM_GROUNDED &&
            parsed->ground.gkind == GV_STRING)
            return parsed;
        *ok = false;
        return NULL;
    }

    if (strcmp(tok, "True") == 0)  return atom_bool(a, true);
    if (strcmp(tok, "False") == 0) return atom_bool(a, false);
    if (strcmp(tok, "PI") == 0)    return atom_float(a, 3.14159265358979323846);
    if (strcmp(tok, "EXP") == 0)   return atom_float(a, 2.71828182845904523536);

    Atom *integer = imported_bridge_parse_integer_token_atom(a, tok);
    if (integer)
        return integer;

    if (strchr(tok, '/')) {
        Atom *rational = imported_bridge_parse_rational_token_atom(a, tok);
        if (rational)
            return rational;
    }

    if (strpbrk(tok, ".eE")) {
        char *fendp = NULL;
        /* Past the float range: the nearest float, as the parser reads it. */
        double fval = strtod(tok, &fendp);
        if (*fendp == '\0')
            return atom_float(a, fval);
    }

    return atom_symbol_id(a, symbol_intern_cstr(g_symbols, tok));
}

static Atom *imported_bridge_parse_value_raw_query_only_v2_rec(
    Arena *a,
    const uint8_t *expr,
    size_t len,
    size_t *off,
    bool *ok
) {
    if (!expr || !off || !ok || !*ok || *off >= len) {
        if (ok) *ok = false;
        return NULL;
    }

    uint8_t tag = expr[*off];
    if (tag == IMPORTED_MORK_TAG_NEWVAR ||
        (tag & IMPORTED_MORK_TAG_VARREF_MASK) == IMPORTED_MORK_TAG_VARREF_PREFIX) {
        *ok = false;
        (*off)++;
        return NULL;
    }

    if ((tag & IMPORTED_MORK_TAG_VARREF_MASK) == IMPORTED_MORK_TAG_SYMBOL_PREFIX) {
        uint32_t sym_len = (uint32_t)(tag & 0x3Fu);
        if (sym_len == 0 || *off + 1u + sym_len > len) {
            *ok = false;
            return NULL;
        }
        Atom *atom = imported_bridge_parse_token_bytes(
            a, expr + *off + 1u, sym_len, false, ok);
        if (!*ok)
            return NULL;
        *off += 1u + sym_len;
        return atom;
    }

    uint32_t arity = (uint32_t)(tag & 0x3Fu);
    (*off)++;
    Atom **elems = arity ? arena_alloc(a, sizeof(Atom *) * arity) : NULL;
    for (uint32_t i = 0; i < arity; i++) {
        elems[i] = imported_bridge_parse_value_raw_query_only_v2_rec(
            a, expr, len, off, ok);
        if (!*ok)
            return NULL;
    }
    return atom_expr(a, elems, arity);
}

static Atom *imported_bridge_parse_value_wide_query_only_v2_rec(
    Arena *a,
    const uint8_t *expr,
    size_t len,
    size_t *off,
    bool *ok
) {
    if (!expr || !off || !ok || !*ok || *off >= len) {
        if (ok) *ok = false;
        return NULL;
    }

    uint8_t tag = expr[(*off)++];
    switch (tag) {
    case IMPORTED_MORK_WIDE_TAG_NEWVAR:
        *ok = false;
        return NULL;
    case IMPORTED_MORK_WIDE_TAG_VARREF:
        if (*off >= len) {
            *ok = false;
            return NULL;
        }
        (*off)++;
        *ok = false;
        return NULL;
    case IMPORTED_MORK_WIDE_TAG_SYMBOL: {
        uint32_t sym_len = 0;
        if (!imported_bridge_read_u32(expr, len, off, &sym_len) ||
            sym_len == 0 || *off + sym_len > len) {
            *ok = false;
            return NULL;
        }
        Atom *atom = imported_bridge_parse_token_bytes(
            a, expr + *off, sym_len, true, ok);
        if (!*ok)
            return NULL;
        *off += sym_len;
        return atom;
    }
    case IMPORTED_MORK_WIDE_TAG_ARITY: {
        uint32_t arity = 0;
        if (!imported_bridge_read_u32(expr, len, off, &arity)) {
            *ok = false;
            return NULL;
        }
        Atom **elems = arity ? arena_alloc(a, sizeof(Atom *) * arity) : NULL;
        for (uint32_t i = 0; i < arity; i++) {
            elems[i] = imported_bridge_parse_value_wide_query_only_v2_rec(
                a, expr, len, off, ok);
            if (!*ok)
                return NULL;
        }
        return atom_expr(a, elems, arity);
    }
    default:
        *ok = false;
        return NULL;
    }
}

static void imported_bridge_value_varmap_init(ImportedBridgeValueVarMap *map) {
    CETTA_FRAME_IDENTITY_SCOPE(frame_identity_scope);
    if (!map)
        return;
    map->items = NULL;
    map->len = 0;
    map->cap = 0;
    map->spelling_nonce =
        cetta_frame_identity_scope_fresh(&frame_identity_scope).word;
}

static void imported_bridge_value_varmap_free(ImportedBridgeValueVarMap *map) {
    if (!map)
        return;
    free(map->items);
    map->items = NULL;
    map->len = 0;
    map->cap = 0;
}

static ImportedBridgeValueVar *
imported_bridge_value_varmap_get_or_add(ImportedBridgeValueVarMap *map,
                                        uint8_t value_env,
                                        uint8_t value_index) {
    if (!map)
        return NULL;
    for (uint32_t i = 0; i < map->len; i++) {
        if (map->items[i].value_env == value_env &&
            map->items[i].value_index == value_index)
            return &map->items[i];
    }
    if (map->len >= map->cap) {
        map->cap = map->cap ? map->cap * 2 : 8;
        map->items = cetta_realloc(map->items,
                                   sizeof(ImportedBridgeValueVar) * map->cap);
    }
    char name[64];
    snprintf(name, sizeof(name), "$__mork_b%u_%u#%" PRIu64, (unsigned)value_env,
             (unsigned)value_index, map->spelling_nonce);
    map->items[map->len] = (ImportedBridgeValueVar){
        .value_env = value_env,
        .value_index = value_index,
        .var_id = fresh_var_id(),
        .spelling = symbol_intern_cstr(g_symbols, name),
    };
    return &map->items[map->len++];
}

static Atom *imported_bridge_parse_value_raw_multi_ref_v3_rec(
    Arena *a,
    const uint8_t *expr,
    size_t len,
    size_t *off,
    uint8_t value_env,
    ImportedBridgeValueVarMap *vars,
    uint8_t *introduced_vars,
    bool *ok
) {
    if (!expr || !off || !ok || !*ok || *off >= len) {
        if (ok) *ok = false;
        return NULL;
    }

    uint8_t tag = expr[*off];
    if (tag == IMPORTED_MORK_TAG_NEWVAR) {
        ImportedBridgeValueVar *slot = imported_bridge_value_varmap_get_or_add(
            vars, value_env, *introduced_vars);
        (*introduced_vars)++;
        (*off)++;
        if (!slot) {
            *ok = false;
            return NULL;
        }
        return atom_var_with_spelling(a, slot->spelling, slot->var_id);
    }
    if ((tag & IMPORTED_MORK_TAG_VARREF_MASK) == IMPORTED_MORK_TAG_VARREF_PREFIX) {
        ImportedBridgeValueVar *slot = imported_bridge_value_varmap_get_or_add(
            vars, value_env, (uint8_t)(tag & 0x3Fu));
        (*off)++;
        if (!slot) {
            *ok = false;
            return NULL;
        }
        return atom_var_with_spelling(a, slot->spelling, slot->var_id);
    }

    if ((tag & IMPORTED_MORK_TAG_VARREF_MASK) == IMPORTED_MORK_TAG_SYMBOL_PREFIX) {
        uint32_t sym_len = (uint32_t)(tag & 0x3Fu);
        if (sym_len == 0 || *off + 1u + sym_len > len) {
            *ok = false;
            return NULL;
        }
        Atom *atom = imported_bridge_parse_token_bytes(
            a, expr + *off + 1u, sym_len, false, ok);
        if (!*ok)
            return NULL;
        *off += 1u + sym_len;
        return atom;
    }

    uint32_t arity = (uint32_t)(tag & 0x3Fu);
    (*off)++;
    Atom **elems = arity ? arena_alloc(a, sizeof(Atom *) * arity) : NULL;
    for (uint32_t i = 0; i < arity; i++) {
        elems[i] = imported_bridge_parse_value_raw_multi_ref_v3_rec(
            a, expr, len, off, value_env, vars, introduced_vars, ok);
        if (!*ok)
            return NULL;
    }
    return atom_expr(a, elems, arity);
}

static Atom *imported_bridge_parse_value_wide_multi_ref_v3_rec(
    Arena *a,
    const uint8_t *expr,
    size_t len,
    size_t *off,
    uint8_t value_env,
    ImportedBridgeValueVarMap *vars,
    uint8_t *introduced_vars,
    bool *ok
) {
    if (!expr || !off || !ok || !*ok || *off >= len) {
        if (ok) *ok = false;
        return NULL;
    }

    uint8_t tag = expr[(*off)++];
    switch (tag) {
    case IMPORTED_MORK_WIDE_TAG_NEWVAR: {
        ImportedBridgeValueVar *slot = imported_bridge_value_varmap_get_or_add(
            vars, value_env, *introduced_vars);
        (*introduced_vars)++;
        if (!slot) {
            *ok = false;
            return NULL;
        }
        return atom_var_with_spelling(a, slot->spelling, slot->var_id);
    }
    case IMPORTED_MORK_WIDE_TAG_VARREF: {
        if (*off >= len) {
            *ok = false;
            return NULL;
        }
        ImportedBridgeValueVar *slot = imported_bridge_value_varmap_get_or_add(
            vars, value_env, expr[(*off)++]);
        if (!slot) {
            *ok = false;
            return NULL;
        }
        return atom_var_with_spelling(a, slot->spelling, slot->var_id);
    }
    case IMPORTED_MORK_WIDE_TAG_SYMBOL: {
        uint32_t sym_len = 0;
        if (!imported_bridge_read_u32(expr, len, off, &sym_len) ||
            sym_len == 0 || *off + sym_len > len) {
            *ok = false;
            return NULL;
        }
        Atom *atom = imported_bridge_parse_token_bytes(
            a, expr + *off, sym_len, true, ok);
        if (!*ok)
            return NULL;
        *off += sym_len;
        return atom;
    }
    case IMPORTED_MORK_WIDE_TAG_ARITY: {
        uint32_t arity = 0;
        if (!imported_bridge_read_u32(expr, len, off, &arity)) {
            *ok = false;
            return NULL;
        }
        Atom **elems = arity ? arena_alloc(a, sizeof(Atom *) * arity) : NULL;
        for (uint32_t i = 0; i < arity; i++) {
            elems[i] = imported_bridge_parse_value_wide_multi_ref_v3_rec(
                a, expr, len, off, value_env, vars, introduced_vars, ok);
            if (!*ok)
                return NULL;
        }
        return atom_expr(a, elems, arity);
    }
    default:
        *ok = false;
        return NULL;
    }
}

/* Query-only v2 currently omits ExprEnv.v for query-env subexpressions, so CeTTa
   only consumes raw values that are structurally ground. Anything with vars
   falls back to CeTTa-native rematch for semantic safety. value_env is treated
   as provenance only here: multi-factor bridge packets may legitimately source
   a ground value from factor env 2, 3, ... without changing the decoded atom. */
static Atom *imported_bridge_parse_value_raw_query_only_v2(
    Arena *a,
    const uint8_t *expr,
    uint32_t expr_len,
    uint8_t value_env,
    uint8_t value_flags,
    bool wide_tokens,
    bool *ok
) {
    if (!ok || !*ok || !expr || expr_len == 0) {
        if (ok) *ok = false;
        return NULL;
    }
    if (!(value_flags & 0x01u)) {
        *ok = false;
        return NULL;
    }
    (void)value_env;

    size_t off = 0;
    Atom *value = wide_tokens
        ? imported_bridge_parse_value_wide_query_only_v2_rec(
              a, expr, expr_len, &off, ok)
        : imported_bridge_parse_value_raw_query_only_v2_rec(
              a, expr, expr_len, &off, ok);
    if (!*ok || off != expr_len) {
        *ok = false;
        return NULL;
    }
    return value;
}

static Atom *imported_bridge_parse_value_raw_multi_ref_v3(
    Arena *a,
    const uint8_t *expr,
    uint32_t expr_len,
    uint8_t value_env,
    uint8_t value_flags,
    bool wide_tokens,
    ImportedBridgeValueVarMap *vars,
    bool *ok
) {
    size_t off = 0;
    uint8_t introduced_vars = 0;
    if (!ok || !*ok || !expr || expr_len == 0 || !vars) {
        if (ok) *ok = false;
        return NULL;
    }
    (void)value_flags;
    Atom *value = wide_tokens
        ? imported_bridge_parse_value_wide_multi_ref_v3_rec(
              a, expr, expr_len, &off, value_env, vars, &introduced_vars, ok)
        : imported_bridge_parse_value_raw_multi_ref_v3_rec(
              a, expr, expr_len, &off, value_env, vars, &introduced_vars, ok);
    if (!*ok || off != expr_len) {
        *ok = false;
        return NULL;
    }
    return value;
}

static char *imported_bridge_build_conjunction_text(Arena *a, Atom **patterns,
                                                    CettaExprLen npatterns) {
    if (npatterns == 0)
        return NULL;
    char **parts = arena_alloc(a, sizeof(char *) * npatterns);
    size_t total = 3;
    for (CettaExprIndex i = 0; i < npatterns; i++) {
        parts[i] = atom_to_parseable_string(a, patterns[i]);
        total += 1 + strlen(parts[i]);
    }
    char *buf = arena_alloc(a, total + 1);
    size_t off = 0;
    buf[off++] = '(';
    buf[off++] = ',';
    for (CettaExprIndex i = 0; i < npatterns; i++) {
        size_t len = strlen(parts[i]);
        buf[off++] = ' ';
        memcpy(buf + off, parts[i], len);
        off += len;
    }
    buf[off++] = ')';
    buf[off] = '\0';
    return buf;
}

static ImportedCorefRef *imported_find_query_ref(ImportedCorefState *refs,
                                                 VarId var_id) {
    for (uint32_t i = 0; i < refs->nquery; i++)
        if (var_id_eq(refs->query[i].var_id, var_id))
            return &refs->query[i];
    return NULL;
}

static ImportedCorefRef *imported_find_indexed_ref(ImportedCorefState *refs,
                                                   VarId var_id) {
    for (uint32_t i = 0; i < refs->nindexed; i++)
        if (var_id_eq(refs->indexed[i].var_id, var_id))
            return &refs->indexed[i];
    return NULL;
}

static ImportedCorefRef *imported_find_indexed_value(ImportedCorefState *refs,
                                                     VarId var_id) {
    for (uint32_t i = 0; i < refs->nindexed_value; i++)
        if (var_id_eq(refs->indexed_value[i].var_id, var_id))
            return &refs->indexed_value[i];
    return NULL;
}

static ImportedCorefVerdict imported_add_query_ref(ImportedCorefState *refs,
                                                   VarId var_id,
                                                   SymbolId spelling,
                                                   CettaIndex idx,
                                                   CettaIndex span,
                                                   Atom *origin) {
    if (refs->nquery >= IMPORTED_COREF_LIMIT)
        return IMPORTED_COREF_NEEDS_FALLBACK;
    refs->query[refs->nquery++] = (ImportedCorefRef){
        .var_id = var_id, .spelling = spelling, .idx = idx, .span = span,
        .origin = origin,
    };
    return IMPORTED_COREF_EXACT;
}

static ImportedCorefVerdict imported_add_indexed_ref(ImportedCorefState *refs,
                                                     VarId var_id,
                                                     SymbolId spelling,
                                                     CettaIndex idx,
                                                     CettaIndex span,
                                                     Atom *origin) {
    if (refs->nindexed >= IMPORTED_COREF_LIMIT)
        return IMPORTED_COREF_NEEDS_FALLBACK;
    refs->indexed[refs->nindexed++] = (ImportedCorefRef){
        .var_id = var_id, .spelling = spelling, .idx = idx, .span = span,
        .origin = origin,
    };
    return IMPORTED_COREF_EXACT;
}

static ImportedCorefVerdict imported_add_indexed_value(ImportedCorefState *refs,
                                                       VarId var_id,
                                                       SymbolId spelling,
                                                       CettaIndex idx,
                                                       CettaIndex span,
                                                       Atom *origin) {
    ImportedCorefRef *existing = imported_find_indexed_value(refs, var_id);
    if (existing) {
        existing->idx = idx;
        existing->span = span;
        existing->origin = origin;
        return IMPORTED_COREF_EXACT;
    }
    if (refs->nindexed_value >= IMPORTED_COREF_LIMIT)
        return IMPORTED_COREF_NEEDS_FALLBACK;
    refs->indexed_value[refs->nindexed_value++] = (ImportedCorefRef){
        .var_id = var_id, .spelling = spelling, .idx = idx, .span = span,
        .origin = origin,
    };
    return IMPORTED_COREF_EXACT;
}

static bool imported_subtree_contains_var(const ImportedFlatToken *tokens,
                                          CettaIndex idx,
                                          VarId var_id) {
    CettaIndex end = idx + tokens[idx].span;
    for (CettaIndex i = idx; i < end; i++) {
        if (tokens[i].kind == IMPORTED_FLAT_VAR &&
            var_id_eq(tokens[i].var_id, var_id))
            return true;
    }
    return false;
}

static ImportedCorefVerdict imported_bind_indexed_value(ImportedCorefState *refs,
                                                        const ImportedFlatToken *tokens,
                                                        CettaIndex var_idx,
                                                        CettaIndex value_idx) {
    const ImportedFlatToken *vt = &tokens[var_idx];
    const ImportedFlatToken *val = &tokens[value_idx];
    ImportedCorefRef *existing = imported_find_indexed_value(refs, vt->var_id);
    if (existing) {
        if (imported_flat_equal(tokens, existing->idx, tokens, value_idx))
            return IMPORTED_COREF_EXACT;
        return IMPORTED_COREF_NEEDS_FALLBACK;
    }
    if (val->kind == IMPORTED_FLAT_VAR) {
        ImportedCorefRef *other = imported_find_indexed_value(refs, val->var_id);
        if (other)
            return imported_bind_indexed_value(refs, tokens, var_idx, other->idx);
    }
    if (imported_subtree_contains_var(tokens, value_idx, vt->var_id))
        return IMPORTED_COREF_NEEDS_FALLBACK;
    return imported_add_indexed_value(refs, vt->var_id, vt->sym_id,
                                      value_idx, val->span, vt->origin);
}

static bool imported_materialize_bindings(const ImportedCorefState *refs,
                                          const ImportedFlatToken *qtokens,
                                          const ImportedFlatToken *ctokens,
                                          const TermUniverse *candidate_universe,
                                          CettaFrameIdentity epoch, Arena *a,
                                          Bindings *out) {
    bindings_init(out);
    for (uint32_t i = 0; i < refs->nquery; i++) {
        Atom *val = imported_token_copy_epoch(
            a, &ctokens[refs->query[i].idx], candidate_universe, epoch);
        Atom *var = refs->query[i].origin;
        bool added = var && var->kind == ATOM_VAR
            ? bindings_add_var(out, var, val)
            : bindings_add_id(out, refs->query[i].var_id,
                              refs->query[i].spelling, val);
        if (!added) {
            bindings_free(out);
            return false;
        }
    }
    for (uint32_t i = 0; i < refs->nindexed; i++) {
        Atom *var = atom_var_like(
            a, refs->indexed[i].origin,
            var_epoch_id(refs->indexed[i].var_id, epoch));
        bool added = var
            ? bindings_add_var(
                  out, var, qtokens[refs->indexed[i].idx].origin)
            : bindings_add_id(
                  out, var_epoch_id(refs->indexed[i].var_id, epoch),
                  refs->indexed[i].spelling,
                  qtokens[refs->indexed[i].idx].origin);
        if (!added) {
            bindings_free(out);
            return false;
        }
    }
    for (uint32_t i = 0; i < refs->nindexed_value; i++) {
        Atom *val = imported_token_copy_epoch(
            a, &ctokens[refs->indexed_value[i].idx], candidate_universe, epoch);
        Atom *var = atom_var_like(
            a, refs->indexed_value[i].origin,
            var_epoch_id(refs->indexed_value[i].var_id, epoch));
        bool added = var
            ? bindings_add_var(out, var, val)
            : bindings_add_id(
                  out,
                  var_epoch_id(refs->indexed_value[i].var_id, epoch),
                  refs->indexed_value[i].spelling, val);
        if (!added) {
            bindings_free(out);
            return false;
        }
    }
    return true;
}

/* An indexed atom holds no frame: a match names the atom's variables in a
 * frame of its own (imported_collect_bucket). */
static void imported_bucket_push_builder(ImportedBridgeState *st,
                                         ImportedFlatBucket *bucket,
                                         ImportedFlatBuilder *builder,
                                         CettaIndex atom_idx, bool open) {
    if (!bucket || !builder)
        return;
    if (bucket->len >= bucket->cap) {
        bucket->cap = bucket->cap ? bucket->cap * 2 : 8;
        bucket->entries = cetta_realloc(bucket->entries,
                                        sizeof(ImportedFlatEntry) * bucket->cap);
    }
    bucket->entries[bucket->len].atom_idx = atom_idx;
    bucket->entries[bucket->len].open = open;
    bucket->entries[bucket->len].tokens = builder->items;
    bucket->entries[bucket->len].len = builder->len;
    bucket->len++;
    st->flat_has_entries = true;
}

static void imported_bucket_add_entry(ImportedBridgeState *st,
                                      ImportedFlatBucket *bucket, Atom *atom,
                                      CettaIndex atom_idx) {
    ImportedFlatBuilder b = {0};
    imported_flatten_atom(&b, atom);
    imported_bucket_push_builder(st, bucket, &b, atom_idx, atom_has_vars(atom));
}

static ImportedFlatBucket *imported_bucket_for_atom(ImportedBridgeState *st, Atom *atom) {
    SymbolId head = atom_head_sym(atom);
    return head != SYMBOL_ID_NONE ? imported_headed_bucket(st, head) : &st->wildcard;
}

static ImportedFlatBucket *imported_bucket_for_atom_id(ImportedBridgeState *st,
                                                       const TermUniverse *universe,
                                                       AtomId atom_id) {
    SymbolId head = tu_head_sym(universe, atom_id);
    return head != SYMBOL_ID_NONE ? imported_headed_bucket(st, head) : &st->wildcard;
}

static void imported_rebuild_flat(Space *s) {
    ImportedBridgeState *st = backend_bridge_state(s);
    CettaIndex source_len = 0;
    bool source_from_projection = false;
    if (!st)
        return;
    imported_projection_clear(st);
    imported_flat_state_clear(st);
    if (st->bridge_active && st->bridge_space &&
        imported_storage_ensure_projection(s)) {
        source_len = st->projected_len;
        source_from_projection = true;
    } else {
        source_len = s->native.len;
    }
    for (CettaIndex i = 0; i < source_len; i++) {
        AtomId atom_id = source_from_projection
                             ? imported_projected_atom_id_at(st, i)
                             : shadow_storage_get_atom_id_at(s, i);
        if (s->native.universe && tu_hdr(s->native.universe, atom_id)) {
            ImportedFlatBuilder b = {0};
            if (imported_flatten_atom_id(&b, s->native.universe, atom_id)) {
                ImportedFlatBucket *bucket =
                    imported_bucket_for_atom_id(st, s->native.universe, atom_id);
                imported_bucket_push_builder(
                    st, bucket, &b, i, tu_has_vars(s->native.universe, atom_id));
                continue;
            }
            free(b.items);
        }
        Atom *atom = source_from_projection
            ? term_universe_get_atom(s->native.universe, atom_id)
            : shadow_storage_get_at(s, i);
        ImportedFlatBucket *bucket = imported_bucket_for_atom(st, atom);
        imported_bucket_add_entry(st, bucket, atom, i);
    }
    if (source_from_projection && !imported_shadow_refresh_from_projection(s)) {
        imported_flat_state_clear(st);
        st->built = false;
        st->dirty = true;
        return;
    }
    st->bridge_active = false;
    if (s->match_backend.kind == SPACE_ENGINE_MORK) {
        s->match_backend.mork.attached_compiled = false;
        s->match_backend.mork.attached_count = 0;
    }
    st->built = true;
    st->dirty = false;
}

static bool pathmap_local_ensure_bridge_space(PathmapLocalState *st) {
    if (st->bridge.bridge_space)
        return true;
    st->bridge.bridge_space = cetta_mork_bridge_space_new_pathmap();
    return st->bridge.bridge_space != NULL;
}

static bool mork_imported_ensure_bridge_space(MorkImportedState *st) {
    if (st->bridge.bridge_space)
        return true;
    st->bridge.bridge_space = cetta_mork_bridge_space_new();
    return st->bridge.bridge_space != NULL;
}

/* Use the writer's classification to exclude patterns that can see a
 * skipped declaration. Skipped open occurrences can meet any pattern. */
static bool pathmap_mirror_covers_patterns(Space *s, Atom *const *patterns,
                                          CettaExprLen npatterns) {
    for (CettaExprLen i = 0; i < npatterns; i++) {
        if (space_atom_id_requires_authored_order(
                s, CETTA_ATOM_ID_NONE, patterns[i], NULL))
            return false;
    }
    return true;
}

static bool backend_rebuild_bridge(Space *s) {
    space_settle_marks(s);
    ImportedBridgeState *st = backend_bridge_state(s);
    if (!s->native.universe)
        return false;
    if (!st)
        return false;
    if (s->match_backend.kind == SPACE_ENGINE_PATHMAP) {
        if (st->bridge_unavailable)
            return false;
        if (!pathmap_local_ensure_bridge_space(&s->match_backend.pathmap))
            return false;
    } else if (s->match_backend.kind == SPACE_ENGINE_MORK) {
        if (!mork_imported_ensure_bridge_space(&s->match_backend.mork))
            return false;
    } else {
        return false;
    }
    if (!cetta_mork_bridge_space_clear((CettaMorkSpaceHandle *)st->bridge_space))
        return false;

    imported_projection_clear(st);
    bool omitted_open_occurrences = false;
    for (CettaIndex i = 0; i < s->native.len; i++) {
        Arena scratch;
        AtomId atom_id = shadow_storage_get_atom_id_at(s, i);
        bool open;
        if (s->match_backend.kind == SPACE_ENGINE_PATHMAP &&
            st->preserve_logical_order &&
            space_atom_id_requires_authored_order(s, atom_id, NULL, &open)) {
            omitted_open_occurrences |= open;
            continue;
        }
        arena_init(&scratch);
        bool ok = imported_bridge_add_atom_structural(
            &scratch, (CettaMorkSpaceHandle *)st->bridge_space, s->native.universe,
            atom_id, NULL);
        arena_free(&scratch);
        if (!ok) {
            cetta_mork_bridge_space_clear((CettaMorkSpaceHandle *)st->bridge_space);
            imported_mark_bridge_untrusted(s);
            return false;
        }
    }

    imported_flat_state_clear(st);
    st->bridge_active = true;
    st->bridge_unavailable = false;
    if (s->match_backend.kind == SPACE_ENGINE_MORK) {
        s->match_backend.mork.attached_compiled = false;
        s->match_backend.mork.attached_count = 0;
    }
    st->built = true;
    st->dirty = false;
    st->native_shadow_synced = true;
    st->omitted_open_occurrences = omitted_open_occurrences;
    return true;
}

static void imported_rebuild(Space *s) {
    if (backend_uses_bridge_adapter(s) && backend_rebuild_bridge(s))
        return;
    imported_rebuild_flat(s);
}

static void imported_ensure_built_flat(Space *s) {
    ImportedBridgeState *st = backend_bridge_state(s);
    if (!st)
        return;
    if (!st->built || st->dirty || st->bridge_active ||
        (backend_uses_bridge_adapter(s) && s->match_backend.mork.attached_compiled))
        imported_rebuild_flat(s);
}

static bool imported_projection_capture_from_bridge(Space *s,
                                                    ImportedBridgeState *st) {
    Arena scratch;
    ImportedBridgeExprMemo memo;
    bool ok;
    uint8_t *snapshot = NULL;
    uint8_t snapshot_bits = 0;
    AtomId *snapshot_ids = NULL;
    uint8_t *packet = NULL;
    size_t packet_len = 0;
    uint64_t packet_atoms = 0;
    CettaCount atom_count = 0;

    if (!s || !st || !st->bridge_space || !s->native.universe)
        return false;

    arena_init(&scratch);
    imported_bridge_expr_memo_init(&memo);
    if (s->match_backend.kind == SPACE_ENGINE_PATHMAP) {
        ok = cetta_mork_bridge_space_dump_contextual_exact_atoms(
            (CettaMorkSpaceHandle *)st->bridge_space, &packet, &packet_len, &packet_atoms);
        if (ok) {
            ok = imported_bridge_decode_contextual_exact_atoms(
                s->native.universe, &scratch, &memo, packet, packet_len,
                &snapshot_ids, &atom_count);
            if (ok) {
                ok = imported_projected_pack_atom_ids(
                    s->native.universe, snapshot_ids, atom_count, &snapshot,
                    &snapshot_bits);
                free(snapshot_ids);
                snapshot_ids = NULL;
            }
        }
        cetta_mork_bridge_bytes_free(packet, packet_len);

        if (!ok) {
            space_match_backend_clear_error();
            ok = imported_bridge_decode_expr_atoms_from_cursor(
                s->native.universe, &scratch, &memo,
                (CettaMorkSpaceHandle *)st->bridge_space,
                &snapshot_ids, &atom_count);
            if (!ok) {
                space_match_backend_clear_error();
                ok = imported_bridge_decode_expr_atoms_from_dump(
                    s->native.universe, &scratch, &memo,
                    (CettaMorkSpaceHandle *)st->bridge_space,
                    &snapshot_ids, &atom_count);
            }
            if (ok) {
                ok = imported_projected_pack_atom_ids(
                    s->native.universe, snapshot_ids, atom_count, &snapshot,
                    &snapshot_bits);
                free(snapshot_ids);
                snapshot_ids = NULL;
            }
        }
    } else {
        Space staged;
        space_init_inner(&staged, s->native.universe);
        ok = imported_materialize_bridge_space(
            &staged, &scratch, (CettaMorkSpaceHandle *)st->bridge_space, NULL);
        if (ok)
            ok = imported_projected_pack_space_atom_ids(
                &staged, &snapshot, &snapshot_bits);
        atom_count = space_length64(&staged);
        space_free(&staged);
    }
    imported_bridge_expr_memo_free(&memo);
    if (!ok) {
        free(snapshot_ids);
        free(snapshot);
        arena_free(&scratch);
        return false;
    }
    imported_projection_clear(st);
    st->projected_atom_ids = snapshot;
    st->projected_len = atom_count;
    st->projected_atom_id_width_bits = snapshot_bits;
    st->projection_valid = true;
    if (s->match_backend.kind == SPACE_ENGINE_PATHMAP) {
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PATHMAP_PROJECTION_CAPTURE);
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_PATHMAP_PROJECTION_ATOMS,
                                atom_count);
    }

    arena_free(&scratch);
    return true;
}

static bool imported_storage_ensure_projection(Space *s) {
    ImportedBridgeState *st = backend_bridge_state(s);
    MorkImportedState *mst = mork_imported_state(s);

    if (!st)
        return false;
    if (st->projection_valid)
        return true;

    if (s->match_backend.kind == SPACE_ENGINE_PATHMAP) {
        if (st->bridge_unavailable)
            return false;
        if ((!st->bridge_active || !st->bridge_space) &&
            !backend_rebuild_bridge(s))
            return false;
    } else if (s->match_backend.kind == SPACE_ENGINE_MORK) {
        if (!(mst && mst->attached_compiled) &&
            (!st->bridge_active || !st->bridge_space) &&
            !backend_rebuild_bridge(s))
            return false;
    } else {
        return false;
    }

    if (!st->bridge_space)
        return false;
    return imported_projection_capture_from_bridge(s, st);
}

static bool imported_shadow_refresh_from_projection(Space *s) {
    ImportedBridgeState *st = backend_bridge_state(s);
    uint8_t *next_ids = NULL;
    uint8_t next_bits = 0;

    if (!s || !st)
        return false;
    if (st->native_shadow_synced)
        return true;
    if (!imported_storage_ensure_projection(s))
        return false;
    next_bits = (uint8_t)term_universe_store_format_atom_id_width_bits(
        term_universe_store_format(s->native.universe));
    if (st->projected_len > 0) {
        size_t width = cetta_atom_id_storage_width_bytes_from_bits(next_bits);
        if (width == 0 || (size_t)st->projected_len > SIZE_MAX / width)
            return false;
        next_ids = cetta_malloc(width * (size_t)st->projected_len);
        if (!next_ids)
            return false;
        for (CettaIndex i = 0; i < st->projected_len; i++) {
            if (!cetta_atom_id_storage_store_bits(
                    next_ids + ((size_t)i * width), next_bits,
                    imported_projected_atom_id_at(st, i))) {
                free(next_ids);
                return false;
            }
        }
    }
    /* Projection can enumerate the same remaining occurrences in a new
     * order. Index positions belong to the replaced native view; the type
     * evidence beside the copies stays with their terms. */
    native_note_remove(s);
    struct SpaceDecorations *evidence = space_decorations_take(s);
    space_occurrences_release(s);
    free(s->native.atom_ids);
    s->native.atom_ids = next_ids;
    s->native.atom_id_width_bits = next_bits;
    s->native.start = 0;
    s->native.len = st->projected_len;
    s->native.cap = st->projected_len;
    space_occurrences_hold(s);
    space_decorations_restore(s, evidence);
    space_mark_derived_state_dirty(s);
    st->native_shadow_synced = true;
    if (s->match_backend.kind == SPACE_ENGINE_PATHMAP) {
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PATHMAP_SHADOW_REFRESH);
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_PATHMAP_SHADOW_REFRESH_ATOMS,
                                st->projected_len);
    }
    return true;
}

bool space_match_backend_step(Space *s, Arena *persistent_arena,
                              uint64_t steps, uint64_t *out_performed) {
    MorkImportedState *mst;
    ImportedBridgeState *st;
    Space *fresh = NULL;
    uint8_t *packet = NULL;
    size_t packet_len = 0;
    uint64_t packet_atoms = 0;
    uint64_t performed = 0;
    bool ok = false;

    if (out_performed)
        *out_performed = 0;
    if (!s || !space_engine_supports_exec(s->match_backend.kind))
        return false;
    if (space_is_ordered(s))
        return false;
    if (steps == 0) {
        if (out_performed)
            *out_performed = 0;
        return true;
    }
    if (!space_match_backend_materialize_native_storage(s, persistent_arena))
        return false;

    mst = mork_imported_state(s);
    st = mst ? &mst->bridge : NULL;
    if (!st)
        return false;
    if (!st->bridge_active && !backend_rebuild_bridge(s))
        return false;
    if (!st->bridge_active || !st->bridge_space)
        return false;
    if (!cetta_mork_bridge_space_step((CettaMorkSpaceHandle *)st->bridge_space,
                                      steps, &performed)) {
        imported_mark_bridge_untrusted(s);
        return false;
    }
    if (performed == 0)
        return true;
    fresh = cetta_malloc(sizeof(Space));
    space_init_inner(fresh, s ? s->native.universe : NULL);
    fresh->kind = s->kind;
    space_set_strict(fresh, s->strict);
    if (!space_match_backend_try_set(fresh, s->match_backend.kind)) {
        imported_mark_bridge_untrusted(s);
        goto done;
    }
    ok = imported_materialize_bridge_space(
        fresh,
        persistent_arena,
        (CettaMorkSpaceHandle *)st->bridge_space,
        NULL);
    if (!ok) {
        imported_mark_bridge_untrusted(s);
        goto done;
    }

    if (!space_replace_contents(s, fresh)) {
        imported_mark_bridge_untrusted(s);
        ok = false;
        goto done;
    }
    if (out_performed)
        *out_performed = performed;
    ok = true;

done:
    if (fresh) {
        space_free(fresh);
        free(fresh);
    }
    (void)packet;
    (void)packet_len;
    (void)packet_atoms;
    return ok;
}

bool space_match_backend_load_sexpr_chunk(Space *s, Arena *persistent_arena,
                                          const uint8_t *text, size_t len,
                                          uint64_t *out_added) {
    MorkImportedState *mst;
    ImportedBridgeState *st;
    Space *fresh = NULL;
    uint8_t *packet = NULL;
    size_t packet_len = 0;
    uint64_t packet_atoms = 0;
    uint64_t added = 0;
    bool ok = false;

    if (out_added)
        *out_added = 0;
    if (!s || !space_engine_uses_pathmap(s->match_backend.kind))
        return false;
    if (space_is_ordered(s))
        return false;
    if (!text && len != 0)
        return false;
    if (len == 0) {
        if (out_added)
            *out_added = 0;
        return true;
    }
    if (s->match_backend.kind == SPACE_ENGINE_PATHMAP) {
        if (pathmap_local_apply_text_chunk_direct(s, text, len, false, out_added))
            return true;
        return imported_parse_text_atoms_into_space(s, persistent_arena, text, len,
                                                    false, out_added);
    }
    if (!space_match_backend_materialize_native_storage(s, persistent_arena))
        return false;

    mst = mork_imported_state(s);
    st = mst ? &mst->bridge : NULL;
    if (!st)
        return false;
    if (!st->bridge_active && !backend_rebuild_bridge(s))
        return false;
    if (!st->bridge_active || !st->bridge_space)
        return false;
    if (!cetta_mork_bridge_space_add_sexpr((CettaMorkSpaceHandle *)st->bridge_space,
                                           text, len, &added)) {
        imported_mark_bridge_untrusted(s);
        return false;
    }
    if (added == 0)
        return true;
    fresh = cetta_malloc(sizeof(Space));
    space_init_inner(fresh, s ? s->native.universe : NULL);
    fresh->kind = s->kind;
    space_set_strict(fresh, s->strict);
    if (!space_match_backend_try_set(fresh, s->match_backend.kind)) {
        imported_mark_bridge_untrusted(s);
        goto done;
    }
    ok = imported_materialize_bridge_space(
        fresh,
        persistent_arena,
        (CettaMorkSpaceHandle *)st->bridge_space,
        NULL);
    if (!ok) {
        imported_mark_bridge_untrusted(s);
        goto done;
    }

    if (!space_replace_contents(s, fresh)) {
        imported_mark_bridge_untrusted(s);
        ok = false;
        goto done;
    }
    if (out_added)
        *out_added = added;
    ok = true;

done:
    if (fresh) {
        space_free(fresh);
        free(fresh);
    }
    (void)packet;
    (void)packet_len;
    (void)packet_atoms;
    return ok;
}

bool space_match_backend_remove_sexpr_chunk(Space *s, Arena *persistent_arena,
                                            const uint8_t *text, size_t len,
                                            uint64_t *out_removed) {
    MorkImportedState *mst;
    ImportedBridgeState *st;
    Space *fresh = NULL;
    uint8_t *packet = NULL;
    size_t packet_len = 0;
    uint64_t packet_atoms = 0;
    uint64_t removed = 0;
    bool ok = false;

    if (out_removed)
        *out_removed = 0;
    if (!s || !space_engine_uses_pathmap(s->match_backend.kind))
        return false;
    if (space_is_ordered(s))
        return false;
    if (!text && len != 0)
        return false;
    if (len == 0) {
        if (out_removed)
            *out_removed = 0;
        return true;
    }
    if (s->match_backend.kind == SPACE_ENGINE_PATHMAP) {
        if (pathmap_local_apply_text_chunk_direct(s, text, len, true, out_removed))
            return true;
        return imported_parse_text_atoms_into_space(s, persistent_arena, text, len,
                                                    true, out_removed);
    }
    if (!space_match_backend_materialize_native_storage(s, persistent_arena))
        return false;

    mst = mork_imported_state(s);
    st = mst ? &mst->bridge : NULL;
    if (!st)
        return false;
    if (!st->bridge_active && !backend_rebuild_bridge(s))
        return false;
    if (!st->bridge_active || !st->bridge_space)
        return false;
    if (!cetta_mork_bridge_space_remove_sexpr((CettaMorkSpaceHandle *)st->bridge_space,
                                              text, len, &removed)) {
        imported_mark_bridge_untrusted(s);
        return false;
    }
    if (removed == 0)
        return true;
    fresh = cetta_malloc(sizeof(Space));
    space_init_inner(fresh, s ? s->native.universe : NULL);
    fresh->kind = s->kind;
    space_set_strict(fresh, s->strict);
    if (!space_match_backend_try_set(fresh, s->match_backend.kind)) {
        imported_mark_bridge_untrusted(s);
        goto done;
    }
    ok = imported_materialize_bridge_space(
        fresh,
        persistent_arena,
        (CettaMorkSpaceHandle *)st->bridge_space,
        NULL);
    if (!ok) {
        imported_mark_bridge_untrusted(s);
        goto done;
    }

    if (!space_replace_contents(s, fresh)) {
        imported_mark_bridge_untrusted(s);
        ok = false;
        goto done;
    }
    if (out_removed)
        *out_removed = removed;
    ok = true;

done:
    if (fresh) {
        space_free(fresh);
        free(fresh);
    }
    (void)packet;
    (void)packet_len;
    (void)packet_atoms;
    return ok;
}

static void imported_ensure_built(Space *s) {
    ImportedBridgeState *st = backend_bridge_state(s);
    if (!st)
        return;
    if (!st->built || st->dirty ||
        (backend_uses_bridge_adapter(s) && s->match_backend.mork.attached_compiled))
        imported_rebuild(s);
}

static ImportedCorefVerdict imported_match_subtree_coref(const ImportedFlatToken *q,
                                                         CettaIndex qi,
                                                         const ImportedFlatToken *c,
                                                         CettaIndex ci,
                                                         ImportedCorefState *refs,
                                                         CettaIndex *qnext,
                                                         CettaIndex *cnext) {
    const ImportedFlatToken *qroot = &q[qi];
    const ImportedFlatToken *croot = &c[ci];
    if (qroot->span == 0 || croot->span == 0 ||
        qi > UINT64_MAX - qroot->span || ci > UINT64_MAX - croot->span)
        return IMPORTED_COREF_FAIL;
    CettaIndex qend = qi + qroot->span;
    CettaIndex cend = ci + croot->span;

    while (qi < qend && ci < cend) {
        const ImportedFlatToken *qt = &q[qi];
        const ImportedFlatToken *ct = &c[ci];
        if (qt->span == 0 || ct->span == 0 ||
            qt->span > qend - qi || ct->span > cend - ci)
            return IMPORTED_COREF_FAIL;

        if (qt->kind == IMPORTED_FLAT_VAR) {
            if (ct->kind == IMPORTED_FLAT_VAR &&
                (imported_find_indexed_ref(refs, ct->var_id) ||
                 imported_find_indexed_value(refs, ct->var_id)))
                return IMPORTED_COREF_NEEDS_FALLBACK;
            ImportedCorefRef *existing =
                imported_find_query_ref(refs, qt->var_id);
            if (existing) {
                if (!imported_flat_equal(c, existing->idx, c, ci)) {
                    ImportedCorefVerdict bind;
                    if (c[existing->idx].kind == IMPORTED_FLAT_VAR)
                        bind = imported_bind_indexed_value(
                            refs, c, existing->idx, ci);
                    else if (ct->kind == IMPORTED_FLAT_VAR)
                        bind = imported_bind_indexed_value(
                            refs, c, ci, existing->idx);
                    else
                        return IMPORTED_COREF_NEEDS_FALLBACK;
                    if (bind != IMPORTED_COREF_EXACT) return bind;
                }
            } else {
                ImportedCorefVerdict add = imported_add_query_ref(
                    refs, qt->var_id, qt->sym_id, ci, ct->span, qt->origin);
                if (add != IMPORTED_COREF_EXACT) return add;
            }
            qi += qt->span;
            ci += ct->span;
            continue;
        }

        if (ct->kind == IMPORTED_FLAT_VAR) {
            ImportedCorefRef *value =
                imported_find_indexed_value(refs, ct->var_id);
            if (value) return IMPORTED_COREF_NEEDS_FALLBACK;
            ImportedCorefRef *existing =
                imported_find_indexed_ref(refs, ct->var_id);
            if (existing) {
                if (!imported_flat_equal(q, existing->idx, q, qi))
                    return IMPORTED_COREF_NEEDS_FALLBACK;
            } else {
                ImportedCorefVerdict add = imported_add_indexed_ref(
                    refs, ct->var_id, ct->sym_id, qi, qt->span, ct->origin);
                if (add != IMPORTED_COREF_EXACT) return add;
            }
            qi += qt->span;
            ci += ct->span;
            continue;
        }

        if (qt->kind != ct->kind) return IMPORTED_COREF_FAIL;
        switch (qt->kind) {
        case IMPORTED_FLAT_SYMBOL:
        case IMPORTED_FLAT_STRING:
        case IMPORTED_FLAT_BIGINT:
        case IMPORTED_FLAT_RATIONAL:
            if (!imported_token_equal(qt, ct)) return IMPORTED_COREF_FAIL;
            break;
        case IMPORTED_FLAT_INT:
            if (qt->ival != ct->ival) return IMPORTED_COREF_FAIL;
            break;
        case IMPORTED_FLAT_FLOAT:
            if (qt->fval != ct->fval) return IMPORTED_COREF_FAIL;
            break;
        case IMPORTED_FLAT_BOOL:
            if (qt->bval != ct->bval) return IMPORTED_COREF_FAIL;
            break;
        case IMPORTED_FLAT_GROUNDED_OTHER:
            if (!ct->origin || !atom_eq_with_resolved_spaces(qt->origin, ct->origin))
                return IMPORTED_COREF_FAIL;
            break;
        case IMPORTED_FLAT_LIST:
            return IMPORTED_COREF_NEEDS_FALLBACK;
        case IMPORTED_FLAT_EXPR:
            if (qt->arity != ct->arity) return IMPORTED_COREF_FAIL;
            break;
        case IMPORTED_FLAT_VAR:
            return IMPORTED_COREF_FAIL;
        }
        qi++;
        ci++;
    }
    if (qi != qend || ci != cend) return IMPORTED_COREF_FAIL;
    *qnext = qi;
    *cnext = ci;
    return IMPORTED_COREF_EXACT;
}

static bool imported_match_subtree_legacy(const ImportedFlatToken *q, CettaIndex qi,
                                          const ImportedFlatToken *c, CettaIndex ci,
                                          const TermUniverse *candidate_universe,
                                          Bindings *b, Arena *a, CettaFrameIdentity epoch,
                                          CettaIndex *qnext, CettaIndex *cnext) {
    const ImportedFlatToken *qroot = &q[qi];
    const ImportedFlatToken *croot = &c[ci];
    if (qroot->span == 0 || croot->span == 0 ||
        qi > UINT64_MAX - qroot->span || ci > UINT64_MAX - croot->span)
        return false;
    CettaIndex qend = qi + qroot->span;
    CettaIndex cend = ci + croot->span;

    while (qi < qend && ci < cend) {
        const ImportedFlatToken *qt = &q[qi];
        const ImportedFlatToken *ct = &c[ci];
        if (qt->span == 0 || ct->span == 0 ||
            qt->span > qend - qi || ct->span > cend - ci)
            return false;

        if (qt->kind == IMPORTED_FLAT_VAR) {
            BindingValue existing = bindings_lookup_value_id(b, qt->var_id);
            if (existing.skeleton) {
                if (ct->origin_id != CETTA_ATOM_ID_NONE) {
                    if (!match_binding_value_atom_id_epoch(
                            existing, candidate_universe, ct->origin_id,
                            b, a, epoch))
                        return false;
                } else if (!match_binding_values(
                               existing, binding_value_from_context(
                                   imported_token_atom(ct, candidate_universe), epoch), b, a)) {
                    return false;
                }
            } else {
                Atom *value = imported_token_copy_epoch(
                    a, ct, candidate_universe, epoch);
                if (!value || !bindings_add_id(
                        b, qt->var_id, qt->sym_id, value))
                    return false;
            }
            qi += qt->span;
            ci += ct->span;
            continue;
        }

        if (ct->kind == IMPORTED_FLAT_VAR) {
            VarId tagged_id = var_epoch_id(ct->var_id, epoch);
            BindingValue existing = bindings_lookup_value_id(b, tagged_id);
            if (existing.skeleton) {
                if (!match_binding_values(binding_value_from_atom(qt->origin), existing, b, a)) return false;
            } else if (!bindings_add_id(
                           b, tagged_id, ct->sym_id, qt->origin)) {
                return false;
            }
            qi += qt->span;
            ci += ct->span;
            continue;
        }

        if (qt->kind != ct->kind) return false;
        switch (qt->kind) {
        case IMPORTED_FLAT_SYMBOL:
        case IMPORTED_FLAT_STRING:
        case IMPORTED_FLAT_BIGINT:
        case IMPORTED_FLAT_RATIONAL:
            if (!imported_token_equal(qt, ct)) return false;
            break;
        case IMPORTED_FLAT_INT:
            if (qt->ival != ct->ival) return false;
            break;
        case IMPORTED_FLAT_FLOAT:
            if (qt->fval != ct->fval) return false;
            break;
        case IMPORTED_FLAT_BOOL:
            if (qt->bval != ct->bval) return false;
            break;
        case IMPORTED_FLAT_GROUNDED_OTHER:
            if (!atom_eq_with_resolved_spaces(qt->origin,
                         imported_token_atom(ct, candidate_universe)))
                return false;
            break;
        case IMPORTED_FLAT_LIST:
            if (!match_binding_values(
                    binding_value_from_atom(qt->origin),
                    binding_value_from_context(
                        imported_token_atom(ct, candidate_universe), epoch),
                    b, a))
                return false;
            break;
        case IMPORTED_FLAT_EXPR:
            if (qt->arity != ct->arity) return false;
            break;
        case IMPORTED_FLAT_VAR:
            return false;
        }
        qi++;
        ci++;
    }
    if (qi != qend || ci != cend) return false;
    *qnext = qi;
    *cnext = ci;
    return true;
}

static void imported_collect_bucket(const ImportedFlatBucket *bucket,
                                    const ImportedFlatToken *qtokens, CettaIndex qlen,
                                    const TermUniverse *candidate_universe,
                                    Arena *a, SubstMatchSet *out) {
    for (CettaIndex i = 0; i < bucket->len; i++) {
        CETTA_FRAME_IDENTITY_SCOPE(frame_identity_scope);
        const ImportedFlatEntry *entry = &bucket->entries[i];
        if (entry->len == 0 || qlen == 0) continue;
        CettaIndex qnext = 0, cnext = 0;
        ImportedCorefState refs = {0};
        ImportedCorefVerdict verdict =
            imported_match_subtree_coref(qtokens, 0, entry->tokens, 0, &refs,
                                         &qnext, &cnext);
        if (verdict == IMPORTED_COREF_FAIL)
            continue;
        /* The atom's variables, if it has any, take a frame of their own. */
        CettaFrameIdentity match_epoch = entry->open
            ? cetta_frame_identity_scope_fresh(&frame_identity_scope) : CETTA_FRAME_IDENTITY_NONE;
        if (verdict == IMPORTED_COREF_EXACT &&
            qnext == qlen && cnext == entry->len) {
            Bindings b;
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_BINDINGS_LOOP_CALL_IMPORTED_EXACT);
            if (imported_materialize_bindings(&refs, qtokens, entry->tokens,
                                              candidate_universe, match_epoch, a, &b)) {
                subst_matchset_push(out, entry->atom_idx, match_epoch, &b, true);
                bindings_free(&b);
                continue;
            }
            bindings_free(&b);
            verdict = IMPORTED_COREF_NEEDS_FALLBACK;
        }
        if (verdict == IMPORTED_COREF_NEEDS_FALLBACK) {
            Bindings b;
            bindings_init(&b);
            qnext = 0;
            cnext = 0;
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_BINDINGS_LOOP_CALL_IMPORTED_LEGACY);
            if (imported_match_subtree_legacy(qtokens, 0, entry->tokens, 0,
                                              candidate_universe, &b, a,
                                              match_epoch, &qnext, &cnext) &&
                qnext == qlen && cnext == entry->len) {
                subst_matchset_push(out, entry->atom_idx, match_epoch, &b, true);
            }
            bindings_free(&b);
        }
    }
}

static __attribute__((unused)) CettaIndex
imported_candidates_flat(Space *s, Atom *pattern, CettaIndex **out) {
    ImportedBridgeState *st = backend_bridge_state(s);
    *out = NULL;
    if (!st)
        return 0;
    CettaIndex len = 0, cap = 0;
    SymbolId head = atom_head_sym(pattern);
    if (head != SYMBOL_ID_NONE) {
        if (!st->buckets)
            return 0;
        ImportedFlatBucket *bucket = &st->buckets[stree_head_hash(head)];
        for (CettaIndex i = 0; i < bucket->len; i++) {
            if (len >= cap) {
                cap = cap ? cap * 2 : 8;
                *out = cetta_realloc(*out, sizeof(CettaIndex) * cap);
            }
            (*out)[len++] = bucket->entries[i].atom_idx;
        }
    } else {
        for (uint32_t bi = 0; st->buckets && bi < STREE_BUCKETS; bi++) {
            ImportedFlatBucket *bucket = &st->buckets[bi];
            for (CettaIndex i = 0; i < bucket->len; i++) {
                if (len >= cap) {
                    cap = cap ? cap * 2 : 8;
                    *out = cetta_realloc(*out, sizeof(CettaIndex) * cap);
                }
                (*out)[len++] = bucket->entries[i].atom_idx;
            }
        }
    }
    for (CettaIndex i = 0; i < st->wildcard.len; i++) {
        if (len >= cap) {
            cap = cap ? cap * 2 : 8;
            *out = cetta_realloc(*out, sizeof(CettaIndex) * cap);
        }
        (*out)[len++] = st->wildcard.entries[i].atom_idx;
    }
    if (len > 1 && space_is_ordered(s))
        len = sort_unique_cetta_index(*out, len);
    return len;
}

static CettaIndex imported_candidates(Space *s, Atom *pattern, CettaIndex **out) {
    MorkImportedState *mst = mork_imported_state(s);
    if (backend_uses_bridge_adapter(s) && mst && mst->attached_compiled) {
        Arena scratch;
        arena_init(&scratch);
        if (!space_match_backend_materialize_native_storage(
                s, eval_current_persistent_arena() ? eval_current_persistent_arena()
                                                   : &scratch)) {
            arena_free(&scratch);
            *out = NULL;
            return 0;
        }
        arena_free(&scratch);
    }
    if (!backend_uses_bridge_adapter(s)) {
        imported_ensure_built_flat(s);
        return imported_candidates_flat(s, pattern, out);
    }
    imported_ensure_built(s);
    return native_candidates(s, pattern, out);
}

static void imported_query_flat(Space *s, Arena *a, Atom *query, SubstMatchSet *out) {
    ImportedBridgeState *st = backend_bridge_state(s);
    ImportedFlatBuilder q = {0};
    smset_init(out);
    if (!st)
        return;
    if (imported_logical_len(s) == 0) return;
    imported_ensure_built(s);
    imported_flatten_atom(&q, query);
    SymbolId head = atom_head_sym(query);
    if (head != SYMBOL_ID_NONE) {
        if (st->buckets)
            imported_collect_bucket(&st->buckets[stree_head_hash(head)],
                                    q.items, q.len, s->native.universe, a, out);
    } else {
        for (uint32_t bi = 0; st->buckets && bi < STREE_BUCKETS; bi++)
            imported_collect_bucket(&st->buckets[bi], q.items, q.len,
                                    s->native.universe, a, out);
    }
    imported_collect_bucket(&st->wildcard, q.items, q.len, s->native.universe, a, out);
    free(q.items);

    subst_matchset_normalize(out);
}

static void imported_query(Space *s, Arena *a, Atom *query, SubstMatchSet *out) {
    MorkImportedState *mst = mork_imported_state(s);
    ImportedBridgeState *st = backend_bridge_state(s);
    BindingSet direct_matches;
    if (!backend_uses_bridge_adapter(s)) {
        imported_ensure_built_flat(s);
        if (imported_logical_len(s) == 0) {
            smset_init(out);
            return;
        }
        if (imported_atom_has_epoch_vars(query)) {
            native_candidate_exact_query(s, a, query, out);
            return;
        }
        imported_query_flat(s, a, query, out);
        return;
    }
    imported_ensure_built(s);
    if (imported_logical_len(s) == 0) {
        smset_init(out);
        return;
    }
    if (imported_atom_has_epoch_vars(query)) {
        /* Equation evaluation freshens local vars before re-entering the body.
           Imported flat matching is too brittle on these recursive epoch-tagged
           queries. Use the imported bridge only as a candidate selector, then
           let CeTTa's native matcher do the actual unification. */
        imported_epoch_query_candidates(s, a, query, out);
        return;
    }
    if (!st || !st->bridge_active) {
        imported_query_flat(s, a, query, out);
        return;
    }

    if (space_match_backend_mork_query_bindings_direct(
            (CettaMorkSpaceHandle *)st->bridge_space, a, query, &direct_matches)) {
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_IMPORTED_BRIDGE_V2_HIT);
        if (mst && mst->attached_compiled)
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ATTACHED_ACT_QUERY);
        imported_binding_set_to_exact_matches(out, &direct_matches);
        binding_set_free(&direct_matches);
        return;
    }
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_IMPORTED_BRIDGE_V2_FALLBACK);
    if (mst && mst->attached_compiled) {
        if (!space_match_backend_materialize_native_storage(
                s, eval_current_persistent_arena() ? eval_current_persistent_arena() : a)) {
            smset_init(out);
            return;
        }
        imported_ensure_built(s);
    }
    if (imported_atom_has_epoch_vars(query)) {
        native_candidate_exact_query(s, a, query, out);
        return;
    }
    imported_query_flat(s, a, query, out);
}

static void imported_note_add(Space *s, AtomId atom_id, Atom *atom,
                              CettaIndex atom_idx) {
                                  CETTA_FRAME_IDENTITY_SCOPE(frame_identity_scope);
    MorkImportedState *mst = mork_imported_state(s);
    ImportedBridgeState *st = mst ? &mst->bridge : NULL;
    if (!mst || !st)
        return;
    imported_projection_clear(st);
    if (mst->attached_compiled) {
        st->bridge_active = false;
        mst->attached_compiled = false;
        mst->attached_count = 0;
        st->built = false;
        st->dirty = false;
    }
    if (!st->built || st->dirty) return;
    if (st->bridge_active) {
        Arena scratch;
        arena_init(&scratch);
        bool ok = imported_bridge_add_atom_structural(
            &scratch, (CettaMorkSpaceHandle *)st->bridge_space, s->native.universe,
            atom_id, atom);
        arena_free(&scratch);
        if (ok)
            return;
        st->bridge_active = false;
        st->dirty = true;
        return;
    }
    if (tu_hdr(s->native.universe, atom_id)) {
        ImportedFlatBuilder b = {0};
        if (imported_flatten_atom_id(&b, s->native.universe, atom_id)) {
            imported_bucket_push_builder(st,
                                         imported_bucket_for_atom_id(st, s->native.universe, atom_id),
                                         &b, atom_idx, tu_has_vars(s->native.universe, atom_id));
            return;
        }
        free(b.items);
    }
    imported_bucket_add_entry(st, imported_bucket_for_atom(st, atom), atom, atom_idx);
}

/* Only the retained index observations need compact records. Auditing the
 * unfolding below a wildcard cut would defeat bounded index construction. */
static bool native_index_path_has_records(const TermUniverse *universe,
        AtomId atom_id, unsigned depth, CettaIndexExpansionBudget *budget) {
    if (!tu_hdr(universe, atom_id))
        return false;
    if (tu_kind(universe, atom_id) != ATOM_EXPR)
        return true;
    CettaExprLen arity = tu_arity(universe, atom_id);
    if (!cetta_index_expand_expression(budget, depth, arity))
        return true;
    for (CettaExprIndex i = 0; i < arity; i++)
        if (!native_index_path_has_records(universe, tu_child(universe, atom_id, i),
                                            depth + 1u, budget))
            return false;
    return true;
}

static bool native_needs_atom_on_add(const Space *s, AtomId atom_id) {
    const SpaceMatchNativeState *st =
        s ? &s->match_backend.native : NULL;
    if (!st || (st->match_trie == NULL && st->stree == NULL))
        return false;
    CettaIndexExpansionBudget budget = cetta_index_expansion_budget();
    return !native_index_path_has_records(s->native.universe, atom_id, 0u, &budget);
}

static bool imported_needs_atom_on_add(const Space *s, AtomId atom_id) {
    const ImportedBridgeState *st = backend_bridge_state_const(s);
    const MorkImportedState *mst = mork_imported_state_const(s);
    if (!st)
        return false;
    if (backend_uses_bridge_adapter(s) && mst && mst->attached_compiled)
        return false;
    if (!(st->built && !st->dirty))
        return false;
    return !tu_hdr(s->native.universe, atom_id);
}

static void imported_note_remove(Space *s) {
    MorkImportedState *mst = mork_imported_state(s);
    ImportedBridgeState *st = mst ? &mst->bridge : NULL;
    (void)s;
    if (st && st->built) {
        imported_projection_clear(st);
        st->bridge_active = false;
        mst->attached_compiled = false;
        mst->attached_count = 0;
        st->dirty = true;
    }
}

static void imported_mark_bridge_untrusted(Space *s) {
    ImportedBridgeState *st = backend_bridge_state(s);
    if (!s || !st)
        return;
    imported_projection_clear(st);
    imported_flat_state_clear(st);
    st->bridge_active = false;
    st->built = false;
    st->dirty = true;
    if (s->match_backend.kind == SPACE_ENGINE_PATHMAP)
        st->bridge_unavailable = true;
    if (s->match_backend.kind == SPACE_ENGINE_MORK) {
        s->match_backend.mork.attached_compiled = false;
        s->match_backend.mork.attached_count = 0;
    }
}

static bool pathmap_local_ensure_bridge_live(Space *s) {
    ImportedBridgeState *st;
    if (!s || space_is_ordered(s))
        return false;
    st = &s->match_backend.pathmap.bridge;
    if (st->bridge_unavailable)
        return false;
    if (st->bridge_active && st->bridge_space)
        return true;
    if (imported_logical_len(s) == 0) {
        if (!pathmap_local_ensure_bridge_space(&s->match_backend.pathmap))
            return false;
        if (!cetta_mork_bridge_space_clear((CettaMorkSpaceHandle *)st->bridge_space))
            return false;
        imported_projection_clear(st);
        imported_flat_state_clear(st);
        st->bridge_active = true;
        st->bridge_unavailable = false;
        st->built = false;
        st->dirty = false;
        st->native_shadow_synced = true;
        return true;
    }
    return backend_rebuild_bridge(s);
}

static CettaIndex pathmap_local_candidates(Space *s, Atom *pattern,
                                           CettaIndex **out) {
    CettaIndex n;
    if (!out) {
        return 0;
    }
    /* PeTTa snapshots a complete candidate superset to implement logical
       update semantics.  When a synchronized AtomId occurrence shadow is
       available, its native discrimination index supplies that same ordered
       superset without scanning every PathMap atom for every choice point. */
    if (!s->match_backend.pathmap.bridge.native_shadow_synced)
        (void)pathmap_materialize_native_storage(s, NULL);
    if (s->match_backend.pathmap.bridge.native_shadow_synced)
        return native_candidates(s, pattern, out);
    n = imported_logical_len(s);
    *out = cetta_malloc(sizeof(CettaIndex) * (n ? n : 1u));
    for (CettaIndex i = 0; i < n; i++)
        (*out)[i] = i;
    return n;
}

static bool pathmap_local_query_native_view(Space *space, Arena *arena,
    Atom *query, SubstMatchSet *out) {
    Arena *persistent = eval_current_persistent_arena();
    if (!space_match_backend_materialize_native_storage(
            space, persistent ? persistent : arena)) {
        smset_init(out);
        return false;
    }
    native_candidate_exact_query(space, arena, query, out);
    return true;
}

static void pathmap_local_query(Space *s, Arena *a, Atom *query,
                                SubstMatchSet *out) {
    BindingSet direct_matches;
    ImportedBridgeState *st = &s->match_backend.pathmap.bridge;
    if (pathmap_indexed_query_mode() == PATHMAP_QUERY_INDEX_MODE_AUTO &&
        !space_is_ordered(s) && !st->preserve_logical_order &&
        (st->native_shadow_synced ||
         pathmap_single_factor_prefers_native_selection(query))) {
        if (pathmap_local_query_native_view(s, a, query, out))
            return;
        /* A derived view is optional here and has published no answer.
         * Its refusal leaves the authoritative bridge traversal available. */
        space_match_backend_clear_error();
    }
    bool epoch_query = imported_atom_has_epoch_vars(query) &&
        !space_contains_only_exact_atoms(s);
    bool bridge_query = imported_atom_has_bridge_vars(query);
    bool var_query = atom_has_vars(query);
    bool indexed_vars = false;
    if (space_is_ordered(s)) {
        native_query(s, a, query, out);
        return;
    }
    if (st->preserve_logical_order) {
        /* An unordered access path is observer-safe when it proves that the
         * query has at most one occurrence.  Larger answer bags return to the
         * authored-order native view; no bridge atom is published first. */
        uint64_t indexed_count = 0u;
        Atom *factor = query;
        if (pathmap_indexed_single_factor_enabled() &&
            !epoch_query &&
            !bridge_query &&
            pathmap_local_count_conjunction(
                s, a, &factor, 1u, NULL, &indexed_count) &&
            indexed_count <= 1u) {
            if (indexed_count == 0u) {
                smset_init(out);
                return;
            }
            if (imported_bridge_query_conjunction_fast(
                    s, a, &factor, 1u, NULL, &direct_matches, true)) {
                if (direct_matches.len == 1u) {
                    cetta_runtime_stats_inc(
                        CETTA_RUNTIME_COUNTER_IMPORTED_BRIDGE_V3_HIT);
                    imported_binding_set_to_exact_matches(
                        out, &direct_matches);
                    binding_set_free(&direct_matches);
                    return;
                }
                binding_set_free(&direct_matches);
            } else {
                binding_set_free(&direct_matches);
            }
            space_match_backend_clear_error();
        }
        pathmap_local_query_native_view(s, a, query, out);
        return;
    }
    if (imported_logical_len(s) == 0) {
        smset_init(out);
        return;
    }
    if (pathmap_indexed_single_factor_enabled() && !epoch_query &&
        !bridge_query &&
        pathmap_local_ensure_bridge_live(s) && st->bridge_space) {
        Atom *factor = query;
        if (imported_bridge_query_conjunction_fast(
                s, a, &factor, 1u, NULL, &direct_matches, true)) {
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_IMPORTED_BRIDGE_V3_HIT);
            imported_binding_set_to_exact_matches(out, &direct_matches);
            binding_set_free(&direct_matches);
            return;
        }
        binding_set_free(&direct_matches);
        space_match_backend_clear_error();
    }
    if (var_query && !epoch_query && !bridge_query &&
        !space_contains_only_exact_atoms(s)) {
        Arena *persist = eval_current_persistent_arena();
        if (!space_match_backend_materialize_native_storage(s, persist ? persist : a)) {
            smset_init(out);
            return;
        }
        /* Stored-side variables need CeTTa's bidirectional matcher; the
           bridge/flat packet paths are only parity-safe for exact atoms. */
        indexed_vars = !space_contains_only_exact_atoms(s);
    }
    if (var_query && !epoch_query && !bridge_query && indexed_vars) {
        native_candidate_exact_query(s, a, query, out);
        return;
    }
    if (var_query && !epoch_query && !bridge_query &&
        pathmap_local_ensure_bridge_live(s) && st->bridge_space &&
        space_match_backend_mork_query_bindings_direct(
            (CettaMorkSpaceHandle *)st->bridge_space, a, query,
            &direct_matches)) {
        imported_binding_set_to_exact_matches(out, &direct_matches);
        binding_set_free(&direct_matches);
        return;
    }
    if (var_query && !epoch_query && !bridge_query &&
        !st->bridge_active && !st->bridge_unavailable) {
        imported_ensure_built_flat(s);
        imported_query_flat(s, a, query, out);
        return;
    }
    if (epoch_query || bridge_query || var_query) {
        Arena *persist = eval_current_persistent_arena();
        if (!space_match_backend_materialize_native_storage(s, persist ? persist : a)) {
            smset_init(out);
            return;
        }
        native_candidate_exact_query(s, a, query, out);
        return;
    }
    if (pathmap_local_ensure_bridge_live(s) && st->bridge_space &&
        space_match_backend_mork_query_bindings_direct(
            (CettaMorkSpaceHandle *)st->bridge_space, a, query, &direct_matches)) {
        if (space_contains_only_exact_atoms(s)) {
            imported_binding_set_to_exact_matches(out, &direct_matches);
            binding_set_free(&direct_matches);
            return;
        }
        binding_set_free(&direct_matches);
        Arena *persist = eval_current_persistent_arena();
        if (!space_match_backend_materialize_native_storage(
                s, persist ? persist : a)) {
            smset_init(out);
            return;
        }
        /* A ground query can still match a stored-side variable.  The bridge
           answer is complete only when every stored atom is exact. */
        native_candidate_exact_query(s, a, query, out);
        return;
    }
    imported_ensure_built_flat(s);
    imported_query_flat(s, a, query, out);
}

static void pathmap_local_query_conjunction(Space *s, Arena *a,
                                            Atom **patterns, CettaExprLen npatterns,
                                            const Bindings *seed, BindingSet *out) {
    ImportedBridgeState *st = &s->match_backend.pathmap.bridge;
    if (space_is_ordered(s) || st->preserve_logical_order) {
        if (st->preserve_logical_order) {
            Arena *persist = eval_current_persistent_arena();
            if (!space_match_backend_materialize_native_storage(
                    s, persist ? persist : a)) {
                binding_set_init(out);
                return;
            }
        }
        space_query_conjunction_default(s, a, patterns, npatterns, seed, out);
        return;
    }
    if (pathmap_indexed_factor_count_enabled(npatterns) &&
        pathmap_local_ensure_bridge_live(s) && st->bridge_space &&
        imported_bridge_query_conjunction_fast(
            s, a, patterns, npatterns, seed, out, true)) {
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_IMPORTED_BRIDGE_V3_HIT);
        return;
    }
    space_match_backend_clear_error();
    space_query_conjunction_default(s, a, patterns, npatterns, seed, out);
}

static void pathmap_local_backend_primary_bulk_commit(Space *s,
                                                      ImportedBridgeState *st) {
    if (!s || !st)
        return;
    imported_projection_clear(st);
    imported_flat_state_clear(st);
    st->built = false;
    st->dirty = false;
    st->bridge_unavailable = false;
    st->native_shadow_synced = false;
    space_discard_native_logical_view_preserving_dispatch(s);
}

/* A bridge transaction expressed entirely in the destination universe's
 * AtomIds preserves an already-synchronized occurrence shadow.  The caller
 * appends the successfully published ids after this returns. */
static void pathmap_local_backend_primary_known_ids_commit(
    Space *s, ImportedBridgeState *st) {
    bool keep_native_shadow;
    if (!s || !st)
        return;
    keep_native_shadow = st->native_shadow_synced;
    imported_projection_clear(st);
    imported_flat_state_clear(st);
    st->built = false;
    st->dirty = false;
    st->bridge_unavailable = false;
    if (!keep_native_shadow)
        space_discard_native_logical_view_preserving_dispatch(s);
    st->native_shadow_synced = keep_native_shadow;
}

static bool transfer_ensure_bridge_live(Space *s,
                                        CettaMorkSpaceHandle **out_bridge) {
    ImportedBridgeState *st;
    MorkImportedState *mst;

    if (out_bridge)
        *out_bridge = NULL;
    if (!s || space_is_ordered(s) ||
        !space_engine_uses_pathmap(s->match_backend.kind)) {
        return false;
    }

    st = backend_bridge_state(s);
    if (!st)
        return false;

    if (s->match_backend.kind == SPACE_ENGINE_PATHMAP) {
        if (!pathmap_local_ensure_bridge_live(s))
            return false;
    } else if (s->match_backend.kind == SPACE_ENGINE_MORK) {
        mst = mork_imported_state(s);
        if (mst && mst->attached_compiled) {
            if (!st->bridge_space)
                return false;
        } else if (!st->bridge_active && !backend_rebuild_bridge(s)) {
            return false;
        }
    }

    if (!st->bridge_space)
        return false;
    if (out_bridge)
        *out_bridge = (CettaMorkSpaceHandle *)st->bridge_space;
    return true;
}

static bool transfer_mark_bridge_destination(Space *dst, uint64_t added,
                                             uint64_t logical) {
    ImportedBridgeState *st = backend_bridge_state(dst);
    MorkImportedState *mst = mork_imported_state(dst);

    if (!dst || !st)
        return false;
    if (added == 0)
        return true;

    if (dst->match_backend.kind == SPACE_ENGINE_PATHMAP) {
        pathmap_local_backend_primary_bulk_commit(dst, st);
    } else if (dst->match_backend.kind == SPACE_ENGINE_MORK) {
        imported_projection_clear(st);
        imported_flat_state_clear(st);
        st->bridge_active = true;
        st->bridge_unavailable = false;
        st->built = false;
        st->dirty = false;
        if (mst) {
            mst->attached_compiled = true;
            mst->attached_count = logical;
        }
        space_discard_native_logical_view(dst);
    } else {
        return false;
    }

    space_note_external_backend_mutation(dst);
    return true;
}

static bool transfer_space_can_try_bridge_atoms(Space *s) {
    ImportedBridgeState *st;

    if (!s || space_is_ordered(s) ||
        !space_engine_uses_pathmap(s->match_backend.kind)) {
        return false;
    }
    st = backend_bridge_state(s);
    return st && !st->bridge_unavailable &&
           !(s->match_backend.kind == SPACE_ENGINE_PATHMAP &&
             st->preserve_logical_order);
}

static SpaceTransferResult transfer_bridge_logical_atoms_direct(Space *dst, Space *src,
                                                               uint64_t *out_added) {
    ImportedBridgeState *dst_st = NULL;
    CettaMorkSpaceHandle *dst_bridge = NULL;
    CettaMorkSpaceHandle *dst_clone = NULL;
    CettaMorkSpaceHandle *src_bridge = NULL;
    uint64_t logical = 0;
    uint64_t added = 0;

    if (space_entry_needs_occurrences(dst) || !transfer_space_can_try_bridge_atoms(dst) ||
        !transfer_space_can_try_bridge_atoms(src)) {
        return SPACE_TRANSFER_NEEDS_TEXT_FALLBACK;
    }
    if (!transfer_ensure_bridge_live(dst, &dst_bridge) ||
        !transfer_ensure_bridge_live(src, &src_bridge)) {
        return SPACE_TRANSFER_ERROR;
    }
    dst_st = backend_bridge_state(dst);
    if (!dst_st || !dst_bridge || !src_bridge)
        return SPACE_TRANSFER_ERROR;

    dst_clone = cetta_mork_bridge_space_clone(dst_bridge);
    if (!dst_clone)
        return SPACE_TRANSFER_ERROR;

    if (!cetta_mork_bridge_space_add_logical_atoms_from(dst_clone, src_bridge,
                                                       &added)) {
        cetta_mork_bridge_space_free(dst_clone);
        return SPACE_TRANSFER_ERROR;
    }
    if (added == 0) {
        cetta_mork_bridge_space_free(dst_clone);
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PATHMAP_DIRECT_TRANSFER_CALL);
        if (out_added)
            *out_added = 0;
        return SPACE_TRANSFER_OK;
    }

    if (dst->match_backend.kind == SPACE_ENGINE_MORK) {
        if (!bridge_handle_logical_len64(dst_clone, &logical)) {
            cetta_mork_bridge_space_free(dst_clone);
            return SPACE_TRANSFER_ERROR;
        }
    }
    if (!transfer_mark_bridge_destination(dst, added, logical)) {
        cetta_mork_bridge_space_free(dst_clone);
        return SPACE_TRANSFER_ERROR;
    }

    cetta_mork_bridge_space_free(dst_bridge);
    dst_st->bridge_space = dst_clone;
    dst_st->bridge_active = true;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PATHMAP_DIRECT_TRANSFER_CALL);
    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_PATHMAP_DIRECT_TRANSFER_OCCURRENCE, added);
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PATHMAP_DIRECT_TRANSFER_PUBLICATION);
    if (out_added)
        *out_added = added;
    return SPACE_TRANSFER_OK;
}

static bool transfer_atom_ids_direct(Space *dst, Space *src,
                                     Arena *persistent_arena,
                                     uint64_t *out_added) {
    CETTA_SCOPED_SPACES2(transfer, dst, CETTA_GUARD_WRITE, src,
                         space_observation_mode(src));
    space_settle_marks(dst);
    space_settle_marks(src);
    CettaCount logical_len = 0;
    uint32_t narrow_len = 0;
    uint64_t added = 0;

    if (!dst || !src)
        return false;

    logical_len = space_length64(src);
    if (src->native.len != logical_len) {
        if (!space_length_u32_checked(src, &narrow_len))
            return false;
        logical_len = narrow_len;
    }
    for (CettaIndex i = 0; i < logical_len; i++) {
        AtomId atom_id = space_get_atom_id_at64(src, i);
        if (atom_id != CETTA_ATOM_ID_NONE &&
            dst->native.universe == src->native.universe) {
            /* The copy keeps its type evidence. */
            space_add_atom_id_copy(dst, atom_id, src, i);
            added++;
            continue;
        }

        Atom *atom = space_get_at64(src, i);
        if (!atom) {
            space_match_backend_set_error(
                SPACE_MATCH_BACKEND_ERROR_NATIVE_SPACE_TOO_LARGE);
            return false;
        }
        if (!space_admit_atom(dst, persistent_arena, atom))
            return false;
        added++;
    }

    if (out_added)
        *out_added = added;
    return true;
}

SpaceTransferResult space_match_backend_transfer_resolved_result(
                                           SpaceTransferEndpoint dst,
                                           SpaceTransferEndpoint src,
                                           Arena *persistent_arena,
                                           uint64_t *out_added) {
    uint64_t added = 0;

    if (out_added)
        *out_added = 0;
    if (dst.kind == SPACE_TRANSFER_ENDPOINT_NONE ||
        src.kind == SPACE_TRANSFER_ENDPOINT_NONE) {
        return SPACE_TRANSFER_ERROR;
    }

    if (dst.kind == SPACE_TRANSFER_ENDPOINT_SPACE &&
        src.kind == SPACE_TRANSFER_ENDPOINT_SPACE) {
        SpaceTransferResult bridge_result;
        if (!dst.space || !src.space)
            return SPACE_TRANSFER_ERROR;
        bridge_result = transfer_bridge_logical_atoms_direct(dst.space, src.space,
                                                           out_added);
        if (bridge_result == SPACE_TRANSFER_OK) {
            return SPACE_TRANSFER_OK;
        }
        if (bridge_result == SPACE_TRANSFER_ERROR)
            return SPACE_TRANSFER_ERROR;
        return transfer_atom_ids_direct(dst.space, src.space, persistent_arena,
                                        out_added)
            ? SPACE_TRANSFER_OK
            : SPACE_TRANSFER_ERROR;
    }

    if (dst.kind == SPACE_TRANSFER_ENDPOINT_SPACE &&
        src.kind == SPACE_TRANSFER_ENDPOINT_MORK_BRIDGE) {
        if (!dst.space || !src.bridge)
            return SPACE_TRANSFER_ERROR;
        SpaceBridgeImportResult result =
            space_match_backend_import_bridge_space(dst.space, src.bridge, &added);
        if (result == SPACE_BRIDGE_IMPORT_NEEDS_TEXT_FALLBACK)
            return SPACE_TRANSFER_NEEDS_TEXT_FALLBACK;
        if (result != SPACE_BRIDGE_IMPORT_OK)
            return SPACE_TRANSFER_ERROR;
        if (out_added)
            *out_added = added;
        return SPACE_TRANSFER_OK;
    }

    if (dst.kind == SPACE_TRANSFER_ENDPOINT_MORK_BRIDGE &&
        src.kind == SPACE_TRANSFER_ENDPOINT_SPACE) {
        CettaMorkSpaceHandle *src_bridge = NULL;

        if (!dst.bridge || !src.space)
            return SPACE_TRANSFER_ERROR;
        if (!space_engine_uses_pathmap(src.space->match_backend.kind))
            return SPACE_TRANSFER_NEEDS_TEXT_FALLBACK;
        if (!transfer_ensure_bridge_live(src.space, &src_bridge) ||
            !src_bridge) {
            return SPACE_TRANSFER_ERROR;
        }
        if (!cetta_mork_bridge_space_add_logical_atoms_from(dst.bridge,
                                                           src_bridge,
                                                           &added)) {
            return SPACE_TRANSFER_ERROR;
        }
        if (out_added)
            *out_added = added;
        return SPACE_TRANSFER_OK;
    }

    if (dst.kind == SPACE_TRANSFER_ENDPOINT_MORK_BRIDGE &&
        src.kind == SPACE_TRANSFER_ENDPOINT_MORK_BRIDGE) {
        if (!dst.bridge || !src.bridge)
            return SPACE_TRANSFER_ERROR;
        if (!cetta_mork_bridge_space_add_logical_atoms_from(dst.bridge,
                                                           src.bridge,
                                                           &added)) {
            return SPACE_TRANSFER_ERROR;
        }
        if (out_added)
            *out_added = added;
        return SPACE_TRANSFER_OK;
    }

    return SPACE_TRANSFER_ERROR;
}

static bool pathmap_local_deactivate_bridge_preserving_shadow(Space *s,
                                                              ImportedBridgeState *st) {
    if (!s || !st)
        return false;
    /* This recovery path is used after a failed single-atom bridge add.  The
       bridge add wrappers validate and preflight the known failure modes before
       mutating; if that FFI contract changes, this path must become clone-based
       so a failed add cannot be projected into the native shadow. */
    if (st->bridge_active) {
        if (!imported_shadow_refresh_from_projection(s)) {
            st->bridge_active = false;
            st->bridge_unavailable = true;
            st->built = false;
            st->dirty = true;
            return false;
        }
    }
    imported_projection_clear(st);
    imported_flat_state_clear(st);
    st->bridge_active = false;
    st->bridge_unavailable = true;
    st->built = false;
    st->dirty = true;
    return true;
}

static bool pathmap_local_apply_text_chunk_direct(Space *s,
                                                  const uint8_t *text,
                                                  size_t len,
                                                  bool remove_atoms,
                                                  uint64_t *out_changed) {
    ImportedBridgeState *st;
    CettaMorkSpaceHandle *clone = NULL;
    uint64_t changed = 0;

    if (out_changed)
        *out_changed = 0;
    if (!s || s->match_backend.kind != SPACE_ENGINE_PATHMAP || space_is_ordered(s))
        return false;
    if (space_entry_needs_occurrences(s) ||
        s->match_backend.pathmap.bridge.bridge_unavailable ||
        s->match_backend.pathmap.bridge.preserve_logical_order)
        return false;
    if (!(text || len == 0))
        return false;
    if (imported_text_may_contain_vars(text, len))
        return false;

    st = &s->match_backend.pathmap.bridge;
    if (!pathmap_local_ensure_bridge_live(s) || !st->bridge_active || !st->bridge_space)
        return false;

    clone = cetta_mork_bridge_space_clone((CettaMorkSpaceHandle *)st->bridge_space);
    if (!clone)
        return false;

    if (!(remove_atoms
              ? cetta_mork_bridge_space_remove_sexpr(
                    clone, text, len, &changed)
              : cetta_mork_bridge_space_add_sexpr(
                    clone, text, len, &changed))) {
        cetta_mork_bridge_space_free(clone);
        return false;
    }

    if (out_changed)
        *out_changed = changed;
    if (changed == 0) {
        cetta_mork_bridge_space_free(clone);
        return true;
    }

    cetta_mork_bridge_space_free((CettaMorkSpaceHandle *)st->bridge_space);
    st->bridge_space = clone;
    st->bridge_active = true;
    pathmap_local_backend_primary_bulk_commit(s, st);
    space_note_external_backend_mutation(s);
    return true;
}

static SpaceBackendBatchResult pathmap_local_store_atom_ids_batch_direct(
    Space *s, const AtomId *atom_ids, CettaCount atom_count,
    uint64_t *out_added) {
    ImportedBridgeState *st;
    Arena scratch;
    CettaMorkSpaceHandle *transaction = NULL;
    uint8_t *packet = NULL;
    size_t packet_len = 0;
    uint64_t added = 0;
    const bool emit_timing = cetta_runtime_timing_is_enabled();
    uint64_t started_ns = 0;
    const char *encode_error = NULL;

    if (out_added)
        *out_added = 0;
    if (!s || s->match_backend.kind != SPACE_ENGINE_PATHMAP ||
        space_is_ordered(s) || (!atom_ids && atom_count != 0) ||
        !s->native.universe) {
        return SPACE_BACKEND_BATCH_UNSUPPORTED;
    }
    if (atom_count == 0)
        return SPACE_BACKEND_BATCH_APPLIED;
    if (!pathmap_batch_mutation_enabled())
        return SPACE_BACKEND_BATCH_UNSUPPORTED;
    st = &s->match_backend.pathmap.bridge;
    if (st->bridge_unavailable || st->preserve_logical_order ||
        !cetta_mork_bridge_supports_expr_bytes_batch_add())
        return SPACE_BACKEND_BATCH_UNSUPPORTED;

    /* Build the complete transaction before touching backend state.  The
       compact batch is the fast fragment; variables and target-local symbol
       normalization deliberately fall back to the singular oracle. */
    started_ns = emit_timing ? pathmap_monotonic_ns() : 0;
    arena_init(&scratch);
    bool packed = cetta_mm2_atom_ids_to_bridge_expr_bytes_batch(
        &scratch, s->native.universe, atom_ids, atom_count,
        &packet, &packet_len, &encode_error);
    arena_free(&scratch);
    pathmap_record_elapsed(CETTA_RUNTIME_COUNTER_PATHMAP_BATCH_PACK_NS,
                           started_ns);
    (void)encode_error;
    if (!packed) {
        free(packet);
        return SPACE_BACKEND_BATCH_UNSUPPORTED;
    }
    if (!pathmap_local_ensure_bridge_live(s) ||
        !st->bridge_active || !st->bridge_space) {
        free(packet);
        return SPACE_BACKEND_BATCH_UNSUPPORTED;
    }

    started_ns = emit_timing ? pathmap_monotonic_ns() : 0;
    transaction = cetta_mork_bridge_space_clone(
        (CettaMorkSpaceHandle *)st->bridge_space);
    pathmap_record_elapsed(CETTA_RUNTIME_COUNTER_PATHMAP_BATCH_CLONE_NS,
                           started_ns);
    if (!transaction) {
        free(packet);
        return SPACE_BACKEND_BATCH_ERROR;
    }

    /* Mutate a structurally shared snapshot and publish only after the bridge
       accepts the complete occurrence count.  Preflight catches expected
       failures cheaply; clone-and-swap also makes unexpected bridge failures
       rollback-safe. */
    started_ns = emit_timing ? pathmap_monotonic_ns() : 0;
    bool ok = cetta_mork_bridge_space_add_expr_bytes_batch(
        transaction, packet, packet_len, &added);
    pathmap_record_elapsed(CETTA_RUNTIME_COUNTER_PATHMAP_BATCH_FFI_NS,
                           started_ns);
    free(packet);
    if (!ok || added != (uint64_t)atom_count) {
        cetta_mork_bridge_space_free(transaction);
        return SPACE_BACKEND_BATCH_ERROR;
    }

    cetta_mork_bridge_space_free(
        (CettaMorkSpaceHandle *)st->bridge_space);
    st->bridge_space = transaction;
    st->bridge_active = true;
    pathmap_local_backend_primary_known_ids_commit(s, st);
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PATHMAP_BATCH_MUTATION_CALL);
    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_PATHMAP_BATCH_MUTATION_OCCURRENCE, added);
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PATHMAP_BATCH_MUTATION_PUBLICATION);
    if (out_added)
        *out_added = added;
    return SPACE_BACKEND_BATCH_APPLIED;
}

static bool pathmap_local_store_atom_id_direct(Space *s, AtomId atom_id, Atom *atom) {
    ImportedBridgeState *st;
    bool had_live_bridge;
    bool prior_built;
    bool prior_dirty;
    if (!s || atom_id == CETTA_ATOM_ID_NONE || !s->native.universe || space_is_ordered(s))
        return false;
    st = &s->match_backend.pathmap.bridge;
    if (s->match_backend.pathmap.bridge.bridge_unavailable ||
        s->match_backend.pathmap.bridge.preserve_logical_order)
        return false;
    had_live_bridge = st->bridge_active && st->bridge_space;
    prior_built = st->built;
    prior_dirty = st->dirty;
    if (!(st->bridge_active && st->bridge_space) &&
        !pathmap_local_ensure_bridge_live(s)) {
        if (!had_live_bridge) {
            st->bridge_active = false;
            st->built = prior_built;
            st->dirty = prior_dirty;
        }
        return false;
    }
    Arena scratch;
    arena_init(&scratch);
    bool ok = tu_has_vars(s->native.universe, atom_id)
                  ? imported_bridge_add_atom_contextual_exact(
                        &scratch, (CettaMorkSpaceHandle *)st->bridge_space,
                        s->native.universe, atom_id)
                  : imported_bridge_add_atom_structural(
                        &scratch, (CettaMorkSpaceHandle *)st->bridge_space,
                        s->native.universe, atom_id, atom);
    arena_free(&scratch);
    if (!ok) {
        if (had_live_bridge) {
            (void)pathmap_local_deactivate_bridge_preserving_shadow(s, st);
        } else {
            st->bridge_active = false;
            st->built = prior_built;
            st->dirty = prior_dirty;
        }
        return false;
    }
    pathmap_local_backend_primary_known_ids_commit(s, st);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PATHMAP_DIRECT_STORE);
    return true;
}

static bool pathmap_local_store_atom_direct(Space *s, Atom *atom) {
    ImportedBridgeState *st;
    bool had_live_bridge;
    bool prior_built;
    bool prior_dirty;
    if (!s || !atom || space_is_ordered(s))
        return false;
    st = &s->match_backend.pathmap.bridge;
    if (st->bridge_unavailable || st->preserve_logical_order)
        return false;
    had_live_bridge = st->bridge_active && st->bridge_space;
    prior_built = st->built;
    prior_dirty = st->dirty;
    if (!(st->bridge_active && st->bridge_space) &&
        !pathmap_local_ensure_bridge_live(s)) {
        if (!had_live_bridge) {
            st->bridge_active = false;
            st->built = prior_built;
            st->dirty = prior_dirty;
        }
        return false;
    }
    Arena scratch;
    arena_init(&scratch);
    bool ok = atom_has_vars(atom)
                  ? imported_bridge_add_atom_contextual_exact_atom(
                        &scratch, (CettaMorkSpaceHandle *)st->bridge_space,
                        atom)
                  : imported_bridge_add_atom_structural(
                        &scratch, (CettaMorkSpaceHandle *)st->bridge_space,
                        NULL, CETTA_ATOM_ID_NONE, atom);
    arena_free(&scratch);
    if (!ok) {
        if (had_live_bridge) {
            (void)pathmap_local_deactivate_bridge_preserving_shadow(s, st);
        } else {
            st->bridge_active = false;
            st->built = prior_built;
            st->dirty = prior_dirty;
        }
        return false;
    }
    pathmap_local_backend_primary_bulk_commit(s, st);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PATHMAP_DIRECT_STORE);
    return true;
}

static AtomId pathmap_local_projected_remove_match(Space *s,
                                                   AtomId requested_id,
                                                   Atom *requested_atom) {
    ImportedBridgeState *st;
    Atom *target = requested_atom;
    AtomId alpha_match = CETTA_ATOM_ID_NONE;
    CettaCount alpha_count = 0;

    if (!s || !s->native.universe)
        return CETTA_ATOM_ID_NONE;
    st = &s->match_backend.pathmap.bridge;
    if (!target && requested_id != CETTA_ATOM_ID_NONE)
        target = term_universe_peek_atom(s->native.universe, requested_id);
    if (!target || !imported_storage_ensure_projection(s))
        return CETTA_ATOM_ID_NONE;

    /* Native remove semantics prefer any exact occurrence immediately. */
    for (CettaIndex i = 0; i < st->projected_len; i++) {
        AtomId candidate_id = imported_projected_atom_id_at(st, i);
        Atom *candidate;
        if (candidate_id == CETTA_ATOM_ID_NONE)
            continue;
        if (candidate_id == requested_id)
            return candidate_id;
        candidate = term_universe_peek_atom(s->native.universe, candidate_id);
        if (candidate && atom_eq(candidate, target))
            return candidate_id;
    }

    /* If there is no exact occurrence, native CeTTa removes a renamed atom
       only when its alpha-equivalent occurrence is unique. */
    for (CettaIndex i = 0; i < st->projected_len; i++) {
        AtomId candidate_id = imported_projected_atom_id_at(st, i);
        Atom *candidate;
        if (candidate_id == CETTA_ATOM_ID_NONE)
            continue;
        candidate = term_universe_peek_atom(s->native.universe, candidate_id);
        if (candidate && atom_alpha_eq(candidate, target)) {
            alpha_match = candidate_id;
            alpha_count++;
            if (alpha_count > 1)
                return CETTA_ATOM_ID_NONE;
        }
    }
    return alpha_count == 1 ? alpha_match : CETTA_ATOM_ID_NONE;
}

static bool pathmap_local_remove_atom_id_direct(Space *s, AtomId atom_id) {
    ImportedBridgeState *st;
    CettaMorkSpaceHandle *clone = NULL;
    Arena scratch;
    uint64_t removed = 0;
    bool ok = false;

    if (!s || atom_id == CETTA_ATOM_ID_NONE || !s->native.universe || space_is_ordered(s))
        return false;
    if (s->match_backend.pathmap.bridge.bridge_unavailable ||
        s->match_backend.pathmap.bridge.preserve_logical_order)
        return false;
    st = &s->match_backend.pathmap.bridge;
    if (!(st->bridge_active && st->bridge_space) &&
        !pathmap_local_ensure_bridge_live(s))
        return false;

    clone = cetta_mork_bridge_space_clone((CettaMorkSpaceHandle *)st->bridge_space);
    if (!clone)
        return false;

    arena_init(&scratch);
    ok = tu_has_vars(s->native.universe, atom_id)
             ? imported_bridge_remove_atom_contextual_exact(
                   &scratch, clone,
                   s->native.universe, atom_id, &removed)
             : imported_bridge_remove_atom_structural(
                   &scratch, clone,
                   s->native.universe, atom_id, NULL, &removed);
    if (ok && removed == 0 && tu_has_vars(s->native.universe, atom_id)) {
        AtomId projected_id = pathmap_local_projected_remove_match(
            s, atom_id, NULL);
        if (projected_id != CETTA_ATOM_ID_NONE) {
            ok = tu_has_vars(s->native.universe, projected_id)
                     ? imported_bridge_remove_atom_contextual_exact(
                           &scratch, clone, s->native.universe, projected_id,
                           &removed)
                     : imported_bridge_remove_atom_structural(
                           &scratch, clone, s->native.universe, projected_id,
                           NULL, &removed);
        }
    }
    arena_free(&scratch);
    if (!ok) {
        cetta_mork_bridge_space_free(clone);
        return false;
    }
    if (removed == 0) {
        cetta_mork_bridge_space_free(clone);
        return false;
    }

    cetta_mork_bridge_space_free((CettaMorkSpaceHandle *)st->bridge_space);
    st->bridge_space = clone;
    st->bridge_active = true;
    pathmap_local_backend_primary_bulk_commit(s, st);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PATHMAP_DIRECT_REMOVE);
    return true;
}

static bool pathmap_local_remove_atom_direct(Space *s, Atom *atom) {
    ImportedBridgeState *st;
    CettaMorkSpaceHandle *clone = NULL;
    Arena scratch;
    uint64_t removed = 0;
    bool ok = false;

    if (!s || !atom || space_is_ordered(s))
        return false;
    if (s->match_backend.pathmap.bridge.bridge_unavailable ||
        s->match_backend.pathmap.bridge.preserve_logical_order)
        return false;
    st = &s->match_backend.pathmap.bridge;
    if (!(st->bridge_active && st->bridge_space) &&
        !pathmap_local_ensure_bridge_live(s))
        return false;

    clone = cetta_mork_bridge_space_clone((CettaMorkSpaceHandle *)st->bridge_space);
    if (!clone)
        return false;

    arena_init(&scratch);
    ok = atom_has_vars(atom)
             ? imported_bridge_remove_atom_contextual_exact_atom(
                   &scratch, clone,
                   atom, &removed)
             : imported_bridge_remove_atom_structural(
                   &scratch, clone,
                   s->native.universe, CETTA_ATOM_ID_NONE, atom, &removed);
    if (ok && removed == 0 && atom_has_vars(atom)) {
        AtomId projected_id = pathmap_local_projected_remove_match(
            s, CETTA_ATOM_ID_NONE, atom);
        if (projected_id != CETTA_ATOM_ID_NONE) {
            ok = tu_has_vars(s->native.universe, projected_id)
                     ? imported_bridge_remove_atom_contextual_exact(
                           &scratch, clone, s->native.universe, projected_id,
                           &removed)
                     : imported_bridge_remove_atom_structural(
                           &scratch, clone, s->native.universe, projected_id,
                           NULL, &removed);
        }
    }
    arena_free(&scratch);
    if (!ok) {
        cetta_mork_bridge_space_free(clone);
        return false;
    }
    if (removed == 0) {
        cetta_mork_bridge_space_free(clone);
        return false;
    }

    cetta_mork_bridge_space_free((CettaMorkSpaceHandle *)st->bridge_space);
    st->bridge_space = clone;
    st->bridge_active = true;
    pathmap_local_backend_primary_bulk_commit(s, st);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PATHMAP_DIRECT_REMOVE);
    return true;
}

static SpaceBackendBatchResult pathmap_local_remove_atom_ids_batch_direct(
    Space *s, const AtomId *atom_ids, CettaCount atom_count,
    uint64_t *out_removed) {
    ImportedBridgeState *st;
    Arena scratch;
    CettaMorkSpaceHandle *transaction = NULL;
    uint8_t *packet = NULL;
    size_t packet_len = 0;
    uint64_t removed = 0;
    const bool emit_timing = cetta_runtime_timing_is_enabled();
    uint64_t started_ns = 0;
    const char *encode_error = NULL;

    if (out_removed)
        *out_removed = 0;
    if (!s || s->match_backend.kind != SPACE_ENGINE_PATHMAP ||
        space_is_ordered(s) || (!atom_ids && atom_count != 0) ||
        !s->native.universe) {
        return SPACE_BACKEND_BATCH_UNSUPPORTED;
    }
    if (atom_count == 0)
        return SPACE_BACKEND_BATCH_APPLIED;
    if (!pathmap_batch_mutation_enabled())
        return SPACE_BACKEND_BATCH_UNSUPPORTED;
    st = &s->match_backend.pathmap.bridge;
    if (st->bridge_unavailable || st->preserve_logical_order ||
        !cetta_mork_bridge_supports_expr_bytes_batch_remove())
        return SPACE_BACKEND_BATCH_UNSUPPORTED;

    started_ns = emit_timing ? pathmap_monotonic_ns() : 0;
    arena_init(&scratch);
    bool packed = cetta_mm2_atom_ids_to_bridge_expr_bytes_batch(
        &scratch, s->native.universe, atom_ids, atom_count,
        &packet, &packet_len, &encode_error);
    arena_free(&scratch);
    pathmap_record_elapsed(CETTA_RUNTIME_COUNTER_PATHMAP_BATCH_PACK_NS,
                           started_ns);
    (void)encode_error;
    if (!packed) {
        free(packet);
        return SPACE_BACKEND_BATCH_UNSUPPORTED;
    }
    if (!pathmap_local_ensure_bridge_live(s) ||
        !st->bridge_active || !st->bridge_space) {
        free(packet);
        return SPACE_BACKEND_BATCH_UNSUPPORTED;
    }

    started_ns = emit_timing ? pathmap_monotonic_ns() : 0;
    transaction = cetta_mork_bridge_space_clone(
        (CettaMorkSpaceHandle *)st->bridge_space);
    pathmap_record_elapsed(CETTA_RUNTIME_COUNTER_PATHMAP_BATCH_CLONE_NS,
                           started_ns);
    if (!transaction) {
        free(packet);
        return SPACE_BACKEND_BATCH_ERROR;
    }

    started_ns = emit_timing ? pathmap_monotonic_ns() : 0;
    bool ok = cetta_mork_bridge_space_remove_expr_bytes_batch(
        transaction, packet, packet_len, &removed);
    pathmap_record_elapsed(CETTA_RUNTIME_COUNTER_PATHMAP_BATCH_FFI_NS,
                           started_ns);
    free(packet);
    if (!ok) {
        cetta_mork_bridge_space_free(transaction);
        return SPACE_BACKEND_BATCH_ERROR;
    }

    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PATHMAP_BATCH_MUTATION_CALL);
    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_PATHMAP_BATCH_MUTATION_OCCURRENCE,
        (uint64_t)atom_count);
    if (removed != 0) {
        cetta_mork_bridge_space_free(
            (CettaMorkSpaceHandle *)st->bridge_space);
        st->bridge_space = transaction;
        st->bridge_active = true;
        pathmap_local_backend_primary_bulk_commit(s, st);
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PATHMAP_BATCH_MUTATION_PUBLICATION);
    } else {
        cetta_mork_bridge_space_free(transaction);
    }
    if (out_removed)
        *out_removed = removed;
    return SPACE_BACKEND_BATCH_APPLIED;
}

static bool pathmap_local_truncate_direct(Space *s, uint64_t new_len) {
    ImportedBridgeState *st;
    CettaMorkSpaceHandle *clone = NULL;
    uint64_t logical_len;
    bool ok = true;

    if (!s || s->match_backend.kind != SPACE_ENGINE_PATHMAP || space_is_ordered(s))
        return false;
    if (s->match_backend.pathmap.bridge.bridge_unavailable ||
        s->match_backend.pathmap.bridge.preserve_logical_order)
        return false;

    logical_len = imported_logical_len(s);
    if (new_len > logical_len)
        return false;
    if (new_len == logical_len)
        return true;

    st = &s->match_backend.pathmap.bridge;
    if (!(st->bridge_active && st->bridge_space) &&
        !pathmap_local_ensure_bridge_live(s))
        return false;
    if (!st->bridge_active || !st->bridge_space)
        return false;

    if (new_len == 0) {
        CettaMorkSpaceHandle *empty = cetta_mork_bridge_space_new_pathmap();
        if (!empty)
            return false;
        cetta_mork_bridge_space_free((CettaMorkSpaceHandle *)st->bridge_space);
        st->bridge_space = empty;
        st->bridge_active = true;
        pathmap_local_backend_primary_bulk_commit(s, st);
        return true;
    }

    if (!imported_storage_ensure_projection(s))
        return false;
    if ((uint64_t)st->projected_len != logical_len)
        return false;

    clone = cetta_mork_bridge_space_clone((CettaMorkSpaceHandle *)st->bridge_space);
    if (!clone)
        return false;

    for (CettaIndex i = st->projected_len; i > (CettaIndex)new_len; i--) {
        Arena scratch;
        uint64_t removed = 0;
        AtomId atom_id = imported_projected_atom_id_at(st, i - 1u);

        if (atom_id == CETTA_ATOM_ID_NONE) {
            ok = false;
            break;
        }

        arena_init(&scratch);
        ok = imported_bridge_remove_atom_structural(
            &scratch, clone, s->native.universe, atom_id, NULL, &removed);
        arena_free(&scratch);
        if (!ok || removed == 0) {
            ok = false;
            break;
        }
    }

    if (!ok) {
        cetta_mork_bridge_space_free(clone);
        return false;
    }

    cetta_mork_bridge_space_free((CettaMorkSpaceHandle *)st->bridge_space);
    st->bridge_space = clone;
    st->bridge_active = true;
    pathmap_local_backend_primary_bulk_commit(s, st);
    return true;
}

static void pathmap_local_note_add(Space *s, AtomId atom_id, Atom *atom,
                                   CettaIndex atom_idx) {
    ImportedBridgeState *st = &s->match_backend.pathmap.bridge;
    imported_projection_clear(st);
    /* This hook runs after the native append.  Any live bridge update below
       mirrors that same atom; otherwise native storage remains authoritative. */
    st->native_shadow_synced = true;
    /* Any native view may have acquired candidate indexes, independently of
     * whether the observer requires order. The append updates those same
     * services before either backend is queried again. */
    native_note_add(s, atom_id, atom, atom_idx);
    bool open;
    if (st->preserve_logical_order &&
        space_atom_id_requires_authored_order(s, atom_id, atom, &open)) {
        st->omitted_open_occurrences |= open;
        return;
    }
    if (st->preserve_logical_order && !st->bridge_active) {
        if (!backend_rebuild_bridge(s)) {
            st->built = false;
            st->dirty = true;
        }
        return;
    }
    if (s->native.universe && tu_has_vars(s->native.universe, atom_id)) {
        st->bridge_active = false;
        st->bridge_unavailable = true;
        if (st->built && !st->dirty) {
            if (tu_hdr(s->native.universe, atom_id)) {
                ImportedFlatBuilder b = {0};
                if (imported_flatten_atom_id(&b, s->native.universe, atom_id)) {
                    imported_bucket_push_builder(st,
                        imported_bucket_for_atom_id(st, s->native.universe, atom_id),
                        &b, atom_idx, tu_has_vars(s->native.universe, atom_id));
                    return;
                }
                free(b.items);
            }
            if (atom) {
                imported_bucket_add_entry(st, imported_bucket_for_atom(st, atom), atom, atom_idx);
                return;
            }
        }
        st->built = false;
        st->dirty = true;
        return;
    }
    if (st->bridge_unavailable) {
        if (st->built && !st->dirty) {
            if (tu_hdr(s->native.universe, atom_id)) {
                ImportedFlatBuilder b = {0};
                if (imported_flatten_atom_id(&b, s->native.universe, atom_id)) {
                    imported_bucket_push_builder(st,
                        imported_bucket_for_atom_id(st, s->native.universe, atom_id),
                        &b, atom_idx, tu_has_vars(s->native.universe, atom_id));
                    return;
                }
                free(b.items);
            }
            if (atom) {
                imported_bucket_add_entry(st, imported_bucket_for_atom(st, atom), atom, atom_idx);
                return;
            }
        }
        st->built = false;
        st->dirty = true;
        return;
    }
    if (!st->bridge_active && st->built && !st->dirty) {
        if (tu_hdr(s->native.universe, atom_id)) {
            ImportedFlatBuilder b = {0};
            if (imported_flatten_atom_id(&b, s->native.universe, atom_id)) {
                imported_bucket_push_builder(st,
                    imported_bucket_for_atom_id(st, s->native.universe, atom_id),
                    &b, atom_idx, tu_has_vars(s->native.universe, atom_id));
                return;
            }
            free(b.items);
        }
        if (atom) {
            imported_bucket_add_entry(st, imported_bucket_for_atom(st, atom), atom, atom_idx);
            return;
        }
        st->built = false;
        st->dirty = true;
        return;
    }
    if (st->bridge_active && st->bridge_space) {
        Arena scratch;
        arena_init(&scratch);
        bool ok = imported_bridge_add_atom_structural(
            &scratch, (CettaMorkSpaceHandle *)st->bridge_space, s->native.universe,
            atom_id, atom);
        arena_free(&scratch);
        if (ok) {
            imported_flat_state_clear(st);
            st->built = false;
            st->dirty = false;
            return;
        }
        imported_projection_clear(st);
        imported_flat_state_clear(st);
        st->bridge_active = false;
        st->bridge_unavailable = true;
        st->built = false;
        st->dirty = true;
        return;
    }
    if (imported_logical_len(s) <= 1u) {
        if (!pathmap_local_ensure_bridge_space(&s->match_backend.pathmap) ||
            !cetta_mork_bridge_space_clear((CettaMorkSpaceHandle *)st->bridge_space)) {
            st->built = false;
            st->dirty = true;
            return;
        }
        st->bridge_active = true;
        st->bridge_unavailable = false;
        Arena scratch;
        arena_init(&scratch);
        bool ok = imported_bridge_add_atom_structural(
            &scratch, (CettaMorkSpaceHandle *)st->bridge_space, s->native.universe,
            atom_id, atom);
        arena_free(&scratch);
        if (ok) {
            imported_flat_state_clear(st);
            st->built = false;
            st->dirty = false;
            return;
        }
        st->bridge_active = false;
        st->bridge_unavailable = true;
        st->built = false;
        st->dirty = true;
        return;
    }
    if (!backend_rebuild_bridge(s)) {
        st->built = false;
        st->dirty = true;
        return;
    }
    st->built = false;
    st->dirty = false;
}

static void pathmap_local_note_remove(Space *s) {
    ImportedBridgeState *st = &s->match_backend.pathmap.bridge;
    native_note_remove(s);
    imported_projection_clear(st);
    imported_flat_state_clear(st);
    st->bridge_active = false;
    st->bridge_unavailable = false;
    st->built = false;
    st->dirty = true;
    st->native_shadow_synced = true;
}

static void pathmap_local_free_backend(Space *s) {
    /* Imported storage may own a demand-built native candidate index too. */
    native_free(s);
    imported_state_free(&s->match_backend.pathmap.bridge);
}

static void imported_free_backend(Space *s) {
    native_free(s);
    imported_state_free(&s->match_backend.mork.bridge);
    s->match_backend.mork.attached_compiled = false;
    s->match_backend.mork.attached_count = 0;
}

static CettaIndex all_linear_candidates(Space *s, CettaIndex **out) {
    CettaIndex len = s ? s->native.len : 0;
    *out = cetta_malloc(sizeof(CettaIndex) * (len ? len : 1u));
    for (CettaIndex i = 0; i < len; i++)
        (*out)[i] = i;
    return len;
}

static void native_candidate_exact_query(Space *s, Arena *a, Atom *query,
                                         SubstMatchSet *out) {
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_PROBE);
    smset_init(out);
    if (s->native.len == 0) return;
    CettaIndex *candidates = NULL;
    bool native_index_authoritative =
        s->match_backend.kind == SPACE_ENGINE_NATIVE ||
        s->match_backend.kind == SPACE_ENGINE_NATIVE_CANDIDATE_EXACT ||
        (s->match_backend.kind == SPACE_ENGINE_PATHMAP &&
         (s->match_backend.pathmap.bridge.preserve_logical_order ||
          s->match_backend.pathmap.bridge.native_shadow_synced));
    CettaIndex ncand =
        native_index_authoritative
            ? native_candidates(s, query, &candidates)
            : all_linear_candidates(s, &candidates);
    /* A match reads a space's atoms in slot order, whichever index found
     * them; a space of an ordered kind keeps its own order. */
    if (native_index_authoritative && !space_is_ordered(s))
        ncand = sort_unique_cetta_index(candidates, ncand);
    for (CettaIndex ci = 0; ci < ncand; ci++)
        if (candidates[ci] < s->native.len)
            native_push_matched_atom(s, a, query, candidates[ci], out);
    free(candidates);
}

static void imported_epoch_query_candidates(Space *s, Arena *a, Atom *query,
                                            SubstMatchSet *out) {
    MorkImportedState *mst = mork_imported_state(s);
    ImportedBridgeState *st = mst ? &mst->bridge : NULL;
    BindingSet direct_matches;
    if (mst && mst->attached_compiled) {
        if (st->bridge_active &&
            space_match_backend_mork_query_bindings_direct(
                (CettaMorkSpaceHandle *)st->bridge_space, a, query,
                &direct_matches)) {
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_IMPORTED_BRIDGE_V2_HIT);
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ATTACHED_ACT_QUERY);
            imported_binding_set_to_exact_matches(out, &direct_matches);
            binding_set_free(&direct_matches);
            return;
        }
        Arena *persist = eval_current_persistent_arena();
        if (!space_match_backend_materialize_native_storage(s, persist ? persist : a)) {
            smset_init(out);
            return;
        }
        imported_ensure_built(s);
    }
    native_candidate_exact_query(s, a, query, out);
}

typedef struct {
    Atom *pattern;
    CettaExprIndex idx;
    CettaIndex estimate;
} ImportedConjStep;

typedef struct {
    Arena scratch;
    ImportedBridgeVarMap query_vars;
    Atom **grounded;
    char *query_text;
    bool initialized;
} ImportedPreparedConjunction;

static CettaIndex imported_pattern_estimate(Space *s, Atom *pattern) {
    ImportedBridgeState *st = backend_bridge_state(s);
    const MorkImportedState *mst = mork_imported_state_const(s);
    if (s && s->match_backend.kind == SPACE_ENGINE_PATHMAP)
        return imported_logical_len(s);
    imported_ensure_built(s);
    if (mst && mst->attached_compiled)
        return imported_logical_len(s);
    if (!st)
        return 0;
    SymbolId head = atom_head_sym(pattern);
    if (head != SYMBOL_ID_NONE)
        return (st->buckets ? st->buckets[stree_head_hash(head)].len : 0u) +
               st->wildcard.len;
    CettaIndex total = st->wildcard.len;
    for (uint32_t bi = 0; st->buckets && bi < STREE_BUCKETS; bi++)
        total += st->buckets[bi].len;
    return total;
}

static int imported_cmp_conj_step(const void *lhs, const void *rhs) {
    const ImportedConjStep *a = lhs;
    const ImportedConjStep *b = rhs;
    if (a->estimate != b->estimate)
        return (a->estimate > b->estimate) - (a->estimate < b->estimate);
    return (a->idx > b->idx) - (a->idx < b->idx);
}

static void imported_prepared_conjunction_free(
    ImportedPreparedConjunction *prepared) {
    if (!prepared || !prepared->initialized)
        return;
    imported_bridge_varmap_free(&prepared->query_vars);
    arena_free(&prepared->scratch);
    memset(prepared, 0, sizeof(*prepared));
}

/*
 * Prepare the one canonical conjunction representation consumed by indexed
 * enumeration, aggregate pushdown, and semi-naive evaluation. Keeping this
 * in one seam prevents variable-slot order and admitted query shapes from
 * drifting between those execution modes.
 */
static bool imported_prepare_conjunction(
    Space *s, Atom **patterns, CettaExprLen npatterns, const Bindings *seed,
    bool record_seed_apply, ImportedPreparedConjunction *prepared) {
    ImportedConjStep order[IMPORTED_CONJUNCTION_PATTERN_LIMIT];

    if (!prepared)
        return false;
    memset(prepared, 0, sizeof(*prepared));
    if (!s || !patterns || npatterns == 0u ||
        npatterns > IMPORTED_CONJUNCTION_PATTERN_LIMIT) {
        return false;
    }

    arena_init(&prepared->scratch);
    arena_set_hashcons(&prepared->scratch, NULL);
    imported_bridge_varmap_init(&prepared->query_vars);
    prepared->initialized = true;

    for (CettaExprIndex i = 0; i < npatterns; i++) {
        order[i].pattern = patterns[i];
        order[i].idx = i;
        order[i].estimate = imported_pattern_estimate(s, patterns[i]);
    }
    qsort(order, npatterns, sizeof(ImportedConjStep),
          imported_cmp_conj_step);

    prepared->grounded =
        arena_alloc(&prepared->scratch, sizeof(Atom *) * npatterns);
    for (CettaExprIndex i = 0; i < npatterns; i++) {
        if (seed && record_seed_apply) {
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_BINDINGS_APPLY_SPACE_CONJ_IMPORTED);
        }
        prepared->grounded[i] =
            seed ? bindings_apply_if_vars(
                       seed, &prepared->scratch, order[i].pattern)
                 : order[i].pattern;
        if (!imported_bridge_collect_vars(
                prepared->grounded[i], &prepared->query_vars)) {
            return false;
        }
    }
    if (!imported_bridge_query_var_slots_contextual_ok(
            &prepared->query_vars, false)) {
        return false;
    }

    for (CettaExprIndex i = 0; i < npatterns; i++) {
        prepared->grounded[i] =
            imported_bridge_alpha_canonicalize_query(
                &prepared->scratch, prepared->grounded[i],
                &prepared->query_vars);
        if (!prepared->grounded[i])
            return false;
    }
    prepared->query_text = imported_bridge_build_conjunction_text(
        &prepared->scratch, prepared->grounded, npatterns);
    return prepared->query_text &&
           !imported_bridge_query_text_has_internal_vars(
               prepared->query_text);
}

/* Pull one admitted flat query through the same indexed cursor used by the
   conjunction engine, but deliver each counted occurrence directly to the
   consumer.  `out_attempted` becomes true only after cursor creation: before
   that point the caller may use its oracle; afterward replay would duplicate
   an already-observed prefix. */
static bool pathmap_local_visit_bindings_indexed(
    Space *s,
    Arena *a,
    Atom *query,
    CettaMorkBindingsVisitor visitor,
    void *ctx,
    bool *out_attempted) {
    ImportedBridgeState *st;
    ImportedPreparedConjunction prepared = {0};
    CettaMorkQueryCursorHandle *cursor = NULL;
    uint8_t *packet = NULL;
    size_t packet_len = 0;
    uint64_t atom_count = 0;
    bool success = false;
    ImportedOpeningVarMap opening_vars = {0};
    Atom *patterns[1];

    if (out_attempted)
        *out_attempted = false;
    if (!s || !a || !query || !visitor || space_is_ordered(s) ||
        s->match_backend.kind != SPACE_ENGINE_PATHMAP ||
        s->match_backend.pathmap.bridge.preserve_logical_order ||
        !pathmap_indexed_single_factor_enabled()) {
        return false;
    }
    st = &s->match_backend.pathmap.bridge;
    if (!pathmap_local_ensure_bridge_live(s) || !st->bridge_space)
        return false;

    patterns[0] = query;
    if (!imported_prepare_conjunction(
            s, patterns, 1u, NULL, false, &prepared)) {
        goto cleanup;
    }
    if (!cetta_mork_bridge_query_cursor_new_indexed_multi_ref_v4(
            (CettaMorkSpaceHandle *)st->bridge_space,
            (const uint8_t *)prepared.query_text,
            strlen(prepared.query_text), &cursor)) {
        goto cleanup;
    }
    {
        bool atoms_available = false;
        if (!pathmap_indexed_cursor_atoms_available(
                cursor, &atoms_available) || !atoms_available) {
            pathmap_record_indexed_query_stats(cursor);
            cetta_mork_bridge_query_cursor_free(cursor);
            cursor = NULL;
            goto cleanup;
        }
    }
    if (out_attempted)
        *out_attempted = true;

    success = true;
    while (success) {
        packet = NULL;
        packet_len = 0;
        atom_count = 0;
        if (!cetta_mork_bridge_query_cursor_next(
                cursor, IMPORTED_MORK_QUERY_ATOM_BATCH_ATOMS,
                IMPORTED_MORK_QUERY_ATOM_BATCH_BYTES,
                &packet, &packet_len, &atom_count)) {
            success = false;
            cetta_mork_bridge_bytes_free(packet, packet_len);
            packet = NULL;
            packet_len = 0;
            break;
        }
        if (atom_count == 0) {
            success = packet_len == 0;
            cetta_mork_bridge_bytes_free(packet, packet_len);
            packet = NULL;
            packet_len = 0;
            break;
        }
        success = imported_bridge_visit_indexed_cursor_packet(
            a, packet, packet_len, atom_count, 1u,
            &prepared.query_vars, NULL, true, &opening_vars,
            visitor, ctx, false);
        cetta_mork_bridge_bytes_free(packet, packet_len);
        packet = NULL;
        packet_len = 0;
    }

cleanup:
    imported_opening_var_map_free(&opening_vars);
    cetta_mork_bridge_bytes_free(packet, packet_len);
    if (cursor) {
        pathmap_record_indexed_query_stats(cursor);
        cetta_mork_bridge_query_cursor_free(cursor);
    }
    imported_prepared_conjunction_free(&prepared);
    return success;
}

static SpaceMatchPullVisitResult
pathmap_local_visit_conjunction_indexed(
    Space *s,
    Arena *a,
    Atom **patterns,
    CettaExprLen npatterns,
    const Bindings *seed,
    CettaMorkBindingsVisitor visitor,
    void *ctx) {
    ImportedBridgeState *st;
    ImportedPreparedConjunction prepared = {0};
    CettaMorkQueryCursorHandle *cursor = NULL;
    uint8_t *packet = NULL;
    size_t packet_len = 0;
    uint64_t atom_count = 0;
    SpaceMatchPullVisitResult result = SPACE_MATCH_PULL_VISIT_DECLINED;
    ImportedOpeningVarMap opening_vars = {0};

    if (!s || !a || !patterns || npatterns == 0u || !visitor ||
        space_is_ordered(s) ||
        s->match_backend.kind != SPACE_ENGINE_PATHMAP ||
        s->match_backend.pathmap.bridge.preserve_logical_order ||
        !pathmap_indexed_query_enabled()) {
        return SPACE_MATCH_PULL_VISIT_DECLINED;
    }
    if (imported_logical_len(s) == 0)
        return SPACE_MATCH_PULL_VISIT_COMPLETE;

    st = &s->match_backend.pathmap.bridge;
    if (!pathmap_local_ensure_bridge_live(s) || !st->bridge_space)
        return SPACE_MATCH_PULL_VISIT_DECLINED;
    if (!imported_prepare_conjunction(
            s, patterns, npatterns, seed, true, &prepared)) {
        goto cleanup;
    }
    if (!cetta_mork_bridge_query_cursor_new_indexed_multi_ref_v4(
            (CettaMorkSpaceHandle *)st->bridge_space,
            (const uint8_t *)prepared.query_text,
            strlen(prepared.query_text), &cursor)) {
        goto cleanup;
    }
    {
        bool atoms_available = false;
        if (!pathmap_indexed_cursor_atoms_available(
                cursor, &atoms_available) || !atoms_available) {
            pathmap_record_indexed_query_stats(cursor);
            cetta_mork_bridge_query_cursor_free(cursor);
            cursor = NULL;
            goto cleanup;
        }
    }
    {
        bool pure_residual = false;
        if (npatterns > 1u &&
            pathmap_indexed_cursor_is_pure_residual(
                cursor, &pure_residual) &&
            pure_residual) {
            pathmap_record_indexed_query_stats(cursor);
            cetta_mork_bridge_query_cursor_free(cursor);
            cursor = NULL;
            goto cleanup;
        }
    }

    /* Cursor admission is the no-replay boundary.  Each compact atom carries
       the exact factor multiplicities; expand those occurrences directly to
       the consumer instead of first allocating a BindingSet of identical
       environments. */
    result = SPACE_MATCH_PULL_VISIT_COMPLETE;
    for (;;) {
        packet = NULL;
        packet_len = 0;
        atom_count = 0;
        if (!cetta_mork_bridge_query_cursor_next(
                cursor, IMPORTED_MORK_QUERY_ATOM_BATCH_ATOMS,
                IMPORTED_MORK_QUERY_ATOM_BATCH_BYTES,
                &packet, &packet_len, &atom_count)) {
            result = SPACE_MATCH_PULL_VISIT_TERMINATED;
            break;
        }
        if (atom_count == 0) {
            if (packet_len != 0)
                result = SPACE_MATCH_PULL_VISIT_TERMINATED;
            break;
        }
        if (!imported_bridge_visit_indexed_cursor_packet(
                a, packet, packet_len, atom_count, npatterns,
                &prepared.query_vars, seed, true, &opening_vars,
                visitor, ctx, false)) {
            result = SPACE_MATCH_PULL_VISIT_TERMINATED;
            break;
        }
        cetta_mork_bridge_bytes_free(packet, packet_len);
        packet = NULL;
        packet_len = 0;
    }

cleanup:
    imported_opening_var_map_free(&opening_vars);
    cetta_mork_bridge_bytes_free(packet, packet_len);
    if (cursor) {
        pathmap_record_indexed_query_stats(cursor);
        cetta_mork_bridge_query_cursor_free(cursor);
    }
    imported_prepared_conjunction_free(&prepared);
    if (result == SPACE_MATCH_PULL_VISIT_DECLINED)
        space_match_backend_clear_error();
    return result;
}

/* Atoms of patterns[index..] under `current`, depth first: the same atoms,
 * in the same order, as extending every partial atom stage by stage, without
 * keeping the partial atoms of a stage. */
static bool space_query_conjunction_atoms(Space *s, Arena *a, Atom **patterns,
                                         CettaExprLen npatterns,
                                         CettaExprIndex index,
                                         const Bindings *current,
                                         BindingSet *out) {
    if (index == npatterns) {
        if (binding_set_push(out, current))
            return true;
        space_match_backend_set_error(SPACE_MATCH_BACKEND_ERROR_PACKET_TOO_LARGE);
        return false;
    }
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_BINDINGS_APPLY_SPACE_CONJ_DEFAULT);
    Atom *grounded = bindings_apply_if_vars(current, a, patterns[index]);
    SubstMatchSet smr;
    smset_init(&smr);
    space_subst_query(s, a, grounded, &smr);
    bool success = true;
    for (CettaIndex mi = 0; success && mi < smr.len; mi++) {
        Bindings merged;
        if (!space_subst_match_with_seed(s, grounded, &smr.items[mi],
                                         current, a, &merged))
            continue;
        success = space_query_conjunction_atoms(s, a, patterns, npatterns,
                                               index + 1u, &merged, out);
        bindings_free(&merged);
    }
    smset_free(&smr);
    return success;
}

static void space_query_conjunction_default(Space *s, Arena *a,
                                            Atom **patterns, CettaExprLen npatterns,
                                            const Bindings *seed, BindingSet *out) {
    binding_set_init(out);
    Bindings empty;
    bindings_init(&empty);
    if (!space_query_conjunction_atoms(s, a, patterns, npatterns, 0u,
                                      seed ? seed : &empty, out)) {
        binding_set_free(out);
        binding_set_init(out);
    }
    bindings_free(&empty);
}

static bool
imported_bridge_query_conjunction_fast(Space *s, Arena *a,
                                       Atom **patterns, CettaExprLen npatterns,
                                       const Bindings *seed,
                                       BindingSet *out,
                                       bool indexed_only) {
    if (!s || space_is_ordered(s))
        return false;
    if (npatterns == 0) {
        binding_set_init(out);
        if (seed)
            return binding_set_push(out, seed);
        Bindings unit;
        bindings_init(&unit);
        bool ok = binding_set_push(out, &unit);
        bindings_free(&unit);
        return ok;
    }
    ImportedPreparedConjunction prepared = {0};
    binding_set_init(out);

    bool success = true;
    uint8_t *packet = NULL;
    size_t packet_len = 0;
    uint64_t atom_count = 0;
    CettaMorkQueryCursorHandle *query_cursor = NULL;
    ImportedOpeningVarMap opening_vars = {0};

    if (!imported_prepare_conjunction(
            s, patterns, npatterns, seed, true, &prepared)) {
        success = false;
        goto cleanup;
    }

    if (pathmap_indexed_factor_count_enabled(npatterns) &&
        cetta_mork_bridge_query_cursor_new_indexed_multi_ref_v4(
            (CettaMorkSpaceHandle *)backend_bridge_state(s)->bridge_space,
            (const uint8_t *)prepared.query_text,
            strlen(prepared.query_text), &query_cursor)) {
        bool pure_residual = false;
        bool atoms_available = false;
        if (!pathmap_indexed_cursor_atoms_available(
                query_cursor, &atoms_available) || !atoms_available) {
            pathmap_record_indexed_query_stats(query_cursor);
            cetta_mork_bridge_query_cursor_free(query_cursor);
            query_cursor = NULL;
            success = false;
            goto cleanup;
        }
        if (npatterns > 1u &&
            pathmap_indexed_cursor_is_pure_residual(
                query_cursor, &pure_residual) &&
            pure_residual) {
            pathmap_record_indexed_query_stats(query_cursor);
            cetta_mork_bridge_query_cursor_free(query_cursor);
            query_cursor = NULL;
            success = false;
            goto cleanup;
        }
        while (success) {
            packet = NULL;
            packet_len = 0;
            atom_count = 0;
            if (!cetta_mork_bridge_query_cursor_next(
                    query_cursor, IMPORTED_MORK_QUERY_ATOM_BATCH_ATOMS,
                    IMPORTED_MORK_QUERY_ATOM_BATCH_BYTES, &packet, &packet_len,
                    &atom_count)) {
                success = false;
                cetta_mork_bridge_bytes_free(packet, packet_len);
                break;
            }
            if (atom_count == 0) {
                success = packet_len == 0;
                cetta_mork_bridge_bytes_free(packet, packet_len);
                break;
            }
            success = imported_bridge_visit_indexed_cursor_packet(
                a, packet, packet_len, atom_count, npatterns,
                &prepared.query_vars, seed, true, &opening_vars,
                mork_query_collect_bindings, out, false);
            cetta_mork_bridge_bytes_free(packet, packet_len);
        }
        pathmap_record_indexed_query_stats(query_cursor);
        cetta_mork_bridge_query_cursor_free(query_cursor);
        query_cursor = NULL;
        goto cleanup;
    }
    space_match_backend_clear_error();
    if (indexed_only) {
        success = false;
        goto cleanup;
    }

    if (cetta_mork_bridge_space_query_contextual_solutions(
            (CettaMorkSpaceHandle *)backend_bridge_state(s)->bridge_space,
            (const uint8_t *)prepared.query_text,
            strlen(prepared.query_text),
            &packet, &packet_len, &atom_count)) {
        success = imported_bridge_visit_contextual_query_atoms_packet(
            a, packet, packet_len, atom_count, &prepared.query_vars, seed,
            true, NULL, mork_query_collect_bindings, out);
        goto cleanup;
    }
    cetta_mork_bridge_bytes_free(packet, packet_len);
    packet = NULL;
    packet_len = 0;
    atom_count = 0;

    if (cetta_mork_bridge_query_cursor_new_multi_ref_v3(
            (CettaMorkSpaceHandle *)backend_bridge_state(s)->bridge_space,
            (const uint8_t *)prepared.query_text,
            strlen(prepared.query_text), &query_cursor)) {
        while (success) {
            packet = NULL;
            packet_len = 0;
            atom_count = 0;
            if (!cetta_mork_bridge_query_cursor_next(
                    query_cursor, IMPORTED_MORK_QUERY_ATOM_BATCH_ATOMS,
                    IMPORTED_MORK_QUERY_ATOM_BATCH_BYTES, &packet, &packet_len,
                    &atom_count)) {
                success = false;
                cetta_mork_bridge_bytes_free(packet, packet_len);
                break;
            }
            if (atom_count == 0) {
                success = packet_len == 0;
                cetta_mork_bridge_bytes_free(packet, packet_len);
                break;
            }
            success = imported_bridge_visit_multi_ref_v3_packet(
                a, packet, packet_len, atom_count, npatterns,
                &prepared.query_vars, seed, true, mork_query_collect_bindings,
                out, false);
            cetta_mork_bridge_bytes_free(packet, packet_len);
        }
        cetta_mork_bridge_query_cursor_free(query_cursor);
        query_cursor = NULL;
        goto cleanup;
    }

    if (!cetta_mork_bridge_space_query_bindings_multi_ref_v3(
            (CettaMorkSpaceHandle *)backend_bridge_state(s)->bridge_space,
            (const uint8_t *)prepared.query_text,
            strlen(prepared.query_text),
            &packet, &packet_len, &atom_count)) {
        success = false;
        goto cleanup;
    }

    success = imported_bridge_visit_multi_ref_v3_packet(
        a, packet, packet_len, atom_count, npatterns, &prepared.query_vars,
        seed, true, mork_query_collect_bindings, out, false);

cleanup:
    imported_opening_var_map_free(&opening_vars);
    if (query_cursor)
        cetta_mork_bridge_query_cursor_free(query_cursor);
    if (!success) {
        binding_set_free(out);
        binding_set_init(out);
    }
    cetta_mork_bridge_bytes_free(packet, packet_len);
    imported_prepared_conjunction_free(&prepared);
    return success;
}

/* With an exact-ground stored frontier, a closed structural lookup is the
   relational match count. Counted storage already owns the multiplicity;
   neither decoded answers nor a second query index are needed. */
static bool pathmap_local_count_ground(
    Space *s, Arena *scratch, Atom *pattern,
    uint64_t *count, CettaIndex *examined) {
    if (!s || !scratch || !pattern || !count || !examined ||
        s->match_backend.kind != SPACE_ENGINE_PATHMAP ||
        space_is_ordered(s) || s->overlay_base ||
        s->match_backend.pathmap.bridge.preserve_logical_order ||
        s->native.has_non_exact_atoms_dirty || s->native.has_non_exact_atoms ||
        !space_atom_is_exact_indexable(pattern) ||
        atom_contains_he_promotable_number(pattern)) {
        return false;
    }
    ImportedBridgeState *st = &s->match_backend.pathmap.bridge;
    if (!pathmap_local_ensure_bridge_live(s) || !st->bridge_space)
        return false;

    uint8_t *packet = NULL;
    size_t packet_len = 0u;
    uint8_t *expr = NULL;
    size_t expr_len = 0u;
    const char *encode_error = NULL;
    bool ok = cetta_mm2_atom_to_bridge_expr_packet(
        scratch, pattern, &packet, &packet_len, &encode_error);
    if (ok) {
        ok = cetta_mork_bridge_space_normalize_expr_packet(
            st->bridge_space, packet, packet_len, &expr, &expr_len);
    }
    free(packet);
    if (ok) {
        ok = cetta_mork_bridge_space_count_expr_bytes(
            st->bridge_space, expr, expr_len, count);
    }
    cetta_mork_bridge_bytes_free(expr, expr_len);
    if (ok)
        *examined = 0u;
    else
        space_match_backend_clear_error();
    return ok;
}

static bool pathmap_local_count_ground_view(
    Space *s, Arena *scratch, const CettaGsltTermViewV1 *view,
    CettaGsltTermViewOpenBindingObservationV1 open_bindings,
    uint64_t *count, CettaIndex *examined) {
    if (!view || !view->source ||
        !cetta_gslt_term_view_open_binding_observation_valid_v1(open_bindings))
        return false;
    Atom *source = view->source;
    if (!atom_has_vars(source))
        return pathmap_local_count_ground(s, scratch, source, count, examined);

    enum { INLINE_COORDINATES = 16u };
    Atom *coordinates[INLINE_COORDINATES];
    if (source->kind != ATOM_EXPR || source->expr.len > INLINE_COORDINATES ||
        !cetta_gslt_term_view_project_expression_coordinates_v1(
            view, CETTA_GSLT_TERM_VIEW_OPEN_BINDINGS_OBSERVED_V1,
            coordinates, source->expr.len)) {
        return false;
    }
    Atom *resolved = atom_expr(scratch, coordinates, source->expr.len);
    return pathmap_local_count_ground(s, scratch, resolved, count, examined);
}

static bool pathmap_local_count_conjunction(
    Space *s, Arena *a, Atom **patterns, CettaExprLen npatterns,
    const Bindings *seed, uint64_t *out_count) {
    ImportedBridgeState *st;
    ImportedPreparedConjunction prepared = {0};
    CettaMorkQueryCursorHandle *query_cursor = NULL;
    bool success = false;

    if (out_count)
        *out_count = 0u;
    if (!s || !a || !patterns || !out_count ||
        space_is_ordered(s) ||
        s->match_backend.kind != SPACE_ENGINE_PATHMAP ||
        npatterns == 0u ||
        !pathmap_indexed_factor_count_enabled(npatterns) ||
        npatterns > IMPORTED_CONJUNCTION_PATTERN_LIMIT) {
        return false;
    }
    st = &s->match_backend.pathmap.bridge;
    if (st->preserve_logical_order &&
        !pathmap_mirror_covers_patterns(s, patterns, npatterns))
        return false;
    if (!pathmap_local_ensure_bridge_live(s) || !st->bridge_space ||
        (st->preserve_logical_order && st->omitted_open_occurrences))
        return false;

    if (!imported_prepare_conjunction(
            s, patterns, npatterns, seed, false, &prepared)) {
        goto cleanup;
    }
    if (seed && st->preserve_logical_order &&
        !pathmap_mirror_covers_patterns(s, prepared.grounded, npatterns))
        goto cleanup;
    if (!cetta_mork_bridge_query_cursor_new_indexed_multi_ref_v4(
            (CettaMorkSpaceHandle *)st->bridge_space,
            (const uint8_t *)prepared.query_text,
            strlen(prepared.query_text),
            &query_cursor)) {
        goto cleanup;
    }
    if (!cetta_mork_bridge_query_cursor_count_remaining(
            query_cursor, out_count)) {
        goto cleanup;
    }
    success = true;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PATHMAP_INDEXED_COUNT_PUSHDOWN);

cleanup:
    if (query_cursor) {
        pathmap_record_indexed_query_stats(query_cursor);
        cetta_mork_bridge_query_cursor_free(query_cursor);
    }
    imported_prepared_conjunction_free(&prepared);
    if (!success) {
        *out_count = 0u;
        space_match_backend_clear_error();
    }
    return success;
}

typedef struct {
    ImportedPreparedConjunction prepared;
    CettaMorkSpaceHandle *delta;
    CettaMorkQueryCursorHandle *cursor;
    CettaExprLen factor_count;
} PathmapSemiNaiveQuery;

static void pathmap_semi_naive_query_close(PathmapSemiNaiveQuery *query) {
    if (!query)
        return;
    if (query->cursor) {
        pathmap_record_indexed_query_stats(query->cursor);
        cetta_mork_bridge_query_cursor_free(query->cursor);
    }
    if (query->delta)
        cetta_mork_bridge_space_free(query->delta);
    imported_prepared_conjunction_free(&query->prepared);
    memset(query, 0, sizeof(*query));
}

static bool pathmap_semi_naive_query_open(
    Space *known, Space *old, Atom **patterns, CettaExprLen npatterns,
    const Bindings *seed, PathmapSemiNaiveQuery *query) {
    ImportedBridgeState *known_state;
    ImportedBridgeState *old_state;

    if (!query)
        return false;
    memset(query, 0, sizeof(*query));
    if (!known || !old || known == old || !patterns || npatterns == 0u ||
        npatterns > IMPORTED_CONJUNCTION_PATTERN_LIMIT ||
        known->overlay_base || old->overlay_base ||
        space_is_ordered(known) || space_is_ordered(old) ||
        known->match_backend.kind != SPACE_ENGINE_PATHMAP ||
        old->match_backend.kind != SPACE_ENGINE_PATHMAP ||
        !pathmap_indexed_query_enabled()) {
        return false;
    }
    if (!pathmap_local_ensure_bridge_live(known) ||
        !pathmap_local_ensure_bridge_live(old)) {
        goto decline;
    }
    known_state = &known->match_backend.pathmap.bridge;
    old_state = &old->match_backend.pathmap.bridge;
    if (!known_state->bridge_space || !old_state->bridge_space)
        goto decline;

    query->delta = cetta_mork_bridge_space_monotone_delta(
        (CettaMorkSpaceHandle *)known_state->bridge_space,
        (CettaMorkSpaceHandle *)old_state->bridge_space);
    if (!query->delta)
        goto decline;
    if (!imported_prepare_conjunction(
            known, patterns, npatterns, seed, true, &query->prepared)) {
        goto decline;
    }
    if (!cetta_mork_bridge_query_cursor_new_indexed_semi_naive_multi_ref_v4(
            (CettaMorkSpaceHandle *)known_state->bridge_space,
            (CettaMorkSpaceHandle *)old_state->bridge_space,
            query->delta,
            (const uint8_t *)query->prepared.query_text,
            strlen(query->prepared.query_text), &query->cursor)) {
        goto decline;
    }
    query->factor_count = npatterns;
    return true;

decline:
    pathmap_semi_naive_query_close(query);
    space_match_backend_clear_error();
    return false;
}

bool space_match_backend_visit_conjunction_semi_naive(
    Space *known, Space *old, Arena *a, Atom **patterns,
    CettaExprLen npatterns, const Bindings *seed,
    CettaMorkBindingsVisitor visitor, void *ctx) {
    space_dense_settle_for_patterns(known, patterns, npatterns);
    space_dense_settle_for_patterns(old, patterns, npatterns);
    PathmapSemiNaiveQuery query;
    uint8_t *packet = NULL;
    size_t packet_len = 0;
    uint64_t atom_count = 0;
    bool success = true;

    if (!a || !visitor ||
        !pathmap_semi_naive_query_open(
            known, old, patterns, npatterns, seed, &query)) {
        return false;
    }

    while (success) {
        packet = NULL;
        packet_len = 0;
        atom_count = 0;
        if (!cetta_mork_bridge_query_cursor_next(
                query.cursor, IMPORTED_MORK_QUERY_ATOM_BATCH_ATOMS,
                IMPORTED_MORK_QUERY_ATOM_BATCH_BYTES, &packet, &packet_len,
                &atom_count)) {
            success = false;
        } else if (atom_count == 0) {
            success = packet_len == 0;
            cetta_mork_bridge_bytes_free(packet, packet_len);
            packet = NULL;
            packet_len = 0;
            break;
        } else {
            success = imported_bridge_visit_multi_ref_v3_packet(
                a, packet, packet_len, atom_count, query.factor_count,
                &query.prepared.query_vars, seed, true, visitor, ctx, false);
        }
        cetta_mork_bridge_bytes_free(packet, packet_len);
        packet = NULL;
        packet_len = 0;
    }
    cetta_mork_bridge_bytes_free(packet, packet_len);
    pathmap_semi_naive_query_close(&query);
    return success;
}

bool space_match_backend_count_conjunction_semi_naive(
    Space *known, Space *old, Arena *a, Atom **patterns,
    CettaExprLen npatterns, const Bindings *seed, uint64_t *out_count) {
    space_dense_settle_for_patterns(known, patterns, npatterns);
    space_dense_settle_for_patterns(old, patterns, npatterns);
    PathmapSemiNaiveQuery query;
    bool success;

    if (out_count)
        *out_count = 0u;
    if (!a || !out_count ||
        !pathmap_semi_naive_query_open(
            known, old, patterns, npatterns, seed, &query)) {
        return false;
    }
    success = cetta_mork_bridge_query_cursor_count_remaining(
        query.cursor, out_count);
    if (success) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PATHMAP_INDEXED_COUNT_PUSHDOWN);
    } else {
        *out_count = 0u;
    }
    pathmap_semi_naive_query_close(&query);
    return success;
}

static void imported_query_conjunction_flat(Space *s, Arena *a, Atom **patterns,
                                            CettaExprLen npatterns, const Bindings *seed,
                                            BindingSet *out) {
    bool success = true;
    if (npatterns == 0) {
        binding_set_init(out);
        if (seed) {
            if (!binding_set_push(out, seed))
                space_match_backend_set_error(
                    SPACE_MATCH_BACKEND_ERROR_PACKET_TOO_LARGE);
        } else {
            Bindings unit;
            bindings_init(&unit);
            if (!binding_set_push(out, &unit))
                space_match_backend_set_error(
                    SPACE_MATCH_BACKEND_ERROR_PACKET_TOO_LARGE);
            bindings_free(&unit);
        }
        return;
    }

    imported_ensure_built_flat(s);
    ImportedConjStep order[IMPORTED_CONJUNCTION_PATTERN_LIMIT];
    if (npatterns > IMPORTED_CONJUNCTION_PATTERN_LIMIT) {
        space_query_conjunction_default(s, a, patterns, npatterns, seed, out);
        return;
    }
    for (CettaExprIndex i = 0; i < npatterns; i++) {
        order[i].pattern = patterns[i];
        order[i].idx = i;
        order[i].estimate = imported_pattern_estimate(s, patterns[i]);
    }
    qsort(order, npatterns, sizeof(ImportedConjStep), imported_cmp_conj_step);

    BindingSet cur;
    binding_set_init(&cur);
    if (seed) {
        if (!binding_set_push(&cur, seed))
            success = false;
    } else {
        Bindings empty;
        bindings_init(&empty);
        if (!binding_set_push(&cur, &empty))
            success = false;
        bindings_free(&empty);
    }
    if (!success) {
        space_match_backend_set_error(SPACE_MATCH_BACKEND_ERROR_PACKET_TOO_LARGE);
        binding_set_free(&cur);
        binding_set_init(out);
        return;
    }

    for (CettaExprIndex pi = 0; pi < npatterns && success; pi++) {
        BindingSet next;
        binding_set_init(&next);
        for (CettaIndex bi = 0; bi < cur.len; bi++) {
            Atom *grounded = bindings_apply_if_vars(&cur.items[bi], a, order[pi].pattern);
            SubstMatchSet smr;
            smset_init(&smr);
            space_subst_query(s, a, grounded, &smr);
            for (CettaIndex mi = 0; mi < smr.len; mi++) {
                Bindings merged;
                if (space_subst_match_with_seed(s, grounded, &smr.items[mi],
                                                &cur.items[bi], a, &merged)) {
                    if (!binding_set_push_move(&next, &merged)) {
                        space_match_backend_set_error(SPACE_MATCH_BACKEND_ERROR_PACKET_TOO_LARGE);
                        success = false;
                        bindings_free(&merged);
                        break;
                    }
                    bindings_free(&merged);
                }
            }
            smset_free(&smr);
            if (!success)
                break;
        }
        binding_set_free(&cur);
        if (!success) {
            binding_set_free(&next);
            binding_set_init(out);
            return;
        }
        cur = next;
        if (cur.len == 0) break;
    }
    *out = cur;
}

static void imported_query_conjunction(Space *s, Arena *a, Atom **patterns,
                                       CettaExprLen npatterns, const Bindings *seed,
                                       BindingSet *out) {
    ImportedBridgeState *st = backend_bridge_state(s);
    MorkImportedState *mst = mork_imported_state(s);
    imported_ensure_built(s);
    if (!backend_uses_bridge_adapter(s)) {
        imported_query_conjunction_flat(s, a, patterns, npatterns, seed, out);
        return;
    }
    if (st && st->bridge_active) {
        if (imported_bridge_query_conjunction_fast(
                s, a, patterns, npatterns, seed, out, false)) {
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_IMPORTED_BRIDGE_V3_HIT);
            if (mst && mst->attached_compiled)
                cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_ATTACHED_ACT_QUERY);
            return;
        }
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_IMPORTED_BRIDGE_V3_FALLBACK);
        if (mst && mst->attached_compiled) {
            if (!space_match_backend_materialize_native_storage(
                    s, eval_current_persistent_arena() ? eval_current_persistent_arena() : a)) {
                binding_set_init(out);
                return;
            }
            imported_ensure_built(s);
        }
        space_query_conjunction_default(s, a, patterns, npatterns, seed, out);
        return;
    }
    imported_query_conjunction_flat(s, a, patterns, npatterns, seed, out);
}

static const SpaceMatchBackendOps NATIVE_BACKEND_OPS = {
    .name = "native-subst-tree",
    .laws = SPACE_LAWS_LOG,
    .store_atom_direct = NULL,
    .store_atom_id_direct = NULL,
    .store_atom_ids_batch_direct = NULL,
    .remove_atom_id_direct = NULL,
    .remove_atom_direct = NULL,
    .remove_atom_ids_batch_direct = NULL,
    .truncate_direct = NULL,
    .logical_len = shadow_storage_logical_len,
    .get_atom_id_at = shadow_storage_get_atom_id_at,
    .get_at = shadow_storage_get_at,
    .materialize_native_storage = native_materialize_native_storage,
    .supports_direct_bindings = true,
    .free = native_free,
    .note_add = native_note_add,
    .note_remove = native_note_remove,
    .transport_stable_occurrence_coordinates =
        native_transport_stable_occurrence_coordinates,
    .candidates = native_candidates,
    .count_flat_linear = native_count_flat_linear,
    .count_flat_linear_view = native_count_flat_linear_view,
    .count_conjunction = native_count_conjunction,
    .query = native_query,
    .query_conjunction = NULL,
};

static const SpaceMatchBackendOps NATIVE_CANDIDATE_EXACT_BACKEND_OPS = {
    .name = "native-candidate-exact",
    .laws = SPACE_LAWS_LOG,
    .store_atom_direct = NULL,
    .store_atom_id_direct = NULL,
    .store_atom_ids_batch_direct = NULL,
    .remove_atom_id_direct = NULL,
    .remove_atom_direct = NULL,
    .remove_atom_ids_batch_direct = NULL,
    .truncate_direct = NULL,
    .logical_len = shadow_storage_logical_len,
    .get_atom_id_at = shadow_storage_get_atom_id_at,
    .get_at = shadow_storage_get_at,
    .materialize_native_storage = native_materialize_native_storage,
    .supports_direct_bindings = true,
    .free = native_free,
    .note_add = native_note_add,
    .note_remove = native_note_remove,
    .transport_stable_occurrence_coordinates =
        native_transport_stable_occurrence_coordinates,
    .candidates = native_candidates,
    .count_flat_linear = native_count_flat_linear,
    .count_flat_linear_view = native_count_flat_linear_view,
    .count_conjunction = native_count_conjunction,
    .query = native_candidate_exact_query,
    .query_conjunction = NULL,
};

/* Generic SPACE_ENGINE_PATHMAP stays local to CeTTa-owned atoms. */
static const SpaceMatchBackendOps PATHMAP_BACKEND_OPS = {
    .name = "pathmap",
    .laws = SPACE_LAWS_BAG,
    .store_atom_direct = pathmap_local_store_atom_direct,
    .store_atom_id_direct = pathmap_local_store_atom_id_direct,
    .store_atom_ids_batch_direct = pathmap_local_store_atom_ids_batch_direct,
    .remove_atom_id_direct = pathmap_local_remove_atom_id_direct,
    .remove_atom_direct = pathmap_local_remove_atom_direct,
    .remove_atom_ids_batch_direct = pathmap_local_remove_atom_ids_batch_direct,
    .truncate_direct = pathmap_local_truncate_direct,
    .logical_len = imported_storage_logical_len,
    .get_atom_id_at = imported_storage_get_atom_id_at,
    .get_at = imported_storage_get_at,
    .materialize_native_storage = pathmap_materialize_native_storage,
    .supports_direct_bindings = true,
    .free = pathmap_local_free_backend,
    .note_add = pathmap_local_note_add,
    .note_remove = pathmap_local_note_remove,
    .candidates = pathmap_local_candidates,
    .count_flat_linear = pathmap_local_count_ground,
    .count_flat_linear_view = pathmap_local_count_ground_view,
    .count_conjunction = pathmap_local_count_conjunction,
    .query = pathmap_local_query,
    .query_conjunction = pathmap_local_query_conjunction,
};

/* Explicit MORK spaces keep the bridge-backed imported lane. */
static const SpaceMatchBackendOps MORK_BRIDGE_BACKEND_OPS = {
    .name = "mork",
    .laws = SPACE_LAWS_BAG,
    .store_atom_direct = NULL,
    .store_atom_id_direct = NULL,
    .store_atom_ids_batch_direct = NULL,
    .remove_atom_id_direct = NULL,
    .remove_atom_direct = NULL,
    .remove_atom_ids_batch_direct = NULL,
    .truncate_direct = NULL,
    .logical_len = imported_storage_logical_len,
    .get_atom_id_at = imported_storage_get_atom_id_at,
    .get_at = imported_storage_get_at,
    .materialize_native_storage = mork_materialize_native_storage,
    .supports_direct_bindings = true,
    .free = imported_free_backend,
    .note_add = imported_note_add,
    .note_remove = imported_note_remove,
    .candidates = imported_candidates,
    .query = imported_query,
    .query_conjunction = imported_query_conjunction,
};

static const SpaceMatchBackendOps *space_engine_ops(SpaceEngine engine) {
    switch (engine) {
    case SPACE_ENGINE_SOURCE:
        return NULL; /* installed only by its source owner */
    case SPACE_ENGINE_NATIVE:
        return &NATIVE_BACKEND_OPS;
    case SPACE_ENGINE_NATIVE_CANDIDATE_EXACT:
        return &NATIVE_CANDIDATE_EXACT_BACKEND_OPS;
    case SPACE_ENGINE_PATHMAP:
        return &PATHMAP_BACKEND_OPS;
    case SPACE_ENGINE_MORK:
        return &MORK_BRIDGE_BACKEND_OPS;
    }
    return NULL;
}

void space_match_backend_init(Space *s) {
    s->match_backend.kind = SPACE_ENGINE_NATIVE;
    s->match_backend.ops = &NATIVE_BACKEND_OPS;
    s->match_backend.native = (SpaceMatchNativeState){0};
    memset(&s->match_backend.pathmap, 0, sizeof(s->match_backend.pathmap));
    memset(&s->match_backend.mork, 0, sizeof(s->match_backend.mork));
    s->match_backend.source = NULL;
}

void space_match_backend_free(Space *s) {
    if (s->match_backend.ops && s->match_backend.ops->free)
        s->match_backend.ops->free(s);
}

bool space_engine_carries(SpaceEngine engine, SpaceKind kind) {
    const SpaceMatchBackendOps *ops = space_engine_ops(engine);
    const SpaceKindPlan *plan = (unsigned)kind < SPACE_KIND_COUNT
        ? &space_kind_plans[kind] : NULL;
    return ops && plan && (plan->laws != SPACE_LAWS_LOG ||
                           ops->laws == SPACE_LAWS_LOG) &&
           (!plan->native_only || !space_engine_uses_pathmap(engine));
}

bool space_match_backend_accepts_space(const Space *s, SpaceEngine kind) {
    return s && space_engine_carries(kind, s->kind);
}

bool space_match_backend_try_set(Space *s, SpaceEngine kind) {
    CETTA_SCOPED_SPACE_WRITE(transition, s);
    /* A captured source has no native shadow to convert. Reconfiguration
     * would discard its rows and change an immutable view into a writer. */
    if (s && s->match_backend.kind == SPACE_ENGINE_SOURCE) {
        space_match_backend_set_error(SPACE_MATCH_BACKEND_ERROR_READ_ONLY);
        return false;
    }
    if (!space_prepare_proof_read(s, NULL)) return false;
    if (!space_match_backend_accepts_space(s, kind) ||
        space_match_backend_unavailable_reason(kind))
        return false;
    const SpaceMatchBackendOps *ops = space_engine_ops(kind);
    if (!ops)
        return false;
    if (s && s->match_backend.kind != kind &&
        s->match_backend.ops &&
        s->match_backend.ops->materialize_native_storage &&
        (s->match_backend.kind == SPACE_ENGINE_PATHMAP ||
         s->match_backend.kind == SPACE_ENGINE_MORK)) {
        Arena *persistent = eval_current_persistent_arena();
        if (!s->match_backend.ops->materialize_native_storage(s, persistent))
            return false;
    }
    bool changed=s->match_backend.kind!=kind || s->match_backend.ops!=ops;
    if(changed)space_read_view_invalidate(s);
    space_match_backend_free(s);
    space_match_backend_init(s);
    s->match_backend.kind = kind;
    s->match_backend.ops = ops;
    return true;
}

bool space_match_backend_needs_atom_on_add(const Space *s, AtomId atom_id) {
    if (!s)
        return false;
    switch (s->match_backend.kind) {
    case SPACE_ENGINE_NATIVE:
    case SPACE_ENGINE_NATIVE_CANDIDATE_EXACT:
        return native_needs_atom_on_add(s, atom_id);
    case SPACE_ENGINE_PATHMAP:
    case SPACE_ENGINE_MORK:
        return imported_needs_atom_on_add(s, atom_id);
    default:
        return false;
    }
}

void space_match_backend_note_add(Space *s, AtomId atom_id, Atom *atom,
                                  CettaIndex atom_idx) {
    if (s->match_backend.ops && s->match_backend.ops->note_add)
        s->match_backend.ops->note_add(s, atom_id, atom, atom_idx);
}

void space_match_backend_note_native_shadow_add(Space *s, AtomId atom_id,
                                                CettaIndex atom_idx) {
    if (!s || s->match_backend.kind != SPACE_ENGINE_PATHMAP ||
        !s->match_backend.pathmap.bridge.native_shadow_synced ||
        atom_idx >= s->native.len) {
        return;
    }
    native_note_add(s, atom_id, NULL, atom_idx);
}

void space_match_backend_note_remove(Space *s) {
    if (s->match_backend.ops && s->match_backend.ops->note_remove)
        s->match_backend.ops->note_remove(s);
}

void space_match_backend_note_swap_remove(Space *s, CettaIndex removed_atom,
                                          AtomId removed_id,
                                          CettaIndex moved_from,
                                          AtomId moved_id) {
    if ((s->match_backend.kind != SPACE_ENGINE_NATIVE &&
         s->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT) ||
        removed_id == CETTA_ATOM_ID_NONE ||
        (moved_from != removed_atom && moved_id == CETTA_ATOM_ID_NONE)) {
        space_match_backend_note_remove(s);
        return;
    }
    SpaceMatchNativeState *st = &s->match_backend.native;
    const TermUniverse *universe = s->native.universe;
    bool moved = moved_from != removed_atom;
    space_path_indexes_note_swap_remove(s, removed_atom, removed_id,
                                        moved_from, moved_id);
    space_head_index_note_swap_remove(s, removed_atom, removed_id, moved_from,
                                      moved_id);
    if (st->match_trie && !st->match_trie_dirty) {
        /* Atom readers use their own occurrence coordinates. Only cursors
         * borrowing this trie's leaves constrain its in-place edits. */
        bool kept = !space_pinned_index_readers(s) &&
            disc_remove_id(st->match_trie, universe, removed_id, removed_atom) &&
            (!moved ||
             (disc_remove_id(st->match_trie, universe, moved_id, moved_from) &&
              disc_insert_id(st->match_trie, universe, moved_id, removed_atom)));
        if (!kept) {
            st->match_trie_dirty = true;
            st->match_trie_stale_occurrences = 0u;
        }
    }
    if (st->stree && !st->stree_dirty) {
        bool kept = stree_remove_id(st->stree, universe, removed_id, removed_atom) &&
            (!moved || stree_relabel_id(st->stree, universe, moved_id,
                                        moved_from, removed_atom));
        if (!kept) {
            st->stree_dirty = true;
            st->stree_stale_occurrences = 0u;
        }
    }
}

void space_match_backend_note_replace(Space *s, CettaIndex raw,
                                      AtomId old_id, AtomId new_id) {
    if ((s->match_backend.kind != SPACE_ENGINE_NATIVE &&
         s->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT) ||
        old_id == CETTA_ATOM_ID_NONE || new_id == CETTA_ATOM_ID_NONE) {
        space_match_backend_note_remove(s);
        return;
    }
    SpaceMatchNativeState *st = &s->match_backend.native;
    const TermUniverse *universe = s->native.universe;
    /* The position indexes keep each posting in occurrence order.  They take
     * the new atom as the add at the store's end that they follow already,
     * and then the removal that moves the last occurrence into RAW: the two
     * steps leave every other occurrence where it stands. */
    CettaIndex end = s->native.len;
    if (st->path_indexes) {
        space_path_indexes_note_add(s, new_id, end);
        space_path_indexes_note_swap_remove(s, raw, old_id, end, new_id);
    }
    if (st->head_index) {
        space_head_index_note_add(s, new_id, end);
        space_head_index_note_swap_remove(s, raw, old_id, end, new_id);
    }
    if (st->match_trie && !st->match_trie_dirty) {
        bool kept = !space_pinned_index_readers(s) &&
            disc_remove_id(st->match_trie, universe, old_id, raw) &&
            disc_insert_id(st->match_trie, universe, new_id, raw);
        if (!kept) {
            st->match_trie_dirty = true;
            st->match_trie_stale_occurrences = 0u;
        }
    }
    if (st->stree && !st->stree_dirty) {
        bool kept = stree_remove_id(st->stree, universe, old_id, raw) &&
            stree_insert_id(st->stree, universe, new_id, raw);
        if (!kept) {
            st->stree_dirty = true;
            st->stree_stale_occurrences = 0u;
        }
    }
}

SpaceBackendBatchResult
space_match_backend_transport_stable_occurrence_coordinates(
        Space *s, const SpaceStableOccurrenceTransport *transport) {
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_SPACE_STABLE_COORDINATE_TRANSPORT_ATTEMPT);
    if (transport) {
        cetta_runtime_stats_add(
            CETTA_RUNTIME_COUNTER_SPACE_STABLE_COORDINATE_TRANSPORT_SOURCE_OCCURRENCE,
            transport->source_len);
    }
    if (!s || !s->match_backend.ops ||
        !s->match_backend.ops->transport_stable_occurrence_coordinates) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_SPACE_STABLE_COORDINATE_TRANSPORT_DECLINE);
        return SPACE_BACKEND_BATCH_UNSUPPORTED;
    }
    SpaceBackendBatchResult result =
        s->match_backend.ops->transport_stable_occurrence_coordinates(
            s, transport);
    if (result == SPACE_BACKEND_BATCH_APPLIED) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_SPACE_STABLE_COORDINATE_TRANSPORT_COMMIT);
    } else if (result == SPACE_BACKEND_BATCH_UNSUPPORTED) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_SPACE_STABLE_COORDINATE_TRANSPORT_DECLINE);
    } else {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_SPACE_STABLE_COORDINATE_TRANSPORT_ERROR);
    }
    return result;
}

/* The candidates of a layer by its own positions: what lies beneath offers
 * its candidates, of which the layer shows those that it hasn't taken away, and
 * the layer's own atoms come after them. */
static CettaIndex space_layer_candidates(Space *s, Atom *pattern,
                                         CettaIndex **out) {
    CettaIndex *beneath = NULL, *own = NULL;
    CettaIndex count = space_match_backend_candidates64(
        (Space *)s->overlay_base, pattern, &beneath);
    count = space_layer_positions(s, beneath, count);
    CettaIndex added = s->match_backend.ops->candidates(s, pattern, &own);
    if (added != 0u && own) {
        CettaIndex first = space_length64(s) - space_match_backend_logical_len64(s);
        beneath = cetta_realloc(beneath, sizeof(*beneath) * (size_t)(count + added));
        for (CettaIndex i = 0u; i < added; i++)
            beneath[count++] = first + own[i];
    }
    free(own);
    if (count == 0u) {
        free(beneath);
        beneath = NULL;
    }
    if (out)
        *out = beneath;
    else
        free(beneath);
    return count;
}

CettaIndex space_match_backend_candidates64(Space *s, Atom *pattern,
                                            CettaIndex **out) {
    /* What lies beneath a layer is made ready before the section opens. */
    for (Space *at = s; at;
         at = space_is_transaction_layer(at) ? (Space *)at->overlay_base : NULL) {
        if (!space_prepare_proof_read(at, pattern)) { if (out) *out = NULL; return 0u; }
        space_dense_settle_for_pattern(at, pattern);
    }
    CETTA_SCOPED_SPACE_MATCHES(shared_read, s, pattern);
    if (!s->match_backend.ops || !s->match_backend.ops->candidates) {
        if (out)
            *out = NULL;
        space_match_backend_set_error(SPACE_MATCH_BACKEND_ERROR_QUERY_UNAVAILABLE);
        return 0;
    }
    space_linearize(s);
    CettaIndex count = space_is_transaction_layer(s)
        ? space_layer_candidates(s, pattern, out)
        : s->match_backend.ops->candidates(s, pattern, out);
    /* A space of an ordered kind offers its candidates in its order, as its
     * reads answer them, whichever index found them: a priority space's by
     * rank, a stack's from the newest, a queue's from the oldest. */
    if (count > 1u && out && *out && space_is_ordered(s))
        count = native_atoms_in_kind_order(s, *out, count);
    return count;
}

uint32_t space_match_backend_candidates(Space *s, Atom *pattern, uint32_t **out) {
    CettaIndex *wide = NULL;
    CettaIndex n64 = space_match_backend_candidates64(s, pattern, &wide);
    uint32_t n32 = 0;
    if (out)
        *out = NULL;
    if (!space_match_backend_u32_bound_checked(
            n64, SPACE_MATCH_BACKEND_ERROR_NATIVE_SPACE_TOO_LARGE, &n32)) {
        free(wide);
        return 0;
    }
    if (n32 == 0) {
        free(wide);
        return 0;
    }
    uint32_t *narrow = cetta_malloc(sizeof(uint32_t) * n32);
    for (uint32_t i = 0; i < n32; i++) {
        if (!space_match_backend_u32_bound_checked(
                wide[i], SPACE_MATCH_BACKEND_ERROR_NATIVE_SPACE_TOO_LARGE,
                &narrow[i])) {
            free(narrow);
            free(wide);
            return 0;
        }
    }
    free(wide);
    if (out)
        *out = narrow;
    return n32;
}

static AtomId space_match_backend_candidate_atom_id_at64(
    const Space *s, CettaIndex idx) {
    if (!s)
        return CETTA_ATOM_ID_NONE;
    if (space_is_transaction_layer(s))
        return space_get_atom_id_at64(s, idx);
    /* A synchronized PathMap shadow is an indexed candidate coordinate
       system, not the public backend iteration order. */
    if (s->match_backend.kind == SPACE_ENGINE_PATHMAP &&
        s->match_backend.pathmap.bridge.native_shadow_synced)
        return shadow_storage_get_atom_id_at(s, idx);
    return space_match_backend_get_atom_id_at64(s, idx);
}

Atom *space_match_backend_candidate_at64(const Space *s, CettaIndex idx) {
    AtomId atom_id = space_match_backend_candidate_atom_id_at64(s, idx);
    return term_universe_get_atom(s ? s->native.universe : NULL, atom_id);
}

bool space_match_backend_ground_exact_exists_frontier(
    Space *s, Atom *pattern, bool *out_found) {
    if (out_found)
        *out_found = false;
    if (!space_prepare_proof_read(s, pattern)) return false;
    if (!s || !pattern || !out_found || s->overlay_base ||
        atom_has_vars(pattern) || !space_atom_is_exact_indexable(pattern) ||
        (s->match_backend.kind != SPACE_ENGINE_NATIVE &&
         s->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT)) {
        return false;
    }
    CETTA_SCOPED_SPACE_MATCHES(candidate_frontier_observation, s, pattern);
    /* The exact index's account of non-exact atoms by head proves the
     * frontier exact without reading it. */
    if (space_exact_frontier_certified(s, pattern)) {
        *out_found = space_contains_exact(s, pattern);
        return true;
    }

    CettaIndex *candidates = NULL;
    CettaIndex candidate_count = native_candidates(s, pattern, &candidates);
    bool frontier_exact = true;
    for (CettaIndex i = 0u; i < candidate_count; i++) {
        Atom *candidate =
            space_match_backend_candidate_at64(s, candidates[i]);
        if (!candidate || !space_atom_is_exact_indexable(candidate)) {
            frontier_exact = false;
            break;
        }
    }
    free(candidates);
    if (!frontier_exact)
        return false;
    /* The frontier certifies completeness, not membership.  Once every
     * candidate is exact, the existing AtomId presence index answers that
     * question without comparing each candidate's whole term graph. */
    *out_found = space_contains_exact(s, pattern);
    return true;
}

void space_match_backend_query(Space *s, Arena *a, Atom *query, SubstMatchSet *out) {
    if (!space_prepare_proof_read(s, query)) { smset_init(out); return; }
    space_dense_settle_for_pattern(s, query);
    if (!s->match_backend.ops || !s->match_backend.ops->query) {
        smset_init(out);
        space_match_backend_set_error(SPACE_MATCH_BACKEND_ERROR_QUERY_UNAVAILABLE);
        return;
    }
    /* Both indexes supply live ranks. Compacting a map before a query
     * needlessly moves the other keys and invalidates their slot hints. */
    if ((space_is_priority(s) || space_is_map(s)) &&
        s->match_backend.kind == SPACE_ENGINE_NATIVE &&
        native_query_in_kind_order(s, query, out))
        return;
    space_settle_marks(s);
    space_linearize(s);
    s->match_backend.ops->query(s, a, query, out);
}

const char *space_match_backend_name(const Space *s) {
    if (!s)
        return "unconfigured";
    if (!s->match_backend.ops || !s->match_backend.ops->name)
        return "unconfigured";
    return space_match_backend_kind_name(s->match_backend.kind);
}

bool space_match_backend_supports_direct_bindings(const Space *s) {
    return s->match_backend.ops && s->match_backend.ops->supports_direct_bindings;
}

const char *space_match_backend_unavailable_reason(SpaceEngine kind) {
#if !CETTA_BUILD_WITH_PATHMAP_SPACE
    if (kind == SPACE_ENGINE_PATHMAP)
        return "generic pathmap-backed spaces require a bridge build (BUILD=mork or BUILD=main)";
#endif
    (void)kind;
    return NULL;
}

const char *space_match_backend_kind_name(SpaceEngine kind) {
    switch (kind) {
    case SPACE_ENGINE_NATIVE:
        return "native";
    case SPACE_ENGINE_NATIVE_CANDIDATE_EXACT:
        return "native-candidate-exact";
    case SPACE_ENGINE_PATHMAP:
        return "pathmap";
    case SPACE_ENGINE_MORK:
        return "mork";
    case SPACE_ENGINE_SOURCE:
        return "source";
    default:
        return "unknown";
    }
}

bool space_match_backend_kind_from_name(const char *name, SpaceEngine *out) {
    if (strcmp(name, "native") == 0 || strcmp(name, "native-subst-tree") == 0) {
        *out = SPACE_ENGINE_NATIVE;
        return true;
    }
    if (strcmp(name, "native-candidate-exact") == 0) {
        *out = SPACE_ENGINE_NATIVE_CANDIDATE_EXACT;
        return true;
    }
    if (strcmp(name, "pathmap") == 0 || strcmp(name, "pathmap-imported") == 0) {
        *out = SPACE_ENGINE_PATHMAP;
        return true;
    }
    return false;
}

void space_match_backend_print_inventory(FILE *out) {
    fprintf(out, "space engines:\n");
    fprintf(out, "  native                 standard CeTTa / HE engine\n");
    fprintf(out, "  pathmap                flattened PathMap-style CeTTa engine without bridge atoms");
#if !CETTA_BUILD_WITH_PATHMAP_SPACE
    fprintf(out, " (requires a bridge build: BUILD=mork or BUILD=main)");
#endif
    fprintf(out, "\n");
    fprintf(out, "  native-candidate-exact diagnostic native exact-matcher lane\n");
}

bool space_match_candidates_expression_coordinates64(
    Space *s, Atom **coordinates, CettaExprLen length,
    CettaIndex **out, CettaIndex *count) {
    AtomExprBorrowedView proof_probe;
    if (atom_expr_borrowed_view_init(&proof_probe, coordinates, length) &&
        !space_prepare_proof_read(s, &proof_probe.root)) return false;
    if (s && coordinates && length != 0u) {
        AtomExprBorrowedView probe;
        if (atom_expr_borrowed_view_init(&probe, coordinates, length))
            space_dense_settle_for_pattern(s, &probe.root);
    }
    AtomExprBorrowedView asked;
    CETTA_SCOPED_SPACE_MATCHES(shared_read, s,
        atom_expr_borrowed_view_init(&asked, coordinates, length)
            ? &asked.root : NULL);
    if (!s || !out || !count || s->overlay_base ||
        (s->match_backend.kind != SPACE_ENGINE_NATIVE &&
         s->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT))
        return false;
    AtomExprBorrowedView view;
    if (!atom_expr_borrowed_view_init(&view, coordinates, length))
        return false;
    space_linearize(s);
    *count = native_candidates(s, &view.root, out);
    if (*count > 1u && space_is_ordered(s))
        *count = native_atoms_in_kind_order(s, *out, *count);
    return true;
}

CettaIndex space_match_candidates64(Space *s, Atom *pattern, CettaIndex **out) {
    return space_match_backend_candidates64(s, pattern, out);
}

/* Whether a match compares numbers by value across representations, as HE
 * promotes them. */
static bool he_numbers_promote(void) {
    return eval_current_language_id &&
           eval_current_language_id() == CETTA_LANGUAGE_HE;
}

/* space_match_backend_candidates64 and native_candidates, step by step, for
 * a pattern given by ids: the exact index answers a ground pattern, and a
 * prefix index a bound prefix followed by free columns.  Each step the ids
 * cannot decide, and each the selector would answer otherwise, declines.
 * Each value is a leaf only an equal leaf meets, as the selector's index
 * steps require; a term is left to the pattern. */
bool space_match_candidates_ids64(Space *s, const TermUniverse *universe,
                                  const AtomId *columns, CettaExprLen len,
                                  CettaIndex **out, CettaIndex *count) {
    if (!s || !universe || s->native.universe != universe || space_is_transaction_layer(s) ||
        !columns || len < 2u || !out || !count)
        return false;
    const CettaTermHdr *header = tu_hdr(universe, columns[0]);
    if (!header || header->tag != ATOM_SYMBOL)
        return false;
    SymbolId head = header->sym_or_head;
    bool ground = true;
    bool numbers = false;
    bool terms = false;
    for (CettaExprIndex c = 1u; c < len; c++) {
        if (columns[c] == CETTA_ATOM_ID_NONE) {
            ground = false;
            continue;
        }
        header = tu_hdr(universe, columns[c]);
        if (!header)
            return false;
        if (header->tag == ATOM_SYMBOL)
            continue;
        /* A ground term is one id in the universe, which only an equal term
         * has: a bound prefix keyed by it selects the atoms a symbol would.
         * An atom holding a variable there stays an uncertain candidate, as
         * it does under a symbol. */
        if (header->tag == ATOM_EXPR &&
            (header->aux32 & CETTA_TERM_HDR_HAS_VARS) == 0u) {
            terms = true;
            continue;
        }
        if (header->tag != ATOM_GROUNDED ||
            (header->subtag != GV_INT && header->subtag != GV_STRING &&
             header->subtag != GV_BOOL))
            return false;
        numbers |= header->subtag == GV_INT;
    }
    /* The numbers inside a term are not seen here: where HE's numbers meet
     * other representations, such a term is no key; and a whole ground atom
     * is read by the exact index, which keys symbols and scalars. */
    if (terms && (ground || he_numbers_promote()))
        return false;
    if (space_has_proof_image(s, head) &&
        space_settle_proof_images(s) != SPACE_PROOF_IMAGE_READY) return false;
    space_dense_settle_for_head(s, head, len);
    CETTA_SCOPED_SPACE_ASKED(shared_read, s);
    space_look_ask_columns(s, universe, columns, (size_t)len);
    if (!s->match_backend.ops ||
        s->match_backend.ops->candidates != native_candidates)
        return false;
    space_linearize(s);
    /* Marked atoms, and a space read atom by atom. */
    if (s->native.marked != 0u || space_match_reads_occurrences(s, s->native.len))
        return false;
    if (ground) {
        /* space_match_native_exact_occurrences: HE's numbers meet other
         * representations, which the exact index does not hold. */
        if (numbers && he_numbers_promote())
            return false;
        CETTA_SCOPED_SPACE_ASKED(exact_occurrences, s);
        if (!space_exact_frontier_certified_head(s, head, len))
            return false;
        *count = space_exact_index_occurrences_ids64(s, head, columns, len, out);
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_EXACT_OCCURRENCES);
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_CANDIDATES,
                                *count);
        return true;
    }
    /* A free column after the head leads to a column index; the cold scan
     * may answer while the space has no trie and has scans left; a trie
     * answers once the space has one. */
    SpaceMatchNativeState *state = &s->match_backend.native;
    /* The trie cuts a deep term to a wildcard and a cold scan reads every
     * atom, so a bound prefix holding a term is the prefix index's. */
    if ((len > 2u && columns[1] == CETTA_ATOM_ID_NONE) ||
        (!terms && (state->match_trie ||
                    state->cold_flat_scans < NATIVE_COLD_FLAT_SCAN_LIMIT)))
        return false;
    /* A column index selects the one bound column before a last free one
     * when it holds a symbol or an integer (space_path_index_may_select). */
    if (len == 3u && columns[2] == CETTA_ATOM_ID_NONE) {
        header = tu_hdr(universe, columns[1]);
        if (header->tag == ATOM_SYMBOL ||
            (header->tag == ATOM_GROUNDED && header->subtag == GV_INT))
            return false;
    }
    /* A bound column after a free one is no prefix's. */
    if (!space_path_index_prefix_candidates_ids(s, head, columns, len, out,
                                                count))
        return false;
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_CANDIDATES,
                            *count);
    return true;
}

uint32_t space_match_candidates(Space *s, Atom *pattern, uint32_t **out) {
    return space_match_backend_candidates(s, pattern, out);
}

Atom *space_match_candidate_at64(const Space *s, CettaIndex idx) {
    if (s && space_is_transaction_layer(s))
        return space_get_at64(s, idx);
    /* A candidate read as a value is the copy with the type evidence it was
     * given; copies of one term with different evidence are told apart by
     * their rank among the term's candidates. */
    if (s && __builtin_expect(s->native.decorations != NULL, 0)) {
        AtomId id = space_match_backend_candidate_atom_id_at64(s, idx);
        bool uniform = true;
        Atom *decoration = space_decoration_of_term(s, id, 0u, &uniform);
        if (!uniform) {
            CettaIndex rank = 0u;
            for (CettaIndex at = 0u; at < idx; at++)
                if (space_match_backend_candidate_atom_id_at64(s, at) == id)
                    rank++;
            decoration = space_decoration_of_term(s, id, rank, NULL);
        }
        if (decoration)
            return decoration;
    }
    return space_match_backend_candidate_at64(s, idx);
}

/* The facts kept in relations that a flat pattern (h c1 ... ck) matches,
 * when the relations can answer for them: every column a ground atom or a
 * variable that occurs once.  The atoms answer for the rest, read between
 * space_dense_reading_begin and _end. */
static bool space_match_dense_pattern_count(const Space *s, Atom *pattern,
                                            CettaCount *bits) {
    if (!s || !pattern || space_dense_facts(s) == 0u ||
        pattern->kind != ATOM_EXPR || pattern->expr.len < 2u ||
        pattern->expr.len > CETTA_TUPLE_MAX_ARITY + 1u)
        return false;
    Atom *const *columns = pattern->expr.elems;
    /* A deep relation aligns the pattern itself (space_dense_count_columns). */
    if (space_dense_deep_meets(s, &pattern, 1u))
        return space_dense_count_columns(s, columns, pattern->expr.len, bits);
    for (CettaExprIndex c = 0u; c < pattern->expr.len; c++) {
        if (columns[c]->kind != ATOM_VAR) {
            if (atom_has_vars(columns[c]))
                return false;
            continue;
        }
        for (CettaExprIndex d = 0u; d < c; d++) {
            if (columns[d]->kind == ATOM_VAR &&
                var_id_eq(columns[d]->var_id, columns[c]->var_id))
                return false;
        }
    }
    return space_dense_count_columns(s, columns, pattern->expr.len, bits);
}

static bool space_match_dense_view_count(
    const Space *s, const CettaGsltTermViewV1 *view,
    CettaGsltTermViewOpenBindingObservationV1 open_bindings,
    CettaCount *bits) {
    Atom *columns[CETTA_TUPLE_MAX_ARITY + 1u];
    if (!s || !view || !view->source || space_dense_facts(s) == 0u ||
        view->source->kind != ATOM_EXPR || view->source->expr.len < 2u ||
        view->source->expr.len > CETTA_TUPLE_MAX_ARITY + 1u)
        return false;
    CettaExprLen len = view->source->expr.len;
    return cetta_gslt_term_view_project_expression_coordinates_v1(
               view, open_bindings, columns, len) &&
           space_dense_count_columns(s, columns, len, bits);
}

static bool space_match_count_add_bits(uint64_t *count, CettaCount bits) {
    if (bits > UINT64_MAX - *count)
        return false;
    *count += bits;
    return true;
}

static bool space_match_count_flat_linear_atoms64(
    Space *s, Arena *scratch, Atom *pattern,
    uint64_t *count, CettaIndex *examined);

bool space_match_count_flat_linear64(
    Space *s, Arena *scratch, Atom *pattern,
    uint64_t *count, CettaIndex *examined) {
    CettaCount bits = 0u;
    if (space_match_dense_pattern_count(s, pattern, &bits)) {
        space_dense_reading_begin();
        bool admitted = space_match_count_flat_linear_atoms64(
            s, scratch, pattern, count, examined);
        space_dense_reading_end();
        return admitted && space_match_count_add_bits(count, bits);
    }
    if (!space_prepare_proof_read(s, pattern)) return false;
    space_dense_settle_for_pattern(s, pattern);
    return space_match_count_flat_linear_atoms64(
        s, scratch, pattern, count, examined);
}

static bool space_match_count_flat_linear_atoms64(
    Space *s, Arena *scratch, Atom *pattern,
    uint64_t *count, CettaIndex *examined) {
    CETTA_SCOPED_SPACE_MATCHES(shared_read, s, pattern);
    if (count)
        *count = 0u;
    if (examined)
        *examined = 0u;
    if (!s || !scratch || !pattern || !count || !examined ||
        space_has_dependencies(s) || match_pattern_is_connective(pattern) ||
        !s->match_backend.ops ||
        !s->match_backend.ops->count_flat_linear) {
        return false;
    }
    space_linearize(s);
    bool admitted = s->match_backend.ops->count_flat_linear(
        s, scratch, pattern, count, examined);
    if (admitted) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_MATCH_FLAT_COUNT_ADMISSION);
        cetta_runtime_stats_add(
            CETTA_RUNTIME_COUNTER_MATCH_FLAT_COUNT_OCCURRENCES_EXAMINED,
            (uint64_t)*examined);
    }
    return admitted;
}

static bool space_match_count_flat_linear_view_atoms64(
    Space *s, Arena *scratch, const CettaGsltTermViewV1 *view,
    CettaGsltTermViewOpenBindingObservationV1 open_bindings,
    uint64_t *count, CettaIndex *examined);

bool space_match_count_flat_linear_view64(
    Space *s, Arena *scratch, const CettaGsltTermViewV1 *view,
    CettaGsltTermViewOpenBindingObservationV1 open_bindings,
    uint64_t *count,
    CettaIndex *examined) {
    CettaCount bits = 0u;
    if (space_match_dense_view_count(s, view, open_bindings, &bits)) {
        space_dense_reading_begin();
        bool admitted = space_match_count_flat_linear_view_atoms64(
            s, scratch, view, open_bindings, count, examined);
        space_dense_reading_end();
        return admitted && space_match_count_add_bits(count, bits);
    }
    if (!space_prepare_proof_read(s, view ? view->source : NULL)) return false;
    space_dense_settle_for_pattern(s, view ? view->source : NULL);
    return space_match_count_flat_linear_view_atoms64(
        s, scratch, view, open_bindings, count, examined);
}

enum { MATCH_EXISTENCE_INLINE_COORDINATES = 16u };

/* A look asks for what VIEW's coordinates may meet, as they are resolved. */
static __attribute__((cold, noinline)) void space_match_view_ask(
    const Space *s, const CettaGsltTermViewV1 *view,
    CettaGsltTermViewOpenBindingObservationV1 open_bindings) {
    Atom *source = view ? view->source : NULL;
    Atom *coordinates[MATCH_EXISTENCE_INLINE_COORDINATES];
    AtomExprBorrowedView resolved;
    if (source && source->kind == ATOM_EXPR && source->expr.len > 0u &&
        source->expr.len <= MATCH_EXISTENCE_INLINE_COORDINATES &&
        cetta_gslt_term_view_project_expression_coordinates_v1(
            view, open_bindings, coordinates, source->expr.len) &&
        atom_expr_borrowed_view_init(&resolved, coordinates, source->expr.len))
        source = &resolved.root;
    space_look_ask_matches(s, source);
}

static bool space_match_count_flat_linear_view_atoms64(
    Space *s, Arena *scratch, const CettaGsltTermViewV1 *view,
    CettaGsltTermViewOpenBindingObservationV1 open_bindings,
    uint64_t *count, CettaIndex *examined) {
    CETTA_SCOPED_SPACE_ASKED(shared_read, s);
    if (__builtin_expect(cetta_look != NULL, 0))
        space_match_view_ask(s, view, open_bindings);
    if (count)
        *count = 0u;
    if (examined)
        *examined = 0u;
    if (!s || !scratch || !view || !view->source || !count ||
        !examined || space_has_dependencies(s) ||
        match_pattern_is_connective(view->source) || !s->match_backend.ops ||
        !cetta_gslt_term_view_open_binding_observation_valid_v1(
            open_bindings) ||
        !s->match_backend.ops->count_flat_linear_view) {
        return false;
    }
    space_linearize(s);
    bool admitted = s->match_backend.ops->count_flat_linear_view(
        s, scratch, view, open_bindings, count, examined);
    if (admitted) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_MATCH_FLAT_COUNT_ADMISSION);
        cetta_runtime_stats_add(
            CETTA_RUNTIME_COUNTER_MATCH_FLAT_COUNT_OCCURRENCES_EXAMINED,
            (uint64_t)*examined);
    }
    return admitted;
}

static bool space_match_exists_flat_linear_view_rows64(
    Space *s, Arena *scratch, const CettaGsltTermViewV1 *view,
    CettaGsltTermViewOpenBindingObservationV1 open_bindings,
    bool *exists, CettaIndex *examined);

bool space_match_exists_flat_linear_view64(
    Space *s, Arena *scratch, const CettaGsltTermViewV1 *view,
    CettaGsltTermViewOpenBindingObservationV1 open_bindings,
    bool *exists,
    CettaIndex *examined) {
    /* Only a space whose rows all live in its own native storage can answer
     * existence here. A source backend or an overlay base keeps rows
     * elsewhere; existence there is left to ordinary matching. */
    if (!s || s->overlay_base || space_has_dependencies(s) ||
        (s->match_backend.kind != SPACE_ENGINE_NATIVE &&
         s->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT))
        return false;
    CettaCount bits = 0u;
    if (space_match_dense_view_count(s, view, open_bindings, &bits)) {
        if (bits != 0u) {
            if (exists)
                *exists = true;
            if (examined)
                *examined = 0u;
            return exists && examined;
        }
        space_dense_reading_begin();
        bool admitted = space_match_exists_flat_linear_view_rows64(
            s, scratch, view, open_bindings, exists, examined);
        space_dense_reading_end();
        return admitted;
    }
    if (!space_prepare_proof_read(s, view ? view->source : NULL)) return false;
    space_dense_settle_for_pattern(s, view ? view->source : NULL);
    return space_match_exists_flat_linear_view_rows64(
        s, scratch, view, open_bindings, exists, examined);
}

static bool space_match_exists_flat_linear_view_rows64(
    Space *s, Arena *scratch, const CettaGsltTermViewV1 *view,
    CettaGsltTermViewOpenBindingObservationV1 open_bindings,
    bool *exists, CettaIndex *examined) {
    uint64_t count = 0u;
    if (exists)
        *exists = false;
    if (examined)
        *examined = 0u;
    if (!s || !scratch || !view || !view->source || !exists || !examined ||
        space_has_dependencies(s) ||
        view->source->kind != ATOM_EXPR || view->source->expr.len == 0u ||
        !cetta_gslt_term_view_open_binding_observation_valid_v1(
            open_bindings)) {
        return false;
    }

    CettaExprLen coordinate_count = view->source->expr.len;
    if ((size_t)coordinate_count > SIZE_MAX / sizeof(Atom *))
        return false;
    Atom *inline_coordinates[MATCH_EXISTENCE_INLINE_COORDINATES];
    Atom **coordinates = coordinate_count <= MATCH_EXISTENCE_INLINE_COORDINATES
        ? inline_coordinates
        : malloc((size_t)coordinate_count * sizeof(*coordinates));
    if (!coordinates)
        return false;
    bool projected =
        cetta_gslt_term_view_project_expression_coordinates_v1(
            view, open_bindings, coordinates, coordinate_count);
    bool applicable = false;
    bool found = projected &&
        space_match_exists_ground_exact_expression_coordinates(
            s, coordinates, coordinate_count, &applicable);
    if (coordinates != inline_coordinates)
        free(coordinates);
    if (applicable) {
        *exists = found;
        return true;
    }

    if (!space_match_count_flat_linear_view_atoms64(
            s, scratch, view, open_bindings, &count, examined)) {
        return false;
    }
    *exists = count != 0u;
    return true;
}

bool space_match_count_conjunction64(
    Space *s, Arena *scratch, Atom **patterns,
    CettaExprLen npatterns, const Bindings *seed,
    uint64_t *count) {
    for (CettaExprIndex i = 0u; i < npatterns; i++)
        if (!space_prepare_proof_read(s, patterns[i])) return false;
    space_dense_settle_for_patterns(s, patterns, npatterns);
    CETTA_SCOPED_SPACE_MATCHES_EACH(shared_read, s, patterns, (size_t)npatterns);
    if (count)
        *count = 0u;
    if (!s || !scratch || !patterns || !count ||
        space_has_dependencies(s) ||
        !s->match_backend.ops ||
        !s->match_backend.ops->count_conjunction) {
        return false;
    }
    space_settle_marks(s);
    space_linearize(s);
    return s->match_backend.ops->count_conjunction(
        s, scratch, patterns, npatterns, seed, count);
}

static inline __attribute__((always_inline)) void space_subst_query_member(
        Space *s, Arena *a, Atom *query, SubstMatchSet *out);

/* Overlay spaces resolve reads through their base.  A base query may be
 * delegated to its indexed backend only when the entire current base is
 * visible, or when its matches name positions of the base, of which the
 * overlay shows those that it hasn't taken away (space_layer_positions).
 * Otherwise the logical overlay view is walked so later base appends and
 * removals remain invisible.  The overlay's own atoms are found by its own
 * indexes.  Results carry finalized bindings because overlay logical indices
 * need not address backend storage. Module own-storage views instead expose
 * the base's live own-atom range through this same indexed query path. */
static void overlay_subst_query(Space *s, Arena *a, Atom *query,
                                SubstMatchSet *out) {
    smset_init(out);
    Space *base = (Space *)s->overlay_base;
    CettaIndex base_begin = s->module_own_view
        ? space_imported_length(base) : 0u;
    CettaCount base_end = s->module_own_view
        ? space_length64(base) : s->overlay_base_visible_len;
    CettaIndex own = space_match_backend_logical_len64(s);
    CettaIndex base_visible = space_length64(s) - own;
    bool base_is_fully_visible = s->overlay_removed_base_len == 0u &&
        base_begin == 0u && base_end == space_length64(base);
    bool base_matches_name_positions =
        base->match_backend.kind == SPACE_ENGINE_NATIVE ||
        base->match_backend.kind == SPACE_ENGINE_NATIVE_CANDIDATE_EXACT;
    if (base_is_fully_visible || base_matches_name_positions) {
        SubstMatchSet base_matches;
        /* The outer composed query appends dependencies once. This walk
         * supplies only the selected range of local base storage. */
        space_subst_query_member(base, a, query, &base_matches);
        for (CettaIndex i = 0; i < base_matches.len; i++) {
            Bindings final_b;
            CettaIndex shown = base_matches.items[i].atom_idx;
            if (!base_is_fully_visible && space_layer_positions(s, &shown, 1u) == 0u)
                continue;
            bindings_init(&final_b);
            if (space_subst_match_with_seed(base, query,
                                            &base_matches.items[i], NULL, a,
                                            &final_b)) {
                subst_matchset_push(out, shown, base_matches.items[i].epoch,
                                    &final_b, true);
            }
            bindings_free(&final_b);
        }
        smset_free(&base_matches);
        CettaIndex *found = NULL;
        bool indexed = s->match_backend.kind == SPACE_ENGINE_NATIVE ||
            s->match_backend.kind == SPACE_ENGINE_NATIVE_CANDIDATE_EXACT;
        if (indexed && own != 0u) {
            own = native_candidates(s, query, &found);
            own = sort_unique_cetta_index(found, own);
        }
        for (CettaIndex next = 0u; next < own; next++) {
            CETTA_FRAME_IDENTITY_SCOPE(frame_identity_scope);
            CettaIndex i = found ? found[next] : next;
            CettaFrameIdentity epoch = cetta_frame_identity_scope_fresh(&frame_identity_scope);
            Bindings b;
            bindings_init(&b);
            if (match_atoms_atom_id_epoch(query, s->native.universe,
                                          space_match_backend_get_atom_id_at64(s, i),
                                          &b, a, epoch))
                subst_matchset_push(out, base_visible + i, epoch, &b, true);
            bindings_free(&b);
        }
        free(found);
        return;
    }
    CettaCount logical_len = space_length64(s);
    for (CettaIndex i = 0; i < logical_len; i++) {
        CETTA_FRAME_IDENTITY_SCOPE(frame_identity_scope);
        Atom *atom = space_get_at64(s, i);
        CettaFrameIdentity epoch;
        Bindings b;
        if (!atom)
            continue;
        epoch = atom_has_vars(atom)
            ? cetta_frame_identity_scope_fresh(&frame_identity_scope) : CETTA_FRAME_IDENTITY_NONE;
        bindings_init(&b);
        if (match_atoms_epoch(query, atom, &b, a, epoch)) {
            subst_matchset_push(out, i, epoch, &b, true);
        }
        bindings_free(&b);
    }
}

static bool atom_contains_he_promotable_number(const Atom *atom) {
    enum { INLINE_PENDING = 32u };
    const Atom *inline_pending[INLINE_PENDING];
    const Atom **pending = inline_pending;
    size_t len = 0u, cap = INLINE_PENDING;
    bool found = false;
    if (atom)
        pending[len++] = atom;
    while (len && !found) {
        const Atom *cur = pending[--len];
        if (cur->kind == ATOM_GROUNDED) {
            found = atom_is_number(cur);
            continue;
        }
        if (cur->kind != ATOM_EXPR)
            continue;
        for (CettaExprIndex i = 0; i < cur->expr.len; i++) {
            if (len == cap) {
                if (cap > SIZE_MAX / 2u / sizeof(*pending))
                    cetta_oom(SIZE_MAX);
                cap *= 2u;
                const Atom **grown = cetta_malloc(cap * sizeof(*pending));
                memcpy(grown, pending, len * sizeof(*pending));
                if (pending != inline_pending)
                    free(pending);
                pending = grown;
            }
            pending[len++] = cur->expr.elems[i];
        }
    }
    if (pending != inline_pending)
        free(pending);
    return found;
}

/* The syntactic exact index identifies one AtomId.  HE numbers compare by
 * value across representations (1, 1.0, 2/2 and a big integer are different
 * atoms that compare equal) and NaN differs from itself, so a number query
 * cannot stop at that index. */
static bool he_number_query_needs_promoted_candidates(const Atom *query) {
    return he_numbers_promote() && atom_contains_he_promotable_number(query);
}

bool space_match_ground_pattern_matches_by_identity(const Atom *pattern) {
    return !he_number_query_needs_promoted_candidates(pattern);
}

/* A module space answers its own atoms before the atoms of the modules it
 * imports (HE's ModuleSpace query).  Atoms arrive in logical order, where
 * imported atoms come first; keep each group's order and put own atoms
 * first. */
static void subst_matchset_own_first(SubstMatchSet *set, CettaIndex imported) {
    if (!set || imported == 0u || set->len < 2u)
        return;
    bool seen_imported = false;
    bool own_after_imported = false;
    for (CettaIndex i = 0u; i < set->len && !own_after_imported; i++) {
        if (set->items[i].atom_idx < imported)
            seen_imported = true;
        else if (seen_imported)
            own_after_imported = true;
    }
    if (!own_after_imported)
        return;
    SubstMatch *sorted = cetta_malloc(sizeof(*sorted) * (size_t)set->len);
    if (!sorted) return;
    CettaIndex write = 0u;
    for (int pass = 0; pass < 2; pass++) {
        for (CettaIndex i = 0u; i < set->len; i++) {
            if ((set->items[i].atom_idx < imported) == (pass == 1))
                subst_match_move(&sorted[write++], &set->items[i]);
        }
    }
    for (CettaIndex i = 0u; i < set->len; i++)
        subst_match_move(&set->items[i], &sorted[i]);
    free(sorted);
}

/* Append a dependency's own matches to a composed answer.  The atoms are
 * resolved to their final bindings against the dependency, since a deferred
 * atom names a coordinate of the space that produced it; each takes the next
 * coordinate of the composed view, after every coordinate of the space and
 * the dependencies before it. */
static __attribute__((noinline)) void subst_query_append_dependency(
        Space *dependency, Arena *a, Atom *query, CettaIndex view_base,
        SubstMatchSet *out) {
    SubstMatchSet atoms;
    space_subst_query_member(dependency, a, query, &atoms);
    CettaIndex own_begin = space_imported_length(dependency);
    for (CettaIndex i = 0u; i < atoms.len; i++) {
        const SubstMatch *atom = &atoms.items[i];
        if (atom->atom_idx < own_begin)
            continue;
        Bindings final_b;
        bindings_init(&final_b);
        if (space_subst_match_with_seed(dependency, query, atom, NULL, a,
                                        &final_b)) {
            subst_matchset_push(out, view_base + (atom->atom_idx - own_begin),
                                atom->epoch, &final_b, true);
        }
        bindings_free(&final_b);
    }
    smset_free(&atoms);
}

/* A module space answers its own atoms, then each imported module's own
 * atoms, in import order (HE's ModuleSpace query). */
void space_subst_query(Space *s, Arena *a, Atom *query, SubstMatchSet *out) {
    /* The space and every module it imports are read at one cut. */
    CETTA_SCOPED_SPACE_MATCHES(shared_read, s, query);
    space_subst_query_member(s, a, query, out);
    uint32_t dependencies = space_dependency_count(s);
    if (dependencies == 0u)
        return;
    CettaIndex view_base = space_length64(s);
    for (uint32_t d = 0u; d < dependencies; d++) {
        Space *dependency = space_dependency_at(s, d);
        subst_query_append_dependency(dependency, a, query, view_base, out);
        CettaIndex own_begin = space_imported_length(dependency);
        CettaCount len = space_length64(dependency);
        view_base += len > own_begin ? len - own_begin : 0u;
    }
}

static inline __attribute__((always_inline)) void space_subst_query_member(
        Space *s, Arena *a, Atom *query, SubstMatchSet *out) {
    CETTA_SCOPED_SPACE_MATCHES(shared_read, s, query);
    if (s && s->match_backend.kind == SPACE_ENGINE_SOURCE) {
        /* The incremental matcher owns the captured source and promotes
         * bindings before its next borrowed row. Exact results need no
         * positional replay against an empty native shadow. */
        smset_init(out);
        SpaceQueryCursor *cursor = space_query_cursor_new(s, a, query, NULL);
        SpaceQueryCursorStep step = SPACE_QUERY_CURSOR_CAPACITY;
        if (cursor) {
            for (;;) {
                Bindings row;
                bindings_init(&row);
                step = space_query_cursor_step(cursor, &row);
                if (step == SPACE_QUERY_CURSOR_ROW)
                    subst_matchset_push(out, out->len,
                        CETTA_FRAME_IDENTITY_NONE, &row, true);
                bindings_free(&row);
                if (step != SPACE_QUERY_CURSOR_PROGRESS &&
                    step != SPACE_QUERY_CURSOR_ROW)
                    break;
            }
        }
        space_query_cursor_free(cursor);
        if (step != SPACE_QUERY_CURSOR_END) {
            smset_free(out);
            smset_init(out);
            space_match_backend_set_error(SPACE_MATCH_BACKEND_ERROR_PACKET_TOO_LARGE);
        }
        goto finalize_shared_snapshot;
    }
    if (s && s->overlay_base) {
        overlay_subst_query(s, a, query, out);
        goto finalize_shared_snapshot;
    }
    bool use_exact_shortcut =
        !s || s->match_backend.kind != SPACE_ENGINE_PATHMAP;
    if (use_exact_shortcut &&
        !he_number_query_needs_promoted_candidates(query)) {
        CettaIndex *exact = NULL;
        /* Only a ground query the exact index files can be answered by
         * its literal occurrences alone. */
        CettaIndex nexact = space_exact_match_indices_filed64(s, query, &exact);
        bool exact_frontier = false;
        if (nexact > 0) {
            exact_frontier = space_contains_only_exact_atoms(s);
            if (!exact_frontier) {
                bool found = false;
                /* Literal hits are complete only when no candidate can
                 * contribute a relational match through its variables. */
                exact_frontier =
                    space_match_backend_ground_exact_exists_frontier(
                        s, query, &found) && found;
            }
        }
        if (nexact > 0 && exact_frontier) {
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_SUBST_QUERY_EXACT_SHORTCUT);
            smset_init(out);
            for (CettaIndex i = 0; i < nexact; i++) {
                Bindings empty;
                bindings_init(&empty);
                subst_matchset_push(out, exact[i], CETTA_FRAME_IDENTITY_NONE, &empty, true);
                bindings_free(&empty);
            }
            free(exact);
            goto finalize_shared_snapshot;
        }
        free(exact);
        /* If query is exact-indexable and space has only exact atoms, no need for full scan */
        if (query && space_atom_is_exact_indexable(query) &&
            space_contains_only_exact_atoms(s)) {
            smset_init(out);
            goto finalize_shared_snapshot;
        }
    }
    space_match_backend_query(s, a, query, out);

finalize_shared_snapshot:
    /* A substitution-tree atom may still name a live Space coordinate that
     * the caller normally verifies lazily.  Such a coordinate cannot cross a
     * concurrent operation boundary: a later removal could retarget it.
     * Resolve every atom to an owned binding while the authority and its
     * derived index are bracketed, then expose only exact atoms.  Outside a
     * concurrent scope the established deferred representation is retained. */
    if (cetta_shared_transition_scope_active() && out) {
        CettaIndex write = 0u;
        for (CettaIndex read = 0u; read < out->len; read++) {
            SubstMatch *item = &out->items[read];
            bool keep = item->exact;
            if (!keep) {
                Bindings exact;
                if (space_subst_match_with_seed(
                        s, query, item, NULL, a, &exact)) {
                    bindings_free(&item->bindings);
                    bindings_move(&item->bindings, &exact);
                    item->exact = true;
                    keep = true;
                }
            }
            if (!keep) {
                if (item->owns_identity)
                    cetta_frame_identity_release(item->epoch);
                item->owns_identity = false;
                bindings_free(&item->bindings);
                bindings_init(&item->bindings);
                continue;
            }
            if (write != read)
                subst_match_move(&out->items[write], item);
            write++;
        }
        out->len = write;
    }
    subst_matchset_own_first(out, space_imported_length(s));
}

bool space_subst_match_with_seed(Space *space, Atom *pattern, const SubstMatch *sm,
                                 const Bindings *seed, Arena *a, Bindings *out) {
    CETTA_FRAME_IDENTITY_SCOPE(frame_identity_scope);
    if (!space || !sm)
        return false;

    Bindings merged;
    bindings_init(&merged);
    if (!bindings_try_merge_live(&merged, &sm->bindings)) {
        bindings_free(&merged);
        return false;
    }
    if (seed && !bindings_try_merge_live(&merged, seed)) {
        bindings_free(&merged);
        return false;
    }

    if (sm->exact) {
        bindings_move(out, &merged);
        return true;
    }

    if (space_match_backend_is_attached_compiled(space)) {
        Arena *persistent = eval_current_persistent_arena();
        if (!space_match_backend_materialize_native_storage(
                space, persistent ? persistent : a)) {
            bindings_free(&merged);
            return false;
        }
    }

    /* The match names its atom by logical position, which the atom's reader
     * takes and reads through the space's marks: they need not be settled
     * for one atom, and the position is not to be translated here too. */
    CettaIndex atom_index = sm->atom_idx;
    if (atom_index >= space->native.len) {
        bindings_free(&merged);
        return false;
    }

    CettaFrameIdentity suffix = cetta_frame_identity_scope_fresh(&frame_identity_scope);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_OCCURRENCE_REMATCH);
    if (match_space_atom_epoch(space, atom_index, pattern, &merged, a, suffix)) {
        bindings_move(out, &merged);
        return true;
    }
    bindings_free(&merged);
    return false;
}

void space_query_conjunction(Space *s, Arena *a, Atom **patterns, CettaExprLen npatterns,
                             const Bindings *seed, BindingSet *out) {
    for (CettaExprIndex i = 0u; i < npatterns; i++)
        if (!space_prepare_proof_read(s, patterns[i])) { binding_set_init(out); return; }
    space_dense_settle_for_patterns(s, patterns, npatterns);
    CETTA_SCOPED_SPACE_MATCHES_EACH(shared_read, s, patterns, (size_t)npatterns);
    space_linearize(s);
    /* Each conjunct of a module space reads the composed view. */
    if (s->match_backend.ops && s->match_backend.ops->query_conjunction &&
        !space_has_dependencies(s)) {
        s->match_backend.ops->query_conjunction(s, a, patterns, npatterns, seed, out);
        return;
    }
    space_query_conjunction_default(s, a, patterns, npatterns, seed, out);
}

bool space_query_is_connective(const Atom *pattern) {
    return pattern && pattern->kind == ATOM_EXPR && pattern->expr.len >= 1u &&
           (atom_is_symbol_id(pattern->expr.elems[0], g_builtin_syms.comma) ||
            atom_is_symbol_id(pattern->expr.elems[0], g_builtin_syms.pipe));
}

/* A later binding may turn a query variable, or its head, into a query
 * connective. It must be interpreted after that binding, not flattened as
 * one atomic leg of an earlier match. */
bool space_query_can_flatten(const Atom *pattern) {
    if (!pattern || pattern->kind == ATOM_VAR ||
        space_query_is_connective(pattern))
        return false;
    return pattern->kind != ATOM_EXPR || pattern->expr.len == 0u ||
        pattern->expr.elems[0]->kind != ATOM_VAR;
}

static bool match_query_push_seed_or_unit(BindingSet *out,
                                          const Bindings *seed) {
    if (seed)
        return binding_set_push(out, seed);
    Bindings unit;
    bindings_init(&unit);
    bool ok = binding_set_push(out, &unit);
    bindings_free(&unit);
    return ok;
}

static bool match_query_append(BindingSet *dst, const BindingSet *src) {
    for (CettaIndex i = 0; i < src->len; i++) {
        if (!binding_set_push(dst, &src->items[i]))
            return false;
    }
    return true;
}

static void match_query_leaf(Space *space, Arena *arena, Atom **patterns,
        CettaExprLen length, const Bindings *seed, BindingSet *out,
        bool *complete) {
    if (complete) space_match_backend_clear_error();
    space_query_conjunction(space, arena, patterns, length, seed, out);
    if (complete &&
        space_match_backend_last_error_code() != SPACE_MATCH_BACKEND_ERROR_NONE) {
        /* A refusing backend has not certified its partial rows. Remember
         * that refusal independently of diagnostics from later siblings. */
        *complete = false;
        binding_set_free(out);
    }
}

/* Evaluate the query-connective algebra into a bag of bindings.
 *
 * Comma threads each factor through the preceding factor's bindings.  Pipe
 * evaluates every disjunct from the same seed and concatenates the resulting
 * bags in declaration order.  Atomic and flat-conjunction leaves retain the
 * backend's indexed implementation; only nested connective structure is
 * interpreted here. */
static bool space_query_bindings_rec(Space *space, Arena *a, Atom *pattern,
        const Bindings *seed, BindingSet *out, bool *complete) {
    if (!space_query_is_connective(pattern)) {
        match_query_leaf(space, a, &pattern, 1u, seed, out, complete);
        return true;
    }

    bool is_conjunction =
        atom_is_symbol_id(pattern->expr.elems[0], g_builtin_syms.comma);
    CettaExprLen arity = pattern->expr.len - 1u;

    if (is_conjunction) {
        bool flat = true;
        for (CettaExprIndex i = 1u; i < pattern->expr.len; i++) {
            if (space_query_is_connective(pattern->expr.elems[i])) {
                flat = false;
                break;
            }
        }
        if (flat) {
            match_query_leaf(space, a, pattern->expr.elems + 1u,
                             arity, seed, out, complete);
            return true;
        }

        BindingSet current;
        binding_set_init(&current);
        if (!match_query_push_seed_or_unit(&current, seed)) {
            binding_set_free(&current);
            return false;
        }
        for (CettaExprIndex i = 1u; i < pattern->expr.len; i++) {
            BindingSet next;
            binding_set_init(&next);
            for (CettaIndex row = 0u; row < current.len; row++) {
                BindingSet factor;
                if (!space_query_bindings_rec(space, a, pattern->expr.elems[i],
                        &current.items[row], &factor, complete)) {
                    binding_set_free(&next);
                    binding_set_free(&current);
                    return false;
                }
                bool ok = match_query_append(&next, &factor);
                binding_set_free(&factor);
                if (!ok) {
                    binding_set_free(&next);
                    binding_set_free(&current);
                    return false;
                }
            }
            binding_set_free(&current);
            current = next;
            if (current.len == 0u)
                break;
        }
        *out = current;
        return true;
    }

    binding_set_init(out);
    for (CettaExprIndex i = 1u; i < pattern->expr.len; i++) {
        BindingSet branch;
        if (!space_query_bindings_rec(space, a, pattern->expr.elems[i], seed,
                                      &branch, complete)) {
            binding_set_free(out);
            return false;
        }
        bool ok = match_query_append(out, &branch);
        binding_set_free(&branch);
        if (!ok) {
            binding_set_free(out);
            return false;
        }
    }
    return true;
}

bool space_query_bindings(Space *space, Arena *arena, Atom *pattern,
                          const Bindings *seed, BindingSet *out) {
    bool complete = true;
    bool ok = space_query_bindings_rec(space, arena, pattern, seed, out, &complete);
    if (ok && !complete) {
        binding_set_free(out);
        binding_set_init(out);
    }
    return ok && complete;
}

/* A query continuation is an immutable sequence of borrowed pattern spans.
 * Comma prepends one span; pipe retains a generator and visits one branch.
 * The mutable work stack therefore advances without recursive query calls or
 * a materialized intermediate bag. Each successful atomic row extends the
 * current physical witness path, independently of equal binding values. */
typedef struct SpaceQuerySequence {
    size_t references;
    Atom *const *items;
    CettaExprLen length;
    struct SpaceQuerySequence *tail;
} SpaceQuerySequence;

typedef struct SpaceQueryWitness {
    size_t references;
    SpaceReadToken read;
    CettaIndex index;
    struct SpaceQueryWitness *previous;
    Atom *identity;
} SpaceQueryWitness;

typedef enum {
    SPACE_QUERY_WORK_ENTER,
    SPACE_QUERY_WORK_ATOM,
    SPACE_QUERY_WORK_PIPE,
} SpaceQueryWorkKind;

typedef struct {
    Arena arena;
    ArenaMark empty;
} SpaceQueryCandidateArena;

static SpaceQueryCandidateArena *space_query_candidate_arena_new(void) {
    SpaceQueryCandidateArena *owner = calloc(1u, sizeof(*owner));
    if (!owner) return NULL;
    arena_init_detached(&owner->arena);
    owner->empty = arena_mark(&owner->arena);
    return owner;
}

static void space_query_candidate_arena_free(SpaceQueryCandidateArena *owner) {
    if (!owner) return;
    arena_free(&owner->arena);
    free(owner);
}

typedef struct SpaceQueryWork {
    struct SpaceQueryWork *previous;
    SpaceQuerySequence *sequence;
    SpaceQueryWitness *witnesses;
    Bindings seed;
    Bindings candidate;
    SpaceOccurrenceCursor occurrences;
    CettaMatchCursor *matcher;
    SpaceQueryCandidateArena *candidate_arena;
    Atom *grounded;
    CettaExprIndex branch;
    CettaIndex candidate_index;
    SpaceQueryWorkKind kind;
    bool candidate_ready;
    SpaceQueryCursorStep blocked;
} SpaceQueryWork;

struct SpaceQueryCursor {
    Space *space;
    Arena *arena;
    Atom *pattern;
    SpaceReadView reads;
    SpaceOccurrenceCursor captured_source;
    SpaceQueryWork *work;
    SpaceQueryWitness *last_witnesses;
    Bindings seed;
    BindingSet fallback_rows;
    CettaIndex fallback_position;
    bool incremental;
    bool fallback_started;
    bool fallback_constructed;
    bool fallback_complete;
    bool last_row;
    bool captured;
};

static void space_query_sequence_release(SpaceQuerySequence *sequence) {
    while (sequence && --sequence->references == 0u) {
        SpaceQuerySequence *tail = sequence->tail;
        free(sequence);
        sequence = tail;
    }
}

static bool space_query_sequence_retain(SpaceQuerySequence *sequence) {
    if (!sequence) return true;
    if (sequence->references == SIZE_MAX) return false;
    sequence->references++;
    return true;
}

static bool space_query_sequence_new(Atom *const *items, CettaExprLen length,
        SpaceQuerySequence *tail, SpaceQuerySequence **out) {
    *out = NULL;
    if (!space_query_sequence_retain(tail)) return false;
    if (!length) { *out = tail; return true; }
    SpaceQuerySequence *sequence = cetta_malloc(sizeof(*sequence));
    if (!sequence) { space_query_sequence_release(tail); return false; }
    *sequence = (SpaceQuerySequence){1u, items, length, tail};
    *out = sequence;
    return true;
}

static bool space_query_sequence_rest(SpaceQuerySequence *sequence,
                                       SpaceQuerySequence **out) {
    return space_query_sequence_new(sequence->items + 1u,
        sequence->length - 1u, sequence->tail, out);
}

static bool space_query_witness_retain(SpaceQueryWitness *witness) {
    if (!witness) return true;
    if (witness->references == SIZE_MAX) return false;
    witness->references++;
    return true;
}

static void space_query_witness_release(SpaceQueryWitness *witness) {
    while (witness && --witness->references == 0u) {
        SpaceQueryWitness *previous = witness->previous;
        free(witness);
        witness = previous;
    }
}

static SpaceQueryWork *space_query_work_new(SpaceQuerySequence *sequence,
        SpaceQueryWitness *witnesses, const Bindings *seed) {
    SpaceQueryWork *work = cetta_malloc(sizeof(*work));
    if (!work) return NULL;
    memset(work, 0, sizeof(*work));
    bindings_init(&work->seed);
    bindings_init(&work->candidate);
    if (!bindings_clone(&work->seed, seed)) {
        bindings_free(&work->seed); free(work); return NULL;
    }
    if (!space_query_sequence_retain(sequence)) {
        bindings_free(&work->seed); free(work); return NULL;
    }
    if (!space_query_witness_retain(witnesses)) {
        space_query_sequence_release(sequence);
        bindings_free(&work->seed); free(work); return NULL;
    }
    work->sequence = sequence;
    work->witnesses = witnesses;
    return work;
}

static void space_query_work_free(SpaceQueryWork *work) {
    if (!work) return;
    space_query_sequence_release(work->sequence);
    space_query_witness_release(work->witnesses);
    bindings_free(&work->seed);
    bindings_free(&work->candidate);
    space_occurrence_cursor_release(&work->occurrences);
    match_atoms_cursor_free(work->matcher);
    space_query_candidate_arena_free(work->candidate_arena);
    free(work);
}

void space_query_cursor_free(SpaceQueryCursor *cursor) {
    if (!cursor) return;
    while (cursor->work) {
        SpaceQueryWork *work = cursor->work;
        cursor->work = work->previous;
        space_query_work_free(work);
    }
    space_query_witness_release(cursor->last_witnesses);
    bindings_free(&cursor->seed);
    binding_set_free(&cursor->fallback_rows);
    space_read_view_release(&cursor->reads);
    space_occurrence_cursor_release(&cursor->captured_source);
    free(cursor);
}

bool space_match_backend_has_native_occurrences(const Space *space) {
    return space && (space->match_backend.ops == &NATIVE_BACKEND_OPS ||
        space->match_backend.ops == &NATIVE_CANDIDATE_EXACT_BACKEND_OPS);
}

static SpaceQueryCursor *space_query_cursor_new_internal(Space *space, Arena *arena,
    Atom *pattern, const Bindings *seed, bool captured) {
    CETTA_SCOPED_SPACE_MATCHES(shared_read, space, pattern);
    if (!space || !arena || !pattern) return NULL;
    SpaceQueryCursor *cursor = cetta_malloc(sizeof(*cursor));
    if (!cursor) return NULL;
    memset(cursor, 0, sizeof(*cursor));
    cursor->space = space;
    cursor->arena = arena;
    cursor->pattern = pattern;
    cursor->captured = captured;
    bindings_init(&cursor->seed);
    binding_set_init(&cursor->fallback_rows);
    if (!space_read_view_capture(space, &cursor->reads)) {
        space_query_cursor_free(cursor); return NULL;
    }
    if (seed && !bindings_clone(&cursor->seed, seed)) {
        space_query_cursor_free(cursor); return NULL;
    }
    cursor->incremental = space_read_view_has_incremental_occurrences(&cursor->reads);
    if (captured) {
        cursor->incremental = cursor->incremental && !space->overlay_base &&
            !space->dep_count && !space->module_own_view;
        if (cursor->incremental &&
            !space_occurrence_cursor_init_scan(space, &cursor->captured_source)) {
            space_query_cursor_free(cursor); return NULL;
        }
    }
    if (!cursor->incremental && space_read_view_uses_occurrence_source(&cursor->reads)) {
        cursor->fallback_started = cursor->fallback_constructed = true;
        cursor->fallback_complete = false;
    }
    if (cursor->incremental) {
        SpaceQuerySequence *sequence = NULL;
        if (space_query_sequence_new(&cursor->pattern, 1u, NULL, &sequence)) {
            cursor->work = space_query_work_new(sequence, NULL, &cursor->seed);
            space_query_sequence_release(sequence);
        }
        if (!cursor->work) { space_query_cursor_free(cursor); return NULL; }
    }
    return cursor;
}

SpaceQueryCursor *space_query_cursor_new(Space *space, Arena *arena,
    Atom *pattern, const Bindings *seed) {
    return space_query_cursor_new_internal(space,arena,pattern,seed,false);
}

SpaceQueryCursor *space_query_cursor_new_captured(Space *space, Arena *arena,
    Atom *pattern, const Bindings *seed) {
    return space_query_cursor_new_internal(space,arena,pattern,seed,true);
}

/* One transport for both immutable metadata chains preserves their internal
 * sharing while giving the new cursor its own reference counters. Each map
 * entry owns a temporary reference until the complete cursor is installed.
 * In particular, a sequence span must not keep &source_cursor->pattern. */
typedef enum {
    SPACE_QUERY_CLONE_SEQUENCE,
    SPACE_QUERY_CLONE_WITNESS,
} SpaceQueryCloneKind;

typedef struct {
    const void *source;
    void *copy;
    SpaceQueryCloneKind kind;
    bool linked;
} SpaceQueryCloneEntry;

typedef struct {
    SpaceQueryCloneEntry *entries;
    size_t capacity;
    size_t used;
    Atom *const *pattern_source;
    Atom *const *pattern_copy;
    Arena *arena;
    AtomDeepCopySession *atoms;
} SpaceQueryClone;

static size_t space_query_clone_hash(const void *key) {
    uintptr_t value = (uintptr_t)key >> 3u;
    value ^= value >> 17u;
    value *= (uintptr_t)UINT64_C(0x9e3779b97f4a7c15);
    return (size_t)(value ^ (value >> 23u));
}

static SpaceQueryCloneEntry *space_query_clone_find(
        SpaceQueryClone *map, const void *key) {
    if (!map->capacity || !key) return NULL;
    size_t slot = space_query_clone_hash(key) & (map->capacity - 1u);
    while (map->entries[slot].source && map->entries[slot].source != key)
        slot = (slot + 1u) & (map->capacity - 1u);
    return &map->entries[slot];
}

static bool space_query_clone_reserve(SpaceQueryClone *map) {
    if (map->used < map->capacity / 2u) return true;
    size_t capacity = map->capacity ? map->capacity * 2u : 16u;
    if (capacity < map->capacity || capacity > SIZE_MAX / sizeof(*map->entries))
        return false;
    SpaceQueryCloneEntry *entries = calloc(capacity, sizeof(*entries));
    if (!entries) return false;
    SpaceQueryClone old = *map;
    map->entries = entries;
    map->capacity = capacity;
    for (size_t i = 0u; i < old.capacity; i++)
        if (old.entries[i].source)
            *space_query_clone_find(map, old.entries[i].source) = old.entries[i];
    free(old.entries);
    return true;
}

static const void *space_query_clone_next(const void *node, SpaceQueryCloneKind kind) {
    return kind == SPACE_QUERY_CLONE_SEQUENCE
        ? (const void *)((const SpaceQuerySequence *)node)->tail
        : (const void *)((const SpaceQueryWitness *)node)->previous;
}

static bool space_query_clone_chain(SpaceQueryClone *map, const void *root,
                                    SpaceQueryCloneKind kind, void **out) {
    *out = NULL;
    if (!root) return true;
    for (const void *node = root; node; node = space_query_clone_next(node, kind)) {
        if (!space_query_clone_reserve(map)) return false;
        SpaceQueryCloneEntry *entry = space_query_clone_find(map, node);
        if (entry->source) {
            /* An unlinked entry on this chain would close a metadata cycle. */
            if (entry->kind != kind || !entry->linked) return false;
            break;
        }
        void *copy;
        if (kind == SPACE_QUERY_CLONE_SEQUENCE) {
            const SpaceQuerySequence *source = node;
            if (!source->references || !source->length || !source->items ||
                (source->items == map->pattern_source && source->length != 1u))
                return false;
            SpaceQuerySequence *sequence = malloc(sizeof(*sequence));
            if (!sequence) return false;
            /* Other spans are slices of borrowed immutable query Atoms.
             * The sole cursor-local span has length one, so rest() cannot
             * create a nonempty slice into the retired cursor shell. */
            Atom *const *items = source->items == map->pattern_source
                ? map->pattern_copy : source->items;
            if (map->atoms && source->items != map->pattern_source) {
                if (!cetta_expr_len_mul_fits_size(source->length, sizeof(Atom *))) {
                    free(sequence); return false;
                }
                Atom **owned = arena_alloc(map->arena,
                    (size_t)source->length * sizeof(*owned));
                for (CettaExprIndex i = 0u; i < source->length; i++) {
                    owned[i] = atom_deep_copy_session_copy(map->atoms, source->items[i]);
                    if (!owned[i]) { free(sequence); return false; }
                }
                /* These pointer arrays are query metadata. Their Atom entries
                 * use the enclosing graph transport; the arrays live with the
                 * destination arena, including later rest() spans. */
                items = owned;
            }
            *sequence = (SpaceQuerySequence){1u, items, source->length, NULL};
            copy = sequence;
        } else {
            const SpaceQueryWitness *source = node;
            if (!source->references) return false;
            SpaceQueryWitness *witness = malloc(sizeof(*witness));
            if (!witness) return false;
            Atom *identity = source->identity && map->atoms
                ? atom_deep_copy_session_copy(map->atoms, source->identity) : source->identity;
            if (source->identity && !identity) { free(witness); return false; }
            *witness = (SpaceQueryWitness){1u, source->read, source->index, NULL, identity};
            copy = witness;
        }
        *entry = (SpaceQueryCloneEntry){node, copy, kind, false};
        map->used++;
    }
    for (const void *node = root; node; node = space_query_clone_next(node, kind)) {
        SpaceQueryCloneEntry *entry = space_query_clone_find(map, node);
        if (entry->linked) break;
        const void *next = space_query_clone_next(node, kind);
        void *copy = next ? space_query_clone_find(map, next)->copy : NULL;
        if (kind == SPACE_QUERY_CLONE_SEQUENCE) {
            if (!space_query_sequence_retain(copy)) return false;
            ((SpaceQuerySequence *)entry->copy)->tail = copy;
        } else {
            if (!space_query_witness_retain(copy)) return false;
            ((SpaceQueryWitness *)entry->copy)->previous = copy;
        }
        entry->linked = true;
    }
    void *copy = space_query_clone_find(map, root)->copy;
    bool retained = kind == SPACE_QUERY_CLONE_SEQUENCE
        ? space_query_sequence_retain(copy) : space_query_witness_retain(copy);
    if (retained) *out = copy;
    return retained;
}

static void space_query_clone_free(SpaceQueryClone *map) {
    for (size_t i = 0u; i < map->capacity; i++) {
        SpaceQueryCloneEntry *entry = &map->entries[i];
        if (!entry->source) continue;
        if (entry->kind == SPACE_QUERY_CLONE_SEQUENCE)
            space_query_sequence_release(entry->copy);
        else
            space_query_witness_release(entry->copy);
    }
    free(map->entries);
}

static bool space_query_clone_bindings(Bindings *out, const Bindings *source,
        Arena *arena, AtomDeepCopySession *atoms) {
    return bindings_clone(out, source) &&
        (!atoms || bindings_copy_owned_atoms_with_session(out, arena, atoms));
}

static SpaceQueryCursor *space_query_cursor_clone_internal(
        const SpaceQueryCursor *source, Arena *arena, AtomDeepCopySession *atoms) {
    CETTA_SCOPED_SPACE_MATCHES(shared_read, source ? source->space : NULL,
                               source ? source->pattern : NULL);
    if (!source || !source->space || !source->arena || !source->pattern ||
        source->fallback_position > source->fallback_rows.len ||
        source->fallback_rows.len > source->fallback_rows.cap ||
        (source->fallback_rows.len && !source->fallback_rows.items)) return NULL;
    SpaceQueryCursor *copy = calloc(1u, sizeof(*copy));
    if (!copy) return NULL;
    SpaceQueryClone transport = {
        .pattern_source = &source->pattern, .pattern_copy = &copy->pattern,
        .arena = arena, .atoms = atoms,
    };
    copy->space = source->space;
    copy->arena = atoms ? arena : source->arena;
    copy->pattern = atoms ? atom_deep_copy_session_copy(atoms, source->pattern)
                          : source->pattern;
    copy->fallback_position = source->fallback_position;
    copy->incremental = source->incremental;
    copy->captured = source->captured;
    copy->fallback_started = source->fallback_started;
    copy->fallback_constructed = source->fallback_constructed;
    copy->fallback_complete = source->fallback_complete;
    copy->last_row = source->last_row;
    bindings_init(&copy->seed);
    binding_set_init(&copy->fallback_rows);
    if (!copy->pattern || !space_read_view_clone(&source->reads, &copy->reads) ||
        !space_query_clone_bindings(&copy->seed, &source->seed, arena, atoms)) goto fail;
    if ((source->captured_source.pinned || source->captured_source.source_ops) &&
        !space_occurrence_cursor_clone(&source->captured_source, &copy->captured_source)) goto fail;
    for (CettaIndex i = 0u; i < source->fallback_rows.len; i++) {
        if (!binding_set_push(&copy->fallback_rows, &source->fallback_rows.items[i]) ||
            (atoms && !bindings_copy_owned_atoms_with_session(
                &copy->fallback_rows.items[i], arena, atoms)))
            goto fail;
    }
    void *chain;
    if (!space_query_clone_chain(&transport, source->last_witnesses,
            SPACE_QUERY_CLONE_WITNESS, &chain)) goto fail;
    copy->last_witnesses = chain;
    SpaceQueryWork **target = &copy->work;
    for (const SpaceQueryWork *work = source->work; work; work = work->previous) {
        SpaceQueryWork *item = calloc(1u, sizeof(*item));
        if (!item) goto fail;
        *target = item;
        target = &item->previous;
        bindings_init(&item->seed);
        bindings_init(&item->candidate);
        item->grounded = atoms && work->grounded
            ? atom_deep_copy_session_copy(atoms, work->grounded) : work->grounded;
        item->branch = work->branch;
        item->candidate_index = work->candidate_index;
        item->kind = work->kind;
        item->candidate_ready = work->candidate_ready;
        item->blocked = work->blocked;
        if ((work->grounded && !item->grounded) ||
            !space_query_clone_bindings(&item->seed, &work->seed, arena, atoms) ||
            !space_query_clone_bindings(&item->candidate, &work->candidate, arena, atoms)) goto fail;
        if (!space_query_clone_chain(&transport, work->sequence,
                SPACE_QUERY_CLONE_SEQUENCE, &chain)) goto fail;
        item->sequence = chain;
        if (!space_query_clone_chain(&transport, work->witnesses,
                SPACE_QUERY_CLONE_WITNESS, &chain)) goto fail;
        item->witnesses = chain;
        if ((work->occurrences.pinned || work->occurrences.logical_scan || work->occurrences.source_ops) &&
            !space_occurrence_cursor_clone(&work->occurrences, &item->occurrences))
            goto fail;
        if (work->matcher) {
            if (work->candidate_arena) {
                /* Source matching owns all its inputs, including the pattern
                 * and seed, in one private arena. Its transport therefore
                 * needs no mutation of an already-used enclosing arena map. */
                item->candidate_arena = space_query_candidate_arena_new();
                AtomDeepCopySession *private_copy = item->candidate_arena
                    ? atom_deep_copy_session_new(&item->candidate_arena->arena) : NULL;
                AtomDeepCopyArenaPair pair = {&work->candidate_arena->arena,
                    item->candidate_arena ? &item->candidate_arena->arena : NULL};
                if (private_copy && atom_deep_copy_session_set_arena_map(private_copy, &pair, 1u))
                    item->matcher = match_atoms_cursor_copy_to_arena(work->matcher,
                        &item->candidate_arena->arena, private_copy);
                atom_deep_copy_session_free(private_copy);
            } else {
                item->matcher = atoms
                    ? match_atoms_cursor_copy_to_arena(work->matcher, arena, atoms)
                    : match_atoms_cursor_clone(work->matcher);
            }
            if (!item->matcher) goto fail;
        }
    }
    space_query_clone_free(&transport);
    return copy;
fail:
    space_query_cursor_free(copy);
    space_query_clone_free(&transport);
    return NULL;
}

SpaceQueryCursor *space_query_cursor_clone(const SpaceQueryCursor *source) {
    return space_query_cursor_clone_internal(source, NULL, NULL);
}

SpaceQueryCursor *space_query_cursor_copy_to_arena(const SpaceQueryCursor *source,
        Arena *arena, AtomDeepCopySession *atoms) {
    if (!source || !atom_deep_copy_session_relocation_targets(atoms, arena) ||
        !atom_deep_copy_session_maps_arena(atoms, source->arena, arena)) return NULL;
    return space_query_cursor_clone_internal(source, arena, atoms);
}

bool space_query_cursor_incremental(const SpaceQueryCursor *cursor) {
    return cursor && cursor->incremental;
}

static void space_query_cursor_pop(SpaceQueryCursor *cursor) {
    SpaceQueryWork *work = cursor->work;
    cursor->work = work->previous;
    space_query_work_free(work);
}

static SpaceQueryCursorStep space_query_cursor_publish_candidate(
        SpaceQueryCursor *cursor, SpaceQueryWork *work) {
    SpaceQuerySequence *rest = NULL;
    if (!space_query_sequence_rest(work->sequence, &rest))
        return SPACE_QUERY_CURSOR_CAPACITY;
    SpaceQueryWitness *witness = cetta_malloc(sizeof(*witness));
    if (!witness || !space_query_witness_retain(work->witnesses)) {
        free(witness); space_query_sequence_release(rest);
        return SPACE_QUERY_CURSOR_CAPACITY;
    }
    Atom *identity = NULL;
    if (work->occurrences.source_ops && work->occurrences.source_ops->identity) {
        identity = space_occurrence_cursor_identity(&work->occurrences,
            work->candidate_index, cursor->arena);
        if (!identity) {
            space_query_witness_release(work->witnesses);
            free(witness); space_query_sequence_release(rest);
            return SPACE_QUERY_CURSOR_CAPACITY;
        }
    }
    *witness = (SpaceQueryWitness){1u, cursor->reads.root,
        work->candidate_index, work->witnesses, identity};
    SpaceQueryWork *child = space_query_work_new(rest, witness, &work->candidate);
    space_query_sequence_release(rest);
    space_query_witness_release(witness);
    if (!child) return SPACE_QUERY_CURSOR_CAPACITY;
    child->previous = work;
    cursor->work = child;
    bindings_free(&work->candidate);
    bindings_init(&work->candidate);
    work->candidate_ready = false;
    return SPACE_QUERY_CURSOR_PROGRESS;
}

SpaceQueryCursorStep space_query_cursor_step_with_budget(SpaceQueryCursor *cursor,
        uint64_t match_nodes, Bindings *out) {
    CETTA_SCOPED_SPACE_MATCHES(shared_read, cursor ? cursor->space : NULL,
                               cursor ? cursor->pattern : NULL);
    if (!cursor || !out) return SPACE_QUERY_CURSOR_CAPACITY;
    if (!match_nodes) return SPACE_QUERY_CURSOR_PROGRESS;
    cursor->last_row = false;
    space_query_witness_release(cursor->last_witnesses);
    cursor->last_witnesses = NULL;
    if ((!cursor->captured || (!cursor->incremental && !cursor->fallback_started)) &&
        !space_read_view_is_current(&cursor->reads))
        return SPACE_QUERY_CURSOR_INVALIDATED;
    if (!cursor->incremental) {
        if (!cursor->fallback_started) {
            bool complete = true;
            cursor->fallback_constructed = space_query_bindings_rec(cursor->space,
                cursor->arena, cursor->pattern, &cursor->seed,
                &cursor->fallback_rows, &complete);
            cursor->fallback_complete = cursor->fallback_constructed && complete;
            cursor->fallback_started = true;
            if (!space_read_view_is_current(&cursor->reads))
                return SPACE_QUERY_CURSOR_INVALIDATED;
            if (!cursor->fallback_constructed) return SPACE_QUERY_CURSOR_CAPACITY;
            return cursor->fallback_complete || cursor->fallback_rows.len
                ? SPACE_QUERY_CURSOR_PROGRESS : SPACE_QUERY_CURSOR_INCOMPLETE;
        }
        if (!cursor->fallback_constructed) return SPACE_QUERY_CURSOR_CAPACITY;
        if (cursor->fallback_position == cursor->fallback_rows.len)
            return cursor->fallback_complete ? SPACE_QUERY_CURSOR_END
                                             : SPACE_QUERY_CURSOR_INCOMPLETE;
        bindings_move(out, &cursor->fallback_rows.items[cursor->fallback_position++]);
        cursor->last_row = true;
        return SPACE_QUERY_CURSOR_ROW;
    }
    SpaceQueryWork *work = cursor->work;
    if (!work) return SPACE_QUERY_CURSOR_END;
    if (work->blocked) return work->blocked;
    if (!work->sequence) {
        if (!space_query_witness_retain(work->witnesses))
            return SPACE_QUERY_CURSOR_CAPACITY;
        cursor->last_witnesses = work->witnesses;
        bindings_move(out, &work->seed);
        space_query_cursor_pop(cursor);
        cursor->last_row = true;
        return SPACE_QUERY_CURSOR_ROW;
    }
    Atom *pattern = work->sequence->items[0];
    if (work->kind == SPACE_QUERY_WORK_ENTER) {
        if (space_query_is_connective(pattern)) {
            if (atom_is_symbol_id(pattern->expr.elems[0], g_builtin_syms.comma)) {
                SpaceQuerySequence *rest = NULL, *next = NULL;
                if (!space_query_sequence_rest(work->sequence, &rest))
                    return SPACE_QUERY_CURSOR_CAPACITY;
                bool ready = space_query_sequence_new(pattern->expr.elems + 1u,
                    pattern->expr.len - 1u, rest, &next);
                space_query_sequence_release(rest);
                if (!ready) return SPACE_QUERY_CURSOR_CAPACITY;
                space_query_sequence_release(work->sequence);
                work->sequence = next;
            } else {
                work->branch = 1u;
                work->kind = SPACE_QUERY_WORK_PIPE;
            }
            return SPACE_QUERY_CURSOR_PROGRESS;
        }
        work->grounded = bindings_apply_if_vars(&work->seed, cursor->arena, pattern);
        if (!work->grounded || !(cursor->captured
                ? space_occurrence_cursor_select(&cursor->captured_source, work->grounded, &work->occurrences)
                : (cursor->space->match_backend.ops->occurrence_ops
                    ? space_occurrence_cursor_init(cursor->space, work->grounded, &work->occurrences)
                    : space_occurrence_cursor_init_scan(cursor->space, &work->occurrences))))
            return SPACE_QUERY_CURSOR_CAPACITY;
        work->kind = SPACE_QUERY_WORK_ATOM;
        return SPACE_QUERY_CURSOR_PROGRESS;
    }
    if (work->kind == SPACE_QUERY_WORK_PIPE) {
        if (work->branch == pattern->expr.len) {
            space_query_cursor_pop(cursor);
            return SPACE_QUERY_CURSOR_PROGRESS;
        }
        SpaceQuerySequence *rest = NULL, *next = NULL;
        if (!space_query_sequence_rest(work->sequence, &rest))
            return SPACE_QUERY_CURSOR_CAPACITY;
        bool ready = space_query_sequence_new(pattern->expr.elems + work->branch,
            1u, rest, &next);
        space_query_sequence_release(rest);
        if (!ready) return SPACE_QUERY_CURSOR_CAPACITY;
        SpaceQueryWork *child = space_query_work_new(next, work->witnesses, &work->seed);
        space_query_sequence_release(next);
        if (!child) return SPACE_QUERY_CURSOR_CAPACITY;
        work->branch++;
        child->previous = work;
        cursor->work = child;
        return SPACE_QUERY_CURSOR_PROGRESS;
    }
    if (work->candidate_ready)
        return space_query_cursor_publish_candidate(cursor, work);
    if (work->matcher) goto match_candidate;
    CettaIndex index = 0u;
    SpaceOccurrenceCursorStep step = space_occurrence_cursor_next(&work->occurrences, &index, NULL);
    if (step == SPACE_OCCURRENCE_CURSOR_PROGRESS)
        return SPACE_QUERY_CURSOR_PROGRESS;
    if (step == SPACE_OCCURRENCE_CURSOR_INVALIDATED)
        return SPACE_QUERY_CURSOR_INVALIDATED;
    if (step == SPACE_OCCURRENCE_CURSOR_CAPACITY || step == SPACE_OCCURRENCE_CURSOR_INCOMPLETE) {
        work->blocked = step == SPACE_OCCURRENCE_CURSOR_CAPACITY
            ? SPACE_QUERY_CURSOR_CAPACITY : SPACE_QUERY_CURSOR_INCOMPLETE;
        return work->blocked;
    }
    if (step == SPACE_OCCURRENCE_CURSOR_END) {
        space_query_cursor_pop(cursor);
        return SPACE_QUERY_CURSOR_PROGRESS;
    }
    work->candidate_index = index;
    cetta_native_cost_charge(CETTA_COST_INDEX_VISIT, 1u);
    cetta_native_cost_charge(CETTA_COST_CANDIDATE_ROW, 1u);
    Atom *candidate = space_occurrence_cursor_atom(&work->occurrences, index);
    if (candidate && work->occurrences.source_ops) {
        if (!work->candidate_arena) work->candidate_arena = space_query_candidate_arena_new();
        AtomDeepCopySession *copy = work->candidate_arena
            ? atom_deep_copy_session_new(&work->candidate_arena->arena) : NULL;
        Bindings seed, logical_only;
        bindings_init(&seed); bindings_init(&logical_only);
        Atom *left = copy ? atom_deep_copy_session_copy(copy, work->grounded) : NULL;
        Atom *right = left ? atom_deep_copy_session_copy(copy, candidate) : NULL;
        bool forked = false;
        if (right) {
            BindingsBuilder fork;
            forked = bindings_builder_init(&fork, &work->seed);
            if (forked) bindings_builder_take(&fork, &seed);
            bindings_builder_free(&fork);
        }
        if (forked) {
            /* Matching changes logical substitutions only. Keep the caller's
             * orthogonal Need/receipt/weight product on work->seed, where its
             * existing enclosing transport preserves all sharing. */
            bindings_prime_assign(&seed, &logical_only);
            if (bindings_promote_logical_atoms_with_session(&seed, copy))
                work->matcher = match_atoms_cursor_new(left, right, &seed, &work->candidate_arena->arena);
        }
        bindings_free(&seed);
        bindings_free(&logical_only);
        atom_deep_copy_session_free(copy);
    } else {
        work->matcher = candidate ? match_atoms_cursor_new(
            work->grounded,candidate,&work->seed,cursor->arena) : NULL;
    }
    if (!work->matcher) {
        if (work->candidate_arena)
            arena_reset(&work->candidate_arena->arena, work->candidate_arena->empty);
        work->blocked = SPACE_QUERY_CURSOR_CAPACITY;
        return work->blocked;
    }
match_candidate:;
    CettaMatchCursorStep result = match_atoms_cursor_step(work->matcher,match_nodes);
    if (result == CETTA_MATCH_CURSOR_PROGRESS) return SPACE_QUERY_CURSOR_PROGRESS;
    if (result == CETTA_MATCH_CURSOR_INCOMPLETE || result == CETTA_MATCH_CURSOR_CAPACITY) {
        /* The undecided pair, path, transport and binding trail remain
         * owned. It is not a mismatch or a fresh attempt on the next poll. */
        work->blocked = result == CETTA_MATCH_CURSOR_INCOMPLETE
            ? SPACE_QUERY_CURSOR_INCOMPLETE : SPACE_QUERY_CURSOR_CAPACITY;
        return work->blocked;
    }
    if (result == CETTA_MATCH_CURSOR_MATCHED) {
        Bindings matched; bindings_init(&matched);
        bool ready = match_atoms_cursor_take(work->matcher, &matched);
        if (ready && work->candidate_arena)
            ready = bindings_promote_logical_delta_to_arena(&matched, &work->seed, cursor->arena);
        if (ready) {
            if (work->candidate_arena) bindings_prime_assign(&matched, &work->seed);
            bindings_move(&work->candidate, &matched);
        }
        bindings_free(&matched);
        if (!ready) {
            match_atoms_cursor_free(work->matcher);
            work->matcher = NULL;
            if (work->candidate_arena)
                arena_reset(&work->candidate_arena->arena, work->candidate_arena->empty);
            work->blocked = SPACE_QUERY_CURSOR_CAPACITY;
            return work->blocked;
        }
    }
    match_atoms_cursor_free(work->matcher);
    work->matcher = NULL;
    if (work->candidate_arena)
        arena_reset(&work->candidate_arena->arena, work->candidate_arena->empty);
    if (result == CETTA_MATCH_CURSOR_REFUTED) return SPACE_QUERY_CURSOR_PROGRESS;
    work->candidate_ready = true;
    return SPACE_QUERY_CURSOR_PROGRESS;
}

SpaceQueryCursorStep space_query_cursor_step(SpaceQueryCursor *cursor,
                                             Bindings *out) {
    return space_query_cursor_step_with_budget(cursor,32u,out);
}

bool space_query_cursor_visit_reads(const SpaceQueryCursor *cursor,
        SpaceQueryReadVisitor visitor, void *context) {
    CETTA_SCOPED_SPACE_MATCHES(shared_read, cursor ? cursor->space : NULL,
                               cursor ? cursor->pattern : NULL);
    return cursor && space_read_view_visit(&cursor->reads, visitor, context);
}

bool space_query_cursor_visit_witnesses(const SpaceQueryCursor *cursor,
        SpaceQueryWitnessVisitor visitor, void *context) {
    if (!cursor || !cursor->incremental || !cursor->last_row || !visitor)
        return false;
    size_t length = 0u;
    for (const SpaceQueryWitness *w = cursor->last_witnesses; w; w = w->previous) {
        if (w->identity) return false;
        if (length == SIZE_MAX / sizeof(w)) return false;
        length++;
    }
    const SpaceQueryWitness **ordered = length ? cetta_malloc(length * sizeof(*ordered)) : NULL;
    if (length && !ordered) return false;
    size_t index = length;
    for (const SpaceQueryWitness *w = cursor->last_witnesses; w; w = w->previous)
        ordered[--index] = w;
    bool accepted = true;
    for (index = 0u; accepted && index < length; index++)
        accepted = visitor(ordered[index]->read, ordered[index]->index, context);
    free(ordered);
    return accepted;
}

bool space_query_cursor_visit_occurrences(const SpaceQueryCursor *cursor,
        SpaceQueryOccurrenceVisitor visitor, void *context) {
    if (!cursor || !cursor->incremental || !cursor->last_row || !visitor) return false;
    size_t length = 0u;
    for (const SpaceQueryWitness *w = cursor->last_witnesses; w; w = w->previous) {
        if (length == SIZE_MAX / sizeof(w)) return false;
        length++;
    }
    const SpaceQueryWitness **ordered = length ? malloc(length * sizeof(*ordered)) : NULL;
    if (length && !ordered) return false;
    size_t index = length;
    for (const SpaceQueryWitness *w = cursor->last_witnesses; w; w = w->previous)
        ordered[--index] = w;
    bool accepted = true;
    for (index = 0u; accepted && index < length; index++) {
        const SpaceQueryWitness *w = ordered[index];
        Atom *identity = w->identity ? w->identity
            : w->index <= INT64_MAX ? atom_int(cursor->arena, (int64_t)w->index) : NULL;
        accepted = identity && visitor(w->read, identity, context);
    }
    free(ordered);
    return accepted;
}

void space_query_cursor_storage_census(const SpaceQueryCursor *cursor,
                                       CettaStorageCensus *census) {
    if (!cursor || !cetta_storage_object(census, cursor, sizeof(*cursor), CETTA_STORAGE_BLOCK))
        return;
    arena_storage_census(cursor->arena, census);
    space_read_view_storage_census(&cursor->reads, census);
    space_occurrence_cursor_storage_census(&cursor->captured_source, census);
    bindings_storage_census(&cursor->seed, census);
    cetta_storage_array(census, cursor->fallback_rows.items, cursor->fallback_rows.cap,
        sizeof(*cursor->fallback_rows.items), 0u);
    for (CettaIndex i = 0u; i < cursor->fallback_rows.len; i++)
        bindings_storage_census(&cursor->fallback_rows.items[i], census);
    const SpaceQueryWitness *last = cursor->last_witnesses;
    for (const SpaceQueryWork *work = cursor->work; work; work = work->previous) {
        if (!cetta_storage_object(census, work, sizeof(*work), CETTA_STORAGE_BLOCK)) break;
        bindings_storage_census(&work->seed, census);
        bindings_storage_census(&work->candidate, census);
        space_occurrence_cursor_storage_census(&work->occurrences, census);
        match_atoms_cursor_storage_census(work->matcher,census);
        if (work->candidate_arena && cetta_storage_object(census, work->candidate_arena,
                sizeof(*work->candidate_arena), CETTA_STORAGE_BLOCK))
            arena_storage_census(&work->candidate_arena->arena, census);
        for (const SpaceQuerySequence *seq = work->sequence; seq; seq = seq->tail)
            if (!cetta_storage_object(census, seq, sizeof(*seq), CETTA_STORAGE_BLOCK)) break;
        for (const SpaceQueryWitness *w = work->witnesses; w; w = w->previous)
            if (!cetta_storage_object(census, w, sizeof(*w), CETTA_STORAGE_BLOCK)) break;
    }
    for (const SpaceQueryWitness *w = last; w; w = w->previous)
        if (!cetta_storage_object(census, w, sizeof(*w), CETTA_STORAGE_BLOCK)) break;
}

bool disc_count_flat_bound_vars(
    const DiscNode *root, const Atom *pattern,
    const VarId *bind_ids, Atom *const *bind_values, size_t bind_len,
    CettaIndex *out_count);

/* Flat conjunctive match cardinality.  Patterns are occurrence-ordered
 * nested matches: each later pattern reads bindings from earlier ones.
 * False means the fragment does not apply and the caller must use ordinary
 * search.  A true result is the ordered bag size, duplicates included. */
enum {
    CETTA_FLAT_JOIN_MAX_PATTERNS = 8u,
    CETTA_FLAT_JOIN_MAX_BINDS = 64u,
    CETTA_FLAT_JOIN_MAX_ARITY = 16u,
};

typedef struct {
    VarId id;
    Atom *value;
} CettaFlatJoinBind;

typedef struct {
    const VarId *variables;
    size_t width;
    SpaceMatchProjectionVisit visit;
    void *context;
    SpaceMatchWitnessVisit witnesses;
} CettaFlatJoinProjection;

static Atom *cetta_flat_bind_value(const CettaFlatJoinBind *binds,
                                   size_t bind_len, VarId id);

static bool cetta_flat_scalar(const Atom *atom) {
    return atom && (atom->kind == ATOM_SYMBOL ||
        (atom->kind == ATOM_GROUNDED &&
        (atom->ground.gkind == GV_INT || atom->ground.gkind == GV_STRING ||
         atom->ground.gkind == GV_BOOL)));
}

static bool cetta_flat_projectable(const Atom *term, bool pattern) {
    if (atom_is_carrier(term) || term->expr.elems[0]->kind != ATOM_SYMBOL)
        return false;
    for (CettaExprIndex i = 1u; i < term->expr.len; ++i) {
        const Atom *cell = term->expr.elems[i];
        if (!(pattern && cell->kind == ATOM_VAR) && !cetta_flat_scalar(cell))
            return false;
    }
    return true;
}

static bool cetta_flat_join_pattern_ok(const Atom *pattern) {
    if (!pattern || pattern->kind != ATOM_EXPR ||
        pattern->expr.len == 0u ||
        (size_t)pattern->expr.len > CETTA_FLAT_JOIN_MAX_ARITY)
        return false;
    for (CettaExprIndex index = 0u; index < pattern->expr.len; index++) {
        const Atom *item = pattern->expr.elems[index];
        if (!item)
            return false;
        if (item->kind == ATOM_VAR)
            continue;
        if (atom_has_vars((Atom *)item))
            return false;
    }
    return true;
}

static int cetta_flat_join_bind(
    CettaFlatJoinBind *binds, size_t *bind_len,
    Atom *pattern_item, Atom *fact_item) {
    if (!pattern_item || !fact_item)
        return 0;
    if (pattern_item->kind == ATOM_VAR) {
        for (size_t index = 0u; index < *bind_len; index++) {
            if (var_id_eq(binds[index].id, pattern_item->var_id))
                return atom_eq_with_resolved_spaces(binds[index].value, fact_item) ? 1 : 0;
        }
        if (*bind_len >= CETTA_FLAT_JOIN_MAX_BINDS)
            return -1;
        binds[*bind_len].id = pattern_item->var_id;
        binds[*bind_len].value = fact_item;
        (*bind_len)++;
        return 1;
    }
    return atom_eq_with_resolved_spaces(pattern_item, fact_item) ? 1 : 0;
}

static Atom *cetta_flat_join_resolve(
    Arena *arena, Atom *pattern,
    const CettaFlatJoinBind *binds, size_t bind_len) {
    if (!arena || !pattern || pattern->kind != ATOM_EXPR ||
        (size_t)pattern->expr.len > CETTA_FLAT_JOIN_MAX_ARITY)
        return NULL;
    Atom *children[CETTA_FLAT_JOIN_MAX_ARITY];
    for (CettaExprIndex index = 0u; index < pattern->expr.len; index++) {
        Atom *item = pattern->expr.elems[index];
        if (item->kind == ATOM_VAR) {
            Atom *bound = NULL;
            for (size_t bind = 0u; bind < bind_len; bind++) {
                if (var_id_eq(binds[bind].id, item->var_id)) {
                    bound = binds[bind].value;
                    break;
                }
            }
            children[index] = bound ? bound : item;
        } else {
            children[index] = item;
        }
    }
    return atom_expr(arena, children, pattern->expr.len);
}

typedef struct {
    uint32_t columns;
    uint32_t rejected;
    CettaCount refuted;
} CettaProjectionRent;

typedef enum {
    CETTA_TAIL_START,
    CETTA_TAIL_FIRST,
    CETTA_TAIL_SECOND,
    CETTA_TAIL_WALK,
    CETTA_TAIL_ORDINARY,
} CettaTailPhase;

typedef struct {
    CettaTailPhase phase;
    CettaSpacePostingCursor postings[2];
    CettaSpacePostingRead second;
    CettaIndex first_unread;
} CettaJoinTail;

typedef struct {
    SpaceMatchScan scans[CETTA_FLAT_JOIN_MAX_PATTERNS];
    size_t bind_marks[CETTA_FLAT_JOIN_MAX_PATTERNS];
    CettaIndex witnesses[CETTA_FLAT_JOIN_MAX_PATTERNS];
    bool open[CETTA_FLAT_JOIN_MAX_PATTERNS];
    CettaFlatJoinBind binds[CETTA_FLAT_JOIN_MAX_BINDS];
    uint8_t output_slots[CETTA_FLAT_JOIN_MAX_BINDS];
    bool output_slots_ready;
    Space *space;
    const SpaceHeadSnapshot *snapshot;
    Atom *const *patterns;
    size_t count, level, bind_len;
    /* Each appended witness belongs to the last changed read in source order.
     * That read drives the search. COUNT denotes an ordinary full read. */
    size_t owner;
    CettaIndex previous_ceiling;
    bool swap_tail;
    CettaJoinTail tail;
    CettaProjectionRent rents[CETTA_FLAT_JOIN_MAX_PATTERNS];
    CettaSpaceProjectionBuild *build;
    Arena scratch;
    ArenaMark scratch_origin;
    uint64_t total;
} CettaFlatJoin;

struct SpaceMatchProjectionCursor {
    CettaFlatJoin join;
    const VarId *variables;
    size_t width;
    SpaceMatchProjectionStatus status;
};

typedef struct {
    SpaceMatchProjectionStatus status;
    uint64_t used;
} CettaFlatJoinProgress;

static void cetta_flat_join_init(CettaFlatJoin *join, Space *space,
                                const SpaceHeadSnapshot *snapshot,
                                Atom *const *patterns, size_t count) {
    memset(join->open, 0, sizeof(join->open));
    memset(join->rents, 0, sizeof(join->rents));
    join->space = space;
    join->snapshot = snapshot;
    join->patterns = patterns;
    join->count = count;
    join->level = join->bind_len = 0u;
    join->owner = count;
    join->previous_ceiling = 0u;
    join->swap_tail = false;
    join->tail = (CettaJoinTail){0};
    join->build = NULL;
    join->output_slots_ready = false;
    join->total = 0u;
    arena_init(&join->scratch);
    arena_set_runtime_kind(&join->scratch, CETTA_ARENA_RUNTIME_KIND_SCRATCH);
    arena_set_hashcons(&join->scratch, NULL);
    join->scratch_origin = arena_mark(&join->scratch);
}

static void cetta_flat_join_close(CettaFlatJoin *join) {
    for (size_t i = 0u; i < join->count; ++i)
        if (join->open[i]) space_match_scan_release(&join->scans[i]);
    space_path_index_projection_build_free(join->build);
    arena_free(&join->scratch);
}

/* Pay for a compound posting with candidates that its bound columns
 * refuted. Buy between scans, where a new posting cannot change an active
 * cursor's frontier. A contiguous prefix already has its own access path. */
static void cetta_projection_price(CettaFlatJoin *join, const Atom *resolved,
                                    CettaProjectionRent *rent) {
    _Static_assert(CETTA_FLAT_JOIN_MAX_ARITY <= 32u, "projection column mask");
    if (!space_path_index_may_select(resolved)) {
        *rent = (CettaProjectionRent){0};
        return;
    }
    uint32_t mask = 0u;
    CettaExprIndex columns[CETTA_FLAT_JOIN_MAX_ARITY];
    size_t count = 0u;
    for (CettaExprIndex i = 1u; i < resolved->expr.len; ++i) {
        if (resolved->expr.elems[i]->kind == ATOM_VAR) continue;
        mask |= UINT32_C(1) << i;
        columns[count++] = i;
    }
    if (count < 2u || columns[count - 1u] == count) mask = 0u;
    if (rent->columns != mask) *rent = (CettaProjectionRent){.columns = mask};
    if (rent->refuted && rent->refuted >= join->space->native.len) {
        if (join->snapshot) {
            uint32_t wanted = space_path_index_projection_refine(
                join->space, resolved, mask, rent->rejected);
            size_t width = 0u;
            for (size_t field = 0u; field < count; ++field)
                if ((wanted >> columns[field]) & 1u)
                    columns[width++] = columns[field];
            join->build = space_path_index_projection_build_open(join->space, columns, width);
        } else {
            (void)space_path_index_prepare_projection(join->space, columns, count);
        }
        rent->refuted = 0u;
        rent->rejected = 0u;
    }
}

static size_t cetta_join_read_at(const CettaFlatJoin *join, size_t level) {
    if (join->owner == join->count) return level;
    if (level == 0u) return join->owner;
    return level <= join->owner ? level - 1u : level;
}

static CettaIndex cetta_join_ceiling(const CettaFlatJoin *join, size_t read) {
    if (read > join->owner) return join->previous_ceiling;
    return join->snapshot ? join->snapshot->cursor.ceiling : UINT64_MAX;
}

/* A single keyed projection that supplies only one new binding. Either
 * partner can supply it, leaving the other as an exact membership read. */
static bool cetta_join_partner(const CettaFlatJoin *join, size_t read, size_t binds,
                              CettaSpacePostingRead *posting, VarId *unbound) {
    const Atom *pattern = join->patterns[read];
    *posting = (CettaSpacePostingRead){
        .head = atom_symbol_current_id(pattern->expr.elems[0]), .length = pattern->expr.len,
        .ceiling = cetta_join_ceiling(join, read),
    };
    bool free_column = false;
    for (CettaExprIndex i = 1u; i < pattern->expr.len; ++i) {
        Atom *part = pattern->expr.elems[i];
        Atom *value = part->kind == ATOM_VAR
            ? cetta_flat_bind_value(join->binds, binds, part->var_id) : part;
        if (value) {
            if (posting->key) return false;
            posting->column = i;
            posting->key = value;
        } else {
            if (free_column && !var_id_eq(*unbound, part->var_id)) return false;
            *unbound = part->var_id;
            free_column = true;
        }
    }
    return posting->key && free_column;
}

static bool cetta_join_posting_reads(const CettaFlatJoin *join, size_t level, size_t binds,
                                     CettaSpacePostingRead reads[2]) {
    size_t partners[] = {cetta_join_read_at(join, level), cetta_join_read_at(join, level + 1u)};
    VarId first, second;
    return cetta_join_partner(join, partners[0], binds, &reads[0], &first) &&
        cetta_join_partner(join, partners[1], binds, &reads[1], &second) &&
        var_id_eq(first, second);
}

/* A preparation tick opens one posting or performs one ceiling comparison.
 * The chosen read receives its ordinary scan ticks after the two seeks. */
static bool cetta_join_prepare_tail(CettaFlatJoin *join, size_t level, size_t binds, bool indexed) {
    CettaJoinTail *tail = &join->tail;
    if (!indexed) tail->phase = CETTA_TAIL_ORDINARY;
    if (tail->phase == CETTA_TAIL_ORDINARY) return false;
    if (tail->phase == CETTA_TAIL_START) {
        CettaSpacePostingRead reads[2];
        if (!cetta_join_posting_reads(join, level, binds, reads)) {
            tail->phase = CETTA_TAIL_ORDINARY;
            return false;
        }
        bool opened = space_path_index_posting_open(join->space, &reads[0], &tail->postings[0]);
        tail->phase = opened ? CETTA_TAIL_FIRST : CETTA_TAIL_ORDINARY;
        tail->second = reads[1];
        return true;
    }
    CettaSpacePostingCursor *posting = &tail->postings[tail->phase == CETTA_TAIL_FIRST ? 0u : 1u];
    if (posting->lower != posting->upper) {
        if (!space_path_index_posting_clip(join->space, posting))
            tail->phase = CETTA_TAIL_ORDINARY;
        return true;
    }
    if (tail->phase == CETTA_TAIL_FIRST) {
        bool opened = space_path_index_posting_open(join->space, &tail->second, &tail->postings[1]);
        tail->phase = opened ? CETTA_TAIL_SECOND : CETTA_TAIL_ORDINARY;
        return true;
    }
    join->swap_tail = tail->postings[1].upper < tail->postings[0].upper;
    size_t read = cetta_join_read_at(join, level + join->swap_tail);
    join->rents[read] = (CettaProjectionRent){0};
    space_match_scan_init_empty(&join->scans[level]);
    join->open[level] = true;
    join->bind_marks[level] = binds;
    tail->phase = CETTA_TAIL_WALK;
    tail->first_unread = 0u;
    return false;
}

static CettaFlatJoinProgress cetta_flat_join_advance(
    CettaFlatJoin *join, const CettaFlatJoinProjection *project, bool indexed,
    bool count_trie, uint64_t allowance) {
    Space *space = join->space;
    Atom *const *patterns = join->patterns;
    size_t level = join->level, bind_len = join->bind_len;
    CettaFlatJoinBind *binds = join->binds;
    uint64_t used = join->build
        ? space_path_index_projection_build_advance(space, &join->build, allowance)
        : 0u;
    while (used < allowance) {
        ++used;
        bool tail_start = level != 0u && level + 2u == join->count;
        if (tail_start && !join->open[level]) {
            join->swap_tail = false;
            if (project && join->owner < join->count &&
                cetta_join_prepare_tail(join, level, bind_len, indexed))
                continue;
        }
        size_t read_level = level;
        if (join->swap_tail) {
            if (tail_start) ++read_level;
            else if (level + 1u == join->count) --read_level;
        }
        size_t read_at = cetta_join_read_at(join, read_level);
        bool anchor = read_at == join->owner;
        bool price = project && indexed && !anchor;
        CettaProjectionRent *rent = &join->rents[read_at];
        CettaIndex ceiling = cetta_join_ceiling(join, read_at);
        Atom *pattern = patterns[read_at];
        SpaceMatchScan *scan = &join->scans[level];
        if (!join->open[level]) {
            SpaceMatchCursorStatus status;
            if (join->snapshot && (anchor || !indexed)) {
                status = space_match_scan_open_snapshot(scan, join->snapshot, pattern,
                    anchor ? join->previous_ceiling : 0u);
            } else {
                Arena *scratch = &join->scratch;
                arena_reset(scratch, join->scratch_origin);
                Atom *resolved = cetta_flat_join_resolve(scratch, pattern, binds, bind_len);
                if (resolved && price) {
                    cetta_projection_price(join, resolved, rent);
                    if (join->build) {
                        used += space_path_index_projection_build_advance(
                            space, &join->build, allowance - used);
                        continue;
                    }
                }
                status = resolved ? space_match_scan_open(scan, space, scratch, resolved,
                    project ? SPACE_MATCH_SCAN_MODULE_ORDER : SPACE_MATCH_SCAN_INDEX_ORDER,
                    NULL) : SPACE_MATCH_CURSOR_FAILED;
            }
            if (status != SPACE_MATCH_CURSOR_READY) goto declined;
            join->open[level] = true;
            join->bind_marks[level] = bind_len;
        }

        SpaceMatchScanOccurrence occurrence = {0};
        SpaceMatchScanStep step;
        bool posting_walk = tail_start && join->tail.phase == CETTA_TAIL_WALK;
        if (posting_walk) {
            CettaJoinTail *tail = &join->tail;
            CettaSpacePostingCursor *posting = &tail->postings[join->swap_tail];
            CettaSpacePostingStep slot = posting->next == posting->upper
                ? CETTA_SPACE_POSTING_END
                : indexed ? space_path_index_posting_next(space, posting, &occurrence.index)
                          : CETTA_SPACE_POSTING_STALE;
            if (slot == CETTA_SPACE_POSTING_STALE) {
                if (space_match_scan_open_snapshot(scan, join->snapshot, pattern,
                        tail->first_unread) != SPACE_MATCH_CURSOR_READY)
                    goto declined;
                tail->phase = CETTA_TAIL_ORDINARY;
                continue;
            }
            step = slot == CETTA_SPACE_POSTING_END ? SPACE_MATCH_SCAN_END : SPACE_MATCH_SCAN_OCCURRENCE;
            if (slot == CETTA_SPACE_POSTING_ITEM)
                tail->first_unread = occurrence.index + 1u;
        } else step = space_match_scan_next_occurrence(scan, &occurrence);
        if (step != SPACE_MATCH_SCAN_OCCURRENCE && step != SPACE_MATCH_SCAN_END)
            goto declined;
        if (step == SPACE_MATCH_SCAN_END || occurrence.index >= ceiling) {
            space_match_scan_release(scan);
            join->open[level] = false;
            if (tail_start) join->tail.phase = CETTA_TAIL_START;
            if (level == 0u)
                return (CettaFlatJoinProgress){SPACE_MATCH_PROJECTION_DONE, used};
            bind_len = join->bind_marks[--level];
            continue;
        }
        Atom *fact = posting_walk ? space_occurrence_cursor_atom(
            &join->snapshot->cursor, occurrence.index) : space_match_scan_occurrence_stored(scan, occurrence);
        if (posting_walk && !fact) goto declined;
        /* Stored variables can match this pattern and belong to general search. */
        if (fact && fact->kind == ATOM_VAR) goto declined;
        if (!fact || fact->kind != ATOM_EXPR || fact->expr.len != pattern->expr.len)
            continue;
        /* A broad occurrence scan can still yield a different symbol head,
         * including an unrelated schema from the imported prefix. */
        if (project && fact->expr.elems[0]->kind == ATOM_SYMBOL &&
            atom_symbol_current_id(fact->expr.elems[0]) != atom_symbol_current_id(pattern->expr.elems[0]) &&
            !atom_is_carrier(fact))
            continue;
        if (project ? !cetta_flat_projectable(fact, false) : atom_has_vars(fact))
            goto declined;
        size_t marked = bind_len;
        bool matched = true;
        CettaExprIndex column = 0u;
        for (; matched && column < fact->expr.len; ++column) {
            int bound = cetta_flat_join_bind(binds, &bind_len,
                pattern->expr.elems[column], fact->expr.elems[column]);
            if (bound < 0) goto declined;
            matched = bound != 0;
        }
        if (!matched) {
            if (price && rent->refuted < UINT64_MAX) {
                uint32_t rejected = rent->columns & (UINT32_C(1) << (column - 1u));
                if (rejected) {
                    ++rent->refuted;
                    rent->rejected |= rejected;
                }
            }
            bind_len = marked;
            continue;
        }
        if (project) join->witnesses[read_at] = occurrence.index;
        if (level + 1u == join->count) {
            if (project) {
                if (!join->output_slots_ready) {
                    /* Every successful path first binds the same variables
                     * in pattern order, regardless of the fact values. */
                    for (size_t i = 0u; i < project->width; ++i) {
                        size_t slot = 0u;
                        while (slot < bind_len && !var_id_eq(binds[slot].id, project->variables[i]))
                            ++slot;
                        if (slot == bind_len) goto declined;
                        join->output_slots[i] = (uint8_t)slot;
                    }
                    join->output_slots_ready = true;
                }
                Atom *values[CETTA_FLAT_JOIN_MAX_BINDS];
                for (size_t i = 0u; i < project->width; ++i)
                    values[i] = binds[join->output_slots[i]].value;
                bool accepted = project->witnesses
                    ? project->witnesses(values, project->width, join->witnesses,
                        join->count, project->context)
                    : project->visit(values, project->width, project->context);
                if (!accepted)
                    return (CettaFlatJoinProgress){SPACE_MATCH_PROJECTION_STOPPED, used};
            }
            if (join->total == UINT64_MAX) goto declined;
            ++join->total;
            bind_len = marked;
            continue;
        }
        /* A final wildcard contributes its trie cardinality. */
        if (count_trie && level + 2u == join->count &&
            space->match_backend.native.match_trie &&
            !space->match_backend.native.match_trie_dirty) {
            VarId bind_ids[CETTA_FLAT_JOIN_MAX_BINDS];
            Atom *bind_values[CETTA_FLAT_JOIN_MAX_BINDS];
            for (size_t i = 0u; i < bind_len; ++i) {
                bind_ids[i] = binds[i].id;
                bind_values[i] = binds[i].value;
            }
            CettaIndex subcount;
            if (disc_count_flat_bound_vars(space->match_backend.native.match_trie,
                    patterns[level + 1u], bind_ids, bind_values, bind_len, &subcount)) {
                if (subcount > UINT64_MAX - join->total) goto declined;
                join->total += (uint64_t)subcount;
                bind_len = marked;
                continue;
            }
        }
        ++level;
    }
    join->level = level;
    join->bind_len = bind_len;
    return (CettaFlatJoinProgress){SPACE_MATCH_PROJECTION_PAUSED, used};
declined:
    return (CettaFlatJoinProgress){SPACE_MATCH_PROJECTION_DECLINED, used};
}

bool disc_project_flat_bound_column(
    Space *space, const DiscNode *root, const Atom *pattern,
    const VarId *bind_ids, Atom *const *bind_values, size_t bind_len,
    size_t column, uint64_t *count_out, __int128 *sum_out,
    int64_t *product_out, bool *product_ok);

static bool cetta_flat_conjunction(
    Space *space, Atom *const *patterns, size_t pattern_count,
    uint64_t *count_out, const CettaFlatJoinProjection *project) {
    if (count_out)
        *count_out = 0u;
    if (!space || !patterns || !count_out || pattern_count == 0u ||
        pattern_count > CETTA_FLAT_JOIN_MAX_PATTERNS)
        return false;
    space_settle_marks(space);
    if (space->overlay_base || space->dep_count != 0u ||
        (space->match_backend.kind != SPACE_ENGINE_NATIVE &&
         space->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT))
        return false;
    /* The trie holds the atoms only: it counts a pattern no fact kept in
     * a relation can meet; the scans read relations too. */
    bool atoms_only = true;
    for (size_t index = 0u; index < pattern_count; index++) {
        if (!cetta_flat_join_pattern_ok(patterns[index]) ||
            (project && !cetta_flat_projectable(patterns[index], true)))
            return false;
        atoms_only = atoms_only && !space_dense_may_meet(space, patterns[index]);
    }
    if (project && !atoms_only) return false;

    /* Two flat patterns: scan atoms in declaration order and sum the
     * second pattern from the trie.  The occurrence cursor's node-merge
     * is quadratic when a wildcard splits one leaf per node. */
    if (!project) space_match_native_ensure_trie(space);
    if (!project && pattern_count == 2u && atoms_only &&
        space->match_backend.native.match_trie &&
        !space->match_backend.native.match_trie_dirty) {
        CettaFlatJoinBind binds[CETTA_FLAT_JOIN_MAX_BINDS];
        VarId bind_ids[CETTA_FLAT_JOIN_MAX_BINDS];
        Atom *bind_values[CETTA_FLAT_JOIN_MAX_BINDS];
        uint64_t total = 0u;
        bool counted = true;
        CettaCount atom_count = space->native.len;
        for (CettaIndex atom_index = 0u; counted && atom_index < atom_count; atom_index++) {
            Atom *fact = space_get_at64(space, atom_index);
            /* A stored variable meets every pattern: ordinary search owns
             * it, as it owns a variable-bearing atom of the pattern's
             * shape. */
            if (fact && fact->kind == ATOM_VAR) {
                counted = false;
                break;
            }
            if (!fact || fact->kind != ATOM_EXPR ||
                fact->expr.len != patterns[0]->expr.len)
                continue;
            if (atom_has_vars(fact)) {
                counted = false;
                break;
            }
            size_t bind_len = 0u;
            bool matched = true;
            for (CettaExprIndex column = 0u;
                 matched && column < fact->expr.len; column++) {
                int bound = cetta_flat_join_bind(
                    binds, &bind_len, patterns[0]->expr.elems[column],
                    fact->expr.elems[column]);
                if (bound < 0) {
                    counted = false;
                    matched = false;
                    break;
                }
                if (bound == 0)
                    matched = false;
            }
            if (!counted || !matched)
                continue;
            for (size_t bind = 0u; bind < bind_len; bind++) {
                bind_ids[bind] = binds[bind].id;
                bind_values[bind] = binds[bind].value;
            }
            CettaIndex subcount = 0u;
            if (!disc_count_flat_bound_vars(
                    space->match_backend.native.match_trie,
                    patterns[1], bind_ids, bind_values, bind_len,
                    &subcount) ||
                subcount > UINT64_MAX - total) {
                counted = false;
                break;
            }
            total += (uint64_t)subcount;
        }
        if (counted) {
            *count_out = total;
            return true;
        }
    }

    CettaFlatJoin join;
    cetta_flat_join_init(&join, space, NULL, patterns, pattern_count);
    CettaFlatJoinProgress progress =
        cetta_flat_join_advance(&join, project, true, !project && atoms_only, UINT64_MAX);
    cetta_flat_join_close(&join);
    if (progress.status != SPACE_MATCH_PROJECTION_DONE) return false;
    *count_out = join.total;
    return true;
}

bool space_native_flat_conjunction_count(
    Space *space, Atom *const *patterns, size_t pattern_count,
    uint64_t *count_out) {
    return cetta_flat_conjunction(space, patterns, pattern_count, count_out, NULL);
}

static bool cetta_flat_projection_live(const Space *space) {
    return !space_is_ordered(space) && !space_has_marks(space) &&
           !space_reads_type_evidence(space);
}

bool space_match_native_project_conjunction(
    Space *space, Atom *const *patterns, size_t count,
    const VarId *variables, size_t width, SpaceMatchProjectionVisit visit, void *ctx) {
    if (!space || !patterns || !count || count > CETTA_FLAT_JOIN_MAX_PATTERNS ||
        !visit || (width && !variables) ||
        width > CETTA_FLAT_JOIN_MAX_BINDS || !cetta_flat_projection_live(space)) return false;
    CettaFlatJoinProjection project = {.variables = variables, .width = width,
        .visit = visit, .context = ctx};
    uint64_t matches;
    space_dense_settle_for_patterns(space, patterns, (CettaExprLen)count);
    CETTA_SCOPED_SPACE_MATCHES_EACH(read, space, patterns, count);
    /* A module's imported prefix may have schemata under unrelated heads.
     * The module-order scan includes the prefix. Each read still needs an
     * exact head, including the absence of an unheaded schematic occurrence
     * that could match it. */
    if (!space_contains_only_exact_atoms(space)) {
        for (size_t i = 0u; i < count; ++i) {
            if (!cetta_flat_join_pattern_ok(patterns[i]) ||
                !cetta_flat_projectable(patterns[i], true) ||
                !space_exact_head_certified(space, atom_symbol_current_id(patterns[i]->expr.elems[0])))
                return false;
        }
    }
    return cetta_flat_conjunction(space, patterns, count, &matches, &project);
}

static bool cetta_flat_snapshot_admits(
    const SpaceHeadSnapshot *snapshot, Atom *const *patterns, size_t count,
    const VarId *variables, size_t width) {
    if (!snapshot || !snapshot->heads || !snapshot->cursor.space || !patterns || !count ||
        count > CETTA_FLAT_JOIN_MAX_PATTERNS || (width && !variables) ||
        width > CETTA_FLAT_JOIN_MAX_BINDS) return false;
    for (size_t i = 0u; i < count; ++i)
        if (!cetta_flat_join_pattern_ok(patterns[i]) ||
            !cetta_flat_projectable(patterns[i], true)) return false;
    return true;
}

static bool cetta_flat_snapshot_indexed(const CettaFlatJoin *join) {
    Space *space = join->space;
    if (!space_head_snapshot_prefix_intact(join->snapshot) ||
        !cetta_flat_projection_live(space) || !space_match_scan_reads_as_engine(space) ||
        !space_contains_only_exact_atoms(space)) return false;
    /* Dense facts can participate after the ordinary live path settles
     * them. A captured input owns only its occurrences. */
    for (size_t i = 0u; i < join->count; ++i)
        if (space_dense_may_meet(space, join->patterns[i])) return false;
    return true;
}

bool space_match_native_project_snapshot(
    const SpaceHeadSnapshot *snapshot, Atom *const *patterns, size_t count,
    const VarId *variables, size_t width, SpaceMatchProjectionVisit visit, void *ctx) {
    return space_match_projection_run(snapshot, patterns, count, variables, width,
                                      UINT64_MAX, visit, ctx, NULL) == SPACE_MATCH_PROJECTION_DONE;
}

SpaceMatchProjectionStatus space_match_projection_run(
    const SpaceHeadSnapshot *snapshot, Atom *const *patterns, size_t count,
    const VarId *variables, size_t width, uint64_t allowance,
    SpaceMatchProjectionVisit visit, void *ctx, uint64_t *used) {
    if (used) *used = 0u;
    if (!visit || !cetta_flat_snapshot_admits(snapshot, patterns, count, variables, width))
        return SPACE_MATCH_PROJECTION_DECLINED;
    if (!allowance) return SPACE_MATCH_PROJECTION_PAUSED;
    Space *space = snapshot->cursor.space;
    CETTA_SCOPED_SPACE_MATCHES_EACH(read, space, patterns, count);
    CettaFlatJoin join;
    cetta_flat_join_init(&join, space, snapshot, patterns, count);
    CettaFlatJoinProjection project = {.variables = variables, .width = width,
        .visit = visit, .context = ctx};
    CettaFlatJoinProgress progress = cetta_flat_join_advance(
        &join, &project, cetta_flat_snapshot_indexed(&join), false, allowance);
    cetta_flat_join_close(&join);
    if (used) *used = progress.used;
    return progress.status;
}

SpaceMatchProjectionCursor *space_match_projection_open(
    const SpaceHeadSnapshot *snapshot, Atom *const *patterns, size_t count,
    const VarId *variables, size_t width) {
    if (!cetta_flat_snapshot_admits(snapshot, patterns, count, variables, width)) return NULL;
    SpaceMatchProjectionCursor *cursor = cetta_fallible_malloc(sizeof(*cursor));
    if (!cursor) return NULL;
    cetta_flat_join_init(&cursor->join, snapshot->cursor.space, snapshot, patterns, count);
    cursor->variables = variables;
    cursor->width = width;
    cursor->status = SPACE_MATCH_PROJECTION_PAUSED;
    return cursor;
}

bool space_match_projection_prefix(const SpaceHeadSnapshot *snapshot,
                                     SpaceMatchProjectionPrefix *prefix) {
    if (!prefix) return false;
    *prefix = (SpaceMatchProjectionPrefix){0};
    Space *space = snapshot ? snapshot->cursor.space : NULL;
    if (!space) return false;
    CETTA_SCOPED_SPACE_OBSERVE(read, space);
    if (space->overlay_base || !space_head_snapshot_prefix_intact(snapshot) ||
        !cetta_flat_projection_live(space))
        return false;
    *prefix = (SpaceMatchProjectionPrefix){
        snapshot->cursor.read.instance_id, snapshot->cursor.read.prefix_epoch, snapshot->cursor.ceiling
    };
    return true;
}

bool space_match_projection_extends(const SpaceHeadSnapshot *snapshot,
                                      SpaceMatchProjectionPrefix before) {
    SpaceMatchProjectionPrefix after;
    return before.instance_id && space_match_projection_prefix(snapshot, &after) &&
        before.instance_id == after.instance_id && before.prefix_epoch == after.prefix_epoch &&
        before.ceiling <= after.ceiling;
}

SpaceMatchProjectionCursor *space_match_projection_open_delta(
    const SpaceHeadSnapshot *snapshot, SpaceMatchProjectionPrefix before,
    Atom *const *patterns, size_t count, const VarId *variables, size_t width) {
    if (!space_match_projection_extends(snapshot, before)) return NULL;
    SpaceMatchProjectionCursor *cursor =
        space_match_projection_open(snapshot, patterns, count, variables, width);
    if (!cursor) return NULL;
    cursor->join.owner = 0u;
    cursor->join.previous_ceiling = before.ceiling;
    if (before.ceiling == snapshot->cursor.ceiling) cursor->status = SPACE_MATCH_PROJECTION_DONE;
    return cursor;
}

static SpaceMatchProjectionStatus cetta_projection_advance(
    SpaceMatchProjectionCursor *cursor, uint64_t allowance,
    CettaFlatJoinProjection project, uint64_t *used) {
    if (used) *used = 0u;
    if (!cursor || (!project.visit && !project.witnesses)) return SPACE_MATCH_PROJECTION_DECLINED;
    if (!allowance || cursor->status != SPACE_MATCH_PROJECTION_PAUSED) return cursor->status;
    CETTA_SCOPED_SPACE_MATCHES_EACH(read, cursor->join.space,
                                    cursor->join.patterns, cursor->join.count);
    project.variables = cursor->variables;
    project.width = cursor->width;
    CettaFlatJoin *join = &cursor->join;
    bool indexed = cetta_flat_snapshot_indexed(join);
    uint64_t remaining = allowance;
    do {
        CettaFlatJoinProgress progress =
            cetta_flat_join_advance(join, &project, indexed, false, remaining);
        remaining -= progress.used;
        if (progress.status != SPACE_MATCH_PROJECTION_DONE || join->owner + 1u >= join->count) {
            cursor->status = progress.status;
            break;
        }
        ++join->owner;
        join->level = join->bind_len = 0u;
        join->swap_tail = false;
        join->tail.phase = CETTA_TAIL_START;
        join->output_slots_ready = false;
    } while (remaining);
    if (used) *used = allowance - remaining;
    return cursor->status;
}

SpaceMatchProjectionStatus space_match_projection_advance(
    SpaceMatchProjectionCursor *cursor, uint64_t allowance,
    SpaceMatchProjectionVisit visit, void *ctx, uint64_t *used) {
    CettaFlatJoinProjection project = {.visit = visit, .context = ctx};
    return cetta_projection_advance(cursor, allowance, project, used);
}

SpaceMatchProjectionStatus space_match_projection_advance_witnesses(
    SpaceMatchProjectionCursor *cursor, uint64_t allowance,
    SpaceMatchWitnessVisit visit, void *ctx, uint64_t *used) {
    CettaFlatJoinProjection project = {.context = ctx, .witnesses = visit};
    return cetta_projection_advance(cursor, allowance, project, used);
}

void space_match_projection_free(SpaceMatchProjectionCursor *cursor) {
    if (!cursor) return;
    cetta_flat_join_close(&cursor->join);
    free(cursor);
}

static bool cetta_i128_add(__int128 left, __int128 right, __int128 *out) {
    const __int128 limit =
        (((__int128)INT64_MAX) << 64) | (__int128)UINT64_MAX;
    const __int128 floor = -limit - 1;
    if (right > 0 && left > limit - right)
        return false;
    if (right < 0 && left < floor - right)
        return false;
    *out = left + right;
    return true;
}

static bool cetta_mul_i64(int64_t left, int64_t right, int64_t *out) {
    __int128 product = (__int128)left * (__int128)right;
    if (product > (__int128)INT64_MAX || product < (__int128)INT64_MIN)
        return false;
    *out = (int64_t)product;
    return true;
}

static bool cetta_pow_i64(int64_t base, uint64_t exponent, int64_t *out) {
    int64_t result = 1;
    int64_t factor = base;
    if (exponent == 0u) {
        *out = 1;
        return true;
    }
    while (exponent > 0u) {
        if ((exponent & 1u) != 0u &&
            !cetta_mul_i64(result, factor, &result))
            return false;
        exponent >>= 1u;
        if (exponent > 0u && !cetta_mul_i64(factor, factor, &factor))
            return false;
    }
    *out = result;
    return true;
}

static bool cetta_flat_fact_column_int(
    const Atom *fact, size_t column, int64_t *out) {
    if (!fact || fact->kind != ATOM_EXPR ||
        column >= (size_t)fact->expr.len)
        return false;
    const Atom *cell = fact->expr.elems[column];
    if (!cell || cell->kind != ATOM_GROUNDED ||
        cell->ground.gkind != GV_INT)
        return false;
    *out = cell->ground.ival;
    return true;
}

/* 1: this ground atom matches.  0: it does not.  -1: a variable-bearing atom
 * of this arity can match, so the arithmetic fragment must decline. */
static int cetta_flat_atom_match(
    Atom *fact, Atom *pattern, CettaFlatJoinBind *binds, size_t *bind_len) {
    if (!fact || !pattern || fact->kind != ATOM_EXPR ||
        fact->expr.len != pattern->expr.len)
        return 0;
    if (atom_has_vars(fact)) {
        /* Two ground terms unify only when equal, so an atom that differs
         * from the pattern at a position where both are ground has no
         * unifier, whatever variables it holds elsewhere: an equation
         * `(= lhs rhs)` never matches `(obs $k $v)`. */
        for (CettaExprIndex column = 0u; column < fact->expr.len; column++) {
            Atom *expected = pattern->expr.elems[column];
            Atom *actual = fact->expr.elems[column];
            if (expected && actual && expected->kind != ATOM_VAR &&
                !atom_has_vars(actual) && !atom_eq_with_resolved_spaces(expected, actual))
                return 0;
        }
        return -1;
    }
    *bind_len = 0u;
    for (CettaExprIndex column = 0u; column < fact->expr.len; column++) {
        int bound = cetta_flat_join_bind(
            binds, bind_len, pattern->expr.elems[column],
            fact->expr.elems[column]);
        if (bound < 0)
            return -1;
        if (bound == 0) {
            *bind_len = 0u;
            return 0;
        }
    }
    return 1;
}

static bool cetta_moments_include(
    uint64_t *count, __int128 *sum, int64_t *product, bool *product_ok,
    int64_t value, uint64_t times) {
    if (times == 0u)
        return true;
    if (*count > UINT64_MAX - times)
        return false;
    __int128 term = (__int128)value * (__int128)times;
    __int128 next_sum = 0;
    if (!cetta_i128_add(*sum, term, &next_sum))
        return false;
    *sum = next_sum;
    *count += times;
    if (!*product_ok)
        return true;
    int64_t power = 1;
    if (!cetta_pow_i64(value, times, &power) ||
        !cetta_mul_i64(*product, power, product))
        *product_ok = false;
    return true;
}

bool space_native_flat_pattern_each_int(
    Space *space, Atom *pattern, size_t column,
    bool (*each)(int64_t value, void *ctx), void *ctx) {
    space_settle_marks(space);
    if (!space || !pattern || !each || space->overlay_base ||
        space->dep_count != 0u ||
        (space->match_backend.kind != SPACE_ENGINE_NATIVE &&
         space->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT) ||
        !cetta_flat_join_pattern_ok(pattern) ||
        column >= (size_t)pattern->expr.len)
        return false;
    /* A reader of atoms: the pattern's relation gives its facts back first. */
    space_dense_settle_for_pattern(space, pattern);
    CettaFlatJoinBind binds[CETTA_FLAT_JOIN_MAX_BINDS];
    CettaCount atom_count = space->native.len;
    for (CettaIndex atom_index = 0u; atom_index < atom_count; atom_index++) {
        Atom *fact = space_get_at64(space, atom_index);
        size_t bind_len = 0u;
        int matched = cetta_flat_atom_match(fact, pattern, binds, &bind_len);
        if (matched < 0)
            return false;
        if (matched == 0)
            continue;
        int64_t value = 0;
        if (!cetta_flat_fact_column_int(fact, column, &value) ||
            !each(value, ctx))
            return false;
    }
    return true;
}

/* An atom against a pattern with nested structure: 1 matches, 0 cannot
 * match, -1 undecided here.  Variables bind at their first occurrence and
 * later occurrences compare.  An atom holding variables is refuted by a
 * position where it and the pattern are both ground and differ; otherwise it
 * might unify, and the fragment declines. */
static int cetta_pattern_atom_refuted(const Atom *pattern, const Atom *fact,
                                     uint32_t depth) {
    if (!pattern || !fact || depth > 64u)
        return 0;
    if (pattern->kind == ATOM_VAR || fact->kind == ATOM_VAR)
        return 0;
    if (!atom_has_vars((Atom *)pattern) && !atom_has_vars((Atom *)fact))
        return !atom_eq_with_resolved_spaces((Atom *)pattern, (Atom *)fact);
    if (pattern->kind != ATOM_EXPR || fact->kind != ATOM_EXPR)
        return pattern->kind != fact->kind;
    if (pattern->expr.len != fact->expr.len)
        return 1;
    for (CettaExprIndex index = 0u; index < pattern->expr.len; index++) {
        if (cetta_pattern_atom_refuted(pattern->expr.elems[index],
                                      fact->expr.elems[index], depth + 1u))
            return 1;
    }
    return 0;
}

static int cetta_pattern_atom_bind(Atom *pattern, Atom *fact,
                                  CettaFlatJoinBind *binds, size_t *bind_len,
                                  uint32_t depth) {
    if (!pattern || !fact || depth > 64u)
        return -1;
    if (pattern->kind == ATOM_VAR)
        return cetta_flat_join_bind(binds, bind_len, pattern, fact);
    if (!atom_has_vars(pattern))
        return atom_eq_with_resolved_spaces(pattern, fact) ? 1 : 0;
    if (pattern->kind != ATOM_EXPR || fact->kind != ATOM_EXPR ||
        pattern->expr.len != fact->expr.len)
        return 0;
    for (CettaExprIndex index = 0u; index < pattern->expr.len; index++) {
        int bound = cetta_pattern_atom_bind(pattern->expr.elems[index],
                                           fact->expr.elems[index], binds,
                                           bind_len, depth + 1u);
        if (bound <= 0)
            return bound;
    }
    return 1;
}

bool space_native_pattern_each_int(
    Space *space, Atom *pattern, VarId variable,
    bool (*each)(int64_t value, void *ctx), void *ctx) {
    space_settle_marks(space);
    if (!space || !pattern || !each || space->overlay_base ||
        space->dep_count != 0u ||
        (space->match_backend.kind != SPACE_ENGINE_NATIVE &&
         space->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT) ||
        pattern->kind != ATOM_EXPR)
        return false;
    /* A reader of atoms: the pattern's relation gives its facts back first. */
    space_dense_settle_for_pattern(space, pattern);
    CettaFlatJoinBind binds[CETTA_FLAT_JOIN_MAX_BINDS];
    CettaCount atom_count = space->native.len;
    for (CettaIndex atom_index = 0u; atom_index < atom_count; atom_index++) {
        Atom *fact = space_get_at64(space, atom_index);
        if (!fact)
            continue;
        if (atom_has_vars(fact)) {
            if (cetta_pattern_atom_refuted(pattern, fact, 0u))
                continue;
            return false;
        }
        size_t bind_len = 0u;
        int matched = cetta_pattern_atom_bind(pattern, fact, binds,
                                             &bind_len, 0u);
        if (matched < 0)
            return false;
        if (matched == 0)
            continue;
        const Atom *value = NULL;
        for (size_t bind = 0u; bind < bind_len; bind++) {
            if (var_id_eq(binds[bind].id, variable)) {
                value = binds[bind].value;
                break;
            }
        }
        if (!value || value->kind != ATOM_GROUNDED ||
            value->ground.gkind != GV_INT ||
            !each(value->ground.ival, ctx))
            return false;
    }
    return true;
}

/* ---- chain joins by variable elimination ---------------------------------
 * A conjunction P0, P1, ..., Pn-1 of flat patterns in which consecutive
 * patterns share exactly one variable (the join key) and no variable is
 * shared by any other pair is a path query.  Its occurrence bag of one
 * integer column is summarized by the pair (count, sum), the dual numbers
 * c + s.eps: every atom weighs 1, or 1 + v.eps on the pattern that carries
 * the column, and the bag's summary is the sum over joined atoms of the
 * product of weights.  Eliminating keys from one end, a message maps each
 * key value to the summary of every partial join that ends in it. The
 * current route scans the captured space once per premise, without
 * enumerating the product of matching occurrences. */

typedef struct {
    Atom *key;
    uint32_t hash;
    bool used;
    __int128 count;
    __int128 sum;
} CettaChainEntry;

typedef struct {
    CettaChainEntry *slots;
    size_t cap;
    size_t len;
} CettaChainMessage;

static void cetta_chain_message_free(CettaChainMessage *message) {
    free(message->slots);
    message->slots = NULL;
    message->cap = 0u;
    message->len = 0u;
}

static CettaChainEntry *cetta_chain_message_find(
    const CettaChainMessage *message, Atom *key, uint32_t hash) {
    if (message->cap == 0u)
        return NULL;
    size_t mask = message->cap - 1u;
    for (size_t probe = hash & mask;; probe = (probe + 1u) & mask) {
        CettaChainEntry *entry = &message->slots[probe];
        if (!entry->used)
            return NULL;
        if (entry->hash == hash && atom_eq(entry->key, key))
            return entry;
    }
}

static bool cetta_chain_message_add(
    CettaChainMessage *message, Atom *key, uint32_t hash,
    __int128 count, __int128 sum) {
    if (message->len >= message->cap / 2u) {
        if (message->cap > SIZE_MAX / 2u)
            return false;
        size_t cap = message->cap ? message->cap * 2u : 64u;
        if (cap > SIZE_MAX / sizeof(CettaChainEntry))
            return false;
        CettaChainEntry *slots = calloc(cap, sizeof(*slots));
        if (!slots)
            return false;
        for (size_t index = 0u; index < message->cap; index++) {
            CettaChainEntry *old = &message->slots[index];
            if (!old->used)
                continue;
            for (size_t probe = old->hash & (cap - 1u);;
                 probe = (probe + 1u) & (cap - 1u)) {
                if (!slots[probe].used) {
                    slots[probe] = *old;
                    break;
                }
            }
        }
        free(message->slots);
        message->slots = slots;
        message->cap = cap;
    }
    size_t mask = message->cap - 1u;
    for (size_t probe = hash & mask;; probe = (probe + 1u) & mask) {
        CettaChainEntry *entry = &message->slots[probe];
        if (!entry->used) {
            *entry = (CettaChainEntry){
                .key = key, .hash = hash, .used = true,
                .count = count, .sum = sum,
            };
            message->len++;
            return true;
        }
        if (entry->hash == hash && atom_eq(entry->key, key))
            return !__builtin_add_overflow(entry->count, count,
                                           &entry->count) &&
                   !__builtin_add_overflow(entry->sum, sum, &entry->sum);
    }
}

static bool cetta_flat_pattern_has_var(const Atom *pattern, VarId id) {
    for (CettaExprIndex index = 0u; index < pattern->expr.len; index++) {
        const Atom *item = pattern->expr.elems[index];
        if (item->kind == ATOM_VAR && var_id_eq(item->var_id, id))
            return true;
    }
    return false;
}

/* The one variable consecutive patterns share, or false when they share
 * none, several, or one that a third pattern also uses. */
static bool cetta_chain_key(Atom *const *patterns, size_t pattern_count,
                            size_t left, VarId *key_out) {
    bool found = false;
    const Atom *pattern = patterns[left];
    for (CettaExprIndex index = 0u; index < pattern->expr.len; index++) {
        const Atom *item = pattern->expr.elems[index];
        if (item->kind != ATOM_VAR)
            continue;
        for (size_t other = 0u; other < pattern_count; other++) {
            if (other == left ||
                !cetta_flat_pattern_has_var(patterns[other], item->var_id))
                continue;
            if (other != left + 1u && other + 1u != left)
                return false;
            if (other == left + 1u) {
                if (found && !var_id_eq(*key_out, item->var_id))
                    return false;
                *key_out = item->var_id;
                found = true;
            }
        }
    }
    return found;
}

static Atom *cetta_flat_bind_value(const CettaFlatJoinBind *binds,
                                   size_t bind_len, VarId id) {
    for (size_t index = 0u; index < bind_len; index++) {
        if (var_id_eq(binds[index].id, id))
            return binds[index].value;
    }
    return NULL;
}

bool space_native_flat_chain_aggregate(
    Space *space, Atom *const *patterns, size_t pattern_count,
    bool with_column, size_t column_pattern, size_t column,
    __int128 *count_out, __int128 *sum_out) {
    space_settle_marks(space);
    /* A reader of atoms: the patterns' relations give their facts back first. */
    space_dense_settle_for_patterns(space, patterns, (CettaExprLen)pattern_count);
    CETTA_SCOPED_SPACE_MATCHES_EACH(shared_read, space, patterns, pattern_count);
    /* ChainAggregation extends the grouped-message law to arbitrary finite
     * paths. Machine overflow still declines to ordinary enumeration. */
    if (!space || !patterns || !count_out || !sum_out ||
        pattern_count == 0u ||
        (with_column && column_pattern >= pattern_count) ||
        space->overlay_base || space->dep_count != 0u ||
        (space->match_backend.kind != SPACE_ENGINE_NATIVE &&
         space->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT))
        return false;
    for (size_t index = 0u; index < pattern_count; index++) {
        if (!cetta_flat_join_pattern_ok(patterns[index]) ||
            (with_column && index == column_pattern &&
             column >= (size_t)patterns[index]->expr.len))
            return false;
    }
    size_t key_bytes;
    if (__builtin_mul_overflow(pattern_count - 1u, sizeof(VarId), &key_bytes))
        return false;
    VarId *keys = key_bytes ? cetta_malloc(key_bytes) : NULL;
    if (key_bytes && !keys)
        return false;
    for (size_t index = 0u; index < pattern_count; index++) {
        if (index + 1u < pattern_count &&
            !cetta_chain_key(patterns, pattern_count, index, &keys[index])) {
            free(keys);
            return false;
        }
    }

    CettaChainMessage previous = {0};
    CettaChainMessage current = {0};
    __int128 total_count = 0;
    __int128 total_sum = 0;
    bool ok = true;
    CettaFlatJoinBind binds[CETTA_FLAT_JOIN_MAX_BINDS];
    CettaCount atom_count = space->native.len;
    for (size_t level = 0u; ok && level < pattern_count; level++) {
        bool last = level + 1u == pattern_count;
        for (CettaIndex atom_index = 0u; ok && atom_index < atom_count; atom_index++) {
            Atom *fact = space_get_at64(space, atom_index);
            size_t bind_len = 0u;
            int matched = cetta_flat_atom_match(fact, patterns[level], binds,
                                               &bind_len);
            if (matched < 0) {
                ok = false;
                break;
            }
            if (matched == 0)
                continue;
            __int128 count = 1;
            __int128 sum = 0;
            if (level > 0u) {
                Atom *inbound = cetta_flat_bind_value(binds, bind_len,
                                                      keys[level - 1u]);
                /* This table uses representation hashes. A resource key
                 * needs matching in its selected view, so retain the
                 * ordinary query fold instead of a negative hash lookup. */
                if (inbound && !space_atom_is_exact_indexable(inbound)) {
                    ok = false;
                    break;
                }
                CettaChainEntry *entry = inbound
                    ? cetta_chain_message_find(&previous, inbound,
                                               atom_lane_hash(inbound))
                    : NULL;
                if (!entry)
                    continue;
                count = entry->count;
                sum = entry->sum;
            }
            if (with_column && level == column_pattern) {
                int64_t value = 0;
                __int128 carried = 0;
                if (!cetta_flat_fact_column_int(fact, column, &value) ||
                    __builtin_mul_overflow(count, (__int128)value,
                                           &carried) ||
                    __builtin_add_overflow(sum, carried, &sum)) {
                    ok = false;
                    break;
                }
            }
            if (last) {
                if (__builtin_add_overflow(total_count, count,
                                           &total_count) ||
                    __builtin_add_overflow(total_sum, sum, &total_sum))
                    ok = false;
                continue;
            }
            Atom *outbound = cetta_flat_bind_value(binds, bind_len,
                                                   keys[level]);
            if (!outbound || !space_atom_is_exact_indexable(outbound) ||
                !cetta_chain_message_add(&current, outbound,
                                         atom_lane_hash(outbound), count, sum))
                ok = false;
        }
        cetta_chain_message_free(&previous);
        previous = current;
        current = (CettaChainMessage){0};
    }
    cetta_chain_message_free(&previous);
    cetta_chain_message_free(&current);
    free(keys);
    if (!ok)
        return false;
    *count_out = total_count;
    *sum_out = total_sum;
    return true;
}

bool space_native_flat_chain_count(
    Space *space, Arena *scratch, Atom *const *patterns, size_t pattern_count,
    const Bindings *seed, uint64_t *count_out) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *reference = getenv("CETTA_CONJUNCTION_COUNT_REFERENCE");
        enabled = !reference || reference[0] == '\0' ||
            strcmp(reference, "0") == 0 || strcmp(reference, "false") == 0 ||
            strcmp(reference, "off") == 0;
    }
    if (!enabled || !space || !scratch || !patterns || !count_out ||
        pattern_count == 0u || pattern_count > SIZE_MAX / sizeof(Atom *))
        return false;

    /* Resolve the caller's environment once, before testing the path's
     * separators. A bound or identified separator may change that shape. */
    Atom *inline_patterns[16];
    Atom **resolved = pattern_count <= 16u ? inline_patterns
        : malloc(pattern_count * sizeof(*resolved));
    if (!resolved)
        return false;
    ArenaMark mark = arena_mark(scratch);
    bool ready = true;
    for (size_t index = 0u; index < pattern_count; index++) {
        resolved[index] = bindings_apply_if_vars(seed, scratch, patterns[index]);
        if (!resolved[index]) {
            ready = false;
            break;
        }
    }
    __int128 count = 0;
    __int128 sum = 0;
    bool counted = ready && space_native_flat_chain_aggregate(
        space, resolved, pattern_count, false, 0u, 0u, &count, &sum) &&
        count >= 0 && count <= (__int128)UINT64_MAX;
    arena_reset(scratch, mark);
    if (resolved != inline_patterns)
        free(resolved);
    if (!counted)
        return false;
    *count_out = (uint64_t)count;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_PATH_COUNT_ADMISSION);
    return true;
}

bool space_native_flat_conjunction_int_moments(
    Space *space, Atom *const *patterns, size_t pattern_count,
    size_t column_pattern, size_t column,
    uint64_t *count_out, __int128 *sum_out,
    int64_t *product_out, bool *product_ok) {
    space_settle_marks(space);
    /* A reader of atoms: the patterns' relations give their facts back first. */
    space_dense_settle_for_patterns(space, patterns, (CettaExprLen)pattern_count);
    if (count_out)
        *count_out = 0u;
    if (sum_out)
        *sum_out = 0;
    if (product_out)
        *product_out = 1;
    if (product_ok)
        *product_ok = true;
    if (!space || !patterns || !count_out || !sum_out || !product_out ||
        !product_ok || pattern_count == 0u || pattern_count > 2u ||
        column_pattern >= pattern_count || space->overlay_base ||
        space->dep_count != 0u ||
        (space->match_backend.kind != SPACE_ENGINE_NATIVE &&
         space->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT))
        return false;
    for (size_t index = 0u; index < pattern_count; index++) {
        if (!cetta_flat_join_pattern_ok(patterns[index]) ||
            (index == column_pattern &&
             column >= (size_t)patterns[index]->expr.len))
            return false;
    }

    if (pattern_count == 1u) {
        CettaFlatJoinBind binds[CETTA_FLAT_JOIN_MAX_BINDS];
        CettaCount atom_count = space->native.len;
        for (CettaIndex atom_index = 0u; atom_index < atom_count; atom_index++) {
            Atom *fact = space_get_at64(space, atom_index);
            size_t bind_len = 0u;
            int matched = cetta_flat_atom_match(
                fact, patterns[0], binds, &bind_len);
            if (matched < 0)
                return false;
            if (matched == 0)
                continue;
            int64_t value = 0;
            if (!cetta_flat_fact_column_int(fact, column, &value) ||
                !cetta_moments_include(
                    count_out, sum_out, product_out, product_ok, value, 1u))
                return false;
        }
        return true;
    }

    space_match_native_ensure_trie(space);
    if (!space->match_backend.native.match_trie ||
        space->match_backend.native.match_trie_dirty)
        return false;

    CettaFlatJoinBind binds[CETTA_FLAT_JOIN_MAX_BINDS];
    CettaCount atom_count = space->native.len;
    for (CettaIndex atom_index = 0u; atom_index < atom_count; atom_index++) {
        Atom *fact = space_get_at64(space, atom_index);
        size_t bind_len = 0u;
        int matched = cetta_flat_atom_match(
            fact, patterns[0], binds, &bind_len);
        if (matched < 0)
            return false;
        if (matched == 0)
            continue;
        VarId bind_ids[CETTA_FLAT_JOIN_MAX_BINDS];
        Atom *bind_values[CETTA_FLAT_JOIN_MAX_BINDS];
        for (size_t bind = 0u; bind < bind_len; bind++) {
            bind_ids[bind] = binds[bind].id;
            bind_values[bind] = binds[bind].value;
        }
        if (column_pattern == 0u) {
            int64_t value = 0;
            CettaIndex subcount = 0u;
            if (!cetta_flat_fact_column_int(fact, column, &value) ||
                !disc_count_flat_bound_vars(
                    space->match_backend.native.match_trie,
                    patterns[1], bind_ids, bind_values, bind_len,
                    &subcount) ||
                !cetta_moments_include(
                    count_out, sum_out, product_out, product_ok,
                    value, (uint64_t)subcount))
                return false;
            continue;
        }
        uint64_t subcount = 0u;
        __int128 sub_sum = 0;
        int64_t sub_product = 1;
        bool sub_product_ok = true;
        if (!disc_project_flat_bound_column(
                space, space->match_backend.native.match_trie,
                patterns[1], bind_ids, bind_values, bind_len, column,
                &subcount, &sub_sum, &sub_product, &sub_product_ok))
            return false;
        __int128 next_sum = 0;
        if (*count_out > UINT64_MAX - subcount ||
            !cetta_i128_add(*sum_out, sub_sum, &next_sum))
            return false;
        *sum_out = next_sum;
        *count_out += subcount;
        if (!sub_product_ok)
            *product_ok = false;
        else if (*product_ok &&
                 !cetta_mul_i64(*product_out, sub_product, product_out))
            *product_ok = false;
    }
    return true;
}
