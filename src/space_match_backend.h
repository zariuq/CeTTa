#ifndef CETTA_SPACE_MATCH_BACKEND_H
#define CETTA_SPACE_MATCH_BACKEND_H

#include "atom.h"
#include "gslt_term_view_v1.h"
#include "subst_tree.h"
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

typedef struct Space Space;
typedef struct SpaceHeadSnapshot SpaceHeadSnapshot;
typedef struct DiscNode DiscNode;
typedef struct CettaSpacePathIndex CettaSpacePathIndex;
typedef struct CettaSpacePathShape CettaSpacePathShape;
typedef struct CettaSpaceHeadIndex CettaSpaceHeadIndex;
typedef struct CettaMorkSpaceHandle CettaMorkSpaceHandle;

typedef enum {
    SPACE_ENGINE_NATIVE = 0,
    SPACE_ENGINE_NATIVE_CANDIDATE_EXACT = 1,
    SPACE_ENGINE_PATHMAP = 2,
    SPACE_ENGINE_MORK = 3,
    /* A host-supplied occurrence source. Read-only unless its owner explicitly
     * supplies local edit operations; native shadow rows never own its data. */
    SPACE_ENGINE_SOURCE = 4,
} SpaceEngine;

typedef enum {
    SPACE_OCCURRENCE_CURSOR_END = 0,
    SPACE_OCCURRENCE_CURSOR_ITEM,
    SPACE_OCCURRENCE_CURSOR_INVALIDATED,
    SPACE_OCCURRENCE_CURSOR_INCOMPLETE,
    SPACE_OCCURRENCE_CURSOR_CAPACITY,
    /* One bounded poll made no row available. The captured traversal remains
     * live; neither exhaustion nor a terminal storage failure is implied. */
    SPACE_OCCURRENCE_CURSOR_PROGRESS,
} SpaceOccurrenceCursorStep;

/* Incremental candidates, not a second matcher. The source owns its captured
 * view and traversal; next lends a row until the next source operation. The
 * next may return PROGRESS without a row; callers must yield or explicitly
 * refuse unsupported suspension, never turn it into a successful non-match.
 * Each next call performs bounded work rather than waiting indefinitely for
 * a remote event. END requires positive evidence of complete exhaustion.
 * The ordinary matcher copies that row into its receiving arena before retaining
 * bindings. Positional sources identify occurrences by index; other sources
 * must supply identity below rather than expose a traversal counter as an
 * occurrence identity. A clone owns independent traversal
 * and must neither recapture a newer view nor perform a query. Transient
 * decode arenas must be detached from process-wide interning. Patterns
 * supplied to open/select are call-scoped: encode bounds or own a copy;
 * retaining a caller's Atom pointer across nursery relocation is invalid. */
/* A readiness continuation owns its context independently of the cursor.
 * Synchronous observation boundaries may wait outside transition guards;
 * incremental consumers keep returning PROGRESS to their scheduler. */
typedef struct {
    void *context;
    void (*wait)(void *context);
    void (*release)(void *context);
    CettaStorageVisitor storage;
} SpaceSourceWait;
static inline void space_source_wait_clear(SpaceSourceWait *wait) {
    if (wait->release) wait->release(wait->context);
    *wait = (SpaceSourceWait){0};
}
/* Waits for what WAIT asks for and releases it. The world is let go of
 * meanwhile. A thread that holds a space keeps it: its change is one. */
void space_source_wait_finish(SpaceSourceWait *wait);
typedef struct SpaceSourceCursorOps {
    bool (*clone)(const void *source, bool rewind, void **out);
    /* Reopen candidates against the same captured source, never its live
     * publisher. NULL keeps the complete captured scan as a correct fallback. */
    bool (*select)(const void *source, Atom *pattern, void **out,
        SpaceOccurrenceCursorStep *failure);
    SpaceOccurrenceCursorStep (*next)(void *source, CettaIndex *index);
    Atom *(*atom)(const void *source, CettaIndex index);
    /* Stable, ground occurrence identity. NULL means this source really uses
     * the ordinary Space's positional coordinates, not a scan-local counter. */
    Atom *(*identity)(const void *source, CettaIndex index);
    /* Optional selected portable-record policy, retained across captures.
     * A generic editable overlay needs this rather than inventing an allowance. */
    size_t (*value_byte_limit)(const void *source);
    bool (*pending_wait)(const void *source, SpaceSourceWait *out);
    void (*free)(void *source);
    CettaStorageVisitor storage;
} SpaceSourceCursorOps;

/* Optional, authoritative local edits for a source-backed atom Space. A failed
 * admission publishes no part of the batch. Removal uses the Space layer's
 * exact-then-unique-alpha comparisons, not a backend-specific matcher. Other
 * mutation operations may refuse; this capability grants no durable commit. */
typedef struct SpaceSourceEditOps {
    bool (*admit)(Space *space, Atom *const *atoms, CettaCount count);
    CettaMatchCompletion (*remove)(Space *space, Atom *atom,
        CettaMatchCompletion (*equal)(Atom *, Atom *),
        CettaMatchCompletion (*alpha_equal)(Atom *, Atom *), bool representation);
    /* Atomic filtering under a stable, checked caller-supplied predicate.
     * INCOMPLETE removes nothing; no positional coordinate is implied. */
    CettaMatchCompletion (*remove_all)(Space *space, Atom *pattern,
        CettaMatchCompletion (*matches)(Atom *, Atom *), CettaCount *removed);
    CettaMatchCompletion (*remove_up_to)(Space *space, Atom *pattern,
        CettaMatchCompletion (*matches)(Atom *, Atom *), CettaCount maximum,
        CettaCount *removed);
    /* COPIES occurrences that are ATOM leave, or none where fewer are held. */
    CettaMatchCompletion (*take)(Space *space, Atom *atom,
        CettaMatchCompletion (*same)(Atom *, Atom *), CettaCount copies);
    /* TARGET, an initialized empty native Space, becomes a copy of SOURCE
     * whose edits are its own; failure leaves TARGET unchanged. */
    bool (*copy)(Space *target, const Space *source);
} SpaceSourceEditOps;
/* The laws an engine's atoms keep (space.h, "Kinds as plans over engines"):
 * a bag's, or a log's, insertion order with erasure closing up. */
typedef enum {
    SPACE_LAWS_BAG = 0,
    SPACE_LAWS_LOG = 1,
} SpaceLaws;

/* A batch accelerator is never the mutation authority.  UNSUPPORTED asks the
   Space layer to replay the same ordered occurrences through the singular
   oracle; ERROR reports a transactional failure after which no occurrence may
   have become visible; APPLIED publishes the batch as one backend revision. */
typedef enum {
    SPACE_BACKEND_BATCH_UNSUPPORTED = 0,
    SPACE_BACKEND_BATCH_APPLIED = 1,
    SPACE_BACKEND_BATCH_ERROR = 2,
} SpaceBackendBatchResult;

/* A stable contraction induces a partial monotone map from source
 * occurrence coordinates to target occurrence coordinates.  The all-ones
 * value marks a removed source occurrence; every other coordinate is a
 * unique target position in [0, target_len), in ascending source order. */
#define SPACE_OCCURRENCE_COORDINATE_REMOVED UINT64_MAX

typedef struct {
    const CettaIndex *source_to_target;
    CettaCount source_len;
    CettaCount target_len;
} SpaceStableOccurrenceTransport;

static inline bool space_engine_uses_pathmap(SpaceEngine engine) {
    return engine == SPACE_ENGINE_PATHMAP || engine == SPACE_ENGINE_MORK;
}

static inline bool space_engine_supports_exec(SpaceEngine engine) {
    return engine == SPACE_ENGINE_MORK;
}

/* The atoms and match trie that live occurrence cursors drain.  While it is
 * the Space's current pinned view it borrows the Space's own storage. */
typedef struct SpacePinnedOccurrences SpacePinnedOccurrences;

typedef struct {
    _Atomic(DiscNode *) match_trie;
    _Atomic bool match_trie_dirty;
    CettaCount match_trie_stale_occurrences;
    /* Cursors on the current pinned view; its trie is not rebuilt or freed
     * while any remain. */
    /* Cold flat queries can consume the encoded sequence before a full
     * trie is worth retaining. Repeated scans exhaust this startup allowance. */
    _Atomic uint8_t cold_flat_scans;
    /* The head a count over variables last scanned: a second count of it
     * builds the head index, a first one only scans. */
    _Atomic SymbolId head_count_scanned;
    _Atomic uint32_t match_trie_pins;
    SpacePinnedOccurrences *pinned;
    /* Views a removal by marks froze and that are still read (space.c,
     * "Frozen views"); the serial of the last such removal; and, by atom, the
     * serial of the removal that marked it while a view was frozen. */
    SpacePinnedOccurrences *frozen;
    uint32_t mark_serial;
    uint32_t *mark_stamps;
    CettaIndex mark_stamp_cap;
    CettaSpacePathIndex *path_indexes;
    struct CettaSpacePathDirectory *path_directory;
    uint32_t path_query_depth;
    /* The flat shapes whose lookups choose among several columns, and the
     * rent each has paid toward its next column's index; retired with the
     * path indexes. */
    CettaSpacePathShape *path_shapes;
    /* Atoms ordered reads walked for want of a position index: once they
     * reach the space's atoms, the next read that wants one builds it, so
     * each build is paid for by that many atoms walked
     * (space_path_index_offer). */
    CettaCount path_rent;
    /* The atoms of each head and length (space_path_index.h), and the
     * retired ones cursors pinned to the current view still read. */
    _Atomic(CettaSpaceHeadIndex *) head_index;
    CettaSpaceHeadIndex *stale_head_indexes;
    _Atomic(SubstTree *) stree;
    _Atomic bool stree_dirty;
    CettaCount stree_stale_occurrences;
    /* Candidates the match trie has answered for substitution queries
     * while no substitution tree exists; the tree is built once they reach
     * the space's length. */
    _Atomic CettaCount stree_rent;
} SpaceMatchNativeState;

/* Refutation-only encoded scan before retaining a complete cold trie. The
 * caller still performs canonical matching on each returned occurrence. */
void space_match_native_note_indexed_query(Space *space);
bool space_match_native_try_cold_candidates(
    Space *space, Atom *pattern, CettaIndex **out, CettaIndex *count,
    CettaIndex *capacity);
void space_match_native_ensure_trie(Space *s);
void space_match_native_pin_trie(Space *s);
void space_match_native_unpin_trie(Space *s);
/* Exact native operation tables with canonical logical occurrence access.
 * A custom table with the same engine tag does not acquire this capability. */
bool space_match_backend_has_native_occurrences(const Space *space);
/* Before the Space rewrites its rows, hand the current pinned view the rows
 * and trie its cursors captured.  The Space continues with its own rows and
 * a trie rebuilt on demand; the cursors keep draining the captured bag. */
void space_pinned_occurrences_detach(Space *s);
/* Whether a cursor of the Space's current view reads the match trie's
 * leaves: such a view takes the trie before the Space builds another. */
bool space_pinned_index_readers(const Space *s);
/* Give back what the Space keeps for frozen views, none of which remain. */
void space_frozen_state_free(Space *s);

typedef enum {
    IMPORTED_FLAT_SYMBOL = 0,
    IMPORTED_FLAT_VAR = 1,
    IMPORTED_FLAT_EXPR = 2,
    IMPORTED_FLAT_INT = 3,
    IMPORTED_FLAT_FLOAT = 4,
    IMPORTED_FLAT_BOOL = 5,
    IMPORTED_FLAT_STRING = 6,
    IMPORTED_FLAT_BIGINT = 7,
    IMPORTED_FLAT_RATIONAL = 8,
    IMPORTED_FLAT_GROUNDED_OTHER = 9,
    /* A list or list pattern, kept whole: lists meet in the general matcher,
     * which binds a list pattern's rest. */
    IMPORTED_FLAT_LIST = 10,
} ImportedFlatTokenKind;

typedef struct {
    ImportedFlatTokenKind kind;
    Atom *origin;
    AtomId origin_id;
    CettaIndex span;
    VarId var_id;
    union {
        SymbolId sym_id;
        CettaExprLen arity;
        int64_t ival;
        double fval;
        bool bval;
    };
} ImportedFlatToken;

typedef struct {
    CettaIndex atom_idx;
    /* The stored atom has variables: a match names them in a fresh frame. */
    bool open;
    ImportedFlatToken *tokens;
    CettaIndex len;
} ImportedFlatEntry;

typedef struct {
    ImportedFlatEntry *entries;
    CettaIndex len, cap;
} ImportedFlatBucket;

typedef struct {
    /* STREE_BUCKETS buckets, allocated when the first row is filed. */
    ImportedFlatBucket *buckets;
    ImportedFlatBucket wildcard;
    /* Ownership of the fallback buckets, independent of bridge validity. */
    bool flat_has_entries;
    bool built;
    bool dirty;
    bool bridge_active;
    bool bridge_unavailable;
    void *bridge_space;
    uint8_t *projected_atom_ids;
    CettaIndex projected_len;
    uint8_t projected_atom_id_width_bits;
    bool projection_valid;
    /* True exactly when the native AtomId array is a current derived view of
       the backend-primary bridge.  This is independent of projection_valid:
       the decoded projection packet may be discarded after the native view
       has been refreshed. */
    bool native_shadow_synced;
    /* Some language constructs observe declaration/occurrence order.  Once
       such a construct is admitted, the native AtomId sequence remains the
       authoritative order while PathMap indexes compatible atoms. */
    bool preserve_logical_order;
    /* A skipped occurrence can match a query with a different outer head.
       The live mirror alone cannot answer such a query. */
    bool omitted_open_occurrences;
} ImportedBridgeState;

typedef struct {
    ImportedBridgeState bridge;
} PathmapLocalState;

typedef struct {
    ImportedBridgeState bridge;
    bool attached_compiled;
    uint64_t attached_count;
} MorkImportedState;

typedef struct SpaceMatchBackendOps {
    const char *name;
    const SpaceSourceEditOps *source_edits;
    /* Optional local workspace over the same captured source. target is an
     * initialized empty native Space. Success owns its base independently of
     * the caller's Space; failure leaves target unchanged. Never recapture a
     * publisher or materialize a database to manufacture an overlay. */
    bool (*overlay_local)(Space *target, const Space *base);
    /* NULL pattern opens a complete captured scan. A non-NULL pattern may
     * select a complete candidate superset; canonical matching is unchanged.
     * Failure after admission stays explicit, never an empty successful scan
     * or permission to retry through a materializing backend fallback. */
    const SpaceSourceCursorOps *occurrence_ops;
    /* On refusal, failure distinguishes capacity from an incomplete or stale
     * source. The output stays NULL, or supplies a releasable partial owner. */
    bool (*occurrence_open)(Space *space, Atom *pattern, void **out,
        SpaceOccurrenceCursorStep *failure);
    /* Optional owner census for non-native storage; called with the Space.
     * Cursor traversal owners have their separate occurrence_ops->storage. */
    void (*storage)(const Space *space, CettaStorageCensus *census);
    /* The laws its atoms keep: what plans it carries. */
    SpaceLaws laws;
    /* Primary storage access seam.
       Positive example: a real backend-owned pathmap space can answer length
       and projection through its own state instead of pretending the native C
       shadow is the source of truth.
       Negative example: every backend inheriting native-C atom_ids as an
       implicit universal ownership rule. */
    /* Optional primary mutation seam.
       Positive example: a local PathMap-backed space can accept one canonical
       AtomId directly into backend-owned storage and leave native C arrays as
       lazy projection.
       Negative example: every special backend being forced to append into the
       native shadow first just because `Space` historically started there. */
    bool (*store_atom_direct)(Space *s, Atom *atom);
    bool (*store_atom_id_direct)(Space *s, AtomId atom_id, Atom *atom);
    SpaceBackendBatchResult (*store_atom_ids_batch_direct)(
        Space *s, const AtomId *atom_ids, CettaCount atom_count,
        uint64_t *out_added);
    bool (*remove_atom_id_direct)(Space *s, AtomId atom_id);
    bool (*remove_atom_direct)(Space *s, Atom *atom);
    SpaceBackendBatchResult (*remove_atom_ids_batch_direct)(
        Space *s, const AtomId *atom_ids, CettaCount atom_count,
        uint64_t *out_removed);
    bool (*truncate_direct)(Space *s, uint64_t new_len);
    uint64_t (*logical_len)(const Space *s);
    AtomId (*get_atom_id_at)(const Space *s, uint64_t idx);
    Atom *(*get_at)(const Space *s, uint64_t idx);
    bool (*materialize_native_storage)(Space *s, Arena *persistent_arena);
    bool supports_direct_bindings;
    void (*free)(Space *s);
    void (*note_add)(Space *s, AtomId atom_id, Atom *atom, CettaIndex atom_idx);
    void (*note_remove)(Space *s);
    /* Transport already-realized derived indexes through an exact stable
     * occurrence contraction.  This does not mutate the logical occurrence
     * store.  APPLIED means every live derived coordinate now denotes the
     * corresponding target occurrence; UNSUPPORTED asks the Space layer to
     * use its reconstruct-and-verify oracle; ERROR must leave derived state
     * unchanged. */
    SpaceBackendBatchResult (*transport_stable_occurrence_coordinates)(
        Space *s, const SpaceStableOccurrenceTransport *transport);
    CettaIndex (*candidates)(Space *s, Atom *pattern, CettaIndex **out);
    /*
     * Exact COUNT pushdown for a flat linear pattern over ground stored
     * atoms.  Returning false declines the fragment without changing state;
     * callers then use the ordinary matcher.  `examined` reports semantic
     * candidate work, while `count` preserves occurrence multiplicity.
     */
    bool (*count_flat_linear)(Space *s, Arena *scratch, Atom *pattern,
                              uint64_t *count, CettaIndex *examined);
    /* Exact COUNT without first forcing a borrowed source view.  Distinct
     * open query roots are admitted only when the observer proves their
     * bindings dead.  A backend may also existentially erase bindings made
     * by stored atoms, but it must preserve rigid-coordinate constraints,
     * repeated stored-variable equality, and occurrence multiplicity. */
    bool (*count_flat_linear_view)(
        Space *s, Arena *scratch, const CettaGsltTermViewV1 *view,
        CettaGsltTermViewOpenBindingObservationV1 open_bindings,
        uint64_t *count,
        CettaIndex *examined);
    /* Exact bag COUNT for a pure conjunction.  A realization may stream one
     * binding path at a time or aggregate backend-native atoms, but must retain
     * occurrence multiplicity and every cross-leg variable constraint without
     * constructing the completed BindingSet.  False declines to the ordinary
     * conjunction evaluator. */
    bool (*count_conjunction)(Space *s, Arena *scratch,
                              Atom **patterns, CettaExprLen npatterns,
                              const Bindings *seed, uint64_t *count);
    void (*query)(Space *s, Arena *a, Atom *query, SubstMatchSet *out);
    void (*query_conjunction)(Space *s, Arena *a, Atom **patterns, CettaExprLen npatterns,
                              const Bindings *seed, BindingSet *out);
} SpaceMatchBackendOps;

typedef struct {
    SpaceEngine kind;
    const SpaceMatchBackendOps *ops;
    SpaceMatchNativeState native;
    PathmapLocalState pathmap;
    MorkImportedState mork;
    /* Owned according to the source backend's free operation. */
    void *source;
} SpaceMatchBackend;

typedef bool (*CettaMorkBindingsVisitor)(const Bindings *bindings, void *ctx);
typedef bool (*CettaMorkAtomVisitor)(Atom *atom, void *ctx);

/* Interpretation of streamed-solution-disposition after transport decoding.
   CONTINUE covers both a contributed atom and an additive-zero cyclic atom;
   STOP is deliberate consumer cancellation; FAULT is malformed transport. */
typedef enum {
    SPACE_MATCH_DECODED_SOLUTION_CONTINUE = 0,
    SPACE_MATCH_DECODED_SOLUTION_STOP = 1,
    SPACE_MATCH_DECODED_SOLUTION_FAULT = 2,
} SpaceMatchDecodedSolutionVisitResult;

SpaceMatchDecodedSolutionVisitResult space_match_backend_visit_decoded_solution(
    bool decoded, Bindings *solution, CettaMorkBindingsVisitor visitor, void *ctx);

/* Result of a backend pull visitor.  DECLINED is the only state in which the
   caller may replay through the semantic oracle: no cursor was admitted and
   no atom was observed.  TERMINATED means that a cursor was admitted but
   traversal did not complete (either the visitor stopped or the backend
   failed), so replay could duplicate an observed prefix. */
typedef enum {
    SPACE_MATCH_PULL_VISIT_DECLINED = 0,
    SPACE_MATCH_PULL_VISIT_COMPLETE = 1,
    SPACE_MATCH_PULL_VISIT_TERMINATED = 2,
} SpaceMatchPullVisitResult;

typedef enum {
    SPACE_BRIDGE_IMPORT_ERROR = 0,
    SPACE_BRIDGE_IMPORT_OK = 1,
    SPACE_BRIDGE_IMPORT_NEEDS_TEXT_FALLBACK = 2,
} SpaceBridgeImportResult;

typedef enum {
    SPACE_TRANSFER_ENDPOINT_NONE = 0,
    SPACE_TRANSFER_ENDPOINT_SPACE = 1,
    SPACE_TRANSFER_ENDPOINT_MORK_BRIDGE = 2,
} SpaceTransferEndpointKind;

typedef struct {
    SpaceTransferEndpointKind kind;
    union {
        Space *space;
        CettaMorkSpaceHandle *bridge;
    };
} SpaceTransferEndpoint;

typedef enum {
    SPACE_TRANSFER_ERROR = 0,
    SPACE_TRANSFER_OK = 1,
    SPACE_TRANSFER_NEEDS_TEXT_FALLBACK = 2,
} SpaceTransferResult;

typedef enum {
    SPACE_MATCH_BACKEND_ERROR_NONE = 0,
    SPACE_MATCH_BACKEND_ERROR_NATIVE_SPACE_TOO_LARGE = 1,
    SPACE_MATCH_BACKEND_ERROR_PACKET_TOO_LARGE = 2,
    SPACE_MATCH_BACKEND_ERROR_QUERY_UNAVAILABLE = 3,
    SPACE_MATCH_BACKEND_ERROR_READ_ONLY = 4,
    SPACE_MATCH_BACKEND_ERROR_ALLOCATION_FAILED = 5,
    SPACE_MATCH_BACKEND_ERROR_STORAGE_INVALIDATED = 6,
    /* A map space refusing an atom whose key another atom holds. */
    SPACE_MATCH_BACKEND_ERROR_DUPLICATE_KEY = 7,
} SpaceMatchBackendError;

void space_match_backend_clear_error(void);
void space_match_backend_set_error(SpaceMatchBackendError code);
SpaceMatchBackendError space_match_backend_last_error_code(void);
const char *space_match_backend_last_error(void);
const char *space_match_backend_error_name(SpaceMatchBackendError code);
uint64_t space_match_backend_native_materialization_limit(void);
uint64_t space_match_backend_packet_materialization_limit(void);
uint64_t space_match_backend_contextual_query_slot_limit(void);
void space_match_backend_diag_set_packet_materialization_limit_override(
    uint64_t limit);
void space_match_backend_diag_set_contextual_query_slot_limit_override(
    uint64_t limit);
void space_match_backend_diag_reset(void);
/* Diagnostic entry for adversarial ownership/compaction tests.  Production
   queries call the same normalizer internally. */
void space_match_backend_diag_normalize_subst_matches(SubstMatchSet *matches);
bool space_match_backend_u32_bound_checked(uint64_t value,
                                           SpaceMatchBackendError error,
                                           uint32_t *out_value);

void space_match_backend_init(Space *s);
void space_match_backend_free(Space *s);
/* Semantic compatibility is separate from adapter availability. A rejected
 * engine/kind combination must leave the current storage unchanged. */
bool space_match_backend_accepts_space(const Space *s, SpaceEngine kind);
bool space_match_backend_try_set(Space *s, SpaceEngine kind);
bool space_match_backend_needs_atom_on_add(const Space *s, AtomId atom_id);
void space_match_backend_note_add(Space *s, AtomId atom_id, Atom *atom,
                                  CettaIndex atom_idx);
/* Extend already-realized native candidate indexes after a backend-primary
 * append has extended their synchronized AtomId coordinate shadow.  Opaque
 * mutations and removals still invalidate through their ordinary paths. */
void space_match_backend_note_native_shadow_add(Space *s, AtomId atom_id,
                                                CettaIndex atom_idx);
void space_match_backend_note_remove(Space *s);
/* Atom `removed_atom` was removed and the last atom, `moved_from`, moved into
 * it: the native indexes follow both atoms instead of being rebuilt. */
void space_match_backend_note_swap_remove(Space *s, CettaIndex removed_atom,
                                          AtomId removed_id,
                                          CettaIndex moved_from,
                                          AtomId moved_id);
/* The occurrence stored at RAW, which held OLD_ID, holds NEW_ID now, and no
 * other occurrence moved.  Each native index that follows occurrences by
 * their place drops the one and takes the other there; an index that cannot
 * is left for its next reader to build again.  Any other engine's indexes
 * are left to be rebuilt, as after a removal. */
void space_match_backend_note_replace(Space *s, CettaIndex raw,
                                      AtomId old_id, AtomId new_id);
SpaceBackendBatchResult
space_match_backend_transport_stable_occurrence_coordinates(
    Space *s, const SpaceStableOccurrenceTransport *transport);
CettaIndex space_match_backend_candidates64(Space *s, Atom *pattern,
                                            CettaIndex **out);
uint32_t space_match_backend_candidates(Space *s, Atom *pattern, uint32_t **out);
Atom *space_match_backend_candidate_at64(const Space *s, CettaIndex idx);
/* Decide ground structural-match existence when this backend can certify that
 * every member of its complete pattern frontier is exact.  False means the
 * premise is unavailable and the ordinary matcher remains authoritative. */
bool space_match_backend_ground_exact_exists_frontier(
    Space *s, Atom *pattern, bool *out_found);
/* Whether a ground pattern matches an exact atom only by being it.  Not so
 * under HE for a pattern holding a number: HE numbers compare by value
 * across representations (1, 1.0, 2/2, a big integer), and NaN differs from
 * itself. */
bool space_match_ground_pattern_matches_by_identity(const Atom *pattern);

/* Decide existence on the borrowed term view when the backend can answer
 * exactly. A false return leaves the query to the ordinary matcher. */
bool space_match_exists_flat_linear_view64(
    Space *s, Arena *scratch, const CettaGsltTermViewV1 *view,
    CettaGsltTermViewOpenBindingObservationV1 open_bindings,
    bool *exists, CettaIndex *examined);
/* A ground pattern whose frontier holds only exact atoms meets exactly its
 * own occurrences: the atoms the exact index lists for it, ascending, physical
 * while atoms are marked.  False when the pattern or the space cannot say so;
 * the ordinary candidate sources then answer. */
bool space_match_native_exact_occurrences(Space *s, Atom *pattern,
                                          CettaIndex **out, CettaIndex *count);
void space_match_backend_query(Space *s, Arena *a, Atom *query, SubstMatchSet *out);
const char *space_match_backend_name(const Space *s);
bool space_match_backend_supports_direct_bindings(const Space *s);
const char *space_match_backend_kind_name(SpaceEngine kind);
bool space_match_backend_kind_from_name(const char *name, SpaceEngine *out);
const char *space_match_backend_unavailable_reason(SpaceEngine kind);
bool space_match_backend_attach_act_file(Space *s, const char *path, uint64_t *out_loaded);
/* Whether `s` keeps its atoms only in a PathMap index the run forces
 * (CETTA_PATHMAP_QUERY_INDEX): a reader of native atoms would build the
 * native shadow that route avoids. */
bool space_match_backend_index_forced_without_atoms(const Space *s);
bool space_match_backend_materialize_native_storage(Space *s,
                                                    Arena *persistent_arena);
/* Compatibility name kept while callers migrate to the generic projection
   vocabulary above. */
bool space_match_backend_materialize_attached(Space *s, Arena *persistent_arena);
bool space_match_backend_load_sexpr_chunk(Space *s, Arena *persistent_arena,
                                          const uint8_t *text, size_t len,
                                          uint64_t *out_added);
bool space_match_backend_remove_sexpr_chunk(Space *s, Arena *persistent_arena,
                                            const uint8_t *text, size_t len,
                                            uint64_t *out_removed);
bool space_match_backend_step(Space *s, Arena *persistent_arena,
                              uint64_t steps, uint64_t *out_performed);
bool space_match_backend_is_attached_compiled(const Space *s);
bool space_match_backend_bridge_space(Space *s,
                                      CettaMorkSpaceHandle **out_bridge);
/* Clone a backend-primary snapshot without projecting its logical atoms through
 * the native atom-id sequence. Returns false when the backend has no exact
 * persistent snapshot operation, so callers may use the generic clone path. */
bool space_match_backend_snapshot_clone(Space *dst, Space *src);
bool space_match_backend_require_logical_order(Space *s,
                                               Arena *persistent_arena);
bool space_match_backend_store_atom_id_direct(Space *s, AtomId atom_id,
                                              Atom *atom);
bool space_match_backend_store_atom_direct(Space *s, Atom *atom);
SpaceBackendBatchResult space_match_backend_store_atom_ids_batch_direct(
    Space *s, const AtomId *atom_ids, CettaCount atom_count,
    uint64_t *out_added);
bool space_match_backend_remove_atom_id_direct(Space *s, AtomId atom_id);
bool space_match_backend_remove_atom_direct(Space *s, Atom *atom);
SpaceBackendBatchResult space_match_backend_remove_atom_ids_batch_direct(
    Space *s, const AtomId *atom_ids, CettaCount atom_count,
    uint64_t *out_removed);
bool space_match_backend_truncate_direct(Space *s, uint32_t new_len);
/* Main backend source/sink transfer seam.
   Positive example: a resolved PathMap/MORK endpoint pair moving logical atoms
   without forcing an intermediate tuple or shadow copy.
   Negative example: each caller open-coding its own backend matrix or losing
   text-fallback information by collapsing everything to bool. */
SpaceTransferResult space_match_backend_transfer_resolved_result(
    SpaceTransferEndpoint dst,
    SpaceTransferEndpoint src,
    Arena *persistent_arena,
    uint64_t *out_added);
bool space_match_backend_contains_atom_structural_direct(Space *s,
                                                         Atom *atom,
                                                         bool *out_found);
bool space_match_backend_truncate_direct64(Space *s, uint64_t new_len);
bool space_match_backend_logical_len_u32_checked(const Space *s, uint32_t *out_len);
uint64_t space_match_backend_logical_len64(const Space *s);
AtomId space_match_backend_get_atom_id_at(const Space *s, uint32_t idx);
AtomId space_match_backend_get_atom_id_at64(const Space *s, uint64_t idx);
Atom *space_match_backend_get_at(const Space *s, uint32_t idx);
Atom *space_match_backend_get_at64(const Space *s, uint64_t idx);
/* Internal structural decoder used beneath the endpoint transfer seam.
   Positive example: a ground bridge payload with a live TermUniverse
   materializes directly into canonical AtomIds.
   Negative example: ordinary transfer callers bypassing the endpoint API and
   silently dropping the fallback distinction. */
SpaceBridgeImportResult space_match_backend_import_bridge_space(
    Space *dst,
    CettaMorkSpaceHandle *bridge,
    uint64_t *out_loaded);
bool space_match_backend_mork_query_bindings_direct(
    CettaMorkSpaceHandle *bridge,
    Arena *a,
    Atom *query,
    BindingSet *out);
bool space_match_backend_mork_visit_atoms_direct(
    CettaMorkSpaceHandle *bridge,
    TermUniverse *universe,
    Arena *scratch,
    CettaMorkAtomVisitor visitor,
    void *ctx);
/* Exact ground PathMap atom pull.  The current expression-atom cursor does not
   carry the opening context required to preserve stored variable identity, so
   variable-bearing spaces decline to the materializing oracle. */
bool space_match_backend_can_try_visit_atoms_direct(Space *s);
SpaceMatchPullVisitResult space_match_backend_try_visit_atoms_direct(
    Space *s,
    Arena *scratch,
    CettaMorkAtomVisitor visitor,
    void *ctx);
bool space_match_backend_mork_visit_bindings_direct(
    CettaMorkSpaceHandle *bridge,
    Arena *a,
    Atom *query,
    CettaMorkBindingsVisitor visitor,
    void *ctx);
bool space_match_backend_visit_bindings_direct(
    Space *s,
    Arena *a,
    Atom *query,
    CettaMorkBindingsVisitor visitor,
    void *ctx);
/* Syntactic preflight for observation-fused consumers.  The Rust index makes
   the authoritative, relation-sensitive admission decision when traversal is
   attempted; a declined attempt remains safe to run through the oracle. */
bool space_match_backend_can_try_visit_bindings_indexed(
    const Space *s,
    const Atom *query);
SpaceMatchPullVisitResult
space_match_backend_try_visit_bindings_indexed(
    Space *s,
    Arena *a,
    Atom *query,
    CettaMorkBindingsVisitor visitor,
    void *ctx);
SpaceMatchPullVisitResult
space_match_backend_try_visit_conjunction_indexed(
    Space *s,
    Arena *a,
    Atom **patterns,
    CettaExprLen npatterns,
    const Bindings *seed,
    CettaMorkBindingsVisitor visitor,
    void *ctx);
/* Ordinary ordered-match occurrences of a closed scalar conjunction, with
 * only the named variables delivered. Values are borrowed during the visit,
 * which must leave the source Space intact.
 * A provisional consumer discards its output on false; ordinary matching
 * owns unsupported patterns or stores. */
typedef bool (*SpaceMatchProjectionVisit)(Atom *const *values, size_t count, void *ctx);
bool space_match_native_project_conjunction(
    Space *space, Atom *const *patterns, size_t count,
    const VarId *variables, size_t width, SpaceMatchProjectionVisit visit, void *ctx);
/* The same projection over a held occurrence snapshot. An intact prefix can
 * use the live composite postings up to the captured ceiling. A changed
 * prefix uses the captured head postings and marks. Visitor values are
 * borrowed, and their delivery stays provisional until success. */
bool space_match_native_project_snapshot(
    const SpaceHeadSnapshot *snapshot, Atom *const *patterns, size_t count,
    const VarId *variables, size_t width, SpaceMatchProjectionVisit visit, void *ctx);

typedef struct SpaceMatchProjectionCursor SpaceMatchProjectionCursor;
typedef enum {
    SPACE_MATCH_PROJECTION_PAUSED,
    SPACE_MATCH_PROJECTION_DONE,
    SPACE_MATCH_PROJECTION_DECLINED,
    SPACE_MATCH_PROJECTION_STOPPED,
    SPACE_MATCH_PROJECTION_ROW,
} SpaceMatchProjectionStatus;

/* A closed structural join uses the same projection machine, with a
 * single answer held until the reader consumes it. The caller supplies
 * patterns resolved under its seed. The reader owns those patterns and
 * the snapshot, and can be copied at any cut. */
typedef struct SpaceMatchJoin SpaceMatchJoin;
typedef bool (*SpaceMatchKeyVisit)(void *context, Atom *resolved);
SpaceMatchJoin *space_match_join_open(Space *space, Atom *const *patterns,
    size_t count, bool newest);
SpaceMatchJoin *space_match_join_clone(const SpaceMatchJoin *reader);
SpaceMatchProjectionStatus space_match_join_advance(SpaceMatchJoin *reader,
    uint64_t allowance, uint64_t *used);
bool space_match_join_bind(const SpaceMatchJoin *reader, const Bindings *seed, Bindings *out);
void space_match_join_take(SpaceMatchJoin *reader);
/* Visit the exact resolved keys of the read, including empty legs.
 * This visits proper prefixes and never enters a result body. */
bool space_match_join_keys(const SpaceMatchJoin *reader, SpaceMatchKeyVisit visit, void *ctx);
void space_match_join_free(SpaceMatchJoin *reader);

/* The caller keeps the snapshot, patterns and variable array alive and immutable. The
 * cursor owns its scans and prefix bindings. Work charges scan attempts,
 * partner posting opens and comparisons, and switches to the captured
 * frontier. An adaptive projection build charges its start, source reads
 * and completion. Pausing keeps those positions and results stay
 * provisional until DONE. The visitor borrows its values and leaves the
 * source intact during an advance. */
SpaceMatchProjectionCursor *space_match_projection_open(
    const SpaceHeadSnapshot *snapshot, Atom *const *patterns, size_t count,
    const VarId *variables, size_t width);

typedef struct {
    uint64_t instance_id;
    uint64_t prefix_epoch;
    CettaIndex ceiling;
} SpaceMatchProjectionPrefix;

/* A checkpoint of an appendable occurrence prefix, independent of the pin's
 * lifetime. Retain it with the completed result for this projection. */
bool space_match_projection_prefix(const SpaceHeadSnapshot *snapshot,
                                     SpaceMatchProjectionPrefix *prefix);
bool space_match_projection_extends(const SpaceHeadSnapshot *snapshot,
                                      SpaceMatchProjectionPrefix before);
/* Resume the same projection on a compatible extension. The last read in
 * source order that selects an appended occurrence owns each new witness.
 * The snapshot, patterns and fields stay live and immutable as for an
 * ordinary cursor. Reading the owner first preserves multiplicity. Delta
 * delivery has no ordering guarantee. */
SpaceMatchProjectionCursor *space_match_projection_open_delta(
    const SpaceHeadSnapshot *snapshot, SpaceMatchProjectionPrefix before,
    Atom *const *patterns, size_t count, const VarId *variables, size_t width);
SpaceMatchProjectionStatus space_match_projection_advance(
    SpaceMatchProjectionCursor *cursor, uint64_t allowance,
    SpaceMatchProjectionVisit visit, void *ctx, uint64_t *used);
/* Each occurrence coordinate is borrowed, in authored read order even
 * when delivery begins with the appended read. */
typedef bool (*SpaceMatchWitnessVisit)(Atom *const *values, size_t width,
    const CettaIndex *occurrences, size_t count, void *ctx);
SpaceMatchProjectionStatus space_match_projection_advance_witnesses(
    SpaceMatchProjectionCursor *cursor, uint64_t allowance,
    SpaceMatchWitnessVisit visit, void *ctx, uint64_t *used);
void space_match_projection_free(SpaceMatchProjectionCursor *cursor);
/* Run with the same work units and discard the frontier on return. */
SpaceMatchProjectionStatus space_match_projection_run(
    const SpaceHeadSnapshot *snapshot, Atom *const *patterns, size_t count,
    const VarId *variables, size_t width, uint64_t allowance,
    SpaceMatchProjectionVisit visit, void *ctx, uint64_t *used);
/* At an admitted cursor callback, recover the stored-side variable identities
   associated with the current opening activation.  Outside such a callback
   this is the identity operation.  This is used only when an occurrence-
   addressed effect must be snapshotted beyond the cursor lifetime. */
Atom *space_match_backend_restore_opening_provenance(
    Arena *a,
    Atom *atom);
bool space_match_backend_mork_visit_conjunction_direct(
    CettaMorkSpaceHandle *bridge,
    Arena *a,
    Atom **patterns,
    CettaExprLen npatterns,
    const Bindings *seed,
    CettaMorkBindingsVisitor visitor,
    void *ctx);
bool space_match_backend_mork_query_conjunction_direct(
    CettaMorkSpaceHandle *bridge,
    Arena *a,
    Atom **patterns,
    CettaExprLen npatterns,
    const Bindings *seed,
    BindingSet *out);
/*
 * Evaluate only the tuples newly enabled between an immutable PathMap
 * snapshot (`old`) and its additive descendant (`known`). The implementation
 * uses the disjoint first-delta partition and streams each exact bag atom to
 * the visitor. False means that the snapshot lineage or query shape is not
 * admitted; callers retain their ordinary fixed-point evaluator as fallback.
 */
bool space_match_backend_visit_conjunction_semi_naive(
    Space *known,
    Space *old,
    Arena *a,
    Atom **patterns,
    CettaExprLen npatterns,
    const Bindings *seed,
    CettaMorkBindingsVisitor visitor,
    void *ctx);
bool space_match_backend_count_conjunction_semi_naive(
    Space *known,
    Space *old,
    Arena *a,
    Atom **patterns,
    CettaExprLen npatterns,
    const Bindings *seed,
    uint64_t *out_count);
void space_match_backend_print_inventory(FILE *out);

#endif /* CETTA_SPACE_MATCH_BACKEND_H */
