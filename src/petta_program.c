#include "petta_program.h"
#include "answer_projection.h"
#include "equation_presentation.h"
#include "foreign_provider.h"

#include "eval.h"
#include "grounded.h"
#include "library_binary.h"
#include "generated/cetta_execution_contracts.generated.h"
#include "petta_builtin_registry.h"
#include "petta_semantics.h"
#include "petta_translator_expansion.h"
#include "shared_transition.h"
#include "stats.h"
#include <assert.h>
#include "symbol.h"
#include "term_canon.h"
#include "term_equality.h"
#include "transform_core.h"
#include "u64_index.h"

#include <stdlib.h>
#include <errno.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static atomic_uint_fast64_t petta_source_root_next;

uint64_t cetta_source_root_new(void) {
    uint_fast64_t current = atomic_load_explicit(
        &petta_source_root_next, memory_order_relaxed);
    while (current != UINT64_MAX) {
        if (atomic_compare_exchange_weak_explicit(&petta_source_root_next,
                &current, current + 1u, memory_order_relaxed, memory_order_relaxed))
            return current + 1u;
    }
    return 0u;
}

struct PettaCandidateSnapshotStorage {
    atomic_size_t references;
    pthread_mutex_t lock;
    PettaEquationCandidate *items;
    size_t len, capacity;
    bool retired;
    PettaEquationProjection *projections;
};

struct PettaEquationProjection {
    atomic_size_t references;
    pthread_mutex_t lock;
    PettaCandidateSnapshotStorage *source;
    PettaEquationProjection *previous, *next;
    PettaEquationSelectionEntry *entries;
    PettaEquationCandidate *owned;
    size_t first, len, entries_capacity;
};

static PettaCandidateSnapshotStorage *petta_equation_storage_take(
        PettaEquationCandidate *items, size_t len, size_t capacity) {
    PettaCandidateSnapshotStorage *storage = cetta_malloc(sizeof(*storage));
    atomic_init(&storage->references, 1u);
    pthread_mutex_init(&storage->lock, NULL);
    storage->items = items;
    storage->len = len;
    storage->capacity = capacity;
    storage->retired = false;
    storage->projections = NULL;
    return storage;
}

static bool petta_equation_storage_retain(PettaCandidateSnapshotStorage *storage) {
    size_t count = atomic_load_explicit(&storage->references, memory_order_relaxed);
    do {
        if (count == 0u || count == SIZE_MAX)
            return false;
    } while (!atomic_compare_exchange_weak_explicit(
        &storage->references, &count, count + 1u,
        memory_order_relaxed, memory_order_relaxed));
    return true;
}

static void petta_equation_storage_release(PettaCandidateSnapshotStorage *storage) {
    if (storage && atomic_fetch_sub_explicit(
            &storage->references, 1u, memory_order_acq_rel) == 1u) {
        free(storage->items);
        pthread_mutex_destroy(&storage->lock);
        free(storage);
    }
}

static PettaEquationCandidate petta_equation_projection_get_locked(
        const PettaEquationProjection *projection, size_t index) {
    if (projection->owned)
        return projection->owned[index];
    size_t source_index = projection->entries
        ? projection->entries[index].index : projection->first + index;
    PettaEquationCandidate candidate = projection->source->items[source_index];
    if (projection->entries)
        candidate.rhs_plan = projection->entries[index].rhs_plan;
    return candidate;
}

PettaEquationCandidate petta_program_equation_projection_get(
        const PettaEquationProjection *projection, size_t index) {
    pthread_mutex_t *lock = (pthread_mutex_t *)&projection->lock;
    pthread_mutex_lock(lock);
    PettaEquationCandidate candidate = petta_equation_projection_get_locked(projection, index);
    pthread_mutex_unlock(lock);
    return candidate;
}

static void petta_equation_projection_unlink(PettaEquationProjection *projection) {
    PettaCandidateSnapshotStorage *source = projection->source;
    if (projection->previous)
        projection->previous->next = projection->next;
    else
        source->projections = projection->next;
    if (projection->next)
        projection->next->previous = projection->previous;
    projection->source = NULL;
    projection->previous = projection->next = NULL;
}

/* Catalog mutation already requires exclusive program access. Retirement
 * changes only physical storage: every projection retains exactly the same
 * occurrence sequence and completed plans. Atomic reference counts support
 * continuation ownership transfers; they do not authorize concurrent mutation
 * of an executing program. */
static void petta_equation_storage_retire(PettaCandidateSnapshotStorage *storage) {
    if (!petta_equation_storage_retain(storage))
        return;
    pthread_mutex_lock(&storage->lock);
    storage->retired = true;
    size_t projected = 0u;
    for (PettaEquationProjection *p = storage->projections; p; p = p->next) {
        if (p->len >= storage->len - projected) {
            pthread_mutex_unlock(&storage->lock);
            petta_equation_storage_release(storage);
            return; /* Sharing is no larger than separately promoted records. */
        }
        projected += p->len;
    }
    while (storage->projections) {
        PettaEquationProjection *p = storage->projections;
        pthread_mutex_lock(&p->lock);
        PettaEquationCandidate *owned = cetta_malloc(p->len * sizeof(*owned));
        for (size_t i = 0u; i < p->len; i++)
            owned[i] = petta_equation_projection_get_locked(p, i);
        p->owned = owned;
        cetta_runtime_stats_add(
            CETTA_RUNTIME_COUNTER_PETTA_EQUATION_PROJECTION_PROMOTED_RECORDS, p->len);
        cetta_runtime_stats_add(
            CETTA_RUNTIME_COUNTER_PETTA_EQUATION_PROJECTION_PROMOTED_BYTES,
            p->len * sizeof(*owned));
        free(p->entries);
        p->entries = NULL;
        p->entries_capacity = 0u;
        p->first = 0u;
        petta_equation_projection_unlink(p);
        pthread_mutex_unlock(&p->lock);
        petta_equation_storage_release(storage);
    }
    pthread_mutex_unlock(&storage->lock);
    petta_equation_storage_release(storage);
}

PettaEquationProjection *petta_program_equation_projection_take(
        PettaCandidateSnapshotLease *catalog, PettaEquationSelectionEntry *entries,
        size_t entries_capacity, size_t first, size_t len) {
    if (!catalog || !len || !catalog->storage ||
        len > SIZE_MAX / sizeof(PettaEquationCandidate) ||
        (entries && (entries_capacity < len || entries_capacity > SIZE_MAX / sizeof(*entries))) ||
        (!entries && entries_capacity) ||
        (!entries && (first > catalog->len || len > catalog->len - first)))
        return NULL;
    if (entries) {
        for (size_t i = 0u; i < len; i++)
            if (entries[i].index >= catalog->len)
                return NULL;
    }
    PettaEquationProjection *p = cetta_malloc(sizeof(*p));
    atomic_init(&p->references, 1u);
    pthread_mutex_init(&p->lock, NULL);
    p->source = catalog->storage;
    pthread_mutex_lock(&p->source->lock);
    p->previous = NULL;
    p->next = p->source->projections;
    if (p->next)
        p->next->previous = p;
    p->source->projections = p;
    p->entries = entries;
    p->entries_capacity = entries_capacity;
    p->owned = NULL;
    p->first = first;
    p->len = len;
    PettaCandidateSnapshotStorage *source = p->source;
    bool retired = source->retired;
    if (retired && !petta_equation_storage_retain(source))
        abort();
    pthread_mutex_unlock(&source->lock);
    *catalog = (PettaCandidateSnapshotLease){0};
    if (retired) {
        petta_equation_storage_retire(source);
        petta_equation_storage_release(source);
    }
    return p;
}

bool petta_program_equation_projection_retain(PettaEquationProjection *projection) {
    size_t count = atomic_load_explicit(&projection->references, memory_order_relaxed);
    do {
        if (count == 0u || count == SIZE_MAX)
            return false;
    } while (!atomic_compare_exchange_weak_explicit(
        &projection->references, &count, count + 1u,
        memory_order_relaxed, memory_order_relaxed));
    return true;
}

void petta_program_equation_projection_release(PettaEquationProjection *projection) {
    if (!projection || atomic_fetch_sub_explicit(
            &projection->references, 1u, memory_order_acq_rel) != 1u)
        return;
    pthread_mutex_lock(&projection->lock);
    PettaCandidateSnapshotStorage *source = projection->source;
    if (source && !petta_equation_storage_retain(source))
        abort();
    pthread_mutex_unlock(&projection->lock);
    if (source) {
        pthread_mutex_lock(&source->lock);
        pthread_mutex_lock(&projection->lock);
        bool linked = projection->source != NULL;
        if (linked)
            petta_equation_projection_unlink(projection);
        bool retired = source->retired;
        pthread_mutex_unlock(&projection->lock);
        pthread_mutex_unlock(&source->lock);
        if (linked)
            petta_equation_storage_release(source);
        if (retired)
            petta_equation_storage_retire(source);
        petta_equation_storage_release(source);
    }
    free(projection->entries);
    free(projection->owned);
    pthread_mutex_destroy(&projection->lock);
    free(projection);
}

size_t petta_program_equation_projection_retained_bytes(
        const PettaEquationProjection *projection) {
    pthread_mutex_t *lock = (pthread_mutex_t *)&projection->lock;
    pthread_mutex_lock(lock);
    size_t records = projection->source ? projection->source->capacity : projection->len;
    size_t entries = projection->entries_capacity;
    size_t source_header = projection->source ? sizeof(*projection->source) : 0u;
    pthread_mutex_unlock(lock);
    if (records > (SIZE_MAX - sizeof(*projection) - source_header) / sizeof(PettaEquationCandidate))
        return SIZE_MAX;
    size_t bytes = sizeof(*projection) + source_header + records * sizeof(PettaEquationCandidate);
    if (entries > (SIZE_MAX - bytes) / sizeof(PettaEquationSelectionEntry))
        return SIZE_MAX;
    return bytes + entries * sizeof(PettaEquationSelectionEntry);
}

/* A transaction can be the first reader of a deferred equation. Its catalog
 * goes away on rollback, but the syntax and plans belong to the program.
 * Copies of the same occurrence can try this payload under their own reads. */
typedef struct {
    Atom *code;
    Atom *syntax;
    const PettaPlanNode *plan;
    const PettaEquationTemplateC0 *closed;
    const PettaEquationTemplate *frame;
    CettaPettaPlanAuthority authority;
    uint64_t modules;
    uint32_t variables;
    bool binds;
} PettaFirstUse;

/* A plan that SYNTAX has had, and has again when the names it reads are
 * what they were. */
typedef struct PettaEarlierPlan {
    const Atom *syntax;
    const PettaPlanNode *plan;
    const struct PettaEarlierPlan *next;
} PettaEarlierPlan;

typedef struct {
    Atom *equation;
    /* Authored occurrence identity is separate from the syntax used to build
     * its plan, which may lower grades or rebind equation variables. */
    Atom *planning_syntax;
    /* The equation with its translator rule calls expanded, which candidates
     * execute in place of `equation`; NULL when no call expanded. */
    Atom *execution_equation;
    /* The heads whose equations or declarations the expansion read, sorted:
     * a change to any of them expands the equation again. */
    const SymbolId *translator_reads;
    uint32_t translator_read_len;
    uint64_t source_root;
    const PettaRuleTranslation *translation;
    const PettaPlanNode *plan;
    /* The program clock (petta_program_clock) `plan` was decided or last
     * revalidated under; zero: not yet. */
    uint64_t plan_program_epoch;
    /* The plans of the syntax, once it has had more than one, the last first. */
    const PettaEarlierPlan *earlier;
    const PettaEquationTemplateC0 *equation_template_c0;
    const PettaEquationTemplate *equation_template;
    /* A pending occurrence and its transaction copies share one slot.
     * Preparing a copy clears only its pointer, leaving its siblings lazy. */
    PettaFirstUse **deferred;
    uint32_t static_variable_count;
    SymbolId head;
    bool rhs_binds_variables;
    bool translating;
} PettaProgramEquation;

struct PettaEquationTemplateC0 {
    CettaGsltGroundDenseTermProgramV1 lhs;
    CettaGsltGroundDenseTermProgramV1 rhs;
};

struct PettaEquationTemplate {
    Atom *equation;
    Atom *lhs;
    Atom *rhs;
    const CettaOpenPatternPlan *lhs_match_plan;
    BindingsFrameSchema *frame_schema;
    struct PettaEquationTemplate *next_owned;
    Atom **source_variables;
    uint32_t variable_count;
};

typedef struct {
    SymbolId *read_heads;
    uint32_t read_head_len;
    SpaceHeadSetStamp head_stamp;
    uint64_t prefix_epoch;
    uint64_t equational_rev;
    uint64_t space_membership_gen;
    uint64_t other_eq_sum;
    uint64_t other_alias_sum;
    uint64_t other_prefix_sum;
    /* The transaction whose changes the sums hold; zero: none has any. */
    uint64_t other_scope;
    uint64_t predeclared_gen;
    uint64_t modules;
    CettaPettaPlanAuthority authority;
    bool valid;
} PettaProgramHeadPlanStamp;

typedef struct {
    SymbolId head;
    size_t *record_indices;
    size_t len;
    size_t cap;
    /* Used since it last changed; has changed after a use; and the calls
     * since then that have taken their one equation from the space's index
     * (petta_program_call_candidate_lease). */
    bool used;
    bool changes;
    size_t single_calls;
    /* The calls since then that were not closed. Unprepared, one of them
     * costs about what the preparation of one equation does. */
    size_t open_calls;
    /* What the patterns of the first `noted` equations are made of: the
     * names in front of their inner expressions, or a form that PeTTa reads
     * in its own way. Of the names, the first `inner_data` ran nothing at
     * `inner_clock`, when the program's callability was at the epoch
     * `inner_reading`. */
    size_t noted;
    SymbolId *inner;
    CettaU64Index inner_seen;
    size_t inner_len, inner_cap, inner_data;
    uint64_t inner_clock, inner_reading;
    bool own_reading;
    /* Whether two of its equations can fit one call. */
    bool overlap_known;
    bool overlaps;
    PettaProgramHeadPlanStamp *plan_stamp;
    uint64_t plan_clock_epoch;
    uint8_t plan_revalidations;
    bool plan_clock_valid;
} PettaProgramHeadBucket;

/* A candidate selection observes two coordinates.  The equation token proves
 * that the selected declaration family is unchanged; the prefix epoch proves
 * that the occurrence positions carried by candidates still name the same
 * atoms.  Data-only appends preserve both coordinates, and when per-head
 * version counters are active, appends to other heads preserve `head_stamp`
 * alongside `prefix_epoch`.  A removal, reorder, opaque backend transition,
 * or edit touching `head` conservatively rejects this key and takes the live
 * selection route. */
typedef struct {
    SpaceEquationToken equations;
    uint64_t prefix_epoch;
} PettaProgramCandidateSnapshotKey;

enum { PETTA_CANDIDATE_ALIAS_STAMP_HEADS = 8 };
typedef struct {
    SpaceHeadSetStamp clock;
    SymbolId heads[PETTA_CANDIDATE_ALIAS_STAMP_HEADS];
} PettaCandidateAliasStamp;

typedef struct {
    SymbolId head;
    /* This full token distinguishes a directly borrowable cache entry from
     * a selection-equivalent entry whose occurrence provenance must be
     * rebound into an owned lease. */
    SpaceReadToken source;
    PettaProgramCandidateSnapshotKey key;
    /* A literal clock or an ordered-selection family clock, never a
     * single-head clock for an alias selection. */
    void *head_stamp;
    uint8_t rebuilds;
    bool via_alias;
    PettaEquationCandidate *candidates;
    size_t len;
    PettaCandidateSnapshotStorage *storage;
} PettaProgramCandidateSnapshot;

typedef struct {
    CettaExprLen supplied;
    bool complete;
} PettaProgramTypeArity;

typedef struct {
    SymbolId head;
    PettaTypeCall *calls;
    uint32_t count;
    PettaProgramTypeArity *arities;
    size_t arity_len, arity_cap;
} PettaProgramTypeFamily;

typedef struct {
    SymbolId *named_heads;
    size_t named_len;
    size_t named_cap;
    bool admits_any_head;
} PettaCallabilityDomain;

/* Several files can announce one name, or one arity of it. The index
 * gives each key a stable slot. Zero references confer no authority. */
typedef struct {
    CettaU64Index slots;
    size_t *refs;
    size_t len, cap;
} PettaSourceCounts;

typedef struct {
    SymbolId head;
    size_t count;
    uint64_t generation;
} PettaPendingHead;

typedef struct {
    uint64_t signature;
    uint64_t pending_generation;
} PettaSourceAnnouncement;

struct PettaSourceAnnouncements {
    PettaSourceAnnouncement *items;
    size_t len, cap;
    /* A copy that publishes only its rows leaves its private arity table
     * behind. Its program-wide name registrations still belong to the file. */
    bool names_only;
    PettaSourceAnnouncements *next;
};

/* The state of a space in which its definitions were read: its equation
 * projection, the prefix scanned, and how many rule atoms
 * (space_rule_occurrences64). */
typedef struct {
    SpaceEquationToken equations;
    uint64_t equational_revision;
    SpaceReadToken read;
    CettaCount scanned_atoms;
    /* Atoms of a module the program has no catalog for were read too. */
    bool composed;
} PettaCallabilityScan;

/* What one space defines: the heads of its equations and the classes its
 * `=e` aliases make.  The program's callability is the union over its
 * spaces and is formed from these tables alone, under the program's lock, so
 * deciding a plan takes no space and waits for no writer.  A step that
 * changes definitions brings its spaces' tables up to date when it ends,
 * before it lets them go (petta_program_settle); while it runs, they show
 * the program before it. */
typedef struct {
    PettaCallabilityScan scan;
    PettaCallabilityDomain heads;
    /* The classes one after another, each ended by SYMBOL_ID_NONE. */
    SymbolId *aliases;
    size_t alias_len, alias_cap;
    bool read;
} PettaSpaceDefinitions;

typedef struct {
    CettaExprLen arity;
    uint32_t next;
    size_t refs;
} PettaSourceSignature;

typedef struct {
    CettaGsltU32IndexV1 heads;
    PettaSourceSignature *rows;
    size_t len, cap;
} PettaSignatures;

typedef struct {
    const Space *space;
    uint64_t instance_id;
    PettaSpaceDefinitions definitions;
    uint64_t synchronized_revision;
    /* The space's equations and declarations when the catalog was last
     * synchronized; a data-only mutation leaves it current. */
    SpaceTheoryToken synchronized_program;
    bool synchronized_snapshot;
    /* Evidence for a single notified append to that snapshot: its rule
     * atoms (space_rule_occurrences64), the appended rule the next. */
    uint64_t synchronized_prefix_epoch;
    CettaCount synchronized_rule_atoms;
    size_t synchronized_equation_len;
    uint64_t synchronized_catalog_generation;
    uint64_t catalog_generation;
    PettaProgramEquation *equations;
    bool watches_translations;
    size_t equation_len;
    size_t equation_cap;
    PettaProgramHeadBucket *head_buckets;
    size_t head_bucket_len;
    size_t head_bucket_cap;
    bool head_index_dirty;
    /* The first records that are known to be ordinary equations with a call
     * on their left side. */
    size_t ordinary_len;
    /* The heads a parse pass of a document loaded into the space declared,
     * sorted, less each head an equation of the space has since been added
     * or removed with: SWI-PeTTa's fun/1 registrations that no equation of
     * the space answers for yet. */
    PettaPendingHead *pending_heads;
    size_t pending_head_len;
    size_t pending_head_cap;
    /* A source signature survives removal of the last equation.
     * By itself it supplies neither a proof nor a partial application. */
    PettaSignatures signatures;
    /* One observation per declared signature, shared by all its inputs. */
    CettaU64Index table_signatures;
    struct PettaTableBasis *table_bases;
    size_t table_basis_len, table_basis_cap;
    PettaProgramCandidateSnapshot *snapshots;
    size_t snapshot_len;
    size_t snapshot_cap;
    PettaProgramRevisionView *revision_view;
    PettaProgramTypeFamily *type_families;
    size_t type_family_len;
    size_t type_family_cap;
    SpaceTheoryToken type_family_program;
    /* Families share one immutable generation region, not a minimum-sized
     * arena block per head. Activations instantiate into their own heap. */
    Arena type_family_storage;
    bool type_families_current;
} PettaProgramSpace;

struct PettaTransactionCatalog {
    PettaProgramSpace catalog;
    PettaProgram *owner;
    PettaTransactionCatalog *previous, *next;
    /* The equations of the image and of the space it is a copy of when it
     * was made, and whether the program knew that space. */
    SpaceEquationToken made, source;
    bool known;
    /* For who sees this image first: what petta_program_clock was when the
     * public clock last moved, and the names callable at NAMES_CLOCK. */
    uint64_t clock, public_clock, names_clock;
    PettaCallabilityDomain names;
};

static _Thread_local const PettaProgramPrivateScope *petta_private_scope;

const PettaProgramPrivateScope *petta_program_private_scope_current(void) {
    return petta_private_scope;
}

const PettaProgramPrivateScope *petta_program_private_scope_swap(
        const PettaProgramPrivateScope *scope) {
    const PettaProgramPrivateScope *previous = petta_private_scope;
    petta_private_scope = scope;
    return previous;
}

void petta_program_private_scope_enter(PettaProgramPrivateScope *scope) {
    scope->previous = petta_program_private_scope_swap(scope);
}

void petta_program_private_scope_leave(PettaProgramPrivateScope *scope) {
    assert(petta_private_scope == scope);
    petta_private_scope = scope->previous;
}

static PettaTransactionCatalog *petta_program_private_catalog(
        const PettaProgram *program, const Space *space) {
    if (!program || !space) return NULL;
    for (const PettaProgramPrivateScope *scope = petta_private_scope;
         scope; scope = scope->previous) {
        if (scope->program != program || !scope->catalog) continue;
        PettaTransactionCatalog *catalog = scope->catalog(scope->context, space);
        if (catalog) return catalog;
    }
    return NULL;
}

bool petta_program_space_is_private(PettaProgram *program, const Space *space) {
    return petta_program_private_catalog(program, space) != NULL;
}

/* The innermost image that the calling thread sees, NULL outside. */
static PettaTransactionCatalog *petta_program_first_image(const PettaProgram *program) {
    for (const PettaProgramPrivateScope *scope = petta_private_scope;
         scope; scope = scope->previous) {
        Space *image = scope->program == program && scope->image_at
            ? scope->image_at(scope->context, 0u) : NULL;
        if (image) return petta_program_private_catalog(program, image);
    }
    return NULL;
}

static bool petta_program_has_private_images(const PettaProgram *program) {
    return petta_program_first_image(program) != NULL;
}

static Space *petta_program_private_map(PettaProgram *program, Space *space) {
    /* Each mapping follows original -> working. Repeating over the scope
     * chain also covers a nested evaluator whose transaction has a different
     * machine context from its parent's transaction. */
    for (;;) {
        Space *before = space;
        for (const PettaProgramPrivateScope *scope = petta_private_scope;
             scope; scope = scope->previous)
            if (scope->program == program && scope->map)
                space = scope->map(scope->context, space);
        if (space == before) return space;
    }
}

/* What the safety proof of a relation counts as unsafe. */
typedef enum {
    /* Any effect, and the reading of what a table cannot follow, a state
     * say. */
    PETTA_SAFETY_EFFECTS = 0,
    /* Any effect that changes something (petta_program_term_changes_nothing). */
    PETTA_SAFETY_CHANGES,
    /* Only an effect on the program: a data atom's write is none
     * (petta_program_occurrence_may_change_program). */
    PETTA_SAFETY_PROGRAM_EFFECTS,
    /* An effect, an error that an operation may raise, and an answer that
     * depends on whether a variable is bound
     * (petta_program_occurrence_is_observable). */
    PETTA_SAFETY_OBSERVABLE,
} PettaSafetyReading;

/* Four ways retain colliding inquiries without increasing entry capacity.
 * Hashing selects a bank; reuse still checks the complete program token. */
#define PETTA_TABLE_SAFETY_CACHE_CAP 128u
#define PETTA_TABLE_SAFETY_CACHE_WAYS 4u

/* Keyed on the space program (equation and declaration occurrences), not on
 * the data revision: safety reads the relation's equations and their plans plus
 * static tables and the available native observers, so a data-only mutation
 * leaves the answer valid. An answer
 * that depended on a plan not built yet, or on an allocation failure, is
 * transient and is not stored. */
typedef struct {
    SpaceTheoryToken program;
    SymbolId head;
    CettaExprLen arity;
    uint64_t native_observers;
    /* Live translation also reads callable heads from the other program
     * Spaces and the predeclared domain. */
    uint64_t callability_epoch;
    unsigned admitted_rule_forms;
    bool graded_equations;
    PettaRelationSafety safety;
    PettaSafetyReading reading;
    bool occupied;
} PettaTableSafetyCacheEntry;

/* A plan of a runtime translation, keyed by its content. */
typedef struct {
    uint64_t hash;
    const PettaPlanNode *plan;
} PettaPlanInternEntry;

/* An operation on a program's shared caches (struct PettaProgram,
 * `concurrent`). */
#define PETTA_PROGRAM_SECTION(program)                                    \
    CETTA_SCOPED_LEAF_RW(program_section,                                 \
        (program) ? &((PettaProgram *)(program))->concurrent : NULL,       \
        CETTA_GUARD_WRITE, CETTA_LEAF_RANK_CACHE)

struct PettaProgram {
    PettaTransactionCatalog *private_catalogs;
    _Atomic uint64_t lifetime_references;
    _Atomic bool closed;
    /* The program's caches are shared by every branch of a library context:
     * inside a concurrent scope each operation on them holds this leaf lock
     * (re-entered by the program's own nested calls).  An operation about a
     * space first takes that space's guard to read it, then this lock. */
    CettaLeafRwLock concurrent;
    unsigned admitted_rule_forms;
    CettaEquationOrder equation_order;
    /* Up to how many parts a constant is planned part by part. */
    uint32_t whole_constant_parts;
    /* Plans follow the program they run in: at entry each is revalidated
     * when the program clock has moved since it was decided. */
    bool revalidate_plans;
    /* How many readings transactions have had of clocks of their own. */
    uint64_t own_clock_readings;
    _Atomic uint64_t settled_epoch;
    bool prepare_on_entry;
    /* The names a let binds are variables of their own. */
    bool scoped_lets;
    Arena plans;
    bool graded_equations;
    bool (*is_host_intrinsic)(SymbolId head);
    /* Which heads are translator rules; no host, no expansion. */
    PettaTranslatorHost translator;
    bool translator_trace;
    bool translator_trace_code;
    /* Every head some expansion read: a change to another head's equations
     * or declarations leaves every expansion as it is. */
    uint64_t *translator_read_bits;
    size_t translator_read_words;
    /* Plans of runtime translations (eval, a computed hyperpose branch),
     * one per distinct content, and the arena each is first built in. */
    PettaPlanInternEntry *interned_plans;
    size_t interned_plan_len;
    size_t interned_plan_cap;
    Arena transient_scratch;
    PettaEquationTemplate *equation_templates;
    PettaEquationTemplateC0 **equation_template_c0;
    size_t equation_template_c0_len;
    size_t equation_template_c0_cap;
    PettaProgramSpace *spaces;
    size_t space_len;
    size_t space_cap;
    uint64_t space_membership_generation;
    PettaCallabilityDomain predeclared_callability;
    PettaSourceCounts predeclared_heads;
    uint64_t predeclared_generation;
    /* Callability is program knowledge: what the program's spaces define
       (PettaSpaceDefinitions) and the predeclared heads.  It is formed once
       per change of those, not once per planned expression; an append adds
       the heads of the appended atoms. */
    PettaCallabilityDomain callability_cache;
    uint64_t callability_cache_predeclared_generation;
    /* The session's imported modules when the cache was read: they decide
       which engine names the session offers. */
    uint64_t callability_cache_modules;
    bool callability_cache_valid;
    /* One of the spaces has `=e` aliases, which close the union. */
    bool callability_aliased;
    uint64_t callability_epoch;
    /* Plans of goals planned at run time, by the goal's syntax up to the
       names of its variables and by the callability they were built under:
       an alpha-equivalent goal takes its plan again, rather than building
       and keeping another.  At most PETTA_TRANSIENT_PLAN_BOUND entries. */
    struct PettaTransientValue *transient_values;
    PettaTranslationEnvironment transient_environment;
    bool transient_environment_valid;
    struct PettaTransientPlan *transient_plans;
    size_t transient_plan_len;
    size_t transient_plan_cap;
    Arena transient_plan_atoms;
    PettaTableSafetyCacheEntry
        table_safety_cache[PETTA_TABLE_SAFETY_CACHE_CAP];
    uint8_t table_safety_next[PETTA_TABLE_SAFETY_CACHE_CAP /
                              PETTA_TABLE_SAFETY_CACHE_WAYS];
};

struct PettaProgramRevisionView {
    bool graded_equations;
    unsigned admitted_rule_forms;
    _Atomic uint32_t references;
    /* The full token proves that construction observed one coherent source
       state; reuse is keyed by the strictly smaller equation projection. */
    SpaceReadToken source;
    SpaceEquationToken source_equation_token;
    SpaceTheoryToken source_program_token;
    uint64_t catalog_generation;
    uint64_t callability_epoch;
    bool callability_certified;
    PettaProgramSpace catalog;
    Atom **source_equations;
    size_t source_equation_len, source_equation_capacity;
};

struct PettaDeclarationBlock {
    const PettaPlanNode **plans;
    int plan_count;
};

static bool petta_program_reserve(
    void **items, size_t *capacity, size_t needed, size_t width) {
    if (needed <= *capacity)
        return true;
    if (width == 0u || needed > SIZE_MAX / width)
        return false;
    size_t next = *capacity ? *capacity : 8u;
    while (next < needed) {
        if (next > SIZE_MAX / 2u) {
            next = needed;
            break;
        }
        next *= 2u;
    }
    if (next > SIZE_MAX / width)
        return false;
    void *grown = *items
        ? cetta_realloc(*items, width * next)
        : cetta_malloc(width * next);
    if (!grown) return false;
    *items = grown;
    *capacity = next;
    return true;
}

#define PETTA_EQUATION_TEMPLATE_C0_MAX_VARIABLE_SPAN 65536u

typedef struct {
    Atom **items;
    size_t len;
    size_t cap;
} PettaProgramAtomStack;

typedef struct {
    VarId *items;
    Atom **variables;
    size_t len;
    size_t cap;
} PettaProgramVarSet;

static size_t petta_program_var_lower_bound(
    const PettaProgramVarSet *variables, VarId id) {
    size_t low = 0u;
    size_t high = variables ? variables->len : 0u;
    while (low < high) {
        size_t middle = low + (high - low) / 2u;
        if (var_id_lt(variables->items[middle], id))
            low = middle + 1u;
        else
            high = middle;
    }
    return low;
}

static bool petta_program_var_insert(
    PettaProgramVarSet *variables, Atom *variable) {
    if (!variables || !variable || variable->kind != ATOM_VAR ||
        var_id_is_none(variable->var_id))
        return false;
    VarId id = variable->var_id;
    size_t index = petta_program_var_lower_bound(variables, id);
    if (index < variables->len && var_id_eq(variables->items[index], id))
        return true;
    if (variables->len == variables->cap) {
        size_t next_cap = variables->cap ? variables->cap * 2u : 8u;
        if (next_cap <= variables->cap ||
            next_cap > SIZE_MAX / sizeof(*variables->items) ||
            next_cap > SIZE_MAX / sizeof(*variables->variables)) {
            return false;
        }
        variables->items = variables->items
            ? cetta_realloc(
                  variables->items,
                  sizeof(*variables->items) * next_cap)
            : cetta_malloc(sizeof(*variables->items) * next_cap);
        variables->variables = variables->variables
            ? cetta_realloc(
                  variables->variables,
                  sizeof(*variables->variables) * next_cap)
            : cetta_malloc(sizeof(*variables->variables) * next_cap);
        variables->cap = next_cap;
    }
    memmove(
        variables->items + index + 1u,
        variables->items + index,
        sizeof(*variables->items) * (variables->len - index));
    memmove(
        variables->variables + index + 1u,
        variables->variables + index,
        sizeof(*variables->variables) * (variables->len - index));
    variables->items[index] = id;
    variables->variables[index] = variable;
    variables->len++;
    return true;
}

static bool petta_program_collect_variables(
    Atom *root, PettaProgramVarSet *variables) {
    PettaProgramAtomStack stack = {0};
    if (!root || !variables ||
        !petta_program_reserve(
            (void **)&stack.items, &stack.cap, 1u,
            sizeof(*stack.items))) {
        return false;
    }
    stack.items[stack.len++] = root;
    bool ok = true;
    while (stack.len != 0u && ok) {
        Atom *atom = stack.items[--stack.len];
        if (!atom) {
            ok = false;
            break;
        }
        if (atom->kind == ATOM_VAR) {
            ok = petta_program_var_insert(
                variables, atom);
            continue;
        }
        if (atom->kind != ATOM_EXPR || !atom_has_vars(atom))
            continue;
        if (atom->expr.len != 0u && !atom->expr.elems) {
            ok = false;
            break;
        }
        if (atom->expr.len > SIZE_MAX - stack.len ||
            !petta_program_reserve(
                (void **)&stack.items, &stack.cap,
                stack.len + (size_t)atom->expr.len,
                sizeof(*stack.items))) {
            ok = false;
            break;
        }
        for (CettaExprIndex index = 0u;
             index < atom->expr.len; index++) {
            stack.items[stack.len++] = atom->expr.elems[index];
        }
    }
    free(stack.items);
    return ok;
}

static bool petta_program_variables_contained(
    const PettaProgramVarSet *contained,
    const PettaProgramVarSet *container) {
    if (!contained || !container)
        return false;
    for (size_t index = 0u; index < contained->len; index++) {
        size_t found = petta_program_var_lower_bound(
            container, contained->items[index]);
        if (found >= container->len ||
            !var_id_eq(container->items[found], contained->items[index])) {
            return false;
        }
    }
    return true;
}

/* Whether `right` holds a variable `left` lacks; both sets are sorted. */
static bool petta_program_variables_beyond(
    const PettaProgramVarSet *left, const PettaProgramVarSet *right) {
    size_t left_index = 0u;
    for (size_t right_index = 0u; right_index < right->len; right_index++) {
        while (left_index < left->len &&
               var_id_lt(left->items[left_index], right->items[right_index]))
            left_index++;
        if (left_index >= left->len ||
            !var_id_eq(left->items[left_index], right->items[right_index]))
            return true;
    }
    return false;
}

/* Whether an equation's body binds variables of its own. */
static bool petta_program_rhs_binds_variables(Atom *lhs, Atom *rhs) {
    if (!rhs || !atom_has_vars(rhs))
        return false;
    PettaProgramVarSet lhs_variables = {0};
    PettaProgramVarSet rhs_variables = {0};
    bool binds = !petta_program_collect_variables(lhs, &lhs_variables) ||
        !petta_program_collect_variables(rhs, &rhs_variables) ||
        petta_program_variables_beyond(&lhs_variables, &rhs_variables);
    free(lhs_variables.items);
    free(lhs_variables.variables);
    free(rhs_variables.items);
    free(rhs_variables.variables);
    return binds;
}

static bool petta_program_variable_union_count(
    const PettaProgramVarSet *left,
    const PettaProgramVarSet *right,
    uint32_t *count_out) {
    if (count_out)
        *count_out = 0u;
    if (!left || !right || !count_out)
        return false;
    size_t left_index = 0u;
    size_t right_index = 0u;
    uint64_t count = 0u;
    while (left_index < left->len || right_index < right->len) {
        if (right_index >= right->len ||
            (left_index < left->len &&
             var_id_lt(left->items[left_index], right->items[right_index]))) {
            left_index++;
        } else if (left_index >= left->len ||
                   var_id_lt(right->items[right_index], left->items[left_index])) {
            right_index++;
        } else {
            left_index++;
            right_index++;
        }
        if (++count > UINT32_MAX)
            return false;
    }
    *count_out = (uint32_t)count;
    return true;
}

static const PettaEquationTemplate *petta_program_compile_equation_template(
        PettaProgram *program, Atom *lhs, Atom *rhs,
        uint32_t variable_count) {
    if (!program || !lhs || !rhs)
        return NULL;
    CettaVarMap inventory = {0};
    Atom *compiled_lhs = cetta_compile_frame_syntax(&program->plans, lhs, &inventory);
    Atom *compiled_rhs = compiled_lhs
        ? cetta_compile_frame_syntax(&program->plans, rhs, &inventory) : NULL;
    if (!compiled_rhs || inventory.len != variable_count) {
        cetta_var_map_free(&inventory);
        return NULL;
    }
    PettaEquationTemplate *template = arena_alloc(&program->plans, sizeof(*template));
    Atom *equation_items[] = {
        atom_symbol(&program->plans, "="), compiled_lhs, compiled_rhs,
    };
    *template = (PettaEquationTemplate){
        .equation = atom_expr(&program->plans, equation_items, 3u),
        .lhs = compiled_lhs,
        .rhs = compiled_rhs,
        .variable_count = variable_count,
        .next_owned = program->equation_templates,
    };
    program->equation_templates = template;
    template->source_variables = variable_count ? arena_alloc(
        &program->plans, sizeof(*template->source_variables) * (size_t)variable_count) : NULL;
    VarId *slots = variable_count
        ? cetta_malloc(sizeof(*slots) * (size_t)variable_count) : NULL;
    for (uint32_t slot = 0u; slot < variable_count; slot++) {
        slots[slot] = var_id_from_base((uint64_t)slot + 1u);
        template->source_variables[slot] = inventory.items[slot].mapped_var;
    }
    template->frame_schema = bindings_frame_schema_new_presented(
        slots, template->source_variables, variable_count);
    free(slots);
    cetta_var_map_free(&inventory);
    if (!template->equation || !template->frame_schema)
        return NULL;
    CettaOpenPatternPlan *match_plan = cetta_open_pattern_plan_compile(
        &program->plans, compiled_lhs, template->frame_schema);
    if (match_plan)
        (void)cetta_open_pattern_plan_lower_linear(&program->plans, match_plan);
    template->lhs_match_plan = match_plan;
    return template;
}

typedef struct {
    Atom *atom;
    PettaPlanNode *plan;
} PettaEquationSlotWorkItem;

static bool petta_equation_template_find_variable_slot(
        const PettaEquationTemplate *template, VarId id,
        uint32_t *slot_out) {
    return template && bindings_frame_schema_find_slot(
        template->frame_schema, id, slot_out);
}

static bool petta_plan_assign_equation_variable_slots(
        Atom *root, const PettaPlanNode *root_plan,
        const PettaEquationTemplate *template) {
    if (!root || !root_plan || !template)
        return false;
    PettaEquationSlotWorkItem *work = NULL;
    size_t work_len = 0u;
    size_t work_cap = 0u;
    if (!petta_program_reserve(
            (void **)&work, &work_cap, 1u, sizeof(*work))) {
        return false;
    }
    work[work_len++] = (PettaEquationSlotWorkItem){
        .atom = root,
        .plan = (PettaPlanNode *)root_plan,
    };
    bool ok = true;
    while (work_len > 0u && ok) {
        PettaEquationSlotWorkItem item = work[--work_len];
        if (!item.atom || !item.plan) {
            ok = false;
            break;
        }
        if (item.atom->kind == ATOM_VAR) {
            uint32_t slot = 0u;
            ok = petta_equation_template_find_variable_slot(
                template, item.atom->var_id, &slot);
            if (ok) {
                item.plan->has_equation_variable_slot = true;
                item.plan->equation_variable_slot = slot;
            }
            continue;
        }
        if (item.atom->kind != ATOM_EXPR) {
            if (item.plan->child_count != 0u)
                ok = false;
            continue;
        }
        if (!atom_has_vars(item.atom))
            continue;
        if (item.plan->child_count != item.atom->expr.len ||
            (item.atom->expr.len != 0u &&
             (!item.atom->expr.elems || !item.plan->children)) ||
            (size_t)item.atom->expr.len > SIZE_MAX - work_len ||
            !petta_program_reserve(
                (void **)&work, &work_cap,
                work_len + (size_t)item.atom->expr.len,
                sizeof(*work))) {
            ok = false;
            break;
        }
        for (CettaExprIndex index = item.atom->expr.len;
             index > 0u; index--) {
            CettaExprIndex child = index - 1u;
            work[work_len++] = (PettaEquationSlotWorkItem){
                .atom = item.atom->expr.elems[child],
                .plan = (PettaPlanNode *)&item.plan->children[child],
            };
        }
    }
    free(work);
    return ok;
}

static void petta_equation_template_c0_free(
    PettaEquationTemplateC0 *template) {
    if (!template)
        return;
    cetta_gslt_ground_dense_term_program_free_v1(&template->lhs);
    cetta_gslt_ground_dense_term_program_free_v1(&template->rhs);
    free(template);
}

static PettaEquationTemplateC0 *petta_program_compile_equation_template_c0(
    PettaProgram *program, Atom *lhs, Atom *rhs,
    SymbolId root_symbol, uint32_t *static_variable_count_out,
    bool *open_template_admitted_out,
    const PettaEquationTemplate **equation_template_out) {
    if (static_variable_count_out)
        *static_variable_count_out = 0u;
    if (open_template_admitted_out)
        *open_template_admitted_out = false;
    if (equation_template_out)
        *equation_template_out = NULL;
    if (!program || !lhs || !rhs || root_symbol == SYMBOL_ID_NONE ||
        !static_variable_count_out || !open_template_admitted_out ||
        !equation_template_out)
        return NULL;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PETTA_EQUATION_TEMPLATE_C0_ADMISSION_ATTEMPT);
    PettaProgramVarSet lhs_variables = {0};
    PettaProgramVarSet rhs_variables = {0};
    bool variables_collected =
        petta_program_collect_variables(lhs, &lhs_variables) &&
        petta_program_collect_variables(rhs, &rhs_variables) &&
        petta_program_variable_union_count(
            &lhs_variables, &rhs_variables,
            static_variable_count_out);
    /* A list meets its counterpart by elements and rest, which the dense
     * template does not encode. */
    bool open_admitted =
        variables_collected &&
        !petta_semantics_contains_cons_constraint(lhs) &&
        !atom_structural_may_have_list(lhs);
    size_t union_variables =
        (size_t)*static_variable_count_out;
    VarId union_first_variable = var_id_from_base(1u);
    VarId union_last_variable = VAR_ID_NONE;
    if (open_admitted && union_variables != 0u) {
        bool lhs_nonempty = lhs_variables.len != 0u;
        bool rhs_nonempty = rhs_variables.len != 0u;
        union_first_variable = lhs_nonempty && rhs_nonempty
            ? (var_id_lt(lhs_variables.items[0], rhs_variables.items[0])
                   ? lhs_variables.items[0] : rhs_variables.items[0])
            : lhs_nonempty
                ? lhs_variables.items[0] : rhs_variables.items[0];
        VarId lhs_last = lhs_nonempty
            ? lhs_variables.items[lhs_variables.len - 1u] : VAR_ID_NONE;
        VarId rhs_last = rhs_nonempty
            ? rhs_variables.items[rhs_variables.len - 1u] : VAR_ID_NONE;
        union_last_variable = var_id_lt(rhs_last, lhs_last)
            ? lhs_last : rhs_last;
        uint64_t union_span =
            union_last_variable.base - union_first_variable.base + 1u;
        open_admitted =
            union_span <= PETTA_EQUATION_TEMPLATE_C0_MAX_VARIABLE_SPAN;
    }
    *open_template_admitted_out = open_admitted;
    if (variables_collected) {
        *equation_template_out = petta_program_compile_equation_template(
            program, lhs, rhs, *static_variable_count_out);
    }
    bool admitted =
        open_admitted &&
        petta_program_variables_contained(
            &rhs_variables, &lhs_variables) &&
        lhs_variables.len <= UINT32_MAX;
    VarId first_variable = var_id_from_base(1u);
    uint32_t variable_width = 0u;
    if (admitted && lhs_variables.len != 0u) {
        first_variable = lhs_variables.items[0];
        VarId last_variable =
            lhs_variables.items[lhs_variables.len - 1u];
        uint64_t span = last_variable.base - first_variable.base + 1u;
        admitted = span <= PETTA_EQUATION_TEMPLATE_C0_MAX_VARIABLE_SPAN;
        if (admitted)
            variable_width = (uint32_t)span;
    }
    PettaEquationTemplateC0 *template = admitted
        ? calloc(1u, sizeof(*template)) : NULL;
    if (template) {
        cetta_gslt_ground_dense_term_program_init_v1(
            &template->lhs);
        cetta_gslt_ground_dense_term_program_init_v1(
            &template->rhs);
        admitted =
            cetta_gslt_ground_dense_term_compile_v1(
                &template->lhs, lhs, first_variable,
                variable_width, NULL, 0u) &&
            cetta_gslt_ground_dense_term_compile_v1(
                &template->rhs, rhs, first_variable,
                variable_width, NULL, 0u);
    }
    free(lhs_variables.items);
    free(lhs_variables.variables);
    free(rhs_variables.items);
    free(rhs_variables.variables);
    if (!admitted || !template ||
        !petta_program_reserve(
            (void **)&program->equation_template_c0,
            &program->equation_template_c0_cap,
            program->equation_template_c0_len + 1u,
            sizeof(*program->equation_template_c0))) {
        petta_equation_template_c0_free(template);
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PETTA_EQUATION_TEMPLATE_C0_ARTIFACT_DECLINED);
        return NULL;
    }
    program->equation_template_c0[program->equation_template_c0_len++] = template;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PETTA_EQUATION_TEMPLATE_C0_ARTIFACT_BUILT);
    return template;
}

PettaEquationTemplateC0Status petta_equation_template_c0_apply(
    const PettaEquationTemplateC0 *template,
    CettaGsltGroundDenseWorkspaceV1 *workspace,
    Atom *closed_query, Arena *arena, Atom **result_out) {
    if (result_out)
        *result_out = NULL;
    if (!template || !workspace || !closed_query || !arena ||
        !result_out || atom_has_vars(closed_query)) {
        return PETTA_EQUATION_TEMPLATE_C0_NOT_APPLICABLE;
    }
    CettaGsltGroundDenseStatusV1 matched =
        cetta_gslt_ground_dense_term_match_v1(
            workspace, &template->lhs, closed_query, NULL);
    if (matched == CETTA_GSLT_GROUND_DENSE_RESOURCE_V1)
        return PETTA_EQUATION_TEMPLATE_C0_CAPACITY;
    if (matched == CETTA_GSLT_GROUND_DENSE_MISMATCH_V1) {
        cetta_gslt_ground_dense_workspace_discard_match_v1(workspace);
        return PETTA_EQUATION_TEMPLATE_C0_MISMATCH;
    }
    if (matched != CETTA_GSLT_GROUND_DENSE_OK_V1) {
        cetta_gslt_ground_dense_workspace_discard_match_v1(workspace);
        return PETTA_EQUATION_TEMPLATE_C0_NOT_APPLICABLE;
    }
    CettaSurvivorAllocationScope allocation_scope =
        cetta_survivor_allocation_scope_enter(
            CETTA_SURVIVOR_ALLOC_ROLE_EQUATION_RESULT_INSTANTIATION);
    CettaGsltGroundDenseStatusV1 instantiated =
        cetta_gslt_ground_dense_term_instantiate_v1(
            workspace, &template->rhs, arena, result_out, NULL);
    cetta_survivor_allocation_scope_leave(allocation_scope);
    cetta_gslt_ground_dense_workspace_discard_match_v1(workspace);
    if (instantiated == CETTA_GSLT_GROUND_DENSE_OK_V1)
        return PETTA_EQUATION_TEMPLATE_C0_MATCH;
    *result_out = NULL;
    return instantiated == CETTA_GSLT_GROUND_DENSE_RESOURCE_V1
        ? PETTA_EQUATION_TEMPLATE_C0_CAPACITY
        : PETTA_EQUATION_TEMPLATE_C0_NOT_APPLICABLE;
}

bool petta_equation_template_variable_inventory(
        const PettaEquationTemplate *template,
        const VarId **source_ids_out,
        Atom *const **source_variables_out,
        uint32_t *variable_count_out) {
    if (source_ids_out)
        *source_ids_out = NULL;
    if (source_variables_out)
        *source_variables_out = NULL;
    if (variable_count_out)
        *variable_count_out = 0u;
    if (!template || !source_ids_out || !source_variables_out ||
        !variable_count_out) {
        return false;
    }
    *source_ids_out = bindings_frame_schema_source_ids(template->frame_schema);
    *source_variables_out = template->source_variables;
    *variable_count_out = template->variable_count;
    return template->variable_count == 0u ||
        (template->frame_schema && template->source_variables);
}

Atom *petta_equation_template_syntax(const PettaEquationTemplate *template) {
    return template ? template->equation : NULL;
}

BindingsFrameSchema *petta_equation_template_frame_schema(
        const PettaEquationTemplate *template) {
    return template ? template->frame_schema : NULL;
}

const CettaOpenPatternPlan *petta_equation_template_lhs_match_plan(
        const PettaEquationTemplate *template) {
    return template ? template->lhs_match_plan : NULL;
}

static size_t petta_program_head_bucket_lower_bound(
    const PettaProgramSpace *space, SymbolId head) {
    size_t low = 0u;
    size_t high = space ? space->head_bucket_len : 0u;
    while (low < high) {
        size_t middle = low + (high - low) / 2u;
        if (space->head_buckets[middle].head < head)
            low = middle + 1u;
        else
            high = middle;
    }
    return low;
}

static void petta_program_head_plan_stamp_free(
    PettaProgramHeadPlanStamp *stamp) {
    if (!stamp)
        return;
    free(stamp->read_heads);
    free(stamp);
}

static void petta_program_space_clear_head_index(
    PettaProgramSpace *space) {
    if (!space)
        return;
    for (size_t index = 0u;
         index < space->head_bucket_len; index++) {
        free(space->head_buckets[index].record_indices);
        free(space->head_buckets[index].inner);
        cetta_u64_index_free(&space->head_buckets[index].inner_seen);
        petta_program_head_plan_stamp_free(
            space->head_buckets[index].plan_stamp);
    }
    free(space->head_buckets);
    space->head_buckets = NULL;
    space->head_bucket_len = 0u;
    space->head_bucket_cap = 0u;
}

static void petta_program_space_clear_candidate_snapshots(
    PettaProgramSpace *space) {
    if (!space)
        return;
    for (size_t index = 0u;
         index < space->snapshot_len; index++) {
        free(space->snapshots[index].head_stamp);
        petta_equation_storage_retire(space->snapshots[index].storage);
        petta_equation_storage_release(space->snapshots[index].storage);
    }
    free(space->snapshots);
    space->snapshots = NULL;
    space->snapshot_len = 0u;
    space->snapshot_cap = 0u;
}

static size_t petta_program_snapshot_lower_bound(
    const PettaProgramSpace *space, SymbolId head) {
    size_t low = 0u;
    size_t high = space ? space->snapshot_len : 0u;
    while (low < high) {
        size_t middle = low + (high - low) / 2u;
        if (space->snapshots[middle].head < head)
            low = middle + 1u;
        else
            high = middle;
    }
    return low;
}

static void petta_program_space_evict_candidate_snapshot(
    PettaProgramSpace *space, SymbolId head) {
    if (!space || space->snapshot_len == 0u)
        return;
    if (head == SYMBOL_ID_NONE) {
        petta_program_space_clear_candidate_snapshots(space);
        return;
    }
    size_t index = petta_program_snapshot_lower_bound(space, head);
    if (index >= space->snapshot_len || space->snapshots[index].head != head)
        return;
    free(space->snapshots[index].head_stamp);
    petta_equation_storage_retire(space->snapshots[index].storage);
    petta_equation_storage_release(space->snapshots[index].storage);
    memmove(space->snapshots + index, space->snapshots + index + 1u,
            sizeof(*space->snapshots) * (space->snapshot_len - index - 1u));
    space->snapshot_len--;
}

static PettaProgramCandidateSnapshotKey
petta_program_candidate_snapshot_key(const Space *space) {
    return (PettaProgramCandidateSnapshotKey){
        .equations = space_equation_token(space),
        .prefix_epoch = space_prefix_epoch(space),
    };
}

static bool petta_program_candidate_snapshot_key_matches_live_space(
        PettaProgramCandidateSnapshotKey key, const Space *space) {
    return space && key.prefix_epoch == space_prefix_epoch(space) &&
           space_equation_token_matches_live_space(
               key.equations, space);
}

static const PettaProgramCandidateSnapshot *
petta_program_space_find_candidate_snapshot(
    PettaProgramSpace *space, SymbolId head,
    const Space *live_space) {
    if (!space)
        return NULL;
    size_t index = petta_program_snapshot_lower_bound(
        space, head);
    if (index >= space->snapshot_len ||
        space->snapshots[index].head != head)
        return NULL;
    PettaProgramCandidateSnapshot *snap = &space->snapshots[index];
    if (petta_program_candidate_snapshot_key_matches_live_space(
            snap->key, live_space))
        return snap;
    if (live_space && snap->key.prefix_epoch == space_prefix_epoch(live_space) &&
        snap->head_stamp) {
        bool current;
        if (snap->via_alias) {
            PettaCandidateAliasStamp *stamp = snap->head_stamp;
            current = space_theory_head_set_clock_current(
                live_space, stamp->heads, stamp->clock.head_count, &stamp->clock);
        } else {
            current = space_theory_head_clock_current(live_space, snap->head_stamp);
        }
        if (current) {
            snap->key.equations = space_equation_token(live_space);
            return snap;
        }
    }
    return NULL;
}

static bool petta_program_space_store_candidate_snapshot_take(
    PettaProgramSpace *space, SymbolId head, SpaceReadToken source,
    PettaProgramCandidateSnapshotKey key,
    PettaEquationCandidate *candidates, size_t candidate_count, size_t candidate_capacity, bool via_alias) {
    if (!space || !source.space || head == SYMBOL_ID_NONE ||
        candidate_count > candidate_capacity ||
        candidate_capacity > SIZE_MAX / sizeof(*candidates)) {
        return false;
    }

    size_t index = petta_program_snapshot_lower_bound(
        space, head);
    uint8_t rebuilds = 0u;
    void *reused_stamp = NULL;
    if (index < space->snapshot_len &&
        space->snapshots[index].head == head) {
        rebuilds = space->snapshots[index].rebuilds;
        if (rebuilds < 2u)
            rebuilds++;
        if (space->snapshots[index].via_alias == via_alias)
            reused_stamp = space->snapshots[index].head_stamp;
        else
            free(space->snapshots[index].head_stamp);
        petta_equation_storage_retire(space->snapshots[index].storage);
        petta_equation_storage_release(space->snapshots[index].storage);
    } else {
        if (!petta_program_reserve(
                (void **)&space->snapshots,
                &space->snapshot_cap,
                space->snapshot_len + 1u,
                sizeof(*space->snapshots))) {
            return false;
        }
        memmove(
            space->snapshots + index + 1u,
            space->snapshots + index,
            sizeof(*space->snapshots) *
                (space->snapshot_len - index));
        space->snapshot_len++;
    }
    void *head_stamp = NULL;
    Space *live_space = (Space *)source.space;
    if (!live_space->overlay_base &&
        (rebuilds >= 1u || live_space->head_clocks != NULL)) {
        unsigned roles = SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_ALIAS;
        if (via_alias) {
            PettaCandidateAliasStamp captured = {0};
            uint32_t count = space_alias_symbol_head_dependencies(
                live_space, head, captured.heads, PETTA_CANDIDATE_ALIAS_STAMP_HEADS);
            if (count && space_theory_head_set_clock_capture(
                    live_space, captured.heads, count, roles, &captured.clock)) {
                head_stamp = reused_stamp ? reused_stamp : malloc(sizeof(captured));
                if (head_stamp) {
                    *(PettaCandidateAliasStamp *)head_stamp = captured;
                    reused_stamp = NULL;
                }
            }
        } else {
            SpaceHeadClockStamp captured = {0};
            if (space_theory_head_clock_capture(live_space, head, roles, &captured)) {
                head_stamp = reused_stamp ? reused_stamp : malloc(sizeof(captured));
                if (head_stamp) {
                    *(SpaceHeadClockStamp *)head_stamp = captured;
                    reused_stamp = NULL;
                }
            }
        }
    }
    free(reused_stamp);
    space->snapshots[index] = (PettaProgramCandidateSnapshot){
        .head = head,
        .source = source,
        .key = key,
        .head_stamp = head_stamp,
        .rebuilds = rebuilds,
        .via_alias = via_alias,
        .candidates = candidates,
        .len = candidate_count,
        .storage = petta_equation_storage_take(candidates, candidate_count, candidate_capacity),
    };
    return true;
}

static void petta_program_bucket_changed(PettaProgramHeadBucket *bucket) {
    bucket->changes |= bucket->used;
    bucket->used = false;
    bucket->single_calls = 0u;
    bucket->open_calls = 0u;
    bucket->overlap_known = false;
}

static bool petta_program_space_head_index_append(
    PettaProgramSpace *space, SymbolId head,
    size_t record_index) {
    if (!space)
        return false;
    size_t bucket_index = petta_program_head_bucket_lower_bound(
        space, head);
    if (bucket_index == space->head_bucket_len ||
        space->head_buckets[bucket_index].head != head) {
        if (!petta_program_reserve(
                (void **)&space->head_buckets,
                &space->head_bucket_cap,
                space->head_bucket_len + 1u,
                sizeof(*space->head_buckets))) {
            return false;
        }
        memmove(
            space->head_buckets + bucket_index + 1u,
            space->head_buckets + bucket_index,
            sizeof(*space->head_buckets) *
                (space->head_bucket_len - bucket_index));
        space->head_buckets[bucket_index] =
            (PettaProgramHeadBucket){
                .head = head,
            };
        space->head_bucket_len++;
    }
    PettaProgramHeadBucket *bucket =
        &space->head_buckets[bucket_index];
    if (!petta_program_reserve(
            (void **)&bucket->record_indices, &bucket->cap,
            bucket->len + 1u,
            sizeof(*bucket->record_indices))) {
        return false;
    }
    bucket->record_indices[bucket->len++] = record_index;
    petta_program_bucket_changed(bucket);
    return true;
}

static bool petta_program_space_rebuild_head_index(
    PettaProgramSpace *space) {
    if (!space)
        return false;
    petta_program_space_clear_head_index(space);
    for (size_t index = 0u; index < space->equation_len; index++) {
        if (!petta_program_space_head_index_append(
                space, space->equations[index].head, index)) {
            petta_program_space_clear_head_index(space);
            space->head_index_dirty = true;
            return false;
        }
    }
    space->head_index_dirty = false;
    return true;
}

static const PettaProgramHeadBucket *
petta_program_space_find_head_bucket(
    const PettaProgramSpace *space, SymbolId head) {
    if (!space || space->head_index_dirty)
        return NULL;
    size_t index = petta_program_head_bucket_lower_bound(
        space, head);
    return index < space->head_bucket_len &&
           space->head_buckets[index].head == head
        ? &space->head_buckets[index]
        : NULL;
}

static size_t petta_callability_named_lower_bound(
    const PettaCallabilityDomain *domain, SymbolId head) {
    size_t low = 0u;
    size_t high = domain ? domain->named_len : 0u;
    while (low < high) {
        size_t middle = low + (high - low) / 2u;
        if (domain->named_heads[middle] < head)
            low = middle + 1u;
        else
            high = middle;
    }
    return low;
}

static bool petta_callability_contains_named(
    const PettaCallabilityDomain *domain, SymbolId head) {
    if (!domain || head == SYMBOL_ID_NONE)
        return false;
    size_t index = petta_callability_named_lower_bound(
        domain, head);
    return index < domain->named_len &&
           domain->named_heads[index] == head;
}

static bool petta_callability_admits(
    const PettaCallabilityDomain *domain, SymbolId head) {
    return domain && head != SYMBOL_ID_NONE &&
        (domain->admits_any_head ||
         petta_callability_contains_named(domain, head));
}

static bool petta_callability_insert_named(
    PettaCallabilityDomain *domain, SymbolId head) {
    if (!domain || head == SYMBOL_ID_NONE)
        return false;
    size_t index = petta_callability_named_lower_bound(
        domain, head);
    if (index < domain->named_len &&
        domain->named_heads[index] == head) {
        return true;
    }
    if (!petta_program_reserve(
            (void **)&domain->named_heads,
            &domain->named_cap, domain->named_len + 1u,
            sizeof(*domain->named_heads))) {
        return false;
    }
    memmove(
        domain->named_heads + index + 1u,
        domain->named_heads + index,
        sizeof(*domain->named_heads) *
            (domain->named_len - index));
    domain->named_heads[index] = head;
    domain->named_len++;
    return true;
}

static bool petta_rule_syntax_view(
    Atom *atom, unsigned admitted_forms, bool include_graded,
    Atom **lhs, Atom **rhs, SymbolId *head) {
    if (lhs)
        *lhs = NULL;
    if (rhs)
        *rhs = NULL;
    if (head)
        *head = SYMBOL_ID_NONE;
    CettaRuleDescriptor rule;
    Atom *left = NULL;
    if (!cetta_rule_view(atom, admitted_forms, &rule) &&
        !(include_graded && (admitted_forms & CETTA_RULE_SYNTAX_ORDINARY) &&
          space_equation_view(atom, true, &left, NULL, NULL) &&
          (!(admitted_forms & CETTA_RULE_SYNTAX_NAMED_HEAD) ||
           cetta_rule_head_is_named(left))))
        return false;
    left = atom->expr.elems[1];
    if (!left || left->kind != ATOM_EXPR ||
        left->expr.len == 0u) {
        return false;
    }
    if (lhs)
        *lhs = left;
    if (rhs)
        *rhs = atom->expr.elems[2];
    if (head && left->expr.elems[0]->kind == ATOM_SYMBOL)
        *head = atom_symbol_current_id(left->expr.elems[0]);
    return true;
}

static bool petta_equation_view(
    Atom *atom, Atom **lhs, Atom **rhs, SymbolId *head) {
    return petta_rule_syntax_view(atom, CETTA_RULE_SYNTAX_ORDINARY, true, lhs, rhs, head);
}

static unsigned petta_program_rule_forms(const PettaProgram *program) {
    return program ? program->admitted_rule_forms : CETTA_RULE_SYNTAX_ORDINARY;
}

static bool petta_program_equation_view(const PettaProgram *program,
    Atom *atom, Atom **lhs, Atom **rhs, SymbolId *head) {
    return petta_rule_syntax_view(atom, petta_program_rule_forms(program),
        program && program->graded_equations, lhs, rhs, head);
}

bool petta_program_admits_equation(const PettaProgram *program, Atom *atom) {
    PETTA_PROGRAM_SECTION(program);
    return petta_program_equation_view(program, atom, NULL, NULL, NULL);
}

/* Only a variable in function position can unify with every named head.
 * Structured and grounded heads retain their outer constructor and therefore
 * cannot serve as universal callability evidence. */
static bool petta_equation_lhs_admits_any_named_head(
        const Atom *lhs) {
    return lhs && lhs->kind == ATOM_EXPR && lhs->expr.len > 0u &&
           lhs->expr.elems[0] &&
           lhs->expr.elems[0]->kind == ATOM_VAR;
}

static PettaEquationActivationLayout petta_equation_activation_layout(
    Atom *equation, uint32_t static_variable_count) {
    PettaEquationActivationLayout layout = {0};
    if (petta_rule_syntax_view(equation,
            CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_DIRECTIONAL, true,
            &layout.lhs, &layout.rhs, NULL)) {
        layout.binding = atom_is_symbol_id(equation->expr.elems[0], g_builtin_syms.equals_percent)
            ? CETTA_RULE_BIND_HEAD : CETTA_RULE_BIND_UNIFY;
        layout.static_variable_count = static_variable_count;
        layout.lhs_contains_cons_constraint_valid = true;
        layout.lhs_contains_cons_constraint =
            petta_semantics_contains_cons_constraint(layout.lhs);
    }
    return layout;
}

bool petta_program_is_equation(Atom *atom) {
    return space_equation_view(atom, false, NULL, NULL, NULL) &&
           petta_equation_view(atom, NULL, NULL, NULL);
}

void petta_program_enable_graded_equations(PettaProgram *program) {
    PETTA_PROGRAM_SECTION(program);
    if (program) program->graded_equations = true;
}

bool petta_program_interprets_graded_equations(const PettaProgram *program) {
    return program && program->graded_equations;
}

static bool petta_program_type_declaration_view(
        Atom *atom, Atom **subject, Atom **type) {
    if (!atom || atom->kind != ATOM_EXPR ||
        atom->expr.len != 3u ||
        !atom_is_symbol_id(
            atom->expr.elems[0], g_builtin_syms.colon) ||
        atom->expr.elems[1]->kind != ATOM_SYMBOL) {
        return false;
    }
    if (subject)
        *subject = atom->expr.elems[1];
    if (type)
        *type = atom->expr.elems[2];
    return true;
}

bool petta_program_form_id_may_affect_metadata(const TermUniverse *universe,
                                               AtomId id) {
    if (!universe || tu_kind(universe, id) != ATOM_EXPR)
        return false;
    CettaExprLen arity = tu_arity(universe, id);
    /* Graded equations have a coefficient and possibly an admission field.
     * They establish callability in the same declaration block as their
     * ordinary callers. Use the common syntax view for these longer forms. */
    if (arity == 4u || arity == 5u)
        return space_graded_equation_id(universe, id);
    if (arity != 3u)
        return false;
    SpaceTheoryAtomKind kind = space_theory_classify_head_arity(
        tu_head_sym(universe, id), tu_arity(universe, id));
    return space_theory_atom_kind_is_definition(kind) ||
           kind == SPACE_THEORY_ATOM_TYPE_ASSIGNMENT;
}

bool petta_program_atom_affects_metadata(Atom *atom) {
    return petta_rule_syntax_view(atom,
               CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_DIRECTIONAL, true,
               NULL, NULL, NULL) ||
           petta_program_type_declaration_view(atom, NULL, NULL);
}

static PettaProgramSpace *petta_program_find_space(
    PettaProgram *program, const Space *space);
static PettaProgramSpace *petta_program_ensure_space(
    PettaProgram *program, Space *space);
static bool petta_program_space_pending(
        const PettaProgramSpace *entry, SymbolId head);
static bool petta_program_space_declare_pending(PettaProgramSpace *entry,
    SymbolId head, uint64_t generation, uint64_t *pending_generation);
static void petta_program_space_settle_pending(PettaProgramSpace *entry, SymbolId head);
static void petta_program_space_retract_pending(PettaProgramSpace *entry,
    SymbolId head, uint64_t generation);

static size_t *petta_source_count(PettaSourceCounts *counts, uint64_t key, bool create) {
    uint32_t slot;
    if (cetta_u64_index_find(&counts->slots, key, &slot))
        return &counts->refs[slot];
    if (!create || counts->len >= UINT32_MAX ||
        !petta_program_reserve((void **)&counts->refs, &counts->cap, counts->len + 1u,
                               sizeof(*counts->refs)) ||
        cetta_u64_index_insert(&counts->slots, key, (uint32_t)counts->len) !=
            CETTA_GSLT_U32_INDEX_INSERTED_V1)
        return NULL;
    counts->refs[counts->len] = 0u;
    return &counts->refs[counts->len++];
}

static void petta_source_counts_free(PettaSourceCounts *counts) {
    cetta_u64_index_free(&counts->slots);
    free(counts->refs);
    *counts = (PettaSourceCounts){0};
}

/* One row per declared width. Keep its references together so cancelling
 * a failed import cannot erase a sibling declaration of the same width. */
static size_t *signature_count(PettaSignatures *signatures, uint64_t key, bool create) {
    SymbolId head = (SymbolId)key;
    if (!(key >> 32)) return NULL;
    CettaExprLen arity = (key >> 32) - 1u;
    uint32_t first;
    bool found = cetta_gslt_u32_index_find_v1(&signatures->heads, head, &first);
    if (found) {
        for (uint32_t i = first; i != UINT32_MAX; i = signatures->rows[i].next)
            if (signatures->rows[i].arity == arity)
                return &signatures->rows[i].refs;
    }
    if (!create || signatures->len >= UINT32_MAX || !petta_program_reserve(
            (void **)&signatures->rows, &signatures->cap,
            signatures->len + 1u, sizeof(*signatures->rows)))
        return NULL;
    uint32_t i = (uint32_t)signatures->len;
    if (!found && cetta_gslt_u32_index_insert_unique_v1(
            &signatures->heads, head, i) != CETTA_GSLT_U32_INDEX_INSERTED_V1)
        return NULL;
    signatures->rows[i] = (PettaSourceSignature){
        .arity = arity, .next = found ? signatures->rows[first].next : UINT32_MAX};
    if (found) signatures->rows[first].next = i;
    ++signatures->len;
    return &signatures->rows[i].refs;
}

bool petta_program_predeclare_equation(
    PettaProgram *program, Space *space, Atom *atom) {
    return petta_program_announce_equation(program, space, atom, NULL);
}

bool petta_program_announce_equation(PettaProgram *program, Space *space,
                                     Atom *atom, PettaSourceAnnouncements **file) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    if (!program || !space || !atom)
        return false;
    Atom *lhs = NULL;
    SymbolId head = SYMBOL_ID_NONE;
    if (!petta_program_equation_view(program, atom, &lhs, NULL, &head))
        return false;
    if (head == SYMBOL_ID_NONE && !petta_equation_lhs_admits_any_named_head(lhs))
        return true;
    if (file) {
        if (!*file || (*file)->names_only) {
            PettaSourceAnnouncements *batch = calloc(1u, sizeof(*batch));
            if (!batch)
                return false;
            batch->next = *file;
            *file = batch;
        }
        if (!*file || !petta_program_reserve((void **)&(*file)->items, &(*file)->cap,
                                             (*file)->len + 1u, sizeof(*(*file)->items)))
            return false;
    }
    /* Reserve the file's cancellation record and both counters before
     * publishing anything. The zero head counts variable-headed rules. */
    size_t *names = petta_source_count(&program->predeclared_heads, head, true);
    if (!names || *names == SIZE_MAX)
        return false;
    PettaSourceAnnouncement added = {.signature = head};
    if (head == SYMBOL_ID_NONE) {
        program->predeclared_callability.admits_any_head = true;
    } else {
        PettaProgramSpace *entry = petta_program_ensure_space(program, space);
        if (!entry)
            return false;
        size_t *arity = NULL;
        if (lhs->expr.len <= UINT32_MAX) {
            added.signature |= (uint64_t)lhs->expr.len << 32;
            arity = signature_count(&entry->signatures, added.signature, true);
            if (!arity || *arity == SIZE_MAX)
                return false;
        }
        if (!petta_program_space_declare_pending(entry, head, program->predeclared_generation,
                                                 &added.pending_generation))
            return false;
        if (!petta_callability_insert_named(&program->predeclared_callability, head)) {
            petta_program_space_retract_pending(entry, head, added.pending_generation);
            return false;
        }
        if (arity)
            ++*arity;
    }
    ++*names;
    if (file)
        (*file)->items[(*file)->len++] = added;
    program->predeclared_generation++;
    space_global_mutation_epoch_advance();
    return true;
}

/* Transfer the ledger with the committed copy. This needs no allocation,
 * and another transaction can still roll the whole group back. */
void petta_program_join_announcements(PettaProgram *program, PettaSourceAnnouncements **outer,
                                      PettaSourceAnnouncements **inner, bool catalog_moved) {
    if (!*inner)
        return;
    PETTA_PROGRAM_SECTION(program);
    PettaSourceAnnouncements *last = *inner;
    for (;;) {
        if (!catalog_moved)
            last->names_only = true;
        if (!last->next)
            break;
        last = last->next;
    }
    last->next = *outer;
    *outer = *inner;
    *inner = NULL;
}

static void petta_program_finish_announcement_batch(PettaProgram *program, Space *space,
                                                    PettaSourceAnnouncements *file, bool keeps) {
    if (!keeps && file->len) {
        CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
        PETTA_PROGRAM_SECTION(program);
        PettaProgramSpace *entry = petta_program_find_space(program, space);
        PettaCallabilityDomain *domain = &program->predeclared_callability;
        for (size_t i = 0u; i < file->len; ++i) {
            PettaSourceAnnouncement added = file->items[i];
            SymbolId head = (SymbolId)added.signature;
            if (entry && !file->names_only && head != SYMBOL_ID_NONE) {
                size_t *arity = signature_count(&entry->signatures, added.signature, false);
                if (arity && *arity)
                    --*arity;
                petta_program_space_retract_pending(entry, head, added.pending_generation);
            }
            size_t *names = petta_source_count(&program->predeclared_heads, head, false);
            if (!names || !*names || --*names)
                continue;
            if (head == SYMBOL_ID_NONE) {
                domain->admits_any_head = false;
            } else {
                size_t at = petta_callability_named_lower_bound(domain, head);
                if (at < domain->named_len && domain->named_heads[at] == head) {
                    --domain->named_len;
                    memmove(domain->named_heads + at, domain->named_heads + at + 1u,
                            (domain->named_len - at) * sizeof(*domain->named_heads));
                }
            }
        }
        program->predeclared_generation++;
        space_global_mutation_epoch_advance();
    }
    free(file->items);
    free(file);
}

void petta_program_finish_announcements(PettaProgram *program, Space *space,
                                        PettaSourceAnnouncements *file, bool keeps) {
    while (file) {
        PettaSourceAnnouncements *next = file->next;
        petta_program_finish_announcement_batch(program, space, file, keeps);
        file = next;
    }
}

static PeTTaNamedArity source_arities(
        PettaProgram *program, Space *space, SymbolId head, CettaExprLen supplied,
        bool check_live) {
    PeTTaNamedArity result = {0};
    if (!program || !space || head == SYMBOL_ID_NONE)
        return result;
    CETTA_SCOPED_SPACE_DEFINITIONS(signature_space, space);
    PETTA_PROGRAM_SECTION(program);
    PettaProgramSpace *entry = petta_program_find_space(program, space_theory_source(space));
    uint32_t i;
    if (entry && cetta_gslt_u32_index_find_v1(&entry->signatures.heads, head, &i)) {
        /* A new definition with no width in common with the document
         * replaces its interface (P-DEF-4). The old unary signature must
         * not stop a partial call of its binary replacement. With no
         * equation yet, or with a live overload, keep the document's
         * signatures for the widths waiting for a body. */
        bool applicable = !check_live;
        for (; i != UINT32_MAX; i = entry->signatures.rows[i].next) {
            if (!entry->signatures.rows[i].refs) continue;
            result.known = true;
            CettaExprLen arity = entry->signatures.rows[i].arity;
            if (!applicable) {
                CettaExprLen minimum, maximum;
                bool exact;
                if (!space_rule_head_arity_bounds(
                        space, head, &minimum, &maximum, &exact, arity,
                        petta_program_rule_forms(program))) {
                    if (!petta_program_space_pending(entry, head))
                        return (PeTTaNamedArity){0};
                    applicable = true;
                } else {
                    applicable = exact;
                }
            }
            result.exact |= arity == supplied;
            result.larger |= arity > supplied;
            result.smaller |= arity < supplied;
        }
        if (!applicable)
            return (PeTTaNamedArity){0};
    }
    return result;
}

PeTTaNamedArity petta_program_source_arities(
        PettaProgram *program, Space *space, SymbolId head, CettaExprLen supplied) {
    return source_arities(program, space, head, supplied, true);
}

bool petta_program_source_arity(PettaProgram *program, Space *space, SymbolId head,
                                CettaExprLen arity) {
    if (!program || !space || !head || arity >= UINT32_MAX)
        return false;
    PETTA_PROGRAM_SECTION(program);
    PettaProgramSpace *entry = petta_program_find_space(program, space);
    size_t *count = entry ? signature_count(&entry->signatures,
        ((uint64_t)(arity + 1) << 32) | head, false) : NULL;
    return count && *count;
}

bool petta_program_function_registered(
    PettaProgram *program, Space *space, SymbolId head) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    space = space_theory_source(space);
    if (!program || !space || head == SYMBOL_ID_NONE ||
        !petta_program_synchronize_space(program, space))
        return false;
    PettaProgramSpace *entry = petta_program_find_space(program, space);
    if (!entry)
        return false;
    if (petta_program_space_pending(entry, head))
        return true;
    if (!entry->head_index_dirty ||
        petta_program_space_rebuild_head_index(entry)) {
        const PettaProgramHeadBucket *bucket =
            petta_program_space_find_head_bucket(entry, head);
        if (bucket && bucket->len > 0u)
            return true;
    } else {
        for (size_t index = 0u; index < entry->equation_len; index++) {
            if (entry->equations[index].head == head)
                return true;
        }
    }
    if (space_has_dependencies(space)) {
        return space_rules_may_match_known_head(
            space, head, petta_program_rule_forms(program));
    }
    return false;
}

bool petta_program_visit_function_heads(
    PettaProgram *program, Space *space,
    bool (*visit)(void *context, SymbolId head), void *context) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    space = space_theory_source(space);
    if (!program || !space || !visit ||
        !petta_program_synchronize_space(program, space))
        return false;
    PettaProgramSpace *entry = petta_program_find_space(program, space);
    if (!entry)
        return true;
    for (size_t index = 0u; index < entry->pending_head_len; index++)
        if (!visit(context, entry->pending_heads[index].head))
            return false;
    for (size_t index = 0u; index < entry->equation_len; index++) {
        SymbolId head = entry->equations[index].head;
        if (head != SYMBOL_ID_NONE && !visit(context, head))
            return false;
    }
    return true;
}

bool petta_program_head_declared(
    const PettaProgram *program, SymbolId head) {
    PETTA_PROGRAM_SECTION(program);
    if (!program || head == SYMBOL_ID_NONE)
        return false;
    if (petta_callability_contains_named(
            &program->predeclared_callability, head)) {
        return true;
    }
    for (size_t space_index = 0u;
         space_index < program->space_len; space_index++) {
        const PettaProgramSpace *space =
            &program->spaces[space_index];
        if (!space->space ||
            space->instance_id !=
                space_instance_id(space->space)) {
            continue;
        }
        for (size_t equation_index = 0u;
             equation_index < space->equation_len; equation_index++) {
            if (space->equations[equation_index].head == head)
                return true;
        }
    }
    return false;
}

/* Machine-named heads and extended PeTTa's `data`, interned once per symbol
 * table instance so classification compares identifiers instead of
 * spellings. */
typedef struct {
    const SymbolTable *table;
    uint64_t table_instance_id;
    SymbolId member;
    SymbolId last;
    SymbolId reverse;
    SymbolId empty;
    SymbolId min;
    SymbolId max;
    SymbolId transaction;
    SymbolId with_mutex;
    SymbolId data;
} PettaIntrinsicNameIds;

static _Thread_local PettaIntrinsicNameIds g_petta_intrinsic_name_ids;

static const PettaIntrinsicNameIds *petta_intrinsic_name_ids(void) {
    PettaIntrinsicNameIds *ids = &g_petta_intrinsic_name_ids;
    uint64_t table_instance_id = symbol_table_instance_id(g_symbols);
    if (ids->table == g_symbols && g_symbols &&
        ids->table_instance_id == table_instance_id) {
        return ids;
    }
    *ids = (PettaIntrinsicNameIds){
        .table = g_symbols,
        .table_instance_id = table_instance_id,
        .member = SYMBOL_ID_NONE,
        .last = SYMBOL_ID_NONE,
        .reverse = SYMBOL_ID_NONE,
        .empty = SYMBOL_ID_NONE,
        .min = SYMBOL_ID_NONE,
        .max = SYMBOL_ID_NONE,
        .transaction = SYMBOL_ID_NONE,
        .with_mutex = SYMBOL_ID_NONE,
        .data = SYMBOL_ID_NONE,
    };
    if (!g_symbols)
        return ids;
    ids->member = symbol_intern_cstr(g_symbols, "member");
    ids->last = symbol_intern_cstr(g_symbols, "last");
    ids->reverse = symbol_intern_cstr(g_symbols, "reverse");
    ids->empty = symbol_intern_cstr(g_symbols, "empty");
    ids->min = symbol_intern_cstr(g_symbols, "min");
    ids->max = symbol_intern_cstr(g_symbols, "max");
    ids->transaction = symbol_intern_cstr(g_symbols, "transaction");
    ids->with_mutex = symbol_intern_cstr(g_symbols, "with_mutex");
    ids->data = symbol_intern_cstr(g_symbols, "data");
    return ids;
}

/* Builtin names CeTTa interns for its own bookkeeping that name no PeTTa
 * operation: metatype and truth names, search-policy and profile names, ABT
 * tags, the list and handle tags, and the query algebra's connectives.  The
 * reference registers none of them as a function, and PeTTa gives none of
 * them a meaning in an equation body or head, so an expression they head is
 * data, as any unregistered head is.  `,` and `|` are connectives only inside
 * a `match` query or space argument, where `match` interprets them.  `&self`
 * names a space, an atom in the reference; as an operation the host would
 * read it as the space object itself.  `add-reduct` is HE's: PeTTa defines it
 * only by lib_he's equation, which makes it callable once imported, so
 * without that library it heads data.  `return` is read where it ends the
 * body of a `function` (petta_plan_body_part), and heads data elsewhere;
 * Prime has it as an operation.  A name left off this list stays an
 * operation where the session offers it, so the host evaluates the
 * expression it heads; a name whose builtin policy the session's profile
 * does not offer is an unknown name there (petta_program_extension_offered). */
static bool petta_program_builtin_names_data(SymbolId head) {
    if (head == g_builtin_syms.return_text)
        return !eval_current_language_id ||
            eval_current_language_id() == CETTA_LANGUAGE_PETTA;
    return head == g_builtin_syms.self ||
           head == g_builtin_syms.add_reduct ||
           head == g_builtin_syms.llist_cons ||
           head == g_builtin_syms.llist_nil ||
           head == g_builtin_syms.empty ||
           head == g_builtin_syms.not_reducible ||
           head == g_builtin_syms.error ||
           head == g_builtin_syms.list_type ||
           head == g_builtin_syms.atom ||
           head == g_builtin_syms.prime_proc ||
           head == g_builtin_syms.symbol ||
           head == g_builtin_syms.variable ||
           head == g_builtin_syms.expression ||
           head == g_builtin_syms.grounded ||
           head == g_builtin_syms.grounded_placeholder ||
           head == g_builtin_syms.undefined_type ||
           head == g_builtin_syms.true_text ||
           head == g_builtin_syms.false_text ||
           head == g_builtin_syms.bindings ||
           head == g_builtin_syms.comma ||
           head == g_builtin_syms.pipe ||
           head == g_builtin_syms.search_policy ||
           head == g_builtin_syms.order ||
           head == g_builtin_syms.native ||
           head == g_builtin_syms.mork_text ||
           head == g_builtin_syms.lex ||
           head == g_builtin_syms.shortlex ||
           head == g_builtin_syms.recursive_dependent_proof ||
           head == g_builtin_syms.atp_guided_inhabitation ||
           head == g_builtin_syms.atp_saturation ||
           head == g_builtin_syms.solver_oracle ||
           head == g_builtin_syms.auto_text ||
           head == g_builtin_syms.interpreter ||
           head == g_builtin_syms.bare_minimal ||
           head == g_builtin_syms.max_stack_depth ||
           head == g_builtin_syms.type_scheme ||
           head == g_builtin_syms.chaining_rule ||
           head == g_builtin_syms.type_level_function ||
           head == g_builtin_syms.prime_package ||
           head == g_builtin_syms.nik_colon_check ||
           head == g_builtin_syms.abt_chain_v1 ||
           head == g_builtin_syms.abt_pattern_var_v1 ||
           head == g_builtin_syms.abt_let_scope_v1 ||
           head == g_builtin_syms.abt_let_v1 ||
           head == g_builtin_syms.module_parse_failed ||
           head == g_builtin_syms.native_handle;
}

/* Whether HEAD, if a name with a builtin policy, is offered by the session:
 * which builtins have a policy is read once a symbol.  Plain PeTTa defines
 * none of the names its profile is not offered (the reference registers no
 * `unify`, `capture` or `reify`), so such a name heads data wherever it
 * occurs, at a directive's root as nested (P-APP-1). */
static _Atomic uint8_t *g_petta_extension_kind;
static SymbolId g_petta_extension_limit;

static __attribute__((noinline)) bool petta_program_extension_offered_read(
    SymbolId head);

/* 0: not read yet; 1: no builtin policy; 2: a builtin policy. */
static inline bool petta_program_extension_offered(SymbolId head) {
    _Atomic uint8_t *kinds = atomic_load_explicit(
        (_Atomic(_Atomic uint8_t *) *)&g_petta_extension_kind,
        memory_order_relaxed);
    if (kinds && head < g_petta_extension_limit &&
        atomic_load_explicit(&kinds[head], memory_order_relaxed) == 1u)
        return true;
    return petta_program_extension_offered_read(head);
}

static __attribute__((noinline)) bool petta_program_extension_offered_read(
    SymbolId head) {
    if (!symbol_id_is_builtin(head) || !eval_builtin_symbol_has_policy ||
        !eval_current_builtin_symbol_allowed)
        return true;
    _Atomic uint8_t *kinds = atomic_load_explicit(
        (_Atomic(_Atomic uint8_t *) *)&g_petta_extension_kind,
        memory_order_acquire);
    if (!kinds) {
        SymbolId limit = g_builtin_syms.native_handle;
        if (g_builtin_syms.empty_form > limit)
            limit = g_builtin_syms.empty_form;
        if (g_builtin_syms.work_exists > limit)
            limit = g_builtin_syms.work_exists;
        if (g_builtin_syms.eq_match > limit)
            limit = g_builtin_syms.eq_match;
        limit++;
        _Atomic uint8_t *made = calloc(limit, sizeof(*made));
        if (!made)
            return eval_current_builtin_symbol_allowed(head);
        _Atomic uint8_t *expected = NULL;
        g_petta_extension_limit = limit;
        if (!atomic_compare_exchange_strong(
                (_Atomic(_Atomic uint8_t *) *)&g_petta_extension_kind,
                &expected, made)) {
            free(made);
            made = expected;
        }
        kinds = made;
    }
    if (head >= g_petta_extension_limit)
        return true;
    uint8_t kind = atomic_load_explicit(&kinds[head], memory_order_relaxed);
    if (kind == 0u) {
        kind = eval_builtin_symbol_has_policy(head) ? 2u : 1u;
        atomic_store_explicit(&kinds[head], kind, memory_order_relaxed);
    }
    return kind == 1u || eval_current_builtin_symbol_allowed(head);
}

bool petta_program_language_has_word(SymbolId head) {
    if (!eval_current_language_id)
        return true;
    CettaLanguageId language = eval_current_language_id();
    return language == CETTA_LANGUAGE_PETTA ||
        symbol_id_is_builtin_for(head, language);
}

PeTTaNamedArity petta_program_prelude_named_arity(SymbolId head,
                                                  CettaExprLen supplied) {
    uint16_t registered = 0u;
    return head != g_builtin_syms.let && head != g_builtin_syms.let_star &&
            petta_semantics_registered_builtin_arities(head, &registered) &&
            petta_program_language_has_word(head)
        ? petta_semantics_registered_named_arity(registered, supplied)
        : (PeTTaNamedArity){0};
}

bool petta_program_head_is_intrinsic(SymbolId head) {
    /* A registered pattern spelling becomes an operation only in its admitted
     * module/profile. Otherwise its call and operands retain ordinary PeTTa
     * interpretation, including named-space symbols. */
    if (grounded_op_is_pattern(head))
        return eval_current_pattern_head &&
               eval_current_pattern_head(head) != SYMBOL_ID_NONE;
    const PettaIntrinsicNameIds *ids =
        head == SYMBOL_ID_NONE ? NULL : petta_intrinsic_name_ids();
    bool machine_named =
        ids && ids->table && petta_program_language_has_word(head) &&
        (head == ids->member ||
         head == ids->last ||
         head == ids->reverse ||
         head == ids->empty ||
         head == ids->min ||
         head == ids->max ||
         head == ids->transaction ||
         head == ids->with_mutex ||
         head == g_builtin_syms.petta_decons ||
         head == g_builtin_syms.petta_implies ||
         petta_semantics_is_sort(head) ||
         petta_semantics_is_atom_concat(head) ||
         petta_semantics_is_atom_chars(head) ||
         petta_semantics_is_copy_term(head) ||
         petta_semantics_is_term_hash(head) ||
         petta_semantics_is_mm2_exec(head));
    /* `data` is extended PeTTa's tuple constructor; elsewhere it is data. */
    bool extended_named =
        ids && ids->table &&
        cetta_petta_profile_admits_data_and_as_patterns() &&
        head == ids->data;
    PeTTaForm form = petta_semantics_form(head);
    bool intrinsic_form =
        form != PETTA_FORM_NONE &&
        form != PETTA_FORM_PROCESS_METTA_STRING &&
        form != PETTA_FORM_TABLED &&
        form != PETTA_FORM_TABLED_LATTICE;
    return head != SYMBOL_ID_NONE &&
           (intrinsic_form ||
            /* Builtin data names are not PeTTa operations.  User
             * definitions still establish callability through ordinary
             * resolution. */
            (symbol_id_is_builtin_for(head, eval_current_language_id ? eval_current_language_id() : CETTA_LANGUAGE_HE) &&
             !petta_program_builtin_names_data(head)) ||
            is_grounded_op(head) ||
            (grounded_op_is_pattern(head) && eval_current_pattern_control_arity &&
             eval_current_pattern_control_arity(head)) ||
            machine_named ||
            extended_named);
}

bool petta_program_head_applies_at_any_arity(SymbolId head) {
    return (petta_program_head_is_intrinsic(head) ||
            (petta_semantics_registered_builtin(head) &&
             petta_program_language_has_word(head))) &&
        petta_program_extension_offered(head);
}

bool petta_program_pattern_keeps_form(SymbolId head) {
    return petta_semantics_runtime_head(head) == PETTA_RUNTIME_HEAD_DATA &&
        !petta_semantics_registered_builtin(head);
}

bool petta_program_head_calls_offered(SymbolId head, bool has_equations,
                                      bool offered) {
    return (offered || has_equations ||
            cetta_petta_head_names_extension(head)) &&
        !petta_semantics_call_withdrawn(head);
}

bool petta_program_head_calls(SymbolId head, bool has_equations) {
    return petta_program_head_calls_offered(
        head, has_equations, petta_program_head_applies_at_any_arity(head));
}

/* What a subterm is in the body of a `(function BODY)`: a part whose
 * answers are the body's, the arms of a `case` or a `switch` in such a
 * place, or one of these arms. */
typedef enum {
    PETTA_BODY_PART_NONE = 0,
    PETTA_BODY_PART_ANSWERS,
    PETTA_BODY_PART_ARMS,
    PETTA_BODY_PART_ARM,
} PettaBodyPart;

typedef struct {
    Atom *atom;
    PettaPlanNode *plan;
    /* Inside a list: every occurrence is a value. */
    bool value;
    /* The operand of `call`: a direct call, even to a function installed
     * only later. */
    bool direct_call;
    /* Its place in a function's body, and whether every way through that
     * body ends at a `return`. */
    PettaBodyPart part;
    bool body_returns;
    /* How many levels from this part down are read by their places, so that
     * the plan names each of their parts (petta_plan_kept_levels). */
    uint8_t kept_levels;
} PettaPlanBuildItem;

typedef struct {
    PettaPlanNode *plan;
    bool expanded;
} PettaPlanFeatureItem;

typedef struct {
    Atom *source;
    PettaPlanNode *plan;
    size_t first_child;
    size_t child_count;
} PettaScalarRegionSourceNode;

typedef struct {
    size_t source_node;
    bool expanded;
} PettaScalarRegionTraversal;

typedef struct {
    Atom *source;
    PettaPlanNode *plan;
    bool parent_is_scalar_region;
} PettaScalarRegionRootItem;

static bool petta_plan_source_is_anonymous_variable(
        const Atom *source) {
    return source && source->kind == ATOM_VAR &&
        atom_symbol_current_id(source) != SYMBOL_ID_NONE && g_symbols &&
        atom_symbol_length(source) == 1u &&
        atom_symbol_bytes(source)[0] == '_';
}

static bool petta_head_transports_source_occurrences(
        SymbolId head) {
    return head == g_builtin_syms.hyperpose;
}

/* A head no application can apply: a number, a string, a truth value, or
 * the empty expression.  PeTTa names no function by one, so an application
 * headed by it is data whatever the program defines, and only its arguments
 * run. */
static bool petta_head_never_applied(const Atom *head) {
    if (!head)
        return false;
    if (head->kind == ATOM_EXPR)
        return head->expr.len == 0u;
    return head->kind == ATOM_GROUNDED &&
           (atom_is_number(head) || head->ground.gkind == GV_STRING ||
            head->ground.gkind == GV_BOOL);
}

static bool petta_plan_finish_features(
    PettaPlanNode *root) {
    if (!root)
        return false;
    PettaPlanFeatureItem *work = NULL;
    size_t work_len = 0u;
    size_t work_cap = 0u;
    if (!petta_program_reserve(
            (void **)&work, &work_cap, 1u,
            sizeof(*work))) {
        return false;
    }
    work[work_len++] = (PettaPlanFeatureItem){
        .plan = root,
    };
    bool ok = true;
    while (work_len > 0u && ok) {
        PettaPlanFeatureItem item = work[--work_len];
        PettaPlanNode *node = item.plan;
        if (!node) {
            ok = false;
            break;
        }
        if (item.expanded) {
            bool descendant_contains_call = false;
            node->contains_call =
                node->role == PETTA_PLAN_STATIC_CALL ||
                node->role == PETTA_PLAN_DYNAMIC_CALL;
            node->may_cut = node->computation.control.operation ==
                CETTA_CONTROL_SCOPED_COMMIT;
            /* A list whose head is written as an expression is data when
             * that expression is. */
            if (node->role == PETTA_PLAN_DYNAMIC_CALL &&
                node->output == PETTA_PLAN_OUTPUT_CONSTRUCTOR &&
                node->children[0].child_count > 0u &&
                node->children[0].output != PETTA_PLAN_OUTPUT_CONSTRUCTOR)
                node->output = PETTA_PLAN_OUTPUT_OPAQUE;
            for (CettaExprIndex index = 0u;
                 index < node->child_count; index++) {
                if (node->children[index].may_cut &&
                    !node->children[index].own_body)
                    node->may_cut = true;
                if (node->children[index]
                        .contains_cardinality_call) {
                    node->contains_cardinality_call = true;
                }
                if (node->children[index].contains_call) {
                    descendant_contains_call = true;
                    node->contains_call = true;
                }
                if (node->children[index]
                        .contains_deferred_occurrence_transport) {
                    node->contains_deferred_occurrence_transport = true;
                }
            }
            if (node->plain_scalar_tree && node->child_count > 0u) {
                uint64_t operations = 1u;
                for (CettaExprIndex index = 1u;
                     index < node->child_count; index++) {
                    const PettaPlanNode *child = &node->children[index];
                    if (!child->plain_scalar_tree) {
                        node->plain_scalar_tree = false;
                        operations = 0u;
                        break;
                    }
                    uint32_t child_operations =
                        child->plain_scalar_tree_operations;
                    operations += child_operations;
                    if (operations > UINT32_MAX) {
                        node->plain_scalar_tree = false;
                        operations = 0u;
                        break;
                    }
                }
                node->plain_scalar_tree_operations =
                    node->plain_scalar_tree
                        ? (uint32_t)operations : 0u;
            }
            if (node->execution ==
                    PETTA_PLAN_EXEC_RELATION_SLOTS &&
                descendant_contains_call &&
                !node->relation_head_admitted) {
                node->execution = PETTA_PLAN_EXEC_GENERIC;
            }
            continue;
        }
        if (!cetta_expr_len_fits_size(
                node->child_count) ||
            (size_t)node->child_count >
                SIZE_MAX - work_len - 1u ||
            !petta_program_reserve(
                (void **)&work, &work_cap,
                work_len + 1u +
                    (size_t)node->child_count,
                sizeof(*work))) {
            ok = false;
            break;
        }
        work[work_len++] = (PettaPlanFeatureItem){
            .plan = node,
            .expanded = true,
        };
        for (CettaExprIndex index = node->child_count;
             index > 0u; index--) {
            work[work_len++] = (PettaPlanFeatureItem){
                .plan = (PettaPlanNode *)
                    &node->children[index - 1u],
            };
        }
    }
    free(work);
    return ok;
}

/* Compile one validated scalar subtree to a source-shape table plus postfix
 * instructions.  Runtime source atoms are supplied separately, so this
 * artifact contains no answer and no equation-instance shortcut. */
static const PettaDeterministicRegionProgram *
petta_plan_compile_scalar_region(
        PettaProgram *program, Atom *root_source,
        PettaPlanNode *root_plan) {
    if (!program || !root_source || !root_plan ||
        !root_plan->plain_scalar_tree ||
        root_plan->plain_scalar_tree_operations == 0u) {
        return NULL;
    }

    PettaScalarRegionSourceNode *nodes = NULL;
    size_t node_len = 0u;
    size_t node_cap = 0u;
    if (!petta_program_reserve(
            (void **)&nodes, &node_cap, 1u, sizeof(*nodes))) {
        return NULL;
    }
    nodes[node_len++] = (PettaScalarRegionSourceNode){
        .source = root_source,
        .plan = root_plan,
    };
    bool valid = true;
    for (size_t cursor = 0u; valid && cursor < node_len; cursor++) {
        PettaScalarRegionSourceNode *node = &nodes[cursor];
        Atom *source = node->source;
        PettaPlanNode *plan = node->plan;
        if (!source || !plan || !plan->plain_scalar_tree) {
            valid = false;
            break;
        }
        if (plan->role == PETTA_PLAN_VALUE) {
            valid = source->kind == ATOM_VAR ||
                (source->kind == ATOM_GROUNDED &&
                 (source->ground.gkind == GV_INT ||
                  source->ground.gkind == GV_FLOAT ||
                  source->ground.gkind == GV_BOOL));
            continue;
        }
        if (plan->role != PETTA_PLAN_STATIC_CALL ||
            plan->execution != PETTA_PLAN_EXEC_PURE_GROUNDED_SLOTS ||
            cetta_control_operation_is_control_form(plan->computation.control) ||
            !plan->contains_call || source->kind != ATOM_EXPR ||
            (source->expr.len != 2u && source->expr.len != 3u) ||
            plan->child_count != source->expr.len ||
            !source->expr.elems[0] ||
            source->expr.elems[0]->kind != ATOM_SYMBOL ||
            !cetta_expr_len_fits_size(source->expr.len) ||
            (size_t)source->expr.len - 1u > SIZE_MAX - node_len ||
            !petta_program_reserve(
                (void **)&nodes, &node_cap,
                node_len + (size_t)source->expr.len - 1u,
                sizeof(*nodes))) {
            valid = false;
            break;
        }
        /* The operator head is validated by APPLY; only argument subtrees
         * are scalar dataflow inputs. */
        size_t argument_count = (size_t)source->expr.len - 1u;
        node = &nodes[cursor];
        node->first_child = node_len;
        node->child_count = argument_count;
        for (size_t argument = 0u;
             argument < argument_count; argument++) {
            nodes[node_len++] = (PettaScalarRegionSourceNode){
                .source = source->expr.elems[argument + 1u],
                .plan = (PettaPlanNode *)petta_plan_child(
                    plan, (CettaExprIndex)argument + 1u),
            };
        }
    }

    PettaRegionScalarInstruction *instructions = NULL;
    size_t instruction_len = 0u;
    size_t instruction_cap = 0u;
    PettaScalarRegionTraversal *work = NULL;
    size_t work_len = 0u;
    size_t work_cap = 0u;
    uint32_t operation_count = 0u;
    size_t stack_height = 0u;
    size_t maximum_stack = 0u;
    if (valid) {
        valid = petta_program_reserve(
            (void **)&work, &work_cap, 1u, sizeof(*work));
    }
    if (valid) {
        work[work_len++] = (PettaScalarRegionTraversal){
            .source_node = 0u,
        };
    }
    while (valid && work_len > 0u) {
        PettaScalarRegionTraversal item = work[--work_len];
        if (item.source_node >= node_len) {
            valid = false;
            break;
        }
        PettaScalarRegionSourceNode *node = &nodes[item.source_node];
        if (!item.expanded && node->child_count > 0u) {
            size_t needed = work_len + 1u + node->child_count;
            if (!petta_program_reserve(
                    (void **)&work, &work_cap,
                    needed, sizeof(*work))) {
                valid = false;
                break;
            }
            work[work_len++] = (PettaScalarRegionTraversal){
                .source_node = item.source_node,
                .expanded = true,
            };
            for (size_t child = node->child_count;
                 child > 0u; child--) {
                work[work_len++] = (PettaScalarRegionTraversal){
                    .source_node =
                        node->first_child + child - 1u,
                };
            }
            continue;
        }
        if (!petta_program_reserve(
                (void **)&instructions, &instruction_cap,
                instruction_len + 1u, sizeof(*instructions))) {
            valid = false;
            break;
        }
        if (node->child_count == 0u) {
            if (stack_height == SIZE_MAX) {
                valid = false;
                break;
            }
            stack_height++;
            if (stack_height > maximum_stack)
                maximum_stack = stack_height;
            instructions[instruction_len++] =
                (PettaRegionScalarInstruction){
                    .kind = PETTA_REGION_SCALAR_LOAD,
                    .source_node = item.source_node,
                };
            continue;
        }
        if (stack_height < node->child_count ||
            operation_count == UINT32_MAX) {
            valid = false;
            break;
        }
        stack_height = stack_height - node->child_count + 1u;
        operation_count++;
        instructions[instruction_len++] =
            (PettaRegionScalarInstruction){
                .kind = PETTA_REGION_SCALAR_APPLY,
                .source_node = item.source_node,
                .argument_count = (uint8_t)node->child_count,
            };
    }

    const PettaDeterministicRegionProgram *result = NULL;
    if (valid && stack_height == 1u &&
        operation_count == root_plan->plain_scalar_tree_operations) {
        if (node_len > SIZE_MAX / sizeof(PettaRegionScalarShapeNode) ||
            instruction_len >
                SIZE_MAX / sizeof(PettaRegionScalarInstruction)) {
            valid = false;
        }
    }
    if (valid && stack_height == 1u &&
        operation_count == root_plan->plain_scalar_tree_operations) {
        bool stable_source =
            term_universe_atom_is_stable(root_source);
        PettaDeterministicRegionProgram *program_out = arena_alloc(
            &program->plans, sizeof(*program_out));
        PettaRegionScalarShapeNode *nodes_out = arena_alloc(
            &program->plans, sizeof(*nodes_out) * node_len);
        PettaRegionScalarInstruction *instructions_out = arena_alloc(
            &program->plans,
            sizeof(*instructions_out) * instruction_len);
        if (program_out && nodes_out && instructions_out) {
            for (size_t index = 0u; index < node_len; index++) {
                nodes_out[index] = (PettaRegionScalarShapeNode){
                    .source_plan = nodes[index].plan,
                    .stable_source = stable_source
                        ? nodes[index].source : NULL,
                    .first_child = nodes[index].first_child,
                    .child_count = nodes[index].child_count,
                };
            }
            memcpy(
                instructions_out, instructions,
                sizeof(*instructions_out) * instruction_len);
            *program_out = (PettaDeterministicRegionProgram){
                .root_plan = root_plan,
                .source_node_count = node_len,
                .instruction_count = instruction_len,
                .operation_count = operation_count,
                .maximum_stack = maximum_stack,
                .source_nodes = nodes_out,
                .instructions = instructions_out,
            };
            result = program_out;
        }
    }
    free(nodes);
    free(instructions);
    free(work);
    return result;
}

static PettaBranchRead petta_branch_read_operand(
        Atom *source, const PettaPlanNode *plan) {
    if (!source || !plan)
        return PETTA_BRANCH_UNSUPPORTED;
    if (plan->role == PETTA_PLAN_VALUE ||
        (source->kind == ATOM_EXPR && !source->expr.len)) {
        return PETTA_BRANCH_VALUE;
    }
    if (plan->role != PETTA_PLAN_STATIC_CALL || plan->child_count != 2u ||
        source->kind != ATOM_EXPR || source->expr.len != 2u ||
        plan->children[1].role != PETTA_PLAN_VALUE)
        return PETTA_BRANCH_UNSUPPORTED;
    Atom *head = source->expr.elems[0];
    if (atom_is_symbol_id(head, g_builtin_syms.get_metatype))
        return PETTA_BRANCH_METATYPE;
    if (atom_is_symbol_id(head, g_builtin_syms.size_atom))
        return PETTA_BRANCH_SIZE;
    return PETTA_BRANCH_UNSUPPORTED;
}

/* Attach one compact program to every maximal admitted scalar region.  This
 * pass never recognizes relation names or result values.  Failure leaves a
 * NULL program and therefore the complete generic evaluator. */
static void petta_plan_compile_deterministic_regions(
        PettaProgram *program, Atom *root_source,
        PettaPlanNode *root_plan) {
    if (!program || !root_source || !root_plan)
        return;
    PettaScalarRegionRootItem *work = NULL;
    size_t work_len = 0u;
    size_t work_cap = 0u;
    if (!petta_program_reserve(
            (void **)&work, &work_cap, 1u, sizeof(*work))) {
        return;
    }
    work[work_len++] = (PettaScalarRegionRootItem){
        .source = root_source,
        .plan = root_plan,
    };
    while (work_len > 0u) {
        PettaScalarRegionRootItem item = work[--work_len];
        Atom *source = item.source;
        PettaPlanNode *plan = item.plan;
        if (!source || !plan)
            continue;
        if (plan->role == PETTA_PLAN_STATIC_CALL && plan->child_count == 3u &&
            source->kind == ATOM_EXPR && source->expr.len == 3u &&
            atom_is_symbol_id(source->expr.elems[0], g_builtin_syms.op_eq)) {
            PettaBranchRead left = petta_branch_read_operand(
                source->expr.elems[1], &plan->children[1]);
            PettaBranchRead right = petta_branch_read_operand(
                source->expr.elems[2], &plan->children[2]);
            if (left && right) {
                plan->comparison[0] = (uint8_t)left;
                plan->comparison[1] = (uint8_t)right;
            }
        }
        if (plan->computation.control.operation == CETTA_CONTROL_SEQUENCE &&
            plan->child_count == 4u && source->kind == ATOM_EXPR &&
            source->expr.len == 4u && source->expr.elems[1]->kind == ATOM_VAR) {
            const PettaPlanNode *producer = &plan->children[2];
            Atom *call = source->expr.elems[2];
            if (producer->role == PETTA_PLAN_STATIC_CALL &&
                producer->child_count == 2u && call->kind == ATOM_EXPR &&
                call->expr.len == 2u && producer->children[1].role == PETTA_PLAN_VALUE) {
                SymbolId head = atom_head_symbol_id(call);
                plan->structural_binding = head == g_builtin_syms.car_atom ||
                    head == g_builtin_syms.cdr_atom || head == g_builtin_syms.get_metatype ||
                    head == g_builtin_syms.size_atom;
            }
        }
        bool is_scalar_region = plan->plain_scalar_tree &&
            plan->plain_scalar_tree_operations > 0u;
        if (is_scalar_region && !item.parent_is_scalar_region) {
            plan->deterministic_region =
                petta_plan_compile_scalar_region(
                    program, source, plan);
            continue;
        }
        if (source->kind != ATOM_EXPR ||
            plan->child_count != source->expr.len ||
            !cetta_expr_len_fits_size(source->expr.len) ||
            (size_t)source->expr.len > SIZE_MAX - work_len ||
            !petta_program_reserve(
                (void **)&work, &work_cap,
                work_len + (size_t)source->expr.len,
                sizeof(*work))) {
            continue;
        }
        for (CettaExprIndex index = source->expr.len;
             index > 0u; index--) {
            CettaExprIndex child = index - 1u;
            work[work_len++] = (PettaScalarRegionRootItem){
                .source = source->expr.elems[child],
                .plan = (PettaPlanNode *)petta_plan_child(plan, child),
                .parent_is_scalar_region = is_scalar_region,
            };
        }
    }
    free(work);
}

static PettaRegionHoleProgram *
petta_plan_compile_boolean_region_hole_program(
        PettaProgram *program, Atom *source, PettaPlanNode *plan) {
    if (!program || !source || !plan || source->kind != ATOM_EXPR ||
        source->expr.len != 4u ||
        plan->child_count != source->expr.len ||
        plan->computation.control.operation != CETTA_CONTROL_BRANCH) {
        return NULL;
    }
    CettaExprIndex entry_child = (CettaExprIndex)plan->computation.control.source + 1u;
    CettaExprIndex true_child = (CettaExprIndex)plan->computation.control.first + 1u;
    CettaExprIndex false_child = (CettaExprIndex)plan->computation.control.last + 1u;
    const PettaPlanNode *entry = petta_plan_child(plan, entry_child);
    const PettaPlanNode *when_true = petta_plan_child(plan, true_child);
    const PettaPlanNode *when_false = petta_plan_child(plan, false_child);
    if (!entry || !entry->deterministic_region ||
        !when_true || !when_false) {
        return NULL;
    }
    PettaRegionHoleProgram *program_out = arena_alloc(
        &program->plans, sizeof(*program_out));
    PettaRegionHoleBranch *branches_out = arena_alloc(
        &program->plans, sizeof(*branches_out) * 2u);
    if (!program_out || !branches_out)
        return NULL;
    /* Boolean false/true are branch indices 0/1. */
    branches_out[0] = (PettaRegionHoleBranch){
        .source_child = false_child,
        .plan = when_false,
    };
    branches_out[1] = (PettaRegionHoleBranch){
        .source_child = true_child,
        .plan = when_true,
    };
    *program_out = (PettaRegionHoleProgram){
        .root_plan = plan,
        .stable_source = source,
        .kind = PETTA_REGION_HOLE_BOOLEAN_BRANCH,
        .as.boolean_branch = {
            .entry_region = entry->deterministic_region,
            .entry_source_child = entry_child,
            .branch_count = 2u,
            .branches = branches_out,
        },
    };
    return program_out;
}

static PettaRegionHoleProgram *
petta_plan_compile_binding_region_hole_program(
        PettaProgram *program, Atom *source, PettaPlanNode *plan) {
    if (!program || !source || !plan || source->kind != ATOM_EXPR ||
        source->expr.len != 3u ||
        plan->child_count != source->expr.len ||
        plan->computation.control.operation != CETTA_CONTROL_SEQUENCE_MANY) {
        return NULL;
    }
    Atom *bindings_source = source->expr.elems[1];
    const PettaPlanNode *bindings_plan = petta_plan_child(plan, 1u);
    const PettaPlanNode *body_plan = petta_plan_child(plan, 2u);
    if (!bindings_source || bindings_source->kind != ATOM_EXPR ||
        !bindings_plan ||
        bindings_plan->child_count != bindings_source->expr.len ||
        !body_plan ||
        !cetta_expr_len_fits_size(bindings_source->expr.len) ||
        (size_t)bindings_source->expr.len >
            SIZE_MAX / sizeof(PettaRegionHoleBinding)) {
        return NULL;
    }
    size_t binding_count = (size_t)bindings_source->expr.len;
    PettaRegionHoleBinding *bindings_out = binding_count == 0u
        ? NULL
        : arena_alloc(
              &program->plans, sizeof(*bindings_out) * binding_count);
    if (binding_count != 0u && !bindings_out)
        return NULL;
    for (CettaExprIndex index = 0u;
         index < bindings_source->expr.len; index++) {
        Atom *binding_source = bindings_source->expr.elems[index];
        const PettaPlanNode *binding_plan =
            petta_plan_child(bindings_plan, index);
        if (!binding_source || binding_source->kind != ATOM_EXPR ||
            binding_source->expr.len != 2u || !binding_plan ||
            binding_plan->child_count != binding_source->expr.len) {
            return NULL;
        }
        const PettaPlanNode *pattern_plan =
            petta_plan_child(binding_plan, 0u);
        const PettaPlanNode *producer_plan =
            petta_plan_child(binding_plan, 1u);
        if (!pattern_plan || !producer_plan)
            return NULL;
        bindings_out[index] = (PettaRegionHoleBinding){
            .binding_index = index,
            .pattern_child = 0u,
            .producer_child = 1u,
            .binding_plan = binding_plan,
            .pattern_plan = pattern_plan,
            .producer_plan = producer_plan,
        };
    }
    PettaRegionHoleProgram *program_out = arena_alloc(
        &program->plans, sizeof(*program_out));
    if (!program_out)
        return NULL;
    *program_out = (PettaRegionHoleProgram){
        .root_plan = plan,
        .stable_source = source,
        .kind = PETTA_REGION_HOLE_BINDING_SEQUENCE,
        .as.binding_sequence = {
            .bindings_source_child = 1u,
            .body_source_child = 2u,
            .bindings_plan = bindings_plan,
            .body_plan = body_plan,
            .binding_count = binding_count,
            .bindings = bindings_out,
        },
    };
    return program_out;
}

/* Compile concrete cards from source syntax into the common alternating
 * Region/Hole representation.  No relation name, result value, or workload
 * identity participates in admission. */
static void petta_plan_compile_region_hole_programs(
        PettaProgram *program, Atom *root_source,
        PettaPlanNode *root_plan) {
    if (!program || !root_source || !root_plan)
        return;
    PettaScalarRegionRootItem *work = NULL;
    size_t work_len = 0u;
    size_t work_cap = 0u;
    if (!petta_program_reserve(
            (void **)&work, &work_cap, 1u, sizeof(*work))) {
        return;
    }
    work[work_len++] = (PettaScalarRegionRootItem){
        .source = root_source,
        .plan = root_plan,
    };
    while (work_len > 0u) {
        PettaScalarRegionRootItem item = work[--work_len];
        Atom *source = item.source;
        PettaPlanNode *plan = item.plan;
        if (!source || !plan)
            continue;

        if (plan->computation.control.operation == CETTA_CONTROL_BRANCH) {
            plan->region_hole_program =
                petta_plan_compile_boolean_region_hole_program(
                    program, source, plan);
        } else if (plan->computation.control.operation == CETTA_CONTROL_SEQUENCE_MANY) {
            plan->region_hole_program =
                petta_plan_compile_binding_region_hole_program(
                    program, source, plan);
        }

        if (source->kind != ATOM_EXPR ||
            plan->child_count != source->expr.len ||
            !cetta_expr_len_fits_size(source->expr.len) ||
            (size_t)source->expr.len > SIZE_MAX - work_len ||
            !petta_program_reserve(
                (void **)&work, &work_cap,
                work_len + (size_t)source->expr.len,
                sizeof(*work))) {
            continue;
        }
        for (CettaExprIndex index = source->expr.len;
             index > 0u; index--) {
            CettaExprIndex child = index - 1u;
            work[work_len++] = (PettaScalarRegionRootItem){
                .source = source->expr.elems[child],
                .plan = (PettaPlanNode *)petta_plan_child(plan, child),
            };
        }
    }
    free(work);
}

static bool petta_plan_mark_open_template_admitted(
    const PettaPlanNode *root) {
    if (!root)
        return true;
    PettaPlanNode **work = NULL;
    size_t work_len = 0u;
    size_t work_cap = 0u;
    if (!petta_program_reserve(
            (void **)&work, &work_cap, 1u, sizeof(*work))) {
        return false;
    }
    work[work_len++] = (PettaPlanNode *)root;
    bool ok = true;
    while (work_len > 0u && ok) {
        PettaPlanNode *node = work[--work_len];
        if (!node || !cetta_expr_len_fits_size(node->child_count) ||
            (size_t)node->child_count > SIZE_MAX - work_len ||
            !petta_program_reserve(
                (void **)&work, &work_cap,
                work_len + (size_t)node->child_count,
                sizeof(*work))) {
            ok = false;
            break;
        }
        node->open_template_admitted = true;
        for (CettaExprIndex index = 0u;
             index < node->child_count; index++) {
            work[work_len++] =
                (PettaPlanNode *)&node->children[index];
        }
    }
    free(work);
    return ok;
}

/* The child whose value HEAD answers: a form's, or a quoted name.  Zero: it
 * is an application. */
static CettaExprIndex petta_plan_head_answer(const Atom *head) {
    CettaExprIndex child = petta_semantics_head_result_child(head);
    return child == 0u && head->expr.len == 2u &&
            atom_is_symbol_id(head->expr.elems[0], g_builtin_syms.quote) &&
            head->expr.elems[1]->kind == ATOM_SYMBOL ? 1u : child;
}

/* Whether FORM is a lambda as it is written, and the inputs that it takes. */
static bool petta_plan_written_lambda(const Atom *form, CettaExprLen *takes) {
    if (form->kind != ATOM_EXPR || form->expr.len != 3u ||
        form->expr.elems[0]->kind != ATOM_SYMBOL ||
        form->expr.elems[1]->kind != ATOM_EXPR ||
        petta_semantics_form(atom_symbol_current_id(form->expr.elems[0])) !=
            PETTA_FORM_LAMBDA)
        return false;
    *takes = form->expr.elems[1]->expr.len;
    return true;
}

bool petta_plan_call_is_known(Atom *call, const PettaPlanNode *plan,
                              PettaApplicationWaits waits, void *context) {
    /* Inward to the function, counting the inputs that it is given.  A plan
     * calls an application of a variable a dynamic one, and gives a handler to
     * one whose head's value was a variable's. */
    Atom *function = NULL;
    CettaExprLen given = 0u;
    CettaExprLen takes = 0u;
    bool written = false;
    bool open = false;
    for (Atom *part = call; !function;) {
        if (!part || part->kind != ATOM_EXPR || part->expr.len == 0u ||
            (plan && (plan->role == PETTA_PLAN_VALUE ||
                      plan->child_count != part->expr.len)))
            return false;
        CettaExprIndex child = petta_plan_head_answer(part);
        Atom *next = part->expr.elems[child];
        if (child == 0u) {
            given += part->expr.len - 1u;
            open = plan && (next->kind == ATOM_SYMBOL
                ? plan->role == PETTA_PLAN_DYNAMIC_CALL
                : plan->dispatch_handler);
        }
        written = petta_plan_written_lambda(next, &takes);
        if (written || next->kind == ATOM_SYMBOL ||
            petta_semantics_runtime_callable_value(next)) {
            if (open)
                return false;
            function = next;
        }
        part = next;
        plan = petta_plan_child(plan, child);
    }
    Atom *base = NULL;
    Atom *held = NULL;
    if (petta_semantics_partial_view(function, &base, &held))
        given += held->expr.len;
    else
        base = function;
    if (base->kind != ATOM_SYMBOL && !written)
        (void)petta_semantics_lambda_arity(base, &takes);
    /* Every application within the head waits for more inputs. */
    given -= call->expr.len - 1u;
    for (Atom *part = call->expr.elems[0]; part != function;) {
        CettaExprIndex child = petta_plan_head_answer(part);
        if (child == 0u) {
            if (base->kind == ATOM_SYMBOL
                    ? !waits || !waits(context, base, given)
                    : given >= takes)
                return false;
            given -= part->expr.len - 1u;
        }
        part = part->expr.elems[child];
    }
    return true;
}

/* What the element CHILD of ATOM is, where ATOM is the PART of a function's
 * body. */
static PettaBodyPart petta_plan_body_part(
    const Atom *atom, PettaBodyPart part, CettaExprIndex child) {
    if (part == PETTA_BODY_PART_NONE || !atom || atom->kind != ATOM_EXPR)
        return PETTA_BODY_PART_NONE;
    CettaExprLen len = atom->expr.len;
    if (part == PETTA_BODY_PART_ARMS)
        return PETTA_BODY_PART_ARM;
    if (part == PETTA_BODY_PART_ARM)
        return len == 2u && child == 1u
            ? PETTA_BODY_PART_ANSWERS : PETTA_BODY_PART_NONE;
    SymbolId head = atom_head_symbol_id(atom);
    if (head == SYMBOL_ID_NONE || child == 0u)
        return PETTA_BODY_PART_NONE;
    if (petta_semantics_form(head) == PETTA_FORM_IF &&
        (len == 3u || len == 4u))
        return child >= 2u ? PETTA_BODY_PART_ANSWERS : PETTA_BODY_PART_NONE;
    if ((head == g_builtin_syms.case_text ||
         head == g_builtin_syms.switch_text) && len == 3u)
        return child == 2u ? PETTA_BODY_PART_ARMS : PETTA_BODY_PART_NONE;
    return child == petta_semantics_head_result_child(atom)
        ? PETTA_BODY_PART_ANSWERS : PETTA_BODY_PART_NONE;
}

static bool petta_plan_is_return(const Atom *atom) {
    return atom_head_symbol_id(atom) == g_builtin_syms.return_text &&
        atom->expr.len == 2u;
}

/* The form without an answer, `(empty)`. */
static bool petta_plan_is_failure(const Atom *atom) {
    SymbolId head = atom_head_symbol_id(atom);
    return head != SYMBOL_ID_NONE &&
        petta_semantics_elaborate_control(
            head, petta_semantics_form(head), atom->expr.len - 1u)
                .operation == CETTA_CONTROL_FAILURE;
}

/* Whether every way through BODY, a PART of a function's body, that has an
 * answer ends at a `return`. */
static bool petta_plan_body_returns(const Atom *body, PettaBodyPart part) {
    for (;;) {
        if (part == PETTA_BODY_PART_ANSWERS &&
            (petta_plan_is_failure(body) || petta_plan_is_return(body)))
            return true;
        const Atom *last = NULL;
        PettaBodyPart last_part = PETTA_BODY_PART_NONE;
        CettaExprLen len = body->kind == ATOM_EXPR ? body->expr.len : 0u;
        for (CettaExprIndex child = 0u; child < len; child++) {
            PettaBodyPart next = petta_plan_body_part(body, part, child);
            if (next == PETTA_BODY_PART_NONE)
                continue;
            if (last && !petta_plan_body_returns(last, last_part))
                return false;
            last = body->expr.elems[child];
            last_part = next;
        }
        if (!last)
            return part == PETTA_BODY_PART_ARMS && body->kind == ATOM_EXPR;
        body = last;
        part = last_part;
    }
}

/* How many levels of the child at CHILD are read by their places, LEVELS of
 * ATOM being: the bindings of a `let*`, the arms of a `case` or a `switch`,
 * the branches of a `superpose` or a `hyperpose`, the goals of a `match`,
 * what `reduce` and `call` apply (APPLIED), and a head, whose own plan tells
 * whether it is data. */
static uint8_t petta_plan_kept_levels(
    const Atom *atom, uint8_t levels, CettaExprIndex child, bool applied) {
    uint8_t own = child == 0u || applied ? 1u : 0u;
    SymbolId head = child == 0u ? SYMBOL_ID_NONE : atom_head_symbol_id(atom);
    if (head != SYMBOL_ID_NONE && child == 1u) {
        if (head == g_builtin_syms.let_star)
            own = 2u;
        else if (head == g_builtin_syms.superpose ||
                 head == g_builtin_syms.hyperpose)
            own = 1u;
    } else if (head != SYMBOL_ID_NONE && child == 2u) {
        if (head == g_builtin_syms.case_text ||
            head == g_builtin_syms.switch_text)
            own = 2u;
        else if (head == g_builtin_syms.match)
            own = 1u;
    }
    uint8_t below = levels > 0u ? (uint8_t)(levels - 1u) : 0u;
    return own > below ? own : below;
}

/* Push an expression's children as work items with fresh plan nodes; the
 * child at `own_child`, when nonzero, is a body of its own, and the child at
 * `handler_child`, when nonzero, is dispatched under the handler.
 * The child at `quoted_child`, when nonzero, is a value left unread, and the
 * child at `direct_call_child`, when nonzero, is a direct call.  The
 * expression is the `part` of a function's body, or the function itself,
 * whose body is the child at `body_child`; `kept_levels` of it are read by
 * their places. */
static bool petta_plan_push_children(
    Arena *plans, PettaPlanBuildItem **work, size_t *work_len,
    size_t *work_cap, Atom *atom, PettaPlanNode *node, bool value,
    CettaExprIndex own_child, CettaExprIndex handler_child,
    CettaExprIndex quoted_child, CettaExprIndex direct_call_child,
    CettaExprIndex body_child, PettaBodyPart part, bool body_returns,
    uint8_t kept_levels) {
    if (atom->expr.len == 0u)
        return true;
    if (!cetta_expr_len_mul_fits_size(
            atom->expr.len, sizeof(*node->children)) ||
        !petta_program_reserve(
            (void **)work, work_cap,
            *work_len + (size_t)atom->expr.len,
            sizeof(**work))) {
        return false;
    }
    PettaPlanNode *children = arena_alloc(
        plans,
        sizeof(*children) * (size_t)atom->expr.len);
    if (!children)
        return false;
    memset(
        children, 0,
        sizeof(*children) * (size_t)atom->expr.len);
    if (own_child != 0u && own_child < atom->expr.len)
        children[own_child].own_body = true;
    if (handler_child != 0u && handler_child < atom->expr.len)
        children[handler_child].dispatch_handler = true;
    node->children = children;
    for (CettaExprIndex index = atom->expr.len;
         index > 0u; index--) {
        CettaExprIndex child = index - 1u;
        if (quoted_child != 0u && child == quoted_child) {
            children[child].role = PETTA_PLAN_VALUE;
            children[child].computation.control = CETTA_CONTROL_RETURN_VALUE_PLAN;
            children[child].output = PETTA_PLAN_OUTPUT_VALUE;
            continue;
        }
        (*work)[(*work_len)++] = (PettaPlanBuildItem){
            .atom = atom->expr.elems[child],
            .plan = &children[child],
            .value = value,
            .direct_call = direct_call_child != 0u &&
                child == direct_call_child,
            .part = body_child == 0u
                ? petta_plan_body_part(atom, part, child)
                : child == body_child
                    ? PETTA_BODY_PART_ANSWERS : PETTA_BODY_PART_NONE,
            .body_returns = body_returns,
            .kept_levels = value ? 0u : petta_plan_kept_levels(
                atom, kept_levels, child,
                child != 0u &&
                    (child == handler_child || child == direct_call_child)),
        };
    }
    return true;
}

/* The plan of `root`.  A runtime translation (`translation`) leaves the
 * argument of `(quote X)` as the value it is, unread, as PeTTa's translator
 * does: a quoted argument is data, and a value may share its subterms, so
 * reading it could take time exponential in its size. */
/* Whether `atom` is one of the values a derived equation holds: a partial
 * application the specializer substituted for a parameter. */
static bool petta_plan_held_value(
    const Atom *atom, Atom *const *held, size_t held_len) {
    if (held_len == 0u || !petta_semantics_partial_view(atom, NULL, NULL))
        return false;
    for (size_t index = 0u; index < held_len; index++) {
        if (atom_eq((Atom *)atom, held[index]))
            return true;
    }
    return false;
}

static bool petta_translation_is_value(
    PettaProgram *program, const PettaCallabilityDomain *callability,
    const PettaTranslationEnvironment *environment, Atom *root);
static bool petta_translation_value_cached(
    PettaProgram *program, const PettaTranslationEnvironment *environment,
    Atom *atom);
static void petta_translation_value_keep(
    PettaProgram *program, const PettaTranslationEnvironment *environment,
    const Atom *atom, const PettaPlanNode *plan);

static bool petta_plan_assign_source_positions(PettaPlanNode *root) {
    PettaPlanNode **work = NULL;
    size_t length = 0u, capacity = 0u;
    uint32_t position = 0u;
    if (!petta_program_reserve((void **)&work, &capacity, 1u, sizeof(*work)))
        return false;
    work[length++] = root;
    while (length) {
        PettaPlanNode *node = work[--length];
        if (position == UINT32_MAX || node->child_count > SIZE_MAX - length ||
            !petta_program_reserve((void **)&work, &capacity,
                length + (size_t)node->child_count, sizeof(*work))) {
            free(work);
            return false;
        }
        node->source_position = ++position;
        node->source_debit = 1u;
        for (CettaExprIndex index = node->child_count; index; index--)
            work[length++] = (PettaPlanNode *)&node->children[index - 1u];
    }
    free(work);
    return true;
}

static size_t petta_plan_occurrences(const Atom *atom, const Atom *var) {
    if (!atom)
        return 0u;
    if (atom->kind == ATOM_VAR)
        return var_id_eq(atom->var_id, var->var_id) ? 1u : 0u;
    if (atom->kind != ATOM_EXPR ||
        !atom_variable_bloom_may_contain(atom, var->var_id))
        return 0u;
    size_t count = 0u;
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++)
        count += petta_plan_occurrences(atom->expr.elems[i], var);
    return count;
}

/* An equation, whose left side is LHS, or a directive, as the scope of its
 * variables.  How often each of them occurs in it is counted once, when the
 * first let asks. */
typedef struct {
    const Atom *var;
    size_t count;
} PettaVariableCount;

typedef struct {
    const Atom *root;
    const Atom *lhs;
    PettaVariableCount *slots;  /* open addressing, a free slot has no var */
    size_t slot_cap;            /* a power of two, at least twice used */
    size_t used;
    bool counted;
    bool known;
} PettaPlanScope;

static PettaVariableCount *petta_plan_scope_slot(
    PettaVariableCount *slots, size_t slot_cap, VarId id) {
    uint64_t hash = id.base * UINT64_C(0x9e3779b97f4a7c15);
    size_t slot = (size_t)(hash ^ hash >> 32u) & (slot_cap - 1u);
    while (slots[slot].var && !var_id_eq(slots[slot].var->var_id, id))
        slot = (slot + 1u) & (slot_cap - 1u);
    return &slots[slot];
}

static bool petta_plan_scope_add(PettaPlanScope *scope, const Atom *var) {
    if (2u * scope->used >= scope->slot_cap) {
        size_t slot_cap = scope->slot_cap ? 2u * scope->slot_cap : 32u;
        PettaVariableCount *slots = slot_cap <= SIZE_MAX / sizeof(*slots)
            ? calloc(slot_cap, sizeof(*slots)) : NULL;
        if (!slots)
            return false;
        for (size_t i = 0u; i < scope->slot_cap; i++) {
            if (scope->slots[i].var)
                *petta_plan_scope_slot(slots, slot_cap,
                                       scope->slots[i].var->var_id) = scope->slots[i];
        }
        free(scope->slots);
        scope->slots = slots;
        scope->slot_cap = slot_cap;
    }
    PettaVariableCount *entry =
        petta_plan_scope_slot(scope->slots, scope->slot_cap, var->var_id);
    if (!entry->var) {
        entry->var = var;
        scope->used++;
    }
    entry->count++;
    return true;
}

static bool petta_plan_scope_count(PettaPlanScope *scope) {
    const Atom **work = NULL;
    size_t work_len = 0u;
    size_t work_cap = 0u;
    bool ok = petta_program_reserve(
        (void **)&work, &work_cap, 1u, sizeof(*work));
    if (ok)
        work[work_len++] = scope->root;
    while (ok && work_len > 0u) {
        const Atom *atom = work[--work_len];
        if (atom->kind == ATOM_VAR) {
            ok = petta_plan_scope_add(scope, atom);
        } else if (atom->kind == ATOM_EXPR && atom_has_vars(atom)) {
            ok = (uint64_t)atom->expr.len <= (uint64_t)(SIZE_MAX - work_len) &&
                petta_program_reserve((void **)&work, &work_cap,
                                      work_len + (size_t)atom->expr.len,
                                      sizeof(*work));
            for (CettaExprIndex i = 0u; ok && i < atom->expr.len; i++)
                work[work_len++] = atom->expr.elems[i];
        }
    }
    free(work);
    return ok;
}

/* How often VAR occurs in SCOPE; zero when it could not be counted. */
static size_t petta_plan_scope_occurrences(PettaPlanScope *scope, const Atom *var) {
    if (!scope->counted) {
        scope->counted = true;
        scope->known = petta_plan_scope_count(scope);
    }
    return scope->known && scope->used
        ? petta_plan_scope_slot(scope->slots, scope->slot_cap, var->var_id)->count : 0u;
}

static uint8_t petta_plan_binder_occurrences(PettaPlanScope *scope, const Atom *binder) {
    size_t count = petta_plan_scope_occurrences(scope, binder);
    return count <= UINT8_MAX ? (uint8_t)count : 0u;
}

/* ATOM's distinct variables added to SEEN, which holds *COUNT of at most
 * CAP; false past CAP. */
static bool petta_plan_variables(const Atom *atom, const Atom **seen,
                                 size_t cap, size_t *count) {
    if (atom->kind == ATOM_VAR) {
        for (size_t i = 0u; i < *count; i++) {
            if (var_id_eq(seen[i]->var_id, atom->var_id))
                return true;
        }
        if (*count == cap)
            return false;
        seen[(*count)++] = atom;
        return true;
    }
    if (atom->kind != ATOM_EXPR || !atom_has_vars(atom))
        return true;
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++) {
        if (!petta_plan_variables(atom->expr.elems[i], seen, cap, count))
            return false;
    }
    return true;
}

/* VALUE when it is `(collapse M)`, or the collapse inside
 * `(unique-atom (collapse M))`, which reads the same collection; NULL
 * otherwise. */
static const Atom *petta_plan_collapse_of(const Atom *value) {
    if (value->kind == ATOM_EXPR && value->expr.len == 2u &&
        atom_is_symbol_id(value->expr.elems[0], g_builtin_syms.unique_atom))
        value = value->expr.elems[1];
    return value->kind == ATOM_EXPR && value->expr.len == 2u &&
                   atom_is_symbol_id(value->expr.elems[0],
                                     g_builtin_syms.collapse)
        ? value : NULL;
}

static bool petta_plan_let_of_variable(const Atom *atom) {
    return atom->kind == ATOM_EXPR && atom->expr.len == 4u &&
        atom_is_symbol_id(atom->expr.elems[0], g_builtin_syms.let) &&
        atom->expr.elems[1]->kind == ATOM_VAR;
}

/* The bindings of ATOM, a `(let* (BINDING ...) B)`; NULL otherwise. */
static const Atom *petta_plan_let_star_bindings(const Atom *atom) {
    return atom->kind == ATOM_EXPR && atom->expr.len == 3u &&
        atom_is_symbol_id(atom->expr.elems[0], g_builtin_syms.let_star) &&
        atom->expr.elems[1]->kind == ATOM_EXPR
        ? atom->expr.elems[1] : NULL;
}

static bool petta_plan_binding_of_variable(const Atom *binding) {
    return binding->kind == ATOM_EXPR && binding->expr.len == 2u &&
        binding->expr.elems[0]->kind == ATOM_VAR;
}

/* PAT of BODY, `(let PAT (superpose VAR) E)` alone or under a collapse
 * or its count; NULL otherwise. */
static const Atom *petta_plan_spread_pattern(const Atom *body,
                                             const Atom *var) {
    if (body->kind == ATOM_EXPR && body->expr.len == 2u &&
        atom_is_symbol_id(body->expr.elems[0], g_builtin_syms.size_atom))
        body = body->expr.elems[1];
    if (body->kind == ATOM_EXPR && body->expr.len == 2u &&
        atom_is_symbol_id(body->expr.elems[0], g_builtin_syms.collapse))
        body = body->expr.elems[1];
    if (body->kind != ATOM_EXPR || body->expr.len != 4u ||
        !atom_is_symbol_id(body->expr.elems[0], g_builtin_syms.let))
        return NULL;
    const Atom *source = body->expr.elems[2];
    return source->kind == ATOM_EXPR && source->expr.len == 2u &&
               atom_is_symbol_id(source->expr.elems[0],
                                 g_builtin_syms.superpose) &&
               source->expr.elems[1]->kind == ATOM_VAR &&
               var_id_eq(source->expr.elems[1]->var_id, var->var_id)
        ? body->expr.elems[1] : NULL;
}

static void petta_plan_mark_let(PettaPlanScope *scope, const Atom *let,
                                PettaPlanNode *plan) {
    plan->binder_occurrences = 0u;
    plan->value_variables = 0u;
    if (!petta_plan_let_of_variable(let))
        return;
    const Atom *var = let->expr.elems[1];
    const Atom *value = let->expr.elems[2];
    const Atom *body = let->expr.elems[3];
    plan->binder_occurrences = petta_plan_binder_occurrences(scope, var);
    if (!plan->binder_occurrences || !petta_plan_collapse_of(value))
        return;
    /* A body spreading the list by the collected template itself meets
     * each element as the match left that template's variables. */
    const Atom *collected = petta_plan_collapse_of(value)->expr.elems[1];
    const Atom *template = collected->kind == ATOM_EXPR &&
            collected->expr.len == 4u &&
            atom_is_symbol_id(collected->expr.elems[0], g_builtin_syms.match)
        ? collected->expr.elems[3] : NULL;
    const Atom *pattern = petta_plan_spread_pattern(body, var);
    bool spread_by_template = template && pattern &&
        atom_eq((Atom *)template, (Atom *)pattern);
    const Atom *seen[64];
    size_t count = 0u;
    if (!petta_plan_variables(value, seen, 64u, &count))
        return;
    size_t own = 0u;
    for (size_t i = 0u; i < count; i++) {
        size_t in_value = petta_plan_occurrences(value, seen[i]);
        size_t in_root = petta_plan_scope_occurrences(scope, seen[i]);
        if (in_root == in_value ||
            (spread_by_template &&
             petta_plan_occurrences(template, seen[i]) &&
             in_root == in_value + petta_plan_occurrences(body, seen[i]))) {
            own++;
            continue;
        }
        size_t in_lhs = petta_plan_occurrences(scope->lhs, seen[i]);
        if (!in_lhs || in_root != in_value + in_lhs)
            return;
    }
    plan->value_variables = (uint8_t)(own + 1u);
}

void petta_plan_mark_let_scope(const Atom *root, const Atom *lhs,
                               const Atom *let, PettaPlanNode *plan) {
    if (!plan || !root || !let)
        return;
    PettaPlanScope scope = {.root = root, .lhs = lhs};
    petta_plan_mark_let(&scope, let, plan);
    free(scope.slots);
}

/* The lets of ATOM, a part of SCOPE, read alongside ATOM's plan. */
static void petta_plan_mark_lets(PettaPlanScope *scope, const Atom *atom,
                                 PettaPlanNode *plan, uint32_t depth) {
    if (!atom || !plan || atom->kind != ATOM_EXPR || depth > 256u ||
        plan->child_count != atom->expr.len || !atom_has_vars(atom))
        return;
    if (petta_plan_let_of_variable(atom))
        petta_plan_mark_let(scope, atom, plan);
    const Atom *bindings = petta_plan_let_star_bindings(atom);
    if (bindings && plan->children[1].child_count == bindings->expr.len) {
        PettaPlanNode *binding_plans = (PettaPlanNode *)plan->children[1].children;
        for (CettaExprIndex i = 0u; i < bindings->expr.len; i++) {
            const Atom *binding = bindings->expr.elems[i];
            binding_plans[i].binder_occurrences =
                petta_plan_binding_of_variable(binding)
                    ? petta_plan_binder_occurrences(scope, binding->expr.elems[0]) : 0u;
        }
    }
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++)
        petta_plan_mark_lets(scope, atom->expr.elems[i],
                             (PettaPlanNode *)&plan->children[i], depth + 1u);
}

/* The scopes of the lets of ROOT, an equation whose left side is LHS or a
 * directive (LHS NULL). */
static void petta_plan_mark_scopes(const Atom *root, const Atom *lhs,
                                   PettaPlanNode *plan) {
    PettaPlanScope scope = {.root = root, .lhs = lhs};
    petta_plan_mark_lets(&scope, root, plan, 0u);
    free(scope.slots);
}

/* Up to this many parts, each counted as often as it occurs, a constant is
 * planned part by part. */
enum { PETTA_WHOLE_CONSTANT_PARTS = 64u };

static uint32_t petta_whole_constant_parts(void) {
    const char *requested = getenv("CETTA_PETTA_WHOLE_CONSTANTS");
    return requested && strcmp(requested, "eager") == 0
        ? 0u : PETTA_WHOLE_CONSTANT_PARTS;
}

bool petta_program_constant_is_whole(const PettaProgram *program,
                                     const Atom *atom) {
    return program && atom && atom->kind == ATOM_EXPR && !atom_has_vars(atom) &&
        atom_tree_exceeds(atom, program->whole_constant_parts);
}

/* A structural pattern has already been classified by its caller. For an
 * expression still awaiting classification, only PeTTa's own evaluation
 * policy permits deciding its parts together from the callability table. */
static bool petta_plan_constant_candidate(const PettaProgram *program,
                                          const Atom *atom) {
    return (!eval_current_language_id ||
            eval_current_language_id() == CETTA_LANGUAGE_PETTA) &&
        petta_program_constant_is_whole(program, atom);
}

static int petta_plan_head_compare(const void *left, const void *right) {
    SymbolId a = *(const SymbolId *)left;
    SymbolId b = *(const SymbolId *)right;
    return (a > b) - (a < b);
}

/* NAMES, each once and in the order of their ids. */
static const PettaDataNames *petta_data_names_make(
    Arena *plans, SymbolId *names, size_t len) {
    if (len > 1u)
        qsort(names, len, sizeof(*names), petta_plan_head_compare);
    uint64_t hash = UINT64_C(0xcbf29ce484222325);
    size_t count = 0u;
    for (size_t index = 0u; index < len; index++) {
        if (count > 0u && names[count - 1u] == names[index])
            continue;
        names[count++] = names[index];
        hash = (hash ^ (uint64_t)names[count - 1u]) *
            UINT64_C(0x100000001b3);
    }
    PettaDataNames *made = count > UINT32_MAX ? NULL
        : arena_alloc(plans, sizeof(*made) + count * sizeof(made->items[0]));
    if (!made)
        return NULL;
    /* A plan's key tells data without names from a node that is no such
     * data. */
    made->hash = hash | 1u;
    made->count = (uint32_t)count;
    if (count > 0u)
        memcpy(made->items, names, count * sizeof(made->items[0]));
    return made;
}

static const PettaDataNames *petta_data_names_copy(
    Arena *plans, const PettaDataNames *names) {
    size_t size = sizeof(*names) + names->count * sizeof(names->items[0]);
    PettaDataNames *copy = arena_alloc(plans, size);
    return copy ? memcpy(copy, names, size) : NULL;
}

static bool petta_data_names_equal(const PettaDataNames *left,
                                   const PettaDataNames *right) {
    return left == right ||
        (left && right && left->count == right->count &&
         memcmp(left->items, right->items,
                left->count * sizeof(left->items[0])) == 0);
}

/* Whether one of NAMES calls something in the program of DOMAIN. */
static bool petta_data_names_call(const PettaDataNames *names,
                                  const PettaCallabilityDomain *domain) {
    for (uint32_t index = 0u; index < names->count; index++) {
        SymbolId name = names->items[index];
        if (petta_program_head_calls_offered(
                name, petta_callability_admits(domain, name),
                petta_program_head_applies_at_any_arity(name)))
            return true;
    }
    return false;
}

/* Whether the ground expression ATOM is data once its parts are, as
 * petta_plan_build_in plans it.  *NAME is its head where only the program's
 * definitions keep that name from calling. */
static bool petta_plan_part_is_data(
    const PettaCallabilityDomain *callability, const Atom *atom,
    SymbolId *name) {
    const Atom *head = atom->expr.elems[0];
    *name = SYMBOL_ID_NONE;
    if (head->kind == ATOM_EXPR && head->expr.len > 0u)
        return !atom_is_list_form(head) &&
            !petta_semantics_runtime_callable_value(head) &&
            !cetta_foreign_provider_callable(head);
    if (head->kind != ATOM_SYMBOL)
        return petta_head_never_applied(head);
    SymbolId id = atom_symbol_current_id(head);
    CettaExprLen nargs = atom->expr.len - 1u;
    if (nargs > 0u &&
        (id == g_builtin_syms.colon || id == g_builtin_syms.arrow))
        return true;
    PeTTaForm form = petta_semantics_form(id);
    CettaControlOperation operation =
        petta_semantics_elaborate_computation(id, form, nargs)
            .control.operation;
    if (petta_program_head_calls_offered(
            id, petta_callability_admits(callability, id),
            petta_program_head_applies_at_any_arity(id)) ||
        (operation != CETTA_CONTROL_NONE &&
         operation != CETTA_CONTROL_CONSTRUCT) ||
        form == PETTA_FORM_LENGTH || id == g_builtin_syms.size_atom ||
        id == g_builtin_syms.size ||
        petta_head_transports_source_occurrences(id))
        return false;
    *name = id;
    return true;
}

typedef struct {
    const Atom *atom;
    CettaExprIndex next;
} PettaDataPathItem;

/* What one planning keeps while it reads constants. */
typedef struct {
    PettaDataPathItem *path;
    size_t path_cap;
    SymbolId *names;
    size_t name_cap;
    /* The parts found to hold something that is no data: a part around one
     * of them is none either, and is not read again. */
    AtomVisitSet computed;
} PettaDataReader;

static void petta_data_reader_free(PettaDataReader *reader) {
    free(reader->path);
    free(reader->names);
    atom_visit_set_free(&reader->computed);
}

/* The names of the ground expression ROOT when all of it is data, each
 * distinct part read once; NULL when it is not. */
static const PettaDataNames *petta_data_read(
    PettaDataReader *reader, Arena *plans,
    const PettaCallabilityDomain *callability, const Atom *root,
    Atom *const *held, size_t held_len) {
    AtomVisitSet seen = {0};
    bool fault = false;
    size_t depth = 0u;
    size_t names = 0u;
    bool data = petta_program_reserve(
        (void **)&reader->path, &reader->path_cap, 1u,
        sizeof(*reader->path));
    if (data)
        reader->path[depth++] = (PettaDataPathItem){.atom = root};
    while (data && depth > 0u) {
        PettaDataPathItem *top = &reader->path[depth - 1u];
        const Atom *atom = top->atom;
        if (top->next == 0u) {
            SymbolId name = SYMBOL_ID_NONE;
            data = !atom_visit_set_has(&reader->computed, atom) &&
                petta_plan_part_is_data(callability, atom, &name) &&
                (name == SYMBOL_ID_NONE ||
                 petta_program_reserve(
                     (void **)&reader->names, &reader->name_cap,
                     names + 1u, sizeof(*reader->names)));
            if (!data)
                break;
            if (name != SYMBOL_ID_NONE)
                reader->names[names++] = name;
        }
        if (top->next == atom->expr.len) {
            depth--;
            continue;
        }
        const Atom *part = atom->expr.elems[top->next++];
        if (part->kind != ATOM_EXPR || part->expr.len == 0u ||
            atom_is_list_form(part) ||
            petta_semantics_is_canonical_closure(part))
            continue;
        if (petta_plan_held_value(part, held, held_len)) {
            data = false;
        } else if (atom_visit_set_add(&seen, part, &fault)) {
            data = petta_program_reserve(
                (void **)&reader->path, &reader->path_cap, depth + 1u,
                sizeof(*reader->path));
            if (data)
                reader->path[depth++] = (PettaDataPathItem){.atom = part};
        } else {
            data = !fault;
        }
    }
    for (size_t index = 0u; !data && index < depth; index++)
        (void)atom_visit_set_add(
            &reader->computed, reader->path[index].atom, &fault);
    atom_visit_set_free(&seen);
    return data ? petta_data_names_make(plans, reader->names, names) : NULL;
}

static PettaPlanNode *petta_plan_build_in(
    PettaProgram *program, Arena *plans,
    const PettaCallabilityDomain *callability, Atom *root,
    bool compile_regions, bool translation,
    const PettaTranslationEnvironment *environment,
    Atom *const *held, size_t held_len) {
    if (!program || !plans || !root)
        return NULL;
    PettaPlanNode *plan =
        arena_alloc(plans, sizeof(*plan));
    if (!plan)
        return NULL;
    memset(plan, 0, sizeof(*plan));

    /* An equation is a scope of its own, and its sides are read by their
     * places; a translated fragment may share its variables with what
     * surrounds it. */
    Atom *lhs = NULL;
    bool equation = !translation &&
        petta_program_equation_view(program, root, &lhs, NULL, NULL);
    PettaDataReader reader = {0};
    PettaPlanBuildItem *work = NULL;
    size_t work_len = 0u;
    size_t work_cap = 0u;
    if (!petta_program_reserve(
            (void **)&work, &work_cap, 1u, sizeof(*work))) {
        return NULL;
    }
    work[work_len++] = (PettaPlanBuildItem){
        .atom = root,
        .plan = plan,
        .kept_levels = equation ? 1u : 0u,
    };
    bool ok = true;
    while (work_len > 0u && ok) {
        PettaPlanBuildItem item = work[--work_len];
        Atom *atom = item.atom;
        PettaPlanNode *node = item.plan;
        if (!atom || !node) {
            ok = false;
            break;
        }
        node->literal_case_default = atom->kind == ATOM_EXPR &&
            atom->expr.len == 2u && atom_is_symbol_id(
                atom->expr.elems[0], g_builtin_syms.empty);
        if (translation && environment &&
            item.part == PETTA_BODY_PART_NONE &&
            petta_translation_value_cached(program, environment, atom)) {
            node->role = PETTA_PLAN_VALUE;
            node->computation.control = CETTA_CONTROL_RETURN_VALUE_PLAN;
            node->output = PETTA_PLAN_OUTPUT_VALUE;
            continue;
        }
        if (atom->kind != ATOM_EXPR) {
            node->role = PETTA_PLAN_VALUE;
            node->computation.control = CETTA_CONTROL_RETURN_VALUE_PLAN;
            node->output = PETTA_PLAN_OUTPUT_VALUE;
            node->plain_scalar_tree = atom->kind == ATOM_VAR ||
                (atom->kind == ATOM_GROUNDED &&
                 (atom->ground.gkind == GV_INT ||
                  atom->ground.gkind == GV_FLOAT ||
                  atom->ground.gkind == GV_BOOL));
            continue;
        }
        node->child_count = atom->expr.len;
        /* A list is a value: reading or passing one never evaluates its
         * elements.  Its occurrences keep plans, all values, so equation
         * variables inside it still get their slots.  So is a compiled
         * lambda or closure, a value a derived equation holds, and what a
         * function returns. */
        bool returned = item.part == PETTA_BODY_PART_ANSWERS &&
            petta_plan_is_return(atom);
        if (item.value || returned || atom_is_list_form(atom) ||
            atom_is_prime_own_list(atom) ||
            petta_semantics_is_canonical_closure(atom) ||
            petta_plan_held_value(atom, held, held_len)) {
            node->role = returned ? PETTA_PLAN_STATIC_CALL : PETTA_PLAN_VALUE;
            node->computation.control = returned
                ? CETTA_CONTROL_INVOKE_PLAN : CETTA_CONTROL_RETURN_VALUE_PLAN;
            node->output = !returned ? PETTA_PLAN_OUTPUT_VALUE
                : item.body_returns ? PETTA_PLAN_OUTPUT_OPAQUE
                : PETTA_PLAN_OUTPUT_CONSTRUCTOR;
            if (returned) {
                node->returns = item.body_returns;
                node->relation_head_admitted = petta_callability_admits(
                    callability, g_builtin_syms.return_text);
                node->extension_offered =
                    petta_program_head_applies_at_any_arity(
                        g_builtin_syms.return_text);
            } else if (item.kept_levels == 0u &&
                       petta_plan_constant_candidate(program, atom)) {
                node->child_count = 0u;
                continue;
            }
            if (!petta_plan_push_children(
                    plans, &work, &work_len, &work_cap, atom, node,
                    true, 0u, 0u, 0u, 0u, 0u, PETTA_BODY_PART_NONE, false,
                    0u)) {
                ok = false;
                break;
            }
            continue;
        }
        if (item.kept_levels == 0u && atom->expr.len > 0u &&
            !atom_structural_has_rational(atom) &&
            petta_plan_constant_candidate(program, atom))
            node->data_names = petta_data_read(
                &reader, plans, callability, atom, held, held_len);
        if (node->data_names && node->data_names->count == 0u) {
            /* No equation can make any of it a call: it is a value. */
            node->data_names = NULL;
            node->role = PETTA_PLAN_VALUE;
            node->computation.control = CETTA_CONTROL_RETURN_VALUE_PLAN;
            node->output = PETTA_PLAN_OUTPUT_VALUE;
            node->child_count = 0u;
            continue;
        }
        if (atom->expr.len == 0u || node->data_names) {
            node->role = PETTA_PLAN_DATA;
            node->computation.control = CETTA_CONTROL_CONSTRUCT_PLAN;
            node->output = PETTA_PLAN_OUTPUT_VALUE;
            node->child_count = 0u;
            continue;
        }
        Atom *head_atom = atom->expr.elems[0];
        PeTTaForm form = PETTA_FORM_NONE;
        if (head_atom->kind == ATOM_SYMBOL) {
            SymbolId head = atom_symbol_current_id(head_atom);
            form = petta_semantics_form(head);
            if (form == PETTA_FORM_VALUE_LET)
                form = PETTA_FORM_LET;
            node->contains_cardinality_call =
                form == PETTA_FORM_LENGTH ||
                head == g_builtin_syms.size_atom ||
                head == g_builtin_syms.size;
            node->contains_deferred_occurrence_transport =
                petta_head_transports_source_occurrences(head);
            node->computation = petta_semantics_elaborate_computation(
                head, form, atom->expr.len - 1u);
            node->plain_scalar_tree =
                grounded_is_plain_scalar_tree_operator(
                    head_atom, atom->expr.len - 1u);
            node->continuation =
                cetta_control_operation_binding_layout(node->computation.control, 1u) &&
                        atom->expr.len == 4u &&
                        petta_plan_source_is_anonymous_variable(
                            atom->expr.elems[1])
                    ? PETTA_PLAN_CONTINUATION_AFTER_ANONYMOUS_HOLE
                    : PETTA_PLAN_CONTINUATION_GENERIC;
            bool constructor_slot_frame =
                atom->expr.len > 1u &&
                (head == g_builtin_syms.colon ||
                 head == g_builtin_syms.arrow);
            node->relation_head_admitted =
                petta_callability_admits(callability, head);
            bool host_intrinsic = program->is_host_intrinsic &&
                program->is_host_intrinsic(head);
            /* A name the reference's prelude registers, or one the engine
             * provides, is applied at any arity, as the reference compiles
             * every registered name: a call at one of its arities, and
             * otherwise a partial application or an over-application,
             * which dispatch decides (RegisteredArity.reference). */
            /* A builtin whose policy the session does not offer is an
             * unknown name there (plain PeTTa has no `reify`, `unify` or
             * `capture`): its call is data whose arguments are evaluated. */
            node->extension_offered =
                petta_program_head_applies_at_any_arity(head);
            node->role = constructor_slot_frame
                ? PETTA_PLAN_DATA
                : item.direct_call || host_intrinsic ||
                  petta_program_head_calls_offered(
                      head, node->relation_head_admitted,
                      node->extension_offered)
                      ? PETTA_PLAN_STATIC_CALL
                      : PETTA_PLAN_DATA;
            /* Generated controls can have no PeTTa-specific form tag. Their
             * source owns operand demand and collection/branch boundaries;
             * a callable name does not license strict relation arguments. */
            node->execution = constructor_slot_frame
                ? PETTA_PLAN_EXEC_CONSTRUCTOR_SLOTS
                : host_intrinsic
                    ? PETTA_PLAN_EXEC_GENERIC
                : petta_semantics_grounded_type_pure(head)
                    ? PETTA_PLAN_EXEC_PURE_GROUNDED_SLOTS
                    : node->role == PETTA_PLAN_STATIC_CALL &&
                              form == PETTA_FORM_NONE &&
                              !cetta_control_operation_is_control_form(
                                  node->computation.control)
                        ? PETTA_PLAN_EXEC_RELATION_SLOTS
                        : PETTA_PLAN_EXEC_GENERIC;
        } else {
            node->role = PETTA_PLAN_DYNAMIC_CALL;
            /* Translation already knows the function of a written lambda, a
             * foreign function, or a form that answers a name or a lambda, so
             * its written invocation is a direct call, unless `reduce`
             * dispatches it. A head obtained through a variable or another
             * computation retains the implicit run-time-dispatch handler. */
            bool callable_value =
                petta_semantics_runtime_callable_value(head_atom) ||
                cetta_foreign_provider_callable(head_atom);
            node->dispatch_handler = node->dispatch_handler ||
                (!petta_plan_call_is_known(atom, NULL, NULL, NULL) &&
                 !cetta_foreign_provider_callable(head_atom));
            /* A list whose head is data is data: its elements' values in
             * order.  Whether a head that is written as an expression is
             * data, its own plan tells (petta_plan_finish_features). */
            if (petta_head_never_applied(head_atom) ||
                (head_atom->kind == ATOM_EXPR && !callable_value &&
                 !petta_semantics_partial_head(head_atom)))
                node->output = PETTA_PLAN_OUTPUT_CONSTRUCTOR;
        }

        if (node->computation.control.operation == CETTA_CONTROL_NONE) {
            switch (node->role) {
            case PETTA_PLAN_VALUE:
                node->computation.control = CETTA_CONTROL_RETURN_VALUE_PLAN;
                break;
            case PETTA_PLAN_DATA:
                node->computation.control = CETTA_CONTROL_CONSTRUCT_PLAN;
                break;
            case PETTA_PLAN_STATIC_CALL:
            case PETTA_PLAN_DYNAMIC_CALL:
                node->computation.control = CETTA_CONTROL_INVOKE_PLAN;
                break;
            }
        }
        if (node->role != PETTA_PLAN_STATIC_CALL)
            node->computation.invocation = (CettaInvocationPlan){0};
        if (node->computation.control.operation == CETTA_CONTROL_CONSTRUCT) {
            node->output = PETTA_PLAN_OUTPUT_CONSTRUCTOR;
        } else if (head_atom->kind == ATOM_SYMBOL) {
            SymbolId head = atom_symbol_current_id(head_atom);
            form = petta_semantics_form(head);
            if (form == PETTA_FORM_VALUE_LET)
                form = PETTA_FORM_LET;
            CettaExprLen nargs = atom_authored_len(atom) - 1u;
            if (head == g_builtin_syms.quote &&
                (nargs == 1u || atom_is_quotation(atom))) {
                node->output = PETTA_PLAN_OUTPUT_QUOTED_CHILD;
                node->output_child = 1u;
            } else if (node->computation.control.operation == CETTA_CONTROL_SCOPED_COMMIT) {
                node->output = PETTA_PLAN_OUTPUT_TRUE;
            } else {
                CettaExprIndex child = cetta_control_operation_series_result(node->computation.control, nargs);
                if (form == PETTA_FORM_TRACE && nargs == 2u)
                    child = 2u;
                else if ((form == PETTA_FORM_LET ||
                          form == PETTA_FORM_CHAIN) && nargs == 3u)
                    child = 3u;
                else if (head == g_builtin_syms.let_star && nargs == 2u) {
                    Atom *pairs = atom->expr.elems[1];
                    bool valid = pairs && pairs->kind == ATOM_EXPR &&
                        pairs->expr.len > 0u;
                    for (CettaExprIndex index = 0u;
                         valid && index < pairs->expr.len; index++) {
                        Atom *pair = pairs->expr.elems[index];
                        valid = pair && pair->kind == ATOM_EXPR &&
                            pair->expr.len == 2u;
                    }
                    if (valid)
                        child = 2u;
                } else if (node->computation.control.operation == CETTA_CONTROL_FIRST_SUCCESS) {
                    child = (CettaExprIndex)node->computation.control.source + 1u;
                } else if (head == g_builtin_syms.petta_transaction && nargs == 1u &&
                           petta_program_language_has_word(head)) {
                    child = 1u;
                } else if (head == g_builtin_syms.petta_with_mutex &&
                           nargs == 2u && petta_program_language_has_word(head)) {
                    child = 2u;
                } else if (head == g_builtin_syms.match && nargs == 3u) {
                    child = 3u;
                } else if (head == g_builtin_syms.eq_match &&
                           (nargs == 2u || nargs == 3u) &&
                           node->extension_offered) {
                    child = nargs;
                }
                if (child != 0u) {
                    node->output = PETTA_PLAN_OUTPUT_CHILD;
                    node->output_child = child;
                }
            }
        }

        /* The application written in a `reduce` is dispatched at run
         * time, under the handler, whatever its head. */
        bool reduce_application =
            node->computation.control.operation == CETTA_CONTROL_DISPATCH;
        /* `call` emits a direct call even if this function will only be
         * installed later. Its arguments still use their own
         * translation-time roles. */
        bool call_application =
            head_atom->kind == ATOM_SYMBOL && atom->expr.len == 2u &&
            petta_semantics_form(atom_symbol_current_id(head_atom)) == PETTA_FORM_CALL;
        bool quoted = translation &&
            node->output == PETTA_PLAN_OUTPUT_QUOTED_CHILD;
        bool function = node->role == PETTA_PLAN_STATIC_CALL &&
            atom->expr.len == 2u &&
            atom_is_symbol_id(head_atom, g_builtin_syms.function) &&
            petta_program_builtin_names_data(g_builtin_syms.return_text);
        if (function)
            node->returns = petta_plan_body_returns(
                atom->expr.elems[1], PETTA_BODY_PART_ANSWERS);
        if (!petta_plan_push_children(
                plans, &work, &work_len, &work_cap, atom, node, false,
                petta_semantics_own_body(atom),
                reduce_application ? 1u : 0u,
                quoted ? node->output_child : 0u,
                call_application ? 1u : 0u,
                function ? 1u : 0u, item.part,
                function ? node->returns : item.body_returns,
                item.kept_levels)) {
            ok = false;
            break;
        }
    }
    free(work);
    petta_data_reader_free(&reader);
    if (!ok || !petta_plan_finish_features(plan) ||
        !petta_plan_assign_source_positions(plan))
        return NULL;
    if (compile_regions) {
        petta_plan_compile_deterministic_regions(
            program, root, plan);
        petta_plan_compile_region_hole_programs(
            program, root, plan);
    }
    if (equation)
        petta_plan_mark_scopes(root, lhs, plan);
    return plan;
}

static const PettaPlanNode *petta_plan_build(
    PettaProgram *program,
    const PettaCallabilityDomain *callability, Atom *root) {
    return program
        ? petta_plan_build_in(
              program, &program->plans, callability, root, true, false, NULL,
              NULL, 0u)
        : NULL;
}

/* A subtree without a call is a value where a runtime translation reads it:
 * nothing in it runs, as SWI-PeTTa's translation leaves call-free data as it
 * is.  One postorder pass records positive certificates for every inspected
 * call-free subtree, then replaces each with one VALUE place.  A value held
 * only by its parent (for example quote's argument) is never certified for a
 * different context. */
static PettaPlanNode petta_plan_value_projection(const PettaPlanNode *source) {
    return (PettaPlanNode){
        .role = PETTA_PLAN_VALUE,
        .computation.control = CETTA_CONTROL_RETURN_VALUE_PLAN,
        .output = PETTA_PLAN_OUTPUT_VALUE,
        .literal_case_default = source && source->literal_case_default,
        .source_position = source ? source->source_position : 0u,
        .source_debit = source ? source->source_debit : 0u,
    };
}

const PettaPlanNode *petta_program_plan_with_value(
    Arena *arena, const PettaPlanNode *plan, CettaExprIndex child) {
    if (!plan || child >= plan->child_count)
        return NULL;
    size_t bytes = sizeof(*plan->children) * (size_t)plan->child_count;
    PettaPlanNode *node = arena_alloc(arena, sizeof(*node));
    PettaPlanNode *children = arena_alloc(arena, bytes);
    if (!node || !children)
        return NULL;
    memcpy(children, plan->children, bytes);
    children[child] = petta_plan_value_projection(&plan->children[child]);
    *node = *plan;
    node->children = children;
    return node;
}

/* Whether a goal of SOURCE's subtree may run: a call, a cardinality
 * reading, or an operator that carries child occurrences to a later stage.
 * An application whose head no application can apply stays data
 * (petta_head_never_applied): only its arguments may run
 * goals.  Past a bounded depth the answer is yes. */
static bool petta_plan_runs_goals(const Atom *source,
                                  const PettaPlanNode *node,
                                  unsigned depth) {
    if (node->contains_cardinality_call ||
        node->contains_deferred_occurrence_transport)
        return true;
    if (!node->contains_call)
        return false;
    if (node->role != PETTA_PLAN_DYNAMIC_CALL || depth >= 64u ||
        source->kind != ATOM_EXPR || source->expr.len == 0u ||
        node->child_count != source->expr.len ||
        !petta_head_never_applied(source->expr.elems[0]))
        return true;
    for (CettaExprIndex child = 1u; child < source->expr.len; child++) {
        if (petta_plan_runs_goals(source->expr.elems[child],
                                  &node->children[child], depth + 1u))
            return true;
    }
    return false;
}

/* Whether NODE reads its children in order, each at most once, before its
 * own operation runs: a data constructor, a call of a program relation (an
 * argument it leaves unevaluated is never reached under this plan), a
 * type-pure grounded operation, and the list operations whose arguments are
 * evaluated in order before the operation over their values (foldl,
 * maplist, and append of a list of lists).  A child that no goal of an
 * earlier sibling precedes is then reached before anything NODE runs. */
static bool petta_plan_reads_children_first(const Atom *source,
                                            const PettaPlanNode *node) {
    if (node->role == PETTA_PLAN_DATA)
        return node->computation.control.operation ==
            CETTA_CONTROL_CONSTRUCT;
    if (node->role != PETTA_PLAN_STATIC_CALL ||
        source->kind != ATOM_EXPR || source->expr.len == 0u ||
        source->expr.elems[0]->kind != ATOM_SYMBOL)
        return false;
    if (node->execution == PETTA_PLAN_EXEC_PURE_GROUNDED_SLOTS)
        return true;
    SymbolId head = atom_symbol_current_id(source->expr.elems[0]);
    CettaExprLen nargs = source->expr.len - 1u;
    switch (petta_semantics_form(head)) {
    case PETTA_FORM_FOLDL:
        return nargs >= 3u && nargs <= 6u;
    case PETTA_FORM_MAPLIST:
        return nargs >= 2u && nargs <= 4u;
    case PETTA_FORM_APPEND:
        return nargs == 1u;
    case PETTA_FORM_NONE:
        return node->relation_head_admitted &&
            node->computation.control.operation == CETTA_CONTROL_INVOKE &&
            !petta_program_head_is_intrinsic(head) &&
            !cetta_petta_head_names_extension(head);
    default:
        return false;
    }
}

/* FRONT_ONLY: a goal of the term may change the program, so only the
 * subterms reached before any goal of it runs (its front: the root, and
 * from a node that reads its children first, each child no goal of an
 * earlier sibling precedes) are decided now.  Every other occurrence keeps
 * its data plan and is decided when it is reached (P-DEF-4); a certificate
 * that made one of them a value sets *CERTIFIED_BEHIND, as it decided that
 * occurrence now. */
static bool petta_plan_collapse_values(
        PettaProgram *program, Atom *root_source, PettaPlanNode *root,
        const PettaTranslationEnvironment *environment, bool front_only,
        bool *certified_behind) {
    typedef struct {
        Atom *source;
        PettaPlanNode *plan;
        bool finish;
        bool front;
    } Item;
    Item *work = NULL;
    size_t work_len = 0u;
    size_t work_cap = 0u;
    *certified_behind = false;
    if (!petta_program_reserve(
            (void **)&work, &work_cap, 1u, sizeof(*work))) {
        return false;
    }
    work[work_len++] = (Item){
        .source = root_source,
        .plan = root,
        .front = true,
    };
    bool ok = true;
    while (work_len > 0u) {
        Item item = work[--work_len];
        Atom *source = item.source;
        PettaPlanNode *node = item.plan;
        if (!source || !node) {
            ok = false;
            break;
        }
        if (item.finish ||
            (node->data_names && (item.front || !front_only))) {
            petta_translation_value_keep(program, environment, source, NULL);
            *node = petta_plan_value_projection(node);
            continue;
        }
        if (front_only && !item.front) {
            /* A value's own children are never run.  A childless value
             * that is neither a quoted argument nor a value by its form came
             * from a certificate. */
            if (node->role == PETTA_PLAN_VALUE) {
                if (source->kind == ATOM_EXPR && source->expr.len > 0u &&
                    node->child_count == 0u && !atom_is_list_form(source) &&
                    !petta_semantics_is_canonical_closure(source))
                    *certified_behind = true;
                continue;
            }
            if (source->kind != ATOM_EXPR ||
                node->child_count != source->expr.len)
                continue;
            if ((size_t)node->child_count > SIZE_MAX - work_len ||
                !petta_program_reserve(
                    (void **)&work, &work_cap,
                    work_len + (size_t)node->child_count,
                    sizeof(*work))) {
                ok = false;
                break;
            }
            CettaExprIndex quoted =
                node->output == PETTA_PLAN_OUTPUT_QUOTED_CHILD
                    ? node->output_child : 0u;
            for (CettaExprIndex index = node->child_count;
                 index > 0u; index--) {
                CettaExprIndex child = index - 1u;
                if (quoted != 0u && child == quoted)
                    continue;
                work[work_len++] = (Item){
                    .source = source->expr.elems[child],
                    .plan = (PettaPlanNode *)&node->children[child],
                };
            }
            continue;
        }
        if (node->role == PETTA_PLAN_VALUE) {
            if (source->kind == ATOM_EXPR &&
                (atom_is_list_form(source) ||
                 petta_semantics_is_canonical_closure(source))) {
                petta_translation_value_keep(program, environment, source, NULL);
            }
            *node = petta_plan_value_projection(node);
            continue;
        }
        if (source->kind != ATOM_EXPR ||
            node->child_count != source->expr.len) {
            continue;
        }
        /* A transform tells what is written in its code from what a variable has
         * brought there by the plan of each place (cetta_transform_keep_values). */
        if (source->expr.len && source->expr.elems[0]->kind == ATOM_SYMBOL &&
            cetta_transform_call_head(atom_symbol_current_id(source->expr.elems[0]),
                                      source->expr.len - 1u))
            continue;
        bool value = !node->contains_call &&
            !node->contains_cardinality_call &&
            !node->contains_deferred_occurrence_transport;
        size_t extra = (size_t)node->child_count + (value ? 1u : 0u);
        if (extra > SIZE_MAX - work_len ||
            !petta_program_reserve(
                (void **)&work, &work_cap,
                work_len + extra,
                sizeof(*work))) {
            ok = false;
            break;
        }
        if (value) {
            work[work_len++] = (Item){
                .source = source,
                .plan = node,
                .finish = true,
            };
        }
        /* The children up to the first that runs a goal are the front's;
         * a value's children are all its own. */
        CettaExprIndex front_end = 0u;
        if (value) {
            front_end = node->child_count;
        } else if (front_only &&
                   petta_plan_reads_children_first(source, node)) {
            front_end = 1u;
            while (front_end < node->child_count &&
                   !petta_plan_runs_goals(source->expr.elems[front_end],
                                          &node->children[front_end], 0u))
                front_end++;
            if (front_end < node->child_count)
                front_end++;
        }
        for (CettaExprIndex index = node->child_count;
             index > 0u; index--) {
            CettaExprIndex child = index - 1u;
            work[work_len++] = (Item){
                .source = source->expr.elems[child],
                .plan = (PettaPlanNode *)&node->children[child],
                .front = item.front && child < front_end,
            };
        }
    }
    free(work);
    return ok;
}

/* Every field of a plan node other than its children, as words.  Content
 * equality of plans compares these, so a new field belongs here. */
enum { PETTA_PLAN_NODE_KEY_WORDS = 9 };

static inline __attribute__((always_inline)) void petta_plan_node_key(
    const PettaPlanNode *node,
    uint64_t key[PETTA_PLAN_NODE_KEY_WORDS]) {
    key[0] = (uint64_t)node->role |
             (uint64_t)node->execution << 8u |
             (uint64_t)node->continuation << 16u |
             (uint64_t)node->output << 24u |
             (uint64_t)cetta_invocation_plan_key(node->computation.invocation) << 32u |
             (uint64_t)node->own_body << 56u |
             (uint64_t)node->returns << 57u;
    key[1] = (uint64_t)cetta_control_operation_key(node->computation.control) |
             (uint64_t)node->plain_scalar_tree_operations << 32u;
    key[2] = (uint64_t)node->contains_cardinality_call |
             (uint64_t)node->contains_call << 1 |
             (uint64_t)node->contains_deferred_occurrence_transport << 2 |
             (uint64_t)node->plain_scalar_tree << 3 |
             (uint64_t)node->relation_head_admitted << 4 |
             (uint64_t)node->open_template_admitted << 5 |
             (uint64_t)node->has_equation_variable_slot << 6 |
             (uint64_t)node->dispatch_handler << 7 |
             (uint64_t)node->literal_case_default << 8 |
             (uint64_t)node->extension_offered << 9u |
             (uint64_t)node->comparison[0] << 10u |
             (uint64_t)node->comparison[1] << 12u |
             (uint64_t)node->structural_binding << 14u |
             (uint64_t)node->may_cut << 15u |
             (uint64_t)node->value_variables << 16u |
             (uint64_t)node->binder_occurrences << 24u |
             (uint64_t)node->equation_variable_slot << 32u;
    key[3] = (uint64_t)node->output_child;
    key[4] = (uint64_t)(uintptr_t)node->deterministic_region;
    key[5] = (uint64_t)(uintptr_t)node->region_hole_program;
    key[6] = (uint64_t)node->child_count;
    key[7] = (uint64_t)node->source_position |
        (uint64_t)node->source_debit << 32u;
    key[8] = node->data_names ? node->data_names->hash : 0u;
}

/* Hashing and equality borrow a small local worklist. Only a spill owns
 * heap storage; move exactly the live prefix before switching owners. */
static bool petta_plan_work_reserve(void **work, size_t *capacity,
        size_t needed, size_t live, size_t element_size, const void *local) {
    if (needed <= *capacity)
        return true;
    if (!element_size || needed > SIZE_MAX / element_size)
        return false;
    size_t grown_capacity = *capacity ? *capacity : 8u;
    while (grown_capacity < needed) {
        if (grown_capacity > SIZE_MAX / 2u) {
            grown_capacity = needed;
            break;
        }
        grown_capacity *= 2u;
    }
    if (grown_capacity > SIZE_MAX / element_size)
        return false;
    void *grown = *work == local ? malloc(grown_capacity * element_size)
        : realloc(*work, grown_capacity * element_size);
    if (!grown)
        return false;
    if (*work == local)
        memcpy(grown, *work, live * element_size);
    *work = grown;
    *capacity = grown_capacity;
    return true;
}

static bool petta_plan_content_hash(
    const PettaPlanNode *root, uint64_t *hash_out) {
    const PettaPlanNode *local[32];
    const PettaPlanNode **work = local;
    size_t work_len = 0u;
    size_t work_cap = sizeof(local) / sizeof(*local);
    work[work_len++] = root;
    uint64_t hash = UINT64_C(0xcbf29ce484222325);
    bool ok = true;
    while (work_len > 0u) {
        const PettaPlanNode *node = work[--work_len];
        uint64_t key[PETTA_PLAN_NODE_KEY_WORDS];
        petta_plan_node_key(node, key);
        for (size_t word = 0u; word < PETTA_PLAN_NODE_KEY_WORDS; word++) {
            hash ^= key[word];
            hash *= UINT64_C(0x100000001b3);
            hash ^= hash >> 29;
        }
        if ((size_t)node->child_count > SIZE_MAX - work_len ||
            !petta_plan_work_reserve(
                (void **)&work, &work_cap,
                work_len + (size_t)node->child_count,
                work_len, sizeof(*work), local)) {
            ok = false;
            break;
        }
        for (CettaExprIndex index = node->child_count; index > 0u; index--)
            work[work_len++] = &node->children[index - 1u];
    }
    if (work != local)
        free(work);
    *hash_out = hash;
    return ok;
}

typedef struct {
    const PettaPlanNode *left;
    const PettaPlanNode *right;
} PettaPlanNodePair;

/* 1 when the plans have the same content, 0 when not, -1 when the
 * comparison could not be made. */
static int petta_plan_content_equal(
    const PettaPlanNode *left, const PettaPlanNode *right) {
    PettaPlanNodePair local[32];
    PettaPlanNodePair *work = local;
    size_t work_len = 0u;
    size_t work_cap = sizeof(local) / sizeof(*local);
    work[work_len++] = (PettaPlanNodePair){left, right};
    int equal = 1;
    while (work_len > 0u) {
        PettaPlanNodePair pair = work[--work_len];
        if (pair.left == pair.right)
            continue;
        uint64_t left_key[PETTA_PLAN_NODE_KEY_WORDS];
        uint64_t right_key[PETTA_PLAN_NODE_KEY_WORDS];
        petta_plan_node_key(pair.left, left_key);
        petta_plan_node_key(pair.right, right_key);
        if (memcmp(left_key, right_key, sizeof(left_key)) != 0 ||
            !petta_data_names_equal(pair.left->data_names,
                                    pair.right->data_names)) {
            equal = 0;
            break;
        }
        if (pair.left->children == pair.right->children)
            continue;
        if ((size_t)pair.left->child_count > SIZE_MAX - work_len ||
            !petta_plan_work_reserve(
                (void **)&work, &work_cap,
                work_len + (size_t)pair.left->child_count,
                work_len, sizeof(*work), local)) {
            equal = -1;
            break;
        }
        for (CettaExprIndex index = 0u;
             index < pair.left->child_count; index++) {
            work[work_len++] = (PettaPlanNodePair){
                &pair.left->children[index],
                &pair.right->children[index],
            };
        }
    }
    if (work != local)
        free(work);
    return equal;
}

static const PettaPlanNode *petta_plan_copy_into(
    Arena *plans, const PettaPlanNode *source, bool retain_compiled) {
    if (!plans || !source) return NULL;
    PettaPlanNode *root = arena_alloc(plans, sizeof(*root));
    if (!root)
        return NULL;
    *root = *source;
    PettaPlanNode **work = NULL;
    size_t work_len = 0u;
    size_t work_cap = 0u;
    if (!petta_program_reserve(
            (void **)&work, &work_cap, 1u, sizeof(*work))) {
        return NULL;
    }
    work[work_len++] = root;
    bool ok = true;
    while (work_len > 0u) {
        PettaPlanNode *node = work[--work_len];
        if (!retain_compiled) {
            node->deterministic_region = NULL;
            node->region_hole_program = NULL;
        }
        if (node->child_count == 0u) {
            node->children = NULL;
            if (node->data_names &&
                !(node->data_names =
                      petta_data_names_copy(plans, node->data_names))) {
                ok = false;
                break;
            }
            continue;
        }
        if (!cetta_expr_len_mul_fits_size(
                node->child_count, sizeof(*node->children)) ||
            (size_t)node->child_count > SIZE_MAX - work_len ||
            !petta_program_reserve(
                (void **)&work, &work_cap,
                work_len + (size_t)node->child_count,
                sizeof(*work))) {
            ok = false;
            break;
        }
        PettaPlanNode *children = arena_alloc(
            plans, sizeof(*children) * (size_t)node->child_count);
        if (!children) {
            ok = false;
            break;
        }
        memcpy(children, node->children,
               sizeof(*children) * (size_t)node->child_count);
        node->children = children;
        for (CettaExprIndex index = 0u;
             index < node->child_count; index++) {
            work[work_len++] = &children[index];
        }
    }
    free(work);
    return ok ? root : NULL;
}

const PettaPlanNode *petta_plan_copy_semantics(Arena *owner, const PettaPlanNode *source) {
    return petta_plan_copy_into(owner, source, false);
}

/* Semantic comparison retains the ordinary full plan key except for the
 * two source-pointer-specific realizations erased by copy_semantics. */
static void petta_plan_semantic_key(
    const PettaPlanNode *node, uint64_t key[PETTA_PLAN_NODE_KEY_WORDS]) {
    petta_plan_node_key(node, key);
    key[4] = 0u; /* deterministic_region is tied to its source owner. */
    key[5] = 0u; /* region_hole_program is tied to its source owner. */
}

typedef struct {
    const PettaPlanNode *left;
    const PettaPlanNode *right;
    const Atom *left_syntax;
    const Atom *right_syntax;
} PettaPlanSemanticPair;

static bool petta_plan_comparison_reserve(
    PettaPlanSemanticPair **work, size_t length, size_t *capacity,
    size_t needed, const CettaCheckpointCompare *read) {
    if (needed <= *capacity)
        return true;
    size_t next = *capacity ? *capacity : 16u;
    while (next < needed) {
        if (next > SIZE_MAX / 2u)
            return false;
        next *= 2u;
    }
    if (next > SIZE_MAX / sizeof(**work))
        return false;
    size_t bytes = next * sizeof(**work);
    if (!read->service(read->context, "program.plan.allocate", 0u, bytes))
        return false;
    PettaPlanSemanticPair *replacement = malloc(bytes);
    if (!replacement) {
        read->service_release(read->context, bytes);
        return false;
    }
    for (size_t i = 0u; i < length; i++) {
        if (!read->service(read->context, "program.plan.stack-copy", 1u, 0u)) {
            free(replacement);
            read->service_release(read->context, bytes);
            return false;
        }
        replacement[i] = (*work)[i];
    }
    size_t old_bytes = *capacity * sizeof(**work);
    free(*work);
    if (old_bytes)
        read->service_release(read->context, old_bytes);
    *work = replacement;
    *capacity = next;
    return true;
}

/* Derived planning syntax is not an authored-row copy-map edge. Compare the
 * observations used by callability refresh, under the held symbol environment.
 * VALUE positions are opaque here even when their plan retains child metadata. */
static int petta_plan_callability_compare(
    PettaPlanSemanticPair pair, const CettaCheckpointCompare *read,
    bool *descend) {
    *descend = false;
    if (!pair.left_syntax && !pair.right_syntax)
        return 1;
    if (!pair.left_syntax || !pair.right_syntax)
        return 0;
    if (pair.left->role == PETTA_PLAN_VALUE)
        return 1;
    bool a_expr = pair.left_syntax->kind == ATOM_EXPR;
    bool b_expr = pair.right_syntax->kind == ATOM_EXPR;
    if (!read->scalar(read->context, "program.plan.refresh.expression", a_expr, b_expr))
        return -1;
    if (a_expr != b_expr)
        return 0;
    if (!a_expr)
        return 1;
    CettaExprLen a_len = pair.left_syntax->expr.len;
    CettaExprLen b_len = pair.right_syntax->expr.len;
    if (!read->scalar(read->context, "program.plan.refresh.arity", a_len, b_len))
        return -1;
    if (a_len != b_len || a_len != pair.left->child_count ||
        b_len != pair.right->child_count)
        return 0;
    const Atom *a_head = a_len ? pair.left_syntax->expr.elems[0] : NULL;
    const Atom *b_head = b_len ? pair.right_syntax->expr.elems[0] : NULL;
    if (a_len && (!a_head || !b_head))
        return 0;
    bool a_symbol = a_head && a_head->kind == ATOM_SYMBOL;
    bool b_symbol = b_head && b_head->kind == ATOM_SYMBOL;
    if (!read->scalar(read->context, "program.plan.refresh.symbol", a_symbol, b_symbol))
        return -1;
    if (a_symbol != b_symbol)
        return 0;
    if (a_symbol) {
        SymbolId a_id = atom_symbol_current_id(a_head);
        SymbolId b_id = atom_symbol_current_id(b_head);
        if (!read->scalar(read->context, "program.plan.refresh.head", a_id, b_id))
            return -1;
        if (a_id != b_id)
            return 0;
        if (a_id == SYMBOL_ID_NONE) {
            uint32_t a_bytes = atom_symbol_length(a_head);
            uint32_t b_bytes = atom_symbol_length(b_head);
            if (!read->scalar(read->context, "program.plan.refresh.head.length", a_bytes, b_bytes))
                return -1;
            if (a_bytes != b_bytes)
                return 0;
            const unsigned char *a = (const unsigned char *)atom_symbol_bytes(a_head);
            const unsigned char *b = (const unsigned char *)atom_symbol_bytes(b_head);
            if (a_bytes && (!a || !b))
                return 0;
            for (uint32_t i = 0u; i < a_bytes; i++) {
                if (!read->scalar(read->context, "program.plan.refresh.head.byte", a[i], b[i]))
                    return -1;
                if (a[i] != b[i])
                    return 0;
            }
        }
    }
    *descend = true;
    return 1;
}

/* 1 agrees, 0 differs, -1 could not finish. Both plan owners remain held;
 * temporary stack reservations are released after their buffers are freed. */
static int petta_plan_semantics_compare(
    const PettaPlanNode *left, const PettaPlanNode *right,
    const Atom *left_syntax, const Atom *right_syntax,
    const CettaCheckpointCompare *read) {
    PettaPlanSemanticPair *work = NULL;
    size_t length = 0u, capacity = 0u;
    int result = -1;
    if (!petta_plan_comparison_reserve(&work, 0u, &capacity, 1u, read))
        return -1;
    work[length++] = (PettaPlanSemanticPair){left, right, left_syntax, right_syntax};
    while (length) {
        if (!read->service(read->context, "program.plan.node", 1u, 0u))
            goto done;
        PettaPlanSemanticPair pair = work[--length];
        if (!pair.left || !pair.right) {
            result = 0;
            goto done;
        }
        uint64_t a[PETTA_PLAN_NODE_KEY_WORDS], b[PETTA_PLAN_NODE_KEY_WORDS];
        petta_plan_semantic_key(pair.left, a);
        petta_plan_semantic_key(pair.right, b);
        for (size_t word = 0u; word < PETTA_PLAN_NODE_KEY_WORDS; word++) {
            if (!read->scalar(read->context, "program.plan.key", a[word], b[word]))
                goto done;
            if (a[word] != b[word]) {
                result = 0;
                goto done;
            }
        }
        bool descend = false;
        int syntax_equal = petta_plan_callability_compare(pair, read, &descend);
        if (syntax_equal != 1) {
            result = syntax_equal;
            goto done;
        }
        CettaExprLen count = pair.left->child_count;
        if ((count && (!pair.left->children || !pair.right->children)) ||
            count > SIZE_MAX - length) {
            result = 0;
            goto done;
        }
        if (!petta_plan_comparison_reserve(
                &work, length, &capacity, length + (size_t)count, read))
            goto done;
        for (CettaExprIndex child = count; child > 0u; child--) {
            if (!read->service(read->context, "program.plan.child", 1u, 0u))
                goto done;
            work[length++] = (PettaPlanSemanticPair){
                &pair.left->children[child - 1u],
                &pair.right->children[child - 1u],
                descend ? pair.left_syntax->expr.elems[child - 1u] : NULL,
                descend ? pair.right_syntax->expr.elems[child - 1u] : NULL};
        }
    }
    result = 1;
done:
    free(work);
    read->service_release(read->context, capacity * sizeof(*work));
    return result;
}

const PettaPlanNode *petta_plan_plain_snapshot(
    Arena *owner, const PettaPlanNode *source,
    PettaPlanSnapshotEntry *cache, size_t *cache_len, size_t cache_capacity,
    size_t node_limit) {
    if (!owner || !source || !cache || !cache_len ||
        *cache_len > cache_capacity || node_limit == 0u)
        return NULL;
    const PettaPlanNode **work = NULL;
    size_t len = 0u, cap = 0u, nodes = 0u;
    bool ok = petta_program_reserve((void **)&work, &cap, 1u, sizeof(*work));
    if (ok)
        work[len++] = source;
    while (ok && len) {
        const PettaPlanNode *node = work[--len];
        ok = nodes++ < node_limit && !node->deterministic_region &&
            !node->region_hole_program &&
            (node->child_count == 0u || node->children) &&
            node->child_count <= SIZE_MAX - len &&
            petta_program_reserve((void **)&work, &cap,
                len + node->child_count, sizeof(*work));
        for (CettaExprIndex i = 0u; ok && i < node->child_count; i++)
            work[len++] = &node->children[i];
    }
    free(work);
    uint64_t hash = 0u;
    if (!ok || !petta_plan_content_hash(source, &hash))
        return NULL;
    for (size_t i = 0u; i < *cache_len; i++) {
        if (cache[i].hash != hash)
            continue;
        int equal = petta_plan_content_equal(cache[i].plan, source);
        if (equal < 0)
            return NULL;
        if (equal)
            return cache[i].plan;
    }
    if (*cache_len == cache_capacity)
        return NULL;
    ArenaMark mark = arena_mark(owner);
    const PettaPlanNode *copy = petta_plan_copy_into(owner, source, true);
    if (!copy) {
        arena_reset(owner, mark);
        return NULL;
    }
    cache[(*cache_len)++] = (PettaPlanSnapshotEntry){hash, copy};
    return copy;
}

static bool petta_plan_binds_variable(
    const Atom *atom, const PettaPlanNode *plan, uint32_t depth) {
    if (atom->kind != ATOM_EXPR || depth > 256u ||
        plan->child_count != atom->expr.len || !atom_has_vars(atom))
        return false;
    if (petta_plan_let_of_variable(atom))
        return true;
    const Atom *bindings = petta_plan_let_star_bindings(atom);
    for (CettaExprIndex i = 0u; bindings && i < bindings->expr.len; i++) {
        if (petta_plan_binding_of_variable(bindings->expr.elems[i]))
            return true;
    }
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++) {
        if (petta_plan_binds_variable(atom->expr.elems[i], &plan->children[i],
                                      depth + 1u))
            return true;
    }
    return false;
}

const PettaPlanNode *petta_plan_of_scope(
    Arena *arena, const Atom *root, const PettaPlanNode *plan) {
    if (!arena || !root || !plan || !petta_plan_binds_variable(root, plan, 0u))
        return plan;
    const PettaPlanNode *copy = petta_plan_copy_into(arena, plan, true);
    if (!copy)
        return plan;
    petta_plan_mark_scopes(root, NULL, (PettaPlanNode *)copy);
    return copy;
}

static bool petta_program_grow_interned_plans(PettaProgram *program) {
    size_t capacity = program->interned_plan_cap
        ? program->interned_plan_cap * 2u : 64u;
    if (capacity < program->interned_plan_cap ||
        capacity > SIZE_MAX / sizeof(PettaPlanInternEntry))
        return false;
    PettaPlanInternEntry *table =
        calloc(capacity, sizeof(*table));
    if (!table)
        return false;
    for (size_t index = 0u;
         index < program->interned_plan_cap; index++) {
        PettaPlanInternEntry entry = program->interned_plans[index];
        if (!entry.plan)
            continue;
        size_t slot = (size_t)entry.hash & (capacity - 1u);
        while (table[slot].plan)
            slot = (slot + 1u) & (capacity - 1u);
        table[slot] = entry;
    }
    free(program->interned_plans);
    program->interned_plans = table;
    program->interned_plan_cap = capacity;
    return true;
}

static const PettaPlanNode *petta_program_intern_plan(
    PettaProgram *program, const PettaPlanNode *built, bool shared_children) {
    uint64_t hash = 0u;
    if (!petta_plan_content_hash(built, &hash))
        return NULL;
    if ((program->interned_plan_len + 1u) * 2u >
            program->interned_plan_cap &&
        !petta_program_grow_interned_plans(program)) {
        return NULL;
    }
    size_t mask = program->interned_plan_cap - 1u;
    size_t slot = (size_t)hash & mask;
    while (program->interned_plans[slot].plan) {
        const PettaPlanInternEntry *entry =
            &program->interned_plans[slot];
        if (entry->hash == hash) {
            int equal = petta_plan_content_equal(entry->plan, built);
            if (equal < 0)
                return NULL;
            if (equal)
                return entry->plan;
        }
        slot = (slot + 1u) & mask;
    }
    const PettaPlanNode *copy = NULL;
    if (shared_children) {
        /* The normalized children already belong to this immutable pool.
         * Copy their descriptors, retaining their shared descendants. */
        PettaPlanNode *root = arena_alloc(&program->plans, sizeof(*root));
        PettaPlanNode *children = built->child_count ? arena_alloc(
            &program->plans, sizeof(*children) * (size_t)built->child_count) : NULL;
        if (root && (!built->child_count || children)) {
            *root = *built;
            if (built->child_count)
                memcpy(children, built->children,
                    sizeof(*children) * (size_t)built->child_count);
            root->children = children;
            copy = root;
        }
    } else {
        copy = petta_plan_copy_into(&program->plans, built, true);
    }
    if (!copy)
        return NULL;
    program->interned_plans[slot] = (PettaPlanInternEntry){
        .hash = hash,
        .plan = copy,
    };
    program->interned_plan_len++;
    return copy;
}

bool petta_program_retains_plan(
        const PettaProgram *program, const PettaPlanNode *plan) {
    PETTA_PROGRAM_SECTION(program);
    return program && plan &&
        arena_has_live_span(&program->plans, plan, sizeof(*plan));
}

const PettaPlanNode *petta_program_keep_plan(
    PettaProgram *program, const PettaPlanNode *plan) {
    PETTA_PROGRAM_SECTION(program);
    return program && plan
        ? petta_program_intern_plan(program, plan, false) : NULL;
}

__attribute__((cold, noinline)) const PettaPlanNode *petta_program_project_computation(
        PettaProgram *program, const PettaPlanNode *source,
        CettaComputationPlan computation, bool dynamic, bool relation_head_admitted,
        const PettaPlanNode *const *children, CettaExprLen child_count) {
    if (!program || (child_count && !children) ||
        !cetta_expr_len_mul_fits_size(child_count, sizeof(PettaPlanNode)))
        return NULL;
    PETTA_PROGRAM_SECTION(program);
    CettaControlOperation operation = computation.control.operation;
    if (operation != CETTA_CONTROL_RETURN_VALUE && operation != CETTA_CONTROL_CONSTRUCT &&
        operation != CETTA_CONTROL_INVOKE && operation != CETTA_CONTROL_SEQUENCE &&
        operation != CETTA_CONTROL_BRANCH && operation != CETTA_CONTROL_FAILURE &&
        operation != CETTA_CONTROL_DISPATCH && operation != CETTA_CONTROL_FIRST_SUCCESS)
        return NULL;
    PettaPlanNode node = {
        .role = operation == CETTA_CONTROL_RETURN_VALUE ? PETTA_PLAN_VALUE
            : operation == CETTA_CONTROL_CONSTRUCT ? PETTA_PLAN_DATA
            : dynamic ? PETTA_PLAN_DYNAMIC_CALL : PETTA_PLAN_STATIC_CALL,
        .computation = computation,
        .literal_case_default = source && source->literal_case_default,
        .source_position = source ? source->source_position : 0u,
        .source_debit = source ? source->source_debit : 0u,
        .relation_head_admitted = relation_head_admitted,
        .extension_offered = source && source->extension_offered,
        .open_template_admitted = source && source->open_template_admitted,
        .dispatch_handler = dynamic || (source && source->dispatch_handler),
        .child_count = child_count,
    };
    if (operation == CETTA_CONTROL_RETURN_VALUE) {
        if (child_count)
            return NULL;
        node = petta_plan_value_projection(&node);
    } else if (operation == CETTA_CONTROL_CONSTRUCT) {
        /* Completed fields are value ports, but a pending written head
         * still has its live callability test. Only a source already held
         * as a value may discard that test along with its child plans. */
        bool ready = true;
        for (CettaExprIndex index = 0u; index < child_count; index++) {
            if (!children[index])
                return NULL;
            ready &= children[index]->role == PETTA_PLAN_VALUE;
        }
        if (ready && source && source->role == PETTA_PLAN_VALUE) {
            node = petta_plan_value_projection(&node);
            return petta_program_intern_plan(program, &node, true);
        }
        node.output = child_count ? PETTA_PLAN_OUTPUT_CONSTRUCTOR : PETTA_PLAN_OUTPUT_VALUE;
        if (source && source->role == PETTA_PLAN_DATA)
            node.execution = source->execution;
    } else {
        node.contains_call = true;
        if (operation == CETTA_CONTROL_FIRST_SUCCESS) {
            if (computation.control.source == CETTA_CONTROL_OPERAND_ABSENT ||
                (CettaExprIndex)computation.control.source + 1u >= child_count)
                return NULL;
            node.output = PETTA_PLAN_OUTPUT_CHILD;
            node.output_child = (CettaExprIndex)computation.control.source + 1u;
        } else if (operation == CETTA_CONTROL_SEQUENCE) {
            if (child_count != 4u ||
                !cetta_control_operation_binding_layout(computation.control, 1u))
                return NULL;
            node.output = PETTA_PLAN_OUTPUT_CHILD;
            node.output_child = 3u;
        } else if (operation == CETTA_CONTROL_INVOKE || operation == CETTA_CONTROL_DISPATCH) {
            /* Surviving calls retain observation/occurrence obligations.
             * Completed ports erase them through the value projection. */
            node.contains_cardinality_call = source && source->contains_cardinality_call;
            node.contains_deferred_occurrence_transport = source && source->contains_deferred_occurrence_transport;
            node.execution = relation_head_admitted ? PETTA_PLAN_EXEC_RELATION_SLOTS
                : source && source->role == PETTA_PLAN_STATIC_CALL ? source->execution
                : PETTA_PLAN_EXEC_GENERIC;
        }
    }
    PettaPlanNode *items = child_count ? malloc(sizeof(*items) * (size_t)child_count) : NULL;
    if (child_count && !items)
        return NULL;
    bool ok = true;
    for (CettaExprIndex index = 0u; index < child_count; index++) {
        if (!children[index]) { ok = false; break; }
        items[index] = *children[index];
        items[index].own_body = operation == CETTA_CONTROL_FIRST_SUCCESS &&
            index == node.output_child;
        node.contains_call |= items[index].contains_call;
        node.may_cut |= items[index].may_cut && !items[index].own_body;
        node.contains_cardinality_call |= items[index].contains_cardinality_call;
        node.contains_deferred_occurrence_transport |= items[index].contains_deferred_occurrence_transport;
    }
    node.children = items;
    const PettaPlanNode *projected = ok ? petta_program_intern_plan(program, &node, true) : NULL;
    free(items);
    return projected;
}

/* Renaming variables does not change control or callability facts.  Rebuild
 * positional code against the compiled syntax so no program retains a source
 * pointer from the authored representation. */
static const PettaPlanNode *petta_plan_rebind_frame_syntax(
        PettaProgram *program, Atom *syntax, const PettaPlanNode *source) {
    if (!program || !syntax || !source)
        return NULL;
    PettaPlanNode *root = arena_alloc(&program->plans, sizeof(*root));
    *root = *source;
    PettaPlanBuildItem *work = NULL;
    size_t len = 0u, cap = 0u;
    if (!petta_program_reserve((void **)&work, &cap, 1u, sizeof(*work)))
        return NULL;
    work[len++] = (PettaPlanBuildItem){.atom = syntax, .plan = root};
    bool ok = true;
    while (len && ok) {
        PettaPlanBuildItem item = work[--len];
        PettaPlanNode *node = item.plan;
        node->deterministic_region = NULL;
        node->region_hole_program = NULL;
        node->comparison[0] = node->comparison[1] = 0u;
        node->structural_binding = false;
        node->has_equation_variable_slot = false;
        node->equation_variable_slot = 0u;
        node->open_template_admitted = false;
        if (node->role == PETTA_PLAN_VALUE && node->child_count == 0u) {
            node->children = NULL;
            continue;
        }
        if (item.atom->kind != ATOM_EXPR ||
            (node->child_count == 0u && !atom_has_vars(item.atom))) {
            ok = node->child_count == 0u;
            node->children = NULL;
            continue;
        }
        CettaExprLen count = item.atom->expr.len;
        if (count != node->child_count ||
            !cetta_expr_len_mul_fits_size(count, sizeof(*node->children)) ||
            (size_t)count > SIZE_MAX - len ||
            !petta_program_reserve((void **)&work, &cap,
                                  len + (size_t)count, sizeof(*work))) {
            ok = false;
            break;
        }
        PettaPlanNode *children = count ? arena_alloc(
            &program->plans, sizeof(*children) * (size_t)count) : NULL;
        if (count)
            memcpy(children, node->children, sizeof(*children) * (size_t)count);
        node->children = children;
        for (CettaExprIndex child = 0u; child < count; child++)
            work[len++] = (PettaPlanBuildItem){
                .atom = item.atom->expr.elems[child], .plan = &children[child],
            };
    }
    free(work);
    if (!ok)
        return NULL;
    petta_plan_compile_deterministic_regions(program, syntax, root);
    petta_plan_compile_region_hole_programs(program, syntax, root);
    return root;
}

static bool petta_program_space_is_live(const PettaProgramSpace *space) {
    return space->space &&
           space->instance_id == space_instance_id(space->space);
}

static uint64_t petta_program_session_modules(void) {
    return eval_current_module_mask ? eval_current_module_mask() : 0u;
}

static CettaPettaPlanAuthority petta_program_plan_authority(void) {
    CettaPettaPlanAuthority authority = {0};
    if (eval_current_petta_plan_authority)
        eval_current_petta_plan_authority(&authority);
    return authority;
}

static bool petta_callability_copy(
    PettaCallabilityDomain *out, const PettaCallabilityDomain *source) {
    out->admits_any_head = source->admits_any_head;
    out->named_len = 0u;
    if (source->named_len == 0u)
        return true;
    if (!petta_program_reserve(
            (void **)&out->named_heads, &out->named_cap,
            source->named_len, sizeof(*out->named_heads))) {
        return false;
    }
    memcpy(out->named_heads, source->named_heads,
           sizeof(*out->named_heads) * source->named_len);
    out->named_len = source->named_len;
    return true;
}

/* Add the heads of the equations among atoms [from, to) of one space. */
static bool petta_program_scan_callability_atoms(
    const PettaProgram *program, const Space *space,
    CettaCount from, CettaCount to,
    PettaCallabilityDomain *callability) {
    for (CettaIndex atom_index = from; atom_index < to; atom_index++) {
        /* Only an atom shaped as a function definition names a head; data is skipped. */
        if (!space_occurrence_may_be_definition((Space *)space, atom_index, true))
            continue;
        Atom *lhs = NULL;
        SymbolId head = SYMBOL_ID_NONE;
        if (petta_program_equation_view(program,
                space_get_at64(space, atom_index),
                &lhs, NULL, &head)) {
            if (petta_equation_lhs_admits_any_named_head(lhs)) {
                callability->admits_any_head = true;
            } else if (head != SYMBOL_ID_NONE) {
                if (!petta_callability_insert_named(callability, head))
                    return false;
                if (__builtin_expect(
                        space_may_have_equational_aliases(space), 0) &&
                    (program->admitted_rule_forms &
                     CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) &&
                    space_alias_head_in_carrier_slow((Space *)space, head)) {
                    SymbolId *aliases = NULL;
                    size_t alias_count = 0u;
                    (void)space_alias_collect_symbol_class(
                        (Space *)space, head, &aliases, &alias_count);
                    for (size_t a = 0u; a < alias_count; a++) {
                        if (aliases[a] != head &&
                            !petta_callability_insert_named(
                                callability, aliases[a])) {
                            free(aliases);
                            return false;
                        }
                    }
                    free(aliases);
                }
            }
        }
    }
    return true;
}

static PettaCallabilityScan petta_program_callability_scan_of(
    const PettaProgramSpace *space) {
    PettaCallabilityScan scan = {0};
    if (petta_program_space_is_live(space)) {
        scan.equations = space_equation_token(space->space);
        scan.equational_revision = space_equational_revision(space->space);
        scan.read = space_read_token(space->space);
        scan.scanned_atoms = space_rule_occurrences64(space->space);
        scan.composed = space_has_dependencies(space->space);
    }
    return scan;
}

/* ── What the program's spaces define ──────────────────────────────────── */

static void petta_program_space_free_definitions(PettaProgramSpace *entry) {
    free(entry->definitions.heads.named_heads);
    free(entry->definitions.aliases);
    entry->definitions = (PettaSpaceDefinitions){0};
}

/* The table was read while the space stood as it does now. */
static bool petta_space_definitions_current(const PettaProgramSpace *entry) {
    const PettaCallabilityScan *scan = &entry->definitions.scan;
    return entry->definitions.read &&
        space_equation_token_matches_live_space(scan->equations, entry->space) &&
        scan->equational_revision == space_equational_revision(entry->space);
}

static bool petta_space_defines_heads(
        const PettaSpaceDefinitions *definitions) {
    return definitions->heads.admits_any_head ||
        definitions->heads.named_len != 0u || definitions->alias_len != 0u;
}

/* The space is in the middle of another thread's step, which has changed it
 * and settles its table when it ends.  The program's lock is held, so that
 * step cannot have ended since. */
static bool petta_space_in_anothers_step(const PettaProgramSpace *entry) {
    return CETTA_COORDINATION_ACTIVE() &&
        cetta_guard_written_elsewhere(&entry->space->guard);
}

typedef struct {
    SymbolId **aliases;
    size_t *len, *cap;
    bool ok;
} PettaAliasRead;

static bool petta_alias_class_read(const SymbolId *members, size_t count,
                                   void *opaque) {
    PettaAliasRead *read = opaque;
    if (!members || count < 2u)
        return true;
    if (!petta_program_reserve((void **)read->aliases, read->cap,
                               *read->len + count + 1u,
                               sizeof(**read->aliases))) {
        read->ok = false;
        return false;
    }
    memcpy(*read->aliases + *read->len, members, count * sizeof(*members));
    *read->len += count;
    (*read->aliases)[(*read->len)++] = SYMBOL_ID_NONE;
    return true;
}

/* A class with one callable head makes every head in it callable. */
static bool petta_callability_close_aliases(
        PettaCallabilityDomain *callability,
        const SymbolId *aliases, size_t len) {
    bool ok = true;
    for (size_t from = 0u; ok && from < len;) {
        size_t to = from;
        bool admitted = false;
        for (; aliases[to] != SYMBOL_ID_NONE; to++)
            admitted = admitted ||
                petta_callability_contains_named(callability, aliases[to]);
        for (size_t i = from; ok && admitted && i < to; i++)
            ok = petta_callability_insert_named(callability, aliases[i]);
        from = to + 1u;
    }
    return ok;
}

static bool petta_program_reads_aliases(
        const PettaProgram *program, const Space *space) {
    return (program->admitted_rule_forms &
            CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) &&
        __builtin_expect(space_may_have_equational_aliases(space), 0);
}

/* The table is one of those that the program's callability is made of.  What
 * a transaction's image of a space defines is for the transaction alone. */
static bool petta_space_definitions_shared(
        const PettaProgram *program, const PettaProgramSpace *entry) {
    for (size_t index = 0u; index < program->space_len; index++)
        if (&program->spaces[index] == entry)
            return true;
    return false;
}

/* Read what ENTRY's space defines; the calling thread may read the space.
 * When it only grew, the atoms scanned before stand, only the appended ones
 * are read, and the union gains their heads.  A module is read here only if
 * the program has no catalog, and so no table, for it. */
static bool petta_space_definitions_read(
        PettaProgram *program, PettaProgramSpace *entry) {
    PettaSpaceDefinitions *definitions = &entry->definitions;
    const Space *space = entry->space;
    bool shared = petta_space_definitions_shared(program, entry);
    const PettaCallabilityScan before = definitions->scan;
    PettaCallabilityScan now = petta_program_callability_scan_of(entry);
    bool grown = definitions->read && !before.composed &&
        before.read.space == space &&
        space_read_token_prefix_intact(before.read) &&
        now.read.base_dependency_epoch == before.read.base_dependency_epoch &&
        now.scanned_atoms >= before.scanned_atoms;
    PettaCallabilityDomain heads = {0};
    bool ok = petta_program_scan_callability_atoms(
        program, space, grown ? before.scanned_atoms : 0u,
        now.scanned_atoms, &heads);
    uint32_t modules = grown ? 0u : space_dependency_count(space);
    for (uint32_t i = 0u; ok && i < modules; i++) {
        const Space *module = space_dependency_at(space, i);
        const PettaProgramSpace *own = petta_program_find_space(program, module);
        if (!module || (own && petta_program_space_is_live(own)))
            continue;
        now.composed = true;
        ok = petta_program_scan_callability_atoms(
            program, module, 0u, space_rule_occurrences64(module), &heads);
    }
    SymbolId *aliases = NULL;
    size_t alias_len = 0u, alias_cap = 0u;
    if (petta_program_reads_aliases(program, space)) {
        PettaAliasRead read = {&aliases, &alias_len, &alias_cap, ok};
        if (ok)
            (void)space_alias_visit_symbol_classes(
                (Space *)space, petta_alias_class_read, &read);
        ok = read.ok;
    }
    if (!ok) {
        free(heads.named_heads);
        free(aliases);
        definitions->read = false;
        if (shared)
            program->callability_cache_valid = false;
        return false;
    }
    bool aliased = alias_len != definitions->alias_len ||
        (alias_len && memcmp(aliases, definitions->aliases,
                             alias_len * sizeof(*aliases)) != 0);
    bool changed = false;
    if (grown) {
        PettaCallabilityDomain *both[] = {&definitions->heads,
            shared && program->callability_cache_valid &&
                    !program->callability_aliased
                ? &program->callability_cache : NULL};
        changed = heads.admits_any_head && !definitions->heads.admits_any_head;
        for (size_t i = 0u; i < heads.named_len; i++)
            changed = changed || !petta_callability_contains_named(
                &definitions->heads, heads.named_heads[i]);
        for (size_t to = 0u; ok && changed && to < 2u; to++) {
            if (!both[to])
                continue;
            both[to]->admits_any_head |= heads.admits_any_head;
            for (size_t i = 0u; ok && i < heads.named_len; i++)
                ok = petta_callability_insert_named(both[to],
                                                    heads.named_heads[i]);
        }
        free(heads.named_heads);
        if (changed && both[1])
            program->callability_epoch++;
        if (shared && (!ok || (changed && !both[1]) || aliased))
            program->callability_cache_valid = false;
    } else {
        changed = heads.admits_any_head != definitions->heads.admits_any_head ||
            heads.named_len != definitions->heads.named_len ||
            (heads.named_len &&
             memcmp(heads.named_heads, definitions->heads.named_heads,
                    heads.named_len * sizeof(*heads.named_heads)) != 0);
        free(definitions->heads.named_heads);
        definitions->heads = heads;
        if (shared && (changed || aliased))
            program->callability_cache_valid = false;
    }
    free(definitions->aliases);
    definitions->aliases = aliases;
    definitions->alias_len = alias_len;
    definitions->alias_cap = alias_cap;
    definitions->scan = now;
    definitions->read = ok;
    return ok;
}

/* The caller has read all of the space and found no equation. */
static void petta_space_definitions_none(
        PettaProgram *program, PettaProgramSpace *entry) {
    if (space_has_dependencies(entry->space) ||
        petta_program_reads_aliases(program, entry->space))
        return;
    if (petta_space_defines_heads(&entry->definitions))
        program->callability_cache_valid = false;
    entry->definitions.heads.admits_any_head = false;
    entry->definitions.heads.named_len = 0u;
    entry->definitions.alias_len = 0u;
    entry->definitions.scan = petta_program_callability_scan_of(entry);
    entry->definitions.read = true;
}

/* Bring one table up to date, unless the space is in another thread's step.
 * Every step settles its tables, so a table is found stale only outside a
 * concurrent scope or for a space no step of this program has written. */
static bool petta_space_definitions_refresh(
        PettaProgram *program, PettaProgramSpace *entry) {
    if (petta_space_definitions_current(entry))
        return true;
    __attribute__((cleanup(cetta_guard_section_close)))
    CettaGuardSection reading = {0};
    uint32_t cover = space_look_cover();
    bool held = space_guard_section_try_observe(&reading, entry->space);
    space_look_uncover(&cover);
    if (!held)
        return true;
    /* A step rests on what is defined there, not on the other atoms, and an
     * answer not even on that: it says how code is planned. */
    CETTA_LOOK_FOR_NEWS(planning);
    space_look_ask_definitions(entry->space);
    CETTA_LOOK_COVER(definitions);
    return petta_space_definitions_read(program, entry);
}

/* The calling thread's own step has changed the space. */
static bool petta_space_in_own_step(const PettaProgramSpace *entry) {
    return CETTA_COORDINATION_ACTIVE() &&
        cetta_guard_held(&entry->space->guard, CETTA_GUARD_WRITE) &&
        !petta_space_definitions_current(entry);
}

static int petta_symbol_id_compare(const void *left, const void *right) {
    SymbolId a = *(const SymbolId *)left, b = *(const SymbolId *)right;
    return a < b ? -1 : a > b ? 1 : 0;
}

/* Add the heads of LEN tables to CALLABILITY, then close it under their
 * alias classes. */
static bool petta_callability_unite(
        PettaCallabilityDomain *callability,
        const PettaSpaceDefinitions *const *tables, size_t len) {
    size_t total = callability->named_len;
    for (size_t i = 0u; i < len; i++) {
        if (tables[i]->heads.named_len > SIZE_MAX - total)
            return false;
        total += tables[i]->heads.named_len;
        callability->admits_any_head |= tables[i]->heads.admits_any_head;
    }
    if (total != callability->named_len) {
        if (!petta_program_reserve((void **)&callability->named_heads,
                                   &callability->named_cap, total,
                                   sizeof(*callability->named_heads)))
            return false;
        for (size_t i = 0u; i < len; i++) {
            const PettaCallabilityDomain *heads = &tables[i]->heads;
            if (heads->named_len)
                memcpy(callability->named_heads + callability->named_len,
                       heads->named_heads,
                       heads->named_len * sizeof(*heads->named_heads));
            callability->named_len += heads->named_len;
        }
        qsort(callability->named_heads, callability->named_len,
              sizeof(*callability->named_heads), petta_symbol_id_compare);
        size_t kept = 1u;
        for (size_t i = 1u; i < callability->named_len; i++)
            if (callability->named_heads[i] !=
                callability->named_heads[kept - 1u])
                callability->named_heads[kept++] = callability->named_heads[i];
        callability->named_len = kept;
    }
    bool ok = true;
    for (size_t i = 0u; ok && i < len && !callability->admits_any_head; i++)
        ok = petta_callability_close_aliases(
            callability, tables[i]->aliases, tables[i]->alias_len);
    return ok;
}

static bool petta_program_private_space_append(PettaProgram *program,
        Space ***spaces, size_t *len, size_t *cap, Space *source) {
    Space *space = petta_program_private_map(program, source);
    if (!space) return true;
    for (size_t i = 0u; i < *len; i++)
        if ((*spaces)[i] == space) return true;
    if (!petta_program_reserve((void **)spaces, cap, *len + 1u, sizeof(**spaces)))
        return false;
    (*spaces)[(*len)++] = space;
    return true;
}

/* A temporary effective program view, never installed in the shared catalog
 * or callability cache. Include type-only and newly created private Spaces. */
static bool petta_program_private_spaces(PettaProgram *program,
        Space ***out, size_t *length) {
    Space **spaces = NULL;
    size_t len = 0u, cap = 0u;
    for (size_t i = 0u; i < program->space_len; i++) {
        const PettaProgramSpace *entry = &program->spaces[i];
        if (petta_program_space_is_live(entry) &&
            !petta_program_private_space_append(program, &spaces, &len, &cap,
                                               (Space *)entry->space)) goto fail;
    }
    for (const PettaProgramPrivateScope *scope = petta_private_scope;
         scope; scope = scope->previous) {
        if (scope->program != program || !scope->image_at) continue;
        for (size_t i = 0u;; i++) {
            Space *image = scope->image_at(scope->context, i);
            if (!image) break;
            if (!petta_program_private_space_append(program, &spaces, &len, &cap, image))
                goto fail;
        }
    }
    *out = spaces; *length = len;
    return true;
fail:
    free(spaces);
    return false;
}

/* From IMAGE on, the next one that the calling thread sees and that defines,
 * or has defined, something else than the space it is a copy of. */
static const PettaTransactionCatalog *petta_program_redefined_image(
        const PettaProgram *program, const PettaTransactionCatalog *image) {
    for (; image; image = image->next)
        if ((!space_equation_token_is_current(image->made) ||
             !space_equation_token_is_current(image->source) ||
             (!image->known && image->catalog.equation_len)) &&
            petta_program_private_catalog(program, image->catalog.space) == image)
            break;
    return image;
}

/* The program clock as it stands for the calling thread.  Whoever reads the
 * same sees the same definitions, so a plan stamped with it holds for him.
 * It is the public clock, also in a transaction whose images define what
 * their spaces do.  One that has changed a definition sees a program of its
 * own and goes by a clock of its own, above every public one: nobody else,
 * and no later transaction, ever reads the same.  The program's lock is held. */
#define PETTA_OWN_CLOCK (UINT64_C(1) << 63)
static uint64_t petta_program_clock(PettaProgram *program) {
    const uint64_t public_clock = space_global_program_epoch();
    if (__builtin_expect(!program->private_catalogs, 1))
        return public_clock;
    PettaTransactionCatalog *first = petta_program_first_image(program);
    if (!first)
        return public_clock;
    if (first->public_clock != public_clock) {
        first->public_clock = public_clock;
        first->clock = petta_program_redefined_image(program, program->private_catalogs)
            ? PETTA_OWN_CLOCK + program->own_clock_readings++ : public_clock;
    }
    return first->clock;
}

/* The tables, the predeclared generation and the session's modules still
 * are what the program's callability was formed from. */
static bool petta_program_callability_cache_current(
    const PettaProgram *program) {
    if (petta_program_has_private_images(program) ||
        !program->callability_cache_valid ||
        program->callability_cache_predeclared_generation !=
            program->predeclared_generation ||
        program->callability_cache_modules !=
            petta_program_session_modules()) {
        return false;
    }
    for (size_t index = 0u; index < program->space_len; index++) {
        const PettaProgramSpace *entry = &program->spaces[index];
        if (!petta_program_space_is_live(entry)) {
            if (petta_space_defines_heads(&entry->definitions))
                return false;
            continue;
        }
        if (!petta_space_definitions_current(entry) &&
            !petta_space_in_anothers_step(entry))
            return false;
    }
    return true;
}

/* Form the program's callability again from the tables, if one of them, the
 * predeclared heads or the session's modules changed.  `*own` tells whether
 * the calling thread is itself in a step that changed definitions: the
 * others see those when it ends, it must see them now. */
static bool petta_program_refresh_callability(
        PettaProgram *program, bool *own) {
    *own = false;
    for (size_t index = 0u; index < program->space_len; index++) {
        PettaProgramSpace *entry = &program->spaces[index];
        if (!petta_program_space_is_live(entry)) {
            if (petta_space_defines_heads(&entry->definitions))
                program->callability_cache_valid = false;
            petta_program_space_free_definitions(entry);
        } else if (petta_space_in_own_step(entry)) {
            *own = true;
        } else if (!petta_space_definitions_refresh(program, entry)) {
            return false;
        }
    }
    uint64_t modules = petta_program_session_modules();
    if (program->callability_cache_modules != modules) {
        program->callability_cache_modules = modules;
        program->callability_epoch++;
    }
    if (program->callability_cache_valid &&
        program->callability_cache_predeclared_generation ==
            program->predeclared_generation)
        return true;
    const PettaSpaceDefinitions **tables = program->space_len
        ? cetta_malloc(program->space_len * sizeof(*tables)) : NULL;
    if (program->space_len && !tables) {
        program->callability_cache_valid = false;
        return false;
    }
    size_t len = 0u;
    program->callability_aliased = false;
    for (size_t index = 0u; index < program->space_len; index++) {
        const PettaSpaceDefinitions *table =
            &program->spaces[index].definitions;
        if (!table->read)
            continue;
        tables[len++] = table;
        program->callability_aliased |= table->alias_len != 0u;
    }
    PettaCallabilityDomain formed = {0};
    bool ok = petta_callability_copy(&formed, &program->predeclared_callability) &&
        petta_callability_unite(&formed, tables, len);
    free(tables);
    if (!ok) {
        free(formed.named_heads);
        program->callability_cache_valid = false;
        return false;
    }
    PettaCallabilityDomain *known = &program->callability_cache;
    if (!program->callability_epoch ||
        formed.admits_any_head != known->admits_any_head ||
        formed.named_len != known->named_len ||
        (formed.named_len &&
         memcmp(formed.named_heads, known->named_heads,
                formed.named_len * sizeof(*formed.named_heads)) != 0))
        program->callability_epoch++;
    free(known->named_heads);
    *known = formed;
    program->callability_cache_predeclared_generation =
        program->predeclared_generation;
    program->callability_cache_valid = true;
    return true;
}

/* The program as a transaction sees it: its own images of the spaces it
 * wrote, and the others. */
static bool petta_program_private_callability(
        PettaProgram *program, PettaCallabilityDomain *callability) {
    Space **spaces = NULL;
    size_t count = 0u;
    bool ok = petta_callability_copy(callability, &program->predeclared_callability) &&
        petta_program_private_spaces(program, &spaces, &count);
    const PettaSpaceDefinitions **tables =
        count ? cetta_malloc(count * sizeof(*tables)) : NULL;
    PettaProgramSpace *uncatalogued =
        count ? calloc(count, sizeof(*uncatalogued)) : NULL;
    ok = ok && (!count || uncatalogued);
    size_t len = 0u;
    for (size_t i = 0u; ok && i < count; i++) {
        PettaProgramSpace *entry = petta_program_find_space(program, spaces[i]);
        if (!entry || !petta_program_space_is_live(entry)) {
            entry = &uncatalogued[i];
            entry->space = spaces[i];
            entry->instance_id = space_instance_id(spaces[i]);
        }
        ok = petta_space_definitions_refresh(program, entry);
        if (entry->definitions.read)
            tables[len++] = &entry->definitions;
    }
    ok = ok && petta_callability_unite(callability, tables, len);
    for (size_t i = 0u; uncatalogued && i < count; i++)
        petta_program_space_free_definitions(&uncatalogued[i]);
    free(uncatalogued);
    free(tables);
    free(spaces);
    return ok;
}

/* The program's callability, borrowed while the program's lock is held, or
 * formed in `scratch`, which the caller frees: it holds what a step of the
 * calling thread that has not ended has changed, which no clock tells. */
static bool petta_program_callability_view(PettaProgram *program,
        PettaCallabilityDomain *scratch, const PettaCallabilityDomain **view) {
    if (!program || !scratch || !view)
        return false;
    const uint64_t clock = petta_program_clock(program);
    if (clock >= PETTA_OWN_CLOCK) {
        PettaTransactionCatalog *first = petta_program_first_image(program);
        *view = &first->names;
        if (first->names_clock == clock)
            return true;
        PettaCallabilityDomain names = {0};
        if (!petta_program_private_callability(program, &names)) {
            free(names.named_heads);
            return false;
        }
        free(first->names.named_heads);
        first->names = names;
        first->names_clock = clock;
        return true;
    }
    bool own = false;
    if (!petta_program_refresh_callability(program, &own))
        return false;
    *view = &program->callability_cache;
    if (!own)
        return true;
    *view = scratch;
    bool ok = petta_callability_copy(scratch, &program->callability_cache);
    for (size_t index = 0u; ok && index < program->space_len; index++) {
        const PettaProgramSpace *entry = &program->spaces[index];
        if (petta_program_space_is_live(entry) &&
            petta_space_in_own_step(entry))
            ok = petta_program_scan_callability_atoms(
                program, entry->space, 0u,
                space_rule_occurrences64(entry->space), scratch);
    }
    return ok;
}

/* The same in a domain of the caller's own, whose storage it frees. */
static bool petta_program_collect_callability(
    PettaProgram *program, PettaCallabilityDomain *callability) {
    const PettaCallabilityDomain *view = NULL;
    return petta_program_callability_view(program, callability, &view) &&
        (view == callability || petta_callability_copy(callability, view));
}

/* A step that changed what SPACES define ends, still holding them. */
void petta_program_settle(PettaProgram *program, Space *const *spaces,
                          size_t count) {
    if (!program || atomic_load_explicit(&program->closed, memory_order_acquire))
        return;
    PETTA_PROGRAM_SECTION(program);
    for (size_t i = 0u; i < count; i++) {
        PettaProgramSpace *entry = petta_program_find_space(program, spaces[i]);
        /* A module without a catalog is part of its importers' tables,
         * which this step does not hold: it gets one of its own. */
        if (!entry && spaces[i]->importer_count != 0u)
            entry = petta_program_ensure_space(program, spaces[i]);
        if (entry && !petta_space_definitions_current(entry))
            (void)petta_space_definitions_read(program, entry);
    }
}

/* Branches are about to share the program: from here on each step settles
 * what it changes, beginning with tables that are up to date. */
void petta_program_begin_sharing(PettaProgram *program) {
    if (!program)
        return;
    PETTA_PROGRAM_SECTION(program);
    PettaCallabilityDomain scratch = {0};
    const PettaCallabilityDomain *view = NULL;
    (void)petta_program_callability_view(program, &scratch, &view);
    free(scratch.named_heads);
}

static PettaProgramSpace *petta_program_find_space(
    PettaProgram *program, const Space *space) {
    if (!program || !space)
        return NULL;
    PettaTransactionCatalog *private = petta_program_private_catalog(program, space);
    if (private) return &private->catalog;
    uint64_t instance = space_instance_id(space);
    for (size_t index = 0u;
         index < program->space_len; index++) {
        PettaProgramSpace *candidate =
            &program->spaces[index];
        if (candidate->space == space &&
            candidate->instance_id == instance) {
            return candidate;
        }
    }
    return NULL;
}

bool petta_program_revision_view_retain(
        PettaProgramRevisionView *view) {
    if (!view)
        return false;
    uint32_t references = atomic_load_explicit(
        &view->references, memory_order_relaxed);
    for (;;) {
        if (references == 0u || references == UINT32_MAX)
            return false;
        if (atomic_compare_exchange_weak_explicit(
                &view->references, &references, references + 1u,
                memory_order_relaxed, memory_order_relaxed)) {
            return true;
        }
    }
}

static void petta_program_revision_view_destroy(
        PettaProgramRevisionView *view) {
    if (!view)
        return;
    free(view->source_equations);
    petta_program_space_clear_head_index(&view->catalog);
    free(view->catalog.equations);
    free(view);
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_AUTHORITY_DESTROY);
}

void petta_program_revision_view_free(
        PettaProgramRevisionView *view) {
    if (!view)
        return;
    uint32_t prior = atomic_fetch_sub_explicit(
        &view->references, 1u, memory_order_acq_rel);
    if (prior == 0u)
        abort();
    if (prior == 1u) {
        atomic_thread_fence(memory_order_acquire);
        petta_program_revision_view_destroy(view);
    }
}

typedef enum {
    PETTA_REVISION_VIEW_INVALIDATE_CATALOG,
    PETTA_REVISION_VIEW_INVALIDATE_SOURCE_KEY,
    PETTA_REVISION_VIEW_INVALIDATE_DISPOSE,
} PettaRevisionViewInvalidationReason;

static void petta_program_space_invalidate_revision_view(
        PettaProgramSpace *entry,
        PettaRevisionViewInvalidationReason reason) {
    if (!entry || !entry->revision_view)
        return;
    PettaProgramRevisionView *retired = entry->revision_view;
    entry->revision_view = NULL;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_AUTHORITY_INVALIDATE);
    switch (reason) {
    case PETTA_REVISION_VIEW_INVALIDATE_CATALOG:
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_AUTHORITY_INVALIDATE_CATALOG);
        break;
    case PETTA_REVISION_VIEW_INVALIDATE_SOURCE_KEY:
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_AUTHORITY_INVALIDATE_SOURCE_KEY);
        break;
    case PETTA_REVISION_VIEW_INVALIDATE_DISPOSE:
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_AUTHORITY_INVALIDATE_DISPOSE);
        break;
    default:
        abort();
    }
    petta_program_revision_view_free(retired);
}

/* One authority owns every authored-equation catalog transition.  The
 * generation is part of the immutable-view key even when the backing Space
 * revision also changes; this keeps internal catalog publication explicit
 * and makes cache invalidation independent of caller protocol. */
static void petta_program_space_commit_catalog_mutation_for_head(
        PettaProgramSpace *entry, SymbolId head) {
    if (!entry)
        return;
    if (entry->catalog_generation != UINT64_MAX)
        entry->catalog_generation++;
    petta_program_space_invalidate_revision_view(
        entry, PETTA_REVISION_VIEW_INVALIDATE_CATALOG);
    petta_program_space_evict_candidate_snapshot(entry, head);
}

static void petta_program_space_commit_catalog_mutation(
        PettaProgramSpace *entry) {
    petta_program_space_commit_catalog_mutation_for_head(entry, SYMBOL_ID_NONE);
}

static void petta_program_space_clear_type_families(PettaProgramSpace *entry) {
    for (size_t i = 0u; i < entry->type_family_len; i++) {
        free(entry->type_families[i].calls);
        free(entry->type_families[i].arities);
    }
    if (entry->type_families_current)
        arena_free(&entry->type_family_storage);
    free(entry->type_families);
    entry->type_families = NULL;
    entry->type_family_len = entry->type_family_cap = 0u;
    entry->type_families_current = false;
}

static void petta_program_space_dispose_catalog(
        PettaProgramSpace *entry) {
    if (!entry)
        return;
    petta_program_space_invalidate_revision_view(
        entry, PETTA_REVISION_VIEW_INVALIDATE_DISPOSE);
    petta_program_space_clear_head_index(entry);
    petta_program_space_clear_candidate_snapshots(entry);
    petta_program_space_clear_type_families(entry);
    free(entry->equations);
    entry->equations = NULL;
    entry->equation_len = 0u;
    entry->equation_cap = 0u;
    entry->ordinary_len = 0u;
}

static size_t petta_program_space_pending_lower_bound(
        const PettaProgramSpace *entry, SymbolId head) {
    size_t low = 0u;
    size_t high = entry->pending_head_len;
    while (low < high) {
        size_t middle = low + (high - low) / 2u;
        if (entry->pending_heads[middle].head < head)
            low = middle + 1u;
        else
            high = middle;
    }
    return low;
}

static bool petta_program_space_pending(
        const PettaProgramSpace *entry, SymbolId head) {
    size_t index = petta_program_space_pending_lower_bound(entry, head);
    return index < entry->pending_head_len &&
        entry->pending_heads[index].head == head;
}

static bool petta_program_space_declare_pending(PettaProgramSpace *entry,
        SymbolId head, uint64_t generation, uint64_t *pending_generation) {
    (void)symbol_pin(g_symbols, head);
    size_t index = petta_program_space_pending_lower_bound(entry, head);
    if (index < entry->pending_head_len &&
        entry->pending_heads[index].head == head) {
        PettaPendingHead *pending = &entry->pending_heads[index];
        if (pending->count == SIZE_MAX)
            return false;
        pending->count++;
        *pending_generation = pending->generation;
        return true;
    }
    if (!petta_program_reserve(
            (void **)&entry->pending_heads, &entry->pending_head_cap,
            entry->pending_head_len + 1u, sizeof(*entry->pending_heads)))
        return false;
    memmove(entry->pending_heads + index + 1u, entry->pending_heads + index,
            sizeof(*entry->pending_heads) *
                (entry->pending_head_len - index));
    entry->pending_heads[index] = (PettaPendingHead){head, 1u, generation};
    *pending_generation = generation;
    entry->pending_head_len++;
    return true;
}

/* An equation with `head` was added to the space or removed from it: SWI-
 * PeTTa's registration of the head no longer waits on it. */
static void petta_program_space_settle_pending(
        PettaProgramSpace *entry, SymbolId head) {
    if (!entry || entry->pending_head_len == 0u)
        return;
    size_t index = petta_program_space_pending_lower_bound(entry, head);
    if (index >= entry->pending_head_len ||
        entry->pending_heads[index].head != head)
        return;
    memmove(entry->pending_heads + index, entry->pending_heads + index + 1u,
            sizeof(*entry->pending_heads) *
                (entry->pending_head_len - index - 1u));
    entry->pending_head_len--;
}

/* An intervening equation may have settled this wait and a different
 * document may since have announced the head again. */
static void petta_program_space_retract_pending(PettaProgramSpace *entry,
        SymbolId head, uint64_t generation) {
    size_t i = petta_program_space_pending_lower_bound(entry, head);
    if (i < entry->pending_head_len && entry->pending_heads[i].head == head &&
        entry->pending_heads[i].generation == generation && !--entry->pending_heads[i].count)
        petta_program_space_settle_pending(entry, head);
}

static void petta_program_space_free_pending(PettaProgramSpace *entry) {
    cetta_gslt_u32_index_free_v1(&entry->signatures.heads);
    free(entry->signatures.rows);
    entry->signatures = (PettaSignatures){0};
    cetta_u64_index_free(&entry->table_signatures);
    free(entry->table_bases);
    entry->table_bases = NULL;
    entry->table_basis_len = 0u;
    entry->table_basis_cap = 0u;
    free(entry->pending_heads);
    entry->pending_heads = NULL;
    entry->pending_head_len = 0u;
    entry->pending_head_cap = 0u;
}

/* TO declares ahead what FROM does; false when storage is refused. */
static bool petta_program_space_copy_pending(
        PettaProgramSpace *to, const PettaProgramSpace *from) {
    petta_program_space_free_pending(to);
    if (!cetta_gslt_u32_index_copy_v1(&to->signatures.heads, &from->signatures.heads) ||
        !petta_program_reserve((void **)&to->signatures.rows, &to->signatures.cap,
            from->signatures.len, sizeof(*to->signatures.rows)) ||
        !petta_program_reserve(
            (void **)&to->pending_heads, &to->pending_head_cap,
            from->pending_head_len, sizeof(*to->pending_heads))) {
        petta_program_space_free_pending(to);
        return false;
    }
    if (from->signatures.len)
        memcpy(to->signatures.rows, from->signatures.rows,
               from->signatures.len * sizeof(*to->signatures.rows));
    to->signatures.len = from->signatures.len;
    if (from->pending_head_len)
        memcpy(to->pending_heads, from->pending_heads,
               from->pending_head_len * sizeof(*to->pending_heads));
    to->pending_head_len = from->pending_head_len;
    return true;
}

/* TO takes over what FROM declares ahead, without allocating. */
static void petta_program_space_move_pending(
        PettaProgramSpace *to, PettaProgramSpace *from) {
    petta_program_space_free_pending(to);
    to->signatures = from->signatures;
    to->pending_heads = from->pending_heads;
    to->pending_head_len = from->pending_head_len;
    to->pending_head_cap = from->pending_head_cap;
    from->signatures = (PettaSignatures){0};
    from->pending_heads = NULL;
    from->pending_head_len = from->pending_head_cap = 0u;
}

static bool petta_program_space_reserve_equation(
        PettaProgramSpace *entry) {
    return entry && petta_program_reserve(
        (void **)&entry->equations, &entry->equation_cap,
        entry->equation_len + 1u, sizeof(*entry->equations));
}

static void petta_program_space_append_reserved_equation(
        PettaProgramSpace *entry, PettaProgramEquation equation) {
    if (!entry || entry->equation_len >= entry->equation_cap)
        abort();
#if !CETTA_MANAGED_SYMBOLS
    atom_pin_syntax_symbols(equation.equation);
#endif
    /* Only the callable head is a numeric catalogue key. Body values remain
     * owned by their syntax/plan arenas; registering them would turn retained
     * data into process-lifetime vocabulary. Known nested calls already have
     * identities, while unknown spelled heads can observe later registration. */
    (void)symbol_pin(g_symbols, equation.head);
    size_t record_index = entry->equation_len++;
    entry->equations[record_index] = equation;
    if (equation.translation && equation.translation->pending)
        entry->watches_translations = true;
    petta_program_space_settle_pending(entry, equation.head);
    if (!entry->head_index_dirty &&
        !petta_program_space_head_index_append(
            entry, equation.head, record_index)) {
        entry->head_index_dirty = true;
    }
    /* Invalidate the appended head bucket's cached plan stamp (if any). */
    if (!entry->head_index_dirty && equation.head != SYMBOL_ID_NONE) {
        size_t bucket_index = petta_program_head_bucket_lower_bound(
            entry, equation.head);
        if (bucket_index < entry->head_bucket_len &&
            entry->head_buckets[bucket_index].head == equation.head) {
            if (entry->head_buckets[bucket_index].plan_stamp) {
                entry->head_buckets[bucket_index].plan_stamp->head_stamp.active = 0u;
                entry->head_buckets[bucket_index].plan_stamp->valid = false;
            }
            entry->head_buckets[bucket_index].plan_clock_valid = false;
        }
    }
    petta_program_space_commit_catalog_mutation_for_head(entry, equation.head);
}

bool petta_program_constant_is_data(PettaProgram *program, const Atom *atom) {
    if (!petta_plan_constant_candidate(program, atom) ||
        atom->expr.len == 0u)
        return false;
    if (atom_is_list_form(atom) || petta_semantics_is_canonical_closure(atom))
        return true;
    if (atom_structural_has_rational(atom))
        return false;
    PETTA_PROGRAM_SECTION(program);
    PettaCallabilityDomain scratch = {0};
    const PettaCallabilityDomain *callability = NULL;
    PettaDataReader reader = {0};
    ArenaMark mark = arena_mark(&program->transient_scratch);
    bool data =
        petta_program_callability_view(program, &scratch, &callability) &&
        petta_data_read(&reader, &program->transient_scratch, callability,
                        atom, NULL, 0u) != NULL;
    arena_reset(&program->transient_scratch, mark);
    petta_data_reader_free(&reader);
    free(scratch.named_heads);
    return data;
}

/* Take records out of the index of functions; the later ones move up. GONE
 * holds their places in rising order. */
static void petta_program_space_head_index_remove(
        PettaProgramSpace *entry, const size_t *gone, size_t count) {
    size_t ordinary = entry->ordinary_len;
    for (size_t g = 0u; g < count && gone[g] < ordinary; g++)
        entry->ordinary_len--;
    for (size_t b = 0u; !entry->head_index_dirty && b < entry->head_bucket_len; b++) {
        PettaProgramHeadBucket *bucket = &entry->head_buckets[b];
        size_t kept = 0u, noted = bucket->noted;
        /* A stamp over what the plans have read holds only while equations
         * are added; it pays again after some calls without a removal. */
        bucket->plan_revalidations = 0u;
        /* Both lists rise. */
        for (size_t i = 0u, before = 0u; i < bucket->len; i++) {
            size_t index = bucket->record_indices[i];
            while (before < count && gone[before] < index)
                before++;
            if (before == count || gone[before] != index)
                bucket->record_indices[kept++] = index - before;
            else if (i < noted)
                bucket->noted--;
        }
        if (kept == bucket->len)
            continue;
        bucket->len = kept;
        petta_program_bucket_changed(bucket);
        bucket->plan_clock_valid = false;
        if (bucket->plan_stamp)
            bucket->plan_stamp->valid = false;
        /* A name without equations has no entry. */
        if (!kept)
            entry->head_index_dirty = true;
    }
}

/* Takes out the records at GONE, which rises. */
static void petta_program_space_remove_equations_at(
        PettaProgramSpace *entry, const size_t *gone, size_t count) {
    if (!entry || !count || gone[count - 1u] >= entry->equation_len)
        abort();
    petta_program_space_head_index_remove(entry, gone, count);
    size_t write = gone[0];
    for (size_t g = 0u; g < count; g++) {
        size_t from = gone[g] + 1u;
        size_t to = g + 1u < count ? gone[g + 1u] : entry->equation_len;
        memmove(entry->equations + write, entry->equations + from,
                sizeof(*entry->equations) * (to - from));
        write += to - from;
    }
    entry->equation_len = write;
    petta_program_space_commit_catalog_mutation(entry);
}

/* HEAD is the function that ATOM defines, if it names one: then only that
 * function's equations are compared. */
static bool petta_program_space_remove_all_matching_equations(
        PettaProgramSpace *entry, Atom *atom, SymbolId head) {
    const uint32_t hash = atom_lane_hash(atom);
    size_t gone[64], count;
    bool any = false;
    do {
        const PettaProgramHeadBucket *bucket =
            petta_program_space_find_head_bucket(entry, head);
        size_t total = head == SYMBOL_ID_NONE || entry->head_index_dirty
            ? entry->equation_len : bucket ? bucket->len : 0u;
        count = 0u;
        for (size_t at = 0u; at < total && count < 64u; at++) {
            size_t index = bucket && head != SYMBOL_ID_NONE
                ? bucket->record_indices[at] : at;
            Atom *equation = entry->equations[index].equation;
            if (atom_lane_hash(equation) == hash && atom_eq(equation, atom))
                gone[count++] = index;
        }
        if (count)
            petta_program_space_remove_equations_at(entry, gone, count);
        any = any || count;
    } while (count == 64u);
    return any;
}

static void petta_program_space_replace_catalog(
        PettaProgramSpace *entry, PettaProgramEquation *equations,
        size_t count) {
    if (!entry)
        abort();
    petta_program_space_clear_head_index(entry);
    free(entry->equations);
    entry->equations = equations;
    entry->equation_len = count;
    entry->equation_cap = count;
    entry->head_index_dirty = true;
    entry->ordinary_len = 0u;
    petta_program_space_commit_catalog_mutation(entry);
}

static bool petta_program_revalidate_plans(PettaProgram *program,
    PettaProgramSpace *entry, SymbolId head);
static bool petta_plan_reads_hold(const Atom *syntax,
        const PettaPlanNode *plan, const PettaCallabilityDomain *domain,
        bool *hold);

PettaProgramRevisionView *petta_program_revision_view_capture(
        PettaProgram *program, Space *source) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, source);
    /* Equations recorded first by a worker would have no plans. */
    bool recorded = petta_program_synchronize_space(program, source);
    PETTA_PROGRAM_SECTION(program);
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_CAPTURE_ATTEMPT);
    source = space_theory_source(source);
    PettaProgramSpace *entry =
        petta_program_find_space(program, source);
    if (!recorded || !entry || !source ||
        !petta_program_revalidate_plans(program, entry, SYMBOL_ID_NONE)) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_CAPTURE_DECLINE);
        return NULL;
    }

    /* A worker proves that a goal leaves the program as it is from the
     * program's callable names, and cannot collect them itself. */
    if (program->revalidate_plans &&
        !petta_program_callability_cache_current(program)) {
        PettaCallabilityDomain scratch = {0};
        const PettaCallabilityDomain *names = NULL;
        (void)petta_program_callability_view(program, &scratch, &names);
        free(scratch.named_heads);
    }
    bool callability_certified = !program->revalidate_plans ||
        (program->callability_epoch != 0u &&
         petta_program_callability_cache_current(program));

    if (entry->revision_view &&
        entry->revision_view->catalog_generation ==
            entry->catalog_generation &&
        entry->revision_view->admitted_rule_forms == petta_program_rule_forms(program) &&
        entry->revision_view->graded_equations == program->graded_equations &&
        entry->revision_view->callability_certified == callability_certified &&
        (!program->revalidate_plans ||
         entry->revision_view->callability_epoch == program->callability_epoch) &&
        space_theory_token_matches_live_space(
            entry->revision_view->source_program_token, source) &&
        space_equation_token_matches_live_space(
            entry->revision_view->source_equation_token, source)) {
        if (!petta_program_revision_view_retain(
                entry->revision_view)) {
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_CAPTURE_DECLINE);
            return NULL;
        }
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_AUTHORITY_REUSE);
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_CAPTURE_COMMIT);
        return entry->revision_view;
    }
    petta_program_space_invalidate_revision_view(
        entry, PETTA_REVISION_VIEW_INVALIDATE_SOURCE_KEY);

    PettaProgramRevisionView *view = calloc(1u, sizeof(*view));
    if (!view) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_CAPTURE_DECLINE);
        return NULL;
    }
    atomic_init(&view->references, 1u);
    view->admitted_rule_forms = petta_program_rule_forms(program);
    view->source = space_read_token(source);
    view->source_equation_token = space_equation_token(source);
    view->source_program_token = space_theory_token(source);
    view->catalog_generation = entry->catalog_generation;
    view->callability_epoch = program->callability_epoch;
    view->callability_certified = callability_certified;
    view->graded_equations = program->graded_equations;
    view->catalog = (PettaProgramSpace){
        .space = source,
        .instance_id = view->source.instance_id,
        .synchronized_revision = entry->synchronized_revision,
        .synchronized_program = entry->synchronized_program,
        .synchronized_snapshot = entry->synchronized_snapshot,
        .synchronized_prefix_epoch = entry->synchronized_prefix_epoch,
        .synchronized_rule_atoms = entry->synchronized_rule_atoms,
        .synchronized_equation_len = entry->synchronized_equation_len,
        .synchronized_catalog_generation = entry->synchronized_catalog_generation,
        .head_index_dirty = true,
    };
    if (entry->equation_len > SIZE_MAX / sizeof(*entry->equations)) {
        goto decline;
    }
    if (entry->equation_len > 0u) {
        view->catalog.equations = malloc(
            sizeof(*entry->equations) * entry->equation_len);
        if (!view->catalog.equations)
            goto decline;
        memcpy(
            view->catalog.equations, entry->equations,
            sizeof(*entry->equations) * entry->equation_len);
        cetta_runtime_stats_add(
            CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_AUTHORITY_EQUATION_COPY,
            entry->equation_len);
        /* Plans remain immutable in the owning program arena and may be
           borrowed when this view is rebound to its identical source Space.
           Templates are tied more deeply to the source atom graph and are
           not needed by that narrow consumer.  Alpha-equivalent targets use
           the payload-erased equation lease below: they supply no code
           morphism that could make source plan pointers target-relative. */
        for (size_t index = 0u; index < entry->equation_len; index++) {
            view->catalog.equations[index].planning_syntax = NULL;
            view->catalog.equations[index].equation_template_c0 = NULL;
            view->catalog.equations[index].equation_template = NULL;
            view->catalog.equations[index].static_variable_count = 0u;
        }
        view->catalog.equation_len = entry->equation_len;
        view->catalog.equation_cap = entry->equation_len;
    }
    if (!petta_program_space_rebuild_head_index(
            &view->catalog)) {
        goto decline;
    }

    CettaCount source_atoms = space_rule_occurrences64(source);
    for (CettaIndex index = 0u; index < source_atoms; index++) {
        Atom *atom = space_get_at64(source, index);
        if (!atom || !petta_rule_syntax_view(atom, view->admitted_rule_forms, view->graded_equations, NULL, NULL, NULL))
            continue;
        if (!petta_program_reserve(
                (void **)&view->source_equations, &view->source_equation_capacity,
                view->source_equation_len + 1u,
                sizeof(*view->source_equations))) {
            goto decline;
        }
        view->source_equations[view->source_equation_len++] = atom;
    }
    if (!space_read_token_unmoved(view->source, source) ||
        !space_theory_token_matches_live_space(view->source_program_token, source) ||
        !space_equation_token_matches_live_space(
            view->source_equation_token, source))
        goto decline;

    if (!petta_program_revision_view_retain(view))
        goto decline;
    entry->revision_view = view;

    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_AUTHORITY_BUILD);
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_CAPTURE_COMMIT);
    return view;

decline:
    petta_program_revision_view_free(view);
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_CAPTURE_DECLINE);
    return NULL;
}

bool petta_program_revision_view_bind(
        const PettaProgramRevisionView *view, Space *target,
        PettaProgramRevisionProjection *projection) {
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_BIND_ATTEMPT);
    if (projection)
        memset(projection, 0, sizeof(*projection));
    if (!view || !target || !projection)
        goto decline;

    target = space_theory_source(target);
    SpaceReadToken target_read = space_read_token(target);
    SpaceEquationToken target_equations = space_equation_token(target);
    if (target == view->source.space &&
        target_equations.instance_id ==
            view->source_equation_token.instance_id &&
        target_equations.equation_revision ==
            view->source_equation_token.equation_revision &&
        space_equation_token_matches_live_space(
            target_equations, target)) {
        *projection = (PettaProgramRevisionProjection){
            .view = view,
            .target = target_equations,
        };
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_BIND_IDENTITY_COMMIT);
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_BIND_COMMIT);
        return true;
    }
    size_t equation_index = 0u;
    CettaCount target_atoms = space_rule_occurrences64(target);
    for (CettaIndex index = 0u; index < target_atoms; index++) {
        Atom *atom = space_get_at64(target, index);
        if (!atom || !petta_rule_syntax_view(atom, view->admitted_rule_forms, view->graded_equations, NULL, NULL, NULL))
            continue;
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_BIND_ALPHA_COMPARE);
        if (equation_index >= view->source_equation_len ||
            !atom_alpha_eq(
                view->source_equations[equation_index], atom)) {
            goto decline;
        }
        equation_index++;
    }
    if (equation_index != view->source_equation_len ||
        !space_read_token_unmoved(target_read, target) ||
        !space_equation_token_matches_live_space(
            target_equations, target)) {
        goto decline;
    }

    *projection = (PettaProgramRevisionProjection){
        .view = view,
        .target = target_equations,
    };
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_BIND_COMMIT);
    return true;

decline:
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_BIND_DECLINE);
    return false;
}

bool petta_program_revision_projection_current(
        const PettaProgramRevisionProjection *projection,
        const Space *target) {
    return projection && projection->view && target &&
        space_equation_token_matches_live_space(
            projection->target, space_theory_source(target));
}

bool petta_program_revision_projection_is_source(
        const PettaProgramRevisionProjection *projection, const Space *target) {
    return petta_program_revision_projection_targets_source(projection, target) &&
        petta_program_revision_projection_current(projection, target) &&
        projection->target.equation_revision == projection->view->source_equation_token.equation_revision;
}

bool petta_program_revision_projection_targets_source(
        const PettaProgramRevisionProjection *projection, const Space *target) {
    return projection && projection->view && target &&
        target == projection->view->source_equation_token.space &&
        space_instance_id(target) == projection->view->source_equation_token.instance_id &&
        projection->target.space == target &&
        projection->target.instance_id == space_instance_id(target);
}

static bool petta_program_revision_view_source_plans_current_locked(
        PettaProgram *program, Space *source, PettaProgramSpace *entry,
        const PettaProgramRevisionView *view) {
    return program && source && entry && view && entry->revision_view == view &&
        entry->catalog_generation == view->catalog_generation &&
        view->admitted_rule_forms == petta_program_rule_forms(program) &&
        view->graded_equations == program->graded_equations &&
        view->callability_certified &&
        space_theory_token_matches_live_space(view->source_program_token, source) &&
        space_equation_token_matches_live_space(view->source_equation_token, source) &&
        (!program->revalidate_plans ||
         (petta_program_callability_cache_current(program) &&
          view->callability_epoch == program->callability_epoch));
}

bool petta_program_revision_view_source_plans_current(
        PettaProgram *program, Space *source, const PettaProgramRevisionView *view) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, source);
    PETTA_PROGRAM_SECTION(program);
    return petta_program_revision_view_source_plans_current_locked(
        program, source, petta_program_find_space(program, source), view);
}

static bool petta_program_copy_records(
    PettaProgram *program, const Space *source,
    Space *destination, bool replace);

static PettaProgramSpace *petta_program_ensure_space(
    PettaProgram *program, Space *space) {
    PettaProgramSpace *found =
        petta_program_find_space(program, space);
    if (found)
        return found;
    if (!program || !space ||
        !petta_program_reserve(
            (void **)&program->spaces, &program->space_cap,
            program->space_len + 1u,
            sizeof(*program->spaces))) {
        return NULL;
    }
    PettaProgramSpace *created =
        &program->spaces[program->space_len++];
    memset(created, 0, sizeof(*created));
    created->space = space;
    created->instance_id = space_instance_id(space);
    program->space_membership_generation++;
    /* The space's equations join the program's callability. */
    space_global_membership_epoch_advance();
    space_note_definitions_changed(space);
    /* The records of a layer begin with those of the space below it: a call
     * takes its equations in the order of the records, so one that the layer
     * adds comes after them. */
    if (space->overlay_base &&
        !petta_program_copy_records(program, space->overlay_base, space, false))
        return NULL;
    return created;
}

static bool petta_program_type_family_build(
    Space *space, Atom *head, Arena *storage, PettaProgramTypeFamily *family) {
    memset(family, 0, sizeof(*family));
    family->head = atom_symbol_current_id(head);
    ArenaMark mark = arena_mark(storage);
    Atom **types = NULL;
    uint32_t count = space_declared_types(
        space, SPACE_TYPES_WRITTEN_DISTINCT, storage, head, &types);
    count = petta_type_unique_signatures(types, count);
    family->calls = count ? calloc(count, sizeof(*family->calls)) : NULL;
    bool ok = !count || family->calls;
    for (uint32_t i = 0u; ok && i < count; i++) {
        if (!petta_type_call_plan(types[i], 0u, NULL))
            continue;
        ok = petta_type_call_compile(types[i], &family->calls[family->count]);
        if (ok)
            family->count++;
    }
    free(types);
    if (!ok) {
        free(family->calls);
        arena_reset(storage, mark);
    }
    return ok;
}

static bool petta_program_type_family_complete(
    PettaProgram *program, Space *space, PettaProgramTypeFamily *family,
    CettaExprLen supplied, bool retain, bool *complete) {
    size_t low = 0u, high = family->arity_len;
    while (low < high) {
        size_t middle = low + (high - low) / 2u;
        if (family->arities[middle].supplied < supplied)
            low = middle + 1u;
        else
            high = middle;
    }
    if (low < family->arity_len && family->arities[low].supplied == supplied) {
        *complete = family->arities[low].complete;
        return true;
    }
    /* Full predicate calls consume every declared domain. Only a genuine
     * partial call may use a longer arrow. Whether the call is full is
     * P-APP-1's reading of the name's definitions: its equations, or, for a
     * name the program does not define, the arity the language gives it.  A
     * declaration installs no arity.  This fact shares the family's revision
     * token, including equation changes, so warm calls need no repeated
     * clause traversal. */
    CettaExprLen minimum = 0u, maximum = 0u;
    *complete = false;
    bool source_callable = space_rule_head_arity_bounds(
        space, family->head, &minimum, &maximum, complete, supplied,
        petta_program_rule_forms(program));
    if (!source_callable) {
        CettaExprLen intrinsic = 0u;
        uint16_t registered = 0u;
        bool has_intrinsic = petta_semantics_intrinsic_partial_arity(
            family->head, &intrinsic);
        bool has_registered = petta_semantics_registered_builtin_arities(
            family->head, &registered) && registered != 0u &&
            petta_program_language_has_word(family->head);
        if (has_intrinsic || has_registered) {
            *complete = (has_intrinsic && intrinsic == supplied) ||
                (has_registered && supplied < 16u &&
                 (registered & (uint16_t)(1u << supplied)) != 0u);
        } else {
            /* A foreign function's arity is its provider's, which this
             * program does not read: its declarations stand for it. */
            for (uint32_t i = 0u; i < family->count; i++)
                *complete = *complete || family->calls[i].arity == supplied;
        }
    }
    if (retain) {
        if (!petta_program_reserve((void **)&family->arities,
                &family->arity_cap, family->arity_len + 1u,
                sizeof(*family->arities)))
            return false;
        memmove(family->arities + low + 1u, family->arities + low,
            (family->arity_len - low) * sizeof(*family->arities));
        family->arities[low] = (PettaProgramTypeArity){
            .supplied = supplied, .complete = *complete,
        };
        family->arity_len++;
    }
    return true;
}

/* HEAD's declarations in ENTRY, read once per state of the program's
 * theory (TOKEN) and kept with the program. */
static PettaProgramTypeFamily *petta_program_type_family(
    PettaProgramSpace *entry, Space *space, Atom *head, SpaceTheoryToken token) {
    if (!entry->type_families_current ||
        !space_theory_token_eq(entry->type_family_program, token)) {
        petta_program_space_clear_type_families(entry);
        arena_init_detached(&entry->type_family_storage);
        entry->type_family_program = token;
        entry->type_families_current = true;
    }
    size_t low = 0u, high = entry->type_family_len;
    while (low < high) {
        size_t middle = low + (high - low) / 2u;
        if (entry->type_families[middle].head < atom_symbol_current_id(head))
            low = middle + 1u;
        else
            high = middle;
    }
    if (low < entry->type_family_len && entry->type_families[low].head == atom_symbol_current_id(head))
        return &entry->type_families[low];
    PettaProgramTypeFamily built;
    if (!petta_program_reserve((void **)&entry->type_families,
            &entry->type_family_cap, entry->type_family_len + 1u,
            sizeof(*entry->type_families)) ||
        !petta_program_type_family_build(space, head,
            &entry->type_family_storage, &built))
        return NULL;
    memmove(entry->type_families + low + 1u, entry->type_families + low,
            (entry->type_family_len - low) * sizeof(*entry->type_families));
    entry->type_families[low] = built;
    entry->type_family_len++;
    return &entry->type_families[low];
}

bool petta_program_call_types_unconstrained(PettaProgram *program, Space *space,
                                            Atom *head, CettaExprLen supplied) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    if (!program || !space || !head || head->kind != ATOM_SYMBOL)
        return false;
    CETTA_SCOPED_SPACE_DEFINITIONS(type_family_observation, space);
    space = space_theory_source(space);
    SpaceTheoryToken token = space_theory_token(space);
    PettaProgramSpace *entry = petta_program_ensure_space(program, space);
    PettaProgramTypeFamily *family = entry
        ? petta_program_type_family(entry, space, head, token) : NULL;
    bool complete_call = false;
    if (!family || !petta_program_type_family_complete(
            program, space, family, supplied, true, &complete_call))
        return false;
    for (uint32_t i = 0u; i < family->count; i++) {
        const PettaTypeCall *call = &family->calls[i];
        if (complete_call ? supplied != call->arity : supplied > call->arity)
            continue;
        /* A selected declaration of a partial call types a partial value;
         * a full call's must translate each argument and leave the result
         * unchecked and unheld. */
        uint64_t every = call->arity >= 64u
            ? UINT64_MAX : (UINT64_C(1) << call->arity) - 1u;
        if (!complete_call || !call->compiled_demands || call->arity > 64u ||
            (call->translated_arguments & every) != every ||
            call->guard_result || call->hold_result)
            return false;
    }
    return space_theory_token_matches_live_space(token, space);
}

bool petta_program_type_calls(PettaProgram *program, Space *space, Atom *head,
                              CettaExprLen supplied, Arena *arena,
                              PettaTypeCall **calls_out, uint32_t *count_out,
                              bool *hold_body) {
    return petta_program_type_calls_at(program, space, head, supplied,
        PETTA_TYPE_ARITY_PROGRAM, arena, calls_out, count_out, hold_body);
}

bool petta_program_type_calls_at(PettaProgram *program, Space *space, Atom *head,
                                 CettaExprLen supplied, PettaTypeArity arity,
                                 Arena *arena, PettaTypeCall **calls_out,
                                 uint32_t *count_out, bool *hold_body) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    if (!calls_out || !count_out || !hold_body)
        return false;
    *calls_out = NULL;
    *count_out = 0u;
    *hold_body = false;
    if (!space || !arena || !head || head->kind != ATOM_SYMBOL)
        return false;
    CETTA_SCOPED_SPACE_DEFINITIONS(type_family_observation, space);
    space = space_theory_source(space);
    SpaceTheoryToken token = space_theory_token(space);
    PettaProgramSpace *entry = program ? petta_program_ensure_space(program, space) : NULL;
    if (program && !entry)
        return false;
    PettaProgramTypeFamily temporary;
    Arena temporary_storage;
    PettaProgramTypeFamily *family = NULL;
    if (entry) {
        family = petta_program_type_family(entry, space, head, token);
        if (!family)
            return false;
    } else {
        arena_init_detached(&temporary_storage);
        if (!petta_program_type_family_build(space, head, &temporary_storage, &temporary)) {
            arena_free(&temporary_storage);
            return false;
        }
        family = &temporary;
    }
    bool complete_call = arity == PETTA_TYPE_ARITY_EXACT;
    bool ok = arity != PETTA_TYPE_ARITY_PROGRAM ||
        petta_program_type_family_complete(
            program, space, family, supplied, entry != NULL, &complete_call);
    uint32_t count = 0u;
    for (uint32_t i = 0u; ok && i < family->count; i++)
        count += complete_call ? supplied == family->calls[i].arity
                               : supplied <= family->calls[i].arity;
    PettaTypeCall *calls = count ? calloc(count, sizeof(*calls)) : NULL;
    ok = ok && (!count || calls);
    uint32_t next = 0u;
    for (uint32_t i = 0u; ok && i < family->count; i++) {
        if (complete_call ? supplied == family->calls[i].arity
                          : supplied <= family->calls[i].arity)
            ok = petta_type_call_instantiate(arena, &family->calls[i], &calls[next++]);
    }
    ok = ok && space_theory_token_matches_live_space(token, space);
    if (ok) {
        *calls_out = calls;
        *count_out = count;
        /* The bodies this call enters are those of the equations its
         * declarations select: of its own number of arguments for a full
         * call, of the longer declarations for a partial one.  A
         * declaration of a number of arguments the call does not select
         * does not decide whether they are held (petta_type_body_is_data). */
        for (uint32_t i = 0u; i < family->count; i++)
            if ((complete_call ? supplied == family->calls[i].arity
                               : supplied <= family->calls[i].arity) &&
                family->calls[i].hold_result)
                *hold_body = true;
    } else {
        free(calls);
    }
    if (!entry) {
        free(temporary.calls);
        arena_free(&temporary_storage);
    }
    return ok;
}

PettaTransactionCatalog *petta_program_transaction_catalog_new(
        PettaProgram *program, const Space *source, Space *image, bool borrow_source) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, borrow_source ? source : NULL);
    PETTA_PROGRAM_SECTION(program);
    if (!program || !source || !image) return NULL;
    if (borrow_source && source->native.universe != image->native.universe)
        return NULL;
    PettaTransactionCatalog *result = calloc(1u, sizeof(*result));
    if (!result) return NULL;
    result->catalog.space = image;
    result->catalog.instance_id = space_instance_id(image);
    result->catalog.head_index_dirty = true;
    const PettaProgramSpace *entry = borrow_source ? petta_program_find_space(program, source) : NULL;
    if (borrow_source) {
        result->made = space_equation_token(image);
        result->source = space_equation_token(source);
        result->known = entry != NULL;
    }
    if (entry) {
        if (!petta_program_reserve((void **)&result->catalog.equations,
                &result->catalog.equation_cap, entry->equation_len, sizeof(*entry->equations)) ||
            !petta_program_space_copy_pending(&result->catalog, entry))
            goto fail;
        if (entry->equation_len)
            memcpy(result->catalog.equations, entry->equations,
                   entry->equation_len * sizeof(*entry->equations));
        result->catalog.equation_len = entry->equation_len;
        result->catalog.watches_translations = entry->watches_translations;
    }
    result->owner = program;
    result->next = program->private_catalogs;
    if (result->next) result->next->previous = result;
    program->private_catalogs = result;
    return result;
fail:
    petta_program_transaction_catalog_free(result);
    return NULL;
}

void petta_program_transaction_catalog_free(PettaTransactionCatalog *catalog) {
    if (!catalog) return;
    PETTA_PROGRAM_SECTION(catalog->owner);
    if (catalog->owner) {
        if (catalog->previous) catalog->previous->next = catalog->next;
        else catalog->owner->private_catalogs = catalog->next;
        if (catalog->next) catalog->next->previous = catalog->previous;
    }
    petta_program_space_dispose_catalog(&catalog->catalog);
    petta_program_space_free_pending(&catalog->catalog);
    petta_program_space_free_definitions(&catalog->catalog);
    free(catalog->names.named_heads);
    free(catalog);
}

bool petta_program_transaction_reserve_publication(PettaProgram *program, size_t count) {
    if (!program) return true;
    PETTA_PROGRAM_SECTION(program);
    if (count > SIZE_MAX - program->space_len ||
        !petta_program_reserve((void **)&program->spaces, &program->space_cap,
            program->space_len + count, sizeof(*program->spaces))) return false;
    return true;
}

void petta_program_transaction_catalog_publish(
        PettaProgram *program, Space *destination, PettaTransactionCatalog *catalog) {
    if (!program || !destination || !catalog) return;
    PETTA_PROGRAM_SECTION(program);
    PettaProgramSpace *target = petta_program_find_space(program, destination);
    if (!target && (catalog->catalog.equation_len || catalog->catalog.pending_head_len ||
                    catalog->catalog.signatures.len ||
                    catalog->catalog.watches_translations)) {
        /* Capacity was reserved before semantic publication. */
        assert(program->space_len < program->space_cap);
        target = &program->spaces[program->space_len++];
        *target = (PettaProgramSpace){.space = destination,
                                    .instance_id = space_instance_id(destination)};
    }
    if (target && target != &catalog->catalog) {
        petta_program_space_move_pending(target, &catalog->catalog);
        petta_program_space_clear_type_families(target);
        petta_program_space_replace_catalog(target, catalog->catalog.equations,
                                            catalog->catalog.equation_len);
        target->equation_cap = catalog->catalog.equation_cap;
        target->watches_translations = catalog->catalog.watches_translations;
        catalog->catalog.equations = NULL;
        catalog->catalog.equation_len = catalog->catalog.equation_cap = 0u;
        catalog->catalog.watches_translations = false;
        target->synchronized_revision = space_revision(destination);
        target->synchronized_program = space_theory_token(destination);
        /* Future synchronization preserves these plans and checks any
         * unregistered source rows; do not invent a completeness receipt. */
        target->synchronized_snapshot = false;
    }
}

PettaProgram *petta_program_new_with_rules_and_host_intrinsics(unsigned admitted_forms,
    CettaEquationOrder order,
    bool (*is_host_intrinsic)(SymbolId head)) {
    if (!(admitted_forms & CETTA_RULE_SYNTAX_ORDINARY) ||
        !cetta_rule_syntax_valid(admitted_forms))
        return NULL;
    PettaProgram *program = calloc(1u, sizeof(*program));
    if (!program) return NULL;
    atomic_init(&program->lifetime_references, 1u);
    atomic_init(&program->closed, false);
    program->admitted_rule_forms = admitted_forms;
    program->is_host_intrinsic = is_host_intrinsic;
    program->equation_order = order;
    program->whole_constant_parts = petta_whole_constant_parts();
    if (!arena_try_init(&program->plans)) goto failed_plans;
    arena_set_runtime_kind(
        &program->plans, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    arena_set_hashcons(&program->plans, NULL);
    if (!arena_try_init(&program->transient_scratch)) goto failed_scratch;
    /* Memo keys belong to the bounded memo. Publishing their fresh variable
     * identities or substituted values in the global hash-cons table would
     * keep them after eviction and make a long-lived evaluator grow. */
    if (!arena_try_init_detached(&program->transient_plan_atoms)) goto failed_atoms;
    /* Bounded source keys usually occupy a small fraction of a worker
     * block; grow the metadata pool only as actual retained keys require. */
    arena_set_block_capacity(&program->transient_plan_atoms, ARENA_BLOCK_SIZE / 16u);
    arena_set_block_growth(&program->transient_plan_atoms, true);
    arena_set_hashcons(&program->transient_scratch, NULL);
    return program;
failed_atoms:
    { int error = errno; arena_free(&program->transient_scratch); errno = error; }
failed_scratch:
    { int error = errno; arena_free(&program->plans); errno = error; }
failed_plans:
    { int error = errno; free(program); errno = error; }
    return NULL;
}

PettaProgram *petta_program_new_with_rules(unsigned admitted_forms) {
    return petta_program_new_with_rules_and_host_intrinsics(admitted_forms, CETTA_EQUATIONS_OLDEST_FIRST, NULL);
}

bool petta_program_translator_rule(const PettaProgram *program, SymbolId head) {
    return program && program->translator.is_rule &&
        program->translator.is_rule(program->translator.context, head);
}

bool petta_program_enable_plan_revalidation(PettaProgram *program) {
    PETTA_PROGRAM_SECTION(program);
    if (!program || program->space_len)
        return false;
    program->revalidate_plans = true;
    /* Only these programs have the live read barrier in candidate
     * acquisition and revision capture (Specialization.DemandCatalog).
     * Keep an independently selectable eager path for qualification. */
    const char *ref = getenv("CETTA_EQUATION_PREPARATION_REFERENCE");
    program->prepare_on_entry = !ref || !*ref || strcmp(ref, "0") == 0;
    return true;
}

PettaProgram *petta_program_new(void) {
    return petta_program_new_with_rules(CETTA_RULE_SYNTAX_ORDINARY);
}

PettaProgram *petta_program_new_with_host_intrinsics(
    bool (*is_host_intrinsic)(SymbolId head)) {
    return petta_program_new_with_rules_and_host_intrinsics(
        CETTA_RULE_SYNTAX_ORDINARY, CETTA_EQUATIONS_OLDEST_FIRST, is_host_intrinsic);
}

static void petta_program_dispose_metadata(PettaProgram *program) {
    /* Catalog owners can be retired after the program during cancellation.
     * Detach their back-pointers before dropping the program's root listing. */
    for (PettaTransactionCatalog *catalog=program->private_catalogs;catalog;) {
        PettaTransactionCatalog *next=catalog->next;
        catalog->owner=NULL; catalog->previous=NULL; catalog->next=NULL;
        catalog=next;
    }
    program->private_catalogs=NULL;
    for (size_t index = 0u;
         index < program->space_len; index++) {
        petta_program_space_dispose_catalog(
            &program->spaces[index]);
        petta_program_space_free_pending(&program->spaces[index]);
        petta_program_space_free_definitions(&program->spaces[index]);
    }
    for (size_t index = 0u;
         index < program->equation_template_c0_len; index++) {
        petta_equation_template_c0_free(program->equation_template_c0[index]);
    }
    free(program->equation_template_c0);
    petta_source_counts_free(&program->predeclared_heads);
    free(program->predeclared_callability.named_heads);
    free(program->callability_cache.named_heads);
    free(program->spaces);
    for (PettaEquationTemplate *template = program->equation_templates;
         template; template = template->next_owned)
        bindings_frame_schema_release(template->frame_schema);
    arena_free(&program->plans);
    free(program->interned_plans);
    arena_free(&program->transient_scratch);
    free(program->transient_values);
    free(program->transient_plans);
    arena_free(&program->transient_plan_atoms);
    free(program->translator_read_bits);
}

bool petta_program_lifetime_retain(PettaProgram *program) {
    if (!program || atomic_load_explicit(&program->closed, memory_order_acquire))
        return false;
    uint64_t value = atomic_load_explicit(&program->lifetime_references,
                                          memory_order_relaxed);
    while (value && value != UINT64_MAX) {
        if (atomic_compare_exchange_weak_explicit(&program->lifetime_references,
                &value, value + 1u, memory_order_relaxed, memory_order_relaxed)) {
            if (!atomic_load_explicit(&program->closed, memory_order_acquire))
                return true;
            petta_program_lifetime_release(program);
            return false;
        }
    }
    return false;
}

void petta_program_lifetime_release(PettaProgram *program) {
    if (!program)
        return;
    uint64_t before = atomic_fetch_sub_explicit(&program->lifetime_references,
                                               1u, memory_order_acq_rel);
    if (!before)
        abort();
    if (before == 1u) {
        if (!atomic_load_explicit(&program->closed, memory_order_acquire))
            abort();
        free(program);
    }
}

void petta_program_free(PettaProgram *program) {
    if (!program)
        return;
    /* Retired worker cleanup uses this same transition guard. Close before
     * disposing metadata so reentrant finalizers only release their leases. */
    bool entered_scope = !cetta_shared_transition_scope_active();
    if (entered_scope)
        cetta_shared_transition_scope_enter();
    CettaGuardSection destruction = {0};
    cetta_world_section_open(&destruction);
    if (!atomic_exchange_explicit(&program->closed, true, memory_order_acq_rel)) {
        petta_program_dispose_metadata(program);
        petta_program_lifetime_release(program);
    }
    cetta_guard_section_close(&destruction);
    if (entered_scope)
        cetta_shared_transition_scope_leave();
}

const PettaPlanNode *petta_program_plan_current(
    PettaProgram *program, Atom *atom) {
    PETTA_PROGRAM_SECTION(program);
    if (!program || !atom)
        return NULL;
    PettaCallabilityDomain callability = {0};
    bool ok = petta_program_collect_callability(
        program, &callability);
    const PettaPlanNode *plan =
        ok ? petta_plan_build(program, &callability, atom) : NULL;
    free(callability.named_heads);
    return plan;
}

const PettaPlanNode *petta_program_plan_current_in(
    PettaProgram *program, Arena *plans, Atom *atom) {
    PETTA_PROGRAM_SECTION(program);
    if (!program || !plans || !atom)
        return NULL;
    PettaCallabilityDomain callability = {0};
    bool ok = petta_program_collect_callability(program, &callability);
    const PettaPlanNode *plan = ok
        ? petta_plan_build_in(program, plans, &callability, atom, false, false,
                             NULL,
                             NULL, 0u)
        : NULL;
    free(callability.named_heads);
    return plan;
}

typedef struct PettaTransientPlan {
    uint64_t hash;
    /* The program clock the plan was decided or last revalidated under. */
    uint64_t program_epoch;
    Atom *atom;
    const PettaPlanNode *plan;
} PettaTransientPlan;

enum { PETTA_TRANSIENT_PLAN_BOUND = 4096u };

/* A hash alpha-equivalent atoms share: every variable hashes alike, and
 * atom_alpha_eq decides between atoms that collide.  A quoted argument is
 * not read; `*quoted` tells whether the goal has one, which is then compared
 * with no kept goal. */
/* Source-shape memoization is opportunistic.  A large substituted value is
 * planned against its positive certificates and interned by plan shape; it
 * must not be copied merely to retain a source key. */
enum { PETTA_TRANSIENT_PLAN_KEY_NODE_BOUND = 128u };

static uint64_t petta_alpha_hash(
        Atom *root, bool *quoted, bool *complete) {
    *quoted = false;
    *complete = true;
    uint64_t hash = UINT64_C(0xcbf29ce484222325);
    Atom *inline_stack[64];
    Atom **stack = inline_stack;
    size_t len = 0u;
    size_t cap = sizeof(inline_stack) / sizeof(inline_stack[0]);
    size_t visited = 0u;
    stack[len++] = root;
    while (len > 0u) {
        if (visited++ == PETTA_TRANSIENT_PLAN_KEY_NODE_BOUND) {
            *complete = false;
            break;
        }
        Atom *atom = stack[--len];
        uint64_t word;
        switch (atom->kind) {
        case ATOM_VAR:
            word = UINT64_C(0x9e3779b97f4a7c15);
            break;
        case ATOM_SYMBOL:
            word = (uint64_t)atom_symbol_current_id(atom) * UINT64_C(0xff51afd7ed558ccd);
            break;
        case ATOM_GROUNDED:
            word = atom_hash(atom);
            break;
        case ATOM_EXPR:
        default:
            word = UINT64_C(0xc4ceb9fe1a85ec53) ^ (uint64_t)atom->expr.len;
            if (len + atom->expr.len > cap) {
                size_t next = cap * 2u;
                while (next < len + atom->expr.len)
                    next *= 2u;
                Atom **grown = stack == inline_stack
                    ? malloc(sizeof(*grown) * next)
                    : realloc(stack, sizeof(*grown) * next);
                if (!grown) {
                    if (stack != inline_stack)
                        free(stack);
                    *complete = false;
                    return 0u;
                }
                if (stack == inline_stack)
                    memcpy(grown, inline_stack, sizeof(*grown) * len);
                stack = grown;
                cap = next;
            }
            if (atom->expr.len == 2u &&
                atom_is_symbol_id(atom->expr.elems[0], g_builtin_syms.quote)) {
                *quoted = true;
                stack[len++] = atom->expr.elems[0];
                break;
            }
            for (CettaExprIndex index = atom->expr.len; index > 0u; index--)
                stack[len++] = atom->expr.elems[index - 1u];
            break;
        }
        hash ^= word;
        hash *= UINT64_C(0x100000001b3);
        hash ^= hash >> 29;
    }
    if (stack != inline_stack)
        free(stack);
    return hash;
}

/* The slot of `atom`'s plan in the memo, or of the empty slot where it
 * would go. */
static PettaTransientPlan *petta_transient_plan_slot(
    PettaProgram *program, uint64_t hash, Atom *atom) {
    size_t mask = program->transient_plan_cap - 1u;
    for (size_t slot = (size_t)hash & mask;; slot = (slot + 1u) & mask) {
        PettaTransientPlan *entry = &program->transient_plans[slot];
        if (!entry->atom ||
            (entry->hash == hash && atom_alpha_eq(entry->atom, atom)))
            return entry;
    }
}

static void petta_transient_plans_clear(PettaProgram *program) {
    if (program->transient_plans)
        memset(program->transient_plans, 0,
               sizeof(*program->transient_plans) *
                   program->transient_plan_cap);
    program->transient_plan_len = 0u;
    arena_reset(&program->transient_plan_atoms, (ArenaMark){0});
}

/* Keep `plan` for goals alpha-equivalent to `atom`; best effort. */
static void petta_transient_plan_keep(PettaProgram *program, uint64_t hash,
                                      Atom *atom, const PettaPlanNode *plan) {
    if (program->transient_plan_len >= PETTA_TRANSIENT_PLAN_BOUND)
        petta_transient_plans_clear(program);
    if ((program->transient_plan_len + 1u) * 2u >
        program->transient_plan_cap) {
        size_t cap = program->transient_plan_cap
            ? program->transient_plan_cap * 2u : 64u;
        PettaTransientPlan *grown = calloc(cap, sizeof(*grown));
        if (!grown)
            return;
        PettaTransientPlan *old = program->transient_plans;
        size_t old_cap = program->transient_plan_cap;
        program->transient_plans = grown;
        program->transient_plan_cap = cap;
        for (size_t index = 0u; index < old_cap; index++) {
            if (!old[index].atom)
                continue;
            *petta_transient_plan_slot(program, old[index].hash,
                                       old[index].atom) = old[index];
        }
        free(old);
    }
    Atom *copy = atom_deep_copy(&program->transient_plan_atoms, atom);
    if (!copy)
        return;
    PettaTransientPlan *entry =
        petta_transient_plan_slot(program, hash, copy);
    if (!entry->atom)
        program->transient_plan_len++;
    *entry = (PettaTransientPlan){
        .hash = hash, .program_epoch = space_global_program_epoch(),
        .atom = copy, .plan = plan,
    };
}

/* Positive call-free certificates have two independent validity keys:
 * the program/context which classifies heads and the allocation lifetime
 * of the immutable source node. A hit borrows no source storage.  With PLAN
 * the node is a callable's body and PLAN that of its openings. */
typedef struct PettaTransientValue {
    const Atom *atom;
    const PettaPlanNode *plan;
    uint64_t reset_epoch;
    /* The program clock the certificate was made under. */
    uint64_t program_epoch;
    uint32_t arena_identity;
} PettaTransientValue;

enum { PETTA_TRANSIENT_VALUE_CAP = 4096u };

static bool petta_translation_environment_equal(
    const PettaTranslationEnvironment *left,
    const PettaTranslationEnvironment *right) {
    return left->host_identity == right->host_identity &&
        left->foreign_instance == right->foreign_instance &&
        left->foreign_revision == right->foreign_revision &&
        left->admission_revision == right->admission_revision &&
        left->symbol_table_instance == right->symbol_table_instance &&
        left->profile_identity == right->profile_identity &&
        left->features == right->features;
}

static PettaTransientValue *petta_transient_value_slot(
    PettaProgram *program, const Arena *source, const Atom *atom) {
    if (!source || !source->identity || atom->arena_id != source->identity)
        return NULL;
    if (!program->transient_values) {
        program->transient_values = calloc(
            PETTA_TRANSIENT_VALUE_CAP, sizeof(*program->transient_values));
        if (!program->transient_values)
            return NULL;
    }
    uint64_t hash = (uint64_t)(uintptr_t)atom >> 4u;
    hash ^= hash >> 33u;
    hash *= UINT64_C(0xff51afd7ed558ccd);
    hash ^= hash >> 33u;
    return &program->transient_values[hash & (PETTA_TRANSIENT_VALUE_CAP - 1u)];
}

static PettaTransientValue *petta_translation_value_entry(
        PettaProgram *program,
        const PettaTranslationEnvironment *environment, const Atom *atom,
        const Arena **source_out) {
    *source_out = NULL;
    if (!environment)
        return NULL;
    for (size_t index = 0u;
         index < environment->source_arena_count; index++) {
        const Arena *candidate = environment->source_arenas[index];
        if (candidate && candidate->identity == atom->arena_id) {
            *source_out = candidate;
            break;
        }
    }
    return petta_transient_value_slot(program, *source_out, atom);
}

static const PettaTransientValue *petta_translation_value_kept(
        PettaProgram *program,
        const PettaTranslationEnvironment *environment, const Atom *atom) {
    const Arena *source = NULL;
    PettaTransientValue *slot =
        petta_translation_value_entry(
            program, environment, atom, &source);
    return slot && slot->atom == atom &&
        slot->arena_identity == source->identity &&
        slot->reset_epoch == source->reset_epoch &&
        slot->program_epoch == space_global_program_epoch() ? slot : NULL;
}

static bool petta_translation_value_cached(
        PettaProgram *program,
        const PettaTranslationEnvironment *environment, Atom *atom) {
    const PettaTransientValue *kept =
        petta_translation_value_kept(program, environment, atom);
    bool cached = kept && !kept->plan;
    if (cached) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PETTA_TRANSLATION_VALUE_REUSE);
    }
    return cached;
}

static void petta_translation_value_keep(
        PettaProgram *program,
        const PettaTranslationEnvironment *environment, const Atom *atom,
        const PettaPlanNode *plan) {
    const Arena *source = NULL;
    PettaTransientValue *slot =
        petta_translation_value_entry(
            program, environment, atom, &source);
    if (slot) {
        *slot = (PettaTransientValue){
            .atom = atom, .plan = plan, .reset_epoch = source->reset_epoch,
            .arena_identity = source->identity,
            .program_epoch = space_global_program_epoch(),
        };
    }
}

/* This is a sufficient fragment of the translator's value rule. A dynamic
 * head or any language/program/extension operation defers to the full
 * translator. Constructor-built list and closure values are opaque there. */
static bool petta_translation_is_value(
    PettaProgram *program, const PettaCallabilityDomain *callability,
    const PettaTranslationEnvironment *environment, Atom *root) {
    typedef struct { Atom *atom; CettaExprIndex next; bool entered; } Frame;
    Frame inline_frames[32];
    Frame *frames = inline_frames;
    size_t len = 1u, cap = 32u;
    frames[0] = (Frame){.atom = root};
    /* Once the walk is long, a shared part is read once. */
    AtomVisitSet values = {0};
    size_t entered = 0u;
    bool value = true, fault = false;
    while (len && value) {
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PETTA_TRANSLATION_VALUE_NODE);
        Frame *frame = &frames[len - 1u];
        Atom *atom = frame->atom;
        if (!atom) { value = false; break; }
        if (atom->kind != ATOM_EXPR || atom->expr.len == 0u ||
            atom_is_list_form(atom) ||
            petta_semantics_is_canonical_closure(atom)) {
            len--;
            continue;
        }
        if (!frame->entered) {
            if (petta_translation_value_cached(
                    program, environment, atom) ||
                (++entered > 64u && atom_visit_set_has(&values, atom))) {
                len--;
                continue;
            }
            Atom *head = atom->expr.elems[0];
            if (!head || head->kind != ATOM_SYMBOL ||
                petta_program_head_is_intrinsic(atom_symbol_current_id(head)) ||
                petta_callability_admits(callability, atom_symbol_current_id(head)) ||
                cetta_petta_head_names_extension(atom_symbol_current_id(head)) ||
                petta_head_transports_source_occurrences(atom_symbol_current_id(head)) ||
                atom_symbol_current_id(head) == g_builtin_syms.size ||
                atom_symbol_current_id(head) == g_builtin_syms.size_atom ||
                petta_semantics_form(atom_symbol_current_id(head)) == PETTA_FORM_LENGTH) {
                value = false;
                break;
            }
            frame->entered = true;
            frame->next = 1u;
        }
        if (frame->next == atom->expr.len) {
            petta_translation_value_keep(program, environment, atom, NULL);
            if (entered > 64u && !fault)
                (void)atom_visit_set_add(&values, atom, &fault);
            len--;
            continue;
        }
        Atom *child = atom->expr.elems[frame->next++];
        if (len == cap) {
            if (cap > SIZE_MAX / (2u * sizeof(*frames))) { value = false; break; }
            size_t next = cap * 2u;
            Frame *grown = frames == inline_frames
                ? malloc(next * sizeof(*grown)) : realloc(frames, next * sizeof(*grown));
            if (!grown) { value = false; break; }
            if (frames == inline_frames) memcpy(grown, frames, len * sizeof(*grown));
            frames = grown;
            cap = next;
        }
        frames[len++] = (Frame){.atom = child};
    }
    if (frames != inline_frames) free(frames);
    atom_visit_set_free(&values);
    return value;
}

/* Whether the call-free subterms a runtime translation kept as values
 * (petta_plan_collapse_values) are still call-free in DOMAIN: each head in
 * them is read again, as petta_translation_is_value reads it.  Lists,
 * closures and quoted arguments are values whatever the program says. */
static bool petta_plan_collapsed_values_hold(
        Atom *syntax, const PettaPlanNode *plan,
        const PettaCallabilityDomain *domain) {
    typedef struct {
        Atom *syntax;
        const PettaPlanNode *plan;
    } Read;
    Read inline_reads[32];
    Read *reads = inline_reads;
    size_t len = 0u, cap = 32u;
    bool hold = true;
    reads[len++] = (Read){syntax, plan};
    while (len > 0u && hold) {
        Read read = reads[--len];
        Atom *atom = read.syntax;
        if (!atom || atom->kind != ATOM_EXPR || atom->expr.len == 0u ||
            atom_is_list_form(atom) ||
            petta_semantics_is_canonical_closure(atom))
            continue;
        Atom *head = atom->expr.elems[0];
        if (head->kind == ATOM_SYMBOL &&
            atom_symbol_current_id(head) == g_builtin_syms.quote)
            continue;
        if (read.plan && read.plan->role == PETTA_PLAN_VALUE) {
            /* A value the translation decided: its heads must still name
             * nothing that runs. */
            if (head->kind == ATOM_SYMBOL &&
                (petta_program_head_is_intrinsic(atom_symbol_current_id(head)) ||
                 petta_callability_admits(domain, atom_symbol_current_id(head)) ||
                 cetta_petta_head_names_extension(atom_symbol_current_id(head)) ||
                 petta_head_transports_source_occurrences(atom_symbol_current_id(head)) ||
                 atom_symbol_current_id(head) == g_builtin_syms.size ||
                 atom_symbol_current_id(head) == g_builtin_syms.size_atom ||
                 petta_semantics_form(atom_symbol_current_id(head)) == PETTA_FORM_LENGTH)) {
                hold = false;
                break;
            }
        } else if (!read.plan || read.plan->child_count != atom->expr.len) {
            continue;
        }
        if (len + atom->expr.len > cap) {
            size_t next = cap;
            while (next < len + atom->expr.len)
                next *= 2u;
            Read *grown = reads == inline_reads
                ? malloc(next * sizeof(*grown))
                : realloc(reads, next * sizeof(*grown));
            if (!grown) {
                hold = false;
                break;
            }
            if (reads == inline_reads)
                memcpy(grown, reads, len * sizeof(*grown));
            reads = grown;
            cap = next;
        }
        bool value = read.plan && read.plan->role == PETTA_PLAN_VALUE;
        for (CettaExprIndex index = 0u; index < atom->expr.len; index++)
            reads[len++] = (Read){atom->expr.elems[index],
                                 value ? read.plan
                                       : petta_plan_child(read.plan, index)};
    }
    if (reads != inline_reads)
        free(reads);
    return hold;
}

static const PettaPlanNode *petta_program_plan_new_term(
    PettaProgram *program, Space *space, Atom *atom,
    const PettaTranslationEnvironment *environment);

const PettaPlanNode *petta_program_plan_transient(
    PettaProgram *program, Space *space, Atom *atom,
    const PettaTranslationEnvironment *environment) {
    PETTA_PROGRAM_SECTION(program);
    if (!program || !atom)
        return NULL;
    const Atom *opened = environment && !petta_program_has_private_images(program)
        ? environment->opened : NULL;
    if (opened && program->transient_environment_valid &&
        petta_translation_environment_equal(
            &program->transient_environment, environment)) {
        const PettaTransientValue *kept =
            petta_translation_value_kept(program, environment, opened);
        if (kept && kept->plan)
            return kept->plan;
    }
    const PettaPlanNode *plan =
        petta_program_plan_new_term(program, space, atom, environment);
    if (plan && opened && program->transient_environment_valid)
        petta_translation_value_keep(program, environment, opened, plan);
    return plan;
}

static const PettaPlanNode *petta_program_plan_new_term(
    PettaProgram *program, Space *space, Atom *atom,
    const PettaTranslationEnvironment *environment) {
    static const PettaPlanNode value_plan = {
        .role = PETTA_PLAN_VALUE, .output = PETTA_PLAN_OUTPUT_VALUE,
        .computation.control = CETTA_CONTROL_RETURN_VALUE_PLAN,
        .source_position = 1u, .source_debit = 1u,
    };
    PettaCallabilityDomain owned = {0};
    const PettaCallabilityDomain *callability = NULL;
    if (!petta_program_callability_view(program, &owned, &callability)) {
        free(owned.named_heads);
        return NULL;
    }
    bool current = callability == &program->callability_cache;
    if (petta_program_has_private_images(program)) {
        /* Share only content-interned immutable plan shapes. A private
         * callability domain must not retag the public translation/value
         * caches, nor retain request syntax as a global memo key. */
        if (petta_translation_is_value(program, callability, NULL, atom)) {
            free(owned.named_heads);
            return &value_plan;
        }
        ArenaMark mark = arena_mark(&program->transient_scratch);
        PettaPlanNode *built = petta_plan_build_in(program,
            &program->transient_scratch, callability, atom, false, true,
            NULL, NULL, 0u);
        const PettaPlanNode *plan = built &&
                petta_plan_collapse_values(program, atom, built, NULL, true, &(bool){false})
            ? petta_program_intern_plan(program, built, false) : NULL;
        arena_reset(&program->transient_scratch, mark);
        free(owned.named_heads);
        return plan;
    }
    if (!environment || !program->transient_environment_valid ||
        !petta_translation_environment_equal(
            &program->transient_environment, environment)) {
        petta_transient_plans_clear(program);
        if (program->transient_values)
            memset(program->transient_values, 0,
                   PETTA_TRANSIENT_VALUE_CAP * sizeof(*program->transient_values));
        program->transient_environment_valid = environment != NULL;
        if (environment) {
            program->transient_environment = *environment;
            program->transient_environment.source_arenas = NULL;
            program->transient_environment.source_arena_count = 0u;
            program->transient_environment.opened = NULL;
        }
    }
    if (current && environment &&
        petta_translation_is_value(
            program, callability, environment, atom)) {
        static const PettaPlanNode value_plan = {
            .role = PETTA_PLAN_VALUE, .output = PETTA_PLAN_OUTPUT_VALUE,
            .computation.control = CETTA_CONTROL_RETURN_VALUE_PLAN,
            .source_position = 1u, .source_debit = 1u,
        };
        free(owned.named_heads);
        return &value_plan;
    }
    /* A plan kept for an alpha-equivalent goal under this callability.  A
     * goal with a quoted argument is planned afresh, as cheaply as the
     * translation reads it: comparing it with a kept goal, or keeping it,
     * would read the argument. */
    bool quoted = false;
    bool key_complete = false;
    uint64_t hash = current
        ? petta_alpha_hash(atom, &quoted, &key_complete) : 0u;
    bool keyed = current && environment && key_complete && !quoted;
    if (keyed && program->transient_plan_len > 0u) {
        PettaTransientPlan *entry =
            petta_transient_plan_slot(program, hash, atom);
        uint64_t clock = space_global_program_epoch();
        bool hold = false;
        if (entry->atom &&
            (entry->program_epoch == clock ||
             (petta_plan_reads_hold(entry->atom, entry->plan, callability,
                                    &hold) && hold &&
              petta_plan_collapsed_values_hold(entry->atom, entry->plan,
                                               callability)))) {
            entry->program_epoch = clock;
            free(owned.named_heads);
            return entry->plan;
        }
    }
    ArenaMark mark = arena_mark(&program->transient_scratch);
    PettaPlanNode *built = petta_plan_build_in(
        program, &program->transient_scratch, callability, atom, false,
        true, environment, NULL, 0u);
    /* A call-free subterm is kept as a value only where no goal of the
     * translated term can change the program before it is reached; where
     * one can, it stays a data occurrence, decided when it is reached
     * (P-DEF-4).  When some goal of the term may change the program, the
     * subterms reached before any of its goals runs are still decided now:
     * nothing has run before them. */
    bool decided_when_reached = built && space &&
        petta_program_occurrence_may_change_program(
            program, space, atom, built, 0u);
    bool certified_behind = false;
    bool collapsed = built &&
        petta_plan_collapse_values(program, atom, built, environment,
                                   decided_when_reached, &certified_behind);
    if (collapsed && certified_behind) {
        /* A certificate decided an occurrence that a goal of this term may
         * precede.  Plan the term again without reading certificates. */
        arena_reset(&program->transient_scratch, mark);
        built = petta_plan_build_in(
            program, &program->transient_scratch, callability, atom, false,
            true, NULL, NULL, 0u);
        collapsed = built &&
            petta_plan_collapse_values(program, atom, built, environment,
                                       true, &certified_behind);
    }
    const PettaPlanNode *plan = collapsed
        ? petta_program_intern_plan(program, built, false)
        : NULL;
    arena_reset(&program->transient_scratch, mark);
    free(owned.named_heads);
    if (plan && keyed)
        petta_transient_plan_keep(program, hash, atom, plan);
    return plan;
}

PettaDeclarationBlock *petta_program_declaration_block_new(
    PettaProgram *program, const TermUniverse *universe,
    const AtomId *atoms, int atom_count) {
    PETTA_PROGRAM_SECTION(program);
    if (!program || !universe || atom_count < 0 ||
        (atom_count > 0 && !atoms)) {
        return NULL;
    }
    PettaDeclarationBlock *block =
        cetta_malloc(sizeof(*block));
    memset(block, 0, sizeof(*block));
    /* Registration retains syntax and identity for all occurrences. At
     * the first call, the full block is visible to the live reader. */
    if (program->prepare_on_entry)
        return block;
    block->plan_count = atom_count;
    if (atom_count > 0) {
        if ((size_t)atom_count >
            SIZE_MAX / sizeof(*block->plans)) {
            free(block);
            return NULL;
        }
        block->plans = cetta_malloc(
            sizeof(*block->plans) * (size_t)atom_count);
        memset(
            block->plans, 0,
            sizeof(*block->plans) * (size_t)atom_count);
    }

    /* Definitions are read as the program keeps them (petta_program_note_add),
     * so that a machine that loads them makes no second copy. */
    PettaCallabilityDomain callability = {0};
    bool ok = petta_program_collect_callability(
        program, &callability);
    for (int index = 0; ok && index < atom_count; index++) {
        if (!petta_program_form_id_may_affect_metadata(universe,
                                                       atoms[index]))
            continue;
        Atom *atom = term_universe_get_pinned_atom(universe, atoms[index]);
        Atom *lhs = NULL;
        SymbolId head = SYMBOL_ID_NONE;
        if (petta_program_equation_view(program, atom, &lhs, NULL, &head)) {
            if (petta_equation_lhs_admits_any_named_head(lhs)) {
                callability.admits_any_head = true;
            } else if (head != SYMBOL_ID_NONE) {
                ok = petta_callability_insert_named(
                    &callability, head);
            }
        }
    }
    /* Only an equation keeps a plan (petta_program_note_add); a fact or a
     * declaration is stored as it is, so it is not planned. */
    for (int index = 0; ok && index < atom_count; index++) {
        if (!petta_program_form_id_may_affect_metadata(universe,
                                                       atoms[index]))
            continue;
        Atom *atom = term_universe_get_pinned_atom(universe, atoms[index]);
        if (!petta_program_admits_equation(program, atom))
            continue;
        block->plans[index] =
            petta_plan_build(program, &callability, atom);
        ok = block->plans[index] != NULL;
    }
    free(callability.named_heads);
    if (!ok) {
        petta_program_declaration_block_free(block);
        return NULL;
    }
    return block;
}

void petta_program_declaration_block_free(
    PettaDeclarationBlock *block) {
    if (!block)
        return;
    free(block->plans);
    free(block);
}

const PettaPlanNode *petta_program_declaration_block_plan_at(
    const PettaDeclarationBlock *block, int index) {
    return block && index >= 0 && index < block->plan_count
        ? block->plans[index] : NULL;
}

static const PettaPlanNode *petta_program_plan_equation(
    PettaProgram *program, Atom *atom, SymbolId callee, Atom *const *held,
    size_t held_len);

const PettaPlanNode *petta_program_plan_dynamic_add(
    PettaProgram *program, Atom *atom) {
    PETTA_PROGRAM_SECTION(program);
    return petta_program_plan_equation(
        program, atom, SYMBOL_ID_NONE, NULL, 0u);
}

const PettaPlanNode *petta_program_plan_derived_add(
    PettaProgram *program, Atom *atom, SymbolId callee, Atom *const *held,
    size_t held_len) {
    PETTA_PROGRAM_SECTION(program);
    return petta_program_plan_equation(program, atom, callee, held, held_len);
}

/* The caller holds the program's lock. */
static const PettaPlanNode *petta_program_plan_equation(
    PettaProgram *program, Atom *atom, SymbolId callee, Atom *const *held,
    size_t held_len) {
    if (!program || !atom)
        return NULL;
    PettaCallabilityDomain callability = {0};
    bool ok = callee != SYMBOL_ID_NONE
        ? petta_callability_insert_named(&callability, callee)
        : petta_program_collect_callability(program, &callability);
    Atom *lhs = NULL;
    SymbolId head = SYMBOL_ID_NONE;
    if (ok && petta_program_equation_view(program,
            atom, &lhs, NULL, &head)) {
        if (petta_equation_lhs_admits_any_named_head(lhs)) {
            callability.admits_any_head = true;
        } else if (head != SYMBOL_ID_NONE) {
            ok = petta_callability_insert_named(
                &callability, head);
        }
    }
    const PettaPlanNode *plan =
        ok ? petta_plan_build_in(
                 program, &program->plans, &callability, atom, true, false,
                 NULL,
                 held, held_len)
           : NULL;
    free(callability.named_heads);
    return plan;
}

bool petta_plan_match_template_is_single_data_answer(
    const PettaPlanNode *template_plan) {
    return template_plan &&
        (template_plan->role == PETTA_PLAN_VALUE ||
         (template_plan->role == PETTA_PLAN_DATA &&
          !template_plan->contains_call));
}

/* Whether the occurrence that PLAN describes is evaluated where it stands,
 * in its whole or in a part: an application of data to data is data. */
static bool petta_plan_evaluates(const Atom *text, const PettaPlanNode *plan) {
    if (!plan || plan->role == PETTA_PLAN_VALUE || !plan->contains_call)
        return false;
    if (plan->role == PETTA_PLAN_STATIC_CALL || text->kind != ATOM_EXPR ||
        plan->child_count != text->expr.len ||
        (plan->role == PETTA_PLAN_DYNAMIC_CALL &&
         (text->expr.elems[0]->kind != ATOM_EXPR ||
          plan->children[0].role == PETTA_PLAN_VALUE)))
        return true;
    for (CettaExprIndex index = 0u; index < text->expr.len; index++) {
        if (petta_plan_evaluates(text->expr.elems[index],
                                 &plan->children[index]))
            return true;
    }
    return false;
}

PettaText petta_text_part(PettaText text, CettaExprIndex index) {
    static const PettaPlanNode value = {
        .computation.control = CETTA_CONTROL_RETURN_VALUE_PLAN,
    };
    const PettaPlanNode *plan = text.plan;
    if (plan && plan->role != PETTA_PLAN_VALUE)
        plan = petta_plan_child(plan, index);
    return (PettaText){
        .atom = text.atom->expr.elems[index],
        .plan = !text.plan ? NULL : plan ? plan : &value,
    };
}

/* petta_text_needs_plan of what a let binds: SOURCE's own elements where it
 * is a superposed list. */
static bool petta_let_source_needs_plan(
    const Atom *source, const PettaPlanNode *plan,
    AtomTreePredicate reads_as_call, void *context) {
    const PettaPlanNode *list = petta_plan_child(plan, 1u);
    if (!list || plan->role == PETTA_PLAN_VALUE ||
        source->kind != ATOM_EXPR || source->expr.len != 2u ||
        !atom_is_symbol_id(source->expr.elems[0], g_builtin_syms.superpose))
        return petta_text_needs_plan(source, plan, reads_as_call, context);
    const Atom *elements = source->expr.elems[1];
    for (CettaExprIndex index = 0u; elements->kind == ATOM_EXPR &&
         index < elements->expr.len && index < list->child_count; index++) {
        if (petta_plan_evaluates(elements->expr.elems[index],
                                 &list->children[index]))
            return true;
    }
    return false;
}

/* The same over the pairs of a let*'s bindings, whose second parts are
 * bound, or of a case's clauses, whose second parts are answers. */
static bool petta_pairs_need_plan(
    const Atom *pairs, const PettaPlanNode *plan, bool bound,
    AtomTreePredicate reads_as_call, void *context) {
    if (!plan || plan->role == PETTA_PLAN_VALUE || pairs->kind != ATOM_EXPR ||
        plan->child_count != pairs->expr.len)
        return true;
    for (CettaExprIndex index = 0u; index < pairs->expr.len; index++) {
        const Atom *pair = pairs->expr.elems[index];
        const PettaPlanNode *part = petta_plan_child(&plan->children[index],
                                                     1u);
        if (pair->kind != ATOM_EXPR || pair->expr.len != 2u || !part ||
            plan->children[index].role == PETTA_PLAN_VALUE ||
            (bound ? petta_let_source_needs_plan : petta_text_needs_plan)(
                pair->expr.elems[1], part, reads_as_call, context))
            return true;
    }
    return false;
}

bool petta_text_needs_plan(
    const Atom *text, const PettaPlanNode *plan,
    AtomTreePredicate reads_as_call, void *context) {
    if (!text || !plan || text->kind != ATOM_EXPR || text->expr.len == 0u)
        return false;
    if (plan->role == PETTA_PLAN_VALUE)
        return reads_as_call(text, context);
    if (petta_plan_match_template_is_single_data_answer(plan))
        return false;
    if (plan->child_count != text->expr.len)
        return true;
    const SymbolId head = atom_head_symbol_id(text);
    const CettaExprLen nargs = text->expr.len - 1u;
    if ((head == g_builtin_syms.quote && nargs == 1u) ||
        ((head == g_builtin_syms.add_atom ||
          head == g_builtin_syms.remove_atom) && nargs == 2u))
        return false;
    CettaExprIndex read = 0u;
    if (head == g_builtin_syms.match && nargs == 3u) {
        read = 3u;
    } else if (head == g_builtin_syms.let && nargs == 3u) {
        if (petta_let_source_needs_plan(text->expr.elems[2],
                                        &plan->children[2], reads_as_call,
                                        context))
            return true;
        read = 3u;
    } else if (head == g_builtin_syms.let_star && nargs == 2u) {
        if (petta_pairs_need_plan(text->expr.elems[1], &plan->children[1],
                                  true, reads_as_call, context))
            return true;
        read = 2u;
    } else if (head == g_builtin_syms.case_text && nargs == 2u) {
        if (petta_pairs_need_plan(text->expr.elems[2], &plan->children[2],
                                  false, reads_as_call, context))
            return true;
        return petta_text_needs_plan(text->expr.elems[1], &plan->children[1],
                                     reads_as_call, context);
    }
    for (; read < text->expr.len; read++) {
        if (petta_text_needs_plan(text->expr.elems[read],
                                  &plan->children[read], reads_as_call,
                                  context))
            return true;
    }
    return false;
}

/* The live space proves exactly one own-atom append and no catalog operation
 * has changed the synchronized prefix independently. */
static bool petta_program_space_single_append(
        const PettaProgramSpace *entry, const Space *space, Atom *atom,
        SpaceReadToken *read_out, SpaceTheoryToken *program_out) {
    if (!entry || !space || !atom || !read_out || !program_out ||
        !entry->synchronized_snapshot || entry->space != space ||
        entry->instance_id != space_instance_id(space) ||
        space->overlay_base || space->dep_count ||
        entry->synchronized_prefix_epoch != space_prefix_epoch(space) ||
        entry->synchronized_catalog_generation == UINT64_MAX ||
        entry->synchronized_catalog_generation != entry->catalog_generation ||
        entry->synchronized_equation_len == SIZE_MAX ||
        entry->synchronized_equation_len != entry->equation_len ||
        entry->synchronized_revision == UINT64_MAX ||
        entry->synchronized_rule_atoms == UINT64_MAX)
        return false;
    SpaceReadToken read = space_read_token(space);
    SpaceTheoryToken current = space_theory_token(space);
    SpaceTheoryToken old = entry->synchronized_program;
    if (read.revision != entry->synchronized_revision + 1u ||
        space_rule_occurrences64(space) != entry->synchronized_rule_atoms + 1u ||
        old.space != space || old.instance_id != current.instance_id ||
        old.base_dependency_epoch != 0u || current.base_dependency_epoch != 0u ||
        old.equation_revision == UINT64_MAX ||
        current.equation_revision != old.equation_revision + 1u ||
        current.declaration_revision != old.declaration_revision)
        return false;
    Atom *last = space_get_at64(space, entry->synchronized_rule_atoms);
    if (!last || !atom_eq(last, atom))
        return false;
    *read_out = read;
    *program_out = current;
    return true;
}

void petta_program_scope_lets(PettaProgram *program) {
    if (program) program->scoped_lets = true;
}

/* The text that runs, where it is not EQUATION itself: the search machine has
 * one place for each name of a clause, so each let brings its own names. */
static bool petta_program_equation_text(PettaProgram *program, Atom *equation, Atom **text) {
    *text = NULL;
    if (!program->scoped_lets) return true;
    ArenaMark mark = arena_mark(&program->transient_scratch);
    Atom *scoped = cetta_scope_let_names(&program->transient_scratch, equation);
    if (scoped && scoped != equation) *text = atom_deep_copy(&program->plans, scoped);
    arena_reset(&program->transient_scratch, mark);
    return scoped == equation || *text;
}

/* The text of a recorded equation that runs. */
static Atom *petta_equation_running(const PettaProgramEquation *record) {
    return record->execution_equation ? record->execution_equation
        : record->translation ? record->translation->executable : record->equation;
}

typedef struct {
    SymbolId *items;
    size_t len, cap;
} PettaTranslatorReads;
static Atom *petta_program_translator_expand(
    PettaProgram *program, Space *space, Atom *root,
    const PettaPlanNode *plan, bool equation,
    const PettaPlanNode **plan_out, PettaTranslatorReads *reads);
static bool petta_program_translator_keep_reads(
    PettaProgram *program, PettaTranslatorReads *reads,
    const SymbolId **items_out, uint32_t *len_out);
static void petta_program_translator_observe(
    PettaProgram *program, Space *space, Atom *atom);

/* Build the entire payload before a candidate can borrow it. Template
 * coordinates, open admission and binding behavior belong to the same
 * occurrence. Both declaration-time and first-use preparation enter here. */
static bool petta_program_prepare_record(PettaProgram *program,
        PettaProgramEquation *record, Atom *syntax, Atom *lhs, Atom *rhs,
        const PettaPlanNode *plan) {
    Atom *atom = record->equation;
    SymbolId head = record->head;
    uint32_t static_variable_count = 0u;
    bool open_template_admitted = false;
    const PettaEquationTemplate *equation_template = NULL;
    PettaEquationTemplateC0 *equation_template_c0 =
        atom_is_symbol_id(atom->expr.elems[0], g_builtin_syms.equals)
        ? petta_program_compile_equation_template_c0(
            program, lhs, rhs, head,
            &static_variable_count,
            &open_template_admitted,
            &equation_template) : NULL;
    if (equation_template && plan) {
        plan = petta_plan_rebind_frame_syntax(
            program, equation_template->equation, plan);
        if (!plan || !petta_plan_assign_equation_variable_slots(
                equation_template->equation, plan, equation_template))
            return false;
    }
    if (open_template_admitted &&
        !petta_plan_mark_open_template_admitted(
            petta_plan_child(plan, 2u))) {
        return false;
    }
    /* Keep the same syntax the plan traverses. A graded equation has
     * an admission and a weight in its written form, but its plan reads
     * the executable body with both attached to that body. */
    record->planning_syntax = equation_template ? equation_template->equation : syntax;
    record->plan = plan;
    record->equation_template_c0 = equation_template_c0;
    record->equation_template = equation_template;
    record->static_variable_count = static_variable_count;
    record->rhs_binds_variables = petta_program_rhs_binds_variables(lhs, rhs);
    record->deferred = NULL;
    return true;
}

/* PLAN and the record are of the text that runs in place of ATOM, given by its
 * identity CODE or as TEXT, and of ATOM where there is neither. */
static bool petta_program_record_addition(
    PettaProgram *program, Space *space, Atom *atom, AtomId code, Atom *text,
    const PettaPlanNode *plan, uint64_t *root,
    const PettaProgramEquation *transferred) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    if (!program || !space || !atom)
        return false;
    /* The program keeps its definitions for its life: a definition read as
     * one of the universe's decoded copies, which an epoch's release frees,
     * is kept as the space's stored atom, a persistent copy.  Of a fact it
     * keeps nothing. */
    if (term_universe_identity_is_decoded(atom->arena_id)) {
        if (!petta_program_type_declaration_view(atom, NULL, NULL) &&
            !petta_program_equation_view(program, atom, NULL, NULL, NULL))
            return true;
        atom = space_store_atom(space, &program->plans, atom);
        if (!atom)
            return false;
    }
    Atom *subject = NULL;
    if (petta_program_type_declaration_view(atom, &subject, NULL)) {
#if CETTA_MANAGED_SYMBOLS
        if (subject->kind == ATOM_SYMBOL)
            (void)atom_symbol_register_id(subject);
#else
        atom_pin_syntax_symbols(atom);
#endif
        if (!petta_program_ensure_space(program, space))
            return false;
        petta_program_translator_observe(program, space, atom);
        return true;
    }
    Atom *lhs = NULL;
    Atom *rhs = NULL;
    SymbolId head = SYMBOL_ID_NONE;
    if (!petta_program_equation_view(program, atom, &lhs, &rhs, &head))
        return true;
    if (lhs->expr.elems[0]->kind == ATOM_SYMBOL)
        head = atom_symbol_register_id(lhs->expr.elems[0]);
    Atom *execution = atom;
    if (atom->expr.len != 3u) {
        execution = space_equation_execution_view(&program->plans, atom);
        if (!execution) return false;
        lhs = execution->expr.elems[1];
        rhs = execution->expr.elems[2];
        if (!transferred || !plan)
            plan = petta_program_plan_equation(
                program, execution, SYMBOL_ID_NONE, NULL, 0u);
        if (!plan) return false;
    }
    /* The rule calls of an ordinary equation are expanded where it is
     * installed; a copied catalog keeps the expansion it was copied with. */
    Atom *expanded = transferred ? transferred->execution_equation : NULL;
    const SymbolId *translator_reads =
        transferred ? transferred->translator_reads : NULL;
    uint32_t translator_read_len =
        transferred ? transferred->translator_read_len : 0u;
    if (!transferred && code == CETTA_ATOM_ID_NONE && atom->expr.len == 3u &&
        atom_is_symbol_id(atom->expr.elems[0], g_builtin_syms.equals)) {
        const PettaPlanNode *expanded_plan = NULL;
        PettaTranslatorReads reads = {0};
        expanded = petta_program_translator_expand(
            program, space, atom, plan, true, &expanded_plan, &reads);
        if (expanded)
            plan = expanded_plan;
        bool kept = petta_program_translator_keep_reads(
            program, &reads, &translator_reads, &translator_read_len);
        if (!kept)
            return false;
    }
    if (expanded) {
        execution = expanded;
        lhs = execution->expr.elems[1];
        rhs = execution->expr.elems[2];
    }
    PettaProgramSpace *entry =
        petta_program_ensure_space(program, space);
    SpaceReadToken append_read = {0};
    SpaceTheoryToken append_program = {0};
    /* An explicit plan can contain held operands contributed by the
     * specializer. Never reconstruct such a plan from plain syntax. */
    bool on_entry = !plan && program->prepare_on_entry;
    bool notified_append = (plan || on_entry) && petta_program_space_single_append(
        entry, space, atom, &append_read, &append_program);
    if (!petta_program_space_reserve_equation(entry)) {
        return false;
    }
    PettaProgramEquation record = {
        .equation = atom, .head = head,
        .execution_equation = expanded, .translator_reads = translator_reads,
        .translator_read_len = translator_read_len,
        .translation = transferred ? transferred->translation : NULL,
    };
    if (code != CETTA_ATOM_ID_NONE &&
        !(text = term_universe_get_pinned_atom(space->native.universe, code)))
        return false;
    if (text) {
        /* Closing a source lambda, or giving a let names of its own, is a
         * translation at this occurrence. Further rule expansion starts from
         * the same syntax. */
        if (!petta_program_equation_view(program, text, &lhs, &rhs, NULL))
            return false;
        PettaRuleTranslation *initial = arena_alloc(&program->plans, sizeof(*initial));
        if (!initial)
            return false;
        *initial = (PettaRuleTranslation){.source = text, .executable = text};
        record.translation = initial;
    }
    if (on_entry) {
        record.deferred = arena_alloc(&program->plans, sizeof(*record.deferred));
        if (!record.deferred) return false;
        *record.deferred = NULL;
    } else if (!petta_program_prepare_record(program, &record,
            atom->expr.len == 3u && record.translation && !expanded
                ? record.translation->executable : execution, lhs, rhs, plan))
        return false;
    record.source_root = cetta_source_root_new();
    if (!record.source_root)
        return false;
    petta_program_space_append_reserved_equation(entry, record);
    if (root) *root = record.source_root;
    if (!transferred)
        petta_program_translator_observe(program, space, atom);
    if (notified_append &&
        entry->catalog_generation == entry->synchronized_catalog_generation + 1u &&
        entry->equation_len == entry->synchronized_equation_len + 1u &&
        space_read_token_unmoved(append_read, space) &&
        space_theory_token_matches_live_space(append_program, space)) {
        entry->synchronized_revision = append_read.revision;
        entry->synchronized_program = append_program;
        entry->synchronized_prefix_epoch = append_read.prefix_epoch;
        entry->synchronized_rule_atoms++;
        entry->synchronized_equation_len = entry->equation_len;
        entry->synchronized_catalog_generation = entry->catalog_generation;
    }
    return true;
}

bool petta_program_note_add(PettaProgram *program, Space *space, Atom *atom,
                            const PettaPlanNode *plan) {
    return petta_program_record_addition(program, space, atom, CETTA_ATOM_ID_NONE, NULL, plan, NULL, NULL);
}

static bool petta_pending_call_ready(const PettaProgram *program, Space *space,
                                     const PettaPendingCall *call) {
    for (; call; call = call->next) {
        if (!call->width) {
            if (petta_program_head_declared(program, call->head))
                return true;
        } else {
            CettaExprLen lo, hi;
            bool exact;
            if (space_rule_head_arity_bounds(space, call->head, &lo, &hi,
                    &exact, call->width - 1, petta_program_rule_forms(program)) && exact)
                return true;
        }
    }
    return false;
}

static bool petta_program_save_translation(PettaProgram *program,
        PettaProgramSpace *entry, PettaProgramEquation *record,
        const PettaRuleTranslation *work) {
    if (!work->executable && !work->pending && !record->translation)
        return true;
    PettaRuleTranslation *saved = arena_alloc(&program->plans, sizeof(*saved));
    if (!saved) return false;
    *saved = *work;
    saved->pending = NULL;
    for (PettaPendingCall *p = work->pending; p; p = p->next) {
        PettaPendingCall *item = arena_alloc(&program->plans, sizeof(*item));
        if (!item) return false;
        *item = (PettaPendingCall){p->head, p->width, saved->pending};
        saved->pending = item;
    }
    saved->executable = work->executable
        ? atom_deep_copy(&program->plans, work->executable) : work->source;
    Atom *lhs, *rhs;
    if (!saved->executable || !petta_program_equation_view(program,
            saved->executable, &lhs, &rhs, NULL))
        return false;
    const PettaPlanNode *plan = petta_program_plan_current(program, saved->executable);
    PettaProgramEquation updated = *record;
    updated.translation = saved;
    if (updated.execution_equation)
        updated.execution_equation = saved->executable;
    if (!plan || !petta_program_prepare_record(program, &updated, saved->executable, lhs, rhs, plan))
        return false;
    updated.plan_program_epoch = 0;
    *record = updated;
    if (saved->pending)
        entry->watches_translations = true;
    petta_program_space_commit_catalog_mutation_for_head(entry, record->head);
    return true;
}

/* Source identity survives catalog resynchronization, erasure of a different
 * equation, and movement of the record array. A replacement with identical
 * syntax has another identity and must never inherit an in-flight expansion. */
bool petta_program_translate_rules(PettaProgram *program, Space *space,
        uint64_t newest, PettaTranslateRules translate, void *context) {
    size_t i = 0, end = 0;
    {
        CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
        PETTA_PROGRAM_SECTION(program);
        PettaProgramSpace *entry = petta_program_find_space(program, space);
        if (!entry || !entry->equation_len) return true;
        end = entry->equation_len;
        if (!entry->watches_translations) {
            if (!newest) return true;
            if (entry->equations[end - 1].source_root == newest)
                i = end - 1;
        }
    }
    while (i < end) {
        PettaRuleTranslation work;
        {
            CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
            PETTA_PROGRAM_SECTION(program);
            PettaProgramSpace *entry = petta_program_find_space(program, space);
            if (!entry || i >= entry->equation_len) break;
            PettaProgramEquation *r = &entry->equations[i++];
            if (r->translating || (r->source_root != newest &&
                (!r->translation || !petta_pending_call_ready(
                    program, space, r->translation->pending))))
                continue;
            /* The structural translator has already replaced any calls
             * decided by written syntax. Run general rules on its result,
             * with the same plan, without entering those calls again. */
            work = (PettaRuleTranslation){.root = r->source_root,
                .source = r->translation ? r->translation->source
                        : r->execution_equation ? r->execution_equation : r->equation,
                .plan = r->translation ? NULL : r->plan};
            r->translating = true;
        }
        bool ok = translate(context, &work);
        {
            CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
            PETTA_PROGRAM_SECTION(program);
            PettaProgramSpace *entry = petta_program_find_space(program, space);
            if (!entry) return ok;
            size_t index = i - 1;
            if (index >= entry->equation_len ||
                entry->equations[index].source_root != work.root) {
                for (index = 0; index < entry->equation_len; index++)
                    if (entry->equations[index].source_root == work.root) break;
            }
            if (index < entry->equation_len) {
                PettaProgramEquation *r = &entry->equations[index];
                r->translating = false;
                if (ok) ok = petta_program_save_translation(program, entry, r, &work);
            }
        }
        if (!ok) return false;
    }
    return true;
}

/* An unnotified append can use the same certificate when the program's
 * callability cache describes exactly this space's complete view. Otherwise
 * the general synchronization retains authority. */
static bool petta_program_space_sync_one_append(
        PettaProgram *program, PettaProgramSpace *entry, Space *space) {
    if (!program || !entry || !space || program->space_len != 1u ||
        program->predeclared_callability.admits_any_head ||
        program->predeclared_callability.named_len != 0u)
        return false;
    Atom *atom = space_get_at64(space, entry->synchronized_rule_atoms);
    SpaceReadToken read = {0};
    SpaceTheoryToken token = {0};
    if (!atom || !petta_program_space_single_append(entry, space, atom, &read, &token) ||
        !petta_program_equation_view(program, atom, NULL, NULL, NULL))
        return false;
    bool on_entry = program->prepare_on_entry;
    const PettaPlanNode *plan = NULL;
    Atom *text;
    if (!petta_program_equation_text(program, atom, &text)) return false;
    if (!on_entry) {
        PettaCallabilityDomain callability = {0};
        const PettaCallabilityDomain *view = NULL;
        if (petta_program_callability_view(program, &callability, &view))
            plan = petta_plan_build(program, view, text ? text : atom);
        free(callability.named_heads);
        if (!plan) return false;
    }
    if (!space_read_token_unmoved(read, space) ||
        !space_theory_token_matches_live_space(token, space) ||
        !petta_program_record_addition(program, space, atom, CETTA_ATOM_ID_NONE,
                                       text, plan, NULL, NULL))
        return false;
    return entry->synchronized_snapshot &&
        entry->synchronized_revision == read.revision &&
        space_read_token_unmoved(read, space) &&
        space_theory_token_matches_live_space(token, space);
}

/* Whether the callability observations that formed this source plan still
 * hold in DOMAIN: the reads of CallabilityTranslation's refresh.  Each head
 * the plan decided is read again (relation admission and the extension
 * offer); value positions keep their interpretation, since evaluating a held
 * value is a separate translation boundary.  Iterative for deep terms. */
static bool petta_plan_reads_hold(const Atom *syntax,
        const PettaPlanNode *plan, const PettaCallabilityDomain *domain,
        bool *hold) {
    typedef struct {
        const Atom *syntax;
        const PettaPlanNode *plan;
    } Read;
    Read *reads = NULL;
    size_t len = 0u, cap = 0u;
    *hold = plan != NULL;
    if (!plan)
        return true;
    if (!petta_program_reserve((void **)&reads, &cap, 1u, sizeof(*reads)))
        return false;
    reads[len++] = (Read){syntax, plan};
    while (len > 0u) {
        Read read = reads[--len];
        if (!read.syntax || !read.plan) {
            free(reads);
            return false;
        }
        if (read.plan->role == PETTA_PLAN_VALUE ||
            read.syntax->kind != ATOM_EXPR)
            continue;
        if (read.plan->data_names) {
            if (!petta_data_names_call(read.plan->data_names, domain))
                continue;
            *hold = false;
            break;
        }
        CettaExprLen count = read.syntax->expr.len;
        if (count != read.plan->child_count) {
            free(reads);
            return false;
        }
        if (count && read.syntax->expr.elems[0]->kind == ATOM_SYMBOL &&
            (read.plan->relation_head_admitted != petta_callability_admits(
                 domain, atom_symbol_current_id(read.syntax->expr.elems[0])) ||
             read.plan->extension_offered !=
                 petta_program_head_applies_at_any_arity(
                     atom_symbol_current_id(read.syntax->expr.elems[0])))) {
            *hold = false;
            break;
        }
        /* The third input of the decision (petta_program_head_calls_offered):
         * a name the engine now serves, such as a foreign function imported
         * since, makes a data occurrence a call.  A typing frame is data
         * whatever its head names. */
        if (count && read.plan->role == PETTA_PLAN_DATA &&
            read.syntax->expr.elems[0]->kind == ATOM_SYMBOL &&
            atom_symbol_current_id(read.syntax->expr.elems[0]) != g_builtin_syms.colon &&
            atom_symbol_current_id(read.syntax->expr.elems[0]) != g_builtin_syms.arrow &&
            cetta_petta_head_names_extension(
                atom_symbol_current_id(read.syntax->expr.elems[0]))) {
            *hold = false;
            break;
        }
        if (!petta_program_reserve((void **)&reads, &cap, len + count,
                                    sizeof(*reads))) {
            free(reads);
            return false;
        }
        for (CettaExprIndex i = 0u; i < count; i++)
            reads[len++] = (Read){read.syntax->expr.elems[i],
                                 petta_plan_child(read.plan, i)};
    }
    free(reads);
    return true;
}

/* Collect heads whose callability was negative (no equations) when this plan
 * was built.  Under append-only growth (`prefix_epoch` unchanged and no
 * wildcard or `=e` alias changes), a positively admitted head remains
 * admitted, so only a negative head gaining an equation can change the plan.
 * False when they cannot all be named: then no stamp speaks for the plan. */
static __attribute__((cold, noinline)) bool petta_plan_collect_negative_read_heads(
        const Atom *syntax, const PettaPlanNode *plan,
        SymbolId **heads_out, size_t *len_out, size_t *cap_out) {
    typedef struct {
        const Atom *syntax;
        const PettaPlanNode *plan;
    } Read;
    if (!syntax || !plan)
        return false;
    Read *reads = NULL;
    size_t rlen = 0u, rcap = 0u;
    if (!petta_program_reserve((void **)&reads, &rcap, 1u, sizeof(*reads)))
        return false;
    reads[rlen++] = (Read){syntax, plan};
    while (rlen > 0u) {
        Read read = reads[--rlen];
        if (!read.syntax || !read.plan) {
            free(reads);
            return false;
        }
        if (read.plan->role == PETTA_PLAN_VALUE ||
            read.syntax->kind != ATOM_EXPR)
            continue;
        const PettaDataNames *names = read.plan->data_names;
        if (names) {
            if (!petta_program_reserve((void **)heads_out, cap_out,
                                       *len_out + names->count,
                                       sizeof(**heads_out))) {
                free(reads);
                return false;
            }
            for (uint32_t i = 0u; i < names->count; i++)
                (*heads_out)[(*len_out)++] = names->items[i];
            continue;
        }
        CettaExprLen count = read.syntax->expr.len;
        if (count != read.plan->child_count) {
            free(reads);
            return false;
        }
        if (count && read.syntax->expr.elems[0]->kind == ATOM_SYMBOL &&
            !read.plan->relation_head_admitted) {
            SymbolId sym = atom_symbol_current_id(read.syntax->expr.elems[0]);
            /* A head that is only text so far can still get equations, and
             * has no number to watch it by. */
            if (sym == SYMBOL_ID_NONE ||
                !petta_program_reserve((void **)heads_out, cap_out,
                                       *len_out + 1u, sizeof(**heads_out))) {
                free(reads);
                return false;
            }
            (*heads_out)[(*len_out)++] = sym;
        }
        if (!petta_program_reserve((void **)&reads, &rcap, rlen + count,
                                   sizeof(*reads))) {
            free(reads);
            return false;
        }
        for (CettaExprIndex i = 0u; i < count; i++)
            reads[rlen++] = (Read){read.syntax->expr.elems[i],
                                   petta_plan_child(read.plan, i)};
    }
    free(reads);
    return true;
}

/* Monotonic sums over every other live space in PROGRAM: since each counter is
 * strictly non-decreasing on a live space and membership changes bump
 * `space_membership_generation`, an equal tuple proves no other space changed.
 * What the calling thread's transaction has changed in other images counts
 * too, for that transaction (SCOPE_OUT) alone. */
static __attribute__((cold, noinline)) bool petta_program_other_spaces_digest(
        const PettaProgram *program, const PettaProgramSpace *exclude,
        uint64_t *eq_sum_out, uint64_t *alias_sum_out,
        uint64_t *prefix_sum_out, uint64_t *scope_out) {
    uint64_t eq_sum = 0u, alias_sum = 0u, prefix_sum = 0u, scope = 0u;
    for (size_t i = 0u; i < program->space_len; i++) {
        const PettaProgramSpace *other = &program->spaces[i];
        if (other == exclude)
            continue;
        /* Another branch may be ending it, and nothing holds its guard here. */
        if (!petta_program_space_is_live(other) || space_base(other->space))
            return false;
        if (CETTA_COORDINATION_ACTIVE()) {
            /* What another step has changed and not settled is no part of
             * the program plans are decided in. */
            const PettaCallabilityScan *scan = &other->definitions.scan;
            if (!other->definitions.read)
                return false;
            eq_sum += scan->equations.equation_revision;
            alias_sum += scan->equational_revision;
            prefix_sum += scan->read.prefix_epoch;
            continue;
        }
        SpaceEquationToken eq = space_equation_token(other->space);
        eq_sum += eq.equation_revision;
        alias_sum += space_equational_revision(other->space);
        prefix_sum += space_prefix_epoch(other->space);
    }
    const PettaTransactionCatalog *image = program->private_catalogs;
    while ((image = petta_program_redefined_image(program, image)) != NULL) {
        const Space *space = image->catalog.space;
        if (&image->catalog != exclude) {
            /* Nobody changes what a transaction has laid a layer over. */
            if (space_base(space) && !space_is_transaction_layer(space))
                return false;
            scope = petta_program_first_image(program)->catalog.instance_id;
            eq_sum += space_equation_revision(space);
            alias_sum += space_equational_revision(space);
            prefix_sum += space_prefix_epoch(space);
        }
        image = image->next;
    }
    *eq_sum_out = eq_sum;
    *alias_sum_out = alias_sum;
    *prefix_sum_out = prefix_sum;
    *scope_out = scope;
    return true;
}

/* No earlier lease or captured view can have observed a deferred record. Its
 * plan resolves the whole callability domain, including definitions that have
 * never been entered. */
static bool petta_prepare_first_use(PettaProgram *program,
        PettaProgramEquation *record, const PettaCallabilityDomain *domain,
        const CettaPettaPlanAuthority *authority, bool private_image) {
    Atom *code = petta_equation_running(record);
    PettaFirstUse **slot = record->deferred;
    PettaFirstUse *prior = *slot;
    if (prior && prior->code == code && prior->modules == petta_program_session_modules() &&
        petta_program_plan_authority_eq(&prior->authority, authority)) {
        bool holds = false;
        if (!petta_plan_reads_hold(prior->syntax, prior->plan, domain, &holds))
            return false;
        if (holds) {
            record->planning_syntax = prior->syntax;
            record->plan = prior->plan;
            record->equation_template_c0 = prior->closed;
            record->equation_template = prior->frame;
            record->static_variable_count = prior->variables;
            record->rhs_binds_variables = prior->binds;
            record->deferred = NULL;
            return true;
        }
    }
    Atom *lhs = NULL, *rhs = NULL;
    const PettaPlanNode *plan = petta_plan_build(program, domain, code);
    if (!plan || !petta_program_equation_view(program, code, &lhs, &rhs, NULL) ||
        !petta_program_prepare_record(program, record, code, lhs, rhs, plan))
        return false;
    /* The program lock protects this slot. A transaction shares no translator
     * state or validity epoch with the other copies. */
    if (private_image) {
        if (!prior) prior = arena_alloc(&program->plans, sizeof(*prior));
        if (prior) {
            *prior = (PettaFirstUse){
                .code = code, .syntax = record->planning_syntax, .plan = record->plan,
                .closed = record->equation_template_c0, .frame = record->equation_template,
                .authority = *authority, .modules = petta_program_session_modules(),
                .variables = record->static_variable_count, .binds = record->rhs_binds_variables,
            };
            *slot = prior;
        }
    }
    return true;
}

/* PLAN is made of the record's syntax. */
static bool petta_program_note_plan(PettaProgram *program,
        PettaProgramEquation *record, const PettaPlanNode *plan) {
    PettaEarlierPlan *note = arena_alloc(&program->plans, sizeof(*note));
    if (!note)
        return false;
    *note = (PettaEarlierPlan){record->planning_syntax, plan, record->earlier};
    record->earlier = note;
    return true;
}

/* Read the plan of a record of ENTRY against the current program. It holds, or
 * *FRESH is the plan decided anew. A record without a plan is prepared. */
static bool petta_program_check_record_plan(PettaProgram *program,
        const PettaProgramSpace *entry, const PettaCallabilityDomain *domain,
        PettaProgramEquation *record, uint64_t clock, const PettaPlanNode **fresh) {
    *fresh = NULL;
    if (record->deferred) {
        const CettaPettaPlanAuthority authority = petta_program_plan_authority();
        if (!petta_prepare_first_use(program, record, domain, &authority,
                petta_program_space_is_private(program, entry->space)))
            return false;
        record->plan_program_epoch = clock;
        return true;
    }
    Atom *syntax = record->planning_syntax;
    bool hold = false;
    if (!petta_plan_reads_hold(syntax, record->plan, domain, &hold))
        return false;
    if (hold) {
        record->plan_program_epoch = clock;
        return true;
    }
    /* A transaction with definitions of its own and the rest of the program
     * can call by turns, so the last few plans of the syntax are tried again. */
    const PettaEarlierPlan *each = record->earlier;
    const bool first = !each || each->syntax != syntax;
    for (unsigned tried = 0u; tried < 8u && each && each->syntax == syntax;
         tried++, each = each->next) {
        if (!petta_plan_reads_hold(syntax, each->plan, domain, &hold))
            return false;
        if (hold) {
            *fresh = each->plan;
            return true;
        }
    }
    const PettaPlanNode *plan = petta_plan_build(program, domain, syntax);
    const PettaPlanNode *old_rhs = petta_plan_child(record->plan, 2u);
    if (!plan || (record->equation_template &&
            !petta_plan_assign_equation_variable_slots(
                syntax, plan, record->equation_template)) ||
        (old_rhs && old_rhs->open_template_admitted &&
         !petta_plan_mark_open_template_admitted(petta_plan_child(plan, 2u))) ||
        (first && !petta_program_note_plan(program, record, record->plan)) ||
        !petta_program_note_plan(program, record, plan))
        return false;
    *fresh = plan;
    return true;
}

/* Entered equations take plans decided against the current program.  Each
 * plan records the program clock it was decided under: while the clock
 * stands, so does the plan (petta_program_clock).  Once it has moved, if this head
 * bucket carries a per-head version stamp over its negative read heads and
 * neither the space prefix nor any watched head nor any other space changed,
 * every plan in the bucket holds without rescanning callability or walking
 * plan trees.  Otherwise the plan's reads are checked against the current
 * program, and a plan whose reads changed is decided again. */
static bool petta_program_revalidate_plans(PettaProgram *program,
        PettaProgramSpace *entry, SymbolId head) {
    if (!program || !entry || !program->revalidate_plans)
        return true;
    uint64_t clock = petta_program_clock(program);
    PettaCallabilityDomain local = {0};
    const PettaCallabilityDomain *domain = NULL;
    typedef struct {
        size_t index;
        const PettaPlanNode *plan;
    } Update;
    Update *updates = NULL;
    size_t len = 0u, cap = 0u;
    bool indexed = head != SYMBOL_ID_NONE &&
        (!entry->head_index_dirty ||
         petta_program_space_rebuild_head_index(entry));
    PettaProgramHeadBucket *head_bucket = NULL;
    if (indexed) {
        size_t bidx = petta_program_head_bucket_lower_bound(entry, head);
        if (bidx < entry->head_bucket_len &&
            entry->head_buckets[bidx].head == head)
            head_bucket = &entry->head_buckets[bidx];
    }
    const PettaProgramHeadBucket *wildcard_bucket =
        indexed ? petta_program_space_find_head_bucket(entry, SYMBOL_ID_NONE) : NULL;
    if (head_bucket && !wildcard_bucket &&
        head_bucket->plan_clock_valid &&
        head_bucket->plan_clock_epoch == clock)
        return true;
    /* Fast per-head version-counter check under append-only growth when no
     * wildcard equations exist and no other space in the program changed:
     * avoids callability rebuild and AST walks on unrelated head edits. */
    uint64_t other_eq = 0u, other_alias = 0u, other_prefix = 0u, other_scope = 0u;
    CettaPettaPlanAuthority plan_authority = petta_program_plan_authority();
    PettaProgramHeadPlanStamp *ps = head_bucket ? head_bucket->plan_stamp : NULL;
    if (ps && ps->valid && !wildcard_bucket && head_bucket->len > 0u &&
        entry->space && !entry->space->overlay_base &&
        ps->prefix_epoch == space_prefix_epoch(entry->space) &&
        ps->equational_rev == space_equational_revision(entry->space) &&
        ps->space_membership_gen == program->space_membership_generation &&
        ps->predeclared_gen == program->predeclared_generation &&
        ps->modules == petta_program_session_modules() &&
        petta_program_plan_authority_eq(&ps->authority, &plan_authority) &&
        petta_program_other_spaces_digest(
            program, entry, &other_eq, &other_alias, &other_prefix, &other_scope) &&
        ps->other_eq_sum == other_eq &&
        ps->other_alias_sum == other_alias &&
        ps->other_prefix_sum == other_prefix &&
        ps->other_scope == other_scope &&
        (ps->read_head_len == 0u ||
         (ps->head_stamp.active &&
          space_theory_head_set_clock_current(
              entry->space, ps->read_heads,
              ps->read_head_len, &ps->head_stamp)))) {
        for (size_t at = 0u; at < head_bucket->len; at++) {
            size_t idx = head_bucket->record_indices[at];
            if (idx < entry->equation_len)
                entry->equations[idx].plan_program_epoch = clock;
        }
        head_bucket->plan_clock_epoch = clock;
        head_bucket->plan_clock_valid = true;
        return true;
    }
    const PettaProgramHeadBucket *buckets[2] = {head_bucket, wildcard_bucket};
    bool ok = true;
    bool checked_any = false;
    /* A plan decided on definitions the calling thread's step has not ended
     * is for that step alone. */
    uint64_t decided = clock;
    for (size_t family = 0u; ok && family < (indexed ? 2u : 1u); family++) {
        const PettaProgramHeadBucket *bucket = buckets[family];
        size_t count = indexed ? (bucket ? bucket->len : 0u) : entry->equation_len;
        for (size_t at = 0u; ok && at < count; at++) {
            size_t index = indexed ? bucket->record_indices[at] : at;
            PettaProgramEquation *record = &entry->equations[index];
            if (head != SYMBOL_ID_NONE && record->head != SYMBOL_ID_NONE &&
                record->head != head)
                continue;
            if (!record->deferred && record->plan_program_epoch == clock)
                continue;
            checked_any = true;
            if (!domain &&
                !petta_program_callability_view(program, &local, &domain)) {
                ok = false;
                break;
            }
            if (domain == &local)
                decided = 0u;
            const PettaPlanNode *plan = NULL;
            ok = petta_program_check_record_plan(program, entry, domain, record, decided, &plan);
            if (ok && plan)
                ok = petta_program_reserve((void **)&updates, &cap,
                                           len + 1u, sizeof(*updates));
            if (ok && plan)
                updates[len++] = (Update){index, plan};
        }
    }
    if (ok) {
        for (size_t i = 0u; i < len; i++) {
            PettaProgramEquation *record = &entry->equations[updates[i].index];
            record->plan = updates[i].plan;
            record->plan_program_epoch = decided;
        }
        if (len) {
            if (head_bucket && head_bucket->plan_stamp) {
                head_bucket->plan_stamp->head_stamp.active = 0u;
                head_bucket->plan_stamp->valid = false;
            }
            petta_program_space_commit_catalog_mutation_for_head(entry, head);
        } else if (checked_any && decided && head_bucket && !wildcard_bucket &&
                   head_bucket->len > 0u && entry->space &&
                   !entry->space->overlay_base) {
            if (head_bucket->plan_revalidations < 2u)
                head_bucket->plan_revalidations++;
            if ((head_bucket->plan_revalidations >= 2u ||
                 entry->space->head_clocks != NULL) &&
                petta_program_other_spaces_digest(
                    program, entry, &other_eq, &other_alias, &other_prefix, &other_scope)) {
                SymbolId *heads = NULL;
                size_t hlen = 0u, hcap = 0u;
                bool collected = true;
                for (size_t at = 0u; collected && at < head_bucket->len; at++) {
                    size_t idx = head_bucket->record_indices[at];
                    if (idx >= entry->equation_len) {
                        collected = false;
                        break;
                    }
                    const PettaProgramEquation *rec = &entry->equations[idx];
                    Atom *syn = rec->planning_syntax;
                    collected = petta_plan_collect_negative_read_heads(
                        syn, rec->plan, &heads, &hlen, &hcap);
                }
                if (collected && hlen <= UINT32_MAX) {
                    SpaceHeadSetStamp stamp = {0};
                    size_t unique = 0u;
                    bool stamped = true;
                    if (hlen > 0u) {
                        qsort(heads, hlen, sizeof(*heads), petta_plan_head_compare);
                        unique = 1u;
                        for (size_t i = 1u; i < hlen; i++)
                            if (heads[i] != heads[unique - 1u])
                                heads[unique++] = heads[i];
                        stamped = space_theory_head_set_clock_capture(
                            (Space *)entry->space, heads, (uint32_t)unique,
                            SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_ALIAS,
                            &stamp);
                    }
                    if (stamped) {
                        PettaProgramHeadPlanStamp *dst = head_bucket->plan_stamp;
                        if (!dst) {
                            dst = calloc(1u, sizeof(*dst));
                            head_bucket->plan_stamp = dst;
                        }
                        if (dst) {
                            free(dst->read_heads);
                            dst->read_heads = unique ? heads : NULL;
                            dst->read_head_len = (uint32_t)unique;
                            dst->head_stamp = stamp;
                            dst->prefix_epoch = space_prefix_epoch(entry->space);
                            dst->equational_rev = space_equational_revision(entry->space);
                            dst->space_membership_gen = program->space_membership_generation;
                            dst->other_eq_sum = other_eq;
                            dst->other_alias_sum = other_alias;
                            dst->other_prefix_sum = other_prefix;
                            dst->other_scope = other_scope;
                            dst->predeclared_gen = program->predeclared_generation;
                            dst->modules = petta_program_session_modules();
                            dst->authority = petta_program_plan_authority();
                            dst->valid = true;
                            if (unique)
                                heads = NULL;
                        }
                    }
                }
                free(heads);
            }
        }
        if (decided && head_bucket && !wildcard_bucket) {
            head_bucket->plan_clock_epoch = clock;
            head_bucket->plan_clock_valid = true;
        }
    }
    free(updates);
    free(local.named_heads);
    return ok;
}


/* This is deliberately not a test of the logical term key. A closed
 * nullary literal needs no opening of its own, and its sole decoration
 * is closed and comparable as data. Mixed/nested evidence keeps the
 * source-only path. */
static Atom *petta_closed_partial_body(const Atom *equation) {
    if (!equation || equation->kind != ATOM_EXPR || equation->expr.len != 3u ||
        !atom_is_symbol_id(equation->expr.elems[0], g_builtin_syms.equals))
        return NULL;
    const Atom *lhs = equation->expr.elems[1];
    Atom *body = equation->expr.elems[2];
    if (lhs->kind != ATOM_EXPR || lhs->expr.len != 1u ||
        lhs->expr.elems[0]->kind != ATOM_SYMBOL ||
        atom_has_vars(body) || atom_structural_has_rational(body))
        return NULL;
    Atom *evidence = atom_petta_partial_evidence(body);
    if (!evidence || atom_has_vars(evidence) || atom_structural_has_rational(evidence) ||
        atom_holds_petta_partial_evidence(evidence) ||
        atom_holds_petta_partial_evidence(body->expr.elems[1]) ||
        atom_holds_petta_partial_evidence(body->expr.elems[2]))
        return NULL;
    return body;
}

bool petta_program_observe_addition(
    PettaProgram *program, Space *space, Arena *storage,
    Atom *atom, AtomId code, const PettaPlanNode *plan, uint64_t *root) {
    *root = 0;
    if (!storage)
        return petta_program_record_addition(program, space, atom, code, NULL, plan, root, NULL);
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    if (!program || !space || !atom)
        return false;
    if (!petta_program_atom_affects_metadata(atom))
        return true;
    Atom *recorded = space_store_atom(space, storage, atom);
    if (recorded && petta_closed_partial_body(atom)) {
        /* Keep the witnessed literal beside the program's plan. The
         * store's syntax key, kept by space_store_atom, is not that value. */
        Atom *witness = atom_deep_copy(&program->plans, atom);
        if (witness)
            recorded = witness;
    }
    return recorded &&
        petta_program_record_addition(program, space, recorded, code, NULL, plan, root, NULL);
}

static void petta_program_note_remove_all_catalog(
    PettaProgram *program, Space *space, Atom *atom) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    PettaProgramSpace *entry =
        petta_program_find_space(program, space);
    if (!atom)
        return;
    SymbolId removed_head = SYMBOL_ID_NONE;
    /* Only equations are recorded. */
    if (!entry || !petta_program_equation_view(program, atom, NULL, NULL, &removed_head))
        return;
    petta_program_space_settle_pending(entry, removed_head);
    (void)petta_program_space_remove_all_matching_equations(entry, atom, removed_head);
}

static void petta_program_note_remove_one_catalog(
    PettaProgram *program, Space *space, Atom *atom) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    PettaProgramSpace *entry =
        petta_program_find_space(program, space);
    if (!atom)
        return;
    SymbolId removed_head = SYMBOL_ID_NONE;
    if (!entry || !petta_program_equation_view(program, atom, NULL, NULL, &removed_head))
        return;
    petta_program_space_settle_pending(entry, removed_head);
    size_t exact = SIZE_MAX;
    size_t alpha = SIZE_MAX;
    size_t alpha_count = 0u;
    for (size_t index = 0u;
         index < entry->equation_len; index++) {
        Atom *candidate = entry->equations[index].equation;
        if (atom_eq(candidate, atom)) {
            exact = index;
            break;
        }
        if (atom_alpha_eq(candidate, atom)) {
            alpha = index;
            alpha_count++;
        }
    }
    size_t remove =
        exact != SIZE_MAX
            ? exact
            : (alpha_count == 1u ? alpha : SIZE_MAX);
    if (remove == SIZE_MAX)
        return;
    petta_program_space_remove_equations_at(entry, &remove, 1u);
}

void petta_program_note_remove_all(
    PettaProgram *program, Space *space, Atom *atom) {
    petta_program_note_remove_all_catalog(program, space, atom);
    petta_program_translator_observe(program, space, atom);
}

void petta_program_note_remove_one(
    PettaProgram *program, Space *space, Atom *atom) {
    petta_program_note_remove_one_catalog(program, space, atom);
    petta_program_translator_observe(program, space, atom);
}

bool petta_program_synchronize_space(
        PettaProgram *program, Space *space) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    if (!program || !space)
        return false;
    /* A payload's layer that has no equation of its own is no program: the
     * one below it is compiled. */
    space = space_theory_source(space);
    PettaProgramSpace *current =
        petta_program_find_space(program, space);
    uint64_t revision = space_revision(space);
    if (current && current->synchronized_snapshot) {
        if (current->synchronized_revision == revision)
            return true;
        /* A data-only mutation leaves the program as it was. */
        if (space_theory_token_matches_live_space(
                current->synchronized_program, space)) {
            current->synchronized_revision = revision;
            current->synchronized_prefix_epoch = space_prefix_epoch(space);
            current->synchronized_rule_atoms = space_rule_occurrences64(space);
            return true;
        }
        if (petta_program_space_sync_one_append(program, current, space))
            return true;
    }

    SpaceReadToken read = space_read_token(space);
    SpaceView view = space_view(space);
    SpaceTheoryToken program_token = view.token;
    CettaCount atom_count = space_length64(space);
    CettaCount rule_atoms = space_rule_occurrences64(space);
    bool on_entry = program->prepare_on_entry;
    CettaCount view_count = on_entry ? atom_count : space_view_length64(space);
    PettaCallabilityDomain callability = {0};
    bool ok = true;
    /* The view's first atoms are the space's own; the equations among them,
     * in order, are the ones compiled below. */
    CettaIndex *own_rules = NULL;
    size_t own_rule_len = 0u, own_rule_cap = 0u;
    /* Imported heads are callable in this view, while each equation remains
     * owned by its defining space's occurrence catalog below. */
    for (CettaIndex index = 0u; ok && index < view_count; index++) {
        if (!space_occurrence_may_be_definition(view.space, index, false))
            continue;
        Atom *atom = space_view_get_at64(space, index);
        Atom *lhs = NULL;
        SymbolId head = SYMBOL_ID_NONE;
        if (!atom) {
            ok = false;
        } else if (petta_program_equation_view(program,
                       atom, &lhs, NULL, &head)) {
            if (index < atom_count) {
                if (own_rule_len == own_rule_cap) {
                    size_t cap = own_rule_cap ? own_rule_cap * 2u : 16u;
                    CettaIndex *grown =
                        realloc(own_rules, cap * sizeof(*own_rules));
                    if (!grown) {
                        ok = false;
                        break;
                    }
                    own_rules = grown;
                    own_rule_cap = cap;
                }
                own_rules[own_rule_len++] = index;
            }
            if (on_entry) continue;
            if (petta_equation_lhs_admits_any_named_head(lhs)) {
                callability.admits_any_head = true;
            } else if (head != SYMBOL_ID_NONE) {
                ok = petta_callability_insert_named(
                    &callability, head);
            }
        }
    }

    /* Match retained occurrences in source order. A new live occurrence
     * records its syntax and source root now. Its first head lease (or a
     * full snapshot) compiles against the same view as plan refresh. */
    PettaProgramSpace *entry =
        ok ? petta_program_ensure_space(program, space) : NULL;
    PettaProgramEquation *known = NULL;
    size_t known_len = 0u;
    bool *taken = NULL;
    if (entry) {
        entry->synchronized_snapshot = false;
        known = entry->equations;
        known_len = entry->equation_len;
        entry->equations = NULL;
        entry->equation_len = 0u;
        entry->equation_cap = 0u;
        petta_program_space_dispose_catalog(entry);
        taken = known_len ? calloc(known_len, sizeof(*taken)) : NULL;
        ok = !known_len || taken;
    } else {
        ok = false;
    }
    size_t cursor = 0u;
    for (size_t rule = 0u; ok && rule < own_rule_len; rule++) {
        Atom *atom = space_get_at64(space, own_rules[rule]);
        size_t match = known_len;
        if (cursor < known_len && !taken[cursor] &&
            atom_eq(known[cursor].equation, atom)) {
            match = cursor++;
        } else {
            for (size_t candidate = 0u;
                 candidate < known_len; candidate++) {
                if (!taken[candidate] &&
                    atom_eq(known[candidate].equation, atom)) {
                    match = candidate;
                    break;
                }
            }
        }
        if (match < known_len) {
            taken[match] = true;
            ok = petta_program_space_reserve_equation(entry);
            if (ok)
                petta_program_space_append_reserved_equation(
                    entry, known[match]);
            continue;
        }
        Atom *text;
        ok = petta_program_equation_text(program, atom, &text);
        const PettaPlanNode *plan = on_entry || !ok ? NULL
            : petta_plan_build(program, &callability, text ? text : atom);
        ok = ok && (on_entry || plan) && petta_program_record_addition(
            program, space, atom, CETTA_ATOM_ID_NONE, text, plan, NULL, NULL);
    }
    free(taken);
    free(known);
    free(own_rules);
    free(callability.named_heads);

    if (!ok || !space_read_token_unmoved(read, space)) {
        petta_program_forget_space(program, space);
        return false;
    }
    PettaProgramSpace *installed =
        petta_program_ensure_space(program, space);
    if (!installed) {
        petta_program_forget_space(program, space);
        return false;
    }
    installed->synchronized_revision = read.revision;
    installed->synchronized_program = program_token;
    installed->synchronized_prefix_epoch = read.prefix_epoch;
    installed->synchronized_rule_atoms = rule_atoms;
    installed->synchronized_equation_len = installed->equation_len;
    installed->synchronized_catalog_generation = installed->catalog_generation;
    installed->synchronized_snapshot = true;
    /* The walk above read what the space defines, if that is nothing. */
    if (!own_rule_len)
        petta_space_definitions_none(program, installed);
    return true;
}

bool petta_program_prepare_space(PettaProgram *program, Space *space) {
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
    if (!petta_program_synchronize_space(program, space))
        return false;
    PETTA_PROGRAM_SECTION(program);
    PettaProgramSpace *entry = petta_program_find_space(program, space);
    return entry &&
        petta_program_revalidate_plans(program, entry, SYMBOL_ID_NONE);
}

static int petta_program_snapshot_catalog(
    const PettaProgram *program, const Space *space,
    const CettaCheckpointCompare *read, const PettaProgramSpace **out) {
    *out = NULL;
    if (!read->service(read->context, "program.catalog.header", 1u, 0u))
        return -1;
    if (!program || !space || program->space_len > program->space_cap ||
        (program->space_len && !program->spaces) ||
        space->kind != SPACE_KIND_ATOM || space->overlay_base ||
        space->dep_count || space->imported_len)
        return 0;
    uint64_t instance = space_instance_id(space);
    for (size_t i = 0u; i < program->space_len; i++) {
        if (!read->service(read->context, "program.catalog.entry", 1u, 0u))
            return -1;
        const PettaProgramSpace *entry = &program->spaces[i];
        if (entry->space != space || entry->instance_id != instance)
            continue;
        if (*out)
            return 0;
        *out = entry;
    }
    if (!read->service(read->context, "program.catalog.current", 1u, 0u))
        return -1;
    const PettaProgramSpace *entry = *out;
    return entry && entry->synchronized_snapshot &&
        entry->synchronized_revision == space_revision(space) &&
        space_theory_token_matches_live_space(entry->synchronized_program, space) &&
        entry->equation_len <= entry->equation_cap &&
        (!entry->equation_len || entry->equations) ? 1 : 0;
}

int petta_program_snapshot_semantics_compare(
    const PettaProgram *left, const Space *left_space,
    const PettaProgram *right, const Space *right_space,
    const CettaCheckpointCompare *read) {
    if (!read || !read->scalar || !read->atom || !read->service ||
        !read->service_release)
        return -1;
    const PettaProgramSpace *a = NULL, *b = NULL;
    int found = petta_program_snapshot_catalog(left, left_space, read, &a);
    if (found != 1)
        return found;
    found = petta_program_snapshot_catalog(right, right_space, read, &b);
    if (found != 1)
        return found;
    if (!read->service(read->context, "program.snapshot.tokens", 1u, 0u))
        return -1;
    SpaceReadToken left_read = space_read_token(left_space);
    SpaceReadToken right_read = space_read_token(right_space);
    uint64_t left_generation = a->catalog_generation;
    uint64_t right_generation = b->catalog_generation;
    if (!read->scalar(read->context, "program.graded", left->graded_equations,
                       right->graded_equations))
        return -1;
    if (left->graded_equations != right->graded_equations)
        return 0;
    if (!read->scalar(read->context, "program.callability-refresh", left->revalidate_plans,
                       right->revalidate_plans))
        return -1;
    if (left->revalidate_plans != right->revalidate_plans)
        return 0;
    if (!read->scalar(read->context, "program.rule-forms", left->admitted_rule_forms,
                       right->admitted_rule_forms))
        return -1;
    if (left->admitted_rule_forms != right->admitted_rule_forms)
        return 0;
    if (!read->service(read->context, "program.intrinsic-policy", 1u, 0u))
        return -1;
    if (left->is_host_intrinsic != right->is_host_intrinsic)
        return 0;
    CettaCount rows = space_length64(left_space);
    CettaCount other_rows = space_length64(right_space);
    if (!read->scalar(read->context, "program.rows", rows, other_rows))
        return -1;
    if (rows != other_rows)
        return 0;
    size_t equation = 0u;
    for (CettaIndex i = 0u; i < rows; i++) {
        if (!read->service(read->context, "program.row", 1u, 0u))
            return -1;
        Atom *x = space_get_at64(left_space, i);
        Atom *y = space_get_at64(right_space, i);
        if (!x || !y)
            return 0;
        if (!read->atom(read->context, "program.row.image", x, y))
            return -1;
        bool ax = petta_program_admits_equation(left, x);
        bool by = petta_program_admits_equation(right, y);
        if (!read->scalar(read->context, "program.row.equation", ax, by))
            return -1;
        if (ax != by)
            return 0;
        if (!ax)
            continue;
        if (!read->service(read->context, "program.occurrence", 1u, 0u))
            return -1;
        if (equation >= a->equation_len || equation >= b->equation_len)
            return 0;
        const PettaProgramEquation *p = &a->equations[equation];
        const PettaProgramEquation *q = &b->equations[equation];
        /* Current row pointers are the occurrence map. Equal old catalog
         * syntax is insufficient to authenticate a borrowed source root. */
        if (p->equation != x || q->equation != y || !p->plan || !q->plan ||
            !p->planning_syntax || !q->planning_syntax)
            return 0;
        if (!read->scalar(read->context, "program.equation.head", p->head, q->head))
            return -1;
        if (p->head != q->head)
            return 0;
        int equal = petta_plan_semantics_compare(p->plan, q->plan,
            left->revalidate_plans ? p->planning_syntax : NULL,
            right->revalidate_plans ? q->planning_syntax : NULL, read);
        if (equal != 1)
            return equal;
        equation++;
    }
    if (!read->scalar(read->context, "program.catalog.length", a->equation_len,
                       b->equation_len))
        return -1;
    if (equation != a->equation_len || equation != b->equation_len)
        return 0;
    if (!read->service(read->context, "program.snapshot.current", 1u, 0u))
        return -1;
    return a->catalog_generation == left_generation &&
        b->catalog_generation == right_generation &&
        space_read_token_unmoved(left_read, left_space) &&
        space_read_token_unmoved(right_read, right_space) &&
        space_theory_token_matches_live_space(a->synchronized_program, left_space) &&
        space_theory_token_matches_live_space(b->synchronized_program, right_space) ? 1 : 0;
}

typedef enum {
    PETTA_PORTABLE_RELATION_VISITING = 1,
    PETTA_PORTABLE_RELATION_ACCEPTED,
    PETTA_PORTABLE_RELATION_REJECTED,
} PettaPortableRelationState;

typedef struct {
    SymbolId head;
    CettaExprLen arity;
    PettaPortableRelationState state;
} PettaPortableRelation;

typedef struct {
    PettaProgram *program;
    PettaProgramSpace *catalog;
    PettaPortableRelation *relations;
    size_t relation_len;
    size_t relation_cap;
    bool eager_arguments;
} PettaPortableExecutionCheck;

/* The records of one head, in the order of the program; all records while
 * the index of functions cannot be had. */
typedef struct {
    const PettaProgramSpace *catalog;
    const PettaProgramHeadBucket *bucket;
    size_t at;
    bool all;
} PettaHeadRecords;

static PettaHeadRecords petta_head_records(
        PettaProgramSpace *catalog, SymbolId head) {
    bool indexed = !catalog->head_index_dirty ||
        petta_program_space_rebuild_head_index(catalog);
    return (PettaHeadRecords){
        .catalog = catalog, .all = !indexed,
        .bucket = indexed ? petta_program_space_find_head_bucket(catalog, head) : NULL,
    };
}

static const PettaProgramEquation *petta_head_records_next(PettaHeadRecords *records) {
    size_t len = records->all ? records->catalog->equation_len
        : records->bucket ? records->bucket->len : 0u;
    if (records->at >= len)
        return NULL;
    size_t index = records->at++;
    return &records->catalog->equations[
        records->all ? index : records->bucket->record_indices[index]];
}

static bool petta_portable_relation_presence(
        const PettaPortableExecutionCheck *check,
        SymbolId head, CettaExprLen arity,
        bool *exact_out, bool *open_out) {
    if (exact_out)
        *exact_out = false;
    if (open_out)
        *open_out = false;
    if (!check || !check->catalog || head == SYMBOL_ID_NONE ||
        !exact_out || !open_out) {
        return false;
    }
    const SymbolId names[2] = {head, SYMBOL_ID_NONE};
    for (unsigned pass = 0u; pass < 2u; pass++) {
        bool *found = pass ? open_out : exact_out;
        const PettaProgramEquation *record;
        PettaHeadRecords records = petta_head_records(check->catalog, names[pass]);
        while (!*found && (record = petta_head_records_next(&records))) {
            Atom *lhs = NULL;
            if (!petta_rule_syntax_view(
                    record->equation,
                    CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_DIRECTIONAL, true,
                    &lhs, NULL, NULL) ||
                !lhs || lhs->kind != ATOM_EXPR || lhs->expr.len == 0u ||
                lhs->expr.len - 1u != arity)
                continue;
            Atom *lhs_head = lhs->expr.elems[0];
            bool named = lhs_head && lhs_head->kind == ATOM_SYMBOL;
            *found = pass ? !named : named && atom_symbol_current_id(lhs_head) == head;
        }
    }
    return true;
}

/* Whether every record is an ordinary equation with a call on its left. */
static bool petta_program_space_is_ordinary(PettaProgramSpace *catalog) {
    for (; catalog->ordinary_len < catalog->equation_len; catalog->ordinary_len++) {
        Atom *lhs = NULL;
        if (!petta_rule_syntax_view(
                catalog->equations[catalog->ordinary_len].equation,
                CETTA_RULE_SYNTAX_ORDINARY, false, &lhs, NULL, NULL) ||
            !lhs || lhs->kind != ATOM_EXPR || !lhs->expr.len)
            return false;
    }
    return true;
}

static Atom *petta_record_left(const PettaProgramSpace *catalog,
        const PettaProgramHeadBucket *bucket, size_t at) {
    Atom *equation = catalog->equations[bucket->record_indices[at]].equation, *lhs = NULL;
    return petta_rule_syntax_view(equation, CETTA_RULE_SYNTAX_ORDINARY, false, &lhs, NULL, NULL)
        ? lhs : NULL;
}

static CettaPatternShows petta_left_shows(void *context, Atom *part) {
    (void)context;
    return atom_is_carrier(part)
        ? CETTA_PATTERN_SHOWS_NOTHING : CETTA_PATTERN_SHOWS_ITSELF;
}

static bool petta_lefts_meet(void *context, uint32_t left, uint32_t right) {
    Atom *const *patterns = context;
    return cetta_patterns_overlap(patterns[left], patterns[right]);
}

/* Whether two equations of a function can fit one call. */
static bool petta_program_bucket_overlaps(
        const PettaProgramSpace *catalog, PettaProgramHeadBucket *bucket) {
    if (bucket->overlap_known)
        return bucket->overlaps;
    Atom **patterns = bucket->len <= UINT32_MAX
        ? cetta_malloc(sizeof(*patterns) * (bucket->len + 1u)) : NULL;
    bool applications = patterns != NULL;
    for (size_t i = 0u; applications && i < bucket->len; i++) {
        patterns[i] = petta_record_left(catalog, bucket, i);
        applications = patterns[i] && patterns[i]->kind == ATOM_EXPR;
    }
    const CettaPatternPairs pairs = {patterns, petta_left_shows, petta_lefts_meet};
    bucket->overlaps = !applications || cetta_some_patterns_meet(
        patterns, (uint32_t)bucket->len, &pairs);
    bucket->overlap_known = true;
    free(patterns);
    return bucket->overlaps;
}

static bool petta_portable_structural_data(
        PettaPortableExecutionCheck *check, Atom *atom) {
    if (!check || !atom)
        return false;
    if (atom->kind != ATOM_EXPR)
        return true;
    if (atom->expr.len == 0u)
        return true;
    Atom *head = atom->expr.elems[0];
    if (!head)
        return false;
    if (head->kind != ATOM_SYMBOL) {
        if (!check->eager_arguments)
            return false;
        /* An inert tuple head stays data. A computed or captured callable
         * is outside this structural execution qualification. */
        if (head->kind == ATOM_VAR ||
            !petta_portable_structural_data(check, head))
            return false;
        for (CettaExprIndex i = 1u; i < atom->expr.len; ++i)
            if (!petta_portable_structural_data(check, atom->expr.elems[i]))
                return false;
        return true;
    }
    if (
        petta_semantics_is_open_cons_value(atom) ||
        petta_semantics_is_cons_constraint(atom) ||
        petta_program_head_is_intrinsic(atom_symbol_current_id(head)) ||
        is_grounded_op(atom_symbol_current_id(head))) {
        return false;
    }
    bool exact = false;
    bool open = false;
    if (!petta_portable_relation_presence(
            check, atom_symbol_current_id(head), atom->expr.len - 1u,
            &exact, &open) || exact || open) {
        return false;
    }
    for (CettaExprIndex index = 1u;
         index < atom->expr.len; index++) {
        if (!petta_portable_structural_data(
                check, atom->expr.elems[index])) {
            return false;
        }
    }
    return true;
}

static bool petta_portable_relation_check(
    PettaPortableExecutionCheck *check,
    SymbolId head, CettaExprLen arity);

static bool petta_portable_executable(
        PettaPortableExecutionCheck *check, Atom *atom) {
    if (!check || !atom)
        return false;
    if (atom->kind != ATOM_EXPR || atom->expr.len == 0u)
        return true;
    if (check->eager_arguments && atom_is_error(atom))
        return true;
    Atom *head = atom->expr.elems[0];
    if (!head || head->kind != ATOM_SYMBOL)
        return check->eager_arguments &&
            petta_portable_structural_data(check, atom);

    bool exact = false;
    bool open = false;
    if (!petta_portable_relation_presence(
            check, atom_symbol_current_id(head), atom->expr.len - 1u,
            &exact, &open) || open) {
        return false;
    }
    if (check->eager_arguments) {
        if ((atom_symbol_current_id(head) == g_builtin_syms.if_text &&
             (atom->expr.len == 3u || atom->expr.len == 4u)) ||
            (atom_symbol_current_id(head) == g_builtin_syms.let && atom->expr.len == 4u)) {
            /* HE retains the raw let pattern and the held control bodies;
             * their later interpretation uses its typed-call host service. */
            CettaExprIndex start = atom_symbol_current_id(head) == g_builtin_syms.let ? 2u : 1u;
            for (CettaExprIndex i = start; i < atom->expr.len; ++i)
                if (!petta_portable_executable(check, atom->expr.elems[i]))
                    return false;
            return true;
        }
        if (is_grounded_op(atom_symbol_current_id(head)) &&
            petta_semantics_form(atom_symbol_current_id(head)) == PETTA_FORM_NONE &&
            petta_program_classify_resolved_call(check->program,
                (Space *)check->catalog->space, atom) == PETTA_RESOLVED_CALL_MACHINE_LOCAL) {
            /* Arguments reach the host only after their HE domain demand;
             * the host retains errors and the scalar conversion contract. */
            for (CettaExprIndex i = 1u; i < atom->expr.len; ++i)
                if (!petta_portable_executable(check, atom->expr.elems[i]))
                    return false;
            return true;
        }
        if (space_head_declares_type((Space *)check->catalog->space, atom_symbol_current_id(head))) {
            Arena scratch;
            arena_init(&scratch);
            Atom **types = NULL;
            uint32_t count = space_get_declared_types(
                (Space *)check->catalog->space, &scratch, head, &types);
            bool arrows = count > 0u;
            for (uint32_t i = 0u; arrows && i < count; ++i)
                arrows = types[i] && types[i]->kind == ATOM_EXPR &&
                    types[i]->expr.len >= 2u && atom_is_symbol_id(
                        types[i]->expr.elems[0], g_builtin_syms.arrow);
            free(types);
            arena_free(&scratch);
            if (!arrows) return false;
        }
        if (petta_program_head_is_intrinsic(atom_symbol_current_id(head)) ||
            is_grounded_op(atom_symbol_current_id(head)) ||
            petta_semantics_form(atom_symbol_current_id(head)) != PETTA_FORM_NONE ||
            petta_semantics_is_open_cons_value(atom) ||
            petta_semantics_is_cons_constraint(atom))
            return false;
        if (exact && !petta_portable_relation_check(
                check, atom_symbol_current_id(head), atom->expr.len - 1u))
            return false;
        for (CettaExprIndex i = 1u; i < atom->expr.len; ++i)
            if (!petta_portable_executable(check, atom->expr.elems[i]))
                return false;
        return true;
    }
    if (exact)
        return petta_portable_relation_check(
            check, atom_symbol_current_id(head), atom->expr.len - 1u);
    return petta_portable_structural_data(check, atom);
}

static bool petta_portable_lhs_argument(
        PettaPortableExecutionCheck *check, Atom *atom) {
    if (!check || !atom)
        return false;
    if (atom->kind != ATOM_EXPR)
        return true;
    if (atom->expr.len == 0u)
        return true;
    Atom *head = atom->expr.elems[0];
    if (check->eager_arguments && head && head->kind != ATOM_SYMBOL)
        return petta_portable_structural_data(check, atom);
    if (!head || head->kind != ATOM_SYMBOL ||
        petta_semantics_is_open_cons_value(atom) ||
        petta_semantics_is_cons_constraint(atom) ||
        petta_program_head_is_intrinsic(atom_symbol_current_id(head)) ||
        is_grounded_op(atom_symbol_current_id(head))) {
        return false;
    }
    bool exact = false;
    bool open = false;
    if (!petta_portable_relation_presence(
            check, atom_symbol_current_id(head), atom->expr.len - 1u,
            &exact, &open) || exact || open) {
        return false;
    }
    for (CettaExprIndex index = 1u;
         index < atom->expr.len; index++) {
        if (!petta_portable_lhs_argument(
                check, atom->expr.elems[index])) {
            return false;
        }
    }
    return true;
}

static PettaPortableRelation *petta_portable_relation_slot(
        PettaPortableExecutionCheck *check,
        SymbolId head, CettaExprLen arity) {
    if (!check || head == SYMBOL_ID_NONE)
        return NULL;
    for (size_t index = 0u;
         index < check->relation_len; index++) {
        if (check->relations[index].head == head &&
            check->relations[index].arity == arity) {
            return &check->relations[index];
        }
    }
    if (!petta_program_reserve(
            (void **)&check->relations,
            &check->relation_cap,
            check->relation_len + 1u,
            sizeof(*check->relations))) {
        return NULL;
    }
    PettaPortableRelation *slot =
        &check->relations[check->relation_len++];
    *slot = (PettaPortableRelation){
        .head = head,
        .arity = arity,
        .state = PETTA_PORTABLE_RELATION_VISITING,
    };
    return slot;
}

static bool petta_portable_relation_check(
        PettaPortableExecutionCheck *check,
        SymbolId head, CettaExprLen arity) {
    if (!check || !check->catalog || head == SYMBOL_ID_NONE)
        return false;
    for (size_t index = 0u;
         index < check->relation_len; index++) {
        PettaPortableRelation *known = &check->relations[index];
        if (known->head != head || known->arity != arity)
            continue;
        return known->state != PETTA_PORTABLE_RELATION_REJECTED;
    }
    PettaPortableRelation *slot =
        petta_portable_relation_slot(check, head, arity);
    if (!slot)
        return false;
    size_t slot_index = (size_t)(slot - check->relations);

    bool saw_equation = false;
    bool accepted = true;
    for (size_t index = 0u;
         accepted && index < check->catalog->equation_len; index++) {
        Atom *lhs = NULL;
        Atom *rhs = NULL;
        if (!petta_rule_syntax_view(
                check->catalog->equations[index].equation,
                CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_DIRECTIONAL, true,
                &lhs, &rhs, NULL) ||
            !lhs || lhs->kind != ATOM_EXPR || lhs->expr.len == 0u ||
            lhs->expr.len - 1u != arity) {
            continue;
        }
        Atom *lhs_head = lhs->expr.elems[0];
        if (!lhs_head || lhs_head->kind != ATOM_SYMBOL) {
            accepted = false;
            break;
        }
        if (atom_symbol_current_id(lhs_head) != head)
            continue;
        saw_equation = true;
        if (!petta_program_is_equation(check->catalog->equations[index].equation)) {
            accepted = false;
            break;
        }
        for (CettaExprIndex argument = 1u;
             accepted && argument < lhs->expr.len; argument++) {
            accepted = petta_portable_lhs_argument(
                check, lhs->expr.elems[argument]);
        }
        if (accepted)
            accepted = petta_portable_executable(check, rhs);
    }
    check->relations[slot_index].state = accepted && saw_equation
        ? PETTA_PORTABLE_RELATION_ACCEPTED
        : PETTA_PORTABLE_RELATION_REJECTED;
    return check->relations[slot_index].state ==
        PETTA_PORTABLE_RELATION_ACCEPTED;
}

CettaRelationalExecutionClass
petta_program_relational_execution_class(
        PettaProgram *program, Space *space, Atom *call) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    if (!program || !space || !call ||
        call->kind != ATOM_EXPR || call->expr.len == 0u ||
        !call->expr.elems[0] ||
        call->expr.elems[0]->kind != ATOM_SYMBOL) {
        return CETTA_RELATIONAL_EXECUTION_UNQUALIFIED;
    }
    space = space_theory_source(space);
    PettaProgramSpace *catalog =
        petta_program_find_space(program, space);
    if (!catalog || !catalog->synchronized_snapshot ||
        catalog->synchronized_revision != space_revision(space)) {
        return CETTA_RELATIONAL_EXECUTION_UNQUALIFIED;
    }
    PettaPortableExecutionCheck check = {
        .catalog = catalog,
    };
    bool accepted = true;
    for (CettaExprIndex argument = 1u;
         accepted && argument < call->expr.len; argument++) {
        accepted = petta_portable_structural_data(
            &check, call->expr.elems[argument]);
    }
    if (accepted) {
        accepted = petta_portable_relation_check(
            &check, atom_symbol_current_id(call->expr.elems[0]),
            call->expr.len - 1u);
    }
    free(check.relations);
    return accepted
        ? CETTA_RELATIONAL_EXECUTION_STRUCTURAL_EQUATIONS_V1
        : CETTA_RELATIONAL_EXECUTION_UNQUALIFIED;
}

bool petta_program_native_eager_equations(
        PettaProgram *program, Space *space, Atom *expression) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    if (!program || !space || !expression)
        return false;
    PettaProgramSpace *catalog = petta_program_find_space(program, space);
    if (!catalog || !catalog->synchronized_snapshot ||
        catalog->synchronized_revision != space_revision(space))
        return false;
    if (!space_type_subjects_are_symbols(space))
        return false;
    PettaPortableExecutionCheck check = {
        .program = program, .catalog = catalog, .eager_arguments = true,
    };
    bool accepted = petta_portable_executable(&check, expression);
    free(check.relations);
    return accepted;
}

bool petta_program_capture_projections(PettaProgram *program,
        SpaceTheoryToken **reads, size_t *length) {
    PETTA_PROGRAM_SECTION(program);
    if (!program || !reads || !length)
        return false;
    *reads = NULL;
    *length = 0u;
    Space **spaces = NULL;
    size_t count = 0u;
    if (!petta_program_private_spaces(program, &spaces, &count))
        return false;
    SpaceTheoryToken *tokens = count && count <= SIZE_MAX / sizeof(*tokens)
        ? calloc(count, sizeof(*tokens)) : NULL;
    if (count && !tokens) {
        free(spaces);
        return false;
    }
    for (size_t i = 0u; i < count; i++)
        tokens[i] = space_theory_token(spaces[i]);
    free(spaces);
    *reads = tokens;
    *length = count;
    return true;
}

bool petta_program_registered_space_token(PettaProgram *program,
        const Space *identity, uint64_t instance, SpaceTheoryToken *token) {
    PETTA_PROGRAM_SECTION(program);
    if (!program || !identity || !instance || !token)
        return false;
    for (size_t i = 0u; i < program->space_len; i++) {
        const PettaProgramSpace *entry = &program->spaces[i];
        if (entry->space == identity && entry->instance_id == instance) {
            *token = space_theory_token(entry->space);
            return token->instance_id == instance;
        }
    }
    return false;
}

/* Classify the reachable part of an eager program before the machine
 * enters it. Check binders in their lexical scope and leave all decisions
 * about the meaning of a source word to its language. No answers, effects
 * or search states are constructed by this walk. */
typedef struct {
    PettaPortableExecutionCheck graph;
    Space *space;
    const CettaEagerSource *source;
    VarId *variables;
    size_t base, len, cap;
    bool branches, reads, writes, ground_output;
    Space *edit_space;
} EagerRegion;

static bool eager_bound(const EagerRegion *r, VarId id) {
    for (size_t i = r->base; i < r->len; ++i)
        if (var_id_eq(r->variables[i], id)) return true;
    return false;
}

static bool eager_bind(EagerRegion *r, VarId id) {
    if (eager_bound(r, id)) return true;
    if (!petta_program_reserve((void **)&r->variables, &r->cap, r->len + 1,
                               sizeof(*r->variables))) return false;
    r->variables[r->len++] = id;
    return true;
}

static bool eager_boolean_operation(SymbolId head) {
    return head == g_builtin_syms.op_and || head == g_builtin_syms.op_or ||
           head == g_builtin_syms.op_xor;
}

bool cetta_eager_binary_operation(SymbolId head) {
    return head == g_builtin_syms.op_eq || head == g_builtin_syms.op_plus ||
           head == g_builtin_syms.op_minus || head == g_builtin_syms.op_mul ||
           head == g_builtin_syms.op_lt || head == g_builtin_syms.op_gt ||
           head == g_builtin_syms.op_le || head == g_builtin_syms.op_ge ||
           eager_boolean_operation(head);
}

/* A type changes what a call of its own name is asked for, and nothing else.
 * So each name that the walk meets is asked for a type, never the whole
 * space. The writes of a region are plain data, which declares none. */
static bool eager_ordinary(const EagerRegion *r, SymbolId id, CettaExprLen answer_arity) {
    return r->source->ordinary(r->source->context, id, answer_arity) &&
           !space_head_declares_stored_type(r->space, id);
}

static bool eager_word(const EagerRegion *r, SymbolId id) {
    return id != SYMBOL_ID_NONE && !petta_program_head_is_intrinsic(id) &&
           eager_ordinary(r, id, 0u);
}

static bool eager_term(EagerRegion *r, Atom *a, bool pattern, unsigned left);

/* Each successful branch grounds every input if each pattern variable
 * occurs once in the output, directly or in a recursive call on a strict
 * subterm of a closed destination. Consume the clause's variables to
 * check coverage. The equation machine performs all the unification. */
static bool eager_output_field(EagerRegion *r, Atom *field) {
    if (field->kind != ATOM_VAR) return false;
    for (size_t i = r->base; i < r->len; ++i) {
        if (var_id_eq(r->variables[i], field->var_id)) {
            r->variables[i] = r->variables[--r->len];
            return true;
        }
    }
    return false;
}

static bool eager_data_name(const EagerRegion *r, SymbolId head, CettaExprLen answer_arity) {
    if (head == SYMBOL_ID_NONE || petta_program_head_is_intrinsic(head) ||
        !eager_ordinary(r, head, answer_arity)) return false;
    /* A constructor has no defining equations at any arity. */
    PettaHeadRecords records = petta_head_records(r->graph.catalog, head);
    for (const PettaProgramEquation *record; (record = petta_head_records_next(&records));)
        if (record->head == head) return false;
    return true;
}

static bool eager_constructor(const EagerRegion *r, Atom *term) {
    return term->kind == ATOM_EXPR && term->expr.len >= 2 && !atom_is_list_form(term) &&
        eager_data_name(r, atom_head_symbol_id(term), 0u);
}

static bool eager_projection_name(void *scope, Atom *field) {
    EagerRegion *r = scope;
    if (field->kind == ATOM_VAR) return eager_bound(r, field->var_id);
    return eager_data_name(r, atom_symbol_current_id(field), 0u);
}

static bool eager_output(EagerRegion *r, Atom *rhs, SymbolId head, CettaExprLen arity) {
    if (rhs->kind == ATOM_VAR) return eager_output_field(r, rhs) && r->len == r->base;
    if (!eager_constructor(r, rhs)) return false;
    for (CettaExprIndex i = 1; i < rhs->expr.len; ++i) {
        Atom *field = rhs->expr.elems[i];
        if (eager_output_field(r, field)) continue;
        if (i + 1 != rhs->expr.len || field->kind != ATOM_EXPR || atom_is_list_form(field) ||
            field->expr.len != arity + 1 || atom_head_symbol_id(field) != head) return false;
        for (CettaExprIndex j = 1; j < field->expr.len; ++j)
            if (!eager_output_field(r, field->expr.elems[j])) return false;
    }
    return r->len == r->base;
}

/* (empty), where the program has no equation of its own for it. */
static bool eager_answers_nothing(const EagerRegion *r, const Atom *body) {
    bool exact, open;
    return body && body->kind == ATOM_EXPR && body->expr.len == 1u &&
           atom_is_symbol_id(body->expr.elems[0], g_builtin_syms.empty_form) &&
           petta_portable_relation_presence(&r->graph, g_builtin_syms.empty_form, 0, &exact, &open) &&
           !exact && !open;
}

/* Whether two clauses that can answer fit one call. A clause with the body
 * (empty) adds no answer, so it is no choice beside others. */
static bool eager_answering_clauses_overlap(const EagerRegion *r,
        const PettaProgramSpace *catalog, const PettaProgramHeadBucket *bucket) {
    Atom **patterns = bucket->len <= UINT32_MAX
        ? cetta_malloc(sizeof(*patterns) * (bucket->len + 1u)) : NULL;
    bool ok = patterns != NULL;
    uint32_t len = 0u;
    for (size_t i = 0u; ok && i < bucket->len; i++) {
        Atom *lhs = NULL, *rhs = NULL;
        ok = petta_rule_syntax_view(
                petta_equation_running(&catalog->equations[bucket->record_indices[i]]),
                CETTA_RULE_SYNTAX_ORDINARY, false, &lhs, &rhs, NULL) &&
            lhs && lhs->kind == ATOM_EXPR;
        if (ok && !eager_answers_nothing(r, rhs))
            patterns[len++] = lhs;
    }
    const CettaPatternPairs pairs = {patterns, petta_left_shows, petta_lefts_meet};
    bool overlap = !ok || cetta_some_patterns_meet(patterns, len, &pairs);
    free(patterns);
    return overlap;
}

static bool eager_relation(EagerRegion *r, SymbolId head, CettaExprLen arity, unsigned left) {
    PettaPortableExecutionCheck *check = &r->graph;
    for (size_t i = 0; i < check->relation_len; i++)
        if (check->relations[i].head == head && check->relations[i].arity == arity)
            return true;
    if (!petta_portable_relation_slot(check, head, arity)) return false;
    size_t base = r->base, start = r->len;
    PettaProgramSpace *catalog = check->catalog;
    if (!petta_program_space_is_ordinary(catalog) ||
        (catalog->head_index_dirty && !petta_program_space_rebuild_head_index(catalog)) ||
        (r->ground_output && petta_program_space_find_head_bucket(catalog, SYMBOL_ID_NONE)))
        return false;
    size_t at = petta_program_head_bucket_lower_bound(catalog, head);
    PettaProgramHeadBucket *bucket = at < catalog->head_bucket_len &&
        catalog->head_buckets[at].head == head ? &catalog->head_buckets[at] : NULL;
    bool silent = false;
    for (size_t i = 0; bucket && i < bucket->len; ++i) {
        Atom *lhs, *rhs;
        if (!petta_rule_syntax_view(
                petta_equation_running(&catalog->equations[bucket->record_indices[i]]),
                CETTA_RULE_SYNTAX_ORDINARY, false, &lhs, &rhs, NULL) ||
            lhs->expr.len - 1 != arity) return false;
        r->base = r->len = start;
        for (CettaExprIndex j = 1; j < lhs->expr.len; ++j)
            if (!eager_term(r, lhs->expr.elems[j], true, left)) return false;
        if (r->ground_output) {
            if (!eager_output(r, rhs, head, arity)) return false;
            continue;
        }
        if (!eager_term(r, rhs, false, left)) return false;
        silent |= eager_answers_nothing(r, rhs);
    }
    /* A disjoint set of clauses admits deterministic preparation. */
    if (bucket && !r->ground_output && !r->branches)
        r->branches = silent
            ? eager_answering_clauses_overlap(r, catalog, bucket)
            : petta_program_bucket_overlaps(catalog, bucket);
    r->len = start;
    r->base = base;
    return true;
}

/* Top-level let with a data destination and fresh input slots. A variable
 * binder is a new lexical binding, even when its spelling is in scope. */
static bool eager_ground_goal(EagerRegion *r, Atom **xs, unsigned left) {
    Atom *call = xs[2], *observe = xs[3];
    bool exact, open;
    if (call->kind != ATOM_EXPR || call->expr.len < 2 || atom_is_list_form(call) ||
        !petta_portable_relation_presence(&r->graph, g_builtin_syms.let, 3, &exact, &open) ||
        exact || open || !eager_term(r, xs[1], true, left)) return false;
    SymbolId head = atom_head_symbol_id(call);
    CettaExprLen arity = call->expr.len - 1;
    if (!eager_word(r, head) ||
        !petta_portable_relation_presence(&r->graph, head, arity, &exact, &open) ||
        !exact || open) return false;
    for (CettaExprIndex i = 1; i < call->expr.len; ++i) {
        Atom *arg = call->expr.elems[i];
        if (arg->kind != ATOM_VAR || eager_bound(r, arg->var_id) ||
            !eager_bind(r, arg->var_id)) return false;
    }
    if (!cetta_answer_projection(observe, r, eager_projection_name) ||
        (observe->kind == ATOM_EXPR && !eager_data_name(r,
            atom_head_symbol_id(observe), observe->expr.len - 1u))) return false;
    r->ground_output = true;
    return eager_relation(r, head, arity, left);
}

static bool eager_let(EagerRegion *r, Atom *binder, Atom *arg, unsigned left) {
    if (!binder) return false;
    if (binder->kind == ATOM_VAR)
        return !eager_bound(r, binder->var_id) &&
            eager_term(r, arg, false, left) && eager_bind(r, binder->var_id);
    /* A flat constructor pattern introduces fresh slots simultaneously.
     * The producer sees the outer scope. Reusing an earlier name could
     * instead test a binding, so leave that distinction to the caller. */
    if (r->edit_space || !eager_constructor(r, binder) || !eager_term(r, arg, false, left))
        return false;
    for (CettaExprIndex i = 1; i < binder->expr.len; ++i) {
        Atom *field = binder->expr.elems[i];
        if (field->kind != ATOM_VAR || eager_bound(r, field->var_id) ||
            !eager_bind(r, field->var_id)) return false;
    }
    return true;
}

/* The operation receives the substituted record as data. A field in an
 * edit must already be in scope. A read may introduce a new field. */
static bool eager_data_record(const EagerRegion *r, Atom *record, bool reading) {
    if (!eager_constructor(r, record) || petta_program_atom_affects_metadata(record) ||
        space_theory_classify_head_arity(atom_head_symbol_id(record), record->expr.len)
            != SPACE_THEORY_ATOM_DATA) return false;
    for (CettaExprIndex i = 1u; i < record->expr.len; ++i) {
        Atom *item = record->expr.elems[i];
        if (item->kind == ATOM_VAR) {
            if (!reading && !eager_bound(r, item->var_id)) return false;
        } else if (item->kind == ATOM_SYMBOL) {
            if (!eager_ordinary(r, atom_symbol_current_id(item), 0u)) return false;
        } else if (item->kind != ATOM_GROUNDED ||
                   (item->ground.gkind != GV_INT && item->ground.gkind != GV_BOOL)) return false;
    }
    return true;
}

/* The pattern of a match, or several of them that share their names: (, P1 P2 ...).
 * Several are not certified for a question that edits the space. */
static bool eager_patterns(EagerRegion *r, Atom *a, unsigned left) {
    bool joined = a->kind == ATOM_EXPR && a->expr.len &&
        atom_is_symbol_id(a->expr.elems[0], g_builtin_syms.comma);
    if (joined && (r->edit_space || a->expr.len < 3u)) return false;
    for (CettaExprIndex i = joined ? 1 : 0; i < (joined ? a->expr.len : 1); ++i) {
        Atom *one = joined ? a->expr.elems[i] : a;
        if (joined && (one->kind != ATOM_EXPR || !one->expr.len || one->expr.elems[0]->kind != ATOM_SYMBOL))
            return false;
        if (r->edit_space && (!eager_data_record(r, one, true) ||
            !space_exact_head_certified(r->edit_space, atom_head_symbol_id(one)))) return false;
        if (!eager_term(r, one, true, left)) return false;
    }
    return true;
}

static bool eager_term(EagerRegion *r, Atom *a, bool pattern, unsigned left) {
    if (!a || !left) return false;
    if (a->kind == ATOM_VAR)
        return pattern ? eager_bind(r, a->var_id) : eager_bound(r, a->var_id);
    if (a->kind == ATOM_GROUNDED)
        return a->ground.gkind == GV_INT || a->ground.gkind == GV_BOOL;
    if (a->kind == ATOM_SYMBOL)
        return eager_ordinary(r, atom_symbol_current_id(a), 0u);
    if (a->kind != ATOM_EXPR || !a->expr.len || atom_is_list_form(a)) return false;
    SymbolId head = atom_head_symbol_id(a);
    Atom **xs = a->expr.elems;
    CettaExprLen n = a->expr.len - 1;
    bool exact, open;
    if (!petta_portable_relation_presence(&r->graph, head, n, &exact, &open) || open) return false;
    --left;
    if (!exact && !pattern) {
        size_t start = r->len;
        CettaControlOperationPlan plan = {0};
        cetta_control_operation_decode(head, n, &plan, &g_builtin_syms);
        if (plan.operation == CETTA_CONTROL_SEQUENCE) {
            bool ok = eager_let(r, xs[plan.first + 1u], xs[plan.source + 1u], left) &&
                eager_term(r, xs[plan.last + 1u], false, left);
            r->len = start;
            return ok;
        }
        if (head == g_builtin_syms.let_star && n == 2 && xs[1]->kind == ATOM_EXPR) {
            for (CettaExprIndex i = 0; i < xs[1]->expr.len; ++i) {
                Atom *pair = xs[1]->expr.elems[i];
                if (pair->kind != ATOM_EXPR || pair->expr.len != 2 ||
                    !eager_let(r,pair->expr.elems[0],pair->expr.elems[1],left)) return false;
            }
            bool ok = eager_term(r,xs[2],false,left);
            r->len = start;
            return ok;
        }
        if (head == g_builtin_syms.match && n == 3 &&
            atom_is_symbol_id(xs[1], g_builtin_syms.self)) {
            r->reads = true;
            bool ok = eager_patterns(r, xs[2], left) && eager_term(r,xs[3],false,left);
            r->len = start;
            return ok;
        }
        if ((head == g_builtin_syms.add_atom || head == g_builtin_syms.remove_atom) &&
            n == 2 && atom_is_symbol_id(xs[1], g_builtin_syms.self)) {
            r->writes = true;
            return eager_data_record(r, xs[2], false);
        }
        if (head == g_builtin_syms.empty_form && n == 0) return true;
        /* A compiled conditional that cannot decide would have to
         * withdraw the query. Once an edit has run that is too late.
         * The two Boolean literals and equality have a decision here. */
        if (r->edit_space && head == g_builtin_syms.if_text && n == 3 &&
            !(xs[1]->kind == ATOM_GROUNDED && xs[1]->ground.gkind == GV_BOOL) &&
            !(xs[1]->kind == ATOM_EXPR && xs[1]->expr.len == 3u &&
              atom_is_symbol_id(xs[1]->expr.elems[0], g_builtin_syms.op_eq)))
            return false;
        /* Boolean operations evaluate both operands. An unknown operand
         * can require withdrawal, so keep them out of editing queries. */
        if (r->edit_space && eager_boolean_operation(head)) return false;
        bool direct = (n == 3 && head == g_builtin_syms.if_text) ||
            (n == 2 && cetta_eager_binary_operation(head));
        if (!direct && !eager_word(r,head)) return false;
    } else if (!eager_word(r,head) || (pattern && exact)) return false;
    for (CettaExprIndex i = 1; i < a->expr.len; ++i)
        if (!eager_term(r,xs[i],pattern,left)) return false;
    return !exact || eager_relation(r,head,n,left);
}

CettaEagerAdmission petta_program_eager_region(PettaProgram *program, Space *space,
                                             Atom *query, const CettaEagerSource *source) {
    if (!program || !source || !source->ordinary || !space || !query ||
        space_has_dependencies(space))
        return CETTA_EAGER_DECLINED;
    PettaProgramSpace *catalog = petta_program_find_space(program, space_theory_source(space));
    if (!catalog || !catalog->synchronized_snapshot ||
        catalog->synchronized_revision != space_revision(space)) return CETTA_EAGER_DECLINED;
    EagerRegion region = {.graph.catalog = catalog, .space = space, .source = source};
    bool ground_goal = query->kind == ATOM_EXPR && query->expr.len == 4 && !atom_is_list_form(query) &&
        atom_is_symbol_id(query->expr.elems[0], g_builtin_syms.let) &&
        !atom_has_vars(query->expr.elems[1]);
    bool ok = ground_goal ? eager_ground_goal(&region, query->expr.elems, 128u) :
        eager_term(&region, query, false, 128u) &&
        (region.branches || region.reads || region.writes ||
         (source->include_deterministic && region.graph.relation_len));
    if (source->equations_only && (region.reads || region.writes)) ok = false;
    if (ok && region.writes) {
        /* Revisit even the reads that preceded the first write. A
         * binding supplied by an open schema may escape through storage.
         * Pure regions need no such certification. */
        region.graph.relation_len = 0;
        region.base = region.len = 0;
        region.edit_space = space;
        ok = space_plan_is_bag(space) && !space->overlay_base && !space->renamed_view &&
            !space_dense_facts(space) && !space_has_proof_image(space, SYMBOL_ID_NONE) &&
            !space_match_backend_is_attached_compiled(space) &&
            !space_theory_any_head_authority_seals_active() &&
            eager_term(&region, query, false, 128u);
    }
    free(region.graph.relations);
    free(region.variables);
    return !ok ? CETTA_EAGER_DECLINED :
        ground_goal ? CETTA_EAGER_CLOSED_DESTINATION : CETTA_EAGER_ORDINARY;
}

void petta_program_forget_space(
    PettaProgram *program, const Space *space) {
    const Space *list = space
        ? atomic_load_explicit(&space->waiting, memory_order_acquire) : NULL;
    if (list)
        petta_program_forget_space(program, list);
    CETTA_LOOK_COVER(forgetting);
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    if (!program || !space ||
        atomic_load_explicit(&program->closed, memory_order_acquire))
        return;
    PettaTransactionCatalog *private = petta_program_private_catalog(program, space);
    if (private) {
        petta_program_space_dispose_catalog(&private->catalog);
        petta_program_space_free_pending(&private->catalog);
        petta_program_space_free_definitions(&private->catalog);
        private->catalog.watches_translations = false;
        private->catalog.synchronized_snapshot = false;
        return;
    }
    for (size_t index = 0u;
         index < program->space_len; index++) {
        PettaProgramSpace *entry = &program->spaces[index];
        if (entry->space != space)
            continue;
        if (petta_space_defines_heads(&entry->definitions))
            program->callability_cache_valid = false;
        petta_program_space_dispose_catalog(entry);
        petta_program_space_free_pending(entry);
        petta_program_space_free_definitions(entry);
        memmove(
            entry, entry + 1u,
            sizeof(*entry) *
                (program->space_len - index - 1u));
        program->space_len--;
        program->space_membership_generation++;
        /* Its equations leave the program's callability. */
        space_global_membership_epoch_advance();
        break;
    }
}

/* DESTINATION holds the equation TARGET, which runs as RECORD does where it
 * was written. */
static bool petta_program_transfer_role(PettaProgram *program,
        const PettaProgramEquation *record, Space *destination, Atom *target) {
    Atom *expanded = record->execution_equation;
    Atom *execution = expanded ? expanded
        : target->kind == ATOM_EXPR && target->expr.len != 3u
        ? space_equation_execution_view(&program->plans, target) : target;
    const PettaPlanNode *role = record->plan;
    const PettaPlanNode *rebound = role && execution
        ? petta_plan_rebind_frame_syntax(program, execution, role) : NULL;
    return execution && (!role || rebound) &&
        petta_program_record_addition(program, destination, target,
            CETTA_ATOM_ID_NONE, NULL, rebound, NULL, record);
}

bool petta_program_transaction_catalog_publish_gained(PettaProgram *program,
        const PettaTransactionCatalog *image, Space *destination,
        Atom *const *held, Atom *const *taken, size_t count) {
    if (!program || !image || !count)
        return true;
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, destination);
    PETTA_PROGRAM_SECTION(program);
    const PettaProgramSpace *copy = &image->catalog;
    size_t *records = malloc(count * sizeof(*records));
    if (!records)
        return false;
    /* The copy's records stand in the order of its equations, and the rows
     * it gained are its last ones. */
    size_t end = copy->equation_len;
    for (size_t i = count; i > 0u; i--) {
        records[i - 1u] = SIZE_MAX;
        if (!petta_program_equation_view(program, held[i - 1u], NULL, NULL, NULL))
            continue;
        for (size_t j = end; j > 0u; j--)
            if (atom_eq(copy->equations[j - 1u].equation, held[i - 1u])) {
                records[i - 1u] = end = j - 1u;
                break;
            }
    }
    bool ok = true;
    for (size_t i = 0u; ok && i < count; i++) {
        if (records[i] != SIZE_MAX)
            ok = petta_program_transfer_role(
                program, &copy->equations[records[i]], destination, taken[i]);
        else if (petta_program_type_declaration_view(taken[i], NULL, NULL))
            ok = petta_program_note_add(program, destination, taken[i], NULL);
    }
    free(records);
    return ok;
}

bool petta_program_transfer_space_roles(PettaProgram *program,
        const Space *source, Space *destination) {
    if (!program || !source || !destination || source == destination)
        return false;
    CETTA_SCOPED_SPACES2_OBSERVE(program_spaces, source, destination);
    PETTA_PROGRAM_SECTION(program);
    if (space_length64(source) != space_length64(destination))
        return false;
    PettaProgramSpace *entry = petta_program_find_space(program, source);
    if (!entry)
        return true;
    /* Adding the destination may move program->spaces. Retain the source
     * records while both syntax owners are alive, before allocating its entry. */
    size_t count = entry ? entry->equation_len : 0u;
    PettaProgramEquation *records = count ? calloc(count, sizeof(*records)) : NULL;
    bool *used = count ? calloc(count, sizeof(*used)) : NULL;
    if (count && (!records || !used)) {
        free(records);
        free(used);
        return false;
    }
    if (count)
        memcpy(records, entry->equations, count * sizeof(*records));
    bool ok = true;
    size_t next = 0u, copied = 0u;
    CettaCount length = space_length64(source);
    for (CettaIndex i = 0u; ok && i < length; i++) {
        Atom *old = space_get_at64(source, i);
        Atom *target = space_get_at64(destination, i);
        if (!old || !target) {
            ok = false;
            break;
        }
        if (petta_program_type_declaration_view(old, NULL, NULL)) {
            ok = petta_program_note_add(program, destination, target, NULL);
            continue;
        }
        size_t found = count;
        if (next < count && !used[next] && atom_eq(records[next].equation, old)) {
            found = next++;
        } else {
            for (size_t j = 0u; j < count; j++)
                if (!used[j] && atom_eq(records[j].equation, old)) {
                    found = j;
                    break;
                }
        }
        if (found == count)
            continue;
        ok = petta_program_transfer_role(program, &records[found], destination, target);
        used[found] = true;
        copied++;
    }
    ok = ok && copied == count;
    free(records);
    free(used);
    if (ok) {
        /* Its entry first: making one may move the source's. */
        PettaProgramSpace *to = petta_program_ensure_space(program, destination);
        entry = petta_program_find_space(program, source);
        ok = to && entry && petta_program_space_copy_pending(to, entry);
    }
    if (!ok)
        petta_program_forget_space(program, destination);
    return ok;
}

/* The caller holds both spaces and the program's lock. */
static bool petta_program_copy_records(
    PettaProgram *program, const Space *source,
    Space *destination, bool replace) {
    if (!program || !source || !destination)
        return false;
    source = space_theory_source(source);
    if (source == destination)
        return true;
    if (replace)
        petta_program_forget_space(program, destination);
    PettaProgramSpace *source_entry =
        petta_program_find_space(program, source);
    if (!source_entry ||
        (!source_entry->equation_len && !source_entry->pending_head_len &&
         !source_entry->signatures.len && !source_entry->watches_translations))
        return true;

    /* Making the destination's entry may move the source's. */
    bool watches_translations = source_entry->watches_translations;
    PettaProgramSpace *destination_entry =
        petta_program_ensure_space(program, destination);
    source_entry = petta_program_find_space(program, source);
    if (!destination_entry || !source_entry ||
        !petta_program_space_copy_pending(destination_entry, source_entry))
        return false;
    size_t count = source_entry->equation_len;
    PettaProgramEquation *copy = NULL;
    if (count) {
        copy = cetta_malloc(sizeof(*copy) * count);
        memcpy(copy, source_entry->equations, sizeof(*copy) * count);
    }
    petta_program_space_replace_catalog(destination_entry, copy, count);
    destination_entry->watches_translations = watches_translations;
    return true;
}

bool petta_program_clone_space(
    PettaProgram *program, const Space *source, Space *destination) {
    /* The copy replaces the destination's records, whose space could not be
     * taken any more once the program's section is held. */
    CETTA_SCOPED_SPACES2_OBSERVE(program_spaces, source, destination);
    PETTA_PROGRAM_SECTION(program);
    return petta_program_copy_records(
        program, source, destination, true);
}

void petta_program_note_transaction(
    PettaProgram *program, Space *destination, const Space *working) {
    CETTA_SCOPED_SPACE_OBSERVE(program_space, destination);
    PETTA_PROGRAM_SECTION(program);
    if (petta_program_find_space(program, working))
        (void)petta_program_ensure_space(program, destination);
}

bool petta_program_replace_space(
    PettaProgram *program, Space *destination, const Space *source) {
    CETTA_SCOPED_SPACES2(program_spaces,
        source, space_observation_mode(source),
        destination, space_observation_mode(destination));
    PETTA_PROGRAM_SECTION(program);
    return petta_program_copy_records(
        program, source, destination, true);
}

static bool petta_equation_lhs_matches(
    Atom *equation, SymbolId head) {
    Atom *lhs = NULL;
    if (!petta_rule_syntax_view(
            equation, CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_DIRECTIONAL, true,
            &lhs, NULL, NULL)) {
        return false;
    }
    Atom *lhs_head = lhs->expr.elems[0];
    return lhs_head->kind != ATOM_SYMBOL ||
           atom_symbol_current_id(lhs_head) == head;
}

void petta_program_candidate_snapshot_lease_release(
        PettaCandidateSnapshotLease *lease) {
    if (!lease)
        return;
    petta_equation_storage_release(lease->storage);
    free(lease->owned_items);
    memset(lease, 0, sizeof(*lease));
}

bool petta_program_candidate_snapshot_lease_pin(PettaCandidateSnapshotLease *lease) {
    if (!lease || (lease->len && !lease->items) ||
        lease->len > SIZE_MAX / sizeof(*lease->items))
        return false;
    if (lease->storage || !lease->len)
        return true;
    PettaEquationCandidate *items = lease->owned_items;
    size_t capacity = lease->owned_capacity;
    if (items && capacity < lease->len) return false;
    if (!items) {
        capacity = lease->len;
        items = cetta_malloc(lease->len * sizeof(*items));
        memcpy(items, lease->items, lease->len * sizeof(*items));
    }
    lease->storage = petta_equation_storage_take(items, lease->len, capacity);
    /* A private host array has no cache owner to retire it later. Its full
     * observation is owned by this lease; narrower projections may compact
     * immediately when they escape into a suspended choice. */
    lease->storage->retired = true;
    lease->items = items;
    lease->owned_items = NULL;
    lease->owned_capacity = 0u;
    return true;
}

bool petta_program_candidate_snapshot_lease_clone(
        const PettaCandidateSnapshotLease *source, PettaCandidateSnapshotLease *out) {
    if (!source || !out || source == out ||
        (source->len && !source->items) ||
        source->len > SIZE_MAX / sizeof(*source->items))
        return false;
    *out = (PettaCandidateSnapshotLease){0};
    if (source->storage) {
        if (!petta_equation_storage_retain(source->storage))
            return false;
        *out = *source;
        return true;
    }
    out->items = source->items;
    out->len = source->len;
    return petta_program_candidate_snapshot_lease_pin(out);
}

/* Equality of declaration syntax is enough to order candidate occurrences,
 * not to attach executable syntax carrying a different partial's evidence.
 * The ordinary activation uses the exact occurrence when either side
 * carries evidence a syntax-only payload does not promise to preserve. */
static inline bool petta_candidate_accepts_syntax_payload(
        const PettaProgramEquation *record, const Atom *occurrence) {
    const Atom *source = record->equation;
    const uint32_t mask =
        ATOM_STRUCTURAL_FACTS_VALID | ATOM_STRUCTURAL_HAS_PETTA_NONLIST;
    if (__builtin_expect((occurrence->structural_facts & mask) == ATOM_STRUCTURAL_FACTS_VALID &&
                         (source->structural_facts & mask) == ATOM_STRUCTURAL_FACTS_VALID, 1))
        return true;
    if (!atom_holds_petta_partial_evidence(occurrence))
        return source == occurrence || !atom_holds_petta_partial_evidence(source);
    Atom *actual = petta_closed_partial_body(occurrence);
    Atom *witness = actual ? petta_closed_partial_body(source) : NULL;
    Atom *compiled = witness && record->equation_template
        ? petta_closed_partial_body(record->equation_template->equation) : NULL;
    if (!witness || (record->equation_template && !compiled))
        return false;
    /* A catalogue can join broader logical equality. A literal's visible
     * value and its evidence must both compare in the actual PeTTa
     * representation (including number kinds and signed zero). */
    const CettaTermEquality *equality = &cetta_term_equality_petta;
    Atom *wanted = atom_petta_partial_evidence(actual);
    return equality->equal_atoms(actual, witness) &&
        equality->equal_atoms(atom_petta_partial_evidence(witness), wanted) &&
        (!compiled ||
         (equality->equal_atoms(actual, compiled) &&
          equality->equal_atoms(atom_petta_partial_evidence(compiled), wanted)));
}

/* What a call enters when it takes RECORD for the stored EQUATION. */
static PettaEquationCandidate petta_program_record_candidate(
        const PettaProgramEquation *record, Atom *equation, bool payload,
        SpaceEquationOccurrenceId occurrence) {
    payload = payload && petta_candidate_accepts_syntax_payload(record, equation);
    Atom *executable = !payload ? equation
        : record->execution_equation ? record->execution_equation
        : record->translation ? record->translation->executable : equation;
    const PettaEquationTemplate *template = payload ? record->equation_template : NULL;
    return (PettaEquationCandidate){
        .equation = executable,
        .source_root = record->source_root,
        .rhs_plan = payload ? petta_plan_child(record->plan, 2u) : NULL,
        .equation_template_c0 = payload ? record->equation_template_c0 : NULL,
        .equation_template = template,
        .activation_layout = petta_equation_activation_layout(
            template ? template->equation : executable,
            payload ? record->static_variable_count : 0u),
        .occurrence = occurrence,
        .rhs_binds_variables = record->rhs_binds_variables,
        .expanded_execution = record->execution_equation != NULL,
    };
}

static bool petta_program_candidate_snapshot_lease_from_entry(
    PettaProgram *program,
    const PettaProgramSpace *entry,
    PettaProgramSpace *publication_authority,
    bool admit_local_execution_payload, unsigned admitted_forms, bool include_graded,
    Space *space, SymbolId head,
    PettaCandidateSnapshotLease *lease,
    PettaCandidateSnapshotStats *stats) {
    if (stats)
        memset(stats, 0, sizeof(*stats));
    if (lease)
        memset(lease, 0, sizeof(*lease));
    if (!space || !lease) {
        return false;
    }
    if (stats)
        stats->snapshots = 1u;

    SpaceReadToken source = space_read_token(space);
    PettaProgramCandidateSnapshotKey key =
        petta_program_candidate_snapshot_key(space);
    if (!space_read_token_unmoved(source, space) ||
        !petta_program_candidate_snapshot_key_matches_live_space(key, space)) {
        return false;
    }
    const PettaProgramCandidateSnapshot *cached =
        publication_authority && !space_has_dependencies(space)
            ? petta_program_space_find_candidate_snapshot(
                  publication_authority, head, space)
            : NULL;
    if (cached) {
        /* The snapshot key is the equation projection and prefix epoch.
         * Data-only appends bump `revision` but leave that key intact, so
         * the cached bag is the pin: do not copy it to restamp read tokens. */
        if (!petta_equation_storage_retain(cached->storage))
            return false;
        lease->items = cached->candidates;
        lease->len = cached->len;
        lease->storage = cached->storage;
        if (stats) {
            stats->cache_hits = 1u;
            stats->candidates_emitted = cached->len;
        }
        return true;
    }
    typedef struct {
        Atom *equation;
        SpaceEquationOccurrenceId occurrence;
    } PettaLiveEquation;
    typedef struct {
        Atom *equation;
        size_t first;
        size_t last;
    } PettaLivePointerBucket;
    size_t actual_len = 0u;
    size_t actual_cap = 0u;
    PettaLiveEquation *actual = NULL;
    bool via_alias = false;
    if ((admitted_forms & CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) &&
        space_alias_head_in_carrier(space, head)) {
        Atom **alias_eqs = NULL;
        size_t alias_len = 0u;
        if (!space_collect_head_rules(
                space, head, admitted_forms, &alias_eqs, &alias_len,
                &via_alias))
            return false;
        SpaceReadToken live_read = space_read_token(space);
        for (size_t i = 0u; i < alias_len; i++) {
            if (stats)
                stats->live_occurrences_scanned++;
            if (!petta_program_reserve(
                    (void **)&actual, &actual_cap, actual_len + 1u,
                    sizeof(*actual))) {
                free(alias_eqs);
                free(actual);
                return false;
            }
            actual[actual_len++] = (PettaLiveEquation){
                .equation = alias_eqs[i],
                .occurrence = (SpaceEquationOccurrenceId){
                    .read = live_read,
                    .logical_index = (CettaIndex)i,
                    .equation_id = CETTA_ATOM_ID_NONE,
                    .has_equation_id = false,
                },
            };
        }
        free(alias_eqs);
    } else {
        SpaceEquationCursor cursor;
        if (!space_rule_cursor_init_view(
                space, head, admitted_forms, include_graded, &cursor))
            return false;
        for (;;) {
            SpaceEquationOccurrence occurrence;
            SpaceEquationCursorStep step =
                space_rule_cursor_read(&cursor, &occurrence);
            if (step == SPACE_EQUATION_CURSOR_END)
                break;
            if (step == SPACE_EQUATION_CURSOR_INVALIDATED) {
                free(actual);
                return false;
            }
            if (stats)
                stats->live_occurrences_scanned++;
            if (!petta_program_reserve(
                    (void **)&actual, &actual_cap, actual_len + 1u,
                    sizeof(*actual))) {
                free(actual);
                return false;
            }
            actual[actual_len++] = (PettaLiveEquation){
                .equation = occurrence.equation,
                .occurrence = occurrence.id,
            };
        }
    }

    bool *used = actual_len
        ? cetta_malloc(sizeof(*used) * actual_len)
        : NULL;
    if (actual_len > 0u && !used) {
        free(actual);
        return false;
    }
    if (used)
        memset(used, 0, sizeof(*used) * actual_len);
    size_t pointer_bucket_cap = 0u;
    PettaLivePointerBucket *pointer_buckets = NULL;
    size_t *pointer_next = NULL;
    if (actual_len > 0u) {
        if (actual_len > SIZE_MAX / 2u) {
            free(used);
            free(actual);
            return false;
        }
        size_t needed = actual_len * 2u;
        pointer_bucket_cap = 16u;
        while (pointer_bucket_cap < needed) {
            if (pointer_bucket_cap > SIZE_MAX / 2u) {
                free(used);
                free(actual);
                return false;
            }
            pointer_bucket_cap *= 2u;
        }
        pointer_buckets = calloc(
            pointer_bucket_cap, sizeof(*pointer_buckets));
        pointer_next = malloc(sizeof(*pointer_next) * actual_len);
        if (!pointer_buckets || !pointer_next) {
            free(pointer_buckets);
            free(pointer_next);
            free(used);
            free(actual);
            return false;
        }
        for (size_t index = 0u; index < actual_len; index++) {
            pointer_next[index] = SIZE_MAX;
            uintptr_t key = (uintptr_t)actual[index].equation;
            key >>= 3u;
            key ^= key >> 17u;
            key *= (uintptr_t)0xed5ad4bbu;
            key ^= key >> 11u;
            size_t slot = (size_t)key & (pointer_bucket_cap - 1u);
            while (pointer_buckets[slot].equation &&
                   pointer_buckets[slot].equation !=
                       actual[index].equation) {
                slot = (slot + 1u) & (pointer_bucket_cap - 1u);
            }
            PettaLivePointerBucket *bucket = &pointer_buckets[slot];
            if (!bucket->equation) {
                bucket->equation = actual[index].equation;
                bucket->first = index;
                bucket->last = index;
            } else {
                pointer_next[bucket->last] = index;
                bucket->last = index;
            }
        }
    }
    size_t length = 0u;
    size_t capacity = 0u;
    PettaEquationCandidate *items = NULL;

    /*
     * The private record stream preserves PeTTa declaration order.  Its
     * derived head buckets select only records that can join the live
     * occurrence stream; exact and variable-head buckets are merged by source
     * position.  Space remains semantic authority: a selected record
     * contributes only when an equal live occurrence exists, and every
     * unmatched live occurrence is appended as an unplanned oracle fallback.
     * This remains coherent when an unordered native Space swaps storage
     * slots after removing an unrelated fact.  If the derived index cannot be
     * rebuilt, the complete record stream is the correctness fallback.
    */
    if (entry) {
        bool indexed = !entry->head_index_dirty ||
            (publication_authority &&
             petta_program_space_rebuild_head_index(
                 publication_authority));
        const PettaProgramHeadBucket *exact = indexed
            ? petta_program_space_find_head_bucket(entry, head)
            : NULL;
        const PettaProgramHeadBucket *wildcard = indexed
            ? petta_program_space_find_head_bucket(
                  entry, SYMBOL_ID_NONE)
            : NULL;
        size_t exact_position = 0u;
        size_t wildcard_position = 0u;
        size_t fallback_position = 0u;
        for (;;) {
            size_t record_index = SIZE_MAX;
            if (indexed) {
                size_t exact_index =
                    exact && exact_position < exact->len
                        ? exact->record_indices[exact_position]
                        : SIZE_MAX;
                size_t wildcard_index =
                    wildcard && wildcard_position < wildcard->len
                        ? wildcard->record_indices[wildcard_position]
                        : SIZE_MAX;
                if (exact_index == SIZE_MAX &&
                    wildcard_index == SIZE_MAX) {
                    break;
                }
                if (exact_index <= wildcard_index) {
                    record_index = exact_index;
                    exact_position++;
                } else {
                    record_index = wildcard_index;
                    wildcard_position++;
                }
            } else {
                if (fallback_position >= entry->equation_len)
                    break;
                record_index = fallback_position++;
            }
            if (record_index >= entry->equation_len)
                continue;
            const PettaProgramEquation *record =
                &entry->equations[record_index];
            if (stats)
                stats->declaration_records_examined++;
            if (!petta_equation_lhs_matches(
                    record->equation, head)) {
                continue;
            }
            size_t matched = SIZE_MAX;
            if (pointer_buckets) {
                uintptr_t key = (uintptr_t)record->equation;
                key >>= 3u;
                key ^= key >> 17u;
                key *= (uintptr_t)0xed5ad4bbu;
                key ^= key >> 11u;
                size_t slot =
                    (size_t)key & (pointer_bucket_cap - 1u);
                while (pointer_buckets[slot].equation &&
                       pointer_buckets[slot].equation !=
                           record->equation) {
                    slot = (slot + 1u) &
                        (pointer_bucket_cap - 1u);
                }
                PettaLivePointerBucket *bucket =
                    &pointer_buckets[slot];
                while (bucket->equation &&
                       bucket->first != SIZE_MAX &&
                       used[bucket->first]) {
                    bucket->first = pointer_next[bucket->first];
                }
                if (bucket->equation && bucket->first != SIZE_MAX) {
                    matched = bucket->first;
                    bucket->first = pointer_next[matched];
                    if (stats)
                        stats->pointer_identity_hits++;
                }
            }
            for (size_t index = 0u; index < actual_len; index++) {
                if (matched != SIZE_MAX)
                    break;
                if (used[index])
                    continue;
                if (stats)
                    stats->structural_equality_checks++;
                if (record->equation == actual[index].equation ||
                    atom_eq(record->equation,
                            actual[index].equation)) {
                    matched = index;
                    break;
                }
            }
            if (matched == SIZE_MAX) {
                for (size_t index = 0u;
                     index < actual_len; index++) {
                    if (used[index])
                        continue;
                    if (stats)
                        stats->alpha_equality_checks++;
                    if (atom_alpha_eq(
                            record->equation,
                            actual[index].equation)) {
                        matched = index;
                        break;
                    }
                }
            }
            if (matched == SIZE_MAX)
                continue;
            if (!petta_program_reserve(
                    (void **)&items, &capacity, length + 1u,
                    sizeof(*items))) {
                free(used);
                free(actual);
                free(pointer_buckets);
                free(pointer_next);
                free(items);
                return false;
            }
            used[matched] = true;
            items[length++] = petta_program_record_candidate(
                record, actual[matched].equation, admit_local_execution_payload,
                actual[matched].occurrence);
        }
    }
    for (size_t index = 0u; index < actual_len; index++) {
        if (used[index])
            continue;
        if (!petta_program_reserve(
                (void **)&items, &capacity, length + 1u,
                sizeof(*items))) {
            free(used);
            free(actual);
            free(pointer_buckets);
            free(pointer_next);
            free(items);
            return false;
        }
        const PettaProgramEquation *dep_record = NULL;
        if (program && admit_local_execution_payload &&
            actual[index].occurrence.read.space &&
            actual[index].occurrence.read.space != space) {
            PettaProgramSpace *dep_entry = petta_program_find_space(
                program, actual[index].occurrence.read.space);
            /* A dependency's plans were decided in its own catalog; they are
             * read again against the current program, as the leased
             * space's are, before a candidate takes one. */
            if (dep_entry &&
                !petta_program_revalidate_plans(program, dep_entry, head))
                dep_entry = NULL;
            if (dep_entry) {
                for (size_t di = 0u; di < dep_entry->equation_len; di++) {
                    if (dep_entry->equations[di].equation ==
                            actual[index].equation ||
                        atom_eq(dep_entry->equations[di].equation,
                                actual[index].equation)) {
                        dep_record = &dep_entry->equations[di];
                        break;
                    }
                }
            }
        }
        if (dep_record) {
            items[length++] = petta_program_record_candidate(
                dep_record, actual[index].equation, true, actual[index].occurrence);
            continue;
        }
        uint64_t source_root = cetta_source_root_new();
        if (!source_root) {
            free(used);
            free(actual);
            free(pointer_buckets);
            free(pointer_next);
            free(items);
            return false;
        }
        items[length++] = (PettaEquationCandidate){
            .equation = actual[index].equation,
            .source_root = source_root,
            .activation_layout =
                petta_equation_activation_layout(
                    actual[index].equation, 0u),
            .occurrence = actual[index].occurrence,
        };
    }
    free(used);
    free(actual);
    free(pointer_buckets);
    free(pointer_next);
    if (stats)
        stats->candidates_emitted = length;
    /* Order the admitted occurrences once, before publishing a snapshot.
     * The interpreted trail and the compiled open tier see the same order. */
    if (program && program->equation_order == CETTA_EQUATIONS_NEWEST_FIRST) {
        for (size_t i = 0; i < length / 2; ++i) {
            PettaEquationCandidate saved = items[i];
            items[i] = items[length - 1 - i];
            items[length - 1 - i] = saved;
        }
    }
    if (publication_authority && !space_has_dependencies(space) &&
        space_read_token_unmoved(source, space) &&
        petta_program_candidate_snapshot_key_matches_live_space(key, space) &&
        petta_program_space_store_candidate_snapshot_take(
            publication_authority, head, source, key, items, length, capacity, via_alias)) {
        const PettaProgramCandidateSnapshot *stored =
            petta_program_space_find_candidate_snapshot(
                publication_authority, head, space);
        if (!stored)
            return false;
        if (!petta_equation_storage_retain(stored->storage))
            return false;
        lease->items = stored->candidates;
        lease->len = stored->len;
        lease->storage = stored->storage;
    } else {
        lease->items = items;
        lease->len = length;
        lease->owned_items = items;
        lease->owned_capacity = capacity;
    }
    return true;
}

bool petta_program_candidate_snapshot_lease_profiled(
    PettaProgram *program, Space *space, SymbolId head,
    PettaCandidateSnapshotLease *lease,
    PettaCandidateSnapshotStats *stats) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    /* The live Space says which equations there are; the catalog adds their
     * plans.  Both are read here under their own guards, so a branch on a
     * worker thread reads them as any other caller does. */
    space = space_theory_source(space);
    PettaProgramSpace *entry =
        program ? petta_program_find_space(program, space) : NULL;
    if (!petta_program_revalidate_plans(program, entry, head))
        return false;
    return petta_program_candidate_snapshot_lease_from_entry(
        program, entry, entry, true, petta_program_rule_forms(program), program && program->graded_equations, space, head, lease, stats);
}

/* The functions whose equations are worth looking up one by one. */
enum { PETTA_LARGE_FUNCTION = 64u };

static PettaProgramHeadBucket *petta_program_large_function(
        PettaProgram *program, Space *space, SymbolId head,
        PettaProgramSpace **entry_out) {
    if (!program || head == SYMBOL_ID_NONE || cetta_shared_transition_scope_active())
        return NULL;
    PettaProgramSpace *entry =
        petta_program_find_space(program, space_theory_source(space));
    if (!entry || entry->equation_len < PETTA_LARGE_FUNCTION ||
        (entry->head_index_dirty && !petta_program_space_rebuild_head_index(entry)))
        return NULL;
    size_t at = petta_program_head_bucket_lower_bound(entry, head);
    *entry_out = entry;
    return at < entry->head_bucket_len && entry->head_buckets[at].head == head &&
            entry->head_buckets[at].len >= PETTA_LARGE_FUNCTION
        ? &entry->head_buckets[at] : NULL;
}

/* A name that runs nothing whatever the program defines, seen in front of an
 * expression inside a pattern. The predicate stops at any other. */
static bool petta_program_note_pattern(const Atom *atom, void *context) {
    PettaProgramHeadBucket *bucket = context;
    if (atom->kind != ATOM_EXPR || !atom->expr.len ||
        atom->expr.elems[0]->kind == ATOM_VAR)
        return false;
    SymbolId head = atom_head_symbol_id(atom);
    if (head == SYMBOL_ID_NONE || petta_program_head_is_intrinsic(head) ||
        petta_semantics_is_cons_constraint(atom) ||
        petta_semantics_is_open_cons_value(atom) || atom_is_list_form(atom) ||
        cetta_petta_head_names_extension(head) ||
        petta_head_transports_source_occurrences(head) ||
        petta_semantics_form(head) != PETTA_FORM_NONE)
        return true;
    CettaGsltU32IndexInsertResultV1 status =
        cetta_u64_index_insert(&bucket->inner_seen, head, 0u);
    if (status == CETTA_GSLT_U32_INDEX_DUPLICATE_V1)
        return false;
    if (status != CETTA_GSLT_U32_INDEX_INSERTED_V1 ||
        !petta_program_reserve((void **)&bucket->inner, &bucket->inner_cap,
                               bucket->inner_len + 1u, sizeof(*bucket->inner)))
        return true;
    bucket->inner[bucket->inner_len++] = head;
    return false;
}

/* Whether a pattern of the function is one that PeTTa reads in its own way,
 * like (cons $first $rest), which fits every list that is not empty. The
 * space's index takes patterns as they are written. */
static bool petta_program_bucket_reads_itself(
        const PettaProgram *program, const PettaProgramSpace *entry,
        PettaProgramHeadBucket *bucket) {
    for (; bucket->noted < bucket->len && !bucket->own_reading; bucket->noted++) {
        Atom *lhs = NULL;
        bucket->own_reading = !petta_program_equation_view(program,
                entry->equations[bucket->record_indices[bucket->noted]].equation,
                &lhs, NULL, NULL) || !lhs || lhs->kind != ATOM_EXPR;
        for (CettaExprIndex i = 1u; !bucket->own_reading && i < lhs->expr.len; i++)
            bucket->own_reading = atom_tree_any(
                lhs->expr.elems[i], petta_program_note_pattern, bucket);
    }
    return bucket->own_reading;
}

/* Preparing a function costs time for each of its equations, and pays when
 * it is called often before it changes. So one that has changed between its
 * calls is prepared again only when a quarter as many calls have come since
 * as it has equations; until then each call looks up its own equation. */
bool petta_program_function_changes(PettaProgram *program, Space *space,
        SymbolId head) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    /* With just one catalog its size bounds every bucket. Most small
     * programs can settle this without finding a source or a head. */
    if (!program || (program->space_len == 1u &&
            program->spaces[0].equation_len < PETTA_LARGE_FUNCTION))
        return false;
    PettaProgramSpace *entry = NULL;
    PettaProgramHeadBucket *bucket =
        petta_program_large_function(program, space, head, &entry);
    if (!bucket)
        return false;
    bucket->used = true;
    return bucket->changes &&
        !petta_program_bucket_reads_itself(program, entry, bucket);
}

uint64_t petta_program_settled_epoch(const PettaProgram *program) {
    return program ? atomic_load_explicit(
        &((PettaProgram *)program)->settled_epoch, memory_order_acquire) : 0u;
}

static bool petta_program_bucket_settles(
        PettaProgram *program, PettaProgramHeadBucket *bucket) {
    bucket->changes = false;
    atomic_fetch_add_explicit(&program->settled_epoch, 1u, memory_order_release);
    return false;
}

void petta_program_count_open_call(PettaProgram *program, Space *space,
                                   SymbolId head) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    PettaProgramSpace *entry = NULL;
    PettaProgramHeadBucket *bucket = program
        ? petta_program_large_function(program, space, head, &entry) : NULL;
    if (bucket && bucket->changes && ++bucket->open_calls >= bucket->len)
        petta_program_bucket_settles(program, bucket);
}

/* The equations of a large function that can fit a closed call, in the
 * order of the program, from the space's index. False: it cannot tell. */
static bool petta_program_bucket_rules(PettaProgram *program, Space *space,
        const PettaProgramSpace *entry, PettaProgramHeadBucket *bucket,
        Atom *call, CettaRuleDescriptor *rules, size_t capacity, size_t *count) {
    /* A value that is not what it spells meets patterns in PeTTa's own way. */
    const uint32_t special = ATOM_STRUCTURAL_HAS_INTERNAL_TAG |
        ATOM_STRUCTURAL_HAS_LIST_CARRIER | ATOM_STRUCTURAL_HAS_OPEN_LIST |
        ATOM_STRUCTURAL_HAS_LIST | ATOM_STRUCTURAL_HAS_PETTA_NONLIST;
    if (petta_program_bucket_reads_itself(program, entry, bucket) ||
        petta_program_space_find_head_bucket(entry, SYMBOL_ID_NONE) ||
        (call->structural_facts & (ATOM_STRUCTURAL_FACTS_VALID | special)) !=
            ATOM_STRUCTURAL_FACTS_VALID ||
        !space_rule_few_candidates(space_theory_source(space), call,
                                   petta_program_rule_forms(program),
                                   rules, capacity, count))
        return false;
    uint64_t clock = petta_program_clock(program);
    if (bucket->inner_clock == clock && bucket->inner_data == bucket->inner_len)
        return true;
    /* A name inside a pattern can have become a function since. While the
     * callable names are the same, only new names have to be looked at. */
    PettaCallabilityDomain local = {0};
    const PettaCallabilityDomain *domain = NULL;
    bool ok = petta_program_callability_view(program, &local, &domain);
    bool shared = ok && domain == &program->callability_cache;
    bool same = shared && !domain->admits_any_head &&
        bucket->inner_reading == program->callability_epoch;
    for (size_t i = same ? bucket->inner_data : 0u; ok && i < bucket->inner_len; i++)
        ok = !petta_callability_admits(domain, bucket->inner[i]);
    if (ok && domain != &local) {
        bucket->inner_clock = clock;
        bucket->inner_data = bucket->inner_len;
        bucket->inner_reading = shared ? program->callability_epoch : 0u;
    }
    free(local.named_heads);
    return ok;
}

bool petta_program_call_rules(PettaProgram *program, Space *space, Atom *call,
        CettaRuleDescriptor *rules, size_t capacity, size_t *count) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    PettaProgramSpace *entry = NULL;
    PettaProgramHeadBucket *bucket = petta_program_large_function(
        program, space, atom_head_symbol_id(call), &entry);
    return bucket && petta_program_bucket_rules(
        program, space, entry, bucket, call, rules, capacity, count);
}

bool petta_program_call_candidate_lease(PettaProgram *program, Space *space,
        Atom *call, PettaCandidateSnapshotLease *lease) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    memset(lease, 0, sizeof(*lease));
    PettaProgramSpace *entry = NULL;
    PettaProgramHeadBucket *bucket = petta_program_large_function(
        program, space, atom_head_symbol_id(call), &entry);
    enum { FEW = 8u };
    CettaRuleDescriptor rules[FEW];
    size_t count = 0u;
    if (!bucket || !bucket->changes)
        return false;
    if (bucket->single_calls >= bucket->len / 4u ||
        !petta_program_bucket_rules(program, space, entry, bucket, call,
                                    rules, FEW, &count))
        return petta_program_bucket_settles(program, bucket);
    /* A program often asks for what it has added last. The rules stand in the
     * order of the program, as the records do. */
    PettaProgramEquation *records[FEW];
    size_t missing = count;
    for (size_t at = bucket->len; at > 0u && missing; at--) {
        PettaProgramEquation *each = &entry->equations[bucket->record_indices[at - 1u]];
        if (each->equation == rules[missing - 1u].source)
            records[--missing] = each;
    }
    if (missing)
        return petta_program_bucket_settles(program, bucket);
    uint64_t clock = petta_program_clock(program);
    bool stale = false;
    for (size_t i = 0u; i < count; i++)
        stale |= records[i]->deferred != NULL || (program->revalidate_plans &&
            records[i]->plan_program_epoch != clock);
    if (stale) {
        PettaCallabilityDomain local = {0};
        const PettaCallabilityDomain *domain = NULL;
        bool ok = petta_program_callability_view(program, &local, &domain);
        /* As in petta_program_revalidate_plans, a plan decided on definitions
         * of a step that has not ended is for that step alone. */
        const uint64_t decided = domain == &local ? 0u : clock;
        for (size_t i = 0u; ok && i < count; i++) {
            const PettaPlanNode *fresh = NULL;
            ok = petta_program_check_record_plan(
                program, entry, domain, records[i], decided, &fresh);
            if (!fresh)
                continue;
            records[i]->plan = fresh;
            records[i]->plan_program_epoch = decided;
            if (bucket->plan_stamp)
                bucket->plan_stamp->valid = false;
            petta_program_space_commit_catalog_mutation_for_head(entry, bucket->head);
        }
        free(local.named_heads);
        if (!ok)
            return petta_program_bucket_settles(program, bucket);
    }
    PettaEquationCandidate *items = cetta_malloc(sizeof(*items) * (count ? count : 1u));
    if (!items)
        return false;
    const SpaceEquationOccurrenceId occurrence = {
        .read = space_read_token(space), .logical_index = UINT64_MAX,
        .equation_id = CETTA_ATOM_ID_NONE,
    };
    for (size_t i = 0u; i < count; i++)
        items[program->equation_order == CETTA_EQUATIONS_NEWEST_FIRST ? count - 1u - i : i] =
            petta_program_record_candidate(records[i], rules[i].source, true, occurrence);
    bucket->single_calls++;
    *lease = (PettaCandidateSnapshotLease){
        .items = items, .len = count,
        .owned_items = items, .owned_capacity = count ? count : 1u};
    return true;
}

bool petta_rule_snapshot_lease(Space *space, SymbolId head, unsigned admitted_forms,
    PettaCandidateSnapshotLease *lease) {
    return petta_program_candidate_snapshot_lease_from_entry(NULL, NULL, NULL, false,
        admitted_forms, false, space, head, lease, NULL);
}

bool petta_program_private_image_candidate_lease(
    PettaProgram *program, const PettaProgramRevisionProjection *projection,
    Space *source, Space *image, SymbolId head,
    PettaCandidateSnapshotLease *lease, PettaCandidateSnapshotStats *stats) {
    const PettaProgramSpace *entry = NULL;
    const PettaProgramSpace *local = NULL;
    if (projection) {
        /* Only an identity presentation licenses borrowing source plans.
         * An alpha-equivalent target alone does not transport pointer-bound
         * execution payloads into its term universe. */
        if (petta_program_revision_projection_is_source(projection, source))
            entry = &projection->view->catalog;
    } else if (!cetta_shared_transition_scope_active()) {
        entry = petta_program_find_space(program, source);
        local = source != image ? petta_program_find_space(program, image) : NULL;
    }
    /* An explicit add inside a serial transaction may already have compiled
     * an image-local occurrence. Retain that role too; neither record stream
     * grants permission to publish a derived catalog for this read. */
    PettaProgramSpace joined = {0};
    if (local && local->equation_len) {
        size_t base = entry ? entry->equation_len : 0u;
        if (local->equation_len > SIZE_MAX - base ||
            base + local->equation_len > SIZE_MAX / sizeof(*joined.equations))
            return false;
        joined.equation_len = base + local->equation_len;
        joined.equations = cetta_malloc(joined.equation_len * sizeof(*joined.equations));
        if (base)
            memcpy(joined.equations, entry->equations, base * sizeof(*joined.equations));
        memcpy(joined.equations + base, local->equations,
               local->equation_len * sizeof(*joined.equations));
        joined.head_index_dirty = true;
        entry = &joined;
    }
    bool ok = petta_program_candidate_snapshot_lease_from_entry(
        program, entry, NULL, true, petta_program_rule_forms(program),
        program && program->graded_equations, image, head, lease, stats);
    free(joined.equations);
    return ok;
}

bool petta_program_revision_view_equation_lease(
    const PettaProgramRevisionProjection *projection,
    Space *space, SymbolId head,
    PettaCandidateSnapshotLease *lease,
    PettaCandidateSnapshotStats *stats) {
    if (petta_program_revision_projection_current(
            projection, space)) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_QUERY_COMMIT);
        return petta_program_candidate_snapshot_lease_from_entry(
            NULL, &projection->view->catalog, NULL, false, projection->view->admitted_rule_forms, projection->view->graded_equations,
            space, head, lease, stats);
    }
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_QUERY_STALE_FALLBACK);
    return petta_program_candidate_snapshot_lease_from_entry(
        NULL, NULL, NULL, false, projection && projection->view
            ? projection->view->admitted_rule_forms : CETTA_RULE_SYNTAX_ORDINARY,
        projection && projection->view && projection->view->graded_equations,
        space, head, lease, stats);
}

bool petta_program_revision_view_source_candidate_lease(
        const PettaProgramRevisionProjection *projection,
        Space *space, SymbolId head,
        PettaCandidateSnapshotLease *lease,
        PettaCandidateSnapshotStats *stats) {
    if (!petta_program_revision_projection_is_source(projection, space)) {
        if (lease)
            memset(lease, 0, sizeof(*lease));
        if (stats)
            memset(stats, 0, sizeof(*stats));
        return false;
    }
    return petta_program_candidate_snapshot_lease_from_entry(
        NULL, &projection->view->catalog, NULL, true, projection->view->admitted_rule_forms, projection->view->graded_equations,
        space, head, lease, stats);
}

bool petta_program_candidate_snapshot_profiled(
    PettaProgram *program, Space *space, SymbolId head,
    PettaEquationCandidate **candidates, size_t *candidate_count,
    PettaCandidateSnapshotStats *stats) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    if (candidates)
        *candidates = NULL;
    if (candidate_count)
        *candidate_count = 0u;
    if (!candidates || !candidate_count)
        return false;
    PettaCandidateSnapshotLease lease = {0};
    if (!petta_program_candidate_snapshot_lease_profiled(
            program, space, head, &lease, stats)) {
        return false;
    }
    if (lease.len > SIZE_MAX / sizeof(**candidates)) {
        petta_program_candidate_snapshot_lease_release(&lease);
        return false;
    }
    PettaEquationCandidate *copy = lease.len
        ? cetta_malloc(sizeof(*copy) * lease.len)
        : NULL;
    if (lease.len) {
        memcpy(copy, lease.items, sizeof(*copy) * lease.len);
    }
    *candidates = copy;
    *candidate_count = lease.len;
    petta_program_candidate_snapshot_lease_release(&lease);
    return true;
}

bool petta_program_candidate_snapshot(
    PettaProgram *program, Space *space, SymbolId head,
    PettaEquationCandidate **candidates, size_t *candidate_count) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    return petta_program_candidate_snapshot_profiled(
        program, space, head, candidates, candidate_count, NULL);
}

bool petta_program_equation_snapshot(
    PettaProgram *program, Space *space,
    Atom ***equations, size_t *equation_count) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    if (!program || !space || !equations || !equation_count)
        return false;
    *equations = NULL;
    *equation_count = 0u;
    PettaProgramSpace *entry =
        petta_program_find_space(program, space);
    if (!entry || entry->equation_len == 0u)
        return true;
    if (entry->equation_len > SIZE_MAX / sizeof(**equations))
        return false;
    Atom **copy = cetta_malloc(
        sizeof(*copy) * entry->equation_len);
    for (size_t index = 0u; index < entry->equation_len; index++)
        copy[index] = entry->equations[index].equation;
    *equations = copy;
    *equation_count = entry->equation_len;
    return true;
}

typedef struct {
    SymbolId head;
    CettaExprLen arity;
} PettaTableSafetyRelation;

typedef struct {
    Atom *atom;
    const PettaPlanNode *plan;
    /* A pattern: data, but the calls written in it run. */
    bool pattern;
} PettaTableSafetyNode;

static bool petta_table_safety_relation_equal(
    PettaTableSafetyRelation left,
    PettaTableSafetyRelation right) {
    return left.head == right.head &&
           left.arity == right.arity;
}

static bool petta_table_safety_add_relation(
    PettaTableSafetyRelation **relations,
    size_t *length, size_t *capacity,
    SymbolId head, CettaExprLen arity) {
    if (!relations || !length || !capacity ||
        head == SYMBOL_ID_NONE) {
        return false;
    }
    PettaTableSafetyRelation key = {
        .head = head,
        .arity = arity,
    };
    for (size_t index = 0u; index < *length; index++) {
        if (petta_table_safety_relation_equal(
                (*relations)[index], key)) {
            return true;
        }
    }
    if (!petta_program_reserve(
            (void **)relations, capacity, *length + 1u,
            sizeof(**relations))) {
        return false;
    }
    (*relations)[(*length)++] = key;
    return true;
}

static bool petta_table_safety_push_node(
    PettaTableSafetyNode **nodes,
    size_t *length, size_t *capacity,
    Atom *atom, const PettaPlanNode *plan) {
    if (!nodes || !length || !capacity || !atom || !plan)
        return false;
    if (plan->role == PETTA_PLAN_VALUE)
        return true;
    if (!petta_program_reserve(
            (void **)nodes, capacity, *length + 1u,
            sizeof(**nodes))) {
        return false;
    }
    (*nodes)[(*length)++] = (PettaTableSafetyNode){
        .atom = atom,
        .plan = plan,
    };
    return true;
}

/* The pattern of a let, of a let*'s binding or of a case's arm is match
 * data: an application in it whose head is no function takes a value apart.
 * The calls written in it run before it meets its value. */
static bool petta_table_safety_push_pattern(
    PettaTableSafetyNode **nodes, size_t *length, size_t *capacity,
    Atom *pattern, const PettaPlanNode *plan) {
    if (!plan || !plan->contains_call)
        return plan != NULL;
    if (!petta_table_safety_push_node(nodes, length, capacity, pattern, plan))
        return false;
    (*nodes)[*length - 1u].pattern = true;
    return true;
}

/* A let*'s bindings: each binding's pattern and producer, and the final
 * body.  Following the generic plan tree through the binding-list spine
 * would read ordinary destructuring as a dynamic call. */
static bool petta_table_safety_push_let_star(
    PettaTableSafetyNode **nodes,
    size_t *length, size_t *capacity,
    Atom *atom, const PettaPlanNode *plan) {
    if (!nodes || !length || !capacity || !atom || !plan ||
        atom->kind != ATOM_EXPR || atom_authored_len(atom) != 3u ||
        plan->child_count != atom->expr.len) {
        return false;
    }

    Atom *bindings = atom->expr.elems[1];
    const PettaPlanNode *bindings_plan =
        petta_plan_child(plan, 1u);
    if (!bindings || bindings->kind != ATOM_EXPR ||
        !bindings_plan ||
        bindings_plan->child_count != bindings->expr.len ||
        !petta_table_safety_push_node(
            nodes, length, capacity,
            atom->expr.elems[2], petta_plan_child(plan, 2u))) {
        return false;
    }

    for (CettaExprIndex index = 0u;
         index < bindings->expr.len; index++) {
        Atom *binding = bindings->expr.elems[index];
        const PettaPlanNode *binding_plan =
            petta_plan_child(bindings_plan, index);
        if (!binding || binding->kind != ATOM_EXPR ||
            atom_authored_len(binding) != 2u || !binding_plan ||
            binding_plan->child_count != binding->expr.len ||
            !petta_table_safety_push_pattern(
                nodes, length, capacity,
                binding->expr.elems[0],
                petta_plan_child(binding_plan, 0u)) ||
            !petta_table_safety_push_node(
                nodes, length, capacity,
                binding->expr.elems[1],
                petta_plan_child(binding_plan, 1u))) {
            return false;
        }
    }
    return true;
}

static bool petta_table_safety_push_case(
    PettaTableSafetyNode **nodes,
    size_t *length, size_t *capacity,
    Atom *atom, const PettaPlanNode *plan) {
    if (!nodes || !length || !capacity || !atom || !plan ||
        atom->kind != ATOM_EXPR || atom->expr.len == 0u ||
        plan->child_count != atom->expr.len)
        return false;
    CettaControlOperationPlan control = plan->computation.control;
    CettaExprLen arity = atom->expr.len - 1u;
    if (!cetta_control_operation_match_branches_layout(control, arity))
        return false;
    CettaExprIndex key_child = (CettaExprIndex)control.source + 1u;
    CettaExprIndex arms_child = (CettaExprIndex)control.first + 1u;
    if (!petta_table_safety_push_node(nodes, length, capacity,
            atom->expr.elems[key_child], petta_plan_child(plan, key_child)))
        return false;
    Atom *branches = atom->expr.elems[arms_child];
    const PettaPlanNode *branches_plan =
        petta_plan_child(plan, arms_child);
    if (!branches || branches->kind != ATOM_EXPR ||
        !branches_plan ||
        branches_plan->child_count != branches->expr.len) {
        return false;
    }
    for (CettaExprIndex index = 0u;
         index < branches->expr.len; index++) {
        Atom *branch = branches->expr.elems[index];
        const PettaPlanNode *branch_plan =
            petta_plan_child(branches_plan, index);
        if (!branch || branch->kind != ATOM_EXPR ||
            atom_authored_len(branch) != 2u || !branch_plan ||
            branch_plan->child_count != branch->expr.len ||
            !petta_table_safety_push_pattern(
                nodes, length, capacity,
                branch->expr.elems[0],
                petta_plan_child(branch_plan, 0u)) ||
            !petta_table_safety_push_node(
                nodes, length, capacity,
                branch->expr.elems[1],
                petta_plan_child(branch_plan, 1u))) {
            return false;
        }
    }
    return true;
}

/* A written list of alternatives is no application, whatever its first
 * member is: every member runs. Any other argument is a value. */
static bool petta_table_safety_push_members(
    PettaTableSafetyNode **nodes, size_t *length, size_t *capacity,
    Atom *atom, const PettaPlanNode *plan) {
    if (atom->expr.len != 2u || plan->child_count != atom->expr.len)
        return false;
    Atom *members = atom->expr.elems[1];
    const PettaPlanNode *members_plan = petta_plan_child(plan, 1u);
    if (members->kind != ATOM_EXPR)
        return petta_table_safety_push_node(nodes, length, capacity,
                                            members, members_plan);
    if (!members_plan || members_plan->child_count != members->expr.len)
        return false;
    for (CettaExprIndex index = 0u; index < members->expr.len; index++)
        if (!petta_table_safety_push_node(
                nodes, length, capacity, members->expr.elems[index],
                petta_plan_child(members_plan, index)))
            return false;
    return true;
}

/* A binding pattern is data, just like a case pattern. Following it as an
 * expression invents a dynamic call for ordinary destructuring binders. */
static bool petta_table_safety_push_binding(
    PettaTableSafetyNode **nodes, size_t *length, size_t *capacity,
    Atom *atom, const PettaPlanNode *plan, PeTTaForm form) {
    if (!atom || !plan || atom->kind != ATOM_EXPR || atom->expr.len != 4u ||
        plan->child_count != atom->expr.len)
        return false;
    CettaExprIndex value_index = form == PETTA_FORM_CHAIN ? 1u : 2u;
    CettaExprIndex pattern_index = 3u - value_index;
    return petta_table_safety_push_pattern(nodes, length, capacity,
               atom->expr.elems[pattern_index],
               petta_plan_child(plan, pattern_index)) &&
           petta_table_safety_push_node(nodes, length, capacity,
               atom->expr.elems[value_index], petta_plan_child(plan, value_index)) &&
           petta_table_safety_push_node(nodes, length, capacity,
               atom->expr.elems[3u], petta_plan_child(plan, 3u));
}

/*
 * These forms are pure provided every executable child is pure.  Forms
 * which invoke an argument as a callable (map/fold/forall), perform I/O or
 * mutation, cross an FFI boundary, or alter search commitment are excluded.
 * Exclusion refuses this conservative classification; it does not prove that
 * the call has effects. Tabling and contextual activation consume the result
 * under their own admission rules. Ordinary evaluation remains available.
 */
static bool petta_table_safety_form_is_pure(
    PeTTaForm form, bool *opaque) {
    if (opaque)
        *opaque = false;
    switch (form) {
    case PETTA_FORM_IF:
    case PETTA_FORM_AND_THEN:
    case PETTA_FORM_OR_ELSE:
    case PETTA_FORM_PROGN:
    case PETTA_FORM_PROG1:
    case PETTA_FORM_ID:
    case PETTA_FORM_APPEND:
    case PETTA_FORM_CONS:
    case PETTA_FORM_INTEGER_CONSTRAINT:
    case PETTA_FORM_STREAM_UNIQUE:
    case PETTA_FORM_STREAM_ALPHA_UNIQUE:
    case PETTA_FORM_STREAM_UNION:
    case PETTA_FORM_STREAM_INTERSECTION:
    case PETTA_FORM_STREAM_SUBTRACTION:
    case PETTA_FORM_LENGTH:
    case PETTA_FORM_MSORT:
    case PETTA_FORM_FIRST_FROM_PAIR:
    case PETTA_FORM_SECOND_FROM_PAIR:
    case PETTA_FORM_IS_VAR:
    case PETTA_FORM_IS_GROUND:
    case PETTA_FORM_IS_EXPR:
    case PETTA_FORM_IS_SPACE:
    case PETTA_FORM_IS_MEMBER:
    case PETTA_FORM_IS_ALPHA_MEMBER:
    case PETTA_FORM_ALPHA_UNIQUE:
    case PETTA_FORM_LIST_TO_SET:
    case PETTA_FORM_EXCLUDE_ITEM:
    case PETTA_FORM_REPRA:
    case PETTA_FORM_SREAD:
    case PETTA_FORM_LET:
    case PETTA_FORM_CHAIN:
        return true;
    case PETTA_FORM_LAMBDA:
        if (opaque)
            *opaque = true;
        return true;
    case PETTA_FORM_NONE:
    case PETTA_FORM_VALUE_LET:
    case PETTA_FORM_TEST:
    case PETTA_FORM_TRACE:
    case PETTA_FORM_FOLDALL:
    case PETTA_FORM_FORALL:
    case PETTA_FORM_MAPLIST:
    case PETTA_FORM_MAP_ATOM:
    case PETTA_FORM_FOLDL:
    case PETTA_FORM_BIND_STATE:
    case PETTA_FORM_GET_STATE:
    case PETTA_FORM_CHANGE_STATE:
    case PETTA_FORM_NEW_STATE:
    case PETTA_FORM_CALL:
    case PETTA_FORM_EVAL:
    case PETTA_FORM_REDUCE:
    case PETTA_FORM_PREDICATE:
    case PETTA_FORM_TRANSLATE_PREDICATE:
    case PETTA_FORM_IMPORT_PROLOG_FUNCTION:
    case PETTA_FORM_PROCESS_METTA_STRING:
    case PETTA_FORM_CALL_PREDICATE:
    case PETTA_FORM_ASSERTA_PREDICATE:
    case PETTA_FORM_ASSERTZ_PREDICATE:
    case PETTA_FORM_RETRACT_PREDICATE:
    case PETTA_FORM_TABLED:
    case PETTA_FORM_TABLED_LATTICE:
    case PETTA_FORM_ADD_TRANSLATOR_RULE:
    case PETTA_FORM_REMOVE_TRANSLATOR_RULE:
    case PETTA_FORM_CUT:
    case PETTA_FORM_CATCH:
        return false;
    }
    return false;
}

static bool petta_table_safety_primitive(
    SymbolId head, CettaExprLen arity, uint64_t native_observers, bool *opaque) {
    if (opaque)
        *opaque = false;
    if (head == SYMBOL_ID_NONE)
        return false;
    if (grounded_op_is_type_pure(head))
        return true;
    if ((native_observers & CETTA_NATIVE_IMPORT_BINARY) &&
        cetta_binary_total_observer(head, arity))
        return true;
    CettaGsltPreparedPureIntrinsicInstruction instruction;
    if (cetta_gslt_prepared_intrinsic_program(head, arity, CETTA_GSLT_INTRINSIC_DIALECT_PETTA, NULL,
                                             &instruction, &g_builtin_syms) &&
        (instruction == CETTA_GSLT_PREPARED_PURE_INTRINSIC_DECONSTRUCT_NONEMPTY_EXPRESSION ||
         instruction == CETTA_GSLT_PREPARED_PURE_INTRINSIC_CONSTRUCT_EXPRESSION_CONS ||
         instruction == CETTA_GSLT_PREPARED_PURE_INTRINSIC_CONCATENATE_EXPRESSIONS))
        return true;

    PeTTaForm form = petta_semantics_form(head);
    if (form != PETTA_FORM_NONE)
        return petta_table_safety_form_is_pure(
            form, opaque);

    /* Typed-data constructors evaluate each field through its authored plan,
     * so purity depends on those children. */
    if (head == g_builtin_syms.colon ||
        head == g_builtin_syms.arrow)
        return true;
    /* Prime's `lift` builds code from code without running it; the machine
     * hands it to the evaluator whole (cetta_prime_lift_head). */
    if (head == g_builtin_syms.quote ||
        head == g_builtin_syms.return_text ||
        cetta_prime_lift_head(head) ||
        cetta_prime_scope_declaration_head(head)) {
        if (opaque)
            *opaque = true;
        return true;
    }
    if (head == g_builtin_syms.case_text ||
        head == g_builtin_syms.superpose ||
        head == g_builtin_syms.hyperpose ||
        head == g_builtin_syms.collapse ||
        head == g_builtin_syms.reify ||
        head == g_builtin_syms.once ||
        head == g_builtin_syms.match ||
        head == g_builtin_syms.let_star ||
        head == g_builtin_syms.unify) {
        return true;
    }

    const PettaIntrinsicNameIds *ids = petta_intrinsic_name_ids();
    return (ids->table && head == ids->empty) ||
           ((petta_semantics_is_native_stdlib_call(head, arity) ||
             (ids->table &&
              (head == ids->member ||
               head == ids->last ||
               head == ids->reverse ||
               head == ids->min ||
               head == ids->max))) &&
            petta_program_language_has_word(head));
}

/* A trace request is process-constant.  Read the environment once per
 * thread rather than on every relation-safety classification, which runs
 * once per space query. */
static bool petta_table_safety_trace_enabled(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0)
        enabled = getenv("CETTA_PETTA_TABLE_SAFETY_TRACE") != NULL;
    return enabled != 0;
}

/* `transient_out` is raised when an UNSAFE answer does not follow from the
 * program itself: an equation whose plan is not built yet, or an allocation
 * failure.  Such an answer must not be memoized under the program token. */
/* An operation that neither has an effect nor raises an error, whatever its
 * operands give, and answers alike whether a variable among them has its
 * value already or gets it afterwards.  So nothing that compares values,
 * chooses between branches or answers, or collects.  The operands are goals
 * of their own, and a `superpose` is such only of a written list. */
static bool petta_table_safety_operation_is_silent(const Atom *call,
                                                   bool *opaque) {
    SymbolId head = atom_symbol_current_id(call->expr.elems[0]);
    *opaque = false;
    switch (petta_semantics_form(head)) {
    case PETTA_FORM_PROGN:
    case PETTA_FORM_PROG1:
    case PETTA_FORM_ID:
    case PETTA_FORM_APPEND:
    case PETTA_FORM_CONS:
    case PETTA_FORM_FIRST_FROM_PAIR:
    case PETTA_FORM_SECOND_FROM_PAIR:
        return true;
    default:
        break;
    }
    if (head == g_builtin_syms.quote) {
        *opaque = true;
        return true;
    }
    if (head == g_builtin_syms.superpose)
        return call->expr.len == 2u && call->expr.elems[1]->kind == ATOM_EXPR;
    const PettaIntrinsicNameIds *ids = petta_intrinsic_name_ids();
    return head == g_builtin_syms.cons_atom ||
        head == g_builtin_syms.decons_atom ||
        head == g_builtin_syms.union_atom || head == g_builtin_syms.match ||
        (ids->table && head == ids->empty);
}

/* An atom whatever values its variables take: no equation or declaration
 * (the forms Space reads as program atoms), and no variable where one could
 * stand for such a form. */
static bool petta_table_safety_atom_is_data(const Atom *atom) {
    return space_theory_atom_is_guaranteed_data(atom);
}

/* An operation that leaves the program as it is, whatever its operands give:
 * it compares or builds values, reads or prints text, uses a state, lists a
 * space, or runs an operand and passes its answers on.  What changes the
 * program adds an atom to it or removes one, imports, or runs code that it is
 * handed.  The operands are goals of their own. */
static bool petta_table_safety_spares_program(SymbolId head) {
    switch (petta_semantics_form(head)) {
    case PETTA_FORM_BIND_STATE:
    case PETTA_FORM_GET_STATE:
    case PETTA_FORM_CHANGE_STATE:
    case PETTA_FORM_NEW_STATE:
    case PETTA_FORM_TRACE:
    case PETTA_FORM_TEST:
    case PETTA_FORM_CATCH:
        return true;
    default:
        break;
    }
    const SymbolId heads[] = {
        g_builtin_syms.println_bang, g_builtin_syms.readln_bang,
        g_builtin_syms.get_atoms, g_builtin_syms.parse,
        g_builtin_syms.assert_text, g_builtin_syms.petta_transaction,
        g_builtin_syms.petta_with_mutex, g_builtin_syms.equals,
        g_builtin_syms.op_neq, g_builtin_syms.petta_unifiable,
        g_builtin_syms.term_lt, g_builtin_syms.term_le,
        g_builtin_syms.term_gt, g_builtin_syms.term_ge,
        g_builtin_syms.petta_exp, g_builtin_syms.petta_atom_concat,
        g_builtin_syms.petta_atom_chars, g_builtin_syms.petta_copy_term,
        g_builtin_syms.petta_term_hash,
    };
    for (size_t index = 0u; index < sizeof(heads) / sizeof(heads[0]); index++)
        if (head == heads[index])
            return true;
    return false;
}

/* An addition or a removal of a data atom: it changes data, never the
 * program, whichever space its target names. */
static bool petta_table_safety_writes_data_atom(SymbolId head,
                                               const Atom *atom) {
    return (head == g_builtin_syms.add_atom ||
            head == g_builtin_syms.remove_atom) &&
        atom->expr.len == 3u &&
        petta_table_safety_atom_is_data(atom->expr.elems[2]);
}

/* An operation whose effect is no change of any space: it prints, or it gives
 * a state cell a value. */
static bool petta_table_safety_writes_no_space(SymbolId head,
                                               CettaExprLen arity) {
    return (arity == 1u && head == g_builtin_syms.println_bang) ||
        (arity == 2u && head == g_builtin_syms.change_state_bang);
}

/* An operation that only reads, but what a table cannot follow. */
static bool petta_table_safety_reads_live(SymbolId head, CettaExprLen arity) {
    return arity == 1u && (head == g_builtin_syms.get_state ||
                           head == g_builtin_syms.get_atoms);
}

/* Classify the occurrences on the stack and those they run: true when none
 * is unsafe in this reading.  Each named relation they call joins `relations`, whose
 * equations the caller classifies in turn; a dynamically headed application
 * sets `guarded_dynamic`.  `relation` only names the scan in traces. */
static bool petta_table_safety_scan_nodes(
    PettaTableSafetyNode **node_stack, size_t *node_count,
    size_t *node_capacity, PettaTableSafetyRelation relation,
    uint64_t native_observers, PettaSafetyReading reading,
    PettaTableSafetyRelation **relations,
    size_t *relation_len, size_t *relation_cap,
    bool *guarded_dynamic_out, bool *transient_out, bool trace, SpaceTheoryReads *reads) {
    PettaTableSafetyNode *nodes = *node_stack;
    size_t node_len = *node_count;
    size_t node_cap = *node_capacity;
    bool safe = true;
    bool guarded_dynamic = false;
    while (safe && node_len > 0u) {
        PettaTableSafetyNode item = nodes[--node_len];
        Atom *atom = item.atom;
        const PettaPlanNode *plan = item.plan;
        if (plan->data_names)
            continue;
        if (item.pattern && plan->role != PETTA_PLAN_STATIC_CALL) {
            safe = atom->kind == ATOM_EXPR &&
                plan->child_count == atom->expr.len;
            for (CettaExprIndex child = 0u;
                 safe && child < atom->expr.len; child++)
                safe = petta_table_safety_push_pattern(
                    &nodes, &node_len, &node_cap,
                    atom->expr.elems[child], &plan->children[child]);
            if (!safe && transient_out)
                *transient_out = true;
            continue;
        }
        if (reads && atom->kind == ATOM_EXPR && atom->expr.len &&
            atom->expr.elems[0]->kind == ATOM_SYMBOL)
            space_theory_reads_note(reads, atom_symbol_current_id(atom->expr.elems[0]));
        if (plan->role == PETTA_PLAN_DATA) {
            if (atom->kind != ATOM_EXPR ||
                plan->child_count != atom->expr.len) {
                safe = false;
                break;
            }
            for (CettaExprIndex child = 1u;
                 safe && child < atom->expr.len; child++) {
                safe = petta_table_safety_push_node(
                    &nodes, &node_len, &node_cap,
                    atom->expr.elems[child],
                    &plan->children[child]);
                if (!safe && transient_out)
                    *transient_out = true;
            }
            continue;
        }
        if (plan->role == PETTA_PLAN_DYNAMIC_CALL) {
            if (atom->kind != ATOM_EXPR ||
                atom->expr.len == 0u ||
                plan->child_count != atom->expr.len) {
                safe = false;
                if (trace) {
                    fprintf(
                        stderr,
                        "[petta-table-safety] head=%s arity=%u "
                        "malformed-dynamic-call\n",
                        symbol_bytes(g_symbols, relation.head),
                        (unsigned)relation.arity);
                }
                break;
            }
            if (plan->output != PETTA_PLAN_OUTPUT_CONSTRUCTOR)
                guarded_dynamic = true;
            for (CettaExprIndex child = 0u;
                 safe && child < atom->expr.len; child++) {
                safe = petta_table_safety_push_node(
                    &nodes, &node_len, &node_cap,
                    atom->expr.elems[child],
                    &plan->children[child]);
                if (!safe && transient_out)
                    *transient_out = true;
            }
            continue;
        }
        if (atom->kind != ATOM_EXPR ||
            atom->expr.len == 0u ||
            atom->expr.elems[0]->kind != ATOM_SYMBOL) {
            safe = false;
            if (trace) {
                fprintf(
                    stderr,
                    "[petta-table-safety] head=%s arity=%u "
                    "malformed-static-call role=%u atom=",
                    symbol_bytes(g_symbols, relation.head),
                    (unsigned)relation.arity,
                    (unsigned)plan->role);
                atom_print(atom, stderr);
                fputc('\n', stderr);
            }
            break;
        }

        SymbolId call_head =
            atom_symbol_current_id(atom->expr.elems[0]);
        if (reads && call_head == g_builtin_syms.match) {
            /* A pattern may inspect the very equations whose edits we
             * would be skipping, including the absence of an equation. */
            reads->broad = true;
        }
        if ((reads || reading == PETTA_SAFETY_OBSERVABLE) &&
            call_head == g_builtin_syms.superpose && atom->expr.len == 2u &&
            atom->expr.elems[1]->kind == ATOM_EXPR) {
            /* The alternatives are individual occurrences. The first is
             * not applied to the others, even if it is a variable. */
            Atom *xs = atom->expr.elems[1];
            const PettaPlanNode *items = petta_plan_child(plan, 1u);
            safe = items && items->child_count == xs->expr.len;
            for (CettaExprIndex i = 0; safe && i < xs->expr.len; ++i)
                safe = petta_table_safety_push_node(&nodes, &node_len, &node_cap,
                    xs->expr.elems[i], &items->children[i]);
            continue;
        }
        if (plan->computation.control.operation == CETTA_CONTROL_MATCH_BRANCHES &&
            reading != PETTA_SAFETY_OBSERVABLE) {
            safe = petta_table_safety_push_case(
                &nodes, &node_len, &node_cap,
                atom, plan);
            if (!safe && trace) {
                fprintf(
                    stderr,
                    "[petta-table-safety] head=%s arity=%u "
                    "malformed-case\n",
                    symbol_bytes(g_symbols, relation.head),
                    (unsigned)relation.arity);
            }
            continue;
        }
        if (call_head == g_builtin_syms.let_star) {
            safe = petta_table_safety_push_let_star(
                &nodes, &node_len, &node_cap,
                atom, plan);
            if (!safe && trace) {
                fprintf(
                    stderr,
                    "[petta-table-safety] head=%s arity=%u "
                    "malformed-let-star\n",
                    symbol_bytes(g_symbols, relation.head),
                    (unsigned)relation.arity);
            }
            continue;
        }
        PeTTaForm binding_form = petta_semantics_form(call_head);
        if (binding_form == PETTA_FORM_LET || binding_form == PETTA_FORM_CHAIN) {
            safe = petta_table_safety_push_binding(
                &nodes, &node_len, &node_cap, atom, plan, binding_form);
            continue;
        }
        if (call_head == g_builtin_syms.superpose ||
            call_head == g_builtin_syms.hyperpose) {
            safe = petta_table_safety_push_members(
                &nodes, &node_len, &node_cap, atom, plan);
            continue;
        }
        bool opaque = false;
        bool primitive = reading == PETTA_SAFETY_OBSERVABLE
            ? petta_table_safety_operation_is_silent(atom, &opaque)
            : petta_table_safety_primitive(call_head, atom->expr.len - 1u,
                                           native_observers, &opaque) ||
              (reading == PETTA_SAFETY_PROGRAM_EFFECTS &&
               (petta_table_safety_writes_no_space(call_head, atom->expr.len - 1u) ||
                petta_table_safety_spares_program(call_head)));
        if (primitive && opaque)
            continue;
        if (plan->child_count != atom->expr.len) {
            safe = false;
            if (trace) {
                fprintf(stderr, "[petta-table-safety] head=%s arity=%u plan-child-mismatch\n",
                        symbol_bytes(g_symbols, relation.head), (unsigned)relation.arity);
            }
            break;
        }
        CettaExprIndex end = atom->expr.len;
        if (!primitive &&
            ((reading == PETTA_SAFETY_PROGRAM_EFFECTS &&
              petta_table_safety_writes_data_atom(call_head, atom)) ||
             ((reading == PETTA_SAFETY_CHANGES ||
               reading == PETTA_SAFETY_PROGRAM_EFFECTS) &&
              petta_table_safety_reads_live(call_head, atom->expr.len - 1u)))) {
            /* Only the space runs, or the state: an atom is stored as
             * written. */
            end = 2u;
        } else if (!primitive && (petta_program_head_is_intrinsic(call_head) ||
                   /* The equations a library writes for its native words
                    * (tf:run, say) stand in for them and do not tell what
                    * they do. */
                   petta_semantics_native_library_head(call_head) ||
                   !petta_table_safety_add_relation(
                       relations, relation_len, relation_cap, call_head,
                       atom->expr.len - 1u))) {
            safe = false;
            if (trace) {
                fprintf(stderr, "[petta-table-safety] head=%s arity=%u unsupported-call=%s\n",
                        symbol_bytes(g_symbols, relation.head), (unsigned)relation.arity,
                        symbol_bytes(g_symbols, call_head));
            }
            break;
        }
        /* The relation's equations describe its body. Its caller owns
         * the operand goals, which can independently change the program. */
        for (CettaExprIndex child = 1u; safe && child < end; child++) {
            safe = petta_table_safety_push_node(
                &nodes, &node_len, &node_cap, atom->expr.elems[child],
                &plan->children[child]);
            if (!safe && transient_out)
                *transient_out = true;
        }
    }
    *node_stack = nodes;
    *node_count = node_len;
    *node_capacity = node_cap;
    if (guarded_dynamic)
        *guarded_dynamic_out = true;
    return safe;
}

static PettaRelationSafety petta_table_safety_scan_relation(
    PettaProgram *program, Space *space,
    PettaTableSafetyRelation relation,
    uint64_t native_observers, PettaSafetyReading reading,
    PettaTableSafetyRelation **relations,
    size_t *relation_len, size_t *relation_cap,
    bool *transient_out, SpaceTheoryReads *reads) {
    /* A declared type is checked at the call, which may raise an error. */
    if (reading == PETTA_SAFETY_OBSERVABLE &&
        space_head_declares_type(space, relation.head))
        return PETTA_RELATION_SAFETY_UNSAFE;
    PettaEquationCandidate *candidates = NULL;
    size_t candidate_count = 0u;
    if (!petta_program_candidate_snapshot(
            program, space, relation.head,
            &candidates, &candidate_count)) {
        if (transient_out)
            *transient_out = true;
        return PETTA_RELATION_SAFETY_UNSAFE;
    }

    PettaTableSafetyNode *nodes = NULL;
    size_t node_len = 0u;
    size_t node_cap = 0u;
    bool saw_matching_equation = false;
    bool safe = true;
    bool guarded_dynamic = false;
    bool trace = petta_table_safety_trace_enabled();
    for (size_t index = 0u;
         safe && index < candidate_count; index++) {
        Atom *lhs = NULL;
        Atom *rhs = NULL;
        if (candidates[index].activation_layout.binding != CETTA_RULE_BIND_UNIFY) {
            safe = false;
            break;
        }
        if (!petta_equation_view(
                candidates[index].equation,
                &lhs, &rhs, NULL) ||
            !lhs || lhs->expr.len == 0u ||
            lhs->expr.len - 1u != relation.arity) {
            continue;
        }
        Atom *lhs_head = lhs->expr.elems[0];
        if (lhs_head->kind == ATOM_SYMBOL &&
            atom_symbol_current_id(lhs_head) != relation.head) {
            continue;
        }
        saw_matching_equation = true;
        /* A table keeps answers, not the weights of a graded equation. */
        if (candidates[index].equation->expr.len != 3u) {
            safe = false;
            break;
        }
        safe = petta_table_safety_push_node(
            &nodes, &node_len, &node_cap,
            rhs, candidates[index].rhs_plan);
        if (!safe && transient_out)
            *transient_out = true;
        if (!safe && trace) {
            fprintf(
                stderr,
                "[petta-table-safety] head=%s arity=%u "
                "missing-or-invalid-rhs-plan equation=%zu\n",
                symbol_bytes(g_symbols, relation.head),
                (unsigned)relation.arity, index);
        }
    }
    free(candidates);

    if (safe) {
        safe = petta_table_safety_scan_nodes(
            &nodes, &node_len, &node_cap, relation, native_observers,
            reading, relations, relation_len,
            relation_cap, &guarded_dynamic, transient_out, trace, reads);
    }
    free(nodes);
    if (trace && !saw_matching_equation) {
        fprintf(
            stderr,
            "[petta-table-safety] head=%s arity=%u no-equation\n",
            symbol_bytes(g_symbols, relation.head),
            (unsigned)relation.arity);
    }
    if (!safe || !saw_matching_equation)
        return PETTA_RELATION_SAFETY_UNSAFE;
    return guarded_dynamic
        ? PETTA_RELATION_SAFETY_GUARDED_DYNAMIC
        : PETTA_RELATION_SAFETY_STATIC;
}

static size_t petta_table_safety_cache_slot(
    const Space *space, SymbolId head, CettaExprLen arity) {
    uint64_t hash =
        space_instance_id(space) * UINT64_C(0x9e3779b97f4a7c15);
    hash ^= (uint64_t)head * UINT64_C(0xbf58476d1ce4e5b9);
    hash ^= (uint64_t)arity * UINT64_C(0x94d049bb133111eb);
    hash ^= hash >> 32u;
    return ((size_t)hash &
            (PETTA_TABLE_SAFETY_CACHE_CAP / PETTA_TABLE_SAFETY_CACHE_WAYS - 1u)) *
           PETTA_TABLE_SAFETY_CACHE_WAYS;
}

/* A local first-order relation can depend on its own definitions, on
 * static names (including names that still denote data), and on the
 * interpretation of primitives. Changing a different table cannot affect
 * it. Calls outside this fragment keep the whole-program clock. */
typedef struct PettaTableBasis {
    SpaceTheoryReads reads;
    uint64_t since;
    uint32_t table_count;
} PettaTableBasis;

uint64_t petta_program_relation_unchanged_since(
    PettaProgram *program, Space *space, SymbolId head, CettaExprLen arity,
    uint32_t table_count) {
    if (!program || !space || !head || arity >= UINT32_MAX)
        return UINT64_MAX;
    CETTA_SCOPED_SPACE_OBSERVE(observe, space);
    PETTA_PROGRAM_SECTION(program);
    PettaProgramSpace *owner = petta_program_find_space(program, space);
    if (!owner || space->dep_count || space->overlay_base || space->module_own_view ||
        space->renamed_view || space->match_backend.kind != SPACE_ENGINE_NATIVE)
        return UINT64_MAX;
    uint64_t signature = ((uint64_t)(arity + 1u) << 32) | head;
    uint32_t index;
    if (!cetta_u64_index_find(&owner->table_signatures, signature, &index)) {
        if (owner->table_basis_len >= UINT32_MAX ||
            !petta_program_reserve((void **)&owner->table_bases, &owner->table_basis_cap,
                owner->table_basis_len + 1u, sizeof(*owner->table_bases)))
            return UINT64_MAX;
        index = (uint32_t)owner->table_basis_len;
        if (cetta_u64_index_insert(&owner->table_signatures, signature, index) !=
            CETTA_GSLT_U32_INDEX_INSERTED_V1)
            return UINT64_MAX;
        owner->table_bases[owner->table_basis_len++] = (PettaTableBasis){0};
    }
    PettaTableBasis *basis = &owner->table_bases[index];
    SpaceTheoryReads *reads = &basis->reads;
    SpaceView view = space_view(space);
    uint64_t now = view.program_clock;
    if (reads->source.space && now == reads->source.program_clock)
        return basis->since;
    if (reads->stamp.active && table_count >= basis->table_count) {
        /* On a plain unlinked space each local equation edit and each
         * added table advances the program clock once. Equality rules out
         * any other admission, type, import or context change. The head
         * clocks then check exactly the observed names and open rules. */
        uint64_t added = table_count - basis->table_count;
        uint64_t delta = now - reads->source.program_clock;
        if (delta >= added &&
            delta - added == view.token.equation_revision - reads->source.token.equation_revision &&
            space_theory_reads_current(reads, space)) {
            basis->table_count = table_count;
            reads->source = view;
            return basis->since;
        }
    }
    *basis = (PettaTableBasis){.since = now, .table_count = table_count};
    reads->source = view;
    space_theory_reads_note(reads, head);
    uint64_t observers = eval_current_native_observer_mask ? eval_current_native_observer_mask() : 0;
    PettaTableSafetyRelation *relations = NULL;
    size_t length = 0, capacity = 0;
    bool closed = petta_table_safety_add_relation(&relations, &length, &capacity, head, arity) &&
        petta_table_safety_scan_relation(program, space, relations[0], observers,
            PETTA_SAFETY_PROGRAM_EFFECTS,
            &relations, &length, &capacity, NULL, reads) == PETTA_RELATION_SAFETY_STATIC &&
        length == 1u && !reads->broad;
    free(relations);
    if (closed && now == space_global_program_epoch())
        space_theory_reads_capture(reads, view);
    return now;
}

static PettaRelationSafety petta_program_relation_safety_for(
    PettaProgram *program, Space *space,
    SymbolId head, CettaExprLen arity, PettaSafetyReading reading) {
    if (!program || !space || head == SYMBOL_ID_NONE)
        return PETTA_RELATION_SAFETY_UNSAFE;

    /* Safety classification and its program-keyed cache entry form one
     * derived observation.  Concurrent evaluators may compute the same fact,
     * but the mutable cache has one publication authority until it is
     * replaced by an immutable once-published index. */
    CETTA_SCOPED_SPACE_DEFINITIONS(relation_safety_observation, space);
    PETTA_PROGRAM_SECTION(program);

    /* Live plans can change when another Space introduces or removes a
     * callable head. */
    bool callability_current = true;
    if (program->revalidate_plans) {
        callability_current = petta_program_callability_cache_current(program);
        if (!callability_current) {
            PettaProgramSpace *entry = petta_program_find_space(program, space);
            if (!petta_program_revalidate_plans(program, entry, head))
                return PETTA_RELATION_SAFETY_UNSAFE;
            callability_current = petta_program_callability_cache_current(program);
        }
    }
    uint64_t callability_epoch = program->revalidate_plans
        ? program->callability_epoch : 0u;

    size_t cache_slot =
        petta_table_safety_cache_slot(space, head, arity);
    SpaceTheoryToken program_token = space_theory_token(space);
    uint64_t native_observers = eval_current_native_observer_mask
        ? eval_current_native_observer_mask() : 0u;
    PettaTableSafetyCacheEntry *cached = NULL;
    for (size_t way = 0u; way < PETTA_TABLE_SAFETY_CACHE_WAYS; way++) {
        PettaTableSafetyCacheEntry *entry =
            &program->table_safety_cache[cache_slot + way];
        if (entry->occupied && entry->head == head && entry->arity == arity &&
            entry->reading == reading &&
            entry->program.space == program_token.space &&
            entry->program.instance_id == program_token.instance_id) {
            if (callability_current &&
                entry->callability_epoch == callability_epoch &&
                entry->admitted_rule_forms == petta_program_rule_forms(program) &&
                entry->graded_equations == program->graded_equations &&
                entry->native_observers == native_observers &&
                space_theory_token_eq(entry->program, program_token)) {
                cetta_runtime_stats_inc(
                    CETTA_RUNTIME_COUNTER_PETTA_RELATION_SAFETY_CACHE_HIT);
                return entry->safety;
            }
            /* Reuse this key's obsolete observation; never keep two revisions
             * of it merely because another way happens to be empty. */
            cached = entry;
        } else if (!entry->occupied && !cached) {
            cached = entry;
        }
    }
    if (!cached) {
        uint8_t *next = &program->table_safety_next[
            cache_slot / PETTA_TABLE_SAFETY_CACHE_WAYS];
        cached = &program->table_safety_cache[cache_slot + *next];
        *next = (uint8_t)((*next + 1u) % PETTA_TABLE_SAFETY_CACHE_WAYS);
    }
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PETTA_RELATION_SAFETY_CACHE_MISS);

    PettaTableSafetyRelation *relations = NULL;
    size_t relation_len = 0u;
    size_t relation_cap = 0u;
    bool transient = !callability_current;
    bool safe = petta_table_safety_add_relation(
        &relations, &relation_len, &relation_cap,
        head, arity);
    if (!safe)
        transient = true;
    PettaRelationSafety safety = safe
        ? PETTA_RELATION_SAFETY_STATIC
        : PETTA_RELATION_SAFETY_UNSAFE;
    for (size_t index = 0u;
         safe && index < relation_len; index++) {
        PettaRelationSafety relation_safety =
            petta_table_safety_scan_relation(
            program, space, relations[index], native_observers,
            reading, &relations, &relation_len, &relation_cap,
            &transient, NULL);
        safe = relation_safety != PETTA_RELATION_SAFETY_UNSAFE;
        if (safe &&
            relation_safety ==
                PETTA_RELATION_SAFETY_GUARDED_DYNAMIC) {
            safety = PETTA_RELATION_SAFETY_GUARDED_DYNAMIC;
        }
    }
    free(relations);
    if (!safe)
        safety = PETTA_RELATION_SAFETY_UNSAFE;

    if (petta_table_safety_trace_enabled()) {
        const char *classification =
            safety == PETTA_RELATION_SAFETY_STATIC
                ? "static"
                : safety == PETTA_RELATION_SAFETY_GUARDED_DYNAMIC
                    ? "guarded-dynamic"
                    : "unsafe";
        fprintf(
            stderr,
            "[petta-table-safety] head=%s arity=%u safety=%s\n",
            symbol_bytes(g_symbols, head), (unsigned)arity,
            classification);
    }

    if (!transient) {
        *cached = (PettaTableSafetyCacheEntry){
            .program = program_token,
            .head = head,
            .arity = arity,
            .native_observers = native_observers,
            .callability_epoch = callability_epoch,
            .admitted_rule_forms = petta_program_rule_forms(program),
            .graded_equations = program->graded_equations,
            .safety = safety,
            .reading = reading,
            .occupied = true,
        };
    }
    return safety;
}

PettaRelationSafety petta_program_relation_safety(
    PettaProgram *program, Space *space,
    SymbolId head, CettaExprLen arity) {
    return petta_program_relation_safety_for(program, space, head, arity,
                                             PETTA_SAFETY_EFFECTS);
}

/* The place of a relation among KNOWN, where it is new after those there. */
static bool petta_observable_relation_place(
    PettaObservableRelations *known, SymbolId head, CettaExprLen arity,
    size_t *place) {
    for (size_t index = 0u; index < known->len; index++) {
        if (known->items[index].head == head &&
            known->items[index].arity == arity) {
            *place = index;
            return true;
        }
    }
    if (!petta_program_reserve((void **)&known->items, &known->cap,
                               known->len + 1u, sizeof(*known->items)))
        return false;
    *place = known->len++;
    known->items[*place].head = head;
    known->items[*place].arity = arity;
    known->items[*place].observable = false;
    return true;
}

/* The relation and those it reaches are read once, each for itself; what
 * can be noticed of one can then be noticed of each that calls it. */
bool petta_program_relation_is_observable(
    PettaProgram *program, Space *space, SymbolId head, CettaExprLen arity,
    PettaObservableRelations *known) {
    size_t root = 0u;
    size_t next = known->len;
    if (!program || !space || head == SYMBOL_ID_NONE ||
        !petta_observable_relation_place(known, head, arity, &root))
        return true;
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    struct { size_t caller, callee; } *calls = NULL;
    size_t call_len = 0u, call_cap = 0u;
    bool ok = true;
    for (; ok && next < known->len; next++) {
        PettaTableSafetyRelation *callees = NULL;
        size_t callee_len = 0u, callee_cap = 0u;
        known->items[next].observable = petta_table_safety_scan_relation(
                program, space, (PettaTableSafetyRelation){
                    known->items[next].head, known->items[next].arity},
                0u, PETTA_SAFETY_OBSERVABLE, &callees, &callee_len,
                &callee_cap, NULL, NULL) != PETTA_RELATION_SAFETY_STATIC;
        for (size_t index = 0u; ok && index < callee_len; index++) {
            size_t callee = 0u;
            ok = petta_observable_relation_place(known, callees[index].head,
                    callees[index].arity, &callee) &&
                petta_program_reserve((void **)&calls, &call_cap,
                                      call_len + 1u, sizeof(*calls));
            if (ok) {
                calls[call_len].caller = next;
                calls[call_len++].callee = callee;
            }
        }
        free(callees);
    }
    for (bool changed = ok; changed;) {
        changed = false;
        for (size_t index = call_len; index-- > 0u;) {
            if (known->items[calls[index].callee].observable &&
                !known->items[calls[index].caller].observable) {
                known->items[calls[index].caller].observable = true;
                changed = true;
            }
        }
    }
    free(calls);
    /* Without memory nothing is proved of what was read here. */
    for (size_t index = root; !ok && index < known->len; index++)
        known->items[index].observable = true;
    return known->items[root].observable;
}

bool petta_program_relation_table_safe(
    PettaProgram *program, Space *space,
    SymbolId head, CettaExprLen arity) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    return petta_program_relation_safety(
               program, space, head, arity) ==
           PETTA_RELATION_SAFETY_STATIC;
}

/* The goals SOURCE runs before its child BEFORE_CHILD, or SOURCE itself for
 * zero.  A binding's pattern is data whose calls run
 * (petta_table_safety_push_pattern), and so is each pattern of a let*'s
 * bindings; every other earlier child runs. */
static bool petta_program_push_preceding_goals(
    PettaTableSafetyNode **nodes, size_t *len, size_t *cap, Atom *source,
    const PettaPlanNode *plan, CettaExprIndex before_child) {
    if (before_child == 0u)
        return !plan->contains_call ||
            petta_table_safety_push_node(nodes, len, cap, source, plan);
    if (source->kind != ATOM_EXPR || source->expr.len != plan->child_count ||
        before_child > source->expr.len)
        return false;
    Atom *head = source->expr.elems[0];
    PeTTaForm form = head->kind == ATOM_SYMBOL
        ? petta_semantics_form(atom_symbol_current_id(head)) : PETTA_FORM_NONE;
    if (source->expr.len == 4u && before_child == 3u &&
        (form == PETTA_FORM_LET || form == PETTA_FORM_CHAIN)) {
        CettaExprIndex value = form == PETTA_FORM_CHAIN ? 1u : 2u;
        const PettaPlanNode *value_plan = petta_plan_child(plan, value);
        return petta_table_safety_push_pattern(nodes, len, cap,
                source->expr.elems[3u - value],
                petta_plan_child(plan, 3u - value)) &&
            (!value_plan || !value_plan->contains_call ||
             petta_table_safety_push_node(nodes, len, cap,
                source->expr.elems[value], value_plan));
    }
    if (source->expr.len == 3u && before_child == 2u &&
        head->kind == ATOM_SYMBOL && atom_symbol_current_id(head) == g_builtin_syms.let_star) {
        Atom *bindings = source->expr.elems[1];
        const PettaPlanNode *bindings_plan = petta_plan_child(plan, 1u);
        if (!bindings || bindings->kind != ATOM_EXPR || !bindings_plan ||
            bindings_plan->child_count != bindings->expr.len)
            return false;
        for (CettaExprIndex index = 0u; index < bindings->expr.len; index++) {
            Atom *binding = bindings->expr.elems[index];
            const PettaPlanNode *binding_plan =
                petta_plan_child(bindings_plan, index);
            if (!binding || binding->kind != ATOM_EXPR ||
                binding->expr.len != 2u || !binding_plan ||
                binding_plan->child_count != 2u)
                return false;
            const PettaPlanNode *value_plan = petta_plan_child(binding_plan, 1u);
            if (!petta_table_safety_push_pattern(nodes, len, cap,
                    binding->expr.elems[0],
                    petta_plan_child(binding_plan, 0u)))
                return false;
            if (value_plan && value_plan->contains_call &&
                !petta_table_safety_push_node(nodes, len, cap,
                    binding->expr.elems[1], value_plan))
                return false;
        }
        return true;
    }
    for (CettaExprIndex index = 1u; index < before_child; index++) {
        const PettaPlanNode *child = petta_plan_child(plan, index);
        if (child && child->contains_call &&
            !petta_table_safety_push_node(nodes, len, cap,
                source->expr.elems[index], child))
            return false;
    }
    return true;
}

/* Whether the goals SOURCE runs before its child BEFORE_CHILD, or all of
 * them for zero, are not proved safe in this reading. */
static bool petta_program_occurrence_unsafe(
    PettaProgram *program, Space *space, Atom *source,
    const PettaPlanNode *plan, CettaExprIndex before_child,
    PettaSafetyReading reading) {
    if (!source || !plan)
        return true;
    if (!plan->contains_call)
        return false;
    if (!program || !space)
        return true;
    PettaTableSafetyNode *nodes = NULL;
    size_t node_len = 0u, node_cap = 0u;
    PettaTableSafetyRelation *relations = NULL;
    size_t relation_len = 0u, relation_cap = 0u;
    bool guarded_dynamic = false;
    if (!petta_program_push_preceding_goals(&nodes, &node_len, &node_cap,
                                            source, plan, before_child)) {
        free(nodes);
        return true;
    }
    if (node_len == 0u) {
        free(nodes);
        return false;
    }
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    uint64_t native_observers = eval_current_native_observer_mask
        ? eval_current_native_observer_mask() : 0u;
    bool safe = petta_table_safety_scan_nodes(
            &nodes, &node_len, &node_cap, (PettaTableSafetyRelation){0},
            native_observers, reading, &relations,
            &relation_len, &relation_cap, &guarded_dynamic, NULL, false, NULL) &&
        !guarded_dynamic;
    /* Reading all equations of a large function that keeps changing would
     * cost more than knowing that it leaves the program alone. */
    for (size_t index = 0u; safe && index < relation_len; index++)
        safe = !petta_program_function_changes(
                   program, space, relations[index].head) &&
               petta_program_relation_safety_for(program, space,
                   relations[index].head, relations[index].arity, reading) ==
               PETTA_RELATION_SAFETY_STATIC;
    free(nodes);
    free(relations);
    return !safe;
}

bool petta_program_occurrence_may_change_program(
    PettaProgram *program, Space *space, Atom *source,
    const PettaPlanNode *plan, CettaExprIndex before_child) {
    return petta_program_occurrence_unsafe(program, space, source, plan,
        before_child, PETTA_SAFETY_PROGRAM_EFFECTS);
}

bool petta_program_occurrence_is_observable(
    PettaProgram *program, Space *space, Atom *source,
    const PettaPlanNode *plan) {
    return petta_program_occurrence_unsafe(program, space, source, plan, 0u,
                                           PETTA_SAFETY_OBSERVABLE);
}

PettaResolvedCallClass petta_program_classify_resolved_call(
    PettaProgram *program, Space *space, Atom *call) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    if (!program || !space || !call ||
        call->kind != ATOM_EXPR || call->expr.len == 0u)
        return PETTA_RESOLVED_CALL_UNSAFE;
    /* A head no application can apply leaves the application data, as the
     * table-safety scan counts it (petta_head_never_applied). */
    if (petta_head_never_applied(call->expr.elems[0]))
        return PETTA_RESOLVED_CALL_MACHINE_LOCAL;
    if (call->expr.elems[0]->kind != ATOM_SYMBOL)
        return PETTA_RESOLVED_CALL_UNSAFE;
    SymbolId head = atom_symbol_current_id(call->expr.elems[0]);
    bool opaque = false;
    uint64_t native_observers = cetta_binary_total_observer(head, call->expr.len - 1u) &&
        eval_current_native_observer_mask ? eval_current_native_observer_mask() : 0u;
    if (petta_table_safety_primitive(head, call->expr.len - 1u,
                                   native_observers, &opaque))
        return PETTA_RESOLVED_CALL_MACHINE_LOCAL;
    /* A function the engine provides outside the program's equations (a
     * native or an imported Prolog function) is a call the scan cannot
     * read, as a static call of it is (no equation). */
    if (petta_program_head_is_intrinsic(head) ||
        cetta_petta_head_names_extension(head))
        return PETTA_RESOLVED_CALL_UNSAFE;
    if (!space_rules_may_match_known_head(space, head,
            program->admitted_rule_forms))
        return PETTA_RESOLVED_CALL_MACHINE_LOCAL;
    return petta_program_relation_safety(
               program, space, head, call->expr.len - 1u) ==
                   PETTA_RELATION_SAFETY_UNSAFE
        ? PETTA_RESOLVED_CALL_UNSAFE
        : PETTA_RESOLVED_CALL_RELATION;
}

/* The program and every borrowed Space/Atom backing owner are held and
 * quiescent throughout this census. Plans/templates live in their owning
 * arenas; separately allocated indexes and reference-counted catalogs are
 * counted by allocation identity. Weak projection backlinks are not roots. */
static bool petta_program_storage_array(CettaStorageCensus *census, const void *array,
    size_t length, size_t capacity, size_t width) {
    if (length > capacity || (capacity && !array) || !width ||
        capacity > SIZE_MAX / width) {
        cetta_storage_refuse(census, "ProgramArrayShape");
        return false;
    }
    (void)cetta_storage_array(census, array, capacity, width, 0u);
    return !census->incomplete && !census->overflow;
}

static void petta_equation_storage_census(const PettaCandidateSnapshotStorage *storage,
        CettaStorageCensus *census) {
    if (!storage || !cetta_storage_object(census, storage, sizeof(*storage), CETTA_STORAGE_BLOCK))
        return;
    (void)petta_program_storage_array(census, storage->items, storage->len,
        storage->capacity, sizeof(*storage->items));
}

void petta_program_candidate_snapshot_lease_storage_census(
        const PettaCandidateSnapshotLease *lease, CettaStorageCensus *census) {
    if (!lease) return;
    if (lease->storage) {
        if (lease->owned_items || lease->owned_capacity || lease->items != lease->storage->items ||
            lease->len != lease->storage->len) {
            cetta_storage_refuse(census, "ProgramSnapshotShape");
            return;
        }
        petta_equation_storage_census(lease->storage, census);
    } else if (lease->owned_items) {
        if (lease->items != lease->owned_items) {
            cetta_storage_refuse(census, "ProgramSnapshotShape");
            return;
        }
        (void)petta_program_storage_array(census, lease->owned_items,
            lease->len, lease->owned_capacity, sizeof(*lease->owned_items));
    } else if (lease->len) {
        cetta_storage_refuse(census, "UnpinnedProgramSnapshot");
    }
}

void petta_program_equation_projection_storage_census(
        const PettaEquationProjection *projection, CettaStorageCensus *census) {
    if (!projection || !cetta_storage_object(census, projection,
            sizeof(*projection), CETTA_STORAGE_BLOCK)) return;
    if (projection->owned) {
        if (projection->source || projection->entries) {
            cetta_storage_refuse(census, "ProgramProjectionShape"); return;
        }
        (void)petta_program_storage_array(census, projection->owned,
            projection->len, projection->len, sizeof(*projection->owned));
    } else if (projection->source) {
        const PettaCandidateSnapshotStorage *source = projection->source;
        if (!projection->entries && (projection->first > source->len ||
                projection->len > source->len - projection->first)) {
            cetta_storage_refuse(census, "ProgramProjectionShape"); return;
        }
        if (projection->entries) {
            if (!petta_program_storage_array(census, projection->entries,
                    projection->len, projection->entries_capacity, sizeof(*projection->entries))) return;
            for (size_t i = 0u; i < projection->len; i++) {
                if (projection->entries[i].index >= source->len) {
                    cetta_storage_refuse(census, "ProgramProjectionShape"); return;
                }
            }
        }
        petta_equation_storage_census(source, census);
    } else {
        cetta_storage_refuse(census, "ProgramProjectionShape");
    }
}

static void petta_program_catalog_storage(const PettaProgramSpace *entry,
    CettaStorageCensus *census) {
    if (!entry || !cetta_storage_object(census, entry, 0u, CETTA_STORAGE_VISITED)) return;
    if (!petta_program_storage_array(census, entry->equations,
            entry->equation_len, entry->equation_cap, sizeof(*entry->equations)) ||
        !petta_program_storage_array(census, entry->head_buckets,
            entry->head_bucket_len, entry->head_bucket_cap, sizeof(*entry->head_buckets)) ||
        !petta_program_storage_array(census, entry->pending_heads,
            entry->pending_head_len, entry->pending_head_cap, sizeof(*entry->pending_heads)) ||
        !petta_program_storage_array(census, entry->signatures.rows,
            entry->signatures.len, entry->signatures.cap, sizeof(*entry->signatures.rows)) ||
        !petta_program_storage_array(census, entry->snapshots,
            entry->snapshot_len, entry->snapshot_cap, sizeof(*entry->snapshots)) ||
        !petta_program_storage_array(census, entry->type_families,
            entry->type_family_len, entry->type_family_cap, sizeof(*entry->type_families))) return;
    for (size_t i = 0u; i < entry->head_bucket_len; i++) {
        const PettaProgramHeadBucket *bucket = &entry->head_buckets[i];
        if (!petta_program_storage_array(census, bucket->record_indices,
                bucket->len, bucket->cap, sizeof(*bucket->record_indices))) return;
    }
    for (size_t i = 0u; i < entry->snapshot_len; i++) {
        const PettaProgramCandidateSnapshot *snapshot = &entry->snapshots[i];
        const PettaCandidateSnapshotStorage *storage = snapshot->storage;
        if (!storage || snapshot->candidates != storage->items || snapshot->len != storage->len) {
            cetta_storage_refuse(census, "ProgramSnapshotShape"); return;
        }
        petta_equation_storage_census(storage, census);
    }
    for (size_t i = 0u; i < entry->type_family_len; i++) {
        const PettaProgramTypeFamily *family = &entry->type_families[i];
        if (!petta_program_storage_array(census, family->calls,
                family->count, family->count, sizeof(*family->calls)) ||
            !petta_program_storage_array(census, family->arities,
                family->arity_len, family->arity_cap, sizeof(*family->arities))) return;
    }
    if (entry->type_families_current) arena_storage_census(&entry->type_family_storage, census);
    petta_program_revision_view_storage_census(entry->revision_view, census);
}

void petta_program_transaction_catalog_storage(
        const PettaTransactionCatalog *catalog, CettaStorageCensus *census) {
    if (!catalog || !cetta_storage_object(census, catalog, sizeof(*catalog),
                                         CETTA_STORAGE_BLOCK)) return;
    (void)petta_program_storage_array(census, catalog->names.named_heads,
        catalog->names.named_len, catalog->names.named_cap, sizeof(*catalog->names.named_heads));
    petta_program_catalog_storage(&catalog->catalog, census);
}


void petta_program_revision_view_storage_census(
        const PettaProgramRevisionView *view, CettaStorageCensus *census) {
    if (!view || !cetta_storage_object(census, view, sizeof(*view), CETTA_STORAGE_BLOCK)) return;
    if (!petta_program_storage_array(census, view->source_equations,
            view->source_equation_len, view->source_equation_capacity,
            sizeof(*view->source_equations))) return;
    petta_program_catalog_storage(&view->catalog, census);
}

void petta_program_storage_census(const PettaProgram *program, CettaStorageCensus *census) {
    if (!program || !cetta_storage_object(census, program, sizeof(*program), CETTA_STORAGE_BLOCK)) return;
    arena_storage_census(&program->plans, census);
    arena_storage_census(&program->transient_scratch, census);
    arena_storage_census(&program->transient_plan_atoms, census);
    if (!petta_program_storage_array(census, program->interned_plans,
            program->interned_plan_len, program->interned_plan_cap, sizeof(*program->interned_plans)) ||
        !petta_program_storage_array(census, program->equation_template_c0,
            program->equation_template_c0_len, program->equation_template_c0_cap,
            sizeof(*program->equation_template_c0)) ||
        !petta_program_storage_array(census, program->spaces,
            program->space_len, program->space_cap, sizeof(*program->spaces)) ||
        !petta_program_storage_array(census, program->transient_plans,
            program->transient_plan_len, program->transient_plan_cap, sizeof(*program->transient_plans)) ||
        !petta_program_storage_array(census, program->predeclared_heads.refs,
            program->predeclared_heads.len, program->predeclared_heads.cap,
            sizeof(*program->predeclared_heads.refs)) ||
        !petta_program_storage_array(census, program->predeclared_callability.named_heads,
            program->predeclared_callability.named_len, program->predeclared_callability.named_cap,
            sizeof(*program->predeclared_callability.named_heads)) ||
        !petta_program_storage_array(census, program->callability_cache.named_heads,
            program->callability_cache.named_len, program->callability_cache.named_cap,
            sizeof(*program->callability_cache.named_heads))) return;
    for (size_t i = 0u; i < program->space_len; i++)
        petta_program_catalog_storage(&program->spaces[i], census);
    for (size_t i = 0u; i < program->equation_template_c0_len; i++) {
        const PettaEquationTemplateC0 *compiled = program->equation_template_c0[i];
        if (compiled && cetta_storage_object(census, compiled, sizeof(*compiled), CETTA_STORAGE_BLOCK)) {
            cetta_gslt_ground_dense_term_program_storage_v1(&compiled->lhs, census);
            cetta_gslt_ground_dense_term_program_storage_v1(&compiled->rhs, census);
        }
    }
    for (const PettaEquationTemplate *template = program->equation_templates;
         template; template = template->next_owned) {
        if (!cetta_storage_object(census, template, 0u, CETTA_STORAGE_VISITED)) break;
        bindings_frame_schema_storage_census(template->frame_schema, census);
    }
}

/* ── Translator rules expanded where the program is translated ─────────── */

enum {
    /* A rule's answer may call a rule again (out:let* expands one binding
     * per round); each round expands the calls the previous one exposed. */
    PETTA_TRANSLATOR_ROUND_LIMIT = 64u,
    PETTA_TRANSLATOR_EXPANSION_LIMIT = 4096u,
    PETTA_TRANSLATOR_REWRITE_DEPTH = 2048u,
};

void petta_program_set_translator_host(PettaProgram *program,
                                       const PettaTranslatorHost *host) {
    if (!program)
        return;
    program->translator = host ? *host : (PettaTranslatorHost){0};
    const char *trace = getenv("CETTA_PETTA_TRANSLATOR_TRACE");
    program->translator_trace = trace && trace[0] && strcmp(trace, "0") != 0;
    program->translator_trace_code = trace && strcmp(trace, "2") == 0;
}

static bool petta_program_translator_active(const PettaProgram *program) {
    return program && program->translator.is_rule &&
        (!program->translator.any_rule ||
         program->translator.any_rule(program->translator.context));
}

typedef struct {
    PettaProgram *program;
    Space *space;
    /* The heads read so far; NULL reads nothing back. */
    PettaTranslatorReads *reads;
} PettaTranslatorOracleContext;

static void petta_translator_read(PettaTranslatorOracleContext *context,
                                  SymbolId head) {
    PettaTranslatorReads *reads = context->reads;
    if (!reads || head == SYMBOL_ID_NONE)
        return;
    if (reads->len && reads->items[reads->len - 1u] == head)
        return;
    if (!petta_program_reserve((void **)&reads->items, &reads->cap,
                               reads->len + 1u, sizeof(*reads->items))) {
        /* An unrecorded read would leave a dependency untracked. */
        context->reads = NULL;
        reads->len = SIZE_MAX;
        return;
    }
    reads->items[reads->len++] = head;
}

/* The rows a call of the rule meets: the live Space's own selection. */
static bool petta_translator_oracle_rows(void *opaque, Atom *call,
                                         Atom ***rows_out, size_t *len_out) {
    PettaTranslatorOracleContext *context = opaque;
    *rows_out = NULL;
    *len_out = 0u;
    petta_translator_read(context, atom_symbol_current_id(call->expr.elems[0]));
    /* A graded row is outside the ordinary selection read here. */
    if (context->program->graded_equations &&
        space_has_graded_equations(context->space) &&
        space_theory_head_has_graded_equation(
            context->space, atom_symbol_current_id(call->expr.elems[0])))
        return false;
    PettaCandidateSnapshotLease lease = {0};
    if (!petta_rule_snapshot_lease(context->space,
            atom_symbol_current_id(call->expr.elems[0]),
            petta_program_rule_forms(context->program), &lease))
        return false;
    Atom **rows = lease.len ? malloc(sizeof(*rows) * lease.len) : NULL;
    bool ok = !lease.len || rows;
    for (size_t index = 0u; ok && index < lease.len; index++)
        rows[index] = lease.items[index].equation;
    size_t len = lease.len;
    petta_program_candidate_snapshot_lease_release(&lease);
    if (!ok)
        return false;
    *rows_out = rows;
    *len_out = len;
    return true;
}

/* The call's argument demands, as PeTTa reads them for any call: no
 * signature evaluates every argument, one signature holds its Atom
 * parameters and evaluates the others; a guarded parameter or result, or
 * several signatures, decline. */
static bool petta_translator_oracle_arguments(
    void *opaque, Atom *call, PettaTranslatorArgument *modes, size_t arity) {
    PettaTranslatorOracleContext *context = opaque;
    if (call->expr.elems[0]->kind == ATOM_SYMBOL)
        petta_translator_read(context,
                              atom_symbol_current_id(call->expr.elems[0]));
    Arena arena;
    arena_init_detached(&arena);
    PettaTypeCall *calls = NULL;
    uint32_t count = 0u;
    bool hold_body = false;
    bool ok = petta_program_type_calls(NULL, context->space,
        call->expr.elems[0], (CettaExprLen)arity, &arena, &calls, &count,
        &hold_body);
    if (ok && count == 0u) {
        for (size_t index = 0u; index < arity; index++)
            modes[index] = PETTA_TRANSLATOR_ARGUMENT_VALUE;
    } else if (ok && count == 1u && calls[0].arity == arity &&
               !calls[0].guard_result) {
        for (size_t index = 0u; ok && index < arity; index++) {
            PettaTypeArgument argument = petta_type_call_argument(
                &calls[0], (CettaExprIndex)(index + 1u), false);
            if (argument.demand == PETTA_TYPE_RAW)
                modes[index] = PETTA_TRANSLATOR_ARGUMENT_WRITTEN;
            else if (argument.demand == PETTA_TYPE_TRANSLATE)
                modes[index] = PETTA_TRANSLATOR_ARGUMENT_VALUE;
            else
                ok = false;
        }
    } else {
        ok = false;
    }
    free(calls);
    arena_free(&arena);
    return ok;
}

static bool petta_translator_oracle_defines(void *opaque, SymbolId head) {
    PettaTranslatorOracleContext *context = opaque;
    petta_translator_read(context, head);
    return space_rules_may_match_known_head_view(
        context->space, head, petta_program_rule_forms(context->program));
}

typedef struct {
    PettaProgram *program;
    PettaTranslatorOracle oracle;
    uint32_t expansions;
    bool changed;
    bool failed;
} PettaTranslatorRewrite;

bool petta_program_translation_needs_values(PettaProgram *program, Space *space,
                                             Arena *arena, Atom *call) {
    if (!atom_has_vars(call) || !petta_program_translator_active(program))
        return false;
    PettaTranslatorOracleContext context = {.program = program, .space = space};
    PettaTranslatorOracle oracle = {
        .context = &context,
        .rows = petta_translator_oracle_rows,
        .arguments = petta_translator_oracle_arguments,
        .defines = petta_translator_oracle_defines,
    };
    Atom *answer = NULL;
    return petta_translator_expand_call(&oracle, arena, call, &answer) ==
           PETTA_TRANSLATOR_DECLINED_UNDECIDED;
}

static void petta_translator_trace(PettaTranslatorOutcome outcome,
                                   Atom *call) {
    fprintf(stderr, "[petta-translator] %s ",
            petta_translator_outcome_name(outcome));
    atom_print(call->expr.elems[0], stderr);
    fprintf(stderr, "/%u\n", (unsigned)(call->expr.len - 1u));
}

static Atom *petta_translator_rewrite(PettaTranslatorRewrite *rewrite,
                                      Atom *atom, const PettaPlanNode *plan,
                                      uint32_t depth);

/* Rewrite child `index` of `atom` in place of the copy `*children`. */
static void petta_translator_rewrite_child(
    PettaTranslatorRewrite *rewrite, Atom *atom, const PettaPlanNode *plan,
    CettaExprIndex index, Atom ***children, uint32_t depth) {
    if (rewrite->failed)
        return;
    Atom *child = atom->expr.elems[index];
    Atom *next = petta_translator_rewrite(
        rewrite, child, petta_plan_child(plan, index), depth + 1u);
    if (next == child)
        return;
    if (!*children) {
        *children = malloc(sizeof(**children) * atom->expr.len);
        if (!*children) {
            rewrite->failed = true;
            return;
        }
        memcpy(*children, atom->expr.elems,
               sizeof(**children) * atom->expr.len);
    }
    (*children)[index] = next;
}

static Atom *petta_translator_rebuild(PettaTranslatorRewrite *rewrite,
                                      Atom *atom, Atom **children) {
    if (!children)
        return atom;
    Atom *rebuilt = rewrite->failed ? NULL : atom_expr_rebuild(
        &rewrite->program->plans, atom, children, atom->expr.len);
    free(children);
    if (!rebuilt) {
        rewrite->failed = true;
        return atom;
    }
    return rebuilt;
}

/* A list of pairs (a case's arms, a let*'s bindings) whose second part is
 * code and whose first is a pattern. */
static Atom *petta_translator_rewrite_pairs(
    PettaTranslatorRewrite *rewrite, Atom *list, const PettaPlanNode *plan,
    uint32_t depth) {
    if (!list || !plan || list->kind != ATOM_EXPR ||
        plan->child_count != list->expr.len)
        return list;
    Atom **items = NULL;
    for (CettaExprIndex index = 0u; index < list->expr.len; index++) {
        Atom *pair = list->expr.elems[index];
        const PettaPlanNode *pair_plan = petta_plan_child(plan, index);
        if (!pair || pair->kind != ATOM_EXPR || pair->expr.len != 2u ||
            !pair_plan || pair_plan->child_count != 2u)
            continue;
        Atom **parts = NULL;
        petta_translator_rewrite_child(rewrite, pair, pair_plan, 1u, &parts,
                                       depth + 1u);
        Atom *next = petta_translator_rebuild(rewrite, pair, parts);
        if (next == pair || rewrite->failed)
            continue;
        if (!items) {
            items = malloc(sizeof(*items) * list->expr.len);
            if (!items) {
                rewrite->failed = true;
                break;
            }
            memcpy(items, list->expr.elems, sizeof(*items) * list->expr.len);
        }
        items[index] = next;
    }
    return petta_translator_rebuild(rewrite, list, items);
}

/* Whether the program gives `head` equations of its own, which make it a
 * function call, whatever the engine provides by that name. */
static bool petta_translator_defined(PettaTranslatorRewrite *rewrite,
                                     SymbolId head) {
    PettaTranslatorOracleContext *context = rewrite->oracle.context;
    return space_rules_may_match_known_head_view(
        context->space, head, petta_program_rule_forms(context->program));
}

enum { PETTA_TRANSLATOR_DEMAND_ARITY = 64u };

/* `atom` stands where PeTTa evaluates code.  A call of a translator rule
 * there is a site; the walk then descends only into the positions PeTTa
 * evaluates as code: a held argument, a pattern, a quotation and whatever a
 * form of unknown demand receives stay as they are written. */
static Atom *petta_translator_rewrite(PettaTranslatorRewrite *rewrite,
                                      Atom *atom, const PettaPlanNode *plan,
                                      uint32_t depth) {
    if (rewrite->failed || !atom || !plan || atom->kind != ATOM_EXPR ||
        atom->expr.len == 0u || plan->role == PETTA_PLAN_VALUE ||
        plan->child_count != atom->expr.len ||
        depth > PETTA_TRANSLATOR_REWRITE_DEPTH ||
        atom->expr.elems[0]->kind != ATOM_SYMBOL)
        return atom;
    CettaExprLen len = atom->expr.len;
    PettaProgram *program = rewrite->program;
    SymbolId id = atom_symbol_current_id(atom->expr.elems[0]);
    /* Whether the head is a rule, a form, defined, or held, all decide what
     * the walk reads here: a change to any of them may change it. */
    petta_translator_read(rewrite->oracle.context, id);
    if (plan->role == PETTA_PLAN_STATIC_CALL &&
        rewrite->expansions < PETTA_TRANSLATOR_EXPANSION_LIMIT &&
        program->translator.is_rule(program->translator.context, id)) {
        Atom *generated = NULL;
        PettaTranslatorOutcome outcome = petta_translator_expand_call(
            &rewrite->oracle, &program->plans, atom, &generated);
        if (program->translator_trace)
            petta_translator_trace(outcome, atom);
        if (outcome == PETTA_TRANSLATOR_EXPANDED) {
            rewrite->expansions++;
            rewrite->changed = true;
            return generated;
        }
        if (outcome == PETTA_TRANSLATOR_CAPACITY) {
            rewrite->failed = true;
            return atom;
        }
    }
    Atom **children = NULL;
    if (plan->role == PETTA_PLAN_DATA) {
        /* An expression whose head names nothing callable is data, and
         * PeTTa evaluates the calls written inside it. */
        for (CettaExprIndex index = 1u; index < len; index++)
            petta_translator_rewrite_child(rewrite, atom, plan, index,
                                           &children, depth);
        return petta_translator_rebuild(rewrite, atom, children);
    }
    if (plan->role != PETTA_PLAN_STATIC_CALL)
        return atom;
    PeTTaForm form = petta_semantics_form(id);
    if (form == PETTA_FORM_VALUE_LET)
        form = PETTA_FORM_LET;
    bool special =
        form == PETTA_FORM_IF || form == PETTA_FORM_LET ||
        form == PETTA_FORM_CATCH || form == PETTA_FORM_PROGN ||
        form == PETTA_FORM_PROG1 || form == PETTA_FORM_TEST ||
        id == g_builtin_syms.let_star || id == g_builtin_syms.case_text ||
        id == g_builtin_syms.collapse || id == g_builtin_syms.once ||
        id == g_builtin_syms.superpose || id == g_builtin_syms.quote;
    if (special) {
        if (id == g_builtin_syms.quote || petta_translator_defined(rewrite, id))
            return atom;
        if (form == PETTA_FORM_IF && (len == 3u || len == 4u)) {
            for (CettaExprIndex index = 1u; index < len; index++)
                petta_translator_rewrite_child(rewrite, atom, plan, index,
                                               &children, depth);
        } else if (form == PETTA_FORM_LET && len == 4u) {
            petta_translator_rewrite_child(rewrite, atom, plan, 2u,
                                           &children, depth);
            petta_translator_rewrite_child(rewrite, atom, plan, 3u,
                                           &children, depth);
        } else if ((id == g_builtin_syms.let_star ||
                    id == g_builtin_syms.case_text) && len == 3u) {
            CettaExprIndex code = id == g_builtin_syms.let_star ? 2u : 1u;
            CettaExprIndex pairs = id == g_builtin_syms.let_star ? 1u : 2u;
            petta_translator_rewrite_child(rewrite, atom, plan, code,
                                           &children, depth);
            Atom *list = atom->expr.elems[pairs];
            Atom *next = petta_translator_rewrite_pairs(
                rewrite, list, petta_plan_child(plan, pairs), depth + 1u);
            if (next != list && !rewrite->failed) {
                if (!children) {
                    children = malloc(sizeof(*children) * len);
                    if (!children) {
                        rewrite->failed = true;
                        return atom;
                    }
                    memcpy(children, atom->expr.elems,
                           sizeof(*children) * len);
                }
                children[pairs] = next;
            }
        } else if ((form == PETTA_FORM_CATCH || id == g_builtin_syms.collapse ||
                    id == g_builtin_syms.once) && len == 2u) {
            petta_translator_rewrite_child(rewrite, atom, plan, 1u,
                                           &children, depth);
        } else if (form == PETTA_FORM_PROGN || form == PETTA_FORM_PROG1 ||
                   (form == PETTA_FORM_TEST && len == 3u)) {
            for (CettaExprIndex index = 1u; index < len; index++)
                petta_translator_rewrite_child(rewrite, atom, plan, index,
                                               &children, depth);
        } else if (id == g_builtin_syms.superpose && len == 2u &&
                   atom->expr.elems[1]->kind == ATOM_EXPR) {
            /* Each written branch is code. */
            Atom *branches = atom->expr.elems[1];
            const PettaPlanNode *branch_plan = petta_plan_child(plan, 1u);
            if (branch_plan && branch_plan->child_count == branches->expr.len) {
                Atom **items = NULL;
                for (CettaExprIndex index = 0u;
                     index < branches->expr.len; index++)
                    petta_translator_rewrite_child(rewrite, branches,
                        branch_plan, index, &items, depth + 1u);
                Atom *next = petta_translator_rebuild(rewrite, branches, items);
                if (next != branches && !rewrite->failed) {
                    children = malloc(sizeof(*children) * len);
                    if (!children) {
                        rewrite->failed = true;
                        return atom;
                    }
                    memcpy(children, atom->expr.elems,
                           sizeof(*children) * len);
                    children[1] = next;
                }
            }
        }
        return petta_translator_rebuild(rewrite, atom, children);
    }
    const PettaBuiltinSpec *spec = petta_builtin_spec_find(
        symbol_bytes(g_symbols, id), (uint16_t)(len - 1u));
    if (spec && !petta_translator_defined(rewrite, id)) {
        if (spec->eager) {
            for (CettaExprIndex index = 1u; index < len; index++)
                petta_translator_rewrite_child(rewrite, atom, plan, index,
                                               &children, depth);
        }
        return petta_translator_rebuild(rewrite, atom, children);
    }
    /* A function the program defines evaluates every argument without a
     * signature and its non-Atom ones under one; under several, or for a
     * name the engine provides with a demand of its own, nothing is read. */
    PettaTranslatorArgument modes[PETTA_TRANSLATOR_DEMAND_ARITY];
    if (len - 1u > PETTA_TRANSLATOR_DEMAND_ARITY ||
        !petta_translator_defined(rewrite, id) ||
        !petta_translator_oracle_arguments(rewrite->oracle.context, atom,
                                           modes, len - 1u))
        return atom;
    for (CettaExprIndex index = 1u; index < len; index++) {
        if (modes[index - 1u] == PETTA_TRANSLATOR_ARGUMENT_VALUE)
            petta_translator_rewrite_child(rewrite, atom, plan, index,
                                           &children, depth);
    }
    return petta_translator_rebuild(rewrite, atom, children);
}

static bool petta_translator_mentions(const PettaProgram *program,
                                      Atom *atom, SymbolId head);

/* Whether the right side of `equation` is code: a function whose result is
 * Atom answers its body as it is written. */
static bool petta_translator_body_evaluated(
    PettaTranslatorOracleContext *context, Atom *equation) {
    Space *space = context->space;
    Atom *lhs = equation->expr.elems[1];
    Atom *rhs = equation->expr.elems[2];
    if (!lhs || lhs->kind != ATOM_EXPR || lhs->expr.len == 0u ||
        lhs->expr.elems[0]->kind != ATOM_SYMBOL || !rhs ||
        rhs->kind != ATOM_EXPR ||
        (rhs->expr.len > 0u &&
         atom_is_symbol_id(rhs->expr.elems[0], g_builtin_syms.function)))
        return false;
    petta_translator_read(context, atom_symbol_current_id(lhs->expr.elems[0]));
    Arena arena;
    arena_init_detached(&arena);
    PettaTypeCall *calls = NULL;
    uint32_t count = 0u;
    bool hold_body = false;
    bool ok = petta_program_type_calls(NULL, space, lhs->expr.elems[0],
        lhs->expr.len - 1u, &arena, &calls, &count, &hold_body);
    for (uint32_t index = 0u; ok && index < count; index++)
        ok = !calls[index].hold_result;
    free(calls);
    arena_free(&arena);
    return ok && !hold_body;
}

/* `root` (an equation, or a directive) with its rule calls expanded round by
 * round, each round planned afresh; NULL when no call expands. */
static Atom *petta_program_translator_expand(
    PettaProgram *program, Space *space, Atom *root,
    const PettaPlanNode *plan, bool equation,
    const PettaPlanNode **plan_out, PettaTranslatorReads *reads) {
    if (plan_out)
        *plan_out = NULL;
    if (!petta_program_translator_active(program) || !space || !root ||
        root->kind != ATOM_EXPR || (equation && root->expr.len != 3u))
        return NULL;
    PettaTranslatorOracleContext context = {
        .program = program,
        .space = space,
        .reads = reads,
    };
    /* Code that names no rule has nothing to expand. */
    if (!petta_translator_mentions(program,
                                   equation ? root->expr.elems[2] : root,
                                   SYMBOL_ID_NONE) ||
        (equation && !petta_translator_body_evaluated(&context, root)))
        return NULL;
    PettaTranslatorRewrite rewrite = {
        .program = program,
        .oracle = {
            .context = &context,
            .rows = petta_translator_oracle_rows,
            .arguments = petta_translator_oracle_arguments,
            .defines = petta_translator_oracle_defines,
        },
    };
    Atom *current = root;
    const PettaPlanNode *current_plan = plan ? plan
        : equation
            ? petta_program_plan_equation(
                program, root, SYMBOL_ID_NONE, NULL, 0u)
            : petta_program_plan_current(program, root);
    bool expanded = false;
    for (uint32_t round = 0u;
         current_plan && round < PETTA_TRANSLATOR_ROUND_LIMIT; round++) {
        rewrite.changed = false;
        Atom *next = NULL;
        if (equation) {
            Atom *rhs = current->expr.elems[2];
            Atom *rewritten = petta_translator_rewrite(
                &rewrite, rhs, petta_plan_child(current_plan, 2u), 0u);
            if (!rewrite.changed || rewrite.failed)
                break;
            Atom *parts[3] = {
                current->expr.elems[0], current->expr.elems[1], rewritten,
            };
            next = atom_expr(&program->plans, parts, 3u);
        } else {
            next = petta_translator_rewrite(&rewrite, current, current_plan,
                                            0u);
            if (!rewrite.changed || rewrite.failed)
                break;
        }
        const PettaPlanNode *next_plan = !next ? NULL : equation
            ? petta_program_plan_equation(
                program, next, SYMBOL_ID_NONE, NULL, 0u)
            : petta_program_plan_current(program, next);
        if (!next_plan)
            break;
        current = next;
        current_plan = next_plan;
        expanded = true;
    }
    if (!expanded)
        return NULL;
    if (program->translator_trace_code) {
        fputs("[petta-translator] code ", stderr);
        atom_print(current, stderr);
        fputc('\n', stderr);
    }
    if (plan_out)
        *plan_out = current_plan;
    return current;
}

Atom *petta_program_expand_translator_directive(
    PettaProgram *program, Space *space, Atom *atom,
    const PettaPlanNode *plan, const PettaPlanNode **plan_out) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    return petta_program_translator_expand(program, space, atom, plan, false,
                                           plan_out, NULL);
}

static int petta_translator_symbol_compare(const void *left,
                                           const void *right) {
    SymbolId a = *(const SymbolId *)left;
    SymbolId b = *(const SymbolId *)right;
    return a < b ? -1 : a > b;
}

static bool petta_program_translator_read_bit(const PettaProgram *program,
                                              SymbolId head) {
    size_t word = (size_t)head / 64u;
    return word < program->translator_read_words &&
           (program->translator_read_bits[word] >> (head % 64u)) & 1u;
}

/* Keep the sorted heads an expansion read with its record, and note each in
 * the program's filter.  Takes and frees reads->items. */
static bool petta_program_translator_keep_reads(
    PettaProgram *program, PettaTranslatorReads *reads,
    const SymbolId **items_out, uint32_t *len_out) {
    *items_out = NULL;
    *len_out = 0u;
    if (reads->len == SIZE_MAX) {
        free(reads->items);
        return false;
    }
    if (reads->len == 0u) {
        free(reads->items);
        return true;
    }
    qsort(reads->items, reads->len, sizeof(*reads->items),
          petta_translator_symbol_compare);
    size_t unique = 0u;
    for (size_t index = 0u; index < reads->len; index++) {
        if (!unique || reads->items[unique - 1u] != reads->items[index])
            reads->items[unique++] = reads->items[index];
    }
    SymbolId *kept = unique <= UINT32_MAX
        ? arena_alloc(&program->plans, sizeof(*kept) * unique) : NULL;
    size_t words = (size_t)reads->items[unique - 1u] / 64u + 1u;
    if (!kept ||
        (words > program->translator_read_words &&
         !petta_program_reserve((void **)&program->translator_read_bits,
                                &program->translator_read_words, words,
                                sizeof(*program->translator_read_bits)))) {
        free(reads->items);
        return false;
    }
    memcpy(kept, reads->items, sizeof(*kept) * unique);
    free(reads->items);
    reads->items = NULL;
    for (size_t index = 0u; index < unique; index++)
        program->translator_read_bits[kept[index] / 64u] |=
            UINT64_C(1) << (kept[index] % 64u);
    *items_out = kept;
    *len_out = (uint32_t)unique;
    return true;
}

static bool petta_translator_reads_contain(const PettaProgramEquation *record,
                                           SymbolId head) {
    size_t low = 0u, high = record->translator_read_len;
    while (low < high) {
        size_t middle = low + (high - low) / 2u;
        if (record->translator_reads[middle] < head)
            low = middle + 1u;
        else
            high = middle;
    }
    return low < record->translator_read_len &&
           record->translator_reads[low] == head;
}

/* Whether `atom` names `head` (any rule, for SYMBOL_ID_NONE). */
static bool petta_translator_mentions(const PettaProgram *program,
                                      Atom *atom, SymbolId head) {
    Atom **stack = NULL;
    size_t len = 0u, cap = 0u;
    bool found = false;
    if (!petta_program_reserve((void **)&stack, &cap, 1u, sizeof(*stack)))
        return true;
    stack[len++] = atom;
    while (len && !found) {
        Atom *item = stack[--len];
        if (!item)
            continue;
        if (item->kind == ATOM_SYMBOL) {
            SymbolId id = atom_symbol_current_id(item);
            found = head != SYMBOL_ID_NONE ? id == head
                : program->translator.is_rule(program->translator.context, id);
            continue;
        }
        if (item->kind != ATOM_EXPR)
            continue;
        if (!petta_program_reserve((void **)&stack, &cap,
                                   len + item->expr.len, sizeof(*stack))) {
            found = true;
            break;
        }
        for (CettaExprIndex index = 0u; index < item->expr.len; index++)
            stack[len++] = item->expr.elems[index];
    }
    free(stack);
    return found;
}

/* Install `execution` (with `plan`) as the syntax a record executes, as
 * note_add derives it. */
static bool petta_program_record_install_execution(
    PettaProgram *program, PettaProgramEquation *record, Atom *execution,
    const PettaPlanNode *plan, Atom *expanded) {
    Atom *lhs = execution->expr.elems[1];
    Atom *rhs = execution->expr.elems[2];
    uint32_t static_variable_count = 0u;
    bool open_template_admitted = false;
    const PettaEquationTemplate *equation_template = NULL;
    PettaEquationTemplateC0 *equation_template_c0 =
        petta_program_compile_equation_template_c0(
            program, lhs, rhs, record->head, &static_variable_count,
            &open_template_admitted, &equation_template);
    if (equation_template && plan) {
        plan = petta_plan_rebind_frame_syntax(
            program, equation_template->equation, plan);
        if (!plan || !petta_plan_assign_equation_variable_slots(
                equation_template->equation, plan, equation_template))
            return false;
    }
    if (open_template_admitted &&
        !petta_plan_mark_open_template_admitted(petta_plan_child(plan, 2u)))
        return false;
    record->planning_syntax =
        equation_template ? equation_template->equation : execution;
    record->execution_equation = expanded;
    record->plan = plan;
    record->equation_template_c0 = equation_template_c0;
    record->equation_template = equation_template;
    record->static_variable_count = static_variable_count;
    record->rhs_binds_variables = petta_program_rhs_binds_variables(lhs, rhs);
    return true;
}

/* Expand again every equation of the space whose expansion read `head`, and
 * every one that calls `head` while it is a rule (SYMBOL_ID_NONE: every
 * rule).  An expansion that comes out the same keeps its record, so the
 * catalog changes only where an answer can.  Existing leases keep the plans
 * they captured; new selections see the replacement. */
static bool petta_program_translator_refresh_space(
    PettaProgram *program, PettaProgramSpace *entry, SymbolId head) {
    if (!entry || !petta_program_space_is_live(entry))
        return true;
    Space *space = (Space *)entry->space;
    bool rule = head != SYMBOL_ID_NONE &&
        program->translator.is_rule(program->translator.context, head);
    bool changed = false;
    bool ok = true;
    for (size_t index = 0u; ok && index < entry->equation_len; index++) {
        PettaProgramEquation *record = &entry->equations[index];
        Atom *authored = record->equation;
        if (!authored || authored->kind != ATOM_EXPR ||
            authored->expr.len != 3u ||
            !atom_is_symbol_id(authored->expr.elems[0], g_builtin_syms.equals))
            continue;
        bool read = head != SYMBOL_ID_NONE
            ? petta_translator_reads_contain(record, head)
            : record->translator_read_len != 0u;
        if (!read &&
            !((rule || head == SYMBOL_ID_NONE) &&
              petta_translator_mentions(program, authored->expr.elems[2],
                                        head)))
            continue;
        const PettaPlanNode *authored_plan =
            petta_program_plan_equation(
                program, authored, SYMBOL_ID_NONE, NULL, 0u);
        if (!authored_plan) {
            ok = false;
            break;
        }
        const PettaPlanNode *expanded_plan = NULL;
        PettaTranslatorReads reads = {0};
        Atom *expanded = petta_program_translator_expand(
            program, space, authored, authored_plan, true, &expanded_plan,
            &reads);
        const SymbolId *kept = NULL;
        uint32_t kept_len = 0u;
        if (!petta_program_translator_keep_reads(program, &reads, &kept,
                                                 &kept_len)) {
            ok = false;
            break;
        }
        record->translator_reads = kept;
        record->translator_read_len = kept_len;
        /* The same code as before: nothing an answer reads has changed. */
        if (expanded ? record->execution_equation &&
                           atom_alpha_eq(expanded, record->execution_equation)
                     : !record->execution_equation)
            continue;
        ok = petta_program_record_install_execution(
            program, record, expanded ? expanded : authored,
            expanded ? expanded_plan : authored_plan, expanded);
        if (ok) record->plan_program_epoch = 0u;
        changed = changed || ok;
    }
    if (changed) {
        petta_program_space_commit_catalog_mutation(entry);
        if (program->translator.answers_changed)
            program->translator.answers_changed(program->translator.context);
    }
    return ok;
}

bool petta_program_translator_rules_changed(PettaProgram *program,
                                            SymbolId head) {
    /* One change of the rules at a time; each space is read under its own
     * guard, taken before the program's section. */
    CETTA_SCOPED_SHARED_TRANSITION(program_translator_rules);
    if (!program || !program->translator.is_rule)
        return true;
    /* The expansions read every space of the program, held as one.  A space
     * registered from here on is planned with the change. */
    __attribute__((cleanup(cetta_guard_section_close)))
    CettaGuardSection program_spaces = {0};
    if (CETTA_COORDINATION_ACTIVE()) {
        Space **spaces = NULL;
        size_t count = 0u;
        {
            PETTA_PROGRAM_SECTION(program);
            if (!petta_program_private_spaces(program, &spaces, &count))
                return false;
        }
        CettaGuardMode *modes = calloc(count ? count : 1u, sizeof(*modes));
        if (!modes) {
            free(spaces);
            return false;
        }
        for (size_t index = 0u; index < count; index++)
            modes[index] = space_observation_mode(spaces[index]);
        space_guard_section_enter_spaces(&program_spaces,
                                         (const Space *const *)spaces, modes, count);
        free(modes);
        free(spaces);
    }
    PETTA_PROGRAM_SECTION(program);
    bool ok = true;
    for (size_t index = 0u; ok; index++) {
        const Space *space = NULL;
        {
            PETTA_PROGRAM_SECTION(program);
            if (index < program->space_len)
                space = program->spaces[index].space;
        }
        if (!space)
            break;
        CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
        PETTA_PROGRAM_SECTION(program);
        ok = petta_program_translator_refresh_space(
            program, petta_program_find_space(program, space), head);
    }
    return ok;
}

/* An equation or declaration of a rule changed what the rule answers. */
static void petta_program_translator_observe(PettaProgram *program,
                                             Space *space, Atom *atom) {
    if (!petta_program_translator_active(program) || !atom)
        return;
    SymbolId head = SYMBOL_ID_NONE;
    Atom *subject = NULL;
    if (petta_program_type_declaration_view(atom, &subject, NULL)) {
        head = atom_symbol_current_id(subject);
    } else if (!petta_program_equation_view(program, atom, NULL, NULL,
                                            &head)) {
        return;
    }
    if (head == SYMBOL_ID_NONE ||
        (!petta_program_translator_read_bit(program, head) &&
         !program->translator.is_rule(program->translator.context, head)))
        return;
    (void)petta_program_translator_refresh_space(
        program, petta_program_find_space(program, space), head);
}

static bool petta_program_term_free_of(
    PettaProgram *program, Space *space, Atom *term,
    PettaSafetyReading reading, bool guarded) {
    CETTA_SCOPED_SPACE_DEFINITIONS(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    if (!program || !space || !term)
        return false;
    Arena plans;
    arena_init(&plans);
    arena_set_runtime_kind(&plans, CETTA_ARENA_RUNTIME_KIND_SCRATCH);
    arena_set_hashcons(&plans, NULL);
    const PettaPlanNode *plan =
        petta_program_plan_current_in(program, &plans, term);
    bool safe = plan != NULL;
    if (safe && plan->contains_call) {
        uint64_t native_observers = eval_current_native_observer_mask
            ? eval_current_native_observer_mask() : 0u;
        PettaTableSafetyNode *nodes = NULL;
        size_t node_len = 0u, node_cap = 0u;
        PettaTableSafetyRelation *relations = NULL;
        size_t relation_len = 0u, relation_cap = 0u;
        bool guarded_dynamic = false;
        /* No relation of the program stands for the term, so no guard was
         * asked about it: an application whose head is decided at run time
         * there is refused here.  A relation the term calls runs its own
         * equations' plans, under the guard. */
        safe = petta_table_safety_push_node(
                   &nodes, &node_len, &node_cap, term, plan) &&
            petta_table_safety_scan_nodes(
                &nodes, &node_len, &node_cap, (PettaTableSafetyRelation){0},
                native_observers, reading, &relations, &relation_len,
                &relation_cap, &guarded_dynamic, NULL,
                petta_table_safety_trace_enabled(), NULL) &&
            !guarded_dynamic;
        for (size_t index = 0u; safe && index < relation_len; index++) {
            PettaRelationSafety safety = petta_program_relation_safety_for(
                program, space, relations[index].head, relations[index].arity,
                reading);
            safe = safety == PETTA_RELATION_SAFETY_STATIC ||
                (guarded && safety != PETTA_RELATION_SAFETY_UNSAFE);
        }
        free(nodes);
        free(relations);
    }
    arena_free(&plans);
    return safe;
}

bool petta_program_unplanned_term_effect_free(
    PettaProgram *program, Space *space, Atom *term) {
    return petta_program_term_free_of(program, space, term,
                                      PETTA_SAFETY_EFFECTS, true);
}

bool petta_program_term_changes_nothing(
    PettaProgram *program, Space *space, Atom *term) {
    return petta_program_term_free_of(program, space, term,
                                      PETTA_SAFETY_CHANGES, false);
}
