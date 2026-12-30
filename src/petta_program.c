#include "petta_program.h"
#include "answer_projection.h"
#include "equation_presentation.h"
#include "foreign_provider.h"

#include "eval.h"
#include "grounded.h"
#include "library_binary.h"
#include "generated/cetta_execution_contracts.generated.h"
#include "petta_semantics.h"
#include "shared_transition.h"
#include "stats.h"
#include "symbol.h"
#include "term_canon.h"
#include "term_equality.h"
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
    size_t len;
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
    size_t first, len;
};

static PettaCandidateSnapshotStorage *petta_equation_storage_take(
        PettaEquationCandidate *items, size_t len) {
    PettaCandidateSnapshotStorage *storage = cetta_malloc(sizeof(*storage));
    atomic_init(&storage->references, 1u);
    pthread_mutex_init(&storage->lock, NULL);
    storage->items = items;
    storage->len = len;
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
        size_t first, size_t len) {
    if (!catalog || !len || !catalog->storage ||
        len > SIZE_MAX / sizeof(PettaEquationCandidate) ||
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
    size_t records = projection->source ? projection->source->len : projection->len;
    size_t entries = projection->entries ? projection->len : 0u;
    pthread_mutex_unlock(lock);
    if (records > (SIZE_MAX - sizeof(*projection)) / sizeof(PettaEquationCandidate))
        return SIZE_MAX;
    size_t bytes = sizeof(*projection) + records * sizeof(PettaEquationCandidate);
    if (entries > (SIZE_MAX - bytes) / sizeof(PettaEquationSelectionEntry))
        return SIZE_MAX;
    return bytes + entries * sizeof(PettaEquationSelectionEntry);
}

typedef struct {
    Atom *equation;
    uint64_t source_root;
    const PettaRuleTranslation *translation;
    const PettaPlanNode *plan;
    /* The program clock (space_global_program_epoch) `plan` was decided or
     * last revalidated under; zero: not yet. */
    uint64_t plan_program_epoch;
    const PettaEquationTemplateC0 *equation_template_c0;
    const PettaEquationTemplate *equation_template;
    uint32_t static_variable_count;
    SymbolId head;
    bool rhs_binds_variables;
    /* A synchronized occurrence has a permanent identity before its first
     * live candidate lease. Authored plans retain their original scope. */
    bool prepare_on_entry;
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
     * `inner_clock`, when the program had `inner_callable` callable names in
     * its reading `inner_reading` of them. */
    size_t noted;
    SymbolId *inner;
    CettaU64Index inner_seen;
    size_t inner_len, inner_cap, inner_data;
    uint64_t inner_clock, inner_reading;
    size_t inner_callable;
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
    CettaExprLen arity;
    uint32_t next;
} PettaSourceSignature;

typedef struct {
    const Space *space;
    uint64_t instance_id;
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
    SymbolId *pending_heads;
    size_t pending_head_len;
    size_t pending_head_cap;
    /* A document registers all its input arities before its first directive.
     * Each head indexes a list of distinct widths, independent of the live
     * equation catalog. An entry grants no authority to run an equation. */
    CettaGsltU32IndexV1 signature_heads;
    PettaSourceSignature *signatures;
    size_t signature_len, signature_cap;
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

typedef struct {
    SymbolId *named_heads;
    size_t named_len;
    size_t named_cap;
    bool admits_any_head;
} PettaCallabilityDomain;

/* What the callability cache read of one space: its equation projection,
 * the prefix it scanned, and how many rule atoms (space_rule_occurrences64). */
typedef struct {
    SpaceEquationToken equations;
    uint64_t equational_revision;
    SpaceReadToken read;
    CettaCount scanned_atoms;
    /* Or the names came from the program's records of the space, as they
     * stood at this generation (petta_program_names_by_records). */
    bool by_records;
    uint64_t records;
} PettaCallabilityScan;

/* What the safety proof of a relation counts as unsafe. */
typedef enum {
    PETTA_SAFETY_EFFECTS = 0,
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
    _Atomic uint64_t lifetime_references;
    _Atomic bool closed;
    /* The program's caches are shared by every branch of a library context:
     * inside a concurrent scope each operation on them holds this leaf lock
     * (re-entered by the program's own nested calls).  An operation about a
     * space first takes that space's guard to read it, then this lock. */
    CettaLeafRwLock concurrent;
    unsigned admitted_rule_forms;
    PettaTranslatorHost translator;
    CettaEquationOrder equation_order;
    /* Up to how many parts a constant is planned part by part. */
    uint32_t whole_constant_parts;
    /* Plans follow the program they run in: at entry each is revalidated
     * when the program clock has moved since it was decided. */
    bool revalidate_plans;
    _Atomic uint64_t settled_epoch;
    bool prepare_on_entry;
    /* The names a let binds are variables of their own. */
    bool scoped_lets;
    Arena plans;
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
    uint64_t predeclared_generation;
    /* Callability is program knowledge: the heads of the equation
       occurrences of the program's spaces and the predeclared heads.  It is
       read once per change of those, not once per planned expression; an
       append adds the heads of the appended atoms. */
    PettaCallabilityDomain callability_cache;
    /* How often these names have been read anew; in between they only grow. */
    uint64_t callability_readings;
    PettaCallabilityScan *callability_cache_tokens;
    size_t callability_cache_token_len;
    size_t callability_cache_token_cap;
    uint64_t callability_cache_predeclared_generation;
    /* The session's imported modules when the cache was read: they decide
       which engine names the session offers. */
    uint64_t callability_cache_modules;
    bool callability_cache_valid;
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
    unsigned admitted_rule_forms;
    _Atomic uint32_t references;
    /* The full token proves that construction observed one coherent source
       state; reuse is keyed by the strictly smaller equation projection. */
    SpaceReadToken source;
    SpaceEquationToken source_equation_token;
    uint64_t catalog_generation;
    PettaProgramSpace catalog;
    Atom **source_equations;
    size_t source_equation_len;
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
    PettaEquationCandidate *candidates, size_t candidate_count, bool via_alias) {
    if (!space || !source.space || head == SYMBOL_ID_NONE ||
        candidate_count > SIZE_MAX / sizeof(*candidates)) {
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
        .storage = petta_equation_storage_take(candidates, candidate_count),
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
    Atom *atom, unsigned admitted_forms, Atom **lhs, Atom **rhs, SymbolId *head) {
    if (lhs)
        *lhs = NULL;
    if (rhs)
        *rhs = NULL;
    if (head)
        *head = SYMBOL_ID_NONE;
    CettaRuleDescriptor rule;
    if (!cetta_rule_view(atom, admitted_forms, &rule)) {
        return false;
    }
    Atom *left = atom->expr.elems[1];
    if (!left || left->kind != ATOM_EXPR ||
        left->expr.len == 0u) {
        return false;
    }
    if (lhs)
        *lhs = left;
    if (rhs)
        *rhs = atom->expr.elems[2];
    if (head && left->expr.elems[0]->kind == ATOM_SYMBOL)
        *head = left->expr.elems[0]->sym_id;
    return true;
}

static bool petta_equation_view(
    Atom *atom, Atom **lhs, Atom **rhs, SymbolId *head) {
    return petta_rule_syntax_view(atom, CETTA_RULE_SYNTAX_ORDINARY, lhs, rhs, head);
}

static unsigned petta_program_rule_forms(const PettaProgram *program) {
    return program ? program->admitted_rule_forms : CETTA_RULE_SYNTAX_ORDINARY;
}

static bool petta_program_equation_view(const PettaProgram *program,
    Atom *atom, Atom **lhs, Atom **rhs, SymbolId *head) {
    return petta_rule_syntax_view(atom, petta_program_rule_forms(program), lhs, rhs, head);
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
            CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_DIRECTIONAL,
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
    return petta_equation_view(
        atom, NULL, NULL, NULL);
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
    SpaceTheoryAtomKind kind = space_theory_classify_head_arity(
        tu_head_sym(universe, id), tu_arity(universe, id));
    return space_theory_atom_kind_is_definition(kind) ||
           kind == SPACE_THEORY_ATOM_TYPE_ASSIGNMENT;
}

bool petta_program_atom_affects_metadata(Atom *atom) {
    return petta_rule_syntax_view(atom,
               CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_DIRECTIONAL,
               NULL, NULL, NULL) ||
           petta_program_type_declaration_view(atom, NULL, NULL);
}

static PettaProgramSpace *petta_program_find_space(
    PettaProgram *program, const Space *space);
static PettaProgramSpace *petta_program_ensure_space(
    PettaProgram *program, Space *space);
static bool petta_program_space_pending(
        const PettaProgramSpace *entry, SymbolId head);
static bool petta_program_space_declare_pending(
        PettaProgramSpace *entry, SymbolId head);

static bool petta_program_register_signature(
        PettaProgramSpace *entry, SymbolId head, CettaExprLen arity) {
    uint32_t first;
    bool found = cetta_gslt_u32_index_find_v1(&entry->signature_heads, head, &first);
    if (found) {
        for (uint32_t i = first; i != UINT32_MAX; i = entry->signatures[i].next)
            if (entry->signatures[i].arity == arity)
                return true;
    }
    if (entry->signature_len >= UINT32_MAX || !petta_program_reserve(
            (void **)&entry->signatures, &entry->signature_cap,
            entry->signature_len + 1u, sizeof(*entry->signatures)))
        return false;
    uint32_t i = (uint32_t)entry->signature_len;
    if (!found && cetta_gslt_u32_index_insert_unique_v1(
            &entry->signature_heads, head, i) != CETTA_GSLT_U32_INDEX_INSERTED_V1)
        return false;
    entry->signatures[i] = (PettaSourceSignature){
        arity, found ? entry->signatures[first].next : UINT32_MAX};
    if (found)
        entry->signatures[first].next = i;
    entry->signature_len++;
    return true;
}

bool petta_program_predeclare_equation(
    PettaProgram *program, Space *space, Atom *atom) {
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    if (!program || !space || !atom)
        return false;
    Atom *lhs = NULL;
    SymbolId head = SYMBOL_ID_NONE;
    if (!petta_program_equation_view(program, atom, &lhs, NULL, &head))
        return false;
    program->predeclared_generation++;
    /* A predeclared head is callable before its equation is added. */
    space_global_mutation_epoch_advance();
    if (petta_equation_lhs_admits_any_named_head(lhs)) {
        program->predeclared_callability.admits_any_head = true;
    }
    if (head == SYMBOL_ID_NONE)
        return true;
    PettaProgramSpace *entry = petta_program_ensure_space(program, space);
    if (entry && lhs && lhs->kind == ATOM_EXPR && lhs->expr.len &&
        !petta_program_register_signature(entry, head, lhs->expr.len - 1u))
        return false;
    return entry && petta_program_space_declare_pending(entry, head) &&
           petta_callability_insert_named(
               &program->predeclared_callability, head);
}

static PeTTaNamedArity source_arities(
        PettaProgram *program, Space *space, SymbolId head, CettaExprLen supplied,
        bool check_live) {
    PeTTaNamedArity result = {0};
    if (!program || !space || head == SYMBOL_ID_NONE)
        return result;
    CETTA_SCOPED_SPACE_OBSERVE(signature_space, space);
    PETTA_PROGRAM_SECTION(program);
    PettaProgramSpace *entry = petta_program_find_space(program, space_theory_source(space));
    uint32_t i;
    if (entry && cetta_gslt_u32_index_find_v1(&entry->signature_heads, head, &i)) {
        /* A new definition with no width in common with the document
         * replaces its interface (P-DEF-4). The old unary signature must
         * not stop a partial call of its binary replacement. With no
         * equation yet, or with a live overload, keep the document's
         * signatures for the widths waiting for a body. */
        bool applicable = !check_live;
        result.known = true;
        for (; i != UINT32_MAX; i = entry->signatures[i].next) {
            CettaExprLen arity = entry->signatures[i].arity;
            if (!applicable) {
                CettaExprLen minimum, maximum;
                bool exact;
                applicable = !space_rule_head_arity_bounds(
                    space, head, &minimum, &maximum, &exact, arity,
                    petta_program_rule_forms(program)) || exact;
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
    return source_arities(program, space, head, arity, false).exact;
}

bool petta_program_function_registered(
    PettaProgram *program, Space *space, SymbolId head) {
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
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
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    space = space_theory_source(space);
    if (!program || !space || !visit ||
        !petta_program_synchronize_space(program, space))
        return false;
    PettaProgramSpace *entry = petta_program_find_space(program, space);
    if (!entry)
        return true;
    for (size_t index = 0u; index < entry->pending_head_len; index++)
        if (!visit(context, entry->pending_heads[index]))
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

bool petta_program_head_is_intrinsic(SymbolId head) {
    const PettaIntrinsicNameIds *ids =
        head == SYMBOL_ID_NONE ? NULL : petta_intrinsic_name_ids();
    bool machine_named =
        ids && ids->table &&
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
         head == g_builtin_syms.petta_sort ||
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
            (symbol_id_is_builtin(head) &&
             !petta_program_builtin_names_data(head)) ||
            is_grounded_op(head) ||
            (grounded_op_is_pattern(head) && eval_current_pattern_control_arity &&
             eval_current_pattern_control_arity(head)) ||
            machine_named ||
            extended_named);
}

bool petta_program_head_applies_at_any_arity(SymbolId head) {
    return (petta_program_head_is_intrinsic(head) ||
            petta_semantics_registered_builtin(head)) &&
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
        source->sym_id != SYMBOL_ID_NONE && g_symbols &&
        symbol_len(g_symbols, source->sym_id) == 1u &&
        symbol_bytes(g_symbols, source->sym_id)[0] == '_';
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
            /* A list whose head is written as an expression is data when
             * that expression is. */
            if (node->role == PETTA_PLAN_DYNAMIC_CALL &&
                node->output == PETTA_PLAN_OUTPUT_CONSTRUCTOR &&
                node->children[0].child_count > 0u &&
                node->children[0].output != PETTA_PLAN_OUTPUT_CONSTRUCTOR)
                node->output = PETTA_PLAN_OUTPUT_OPAQUE;
            for (CettaExprIndex index = 0u;
                 index < node->child_count; index++) {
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
 * child at `handler_child`, when nonzero, is dispatched under the handler.
 * The child at `quoted_child`, when nonzero, is a value left unread, and the
 * child at `direct_call_child`, when nonzero, is a direct call.  The
 * expression is the `part` of a function's body, or the function itself,
 * whose body is the child at `body_child`; `kept_levels` of it are read by
 * their places. */
static bool petta_plan_push_children(
    Arena *plans, PettaPlanBuildItem **work, size_t *work_len,
    size_t *work_cap, Atom *atom, PettaPlanNode *node, bool value,
    CettaExprIndex handler_child, CettaExprIndex quoted_child,
    CettaExprIndex direct_call_child, CettaExprIndex body_child,
    PettaBodyPart part, bool body_returns, uint8_t kept_levels) {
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
    Atom *atom);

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
    SymbolId id = head->sym_id;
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
                    true, 0u, 0u, 0u, 0u, PETTA_BODY_PART_NONE, false,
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
            SymbolId head = head_atom->sym_id;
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
                : item.direct_call ||
                  petta_program_head_calls_offered(
                      head, node->relation_head_admitted,
                      node->extension_offered)
                      ? PETTA_PLAN_STATIC_CALL
                      : PETTA_PLAN_DATA;
            node->execution = constructor_slot_frame
                ? PETTA_PLAN_EXEC_CONSTRUCTOR_SLOTS
                : petta_semantics_grounded_type_pure(head)
                    ? PETTA_PLAN_EXEC_PURE_GROUNDED_SLOTS
                    : node->role == PETTA_PLAN_STATIC_CALL &&
                              form == PETTA_FORM_NONE
                        ? PETTA_PLAN_EXEC_RELATION_SLOTS
                        : PETTA_PLAN_EXEC_GENERIC;
        } else {
            node->role = PETTA_PLAN_DYNAMIC_CALL;
            /* Translation already knows the callable that the text itself has
             * as the head, a lambda with or without captured values or a
             * foreign function, so its written invocation is a direct call,
             * unless `reduce` dispatches it. A head obtained through a
             * variable or another computation has the implicit
             * run-time-dispatch handler. */
            bool callable_value =
                petta_semantics_runtime_callable_value(head_atom) ||
                cetta_foreign_provider_callable(head_atom);
            node->dispatch_handler = node->dispatch_handler || !callable_value;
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
            SymbolId head = head_atom->sym_id;
            CettaExprLen nargs = atom->expr.len - 1u;
            if (head == g_builtin_syms.quote && nargs == 1u) {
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
                } else if (head == g_builtin_syms.petta_transaction && nargs == 1u) {
                    child = 1u;
                } else if (head == g_builtin_syms.petta_with_mutex &&
                           nargs == 2u) {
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
            petta_semantics_form(head_atom->sym_id) == PETTA_FORM_CALL;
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
    SymbolId head = source->expr.elems[0]->sym_id;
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
            petta_translation_value_keep(program, environment, source);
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
                petta_translation_value_keep(program, environment, source);
            }
            *node = petta_plan_value_projection(node);
            continue;
        }
        if (source->kind != ATOM_EXPR ||
            node->child_count != source->expr.len) {
            continue;
        }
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
             (uint64_t)cetta_invocation_plan_key(node->computation.invocation) << 32u;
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
             (uint64_t)node->returns << 9 |
             (uint64_t)node->binder_occurrences << 24u |
             (uint64_t)node->comparison[0] << 10u |
             (uint64_t)node->comparison[1] << 12u |
             (uint64_t)node->structural_binding << 14u |
             (uint64_t)node->extension_offered << 15u |
             (uint64_t)node->value_variables << 16u |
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
    Arena *plans, const PettaPlanNode *source) {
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
    const PettaPlanNode *copy = petta_plan_copy_into(arena, plan);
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
        copy = petta_plan_copy_into(&program->plans, built);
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
        node.contains_call |= items[index].contains_call;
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

/* Whether this thread takes the names that a space defines from the program's
 * records of its equations, and not from its atoms.  While branches run,
 * another one may write to a space whose guard this thread does not hold, and
 * may free one that is its own, as a transaction frees its image when it
 * ends.  The records are the program's, under its lock, and whoever changes
 * the space brings them up to date.  A holder reads the atoms only where the
 * records do not tell everything. */
static bool petta_program_names_by_records(const PettaProgramSpace *entry) {
    return CETTA_COORDINATION_ACTIVE() &&
        (!space_guard_held(entry->space) ||
         (entry->synchronized_snapshot &&
          !space_has_dependencies(entry->space) &&
          !space_may_have_equational_aliases(entry->space) &&
          space_theory_token_matches_live_space(entry->synchronized_program,
                                                entry->space)));
}

/* Whether the names read from a space at SCAN are still its names. */
static bool petta_program_callability_scan_holds(
    const PettaProgramSpace *space, const PettaCallabilityScan *scan) {
    if (!petta_program_space_is_live(space))
        return !scan->equations.space && !scan->by_records;
    if (scan->by_records)
        return scan->records == space->catalog_generation &&
            petta_program_names_by_records(space);
    bool reads_atoms =
        !CETTA_COORDINATION_ACTIVE() || space_guard_held(space->space);
    return !(reads_atoms && space_has_dependencies(space->space)) &&
        space_equation_token_matches_live_space(scan->equations,
                                                space->space) &&
        scan->equational_revision == space_equational_revision(space->space);
}

/* The spaces read, their equation tokens, the predeclared generation and
   the session's modules still describe the cached domain. */
static bool petta_program_callability_cache_current(
    const PettaProgram *program) {
    if (!program->callability_cache_valid ||
        program->callability_cache_predeclared_generation !=
            program->predeclared_generation ||
        program->callability_cache_modules !=
            petta_program_session_modules() ||
        program->callability_cache_token_len != program->space_len) {
        return false;
    }
    for (size_t index = 0u; index < program->space_len; index++) {
        if (!petta_program_callability_scan_holds(
                &program->spaces[index],
                &program->callability_cache_tokens[index]))
            return false;
    }
    return true;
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

/* The same from the program's records of a space. */
static bool petta_program_recorded_callability(
    const PettaProgram *program, const PettaProgramSpace *entry,
    PettaCallabilityDomain *callability) {
    for (size_t index = 0u; index < entry->equation_len; index++) {
        const PettaProgramEquation *record = &entry->equations[index];
        Atom *lhs = NULL;
        if (record->head != SYMBOL_ID_NONE) {
            if (!petta_callability_insert_named(callability, record->head))
                return false;
        } else if (petta_program_equation_view(program, record->equation,
                                               &lhs, NULL, NULL) &&
                   petta_equation_lhs_admits_any_named_head(lhs)) {
            callability->admits_any_head = true;
        }
    }
    return true;
}

static PettaCallabilityScan petta_program_callability_atoms_scan(
    const PettaProgramSpace *space) {
    return (PettaCallabilityScan){
        .equations = space_equation_token(space->space),
        .equational_revision = space_equational_revision(space->space),
        .read = space_read_token(space->space),
        .scanned_atoms = space_rule_occurrences64(space->space),
    };
}

static PettaCallabilityScan petta_program_callability_scan_of(
    const PettaProgramSpace *space) {
    if (!petta_program_space_is_live(space))
        return (PettaCallabilityScan){0};
    if (petta_program_names_by_records(space))
        return (PettaCallabilityScan){.by_records = true,
                                      .records = space->catalog_generation};
    return petta_program_callability_atoms_scan(space);
}

typedef struct {
    PettaCallabilityDomain *callability;
    bool ok;
} PettaCallabilityAliasCloseCtx;

static bool petta_callability_alias_close_visit(const SymbolId *members,
                                                size_t count, void *opaque) {
    PettaCallabilityAliasCloseCtx *ctx = opaque;
    if (!ctx || !ctx->callability || !members || count < 2u)
        return true;
    if (ctx->callability->admits_any_head)
        return false;
    bool any_admitted = false;
    for (size_t i = 0u; i < count; i++) {
        if (petta_callability_contains_named(ctx->callability, members[i])) {
            any_admitted = true;
            break;
        }
    }
    if (!any_admitted)
        return true;
    for (size_t i = 0u; i < count; i++) {
        if (!petta_callability_insert_named(ctx->callability, members[i])) {
            ctx->ok = false;
            return false;
        }
    }
    return true;
}

static bool petta_callability_close_space_aliases(
    const PettaProgram *program, const Space *space,
    PettaCallabilityDomain *callability) {
    if (!program || !space || !callability || callability->admits_any_head ||
        !(program->admitted_rule_forms & CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) ||
        !__builtin_expect(space_may_have_equational_aliases(space), 0)) {
        return true;
    }
    PettaCallabilityAliasCloseCtx ctx = {
        .callability = callability,
        .ok = true,
    };
    (void)space_alias_visit_symbol_classes(
        (Space *)space, petta_callability_alias_close_visit, &ctx);
    return ctx.ok;
}

/* Bring the cached domain up to date when every space whose equations
 * changed only grew: the atoms it scanned are intact, so their heads stand
 * and only the appended atoms are read (plus closing already-callable heads
 * under newly appended `=e` alias classes).  False when a space was
 * rewritten, replaced or added, or is not this thread's to read; the caller
 * then rescans. */
static bool petta_program_extend_callability(PettaProgram *program) {
    if (!program->callability_cache_valid ||
        program->callability_cache_predeclared_generation !=
            program->predeclared_generation ||
        program->callability_cache_modules !=
            petta_program_session_modules() ||
        program->callability_cache_token_len != program->space_len) {
        return false;
    }
    for (size_t index = 0u; index < program->space_len; index++) {
        const PettaProgramSpace *space = &program->spaces[index];
        const PettaCallabilityScan *scan =
            &program->callability_cache_tokens[index];
        if (petta_program_callability_scan_holds(space, scan))
            continue;
        if (!petta_program_space_is_live(space) || scan->by_records ||
            (CETTA_COORDINATION_ACTIVE() && !space_guard_held(space->space)) ||
            space_has_dependencies(space->space))
            return false;
        SpaceReadToken now = space_read_token(space->space);
        if (scan->read.space != space->space ||
            !space_read_token_prefix_intact(scan->read) ||
            now.base_dependency_epoch != scan->read.base_dependency_epoch ||
            space_rule_occurrences64(space->space) < scan->scanned_atoms) {
            return false;
        }
    }
    for (size_t index = 0u; index < program->space_len; index++) {
        const PettaProgramSpace *space = &program->spaces[index];
        PettaCallabilityScan *scan =
            &program->callability_cache_tokens[index];
        if (petta_program_callability_scan_holds(space, scan))
            continue;
        bool alias_changed =
            scan->equational_revision !=
            space_equational_revision(space->space);
        if (!petta_program_scan_callability_atoms(
                program, space->space, scan->scanned_atoms,
                space_rule_occurrences64(space->space),
                &program->callability_cache)) {
            program->callability_cache_valid = false;
            return false;
        }
        if (alias_changed &&
            !petta_callability_close_space_aliases(
                program, space->space, &program->callability_cache)) {
            program->callability_cache_valid = false;
            return false;
        }
        *scan = petta_program_callability_atoms_scan(space);
    }
    return true;
}

/* The spaces whose functions the program can call and whose atoms this
 * thread reads: its own live ones and those they depend on, each once,
 * however many of them share it.  The caller frees the list. */
static bool petta_program_callable_spaces(
    const PettaProgram *program, const Space ***out, size_t *out_len) {
    const Space **spaces = NULL;
    size_t len = 0u, cap = 0u;
    bool ok = true;
    CettaU64Index seen;
    cetta_u64_index_init(&seen);
    for (size_t index = 0u; ok && index < program->space_len; index++) {
        const PettaProgramSpace *own = &program->spaces[index];
        if (!petta_program_space_is_live(own) ||
            petta_program_names_by_records(own))
            continue;
        uint32_t dependencies = space_dependency_count(own->space);
        for (uint32_t at = 0u; ok && at <= dependencies; at++) {
            const Space *space = at
                ? space_dependency_at(own->space, at - 1u) : own->space;
            CettaGsltU32IndexInsertResultV1 status = space
                ? cetta_u64_index_insert(&seen, (uint64_t)(uintptr_t)space, 0u)
                : CETTA_GSLT_U32_INDEX_DUPLICATE_V1;
            if (status == CETTA_GSLT_U32_INDEX_DUPLICATE_V1)
                continue;
            ok = status == CETTA_GSLT_U32_INDEX_INSERTED_V1 &&
                petta_program_reserve((void **)&spaces, &cap, len + 1u,
                                      sizeof(*spaces));
            if (ok)
                spaces[len++] = space;
        }
    }
    cetta_u64_index_free(&seen);
    if (!ok) {
        free(spaces);
        return false;
    }
    *out = spaces;
    *out_len = len;
    return true;
}

static bool petta_program_scan_callability(
    const PettaProgram *program,
    PettaCallabilityDomain *callability) {
    callability->admits_any_head =
        program->predeclared_callability.admits_any_head;
    for (size_t index = 0u;
         index < program->predeclared_callability.named_len;
         index++) {
        if (!petta_callability_insert_named(
                callability,
                program->predeclared_callability
                    .named_heads[index])) {
            return false;
        }
    }
    for (size_t index = 0u; index < program->space_len; index++) {
        const PettaProgramSpace *own = &program->spaces[index];
        if (petta_program_space_is_live(own) &&
            petta_program_names_by_records(own) &&
            !petta_program_recorded_callability(program, own, callability))
            return false;
    }
    const Space **spaces = NULL;
    size_t space_len = 0u;
    if (!petta_program_callable_spaces(program, &spaces, &space_len))
        return false;
    bool ok = true;
    for (size_t index = 0u; ok && index < space_len; index++)
        ok = petta_program_scan_callability_atoms(program, spaces[index], 0u,
            space_rule_occurrences64(spaces[index]), callability);
    /* A class of one space can meet a class of another one. */
    for (size_t before = SIZE_MAX; ok && before != callability->named_len;) {
        before = callability->named_len;
        for (size_t index = 0u; ok && index < space_len; index++)
            ok = petta_callability_close_space_aliases(
                program, spaces[index], callability);
    }
    free(spaces);
    return ok;
}

/* The caller owns the returned domain's storage.  The scan runs only when
   the program revision it describes has changed. */
static bool petta_program_collect_callability(
    PettaProgram *program,
    PettaCallabilityDomain *callability) {
    if (!program || !callability)
        return false;
    if (petta_program_callability_cache_current(program) ||
        petta_program_extend_callability(program))
        return petta_callability_copy(
            callability, &program->callability_cache);
    if (!petta_program_scan_callability(program, callability))
        return false;
    program->callability_cache_valid = false;
    program->callability_readings++;
    if (!petta_program_reserve(
            (void **)&program->callability_cache_tokens,
            &program->callability_cache_token_cap,
            program->space_len,
            sizeof(*program->callability_cache_tokens)) ||
        !petta_callability_copy(
            &program->callability_cache, callability)) {
        return true;
    }
    for (size_t index = 0u; index < program->space_len; index++)
        program->callability_cache_tokens[index] =
            petta_program_callability_scan_of(&program->spaces[index]);
    program->callability_cache_token_len = program->space_len;
    program->callability_cache_predeclared_generation =
        program->predeclared_generation;
    program->callability_cache_modules = petta_program_session_modules();
    program->callability_cache_valid = true;
    return true;
}

/* A synchronous reader may borrow the current domain; if caching could not
 * retain it, the caller owns the fallback copy in `scratch`. */
static bool petta_program_callability_view(PettaProgram *program,
        PettaCallabilityDomain *scratch, const PettaCallabilityDomain **view) {
    if (!program || !scratch || !view ||
        (!petta_program_callability_cache_current(program) &&
         !petta_program_extend_callability(program) &&
         !petta_program_collect_callability(program, scratch)))
        return false;
    *view = program->callability_cache_valid ? &program->callability_cache : scratch;
    return true;
}

static PettaProgramSpace *petta_program_find_space(
    PettaProgram *program, const Space *space) {
    if (!program || !space)
        return NULL;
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

static bool petta_program_revision_view_retain(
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
        if (entry->pending_heads[middle] < head)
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
        entry->pending_heads[index] == head;
}

static bool petta_program_space_declare_pending(
        PettaProgramSpace *entry, SymbolId head) {
    size_t index = petta_program_space_pending_lower_bound(entry, head);
    if (index < entry->pending_head_len &&
        entry->pending_heads[index] == head)
        return true;
    if (!petta_program_reserve(
            (void **)&entry->pending_heads, &entry->pending_head_cap,
            entry->pending_head_len + 1u, sizeof(*entry->pending_heads)))
        return false;
    memmove(entry->pending_heads + index + 1u, entry->pending_heads + index,
            sizeof(*entry->pending_heads) *
                (entry->pending_head_len - index));
    entry->pending_heads[index] = head;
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
        entry->pending_heads[index] != head)
        return;
    memmove(entry->pending_heads + index, entry->pending_heads + index + 1u,
            sizeof(*entry->pending_heads) *
                (entry->pending_head_len - index - 1u));
    entry->pending_head_len--;
}

static void petta_program_space_free_pending(PettaProgramSpace *entry) {
    cetta_gslt_u32_index_free_v1(&entry->signature_heads);
    free(entry->signatures);
    entry->signatures = NULL;
    entry->signature_len = entry->signature_cap = 0u;
    cetta_u64_index_free(&entry->table_signatures);
    free(entry->table_bases);
    free(entry->pending_heads);
    entry->pending_heads = NULL;
    entry->pending_head_len = 0u;
    entry->pending_head_cap = 0u;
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
    CETTA_SCOPED_SPACE_OBSERVE(program_space, source);
    PETTA_PROGRAM_SECTION(program);
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_CAPTURE_ATTEMPT);
    source = space_theory_source(source);
    PettaProgramSpace *entry =
        petta_program_find_space(program, source);
    if (!entry || !source ||
        !petta_program_revalidate_plans(program, entry, SYMBOL_ID_NONE)) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_CAPTURE_DECLINE);
        return NULL;
    }

    if (entry->revision_view &&
        entry->revision_view->catalog_generation ==
            entry->catalog_generation &&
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
    view->catalog_generation = entry->catalog_generation;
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

    size_t equation_cap = 0u;
    CettaCount source_atoms = space_rule_occurrences64(source);
    for (CettaIndex index = 0u; index < source_atoms; index++) {
        Atom *atom = space_get_at64(source, index);
        if (!atom || !petta_rule_syntax_view(atom, view->admitted_rule_forms, NULL, NULL, NULL))
            continue;
        if (!petta_program_reserve(
                (void **)&view->source_equations, &equation_cap,
                view->source_equation_len + 1u,
                sizeof(*view->source_equations))) {
            goto decline;
        }
        view->source_equations[view->source_equation_len++] = atom;
    }
    if (!space_read_token_matches_live_space(view->source, source) ||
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
        if (!atom || !petta_rule_syntax_view(atom, view->admitted_rule_forms, NULL, NULL, NULL))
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
        !space_read_token_matches_live_space(target_read, target) ||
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
    space_global_mutation_epoch_advance();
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
    family->head = head->sym_id;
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
            family->head, &registered) && registered != 0u;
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
        if (entry->type_families[middle].head < head->sym_id)
            low = middle + 1u;
        else
            high = middle;
    }
    if (low < entry->type_family_len && entry->type_families[low].head == head->sym_id)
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
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    if (!program || !space || !head || head->kind != ATOM_SYMBOL)
        return false;
    CETTA_SCOPED_SPACE_OBSERVE(type_family_observation, space);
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
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    if (!calls_out || !count_out || !hold_body)
        return false;
    *calls_out = NULL;
    *count_out = 0u;
    *hold_body = false;
    if (!space || !arena || !head || head->kind != ATOM_SYMBOL)
        return false;
    CETTA_SCOPED_SPACE_OBSERVE(type_family_observation, space);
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
    bool complete_call = false;
    bool ok = petta_program_type_family_complete(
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

PettaProgram *petta_program_new_with_rules(unsigned admitted_forms) {
    return petta_program_new_ordered(admitted_forms, CETTA_EQUATIONS_OLDEST_FIRST);
}

PettaProgram *petta_program_new_ordered(unsigned admitted_forms, CettaEquationOrder order) {
    if (!(admitted_forms & CETTA_RULE_SYNTAX_ORDINARY) ||
        !cetta_rule_syntax_valid(admitted_forms))
        return NULL;
    PettaProgram *program = calloc(1u, sizeof(*program));
    if (!program) return NULL;
    atomic_init(&program->lifetime_references, 1u);
    atomic_init(&program->closed, false);
    program->admitted_rule_forms = admitted_forms;
    program->equation_order = order;
    program->whole_constant_parts = petta_whole_constant_parts();
    if (!arena_try_init(&program->plans)) goto failed_plans;
    arena_set_runtime_kind(
        &program->plans, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    arena_set_hashcons(&program->plans, NULL);
    if (!arena_try_init(&program->transient_scratch)) goto failed_scratch;
    if (!arena_try_init(&program->transient_plan_atoms)) goto failed_atoms;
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
    return record->translation ? record->translation->executable : record->equation;
}

void petta_program_set_translator_host(PettaProgram *program,
                                       const PettaTranslatorHost *host) {
    if (program)
        program->translator = host ? *host : (PettaTranslatorHost){0};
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

static void petta_program_dispose_metadata(PettaProgram *program) {
    for (size_t index = 0u;
         index < program->space_len; index++) {
        petta_program_space_dispose_catalog(
            &program->spaces[index]);
        petta_program_space_free_pending(&program->spaces[index]);
    }
    for (size_t index = 0u;
         index < program->equation_template_c0_len; index++) {
        petta_equation_template_c0_free(program->equation_template_c0[index]);
    }
    free(program->equation_template_c0);
    free(program->predeclared_callability.named_heads);
    free(program->callability_cache.named_heads);
    free(program->callability_cache_tokens);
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
            word = (uint64_t)atom->sym_id * UINT64_C(0xff51afd7ed558ccd);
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
 * of the immutable source node. A hit borrows no source storage. */
typedef struct PettaTransientValue {
    const Atom *atom;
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
        const PettaTranslationEnvironment *environment, Atom *atom,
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

static bool petta_translation_value_cached(
        PettaProgram *program,
        const PettaTranslationEnvironment *environment, Atom *atom) {
    const Arena *source = NULL;
    PettaTransientValue *slot =
        petta_translation_value_entry(
            program, environment, atom, &source);
    bool cached = slot && slot->atom == atom &&
        slot->arena_identity == source->identity &&
        slot->reset_epoch == source->reset_epoch &&
        slot->program_epoch == space_global_program_epoch();
    if (cached) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PETTA_TRANSLATION_VALUE_REUSE);
    }
    return cached;
}

static void petta_translation_value_keep(
        PettaProgram *program,
        const PettaTranslationEnvironment *environment, Atom *atom) {
    const Arena *source = NULL;
    PettaTransientValue *slot =
        petta_translation_value_entry(
            program, environment, atom, &source);
    if (slot) {
        *slot = (PettaTransientValue){
            .atom = atom, .reset_epoch = source->reset_epoch,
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
                petta_program_head_is_intrinsic(head->sym_id) ||
                petta_callability_admits(callability, head->sym_id) ||
                cetta_petta_head_names_extension(head->sym_id) ||
                petta_head_transports_source_occurrences(head->sym_id) ||
                head->sym_id == g_builtin_syms.size ||
                head->sym_id == g_builtin_syms.size_atom ||
                petta_semantics_form(head->sym_id) == PETTA_FORM_LENGTH) {
                value = false;
                break;
            }
            frame->entered = true;
            frame->next = 1u;
        }
        if (frame->next == atom->expr.len) {
            petta_translation_value_keep(program, environment, atom);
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
            head->sym_id == g_builtin_syms.quote)
            continue;
        if (read.plan && read.plan->role == PETTA_PLAN_VALUE) {
            /* A value the translation decided: its heads must still name
             * nothing that runs. */
            if (head->kind == ATOM_SYMBOL &&
                (petta_program_head_is_intrinsic(head->sym_id) ||
                 petta_callability_admits(domain, head->sym_id) ||
                 cetta_petta_head_names_extension(head->sym_id) ||
                 petta_head_transports_source_occurrences(head->sym_id) ||
                 head->sym_id == g_builtin_syms.size ||
                 head->sym_id == g_builtin_syms.size_atom ||
                 petta_semantics_form(head->sym_id) == PETTA_FORM_LENGTH)) {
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

const PettaPlanNode *petta_program_plan_transient(
    PettaProgram *program, Space *space, Atom *atom,
    const PettaTranslationEnvironment *environment) {
    PETTA_PROGRAM_SECTION(program);
    if (!program || !atom)
        return NULL;
    PettaCallabilityDomain owned = {0};
    const PettaCallabilityDomain *callability =
        &program->callability_cache;
    bool current = petta_program_callability_cache_current(program);
    if (!current) {
        if (!petta_program_collect_callability(program, &owned)) {
            free(owned.named_heads);
            return NULL;
        }
        callability = &owned;
        current = petta_program_callability_cache_current(program);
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

    PettaCallabilityDomain callability = {0};
    bool ok = petta_program_collect_callability(
        program, &callability);
    for (int index = 0; ok && index < atom_count; index++) {
        if (!petta_program_form_id_may_affect_metadata(universe,
                                                       atoms[index]))
            continue;
        Atom *atom = term_universe_get_atom(universe, atoms[index]);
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
        Atom *atom = term_universe_get_atom(universe, atoms[index]);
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

/* Build the entire payload before a candidate can borrow it. Template
 * coordinates, open admission and binding behavior belong to the same
 * occurrence. Both declaration-time and first-use preparation enter here. */
static bool petta_program_prepare_record(PettaProgram *program,
        PettaProgramEquation *record, Atom *lhs, Atom *rhs,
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
    record->plan = plan;
    record->equation_template_c0 = equation_template_c0;
    record->equation_template = equation_template;
    record->static_variable_count = static_variable_count;
    record->rhs_binds_variables = petta_program_rhs_binds_variables(lhs, rhs);
    record->prepare_on_entry = false;
    return true;
}

static void petta_program_callability_after_change(
    PettaProgram *program, const PettaProgramSpace *entry, SymbolId head,
    bool joined);

/* PLAN and the record are of the text that runs in place of ATOM, given by its
 * identity CODE or as TEXT, and of ATOM where there is neither. */
static bool petta_program_record_addition(
    PettaProgram *program, Space *space, Atom *atom, AtomId code, Atom *text,
    const PettaPlanNode *plan, uint64_t *root) {
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    if (!program || !space || !atom)
        return false;
    /* The program keeps its definitions for its life: a definition read as
     * one of the universe's decoded copies, which an epoch's release frees,
     * is kept as the space's stored atom, a persistent copy. */
    if (term_universe_identity_is_decoded(atom->arena_id)) {
        atom = space_store_atom(space, &program->plans, atom);
        if (!atom)
            return false;
    }
    if (petta_program_type_declaration_view(atom, NULL, NULL))
        return petta_program_ensure_space(program, space) != NULL;
    Atom *lhs = NULL;
    Atom *rhs = NULL;
    SymbolId head = SYMBOL_ID_NONE;
    if (!petta_program_equation_view(program, atom, &lhs, &rhs, &head))
        return true;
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
        .equation = atom, .head = head, .prepare_on_entry = on_entry,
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
    if (!on_entry && !petta_program_prepare_record(program, &record, lhs, rhs, plan))
        return false;
    record.source_root = cetta_source_root_new();
    if (!record.source_root)
        return false;
    petta_program_space_append_reserved_equation(entry, record);
    if (root) *root = record.source_root;
    if (notified_append &&
        entry->catalog_generation == entry->synchronized_catalog_generation + 1u &&
        entry->equation_len == entry->synchronized_equation_len + 1u &&
        space_read_token_matches_live_space(append_read, space) &&
        space_theory_token_matches_live_space(append_program, space)) {
        entry->synchronized_revision = append_read.revision;
        entry->synchronized_program = append_program;
        entry->synchronized_prefix_epoch = append_read.prefix_epoch;
        entry->synchronized_rule_atoms++;
        entry->synchronized_equation_len = entry->equation_len;
        entry->synchronized_catalog_generation = entry->catalog_generation;
    }
    petta_program_callability_after_change(program, entry, head, true);
    return true;
}

bool petta_program_note_add(PettaProgram *program, Space *space, Atom *atom,
                            const PettaPlanNode *plan) {
    return petta_program_record_addition(program, space, atom, CETTA_ATOM_ID_NONE, NULL, plan, NULL);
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
    if (!plan || !petta_program_prepare_record(program, &updated, lhs, rhs, plan))
        return false;
    updated.translation = saved;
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
        CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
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
            CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
            PETTA_PROGRAM_SECTION(program);
            PettaProgramSpace *entry = petta_program_find_space(program, space);
            if (!entry || i >= entry->equation_len) break;
            PettaProgramEquation *r = &entry->equations[i++];
            if (r->translating || (r->source_root != newest &&
                (!r->translation || !petta_pending_call_ready(
                    program, space, r->translation->pending))))
                continue;
            work = (PettaRuleTranslation){.root = r->source_root,
                .source = r->translation ? r->translation->source : r->equation,
                .plan = r->translation ? NULL : r->plan};
            r->translating = true;
        }
        bool ok = translate(context, &work);
        {
            CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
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
    if (!space_read_token_matches_live_space(read, space) ||
        !space_theory_token_matches_live_space(token, space) ||
        !petta_program_record_addition(program, space, atom, CETTA_ATOM_ID_NONE,
                                       text, plan, NULL))
        return false;
    return entry->synchronized_snapshot &&
        entry->synchronized_revision == read.revision &&
        space_read_token_matches_live_space(read, space) &&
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
                 domain, read.syntax->expr.elems[0]->sym_id) ||
             read.plan->extension_offered !=
                 petta_program_head_applies_at_any_arity(
                     read.syntax->expr.elems[0]->sym_id))) {
            *hold = false;
            break;
        }
        /* The third input of the decision (petta_program_head_calls_offered):
         * a name the engine now serves, such as a foreign function imported
         * since, makes a data occurrence a call.  A typing frame is data
         * whatever its head names. */
        if (count && read.plan->role == PETTA_PLAN_DATA &&
            read.syntax->expr.elems[0]->kind == ATOM_SYMBOL &&
            read.syntax->expr.elems[0]->sym_id != g_builtin_syms.colon &&
            read.syntax->expr.elems[0]->sym_id != g_builtin_syms.arrow &&
            cetta_petta_head_names_extension(
                read.syntax->expr.elems[0]->sym_id)) {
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
 * admitted, so only a negative head gaining an equation can change the plan. */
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
            SymbolId sym = read.syntax->expr.elems[0]->sym_id;
            if (sym != SYMBOL_ID_NONE) {
                if (!petta_program_reserve((void **)heads_out, cap_out,
                                           *len_out + 1u, sizeof(**heads_out))) {
                    free(reads);
                    return false;
                }
                (*heads_out)[(*len_out)++] = sym;
            }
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
 * `space_membership_generation`, an equal tuple proves no other space changed. */
static __attribute__((cold, noinline)) bool petta_program_other_spaces_digest(
        const PettaProgram *program, const PettaProgramSpace *exclude,
        uint64_t *eq_sum_out, uint64_t *alias_sum_out,
        uint64_t *prefix_sum_out) {
    uint64_t eq_sum = 0u, alias_sum = 0u, prefix_sum = 0u;
    for (size_t i = 0u; i < program->space_len; i++) {
        const PettaProgramSpace *other = &program->spaces[i];
        if (other == exclude)
            continue;
        if (!petta_program_space_is_live(other) || other->space->overlay_base)
            return false;
        SpaceEquationToken eq = space_equation_token(other->space);
        eq_sum += eq.equation_revision;
        alias_sum += space_equational_revision(other->space);
        prefix_sum += space_prefix_epoch(other->space);
    }
    *eq_sum_out = eq_sum;
    *alias_sum_out = alias_sum;
    *prefix_sum_out = prefix_sum;
    return true;
}

/* Read a record's plan against the current program. It holds, or *FRESH is
 * the plan decided anew. A record without a plan is prepared. */
static bool petta_program_check_record_plan(PettaProgram *program,
        const PettaCallabilityDomain *domain, PettaProgramEquation *record,
        uint64_t clock, const PettaPlanNode **fresh) {
    *fresh = NULL;
    Atom *code = petta_equation_running(record);
    if (record->prepare_on_entry) {
        /* No earlier lease or captured view can have observed this
         * unprepared record. Resolve the whole callability domain,
         * including definitions that have never been entered. */
        Atom *lhs = NULL, *rhs = NULL;
        const PettaPlanNode *plan = petta_plan_build(program, domain, code);
        if (!plan || !petta_program_equation_view(program, code, &lhs, &rhs, NULL) ||
            !petta_program_prepare_record(program, record, lhs, rhs, plan))
            return false;
        record->plan_program_epoch = clock;
        return true;
    }
    Atom *syntax = record->equation_template
        ? record->equation_template->equation : code;
    bool hold = false;
    if (!petta_plan_reads_hold(syntax, record->plan, domain, &hold))
        return false;
    if (hold) {
        record->plan_program_epoch = clock;
        return true;
    }
    const PettaPlanNode *plan = petta_plan_build(program, domain, syntax);
    const PettaPlanNode *old_rhs = petta_plan_child(record->plan, 2u);
    if (!plan || (record->equation_template &&
            !petta_plan_assign_equation_variable_slots(
                syntax, plan, record->equation_template)) ||
        (old_rhs && old_rhs->open_template_admitted &&
         !petta_plan_mark_open_template_admitted(petta_plan_child(plan, 2u))))
        return false;
    *fresh = plan;
    return true;
}

/* Entered equations take plans decided against the current program.  Each
 * plan records the program clock it was decided under: while the clock
 * stands, so does the plan (one load).  Once it has moved, if this head
 * bucket carries a per-head version stamp over its negative read heads and
 * neither the space prefix nor any watched head nor any other space changed,
 * every plan in the bucket holds without rescanning callability or walking
 * plan trees.  Otherwise the plan's reads are checked against the current
 * program, and a plan whose reads changed is decided again. */
static bool petta_program_revalidate_plans(PettaProgram *program,
        PettaProgramSpace *entry, SymbolId head) {
    if (!program || !entry || !program->revalidate_plans)
        return true;
    uint64_t clock = space_global_program_epoch();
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
    uint64_t other_eq = 0u, other_alias = 0u, other_prefix = 0u;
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
            program, entry, &other_eq, &other_alias, &other_prefix) &&
        ps->other_eq_sum == other_eq &&
        ps->other_alias_sum == other_alias &&
        ps->other_prefix_sum == other_prefix &&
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
    for (size_t family = 0u; ok && family < (indexed ? 2u : 1u); family++) {
        const PettaProgramHeadBucket *bucket = buckets[family];
        size_t count = indexed ? (bucket ? bucket->len : 0u) : entry->equation_len;
        for (size_t at = 0u; ok && at < count; at++) {
            size_t index = indexed ? bucket->record_indices[at] : at;
            PettaProgramEquation *record = &entry->equations[index];
            if (head != SYMBOL_ID_NONE && record->head != SYMBOL_ID_NONE &&
                record->head != head)
                continue;
            if (!record->prepare_on_entry && record->plan_program_epoch == clock)
                continue;
            checked_any = true;
            if (!domain &&
                !petta_program_callability_view(program, &local, &domain)) {
                ok = false;
                break;
            }
            const PettaPlanNode *plan = NULL;
            ok = petta_program_check_record_plan(program, domain, record, clock, &plan);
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
            record->plan_program_epoch = clock;
        }
        if (len) {
            if (head_bucket && head_bucket->plan_stamp) {
                head_bucket->plan_stamp->head_stamp.active = 0u;
                head_bucket->plan_stamp->valid = false;
            }
            petta_program_space_commit_catalog_mutation_for_head(entry, head);
        } else if (checked_any && head_bucket && !wildcard_bucket &&
                   head_bucket->len > 0u && entry->space &&
                   !entry->space->overlay_base) {
            if (head_bucket->plan_revalidations < 2u)
                head_bucket->plan_revalidations++;
            if ((head_bucket->plan_revalidations >= 2u ||
                 entry->space->head_clocks != NULL) &&
                petta_program_other_spaces_digest(
                    program, entry, &other_eq, &other_alias, &other_prefix)) {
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
                    Atom *syn = rec->equation_template
                        ? rec->equation_template->equation : petta_equation_running(rec);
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
        if (head_bucket && !wildcard_bucket) {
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
        return petta_program_record_addition(program, space, atom, code, NULL, plan, root);
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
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
        petta_program_record_addition(program, space, recorded, code, NULL, plan, root);
}

/* An equation of HEAD has just joined SPACE, or left it. While the function has
 * others, the callable names are the same: what they were read from may be
 * stamped anew if this is all that has happened to the space since. */
static void petta_program_callability_after_change(
        PettaProgram *program, const PettaProgramSpace *entry, SymbolId head,
        bool joined) {
    size_t index = (size_t)(entry - program->spaces);
    if (!program->callability_cache_valid ||
        index >= program->callability_cache_token_len)
        return;
    const PettaProgramHeadBucket *bucket = head != SYMBOL_ID_NONE
        ? petta_program_space_find_head_bucket(entry, head) : NULL;
    if (program->callability_cache_tokens[index].by_records) {
        /* Names from the records follow them change by change. */
        uint64_t *read = &program->callability_cache_tokens[index].records;
        if (!bucket || entry->catalog_generation - *read > 1u ||
            (joined && !petta_callability_insert_named(
                 &program->callability_cache, head)))
            program->callability_cache_valid = false;
        else
            *read = entry->catalog_generation;
        return;
    }
    if (!bucket || (joined && bucket->len < 2u)) {
        /* A name that joins is read by whoever asks next. */
        if (!joined)
            program->callability_cache_valid = false;
        return;
    }
    PettaCallabilityScan *scan = &program->callability_cache_tokens[index];
    PettaCallabilityScan now = petta_program_callability_atoms_scan(entry);
    if (now.equations.space == scan->equations.space &&
        now.equations.instance_id == scan->equations.instance_id &&
        now.equations.projection_dependency == scan->equations.projection_dependency &&
        now.equations.projection_dependency_epoch ==
            scan->equations.projection_dependency_epoch &&
        now.equational_revision == scan->equational_revision &&
        now.equations.equation_revision - scan->equations.equation_revision <= 1u)
        *scan = now;
}

void petta_program_note_remove_all(
    PettaProgram *program, Space *space, Atom *atom) {
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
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
    if (petta_program_space_remove_all_matching_equations(entry, atom, removed_head))
        petta_program_callability_after_change(program, entry, removed_head, false);
}

void petta_program_note_remove_one(
    PettaProgram *program, Space *space, Atom *atom) {
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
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
    petta_program_callability_after_change(program, entry, removed_head, false);
}

bool petta_program_synchronize_space(
        PettaProgram *program, Space *space) {
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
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
            program, space, atom, CETTA_ATOM_ID_NONE, text, plan, NULL);
    }
    free(taken);
    free(known);
    free(own_rules);
    free(callability.named_heads);

    if (!ok || !space_read_token_matches_live_space(read, space)) {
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
    return true;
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
    PettaProgramSpace *catalog;
    PettaPortableRelation *relations;
    size_t relation_len;
    size_t relation_cap;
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
                    CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_DIRECTIONAL,
                    &lhs, NULL, NULL) ||
                !lhs || lhs->kind != ATOM_EXPR || lhs->expr.len == 0u ||
                lhs->expr.len - 1u != arity)
                continue;
            Atom *lhs_head = lhs->expr.elems[0];
            bool named = lhs_head && lhs_head->kind == ATOM_SYMBOL;
            *found = pass ? !named : named && lhs_head->sym_id == head;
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
                CETTA_RULE_SYNTAX_ORDINARY, &lhs, NULL, NULL) ||
            !lhs || lhs->kind != ATOM_EXPR || !lhs->expr.len)
            return false;
    }
    return true;
}

static Atom *petta_record_left(const PettaProgramSpace *catalog,
        const PettaProgramHeadBucket *bucket, size_t at) {
    Atom *equation = catalog->equations[bucket->record_indices[at]].equation, *lhs = NULL;
    return petta_rule_syntax_view(equation, CETTA_RULE_SYNTAX_ORDINARY, &lhs, NULL, NULL)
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
    if (!head || head->kind != ATOM_SYMBOL ||
        petta_semantics_is_open_cons_value(atom) ||
        petta_semantics_is_cons_constraint(atom) ||
        petta_program_head_is_intrinsic(head->sym_id) ||
        is_grounded_op(head->sym_id)) {
        return false;
    }
    bool exact = false;
    bool open = false;
    if (!petta_portable_relation_presence(
            check, head->sym_id, atom->expr.len - 1u,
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
    Atom *head = atom->expr.elems[0];
    if (!head || head->kind != ATOM_SYMBOL)
        return false;

    bool exact = false;
    bool open = false;
    if (!petta_portable_relation_presence(
            check, head->sym_id, atom->expr.len - 1u,
            &exact, &open) || open) {
        return false;
    }
    if (exact) {
        return petta_portable_relation_check(
            check, head->sym_id, atom->expr.len - 1u);
    }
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
    if (!head || head->kind != ATOM_SYMBOL ||
        petta_semantics_is_open_cons_value(atom) ||
        petta_semantics_is_cons_constraint(atom) ||
        petta_program_head_is_intrinsic(head->sym_id) ||
        is_grounded_op(head->sym_id)) {
        return false;
    }
    bool exact = false;
    bool open = false;
    if (!petta_portable_relation_presence(
            check, head->sym_id, atom->expr.len - 1u,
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
                CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_DIRECTIONAL,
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
        if (lhs_head->sym_id != head)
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
            &check, call->expr.elems[0]->sym_id,
            call->expr.len - 1u);
    }
    free(check.relations);
    return accepted
        ? CETTA_RELATIONAL_EXECUTION_STRUCTURAL_EQUATIONS_V1
        : CETTA_RELATIONAL_EXECUTION_UNQUALIFIED;
}

/* Classify the reachable part of an eager program before the machine
 * enters it. Check binders in their lexical scope and leave all decisions
 * about the meaning of a source word to its language. No answers, effects
 * or search states are constructed by this walk. */
typedef struct {
    PettaPortableExecutionCheck graph;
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

static bool eager_word(const EagerRegion *r, SymbolId id) {
    return id != SYMBOL_ID_NONE && !petta_program_head_is_intrinsic(id) &&
           r->source->ordinary(r->source->context, id, 0u);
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
        !r->source->ordinary(r->source->context, head, answer_arity)) return false;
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
    return eager_data_name(r, field->sym_id, 0u);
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
    for (size_t i = 0; bucket && i < bucket->len; ++i) {
        Atom *lhs, *rhs;
        if (!petta_rule_syntax_view(
                petta_equation_running(&catalog->equations[bucket->record_indices[i]]),
                CETTA_RULE_SYNTAX_ORDINARY, &lhs, &rhs, NULL) ||
            lhs->expr.len - 1 != arity) return false;
        r->base = r->len = start;
        for (CettaExprIndex j = 1; j < lhs->expr.len; ++j)
            if (!eager_term(r, lhs->expr.elems[j], true, left)) return false;
        if (r->ground_output) {
            if (!eager_output(r, rhs, head, arity)) return false;
            continue;
        }
        if (!eager_term(r, rhs, false, left)) return false;
    }
    /* A disjoint set of clauses admits deterministic preparation. */
    if (bucket && !r->ground_output && !r->branches)
        r->branches = petta_program_bucket_overlaps(catalog, bucket);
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
            if (!r->source->ordinary(r->source->context, item->sym_id, 0u)) return false;
        } else if (item->kind != ATOM_GROUNDED ||
                   (item->ground.gkind != GV_INT && item->ground.gkind != GV_BOOL)) return false;
    }
    return true;
}

/* The pattern of a match, or several of them that share their names: (, P1 P2 ...).
 * The machine can hand back a join of one part, or one behind an edit, while it
 * runs, and then it is too late for another way. */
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
        return r->source->ordinary(r->source->context, a->sym_id, 0u);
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
            bool ok = eager_patterns(r,xs[2],left) && eager_term(r,xs[3],false,left);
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
        space_has_dependencies(space) || space_declaration_revision(space))
        return CETTA_EAGER_DECLINED;
    PettaProgramSpace *catalog = petta_program_find_space(program, space_theory_source(space));
    if (!catalog || !catalog->synchronized_snapshot ||
        catalog->synchronized_revision != space_revision(space)) return CETTA_EAGER_DECLINED;
    EagerRegion region = {.graph.catalog = catalog, .source = source};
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
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    if (!program || !space ||
        atomic_load_explicit(&program->closed, memory_order_acquire))
        return;
    for (size_t index = 0u;
         index < program->space_len; index++) {
        PettaProgramSpace *entry = &program->spaces[index];
        if (entry->space != space)
            continue;
        petta_program_space_dispose_catalog(entry);
        petta_program_space_free_pending(entry);
        memmove(
            entry, entry + 1u,
            sizeof(*entry) *
                (program->space_len - index - 1u));
        program->space_len--;
        program->space_membership_generation++;
        /* Its equations leave the program's callability. */
        space_global_mutation_epoch_advance();
        break;
    }
}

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
    if (!source_entry || source_entry->equation_len == 0u)
        return true;

    /*
     * ensure_space can reallocate program->spaces, invalidating the source
     * entry pointer.  Copy the records first, then install them.
     */
    size_t count = source_entry->equation_len;
    bool watches_translations = source_entry->watches_translations;
    PettaProgramEquation *copy = cetta_malloc(sizeof(*copy) * count);
    memcpy(copy, source_entry->equations, sizeof(*copy) * count);
    PettaProgramSpace *destination_entry =
        petta_program_ensure_space(program, destination);
    if (!destination_entry) {
        free(copy);
        return false;
    }
    petta_program_space_replace_catalog(destination_entry, copy, count);
    if (watches_translations)
        destination_entry->watches_translations = true;
    return true;
}

bool petta_program_clone_space(
    PettaProgram *program, const Space *source, Space *destination) {
    /* The copy replaces the destination's records, whose space could not be
     * taken any more once the program's section is held. */
    CETTA_SCOPED_SPACES2(program_spaces,
        source, space_observation_mode(source),
        destination, space_observation_mode(destination));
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
    CETTA_SCOPED_SPACE_OBSERVE(program_space, destination);
    PETTA_PROGRAM_SECTION(program);
    return petta_program_copy_records(
        program, source, destination, true);
}

static bool petta_equation_lhs_matches(
    Atom *equation, SymbolId head) {
    Atom *lhs = NULL;
    if (!petta_rule_syntax_view(
            equation, CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_DIRECTIONAL,
            &lhs, NULL, NULL)) {
        return false;
    }
    Atom *lhs_head = lhs->expr.elems[0];
    return lhs_head->kind != ATOM_SYMBOL ||
           lhs_head->sym_id == head;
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
    if (!items) {
        items = cetta_malloc(lease->len * sizeof(*items));
        memcpy(items, lease->items, lease->len * sizeof(*items));
    }
    lease->storage = petta_equation_storage_take(items, lease->len);
    /* A private host array has no cache owner to retire it later. Its full
     * observation is owned by this lease; narrower projections may compact
     * immediately when they escape into a suspended choice. */
    lease->storage->retired = true;
    lease->items = items;
    lease->owned_items = NULL;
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
    Atom *executable = payload && record->translation
        ? record->translation->executable : equation;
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
    };
}

static bool petta_program_candidate_snapshot_lease_from_entry(
    PettaProgram *program,
    const PettaProgramSpace *entry,
    PettaProgramSpace *publication_authority,
    bool admit_local_execution_payload, unsigned admitted_forms,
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
    if (!space_read_token_matches_live_space(source, space) ||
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
        if (!space_rule_cursor_init(
                space, head, admitted_forms, &cursor))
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
        space_read_token_matches_live_space(source, space) &&
        petta_program_candidate_snapshot_key_matches_live_space(key, space) &&
        petta_program_space_store_candidate_snapshot_take(
            publication_authority, head, source, key, items, length, via_alias)) {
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
    }
    return true;
}

bool petta_program_candidate_snapshot_lease_profiled(
    PettaProgram *program, Space *space, SymbolId head,
    PettaCandidateSnapshotLease *lease,
    PettaCandidateSnapshotStats *stats) {
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    /* A live Space is the source of truth.  Shared mutable catalogs are
       optimization evidence, so concurrent workers may read only an
       explicitly captured immutable revision view. */
    space = space_theory_source(space);
    PettaProgramSpace *entry =
        program && !cetta_shared_transition_scope_active()
            ? petta_program_find_space(program, space)
            : NULL;
    if (!petta_program_revalidate_plans(program, entry, head))
        return false;
    return petta_program_candidate_snapshot_lease_from_entry(
        program, entry, entry, true, petta_program_rule_forms(program), space, head, lease, stats);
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
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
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
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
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
    uint64_t clock = space_global_program_epoch();
    if (bucket->inner_clock == clock && bucket->inner_data == bucket->inner_len)
        return true;
    /* A name inside a pattern can have become a function since. While the
     * callable names are the same, only new names have to be looked at. */
    PettaCallabilityDomain local = {0};
    const PettaCallabilityDomain *domain = NULL;
    bool ok = petta_program_callability_view(program, &local, &domain);
    bool same = ok && bucket->inner_reading == program->callability_readings &&
        bucket->inner_callable == domain->named_len && !domain->admits_any_head;
    for (size_t i = same ? bucket->inner_data : 0u; ok && i < bucket->inner_len; i++)
        ok = !petta_callability_admits(domain, bucket->inner[i]);
    if (ok) {
        bucket->inner_clock = clock;
        bucket->inner_data = bucket->inner_len;
        bucket->inner_reading = program->callability_readings;
        bucket->inner_callable = domain->named_len;
    }
    free(local.named_heads);
    return ok;
}

bool petta_program_call_rules(PettaProgram *program, Space *space, Atom *call,
        CettaRuleDescriptor *rules, size_t capacity, size_t *count) {
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    PettaProgramSpace *entry = NULL;
    PettaProgramHeadBucket *bucket = petta_program_large_function(
        program, space, atom_head_symbol_id(call), &entry);
    return bucket && petta_program_bucket_rules(
        program, space, entry, bucket, call, rules, capacity, count);
}

bool petta_program_call_candidate_lease(PettaProgram *program, Space *space,
        Atom *call, PettaCandidateSnapshotLease *lease) {
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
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
    uint64_t clock = space_global_program_epoch();
    bool stale = false;
    for (size_t i = 0u; i < count; i++)
        stale |= program->revalidate_plans && (records[i]->prepare_on_entry ||
            records[i]->plan_program_epoch != clock);
    if (stale) {
        PettaCallabilityDomain local = {0};
        const PettaCallabilityDomain *domain = NULL;
        bool ok = petta_program_callability_view(program, &local, &domain);
        for (size_t i = 0u; ok && i < count; i++) {
            const PettaPlanNode *fresh = NULL;
            ok = petta_program_check_record_plan(
                program, domain, records[i], clock, &fresh);
            if (!fresh)
                continue;
            records[i]->plan = fresh;
            records[i]->plan_program_epoch = clock;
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
        .items = items, .len = count, .owned_items = items};
    return true;
}

bool petta_rule_snapshot_lease(Space *space, SymbolId head, unsigned admitted_forms,
    PettaCandidateSnapshotLease *lease) {
    return petta_program_candidate_snapshot_lease_from_entry(NULL, NULL, NULL, false,
        admitted_forms, space, head, lease, NULL);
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
            NULL, &projection->view->catalog, NULL, false, projection->view->admitted_rule_forms,
            space, head, lease, stats);
    }
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PETTA_PROGRAM_REVISION_VIEW_QUERY_STALE_FALLBACK);
    return petta_program_candidate_snapshot_lease_from_entry(
        NULL, NULL, NULL, false, projection && projection->view
            ? projection->view->admitted_rule_forms : CETTA_RULE_SYNTAX_ORDINARY,
        space, head, lease, stats);
}

bool petta_program_revision_view_source_candidate_lease(
        const PettaProgramRevisionProjection *projection,
        Space *space, SymbolId head,
        PettaCandidateSnapshotLease *lease,
        PettaCandidateSnapshotStats *stats) {
    if (!petta_program_revision_projection_current(
            projection, space) ||
        projection->target.space !=
            projection->view->source_equation_token.space ||
        projection->target.instance_id !=
            projection->view->source_equation_token.instance_id ||
        projection->target.equation_revision !=
            projection->view->source_equation_token.equation_revision) {
        if (lease)
            memset(lease, 0, sizeof(*lease));
        if (stats)
            memset(stats, 0, sizeof(*stats));
        return false;
    }
    return petta_program_candidate_snapshot_lease_from_entry(
        NULL, &projection->view->catalog, NULL, true, projection->view->admitted_rule_forms,
        space, head, lease, stats);
}

bool petta_program_candidate_snapshot_profiled(
    PettaProgram *program, Space *space, SymbolId head,
    PettaEquationCandidate **candidates, size_t *candidate_count,
    PettaCandidateSnapshotStats *stats) {
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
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
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
    PETTA_PROGRAM_SECTION(program);
    return petta_program_candidate_snapshot_profiled(
        program, space, head, candidates, candidate_count, NULL);
}

bool petta_program_equation_snapshot(
    PettaProgram *program, Space *space,
    Atom ***equations, size_t *equation_count) {
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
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
        atom->kind != ATOM_EXPR || atom->expr.len != 3u ||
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
            binding->expr.len != 2u || !binding_plan ||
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
            branch->expr.len != 2u || !branch_plan ||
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
    if (cetta_gslt_prepared_intrinsic_program(head, arity, NULL,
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
    if (head == g_builtin_syms.quote ||
        head == g_builtin_syms.return_text) {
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
    return ids->table &&
           (head == ids->empty ||
            head == ids->member ||
            head == ids->last ||
            head == ids->reverse ||
            head == ids->min ||
            head == ids->max);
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
    SymbolId head = call->expr.elems[0]->sym_id;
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
            space_theory_reads_note(reads, atom->expr.elems[0]->sym_id);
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
            atom->expr.elems[0]->sym_id;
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
        bool opaque = false;
        bool primitive = reading == PETTA_SAFETY_OBSERVABLE
            ? petta_table_safety_operation_is_silent(atom, &opaque)
            : petta_table_safety_primitive(call_head, atom->expr.len - 1u,
                                           native_observers, &opaque) ||
              (reading == PETTA_SAFETY_PROGRAM_EFFECTS &&
               petta_table_safety_spares_program(call_head));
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
        if (!primitive && reading == PETTA_SAFETY_PROGRAM_EFFECTS &&
            petta_table_safety_writes_data_atom(call_head, atom)) {
            /* The atom is stored as written. Only its space runs. */
            end = 2u;
        } else if (!primitive && (petta_program_head_is_intrinsic(call_head) ||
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
            lhs_head->sym_id != relation.head) {
            continue;
        }
        saw_matching_equation = true;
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
    CETTA_SCOPED_SPACE_OBSERVE(relation_safety_observation, space);
    PETTA_PROGRAM_SECTION(program);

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
            if (space_theory_token_eq(entry->program, program_token) &&
                entry->native_observers == native_observers) {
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
    bool transient = false;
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
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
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
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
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
        ? petta_semantics_form(head->sym_id) : PETTA_FORM_NONE;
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
        head->kind == ATOM_SYMBOL && head->sym_id == g_builtin_syms.let_star) {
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
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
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
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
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
    SymbolId head = call->expr.elems[0]->sym_id;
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

bool petta_program_unplanned_term_effect_free(
    PettaProgram *program, Space *space, Atom *term) {
    CETTA_SCOPED_SPACE_OBSERVE(program_space, space);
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
        /* An unplanned occurrence has no dispatch guard. A dynamically
         * selected head here cannot justify automatic reuse. */
        safe = petta_table_safety_push_node(
                   &nodes, &node_len, &node_cap, term, plan) &&
            petta_table_safety_scan_nodes(
                &nodes, &node_len, &node_cap, (PettaTableSafetyRelation){0},
                native_observers, PETTA_SAFETY_EFFECTS, &relations, &relation_len,
                &relation_cap, &guarded_dynamic, NULL,
                petta_table_safety_trace_enabled(), NULL) &&
            !guarded_dynamic;
        for (size_t index = 0u; safe && index < relation_len; index++)
            safe = petta_program_relation_safety(program, space,
                       relations[index].head, relations[index].arity) !=
                   PETTA_RELATION_SAFETY_UNSAFE;
        free(nodes);
        free(relations);
    }
    arena_free(&plans);
    return safe;
}
