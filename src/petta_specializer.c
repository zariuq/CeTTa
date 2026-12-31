#include "term_canon.h"
#include "petta_specializer.h"

#include "eval.h"
#include "fixpoint.h"
#include "symbol_index.h"
#include "subst_tree.h"
#include "grounded.h"
#include "match.h"
#include "petta_semantics.h"
#include "shared_transition.h"
#include "petta_type_policy.h"
#include "stats.h"
#include "symbol.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
#include <limits.h>

typedef struct {
    SpaceTheoryToken token;
    uint64_t module_epoch;
    size_t parent;
    uint32_t edge;
} PettaObservedProgram;
struct PettaProgramReadBarrier {
    unsigned references;
    PettaObservedProgram *members;
    size_t len,capacity;
    struct PettaProgramReadBarrier *next;
};
static pthread_mutex_t program_read_lock=PTHREAD_MUTEX_INITIALIZER;
static PettaProgramReadBarrier *program_reads;
static atomic_size_t program_read_count;

static bool program_read_member(PettaProgramReadBarrier *barrier,const Space *space,
        size_t parent,uint32_t edge) {
    if (!space) return true;
    uint64_t instance=space_instance_id(space);if (!instance) return false;
    for (size_t i=0;i<barrier->len;i++) if (barrier->members[i].token.space==space &&
            barrier->members[i].token.instance_id==instance) return true;
    if (barrier->len==barrier->capacity) {
        size_t capacity=barrier->capacity ? barrier->capacity*2 : 8;
        if (capacity<barrier->capacity || capacity>SIZE_MAX/sizeof(*barrier->members)) return false;
        void *members=realloc(barrier->members,capacity*sizeof(*barrier->members));
        if (!members) return false;
        barrier->members=members;barrier->capacity=capacity;
    }
    barrier->members[barrier->len++]=(PettaObservedProgram){
        .token=space_theory_token(space),.module_epoch=space->module_dependency_epoch,
        .parent=parent,.edge=edge};return true;
}
PettaProgramReadBarrier *petta_program_read_barrier_new(const Space *root) {
    if (!root) return NULL;
    CETTA_SCOPED_SHARED_TRANSITION(program_read_capture);
    PettaProgramReadBarrier *barrier=calloc(1,sizeof(*barrier));
    if (!barrier) return NULL;
    bool valid=program_read_member(barrier,root,SIZE_MAX,UINT32_MAX);
    for (size_t i=0;valid && i<barrier->len;i++) {
        const Space *space=barrier->members[i].token.space;
        valid=program_read_member(barrier,space->overlay_base,i,UINT32_MAX);
        for (uint32_t d=0;valid && d<space->dep_count;d++) valid=program_read_member(barrier,space->deps[d],i,d);
    }
    if (!valid) { free(barrier->members);free(barrier);return NULL; }
    barrier->references=1;
    pthread_mutex_lock(&program_read_lock);barrier->next=program_reads;program_reads=barrier;
    atomic_fetch_add_explicit(&program_read_count,1,memory_order_release);
    pthread_mutex_unlock(&program_read_lock);
    return barrier;
}
bool petta_program_read_barrier_retain(PettaProgramReadBarrier *barrier) {
    if (!barrier) return false;
    pthread_mutex_lock(&program_read_lock);
    bool valid=barrier->references && barrier->references<UINT_MAX;
    if (valid) barrier->references++;
    pthread_mutex_unlock(&program_read_lock);return valid;
}
void petta_program_read_barrier_free(PettaProgramReadBarrier *barrier) {
    if (!barrier) return;
    pthread_mutex_lock(&program_read_lock);
    if (!barrier->references) abort();
    bool last=!--barrier->references;
    if (last) {
        PettaProgramReadBarrier **slot=&program_reads;
        while (*slot && *slot!=barrier) slot=&(*slot)->next;
        if (!*slot) abort();
        *slot=barrier->next;
        atomic_fetch_sub_explicit(&program_read_count,1,memory_order_release);
    }
    pthread_mutex_unlock(&program_read_lock);
    if (last) { free(barrier->members);free(barrier); }
}
bool petta_program_read_barrier_active(const Space *space) {
    if (!space || !atomic_load_explicit(&program_read_count,memory_order_acquire)) return false;
    uint64_t instance=space_instance_id(space);bool found=false;
    pthread_mutex_lock(&program_read_lock);
    for (const PettaProgramReadBarrier *barrier=program_reads;barrier && !found;barrier=barrier->next)
        for (size_t i=0;i<barrier->len;i++) if (barrier->members[i].token.space==space &&
            barrier->members[i].token.instance_id==instance) { found=true;break; }
    pthread_mutex_unlock(&program_read_lock);return found;
}
bool petta_program_read_barrier_current(const PettaProgramReadBarrier *barrier,const Space *root) {
    if (!barrier || !barrier->len || !root) return false;
    CETTA_SCOPED_SHARED_TRANSITION(program_read_validation);
    for (size_t i=0;i<barrier->len;i++) {
        const PettaObservedProgram *member=&barrier->members[i];const Space *live=root;
        if (i) {
            /* The parent was reached from the live root and validated earlier
             * in this walk. Follow its current edge before touching a child;
             * a saved child identity alone is never safe to dereference. */
            if (member->parent>=i) return false;
            const Space *parent=barrier->members[member->parent].token.space;
            if (member->edge==UINT32_MAX) live=parent->overlay_base;
            else {
                if (member->edge>=parent->dep_count) return false;
                live=parent->deps[member->edge];
            }
        }
        if (!space_theory_token_matches_live_space(member->token,live) ||
                member->module_epoch!=live->module_dependency_epoch) return false;
    }
    return true;
}
void petta_program_read_barrier_storage(const PettaProgramReadBarrier *barrier,CettaStorageCensus *census) {
    if (barrier && cetta_storage_object(census,barrier,sizeof(*barrier),CETTA_STORAGE_BLOCK))
        cetta_storage_array(census,barrier->members,barrier->capacity,sizeof(*barrier->members),0);
}

typedef struct {
    Atom **items;
    size_t len;
    size_t cap;
} PettaAtomVector;

typedef struct {
    VarId variable;
    Atom *value;
    CettaExprIndex *path;
    size_t path_len;
    /* The path is a position in the equation's head pattern.  It is also a
     * position in every call that pattern matches only when it crosses no
     * `cons` pattern: a list the call passes as a flat expression keeps its
     * head at another position than the pattern's cell does. */
    bool positional;
    bool fingerprint_known;
    uint64_t fingerprint;
} PettaSpecializationBinding;

typedef struct {
    PettaSpecializationBinding *items;
    size_t len;
    size_t cap;
} PettaSpecializationBindings;

typedef struct {
    Atom *atom;
    PettaSpecializerPatternNode *pattern;
    const PettaPlanNode *rhs_plan;
} PettaSpecializationArtifact;

struct PettaSpecializerPatternNode {
    struct PettaSpecializerPatternNode *children;
    CettaExprLen child_count;
    bool structural;
    /* Of a root: how many records hold it besides the first one. */
    uint32_t holders;
};

typedef struct {
    Space *space;
    uint64_t space_instance;
    PettaProgram *program;
    SymbolId source;
    SymbolId specialized;
    /* What the name stands for (PettaDerivation), and with it, for a lifted
     * relation, how its calls are taken apart. */
    const PettaSpecializationBinding *selectors;
    size_t selector_len;
    /* The equations and types that the space holds for the relation, once
     * the record is productive or withdrawn. */
    PettaSpecializationArtifact *artifacts;
    size_t artifact_len;
    size_t artifact_cap;
    bool productive;
    bool negative;
    /* The heads whose equations let the specialization call a selected
     * callee directly, since none of them raises; a change to any of them
     * invalidates it. */
    SymbolId *direct_dependencies;
    size_t direct_dependency_len;
    size_t direct_dependency_cap;
    /* The program's equation revision when the direct calls were checked. */
    uint64_t direct_revision;
    /* A closure shape's record (petta_specializer_first_sight): a ring of
     * the fingerprints of the shape's values seen once, whose second
     * sighting specializes that value. */
    uint64_t *sightings;
    uint32_t sighting_len;
    uint32_t sighting_next;
    /* A lifted relation (petta_materialize_lifted): its selectors are closure
     * shapes, each at one argument position, and its head takes the parts
     * their holes stand for there instead of the closure.  It stands for the
     * source's calls of this one arity. */
    bool lifted;
    CettaExprLen lifted_arity;
    /* Arena holding the relation's persistent equations. */
    Arena *persistent;
    /* The program has changed since the relation was derived.  Its artifacts
     * are now the equations that give a call of it back to the source
     * (petta_give_calls_back), and no call is prepared to run it. */
    bool withdrawn;
} PettaSpecializationRecord;

struct PettaSpecializationRecords {
    PettaSpecializationRecord *items;
    size_t len;
    size_t cap;
};

typedef struct {
    SymbolId *items;
    size_t len;
    size_t cap;
} PettaSymbolVector;

typedef struct {
    VarId *items;
    size_t len;
    size_t cap;
} PettaVarVector;

typedef enum {
    PETTA_RELATION_RELEVANCE_UNKNOWN = 0,
    PETTA_RELATION_RELEVANCE_IRRELEVANT,
    PETTA_RELATION_RELEVANCE_POSSIBLE,
    PETTA_RELATION_RELEVANCE_CERTAIN,
    /* A first call inspected only its arguments. The next may inspect the relation. */
    PETTA_RELATION_RELEVANCE_ASKED,
} PettaRelationRelevance;

typedef struct {
    Atom *source;
    Atom *derived;
    PettaSpecializerPatternNode *pattern;
    uint32_t depth;
} PettaPatternBuildItem;

typedef struct {
    PettaPatternBuildItem *items;
    size_t len;
    size_t cap;
} PettaPatternBuildStack;

typedef struct {
    PettaSpecializerPatternNode **items;
    size_t len;
    size_t cap;
} PettaPatternNodeVector;

typedef struct {
    Atom *atom;
    size_t parent;
    CettaExprIndex edge;
    size_t depth;
} PettaPathSearchItem;

typedef struct {
    PettaPathSearchItem *items;
    size_t len;
    size_t cap;
} PettaPathSearch;

typedef struct {
    char *bytes;
    size_t len;
    size_t cap;
} PettaStringBuilder;

typedef struct PettaSpecializerSemanticCache
    PettaSpecializerSemanticCache;

/* Hole identities belong to a formal argument position. Two positions
 * may receive equal closures today and different captures tomorrow. */
typedef struct {
    CettaExprIndex position;
    Atom *value;
    Atom *shape;
} PettaShapeMemo;

typedef struct {
    Space *space;
    PettaProgram *program;
    Arena *persistent;
    Arena scratch;
    /* Bindings and candidates retain the shapes across scratch resets. */
    Arena shapes;
    bool shapes_ready;
    PettaShapeMemo *shape_memo;
    size_t shape_memo_len;
    size_t shape_memo_cap;
    PettaSpecializerSemanticCache *semantic_cache;
    SymbolId *visiting;
    size_t visiting_len;
    size_t visiting_cap;
    uint32_t depth;
    bool capacity;
    bool invalidated;
    bool declined;
} PettaSpecializerContext;

static void petta_specializer_context_free(PettaSpecializerContext *context) {
    arena_free(&context->scratch);
    if (context->shapes_ready)
        arena_free(&context->shapes);
    free(context->shape_memo);
}

typedef struct {
    bool eligible;
    bool productive;
    bool filtered;
    bool relation_filtered;
    bool relevance_bounded;
    SymbolId specialized;
} PettaSpecializationAnalysis;

static _Thread_local PettaSpecializationRecords
    g_petta_specializations = {0};
/* In a worker, the records of the thread that waits for it. */
static _Thread_local const PettaSpecializationRecords *g_petta_lent;

enum {
    PETTA_CALLABLE_CACHE_SLOTS = 4096,
    PETTA_NAMED_ARITY_CACHE_SLOTS = 256,
    PETTA_RELATION_RELEVANCE_CACHE_SLOTS = 2048,
    PETTA_RELATION_RELEVANCE_CACHE_WAYS = 4,
    PETTA_RELATION_RELEVANCE_CACHE_BANKS =
        PETTA_RELATION_RELEVANCE_CACHE_SLOTS /
        PETTA_RELATION_RELEVANCE_CACHE_WAYS,
    PETTA_QUERY_FOREST_CACHE_SLOTS = 1024,
    PETTA_QUERY_FOREST_ARITY_CAP = 8,
};

enum {
    PETTA_SYMBOL_CALLABLE = 1u,
};

typedef struct {
    uint64_t generation;
    SymbolId symbol;
    uint8_t classification;
    bool used;
} PettaCallableCacheSlot;

typedef struct {
    uint64_t generation;
    SymbolId symbol;
    CettaExprLen supplied;
    PeTTaNamedArity arity;
    bool used;
} PettaNamedArityCacheSlot;

/* What the program says about symbols (callability, named arities): it
 * reads the space's equations and declarations and the registries of
 * builtins, imports and foreign functions, so it is the program's while the
 * program clock (space_global_program_epoch) has not moved. */
struct PettaSpecializerSemanticCache {
    Space *space;
    uint64_t space_instance;
    uint64_t program_epoch;
    const SymbolTable *symbols;
    uint64_t symbol_table_instance;
    unsigned admitted_forms;
    bool mixed_index;
    /* Invalidation stamps the cache rather than clearing it: a slot is live
     * only when its generation equals the cache generation, so a key change
     * costs one increment instead of zeroing every slot. */
    uint64_t generation;
    PettaCallableCacheSlot callable[PETTA_CALLABLE_CACHE_SLOTS];
    PettaNamedArityCacheSlot
        named_arity[PETTA_NAMED_ARITY_CACHE_SLOTS];
};

/* The program a relevance fact was read from: the space, and the program
 * clock when it was read.  Relevance reads equations, declarations and
 * callability, never data, so a data mutation leaves a stored fact live and
 * every program change retires it. */
typedef struct {
    const Space *space;
    uint64_t space_instance;
    uint64_t program_epoch;
} PettaRelevanceProgram;

typedef struct {
    PettaRelevanceProgram program;
    uint64_t symbol_table_instance;
    SymbolId source;
    PettaRelationRelevance relevance;
    uint64_t generation;
} PettaRelationRelevanceCacheSlot;

static _Thread_local PettaRelationRelevanceCacheSlot
    g_petta_relation_relevance_cache[
        PETTA_RELATION_RELEVANCE_CACHE_SLOTS];
/* Two recency bits per way. Unfilled ways start at zero; filling a bank
 * gives its four live entries distinct ranks, from oldest (0) to newest (3). */
static _Thread_local uint8_t g_petta_relation_relevance_recency[
    PETTA_RELATION_RELEVANCE_CACHE_BANKS];

_Static_assert(PETTA_RELATION_RELEVANCE_CACHE_WAYS == 4 &&
               PETTA_RELATION_RELEVANCE_CACHE_SLOTS ==
                   PETTA_RELATION_RELEVANCE_CACHE_BANKS *
                   PETTA_RELATION_RELEVANCE_CACHE_WAYS &&
               (PETTA_RELATION_RELEVANCE_CACHE_BANKS &
                (PETTA_RELATION_RELEVANCE_CACHE_BANKS - 1u)) == 0u,
               "bounded relevance banks require four ways and power-of-two banks");

typedef struct {
    Space *space;
    uint64_t space_instance;
    uint64_t environment;
    uint64_t argument_shape;
    SymbolId source;
    uint8_t result;
    CettaExprLen arity;
    uint64_t generation;
} PettaQueryForestCacheSlot;

static _Thread_local PettaQueryForestCacheSlot
    g_petta_query_forest_cache[PETTA_QUERY_FOREST_CACHE_SLOTS];
static _Thread_local uint64_t g_petta_admission_cache_generation = 1u;
static _Thread_local PettaSpecializerSemanticCache
    g_petta_semantic_cache;

static bool petta_atom_vector_push(
    PettaAtomVector *vector, Atom *atom);
static void petta_remove_record_at(size_t index);

/* An equation or a type derived from those the space holds: it says nothing
 * they do not say, under a name no program spells. */
static bool petta_specializer_admit_derived(
    PettaSpecializerContext *context, Atom *derived) {
    CETTA_SCOPED_THEORY_KEPT(derivation);
    return space_admit_atom(context->space, context->persistent, derived);
}

static bool petta_specializer_trace_enabled(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *value =
            getenv("CETTA_PETTA_SPECIALIZER_TRACE");
        enabled =
            value && value[0] != '\0' &&
            !(value[0] == '0' && value[1] == '\0')
                ? 1 : 0;
    }
    return enabled == 1;
}

static bool petta_specializer_route_cache_enabled(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *value =
            getenv("CETTA_PETTA_SPECIALIZER_ROUTE_CACHE");
        enabled = !value ||
                  (strcmp(value, "0") != 0 &&
                   strcmp(value, "false") != 0 &&
                   strcmp(value, "off") != 0);
    }
    return enabled != 0;
}

static bool petta_specializer_semantic_cache_mixed_index_enabled(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *value = getenv(
            "CETTA_PETTA_SPECIALIZER_SEMANTIC_CACHE_LEGACY_INDEX");
        enabled = (!value || value[0] == '\0' ||
                   strcmp(value, "0") == 0 ||
                   strcmp(value, "false") == 0 ||
                   strcmp(value, "off") == 0) ? 1 : 0;
    }
    return enabled != 0;
}

static bool petta_specializer_relevance_filter_enabled(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *value = getenv(
            "CETTA_PETTA_SPECIALIZER_RELEVANCE_FILTER");
        enabled = !value ||
                  (strcmp(value, "0") != 0 &&
                   strcmp(value, "false") != 0 &&
                   strcmp(value, "off") != 0);
    }
    return enabled == 1;
}

static bool petta_specializer_relation_prefilter_enabled(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *reference = getenv(
            "CETTA_PETTA_SPECIALIZER_RELATION_PREFILTER_REFERENCE");
        enabled = !reference || strcmp(reference, "1") != 0;
    }
    return enabled != 0;
}

static void petta_specializer_trace_atom(
    const char *label, Atom *atom) {
    if (!petta_specializer_trace_enabled())
        return;
    fputs("[petta-specializer] ", stderr);
    fputs(label, stderr);
    if (atom)
        atom_print(atom, stderr);
    else
        fputs("<null>", stderr);
    fputc('\n', stderr);
}

static void petta_specializer_trace_variables(Atom *root) {
    if (!petta_specializer_trace_enabled() || !root)
        return;
    PettaAtomVector stack = {0};
    if (!petta_atom_vector_push(&stack, root))
        return;
    fputs("[petta-specializer] variables:", stderr);
    while (stack.len > 0u) {
        Atom *atom = stack.items[--stack.len];
        if (atom->kind == ATOM_VAR) {
            fprintf(
                stderr, " %s=%" PRIu64,
                atom_symbol_current_id(atom) == SYMBOL_ID_NONE
                    ? "<structural>"
                    : atom_symbol_bytes(atom),
                atom->var_id.base);
            continue;
        }
        if (atom->kind != ATOM_EXPR)
            continue;
        for (CettaExprIndex index = atom->expr.len;
             index > 0u; index--) {
            if (!petta_atom_vector_push(
                    &stack, atom->expr.elems[index - 1u])) {
                free(stack.items);
                fputs(" <capacity>\n", stderr);
                return;
            }
        }
    }
    free(stack.items);
    fputc('\n', stderr);
}

static bool petta_reserve(
    void **items, size_t *capacity, size_t needed,
    size_t width) {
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

static bool petta_atom_vector_push(
    PettaAtomVector *vector, Atom *atom) {
    if (!vector || !atom ||
        !petta_reserve(
            (void **)&vector->items, &vector->cap,
            vector->len + 1u, sizeof(*vector->items))) {
        return false;
    }
    vector->items[vector->len++] = atom;
    return true;
}

static bool petta_symbol_vector_push_unique(
    PettaSymbolVector *vector, SymbolId symbol) {
    if (!vector || symbol == SYMBOL_ID_NONE)
        return false;
    for (size_t index = 0u; index < vector->len; index++) {
        if (vector->items[index] == symbol)
            return true;
    }
    if (!petta_reserve(
            (void **)&vector->items, &vector->cap,
            vector->len + 1u, sizeof(*vector->items))) {
        return false;
    }
    vector->items[vector->len++] = symbol;
    return true;
}

static bool petta_var_vector_contains(
    const PettaVarVector *vector, VarId variable) {
    if (!vector || var_id_is_none(variable))
        return false;
    for (size_t index = 0u; index < vector->len; index++) {
        if (var_id_eq(vector->items[index], variable))
            return true;
    }
    return false;
}

static bool petta_var_vector_push_unique(
    PettaVarVector *vector, VarId variable) {
    if (!vector || var_id_is_none(variable))
        return false;
    if (petta_var_vector_contains(vector, variable))
        return true;
    if (!petta_reserve(
            (void **)&vector->items, &vector->cap,
            vector->len + 1u, sizeof(*vector->items))) {
        return false;
    }
    vector->items[vector->len++] = variable;
    return true;
}

static void petta_pattern_free(
    PettaSpecializerPatternNode *root) {
    if (!root)
        return;
    if (root->holders > 0u) {
        root->holders--;
        return;
    }
    PettaPatternNodeVector nodes = {0};
    if (!petta_reserve(
            (void **)&nodes.items, &nodes.cap, 1u,
            sizeof(*nodes.items))) {
        free(root);
        return;
    }
    nodes.items[nodes.len++] = root;
    for (size_t cursor = 0u; cursor < nodes.len; cursor++) {
        PettaSpecializerPatternNode *node = nodes.items[cursor];
        if (!node->children)
            continue;
        if (!petta_reserve(
                (void **)&nodes.items, &nodes.cap,
                nodes.len + (size_t)node->child_count,
                sizeof(*nodes.items))) {
            break;
        }
        for (CettaExprIndex index = 0u;
             index < node->child_count; index++) {
            nodes.items[nodes.len++] = &node->children[index];
        }
    }
    for (size_t index = nodes.len; index > 0u; index--)
        free(nodes.items[index - 1u]->children);
    free(nodes.items);
    free(root);
}

static PettaSpecializerPatternNode *petta_pattern_build(
    PettaSpecializerContext *context, Atom *source,
    Atom *derived, Bindings *selected) {
    if (!context || !source || !derived || !selected)
        return NULL;
    PettaSpecializerPatternNode *root =
        cetta_malloc(sizeof(*root));
    memset(root, 0, sizeof(*root));
    PettaPatternBuildStack stack = {0};
    if (!petta_reserve(
            (void **)&stack.items, &stack.cap, 1u,
            sizeof(*stack.items))) {
        free(root);
        context->capacity = true;
        return NULL;
    }
    stack.items[stack.len++] = (PettaPatternBuildItem){
        .source = source,
        .derived = derived,
        .pattern = root,
    };
    bool saw_structural = false;
    bool ok = true;
    while (stack.len > 0u && ok) {
        PettaPatternBuildItem item =
            stack.items[--stack.len];
        if (!item.derived || item.depth > 2048u) {
            ok = false;
            break;
        }
        if (item.source &&
            item.source->kind == ATOM_EXPR &&
            item.source->expr.len > 0u &&
            item.source->expr.elems[0]->kind == ATOM_VAR &&
            bindings_lookup_value_id(
                selected,
                item.source->expr.elems[0]->var_id).skeleton) {
            item.pattern->structural = true;
            saw_structural = true;
        }
        /* What marks a part is a variable of the source at its head. */
        if (item.derived->kind != ATOM_EXPR ||
            !item.source || !atom_has_vars(item.source))
            continue;
        item.pattern->child_count = item.derived->expr.len;
        if (item.pattern->child_count == 0u)
            continue;
        if (!cetta_expr_len_mul_fits_size(
                item.pattern->child_count,
                sizeof(*item.pattern->children)) ||
            !petta_reserve(
                (void **)&stack.items, &stack.cap,
                stack.len +
                    (size_t)item.pattern->child_count,
                sizeof(*stack.items))) {
            ok = false;
            break;
        }
        item.pattern->children = cetta_malloc(
            sizeof(*item.pattern->children) *
            (size_t)item.pattern->child_count);
        memset(
            item.pattern->children, 0,
            sizeof(*item.pattern->children) *
            (size_t)item.pattern->child_count);
        bool parallel =
            item.source &&
            item.source->kind == ATOM_EXPR &&
            item.source->expr.len ==
                item.derived->expr.len;
        for (CettaExprIndex index =
                 item.pattern->child_count;
             index > 0u; index--) {
            CettaExprIndex child = index - 1u;
            stack.items[stack.len++] =
                (PettaPatternBuildItem){
                    .source = parallel
                        ? item.source->expr.elems[child]
                        : NULL,
                    .derived =
                        item.derived->expr.elems[child],
                    .pattern =
                        &item.pattern->children[child],
                    .depth = item.depth + 1u,
                };
        }
    }
    free(stack.items);
    if (!ok) {
        context->capacity = true;
        petta_pattern_free(root);
        return NULL;
    }
    if (!saw_structural) {
        petta_pattern_free(root);
        return NULL;
    }
    return root;
}

static bool petta_binding_vector_push_unique(
    PettaSpecializationBindings *bindings,
    VarId variable, Atom *value,
    CettaExprIndex *path, size_t path_len, bool positional) {
    if (!bindings || !value || (!path && path_len > 0u))
        return false;
    for (size_t index = 0u; index < bindings->len; index++) {
        PettaSpecializationBinding *existing =
            &bindings->items[index];
        if (existing->path_len != path_len ||
            (path_len > 0u &&
             memcmp(
                 existing->path, path,
                 sizeof(*path) * path_len) != 0)) {
            continue;
        }
        if (atom_eq(existing->value, value)) {
            free(path);
            return true;
        }
        free(path);
        return false;
    }
    if (!petta_reserve(
            (void **)&bindings->items, &bindings->cap,
            bindings->len + 1u, sizeof(*bindings->items))) {
        free(path);
        return false;
    }
    bindings->items[bindings->len++] =
        (PettaSpecializationBinding){
            .variable = variable,
            .value = value,
            .path = path,
            .path_len = path_len,
            .positional = positional,
        };
    return true;
}

/* Whether a head-pattern path crosses a `cons` cell pattern. */
static bool petta_pattern_path_crosses_cons(
    Atom *pattern, const CettaExprIndex *path, size_t path_len) {
    Atom *node = pattern;
    for (size_t index = 0u; index < path_len; index++) {
        if (!node || node->kind != ATOM_EXPR ||
            path[index] >= node->expr.len)
            return true;
        Atom *head = node->expr.elems[0];
        if (head && head->kind == ATOM_SYMBOL &&
            (strcmp(symbol_bytes(g_symbols, atom_symbol_current_id(head)), "cons") == 0 ||
             strcmp(symbol_bytes(g_symbols, atom_symbol_current_id(head)), "cons-atom") == 0))
            return true;
        node = node->expr.elems[path[index]];
    }
    return false;
}

static bool petta_find_variable_path(
    Atom *root, VarId variable,
    CettaExprIndex **out_path, size_t *out_len) {
    if (out_path)
        *out_path = NULL;
    if (out_len)
        *out_len = 0u;
    if (!root || !out_path || !out_len)
        return false;
    PettaPathSearch search = {0};
    if (!petta_reserve(
            (void **)&search.items, &search.cap, 1u,
            sizeof(*search.items))) {
        return false;
    }
    search.items[search.len++] = (PettaPathSearchItem){
        .atom = root,
        .parent = SIZE_MAX,
    };
    size_t found = SIZE_MAX;
    for (size_t cursor = 0u;
         cursor < search.len && found == SIZE_MAX;
         cursor++) {
        PettaPathSearchItem *item = &search.items[cursor];
        if (item->atom->kind == ATOM_VAR &&
            var_id_eq(item->atom->var_id, variable)) {
            found = cursor;
            break;
        }
        if (item->atom->kind != ATOM_EXPR ||
            item->depth >= 2048u ||
            !atom_variable_bloom_may_contain(item->atom, variable)) {
            continue;
        }
        Atom *parent_atom = item->atom;
        size_t parent_depth = item->depth;
        if (!petta_reserve(
                (void **)&search.items, &search.cap,
                search.len +
                    (size_t)parent_atom->expr.len,
                sizeof(*search.items))) {
            free(search.items);
            return false;
        }
        for (CettaExprIndex index = 0u;
             index < parent_atom->expr.len; index++) {
            search.items[search.len++] =
                (PettaPathSearchItem){
                    .atom = parent_atom->expr.elems[index],
                    .parent = cursor,
                    .edge = index,
                    .depth = parent_depth + 1u,
                };
        }
    }
    if (found == SIZE_MAX) {
        free(search.items);
        return false;
    }
    size_t length = search.items[found].depth;
    CettaExprIndex *path = length > 0u
        ? cetta_malloc(sizeof(*path) * length)
        : NULL;
    size_t cursor = found;
    for (size_t index = length; index > 0u; index--) {
        path[index - 1u] = search.items[cursor].edge;
        cursor = search.items[cursor].parent;
    }
    free(search.items);
    *out_path = path;
    *out_len = length;
    return true;
}

static Atom *petta_atom_at_path(
    Atom *root, const CettaExprIndex *path,
    size_t path_len) {
    Atom *atom = root;
    for (size_t index = 0u; index < path_len; index++) {
        if (!atom || atom->kind != ATOM_EXPR ||
            path[index] >= atom->expr.len) {
            return NULL;
        }
        atom = atom->expr.elems[path[index]];
    }
    return atom;
}

static bool petta_string_append_span(
    PettaStringBuilder *builder, const char *bytes,
    size_t length) {
    if (!builder || (!bytes && length != 0u) ||
        length > SIZE_MAX - builder->len - 1u ||
        !petta_reserve(
            (void **)&builder->bytes, &builder->cap,
            builder->len + length + 1u, sizeof(char))) {
        return false;
    }
    if (length > 0u)
        memcpy(builder->bytes + builder->len, bytes, length);
    builder->len += length;
    builder->bytes[builder->len] = '\0';
    return true;
}

static bool petta_string_append(
    PettaStringBuilder *builder, const char *text) {
    return text &&
        petta_string_append_span(builder, text, strlen(text));
}

/* A selected value that needs a longer name is not specialized for: written
 * out, a value can be exponentially larger than it is. */
enum { PETTA_SPECIALIZATION_NAME_BYTES = 1u << 16u };

static bool petta_specialization_key_atom(
    PettaStringBuilder *builder, Arena *scratch,
    Atom *atom, uint32_t depth) {
    if (!builder || !scratch || !atom || depth > 256u ||
        builder->len > PETTA_SPECIALIZATION_NAME_BYTES)
        return false;
    Atom *base = NULL;
    Atom *arguments = NULL;
    if (petta_semantics_partial_view(atom, &base, &arguments)) {
        if (!petta_string_append(builder, "partial(") ||
            !petta_specialization_key_atom(
                builder, scratch, base, depth + 1u) ||
            !petta_string_append(builder, ",[")) {
            return false;
        }
        for (CettaExprIndex index = 0u;
             index < arguments->expr.len; index++) {
            if ((index > 0u &&
                 !petta_string_append(builder, ",")) ||
                !petta_specialization_key_atom(
                    builder, scratch,
                    arguments->expr.elems[index],
                    depth + 1u)) {
                return false;
            }
        }
        return petta_string_append(builder, "])");
    }
    if (atom->kind == ATOM_VAR)
        return petta_string_append(builder, "VAR");
    if (atom->kind == ATOM_SYMBOL) {
        return petta_string_append_span(
            builder, atom_symbol_bytes(atom),
            atom_symbol_length(atom));
    }
    if (atom->kind == ATOM_EXPR) {
        if (!petta_string_append(builder, "["))
            return false;
        for (CettaExprIndex index = 0u;
             index < atom->expr.len; index++) {
            if ((index > 0u &&
                 !petta_string_append(builder, ",")) ||
                !petta_specialization_key_atom(
                    builder, scratch,
                    atom->expr.elems[index], depth + 1u)) {
                return false;
            }
        }
        return petta_string_append(builder, "]");
    }
    if (atom->kind == ATOM_GROUNDED) {
        char scalar[128];
        int length = 0;
        switch (atom->ground.gkind) {
        case GV_INT:
            length = snprintf(
                scalar, sizeof(scalar), "%" PRId64,
                atom->ground.ival);
            break;
        case GV_FLOAT:
            length = cetta_format_float(
                scalar, sizeof(scalar), atom->ground.fval);
            break;
        case GV_BOOL:
            return petta_string_append(
                builder,
                atom->ground.bval ? "True" : "False");
        case GV_BIGINT:
            return petta_string_append(
                builder, atom_bigint_cstr(atom));
        case GV_RATIONAL:
            return petta_string_append(
                builder, atom_rational_cstr(atom));
        default:
            break;
        }
        if (length > 0 &&
            (size_t)length < sizeof(scalar)) {
            return petta_string_append_span(
                builder, scalar, (size_t)length);
        }
    }
    char *rendered = atom_to_parseable_string(scratch, atom);
    return rendered && petta_string_append(builder, rendered);
}

static bool petta_atom_contains_variable(
    Atom *root, VarId variable) {
    /* The occurrence summary can prove absence. A possible occurrence
     * still needs the exact scoped variable, including on a collision. */
    if (!atom_variable_bloom_may_contain(root, variable))
        return false;
    if (root->kind == ATOM_VAR)
        return var_id_eq(root->var_id, variable);
    PettaAtomVector stack = {0};
    if (!petta_atom_vector_push(&stack, root))
        return false;
    while (stack.len > 0u) {
        Atom *atom = stack.items[--stack.len];
        if (atom->kind == ATOM_VAR &&
            var_id_eq(atom->var_id, variable)) {
            free(stack.items);
            return true;
        }
        if (atom->kind != ATOM_EXPR)
            continue;
        for (CettaExprIndex index = 0u;
             index < atom->expr.len; index++) {
            Atom *child = atom->expr.elems[index];
            if (atom_variable_bloom_may_contain(child, variable) &&
                !petta_atom_vector_push(&stack, child)) {
                free(stack.items);
                return false;
            }
        }
    }
    free(stack.items);
    return false;
}

static bool petta_variable_is_direct_callable(
    Atom *root, VarId variable) {
    if (!root)
        return false;
    PettaAtomVector stack = {0};
    if (!petta_atom_vector_push(&stack, root))
        return false;
    while (stack.len > 0u) {
        Atom *atom = stack.items[--stack.len];
        if (atom->kind != ATOM_EXPR ||
            !atom_variable_bloom_may_contain(atom, variable))
            continue;
        if (atom->expr.len > 0u &&
            atom->expr.elems[0]->kind == ATOM_VAR &&
            var_id_eq(atom->expr.elems[0]->var_id, variable)) {
            free(stack.items);
            return true;
        }
        for (CettaExprIndex index = 0u;
             index < atom->expr.len; index++) {
            if (!petta_atom_vector_push(
                    &stack, atom->expr.elems[index])) {
                free(stack.items);
                return false;
            }
        }
    }
    free(stack.items);
    return false;
}

/* Whether `variable` heads an application in the pattern of a case.  PeTTa takes that
 * for data, and the name of a function that is written there for a call: a version of the
 * equation with the name in the variable's place would answer otherwise. */
static bool petta_variable_heads_case_pattern(Atom *root, VarId variable) {
    PettaAtomVector stack = {0};
    bool found = !petta_atom_vector_push(&stack, root);
    while (!found && stack.len > 0u) {
        Atom *atom = stack.items[--stack.len];
        if (atom->kind != ATOM_EXPR || !atom_variable_bloom_may_contain(atom, variable))
            continue;
        Atom *arms = atom->expr.len == 3u &&
                atom_head_symbol_id(atom) == g_builtin_syms.case_text
            ? atom->expr.elems[2] : NULL;
        for (CettaExprIndex index = 0u; !found && arms && arms->kind == ATOM_EXPR &&
             index < arms->expr.len; index++) {
            Atom *arm = arms->expr.elems[index];
            found = arm->kind == ATOM_EXPR && arm->expr.len == 2u &&
                petta_variable_is_direct_callable(arm->expr.elems[0], variable);
        }
        for (CettaExprIndex index = 0u; !found && index < atom->expr.len; index++)
            found = !petta_atom_vector_push(&stack, atom->expr.elems[index]);
    }
    free(stack.items);
    return found;
}

static PettaSpecializerSemanticCache *
petta_semantic_cache_prepare(
    Space *space) {
    if (!space || !g_symbols)
        return NULL;
    uint64_t space_instance = space_instance_id(space);
    uint64_t program_epoch = space_global_program_epoch();
    uint64_t symbol_table_instance =
        symbol_table_instance_id(g_symbols);
    unsigned forms = eval_admitted_rule_forms();
    if (g_petta_semantic_cache.space != space ||
        g_petta_semantic_cache.admitted_forms != forms ||
        g_petta_semantic_cache.space_instance != space_instance ||
        g_petta_semantic_cache.program_epoch != program_epoch ||
        g_petta_semantic_cache.symbols != g_symbols ||
        g_petta_semantic_cache.symbol_table_instance !=
            symbol_table_instance) {
        g_petta_semantic_cache.generation++;
        g_petta_semantic_cache.space = space;
        g_petta_semantic_cache.admitted_forms = forms;
        g_petta_semantic_cache.space_instance = space_instance;
        g_petta_semantic_cache.program_epoch = program_epoch;
        g_petta_semantic_cache.symbols = g_symbols;
        g_petta_semantic_cache.symbol_table_instance =
            symbol_table_instance;
        g_petta_semantic_cache.mixed_index =
            petta_specializer_semantic_cache_mixed_index_enabled();
    }
    return &g_petta_semantic_cache;
}

static uint8_t petta_symbol_classification_uncached(
    Space *space, Arena *scratch, SymbolId symbol) {
    if (!space || !scratch || symbol == SYMBOL_ID_NONE)
        return 0u;
    uint8_t classification = 0u;
    if (space_head_may_have_rules(space, symbol, eval_admitted_rule_forms()) ||
        is_grounded_op(symbol) ||
        petta_semantics_form(symbol) != PETTA_FORM_NONE) {
        return classification | PETTA_SYMBOL_CALLABLE;
    }
    CettaExprLen intrinsic = 0u;
    if (petta_semantics_intrinsic_partial_arity(
            symbol, &intrinsic)) {
        return classification | PETTA_SYMBOL_CALLABLE;
    }
    Atom **types = NULL;
    Atom *subject = atom_symbol_id(scratch, symbol);
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_DECLARED_TYPE_SPECIALIZER_CALLABLE);
    uint32_t count = space_declared_types(
        space, SPACE_TYPES_WRITTEN_DISTINCT, scratch, subject, &types);
    bool callable = false;
    for (uint32_t index = 0u; index < count; index++) {
        Atom *type = types[index];
        if (type && type->kind == ATOM_EXPR &&
            type->expr.len >= 2u &&
            atom_is_symbol_id(
                type->expr.elems[0],
                g_builtin_syms.arrow)) {
            callable = true;
            break;
        }
    }
    free(types);
    return classification | (callable ? PETTA_SYMBOL_CALLABLE : 0u);
}

/* Callability is a property of one admitted space state and symbol table,
 * not of an individual call.  Keep the ordinary evaluator authoritative and
 * memoize only this exact classification.  The process-wide mutation epoch
 * also covers an overlay whose base changes without changing the overlay's
 * own revision. */
static uint8_t petta_symbol_classification(
    PettaSpecializerContext *context, SymbolId symbol) {
    if (!context || !context->space ||
        symbol == SYMBOL_ID_NONE) {
        return 0u;
    }
    PettaSpecializerSemanticCache *cache =
        context->semantic_cache;
    if (!cache) {
        return petta_symbol_classification_uncached(
            context->space, &context->scratch, symbol);
    }
    uint32_t mixed = symbol * UINT32_C(2654435761);
    mixed ^= mixed >> 16u;
    size_t index = cache->mixed_index
        ? (size_t)mixed & (PETTA_CALLABLE_CACHE_SLOTS - 1u)
        : (size_t)symbol & (PETTA_CALLABLE_CACHE_SLOTS - 1u);
    PettaCallableCacheSlot *slot = &cache->callable[
        index];
    if (slot->used && slot->generation == cache->generation &&
        slot->symbol == symbol) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PETTA_SPECIALIZER_CALLABLE_CACHE_HIT);
        return slot->classification;
    }
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PETTA_SPECIALIZER_CALLABLE_CACHE_MISS);
    *slot = (PettaCallableCacheSlot){
        .generation = cache->generation,
        .symbol = symbol,
        .classification = petta_symbol_classification_uncached(
            context->space, &context->scratch, symbol),
        .used = true,
    };
    return slot->classification;
}

static bool petta_symbol_is_callable(
    PettaSpecializerContext *context, SymbolId symbol) {
    return (petta_symbol_classification(context, symbol) &
        PETTA_SYMBOL_CALLABLE) != 0u;
}

static PeTTaNamedArity petta_specializer_named_arity(
    PettaSpecializerContext *context, Atom *head,
    CettaExprLen supplied) {
    if (!context || !context->space || !head ||
        head->kind != ATOM_SYMBOL) {
        return (PeTTaNamedArity){0};
    }
    PettaSpecializerSemanticCache *cache =
        context->semantic_cache;
    if (!cache) {
        return petta_semantics_named_arity(
            context->space, &context->scratch, head, supplied, eval_admitted_rule_forms());
    }
    SymbolId symbol = atom_symbol_current_id(head);
    uint32_t mixed = symbol ^ (symbol >> 8u) ^
        (symbol >> 16u) ^ (symbol >> 24u);
    mixed = mixed * 33u + (uint32_t)supplied;
    size_t index = cache->mixed_index
        ? (size_t)mixed & (PETTA_NAMED_ARITY_CACHE_SLOTS - 1u)
        : ((size_t)symbol * 33u + (size_t)supplied) &
            (PETTA_NAMED_ARITY_CACHE_SLOTS - 1u);
    PettaNamedArityCacheSlot *slot =
        &cache->named_arity[index];
    if (slot->used && slot->generation == cache->generation &&
        slot->symbol == symbol && slot->supplied == supplied) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PETTA_SPECIALIZER_ARITY_CACHE_HIT);
        return slot->arity;
    }
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PETTA_SPECIALIZER_ARITY_CACHE_MISS);
    *slot = (PettaNamedArityCacheSlot){
        .generation = cache->generation,
        .symbol = symbol,
        .supplied = supplied,
        .arity = petta_semantics_named_arity(
            context->space, &context->scratch, head, supplied, cache->admitted_forms),
        .used = true,
    };
    return slot->arity;
}

static PettaRelevanceProgram petta_relevance_program(const Space *space) {
    return (PettaRelevanceProgram){
        .space = space,
        .space_instance = space ? space_instance_id(space) : 0u,
        .program_epoch = space_global_program_epoch(),
    };
}

static bool petta_relevance_program_eq(PettaRelevanceProgram left,
                                       PettaRelevanceProgram right) {
    return left.space == right.space &&
           left.space_instance == right.space_instance &&
           left.program_epoch == right.program_epoch;
}

static size_t petta_relation_relevance_cache_index(
    PettaRelevanceProgram program, SymbolId source) {
    uint64_t mixed =
        ((uint64_t)(uintptr_t)program.space >> 4u) ^
        (program.space_instance * UINT64_C(0x9e3779b97f4a7c15)) ^
        (program.program_epoch * UINT64_C(0xbf58476d1ce4e5b9)) ^
        ((uint64_t)source * UINT64_C(0x94d049bb133111eb));
    mixed ^= mixed >> 30u;
    mixed *= UINT64_C(0xbf58476d1ce4e5b9);
    mixed ^= mixed >> 27u;
    return (size_t)mixed &
           (PETTA_RELATION_RELEVANCE_CACHE_BANKS - 1u);
}

static void petta_relation_relevance_cache_touch(size_t bank, size_t way) {
    unsigned ranks = g_petta_relation_relevance_recency[bank];
    unsigned before = (ranks >> (2u * way)) & 3u;
    if (before == 3u)
        return;
    unsigned after = 0u;
    for (size_t index = 0u;
         index < PETTA_RELATION_RELEVANCE_CACHE_WAYS; index++) {
        unsigned rank = (ranks >> (2u * index)) & 3u;
        rank = index == way ? 3u : rank > before ? rank - 1u : rank;
        after |= rank << (2u * index);
    }
    g_petta_relation_relevance_recency[bank] = (uint8_t)after;
}

static bool petta_relation_relevance_cache_matches(
    const PettaRelationRelevanceCacheSlot *slot, uint64_t generation,
    PettaRelevanceProgram program, uint64_t symbol_instance, SymbolId source) {
    return slot->generation == generation && slot->source == source &&
           slot->symbol_table_instance == symbol_instance &&
           petta_relevance_program_eq(slot->program, program);
}

static bool petta_relation_relevance_cache_read(
    PettaRelevanceProgram program, SymbolId source,
    PettaRelationRelevance *relevance) {
    if (relevance)
        *relevance = PETTA_RELATION_RELEVANCE_UNKNOWN;
    if (!program.space || source == SYMBOL_ID_NONE || !relevance ||
        !g_symbols)
        return false;
    size_t bank = petta_relation_relevance_cache_index(program, source);
    PettaRelationRelevanceCacheSlot *slots =
        &g_petta_relation_relevance_cache[
            bank * PETTA_RELATION_RELEVANCE_CACHE_WAYS];
    uint64_t generation = g_petta_admission_cache_generation;
    uint64_t symbol_instance = symbol_table_instance_id(g_symbols);
    for (size_t way = 0u; way < PETTA_RELATION_RELEVANCE_CACHE_WAYS; way++) {
        if (petta_relation_relevance_cache_matches(
                &slots[way], generation, program, symbol_instance, source)) {
            *relevance = slots[way].relevance;
            petta_relation_relevance_cache_touch(bank, way);
            return true;
        }
    }
    return false;
}

static bool petta_relation_relevance_cache_lookup(
    PettaRelevanceProgram program, SymbolId source,
    PettaRelationRelevance *relevance) {
    if (!petta_relation_relevance_cache_read(program, source, relevance))
        return false;
    if (*relevance != PETTA_RELATION_RELEVANCE_ASKED)
        return true;
    *relevance = PETTA_RELATION_RELEVANCE_UNKNOWN;
    return false;
}

static void petta_relation_relevance_cache_store(
    PettaRelevanceProgram program, SymbolId source,
    PettaRelationRelevance relevance) {
    if (!program.space || source == SYMBOL_ID_NONE || !g_symbols ||
        (relevance != PETTA_RELATION_RELEVANCE_ASKED &&
         relevance != PETTA_RELATION_RELEVANCE_IRRELEVANT &&
         relevance != PETTA_RELATION_RELEVANCE_POSSIBLE &&
         relevance != PETTA_RELATION_RELEVANCE_CERTAIN)) {
        return;
    }
    size_t bank = petta_relation_relevance_cache_index(program, source);
    PettaRelationRelevanceCacheSlot *slots =
        &g_petta_relation_relevance_cache[
            bank * PETTA_RELATION_RELEVANCE_CACHE_WAYS];
    uint64_t generation = g_petta_admission_cache_generation;
    uint64_t symbol_instance = symbol_table_instance_id(g_symbols);
    size_t victim = 0u;
    unsigned oldest = PETTA_RELATION_RELEVANCE_CACHE_WAYS;
    unsigned ranks = g_petta_relation_relevance_recency[bank];
    bool vacant = false;
    for (size_t way = 0u; way < PETTA_RELATION_RELEVANCE_CACHE_WAYS; way++) {
        if (petta_relation_relevance_cache_matches(
                &slots[way], generation, program, symbol_instance, source)) {
            victim = way;
            break;
        }
        if (slots[way].generation != generation) {
            if (!vacant) {
                victim = way;
                vacant = true;
            }
        } else if (!vacant) {
            unsigned rank = (ranks >> (2u * way)) & 3u;
            if (rank < oldest) {
                victim = way;
                oldest = rank;
            }
        }
    }
    slots[victim] = (PettaRelationRelevanceCacheSlot){
        .program = program,
        .symbol_table_instance = symbol_instance,
        .source = source,
        .relevance = relevance,
        .generation = generation,
    };
    petta_relation_relevance_cache_touch(bank, victim);
}

static void petta_relation_relevance_cache_clear(void) {
    /* Preserve wholesale invalidation without writing every cold slot.
     * Before reusing a generation, erase both tables so old facts cannot
     * become live again. Zero remains reserved for an unused slot. */
    if (g_petta_admission_cache_generation == UINT64_MAX) {
        memset(g_petta_relation_relevance_cache, 0,
               sizeof(g_petta_relation_relevance_cache));
        memset(g_petta_relation_relevance_recency, 0,
               sizeof(g_petta_relation_relevance_recency));
        memset(g_petta_query_forest_cache, 0,
               sizeof(g_petta_query_forest_cache));
        g_petta_admission_cache_generation = 1u;
    } else {
        g_petta_admission_cache_generation++;
    }
}

/*
 * Argument-forest fact (Maranget 2008: constructor shape with holes).
 * Variables occupy one hole cell; symbols contribute only callability
 * and partial-constructor bits, never interned-closed identity of unique
 * copies.  An unknown cursor scope cannot certify absence of a supplier.
 * The live environment is the supplier class of each bound inventory
 * slot (root kind and head classification), or the ordinary binding-image
 * length when no dense inventory is present.  Bound-value pointers,
 * growth counters, and ordinary data-addition revisions are not the key:
 * isomorphic implication forests must hit across appends.  Equation and
 * type mutation still discard the table.  Eval heap and persistent intern
 * stay separate (Ershov; Filliâtre and Conchon).
 */
static uint64_t petta_forest_mix(uint64_t mixed, uint64_t value) {
    mixed ^= value * UINT64_C(0x9e3779b97f4a7c15);
    mixed ^= mixed >> 30u;
    mixed *= UINT64_C(0xbf58476d1ce4e5b9);
    mixed ^= mixed >> 27u;
    return mixed;
}

static uint64_t petta_forest_supplier_class(
        PettaSpecializerContext *context, const Atom *atom) {
    if (!atom)
        return UINT64_C(1);
    switch (atom->kind) {
    case ATOM_VAR:
        return UINT64_C(0x11);
    case ATOM_SYMBOL:
        return UINT64_C(0x22) |
            ((uint64_t)petta_symbol_classification(
                 context, atom_symbol_current_id(atom)) << 8);
    case ATOM_GROUNDED:
        return UINT64_C(0x33) | ((uint64_t)atom->ground.gkind << 8);
    case ATOM_EXPR: {
        if (atom->expr.len == 0u)
            return UINT64_C(0x44);
        Atom *head = atom->expr.elems ? atom->expr.elems[0] : NULL;
        uint8_t classification = 0u;
        if (head && head->kind == ATOM_SYMBOL)
            classification = petta_symbol_classification(
                context, atom_symbol_current_id(head));
        else if (head && head->kind == ATOM_VAR)
            classification = 0xffu;
        uint64_t mixed = UINT64_C(0x55) |
            ((uint64_t)classification << 8) |
            ((uint64_t)atom->expr.len << 16);
        if (atom->expr.len == 3u && petta_semantics_partial_head(head))
            mixed |= UINT64_C(1) << 24;
        return mixed;
    }
    }
    return UINT64_C(0x66);
}

static bool petta_query_forest_environment(
        PettaSpecializerContext *context,
        CettaGsltTermCursorObserverV1 observer, uint64_t *environment) {
    *environment = 0u;
    if (observer.resolve != bindings_resolve_term_cursor_v1 ||
        !observer.context)
        return true;
    const BindingsTermCursorContextV1 *cursor = observer.context;
    if (cursor->frame) {
        const BindingsActivationView *frame = cursor->frame;
        BindingsActivationRead read;
        if (!bindings_activation_view_borrow(cursor->bindings, frame, &read))
            return false;
        uint64_t mixed = (uint64_t)frame->len + 1u;
        for (uint32_t slot = 0u; slot < frame->len; slot++) {
            BindingValue value = binding_value_from_atom(NULL);
            bool present = false;
            if (!bindings_activation_read_slot(
                    &read, slot, &value, &present))
                return false;
            if (!present)
                value = binding_value_from_atom(NULL);
            /* The shallow stamp does not describe dependencies in another
             * lexical context. Let the ordinary relevance observer decide. */
            if (binding_value_is_contextual(value) &&
                atom_has_vars(value.skeleton))
                return false;
            mixed = petta_forest_mix(
                mixed, petta_forest_supplier_class(context, value.skeleton) +
                    (uint64_t)slot);
        }
        *environment = mixed;
        return true;
    }
    if (cursor->bindings) {
        size_t count = 0u;
        if (!bindings_current_binding_count(cursor->bindings, &count))
            return false;
        *environment = count;
    }
    return true;
}

static bool petta_query_forest_constructor_shape(
        PettaSpecializerContext *context,
        Atom *const *arguments, const CettaGsltTermCursorV1 *views,
        CettaExprLen arity, uint64_t *shape_out) {
    enum {
        PETTA_FOREST_SHAPE_STACK = 32,
        PETTA_FOREST_SHAPE_NODES = 32,
        PETTA_FOREST_SHAPE_DEPTH = 8,
    };
    typedef struct {
        const Atom *atom;
        uint32_t depth;
    } PettaForestShapeItem;
    if (!shape_out || (arity > 0u && !arguments && !views))
        return false;
    PettaForestShapeItem stack[PETTA_FOREST_SHAPE_STACK];
    size_t length = 0u;
    size_t visited = 0u;
    uint64_t mixed = (uint64_t)arity * UINT64_C(0x27d4eb2f165667c5);
    if ((size_t)arity > PETTA_FOREST_SHAPE_STACK)
        return false;
    for (CettaExprIndex index = 0u; index < arity; index++) {
        const Atom *atom = arguments ? arguments[index]
            : (views ? views[index].source : NULL);
        if (!atom)
            return false;
        stack[length++] = (PettaForestShapeItem){atom, 0u};
    }
    while (length > 0u) {
        if (visited++ >= PETTA_FOREST_SHAPE_NODES)
            return false;
        PettaForestShapeItem item = stack[--length];
        if (item.depth > PETTA_FOREST_SHAPE_DEPTH || !item.atom)
            return false;
        mixed = petta_forest_mix(
            mixed, petta_forest_supplier_class(context, item.atom));
        if (item.atom->kind != ATOM_EXPR || item.atom->expr.len == 0u)
            continue;
        if (length + (size_t)item.atom->expr.len >
                PETTA_FOREST_SHAPE_STACK)
            return false;
        for (CettaExprIndex index = 0u;
             index < item.atom->expr.len; index++) {
            const Atom *child = item.atom->expr.elems
                ? item.atom->expr.elems[index] : NULL;
            if (!child)
                return false;
            mixed = petta_forest_mix(mixed, (uint64_t)index + 1u);
            stack[length++] = (PettaForestShapeItem){
                child, item.depth + 1u};
        }
    }
    *shape_out = mixed ? mixed : UINT64_C(1);
    return true;
}

static bool petta_atom_published_interned_closed(const Atom *atom) {
    const uint32_t required =
        ATOM_FLAG_HASHCONS_ELIGIBLE | ATOM_FLAG_ARENA_CLOSED;
    return atom && atom->arena_id == 0u &&
        (atom->flags & required) == required &&
        !atom_has_vars(atom);
}

static bool petta_query_forest_closed_leaf_shape(
        Atom *const *arguments, const CettaGsltTermCursorV1 *views,
        CettaExprLen arity, uint64_t *shape_out) {
    if (!shape_out || (arity > 0u && !arguments && !views))
        return false;
    uint64_t mixed = (uint64_t)arity + 1u;
    for (CettaExprIndex index = 0u; index < arity; index++) {
        const Atom *atom = arguments ? arguments[index]
            : (views ? views[index].source : NULL);
        if (!atom)
            return false;
        if (petta_atom_published_interned_closed(atom)) {
            mixed = petta_forest_mix(mixed, (uint64_t)(uintptr_t)atom);
            continue;
        }
        /* Arena-local grounded leaves and symbols have no holes and
         * cannot supply a nested callable.  Mixing kind, not unique
         * copy identity, keeps this path a table read. */
        if (atom->kind == ATOM_GROUNDED) {
            mixed = petta_forest_mix(
                mixed, UINT64_C(0x33) |
                    ((uint64_t)atom->ground.gkind << 8));
            continue;
        }
        if (atom->kind == ATOM_SYMBOL) {
            mixed = petta_forest_mix(
                mixed, UINT64_C(0x22) | ((uint64_t)atom_symbol_current_id(atom) << 8));
            continue;
        }
        return false;
    }
    *shape_out = mixed;
    return true;
}

static bool petta_query_forest_key(
        PettaSpecializerContext *context,
        Atom *const *arguments, const CettaGsltTermCursorV1 *views,
        CettaExprLen arity, CettaGsltTermCursorObserverV1 observer,
        uint64_t *environment, uint64_t *argument_shape) {
    if (arity > PETTA_QUERY_FOREST_ARITY_CAP || !environment ||
        !argument_shape)
        return false;
    if (views) {
        const void *frame = NULL;
        if (observer.resolve == bindings_resolve_term_cursor_v1 &&
            observer.context) {
            const BindingsTermCursorContextV1 *cursor = observer.context;
            frame = cursor->frame;
        }
        for (CettaExprIndex index = 0u; index < arity; index++) {
            if (views[index].scope && views[index].scope != frame)
                return false;
        }
    }
    /* Closed leaves have no holes.  Published interned identity is the
     * shape when present (Ershov; Filliâtre and Conchon); grounded
     * leaves share by kind.  The live environment is not mixed in. */
    if (petta_query_forest_closed_leaf_shape(
            arguments, views, arity, argument_shape)) {
        *environment = 0u;
        return true;
    }
    if (!petta_query_forest_constructor_shape(
            context, arguments, views, arity, argument_shape))
        return false;
    return petta_query_forest_environment(context, observer, environment);
}

static size_t petta_query_forest_cache_index(
        Space *space, uint64_t instance,
        uint64_t environment, uint64_t argument_shape, SymbolId source,
        CettaExprLen arity) {
    uint64_t mixed =
        ((uint64_t)(uintptr_t)space >> 4u) ^
        (instance * UINT64_C(0x9e3779b97f4a7c15)) ^
        (environment * UINT64_C(0x94d049bb133111eb)) ^
        (argument_shape * UINT64_C(0x85ebca77c2b2ae63)) ^
        ((uint64_t)source * UINT64_C(0x27d4eb2f165667c5)) ^
        ((uint64_t)arity * UINT64_C(0x165667b19e3779f9));
    mixed ^= mixed >> 30u;
    mixed *= UINT64_C(0xbf58476d1ce4e5b9);
    mixed ^= mixed >> 27u;
    return (size_t)mixed & (PETTA_QUERY_FOREST_CACHE_SLOTS - 1u);
}

static bool petta_query_forest_cache_lookup(
        Space *space, uint64_t instance,
        uint64_t environment, uint64_t argument_shape, SymbolId source,
        CettaExprLen arity, uint8_t *result) {
    if (!space || !result)
        return false;
    PettaQueryForestCacheSlot *slot =
        &g_petta_query_forest_cache[
            petta_query_forest_cache_index(
                space, instance, environment, argument_shape,
                source, arity)];
    if (slot->generation != g_petta_admission_cache_generation ||
        slot->space != space ||
        slot->space_instance != instance ||
        slot->environment != environment ||
        slot->argument_shape != argument_shape ||
        slot->source != source ||
        slot->arity != arity)
        return false;
    *result = slot->result;
    return true;
}

static void petta_query_forest_cache_store(
        Space *space, uint64_t instance,
        uint64_t environment, uint64_t argument_shape, SymbolId source,
        CettaExprLen arity, uint8_t result) {
    if (!space)
        return;
    PettaQueryForestCacheSlot *slot =
        &g_petta_query_forest_cache[
            petta_query_forest_cache_index(
                space, instance, environment, argument_shape,
                source, arity)];
    *slot = (PettaQueryForestCacheSlot){
        .space = space,
        .space_instance = instance,
        .environment = environment,
        .argument_shape = argument_shape,
        .source = source,
        .arity = arity,
        .result = result,
        .generation = g_petta_admission_cache_generation,
    };
}

static bool petta_collect_pattern_variables(
    Atom *root, PettaVarVector *variables) {
    PettaAtomVector stack = {0};
    if (!root || !variables ||
        !petta_atom_vector_push(&stack, root)) {
        return false;
    }
    bool ok = true;
    while (stack.len > 0u && ok) {
        Atom *atom = stack.items[--stack.len];
        if (atom->kind == ATOM_VAR) {
            ok = petta_var_vector_push_unique(
                variables, atom->var_id);
            continue;
        }
        if (atom->kind != ATOM_EXPR || !atom_has_vars(atom))
            continue;
        for (CettaExprIndex index = 0u;
             ok && index < atom->expr.len; index++) {
            ok = petta_atom_vector_push(
                &stack, atom->expr.elems[index]);
        }
    }
    free(stack.items);
    return ok;
}

static bool petta_atom_contains_any_variable(
    Atom *root, const PettaVarVector *variables, bool *contains) {
    *contains = false;
    PettaAtomVector stack = {0};
    if (!petta_atom_vector_push(&stack, root))
        return false;
    while (stack.len > 0u) {
        Atom *atom = stack.items[--stack.len];
        if (atom->kind == ATOM_VAR) {
            if (petta_var_vector_contains(variables, atom->var_id)) {
                *contains = true;
                break;
            }
            continue;
        }
        if (atom->kind != ATOM_EXPR || !atom_has_vars(atom))
            continue;
        for (CettaExprIndex index = 0u;
             index < atom->expr.len; index++) {
            if (!petta_atom_vector_push(
                    &stack, atom->expr.elems[index])) {
                free(stack.items);
                return false;
            }
        }
    }
    free(stack.items);
    return true;
}

/*
 * One equation body, read the way the derivation reads it.  A candidate
 * becomes productive only through a pattern variable applied as a dynamic
 * head (`direct`), or through a pattern variable carried into an argument
 * of a callable form whose head has source equations, when that callee is
 * itself productive (`forwards`).  Carrying a variable into a callable
 * without source equations, such as a grounded operation, can mark a
 * candidate but never makes it productive: the derivation analyzes children
 * only through `space_equations_may_match_known_head`.
 */
static bool petta_relation_body_facts(
    PettaSpecializerContext *context, Atom *root,
    const PettaVarVector *pattern_variables,
    bool *direct, PettaSymbolVector *forwards) {
    *direct = false;
    PettaAtomVector stack = {0};
    if (!petta_atom_vector_push(&stack, root))
        return false;
    bool ok = true;
    while (ok && stack.len > 0u) {
        Atom *atom = stack.items[--stack.len];
        if (!atom) {
            ok = false;
            break;
        }
        if (atom->kind != ATOM_EXPR || !atom_has_vars(atom))
            continue;
        Atom *head = atom->expr.elems[0];
        if (head && head->kind == ATOM_VAR &&
            petta_var_vector_contains(
                pattern_variables, head->var_id)) {
            *direct = true;
            break;
        }
        if (atom->expr.len > 1u && head &&
            head->kind == ATOM_SYMBOL &&
            petta_symbol_is_callable(context, atom_symbol_current_id(head)) &&
            space_equations_may_match_known_head(
                context->space, atom_symbol_current_id(head))) {
            bool carries = false;
            for (CettaExprIndex index = 1u;
                 ok && !carries && index < atom->expr.len; index++) {
                ok = petta_atom_contains_any_variable(
                    atom->expr.elems[index], pattern_variables,
                    &carries);
            }
            if (ok && carries)
                ok = petta_symbol_vector_push_unique(
                    forwards, atom_symbol_current_id(head));
        }
        for (CettaExprIndex index = 0u;
             ok && index < atom->expr.len; index++) {
            ok = petta_atom_vector_push(
                &stack, atom->expr.elems[index]);
        }
    }
    free(stack.items);
    return ok;
}

typedef struct {
    SymbolId symbol;
    bool direct;
    bool unknown;
    bool cached;
    bool possible;
    bool certain;
    PettaSymbolVector forwards;
} PettaRelationRelevanceNode;

/* Read every source equation of one relation into its node. */
static bool petta_relation_relevance_node_scan(
    PettaSpecializerContext *context,
    PettaRelationRelevanceNode *node, bool *saw_equation) {
    *saw_equation = false;
    SpaceEquationCursor cursor;
    if (!space_equation_cursor_init(context->space, node->symbol, &cursor)) {
        node->unknown = true;
        return true;
    }
    for (;;) {
        SpaceEquationOccurrenceId id;
        SpaceEquationCursorStep step =
            space_equation_cursor_next(&cursor, &id);
        if (step == SPACE_EQUATION_CURSOR_END)
            return true;
        if (step == SPACE_EQUATION_CURSOR_INVALIDATED) {
            context->invalidated = true;
            return false;
        }
        SpaceEquationOccurrence occurrence;
        if (!space_equation_occurrence_resolve(id, &occurrence)) {
            context->invalidated = true;
            return false;
        }
        if (!occurrence.lhs || !occurrence.rhs ||
            occurrence.lhs->kind != ATOM_EXPR ||
            occurrence.lhs->expr.len == 0u ||
            !atom_is_symbol_id(
                occurrence.lhs->expr.elems[0], node->symbol)) {
            continue;
        }
        *saw_equation = true;
        PettaVarVector variables = {0};
        bool direct = false;
        bool scanned =
            petta_collect_pattern_variables(
                occurrence.lhs, &variables) &&
            petta_relation_body_facts(
                context, occurrence.rhs, &variables,
                &direct, &node->forwards);
        free(variables.items);
        if (!scanned) {
            node->unknown = true;
            return true;
        }
        if (direct) {
            node->direct = true;
            return true;
        }
    }
}

/*
 * A relation is relevant to specialization when some ready call could make
 * a derivation productive.  The derivation is productive exactly when a
 * chain of forwards through equation-backed callees ends at a dynamic-head
 * application; recursion back into a relation already under analysis adds
 * nothing.  So relevance is the least fixed point of
 *
 *     relevant(R) <=> direct(R) or exists S in forwards(R). relevant(S)
 *
 * over the relations reachable from `source`.  A non-productive candidate
 * leaves only a negative record, which changes no execution, so the
 * relations outside the fixed point are irrelevant.  A body that could not
 * be read may hide a dynamic-head application, so two fixed points are
 * computed.  `possible` is seeded also by unreadable bodies; on the explored
 * relations it holds exactly when some chain ends at a dynamic-head
 * application or an unreadable body, whichever source the exploration
 * started from, so a relation outside it is certified irrelevant.  `certain`
 * is seeded only by applications seen: reading stops at the first
 * application or unreadable body, so an application behind an unreadable
 * body goes unseen.  A relation in `possible` but not in `certain` is
 * reported and cached as `POSSIBLE` (distinct from `UNKNOWN`, which is
 * returned without caching when no equation is seen or exploration fails),
 * and reloading a cached `POSSIBLE` callee seeds `unknown` directly so both
 * fixed points match an uncached traversal identically.  A stored class
 * stands in for its relation's subgraph and is keyed by the program token,
 * so a new equation or callable declaration invalidates it.
 */
static PettaRelationRelevance
petta_relation_specialization_relevance(
    PettaSpecializerContext *context, SymbolId source) {
    if (!context || !context->space ||
        source == SYMBOL_ID_NONE) {
        return PETTA_RELATION_RELEVANCE_UNKNOWN;
    }
    PettaRelevanceProgram program = petta_relevance_program(context->space);
    PettaRelationRelevance cached =
        PETTA_RELATION_RELEVANCE_UNKNOWN;
    if (petta_relation_relevance_cache_lookup(program, source, &cached))
        return cached;

    PettaRelationRelevanceNode *nodes = NULL;
    CettaSymbolIndex by_symbol = {0};
    size_t len = 0u;
    size_t cap = 0u;
    PettaRelationRelevance result = PETTA_RELATION_RELEVANCE_UNKNOWN;
    bool ok = petta_reserve(
        (void **)&nodes, &cap, 1u, sizeof(*nodes));
    bool source_has_equation = false;
    if (ok) {
        nodes[len++] = (PettaRelationRelevanceNode){.symbol = source};
        ok = cetta_symbol_index_put(&by_symbol, source, 0u);
    }
    for (size_t next = 0u; ok && next < len; next++) {
        /* A stored callee fact is already this fixed point's answer. */
        if (nodes[next].cached)
            continue;
        bool saw_equation = false;
        if (!petta_relation_relevance_node_scan(
                context, &nodes[next], &saw_equation)) {
            ok = false;
            break;
        }
        if (next == 0u)
            source_has_equation = saw_equation;
        if (nodes[next].direct || nodes[next].unknown)
            continue;
        for (size_t index = 0u;
             ok && index < nodes[next].forwards.len; index++) {
            SymbolId callee = nodes[next].forwards.items[index];
            if (cetta_symbol_index_find(&by_symbol, callee) != SIZE_MAX)
                continue;
            PettaRelationRelevance known =
                PETTA_RELATION_RELEVANCE_UNKNOWN;
            if (!petta_reserve(
                    (void **)&nodes, &cap, len + 1u,
                    sizeof(*nodes))) {
                ok = false;
                break;
            }
            nodes[len] = (PettaRelationRelevanceNode){.symbol = callee};
            if (!cetta_symbol_index_put(&by_symbol, callee, len)) {
                ok = false;
                break;
            }
            if (petta_relation_relevance_cache_lookup(
                    program, callee, &known)) {
                nodes[len].direct =
                    known == PETTA_RELATION_RELEVANCE_CERTAIN;
                nodes[len].unknown =
                    known == PETTA_RELATION_RELEVANCE_POSSIBLE;
                nodes[len].cached = true;
            }
            len++;
        }
    }

    if (ok && source_has_equation &&
        petta_relevance_program_eq(
            petta_relevance_program(context->space), program)) {
        /* Two least fixed points over the explored forwards (fixpoint.h):
         * `possible` treats unreadable bodies as relevant; `certain` asks
         * whether relevance holds without them. */
        size_t edges = 0u;
        for (size_t at = 0u; at < len; at++)
            edges += nodes[at].forwards.len;
        size_t *first = malloc((len + 1u) * sizeof(*first));
        size_t *targets = malloc((edges ? edges : 1u) * sizeof(*targets));
        bool *possible = malloc(len * sizeof(*possible));
        bool *certain = malloc(len * sizeof(*certain));
        ok = first && targets && possible && certain;
        size_t used = 0u;
        for (size_t at = 0u; ok && at < len; at++) {
            first[at] = used;
            for (size_t edge = 0u; edge < nodes[at].forwards.len; edge++) {
                size_t target = cetta_symbol_index_find(
                    &by_symbol, nodes[at].forwards.items[edge]);
                if (target != SIZE_MAX)
                    targets[used++] = target;
            }
            possible[at] = nodes[at].direct || nodes[at].unknown;
            certain[at] = nodes[at].direct;
        }
        if (ok) {
            first[len] = used;
            CettaFixpointGraph graph = {len, first, targets};
            ok = cetta_fixpoint_least(&graph, possible) &&
                 cetta_fixpoint_least(&graph, certain);
        }
        for (size_t at = 0u; ok && at < len; at++) {
            nodes[at].possible = possible[at];
            nodes[at].certain = certain[at];
        }
        free(first);
        free(targets);
        free(possible);
        free(certain);
    }
    if (ok && source_has_equation &&
        petta_relevance_program_eq(
            petta_relevance_program(context->space), program)) {
        for (size_t index = 0u; index < len; index++) {
            PettaRelationRelevance relevance =
                nodes[index].certain
                    ? PETTA_RELATION_RELEVANCE_CERTAIN
                    : nodes[index].possible
                        ? PETTA_RELATION_RELEVANCE_POSSIBLE
                        : PETTA_RELATION_RELEVANCE_IRRELEVANT;
            if (index == 0u)
                result = relevance;
            if (!nodes[index].cached)
                petta_relation_relevance_cache_store(
                    program, nodes[index].symbol, relevance);
        }
    }
    for (size_t index = 0u; index < len; index++)
        free(nodes[index].forwards.items);
    free(nodes);
    cetta_symbol_index_free(&by_symbol);
    return result;
}

/*
 * The relation-side factor of the admission conjunction.  It is a program
 * fact, so it is read before any query inspection: after its first
 * computation for a program token, every call of the relation is answered
 * from the cache without a scratch arena or an argument walk.  A cursor
 * invalidated during the computation is reported, never cached.
 */
static bool petta_specializer_relation_factor(
        Space *space, SymbolId source, bool defer_first,
        PettaRelationRelevance *relevance) {
    /* The same read answers whether we have asked before and whether
     * the relation is already classified. The first call over values
     * can often decide from its arguments alone. */
    PettaRelevanceProgram program = petta_relevance_program(space);
    if (petta_relation_relevance_cache_read(program, source, relevance)) {
        if (*relevance != PETTA_RELATION_RELEVANCE_ASKED)
            return true;
    } else if (defer_first) {
        petta_relation_relevance_cache_store(program, source, PETTA_RELATION_RELEVANCE_ASKED);
        return true;
    }
    PettaSpecializerContext context = {
        .space = space,
        .semantic_cache = petta_semantic_cache_prepare(space),
    };
    arena_init(&context.scratch);
    arena_set_runtime_kind(
        &context.scratch, CETTA_ARENA_RUNTIME_KIND_SCRATCH);
    arena_set_hashcons(&context.scratch, NULL);
    *relevance = petta_relation_specialization_relevance(
        &context, source);
    petta_specializer_context_free(&context);
    if (context.invalidated) {
        *relevance = PETTA_RELATION_RELEVANCE_UNKNOWN;
        return false;
    }
    return true;
}

PettaSpecializerRelationAdmission
petta_specializer_relation_execution_admission(
        Space *space, SymbolId source) {
    if (!space || source == SYMBOL_ID_NONE)
        return PETTA_SPECIALIZER_RELATION_DEFER;
    PettaSpecializerContext context = {
        .space = space,
        .semantic_cache = petta_semantic_cache_prepare(space),
    };
    arena_init(&context.scratch);
    arena_set_runtime_kind(
        &context.scratch, CETTA_ARENA_RUNTIME_KIND_SCRATCH);
    arena_set_hashcons(&context.scratch, NULL);
    PettaRelationRelevance relevance =
        petta_relation_specialization_relevance(
            &context, source);
    petta_specializer_context_free(&context);
    if (context.invalidated)
        return PETTA_SPECIALIZER_RELATION_INVALIDATED;
    return relevance == PETTA_RELATION_RELEVANCE_IRRELEVANT
        ? PETTA_SPECIALIZER_RELATION_IRRELEVANT
        : PETTA_SPECIALIZER_RELATION_DEFER;
}

/* Whether a ground value selects a specialization: a callable symbol or a
 * partial application, as SWI-PeTTa's specializer decides.  Any other
 * value is data.  An expression whose head is a function given too few
 * arguments is data too: only source syntax is an under-application, and a
 * call's arguments are values by the time it is prepared.  A translator rule
 * called by value answers a program, which a call of it that is written in a
 * specialized body would run. */
static bool petta_value_specializable(
    PettaSpecializerContext *context, Atom *atom) {
    if (!context || !atom || atom_has_vars(atom))
        return false;
    Atom *base = NULL;
    Atom *arguments = NULL;
    if (petta_semantics_partial_view(
            atom, &base, &arguments)) {
        /* A partial value carrying the type evidence of its arguments is
         * completed by its own typed call, which checks the later arguments
         * against that evidence; a specialization would call the base on
         * the carried arguments as written and check them again. */
        return base && arguments &&
               !petta_semantics_value_carries_partial_evidence(atom) &&
               !(base->kind == ATOM_SYMBOL &&
                 petta_program_translator_rule(context->program,
                                               atom_symbol_current_id(base)));
    }
    return atom->kind == ATOM_SYMBOL &&
           petta_symbol_is_callable(context, atom_symbol_current_id(atom)) &&
           !petta_program_translator_rule(context->program,
                                          atom_symbol_current_id(atom));
}

/* A closure's shape: the partial application with every bound argument
 * that is data replaced by a fresh variable, a hole of the specialized head.
 * A callable symbol among the arguments stays, and a partial is shaped in
 * turn: what a specialization calls is part of its key, what the closure
 * carries is not.  SWI-PeTTa keys a specialization by the written closure,
 * whose carried values are still variables there.  The value itself when
 * nothing it carries is data; NULL when out of memory. */
static Atom *petta_selector_shape(
    PettaSpecializerContext *context, Atom *value, uint32_t *holes,
    uint32_t depth) {
    Atom *base = NULL;
    Atom *arguments = NULL;
    if (depth > 64u ||
        !petta_semantics_partial_view(value, &base, &arguments))
        return value;
    CettaExprLen count = arguments->expr.len;
    if (count == 0u)
        return value;
    if (!cetta_expr_len_mul_fits_size(count, sizeof(Atom *)))
        return NULL;
    Atom **shaped = arena_alloc(
        &context->shapes, sizeof(*shaped) * (size_t)count);
    if (!shaped)
        return NULL;
    bool changed = false;
    for (CettaExprIndex index = 0u; index < count; index++) {
        Atom *argument = arguments->expr.elems[index];
        Atom *kept = argument;
        if (petta_semantics_partial_view(argument, NULL, NULL)) {
            kept = petta_selector_shape(context, argument, holes, depth + 1u);
        } else if (argument->kind != ATOM_SYMBOL ||
                   !petta_symbol_is_callable(context, atom_symbol_current_id(argument))) {
            /* Each hole spelled apart: a lifted head binds them all. */
            char spelling[32];
            snprintf(spelling, sizeof(spelling), "carried%u", (*holes)++);
            kept = atom_var_with_id(
                &context->shapes, spelling, fresh_var_id());
        }
        if (!kept)
            return NULL;
        changed = changed || kept != argument;
        shaped[index] = kept;
    }
    if (!changed)
        return value;
    Atom *shaped_arguments = atom_sequence_like(
        &context->shapes, arguments, shaped, count);
    return shaped_arguments
        ? atom_expr3(&context->shapes, value->expr.elems[0], base,
                     shaped_arguments)
        : NULL;
}

/* Only direct positions can be lifted. A non-positional sighting
 * needs the shape for its fingerprint but binds no holes in a head. */
static Atom *petta_selector_shape_of(
    PettaSpecializerContext *context,
    const PettaSpecializationBinding *selector) {
    Atom *value = selector->value;
    if (!petta_semantics_partial_view(value, NULL, NULL))
        return value;
    CettaExprIndex position = selector->positional && selector->path_len == 1u
        ? selector->path[0] : 0u;
    for (size_t index = 0u; index < context->shape_memo_len; index++) {
        if (context->shape_memo[index].position != position ||
            !atom_eq(context->shape_memo[index].value, value))
            continue;
        /* Each use holds its own holes.  Two equal closures selected by one
         * call still carry independent values: sharing a hole between their
         * positions would make the lifted head demand equal values from
         * every later call routed to it. */
        Atom *shape = context->shape_memo[index].shape;
        if (!atom_has_vars(shape))
            return shape;
        Atom *none = atom_expr(&context->shapes, NULL, 0u);
        return none ? rename_vars_except(&context->shapes, shape, none) : NULL;
    }
    if (!context->shapes_ready) {
        arena_init(&context->shapes);
        arena_set_runtime_kind(
            &context->shapes, CETTA_ARENA_RUNTIME_KIND_SCRATCH);
        arena_set_hashcons(&context->shapes, NULL);
        context->shapes_ready = true;
    }
    Atom *kept = atom_deep_copy(&context->shapes, value);
    uint32_t holes = 0u;
    Atom *shape = kept ? petta_selector_shape(context, kept, &holes, 0u)
                       : NULL;
    if (!shape ||
        !petta_reserve((void **)&context->shape_memo,
                       &context->shape_memo_cap,
                       context->shape_memo_len + 1u,
                       sizeof(*context->shape_memo)))
        return NULL;
    context->shape_memo[context->shape_memo_len++] =
        (PettaShapeMemo){.position = position, .value = kept, .shape = shape};
    return shape;
}

/* Whether a selector selects a value: equal to it, or, for a shape, a
 * value of that same shape (petta_selector_shape): the same structure and
 * representation, each hole holding data or a hole, never a callable,
 * which a shape of its own keeps. */
static bool petta_selector_admits(
    PettaSpecializerContext *context, const Atom *selector, Atom *value,
    uint32_t depth) {
    if (!atom_has_vars(selector))
        return atom_eq((Atom *)selector, value);
    if (selector->kind == ATOM_VAR)
        return !petta_semantics_partial_view(value, NULL, NULL) &&
            (value->kind != ATOM_SYMBOL ||
             !petta_symbol_is_callable(context, atom_symbol_current_id(value)));
    if (depth > 64u || selector->kind != ATOM_EXPR ||
        value->kind != ATOM_EXPR ||
        selector->expr.len != value->expr.len ||
        atom_is_list_form(selector) != atom_is_list_form(value))
        return false;
    for (CettaExprIndex index = 0u; index < selector->expr.len; index++) {
        if (!petta_selector_admits(
                context, selector->expr.elems[index],
                value->expr.elems[index], depth + 1u))
            return false;
    }
    return true;
}

/*
 * Source matching can bind a source-pattern variable only to a subtree of a
 * ready call.  The cons-constraint exception constructs an internal open-cons
 * spine, which is not a specializable value.  Therefore a call whose argument
 * forest contains no callable symbol, canonical partial, or under-application
 * cannot produce a specialization selector.
 *
 * This is a bounded accelerator, never an authority: an oversized frontier
 * or any shape we cannot classify takes the original analysis.  A deep unary
 * forest is bounded separately by a per-call node budget.  Reaching that
 * budget declines specialization for this call and leaves it to the ordinary
 * evaluator; it must not turn a bounded rejection test into an unbounded
 * optimization attempt.  Later calls receive their own relevance check.
 * The forest is read breadth-first, nearest the call first: a closure passed
 * beside a long data argument is found within the budget, which a depth-first
 * walk would spend on the data, declining every call of a recursion over it
 * until little data is left.
 * The outer call head is deliberately excluded because source equations pin
 * it to the selected relation head; nested expression heads remain visible
 * because a nested source variable may bind them.
 */
typedef enum {
    PETTA_RELEVANCE_NO = 0,
    PETTA_RELEVANCE_YES,
    PETTA_RELEVANCE_NODE_BUDGET,
} PettaRelevanceResult;

static PettaRelevanceResult
petta_query_arguments_may_supply_specializable_value(
    PettaSpecializerContext *context,
    Atom *const *arguments, const CettaGsltTermCursorV1 *views,
    CettaExprLen arity, CettaGsltTermCursorObserverV1 observer) {
    enum {
        PETTA_RELEVANCE_STACK_CAPACITY = 128,
        PETTA_RELEVANCE_NODE_LIMIT = 64,
    };
    CettaGsltTermCursorV1 stack[PETTA_RELEVANCE_STACK_CAPACITY];
    size_t next = 0u;
    size_t length = 0u;
    size_t visited = 0u;
    if (!context || (arity > 0u && !arguments && !views)) {
        return PETTA_RELEVANCE_YES;
    }
    if ((size_t)arity >
        PETTA_RELEVANCE_STACK_CAPACITY) {
        return PETTA_RELEVANCE_YES;
    }
    for (CettaExprIndex index = 0u; index < arity; index++) {
        stack[length++] = views ? views[index]
            : (CettaGsltTermCursorV1){.source = arguments[index]};
    }

    while (next < length) {
        if (visited++ >= PETTA_RELEVANCE_NODE_LIMIT)
            return PETTA_RELEVANCE_NODE_BUDGET;
        CettaGsltTermCursorV1 cursor;
        if (cetta_gslt_term_cursor_resolve_root_v1(
                observer, stack[next++], &cursor) !=
                CETTA_GSLT_TERM_VIEW_OK_V1)
            return PETTA_RELEVANCE_YES;
        Atom *atom = cursor.source;
        if (atom->kind == ATOM_SYMBOL &&
            petta_symbol_is_callable(
                context, atom_symbol_current_id(atom))) {
            return PETTA_RELEVANCE_YES;
        }
        if (atom->kind != ATOM_EXPR || atom->expr.len == 0u)
            continue;
        CettaGsltTermCursorV1 head_cursor = {
            .source = atom->expr.elems[0], .scope = cursor.scope};
        if (cetta_gslt_term_cursor_resolve_root_v1(
                observer, head_cursor, &head_cursor) != CETTA_GSLT_TERM_VIEW_OK_V1)
            return PETTA_RELEVANCE_YES;
        Atom *head = head_cursor.source;
        if (!head)
            return PETTA_RELEVANCE_YES;
        /* Both head facts belong to the same revision and symbol table.
         * Read their prepared classification once per head observation. */
        uint8_t classification = head->kind == ATOM_SYMBOL
            ? petta_symbol_classification(context, atom_symbol_current_id(head)) : 0u;
        if (classification & PETTA_SYMBOL_CALLABLE)
            return PETTA_RELEVANCE_YES;
        if (atom->expr.len == 3u &&
            petta_semantics_partial_head(head)) {
            CettaGsltTermCursorV1 tuple = {
                .source = atom->expr.elems[2], .scope = cursor.scope};
            if (cetta_gslt_term_cursor_resolve_root_v1(
                    observer, tuple, &tuple) != CETTA_GSLT_TERM_VIEW_OK_V1 ||
                tuple.source->kind == ATOM_EXPR)
                return PETTA_RELEVANCE_YES;
        }
        if ((size_t)atom->expr.len >
            PETTA_RELEVANCE_STACK_CAPACITY - (length - next)) {
            return PETTA_RELEVANCE_YES;
        }
        if ((size_t)atom->expr.len >
            PETTA_RELEVANCE_STACK_CAPACITY - length) {
            memmove(stack, stack + next, (length - next) * sizeof(*stack));
            length -= next;
            next = 0u;
        }
        CettaExprIndex first = head->kind == ATOM_SYMBOL ? 1u : 0u;
        visited += first;
        for (CettaExprIndex index = first;
             index < atom->expr.len; index++) {
            stack[length++] = (CettaGsltTermCursorV1){
                .source = atom->expr.elems[index], .scope = cursor.scope};
            if (index == 0u)
                stack[length - 1u] = head_cursor;
        }
    }
    return PETTA_RELEVANCE_NO;
}

static BindingValue petta_binding_value_child(
        BindingValue parent, Atom *child) {
    return binding_value_is_contextual(parent)
        ? binding_value_from_context_kind(
              child, binding_value_epoch(parent), binding_value_kind(parent))
        : binding_value_from_atom(child);
}

/* Traverse explicit substitutions without first reifying their lexical
 * identities into one Atom tree.  Each stack item is a closure fragment:
 * syntax plus the context in which its variables are interpreted. */
static PettaRelevanceResult
petta_query_values_may_supply_specializable_value(
        PettaSpecializerContext *context, Bindings *environment,
        const BindingValue *arguments, CettaExprLen arity) {
    enum {
        PETTA_VALUE_RELEVANCE_STACK_CAPACITY = 128,
        PETTA_VALUE_RELEVANCE_NODE_LIMIT = 64,
    };
    BindingValue stack[PETTA_VALUE_RELEVANCE_STACK_CAPACITY];
    size_t next = 0u;
    size_t length = 0u;
    size_t visited = 0u;
    if (!context || !environment || (arity > 0u && !arguments) ||
        (size_t)arity > PETTA_VALUE_RELEVANCE_STACK_CAPACITY) {
        return PETTA_RELEVANCE_YES;
    }
    for (CettaExprIndex index = 0u; index < arity; index++)
        stack[length++] = arguments[index];

    while (next < length) {
        if (visited++ >= PETTA_VALUE_RELEVANCE_NODE_LIMIT)
            return PETTA_RELEVANCE_NODE_BUDGET;
        BindingValue value;
        if (!bindings_resolve_value_preview(
                environment, stack[next++], &value) ||
            !value.skeleton) {
            return PETTA_RELEVANCE_YES;
        }
        Atom *atom = value.skeleton;
        if (atom->kind == ATOM_SYMBOL &&
            petta_symbol_is_callable(context, atom_symbol_current_id(atom))) {
            return PETTA_RELEVANCE_YES;
        }
        if (atom->kind != ATOM_EXPR || atom->expr.len == 0u)
            continue;

        BindingValue head_value;
        if (!bindings_resolve_value_preview(
                environment,
                petta_binding_value_child(
                    value, atom->expr.elems[0]),
                &head_value) ||
            !head_value.skeleton) {
            return PETTA_RELEVANCE_YES;
        }
        Atom *head = head_value.skeleton;
        uint8_t classification = head->kind == ATOM_SYMBOL
            ? petta_symbol_classification(context, atom_symbol_current_id(head)) : 0u;
        if (classification & PETTA_SYMBOL_CALLABLE)
            return PETTA_RELEVANCE_YES;
        if (atom->expr.len == 3u &&
            petta_semantics_partial_head(head)) {
            BindingValue tuple;
            if (!bindings_resolve_value_preview(
                    environment,
                    petta_binding_value_child(
                        value, atom->expr.elems[2]),
                    &tuple) ||
                !tuple.skeleton || tuple.skeleton->kind == ATOM_EXPR) {
                return PETTA_RELEVANCE_YES;
            }
        }
        if ((size_t)atom->expr.len >
            PETTA_VALUE_RELEVANCE_STACK_CAPACITY - (length - next)) {
            return PETTA_RELEVANCE_YES;
        }
        if ((size_t)atom->expr.len >
            PETTA_VALUE_RELEVANCE_STACK_CAPACITY - length) {
            memmove(stack, stack + next, (length - next) * sizeof(*stack));
            length -= next;
            next = 0u;
        }
        CettaExprIndex first = head->kind == ATOM_SYMBOL ? 1u : 0u;
        visited += first;
        for (CettaExprIndex index = first;
             index < atom->expr.len; index++) {
            stack[length++] = index == 0u
                ? head_value
                : petta_binding_value_child(
                      value, atom->expr.elems[index]);
        }
    }
    return PETTA_RELEVANCE_NO;
}

static bool petta_query_value_forest_shape(
        PettaSpecializerContext *context, Bindings *environment,
        const BindingValue *arguments, CettaExprLen arity,
        uint64_t *shape_out) {
    enum {
        PETTA_VALUE_FOREST_STACK = 32,
        PETTA_VALUE_FOREST_NODES = 32,
        PETTA_VALUE_FOREST_DEPTH = 8,
    };
    typedef struct {
        BindingValue value;
        uint32_t depth;
    } PettaValueForestItem;
    if (!context || !environment || !shape_out ||
        (arity > 0u && !arguments) ||
        (size_t)arity > PETTA_VALUE_FOREST_STACK) {
        return false;
    }
    PettaValueForestItem stack[PETTA_VALUE_FOREST_STACK];
    size_t length = 0u;
    size_t visited = 0u;
    uint64_t mixed = UINT64_C(0xd6e8feb86659fd93) ^
        ((uint64_t)arity * UINT64_C(0x27d4eb2f165667c5));
    for (CettaExprIndex index = 0u; index < arity; index++) {
        stack[length++] = (PettaValueForestItem){arguments[index], 0u};
    }
    while (length > 0u) {
        if (visited++ >= PETTA_VALUE_FOREST_NODES)
            return false;
        PettaValueForestItem item = stack[--length];
        BindingValue value;
        if (item.depth > PETTA_VALUE_FOREST_DEPTH ||
            !bindings_resolve_value_preview(
                environment, item.value, &value) ||
            !value.skeleton) {
            return false;
        }
        Atom *atom = value.skeleton;
        mixed = petta_forest_mix(
            mixed, petta_forest_supplier_class(context, atom));
        if (atom->kind != ATOM_EXPR || atom->expr.len == 0u)
            continue;
        if (length + (size_t)atom->expr.len >
            PETTA_VALUE_FOREST_STACK) {
            return false;
        }
        for (CettaExprIndex index = 0u;
             index < atom->expr.len; index++) {
            mixed = petta_forest_mix(mixed, (uint64_t)index + 1u);
            stack[length++] = (PettaValueForestItem){
                petta_binding_value_child(
                    value, atom->expr.elems[index]),
                item.depth + 1u,
            };
        }
    }
    *shape_out = mixed ? mixed : UINT64_C(1);
    return true;
}

static PettaRelevanceResult
petta_call_may_supply_specializable_value(
    PettaSpecializerContext *context, Atom *call) {
    if (!call || call->kind != ATOM_EXPR ||
        call->expr.len == 0u) {
        return PETTA_RELEVANCE_YES;
    }
    return petta_query_arguments_may_supply_specializable_value(
        context, call->expr.elems + 1u, NULL,
        call->expr.len - 1u, (CettaGsltTermCursorObserverV1){0});
}

static PettaSpecializerRelationAdmission
petta_specializer_query_execution_admission_core(
        Space *space, SymbolId source,
        Atom *const *arguments, const CettaGsltTermCursorV1 *views,
        CettaExprLen arity, CettaGsltTermCursorObserverV1 observer) {
    if (!space || source == SYMBOL_ID_NONE ||
        (arity > 0u && !arguments && !views)) {
        return PETTA_SPECIALIZER_RELATION_DEFER;
    }
    uint64_t instance = space_instance_id(space);
    PettaRelationRelevance cached_relation =
        PETTA_RELATION_RELEVANCE_UNKNOWN;
    bool relation_cached = false;
    if (petta_specializer_relation_prefilter_enabled()) {
        if (!petta_specializer_relation_factor(
                space, source, false, &cached_relation))
            return PETTA_SPECIALIZER_RELATION_INVALIDATED;
        relation_cached =
            cached_relation != PETTA_RELATION_RELEVANCE_UNKNOWN;
    }
    /*
     * Specialization requires both a relation-side consumer and a
     * query-side supplier.  A program-pinned proof that the first factor is
     * absent refutes the conjunction for every concrete query, so inspecting
     * that query cannot add information.  Unknown and positive certificates
     * retain the ordinary bounded query analysis below.
     */
    if (relation_cached &&
        cached_relation == PETTA_RELATION_RELEVANCE_IRRELEVANT) {
        return PETTA_SPECIALIZER_RELATION_IRRELEVANT;
    }

    /*
     * Closed leaves have no holes.  A table hit is the whole query-side
     * fact; do not allocate a scratch arena to reread it.
     */
    uint64_t leaf_shape = 0u;
    bool scopes_ok = true;
    if (views) {
        const void *frame = NULL;
        if (observer.resolve == bindings_resolve_term_cursor_v1 &&
            observer.context) {
            const BindingsTermCursorContextV1 *cursor = observer.context;
            frame = cursor->frame;
        }
        for (CettaExprIndex index = 0u; index < arity; index++) {
            if (views[index].scope && views[index].scope != frame) {
                scopes_ok = false;
                break;
            }
        }
    }
    if (scopes_ok && arity <= PETTA_QUERY_FOREST_ARITY_CAP &&
        petta_query_forest_closed_leaf_shape(
            arguments, views, arity, &leaf_shape)) {
        uint8_t cached_forest = 0u;
        if (petta_query_forest_cache_lookup(
                space, instance, 0u, leaf_shape, source, arity,
                &cached_forest)) {
            PettaRelevanceResult query_relevance =
                (PettaRelevanceResult)cached_forest;
            if (query_relevance == PETTA_RELEVANCE_NO ||
                (relation_cached &&
                 cached_relation ==
                     PETTA_RELATION_RELEVANCE_IRRELEVANT)) {
                return PETTA_SPECIALIZER_RELATION_IRRELEVANT;
            }
            if (relation_cached)
                return PETTA_SPECIALIZER_RELATION_DEFER;
        }
    }

    PettaSpecializerContext context = {
        .space = space,
        .semantic_cache = petta_semantic_cache_prepare(space),
    };
    arena_init(&context.scratch);
    arena_set_runtime_kind(
        &context.scratch, CETTA_ARENA_RUNTIME_KIND_SCRATCH);
    arena_set_hashcons(&context.scratch, NULL);

    uint64_t forest_environment = 0u;
    uint64_t forest_shape = 0u;
    bool forest_keyed = petta_query_forest_key(
        &context, arguments, views, arity, observer,
        &forest_environment, &forest_shape);
    uint8_t cached_forest = 0u;
    PettaRelevanceResult query_relevance = PETTA_RELEVANCE_YES;
    if (forest_keyed &&
        petta_query_forest_cache_lookup(
            space, instance, forest_environment, forest_shape,
            source, arity, &cached_forest)) {
        query_relevance = (PettaRelevanceResult)cached_forest;
    } else {
        query_relevance =
            petta_query_arguments_may_supply_specializable_value(
                &context, arguments, views, arity, observer);
        if (forest_keyed && !context.invalidated)
            petta_query_forest_cache_store(
                space, instance, forest_environment,
                forest_shape, source, arity,
                (uint8_t)query_relevance);
    }
    PettaRelationRelevance relation_relevance =
        relation_cached ? cached_relation
                        : PETTA_RELATION_RELEVANCE_UNKNOWN;
    if (query_relevance != PETTA_RELEVANCE_NO) {
        if (!relation_cached) {
            relation_relevance =
                petta_relation_specialization_relevance(
                    &context, source);
        }
    }
    petta_specializer_context_free(&context);

    if (context.invalidated)
        return PETTA_SPECIALIZER_RELATION_INVALIDATED;
    if (query_relevance == PETTA_RELEVANCE_NO ||
        relation_relevance ==
            PETTA_RELATION_RELEVANCE_IRRELEVANT) {
        return PETTA_SPECIALIZER_RELATION_IRRELEVANT;
    }
    return PETTA_SPECIALIZER_RELATION_DEFER;
}

PettaSpecializerRelationAdmission
petta_specializer_query_execution_admission(
        Space *space, SymbolId source,
        Atom *const *arguments, CettaExprLen arity) {
    return petta_specializer_query_execution_admission_core(
        space, source, arguments, NULL, arity,
        (CettaGsltTermCursorObserverV1){0});
}

PettaSpecializerRelationAdmission
petta_specializer_query_view_execution_admission(
        Space *space, SymbolId source,
        const CettaGsltTermCursorV1 *arguments, CettaExprLen arity,
        CettaGsltTermCursorObserverV1 observer) {
    return petta_specializer_query_execution_admission_core(
        space, source, NULL, arguments, arity, observer);
}

PettaSpecializerRelationAdmission
petta_specializer_query_value_execution_admission(
        Space *space, SymbolId source, Bindings *environment,
        const BindingValue *arguments, CettaExprLen arity) {
    if (!space || source == SYMBOL_ID_NONE || !environment ||
        (arity > 0u && !arguments)) {
        return PETTA_SPECIALIZER_RELATION_DEFER;
    }
    uint64_t instance = space_instance_id(space);
    PettaRelationRelevance relation_relevance =
        PETTA_RELATION_RELEVANCE_UNKNOWN;
    bool relation_cached = false;
    if (petta_specializer_relation_prefilter_enabled()) {
        if (!petta_specializer_relation_factor(
                space, source, true, &relation_relevance))
            return PETTA_SPECIALIZER_RELATION_INVALIDATED;
        relation_cached =
            relation_relevance != PETTA_RELATION_RELEVANCE_UNKNOWN;
    }
    if (relation_cached &&
        relation_relevance == PETTA_RELATION_RELEVANCE_IRRELEVANT) {
        return PETTA_SPECIALIZER_RELATION_IRRELEVANT;
    }

    PettaSpecializerContext context = {
        .space = space,
        .semantic_cache = petta_semantic_cache_prepare(space),
    };
    arena_init(&context.scratch);
    arena_set_runtime_kind(
        &context.scratch, CETTA_ARENA_RUNTIME_KIND_SCRATCH);
    arena_set_hashcons(&context.scratch, NULL);

    uint64_t forest_shape = 0u;
    const uint64_t forest_domain = UINT64_C(0xb5ad4eceda1ce2a9);
    bool forest_keyed = petta_query_value_forest_shape(
        &context, environment, arguments, arity,
        &forest_shape);
    uint8_t cached_forest = 0u;
    PettaRelevanceResult query_relevance = PETTA_RELEVANCE_YES;
    if (forest_keyed &&
        petta_query_forest_cache_lookup(
            space, instance, forest_domain, forest_shape,
            source, arity, &cached_forest)) {
        query_relevance = (PettaRelevanceResult)cached_forest;
    } else {
        query_relevance =
            petta_query_values_may_supply_specializable_value(
                &context, environment, arguments, arity);
        if (forest_keyed && !context.invalidated) {
            petta_query_forest_cache_store(
                space, instance, forest_domain, forest_shape,
                source, arity, (uint8_t)query_relevance);
        }
    }
    if (query_relevance != PETTA_RELEVANCE_NO &&
        !relation_cached) {
        relation_relevance =
            petta_relation_specialization_relevance(
                &context, source);
    }
    petta_specializer_context_free(&context);

    if (context.invalidated)
        return PETTA_SPECIALIZER_RELATION_INVALIDATED;
    if (query_relevance == PETTA_RELEVANCE_NO ||
        relation_relevance ==
            PETTA_RELATION_RELEVANCE_IRRELEVANT) {
        return PETTA_SPECIALIZER_RELATION_IRRELEVANT;
    }
    return PETTA_SPECIALIZER_RELATION_DEFER;
}

/* The equations of HEAD as they are applied: a lambda written in a body is closed over the
 * variables it uses (cetta_petta_scope_equation), so that what they hold stays a value. */
static bool petta_collect_source_equations(
    PettaSpecializerContext *context, SymbolId head,
    PettaAtomVector *equations) {
    SpaceEquationCursor cursor;
    if (!space_equation_cursor_init(context->space, head, &cursor)) {
        return true;
    }
    for (;;) {
        SpaceEquationOccurrenceId id;
        SpaceEquationCursorStep step =
            space_equation_cursor_next(&cursor, &id);
        if (step == SPACE_EQUATION_CURSOR_END)
            return true;
        if (step == SPACE_EQUATION_CURSOR_INVALIDATED) {
            context->invalidated = true;
            return false;
        }
        SpaceEquationOccurrence occurrence;
        if (!space_equation_occurrence_resolve(
                id, &occurrence)) {
            context->invalidated = true;
            return false;
        }
        Atom *lhs = occurrence.lhs;
        if (!lhs || lhs->kind != ATOM_EXPR ||
            lhs->expr.len == 0u ||
            !atom_is_symbol_id(lhs->expr.elems[0], head)) {
            continue;
        }
        Atom *applied = cetta_petta_scope_equation(
            context->space, &context->scratch, occurrence.equation);
        petta_specializer_trace_atom("source equation: ", applied);
        if (!applied || !petta_atom_vector_push(equations, applied)) {
            context->capacity = true;
            return false;
        }
    }
}

static bool petta_match_source_call(
    PettaSpecializerContext *context, Atom *equation,
    Atom *call, Atom **fresh_equation, Bindings *bindings) {
    if (fresh_equation)
        *fresh_equation = NULL;
    bindings_init(bindings);
    if (!context || !equation || !call ||
        call->kind != ATOM_EXPR || call->expr.len == 0u) {
        return false;
    }
    Atom *fresh = cetta_instantiate_frame_syntax(&context->scratch, equation);
    if (!fresh || fresh->kind != ATOM_EXPR ||
        fresh->expr.len != 3u ||
        !atom_is_symbol_id(
            fresh->expr.elems[0], g_builtin_syms.equals)) {
        context->capacity = true;
        return false;
    }
    Atom *lhs = fresh->expr.elems[1];
    if (!lhs || lhs->kind != ATOM_EXPR ||
        lhs->expr.len != call->expr.len ||
        lhs->expr.len == 0u ||
        !atom_eq(lhs->expr.elems[0], call->expr.elems[0])) {
        return false;
    }
    BindingsBuilder builder;
    if (!bindings_builder_init(&builder, NULL)) {
        context->capacity = true;
        return false;
    }
    bool matched =
        petta_semantics_contains_cons_constraint(lhs)
            ? petta_semantics_match_cons_constraint(
                  &context->scratch, lhs, call, &builder)
            : match_atoms_builder(lhs, call, &builder, &context->scratch);
    if (matched) {
        bindings_builder_take(&builder, bindings);
    } else {
        matched = false;
        bindings_builder_free(&builder);
    }
    if (matched && fresh_equation)
        *fresh_equation = fresh;
    return matched;
}

static bool petta_visiting_contains(
    const PettaSpecializerContext *context, SymbolId head) {
    for (size_t index = 0u;
         index < context->visiting_len; index++) {
        if (context->visiting[index] == head)
            return true;
    }
    return false;
}

static bool petta_visiting_push(
    PettaSpecializerContext *context, SymbolId head) {
    if (!petta_reserve(
            (void **)&context->visiting,
            &context->visiting_cap,
            context->visiting_len + 1u,
            sizeof(*context->visiting))) {
        context->capacity = true;
        return false;
    }
    context->visiting[context->visiting_len++] = head;
    return true;
}

static PettaSpecializationRecord *petta_find_record(
    Space *space, SymbolId source, SymbolId specialized) {
    uint64_t instance = space_instance_id(space);
    for (size_t index = 0u;
         index < g_petta_specializations.len; index++) {
        PettaSpecializationRecord *record =
            &g_petta_specializations.items[index];
        if (!record->withdrawn &&
            record->space == space &&
            record->space_instance == instance &&
            record->source == source &&
            record->specialized == specialized) {
            return record;
        }
    }
    return NULL;
}

static uint64_t petta_selector_mix(uint64_t hash, uint64_t token) {
    return (hash ^ token) * UINT64_C(1099511628211);
}

/* A bounded structural observation under PeTTa term equality. A differing
 * fingerprint refutes equality; a collision still takes atom_eq. Opaque
 * payloads contribute only their kind, so mutable contents never enter a
 * stored fingerprint. Rational unfoldings and unknown metadata decline.
 * The same expansion budget bounds the ordinary discrimination indexes. */
static bool petta_selector_fingerprint(const Atom *root, uint64_t *out) {
    if (!root || !out ||
        !(root->structural_facts & ATOM_STRUCTURAL_FACTS_VALID) ||
        atom_structural_has_rational(root))
        return false;
    struct {
        const Atom *atom;
        unsigned depth;
    } stack[CETTA_INDEX_CHILD_TOKEN_LIMIT + 1u];
    size_t length = 1u;
    stack[0].atom = root;
    stack[0].depth = 0u;
    CettaIndexExpansionBudget budget = cetta_index_expansion_budget();
    uint64_t hash = UINT64_C(1469598103934665603);
    while (length) {
        const Atom *atom = stack[--length].atom;
        unsigned depth = stack[length].depth;
        if (!atom)
            return false;
        hash = petta_selector_mix(hash, atom->kind);
        switch (atom->kind) {
        case ATOM_SYMBOL:
            hash = petta_selector_mix(hash,
                                      atom_symbol_current_id(atom));
            break;
        case ATOM_VAR:
            hash = petta_selector_mix(hash, atom->var_id.base);
            hash = petta_selector_mix(hash, atom->var_id.epoch.word);
            break;
        case ATOM_GROUNDED:
            hash = petta_selector_mix(hash, atom->ground.gkind);
            if (atom->ground.gkind == GV_INT ||
                atom->ground.gkind == GV_INTERNAL_TAG) {
                hash = petta_selector_mix(hash, (uint64_t)atom->ground.ival);
            } else if (atom->ground.gkind == GV_BOOL) {
                hash = petta_selector_mix(hash, atom->ground.bval);
            } else if (atom->ground.gkind == GV_STRING) {
                hash = petta_selector_mix(hash, atom->ground.slen);
                size_t bytes = atom->ground.slen < 16u ? atom->ground.slen : 16u;
                for (size_t index = 0u; index < bytes; index++)
                    hash = petta_selector_mix(
                        hash, (unsigned char)atom->ground.sval[index]);
            }
            break;
        case ATOM_EXPR:
            hash = petta_selector_mix(hash, atom->expr.len);
            if (!cetta_index_expand_expression(&budget, depth, atom->expr.len)) {
                hash = petta_selector_mix(hash, UINT64_MAX);
                break;
            }
            for (CettaExprIndex index = atom->expr.len; index > 0u; index--) {
                if (length >= CETTA_INDEX_CHILD_TOKEN_LIMIT + 1u)
                    return false;
                stack[length].atom = atom->expr.elems[index - 1u];
                stack[length++].depth = depth + 1u;
            }
            break;
        }
    }
    *out = hash;
    return true;
}

typedef struct {
    const Atom *atom;
    uint64_t fingerprint;
    bool known;
} PettaSelectorObservation;

static bool petta_selector_fingerprint_enabled(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *reference = getenv("CETTA_PETTA_SPECIALIZER_FINGERPRINT_REFERENCE");
        enabled = !reference || !*reference || strcmp(reference, "0") == 0;
    }
    /* HE can equate distinct numeric representations. Its selectors retain
     * the complete comparison, even after a PeTTa observation in this thread. */
    return enabled && eval_current_language_id() == CETTA_LANGUAGE_PETTA;
}

/* Borrowed observations live only through this synchronous lookup. An
 * overflow merely uses exact comparison; no value is retained or omitted. */
static bool petta_selector_may_equal(
    const PettaSpecializationBinding *selector, Atom *actual,
    PettaSelectorObservation *observations, size_t *length) {
    if (!selector->fingerprint_known || actual == selector->value)
        return true;
    for (size_t index = 0u; index < *length; index++) {
        if (observations[index].atom == actual)
            return !observations[index].known ||
                observations[index].fingerprint == selector->fingerprint;
    }
    if (*length == 8u)
        return true;
    PettaSelectorObservation *observation = &observations[(*length)++];
    observation->atom = actual;
    observation->known = petta_selector_fingerprint(actual, &observation->fingerprint);
    return !observation->known || observation->fingerprint == selector->fingerprint;
}

/* ── Derived names ───────────────────────────────────────────────────────
 *
 * What a name made here stands for: `f_Spec_[v]` is `f` with the values V at
 * its selectors' positions, `f_Lift_[s]` is `f` with each closure of shape S
 * taken apart into the parts the shape's holes stand for.  The text prints the
 * values alone, and two selections can print alike (one value at two
 * positions, two shapes), so a name is given to one of them only
 * (petta_derived_name).  It keeps that meaning for good, while its equations
 * may leave a space and come back: the table only grows, an entry never
 * changes, and every thread may read it. */
typedef struct {
    uint64_t table; /* the symbol table the names belong to */
    SymbolId name, source;
    bool lifted;
    CettaExprLen lifted_arity;
    PettaSpecializationBinding *selectors;
    size_t selector_len;
} PettaDerivation;

static struct {
    pthread_mutex_t lock;
    Arena values;            /* the selectors' */
    PettaDerivation **slots; /* open addressing, at most half full */
    size_t slot_count, used;
} g_petta_derivations = {.lock = PTHREAD_MUTEX_INITIALIZER};

static PettaDerivation **petta_derivation_slot(uint64_t table, SymbolId name) {
    size_t mask = g_petta_derivations.slot_count - 1u;
    size_t slot = (size_t)(((table << 32 ^ name) * UINT64_C(0x9e3779b97f4a7c15)) >> 32) & mask;
    PettaDerivation **slots = g_petta_derivations.slots;
    while (slots[slot] && (slots[slot]->name != name || slots[slot]->table != table))
        slot = (slot + 1u) & mask;
    return &slots[slot];
}

static const PettaDerivation *petta_derivation_of(SymbolId name) {
    if (!symbol_names_derived_relation(name))
        return NULL;
    pthread_mutex_lock(&g_petta_derivations.lock);
    const PettaDerivation *derivation =
        *petta_derivation_slot(symbol_table_instance_id(g_symbols), name);
    pthread_mutex_unlock(&g_petta_derivations.lock);
    return derivation;
}

/* Give NAME, which means nothing yet, to a selection.  The caller holds the
 * lock. */
static bool petta_derivation_add(SymbolId name, SymbolId source,
                                 const PettaSpecializationBindings *selectors, bool lifted, CettaExprLen arity) {
    if (g_petta_derivations.used * 2u >= g_petta_derivations.slot_count) {
        PettaDerivation **old = g_petta_derivations.slots;
        size_t old_count = g_petta_derivations.slot_count;
        size_t count = old_count ? old_count * 2u : 64u;
        PettaDerivation **slots = calloc(count, sizeof(*slots));
        if (!slots)
            return false;
        if (!old) {
            arena_init(&g_petta_derivations.values);
            arena_set_runtime_kind(&g_petta_derivations.values, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
            arena_set_hashcons(&g_petta_derivations.values, NULL);
        }
        g_petta_derivations.slots = slots;
        g_petta_derivations.slot_count = count;
        for (size_t i = 0u; i < old_count; i++)
            if (old[i])
                *petta_derivation_slot(old[i]->table, old[i]->name) = old[i];
        free(old);
    }
    PettaDerivation *derivation = cetta_malloc(sizeof(*derivation));
    *derivation = (PettaDerivation){
        .table = symbol_table_instance_id(g_symbols), .name = name, .source = source,
        .lifted = lifted, .lifted_arity = lifted ? arity : 0u,
        .selector_len = selectors->len,
        .selectors = cetta_malloc(selectors->len * sizeof(*derivation->selectors))};
    bool ok = true;
    for (size_t at = 0u; at < selectors->len; at++) {
        const PettaSpecializationBinding *given = &selectors->items[at];
        PettaSpecializationBinding *kept = &derivation->selectors[at];
        *kept = (PettaSpecializationBinding){
            .variable = given->variable, .path_len = given->path_len, .positional = given->positional,
            .value = atom_deep_copy(&g_petta_derivations.values, given->value)};
        if (given->path_len) {
            kept->path = cetta_malloc(given->path_len * sizeof(*kept->path));
            memcpy(kept->path, given->path, given->path_len * sizeof(*kept->path));
        }
        ok = ok && kept->value;
        /* A shape's holes take any value, which no fingerprint states. */
        kept->fingerprint_known = kept->value && !atom_has_vars(kept->value) &&
            petta_selector_fingerprint(kept->value, &kept->fingerprint);
    }
    if (!ok) {
        for (size_t at = 0u; at < selectors->len; at++)
            free(derivation->selectors[at].path);
        free(derivation->selectors);
        free(derivation);
        return false;
    }
    *petta_derivation_slot(derivation->table, name) = derivation;
    g_petta_derivations.used++;
    symbol_table_add_flags(g_symbols, name, CETTA_SYMBOL_FLAG_DERIVED_RELATION);
    return true;
}

static bool petta_derivation_is(const PettaDerivation *derivation, SymbolId source,
                                const PettaSpecializationBindings *selectors, bool lifted, CettaExprLen arity) {
    /* Lifting chooses the equations at a particular source arity.
     * Two calls can have equal selectors and different remaining fields. */
    bool same = derivation->source == source && derivation->lifted == lifted &&
        (!lifted || derivation->lifted_arity == arity) &&
        derivation->selector_len == selectors->len;
    for (size_t at = 0u; same && at < selectors->len; at++) {
        const PettaSpecializationBinding *kept = &derivation->selectors[at];
        const PettaSpecializationBinding *given = &selectors->items[at];
        same = kept->positional == given->positional && kept->path_len == given->path_len &&
            (!kept->path_len ||
             memcmp(kept->path, given->path, kept->path_len * sizeof(*kept->path)) == 0) &&
            atom_alpha_eq(kept->value, given->value);
    }
    return same;
}

/* The name of SOURCE specialized to SELECTORS, or lifted over their shapes:
 * its text and, where that already names another selection, a number. */
static SymbolId petta_derived_name(
    PettaSpecializerContext *context, SymbolId source,
    const PettaSpecializationBindings *selectors, bool lifted, CettaExprLen arity) {
    if (!context || source == SYMBOL_ID_NONE || !selectors ||
        selectors->len == 0u) {
        return SYMBOL_ID_NONE;
    }
    PettaStringBuilder builder = {0};
    bool ok =
        petta_string_append_span(
            &builder, symbol_bytes(g_symbols, source),
            symbol_len(g_symbols, source)) &&
        petta_string_append(&builder, lifted ? "_Lift_[" : "_Spec_[");
    for (size_t index = 0u; ok && index < selectors->len; index++) {
        ok = (index == 0u ||
              petta_string_append(&builder, ",")) &&
             petta_specialization_key_atom(
                 &builder, &context->scratch,
                 selectors->items[index].value, 0u);
    }
    ok = ok && petta_string_append(&builder, "]");
    size_t text = builder.len;
    SymbolId result = SYMBOL_ID_NONE;
    pthread_mutex_lock(&g_petta_derivations.lock);
    for (unsigned number = 2u; ok && result == SYMBOL_ID_NONE; number++) {
        SymbolId name = symbol_intern_cstr(g_symbols, builder.bytes);
        const PettaDerivation *known = name != SYMBOL_ID_NONE && symbol_names_derived_relation(name)
            ? *petta_derivation_slot(symbol_table_instance_id(g_symbols), name) : NULL;
        if (known && !petta_derivation_is(known, source, selectors, lifted, arity)) {
            char suffix[16];
            snprintf(suffix, sizeof(suffix), "#%u", number);
            builder.len = text;
            ok = petta_string_append(&builder, suffix);
            continue;
        }
        ok = known || (name != SYMBOL_ID_NONE &&
                       petta_derivation_add(name, source, selectors, lifted, arity));
        if (ok)
            result = name;
    }
    pthread_mutex_unlock(&g_petta_derivations.lock);
    free(builder.bytes);
    if (result == SYMBOL_ID_NONE)
        context->capacity = true;
    return result;
}

static PettaSpecializationRecord *
petta_find_record_for_call(
    PettaSpecializerContext *context,
    SymbolId source, Atom *call) {
    if (!context || source == SYMBOL_ID_NONE || !call ||
        !petta_specializer_route_cache_enabled()) {
        return NULL;
    }
    PettaSelectorObservation observations[8];
    size_t observation_len = 0u;
    PettaSpecializationRecord *shaped = NULL;
    bool fingerprints = petta_selector_fingerprint_enabled();
    uint64_t instance = space_instance_id(context->space);
    for (size_t record_index = 0u;
         record_index < g_petta_specializations.len;
         record_index++) {
        PettaSpecializationRecord *record =
            &g_petta_specializations.items[record_index];
        if (record->withdrawn ||
            record->space != context->space ||
            record->space_instance != instance ||
            record->source != source ||
            record->selector_len == 0u ||
            (record->lifted &&
             record->lifted_arity != call->expr.len - 1u)) {
            continue;
        }
        bool matches = true;
        for (size_t selector_index = 0u;
             selector_index < record->selector_len;
             selector_index++) {
            const PettaSpecializationBinding *selector =
                &record->selectors[selector_index];
            /* A selector read through a `cons` pattern is not a position of
             * the call; only the full analysis matches it. */
            if (!selector->positional) {
                matches = false;
                break;
            }
            Atom *actual = petta_atom_at_path(
                call, selector->path, selector->path_len);
            if (!petta_value_specializable(context, actual) ||
                (fingerprints && !petta_selector_may_equal(
                    selector, actual, observations, &observation_len)) ||
                !petta_selector_admits(context, selector->value, actual, 0u)) {
                matches = false;
                break;
            }
        }
        if (matches && record->sightings) {
            /* A specialization of the value itself may follow. */
            if (!shaped)
                shaped = record;
            continue;
        }
        if (matches) {
            if (petta_specializer_trace_enabled()) {
                fprintf(
                    stderr,
                    "[petta-specializer] route-cache hit %s -> %s\n",
                    symbol_bytes(g_symbols, source),
                    symbol_bytes(
                        g_symbols, record->specialized));
            }
            return record;
        }
    }
    return shaped;
}

static bool petta_record_add(
    PettaSpecializationRecord *record, Atom *artifact,
    PettaSpecializerPatternNode *pattern,
    const PettaPlanNode *rhs_plan) {
    if (!record || !artifact)
        return false;
    if (!petta_reserve(
            (void **)&record->artifacts,
            &record->artifact_cap,
            record->artifact_len + 1u,
            sizeof(*record->artifacts))) {
        return false;
    }
    record->artifacts[record->artifact_len++] =
        (PettaSpecializationArtifact){
            .atom = artifact,
            .pattern = pattern,
            .rhs_plan = rhs_plan,
        };
    return true;
}

/* Membership only: a missing specialized head refutes an artifact lookup.
 * Space identity, alpha equality and source order remain authoritative below.
 * Failed index construction retains the linear route until the next edit. */
static _Thread_local CettaSymbolIndex g_petta_artifact_heads;
static _Thread_local bool g_petta_artifact_heads_attempted;
static _Thread_local bool g_petta_artifact_heads_complete;

static void petta_artifact_heads_clear(void) {
    cetta_symbol_index_free(&g_petta_artifact_heads);
    g_petta_artifact_heads_attempted = false;
    g_petta_artifact_heads_complete = false;
}

static void petta_artifact_head_added(SymbolId head) {
    if (!g_petta_artifact_heads_attempted || !g_petta_artifact_heads_complete ||
        cetta_symbol_index_find(&g_petta_artifact_heads, head) != SIZE_MAX)
        return;
    /* Appending one record extends a complete membership index. Rebuilding
     * all earlier heads here would make repeated specialization quadratic. */
    if (!cetta_symbol_index_put(&g_petta_artifact_heads, head, 0u)) {
        cetta_symbol_index_free(&g_petta_artifact_heads);
        g_petta_artifact_heads_complete = false;
    }
}

static bool petta_artifact_head_possible(SymbolId head) {
    if (g_petta_specializations.len < SNODE_HASH_THRESHOLD)
        return true;
    if (!g_petta_artifact_heads_attempted) {
        g_petta_artifact_heads_attempted = true;
        g_petta_artifact_heads_complete = true;
        for (size_t index = 0u; index < g_petta_specializations.len; index++) {
            SymbolId key = g_petta_specializations.items[index].specialized;
            if (cetta_symbol_index_find(&g_petta_artifact_heads, key) == SIZE_MAX &&
                !cetta_symbol_index_put(&g_petta_artifact_heads, key, 0u)) {
                cetta_symbol_index_free(&g_petta_artifact_heads);
                g_petta_artifact_heads_complete = false;
                break;
            }
        }
    }
    return !g_petta_artifact_heads_complete ||
        cetta_symbol_index_find(&g_petta_artifact_heads, head) != SIZE_MAX;
}

/* The withdrawn relation that has this name in the space. */
static PettaSpecializationRecord *petta_find_withdrawn(
    Space *space, SymbolId specialized) {
    if (!petta_artifact_head_possible(specialized))
        return NULL;
    uint64_t instance = space_instance_id(space);
    for (size_t index = 0u; index < g_petta_specializations.len; index++) {
        PettaSpecializationRecord *record =
            &g_petta_specializations.items[index];
        if (record->withdrawn && record->specialized == specialized &&
            record->space == space && record->space_instance == instance)
            return record;
    }
    return NULL;
}

/* Put the record's equations and types from FIRST on into the space; all or
 * none. */
static bool petta_admit_artifacts(
    PettaSpecializerContext *context, PettaSpecializationRecord *record,
    size_t first) {
    CETTA_SPACE_CHANGES_UNTOLD(told);
    for (size_t index = first; index < record->artifact_len; index++) {
        if (petta_specializer_admit_derived(
                context, record->artifacts[index].atom))
            continue;
        CETTA_SCOPED_THEORY_KEPT(rollback);
        while (index > first) {
            Atom *atom = record->artifacts[--index].atom;
            if (space_remove(context->space, atom) && record->program)
                petta_program_note_remove_one(record->program, context->space, atom);
        }
        context->capacity = true;
        return false;
    }
    return true;
}

/* The record's relation is derived.  Its equations take the place of those
 * that gave its calls back to the source, if it was withdrawn before. */
static bool petta_publish_relation(
    PettaSpecializerContext *context, SymbolId source,
    SymbolId specialized) {
    const PettaSpecializationRecord *withdrawn =
        petta_find_withdrawn(context->space, specialized);
    if (withdrawn)
        petta_remove_record_at(
            (size_t)(withdrawn - g_petta_specializations.items));
    PettaSpecializationRecord *record =
        petta_find_record(context->space, source, specialized);
    if (!petta_admit_artifacts(context, record, 0u))
        return false;
    record->productive = true;
    record->direct_revision = space_equation_revision(context->space);
    return true;
}

/* A record of what the space's program gives for NAME (petta_derived_name). */
static PettaSpecializationRecord *petta_create_record(
    PettaSpecializerContext *context, SymbolId name) {
    const PettaDerivation *derivation = petta_derivation_of(name);
    if (!derivation || !petta_reserve(
            (void **)&g_petta_specializations.items,
            &g_petta_specializations.cap,
            g_petta_specializations.len + 1u,
            sizeof(*g_petta_specializations.items))) {
        context->capacity = true;
        return NULL;
    }
    PettaSpecializationRecord *record =
        &g_petta_specializations.items[
            g_petta_specializations.len++];
    *record = (PettaSpecializationRecord){
        .space = context->space,
        .space_instance = space_instance_id(context->space),
        .program = context->program,
        .persistent = context->persistent,
        .source = derivation->source,
        .specialized = name,
        .selectors = derivation->selectors,
        .selector_len = derivation->selector_len,
        .lifted = derivation->lifted,
    };
    petta_artifact_head_added(name);
    return record;
}

static bool petta_specializer_analyze_call(
    PettaSpecializerContext *context, Atom *call,
    bool materialize, PettaSpecializationAnalysis *analysis);

/*
 * A forwarded call is analyzed while its enclosing source equation is being
 * specialized, before that equation executes.  Its direct arguments must
 * therefore be represented as the values PeTTa's argument evaluator can
 * already determine at that boundary.  In particular, an exact nested call
 * denotes an unknown future result; treating its source head as list data
 * can manufacture a specialization that no evaluated call can satisfy.
 *
 * Under-applications are different: PeTTa deterministically turns them into
 * canonical partial values, so they remain legitimate specialization keys.
 * Unknown/data constructors retain their shape while any executable children
 * are projected by the same rule.  The rule reads source syntax only: a
 * variable's value is already a value, and enters after the source is
 * ready.
 */
/* Data that a ready value holds as it is. */
static bool petta_specializer_part_is_ready(
    const Atom *atom, void *context) {
    (void)context;
    return petta_semantics_is_open_cons_value(atom) ||
        petta_semantics_partial_view(atom, NULL, NULL);
}

/* An application whose head is computed or names a function. */
static bool petta_specializer_part_may_run(
    const Atom *atom, void *context) {
    return atom->kind == ATOM_EXPR && atom->expr.len > 0u &&
        (atom->expr.elems[0]->kind != ATOM_SYMBOL ||
         petta_symbol_is_callable(context, atom_symbol_current_id(atom->expr.elems[0])));
}

static Atom *petta_specializer_ready_value(
    PettaSpecializerContext *context, Atom *atom,
    uint32_t depth) {
    if (!context || !atom || depth > 2048u) {
        if (context)
            context->capacity = true;
        return NULL;
    }
    if (atom->kind != ATOM_EXPR || atom->expr.len == 0u)
        return atom;
    /*
     * The open-cons carrier is a value produced by relational list
     * matching, not executable source syntax.  Its elements have already
     * crossed the argument-demand boundary.  Treat the shared spine as one
     * ready value: descending through it would both reconsider data as code
     * and make specialization proportional to every retained list suffix.
     */
    if (petta_semantics_is_open_cons_value(atom))
        return atom;

    Atom *partial_base = NULL;
    Atom *partial_arguments = NULL;
    if (petta_semantics_partial_view(
            atom, &partial_base, &partial_arguments)) {
        return atom;
    }
    if (!atom_shared_any(atom, petta_specializer_part_may_run,
                         petta_specializer_part_is_ready, context))
        return atom;

    Atom *head = atom->expr.elems[0];
    CettaExprLen supplied = atom->expr.len - 1u;
    if (head->kind != ATOM_SYMBOL) {
        return atom_var_with_id(
            &context->scratch, "__petta_specializer_result",
            fresh_var_id());
    }

    bool callable = petta_symbol_is_callable(
        context, atom_symbol_current_id(head));
    PeTTaNamedArity arity = callable
        ? petta_specializer_named_arity(
              context, head, supplied)
        : (PeTTaNamedArity){0};
    if (callable && (!arity.known || arity.exact ||
                     !arity.larger)) {
        return atom_var_with_id(
            &context->scratch, "__petta_specializer_result",
            fresh_var_id());
    }

    Atom **elements = arena_alloc(
        &context->scratch,
        sizeof(*elements) * (size_t)atom->expr.len);
    if (!elements) {
        context->capacity = true;
        return NULL;
    }
    elements[0] = head;
    for (CettaExprIndex index = 1u;
         index < atom->expr.len; index++) {
        elements[index] = petta_specializer_ready_value(
            context, atom->expr.elems[index], depth + 1u);
        if (!elements[index])
            return NULL;
    }

    if (callable && arity.known && !arity.exact &&
        arity.larger) {
        return petta_semantics_partial_value(
            &context->scratch, head,
            elements + 1u, supplied);
    }
    return atom_expr(
        &context->scratch, elements, atom->expr.len);
}

/* A forwarded source call as the specialized equation would make it ready:
 * the specialization's values stand in the source, as they do in the
 * specialized equation, and each argument is made ready as source is; the
 * remaining variables' values then enter as the data they are. */
static Atom *petta_specializer_ready_call(
    PettaSpecializerContext *context, Atom *source_call,
    const Bindings *bindings, const Bindings *higher_order,
    VarId forwarded_variable, bool *carries_ready) {
    *carries_ready = false;
    Atom **elements = arena_alloc(
        &context->scratch,
        sizeof(*elements) * (size_t)source_call->expr.len);
    if (!elements) {
        context->capacity = true;
        return NULL;
    }
    elements[0] = source_call->expr.elems[0];
    for (CettaExprIndex index = 1u;
         index < source_call->expr.len; index++) {
        Atom *source_argument = source_call->expr.elems[index];
        Atom *specialized = bindings_apply_if_vars(
            higher_order, &context->scratch, source_argument);
        Atom *ready_argument = specialized
            ? petta_specializer_ready_value(context, specialized, 0u)
            : NULL;
        ready_argument = ready_argument
            ? bindings_apply_if_vars(
                  bindings, &context->scratch, ready_argument)
            : NULL;
        if (!ready_argument) {
            context->capacity = true;
            return NULL;
        }
        elements[index] = ready_argument;
        if (petta_atom_contains_variable(
                source_argument, forwarded_variable) &&
            !atom_has_vars(ready_argument)) {
            *carries_ready = true;
        }
    }
    return atom_expr(
        &context->scratch, elements, source_call->expr.len);
}

static bool petta_analyze_forwarded_calls(
    PettaSpecializerContext *context, Atom *rhs,
    const Bindings *bindings, const Bindings *higher_order,
    VarId variable, bool materialize, bool *saw_forward,
    bool *productive) {
    PettaAtomVector stack = {0};
    if (!petta_atom_vector_push(&stack, rhs)) {
        context->capacity = true;
        return false;
    }
    while (stack.len > 0u) {
        Atom *atom = stack.items[--stack.len];
        if (atom->kind != ATOM_EXPR ||
            !atom_variable_bloom_may_contain(atom, variable))
            continue;
        if (atom->expr.len > 1u &&
            atom->expr.elems[0]->kind == ATOM_SYMBOL &&
            petta_symbol_is_callable(
                context, atom_symbol_current_id(atom->expr.elems[0]))) {
            bool carries = false;
            for (CettaExprIndex index = 1u;
                 index < atom->expr.len; index++) {
                if (petta_atom_contains_variable(
                        atom->expr.elems[index], variable)) {
                    carries = true;
                    break;
                }
            }
            if (carries) {
                *saw_forward = true;
                bool carries_ready = false;
                Atom *ready = petta_specializer_ready_call(
                    context, atom, bindings, higher_order, variable,
                    &carries_ready);
                if (!ready) {
                    free(stack.items);
                    return false;
                }
                SymbolId callee = atom_head_symbol_id(ready);
                if (carries_ready &&
                    callee != SYMBOL_ID_NONE &&
                    space_equations_may_match_known_head(
                        context->space, callee)) {
                    PettaSpecializationAnalysis child = {0};
                    if (!petta_specializer_analyze_call(
                            context, ready, materialize,
                            &child)) {
                        free(stack.items);
                        return false;
                    }
                    if (child.productive)
                        *productive = true;
                }
            }
        }
        for (CettaExprIndex index = 0u;
             index < atom->expr.len; index++) {
            if (!petta_atom_vector_push(
                    &stack, atom->expr.elems[index])) {
                context->capacity = true;
                free(stack.items);
                return false;
            }
        }
    }
    free(stack.items);
    return true;
}

static bool petta_rewrite_head(
    Arena *arena, Atom *equation, SymbolId specialized,
    Atom **out) {
    if (out)
        *out = NULL;
    if (!arena || !equation ||
        equation->kind != ATOM_EXPR ||
        equation->expr.len != 3u ||
        !atom_is_symbol_id(
            equation->expr.elems[0], g_builtin_syms.equals)) {
        return false;
    }
    Atom *lhs = equation->expr.elems[1];
    if (!lhs || lhs->kind != ATOM_EXPR ||
        lhs->expr.len == 0u ||
        !cetta_expr_len_mul_fits_size(
            lhs->expr.len, sizeof(Atom *))) {
        return false;
    }
    Atom **elements = arena_alloc(
        arena, sizeof(*elements) * (size_t)lhs->expr.len);
    elements[0] = atom_symbol_id(arena, specialized);
    if (lhs->expr.len > 1u) {
        memcpy(
            elements + 1u, lhs->expr.elems + 1u,
            sizeof(*elements) *
                (size_t)(lhs->expr.len - 1u));
    }
    Atom *specialized_lhs =
        atom_expr(arena, elements, lhs->expr.len);
    Atom *specialized_equation = atom_expr3(
        arena,
        atom_symbol_id(arena, g_builtin_syms.equals),
        specialized_lhs, equation->expr.elems[2]);
    if (out)
        *out = specialized_equation;
    return specialized_equation != NULL;
}

static bool petta_specialization_selectors_match(
    PettaSpecializerContext *context, Atom *call,
    const PettaSpecializationBindings *selectors) {
    if (!context || !call || !selectors || selectors->len == 0u)
        return false;
    for (size_t index = 0u; index < selectors->len; index++) {
        const PettaSpecializationBinding *selector =
            &selectors->items[index];
        Atom *actual = petta_atom_at_path(
            call, selector->path, selector->path_len);
        if (!petta_value_specializable(context, actual) ||
            !petta_selector_admits(context, selector->value, actual, 0u))
            return false;
    }
    return true;
}

/* Match the typed-call scheduler's distinction between syntax arguments
 * and evaluated arguments. A specialization must not rewrite a dispatch in
 * an Atom parameter: that occurrence is data. Mixed overloads cannot share
 * one rewritten syntax tree, so leave that specialization to normal calls. */
enum { PETTA_SPECIALIZE_EVALUATED = 1u, PETTA_SPECIALIZE_DATA = 2u };

static unsigned petta_specializer_argument_mode(
    PettaSpecializerContext *context, Atom *call, CettaExprIndex index) {
    SymbolId head = atom_head_symbol_id(call);
    /* SWI-PeTTa's translator passes these native arguments through
     * untranslated: the atom a space operation adds or removes, and a match
     * pattern. They have no equations to declare an Atom parameter. */
    if (index == 2u &&
        (((head == g_builtin_syms.add_atom ||
           head == g_builtin_syms.remove_atom) && call->expr.len == 3u) ||
         (head == g_builtin_syms.match && call->expr.len == 4u)))
        return PETTA_SPECIALIZE_DATA;
    if (index == 0u || head == SYMBOL_ID_NONE ||
        !space_equations_may_match_known_head(context->space, head) ||
        !space_head_has_arrow_signature(
            context->space, head, call->expr.len - 1u))
        return PETTA_SPECIALIZE_EVALUATED;
    Atom **types = NULL;
    uint32_t count = space_declared_types(
        context->space, SPACE_TYPES_WRITTEN_DISTINCT, &context->scratch, call->expr.elems[0], &types);
    unsigned mode = 0u;
    for (uint32_t i = 0u; i < count; i++) {
        Atom *type = types[i];
        if (!type || type->kind != ATOM_EXPR ||
            type->expr.len != call->expr.len + 1u ||
            !atom_is_symbol_id(type->expr.elems[0], g_builtin_syms.arrow))
            continue;
        Atom *formal = type->expr.elems[index];
        if (formal && formal->kind == ATOM_EXPR && formal->expr.len == 3u &&
            atom_is_symbol_id(formal->expr.elems[0], g_builtin_syms.colon) &&
            formal->expr.elems[1]->kind == ATOM_VAR)
            formal = formal->expr.elems[2];
        mode |= atom_is_symbol_id(formal, g_builtin_syms.atom)
            ? PETTA_SPECIALIZE_DATA : PETTA_SPECIALIZE_EVALUATED;
    }
    free(types);
    if (mode == (PETTA_SPECIALIZE_EVALUATED | PETTA_SPECIALIZE_DATA))
        context->declined = true;
    return mode ? mode : PETTA_SPECIALIZE_EVALUATED;
}

/* Specialization fixes higher-order selectors for the lifetime of a derived
 * relation.  Route recursive calls carrying those same selector values back
 * to that relation once, when the artifact is built, instead of rediscovering
 * the route at every recursive step.  Opaque callable and quotation payloads
 * remain source data.  Applying a canonical partial is expanded exactly as
 * the PeTTa machine expands it before dispatch, exposing ordinary register
 * instructions to later generated-machine compilation. */
static bool petta_lifted_forwards(
    Atom *call, const PettaSpecializationBinding *selectors,
    size_t selector_len);
static Atom *petta_lifted_call(
    Arena *arena, Atom *call, SymbolId specialized,
    const PettaSpecializationBinding *selectors, size_t selector_len,
    bool head);

/* Whether ATOM is an application that the rewriting reads: one of the
 * source relation, or one of a partial value. */
static bool petta_specializer_part_is_rewritten(
    const Atom *atom, void *context) {
    const SymbolId *source = context;
    return atom->kind == ATOM_EXPR && atom->expr.len > 0u &&
        (atom_head_symbol_id(atom) == *source ||
         petta_semantics_partial_view(atom->expr.elems[0], NULL, NULL));
}

static Atom *petta_rewrite_specialized_body(
    PettaSpecializerContext *context, Atom *atom,
    SymbolId source, SymbolId specialized,
    const PettaSpecializationBindings *selectors, CettaExprLen lifted_arity,
    uint32_t depth) {
    if (!context || !atom || depth > 2048u) {
        if (context)
            context->capacity = true;
        return NULL;
    }
    if (atom->kind != ATOM_EXPR || atom->expr.len == 0u)
        return atom;
    /* A constant that holds no such application stays the one it is. */
    if (!atom_has_vars(atom) &&
        !atom_shared_any(atom, petta_specializer_part_is_rewritten, NULL,
                         &source))
        return atom;

    Atom *ignored = NULL;
    SymbolId head = atom_head_symbol_id(atom);
    PeTTaForm form = head == SYMBOL_ID_NONE
        ? PETTA_FORM_NONE : petta_semantics_form(head);
    if (head == g_builtin_syms.quote ||
        head == g_builtin_syms.return_text ||
        form == PETTA_FORM_PREDICATE ||
        form == PETTA_FORM_LAMBDA ||
        petta_semantics_lambda_body(atom, &ignored) ||
        petta_semantics_nullary_lambda_body(atom, &ignored) ||
        petta_semantics_partial_view(atom, NULL, NULL)) {
        return atom;
    }

    Atom *partial_base = NULL;
    Atom *bound = NULL;
    if (petta_semantics_partial_view(
            atom->expr.elems[0], &partial_base, &bound)) {
        CettaExprLen supplied = atom->expr.len - 1u;
        if (!partial_base || !bound || bound->kind != ATOM_EXPR ||
            bound->expr.len > UINT64_MAX - supplied - 1u) {
            context->capacity = true;
            return NULL;
        }
        CettaExprLen combined = bound->expr.len + supplied + 1u;
        if (!cetta_expr_len_mul_fits_size(
                combined, sizeof(Atom *))) {
            context->capacity = true;
            return NULL;
        }
        Atom **elements = arena_alloc(
            &context->scratch,
            sizeof(*elements) * (size_t)combined);
        elements[0] = partial_base;
        if (bound->expr.len > 0u) {
            memcpy(
                elements + 1u, bound->expr.elems,
                sizeof(*elements) * (size_t)bound->expr.len);
        }
        for (CettaExprIndex index = 0u; index < supplied; index++) {
            /* Rewrite after expansion, when the callee's typed argument
             * positions are known. */
            elements[bound->expr.len + index + 1u] =
                atom->expr.elems[index + 1u];
        }
        Atom *expanded = atom_expr(
            &context->scratch, elements, combined);
        if (!expanded)
            return NULL;
        /* The held arguments are values, which the callee receives as they
         * are, as the reference appends a partial's bound terms to the new
         * arguments: where the callee evaluates an argument, a held
         * expression is quoted, so the expansion never runs it as code. */
        for (CettaExprIndex index = 1u; index <= bound->expr.len; index++) {
            Atom *held = elements[index];
            if (held->kind != ATOM_EXPR || held->expr.len == 0u)
                continue;
            unsigned mode = petta_specializer_argument_mode(
                context, expanded, index);
            if (context->declined)
                return NULL;
            if (mode == PETTA_SPECIALIZE_DATA)
                continue;
            elements[index] = atom_expr2(
                &context->scratch,
                atom_symbol_id(&context->scratch, g_builtin_syms.quote),
                held);
            if (!elements[index]) {
                context->capacity = true;
                return NULL;
            }
        }
        expanded = atom_expr(&context->scratch, elements, combined);
        if (!expanded)
            return NULL;
        return petta_rewrite_specialized_body(
            context, expanded, source, specialized,
            selectors, lifted_arity, depth + 1u);
    }

    /* A let* binding list and a case's branch list are data holding code:
     * each binding's value and each branch's body is an occurrence, each
     * pattern is not.  The walk below reads an expression's first element
     * as its head, which would leave the first binding's value and the first
     * branch's body unrouted. */
    CettaExprIndex pair_list = 0u;
    if (head == g_builtin_syms.let_star && atom->expr.len == 3u)
        pair_list = 1u;
    else if (head == g_builtin_syms.case_text && atom->expr.len == 3u)
        pair_list = 2u;
    Atom *pairs = pair_list ? atom->expr.elems[pair_list] : NULL;
    if (pairs && pairs->kind == ATOM_EXPR &&
        cetta_expr_len_mul_fits_size(pairs->expr.len, sizeof(Atom *))) {
        bool all_pairs = true;
        for (CettaExprIndex index = 0u;
             all_pairs && index < pairs->expr.len; index++) {
            Atom *pair = pairs->expr.elems[index];
            all_pairs = pair->kind == ATOM_EXPR && pair->expr.len == 2u;
        }
        if (all_pairs) {
            Atom **routed = arena_alloc(
                &context->scratch,
                sizeof(*routed) * (size_t)pairs->expr.len);
            if (!routed && pairs->expr.len > 0u) {
                context->capacity = true;
                return NULL;
            }
            for (CettaExprIndex index = 0u; index < pairs->expr.len;
                 index++) {
                Atom *pair = pairs->expr.elems[index];
                Atom *value = petta_rewrite_specialized_body(
                    context, pair->expr.elems[1], source, specialized,
                    selectors, lifted_arity, depth + 1u);
                routed[index] = value
                    ? atom_expr2(&context->scratch, pair->expr.elems[0],
                                 value)
                    : NULL;
                if (!routed[index])
                    return NULL;
            }
            /* The let*'s body, or the case's key. */
            CettaExprIndex code_index = pair_list == 1u ? 2u : 1u;
            Atom *code = petta_rewrite_specialized_body(
                context, atom->expr.elems[code_index], source, specialized,
                selectors, lifted_arity, depth + 1u);
            Atom *routed_pairs = atom_expr(
                &context->scratch, routed, pairs->expr.len);
            if (!code || !routed_pairs)
                return NULL;
            return pair_list == 1u
                ? atom_expr3(&context->scratch, atom->expr.elems[0],
                             routed_pairs, code)
                : atom_expr3(&context->scratch, atom->expr.elems[0],
                             code, routed_pairs);
        }
    }

    if (!cetta_expr_len_mul_fits_size(
            atom->expr.len, sizeof(Atom *))) {
        context->capacity = true;
        return NULL;
    }
    Atom **elements = arena_alloc(
        &context->scratch,
        sizeof(*elements) * (size_t)atom->expr.len);
    elements[0] = atom->expr.elems[0];
    for (CettaExprIndex index = 1u; index < atom->expr.len; index++) {
        unsigned mode = petta_specializer_argument_mode(context, atom, index);
        if (context->declined)
            return NULL;
        elements[index] = mode == PETTA_SPECIALIZE_DATA ? atom->expr.elems[index] :
            petta_rewrite_specialized_body(
                context, atom->expr.elems[index],
                source, specialized, selectors, lifted_arity, depth + 1u);
        if (!elements[index])
            return NULL;
    }
    Atom *rewritten = atom_expr(
        &context->scratch, elements, atom->expr.len);
    if (!rewritten)
        return NULL;
    /* A lifted body holds each closure as its shape: a call passing it on
     * unchanged to the same relation calls it on the holes. Other arities
     * have their own equations and keep the original closure argument. */
    if (lifted_arity) {
        if (head != source || rewritten->expr.len - 1u != lifted_arity ||
            !petta_lifted_forwards(rewritten, selectors->items,
                                   selectors->len))
            return rewritten;
        Atom *call = petta_lifted_call(
            &context->scratch, rewritten, specialized, selectors->items,
            selectors->len, false);
        if (!call)
            context->capacity = true;
        return call;
    }
    if (head == source &&
        petta_specialization_selectors_match(
            context, rewritten, selectors)) {
        elements[0] = atom_symbol_id(
            &context->scratch, specialized);
        rewritten = atom_expr(
            &context->scratch, elements, atom->expr.len);
    }
    return rewritten;
}

/*
 * A call whose head is a specialized parameter was a run-time dispatch at its
 * source, and PeTTa runs such a dispatch under an implicit handler: an error
 * its body raises fails that path alone (DispatchErrorScope).  Specializing
 * the parameter to a known callee would make the call direct and drop the
 * handler, so the call is written `(reduce (callee args...))`, which is the
 * dispatch it was, as PeTTa's translator writes it.  Quoted syntax, match
 * patterns and lambda parameters are data and stay as they are; a let's
 * pattern is translated as an expression, so its dispatches are kept too.
 */
typedef struct {
    VarId name;
    bool direct;
} PettaSelectedHead;

/* An equation known to be safe now can change while an operand runs.
 * Keep the dispatch in the derived body wherever that is possible. Its
 * live plan can still prove that today's operands leave the program alone. */
static bool petta_specializer_preserve_dispatch(
    const Atom *call, const PettaSelectedHead *selected, size_t selected_len) {
    if (!call || call->kind != ATOM_EXPR || !call->expr.len ||
        call->expr.elems[0]->kind != ATOM_VAR)
        return false;
    VarId name = call->expr.elems[0]->var_id;
    for (size_t index = 0u; index < selected_len; ++index) {
        if (!var_id_eq(selected[index].name, name)) continue;
        if (!selected[index].direct) return true;
        for (CettaExprIndex i = 1u; i < call->expr.len; ++i) {
            const Atom *arg = call->expr.elems[i];
            if (arg->kind == ATOM_EXPR && arg->expr.len) return true;
        }
    }
    return false;
}

static Atom *petta_specializer_keep_dispatches(
    PettaSpecializerContext *context, Atom *atom,
    const PettaSelectedHead *selected, size_t selected_len, uint32_t depth) {
    if (!context || !atom || depth > 2048u) {
        if (context)
            context->capacity = true;
        return NULL;
    }
    /* A dispatch is headed by a variable. */
    if (atom->kind != ATOM_EXPR || !atom_has_vars(atom))
        return atom;
    Atom *head = atom->expr.elems[0];
    SymbolId head_id = atom_head_symbol_id(atom);
    PeTTaForm form = head_id == SYMBOL_ID_NONE
        ? PETTA_FORM_NONE : petta_semantics_form(head_id);
    CettaExprLen len = atom->expr.len;
    /* A closure's captured tuple holds values. Its first slot is not an
     * executable head, even when specialization selects a callable there. */
    if (head_id == g_builtin_syms.quote ||
        head_id == g_builtin_syms.return_text ||
        form == PETTA_FORM_PREDICATE ||
        petta_semantics_runtime_callable_value(atom))
        return atom;
    if (!cetta_expr_len_mul_fits_size(len, sizeof(Atom *))) {
        context->capacity = true;
        return NULL;
    }
    Atom **elements = arena_alloc(
        &context->scratch, sizeof(*elements) * (size_t)len);
    if (!elements) {
        context->capacity = true;
        return NULL;
    }
    for (CettaExprIndex index = 0u; index < len; index++) {
        Atom *child = atom->expr.elems[index];
        /* A lambda's parameters, and match and unify patterns, are not
         * code.  A let's (and chain's) pattern is: PeTTa translates it as an
         * expression, so a subterm headed by a variable is a run-time
         * dispatch, and keeps its handler when that variable is
         * specialized. */
        bool binder_pattern =
            (form == PETTA_FORM_LET && len == 4u && index == 1u) ||
            (form == PETTA_FORM_CHAIN && len == 4u && index == 2u);
        bool pattern =
            index == 0u ||
            (form == PETTA_FORM_LAMBDA && index == 1u) ||
            (head_id == g_builtin_syms.match && len == 4u &&
             index == 2u) ||
            (head_id == g_builtin_syms.unify && index <= 2u);
        unsigned mode = pattern ? PETTA_SPECIALIZE_DATA :
            petta_specializer_argument_mode(context, atom, index);
        if (context->declined)
            return NULL;
        if (binder_pattern) {
            elements[index] = petta_specializer_keep_dispatches(
                context, child, selected, selected_len, depth + 1u);
        } else if (pattern || mode == PETTA_SPECIALIZE_DATA) {
            elements[index] = child;
        } else if (head_id == g_builtin_syms.let_star && len == 3u &&
                   index == 1u && child->kind == ATOM_EXPR) {
            /* ((pattern value) ...): each value is code. */
            Atom **pairs = arena_alloc(
                &context->scratch,
                sizeof(*pairs) * (size_t)child->expr.len);
            if (!pairs) {
                context->capacity = true;
                return NULL;
            }
            for (CettaExprIndex pair = 0u; pair < child->expr.len;
                 pair++) {
                Atom *binding = child->expr.elems[pair];
                pairs[pair] = binding;
                if (binding->kind != ATOM_EXPR || binding->expr.len != 2u)
                    continue;
                Atom *bound = petta_specializer_keep_dispatches(
                    context, binding->expr.elems[0], selected,
                    selected_len, depth + 1u);
                Atom *value = bound ? petta_specializer_keep_dispatches(
                    context, binding->expr.elems[1], selected,
                    selected_len, depth + 1u) : NULL;
                if (!value)
                    return NULL;
                pairs[pair] = atom_expr2(&context->scratch, bound, value);
            }
            elements[index] = atom_expr(
                &context->scratch, pairs, child->expr.len);
        } else if (head_id == g_builtin_syms.case_text && len == 3u &&
                   index == 2u && child->kind == ATOM_EXPR) {
            /* ((pattern branch) ...): each branch is code. */
            Atom **branches = arena_alloc(
                &context->scratch,
                sizeof(*branches) * (size_t)child->expr.len);
            if (!branches) {
                context->capacity = true;
                return NULL;
            }
            for (CettaExprIndex branch = 0u; branch < child->expr.len;
                 branch++) {
                Atom *arm = child->expr.elems[branch];
                branches[branch] = arm;
                if (arm->kind != ATOM_EXPR || arm->expr.len != 2u)
                    continue;
                Atom *body = petta_specializer_keep_dispatches(
                    context, arm->expr.elems[1], selected,
                    selected_len, depth + 1u);
                if (!body)
                    return NULL;
                branches[branch] = atom_expr2(
                    &context->scratch, arm->expr.elems[0], body);
            }
            elements[index] = atom_expr(
                &context->scratch, branches, child->expr.len);
        } else {
            elements[index] = petta_specializer_keep_dispatches(
                context, child, selected, selected_len, depth + 1u);
        }
        if (!elements[index])
            return NULL;
        /* An authored reduce already owns this application's dispatch.
         * Wrapping its selected head again turns reduce ($f $x) into
         * reduce (reduce (f $x)), which tries to reduce the result value. */
        if (form == PETTA_FORM_REDUCE && len == 2u && index == 1u &&
            child->kind == ATOM_EXPR && child->expr.len > 0u &&
            petta_specializer_preserve_dispatch(child, selected, selected_len) &&
            elements[index]->kind == ATOM_EXPR && elements[index]->expr.len == 2u &&
            atom_is_symbol_id(elements[index]->expr.elems[0], g_builtin_syms.reduce)) {
            elements[index] = elements[index]->expr.elems[1];
        }
    }
    if (head->kind == ATOM_EXPR) {
        elements[0] = petta_specializer_keep_dispatches(
            context, head, selected, selected_len, depth + 1u);
        if (!elements[0])
            return NULL;
    }
    Atom *kept = atom_expr(&context->scratch, elements, len);
    if (!kept) {
        context->capacity = true;
        return NULL;
    }
    if (!petta_specializer_preserve_dispatch(atom, selected, selected_len))
        return kept;
    Atom *dispatch = atom_expr2(
        &context->scratch,
        atom_symbol_id(&context->scratch, g_builtin_syms.reduce), kept);
    if (!dispatch)
        context->capacity = true;
    return dispatch;
}

/*
 * A callee whose every equation returns without raising, whatever its
 * arguments, needs no handler: dropping the handler of a body that raises
 * nothing keeps every path (DispatchErrorScope.
 * recoverList_map_answer_of_no_raise).  Only an operation raises, so a body
 * raises nothing when it is built from variables, data, quoted syntax,
 * `catch`, the control forms, run-time dispatches (each under its own
 * handler), and calls of callees that also raise nothing; a function the
 * engine provides outside the equations may raise.  Every head read
 * is collected, since the direct call depends on each; a cycle among them
 * raises nothing unless an operation on it does.  A profile that checks
 * types can raise a type error at any call, so it decides nothing here.
 */
static bool petta_specializer_callee_raises_nothing(
    PettaSpecializerContext *context, SymbolId head,
    PettaSymbolVector *heads, uint32_t depth);

/* A head the program defines by its equations alone: not a special form,
 * nor an operation or function the engine provides. */
static bool petta_specializer_head_is_equational(SymbolId head) {
    return !petta_program_head_is_intrinsic(head) &&
           petta_semantics_runtime_head(head) ==
               PETTA_RUNTIME_HEAD_ORDINARY &&
           !cetta_petta_head_names_extension(head);
}

typedef struct {
    PettaSpecializerContext *context;
    PettaSymbolVector *heads;
    uint32_t depth;
} PettaRaiseQuestion;

/* Quoted syntax does not run, and a catch keeps what its operand raises. */
static bool petta_specializer_part_raises_nothing(
    const Atom *atom, void *context) {
    (void)context;
    SymbolId head = atom->kind == ATOM_EXPR && atom->expr.len > 0u
        ? atom_head_symbol_id(atom) : SYMBOL_ID_NONE;
    return head != SYMBOL_ID_NONE &&
        (head == g_builtin_syms.quote ||
         petta_semantics_form(head) == PETTA_FORM_CATCH);
}

static bool petta_specializer_head_may_raise(
    const Atom *atom, void *context) {
    PettaRaiseQuestion *question = context;
    SymbolId head = atom->kind == ATOM_EXPR && atom->expr.len > 0u
        ? atom_head_symbol_id(atom) : SYMBOL_ID_NONE;
    if (head == SYMBOL_ID_NONE)
        return false;
    PeTTaForm form = petta_semantics_form(head);
    bool control =
        form == PETTA_FORM_IF || form == PETTA_FORM_LET ||
        form == PETTA_FORM_CHAIN || form == PETTA_FORM_PROGN ||
        form == PETTA_FORM_PROG1 || form == PETTA_FORM_ID ||
        form == PETTA_FORM_REDUCE ||
        head == g_builtin_syms.let_star ||
        head == g_builtin_syms.case_text ||
        head == g_builtin_syms.superpose ||
        head == g_builtin_syms.collapse ||
        head == g_builtin_syms.once ||
        head == g_builtin_syms.op_eq;
    return !control &&
        (!petta_specializer_head_is_equational(head) ||
         !petta_specializer_callee_raises_nothing(
             question->context, head, question->heads,
             question->depth + 1u));
}

static bool petta_specializer_body_raises_nothing(
    PettaSpecializerContext *context, const Atom *body,
    PettaSymbolVector *heads, uint32_t depth) {
    PettaRaiseQuestion question = {context, heads, depth};
    return !atom_shared_any(body, petta_specializer_head_may_raise,
                            petta_specializer_part_raises_nothing, &question);
}

static bool petta_specializer_callee_raises_nothing(
    PettaSpecializerContext *context, SymbolId head,
    PettaSymbolVector *heads, uint32_t depth) {
    for (size_t index = 0u; index < heads->len; index++) {
        if (heads->items[index] == head)
            return true;
    }
    if (depth > 64u || !petta_symbol_vector_push_unique(heads, head))
        return false;
    /* Every equation the cursor offers for the head may run, one whose
     * head is not a symbol included. */
    SpaceEquationCursor cursor;
    if (!space_equation_cursor_init(context->space, head, &cursor))
        return false;
    for (;;) {
        SpaceEquationOccurrenceId id;
        SpaceEquationCursorStep step =
            space_equation_cursor_next(&cursor, &id);
        if (step == SPACE_EQUATION_CURSOR_END)
            return true;
        SpaceEquationOccurrence occurrence;
        if (step == SPACE_EQUATION_CURSOR_INVALIDATED ||
            !space_equation_occurrence_resolve(id, &occurrence) ||
            !occurrence.lhs ||
            !occurrence.rhs ||
            /* Callable subterms in argument patterns run before the RHS.
             * Their errors belong to this dispatch too. */
            !petta_specializer_body_raises_nothing(
                context, occurrence.lhs, heads, depth) ||
            !petta_specializer_body_raises_nothing(
                context, occurrence.rhs, heads, depth))
            return false;
    }
}

/* The selected callee, a symbol naming an ordinary callee that raises
 * nothing, is called directly; the record keeps what that relies on. */
static bool petta_specializer_calls_directly(
    PettaSpecializerContext *context,
    PettaSpecializationRecord *record, const Atom *callee) {
    if (!callee || callee->kind != ATOM_SYMBOL ||
        !petta_specializer_head_is_equational(atom_symbol_current_id(callee)))
        return false;
    PettaSymbolVector heads = {0};
    bool direct = petta_specializer_callee_raises_nothing(
        context, atom_symbol_current_id(callee), &heads, 0u);
    for (size_t index = 0u; direct && index < heads.len; index++) {
        bool known = false;
        for (size_t seen = 0u;
             !known && seen < record->direct_dependency_len; seen++)
            known = record->direct_dependencies[seen] == heads.items[index];
        if (known)
            continue;
        if (!petta_reserve(
                (void **)&record->direct_dependencies,
                &record->direct_dependency_cap,
                record->direct_dependency_len + 1u,
                sizeof(*record->direct_dependencies))) {
            context->capacity = true;
            direct = false;
            break;
        }
        record->direct_dependencies[record->direct_dependency_len++] =
            heads.items[index];
    }
    free(heads.items);
    return direct;
}

/* A call through a parameter is decided when its operands are done, unless
 * the callee has a declared type. If it takes another number of operands and
 * one of them still runs, that one can add the equation the call needs.
 * Naming the callee would decide it before, as a partial call or as an
 * error, so the call stays a dispatch. */
typedef struct {
    PettaSpecializerContext *context;
    VarId parameter;
    Atom *callee;
} PettaWaitingCall;

static bool petta_specializer_call_waits(const Atom *atom, void *context) {
    const PettaWaitingCall *call = context;
    if (atom->kind != ATOM_EXPR || atom->expr.len < 2u ||
        atom->expr.elems[0]->kind != ATOM_VAR ||
        !var_id_eq(atom->expr.elems[0]->var_id, call->parameter) ||
        petta_specializer_named_arity(call->context, call->callee,
                                      atom->expr.len - 1u).exact)
        return false;
    for (CettaExprIndex index = 1u; index < atom->expr.len; index++)
        if (atom->expr.elems[index]->kind == ATOM_EXPR &&
            atom->expr.elems[index]->expr.len > 0u)
            return true;
    return false;
}

static bool petta_specializer_is_quoted(const Atom *atom, void *context) {
    (void)context;
    return atom->kind == ATOM_EXPR && atom->expr.len > 0u &&
           atom_head_symbol_id(atom) == g_builtin_syms.quote;
}

/* Equations can arrive by a path that does not report each atom, an import
 * among them, so a specialization reused after the program changed has its
 * direct calls checked again: every head they relied on must still be one
 * the program defines by equations that raise nothing.  The heads read are
 * refreshed with the revision. */
static bool petta_record_direct_calls_hold(
    PettaSpecializerContext *context, PettaSpecializationRecord *record) {
    uint64_t revision = space_equation_revision(context->space);
    if (record->direct_dependency_len == 0u ||
        record->direct_revision == revision)
        return true;
    PettaSymbolVector heads = {0};
    bool hold = true;
    for (size_t index = 0u;
         hold && index < record->direct_dependency_len; index++) {
        SymbolId head = record->direct_dependencies[index];
        hold = petta_specializer_head_is_equational(head) &&
            petta_specializer_callee_raises_nothing(
                context, head, &heads, 0u);
    }
    if (!hold) {
        free(heads.items);
        return false;
    }
    free(record->direct_dependencies);
    record->direct_dependencies = heads.items;
    record->direct_dependency_len = heads.len;
    record->direct_dependency_cap = heads.cap;
    record->direct_revision = revision;
    return true;
}

static void petta_specializer_invalidate(
    Space *space, SymbolId source, bool open_equation);

/*
 * Lifting a relation by closure shape.  A relation that takes a closure as
 * an argument, reads it with a variable its head uses once and its body
 * never binds again, and is untyped at that arity, is derived once per
 * closure shape (petta_selector_shape) rather than once per closure value.
 * The lifted relation takes, at the closure's position, the parts the
 * shape's holes stand for; its body applies the callee to them, a call of
 * the source passing the same closure on calls the lifted relation, and any
 * other occurrence of the closure rebuilds it from them.  Every closure of
 * the shape then shares one derived relation, and the derivation never
 * reads what a closure carries, so the lifted call answers as the source
 * call does.
 */

/* Whether `variable` occurs where a binder reads a pattern or a lambda its
 * parameters, as petta_specializer_keep_dispatches reads them. */
static bool petta_variable_rebound(
    const Atom *atom, VarId variable, uint32_t depth) {
    if (!atom || atom->kind != ATOM_EXPR ||
        !atom_variable_bloom_may_contain(atom, variable))
        return false;
    if (depth > 2048u)
        return true;
    SymbolId head_id = atom_head_symbol_id((Atom *)atom);
    PeTTaForm form = head_id == SYMBOL_ID_NONE
        ? PETTA_FORM_NONE : petta_semantics_form(head_id);
    CettaExprLen len = atom->expr.len;
    for (CettaExprIndex index = 0u; index < len; index++) {
        Atom *child = atom->expr.elems[index];
        bool pattern =
            (form == PETTA_FORM_LAMBDA && index == 1u) ||
            (form == PETTA_FORM_LET && len == 4u && index == 1u) ||
            (form == PETTA_FORM_CHAIN && len == 4u && index == 2u) ||
            (head_id == g_builtin_syms.match && len == 4u &&
             index == 2u) ||
            (head_id == g_builtin_syms.unify && index >= 1u &&
             index <= 2u);
        if (pattern) {
            if (petta_atom_contains_variable(child, variable))
                return true;
            continue;
        }
        /* ((pattern code) ...) of a let* or a case. */
        if (((head_id == g_builtin_syms.let_star && index == 1u) ||
             (head_id == g_builtin_syms.case_text && index == 2u)) &&
            len == 3u && child->kind == ATOM_EXPR) {
            for (CettaExprIndex pair = 0u; pair < child->expr.len;
                 pair++) {
                Atom *binding = child->expr.elems[pair];
                if (binding->kind != ATOM_EXPR ||
                    binding->expr.len != 2u) {
                    if (petta_atom_contains_variable(binding, variable))
                        return true;
                    continue;
                }
                if (petta_atom_contains_variable(
                        binding->expr.elems[0], variable) ||
                    petta_variable_rebound(
                        binding->expr.elems[1], variable, depth + 1u))
                    return true;
            }
            continue;
        }
        if (petta_variable_rebound(child, variable, depth + 1u))
            return true;
    }
    return false;
}

/* The number of occurrences of `variable` in `atom`, up to two. */
static unsigned petta_variable_occurrences(Atom *atom, VarId variable) {
    if (atom->kind == ATOM_VAR)
        return var_id_eq(atom->var_id, variable) ? 1u : 0u;
    if (atom->kind != ATOM_EXPR ||
        !atom_variable_bloom_may_contain(atom, variable))
        return 0u;
    unsigned count = 0u;
    for (CettaExprIndex index = 0u; count < 2u && index < atom->expr.len;
         index++)
        count += petta_variable_occurrences(atom->expr.elems[index], variable);
    return count;
}

/* The holes of a shape, its variables, read in one fixed order: the holes
 * themselves, or, given a value of the shape, the parts of it they stand
 * for. */
static bool petta_shape_holes(
    const Atom *shape, Atom *value, PettaAtomVector *holes, uint32_t depth) {
    if (depth > 64u)
        return false;
    if (shape->kind == ATOM_VAR)
        return petta_atom_vector_push(holes, value ? value : (Atom *)shape);
    if (shape->kind != ATOM_EXPR)
        return true;
    if (value && (value->kind != ATOM_EXPR ||
                  value->expr.len != shape->expr.len))
        return false;
    for (CettaExprIndex index = 0u; index < shape->expr.len; index++) {
        if (!petta_shape_holes(
                shape->expr.elems[index],
                value ? value->expr.elems[index] : NULL, holes, depth + 1u))
            return false;
    }
    return true;
}

/* Whether a call of the source passes each lifted closure on unchanged:
 * the argument at each selector's position is the shape itself, as the
 * lifted body holds it. */
static bool petta_lifted_forwards(
    Atom *call, const PettaSpecializationBinding *selectors,
    size_t selector_len) {
    for (size_t index = 0u; index < selector_len; index++) {
        CettaExprIndex position = selectors[index].path[0];
        if (position >= call->expr.len ||
            !atom_eq(call->expr.elems[position], selectors[index].value))
            return false;
    }
    return true;
}

/* `call`, a call of a lifted relation's source or the head of one of its
 * equations, as the lifted relation `specialized` takes it: the closure at
 * each selector's position replaced by what the shape's holes stand for, the
 * holes themselves for a head (`head`, copied into `arena`), the parts of
 * the closure value for a call. */
static Atom *petta_lifted_call(
    Arena *arena, Atom *call, SymbolId specialized,
    const PettaSpecializationBinding *selectors, size_t selector_len,
    bool head) {
    PettaAtomVector elements = {0};
    bool ok = petta_atom_vector_push(
        &elements, atom_symbol_id(arena, specialized));
    for (CettaExprIndex index = 1u; ok && index < call->expr.len; index++) {
        Atom *argument = call->expr.elems[index];
        const PettaSpecializationBinding *selector = NULL;
        for (size_t at = 0u; !selector && at < selector_len; at++) {
            if (selectors[at].path[0] == index)
                selector = &selectors[at];
        }
        if (!selector) {
            ok = petta_atom_vector_push(&elements, argument);
            continue;
        }
        size_t first = elements.len;
        ok = petta_shape_holes(
            selector->value, head ? NULL : argument, &elements, 0u);
        for (size_t hole = first; ok && head && hole < elements.len; hole++) {
            elements.items[hole] = atom_deep_copy(arena, elements.items[hole]);
            ok = elements.items[hole] != NULL;
        }
    }
    Atom *lifted = ok && cetta_expr_len_mul_fits_size(
            (CettaExprLen)elements.len, sizeof(Atom *))
        ? atom_expr(arena, elements.items, (CettaExprLen)elements.len)
        : NULL;
    free(elements.items);
    return lifted;
}

/* SHAPE with each hole filled by the next of CALL's elements from *NEXT on,
 * which petta_shape_holes read there. */
static Atom *petta_shape_filled(Arena *arena, Atom *shape, Atom *call,
                                CettaExprIndex *next, uint32_t depth) {
    if (shape->kind == ATOM_VAR)
        return *next < call->expr.len ? call->expr.elems[(*next)++] : NULL;
    if (!atom_has_vars(shape))
        return atom_deep_copy(arena, shape);
    if (depth > 64u || shape->kind != ATOM_EXPR ||
        !cetta_expr_len_mul_fits_size(shape->expr.len, sizeof(Atom *)))
        return NULL;
    Atom **elements = arena_alloc(arena, sizeof(*elements) * (size_t)shape->expr.len);
    for (CettaExprIndex index = 0u; index < shape->expr.len; index++) {
        elements[index] = petta_shape_filled(arena, shape->expr.elems[index], call, next, depth + 1u);
        if (!elements[index])
            return NULL;
    }
    return atom_sequence_like(arena, shape, elements, shape->expr.len);
}

Atom *petta_specializer_source_call(Arena *arena, Atom *call) {
    const PettaDerivation *derivation = call && call->kind == ATOM_EXPR && call->expr.len
        ? petta_derivation_of(atom_head_symbol_id(call)) : NULL;
    if (!derivation)
        return NULL;
    PettaAtomVector elements = {0};
    bool ok = petta_atom_vector_push(&elements, atom_symbol_id(arena, derivation->source));
    for (CettaExprIndex next = 1u; ok && next < call->expr.len;) {
        Atom *shape = NULL;
        for (size_t at = 0u; derivation->lifted && !shape && at < derivation->selector_len; at++)
            if (derivation->selectors[at].path[0] == elements.len)
                shape = derivation->selectors[at].value;
        Atom *argument = shape ? petta_shape_filled(arena, shape, call, &next, 0u)
                               : call->expr.elems[next++];
        ok = argument && petta_atom_vector_push(&elements, argument);
    }
    Atom *source = ok ? atom_expr(arena, elements.items, (CettaExprLen)elements.len) : NULL;
    free(elements.items);
    return source;
}

/* Whether a call's closures lift, and their shapes, each selecting at its
 * position: every selected value is a closure whose shape has a hole,
 * passed as an argument of its own; the relation is untyped at the call's
 * arity; and each of its equations of that arity reads the argument with a
 * variable its head uses once and its body never binds again (the Lifts
 * conditions of the closure specialization square). */
static bool petta_candidates_lift(
    PettaSpecializerContext *context, SymbolId source, Atom *call,
    const PettaAtomVector *equations,
    const PettaSpecializationBindings *candidates,
    PettaSpecializationBindings *shapes) {
    if (space_head_has_arrow_signature(
            context->space, source, call->expr.len - 1u))
        return false;
    for (size_t index = 0u; index < candidates->len; index++) {
        const PettaSpecializationBinding *candidate = &candidates->items[index];
        if (candidate->path_len != 1u || !candidate->positional ||
            !petta_semantics_partial_view(candidate->value, NULL, NULL))
            return false;
        Atom *shape = petta_selector_shape_of(context, candidate);
        if (!shape) {
            context->capacity = true;
            return false;
        }
        if (!atom_has_vars(shape))
            return false;
    }
    for (size_t equation = 0u; equation < equations->len; equation++) {
        Atom *atom = equations->items[equation];
        Atom *lhs = atom->expr.elems[1];
        if (lhs->expr.len != call->expr.len)
            continue;
        for (size_t index = 0u; index < candidates->len; index++) {
            Atom *formal = lhs->expr.elems[candidates->items[index].path[0]];
            if (formal->kind != ATOM_VAR ||
                petta_variable_occurrences(lhs, formal->var_id) != 1u ||
                petta_variable_rebound(
                    atom->expr.elems[2], formal->var_id, 0u))
                return false;
        }
    }
    for (size_t index = 0u; index < candidates->len; index++) {
        const PettaSpecializationBinding *candidate = &candidates->items[index];
        CettaExprIndex *path = cetta_malloc(sizeof(*path));
        path[0] = candidate->path[0];
        if (!petta_binding_vector_push_unique(
                shapes, candidate->variable,
                petta_selector_shape_of(context, candidate), path, 1u,
                true)) {
            context->capacity = true;
            return false;
        }
    }
    return true;
}

/* The equation of HEAD and BODY, which the persistent arena holds, for the
 * record's relation.  The body holds the SHAPES as values; for CALLEE see
 * petta_program_plan_derived_add. */
static bool petta_derive_equation(
    PettaSpecializerContext *context, PettaSpecializationRecord *record,
    Atom *head, Atom *body, SymbolId callee,
    const PettaSpecializationBinding *shapes, size_t shape_len) {
    /* The equation, then the shapes.  One frame owns every variable of the
     * equation, the holes included, as for an equation the space holds; the
     * held shapes are instantiated with it. */
    Atom **terms = cetta_malloc(sizeof(*terms) * (shape_len + 1u));
    if (!terms) {
        context->capacity = true;
        return false;
    }
    terms[0] = head && body
        ? atom_expr3(
              context->persistent,
              atom_symbol_id(context->persistent, g_builtin_syms.equals),
              head, body)
        : NULL;
    for (size_t at = 0u; at < shape_len; at++)
        terms[at + 1u] = shapes[at].value;
    Atom *derived = terms[0] &&
            cetta_instantiate_frame_terms(
                context->persistent, terms, shape_len + 1u)
        ? terms[0] : NULL;
    const PettaPlanNode *equation_plan =
        derived && context->program
            ? petta_program_plan_derived_add(
                  context->program, derived, callee, terms + 1u, shape_len)
            : NULL;
    free(terms);
    bool ok = derived && !context->capacity &&
        (!context->program || equation_plan) &&
        petta_record_add(
            record, derived, NULL, petta_plan_child(equation_plan, 2u));
    if (!ok && !context->declined)
        context->capacity = true;
    return ok;
}

/* The lifted relation for `shapes` (petta_candidates_lift): each source
 * equation of the call's arity with its closure parameters replaced by the
 * shapes, the closures' applications expanded and the calls passing them on
 * routed back (petta_rewrite_specialized_body), and the head taking the
 * holes in their place. */
static bool petta_materialize_lifted(
    PettaSpecializerContext *context, SymbolId source,
    SymbolId specialized, const PettaAtomVector *equations,
    const PettaSpecializationBindings *shapes, CettaExprLen arity) {
    CETTA_SPACE_CHANGES_UNTOLD(told);
    if (petta_find_record(context->space, source, specialized))
        return true;
    PettaSpecializationRecord *record =
        petta_create_record(context, specialized);
    if (!record)
        return false;
    record->lifted = true;
    record->lifted_arity = arity;
    bool ok = true;
    for (size_t index = 0u; ok && index < equations->len; index++) {
        ArenaMark mark = arena_mark(&context->scratch);
        Atom *source_equation = cetta_instantiate_frame_syntax(
            &context->scratch, equations->items[index]);
        if (!source_equation) {
            context->capacity = true;
            ok = false;
            break;
        }
        Atom *lhs = source_equation->expr.elems[1];
        if (lhs->expr.len != arity + 1u) {
            arena_reset(&context->scratch, mark);
            continue;
        }
        Bindings selected;
        bindings_init(&selected);
        PettaSelectedHead *selected_heads = arena_alloc(
            &context->scratch, sizeof(*selected_heads) * shapes->len);
        if (shapes->len && !selected_heads) {
            context->capacity = true;
            ok = false;
        }
        size_t selected_len = 0u;
        for (size_t at = 0u; ok && at < shapes->len; at++) {
            Atom *formal = lhs->expr.elems[shapes->items[at].path[0]];
            ok = formal->kind == ATOM_VAR &&
                bindings_add_id(&selected, formal->var_id, atom_symbol_current_id(formal),
                                shapes->items[at].value);
            /* A closure is never called directly: each application stays
             * the dispatch it was (petta_specializer_keep_dispatches). */
            if (ok)
                selected_heads[selected_len++] = (PettaSelectedHead){formal->var_id, false};
        }
        Atom *kept_rhs = ok
            ? petta_specializer_keep_dispatches(
                  context, source_equation->expr.elems[2],
                  selected_heads, selected_len, 0u)
            : NULL;
        Atom *selected_rhs = kept_rhs
            ? bindings_apply_if_vars(&selected, &context->scratch, kept_rhs)
            : NULL;
        bindings_free(&selected);
        Atom *rewritten = selected_rhs
            ? petta_rewrite_specialized_body(
                  context, selected_rhs, source, specialized, shapes, arity,
                  0u)
            : NULL;
        Atom *promoted = rewritten
            ? atom_deep_copy(context->persistent, rewritten) : NULL;
        Atom *head = promoted
            ? petta_lifted_call(context->persistent, lhs, specialized,
                                shapes->items, shapes->len, true)
            : NULL;
        ok = petta_derive_equation(
            context, record, head, promoted, SYMBOL_ID_NONE,
            shapes->items, shapes->len);
        if (ok)
            petta_specializer_trace_atom(
                "lifted equation: ",
                record->artifacts[record->artifact_len - 1u].atom);
        arena_reset(&context->scratch, mark);
    }
    return ok && petta_publish_relation(context, source, specialized);
}

static bool petta_materialize_specialization(
    PettaSpecializerContext *context, SymbolId source,
    SymbolId specialized, const PettaAtomVector *equations,
    const PettaSpecializationBindings *candidates) {
    CETTA_SPACE_CHANGES_UNTOLD(told);
    if (petta_find_record(
            context->space, source, specialized)) {
        return true;
    }
    PettaSpecializationRecord *record =
        petta_create_record(context, specialized);
    if (!record)
        return false;

    for (size_t index = 0u;
         index < equations->len; index++) {
        ArenaMark mark = arena_mark(&context->scratch);
        Atom *source_equation = cetta_instantiate_frame_syntax(&context->scratch, equations->items[index]);
        if (!source_equation) {
            context->capacity = true;
            return false;
        }

        Bindings selected;
        bindings_init(&selected);
        Atom *lhs = source_equation->expr.elems[1];
        for (size_t binding_index = 0u;
             binding_index < candidates->len;
             binding_index++) {
            const PettaSpecializationBinding *candidate =
                &candidates->items[binding_index];
            Atom *formal = petta_atom_at_path(
                lhs, candidate->path, candidate->path_len);
            if (!formal || formal->kind != ATOM_VAR)
                continue;
            if (!bindings_add_id(
                    &selected, formal->var_id,
                    atom_symbol_current_id(formal), candidate->value)) {
                context->capacity = true;
                bindings_free(&selected);
                return false;
            }
        }
        PettaSelectedHead *selected_heads = candidates->len
            ? arena_alloc(&context->scratch,
                          sizeof(*selected_heads) * candidates->len)
            : NULL;
        if (candidates->len && !selected_heads) context->capacity = true;
        size_t selected_len = 0u;
        for (size_t binding_index = 0u;
             selected_heads && binding_index < candidates->len;
             binding_index++) {
            Atom *formal = petta_atom_at_path(
                lhs, candidates->items[binding_index].path,
                candidates->items[binding_index].path_len);
            if (!formal || formal->kind != ATOM_VAR)
                continue;
            PettaWaitingCall waiting = {
                context, formal->var_id, candidates->items[binding_index].value};
            bool waits = waiting.callee->kind == ATOM_SYMBOL &&
                !space_head_declares_type(
                    context->space, atom_symbol_current_id(waiting.callee)) &&
                atom_shared_any(source_equation->expr.elems[2],
                                petta_specializer_call_waits,
                                petta_specializer_is_quoted, &waiting);
            selected_heads[selected_len++] = (PettaSelectedHead){
                formal->var_id, !waits && petta_specializer_calls_directly(
                    context, record, candidates->items[binding_index].value)};
        }
        if (context->capacity) {
            bindings_free(&selected);
            return false;
        }
        Atom *kept_rhs = petta_specializer_keep_dispatches(
            context, source_equation->expr.elems[2],
            selected_heads, selected_len, 0u);
        /* The head keeps its parameters, so a call binds each selected one
         * to the value it passes, however that value is spelled; the body
         * holds the selected term, as the reference's specialized clause
         * does, and the parameter no longer occurs there. */
        Atom *selected_rhs = kept_rhs
            ? bindings_apply_if_vars(
                  &selected, &context->scratch, kept_rhs)
            : NULL;
        Atom *substituted = selected_rhs
            ? atom_expr3(
                  &context->scratch, source_equation->expr.elems[0],
                  lhs, selected_rhs)
            : NULL;
        Atom *rewritten = substituted
            ? petta_rewrite_specialized_body(
                  context, substituted, source, specialized,
                  candidates, 0u, 0u)
            : NULL;
        Atom *promoted = rewritten
            ? atom_deep_copy(
                  context->persistent, rewritten)
            : NULL;
        Atom *derived = NULL;
        bool built = promoted &&
            petta_rewrite_head(
                context->persistent, promoted,
                specialized, &derived);
        PettaSpecializerPatternNode *pattern =
            built && derived
            ? petta_pattern_build(
                  context,
                  source_equation->expr.elems[1],
                  derived->expr.elems[1],
                  &selected)
            : NULL;
        /* Every selected partial application stands in the derived
         * equation as the value it is. */
        Atom **held = candidates->len
            ? arena_alloc(&context->scratch,
                          sizeof(*held) * candidates->len)
            : NULL;
        size_t held_len = 0u;
        for (size_t binding_index = 0u;
             held && binding_index < candidates->len; binding_index++) {
            Atom *value = candidates->items[binding_index].value;
            if (petta_semantics_partial_view(value, NULL, NULL))
                held[held_len++] = value;
        }
        const PettaPlanNode *equation_plan =
            built && derived && context->program
                ? petta_program_plan_derived_add(
                      context->program, derived, SYMBOL_ID_NONE, held,
                      held_len)
                : NULL;
        const PettaPlanNode *rhs_plan =
            petta_plan_child(equation_plan, 2u);
        bindings_free(&selected);
        if (!built || !derived || context->capacity ||
            (context->program && !rhs_plan) ||
            !petta_record_add(
                record, derived, pattern, rhs_plan)) {
            petta_pattern_free(pattern);
            context->capacity = true;
            return false;
        }
        if (petta_specializer_trace_enabled()) {
            fprintf(
                stderr,
                "[petta-specializer] structural pattern map=%u\n",
                pattern ? 1u : 0u);
        }
        petta_specializer_trace_atom("derived equation: ", derived);
        petta_specializer_trace_variables(derived);
        arena_reset(&context->scratch, mark);
    }

    Atom *source_atom =
        atom_symbol_id(&context->scratch, source);
    Atom **types = NULL;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_DECLARED_TYPE_SPECIALIZER_COPY);
    uint32_t type_count = space_declared_types(
        context->space, SPACE_TYPES_WRITTEN_DISTINCT, &context->scratch, source_atom, &types);
    for (uint32_t index = 0u; index < type_count; index++) {
        Atom *promoted_type = atom_deep_copy(
            context->persistent, types[index]);
        Atom *annotation = promoted_type
            ? atom_expr3(
            context->persistent,
            atom_symbol_id(
                context->persistent,
                g_builtin_syms.colon),
            atom_symbol_id(
                context->persistent, specialized),
            promoted_type)
            : NULL;
        if (!annotation ||
            !petta_record_add(
                record, annotation, NULL, NULL)) {
            free(types);
            context->capacity = true;
            return false;
        }
        petta_specializer_trace_atom("derived type: ", annotation);
    }
    free(types);
    return petta_publish_relation(context, source, specialized);
}

enum { PETTA_SPECIALIZER_SIGHTINGS = 64u };

/* Whether `variable` occurs in an argument of a call in `rhs`, where it is
 * passed on (petta_analyze_forwarded_calls); true when the walk cannot be
 * made. */
static bool petta_variable_is_passed(
    PettaSpecializerContext *context, Atom *rhs, VarId variable) {
    PettaAtomVector stack = {0};
    if (!petta_atom_vector_push(&stack, rhs))
        return true;
    bool passed = false;
    while (!passed && stack.len > 0u) {
        Atom *atom = stack.items[--stack.len];
        if (atom->kind != ATOM_EXPR ||
            !atom_variable_bloom_may_contain(atom, variable))
            continue;
        bool call = atom->expr.len > 1u &&
            atom->expr.elems[0]->kind == ATOM_SYMBOL &&
            petta_symbol_is_callable(context, atom_symbol_current_id(atom->expr.elems[0]));
        for (CettaExprIndex index = 0u;
             !passed && index < atom->expr.len; index++) {
            passed = (call && index > 0u &&
                      petta_atom_contains_variable(
                          atom->expr.elems[index], variable)) ||
                !petta_atom_vector_push(&stack, atom->expr.elems[index]);
        }
    }
    free(stack.items);
    return passed;
}

/* Whether an equation of the relation may pass a selected closure on.  An
 * equation whose head has a ground value at a selector's path never binds
 * the closure; one that reads it with a pattern, or binds a term around it,
 * counts as passing it. */
static bool petta_relation_passes_selectors(
    PettaSpecializerContext *context, const PettaAtomVector *equations,
    const PettaSpecializationBindings *selectors) {
    for (size_t index = 0u; index < equations->len; index++) {
        Atom *equation = equations->items[index];
        if (!equation || equation->kind != ATOM_EXPR ||
            equation->expr.len != 3u)
            return true;
        for (size_t selector = 0u; selector < selectors->len; selector++) {
            const PettaSpecializationBinding *binding =
                &selectors->items[selector];
            Atom *at = binding->positional
                ? petta_atom_at_path(equation->expr.elems[1], binding->path,
                                     binding->path_len)
                : NULL;
            if (at && !atom_has_vars(at))
                continue;
            if (!at || at->kind != ATOM_VAR ||
                petta_variable_is_passed(context, equation->expr.elems[2],
                                         at->var_id))
                return true;
        }
    }
    return false;
}

/* The fingerprint of the values a call passes at a record's selectors; false
 * when one is not positional or has no fingerprint. */
static bool petta_record_call_print(
    const PettaSpecializationRecord *record, Atom *call, uint64_t *out) {
    uint64_t print = UINT64_C(1469598103934665603);
    for (size_t index = 0u; index < record->selector_len; index++) {
        const PettaSpecializationBinding *selector = &record->selectors[index];
        uint64_t value_print = 0u;
        Atom *value = selector->positional
            ? petta_atom_at_path(call, selector->path, selector->path_len)
            : NULL;
        if (!value || !petta_selector_fingerprint(value, &value_print))
            return false;
        print = petta_selector_mix(print, value_print);
    }
    *out = print;
    return true;
}

/* Note a value's sighting in its shape's ring; whether it was seen before. */
static bool petta_record_sight(PettaSpecializationRecord *record,
                               uint64_t print) {
    for (uint32_t index = 0u; index < record->sighting_len; index++) {
        if (record->sightings[index] == print)
            return true;
    }
    record->sightings[record->sighting_next] = print;
    record->sighting_next =
        (record->sighting_next + 1u) % PETTA_SPECIALIZER_SIGHTINGS;
    if (record->sighting_len < PETTA_SPECIALIZER_SIGHTINGS)
        record->sighting_len++;
    return false;
}

/* Whether a closure value is seen for the first time, and so runs the
 * relation as written instead of being specialized.  It is asked only of a
 * relation no equation of which passes its closures on, which applies each
 * a fixed number of times per answer: its calls with a value count the
 * value's applications.  A value is specialized at its second sighting, as
 * a tiered compiler compiles what it has seen run: a closure applied once
 * never pays for a specialization, and one applied again pays one
 * unspecialized call.  Values are told apart within their shape
 * (petta_selector_shape), whose record keeps a ring of the values'
 * fingerprints and is made here at the shape's first sighting.  A closure
 * that carries no data, or a value without a fingerprint, is specialized
 * at once, as is any closure passed on, whose calls the relation's run
 * makes without coming back here. */
static bool petta_specializer_first_sight(
    PettaSpecializerContext *context, SymbolId source,
    const PettaAtomVector *equations,
    const PettaSpecializationBindings *candidates, Atom *call) {
    PettaSpecializationBindings shapes = {0};
    if (!petta_reserve((void **)&shapes.items, &shapes.cap,
                       candidates->len, sizeof(*shapes.items))) {
        context->capacity = true;
        return false;
    }
    bool abstracted = false;
    for (size_t index = 0u; index < candidates->len; index++) {
        PettaSpecializationBinding shape = candidates->items[index];
        shape.value = petta_selector_shape_of(context, &shape);
        if (!shape.value) {
            context->capacity = true;
            free(shapes.items);
            return false;
        }
        abstracted = abstracted || atom_has_vars(shape.value);
        shapes.items[shapes.len++] = shape;
    }
    bool first = false;
    SymbolId symbol = abstracted
        ? petta_derived_name(context, source, &shapes, false, 0u)
        : SYMBOL_ID_NONE;
    if (symbol != SYMBOL_ID_NONE) {
        PettaSpecializationRecord *record =
            petta_find_record(context->space, source, symbol);
        /* A shape's record routes calls that meet any of the relation's
         * equations, so its sightings are kept only for a relation none of
         * whose equations passes the closure on. */
        if (!record &&
            !petta_relation_passes_selectors(context, equations, candidates)) {
            record = petta_create_record(context, symbol);
            if (record) {
                record->negative = true;
                record->sightings = cetta_malloc(
                    sizeof(*record->sightings) * PETTA_SPECIALIZER_SIGHTINGS);
            }
        }
        uint64_t print = 0u;
        first = record && record->sightings &&
            petta_record_call_print(record, call, &print) &&
            !petta_record_sight(record, print);
        if (first && petta_specializer_trace_enabled())
            fprintf(stderr, "[petta-specializer] first sighting %s\n",
                    symbol_bytes(g_symbols, symbol));
    }
    free(shapes.items);
    return first;
}

/* Whether a declaration of SOURCE with ARITY arguments holds its equations'
 * bodies as data (an Atom result, P-TYPE): such a body has no call to
 * specialize, and its value is the body as written.  Read when the call is
 * analyzed, so a declaration added after a specialization was made declines
 * the specialized route from then on. */
static bool petta_specializer_body_is_data(
    PettaSpecializerContext *context, SymbolId source, CettaExprLen arity) {
    return space_head_has_declared_arrow_result(
        context->space, source, arity, g_builtin_syms.atom);
}

static bool petta_specializer_analyze_call(
    PettaSpecializerContext *context, Atom *call,
    bool materialize, PettaSpecializationAnalysis *analysis) {
    memset(analysis, 0, sizeof(*analysis));
    if (!context || !call ||
        call->kind != ATOM_EXPR ||
        call->expr.len == 0u ||
        call->expr.elems[0]->kind != ATOM_SYMBOL) {
        return true;
    }
    SymbolId source = atom_symbol_current_id(call->expr.elems[0]);
    petta_specializer_trace_atom("analyze call: ", call);
    if (!space_equations_may_match_known_head(
            context->space, source) ||
        petta_specializer_body_is_data(
            context, source, call->expr.len - 1u)) {
        return true;
    }
    PettaSpecializationRecord *routed =
        petta_find_record_for_call(context, source, call);
    if (routed && !petta_record_direct_calls_hold(context, routed)) {
        petta_specializer_invalidate(
            context->space, routed->specialized, false);
        routed = NULL;
    }
    if (routed && routed->sightings) {
        /* A closure shape's record: a value seen before is specialized now,
         * by the analysis below; another runs as written. */
        uint64_t print = 0u;
        if (petta_record_call_print(routed, call, &print) &&
            !petta_record_sight(routed, print)) {
            analysis->eligible = true;
            return true;
        }
        routed = NULL;
    }
    if (routed) {
        analysis->eligible = true;
        analysis->productive = routed->productive;
        analysis->specialized = routed->specialized;
        return true;
    }
    if (petta_specializer_relevance_filter_enabled()) {
        PettaRelationRelevance relation_relevance =
            PETTA_RELATION_RELEVANCE_UNKNOWN;
        bool relation_cached =
            petta_relation_relevance_cache_lookup(
                petta_relevance_program(context->space), source,
                &relation_relevance);
        if (!relation_cached) {
            relation_relevance =
                petta_relation_specialization_relevance(
                    context, source);
        }
        if (relation_relevance ==
            PETTA_RELATION_RELEVANCE_IRRELEVANT) {
            analysis->relation_filtered = true;
            return true;
        }
        PettaRelevanceResult relevance =
            petta_call_may_supply_specializable_value(
                context, call);
        if (relevance == PETTA_RELEVANCE_NO) {
            analysis->filtered = true;
            return true;
        }
        if (relevance == PETTA_RELEVANCE_NODE_BUDGET) {
            analysis->relevance_bounded = true;
            return true;
        }
    }
    if (petta_visiting_contains(context, source))
        return true;
    if (context->depth >= 128u ||
        !petta_visiting_push(context, source)) {
        context->capacity = true;
        return false;
    }
    context->depth++;

    PettaAtomVector equations = {0};
    PettaSpecializationBindings candidates = {0};
    bool productive = false;
    /* Whether a candidate is passed on to a call (a recursive call, a
     * fold's body, another relation), which may apply it any number of
     * times for this one call. */
    bool passed = false;
    bool ok = petta_collect_source_equations(
        context, source, &equations);
    for (size_t equation_index = 0u;
         ok && equation_index < equations.len;
         equation_index++) {
        ArenaMark mark = arena_mark(&context->scratch);
        Atom *fresh = NULL;
        Bindings bindings;
        if (!petta_match_source_call(
                context, equations.items[equation_index],
                call, &fresh, &bindings)) {
            arena_reset(&context->scratch, mark);
            continue;
        }
        Atom *rhs = fresh->expr.elems[2];
        /* The bindings whose values select a specialization. */
        Bindings higher_order;
        bindings_init(&higher_order);
        BindingsIterator iterator = {.bindings = &bindings};
        Binding logical_binding;
        while (ok && bindings_iterator_next(&iterator, &logical_binding)) {
            Atom *value = binding_value_materialize(
                &context->scratch, logical_binding.value);
            if (petta_value_specializable(context, value) &&
                !bindings_add_id(&higher_order, logical_binding.var_id,
                                 logical_binding.spelling, value)) {
                context->capacity = true;
                ok = false;
            }
        }
        iterator = (BindingsIterator){.bindings = &bindings};
        while (ok && bindings_iterator_next(&iterator, &logical_binding)) {
            const Binding *binding = &logical_binding;
            Atom *specializable = binding_value_materialize(
                &context->scratch, binding->value);
            if (!petta_value_specializable(context, specializable))
                continue;
            bool direct =
                petta_variable_is_direct_callable(
                    rhs, binding->var_id);
            bool forwarded = false;
            bool downstream = false;
            ok = petta_analyze_forwarded_calls(
                context, rhs, &bindings, &higher_order,
                binding->var_id, materialize,
                &forwarded, &downstream);
            if (!ok)
                break;
            if ((!direct && !forwarded) ||
                petta_variable_heads_case_pattern(rhs, binding->var_id))
                continue;
            CettaExprIndex *path = NULL;
            size_t path_len = 0u;
            if (!petta_find_variable_path(
                    fresh->expr.elems[1],
                    binding->var_id,
                    &path, &path_len)) {
                continue;
            }
            if (petta_specializer_trace_enabled()) {
                fprintf(
                    stderr,
                    "[petta-specializer] candidate direct=%u "
                    "forwarded=%u downstream=%u value=",
                    direct ? 1u : 0u,
                    forwarded ? 1u : 0u,
                    downstream ? 1u : 0u);
                atom_print(specializable, stderr);
                fputc('\n', stderr);
            }
            bool positional = !petta_pattern_path_crosses_cons(
                fresh->expr.elems[1], path, path_len);
            if (!petta_binding_vector_push_unique(
                    &candidates, binding->var_id,
                    specializable, path, path_len, positional)) {
                context->capacity = true;
                ok = false;
                break;
            }
            productive = productive || direct || downstream;
            passed = passed || forwarded;
        }
        bindings_free(&higher_order);
        bindings_free(&bindings);
        arena_reset(&context->scratch, mark);
    }

    SymbolId specialized = SYMBOL_ID_NONE;
    /* Closures that lift share one relation per shape, made at the first
     * call of the shape. */
    PettaSpecializationBindings shapes = {0};
    bool lift = false;
    if (ok && candidates.len > 0u) {
        analysis->eligible = true;
        lift = petta_candidates_lift(
            context, source, call, &equations, &candidates, &shapes);
        ok = !context->capacity;
        specialized = ok
            ? petta_derived_name(
                  context, source, lift ? &shapes : &candidates, lift, call->expr.len - 1u)
            : SYMBOL_ID_NONE;
        ok = specialized != SYMBOL_ID_NONE;
    }
    PettaSpecializationRecord *known =
        ok && specialized != SYMBOL_ID_NONE
            ? petta_find_record(
                  context->space, source, specialized)
            : NULL;
    if (known && !petta_record_direct_calls_hold(context, known)) {
        petta_specializer_invalidate(
            context->space, known->specialized, false);
        known = NULL;
    }
    if (known) {
        analysis->productive = known->productive;
        analysis->specialized = specialized;
    } else if (ok && candidates.len > 0u && productive && materialize &&
               !passed && !lift &&
               petta_specializer_first_sight(context, source, &equations,
                                             &candidates, call)) {
        /* A closure seen for the first time runs the relation as written. */
    } else if (ok && candidates.len > 0u && productive) {
        if (materialize &&
            !(lift
                ? petta_materialize_lifted(
                      context, source, specialized, &equations, &shapes,
                      call->expr.len - 1u)
                : petta_materialize_specialization(
                      context, source, specialized,
                      &equations, &candidates))) {
            ok = false;
        } else {
            analysis->productive = true;
            analysis->specialized = specialized;
        }
    } else if (ok && candidates.len > 0u && materialize) {
        if (petta_specializer_trace_enabled()) {
            fprintf(
                stderr,
                "[petta-specializer] not specialized %s/%" PRIu64 "\n",
                symbol_bytes(g_symbols, specialized),
                (uint64_t)call->expr.len);
        }
        /*
         * The SWI translator makes this decision once for the compiled
         * call path.  The native machine revisits the source occurrence on
         * recursion, so retain an invalidation-aware negative derivation
         * record and avoid both repeated analysis and repeated diagnostics.
         * Source mutation removes this record through the same dependency
         * closure as a productive specialization.
         */
        PettaSpecializationRecord *negative =
            petta_create_record(context, specialized);
        if (!negative) {
            ok = false;
        } else {
            negative->negative = true;
            negative->lifted = lift;
            negative->lifted_arity = lift ? call->expr.len - 1u : 0u;
        }
    }

    for (size_t index = 0u; index < candidates.len; index++)
        free(candidates.items[index].path);
    free(candidates.items);
    for (size_t index = 0u; index < shapes.len; index++)
        free(shapes.items[index].path);
    free(shapes.items);
    free(equations.items);
    context->depth--;
    context->visiting_len--;
    return ok;
}

/* Remove what a derivation that failed has left.  A relation that was
 * finished before the failure answers its calls and stays. */
static void petta_remove_unfinished_records(void) {
    for (size_t index = 0u; index < g_petta_specializations.len;) {
        const PettaSpecializationRecord *record =
            &g_petta_specializations.items[index];
        if (record->productive || record->negative || record->withdrawn)
            index++;
        else
            petta_remove_record_at(index);
    }
}

PettaSpecializeResult petta_specializer_prepare_call(
    Space *space, PettaProgram *program,
    Arena *persistent_arena,
    Arena *result_arena, Atom *call, Atom **out_call) {
    CETTA_SCOPED_SHARED_TRANSITION(specializer_preparation);
    if (out_call)
        *out_call = call;
    if (!space || !persistent_arena || !result_arena ||
        !call || !out_call) {
        return PETTA_SPECIALIZE_CAPACITY;
    }
    if (petta_program_read_barrier_active(space))
        return PETTA_SPECIALIZE_UNCHANGED;
    /* A payload's space shows the equations of the space below it, those of
     * its specializations too, and ends with the payload: the source's
     * equations answer there. */
    if (space->payload_owner_epoch != 0u)
        return PETTA_SPECIALIZE_UNCHANGED;
    /* A withdrawn relation's equations give the call back to the source,
     * whose call is prepared then. */
    if (petta_find_withdrawn(space, atom_head_symbol_id(call)))
        return PETTA_SPECIALIZE_UNCHANGED;
    PettaSpecializerContext context = {
        .space = space,
        .program = program,
        .persistent = persistent_arena,
        .semantic_cache = petta_semantic_cache_prepare(space),
    };
    arena_init(&context.scratch);
    arena_set_runtime_kind(
        &context.scratch,
        CETTA_ARENA_RUNTIME_KIND_SCRATCH);
    arena_set_hashcons(&context.scratch, NULL);

    /*
     * Source matching is the authority for specialization relevance.  It
     * binds only variables that occur in a source pattern, so it avoids
     * recursively scanning unrelated persistent data carried by a call.
     * This is important for functional queues and other shared values whose
     * logical size grows while the source pattern touches only their root.
     */
    PettaSpecializationAnalysis analysis = {0};
    bool ok = petta_specializer_analyze_call(
        &context, call, true, &analysis);
    PettaSpecializationRecord *lifted = ok && analysis.productive
        ? petta_find_record(space, atom_symbol_current_id(call->expr.elems[0]),
                            analysis.specialized)
        : NULL;
    if (lifted && !lifted->lifted)
        lifted = NULL;
    if (lifted) {
        *out_call = petta_lifted_call(
            result_arena, call, analysis.specialized, lifted->selectors,
            lifted->selector_len, false);
        if (!*out_call) {
            *out_call = call;
            context.capacity = true;
            ok = false;
        } else
            petta_specializer_trace_atom("lifted call: ", *out_call);
    } else if (ok && analysis.productive) {
        if (!cetta_expr_len_mul_fits_size(
                call->expr.len, sizeof(Atom *))) {
            context.capacity = true;
            ok = false;
        } else {
            Atom **elements = arena_alloc(
                result_arena,
                sizeof(*elements) *
                    (size_t)call->expr.len);
            elements[0] = atom_symbol_id(
                result_arena, analysis.specialized);
            if (call->expr.len > 1u) {
                memcpy(
                    elements + 1u,
                    call->expr.elems + 1u,
                    sizeof(*elements) *
                        (size_t)(call->expr.len - 1u));
            }
            *out_call = atom_expr(
                result_arena, elements, call->expr.len);
            if (!*out_call) {
                context.capacity = true;
                ok = false;
            } else
                petta_specializer_trace_atom(
                    "rewritten call: ", *out_call);
        }
    }

    free(context.visiting);
    petta_specializer_context_free(&context);
    if (!ok || context.capacity) {
        petta_remove_unfinished_records();
        return context.declined && !context.capacity
            ? PETTA_SPECIALIZE_UNCHANGED : PETTA_SPECIALIZE_CAPACITY;
    }
    if (context.invalidated)
        return PETTA_SPECIALIZE_INVALIDATED;
    if (analysis.productive)
        return PETTA_SPECIALIZE_REWRITTEN;
    if (analysis.relation_filtered)
        return PETTA_SPECIALIZE_UNCHANGED_RELATION_FILTERED;
    if (analysis.filtered)
        return PETTA_SPECIALIZE_UNCHANGED_FILTERED;
    return analysis.relevance_bounded
        ? PETTA_SPECIALIZE_UNCHANGED_RELEVANCE_BOUNDED
        : PETTA_SPECIALIZE_UNCHANGED;
}

static SymbolId petta_mutated_source_head(Atom *atom) {
    if (!atom || atom->kind != ATOM_EXPR ||
        atom->expr.len != 3u)
        return SYMBOL_ID_NONE;
    if (atom_is_symbol_id(
            atom->expr.elems[0],
            g_builtin_syms.equals)) {
        Atom *lhs = atom->expr.elems[1];
        return lhs && lhs->kind == ATOM_EXPR &&
               lhs->expr.len > 0u &&
               lhs->expr.elems[0]->kind == ATOM_SYMBOL
            ? atom_symbol_current_id(lhs->expr.elems[0])
            : SYMBOL_ID_NONE;
    }
    if (atom_is_symbol_id(
            atom->expr.elems[0],
            g_builtin_syms.colon) &&
        atom->expr.elems[1]->kind == ATOM_SYMBOL) {
        return atom_symbol_current_id(atom->expr.elems[1]);
    }
    return SYMBOL_ID_NONE;
}

static void petta_record_release_owned(
    PettaSpecializationRecord *record) {
    if (!record)
        return;
    for (size_t artifact = 0u;
         artifact < record->artifact_len; artifact++) {
        petta_pattern_free(record->artifacts[artifact].pattern);
    }
    free(record->artifacts);
    free(record->direct_dependencies);
    free(record->sightings);
    record->sightings = NULL;
    record->sighting_len = 0u;
    record->sighting_next = 0u;
    record->selectors = NULL;
    record->selector_len = 0u;
    record->artifacts = NULL;
    record->artifact_len = 0u;
    record->artifact_cap = 0u;
    record->direct_dependencies = NULL;
    record->direct_dependency_len = 0u;
    record->direct_dependency_cap = 0u;
}

/* Drop the record; what the space holds for its relation stays. */
static void petta_discard_record_at(size_t index) {
    petta_record_release_owned(&g_petta_specializations.items[index]);
    g_petta_specializations.items[index] =
        g_petta_specializations.items[g_petta_specializations.len - 1u];
    g_petta_specializations.len--;
    petta_artifact_heads_clear();
}

/* Generated equations leaving their spaces.  A program's rows lie among them, and
 * keep their order, so the equations of every record that goes with one change
 * leave in one contraction of their space. */
typedef struct {
    Space *space;
    PettaProgram *program;
    Atom *atom;
} PettaWithdrawal;
typedef struct {
    PettaWithdrawal *items;
    size_t len, cap;
} PettaWithdrawals;

/* Withdraw a record's equations from SPACE, the one they were made in or a
 * copy of it, with the rest of WITHDRAWALS. */
static bool petta_withdraw_rows(PettaWithdrawals *withdrawals,
                                const PettaSpecializationRecord *record, Space *space) {
    if (!petta_reserve((void **)&withdrawals->items, &withdrawals->cap,
                       withdrawals->len + record->artifact_len, sizeof(*withdrawals->items)))
        return false;
    for (size_t artifact = 0u; artifact < record->artifact_len; artifact++)
        withdrawals->items[withdrawals->len++] = (PettaWithdrawal){
            .space = space, .program = record->program, .atom = record->artifacts[artifact].atom};
    return true;
}

/* Discard a record and withdraw its equations with the rest of WITHDRAWALS. */
static void petta_withdraw_record_at(PettaWithdrawals *withdrawals, size_t index) {
    PettaSpecializationRecord *record = &g_petta_specializations.items[index];
    if (record->space && record->space_instance == space_instance_id(record->space) &&
        !petta_withdraw_rows(withdrawals, record, record->space)) {
        petta_remove_record_at(index);
        return;
    }
    petta_discard_record_at(index);
}

/* Take the withdrawn equations out, a space at a time. */
static void petta_withdrawals_apply(PettaWithdrawals *withdrawals) {
    CETTA_SCOPED_THEORY_KEPT(derivations);
    CETTA_SPACE_CHANGES_UNTOLD(told);
    for (size_t from = 0u; from < withdrawals->len; ) {
        Space *space = withdrawals->items[from].space;
        size_t to = from;
        for (size_t i = from; i < withdrawals->len; i++) {
            if (withdrawals->items[i].space != space) continue;
            PettaWithdrawal moved = withdrawals->items[i];
            withdrawals->items[i] = withdrawals->items[to];
            withdrawals->items[to++] = moved;
        }
        size_t count = to - from;
        Atom **atoms = malloc(count * sizeof(*atoms));
        bool *gone = malloc(count * sizeof(*gone));
        for (size_t i = 0u; atoms && i < count; i++) atoms[i] = withdrawals->items[from + i].atom;
        bool batched = atoms && gone && space_remove_atoms_in_order(space, atoms, count, gone);
        for (size_t i = 0u; i < count; i++) {
            PettaWithdrawal *item = &withdrawals->items[from + i];
            bool removed = batched ? gone[i] : space_remove(space, item->atom);
            if (removed && item->program)
                petta_program_note_remove_one(item->program, space, item->atom);
        }
        free(atoms);
        free(gone);
        from = to;
    }
    free(withdrawals->items);
    *withdrawals = (PettaWithdrawals){0};
}

/* Take a record's equations out of SPACE one by one, the last made first. */
static void petta_remove_rows(const PettaSpecializationRecord *record, Space *space) {
    CETTA_SPACE_CHANGES_UNTOLD(told);
    for (size_t artifact = record->artifact_len; artifact > 0u; artifact--) {
        Atom *atom = record->artifacts[artifact - 1u].atom;
        if (space_remove(space, atom) && record->program)
            petta_program_note_remove_one(record->program, space, atom);
    }
}

static void petta_remove_record_at(size_t index) {
    CETTA_SCOPED_THEORY_KEPT(derivation);
    PettaSpecializationRecord *record =
        &g_petta_specializations.items[index];
    if ((record->productive || record->withdrawn) &&
        record->space_instance ==
            space_instance_id(record->space))
        petta_remove_rows(record, record->space);
    petta_discard_record_at(index);
}

/* The source's call with ARITY arguments that a call of the record's
 * relation stands for: a variable for each argument, and the shape for each
 * closure that a lifted relation takes in parts. */
static Atom *petta_call_given_back(
    const PettaSpecializationRecord *record, CettaExprLen arity) {
    Arena *arena = record->persistent;
    Atom **elements = arena_alloc(
        arena, sizeof(*elements) * (size_t)(arity + 1u));
    if (!elements)
        return NULL;
    elements[0] = atom_symbol_id(arena, record->source);
    for (CettaExprIndex index = 1u; index <= arity; index++) {
        char spelling[32];
        snprintf(spelling, sizeof(spelling), "argument%" PRIu64,
                 (uint64_t)index);
        elements[index] = atom_var_with_id(arena, spelling, fresh_var_id());
    }
    for (size_t at = 0u; record->lifted && at < record->selector_len; at++)
        elements[record->selectors[at].path[0]] = record->selectors[at].value;
    return atom_expr(arena, elements, arity + 1u);
}

/* Withdraw the record's relation.  A call of it may still be waiting, in the
 * rest of a body that was running when the program changed, so the space
 * gets, in the place of its equations, one for each number of arguments they
 * have, which calls the source instead: the source's present equations
 * answer, and that call is prepared like any other.  The types stay, since
 * the waiting call's arguments were read by them. */
static void petta_give_calls_back(PettaSpecializationRecord *record) {
    CETTA_SCOPED_THEORY_KEPT(derivation);
    CETTA_SPACE_CHANGES_UNTOLD(told);
    PettaSpecializerContext context = {
        .space = record->space,
        .program = record->program,
        .persistent = record->persistent,
    };
    PettaSpecializationArtifact *derived = record->artifacts;
    size_t derived_len = record->artifact_len;
    record->artifacts = NULL;
    record->artifact_len = 0u;
    record->artifact_cap = 0u;
    record->productive = false;
    record->withdrawn = true;
    /* Retain the types for calls in flight. Withdraw the old equations
     * together so that an import leaves user occurrences in their order. */
    PettaWithdrawals equations = {0};
    for (size_t index = derived_len; index > 0u; index--) {
        Atom *atom = derived[index - 1u].atom;
        if (atom_is_symbol_id(atom->expr.elems[0], g_builtin_syms.equals)) {
            if (petta_reserve((void **)&equations.items, &equations.cap,
                              equations.len + 1u, sizeof(*equations.items)))
                equations.items[equations.len++] = (PettaWithdrawal){
                    .space = record->space, .program = record->program, .atom = atom};
            else if (space_remove(record->space, atom) && record->program)
                petta_program_note_remove_one(record->program, record->space, atom);
            petta_pattern_free(derived[index - 1u].pattern);
        } else {
            (void)petta_record_add(record, atom, NULL, NULL);
        }
    }
    petta_withdrawals_apply(&equations);
    size_t types = record->artifact_len;
    size_t shape_len = record->lifted ? record->selector_len : 0u;
    for (size_t index = 0u; index < derived_len; index++) {
        const Atom *atom = derived[index].atom;
        if (!atom_is_symbol_id(atom->expr.elems[0], g_builtin_syms.equals))
            continue;
        CettaExprLen len = atom->expr.elems[1]->expr.len;
        bool known = false;
        for (size_t at = types; !known && at < record->artifact_len; at++)
            known = record->artifacts[at].atom->expr.elems[1]->expr.len == len;
        if (known)
            continue;
        Atom *call = petta_call_given_back(
            record, record->lifted ? record->lifted_arity : len - 1u);
        Atom *head = call
            ? petta_lifted_call(record->persistent, call, record->specialized,
                                record->selectors, shape_len, true)
            : NULL;
        if (petta_derive_equation(&context, record, head, call,
                                  record->source, record->selectors,
                                  shape_len))
            petta_specializer_trace_atom(
                "calls given back: ",
                record->artifacts[record->artifact_len - 1u].atom);
    }
    free(derived);
    (void)petta_admit_artifacts(&context, record, types);
}

static bool petta_record_depends_on(
    const PettaSpecializationRecord *record, SymbolId head) {
    for (size_t index = 0u; index < record->direct_dependency_len; index++) {
        if (record->direct_dependencies[index] == head)
            return true;
    }
    return false;
}

void petta_specializer_note_mutation(
    Space *space, Atom *atom) {
    space_execution_analysis_note_mutation(space);
    SymbolId source = petta_mutated_source_head(atom);
    /* An equation whose head is not a symbol may run for a call of any head,
     * so no specialization knows any more that a callee it calls directly
     * raises nothing. */
    bool open_equation =
        source == SYMBOL_ID_NONE && atom && atom->kind == ATOM_EXPR &&
        atom->expr.len == 3u &&
        atom_is_symbol_id(atom->expr.elems[0], g_builtin_syms.equals);
    if (!space || (source == SYMBOL_ID_NONE && !open_equation))
        return;
    petta_specializer_invalidate(space, source, open_equation);
}

/* Mark in ENDS the records of TABLE made in SPACE that end with a change of
 * the definitions of SOURCE: every specialization derived from it, or, after
 * an equation whose head is not a symbol, every one that calls a callee
 * directly, with every specialization derived from those, recursively.  With
 * neither (an import), all of them end.  Returns how many. */
static size_t petta_records_ended(const PettaSpecializationRecords *table,
                                  const Space *space, SymbolId source,
                                  bool open_equation, bool *ends) {
    uint64_t instance = space_instance_id(space);
    bool all = source == SYMBOL_ID_NONE && !open_equation;
    PettaSymbolVector invalid_heads = {0};
    if (source != SYMBOL_ID_NONE)
        all = !petta_symbol_vector_push_unique(&invalid_heads, source);
    size_t here = 0u;
    for (size_t index = 0u; index < table->len; index++) {
        const PettaSpecializationRecord *record = &table->items[index];
        ends[index] = false;
        if (record->space != space || record->space_instance != instance ||
            record->withdrawn)
            continue;
        here++;
        /* A failed derivation can depend on callees absent from the
         * productive artifact graph, so any changed definition clears it; the
         * dependency closure below handles productive records precisely. */
        ends[index] = record->negative ||
            (open_equation && record->direct_dependency_len != 0u);
        if (ends[index] && !record->negative && !all)
            all = !petta_symbol_vector_push_unique(
                &invalid_heads, record->specialized);
    }
    for (size_t cursor = 0u; here && !all && cursor < invalid_heads.len; cursor++) {
        SymbolId invalid_head = invalid_heads.items[cursor];
        for (size_t index = 0u; !all && index < table->len; index++) {
            const PettaSpecializationRecord *record = &table->items[index];
            if (record->space != space || record->space_instance != instance ||
                record->withdrawn || ends[index] ||
                (record->source != invalid_head && record->specialized != invalid_head &&
                 !petta_record_depends_on(record, invalid_head)))
                continue;
            ends[index] = true;
            all = !petta_symbol_vector_push_unique(
                &invalid_heads, record->specialized);
        }
    }
    free(invalid_heads.items);
    size_t count = 0u;
    for (size_t index = 0u; index < table->len; index++) {
        ends[index] = ends[index] ||
            (all && !table->items[index].withdrawn &&
             table->items[index].space == space &&
             table->items[index].space_instance == instance);
        count += ends[index];
    }
    return count;
}

/* Take what a change of SPACE's definitions ends (petta_records_ended) out of
 * SPACE.  On the owning thread, failed derivations are discarded and live
 * relations are withdrawn so waiting calls route back to the source.
 * A transaction's own copy loses the equations while the space keeps them,
 * and a worker takes them out of the shared space before the thread that
 * waits for it retires the records. */
static void petta_specializer_invalidate(
    Space *space, SymbolId source, bool open_equation) {
    /* Any equation or type mutation can make a nested symbol callable, so the
     * relation-level negative cache is discarded wholesale.  Ordinary data
     * additions never reach this path, and the program-clock key
     * independently prevents stale reuse. */
    petta_relation_relevance_cache_clear();
    const PettaSpecializationRecords *table =
        g_petta_lent ? g_petta_lent : &g_petta_specializations;
    if (table->len == 0u)
        return;
    Space *made_in = eval_original_space ? eval_original_space(space) : space;
    bool *ends = cetta_malloc(table->len * sizeof(*ends));
    size_t left = 0u;
    if (ends) {
        left = petta_records_ended(table, made_in, source, open_equation, ends);
    } else {
        uint64_t instance = space_instance_id(made_in);
        for (size_t index = 0u; index < table->len; index++) {
            const PettaSpecializationRecord *record = &table->items[index];
            if (record->space == made_in &&
                record->space_instance == instance && !record->withdrawn)
                left++;
        }
    }
    PettaWithdrawals withdrawals = {0};
    uint64_t made_instance = space_instance_id(made_in);
    for (size_t index = table->len; left && index-- > 0u;) {
        const PettaSpecializationRecord *item = &table->items[index];
        bool ended = ends ? ends[index]
            : (item->space == made_in && item->space_instance == made_instance &&
               !item->withdrawn);
        if (!ended)
            continue;
        left--;
        if (!g_petta_lent && made_in == space) {
            PettaSpecializationRecord *record =
                &g_petta_specializations.items[index];
            if (record->negative)
                petta_discard_record_at(index);
            else if (record->productive)
                petta_give_calls_back(record);
            else
                petta_discard_record_at(index);
        } else if (!petta_withdraw_rows(&withdrawals, item, space)) {
            petta_remove_rows(item, space);
        }
    }
    free(ends);
    petta_withdrawals_apply(&withdrawals);
}

void petta_specializer_note_import(Space *space) {
    if (space)
        petta_specializer_invalidate(space, SYMBOL_ID_NONE, false);
}

/* Drop the records of a space, or only those of relations, which the space
 * holds. */
static void petta_drop_records(const Space *space, bool relations_only) {
    for (size_t index = 0u; index < g_petta_specializations.len;) {
        const PettaSpecializationRecord *record =
            &g_petta_specializations.items[index];
        if (record->space == space &&
            (!relations_only || record->productive || record->withdrawn))
            petta_discard_record_at(index);
        else
            index++;
    }
}

void petta_specializer_forget_space(const Space *space) {
    petta_drop_records(space, false);
}

/* A copy of the SIZE bytes; without memory for it *WHOLE becomes false. */
static void *petta_copied(const void *items, size_t size, bool *whole) {
    void *copy = size ? cetta_malloc(size) : NULL;
    if (copy)
        memcpy(copy, items, size);
    else if (size)
        *whole = false;
    return copy;
}

void petta_specializer_copy_space(const Space *source, Space *destination) {
    if (!source || !destination || source == destination)
        return;
    petta_drop_records(destination, true);
    uint64_t instance = space_instance_id(source);
    size_t len = g_petta_specializations.len;
    for (size_t index = 0u; index < len; index++) {
        PettaSpecializationRecord record =
            g_petta_specializations.items[index];
        if ((!record.productive && !record.withdrawn) ||
            record.space != source || record.space_instance != instance)
            continue;
        if (!petta_reserve(
                (void **)&g_petta_specializations.items,
                &g_petta_specializations.cap,
                g_petta_specializations.len + 1u,
                sizeof(*g_petta_specializations.items)))
            return;
        record.space = destination;
        record.space_instance = space_instance_id(destination);
        /* The destination has revisions of its own. */
        record.direct_revision = UINT64_MAX;
        /* Selectors are borrowed from PettaDerivation; sightings are per-record
         * owned rings and are not shared across copies. */
        record.sightings = NULL;
        record.sighting_len = 0u;
        record.sighting_next = 0u;
        bool whole = true;
        record.artifacts = petta_copied(
            record.artifacts, sizeof(*record.artifacts) * record.artifact_len,
            &whole);
        if (!record.artifacts)
            record.artifact_len = 0u;
        record.artifact_cap = record.artifact_len;
        for (size_t at = 0u; at < record.artifact_len; at++) {
            if (record.artifacts[at].pattern)
                record.artifacts[at].pattern->holders++;
        }
        record.direct_dependencies = petta_copied(
            record.direct_dependencies,
            sizeof(*record.direct_dependencies) *
                record.direct_dependency_len, &whole);
        if (!record.direct_dependencies)
            record.direct_dependency_len = 0u;
        if (!whole) {
            petta_record_release_owned(&record);
            return;
        }
        record.direct_dependency_cap = record.direct_dependency_len;
        g_petta_specializations.items[g_petta_specializations.len++] = record;
    }
}

const PettaSpecializationRecords *petta_specializer_lend(void) {
    return g_petta_lent ? g_petta_lent : &g_petta_specializations;
}

const PettaSpecializationRecords *petta_specializer_borrow(
    const PettaSpecializationRecords *records) {
    const PettaSpecializationRecords *before = g_petta_lent;
    g_petta_lent = records;
    return before;
}

bool petta_specializer_capture_publications(PettaProgram *program,
        PettaSpecializerPublicationWatch *watch) {
    CETTA_SCOPED_SHARED_TRANSITION(specializer_capture);
    if (!watch || watch->program || watch->reads || watch->len)
        return false;
    bool needed = false;
    for (size_t i = 0u; i < g_petta_specializations.len; i++) {
        if (g_petta_specializations.items[i].program == program)
            needed = true;
    }
    if (!needed)
        return true;
    if (!petta_program_capture_projections(program, &watch->reads, &watch->len))
        return false;
    watch->program = program;
    return true;
}

void petta_specializer_finish_publications(PettaSpecializerPublicationWatch *watch) {
    CETTA_SCOPED_SHARED_TRANSITION(specializer_refresh);
    if (!watch)
        return;
    /* Workers have joined. Callability includes other registered Spaces, so
     * any changed projection conservatively retires this program's parent
     * derivations. Neither stale cache addresses nor worker syntax are read. */
    SpaceTheoryToken *current = NULL;
    size_t length = 0u;
    bool unchanged = !watch->program ||
        (petta_program_capture_projections(watch->program, &current, &length) &&
         length == watch->len);
    for (size_t i = 0u; unchanged && i < length; i++)
        unchanged = space_theory_token_eq(watch->reads[i], current[i]);
    free(current);
    if (!unchanged) {
        petta_relation_relevance_cache_clear();
        PettaWithdrawals withdrawals = {0};
        for (size_t i = 0u; i < g_petta_specializations.len;) {
            PettaSpecializationRecord *record = &g_petta_specializations.items[i];
            if (record->program != watch->program) {
                i++;
                continue;
            }
            SpaceTheoryToken live;
            if (petta_program_registered_space_token(watch->program,
                    record->space, record->space_instance, &live))
                petta_withdraw_record_at(&withdrawals, i);
            else
                petta_discard_record_at(i);
        }
        petta_withdrawals_apply(&withdrawals);
    }
    free(watch->reads);
    *watch = (PettaSpecializerPublicationWatch){0};
}

static const PettaSpecializationArtifact *
petta_specializer_equation_artifact(
    Space *space, Atom *equation, bool pattern) {
    if (!space || !equation ||
        equation->kind != ATOM_EXPR ||
        equation->expr.len != 3u ||
        !atom_is_symbol_id(
            equation->expr.elems[0],
            g_builtin_syms.equals)) {
        return NULL;
    }
    Atom *lhs = equation->expr.elems[1];
    SymbolId head =
        lhs && lhs->kind == ATOM_EXPR &&
        lhs->expr.len > 0u &&
        lhs->expr.elems[0]->kind == ATOM_SYMBOL
            ? atom_symbol_current_id(lhs->expr.elems[0])
            : SYMBOL_ID_NONE;
    if (head == SYMBOL_ID_NONE || !petta_artifact_head_possible(head))
        return NULL;
    uint64_t instance = space_instance_id(space);
    for (size_t record_index = 0u;
         record_index < g_petta_specializations.len;
         record_index++) {
        PettaSpecializationRecord *record =
            &g_petta_specializations.items[record_index];
        if (record->space != space ||
            record->space_instance != instance ||
            record->specialized != head) {
            continue;
        }
        if (pattern)
            petta_specializer_trace_atom("pattern query: ", equation);
        for (size_t artifact_index = 0u;
             artifact_index < record->artifact_len;
             artifact_index++) {
            PettaSpecializationArtifact *artifact =
                &record->artifacts[artifact_index];
            bool same =
                (pattern || artifact->rhs_plan) &&
                atom_alpha_eq(artifact->atom, equation);
            if (pattern && petta_specializer_trace_enabled()) {
                fprintf(
                    stderr,
                    "[petta-specializer] pattern lookup "
                    "artifact=%zu map=%u alpha=%u\n",
                    artifact_index,
                    artifact->pattern ? 1u : 0u,
                    same ? 1u : 0u);
                petta_specializer_trace_atom(
                    "pattern artifact: ", artifact->atom);
            }
            if (same && (pattern ? artifact->pattern != NULL
                                         : artifact->rhs_plan != NULL)) {
                return artifact;
            }
        }
    }
    return NULL;
}

const PettaSpecializerPatternNode *
petta_specializer_pattern_root(Space *space, Atom *equation) {
    const PettaSpecializationArtifact *artifact =
        petta_specializer_equation_artifact(space, equation, true);
    return artifact ? artifact->pattern : NULL;
}

const PettaPlanNode *
petta_specializer_equation_plan(Space *space, Atom *equation) {
    const PettaSpecializationArtifact *artifact =
        petta_specializer_equation_artifact(space, equation, false);
    return artifact ? artifact->rhs_plan : NULL;
}

bool petta_specializer_pattern_is_structural(
    const PettaSpecializerPatternNode *node) {
    return node && node->structural;
}



const PettaSpecializerPatternNode *
petta_specializer_pattern_child(
    const PettaSpecializerPatternNode *node,
    CettaExprIndex index) {
    return node && node->children &&
           index < node->child_count
        ? &node->children[index]
        : NULL;
}

void petta_specializer_reset_thread(void) {
    petta_artifact_heads_clear();
    for (size_t index = 0u;
         index < g_petta_specializations.len; index++) {
        petta_record_release_owned(
            &g_petta_specializations.items[index]);
    }
    free(g_petta_specializations.items);
    memset(
        &g_petta_specializations, 0,
        sizeof(g_petta_specializations));
    memset(&g_petta_semantic_cache, 0,
           sizeof(g_petta_semantic_cache));
    petta_relation_relevance_cache_clear();
}
