#include "match_decision.h"
#include "shared_transition.h"
#include "stats.h"
#include "select/code_tree.h"
#include "generated/match_decision_policy_v1.generated.h"

#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>

enum {
    CETTA_MATCH_DECISION_DEFAULT_MAX_DEPTH = 7u,
    CETTA_MATCH_DECISION_HARD_MAX_DEPTH = 32u,
    CETTA_MATCH_DECISION_MAX_PATHS = 4096u,
    CETTA_MATCH_DECISION_KEY_INDEX_MIN_KEYS = 8u,
    CETTA_MATCH_DECISION_KEY_INDEX_MIN_CAPACITY = 16u,
    CETTA_MATCH_DECISION_MAX_EQUALITIES = 4096u,
};

typedef enum {
    CETTA_MATCH_DECISION_KEY_LITERAL = 1,
    CETTA_MATCH_DECISION_KEY_EXPR_ARITY = 2,
    CETTA_MATCH_DECISION_KEY_EXPR_HEAD = 3,
} CettaMatchDecisionKeyKind;

_Static_assert(CETTA_MATCH_DECISION_KEY_LITERAL == 1,
               "generated policy key ABI");
_Static_assert(CETTA_MATCH_DECISION_KEY_EXPR_ARITY == 2,
               "generated policy key ABI");
_Static_assert(CETTA_MATCH_DECISION_KEY_EXPR_HEAD == 3,
               "generated policy key ABI");

uint64_t cetta_match_decision_compiler_identity(void) {
    return CETTA_MATCH_DECISION_POLICY_ID;
}

typedef struct {
    CettaMatchDecisionKeyKind kind;
    CettaExprLen expression_length;
    Atom *atom;
    uint32_t *equation_refs;
    uint32_t equation_count;
    uint32_t equation_capacity;
} CettaMatchDecisionKey;

typedef struct {
    CettaExprIndex *path;
    uint32_t path_len;
    uint32_t observation_node;
    CettaMatchDecisionKey *keys;
    uint32_t key_count;
    uint32_t key_capacity;
    uint32_t *key_slots;
    size_t key_slot_capacity;
    uint32_t *wildcard_refs;
    uint32_t wildcard_count;
    uint32_t wildcard_capacity;
    uint32_t *observed_tags;
    uint64_t observed_epoch;
    CettaCodeTreeObservation observation;
} CettaMatchDecisionPath;

/* One immutable node in the union of every demanded path prefix.  Parent
 * indices are strictly smaller than child indices, so a private selection
 * cursor can fill demanded prefixes without recursion. */
typedef struct {
    uint32_t parent;
    CettaExprIndex edge;
} CettaMatchDecisionObservationNode;

typedef struct {
    const uint32_t *refs;
    uint32_t count;
    uint32_t cursor;
} CettaMatchDecisionRefList;

/* One source-local repeated-variable equality.  Both paths begin at the
 * complete call and remain owned by the compiled, revision-pinned decision. */
typedef struct {
    CettaExprIndex *paths;
    uint32_t first_len;
    uint32_t second_len;
    uint32_t first_observation_node;
    uint32_t second_observation_node;
} CettaMatchDecisionEquality;

typedef struct {
    VarId id;
    CettaExprIndex *path;
    uint32_t path_len;
} CettaMatchDecisionFirstVariable;

struct CettaMatchDecision {
    _Atomic size_t owner_count;
    SpaceReadToken read;
    SpaceEquationToken equation_token;
    bool equation_projection_pinned;
    CettaMatchDecisionSemanticIdentity semantic_identity;
    CettaMatchDecisionMode mode;
    uint32_t max_depth;
    CettaMatchDecisionRealization realization;
    CettaMatchDecisionEquation *equations;
    size_t equation_count;
    CettaMatchDecisionPath *paths;
    size_t path_count;
    size_t path_capacity;
    uint32_t *candidate_locals;
    size_t candidate_local_capacity;
    uint32_t *candidate_sources;
    size_t candidate_source_capacity;
    CettaMatchDecisionRefList *working_lists;
    size_t working_list_capacity;
    CettaCodeTree *code_tree;
    CettaCodeTreeCursor *tree_cursor;
    uint64_t tree_epoch;
    /* Guaranteed discriminators, strongest first: the paths at which every
     * bound observation leaves fewer equations than the relation has, ranked
     * by that worst-case survivor count and then by depth, because a
     * shallower observation is cheaper.  Empty when no path guarantees
     * pruning. */
    uint32_t *discriminators;
    uint32_t discriminator_count;
    CettaMatchDecisionEquality *equalities;
    size_t equality_count;
    size_t equality_capacity;
    size_t *equality_offsets;
    CettaMatchDecisionObservationNode *observation_nodes;
    size_t observation_node_count;
    size_t observation_selector_node_count;
    unsigned char *observation_states;
    CettaGsltTermCursorV1 *observation_values;
    uint64_t *observation_stamps;
    uint64_t observation_epoch;
    bool observation_ready;
    CettaMatchDecisionStats stats;
};

static bool match_decision_reserve(
    void **items, size_t *capacity, size_t needed, size_t width) {
    if (needed <= *capacity)
        return true;
    if (!items || !capacity || width == 0u || needed > SIZE_MAX / width)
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
    void *grown = realloc(*items, next * width);
    if (!grown)
        return false;
    *items = grown;
    *capacity = next;
    return true;
}

static bool match_decision_u32_push(
    uint32_t **items, uint32_t *length, uint32_t *capacity,
    uint32_t value) {
    if (!items || !length || !capacity)
        return false;
    size_t cap = *capacity;
    if (!match_decision_reserve(
            (void **)items, &cap, (size_t)*length + 1u,
            sizeof(**items)) || cap > UINT32_MAX) {
        return false;
    }
    *capacity = (uint32_t)cap;
    (*items)[(*length)++] = value;
    return true;
}

static bool match_decision_path_equal(
    const CettaMatchDecisionPath *candidate,
    const CettaExprIndex *path, uint32_t path_len) {
    return candidate && candidate->path_len == path_len &&
           (path_len == 0u ||
            memcmp(candidate->path, path,
                   sizeof(*path) * path_len) == 0);
}

static bool match_decision_add_path(
    CettaMatchDecision *decision,
    const CettaExprIndex *path, uint32_t path_len) {
    if (!decision || !path || path_len == 0u ||
        path_len > decision->max_depth)
        return false;
    for (size_t index = 0u; index < decision->path_count; index++) {
        if (match_decision_path_equal(
                &decision->paths[index], path, path_len)) {
            return true;
        }
    }
    if (decision->path_count >= CETTA_MATCH_DECISION_MAX_PATHS ||
        !match_decision_reserve(
            (void **)&decision->paths,
            &decision->path_capacity,
            decision->path_count + 1u,
            sizeof(*decision->paths))) {
        return false;
    }
    CettaExprIndex *copy = malloc(sizeof(*copy) * path_len);
    if (!copy)
        return false;
    memcpy(copy, path, sizeof(*copy) * path_len);
    decision->paths[decision->path_count++] =
        (CettaMatchDecisionPath){
            .path = copy,
            .path_len = path_len,
            .observation_node = UINT32_MAX,
        };
    return true;
}

static CettaMatchDecisionPatternClass match_decision_classify(
    CettaMatchDecisionClassifyPatternFn classify,
    void *context, uint32_t source_ref,
    const CettaExprIndex *path, uint32_t path_len,
    Atom *pattern) {
    /* A list pattern [x... | r] meets lists of every length from its prefix
     * on, so no coordinate at or below it is a key. */
    if (atom_is_list_rest(pattern))
        return CETTA_MATCH_DECISION_PATTERN_OPAQUE;
    return classify
        ? classify(context, source_ref, path, path_len, pattern)
        : CETTA_MATCH_DECISION_PATTERN_STRUCTURAL;
}

static bool match_decision_gather_node_paths(
    CettaMatchDecision *decision,
    CettaMatchDecisionClassifyPatternFn classify,
    void *classify_context, uint32_t source_ref,
    Atom *node, CettaExprIndex path[CETTA_MATCH_DECISION_HARD_MAX_DEPTH],
    uint32_t path_len) {
    if (!decision || !node || path_len == 0u ||
        path_len > decision->max_depth)
        return false;
    /* The observation budget bounds index precision, not valid programs.
     * Every unsampled coordinate remains unknown to this candidate filter. */
    if (decision->path_count >= CETTA_MATCH_DECISION_MAX_PATHS)
        return true;
    if (match_decision_classify(
            classify, classify_context, source_ref,
            path, path_len, node) ==
        CETTA_MATCH_DECISION_PATTERN_OPAQUE) {
        return true;
    }
    if (!match_decision_add_path(decision, path, path_len))
        return false;
    if (node->kind != ATOM_EXPR || path_len >= decision->max_depth)
        return true;
    for (CettaExprIndex child = 0u; child < node->expr.len &&
         decision->path_count < CETTA_MATCH_DECISION_MAX_PATHS; child++) {
        path[path_len] = child;
        if (!match_decision_gather_node_paths(
                decision, classify, classify_context, source_ref,
                node->expr.elems[child], path, path_len + 1u)) {
            return false;
        }
    }
    return true;
}

static bool match_decision_gather_paths(
    CettaMatchDecision *decision,
    CettaMatchDecisionClassifyPatternFn classify,
    void *classify_context) {
    if (!decision)
        return false;
    CettaExprIndex path[CETTA_MATCH_DECISION_HARD_MAX_DEPTH] = {0};
    for (size_t equation = 0u; equation < decision->equation_count &&
         decision->path_count < CETTA_MATCH_DECISION_MAX_PATHS; equation++) {
        Atom *pattern = decision->equations[equation].pattern;
        if (!pattern || pattern->kind != ATOM_EXPR)
            continue;
        /* The relation head is already selected by the owning snapshot.
         * Start at arguments so a callable root does not make every useful
         * descendant opaque. */
        for (CettaExprIndex child = 1u;
             child < pattern->expr.len &&
             decision->path_count < CETTA_MATCH_DECISION_MAX_PATHS; child++) {
            path[0] = child;
            if (!match_decision_gather_node_paths(
                    decision, classify, classify_context,
                    decision->equations[equation].source_ref,
                    pattern->expr.elems[child], path, 1u)) {
                return false;
            }
        }
    }
    return true;
}

static void match_decision_first_variables_free(
    CettaMatchDecisionFirstVariable *variables, size_t variable_count) {
    if (!variables)
        return;
    for (size_t index = 0u; index < variable_count; index++)
        free(variables[index].path);
    free(variables);
}

static bool match_decision_add_equality(
    CettaMatchDecision *decision,
    const CettaExprIndex *first, uint32_t first_len,
    const CettaExprIndex *second, uint32_t second_len) {
    if (!decision || !first || first_len == 0u ||
        !second || second_len == 0u)
        return false;
    /* Equality refutation is an optional accelerator.  A very large or cyclic
     * pattern remains a safe candidate superset after the bounded prefix. */
    if (decision->equality_count >=
        CETTA_MATCH_DECISION_MAX_EQUALITIES)
        return true;
    size_t path_len = (size_t)first_len + (size_t)second_len;
    if (path_len < first_len ||
        path_len > SIZE_MAX / sizeof(CettaExprIndex) ||
        !match_decision_reserve(
            (void **)&decision->equalities,
            &decision->equality_capacity,
            decision->equality_count + 1u,
            sizeof(*decision->equalities))) {
        return false;
    }
    CettaExprIndex *paths = malloc(sizeof(*paths) * path_len);
    if (!paths)
        return false;
    memcpy(paths, first, sizeof(*paths) * first_len);
    memcpy(paths + first_len, second, sizeof(*paths) * second_len);
    decision->equalities[decision->equality_count++] =
        (CettaMatchDecisionEquality){
            .paths = paths,
            .first_len = first_len,
            .second_len = second_len,
            .first_observation_node = UINT32_MAX,
            .second_observation_node = UINT32_MAX,
        };
    return true;
}

static bool match_decision_collect_equalities_node(
    CettaMatchDecision *decision,
    CettaMatchDecisionClassifyPatternFn classify,
    void *classify_context, uint32_t source_ref,
    Atom *node,
    CettaExprIndex path[CETTA_MATCH_DECISION_HARD_MAX_DEPTH],
    uint32_t path_len,
    CettaMatchDecisionFirstVariable **variables,
    size_t *variable_count, size_t *variable_capacity) {
    if (!decision || !node || !path || path_len == 0u ||
        path_len > decision->max_depth || !variables ||
        !variable_count || !variable_capacity)
        return false;
    if (match_decision_classify(
            classify, classify_context, source_ref,
            path, path_len, node) ==
        CETTA_MATCH_DECISION_PATTERN_OPAQUE) {
        return true;
    }
    if (node->kind == ATOM_VAR) {
        if (var_id_is_none(node->var_id))
            return true;
        for (size_t index = 0u; index < *variable_count; index++) {
            if (!var_id_eq((*variables)[index].id, node->var_id))
                continue;
            return match_decision_add_equality(
                decision, (*variables)[index].path,
                (*variables)[index].path_len, path, path_len);
        }
        if (*variable_count >= CETTA_MATCH_DECISION_MAX_EQUALITIES)
            return true;
        if (!match_decision_reserve(
                (void **)variables, variable_capacity,
                *variable_count + 1u, sizeof(**variables))) {
            return false;
        }
        CettaExprIndex *copy = malloc(sizeof(*copy) * path_len);
        if (!copy)
            return false;
        memcpy(copy, path, sizeof(*copy) * path_len);
        (*variables)[(*variable_count)++] =
            (CettaMatchDecisionFirstVariable){
                .id = node->var_id,
                .path = copy,
                .path_len = path_len,
            };
        return true;
    }
    if (node->kind != ATOM_EXPR || path_len >= decision->max_depth)
        return true;
    for (CettaExprIndex child = 0u; child < node->expr.len; child++) {
        path[path_len] = child;
        if (!match_decision_collect_equalities_node(
                decision, classify, classify_context, source_ref,
                node->expr.elems[child], path, path_len + 1u,
                variables, variable_count, variable_capacity)) {
            return false;
        }
    }
    return true;
}

static bool match_decision_compile_equalities(
    CettaMatchDecision *decision,
    CettaMatchDecisionClassifyPatternFn classify,
    void *classify_context) {
    if (!decision || decision->equation_count == 0u)
        return false;
    if (decision->equation_count == SIZE_MAX ||
        decision->equation_count + 1u >
            SIZE_MAX / sizeof(*decision->equality_offsets)) {
        return false;
    }
    decision->equality_offsets = calloc(
        decision->equation_count + 1u,
        sizeof(*decision->equality_offsets));
    if (!decision->equality_offsets)
        return false;
    CettaExprIndex path[CETTA_MATCH_DECISION_HARD_MAX_DEPTH] = {0};
    for (size_t equation = 0u; equation < decision->equation_count; equation++) {
        decision->equality_offsets[equation] = decision->equality_count;
        Atom *pattern = decision->equations[equation].pattern;
        if (!pattern || pattern->kind != ATOM_EXPR)
            continue;
        CettaMatchDecisionFirstVariable *variables = NULL;
        size_t variable_count = 0u;
        size_t variable_capacity = 0u;
        bool ok = true;
        for (CettaExprIndex child = 1u;
             child < pattern->expr.len && ok; child++) {
            path[0] = child;
            ok = match_decision_collect_equalities_node(
                decision, classify, classify_context,
                decision->equations[equation].source_ref,
                pattern->expr.elems[child], path, 1u,
                &variables, &variable_count, &variable_capacity);
        }
        match_decision_first_variables_free(variables, variable_count);
        if (!ok)
            return false;
    }
    decision->equality_offsets[decision->equation_count] =
        decision->equality_count;
    return true;
}

/* The pattern a source tests at a coordinate, or NULL where the source is a
 * wildcard there.  A coordinate is reached from the call's arguments, and a
 * source tests it only through structure: every node on the way, the
 * coordinate's own included, must be structural for that source.  At or
 * below an opaque node (a list pattern, a cons cell, a callable) the
 * source's spelling does not line up with the value's, so whatever another
 * source keys there, this one is a wildcard.  A source with no node there
 * is a wildcard too: a shorter spelling is refuted, where it is, at the
 * coordinate above. */
static Atom *match_decision_pattern_at_path(
    CettaMatchDecisionClassifyPatternFn classify, void *classify_context,
    uint32_t source_ref, Atom *pattern,
    const CettaExprIndex *path, uint32_t path_len) {
    Atom *node = pattern;
    for (uint32_t depth = 0u; depth < path_len; depth++) {
        if (!node || node->kind != ATOM_EXPR ||
            path[depth] >= node->expr.len)
            return NULL;
        node = node->expr.elems[path[depth]];
        if (match_decision_classify(
                classify, classify_context, source_ref,
                path, depth + 1u, node) ==
            CETTA_MATCH_DECISION_PATTERN_OPAQUE)
            return NULL;
    }
    return node;
}

static bool match_decision_key_from_pattern(
    Atom *pattern, CettaMatchDecisionKeyKind *kind,
    CettaExprLen *expression_length, Atom **atom) {
    if (!pattern || !kind || !expression_length || !atom ||
        pattern->kind == ATOM_VAR) {
        return false;
    }
    *expression_length = 0u;
    *atom = pattern;
    if (pattern->kind != ATOM_EXPR) {
        *kind = CETTA_MATCH_DECISION_KEY_LITERAL;
        return true;
    }
    *expression_length = pattern->expr.len;
    Atom *head = pattern->expr.len > 0u
        ? pattern->expr.elems[0] : NULL;
    if (head && head->kind != ATOM_VAR && head->kind != ATOM_EXPR) {
        *kind = CETTA_MATCH_DECISION_KEY_EXPR_HEAD;
        *atom = head;
    } else {
        *kind = CETTA_MATCH_DECISION_KEY_EXPR_ARITY;
        *atom = NULL;
    }
    return true;
}

static bool match_decision_key_equal(
    const CettaMatchDecisionKey *key,
    CettaMatchDecisionKeyKind kind,
    CettaExprLen expression_length, Atom *atom) {
    if (!key || key->kind != kind ||
        key->expression_length != expression_length)
        return false;
    if (!key->atom || !atom)
        return key->atom == atom;
    return key->atom == atom || atom_eq(key->atom, atom);
}

static uint64_t match_decision_key_hash(
    CettaMatchDecisionKeyKind kind,
    CettaExprLen expression_length, Atom *atom) {
    uint64_t hash = UINT64_C(0x9e3779b97f4a7c15);
    hash ^= (uint64_t)(unsigned int)kind + UINT64_C(0x9e3779b97f4a7c15) +
        (hash << 6u) + (hash >> 2u);
    hash ^= (uint64_t)expression_length + UINT64_C(0x9e3779b97f4a7c15) +
        (hash << 6u) + (hash >> 2u);
    hash ^= (uint64_t)atom_lane_hash(atom) + UINT64_C(0x9e3779b97f4a7c15) +
        (hash << 6u) + (hash >> 2u);
    hash ^= hash >> 30u;
    hash *= UINT64_C(0xbf58476d1ce4e5b9);
    hash ^= hash >> 27u;
    hash *= UINT64_C(0x94d049bb133111eb);
    hash ^= hash >> 31u;
    return hash;
}

static const CettaMatchDecisionKey *match_decision_path_find_key(
    const CettaMatchDecisionPath *descriptor,
    CettaMatchDecisionKeyKind kind,
    CettaExprLen expression_length, Atom *atom,
    uint64_t *probe_count) {
    if (!descriptor)
        return NULL;
    if (!descriptor->key_slots || descriptor->key_slot_capacity == 0u) {
        for (uint32_t index = 0u; index < descriptor->key_count; index++) {
            if (probe_count)
                (*probe_count)++;
            if (match_decision_key_equal(
                    &descriptor->keys[index], kind,
                    expression_length, atom)) {
                return &descriptor->keys[index];
            }
        }
        return NULL;
    }

    size_t mask = descriptor->key_slot_capacity - 1u;
    size_t slot = (size_t)match_decision_key_hash(
        kind, expression_length, atom) & mask;
    for (size_t probe = 0u;
         probe < descriptor->key_slot_capacity; probe++) {
        if (probe_count)
            (*probe_count)++;
        uint32_t encoded = descriptor->key_slots[slot];
        if (encoded == 0u)
            return NULL;
        uint32_t index = encoded - 1u;
        if (index < descriptor->key_count &&
            match_decision_key_equal(
                &descriptor->keys[index], kind,
                expression_length, atom)) {
            return &descriptor->keys[index];
        }
        slot = (slot + 1u) & mask;
    }
    return NULL;
}

static bool match_decision_path_rebuild_key_index(
    CettaMatchDecisionPath *descriptor, size_t capacity,
    uint64_t *probe_count) {
    if (!descriptor || capacity < CETTA_MATCH_DECISION_KEY_INDEX_MIN_CAPACITY ||
        (capacity & (capacity - 1u)) != 0u ||
        capacity > SIZE_MAX / sizeof(*descriptor->key_slots)) {
        return false;
    }
    uint32_t *slots = calloc(capacity, sizeof(*slots));
    if (!slots)
        return false;
    size_t mask = capacity - 1u;
    for (uint32_t index = 0u; index < descriptor->key_count; index++) {
        const CettaMatchDecisionKey *key = &descriptor->keys[index];
        size_t slot = (size_t)match_decision_key_hash(
            key->kind, key->expression_length, key->atom) & mask;
        while (slots[slot] != 0u) {
            if (probe_count)
                (*probe_count)++;
            slot = (slot + 1u) & mask;
        }
        if (probe_count)
            (*probe_count)++;
        slots[slot] = index + 1u;
    }
    free(descriptor->key_slots);
    descriptor->key_slots = slots;
    descriptor->key_slot_capacity = capacity;
    return true;
}

static bool match_decision_path_reserve_key_index(
    CettaMatchDecisionPath *descriptor, uint32_t needed,
    uint64_t *probe_count) {
    if (!descriptor)
        return false;
    if (needed <= CETTA_MATCH_DECISION_KEY_INDEX_MIN_KEYS &&
        !descriptor->key_slots) {
        return true;
    }
    size_t capacity = descriptor->key_slot_capacity
        ? descriptor->key_slot_capacity
        : CETTA_MATCH_DECISION_KEY_INDEX_MIN_CAPACITY;
    while ((uint64_t)needed * UINT64_C(10) >
           (uint64_t)capacity * UINT64_C(7)) {
        if (capacity > SIZE_MAX / 2u)
            return false;
        capacity *= 2u;
    }
    if (capacity == descriptor->key_slot_capacity)
        return true;
    return match_decision_path_rebuild_key_index(
        descriptor, capacity, probe_count);
}

static bool match_decision_path_insert_key_index(
    CettaMatchDecisionPath *descriptor, uint32_t key_index,
    uint64_t *probe_count) {
    if (!descriptor || !descriptor->key_slots ||
        descriptor->key_slot_capacity == 0u ||
        key_index >= descriptor->key_count) {
        return false;
    }
    const CettaMatchDecisionKey *key = &descriptor->keys[key_index];
    size_t mask = descriptor->key_slot_capacity - 1u;
    size_t slot = (size_t)match_decision_key_hash(
        key->kind, key->expression_length, key->atom) & mask;
    for (size_t probe = 0u;
         probe < descriptor->key_slot_capacity; probe++) {
        if (probe_count)
            (*probe_count)++;
        if (descriptor->key_slots[slot] == 0u) {
            descriptor->key_slots[slot] = key_index + 1u;
            return true;
        }
        slot = (slot + 1u) & mask;
    }
    return false;
}

static CettaMatchDecisionKey *match_decision_path_key(
    CettaMatchDecision *decision,
    CettaMatchDecisionPath *descriptor,
    CettaMatchDecisionKeyKind kind,
    CettaExprLen expression_length, Atom *atom) {
    if (!decision || !descriptor)
        return NULL;
    const CettaMatchDecisionKey *existing = match_decision_path_find_key(
        descriptor, kind, expression_length, atom,
        &decision->stats.key_index_build_probes);
    if (existing)
        return (CettaMatchDecisionKey *)existing;
    if (descriptor->key_count == UINT32_MAX ||
        !match_decision_path_reserve_key_index(
            descriptor, descriptor->key_count + 1u,
            &decision->stats.key_index_build_probes)) {
        return NULL;
    }
    size_t capacity = descriptor->key_capacity;
    if (!match_decision_reserve(
            (void **)&descriptor->keys, &capacity,
            (size_t)descriptor->key_count + 1u,
            sizeof(*descriptor->keys)) || capacity > UINT32_MAX) {
        return NULL;
    }
    descriptor->key_capacity = (uint32_t)capacity;
    CettaMatchDecisionKey *key =
        &descriptor->keys[descriptor->key_count++];
    *key = (CettaMatchDecisionKey){
        .kind = kind,
        .expression_length = expression_length,
        .atom = atom,
    };
    if (descriptor->key_slots &&
        !match_decision_path_insert_key_index(
            descriptor, descriptor->key_count - 1u,
            &decision->stats.key_index_build_probes)) {
        return NULL;
    }
    return key;
}

static bool match_decision_compile_path(
    CettaMatchDecision *decision,
    CettaMatchDecisionPath *descriptor,
    CettaMatchDecisionClassifyPatternFn classify,
    void *classify_context) {
    if (!decision || !descriptor)
        return false;
    for (size_t equation = 0u; equation < decision->equation_count; equation++) {
        const CettaMatchDecisionEquation *source = &decision->equations[equation];
        Atom *node = match_decision_pattern_at_path(
            classify, classify_context, source->source_ref,
            source->pattern, descriptor->path, descriptor->path_len);
        CettaMatchDecisionKeyKind kind = 0;
        CettaExprLen expression_length = 0u;
        Atom *key_atom = NULL;
        bool keyed = node &&
            match_decision_key_from_pattern(
                node, &kind, &expression_length, &key_atom);
        if (!keyed) {
            if (!match_decision_u32_push(
                    &descriptor->wildcard_refs,
                    &descriptor->wildcard_count,
                    &descriptor->wildcard_capacity,
                    (uint32_t)equation)) {
                return false;
            }
            continue;
        }
        CettaMatchDecisionKey *key = match_decision_path_key(
            decision, descriptor, kind, expression_length, key_atom);
        if (!key || !match_decision_u32_push(
                &key->equation_refs, &key->equation_count,
                &key->equation_capacity, (uint32_t)equation)) {
            return false;
        }
    }
    return true;
}

static void match_decision_path_free(CettaMatchDecisionPath *path) {
    if (!path)
        return;
    for (uint32_t key = 0u; key < path->key_count; key++)
        free(path->keys[key].equation_refs);
    free(path->key_slots);
    free(path->keys);
    free(path->wildcard_refs);
    free(path->observed_tags);
    free(path->path);
    memset(path, 0, sizeof(*path));
}

static void match_decision_remove_empty_paths(
    CettaMatchDecision *decision) {
    if (!decision)
        return;
    size_t write = 0u;
    for (size_t read = 0u; read < decision->path_count; read++) {
        CettaMatchDecisionPath *path = &decision->paths[read];
        if (path->key_count == 0u ||
            path->wildcard_count == decision->equation_count) {
            match_decision_path_free(path);
            continue;
        }
        if (write != read) {
            decision->paths[write] = *path;
            memset(path, 0, sizeof(*path));
        }
        write++;
    }
    decision->path_count = write;
}

static bool match_decision_process_switch(const char *name) {
    const char *value = name ? getenv(name) : NULL;
    return value && value[0] != '\0' && strcmp(value, "0") != 0;
}

CettaMatchDecisionRealization
cetta_match_decision_realization_from_process(void) {
    return (CettaMatchDecisionRealization){
        .use_direct_prefix_observation = match_decision_process_switch(
            "CETTA_MATCH_DECISION_PREFIX_OBSERVATION_REFERENCE"),
        .use_eager_prefix_observation = match_decision_process_switch(
            "CETTA_MATCH_DECISION_PREFIX_OBSERVATION_EAGER_REFERENCE"),
        .use_direct_equality_observation = match_decision_process_switch(
            "CETTA_MATCH_DECISION_EQUALITY_OBSERVATION_REFERENCE"),
    };
}

static uint64_t match_decision_prefix_edge_hash(
    uint32_t parent, CettaExprIndex edge) {
    uint64_t hash = (uint64_t)parent * UINT64_C(0x9e3779b97f4a7c15) ^
        (uint64_t)edge;
    hash ^= hash >> 30u;
    hash *= UINT64_C(0xbf58476d1ce4e5b9);
    hash ^= hash >> 27u;
    hash *= UINT64_C(0x94d049bb133111eb);
    return hash ^ (hash >> 31u);
}

static void match_decision_prefix_observation_reset_terminals(
    CettaMatchDecision *decision) {
    if (!decision)
        return;
    for (size_t path = 0u; path < decision->path_count; path++)
        decision->paths[path].observation_node = UINT32_MAX;
    for (size_t equality = 0u;
         equality < decision->equality_count; equality++) {
        decision->equalities[equality].first_observation_node = UINT32_MAX;
        decision->equalities[equality].second_observation_node = UINT32_MAX;
    }
}

static bool match_decision_prefix_observation_insert(
    const CettaExprIndex *path, uint32_t path_len,
    CettaMatchDecisionObservationNode *nodes, size_t node_capacity,
    size_t *node_count, uint32_t *slots, size_t slot_capacity,
    uint32_t *terminal) {
    if (!path || path_len == 0u || !nodes || !node_count || !slots ||
        slot_capacity == 0u || !terminal)
        return false;
    uint32_t parent = 0u;
    for (uint32_t depth = 0u; depth < path_len; depth++) {
        CettaExprIndex edge = path[depth];
        size_t slot = (size_t)match_decision_prefix_edge_hash(
            parent, edge) & (slot_capacity - 1u);
        uint32_t child = UINT32_MAX;
        for (;;) {
            uint32_t stored = slots[slot];
            if (stored == 0u)
                break;
            uint32_t candidate = stored - 1u;
            if (candidate >= *node_count)
                return false;
            if (nodes[candidate].parent == parent &&
                nodes[candidate].edge == edge) {
                child = candidate;
                break;
            }
            slot = (slot + 1u) & (slot_capacity - 1u);
        }
        if (child == UINT32_MAX) {
            if (*node_count >= node_capacity ||
                *node_count >= UINT32_MAX)
                return false;
            child = (uint32_t)(*node_count);
            (*node_count)++;
            nodes[child] = (CettaMatchDecisionObservationNode){
                .parent = parent,
                .edge = edge,
            };
            slots[slot] = child + 1u;
        }
        parent = child;
    }
    *terminal = parent;
    return true;
}

/* Compile the union of every read-only coordinate demanded by selection or
 * repeated-variable refutation.  Direct cost retains consumer occurrence
 * multiplicity; the graph stores each prefix once.  The accelerator remains
 * optional: allocation failure or an insufficient static saving retains the
 * independent walker.  Charging one additional unit per trie edge accounts
 * for cache metadata and requires a strict two-for-one reduction before
 * admission.  Runtime filling is demand-driven, so equality endpoints of
 * candidates removed by selection are never observed speculatively. */
static bool match_decision_build_prefix_observation(
    CettaMatchDecision *decision) {
    bool include_equalities = decision &&
        !decision->realization.use_direct_equality_observation;
    if (!decision ||
        (decision->path_count == 0u &&
         (!include_equalities || decision->equality_count == 0u)) ||
        decision->realization.use_direct_prefix_observation) {
        return true;
    }
    decision->stats.prefix_observation_build_attempts++;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_MATCH_DECISION_PREFIX_OBSERVATION_BUILD_ATTEMPT);
    match_decision_prefix_observation_reset_terminals(decision);

    size_t direct_edges = 0u;
    for (size_t path = 0u; path < decision->path_count; path++) {
        uint32_t path_len = decision->paths[path].path_len;
        if (!decision->paths[path].path || path_len == 0u ||
            direct_edges > SIZE_MAX - path_len) {
            goto decline;
        }
        direct_edges += path_len;
    }
    for (size_t equality_index = 0u;
         include_equalities &&
         equality_index < decision->equality_count; equality_index++) {
        CettaMatchDecisionEquality *equality =
            &decision->equalities[equality_index];
        if (!equality->paths || equality->first_len == 0u ||
            equality->second_len == 0u ||
            direct_edges > SIZE_MAX - equality->first_len) {
            goto decline;
        }
        direct_edges += equality->first_len;
        if (direct_edges > SIZE_MAX - equality->second_len)
            goto decline;
        direct_edges += equality->second_len;
    }
    if (direct_edges == 0u || direct_edges >= UINT32_MAX ||
        direct_edges > (SIZE_MAX / 2u) - 1u) {
        goto decline;
    }

    size_t slot_capacity = 16u;
    size_t required_slots = (direct_edges + 1u) * 2u;
    while (slot_capacity < required_slots) {
        if (slot_capacity > SIZE_MAX / 2u)
            goto decline;
        slot_capacity *= 2u;
    }
    if (slot_capacity > SIZE_MAX / sizeof(uint32_t) ||
        direct_edges + 1u >
            SIZE_MAX / sizeof(CettaMatchDecisionObservationNode)) {
        goto decline;
    }
    uint32_t *slots = calloc(slot_capacity, sizeof(*slots));
    CettaMatchDecisionObservationNode *nodes = malloc(
        (direct_edges + 1u) * sizeof(*nodes));
    if (!slots || !nodes) {
        free(nodes);
        free(slots);
        goto decline;
    }
    size_t node_count = 1u;
    nodes[0] = (CettaMatchDecisionObservationNode){
        .parent = UINT32_MAX,
        .edge = 0u,
    };

    for (size_t path_index = 0u;
         path_index < decision->path_count; path_index++) {
        CettaMatchDecisionPath *path = &decision->paths[path_index];
        if (!match_decision_prefix_observation_insert(
                path->path, path->path_len,
                nodes, direct_edges + 1u, &node_count,
                slots, slot_capacity, &path->observation_node)) {
            free(nodes);
            free(slots);
            goto decline;
        }
    }
    const size_t selector_node_count = node_count;
    for (size_t equality_index = 0u;
         include_equalities &&
         equality_index < decision->equality_count; equality_index++) {
        CettaMatchDecisionEquality *equality =
            &decision->equalities[equality_index];
        if (!match_decision_prefix_observation_insert(
                equality->paths, equality->first_len,
                nodes, direct_edges + 1u, &node_count,
                slots, slot_capacity,
                &equality->first_observation_node) ||
            !match_decision_prefix_observation_insert(
                equality->paths + equality->first_len,
                equality->second_len,
                nodes, direct_edges + 1u, &node_count,
                slots, slot_capacity,
                &equality->second_observation_node)) {
            free(nodes);
            free(slots);
            goto decline;
        }
    }
    free(slots);

    size_t trie_edges = node_count - 1u;
    decision->stats.prefix_observation_direct_edges = direct_edges;
    decision->stats.prefix_observation_trie_edges = trie_edges;
    if (trie_edges > (SIZE_MAX - 1u) / 2u ||
        1u + 2u * trie_edges >= direct_edges) {
        free(nodes);
        goto decline;
    }

    unsigned char *states = malloc(node_count * sizeof(*states));
    CettaGsltTermCursorV1 *values = malloc(node_count * sizeof(*values));
    uint64_t *stamps = calloc(node_count, sizeof(*stamps));
    if (!states || !values || !stamps) {
        free(stamps);
        free(values);
        free(states);
        free(nodes);
        goto decline;
    }
    decision->observation_nodes = nodes;
    decision->observation_node_count = node_count;
    decision->observation_selector_node_count = selector_node_count;
    decision->observation_states = states;
    decision->observation_values = values;
    decision->observation_stamps = stamps;
    decision->stats.prefix_observation_build_commits++;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_MATCH_DECISION_PREFIX_OBSERVATION_BUILD_COMMIT);
    return true;

decline:
    match_decision_prefix_observation_reset_terminals(decision);
    decision->observation_selector_node_count = 0u;
    decision->stats.prefix_observation_build_declines++;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_MATCH_DECISION_PREFIX_OBSERVATION_BUILD_DECLINE);
    return true;
}

/* Each path partitions occurrences into disjoint key lists and a wildcard
 * list. Transpose this inventory once into the code tree; selection never
 * constructs or intersects per-path occurrence masks. */
/* Rank the guaranteed discriminators once per compiled decision.  A bound
 * observation at a path keeps its wildcard equations and at most one key's
 * equations, so its worst-case survivor count is `wildcard_count + largest
 * key`.  A path guarantees pruning when that count is below the number of
 * equations; every other path can leave all of them, so observing it never
 * pays for itself in the worst case. */
static bool match_decision_rank_discriminators(CettaMatchDecision *decision,
                                                bool *combine) {
    *combine = false;
    decision->discriminators = NULL;
    decision->discriminator_count = 0u;
    if (decision->path_count == 0u)
        return true;
    uint32_t *ranked = malloc(sizeof(*ranked) * decision->path_count);
    size_t *worst = malloc(sizeof(*worst) * decision->path_count);
    if (!ranked || !worst) {
        free(ranked);
        free(worst);
        return false;
    }
    uint32_t count = 0u;
    for (size_t index = 0u; index < decision->path_count; index++) {
        const CettaMatchDecisionPath *path = &decision->paths[index];
        size_t largest = 0u;
        for (uint32_t key = 0u; key < path->key_count; key++) {
            if (path->keys[key].equation_count > largest)
                largest = path->keys[key].equation_count;
        }
        size_t survivors = (size_t)path->wildcard_count + largest;
        if (survivors >= decision->equation_count)
            continue;
        worst[index] = survivors;
        uint32_t at = count++;
        while (at > 0u) {
            uint32_t previous = ranked[at - 1u];
            if (worst[previous] < survivors ||
                (worst[previous] == survivors &&
                 decision->paths[previous].path_len <= path->path_len))
                break;
            ranked[at] = previous;
            at--;
        }
        ranked[at] = (uint32_t)index;
    }
    /* A table keyed by a pair may have many equal first coordinates
     * and many equal second coordinates. One path alone would then
     * submit the whole row to the matcher for every call. */
    *combine = count > 1u && worst[ranked[0]] > 1u;
    free(worst);
    if (count == 0u) {
        free(ranked);
        return true;
    }
    decision->discriminators = ranked;
    decision->discriminator_count = count;
    return true;
}

static bool match_decision_build_code_tree(CettaMatchDecision *decision) {
    size_t paths = decision->path_count, equations = decision->equation_count;
    if (paths && equations > SIZE_MAX / sizeof(uint32_t) / paths)
        return false;
    uint32_t *tags = paths ? malloc(paths * equations * sizeof(*tags)) : NULL;
    const uint32_t **patterns = malloc(equations * sizeof(*patterns));
    if ((paths && !tags) || !patterns) {
        free(tags);
        free(patterns);
        return false;
    }
    for (size_t i = 0u; i < equations; i++) {
        patterns[i] = paths ? tags + i * paths : NULL;
        for (size_t j = 0u; j < paths; j++)
            tags[i * paths + j] = CETTA_CODE_TREE_UNKNOWN;
    }
    bool ok = true;
    for (size_t i = 0u; i < paths && ok; i++) {
        CettaMatchDecisionPath *path = &decision->paths[i];
        path->observed_tags = malloc(path->key_count * sizeof(*path->observed_tags));
        if (path->key_count && !path->observed_tags) {
            ok = false;
            break;
        }
        for (uint32_t k = 0u; k < path->key_count && ok; k++) {
            const CettaMatchDecisionKey *key = &path->keys[k];
            for (uint32_t r = 0u; r < key->equation_count; r++) {
                uint32_t equation = key->equation_refs[r];
                if (equation >= equations) { ok = false; break; }
                tags[equation * paths + i] = k;
            }
        }
    }
    if (ok) {
        decision->code_tree = cetta_code_tree_build((uint32_t)paths,
            patterns, (uint32_t)equations);
        decision->tree_cursor = cetta_code_tree_cursor_new(decision->code_tree);
        ok = decision->code_tree && decision->tree_cursor;
        if (ok) {
            /* The tree now owns occurrence routing. Key dictionaries remain
             * only to translate observations; posting lists have no reader. */
            for (size_t i = 0u; i < paths; i++) {
                CettaMatchDecisionPath *path = &decision->paths[i];
                free(path->wildcard_refs);
                path->wildcard_refs = NULL;
                for (uint32_t k = 0u; k < path->key_count; k++) {
                    free(path->keys[k].equation_refs);
                    path->keys[k].equation_refs = NULL;
                }
            }
        }
    }
    free(patterns);
    free(tags);
    return ok;
}

static CettaMatchDecision *cetta_match_decision_compile_with_dependency(
    SpaceReadToken read, SpaceEquationToken equation_token,
    bool equation_projection_pinned,
    CettaMatchDecisionSemanticIdentity semantic_identity,
    const CettaMatchDecisionEquation *equations,
    size_t equation_count,
    CettaMatchDecisionMode mode,
    uint32_t max_depth,
    CettaMatchDecisionRealization realization,
    CettaMatchDecisionClassifyPatternFn classify,
    void *classify_context) {
    if (!equations || equation_count == 0u || equation_count > UINT32_MAX ||
        (equation_projection_pinned
             ? !space_equation_token_is_current(equation_token)
             : !space_read_token_unmoved(read, read.space)) ||
        (mode != CETTA_MATCH_DECISION_LINEAR &&
         mode != CETTA_MATCH_DECISION_DEEP &&
         mode != CETTA_MATCH_DECISION_CONJUNCTIVE &&
         mode != CETTA_MATCH_DECISION_AUTO)) {
        return NULL;
    }
    if (max_depth == 0u)
        max_depth = CETTA_MATCH_DECISION_DEFAULT_MAX_DEPTH;
    if (max_depth > CETTA_MATCH_DECISION_HARD_MAX_DEPTH)
        return NULL;

    CettaMatchDecision *decision = calloc(1u, sizeof(*decision));
    if (!decision)
        return NULL;
    atomic_init(&decision->owner_count, 1u);
    decision->read = read;
    decision->equation_token = equation_token;
    decision->equation_projection_pinned = equation_projection_pinned;
    decision->semantic_identity = semantic_identity;
    decision->mode = mode;
    decision->max_depth = max_depth;
    decision->realization = realization;
    decision->equations = malloc(sizeof(*decision->equations) * equation_count);
    if (!decision->equations) {
        cetta_match_decision_free(decision);
        return NULL;
    }
    memcpy(decision->equations, equations,
           sizeof(*decision->equations) * equation_count);
    decision->equation_count = equation_count;
    decision->stats.compilations = 1u;

    if (mode != CETTA_MATCH_DECISION_LINEAR) {
        if (!match_decision_gather_paths(
                decision, classify, classify_context) ||
            !match_decision_compile_equalities(
                decision, classify, classify_context)) {
            cetta_match_decision_free(decision);
            return NULL;
        }
        for (size_t path = 0u; path < decision->path_count; path++) {
            if (!match_decision_compile_path(
                    decision, &decision->paths[path],
                    classify, classify_context)) {
                cetta_match_decision_free(decision);
                return NULL;
            }
        }
        match_decision_remove_empty_paths(decision);
        if (!match_decision_build_prefix_observation(decision)) {
            cetta_match_decision_free(decision);
            return NULL;
        }
        bool combine;
        if (!match_decision_rank_discriminators(decision, &combine)) {
            cetta_match_decision_free(decision);
            return NULL;
        }
        if (mode == CETTA_MATCH_DECISION_AUTO)
            decision->mode = combine ? CETTA_MATCH_DECISION_CONJUNCTIVE
                                     : CETTA_MATCH_DECISION_DEEP;
        if (decision->mode == CETTA_MATCH_DECISION_CONJUNCTIVE &&
            !match_decision_build_code_tree(decision)) {
            cetta_match_decision_free(decision);
            return NULL;
        }
    }
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_MATCH_DECISION_COMPILE);
    return decision;
}

CettaMatchDecision *cetta_match_decision_compile(
    SpaceReadToken read,
    CettaMatchDecisionSemanticIdentity semantic_identity,
    const CettaMatchDecisionEquation *equations,
    size_t equation_count,
    CettaMatchDecisionMode mode,
    uint32_t max_depth,
    CettaMatchDecisionRealization realization,
    CettaMatchDecisionClassifyPatternFn classify,
    void *classify_context) {
    return cetta_match_decision_compile_with_dependency(
        read, (SpaceEquationToken){0}, false, semantic_identity,
        equations, equation_count, mode, max_depth, realization,
        classify, classify_context);
}

CettaMatchDecision *cetta_match_decision_compile_equation_projection(
    SpaceEquationToken equation_token,
    CettaMatchDecisionSemanticIdentity semantic_identity,
    const CettaMatchDecisionEquation *equations,
    size_t equation_count,
    CettaMatchDecisionMode mode,
    uint32_t max_depth,
    CettaMatchDecisionRealization realization,
    CettaMatchDecisionClassifyPatternFn classify,
    void *classify_context) {
    return cetta_match_decision_compile_with_dependency(
        (SpaceReadToken){0}, equation_token, true, semantic_identity,
        equations, equation_count, mode, max_depth, realization,
        classify, classify_context);
}

CettaMatchDecision *cetta_match_decision_retain(
    CettaMatchDecision *decision) {
    if (!decision)
        return NULL;
    size_t owners = atomic_load_explicit(
        &decision->owner_count, memory_order_relaxed);
    while (owners != 0u && owners != SIZE_MAX) {
        if (atomic_compare_exchange_weak_explicit(
                &decision->owner_count, &owners, owners + 1u,
                memory_order_relaxed, memory_order_relaxed)) {
            return decision;
        }
    }
    return NULL;
}

void cetta_match_decision_free(CettaMatchDecision *decision) {
    if (!decision)
        return;
    size_t owners = atomic_load_explicit(
        &decision->owner_count, memory_order_relaxed);
    for (;;) {
        if (owners == 0u)
            abort();
        if (atomic_compare_exchange_weak_explicit(
                &decision->owner_count, &owners, owners - 1u,
                memory_order_acq_rel, memory_order_relaxed)) {
            break;
        }
    }
    if (owners != 1u)
        return;
    for (size_t path = 0u; path < decision->path_count; path++)
        match_decision_path_free(&decision->paths[path]);
    free(decision->paths);
    free(decision->discriminators);
    free(decision->equations);
    free(decision->candidate_locals);
    free(decision->candidate_sources);
    free(decision->working_lists);
    cetta_code_tree_cursor_free(decision->tree_cursor);
    cetta_code_tree_free(decision->code_tree);
    free(decision->observation_nodes);
    free(decision->observation_states);
    free(decision->observation_values);
    free(decision->observation_stamps);
    for (size_t equality = 0u;
         equality < decision->equality_count; equality++) {
        free(decision->equalities[equality].paths);
    }
    free(decision->equalities);
    free(decision->equality_offsets);
    free(decision);
}

static bool match_decision_semantic_identity_equal(
    CettaMatchDecisionSemanticIdentity left,
    CettaMatchDecisionSemanticIdentity right) {
    return left.language_id == right.language_id &&
           left.profile_id == right.profile_id &&
           left.match_policy_id == right.match_policy_id &&
           left.demand_policy_id == right.demand_policy_id &&
           left.presentation_identity == right.presentation_identity &&
           left.compiler_identity == right.compiler_identity;
}

bool cetta_match_decision_is_current(
    const CettaMatchDecision *decision, const Space *live_space,
    CettaMatchDecisionSemanticIdentity semantic_identity) {
    return decision && live_space &&
           (decision->equation_projection_pinned
                ? space_equation_token_matches_live_space(
                      decision->equation_token, live_space)
                : space_read_token_unmoved(
                      decision->read, live_space)) &&
           match_decision_semantic_identity_equal(
               decision->semantic_identity, semantic_identity);
}

typedef enum {
    CETTA_MATCH_DECISION_QUERY_UNKNOWN = 0,
    CETTA_MATCH_DECISION_QUERY_ABSENT = 1,
    CETTA_MATCH_DECISION_QUERY_VALUE = 2,
} CettaMatchDecisionQueryState;

typedef struct {
    Atom *whole;
    Atom *head;
    Atom *const *arguments;
    size_t arity;
    const CettaMatchDecisionQueryViewV1 *cursor_view;
    CettaMatchDecisionVerifyViewCandidateFnV1 verify_view;
} CettaMatchDecisionQuery;

static CettaGsltTermCursorObserverV1 match_decision_observer(
        const CettaMatchDecisionQuery *query) {
    return query && query->cursor_view ? query->cursor_view->observer
        : (CettaGsltTermCursorObserverV1){0};
}

static Atom *match_decision_observed_head(
        const CettaMatchDecisionQuery *query, CettaGsltTermCursorV1 value) {
    CettaGsltTermCursorV1 child = {0}, resolved = {0};
    if (!cetta_gslt_term_cursor_child_v1(value, 0u, &child) ||
        cetta_gslt_term_cursor_resolve_root_v1(
            match_decision_observer(query), child, &resolved) !=
                CETTA_GSLT_TERM_VIEW_OK_V1)
        return NULL;
    return resolved.source;
}

/* Shape and constructor identity are independent partial observations. */
static bool match_decision_head_identity_known(
        const CettaMatchDecisionQuery *query, CettaGsltTermCursorV1 value) {
    if (!value.source || value.source->kind != ATOM_EXPR ||
        value.source->expr.len == 0u)
        return true;
    Atom *head = match_decision_observed_head(query, value);
    return head && head->kind != ATOM_VAR;
}

static unsigned char match_decision_policy(const CettaMatchDecisionQuery *query,
    CettaMatchDecisionQueryState query_state,
    const CettaMatchDecisionKey *key, CettaGsltTermCursorV1 value) {
    unsigned int observation = 0u;
    if (query_state == CETTA_MATCH_DECISION_QUERY_ABSENT) {
        observation = 1u;
    } else if (query_state == CETTA_MATCH_DECISION_QUERY_VALUE) {
        observation = value.source && value.source->kind == ATOM_EXPR ? 3u : 2u;
    }
    unsigned int key_kind = key ? (unsigned int)key->kind : 0u;
    bool arity_equal = false;
    bool identity_equal = false;
    if (key && value.source) {
        if (key->kind == CETTA_MATCH_DECISION_KEY_LITERAL) {
            identity_equal = value.source->kind != ATOM_EXPR && key->atom &&
                (key->atom == value.source || atom_eq(key->atom, value.source));
        } else if (value.source->kind == ATOM_EXPR) {
            arity_equal =
                value.source->expr.len == key->expression_length;
            if (key->kind == CETTA_MATCH_DECISION_KEY_EXPR_HEAD &&
                key->atom && value.source->expr.len > 0u) {
                Atom *head = match_decision_observed_head(query, value);
                identity_equal = head &&
                    (head == key->atom || atom_eq(head, key->atom));
            }
        }
    }
    const unsigned char *identity_cases =
        cetta_md_policy_v1[observation][key_kind][arity_equal ? 1u : 0u];
    if (key_kind == CETTA_MATCH_DECISION_KEY_EXPR_HEAD &&
        !match_decision_head_identity_known(query, value)) {
        /* Lift the concrete policy over both possible identity observations.
         * Refutation requires every completion to refute. Other known paths
         * and the expression's known arity remain available for pruning. */
        if (identity_cases[0] == CETTA_MD_POLICY_FALLBACK ||
            identity_cases[1] == CETTA_MD_POLICY_FALLBACK)
            return CETTA_MD_POLICY_FALLBACK;
        if (identity_cases[0] == CETTA_MD_POLICY_KEEP ||
            identity_cases[1] == CETTA_MD_POLICY_KEEP)
            return CETTA_MD_POLICY_KEEP;
        return CETTA_MD_POLICY_REFUTE;
    }
    return identity_cases[identity_equal ? 1u : 0u];
}

static CettaMatchDecisionQueryState match_decision_resolve_observation(
        const CettaMatchDecisionQuery *query, CettaGsltTermCursorV1 source,
        CettaGsltTermCursorV1 *value) {
    /* A variable, or a list pattern whose length is open, may meet any key. */
    if (cetta_gslt_term_cursor_resolve_root_v1(
            match_decision_observer(query), source, value) !=
                CETTA_GSLT_TERM_VIEW_OK_V1 ||
        !value->source || value->source->kind == ATOM_VAR ||
        atom_is_list_rest(value->source)) {
        *value = (CettaGsltTermCursorV1){0};
        return CETTA_MATCH_DECISION_QUERY_UNKNOWN;
    }
    return CETTA_MATCH_DECISION_QUERY_VALUE;
}

static CettaMatchDecisionQueryState match_decision_split_coordinate(
        const CettaMatchDecisionQuery *query, CettaExprIndex child,
        uint64_t ready_arguments, CettaGsltTermCursorV1 *value) {
    CettaGsltTermCursorV1 source = {0};
    if (child == 0u) {
        source = query->cursor_view ? query->cursor_view->head
            : (CettaGsltTermCursorV1){.source = query->head};
    } else {
        uint64_t argument = (uint64_t)child - 1u;
        if (ready_arguments != UINT64_MAX &&
            (argument >= 64u ||
             (ready_arguments & (UINT64_C(1) << argument)) == 0u))
            return CETTA_MATCH_DECISION_QUERY_UNKNOWN;
        if (argument >= query->arity)
            return CETTA_MATCH_DECISION_QUERY_ABSENT;
        if (query->cursor_view) {
            if (!query->cursor_view->arguments)
                return CETTA_MATCH_DECISION_QUERY_UNKNOWN;
            source = query->cursor_view->arguments[argument];
        } else {
            if (!query->arguments)
                return CETTA_MATCH_DECISION_QUERY_UNKNOWN;
            source.source = query->arguments[argument];
        }
    }
    return match_decision_resolve_observation(query, source, value);
}

static CettaMatchDecisionQueryState match_decision_query_at_path(
    const CettaMatchDecisionQuery *query,
    const CettaExprIndex *path, uint32_t path_len,
    uint64_t ready_arguments, CettaGsltTermCursorV1 *value) {
    if (value)
        *value = (CettaGsltTermCursorV1){0};
    if (!query || !path || path_len == 0u || !value ||
        (!query->whole && !query->head))
        return CETTA_MATCH_DECISION_QUERY_UNKNOWN;
    CettaGsltTermCursorV1 node = {.source = query->whole};
    uint32_t depth = 0u;
    if (!query->whole) {
        CettaMatchDecisionQueryState state = match_decision_split_coordinate(
            query, path[0], ready_arguments, &node);
        if (state != CETTA_MATCH_DECISION_QUERY_VALUE)
            return state;
        depth = 1u;
    }
    for (; depth < path_len; depth++) {
        CettaExprIndex child = path[depth];
        if (depth == 0u && child > 0u && ready_arguments != UINT64_MAX) {
            uint64_t argument = (uint64_t)child - 1u;
            if (argument >= 64u ||
                (ready_arguments & (UINT64_C(1) << argument)) == 0u)
                return CETTA_MATCH_DECISION_QUERY_UNKNOWN;
        }
        CettaGsltTermCursorV1 resolved = {0}, next = {0};
        if (match_decision_resolve_observation(query, node, &resolved) !=
                CETTA_MATCH_DECISION_QUERY_VALUE)
            return CETTA_MATCH_DECISION_QUERY_UNKNOWN;
        if (!cetta_gslt_term_cursor_child_v1(resolved, child, &next))
            return CETTA_MATCH_DECISION_QUERY_ABSENT;
        node = next;
    }
    return match_decision_resolve_observation(query, node, value);
}

static bool match_decision_has_prefix_observation(
    const CettaMatchDecision *decision) {
    return decision && decision->observation_nodes &&
           decision->observation_node_count > 1u &&
           decision->observation_states &&
           decision->observation_values &&
           decision->observation_stamps;
}

static CettaMatchDecisionQueryState
match_decision_prefix_observation_step(
    const CettaMatchDecisionQuery *query, uint32_t parent,
    CettaMatchDecisionQueryState parent_state, CettaGsltTermCursorV1 parent_value,
    CettaExprIndex edge, uint64_t ready_arguments, CettaGsltTermCursorV1 *value);

static bool match_decision_query_state_absorbs_suffix(
    CettaMatchDecisionQueryState state);

static void match_decision_record_absorbed_suffix(
    CettaMatchDecision *decision, uint32_t skipped_edges);

static void match_decision_prefix_observation_begin(
    CettaMatchDecision *decision,
    const CettaMatchDecisionQuery *query,
    uint64_t ready_arguments) {
    if (!match_decision_has_prefix_observation(decision) || !query)
        return;
    decision->observation_ready = false;
    if (decision->observation_epoch == UINT64_MAX) {
        memset(decision->observation_stamps, 0,
               decision->observation_node_count *
                   sizeof(*decision->observation_stamps));
        decision->observation_epoch = 1u;
    } else {
        decision->observation_epoch++;
        if (decision->observation_epoch == 0u)
            decision->observation_epoch = 1u;
    }
    decision->observation_states[0] =
        CETTA_MATCH_DECISION_QUERY_VALUE;
    decision->observation_values[0] = (CettaGsltTermCursorV1){.source = query->whole};
    decision->observation_stamps[0] = decision->observation_epoch;
    bool eager_reference =
        decision->realization.use_eager_prefix_observation;
    size_t selector_node_count =
        decision->observation_selector_node_count;
    if (selector_node_count > decision->observation_node_count)
        selector_node_count = decision->observation_node_count;
    if (decision->mode == CETTA_MATCH_DECISION_CONJUNCTIVE && !eager_reference) {
        decision->observation_ready = true;
        decision->stats.prefix_observation_runs++;
        return;
    }
    /* Selection consumes the complete selector graph, so stream that compact
     * region once in topological order.  UNKNOWN and ABSENT are absorbing:
     * the optimized realization propagates them without re-entering the
     * structural observer.  Repeated-variable equality endpoints remain
     * demand-driven because selection may remove their equations first. */
    uint32_t absorbed_edges = 0u;
    for (size_t node = 1u; node < selector_node_count; node++) {
        const CettaMatchDecisionObservationNode *entry =
            &decision->observation_nodes[node];
        uint32_t parent = entry->parent;
        if (parent >= node ||
            decision->observation_stamps[parent] !=
                decision->observation_epoch) {
            break;
        }
        CettaMatchDecisionQueryState parent_state =
            (CettaMatchDecisionQueryState)
                decision->observation_states[parent];
        CettaGsltTermCursorV1 observed = {0};
        CettaMatchDecisionQueryState state;
        if (!eager_reference &&
            match_decision_query_state_absorbs_suffix(parent_state)) {
            state = parent_state;
            absorbed_edges++;
        } else {
            state = match_decision_prefix_observation_step(
                query, parent, parent_state,
                decision->observation_values[parent],
                entry->edge, ready_arguments, &observed);
            decision->stats.prefix_observation_node_visits++;
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_MATCH_DECISION_PREFIX_OBSERVATION_NODE_VISIT);
        }
        decision->observation_states[node] = (unsigned char)state;
        decision->observation_values[node] = observed;
        decision->observation_stamps[node] =
            decision->observation_epoch;
    }
    match_decision_record_absorbed_suffix(decision, absorbed_edges);
    decision->observation_ready = true;
    decision->stats.prefix_observation_runs++;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_MATCH_DECISION_PREFIX_OBSERVATION_RUN);
}

static CettaMatchDecisionQueryState
match_decision_prefix_observation_step(
    const CettaMatchDecisionQuery *query, uint32_t parent,
    CettaMatchDecisionQueryState parent_state, CettaGsltTermCursorV1 parent_value,
    CettaExprIndex edge, uint64_t ready_arguments, CettaGsltTermCursorV1 *value) {
    if (value)
        *value = (CettaGsltTermCursorV1){0};
    if (!query || !value)
        return CETTA_MATCH_DECISION_QUERY_UNKNOWN;
    if (parent_state != CETTA_MATCH_DECISION_QUERY_VALUE)
        return parent_state;
    if (parent == 0u && !query->whole)
        return match_decision_split_coordinate(query, edge, ready_arguments, value);
    if (parent == 0u && edge > 0u && ready_arguments != UINT64_MAX) {
        uint64_t argument = (uint64_t)edge - 1u;
        if (argument >= 64u ||
            (ready_arguments & (UINT64_C(1) << argument)) == 0u)
            return CETTA_MATCH_DECISION_QUERY_UNKNOWN;
    }
    CettaGsltTermCursorV1 child = {0};
    if (!parent_value.source || parent_value.source->kind == ATOM_VAR)
        return CETTA_MATCH_DECISION_QUERY_UNKNOWN;
    if (!cetta_gslt_term_cursor_child_v1(parent_value, edge, &child))
        return CETTA_MATCH_DECISION_QUERY_ABSENT;
    return match_decision_resolve_observation(query, child, value);
}

static bool match_decision_query_state_absorbs_suffix(
        CettaMatchDecisionQueryState state) {
    return state == CETTA_MATCH_DECISION_QUERY_UNKNOWN ||
           state == CETTA_MATCH_DECISION_QUERY_ABSENT;
}

static void match_decision_record_absorbed_suffix(
        CettaMatchDecision *decision, uint32_t skipped_edges) {
    if (!decision || skipped_edges == 0u)
        return;
    decision->stats.prefix_observation_absorbed_suffixes++;
    decision->stats.prefix_observation_skipped_edges += skipped_edges;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_MATCH_DECISION_PREFIX_OBSERVATION_ABSORBED_SUFFIX);
    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_MATCH_DECISION_PREFIX_OBSERVATION_SKIPPED_EDGE,
        skipped_edges);
}

/* Demand one compiled terminal.  Only the unstamped suffix from the nearest
 * cached ancestor is evaluated, so unused equality coordinates do no query
 * work and overlapping requests share every observed prefix. */
static CettaMatchDecisionQueryState
match_decision_query_at_observation_node(
    CettaMatchDecision *decision,
    const CettaMatchDecisionQuery *query,
    const CettaExprIndex *path, uint32_t path_len,
    uint32_t terminal, uint64_t ready_arguments,
    CettaGsltTermCursorV1 *value, bool *compiled, uint32_t *graph_edges) {
    if (value)
        *value = (CettaGsltTermCursorV1){0};
    if (compiled)
        *compiled = false;
    if (graph_edges)
        *graph_edges = 0u;
    if (!match_decision_has_prefix_observation(decision) ||
        !decision->observation_ready || terminal == UINT32_MAX ||
        terminal >= decision->observation_node_count || !value) {
        return match_decision_query_at_path(
            query, path, path_len, ready_arguments, value);
    }

    if (decision->observation_stamps[terminal] ==
        decision->observation_epoch) {
        if (compiled)
            *compiled = true;
        *value = decision->observation_values[terminal];
        return (CettaMatchDecisionQueryState)
            decision->observation_states[terminal];
    }

    uint32_t pending[CETTA_MATCH_DECISION_HARD_MAX_DEPTH];
    uint32_t pending_count = 0u;
    uint32_t node = terminal;
    while (decision->observation_stamps[node] !=
           decision->observation_epoch) {
        if (node == 0u ||
            pending_count >= CETTA_MATCH_DECISION_HARD_MAX_DEPTH) {
            return match_decision_query_at_path(
                query, path, path_len, ready_arguments, value);
        }
        const CettaMatchDecisionObservationNode *entry =
            &decision->observation_nodes[node];
        if (entry->parent >= node) {
            return match_decision_query_at_path(
                query, path, path_len, ready_arguments, value);
        }
        pending[pending_count++] = node;
        node = entry->parent;
    }

    uint32_t filled_edges = 0u;
    while (pending_count > 0u) {
        CettaMatchDecisionQueryState parent_state =
            (CettaMatchDecisionQueryState)
                decision->observation_states[node];
        if (match_decision_query_state_absorbs_suffix(parent_state)) {
            uint32_t skipped_edges = pending_count;
            while (pending_count > 0u) {
                uint32_t child = pending[--pending_count];
                decision->observation_states[child] =
                    (unsigned char)parent_state;
                decision->observation_values[child] = (CettaGsltTermCursorV1){0};
                decision->observation_stamps[child] =
                    decision->observation_epoch;
            }
            match_decision_record_absorbed_suffix(
                decision, skipped_edges);
            break;
        }
        uint32_t child = pending[--pending_count];
        const CettaMatchDecisionObservationNode *entry =
            &decision->observation_nodes[child];
        uint32_t parent = entry->parent;
        if (parent >= child ||
            decision->observation_stamps[parent] !=
                decision->observation_epoch) {
            return match_decision_query_at_path(
                query, path, path_len, ready_arguments, value);
        }
        CettaGsltTermCursorV1 observed = {0};
        CettaMatchDecisionQueryState state =
            match_decision_prefix_observation_step(
                query, parent,
                (CettaMatchDecisionQueryState)
                    decision->observation_states[parent],
                decision->observation_values[parent],
                entry->edge, ready_arguments, &observed);
        decision->observation_states[child] = (unsigned char)state;
        decision->observation_values[child] = observed;
        decision->observation_stamps[child] =
            decision->observation_epoch;
        decision->stats.prefix_observation_node_visits++;
        filled_edges++;
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_MATCH_DECISION_PREFIX_OBSERVATION_NODE_VISIT);
        node = child;
    }

    if (compiled)
        *compiled = true;
    if (graph_edges)
        *graph_edges = filled_edges;
    *value = decision->observation_values[terminal];
    return (CettaMatchDecisionQueryState)
        decision->observation_states[terminal];
}

/* Read one terminal from the topologically evaluated observation graph.  A
 * missing stamp is a malformed or interrupted optional artifact, so selection
 * fails closed to the independent path observer. */
static CettaMatchDecisionQueryState
match_decision_query_at_compiled_path(
    CettaMatchDecision *decision,
    const CettaMatchDecisionQuery *query,
    const CettaMatchDecisionPath *path,
    uint64_t ready_arguments, CettaGsltTermCursorV1 *value) {
    if (!path) {
        return match_decision_query_at_path(
            query, NULL, 0u, ready_arguments, value);
    }
    if (value && match_decision_has_prefix_observation(decision) &&
        decision->observation_ready &&
        path->observation_node != UINT32_MAX &&
        path->observation_node < decision->observation_node_count &&
        decision->observation_stamps[path->observation_node] ==
            decision->observation_epoch) {
        *value = decision->observation_values[path->observation_node];
        return (CettaMatchDecisionQueryState)
            decision->observation_states[path->observation_node];
    }
    return match_decision_query_at_observation_node(
        decision, query, path->path, path->path_len,
        path->observation_node, ready_arguments, value, NULL, NULL);
}

typedef enum {
    MATCH_DECISION_EQUALITY_UNKNOWN,
    MATCH_DECISION_EQUALITY_AGREES,
    MATCH_DECISION_EQUALITY_CONFLICTS,
} MatchDecisionEqualityObservation;

/* Compare only the demanded rigid prefix under one stable observation.
 * A variable, stale environment or exhausted budget is not a disagreement.
 * Children inherit the environment reached by resolving their parent. */
static MatchDecisionEqualityObservation match_decision_observe_equality(
    const CettaMatchDecisionQuery *query,
    CettaGsltTermCursorV1 first, CettaGsltTermCursorV1 second,
    uint32_t depth, size_t *remaining) {
    if (*remaining == 0u)
        return MATCH_DECISION_EQUALITY_UNKNOWN;
    --*remaining;
    CettaGsltTermCursorV1 left = {0}, right = {0};
    if (match_decision_resolve_observation(query, first, &left) !=
            CETTA_MATCH_DECISION_QUERY_VALUE ||
        match_decision_resolve_observation(query, second, &right) !=
            CETTA_MATCH_DECISION_QUERY_VALUE)
        return MATCH_DECISION_EQUALITY_UNKNOWN;
    if (left.source->kind != right.source->kind)
        return MATCH_DECISION_EQUALITY_CONFLICTS;
    if (left.source->kind != ATOM_EXPR)
        return atom_eq(left.source, right.source)
            ? MATCH_DECISION_EQUALITY_AGREES
            : MATCH_DECISION_EQUALITY_CONFLICTS;
    if (left.source->expr.len != right.source->expr.len)
        return MATCH_DECISION_EQUALITY_CONFLICTS;
    if (depth == 0u)
        return MATCH_DECISION_EQUALITY_UNKNOWN;
    for (CettaExprIndex index = 0u; index < left.source->expr.len; index++) {
        MatchDecisionEqualityObservation observed =
            match_decision_observe_equality(query,
                (CettaGsltTermCursorV1){
                    left.source->expr.elems[index], left.scope},
                (CettaGsltTermCursorV1){
                    right.source->expr.elems[index], right.scope},
                depth - 1u, remaining);
        if (observed != MATCH_DECISION_EQUALITY_AGREES)
            return observed;
    }
    return MATCH_DECISION_EQUALITY_AGREES;
}

/* A repeated source variable is an equality constraint between two query
 * coordinates. Refute only when their demanded rigid observations conflict.
 * Unknown values retain the candidate;
 * the canonical matcher remains authoritative for every survivor. */
static bool match_decision_equality_refutes(
    CettaMatchDecision *decision,
    const CettaMatchDecisionQuery *query,
    uint64_t ready_arguments, uint32_t local_equation) {
    if (!decision || !query || !decision->equality_offsets ||
        local_equation >= decision->equation_count)
        return false;
    size_t begin = decision->equality_offsets[local_equation];
    size_t end = decision->equality_offsets[local_equation + 1u];
    if (begin > end || end > decision->equality_count)
        return false;
    for (size_t index = begin; index < end; index++) {
        CettaMatchDecisionEquality *equality =
            &decision->equalities[index];
        if (!equality->paths || equality->first_len == 0u ||
            equality->second_len == 0u)
            continue;
        decision->stats.equality_checks++;
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_MATCH_DECISION_EQUALITY_CHECK);
        CettaGsltTermCursorV1 first = {0};
        CettaGsltTermCursorV1 second = {0};
        bool first_compiled = false;
        bool second_compiled = false;
        uint32_t first_graph_edges = 0u;
        uint32_t second_graph_edges = 0u;
        CettaMatchDecisionQueryState first_state =
            match_decision_query_at_observation_node(
                decision, query,
                equality->paths, equality->first_len,
                equality->first_observation_node,
                ready_arguments, &first, &first_compiled,
                &first_graph_edges);
        CettaMatchDecisionQueryState second_state =
            match_decision_query_at_observation_node(
                decision, query,
                equality->paths + equality->first_len,
                equality->second_len,
                equality->second_observation_node,
                ready_arguments, &second, &second_compiled,
                &second_graph_edges);
        uint64_t compiled_reads =
            (first_compiled ? 1u : 0u) +
            (second_compiled ? 1u : 0u);
        uint64_t fallback_reads = 2u - compiled_reads;
        decision->stats.equality_observation_reads += compiled_reads;
        decision->stats.equality_observation_fallbacks += fallback_reads;
        decision->stats.equality_observation_direct_edges +=
            (uint64_t)equality->first_len + equality->second_len;
        decision->stats.equality_observation_graph_edges +=
            (uint64_t)first_graph_edges + second_graph_edges;
        cetta_runtime_stats_add(
            CETTA_RUNTIME_COUNTER_MATCH_DECISION_EQUALITY_OBSERVATION_READ,
            compiled_reads);
        cetta_runtime_stats_add(
            CETTA_RUNTIME_COUNTER_MATCH_DECISION_EQUALITY_OBSERVATION_FALLBACK,
            fallback_reads);
        cetta_runtime_stats_add(
            CETTA_RUNTIME_COUNTER_MATCH_DECISION_EQUALITY_OBSERVATION_DIRECT_EDGE,
            (uint64_t)equality->first_len + equality->second_len);
        cetta_runtime_stats_add(
            CETTA_RUNTIME_COUNTER_MATCH_DECISION_EQUALITY_OBSERVATION_GRAPH_EDGE,
            (uint64_t)first_graph_edges + second_graph_edges);
        bool refuted =
            (first_state == CETTA_MATCH_DECISION_QUERY_ABSENT &&
             second_state == CETTA_MATCH_DECISION_QUERY_VALUE) ||
            (first_state == CETTA_MATCH_DECISION_QUERY_VALUE &&
             second_state == CETTA_MATCH_DECISION_QUERY_ABSENT);
        if (!refuted &&
            first_state == CETTA_MATCH_DECISION_QUERY_VALUE &&
            second_state == CETTA_MATCH_DECISION_QUERY_VALUE &&
            first.source && second.source) {
            if (!atom_has_vars(first.source) && !atom_has_vars(second.source)) {
                refuted = first.source != second.source &&
                    !atom_eq(first.source, second.source);
            } else if (match_decision_observer(query).resolve) {
                size_t remaining = CETTA_MATCH_DECISION_MAX_PATHS;
                refuted = match_decision_observe_equality(
                    query, first, second, decision->max_depth, &remaining) ==
                        MATCH_DECISION_EQUALITY_CONFLICTS;
            }
        }
        if (refuted) {
            decision->stats.equality_refutations++;
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_MATCH_DECISION_EQUALITY_REFUTATION);
            return true;
        }
    }
    return false;
}

static bool match_decision_exact_key_plan_enabled(void) {
#ifdef CETTA_MATCH_DECISION_DISABLE_EXACT_KEY_INDEX
    return false;
#else
    return CETTA_MATCH_DECISION_POLICY_EXACT_KEY_PLAN_V1 == 1;
#endif
}

static bool match_decision_exact_key_available(const CettaMatchDecisionQuery *query, const CettaGsltTermCursorV1 value) {
    return match_decision_exact_key_plan_enabled() &&
        match_decision_head_identity_known(query, value);
}

static uint32_t match_decision_path_exact_keys(const CettaMatchDecisionQuery *query,
    CettaMatchDecision *decision,
    const CettaMatchDecisionPath *path, CettaGsltTermCursorV1 value,
    bool value_absent,
    const CettaMatchDecisionKey *keys[2]) {
    if (!decision || !path || !keys || value_absent || !value.source)
        return 0u;
    uint32_t count = 0u;
    if (value.source->kind != ATOM_EXPR) {
        const CettaMatchDecisionKey *literal =
            match_decision_path_find_key(
                path, CETTA_MATCH_DECISION_KEY_LITERAL,
                0u, value.source,
                &decision->stats.key_index_select_probes);
        if (literal)
            keys[count++] = literal;
        return count;
    }

    const CettaMatchDecisionKey *arity =
        match_decision_path_find_key(
            path, CETTA_MATCH_DECISION_KEY_EXPR_ARITY,
            value.source->expr.len, NULL,
            &decision->stats.key_index_select_probes);
    if (arity)
        keys[count++] = arity;
    Atom *head = match_decision_observed_head(query, value);
    if (head && head->kind != ATOM_VAR && head->kind != ATOM_EXPR) {
        const CettaMatchDecisionKey *headed =
            match_decision_path_find_key(
                path, CETTA_MATCH_DECISION_KEY_EXPR_HEAD,
                value.source->expr.len, head,
                &decision->stats.key_index_select_probes);
        if (headed)
            keys[count++] = headed;
    }
    return count;
}

static bool match_decision_add_ref_list(
    CettaMatchDecisionRefList *lists, uint32_t list_capacity,
    uint32_t *list_count, uint32_t *accepted_count,
    const uint32_t *refs, uint32_t count) {
    if (!list_count || !accepted_count)
        return false;
    if (count == 0u)
        return true;
    if (!lists || *list_count >= list_capacity ||
        *accepted_count > UINT32_MAX - count) {
        return false;
    }
    lists[(*list_count)++] = (CettaMatchDecisionRefList){
        .refs = refs,
        .count = count,
    };
    *accepted_count += count;
    return true;
}

static bool match_decision_path_exact_lists(const CettaMatchDecisionQuery *query,
    CettaMatchDecision *decision,
    const CettaMatchDecisionPath *path, CettaGsltTermCursorV1 value,
    bool value_absent,
    CettaMatchDecisionRefList *lists, uint32_t list_capacity,
    uint32_t *list_count, uint32_t *accepted_count) {
    if (!decision || !path || !lists || list_capacity == 0u ||
        !list_count || !accepted_count) {
        return false;
    }
    *list_count = 0u;
    *accepted_count = 0u;
    CettaMatchDecisionQueryState query_state = value_absent
        ? CETTA_MATCH_DECISION_QUERY_ABSENT
        : CETTA_MATCH_DECISION_QUERY_VALUE;
    if (path->wildcard_count > 0u &&
        match_decision_policy(query, query_state, NULL, value) !=
            CETTA_MD_POLICY_REFUTE) {
        if (!match_decision_add_ref_list(
                lists, list_capacity, list_count, accepted_count,
                path->wildcard_refs, path->wildcard_count)) {
            return false;
        }
    }

    const CettaMatchDecisionKey *keys[2] = {NULL, NULL};
    uint32_t key_count = match_decision_path_exact_keys(query,
        decision, path, value, value_absent, keys);
    for (uint32_t index = 0u; index < key_count; index++) {
        if (!match_decision_add_ref_list(
                lists, list_capacity, list_count, accepted_count,
                keys[index]->equation_refs, keys[index]->equation_count)) {
            return false;
        }
    }
    return true;
}

static bool match_decision_path_generic_lists(const CettaMatchDecisionQuery *query,
    CettaMatchDecision *decision,
    const CettaMatchDecisionPath *path, CettaGsltTermCursorV1 value,
    bool value_absent,
    CettaMatchDecisionRefList *lists, uint32_t list_capacity,
    uint32_t *list_count, uint32_t *accepted_count) {
    if (!decision || !path || !lists || list_capacity == 0u ||
        !list_count || !accepted_count) {
        return false;
    }
    *list_count = 0u;
    *accepted_count = 0u;
    CettaMatchDecisionQueryState query_state = value_absent
        ? CETTA_MATCH_DECISION_QUERY_ABSENT
        : CETTA_MATCH_DECISION_QUERY_VALUE;
    if (path->wildcard_count > 0u &&
        match_decision_policy(query, query_state, NULL, value) !=
            CETTA_MD_POLICY_REFUTE &&
        !match_decision_add_ref_list(
            lists, list_capacity, list_count, accepted_count,
            path->wildcard_refs, path->wildcard_count)) {
        return false;
    }
    for (uint32_t key = 0u; key < path->key_count; key++) {
        decision->stats.generic_key_policy_scans++;
        if (match_decision_policy(query,
                query_state, &path->keys[key], value) ==
            CETTA_MD_POLICY_REFUTE)
            continue;
        if (!match_decision_add_ref_list(
                lists, list_capacity, list_count, accepted_count,
                path->keys[key].equation_refs,
                path->keys[key].equation_count)) {
            return false;
        }
    }
    return true;
}

static bool match_decision_path_lists(const CettaMatchDecisionQuery *query,
    CettaMatchDecision *decision,
    const CettaMatchDecisionPath *path, CettaGsltTermCursorV1 value,
    bool value_absent,
    CettaMatchDecisionRefList *lists, uint32_t list_capacity,
    uint32_t *list_count, uint32_t *accepted_count) {
    return match_decision_exact_key_available(query, value)
        ? match_decision_path_exact_lists(query,
              decision, path, value, value_absent,
              lists, list_capacity, list_count, accepted_count)
        : match_decision_path_generic_lists(query,
              decision, path, value, value_absent,
              lists, list_capacity, list_count, accepted_count);
}

static bool match_decision_path_exact_candidate_count(const CettaMatchDecisionQuery *query,
    CettaMatchDecision *decision,
    const CettaMatchDecisionPath *path, CettaGsltTermCursorV1 value,
    bool value_absent, uint32_t *accepted_count) {
    if (!decision || !path || !accepted_count)
        return false;
    CettaMatchDecisionQueryState query_state = value_absent
        ? CETTA_MATCH_DECISION_QUERY_ABSENT
        : CETTA_MATCH_DECISION_QUERY_VALUE;
    uint64_t accepted =
        match_decision_policy(query, query_state, NULL, value) !=
            CETTA_MD_POLICY_REFUTE
        ? path->wildcard_count : 0u;

    const CettaMatchDecisionKey *keys[2] = {NULL, NULL};
    uint32_t key_count = match_decision_path_exact_keys(query,
        decision, path, value, value_absent, keys);
    for (uint32_t index = 0u; index < key_count; index++)
        accepted += keys[index]->equation_count;
    if (accepted > UINT32_MAX)
        return false;
    *accepted_count = (uint32_t)accepted;
    return true;
}

static bool match_decision_path_generic_candidate_count(const CettaMatchDecisionQuery *query,
    CettaMatchDecision *decision,
    const CettaMatchDecisionPath *path, CettaGsltTermCursorV1 value,
    bool value_absent, uint32_t *accepted_count) {
    if (!decision || !path || !accepted_count)
        return false;
    CettaMatchDecisionQueryState query_state = value_absent
        ? CETTA_MATCH_DECISION_QUERY_ABSENT
        : CETTA_MATCH_DECISION_QUERY_VALUE;
    uint32_t accepted =
        match_decision_policy(query, query_state, NULL, value) !=
            CETTA_MD_POLICY_REFUTE
        ? path->wildcard_count : 0u;
    for (uint32_t key = 0u; key < path->key_count; key++) {
        decision->stats.generic_key_policy_scans++;
        if (match_decision_policy(query,
                query_state, &path->keys[key], value) ==
            CETTA_MD_POLICY_REFUTE)
            continue;
        if (accepted > UINT32_MAX - path->keys[key].equation_count)
            return false;
        accepted += path->keys[key].equation_count;
    }
    *accepted_count = accepted;
    return true;
}

static bool match_decision_path_candidate_count(const CettaMatchDecisionQuery *query,
    CettaMatchDecision *decision,
    const CettaMatchDecisionPath *path, CettaGsltTermCursorV1 value,
    bool value_absent, uint32_t *accepted_count) {
    return match_decision_exact_key_available(query, value)
        ? match_decision_path_exact_candidate_count(query,
              decision, path, value, value_absent, accepted_count)
        : match_decision_path_generic_candidate_count(query,
              decision, path, value, value_absent, accepted_count);
}

typedef struct {
    CettaMatchDecision *decision;
    const CettaMatchDecisionQuery *query;
    uint64_t ready_arguments;
    bool observed_path;
} CettaMatchDecisionTreeQuery;

/* Observations are demanded only for reached tree nodes, and retained in
 * query-local scratch so shared coordinates are resolved once per selection.
 * Exact observations can admit both an arity key and a headed key. An open
 * head uses the generated policy over all keys; it is never a missing tag. */
static bool match_decision_tree_observe(void *context, uint32_t coordinate,
                                       CettaCodeTreeObservation *observation) {
    CettaMatchDecisionTreeQuery *selection = context;
    CettaMatchDecision *decision = selection->decision;
    if (coordinate >= decision->path_count)
        return false;
    CettaMatchDecisionPath *path = &decision->paths[coordinate];
    if (path->observed_epoch == decision->tree_epoch) {
        *observation = path->observation;
        return true;
    }
    CettaGsltTermCursorV1 value = {0};
    CettaMatchDecisionQueryState state = match_decision_query_at_compiled_path(
        decision, selection->query, path, selection->ready_arguments, &value);
    path->observation = (CettaCodeTreeObservation){
        .tags = path->observed_tags, .include_free = true,
    };
    if (state == CETTA_MATCH_DECISION_QUERY_UNKNOWN) {
        path->observation.all_tags = true;
        decision->stats.unavailable_path_fallbacks++;
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_DECISION_UNAVAILABLE_PATH);
    } else {
        selection->observed_path = true;
        path->observation.include_free = match_decision_policy(
            selection->query, state, NULL, value) != CETTA_MD_POLICY_REFUTE;
        if (match_decision_exact_key_available(selection->query, value)) {
            const CettaMatchDecisionKey *keys[2] = {NULL, NULL};
            uint32_t n = match_decision_path_exact_keys(selection->query,
                decision, path, value, state == CETTA_MATCH_DECISION_QUERY_ABSENT, keys);
            for (uint32_t k = 0u; k < n; k++)
                path->observed_tags[path->observation.count++] =
                    (uint32_t)(keys[k] - path->keys);
        } else {
            for (uint32_t k = 0u; k < path->key_count; k++) {
                decision->stats.generic_key_policy_scans++;
                if (match_decision_policy(selection->query, state, &path->keys[k], value)
                    != CETTA_MD_POLICY_REFUTE)
                    path->observed_tags[path->observation.count++] = k;
            }
        }
    }
    path->observed_epoch = decision->tree_epoch;
    *observation = path->observation;
    return true;
}

static bool match_decision_conjunctive_candidates(
    CettaMatchDecision *decision, const CettaMatchDecisionQuery *query,
    uint64_t ready_arguments, size_t *candidate_count,
    bool *observed_path) {
    if (++decision->tree_epoch == 0u) {
        for (size_t i = 0u; i < decision->path_count; i++)
            decision->paths[i].observed_epoch = 0u;
        decision->tree_epoch = 1u;
    }
    CettaMatchDecisionTreeQuery selection = {decision, query, ready_arguments, false};
    const uint32_t *selected = NULL;
    uint32_t count = 0u;
    CettaCodeTreeStats stats = {0};
    bool ok = cetta_code_tree_select_observed(decision->code_tree,
        decision->tree_cursor, match_decision_tree_observe, &selection,
        &selected, &count, &stats);
    decision->stats.code_tree_node_visits += stats.node_visits;
    if (!ok || !match_decision_reserve((void **)&decision->candidate_locals,
            &decision->candidate_local_capacity, count, sizeof(*selected)))
        return false;
    if (count) memcpy(decision->candidate_locals, selected, count * sizeof(*selected));
    *candidate_count = count;
    *observed_path = selection.observed_path;
    return true;
}

static bool match_decision_merge_lists(
    CettaMatchDecision *decision,
    CettaMatchDecisionRefList *lists, uint32_t list_count,
    uint32_t expected_count, size_t *result_count) {
    if (!decision || !lists || !result_count ||
        !match_decision_reserve(
            (void **)&decision->candidate_locals,
            &decision->candidate_local_capacity,
            expected_count, sizeof(*decision->candidate_locals))) {
        return false;
    }
    size_t out = 0u;
    for (;;) {
        uint32_t best = UINT32_MAX;
        int best_list = -1;
        for (uint32_t list = 0u; list < list_count; list++) {
            if (lists[list].cursor >= lists[list].count)
                continue;
            uint32_t candidate = lists[list].refs[lists[list].cursor];
            if (best_list < 0 || candidate < best) {
                best = candidate;
                best_list = (int)list;
            }
        }
        if (best_list < 0)
            break;
        if (out >= expected_count)
            return false;
        decision->candidate_locals[out++] = best;
        lists[best_list].cursor++;
    }
    if (out != expected_count)
        return false;
    *result_count = out;
    return true;
}

static bool match_decision_linear_candidates(
    CettaMatchDecision *decision, size_t *candidate_count) {
    if (!decision || !candidate_count ||
        !match_decision_reserve(
            (void **)&decision->candidate_locals,
            &decision->candidate_local_capacity,
            decision->equation_count,
            sizeof(*decision->candidate_locals))) {
        return false;
    }
    for (size_t equation = 0u; equation < decision->equation_count; equation++)
        decision->candidate_locals[equation] = (uint32_t)equation;
    *candidate_count = decision->equation_count;
    return true;
}

static CettaMatchDecisionSelectState match_decision_select_query(
    CettaMatchDecision *decision, const Space *live_space,
    CettaMatchDecisionSemanticIdentity semantic_identity,
    const CettaMatchDecisionQuery *query, uint64_t ready_arguments,
    CettaMatchDecisionVerifyCandidateFn verify,
    void *verify_context,
    const uint32_t **source_refs, size_t *source_ref_count) {
    if (source_refs)
        *source_refs = NULL;
    if (source_ref_count)
        *source_ref_count = 0u;
    if (!decision || !live_space || !query ||
        (!query->whole && !query->head) ||
        !source_refs || !source_ref_count)
        return CETTA_MATCH_DECISION_SELECT_ERROR;
    bool current = false;
    {
        /* Selection re-enters the space's observation boundary: whether the
         * decision still answers for its space is one read of the equation
         * token it was compiled against. */
        CETTA_SCOPED_SPACE_DEFINITIONS(decision_authority, live_space);
        current = cetta_match_decision_is_current(
            decision, live_space, semantic_identity);
    }
    if (!current) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_MATCH_DECISION_INVALIDATION);
        return CETTA_MATCH_DECISION_SELECT_INVALIDATED;
    }

    decision->stats.runs++;
    decision->stats.equation_inputs += decision->equation_count;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_MATCH_DECISION_RUN);
    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_MATCH_DECISION_EQUATION_INPUT,
        decision->equation_count);
    match_decision_prefix_observation_begin(
        decision, query, ready_arguments);
    size_t local_count = 0u;
    bool selected_pivot = false;
    uint32_t best_count = (uint32_t)decision->equation_count;
    size_t best_path = SIZE_MAX;

    if (decision->mode == CETTA_MATCH_DECISION_DEEP &&
        decision->path_count > 0u) {
        for (size_t path_index = 0u;
             path_index < decision->path_count; path_index++) {
            CettaMatchDecisionPath *path = &decision->paths[path_index];
            /* Every observation retains this path's wildcard occurrences.
             * A path whose lower bound cannot beat the current pivot cannot
             * change the selected first minimum, so it need not be read. */
            if (selected_pivot && path->wildcard_count >= best_count)
                continue;
            CettaGsltTermCursorV1 value = {0};
            CettaMatchDecisionQueryState query_state =
                match_decision_query_at_compiled_path(
                    decision, query, path, ready_arguments, &value);
            if (query_state == CETTA_MATCH_DECISION_QUERY_UNKNOWN) {
                if (match_decision_policy(query,
                        query_state, NULL, (CettaGsltTermCursorV1){0}) !=
                    CETTA_MD_POLICY_FALLBACK) {
                    return CETTA_MATCH_DECISION_SELECT_ERROR;
                }
                decision->stats.unavailable_path_fallbacks++;
                cetta_runtime_stats_inc(
                    CETTA_RUNTIME_COUNTER_MATCH_DECISION_UNAVAILABLE_PATH);
                continue;
            }
            uint32_t accepted = 0u;
            if (!match_decision_path_candidate_count(query,
                    decision, path, value,
                    query_state == CETTA_MATCH_DECISION_QUERY_ABSENT,
                    &accepted)) {
                return CETTA_MATCH_DECISION_SELECT_ERROR;
            }
            if (!selected_pivot || accepted < best_count) {
                best_count = accepted;
                best_path = path_index;
                selected_pivot = true;
            }
            /* The lane-owned verifier checks every survivor against the
             * complete structural pattern.  Once a path leaves at most one
             * candidate, later paths cannot reduce matcher work: the verifier
             * already distinguishes that survivor from the empty set. */
            if (accepted <= 1u)
                break;
        }
    }

    bool ok = true;
    if (decision->mode == CETTA_MATCH_DECISION_CONJUNCTIVE) {
        bool observed_path = false;
        ok = match_decision_conjunctive_candidates(
            decision, query, ready_arguments,
            &local_count, &observed_path);
        if (ok && !observed_path) {
            decision->stats.linear_fallbacks++;
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_MATCH_DECISION_LINEAR_FALLBACK);
            ok = match_decision_linear_candidates(
                decision, &local_count);
        }
    } else if (!selected_pivot) {
        decision->stats.linear_fallbacks++;
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_MATCH_DECISION_LINEAR_FALLBACK);
        ok = match_decision_linear_candidates(decision, &local_count);
    } else if (best_count == 0u) {
        local_count = 0u;
    } else {
        if (best_path >= decision->path_count)
            return CETTA_MATCH_DECISION_SELECT_ERROR;
        CettaMatchDecisionPath *path = &decision->paths[best_path];
        CettaGsltTermCursorV1 value = {0};
        CettaMatchDecisionQueryState query_state =
            match_decision_query_at_compiled_path(
                decision, query, path, ready_arguments, &value);
        if (query_state == CETTA_MATCH_DECISION_QUERY_UNKNOWN)
            return CETTA_MATCH_DECISION_SELECT_ERROR;
        uint32_t list_capacity = match_decision_exact_key_available(query, value)
            ? 3u : path->key_count + 1u;
        if (!match_decision_reserve(
                (void **)&decision->working_lists,
                &decision->working_list_capacity,
                list_capacity, sizeof(*decision->working_lists))) {
            return CETTA_MATCH_DECISION_SELECT_ERROR;
        }
        memset(decision->working_lists, 0,
               sizeof(*decision->working_lists) * list_capacity);
        uint32_t accepted = 0u;
        uint32_t list_count = 0u;
        bool listed = match_decision_path_lists(query,
            decision, path, value,
            query_state == CETTA_MATCH_DECISION_QUERY_ABSENT,
            decision->working_lists, list_capacity,
            &list_count, &accepted);
        ok = listed && accepted == best_count &&
             match_decision_merge_lists(
                 decision, decision->working_lists, list_count,
                 best_count, &local_count);
    }
    if (!ok || !match_decision_reserve(
            (void **)&decision->candidate_sources,
            &decision->candidate_source_capacity,
            local_count, sizeof(*decision->candidate_sources))) {
        return CETTA_MATCH_DECISION_SELECT_ERROR;
    }

    size_t write = 0u;
    for (size_t index = 0u; index < local_count; index++) {
        uint32_t local = decision->candidate_locals[index];
        if (local >= decision->equation_count)
            return CETTA_MATCH_DECISION_SELECT_ERROR;
        const CettaMatchDecisionEquation *equation =
            &decision->equations[local];
        if (match_decision_equality_refutes(
                decision, query, ready_arguments, local)) {
            continue;
        }
        if (verify && !verify(
                verify_context, equation->source_ref,
                equation->pattern, query->whole)) {
            continue;
        }
        if (query->verify_view && !query->verify_view(
                verify_context, equation->source_ref,
                equation->pattern, query->cursor_view)) {
            continue;
        }
        decision->candidate_sources[write++] = equation->source_ref;
    }
    decision->stats.equation_survivors += write;
    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_MATCH_DECISION_EQUATION_SURVIVOR, write);
    *source_refs = decision->candidate_sources;
    *source_ref_count = write;
    return CETTA_MATCH_DECISION_SELECT_READY;
}

CettaMatchDecisionSelectState cetta_match_decision_select(
    CettaMatchDecision *decision, const Space *live_space,
    CettaMatchDecisionSemanticIdentity semantic_identity,
    Atom *query, uint64_t ready_arguments,
    CettaMatchDecisionVerifyCandidateFn verify,
    void *verify_context,
    const uint32_t **source_refs, size_t *source_ref_count) {
    CettaMatchDecisionQuery view = {
        .whole = query,
    };
    return match_decision_select_query(
        decision, live_space, semantic_identity,
        &view, ready_arguments, verify, verify_context,
        source_refs, source_ref_count);
}

CettaMatchDecisionSelectState cetta_match_decision_select_parts(
    CettaMatchDecision *decision, const Space *live_space,
    CettaMatchDecisionSemanticIdentity semantic_identity,
    Atom *head, Atom *const *arguments, size_t arity,
    uint64_t ready_arguments,
    const uint32_t **source_refs, size_t *source_ref_count) {
    CettaMatchDecisionQuery view = {
        .head = head,
        .arguments = arguments,
        .arity = arity,
    };
    return match_decision_select_query(
        decision, live_space, semantic_identity,
        &view, ready_arguments, NULL, NULL,
        source_refs, source_ref_count);
}

CettaMatchDecisionSelectState cetta_match_decision_select_view_v1(
    CettaMatchDecision *decision, const Space *live_space,
    CettaMatchDecisionSemanticIdentity semantic_identity,
    const CettaMatchDecisionQueryViewV1 *query, uint64_t ready_arguments,
    CettaMatchDecisionVerifyViewCandidateFnV1 verify, void *verify_context,
    const uint32_t **source_refs, size_t *source_ref_count) {
    CettaMatchDecisionQuery view = {
        .head = query ? query->head.source : NULL,
        .arity = query ? query->arity : 0u,
        .cursor_view = query,
        .verify_view = verify,
    };
    return match_decision_select_query(
        decision, live_space, semantic_identity, &view, ready_arguments,
        NULL, verify_context, source_refs, source_ref_count);
}

bool cetta_match_decision_discriminator_bound_view_v1(
    CettaMatchDecision *decision,
    const CettaMatchDecisionQueryViewV1 *query, uint64_t ready_arguments) {
    if (!decision || !query ||
        decision->mode != CETTA_MATCH_DECISION_CONJUNCTIVE)
        return true;
    if (decision->discriminator_count > 0u) {
        CettaMatchDecisionQuery view = {
            .head = query->head.source,
            .arity = query->arity,
            .cursor_view = query,
        };
        /* A fresh observation epoch: nothing cached for an earlier query
         * may be read back for this one. */
        match_decision_prefix_observation_begin(
            decision, &view, ready_arguments);
        for (uint32_t index = 0u;
             index < decision->discriminator_count; index++) {
            CettaGsltTermCursorV1 value = {0};
            if (match_decision_query_at_compiled_path(
                    decision, &view,
                    &decision->paths[decision->discriminators[index]],
                    ready_arguments, &value) !=
                CETTA_MATCH_DECISION_QUERY_UNKNOWN)
                return true;
        }
    }
    decision->stats.discriminator_unbound_skips++;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_MATCH_DECISION_DISCRIMINATOR_UNBOUND_SKIP);
    return false;
}

void cetta_match_decision_stats(
    const CettaMatchDecision *decision,
    CettaMatchDecisionStats *stats) {
    if (!stats)
        return;
    *stats = decision
        ? decision->stats : (CettaMatchDecisionStats){0};
}


void cetta_match_decision_storage_census(const CettaMatchDecision *decision,
        CettaStorageCensus *census) {
    if (!decision || !cetta_storage_object(census, decision, sizeof(*decision), CETTA_STORAGE_BLOCK)) return;
#define COUNT(field, count) cetta_storage_array(census, decision->field, (count), sizeof(*decision->field), 0u)
    COUNT(equations, decision->equation_count);
    COUNT(paths, decision->path_capacity);
    COUNT(candidate_locals, decision->candidate_local_capacity);
    COUNT(candidate_sources, decision->candidate_source_capacity);
    COUNT(working_lists, decision->working_list_capacity);
    COUNT(discriminators, decision->path_count);
    COUNT(equalities, decision->equality_capacity);
    COUNT(equality_offsets, decision->equation_count + 1u);
    COUNT(observation_nodes, decision->stats.prefix_observation_direct_edges + 1u);
    COUNT(observation_states, decision->observation_node_count);
    COUNT(observation_values, decision->observation_node_count);
    COUNT(observation_stamps, decision->observation_node_count);
#undef COUNT
    for (size_t i = 0; i < decision->path_count; i++) {
        const CettaMatchDecisionPath *path = &decision->paths[i];
#define COUNT(field, count) cetta_storage_array(census, path->field, (count), sizeof(*path->field), 0u)
        COUNT(path, path->path_len);
        COUNT(keys, path->key_capacity);
        COUNT(key_slots, path->key_slot_capacity);
        COUNT(wildcard_refs, path->wildcard_capacity);
        COUNT(observed_tags, path->key_count);
#undef COUNT
        for (uint32_t j = 0; j < path->key_count; j++)
            cetta_storage_array(census, path->keys[j].equation_refs, path->keys[j].equation_capacity,
                sizeof(*path->keys[j].equation_refs), 0u);
    }
    for (size_t i = 0; i < decision->equality_count; i++) {
        const CettaMatchDecisionEquality *equality = &decision->equalities[i];
        cetta_storage_array(census, equality->paths, (size_t)equality->first_len + equality->second_len,
            sizeof(*equality->paths), 0u);
    }
    cetta_code_tree_storage_census(decision->code_tree, census);
    cetta_code_tree_cursor_storage_census(decision->tree_cursor, census);
}

/* Copy a quiescent compiled selector, without invoking classification,
 * recompilation, selection or ambient process policy. The caller has ended
 * every borrowed selection view and holds the source graph for this session. */
static const char match_decision_copy_kind;

static bool match_decision_copy_array(void **out, const void *source,
    size_t length, size_t capacity, size_t width) {
    *out = NULL;
    if (length > capacity || (capacity && !source) ||
        !width || capacity > SIZE_MAX / width)
        return false;
    if (!capacity) return source == NULL;
    void *image = calloc(capacity, width);
    if (!image) return false;
    if (length) memcpy(image, source, length * width);
    *out = image;
    return true;
}

static bool match_decision_copy_atom(AtomDeepCopySession *atoms, Atom **value) {
    if (!*value) return true;
    Atom *image = atom_deep_copy_session_copy(atoms, *value);
    if (!image) return false;
    *value = image;
    return true;
}

CettaMatchDecision *cetta_match_decision_copy_lookup(
    const CettaMatchDecision *source, const AtomDeepCopySession *atoms) {
    return source && atoms ? atom_deep_copy_session_object_forwarded(
        atoms, &match_decision_copy_kind, source, sizeof(*source)) : NULL;
}

CettaMatchDecision *cetta_match_decision_copy_with_session(
    const CettaMatchDecision *source, AtomDeepCopySession *atoms) {
    if (!source || !atoms || !source->equation_count ||
        source->equation_count > UINT32_MAX ||
        source->path_count > source->path_capacity ||
        source->discriminator_count > source->path_count ||
        source->equality_count > source->equality_capacity ||
        source->observation_selector_node_count > source->observation_node_count)
        return NULL;
    CettaMatchDecision *known = cetta_match_decision_copy_lookup(source, atoms);
    if (known) return cetta_match_decision_retain(known);
    CettaMatchDecision *image = calloc(1u, sizeof(*image));
    if (!image) return NULL;
    atomic_init(&image->owner_count, 1u);
    image->read = source->read;
    image->equation_token = source->equation_token;
    image->equation_projection_pinned = source->equation_projection_pinned;
    image->semantic_identity = source->semantic_identity;
    image->mode = source->mode;
    image->max_depth = source->max_depth;
    image->realization = source->realization;
    image->tree_epoch = source->tree_epoch;
    image->observation_epoch = source->observation_epoch;
    image->observation_ready = source->observation_ready;
    image->stats = source->stats;
    image->equation_count = source->equation_count;
    image->path_capacity = source->path_capacity;
    image->candidate_local_capacity = source->candidate_local_capacity;
    image->candidate_source_capacity = source->candidate_source_capacity;
    image->working_list_capacity = source->working_list_capacity;
    image->discriminator_count = source->discriminator_count;
    image->equality_capacity = source->equality_capacity;
    image->observation_node_count = source->observation_node_count;
    image->observation_selector_node_count = source->observation_selector_node_count;
#define MD_ARRAY(f,n,c) do { if (!match_decision_copy_array((void **)&image->f, source->f, (n), (c), sizeof(*source->f))) goto fail; } while (0)
    MD_ARRAY(equations, source->equation_count, source->equation_count);
    for (size_t i = 0u; i < source->equation_count; i++)
        if (!match_decision_copy_atom(atoms, &image->equations[i].pattern)) goto fail;
    MD_ARRAY(paths, 0u, source->path_capacity);
    image->path_count = source->path_count;
    for (size_t i = 0u; i < source->path_count; i++) {
        const CettaMatchDecisionPath *s = &source->paths[i];
        CettaMatchDecisionPath *d = &image->paths[i];
        if (s->key_count > s->key_capacity || s->wildcard_count > s->wildcard_capacity)
            goto fail;
        d->path_len = s->path_len; d->observation_node = s->observation_node;
        d->key_capacity = s->key_capacity;
        d->key_slot_capacity = s->key_slot_capacity;
        d->wildcard_count = s->wildcard_count; d->wildcard_capacity = s->wildcard_capacity;
        d->observed_epoch = s->observed_epoch;
#define MD_PATH(f,n,c) do { if (!match_decision_copy_array((void **)&d->f, s->f, (n), (c), sizeof(*s->f))) goto fail; } while (0)
        MD_PATH(path, s->path_len, s->path_len);
        MD_PATH(keys, 0u, s->key_capacity);
        d->key_count = s->key_count;
        MD_PATH(key_slots, s->key_slot_capacity, s->key_slot_capacity);
        /* A conjunctive tree has consumed and freed the posting arrays. */
        if (s->wildcard_refs) MD_PATH(wildcard_refs, s->wildcard_count, s->wildcard_capacity);
        else if (s->wildcard_capacity && !source->code_tree) goto fail;
        for (uint32_t j = 0u; j < s->key_count; j++) {
            const CettaMatchDecisionKey *sk = &s->keys[j];
            CettaMatchDecisionKey *dk = &d->keys[j];
            if (sk->equation_count > sk->equation_capacity) goto fail;
            dk->kind = sk->kind; dk->expression_length = sk->expression_length;
            dk->atom = sk->atom; dk->equation_count = sk->equation_count;
            dk->equation_capacity = sk->equation_capacity;
            if (!match_decision_copy_atom(atoms, &dk->atom)) goto fail;
            if (sk->equation_refs) {
                if (!match_decision_copy_array((void **)&dk->equation_refs,
                        sk->equation_refs, sk->equation_count, sk->equation_capacity,
                        sizeof(*sk->equation_refs))) goto fail;
            } else if (sk->equation_capacity && !source->code_tree) goto fail;
        }
        if (s->observed_tags) MD_PATH(observed_tags, 0u, s->key_count);
        if (source->tree_epoch && s->observed_epoch == source->tree_epoch) {
            if (s->observation.count > s->key_count ||
                s->observation.tags != s->observed_tags ||
                (s->observation.count && !s->observed_tags)) goto fail;
            d->observation = s->observation;
            d->observation.tags = d->observed_tags;
            if (s->observation.count)
                memcpy(d->observed_tags, s->observed_tags,
                    s->observation.count * sizeof(*s->observed_tags));
        }
#undef MD_PATH
    }
    /* No selection-result borrow crosses this boundary. Selection initializes
     * these private buffers before use; preserving capacity avoids a hidden
     * allocation-policy change on the next request. */
    MD_ARRAY(candidate_locals, 0u, source->candidate_local_capacity);
    MD_ARRAY(candidate_sources, 0u, source->candidate_source_capacity);
    MD_ARRAY(working_lists, 0u, source->working_list_capacity);
    MD_ARRAY(discriminators, source->discriminator_count,
        source->discriminators ? source->path_count : 0u);
    MD_ARRAY(equalities, 0u, source->equality_capacity);
    image->equality_count = source->equality_count;
    for (size_t i = 0u; i < source->equality_count; i++) {
        const CettaMatchDecisionEquality *s = &source->equalities[i];
        CettaMatchDecisionEquality *d = &image->equalities[i];
        *d = *s; d->paths = NULL;
        size_t count = (size_t)s->first_len + s->second_len;
        if (count < s->first_len || !match_decision_copy_array((void **)&d->paths,
                s->paths, count, count, sizeof(*s->paths))) goto fail;
    }
    MD_ARRAY(equality_offsets, source->equality_offsets ? source->equation_count + 1u : 0u,
        source->equality_offsets ? source->equation_count + 1u : 0u);
    if (source->code_tree) {
        image->code_tree = cetta_code_tree_copy(source->code_tree);
        if (!image->code_tree) goto fail;
    }
    if (source->tree_cursor) {
        image->tree_cursor = cetta_code_tree_cursor_copy_quiescent(source->tree_cursor);
        if (!image->tree_cursor) goto fail;
    }
    if (source->observation_nodes) {
        if (source->stats.prefix_observation_direct_edges >= SIZE_MAX) goto fail;
        MD_ARRAY(observation_nodes, source->observation_node_count,
            (size_t)source->stats.prefix_observation_direct_edges + 1u);
    } else if (source->observation_node_count) goto fail;
    MD_ARRAY(observation_states, 0u, source->observation_node_count);
    MD_ARRAY(observation_values, 0u, source->observation_node_count);
    MD_ARRAY(observation_stamps, source->observation_node_count, source->observation_node_count);
    for (size_t i = 0u; i < source->observation_node_count; i++) {
        if (!source->observation_epoch || source->observation_stamps[i] != source->observation_epoch)
            continue;
        /* The materialized Prime query profile has no borrowed resolver
         * scope. Stale slots are never dereferenced or transported. */
        if (source->observation_values[i].scope) goto fail;
        image->observation_states[i] = source->observation_states[i];
        image->observation_values[i] = source->observation_values[i];
        if (image->observation_values[i].source) {
            const Arena *held_source = NULL;
            Arena *held_image = NULL;
            /* A cache lifetime does not retain the last query's owner.
             * Check a held physical span without reading the Atom first. */
            if (!atom_deep_copy_session_owner_of_span(atoms,
                    image->observation_values[i].source, sizeof(Atom), NULL,
                    &held_source, &held_image)) goto fail;
        }
        if (!match_decision_copy_atom(atoms, &image->observation_values[i].source)) goto fail;
    }
#undef MD_ARRAY
    if (!atom_deep_copy_session_object_record(atoms, &match_decision_copy_kind,
            source, image, sizeof(*source))) goto fail;
    return image;
fail:
    cetta_match_decision_free(image);
    return NULL;
}

#define MD_S(n,x,y) do { if(!read->scalar(read->context,n,(uint64_t)(x),(uint64_t)(y)))return false; } while(0)
#define MD_F(n,x,y) do { if(!read->physical(read->context,n,(uint64_t)(x),(uint64_t)(y)))return false; } while(0)
#define MD_P(n,x,y) do { if(!read->address(read->context,n,x,y))return false; } while(0)
#define MD_A(n,x,y) do { if(!read->atom(read->context,n,x,y))return false; } while(0)
static bool match_decision_compare_refs(const uint32_t *a,size_t an,
    const uint32_t *b,size_t bn,const CettaCheckpointCompare *read) {
    if(an!=bn||(an&&(!a||!b)))return false;
    MD_S("selector.refs_length",an,bn);
    for(size_t i=0u;i<an;i++)MD_S("selector.ref",a[i],b[i]);
    return true;
}

bool cetta_match_decision_checkpoint_compare(const CettaMatchDecision *a,
    const CettaMatchDecision *b,const CettaCheckpointCompare *read) {
    if(!cetta_checkpoint_compare_valid(read))return false;
    MD_P("selector",a,b);
    if(!a||!b)return !a&&!b;
    size_t ar=atomic_load_explicit(&a->owner_count,memory_order_relaxed);
    size_t br=atomic_load_explicit(&b->owner_count,memory_order_relaxed);
    if(!ar||!br||a->equation_count!=b->equation_count||
        (a->equation_count&&(!a->equations||!b->equations))||
        !cetta_checkpoint_extent(a->paths,a->path_count,a->path_capacity,b->paths,b->path_count,b->path_capacity)||
        !cetta_checkpoint_extent(a->equalities,a->equality_count,a->equality_capacity,b->equalities,b->equality_count,b->equality_capacity))return false;
    MD_F("selector.references",ar,br);
    /* Source services are rigid, not freshly allocated replay identities. */
    if(a->read.space!=b->read.space||a->equation_token.space!=b->equation_token.space||
        a->equation_token.projection_dependency!=b->equation_token.projection_dependency)return false;
    MD_P("selector.read_space",a->read.space,b->read.space);
#define MD_READ(f) MD_S("selector.read."#f,a->read.f,b->read.f)
    MD_READ(instance_id);MD_READ(revision);MD_READ(prefix_epoch);MD_READ(base_prefix_epoch);MD_READ(base_dependency_epoch);
#undef MD_READ
    MD_P("selector.equation_space",a->equation_token.space,b->equation_token.space);
    MD_P("selector.equation_dependency",a->equation_token.projection_dependency,b->equation_token.projection_dependency);
    MD_S("selector.equation_instance",a->equation_token.instance_id,b->equation_token.instance_id);
    MD_S("selector.equation_revision",a->equation_token.equation_revision,b->equation_token.equation_revision);
    MD_S("selector.equation_dependency_epoch",a->equation_token.projection_dependency_epoch,b->equation_token.projection_dependency_epoch);
    MD_S("selector.pinned",a->equation_projection_pinned,b->equation_projection_pinned);
#define MD_SEM(f) MD_S("selector.semantic."#f,a->semantic_identity.f,b->semantic_identity.f)
    MD_SEM(language_id);MD_SEM(profile_id);MD_SEM(match_policy_id);MD_SEM(demand_policy_id);
    MD_SEM(presentation_identity);MD_SEM(compiler_identity);
#undef MD_SEM
    MD_S("selector.mode",a->mode,b->mode);MD_S("selector.depth",a->max_depth,b->max_depth);
#define MD_REAL(f) MD_S("selector.realization."#f,a->realization.f,b->realization.f)
    MD_REAL(use_direct_prefix_observation);MD_REAL(use_eager_prefix_observation);MD_REAL(use_direct_equality_observation);
#undef MD_REAL
    MD_P("selector.equations",a->equations,b->equations);
    MD_S("selector.equation_count",a->equation_count,b->equation_count);
    for(size_t i=0u;i<a->equation_count;i++) {
        MD_S("selector.equation_index",i,i);
        MD_S("selector.source_ref",a->equations[i].source_ref,b->equations[i].source_ref);
        MD_A("selector.pattern",a->equations[i].pattern,b->equations[i].pattern);
    }
    MD_S("selector.path_count",a->path_count,b->path_count);MD_F("selector.path_capacity",a->path_capacity,b->path_capacity);
    MD_P("selector.paths",a->paths,b->paths);MD_S("selector.tree_epoch",a->tree_epoch,b->tree_epoch);
    for(size_t i=0u;i<a->path_count;i++) {
        const CettaMatchDecisionPath *x=&a->paths[i],*y=&b->paths[i];
        if(x->path_len!=y->path_len||(x->path_len&&(!x->path||!y->path))||
            !cetta_checkpoint_extent(x->keys,x->key_count,x->key_capacity,y->keys,y->key_count,y->key_capacity)||
            !cetta_checkpoint_extent(x->wildcard_refs,x->wildcard_count,x->wildcard_capacity,y->wildcard_refs,y->wildcard_count,y->wildcard_capacity))return false;
        MD_S("selector.path_index",i,i);MD_S("selector.path_length",x->path_len,y->path_len);
        MD_P("selector.path_edges",x->path,y->path);
        for(uint32_t j=0u;j<x->path_len;j++)MD_S("selector.path_edge",x->path[j],y->path[j]);
        MD_S("selector.observation_node",x->observation_node,y->observation_node);
        MD_S("selector.key_count",x->key_count,y->key_count);MD_F("selector.key_capacity",x->key_capacity,y->key_capacity);
        MD_P("selector.keys",x->keys,y->keys);
        for(uint32_t j=0u;j<x->key_count;j++) {
            const CettaMatchDecisionKey *p=&x->keys[j],*q=&y->keys[j];
            if(!cetta_checkpoint_extent(p->equation_refs,p->equation_count,p->equation_capacity,
                q->equation_refs,q->equation_count,q->equation_capacity))return false;
            MD_S("selector.key_index",j,j);MD_S("selector.key_kind",p->kind,q->kind);
            MD_S("selector.key_arity",p->expression_length,q->expression_length);
            MD_A("selector.key_atom",p->atom,q->atom);
            MD_F("selector.key_ref_capacity",p->equation_capacity,q->equation_capacity);
            MD_P("selector.key_refs",p->equation_refs,q->equation_refs);
            if(!match_decision_compare_refs(p->equation_refs,p->equation_count,q->equation_refs,q->equation_count,read))return false;
        }
        /* key_slots contains initialized key indices, not raw addresses. */
        MD_P("selector.key_slots",x->key_slots,y->key_slots);
        if(!match_decision_compare_refs(x->key_slots,x->key_slot_capacity,y->key_slots,y->key_slot_capacity,read))return false;
        MD_F("selector.wildcard_capacity",x->wildcard_capacity,y->wildcard_capacity);
        MD_P("selector.wildcards",x->wildcard_refs,y->wildcard_refs);
        if(!match_decision_compare_refs(x->wildcard_refs,x->wildcard_count,y->wildcard_refs,y->wildcard_count,read))return false;
        MD_S("selector.observed_epoch",x->observed_epoch,y->observed_epoch);
        bool xc=a->tree_epoch&&x->observed_epoch==a->tree_epoch;
        bool yc=b->tree_epoch&&y->observed_epoch==b->tree_epoch;
        MD_S("selector.tags_current",xc,yc);
        if(xc!=yc)return false;
        if(xc) {
            if(x->observation.count>x->key_count||y->observation.count>y->key_count)return false;
            MD_S("selector.all_tags",x->observation.all_tags,y->observation.all_tags);
            MD_S("selector.include_free",x->observation.include_free,y->observation.include_free);
            MD_P("selector.observed_tags",x->observation.tags,y->observation.tags);
            if(!match_decision_compare_refs(x->observation.tags,x->observation.count,y->observation.tags,y->observation.count,read))return false;
        }
    }
    /* Candidate/output scratch is not a suspended selection. No borrowed
     * selection view survives the admitted source call boundary. */
    MD_F("selector.candidate_local_capacity",a->candidate_local_capacity,b->candidate_local_capacity);
    MD_F("selector.candidate_source_capacity",a->candidate_source_capacity,b->candidate_source_capacity);
    MD_F("selector.working_list_capacity",a->working_list_capacity,b->working_list_capacity);
    if(!cetta_code_tree_checkpoint_compare(a->code_tree,a->tree_cursor,b->code_tree,b->tree_cursor,read))return false;
    MD_P("selector.discriminators",a->discriminators,b->discriminators);
    if(!match_decision_compare_refs(a->discriminators,a->discriminator_count,b->discriminators,b->discriminator_count,read))return false;
    MD_S("selector.equality_count",a->equality_count,b->equality_count);
    MD_F("selector.equality_capacity",a->equality_capacity,b->equality_capacity);
    MD_P("selector.equalities",a->equalities,b->equalities);
    for(size_t i=0u;i<a->equality_count;i++) {
        const CettaMatchDecisionEquality *x=&a->equalities[i],*y=&b->equalities[i];
        MD_S("selector.equality_index",i,i);MD_S("selector.first_length",x->first_len,y->first_len);
        MD_S("selector.second_length",x->second_len,y->second_len);
        MD_S("selector.first_node",x->first_observation_node,y->first_observation_node);
        MD_S("selector.second_node",x->second_observation_node,y->second_observation_node);
        size_t xn=(size_t)x->first_len+x->second_len,yn=(size_t)y->first_len+y->second_len;
        if(xn<x->first_len||yn<y->first_len||xn!=yn||(xn&&(!x->paths||!y->paths)))return false;
        MD_P("selector.equality_paths",x->paths,y->paths);
        for(size_t j=0u;j<xn;j++)MD_S("selector.equality_edge",x->paths[j],y->paths[j]);
    }
    MD_P("selector.equality_offsets",a->equality_offsets,b->equality_offsets);
    if((a->equality_offsets!=NULL)!=(b->equality_offsets!=NULL))return false;
    if(a->equality_offsets)for(size_t i=0u;i<=a->equation_count;i++)
        MD_S("selector.equality_offset",a->equality_offsets[i],b->equality_offsets[i]);
    MD_S("selector.observation_ready",a->observation_ready,b->observation_ready);
    MD_S("selector.observation_epoch",a->observation_epoch,b->observation_epoch);
    MD_S("selector.observation_nodes",a->observation_node_count,b->observation_node_count);
    MD_S("selector.observation_selectors",a->observation_selector_node_count,b->observation_selector_node_count);
    if(a->observation_node_count!=b->observation_node_count||
        (a->observation_node_count&&(!a->observation_nodes||!b->observation_nodes||
        !a->observation_stamps||!b->observation_stamps||!a->observation_states||
        !b->observation_states||!a->observation_values||!b->observation_values)))return false;
    MD_P("selector.observation_storage",a->observation_nodes,b->observation_nodes);
    for(size_t i=0u;i<a->observation_node_count;i++) {
        MD_S("selector.observation_index",i,i);
        MD_S("selector.observation_parent",a->observation_nodes[i].parent,b->observation_nodes[i].parent);
        MD_S("selector.observation_edge",a->observation_nodes[i].edge,b->observation_nodes[i].edge);
        MD_S("selector.observation_stamp",a->observation_stamps[i],b->observation_stamps[i]);
        bool ac=a->observation_epoch&&a->observation_stamps[i]==a->observation_epoch;
        bool bc=b->observation_epoch&&b->observation_stamps[i]==b->observation_epoch;
        MD_S("selector.value_current",ac,bc);if(ac!=bc)return false;
        if(ac) {
            MD_S("selector.observation_state",a->observation_states[i],b->observation_states[i]);
            /* Contextual service cursors are not admitted by this image
             * profile. Atom admission must validate a held span BEFORE its
             * callback dereferences the initialized current source pointer. */
            if(a->observation_values[i].scope||b->observation_values[i].scope)return false;
            MD_A("selector.current_value",a->observation_values[i].source,b->observation_values[i].source);
        }
    }
#define MD_STAT(f) MD_S("selector.stats."#f,a->stats.f,b->stats.f)
    MD_STAT(compilations);MD_STAT(runs);MD_STAT(code_tree_node_visits);MD_STAT(equation_inputs);
    MD_STAT(equation_survivors);MD_STAT(linear_fallbacks);MD_STAT(unavailable_path_fallbacks);
    MD_STAT(discriminator_unbound_skips);MD_STAT(key_index_build_probes);MD_STAT(key_index_select_probes);
    MD_STAT(generic_key_policy_scans);MD_STAT(equality_checks);MD_STAT(equality_refutations);
    MD_STAT(equality_observation_reads);MD_STAT(equality_observation_fallbacks);
    MD_STAT(equality_observation_direct_edges);MD_STAT(equality_observation_graph_edges);
    MD_STAT(prefix_observation_build_attempts);MD_STAT(prefix_observation_build_commits);
    MD_STAT(prefix_observation_build_declines);MD_STAT(prefix_observation_runs);
    MD_STAT(prefix_observation_node_visits);MD_STAT(prefix_observation_absorbed_suffixes);
    MD_STAT(prefix_observation_skipped_edges);MD_STAT(prefix_observation_direct_edges);
    MD_STAT(prefix_observation_trie_edges);
#undef MD_STAT
    return true;
}
#undef MD_S
#undef MD_F
#undef MD_P
#undef MD_A
