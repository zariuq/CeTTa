#include "relational_plan_internal.h"

#include "dense_relation.h"
#include "native_query.h"
#include "shared_transition.h"
#include "space_path_index.h"
#include "stats.h"
#include "space_source.h"
#include "u64_index.h"
#include "native/mam/cetta_mam_byte_names.h"

#include <stdlib.h>
#include <string.h>

typedef struct {
    AtomId id;
    uint8_t state;
} RelationalKeyState;

typedef struct {
    AtomId id;
    CettaExprIndex child;
} RelationalKeyFrame;

typedef struct {
    RelationalKeyState *slots;
    size_t capacity;
    size_t used;
    RelationalKeyFrame *stack;
    size_t stack_capacity;
} RelationalKeyCheck;

static size_t relational_key_hash(AtomId id) {
    id ^= id >> 30u;
    id *= UINT64_C(0xbf58476d1ce4e5b9);
    id ^= id >> 27u;
    id *= UINT64_C(0x94d049bb133111eb);
    return (size_t)(id ^ (id >> 31u));
}

static RelationalKeyState *relational_key_state(
    RelationalKeyCheck *check, AtomId id) {
    if (check->used >= check->capacity / 2u) {
        size_t capacity = check->capacity ? check->capacity * 2u : 64u;
        if (capacity < check->capacity)
            return NULL;
        RelationalKeyState *slots = relational_array(capacity, sizeof(*slots));
        if (!slots)
            return NULL;
        for (size_t i = 0u; i < check->capacity; i++) {
            RelationalKeyState old = check->slots[i];
            if (!old.state)
                continue;
            size_t p = relational_key_hash(old.id) & (capacity - 1u);
            while (slots[p].state)
                p = (p + 1u) & (capacity - 1u);
            slots[p] = old;
        }
        free(check->slots);
        check->slots = slots;
        check->capacity = capacity;
    }
    size_t p = relational_key_hash(id) & (check->capacity - 1u);
    while (check->slots[p].state && check->slots[p].id != id)
        p = (p + 1u) & (check->capacity - 1u);
    if (!check->slots[p].state) {
        check->slots[p] = (RelationalKeyState){id, 1u};
        check->used++;
    }
    return &check->slots[p];
}

/* A symbol, an integer, a Boolean or a string is a key by its header. */
static inline bool relational_leaf_key(const CettaTermHdr *header) {
    return header->tag == ATOM_SYMBOL ||
        (header->tag == ATOM_GROUNDED &&
         (header->subtag == GV_INT || header->subtag == GV_BOOL ||
          header->subtag == GV_STRING));
}

/* A memoized, explicit-stack check of the coordinate equality fragment.
 * No term decoding is needed and shared children are inspected once; a
 * leaf is read from its header and needs no memo. States 1/2/3 mean
 * discovered, active and checked; a cycle cannot pass as a tree. */
static bool relational_exact_key(
    RelationalKeyCheck *check, const TermUniverse *universe, AtomId root) {
    size_t depth = 0u;
    AtomId next = root;
    for (;;) {
        const CettaTermHdr *header = tu_hdr(universe, next);
        if (!header)
            return false;
        bool leaf = relational_leaf_key(header);
        RelationalKeyState *state = leaf ? NULL : relational_key_state(check, next);
        if (!leaf && (!state || state->state == 2u))
            return false;
        if (state && state->state != 3u) {
            if (header->tag == ATOM_EXPR && !tu_has_vars(universe, next)) {
                state->state = 2u;
                if (depth == check->stack_capacity) {
                    size_t capacity = check->stack_capacity ? check->stack_capacity * 2u : 32u;
                    if (capacity < check->stack_capacity ||
                        capacity > SIZE_MAX / sizeof(*check->stack))
                        return false;
                    RelationalKeyFrame *stack = realloc(check->stack, capacity * sizeof(*stack));
                    if (!stack)
                        return false;
                    check->stack = stack;
                    check->stack_capacity = capacity;
                }
                check->stack[depth++] = (RelationalKeyFrame){next, 0u};
            } else {
                return false;
            }
        }
        for (;;) {
            if (!depth)
                return true;
            RelationalKeyFrame *frame = &check->stack[depth - 1u];
            if (frame->child < tu_arity(universe, frame->id)) {
                next = tu_child(universe, frame->id, frame->child++);
                break;
            }
            /* A hash-table resize may have moved the parent's state. */
            state = relational_key_state(check, frame->id);
            if (!state)
                return false;
            state->state = 3u;
            depth--;
        }
    }
}

/* A stored tuple is a key when each of its children is.  A factor reads each
 * tuple once, so tuples are not memoized themselves: the memo holds only the
 * atoms tuples share. */
static bool relational_tuple_exact_key(
    RelationalKeyCheck *check, const TermUniverse *universe, AtomId atom_id) {
    const CettaTermHdr *header = tu_hdr(universe, atom_id);
    if (!header || header->tag != ATOM_EXPR || tu_has_vars(universe, atom_id))
        return false;
    CettaExprLen arity = tu_arity(universe, atom_id);
    for (CettaExprIndex c = 0u; c < arity; c++) {
        if (!relational_exact_key(check, universe,
                                  tu_child_from_header(universe, header, c)))
            return false;
    }
    return true;
}

/* Whether ATOM, which holds no variable, is a key. ID is its id, or
 * CETTA_ATOM_ID_NONE when no stored atom has it. */
static bool relational_atom_key(RelationalKeyCheck *check, const TermUniverse *universe,
                                Atom *atom, AtomId *id) {
    *id = term_universe_lookup_atom_id(universe, atom);
    if (*id != CETTA_ATOM_ID_NONE)
        return relational_exact_key(check, universe, *id);
    return term_universe_atom_is_stable(atom) && !atom_has_vars(atom) &&
        (atom->kind == ATOM_SYMBOL ||
         (atom->kind == ATOM_GROUNDED && (atom->ground.gkind == GV_INT ||
          atom->ground.gkind == GV_BOOL || atom->ground.gkind == GV_STRING)));
}

/* Whether a tuple with stored variables may meet PATTERN: no key of it is
 * another one than the pattern has there. */
static bool relational_open_fits(RelationalKeyCheck *check, const TermUniverse *universe,
    const CettaTermHdr *header, const Atom *pattern, const AtomId *constants) {
    for (CettaExprIndex c = 0u; c < pattern->expr.len; c++) {
        AtomId child = tu_child_from_header(universe, header, c);
        if (pattern->expr.elems[c]->kind != ATOM_VAR && child != constants[c] &&
            !tu_has_vars(universe, child) && relational_exact_key(check, universe, child))
            return false;
    }
    return true;
}

/* Whether the tuple gives each variable that other factors have a closed term
 * or a variable. A term with variables inside is no key for them. */
static bool relational_open_keeps_keys(const TermUniverse *universe,
    const CettaTermHdr *header, CettaExprLen length, const size_t *positions,
    const size_t *variables, const bool *shared) {
    for (CettaExprIndex c = 0u; c < length; c++) {
        AtomId child = tu_child_from_header(universe, header, c);
        if (positions[c] != SIZE_MAX && shared[variables[positions[c]]] &&
            tu_kind(universe, child) != ATOM_VAR && tu_has_vars(universe, child))
            return false;
    }
    return true;
}

static bool relational_view_has(const CettaRelationalView *view, VarId id) {
    for (size_t i = 0u; view && i < view->len; i++)
        if (var_id_eq(view->ids[i], id))
            return true;
    return !view;
}

/* Parts a query may have, its own and its parts' together: each is a plan
 * prepared from the space. */
enum { RELATIONAL_OPEN_PARTS = 64u };

typedef struct {
    size_t factor;
    AtomId atom_id;
} RelationalOpenTuple;

typedef struct {
    RelationalOpenTuple *tuples;
    size_t len, cap;
} RelationalOpenTuples;

static bool relational_open_push(RelationalOpenTuples *open, size_t factor,
                                 AtomId atom_id) {
    if (open->len == open->cap) {
        size_t cap = open->cap ? open->cap * 2u : 8u;
        RelationalOpenTuple *tuples = realloc(open->tuples, cap * sizeof(*tuples));
        if (!tuples)
            return false;
        open->tuples = tuples;
        open->cap = cap;
    }
    open->tuples[open->len++] = (RelationalOpenTuple){factor, atom_id};
    return true;
}

static size_t relational_variable(const CettaRelationalPlan *plan, VarId id) {
    for (size_t i = 0u; i < plan->info.variable_count; i++)
        if (var_id_eq(plan->variables[i], id))
            return i;
    return SIZE_MAX;
}

static size_t relational_covering_factor(const CettaRelationalPlan *plan,
    Atom *const *patterns) {
    for (size_t f = 0u; f < plan->info.factor_count; f++) {
        bool covers = true;
        for (size_t v = 0u; covers && v < plan->info.variable_count; v++) {
            bool found = false;
            for (CettaExprIndex c = 0u; c < patterns[f]->expr.len; c++) {
                const Atom *item = patterns[f]->expr.elems[c];
                if (item->kind == ATOM_VAR && var_id_eq(item->var_id, plan->variables[v])) {
                    found = true;
                    break;
                }
            }
            covers = found;
        }
        if (covers)
            return f;
    }
    return SIZE_MAX;
}

/* GYO reduction of the finite query hypergraph. A contained edge and a
 * variable occurring in at most one remaining edge can be removed. Counts
 * and occurrence identities are not changed by this structural analysis. */
static bool relational_query_class(const CettaRelationalPlan *plan,
    Atom *const *patterns, CettaRelationalQueryClass *out, size_t *workspace) {
    size_t factors = plan->info.factor_count, variables = plan->info.variable_count;
    size_t cells = 0u;
    *workspace = 0u;
    if (__builtin_mul_overflow(factors, variables, &cells) ||
        !relational_add_bytes(workspace, cells ? cells : 1u, sizeof(uint8_t)) ||
        !relational_add_bytes(workspace, factors, sizeof(uint8_t)))
        return false;
    uint8_t *edges = relational_array(cells, sizeof(*edges));
    uint8_t *active = relational_array(factors, sizeof(*active));
    if (!edges || !active) {
        free(edges);
        free(active);
        return false;
    }
    for (size_t f = 0u; f < factors; f++) {
        active[f] = 1u;
        for (CettaExprIndex c = 0u; c < patterns[f]->expr.len; c++) {
            Atom *item = patterns[f]->expr.elems[c];
            if (item->kind == ATOM_VAR)
                edges[f * variables + relational_variable(plan, item->var_id)] = 1u;
        }
    }
    bool changed;
    do {
        changed = false;
        for (size_t v = 0u; v < variables; v++) {
            size_t uses = 0u;
            for (size_t f = 0u; f < factors; f++)
                uses += active[f] && edges[f * variables + v];
            if (uses <= 1u) {
                for (size_t f = 0u; f < factors; f++) {
                    if (active[f] && edges[f * variables + v]) {
                        edges[f * variables + v] = 0u;
                        changed = true;
                    }
                }
            }
        }
        for (size_t f = 0u; f < factors; f++) {
            if (!active[f])
                continue;
            bool empty = true;
            for (size_t v = 0u; v < variables; v++)
                empty = empty && !edges[f * variables + v];
            if (empty) {
                active[f] = 0u;
                changed = true;
                continue;
            }
            for (size_t other = 0u; other < factors; other++) {
                if (f == other || !active[other])
                    continue;
                bool contained = true;
                for (size_t v = 0u; v < variables; v++)
                    contained = contained && (!edges[f * variables + v] || edges[other * variables + v]);
                if (contained) {
                    active[f] = 0u;
                    changed = true;
                    break;
                }
            }
        }
    } while (changed);
    *out = CETTA_RELATIONAL_ACYCLIC_QUERY;
    for (size_t f = 0u; f < factors; f++)
        if (active[f])
            *out = CETTA_RELATIONAL_CYCLIC_QUERY;
    free(edges);
    free(active);
    return true;
}

/* Append a tuple; false when a value does not fit a cell, which declines
 * the plan. */
static bool relational_factor_push(RelationalFactor *factor, const uint64_t *tuple) {
    if (factor->length == SIZE_MAX)
        return false;
    if (!factor->width) {
        factor->length++;
        return true;
    }
    for (size_t i = 0u; i < factor->width; i++) {
        if (tuple[i] > UINT32_MAX)
            return false;
    }
    if (factor->length == factor->capacity) {
        size_t capacity = factor->capacity ? factor->capacity * 2u : 16u;
        if (capacity < factor->capacity ||
            factor->width > SIZE_MAX / sizeof(*factor->tuples) ||
            capacity > SIZE_MAX / (factor->width * sizeof(*factor->tuples)))
            return false;
        uint32_t *tuples = realloc(factor->tuples, capacity * factor->width * sizeof(*tuples));
        if (!tuples)
            return false;
        factor->tuples = tuples;
        factor->capacity = capacity;
    }
    uint32_t *cells = factor->tuples + factor->length * factor->width;
    for (size_t i = 0u; i < factor->width; i++)
        cells[i] = (uint32_t)tuple[i];
    factor->length++;
    return true;
}

static int relational_tuple_compare(const uint32_t *left, const uint32_t *right, size_t width) {
    for (size_t i = 0u; i < width; i++) {
        if (left[i] != right[i])
            return left[i] < right[i] ? -1 : 1;
    }
    return 0;
}

/* The width of the tuples the sort compares, set for the sort's duration. */
static _Thread_local size_t g_relational_sort_width;

static int relational_tuple_order(const void *left, const void *right) {
    return relational_tuple_compare(left, right, g_relational_sort_width);
}

/* Equal rows contribute one occurrence each to the range length.
 * No cursor asks which copy came first. Machines.Cursor.FactorPacking
 * proves invariance under projection and permutation within a factor. */
static bool relational_factor_sort(RelationalFactor *factor) {
    if (!factor->width || factor->length < 2u)
        return true;
    size_t saved = g_relational_sort_width;
    g_relational_sort_width = factor->width;
    qsort(factor->tuples, factor->length, factor->width * sizeof(*factor->tuples),
          relational_tuple_order);
    g_relational_sort_width = saved;
    return true;
}

static bool relational_account(CettaRelationalPlan *plan, size_t key_bytes, size_t temporary) {
    size_t bytes = sizeof(*plan);
    size_t factors = plan->info.factor_count;
    if (!relational_add_bytes(&bytes, factors, sizeof(*plan->factors)) ||
        __builtin_add_overflow(bytes, key_bytes, &bytes))
        return false;
    if (plan->variable_offsets &&
        (!relational_add_bytes(&bytes, plan->info.variable_count + 1u, sizeof(*plan->variable_offsets)) ||
         !relational_add_bytes(&bytes, plan->incidence_count, sizeof(*plan->incidences))))
        return false;
    for (size_t i = 0u; i < factors; i++) {
        const RelationalFactor *factor = &plan->factors[i];
        if (!factor->width)
            continue;
        if (!relational_add_bytes(&bytes, factor->capacity, factor->width * sizeof(*factor->tuples)) ||
            !relational_add_bytes(&bytes, factor->width, sizeof(*factor->variables)))
            return false;
    }
    if (plan->scan_positions &&
        (!relational_add_bytes(&bytes, plan->scan_len ? plan->scan_len : 1u,
                               sizeof(*plan->scan_positions) + sizeof(*plan->scan_constants)) ||
         !relational_add_bytes(&bytes, plan->scan_capacity, sizeof(*plan->scan_candidates))))
        return false;
    plan->info.retained_bytes = bytes;
    if (__builtin_add_overflow(bytes, temporary, &bytes))
        return false;
    if (bytes > plan->info.preparation_peak_bytes)
        plan->info.preparation_peak_bytes = bytes;
    return true;
}

/* A parent owns its subplans and, for enumeration, the maps from
 * their assignments back to the original variables. While preparing
 * one child, earlier children are retained and later ones do not yet
 * exist. Count its construction peak before adding its retained bytes. */
static bool relational_account_parts(CettaRelationalPlan *plan, size_t capacity,
                                     size_t temporary) {
    size_t bytes = plan->info.retained_bytes;
    if (!relational_add_bytes(&bytes, capacity, sizeof(*plan->open_parts)) ||
        !relational_add_bytes(&temporary, plan->info.factor_count, sizeof(Atom *) + sizeof(bool)))
        return false;
    for (size_t i = 0; i < plan->open_part_count; ++i) {
        const RelationalOpenPart *part = &plan->open_parts[i];
        if (part->plan) {
            size_t peak;
            if (__builtin_add_overflow(bytes, temporary, &peak) ||
                __builtin_add_overflow(peak, part->plan->info.preparation_peak_bytes, &peak) ||
                __builtin_add_overflow(bytes, part->plan->info.retained_bytes, &bytes))
                return false;
            if (peak > plan->info.preparation_peak_bytes) plan->info.preparation_peak_bytes = peak;
        }
        if (!relational_add_bytes(&bytes, part->source_count, sizeof(*part->images)))
            return false;
        for (size_t s = 0u; s < part->source_count; s++)
            if (!relational_add_bytes(&bytes, part->images[s].len, sizeof(RelationalNode)))
                return false;
    }
    plan->info.retained_bytes = bytes;
    if (__builtin_add_overflow(bytes, temporary, &bytes)) return false;
    if (bytes > plan->info.preparation_peak_bytes) plan->info.preparation_peak_bytes = bytes;
    return true;
}

/* Compile the variable-to-column incidence once. Histogram prefix offsets
 * serve as insertion positions, then shift back to immutable range starts.
 * Factor order matches schema order, preserving stable equal-key iteration. */
static bool relational_compile_incidence(CettaRelationalPlan *plan) {
    size_t variables = plan->info.variable_count;
    if (!variables)
        return true;
    if (variables == SIZE_MAX)
        return false;
    for (size_t f = 0u; f < plan->info.factor_count; f++) {
        if (__builtin_add_overflow(plan->incidence_count,
                plan->factors[f].width, &plan->incidence_count))
            return false;
    }
    plan->variable_offsets = relational_array(variables + 1u, sizeof(*plan->variable_offsets));
    plan->incidences = relational_array(plan->incidence_count, sizeof(*plan->incidences));
    if (!plan->variable_offsets || !plan->incidences)
        return false;
    for (size_t f = 0u; f < plan->info.factor_count; f++) {
        const RelationalFactor *factor = &plan->factors[f];
        for (size_t c = 0u; c < factor->width; c++)
            plan->variable_offsets[factor->variables[c] + 1u]++;
    }
    for (size_t v = 0u; v < variables; v++)
        plan->variable_offsets[v + 1u] += plan->variable_offsets[v];
    for (size_t f = 0u; f < plan->info.factor_count; f++) {
        const RelationalFactor *factor = &plan->factors[f];
        for (size_t c = 0u; c < factor->width; c++) {
            size_t position = plan->variable_offsets[factor->variables[c]]++;
            plan->incidences[position] = (RelationalIncidence){f, c};
        }
    }
    for (size_t v = variables; v > 0u; v--)
        plan->variable_offsets[v] = plan->variable_offsets[v - 1u];
    plan->variable_offsets[0] = 0u;
    return true;
}

bool cetta_relational_plan_valid_for(const CettaRelationalPlan *plan, const Space *space) {
    return plan && space && !space->dep_count &&
        (plan->info.encoding == CETTA_RELATIONAL_PROJECTED_SYMBOL_KEYS
            ? space_reads_source(space) : !space->overlay_base) &&
        (space->match_backend.kind == SPACE_ENGINE_NATIVE ||
         space->match_backend.kind == SPACE_ENGINE_NATIVE_CANDIDATE_EXACT) &&
        space->native.universe && plan->info.space_instance == space->instance_id &&
        plan->info.space_revision == space_revision(space) &&
        plan->info.universe_instance == space->native.universe->instance_id &&
        plan->info.universe_epoch == space->native.universe->storage_epoch;
}

const CettaRelationalPlanInfo *cetta_relational_plan_info(const CettaRelationalPlan *plan) {
    return plan ? &plan->info : NULL;
}

size_t cetta_relational_plan_variable_index(const CettaRelationalPlan *plan, VarId id) {
    return plan ? relational_variable(plan, id) : SIZE_MAX;
}

bool cetta_relational_plan_ground_rows(const CettaRelationalPlan *plan) {
    return plan && plan->enumerates && !plan->tuples_unsorted && !plan->open_part_count;
}

bool cetta_relational_plan_reads_atoms(const CettaRelationalPlan *plan) {
    return plan && plan->tuples_unsorted;
}

size_t cetta_relational_plan_variable_count(const CettaRelationalPlan *plan) {
    return plan ? plan->info.variable_count : 0u;
}

VarId cetta_relational_plan_variable_at(const CettaRelationalPlan *plan,
                                        size_t index) {
    return plan->variables[index];
}

bool cetta_relational_patterns_cyclic(Atom *const *patterns, size_t count,
                                      bool *cyclic) {
    CettaRelationalPlan shape = {0};
    size_t capacity = 0u;
    for (size_t i = 0u; i < count; i++) {
        if (!patterns[i] || patterns[i]->kind != ATOM_EXPR)
            return false;
        capacity += patterns[i]->expr.len;
    }
    shape.variables = relational_array(capacity, sizeof(*shape.variables));
    if (!shape.variables)
        return false;
    shape.info.factor_count = count;
    for (size_t i = 0u; i < count; i++) {
        for (CettaExprIndex c = 0u; c < patterns[i]->expr.len; c++) {
            Atom *item = patterns[i]->expr.elems[c];
            if (item->kind == ATOM_VAR &&
                relational_variable(&shape, item->var_id) == SIZE_MAX)
                shape.variables[shape.info.variable_count++] = item->var_id;
        }
    }
    CettaRelationalQueryClass query_class = CETTA_RELATIONAL_ACYCLIC_QUERY;
    size_t workspace = 0u;
    bool classified = relational_query_class(&shape, patterns, &query_class,
                                             &workspace);
    free(shape.variables);
    if (classified)
        *cyclic = query_class == CETTA_RELATIONAL_CYCLIC_QUERY;
    return classified;
}

bool cetta_relational_plan_retain(const CettaRelationalPlan *plan) {
    if (!plan)
        return false;
    atomic_size_t *references = &((CettaRelationalPlan *)plan)->references;
    size_t previous = atomic_load_explicit(references, memory_order_relaxed);
    while (previous && previous != SIZE_MAX) {
        if (atomic_compare_exchange_weak_explicit(references, &previous,
                previous + 1u, memory_order_relaxed, memory_order_relaxed))
            return true;
    }
    return false;
}

void cetta_relational_plan_free(CettaRelationalPlan *plan) {
    if (!plan)
        return;
    if (atomic_fetch_sub_explicit(&plan->references, 1u, memory_order_acq_rel) != 1u)
        return;
    if (plan->factors) {
        for (size_t i = 0u; i < plan->info.factor_count; i++) {
            free(plan->factors[i].variables);
            free(plan->factors[i].tuples);
        }
    }
    free(plan->factors);
    free(plan->variables);
    free(plan->variable_offsets);
    free(plan->incidences);
    free(plan->scan_positions);
    free(plan->scan_constants);
    free(plan->scan_candidates);
    for (size_t i = 0u; i < plan->open_part_count; i++) {
        cetta_relational_plan_free(plan->open_parts[i].plan);
        for (size_t s = 0u; s < plan->open_parts[i].source_count; s++)
            free(plan->open_parts[i].images[s].nodes);
        free(plan->open_parts[i].images);
    }
    free(plan->open_parts);
    free(plan);
}

static bool relational_open_parts(
    CettaRelationalPlan *plan, Space *space, Arena *scratch, Atom **resolved,
    size_t pattern_count, CettaRelationalAdmission admission,
    const bool *ground_only, size_t *budget, RelationalKeyCheck *keys,
    const RelationalOpenTuples *open, size_t temporary);

/* The tuples a factor reads, in occurrence order.  A pattern headed by a
 * symbol meets only those the space's head index gives for its head and
 * length, where the index serves the tuples read as they stand: none is
 * removed by mark, and they are the space's own, no fact a relation keeps.
 * Any other pattern reads every tuple below `count`. */
typedef struct {
    CettaSpaceHeadCursor cursor;
    bool indexed;
    CettaIndex next, count;
} RelationalTupleSource;

static void relational_tuples_open(Space *space, const Atom *pattern,
                                   CettaIndex count, RelationalTupleSource *source) {
    *source = (RelationalTupleSource){.count = count};
    if (pattern->expr.len && pattern->expr.elems[0]->kind == ATOM_SYMBOL &&
        space->native.marked == 0u && space->native.start == 0u &&
        count == space->native.len)
        source->indexed = space_head_index_open_key(
            space, atom_symbol_current_id(pattern->expr.elems[0]), pattern->expr.len, &source->cursor);
}

static bool relational_tuples_next(RelationalTupleSource *source, CettaIndex *index) {
    if (source->indexed)
        return space_head_index_next(&source->cursor, source->count, NULL, 0u, index);
    if (source->next >= source->count)
        return false;
    *index = source->next++;
    return true;
}

/* Keep the tuple at INDEX as a candidate of a single-pattern enumeration. */
static bool relational_candidate_push(CettaRelationalPlan *plan, CettaIndex index,
                                      CettaCount *capacity) {
    if (plan->scan_candidate_count == *capacity) {
        CettaCount next = *capacity ? *capacity * 2u : 16u;
        if (next < *capacity || next > SIZE_MAX / sizeof(CettaIndex))
            return false;
        CettaIndex *grown = realloc(plan->scan_candidates,
                                    (size_t)next * sizeof(CettaIndex));
        if (!grown)
            return false;
        plan->scan_candidates = grown;
        *capacity = next;
    }
    plan->scan_candidates[plan->scan_candidate_count++] = index;
    return true;
}

/* The plan keeps one cell per variable shared by multiple factors.
 * The file cursor has already tested rigid fields and repeats, including
 * private variables. For a count the surviving values only need stable
 * equality keys within this preparation. */
typedef struct {
    CettaMamByteNames *names;
    CettaRelationalPlan *plan;
    RelationalFactor *factor;
    uint64_t *tuple;
    size_t fields[CETTA_MAM_COLUMN_LIMIT];
} RelationalProjection;

static bool relational_project_row(void *ctx, const CettaSpaceFileField *row) {
    RelationalProjection *p = ctx;
    size_t n = p->factor->width;
    for (size_t i = 0; i < n; ++i) {
        CettaSpaceFileField field = row[p->fields[i]];
        p->tuple[i] = cetta_mam_byte_name(p->names, field.bytes, field.length);
        if (!p->tuple[i]) return false;
    }
    p->plan->info.input_occurrences++;
    p->plan->info.scanned_tuples++;
    return relational_factor_push(p->factor, p->tuple);
}

static bool relational_project_source(CettaRelationalPlan *plan, RelationalFactor *factor,
        Space *space, Atom *pattern, const size_t *positions, uint64_t *tuple,
        CettaMamByteNames *names, CettaIndex *next, size_t *temporary) {
    if (pattern->expr.len > CETTA_MAM_COLUMN_LIMIT) return false;
    if (!factor->width) {
        /* Private repeated columns still restrict the count. */
        uint64_t count;
        CettaIndex examined;
        if (!space_source_count(space, pattern->expr.elems, pattern->expr.len, NULL,
                                &count, &examined) || count > SIZE_MAX)
            return false;
        *next = space->overlay_base_visible_len - space->overlay_removed_base_len;
        factor->length = (size_t)count;
        plan->info.input_occurrences += count;
        plan->info.scanned_tuples += examined;
        return true;
    }
    RelationalProjection projection = {.names = names, .plan = plan,
                                      .factor = factor, .tuple = tuple};
    for (CettaExprIndex c = pattern->expr.len; c > 0u; --c) {
        size_t slot = positions[c - 1u];
        if (slot != SIZE_MAX) projection.fields[slot] = c - 1u;
    }
    uint64_t wanted = 0;
    for (size_t i = 0; i < factor->width; ++i)
        wanted |= UINT64_C(1) << projection.fields[i];
    return space_source_project(space, pattern, wanted, relational_project_row,
                                &projection, next, temporary);
}

/* A symbol introduced by a local edit must join an equal spelling from
 * either format. Other domains on a shared coordinate use the ordinary
 * matcher. Private columns have already been checked on this tuple. */
static bool relational_project_suffix(CettaMamByteNames *names, const TermUniverse *universe,
                                       uint64_t *tuple, size_t columns) {
    for (size_t i = 0; i < columns; ++i) {
        if (tu_kind(universe, tuple[i]) != ATOM_SYMBOL) return false;
        SymbolSpelling text = symbol_spelling(g_symbols, tu_sym(universe, tuple[i]));
        tuple[i] = cetta_mam_byte_name(names, text.bytes, text.len);
        if (!tuple[i]) return false;
    }
    return true;
}

/* Prepare a plan whose factors listed in `ground_only` (NULL for none)
 * read only the tuples without stored variables; `budget` counts the parts
 * the whole query may still have. */
static bool relational_plan_prepare_with(
    Space *space, Arena *scratch, Atom *const *patterns, size_t pattern_count,
    const Bindings *seed, CettaRelationalAdmission admission, const CettaRelationalView *view,
    const bool *ground_only, size_t *budget, CettaRelationalPlan **out) {
    bool mapped = space_reads_source(space);
    if (!space || !scratch || !patterns || !out || !pattern_count ||
        !space->native.universe || space->dep_count ||
        (space->overlay_base && !mapped) ||
        (mapped && (admission == CETTA_RELATIONAL_ADMIT_ENUMERATION || ground_only ||
                    space_has_dependencies(space) || space_is_ordered(space) ||
                    space_reads_type_evidence(space) || space_has_marks(space) ||
                    space_dense_facts(space))) ||
        (space->match_backend.kind != SPACE_ENGINE_NATIVE &&
         space->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT))
        return false;
    ArenaMark mark = arena_mark(scratch);
    CettaRelationalPlan *plan = calloc(1u, sizeof(*plan));
    if (plan) {
        atomic_init(&plan->references, 1u);
        /* A part, which has factors reading only some tuples, keeps its
         * tuples like any plan. */
        plan->enumerates = admission == CETTA_RELATIONAL_ADMIT_ENUMERATION;
        plan->tuples_unsorted = plan->enumerates && pattern_count == 1u && !ground_only;
    }
    Atom **resolved = relational_array(pattern_count, sizeof(*resolved));
    /* The plan variables that more than one pattern has. */
    bool *shared = NULL;
    RelationalKeyCheck keys = {0};
    CettaMamByteNames names = {0};
    RelationalOpenTuples open = {0};
    bool ready = plan && resolved;
    size_t variable_capacity = 0u;
    if (ready) {
        plan->info = (CettaRelationalPlanInfo){
            .space_instance = space->instance_id, .space_revision = space_revision(space),
            .universe_instance = space->native.universe->instance_id,
            .universe_epoch = space->native.universe->storage_epoch,
            .encoding = mapped ? CETTA_RELATIONAL_PROJECTED_SYMBOL_KEYS : CETTA_RELATIONAL_FINITE_EXACT_TERM_KEYS,
            .algorithm = CETTA_RELATIONAL_VARIABLE_INTERSECTION,
            .observation = {{CETTA_OBSERVATION_COMPLETE_BAG, 0u},
                CETTA_OBSERVATION_ALGEBRA_PREFERRED_FALLBACK_COUNT},
            .factor_count = pattern_count,
        };
        plan->factors = relational_array(pattern_count, sizeof(*plan->factors));
        ready = plan->factors != NULL;
    }
    for (size_t i = 0u; ready && i < pattern_count; i++) {
        resolved[i] = bindings_apply_if_vars(seed, scratch, patterns[i]);
        Atom *pattern = resolved[i];
        ready = pattern && pattern->kind == ATOM_EXPR &&
            !atom_structural_may_have_list_carrier(pattern) &&
            !__builtin_add_overflow(variable_capacity, (size_t)pattern->expr.len, &variable_capacity);
    }
    if (ready) {
        plan->variables = relational_array(variable_capacity, sizeof(*plan->variables));
        shared = relational_array(variable_capacity, sizeof(*shared));
        ready = plan->variables && shared;
    }
    for (size_t i = 0u; ready && i < pattern_count; i++) {
        for (CettaExprIndex c = 0u; ready && c < resolved[i]->expr.len; c++) {
            Atom *item = resolved[i]->expr.elems[c];
            if (!item) {
                ready = false;
                break;
            }
            if (item->kind == ATOM_VAR) {
                if (mapped && (item->name_key || var_id_is_none(item->var_id))) {
                    ready = false;
                    break;
                }
                if (relational_variable(plan, item->var_id) == SIZE_MAX)
                    plan->variables[plan->info.variable_count++] = item->var_id;
            } else {
                /* An absent exact rigid key makes this factor empty; its
                 * representation still needs checking independently. */
                AtomId id;
                ready = relational_atom_key(&keys, space->native.universe, item, &id);
            }
        }
    }
    if (ready) {
        size_t temporary = 0u;
        ready = relational_query_class(plan, resolved, &plan->info.query_class, &temporary) &&
            relational_add_bytes(&temporary, pattern_count, sizeof(*resolved)) &&
            relational_add_bytes(&temporary, keys.capacity + keys.capacity / 2u, sizeof(*keys.slots)) &&
            relational_add_bytes(&temporary, keys.stack_capacity + keys.stack_capacity / 2u, sizeof(*keys.stack)) &&
            relational_account(plan, (variable_capacity ? variable_capacity : 1u) * sizeof(*plan->variables), temporary);
    }
    if (ready) {
        /* A complete count cannot observe a factor-private binding. Keep its
         * tuple constraint and multiplicity, but project it out of the common
         * key. In particular, occurrence labels never force a Cartesian
         * enumeration that the count consumer cannot observe.  An
         * enumeration keeps those that its view observes, and all without
         * one or when it matches the tuples again (tuples_unsorted). */
        bool enumeration = admission == CETTA_RELATIONAL_ADMIT_ENUMERATION;
        size_t kept = 0u;
        plan->info.source_variable_count = plan->info.variable_count;
        for (size_t v = 0u; v < plan->info.source_variable_count; v++) {
            VarId id = plan->variables[v];
            size_t factors = 0u;
            for (size_t f = 0u; f < pattern_count; f++) {
                for (CettaExprIndex c = 0u; c < resolved[f]->expr.len; c++) {
                    Atom *item = resolved[f]->expr.elems[c];
                    if (item->kind == ATOM_VAR && var_id_eq(item->var_id, id)) {
                        factors++;
                        break;
                    }
                }
            }
            if (factors > 1u || (enumeration && (plan->tuples_unsorted ||
                                                 relational_view_has(view, id)))) {
                shared[kept] = factors > 1u;
                plan->variables[kept++] = id;
            }
        }
        plan->info.variable_count = kept;
        plan->info.covering_factor = relational_covering_factor(plan, resolved);
        ready = enumeration ||
            admission == CETTA_RELATIONAL_ADMIT_FULL_QUERY ||
            (admission == CETTA_RELATIONAL_ADMIT_CYCLIC_QUERY &&
             plan->info.query_class == CETTA_RELATIONAL_CYCLIC_QUERY) ||
            (admission == CETTA_RELATIONAL_ADMIT_FACTORIZED_COUNT &&
             (plan->info.query_class == CETTA_RELATIONAL_CYCLIC_QUERY ||
              plan->info.covering_factor != SIZE_MAX));
    }
    /* Past the tuples are the facts relations keep, read by position only by
     * giving the relations back to the tuples: patterns none of which may meet
     * such a fact read the tuples alone. */
    CettaCount tuple_count = space_dense_patterns_miss(space, resolved, pattern_count)
        ? space_length64(space) - space_dense_facts(space)
        : space_length64(space);
    for (size_t i = 0u; ready && i < pattern_count; i++) {
        RelationalFactor *factor = &plan->factors[i];
        Atom *pattern = resolved[i];
        size_t columns = 0u;
        for (size_t v = 0u; v < plan->info.variable_count; v++) {
            for (CettaExprIndex c = 0u; c < pattern->expr.len; c++) {
                if (pattern->expr.elems[c]->kind == ATOM_VAR &&
                    var_id_eq(pattern->expr.elems[c]->var_id, plan->variables[v])) {
                    columns++;
                    break;
                }
            }
        }
        factor->width = columns;
        if (columns)
            factor->variables = relational_array(columns, sizeof(*factor->variables));
        AtomId *constants = relational_array((size_t)pattern->expr.len, sizeof(*constants));
        size_t *positions = relational_array((size_t)pattern->expr.len, sizeof(*positions));
        uint64_t *tuple = columns ? relational_array(columns, sizeof(*tuple)) : NULL;
        ready = constants && positions && (!columns || (factor->variables && tuple));
        size_t local = 0u;
        for (CettaExprIndex c = 0u; ready && c < pattern->expr.len; c++)
            positions[c] = SIZE_MAX;
        for (size_t v = 0u; ready && v < plan->info.variable_count; v++) {
            bool found = false;
            for (CettaExprIndex c = 0u; c < pattern->expr.len; c++) {
                if (pattern->expr.elems[c]->kind == ATOM_VAR &&
                    var_id_eq(pattern->expr.elems[c]->var_id, plan->variables[v])) {
                    positions[c] = local;
                    found = true;
                }
            }
            if (found)
                factor->variables[local++] = v;
        }
        for (CettaExprIndex c = 0u; ready && c < pattern->expr.len; c++) {
            constants[c] = pattern->expr.elems[c]->kind == ATOM_VAR ? CETTA_ATOM_ID_NONE :
                term_universe_lookup_atom_id(space->native.universe, pattern->expr.elems[c]);
        }
        const TermUniverse *universe = space->native.universe;
        RelationalTupleSource source = {.count = tuple_count};
        size_t source_bytes = 0u;
        if (mapped) {
            /* The read cut spans the entire preparation. Continue with
             * the first position after the surviving file occurrences. */
            ready = ready && relational_project_source(plan, factor, space, pattern,
                positions, tuple, &names, &source.next, &source_bytes);
        } else {
            relational_tuples_open(space, pattern, tuple_count, &source);
        }
        /* A single-pattern enumeration matches its tuples again when it runs:
         * it keeps those the index gave, which no later tuple joins, since
         * removals wait for the run's end and additions come after. */
        bool keep_candidates = plan->tuples_unsorted && source.indexed;
        CettaCount candidate_capacity = 0u;
        CettaIndex tuple_index;
        while (ready && relational_tuples_next(&source, &tuple_index)) {
            plan->info.scanned_tuples++;
            if (keep_candidates &&
                !relational_candidate_push(plan, tuple_index, &candidate_capacity)) {
                ready = false;
                break;
            }
            AtomId id = space_get_atom_id_at64(space, tuple_index);
            /* The tuple's record header, read once: nothing below changes the
             * universe. */
            const CettaTermHdr *hdr = tu_hdr(universe, id);
            AtomKind kind = hdr ? (AtomKind)hdr->tag : tu_kind(universe, id);
            /* A whole-atom variable can match every expression factor. Its
             * bindings are not a finite ground tuple in this encoding. */
            if (kind == ATOM_VAR) {
                ready = false;
                break;
            }
            /* A tuple stored without a record holds an object compared by
             * identity, which no factor can key: one the pattern could match
             * declines the plan.  Its head and length are read from the tuple
             * itself, since its children have no ids. */
            if (kind == ATOM_EXPR && !hdr) {
                Atom *stored = term_universe_peek_atom(universe, id);
                /* A carrier (cons cells, a list pattern) is not read by its
                 * length or head either: it declines the plan. */
                if (atom_is_carrier(stored)) {
                    ready = false;
                    break;
                }
                if (stored && stored->kind == ATOM_EXPR &&
                    (stored->expr.len != pattern->expr.len ||
                     (pattern->expr.len &&
                      pattern->expr.elems[0]->kind == ATOM_SYMBOL &&
                      stored->expr.elems[0]->kind == ATOM_SYMBOL &&
                      atom_symbol_current_id(stored->expr.elems[0]) !=
                          atom_symbol_current_id(pattern->expr.elems[0]))))
                    continue;
                ready = false;
                break;
            }
            if (kind != ATOM_EXPR)
                continue;
            /* A carrier tuple (cons cells, a list pattern) spells a shape
             * other than its encoding: its length is not the list's.  No
             * factor keys it; it declines the plan. */
            if (tu_hdr_is_carrier(universe, hdr)) {
                ready = false;
                break;
            }
            if ((hdr->aux32 & CETTA_TERM_HDR_DATA_MASK) != pattern->expr.len)
                continue;
            if (pattern->expr.len && pattern->expr.elems[0]->kind == ATOM_SYMBOL) {
                AtomId head = tu_child_from_header(universe, hdr, 0u);
                if (tu_kind(universe, head) == ATOM_SYMBOL &&
                    tu_sym(universe, head) != atom_symbol_current_id(pattern->expr.elems[0]))
                    continue;
            }
            if (!relational_tuple_exact_key(&keys, universe, id)) {
                /* A tuple holding stored variables is joined on its own; any
                 * other tuple the factor cannot key declines the plan. */
                ready = !mapped && !plan->tuples_unsorted && tu_has_vars(universe, id);
                if (ready && !(ground_only && ground_only[i]) &&
                    relational_open_fits(&keys, universe, hdr, pattern, constants))
                    ready = relational_open_keeps_keys(universe, hdr, pattern->expr.len,
                                                       positions, factor->variables, shared) &&
                        relational_open_push(&open, i, id);
                continue;
            }
            for (size_t c = 0u; c < columns; c++)
                tuple[c] = CETTA_ATOM_ID_NONE;
            bool matched = true;
            for (CettaExprIndex c = 0u; matched && c < pattern->expr.len; c++) {
                AtomId value = tu_child_from_header(universe, hdr, c);
                if (pattern->expr.elems[c]->kind == ATOM_VAR) {
                    size_t position = positions[c];
                    if (position == SIZE_MAX) {
                        for (CettaExprIndex previous = 0u; previous < c; previous++) {
                            Atom *item = pattern->expr.elems[previous];
                            if (item->kind == ATOM_VAR &&
                                var_id_eq(item->var_id, pattern->expr.elems[c]->var_id) &&
                                tu_child_from_header(universe, hdr, previous) != value) {
                                matched = false;
                                break;
                            }
                        }
                    } else if (tuple[position] == CETTA_ATOM_ID_NONE)
                        tuple[position] = value;
                    else
                        matched = tuple[position] == value;
                } else {
                    matched = constants[c] == value;
                }
            }
            if (matched) {
                ready = plan->tuples_unsorted ||
                    ((!mapped || relational_project_suffix(&names, universe, tuple, columns)) &&
                     relational_factor_push(factor, tuple));
                plan->info.input_occurrences++;
            }
        }
        if (ready && plan->tuples_unsorted) {
            plan->scan_len = pattern->expr.len;
            plan->scan_tuples = tuple_count;
            if (keep_candidates && !plan->scan_candidates) {
                plan->scan_candidates = relational_array(1u, sizeof(CettaIndex));
                candidate_capacity = 1u;
            }
            plan->scan_capacity = candidate_capacity;
            plan->scan_positions = relational_array((size_t)pattern->expr.len,
                                                    sizeof(*positions));
            plan->scan_constants = relational_array((size_t)pattern->expr.len,
                                                    sizeof(*constants));
            ready = plan->scan_positions && plan->scan_constants &&
                (!keep_candidates || plan->scan_candidates);
            for (CettaExprIndex c = 0u; ready && c < pattern->expr.len; c++) {
                plan->scan_positions[c] = positions[c];
                plan->scan_constants[c] = constants[c];
            }
        }
        size_t temporary = source_bytes;
        ready = ready &&
            relational_add_bytes(&temporary, names.capacity + names.capacity / 2u, sizeof(*names.rows)) &&
            relational_add_bytes(&temporary, names.index.count + names.index.count / 2u, sizeof(*names.index.buckets)) &&
            relational_add_bytes(&temporary, keys.capacity + keys.capacity / 2u, sizeof(*keys.slots)) &&
            relational_add_bytes(&temporary, keys.stack_capacity + keys.stack_capacity / 2u, sizeof(*keys.stack)) &&
            relational_add_bytes(&temporary, pattern_count, sizeof(*resolved)) &&
            relational_add_bytes(&temporary, pattern->expr.len ? (size_t)pattern->expr.len : 1u, sizeof(*constants) + sizeof(*positions)) &&
            relational_add_bytes(&temporary, factor->width, sizeof(*tuple)) &&
            relational_add_bytes(&temporary, factor->length + factor->capacity / 2u, factor->width * sizeof(*factor->tuples)) &&
            relational_add_bytes(&temporary, (size_t)candidate_capacity / 2u, sizeof(CettaIndex)) &&
            relational_add_bytes(&temporary, open.cap + open.cap / 2u, sizeof(*open.tuples));
        if (ready)
            ready = relational_account(plan, (variable_capacity ? variable_capacity : 1u) * sizeof(*plan->variables), temporary) &&
                (plan->tuples_unsorted || relational_factor_sort(factor));
        free(constants);
        free(positions);
        free(tuple);
    }
    cetta_mam_byte_names_free(&names);
    size_t scratch_bytes = 0u;
    if (ready) {
        size_t temporary = 0u;
        ready = relational_compile_incidence(plan) &&
            relational_add_bytes(&temporary, keys.capacity, sizeof(*keys.slots)) &&
            relational_add_bytes(&temporary, keys.stack_capacity, sizeof(*keys.stack)) &&
            relational_add_bytes(&temporary, pattern_count, sizeof(*resolved)) &&
            relational_add_bytes(&temporary, open.cap, sizeof(*open.tuples)) &&
            relational_account(plan, (variable_capacity ? variable_capacity : 1u) * sizeof(*plan->variables), temporary);
        scratch_bytes = temporary;
    }
    if (ready && open.len)
        ready = relational_open_parts(plan, space, scratch, resolved, pattern_count, admission,
                                      ground_only, budget, &keys, &open, scratch_bytes);
    free(open.tuples);
    free(keys.slots);
    free(keys.stack);
    free(resolved);
    free(shared);
    arena_reset(scratch, mark);
    if (!ready || !cetta_relational_plan_valid_for(plan, space)) {
        cetta_relational_plan_free(plan);
        return false;
    }
    *out = plan;
    return true;
}

/* The values in one column of a factor: those of its tuples, those of its open
 * tuples where they are closed, and whether one of these has a variable
 * there. It is read when a part first asks for it. */
typedef struct {
    CettaU64Index closed, open;
    bool read, any;
} RelationalColumn;

/* What an open tuple gives the variables of its factor, and the next tuple
 * that leaves the same query. */
typedef struct {
    Atom **values;
    size_t next;
} RelationalGift;

/* A query that open tuples leave: the factor they are of, and the tuples,
 * for an enumeration all of them and for a count the first one. */
typedef struct {
    size_t factor, first, last;
    uint64_t times;
} RelationalRest;

typedef struct {
    const CettaRelationalPlan *plan;
    TermUniverse *universe;
    Arena *scratch;
    Atom *const *resolved;
    RelationalKeyCheck *keys;
    const RelationalOpenTuples *open;
    RelationalRest *rests;
    size_t rest_count, rest_most;
    RelationalGift *gifts;
    size_t gift_count, gift_room;
    /* The columns of all factors, and where each factor's begin. */
    RelationalColumn *columns;
    size_t *offsets;
    size_t column_count;
    bool *has_open;
} RelationalParts;

static bool relational_parts_open(RelationalParts *parts) {
    const CettaRelationalPlan *plan = parts->plan;
    size_t factors = plan->info.factor_count;
    parts->offsets = relational_array(factors, sizeof(*parts->offsets));
    parts->has_open = relational_array(factors, sizeof(*parts->has_open));
    if (!parts->offsets || !parts->has_open)
        return false;
    for (size_t f = 0u; f < factors; f++) {
        parts->offsets[f] = parts->column_count;
        parts->column_count += plan->factors[f].width;
    }
    parts->columns = relational_array(parts->column_count, sizeof(*parts->columns));
    if (!parts->columns)
        return false;
    for (size_t c = 0u; c < parts->column_count; c++) {
        cetta_u64_index_init(&parts->columns[c].closed);
        cetta_u64_index_init(&parts->columns[c].open);
    }
    for (size_t k = 0u; k < parts->open->len; k++)
        parts->has_open[parts->open->tuples[k].factor] = true;
    return true;
}

static void relational_parts_close(RelationalParts *parts) {
    for (size_t c = 0u; parts->columns && c < parts->column_count; c++) {
        cetta_u64_index_free(&parts->columns[c].closed);
        cetta_u64_index_free(&parts->columns[c].open);
    }
    free(parts->columns);
    free(parts->offsets);
    free(parts->has_open);
}

static size_t relational_parts_bytes(const RelationalParts *parts) {
    size_t bytes = parts->column_count * sizeof(*parts->columns) +
        parts->plan->info.factor_count * (sizeof(*parts->offsets) + sizeof(*parts->has_open));
    for (size_t c = 0u; c < parts->column_count; c++)
        bytes += cetta_u64_index_bytes(&parts->columns[c].closed) +
                 cetta_u64_index_bytes(&parts->columns[c].open);
    return bytes;
}

/* Where PATTERN first has the variable of a column. */
static CettaExprIndex relational_column_place(const CettaRelationalPlan *plan,
    const Atom *pattern, size_t factor, size_t column) {
    VarId id = plan->variables[plan->factors[factor].variables[column]];
    CettaExprIndex c = 0u;
    while (pattern->expr.elems[c]->kind != ATOM_VAR ||
           !var_id_eq(pattern->expr.elems[c]->var_id, id))
        c++;
    return c;
}

static const RelationalColumn *relational_column_read(
    RelationalParts *parts, size_t f, size_t c) {
    RelationalColumn *column = &parts->columns[parts->offsets[f] + c];
    if (column->read)
        return column;
    const RelationalFactor *factor = &parts->plan->factors[f];
    const uint32_t *cell = factor->tuples + c;
    for (size_t t = 0u; t < factor->length; t++, cell += factor->width)
        if ((t == 0u || *cell != cell[-(ptrdiff_t)factor->width]) &&
            cetta_u64_index_insert(&column->closed, *cell, 0u) >
                CETTA_GSLT_U32_INDEX_DUPLICATE_V1)
            return NULL;
    const CettaExprIndex place =
        relational_column_place(parts->plan, parts->resolved[f], f, c);
    for (size_t k = 0u; k < parts->open->len; k++) {
        if (parts->open->tuples[k].factor != f)
            continue;
        AtomId child = tu_child(parts->universe, parts->open->tuples[k].atom_id, place);
        if (tu_has_vars(parts->universe, child))
            column->any = true;
        else if (cetta_u64_index_insert(&column->open, child, 0u) >
                     CETTA_GSLT_U32_INDEX_DUPLICATE_V1)
            return NULL;
    }
    column->read = true;
    return column;
}

/* Whether the query has no solution with an open tuple in factor I. A factor
 * before it takes only tuples without stored variables. */
static bool relational_others_empty(const RelationalParts *parts, size_t i) {
    for (size_t f = 0u; f < parts->plan->info.factor_count; f++)
        if (f != i && !parts->plan->factors[f].length && (f < i || !parts->has_open[f]))
            return true;
    return false;
}

/* Whether VALUES, given to the variables of factor I, leave another factor
 * without a tuple: one of them is in no tuple that the factor may take. Such
 * a part has no solution and needs no plan. False without memory. */
static bool relational_rest_fails(RelationalParts *parts, size_t i,
                                  Atom *const *values, bool *fails) {
    const CettaRelationalPlan *plan = parts->plan;
    const RelationalFactor *own = &plan->factors[i];
    *fails = false;
    for (size_t s = 0u; s < own->width; s++) {
        AtomId id;
        if (atom_has_vars(values[s]) ||
            !relational_atom_key(parts->keys, parts->universe, values[s], &id))
            continue;
        const size_t v = own->variables[s];
        for (size_t k = plan->variable_offsets[v]; k < plan->variable_offsets[v + 1u]; k++) {
            const size_t f = plan->incidences[k].factor;
            uint32_t unused;
            if (f == i)
                continue;
            const RelationalColumn *column =
                relational_column_read(parts, f, plan->incidences[k].column);
            if (!column)
                return false;
            if (id != CETTA_ATOM_ID_NONE &&
                cetta_u64_index_find(&column->closed, id, &unused))
                continue;
            if (f > i && (column->any || (id != CETTA_ATOM_ID_NONE &&
                                          cetta_u64_index_find(&column->open, id, &unused))))
                continue;
            *fails = true;
            return true;
        }
    }
    return true;
}

/* The values that an open tuple gives the variables of its factor, by
 * unification. A variable among them gets the name of the first variable of
 * the pattern that has it, so that tuples which leave the same query give the
 * same values. False when the tuple does not meet the pattern, and with
 * *FAILED without memory. */
static bool relational_open_values(const RelationalParts *parts, size_t i, AtomId atom_id,
    CettaFrameIdentity fresh, Atom **values, bool *failed) {
    const RelationalFactor *own = &parts->plan->factors[i];
    Atom *pattern = parts->resolved[i];
    Atom *stored = term_universe_get_atom(parts->universe, atom_id);
    Atom *tuple = stored ? rename_vars(parts->scratch, stored, fresh) : NULL;
    *failed = !tuple;
    if (!tuple)
        return false;
    Bindings bindings;
    bindings_init(&bindings);
    bool meets = match_atoms(pattern, tuple, &bindings, parts->scratch);
    for (size_t s = 0u; meets && s < own->width; s++) {
        values[s] = bindings_apply(&bindings, parts->scratch,
            pattern->expr.elems[relational_column_place(parts->plan, pattern, i, s)]);
        *failed = *failed || !values[s];
    }
    bindings_free(&bindings);
    if (!meets || *failed)
        return false;
    Bindings names;
    bindings_init(&names);
    bool inside = false;
    for (size_t s = own->width; s-- > 0u;) {
        if (values[s]->kind != ATOM_VAR) {
            inside = inside || atom_has_vars(values[s]);
            continue;
        }
        size_t first = 0u;
        while (values[first]->kind != ATOM_VAR ||
               !var_id_eq(values[first]->var_id, values[s]->var_id))
            first++;
        Atom *name = pattern->expr.elems[relational_column_place(parts->plan, pattern, i, first)];
        if (first == s && !var_id_eq(values[s]->var_id, name->var_id) &&
            !bindings_add_var(&names, values[s], name))
            *failed = true;
        values[s] = name;
    }
    for (size_t s = 0u; inside && !*failed && s < own->width; s++)
        if (values[s]->kind != ATOM_VAR && atom_has_vars(values[s]) &&
            !(values[s] = bindings_apply(&names, parts->scratch, values[s])))
            *failed = true;
    bindings_free(&names);
    return !*failed;
}

/* Whether other factors have the variable of this column. */
static bool relational_column_shared(const CettaRelationalPlan *plan, size_t i, size_t s) {
    const size_t v = plan->factors[i].variables[s];
    return plan->variable_offsets[v + 1u] - plan->variable_offsets[v] > 1u;
}

/* Two tuples of factor I leave the same query when they give the variables
 * that other factors have the same values. */
static bool relational_gifts_alike(const CettaRelationalPlan *plan, size_t i,
                                   Atom *const *left, Atom *const *right) {
    for (size_t s = 0u; s < plan->factors[i].width; s++)
        if (relational_column_shared(plan, i, s) && !atom_eq(left[s], right[s]))
            return false;
    return true;
}

static bool relational_gift_push(RelationalParts *parts, Atom **values, size_t *at) {
    if (parts->gift_count == parts->gift_room) {
        size_t room = parts->gift_room ? parts->gift_room * 2u : 16u;
        RelationalGift *gifts = room <= SIZE_MAX / sizeof(*gifts)
            ? realloc(parts->gifts, room * sizeof(*gifts)) : NULL;
        if (!gifts)
            return false;
        parts->gifts = gifts;
        parts->gift_room = room;
    }
    *at = parts->gift_count++;
    parts->gifts[*at] = (RelationalGift){values, SIZE_MAX};
    return true;
}

/* Collect the queries that the open tuples leave, without those that have no
 * solution. False when there are too many, without memory, or when a variable
 * that other factors have got a term with variables inside. */
static bool relational_rests_collect(RelationalParts *parts, bool enumeration,
                                     CettaFrameIdentity fresh) {
    const RelationalOpenTuples *open = parts->open;
    RelationalRest *rests = parts->rests;
    size_t first = 0u;
    bool empty = false;
    for (size_t k = 0u; k < open->len; k++) {
        const size_t i = open->tuples[k].factor;
        if (k == 0u || open->tuples[k - 1u].factor != i) {
            first = parts->rest_count;
            empty = relational_others_empty(parts, i);
        }
        if (empty)
            continue;
        const size_t width = parts->plan->factors[i].width;
        ArenaMark mark = arena_mark(parts->scratch);
        Atom **values = arena_alloc(parts->scratch, (width ? width : 1u) * sizeof(*values));
        bool failed = !values, fails = true;
        if (values && relational_open_values(parts, i, open->tuples[k].atom_id, fresh,
                                             values, &failed) &&
            !relational_rest_fails(parts, i, values, &fails))
            failed = true;
        if (failed)
            return false;
        size_t same = first, at = 0u;
        while (!fails && same < parts->rest_count &&
               !relational_gifts_alike(parts->plan, i, values,
                                       parts->gifts[rests[same].first].values))
            same++;
        if (fails || (!enumeration && same < parts->rest_count)) {
            if (!fails)
                rests[same].times++;
            arena_reset(parts->scratch, mark);
            continue;
        }
        if (same < parts->rest_count) {
            if (!relational_gift_push(parts, values, &at))
                return false;
            parts->gifts[rests[same].last].next = at;
            rests[same].last = at;
            rests[same].times++;
            continue;
        }
        for (size_t s = 0u; s < width; s++)
            if (values[s]->kind != ATOM_VAR && atom_has_vars(values[s]) &&
                relational_column_shared(parts->plan, i, s))
                return false;
        if (parts->rest_count == parts->rest_most || !relational_gift_push(parts, values, &at))
            return false;
        rests[parts->rest_count++] = (RelationalRest){i, at, at, 1u};
    }
    return true;
}

/* What a tuple of factor I gives a variable, which is itself when the factor
 * does not have it. */
static Atom *relational_gift_value(const CettaRelationalPlan *plan, size_t i,
                                   Atom *const *values, Atom *variable) {
    const RelationalFactor *own = &plan->factors[i];
    for (size_t s = 0u; s < own->width; s++)
        if (var_id_eq(plan->variables[own->variables[s]], variable->var_id))
            return values[s];
    return variable;
}

/* PATTERN with what a tuple of factor I gives its variables. */
static Atom *relational_rest_pattern(const CettaRelationalPlan *plan, size_t i,
                                     Atom *const *values, Arena *a, Atom *pattern) {
    Atom **elements = NULL;
    for (CettaExprIndex c = 0u; c < pattern->expr.len; c++) {
        Atom *element = pattern->expr.elems[c];
        Atom *value = element->kind == ATOM_VAR
            ? relational_gift_value(plan, i, values, element) : element;
        if (value == element)
            continue;
        if (!elements) {
            elements = arena_alloc(a, pattern->expr.len * sizeof(*elements));
            if (!elements)
                return NULL;
            memcpy(elements, pattern->expr.elems, pattern->expr.len * sizeof(*elements));
        }
        elements[c] = value;
    }
    return elements ? atom_expr(a, elements, pattern->expr.len) : pattern;
}

/* The atom of plan variable `id` as a pattern holds it. */
static Atom *relational_variable_atom(Atom *const *resolved, size_t pattern_count,
                                      VarId id) {
    for (size_t i = 0u; i < pattern_count; i++) {
        for (CettaExprIndex c = 0u; c < resolved[i]->expr.len; c++) {
            Atom *item = resolved[i]->expr.elems[c];
            if (item->kind == ATOM_VAR && var_id_eq(item->var_id, id))
                return item;
        }
    }
    return NULL;
}

/* ATOM, which holds variables of the part's plan, node by node. The walk has a
 * stack of its own, since a term can be deeper than the C stack. */
static bool relational_part_term(const TermUniverse *universe, Atom *atom,
    const CettaRelationalPlan *plan, RelationalSource *term, size_t *room) {
    enum { MOST = 4096u };
    typedef struct { Atom *atom; CettaExprIndex next; } Open;
    Open *open = relational_array(MOST, sizeof(*open));
    term->nodes = relational_array(MOST, sizeof(*term->nodes));
    bool ready = open && term->nodes;
    size_t depth = 0u, top = 0u;
    for (Atom *at = atom; ready;) {
        RelationalNode node = {CETTA_ATOM_ID_NONE, SIZE_MAX, 0u};
        if (at->kind == ATOM_VAR) {
            node.source = cetta_relational_plan_variable_index(plan, at->var_id);
            ready = node.source != SIZE_MAX;
        } else if (!atom_has_vars(at)) {
            node.id = term_universe_lookup_atom_id(universe, at);
            ready = node.id != CETTA_ATOM_ID_NONE;
        } else {
            ready = at->kind == ATOM_EXPR && !atom_is_carrier(at) && depth < MOST;
            if (ready) {
                open[depth++] = (Open){at, 1u};
                at = at->expr.elems[0];
                continue;
            }
        }
        for (;;) {
            if (!ready || !(ready = term->len < MOST))
                break;
            term->nodes[term->len++] = node;
            top += 1u - node.len;
            if (top > *room)
                *room = top;
            if (!depth || open[depth - 1u].next < open[depth - 1u].atom->expr.len)
                break;
            node = (RelationalNode){CETTA_ATOM_ID_NONE, SIZE_MAX,
                                    open[--depth].atom->expr.len};
        }
        if (!ready || !depth)
            break;
        at = open[depth - 1u].atom->expr.elems[open[depth - 1u].next++];
    }
    free(open);
    return ready;
}

/* Where an enumeration finds the value of each variable for each tuple of a
 * part. It needs all of them, so a part that leaves one unbound declines it. */
static bool relational_part_images(const RelationalParts *parts, size_t pattern_count,
                                   const RelationalRest *rest, RelationalOpenPart *part) {
    const CettaRelationalPlan *plan = parts->plan;
    const size_t variables = plan->info.variable_count;
    if (variables && rest->times > SIZE_MAX / variables)
        return false;
    part->images = relational_array((size_t)rest->times * variables, sizeof(*part->images));
    if (!part->images)
        return false;
    part->source_count = (size_t)rest->times * variables;
    RelationalSource *from = part->images;
    for (size_t g = rest->first; g != SIZE_MAX; g = parts->gifts[g].next) {
        for (size_t v = 0u; v < variables; v++, from++) {
            Atom *variable = relational_variable_atom(parts->resolved, pattern_count,
                                                      plan->variables[v]);
            Atom *value = variable ? relational_gift_value(plan, rest->factor,
                                                           parts->gifts[g].values, variable) : NULL;
            if (!value)
                return false;
            *from = (RelationalSource){.source = SIZE_MAX, .id = CETTA_ATOM_ID_NONE};
            bool found;
            if (value->kind == ATOM_VAR) {
                from->source = cetta_relational_plan_variable_index(part->plan, value->var_id);
                found = from->source != SIZE_MAX;
            } else if (atom_has_vars(value)) {
                found = relational_part_term(parts->universe, value, part->plan, from,
                                             &part->term_room);
            } else {
                from->id = term_universe_lookup_atom_id(parts->universe, value);
                found = from->id != CETTA_ATOM_ID_NONE;
            }
            if (!found)
                return false;
        }
    }
    return true;
}

typedef struct {
    VarId *ids;
    size_t len, cap;
} RelationalVariables;

static bool relational_closed_node(const Atom *atom, void *context) {
    (void)context;
    return !atom_has_vars(atom);
}

/* True ends the walk: there is no memory. */
static bool relational_variable_note(const Atom *atom, void *context) {
    RelationalVariables *seen = context;
    if (atom->kind != ATOM_VAR)
        return false;
    for (size_t i = 0u; i < seen->len; i++)
        if (var_id_eq(seen->ids[i], atom->var_id))
            return false;
    if (seen->len == seen->cap) {
        size_t cap = seen->cap ? seen->cap * 2u : 16u;
        VarId *ids = realloc(seen->ids, cap * sizeof(*ids));
        if (!ids)
            return true;
        seen->ids = ids;
        seen->cap = cap;
    }
    seen->ids[seen->len++] = atom->var_id;
    return false;
}

/* The variables that the images of a part's tuples need from its plan. */
static bool relational_rest_view(const RelationalParts *parts, size_t pattern_count,
                                 const RelationalRest *rest, CettaRelationalView *view) {
    const CettaRelationalPlan *plan = parts->plan;
    RelationalVariables seen = {0};
    bool ready = true;
    for (size_t g = rest->first; ready && g != SIZE_MAX; g = parts->gifts[g].next)
        for (size_t v = 0u; ready && v < plan->info.variable_count; v++) {
            Atom *variable = relational_variable_atom(parts->resolved, pattern_count,
                                                      plan->variables[v]);
            Atom *value = variable ? relational_gift_value(plan, rest->factor,
                                                           parts->gifts[g].values, variable) : NULL;
            bool complete = false;
            ready = value && !atom_graph_any_checked(value, relational_variable_note,
                relational_closed_node, &seen, SIZE_MAX, &complete) && complete;
        }
    VarId *kept = ready
        ? arena_alloc(parts->scratch, (seen.len ? seen.len : 1u) * sizeof(*kept)) : NULL;
    if (kept && seen.len)
        memcpy(kept, seen.ids, seen.len * sizeof(*kept));
    free(seen.ids);
    *view = (CettaRelationalView){kept, seen.len};
    return kept != NULL;
}

/* A part for each query that open tuples leave: the other patterns with the
 * values that these tuples give, joined by a plan of their own. */
static bool relational_open_parts(
    CettaRelationalPlan *plan, Space *space, Arena *scratch, Atom **resolved,
    size_t pattern_count, CettaRelationalAdmission admission,
    const bool *ground_only, size_t *budget, RelationalKeyCheck *keys,
    const RelationalOpenTuples *open, size_t temporary) {
    CETTA_FRAME_IDENTITY_SCOPE(frame_identity_scope);
    const bool enumeration = admission == CETTA_RELATIONAL_ADMIT_ENUMERATION;
    const size_t most = open->len < *budget ? open->len : *budget;
    size_t bytes = plan->info.retained_bytes;
    RelationalParts parts = {
        .plan = plan, .universe = space->native.universe, .scratch = scratch,
        .resolved = resolved, .keys = keys, .open = open, .rest_most = most,
        .rests = relational_array(most, sizeof(*parts.rests))};
    bool ready = parts.rests && relational_parts_open(&parts) &&
        relational_rests_collect(&parts, enumeration,
                                 cetta_frame_identity_scope_fresh(&frame_identity_scope)) &&
        relational_add_bytes(&temporary, most ? most : 1u, sizeof(*parts.rests)) &&
        relational_add_bytes(&temporary, parts.gift_room, sizeof(*parts.gifts)) &&
        relational_add_bytes(&bytes, 1u, temporary) &&
        relational_add_bytes(&bytes, 1u, relational_parts_bytes(&parts));
    relational_parts_close(&parts);
    const size_t count = parts.rest_count;
    if (ready && bytes > plan->info.preparation_peak_bytes)
        plan->info.preparation_peak_bytes = bytes;
    /* A part joins fewer patterns, whatever their shape. */
    const CettaRelationalAdmission part_admission = enumeration
        ? admission : CETTA_RELATIONAL_ADMIT_FULL_QUERY;
    Atom **others = ready ? relational_array(pattern_count, sizeof(*others)) : NULL;
    bool *before = ready ? relational_array(pattern_count, sizeof(*before)) : NULL;
    if (ready && count)
        plan->open_parts = relational_array(count, sizeof(*plan->open_parts));
    ready = ready && others && before && (!count || plan->open_parts);
    for (size_t r = 0u; ready && r < count; r++) {
        const RelationalRest *rest = &parts.rests[r];
        const size_t i = rest->factor;
        if (*budget == 0u) {
            ready = false;
            break;
        }
        (*budget)--;
        size_t others_len = 0u;
        for (size_t j = 0u; ready && j < pattern_count; j++) {
            if (j == i)
                continue;
            others[others_len] = relational_rest_pattern(
                plan, i, parts.gifts[rest->first].values, scratch, resolved[j]);
            before[others_len] = j < i || (ground_only && ground_only[j]);
            ready = others[others_len++] != NULL;
        }
        RelationalOpenPart *part = &plan->open_parts[plan->open_part_count];
        *part = (RelationalOpenPart){.times = rest->times};
        CettaRelationalView needs = {0};
        ready = ready &&
            (!enumeration || relational_rest_view(&parts, pattern_count, rest, &needs));
        if (ready && others_len)
            ready = relational_plan_prepare_with(
                space, scratch, others, others_len, NULL, part_admission, &needs,
                before, budget, &part->plan);
        if (ready)
            plan->open_part_count++;
        if (ready && enumeration)
            ready = relational_part_images(&parts, pattern_count, rest, part);
    }
    free(others);
    free(before);
    free(parts.rests);
    free(parts.gifts);
    return ready && relational_account_parts(plan, count, temporary);
}

/* How many tuples a plan of these patterns reads. */
static uint64_t relational_tuples_read(Space *space, Atom *const *patterns,
                                       size_t pattern_count) {
    uint64_t total = 0u;
    for (size_t i = 0u; i < pattern_count; i++) {
        RelationalTupleSource source = {.count = space_length64(space)};
        if (patterns[i]->kind == ATOM_EXPR)
            relational_tuples_open(space, patterns[i], source.count, &source);
        total += source.indexed ? space_head_index_left(&source.cursor) : source.count;
    }
    return total;
}

bool cetta_relational_plan_prepare(
    Space *space, Arena *scratch, Atom *const *patterns, size_t pattern_count,
    const Bindings *seed, CettaRelationalAdmission admission, CettaRelationalPlan **out) {
    CETTA_SCOPED_SPACE_MATCHES_EACH(shared_read, space, patterns, pattern_count);
    size_t budget = RELATIONAL_OPEN_PARTS;
    return relational_plan_prepare_with(space, scratch, patterns, pattern_count,
                                        seed, admission, NULL, NULL, &budget, out);
}

bool cetta_relational_plan_prepare_view(
    Space *space, Arena *scratch, Atom *const *patterns, size_t pattern_count,
    const CettaRelationalView *view, CettaRelationalPlan **out) {
    CETTA_SCOPED_SPACE_OBSERVE(shared_read, space);
    size_t budget = RELATIONAL_OPEN_PARTS;
    return relational_plan_prepare_with(space, scratch, patterns, pattern_count, NULL,
                                        CETTA_RELATIONAL_ADMIT_ENUMERATION, view, NULL,
                                        &budget, out);
}

/* A conjunction over dense binary relations counts by popcounts. */
static bool relational_dense_count(Space *space, Arena *scratch,
    Atom *const *patterns, size_t pattern_count, uint64_t *count_out) {
    enum { PATTERNS = 32u, VARIABLES = 64u };
    if (pattern_count < 2u || pattern_count > PATTERNS)
        return false;
    CettaDenseQuery *query = NULL;
    if (!cetta_dense_query_prepare(space, scratch, patterns, pattern_count,
                                   &query))
        return false;
    bool kept[VARIABLES] = {false};
    CettaDenseWork work = {0};
    uint64_t count = 0u;
    bool counted = cetta_dense_query_run(query, kept, NULL, NULL, &count,
                                         &work);
    cetta_dense_query_free(query);
    if (!counted)
        return false;
    *count_out = count;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_DENSE_RELATION_ADMISSION);
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_DENSE_RELATION_WORD,
                            work.words);
    return true;
}

bool space_native_relational_count(Space *space, Arena *scratch,
    Atom *const *patterns, size_t pattern_count, const Bindings *seed, uint64_t *count_out) {
    if (!count_out)
        return false;
    bool mapped = space_reads_source(space);
    /* What the seed binds can be what selects. */
    if (seed) {
        Atom **bound = arena_alloc(scratch, (pattern_count ? pattern_count : 1u) * sizeof(*bound));
        for (size_t p = 0u; bound && p < pattern_count; p++)
            if (!(bound[p] = bindings_apply_if_vars(seed, scratch, patterns[p])))
                return false;
        if (!bound)
            return false;
        patterns = bound;
    }
    /* A relation kept as bits is counted by the native query's loops. */
    if (!mapped && space_dense_meets_patterns(space, patterns, pattern_count))
        return cetta_native_query_count(space, scratch, patterns,
                                        pattern_count, NULL, 0u, count_out);
    if (!mapped && space_native_flat_chain_count(space, scratch, patterns, pattern_count, NULL, count_out))
        return true;
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *reference = getenv("CETTA_RELATIONAL_COUNT_REFERENCE");
        enabled = !reference || !*reference || strcmp(reference, "0") == 0 ||
            strcmp(reference, "false") == 0 || strcmp(reference, "off") == 0;
    }
    if (!enabled)
        return false;
    /* Where an atom selects, the loops over the indexes go first. If they have
     * read as many tuples as a plan reads in any case, the plan has its turn. */
    if (!mapped && cetta_native_query_selective(patterns, pattern_count) &&
        cetta_native_query_count(space, scratch, patterns, pattern_count, NULL,
                                 relational_tuples_read(space, patterns, pattern_count) + 1u,
                                 count_out))
        return true;
    if (!mapped && relational_dense_count(space, scratch, patterns, pattern_count, count_out))
        return true;
    CettaRelationalPlan *plan = NULL;
    /* Tuples the plan cannot key, such as tuples holding variables inside a
     * column, may still meet the native path's index loops. */
    if (!cetta_relational_plan_prepare(space, scratch, patterns, pattern_count, NULL,
            mapped ? CETTA_RELATIONAL_ADMIT_FULL_QUERY : CETTA_RELATIONAL_ADMIT_FACTORIZED_COUNT, &plan))
        return !mapped && cetta_native_query_count(space, scratch, patterns,
                                        pattern_count, NULL, 0u, count_out);
    CettaRelationalWork work;
    bool counted = cetta_relational_plan_count(plan, space, count_out, &work);
    if (counted) {
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_RELATIONAL_COUNT_ADMISSION);
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_RELATIONAL_PREPARE_TUPLES, plan->info.scanned_tuples);
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_RELATIONAL_KEY_SEEKS, work.key_seeks);
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_RELATIONAL_PREFIXES, work.candidate_prefixes);
    }
    cetta_relational_plan_free(plan);
    return counted;
}
