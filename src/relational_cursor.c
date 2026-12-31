#include "relational_cursor.h"
#include "relational_plan_internal.h"
#include "shared_transition.h"

#include <string.h>

typedef struct {
    size_t begin;
    size_t end;
} RelationalRange;

typedef struct {
    size_t factor;
    size_t column;
    size_t position;
    /* Parent range, retained even while this iterator advances. */
    RelationalRange before;
} RelationalIterator;

typedef struct {
    size_t count;
    size_t current;
} RelationalLevel;

typedef enum {
    RELATIONAL_CURSOR_START = 0,
    RELATIONAL_CURSOR_INTERSECT,
    RELATIONAL_CURSOR_NARROW,
    RELATIONAL_CURSOR_LEAF,
    RELATIONAL_CURSOR_ADVANCE,
    RELATIONAL_CURSOR_BACKTRACK,
} RelationalCursorPhase;

struct CettaRelationalCountCursor {
    const CettaRelationalPlan *plan;
    RelationalRange *ranges;
    RelationalIterator *iters;
    RelationalLevel *levels;
    size_t range_cells;
    size_t iterator_cells;
    size_t exclusive_bytes;
    size_t depth;
    size_t narrow_index;
    uint64_t maximum;
    uint64_t key;
    uint64_t total;
    CettaRelationalWork work;
    RelationalCursorPhase phase;
    CettaRelationalCountStatus status;
    /* An enumeration hands each leaf to `visit`, with the key each level
     * chose in `values`; a count has neither. */
    CettaRelationalVisit visit;
    void *visit_context;
    AtomId *values;
    _Alignas(max_align_t) unsigned char state[];
};

_Static_assert(sizeof(RelationalRange) % _Alignof(RelationalIterator) == 0u,
    "range payload must align iterators");
_Static_assert(sizeof(RelationalIterator) % _Alignof(RelationalLevel) == 0u,
    "iterator payload must align levels");

static void relational_cursor_locate_state(CettaRelationalCountCursor *cursor) {
    cursor->ranges = (RelationalRange *)cursor->state;
    cursor->iters = (RelationalIterator *)(cursor->ranges + cursor->range_cells);
    cursor->levels = (RelationalLevel *)(cursor->iters + cursor->iterator_cells);
}

void cetta_relational_count_cursor_free(CettaRelationalCountCursor *cursor) {
    if (!cursor)
        return;
    cetta_relational_plan_free((CettaRelationalPlan *)cursor->plan);
    free(cursor);
}

static CettaRelationalCountCursor *relational_cursor_allocate(
    const CettaRelationalPlan *plan) {
    size_t factors = plan->info.factor_count, variables = plan->info.variable_count;
    /* One current range per factor and one saved range per incidence.
     * Depths share untouched ranges rather than copying a factor matrix. */
    size_t range_cells = factors;
    size_t bytes = sizeof(CettaRelationalCountCursor), peak = 0u;
    size_t iterator_cells = plan->incidence_count ? plan->incidence_count : 1u;
    if (!relational_add_bytes(&bytes, range_cells, sizeof(RelationalRange)) ||
        !relational_add_bytes(&bytes, iterator_cells, sizeof(RelationalIterator)) ||
        !relational_add_bytes(&bytes, variables ? variables : 1u, sizeof(RelationalLevel)) ||
        __builtin_add_overflow(plan->info.retained_bytes, bytes, &peak))
        return NULL;
    CettaRelationalCountCursor *cursor = calloc(1u, bytes);
    if (!cursor || !cetta_relational_plan_retain(plan)) {
        free(cursor);
        return NULL;
    }
    cursor->range_cells = range_cells;
    cursor->iterator_cells = iterator_cells;
    cursor->exclusive_bytes = bytes;
    cursor->work.peak_bytes = peak;
    cursor->plan = plan;
    relational_cursor_locate_state(cursor);
    return cursor;
}

static CettaRelationalCountCursor *relational_cursor_initialize(
    const CettaRelationalPlan *plan) {
    CettaRelationalCountCursor *cursor = relational_cursor_allocate(plan);
    if (!cursor)
        return NULL;
    for (size_t f = 0u; f < plan->info.factor_count; f++) {
        cursor->ranges[f] = (RelationalRange){0u, plan->factors[f].length};
        if (!plan->factors[f].length)
            cursor->status = CETTA_RELATIONAL_COUNT_COMPLETE;
    }
    cursor->phase = plan->info.variable_count ? RELATIONAL_CURSOR_START : RELATIONAL_CURSOR_LEAF;
    return cursor;
}

bool cetta_relational_count_cursor_open(const CettaRelationalPlan *plan,
    const Space *space, CettaRelationalCountCursor **out) {
    CETTA_SCOPED_SPACE_OBSERVE(shared_read, space);
    if (!out || !cetta_relational_plan_valid_for(plan, space) ||
        plan->tuples_unsorted || plan->open_part_count)
        return false;
    CettaRelationalCountCursor *cursor = relational_cursor_initialize(plan);
    if (!cursor)
        return false;
    if (!cetta_relational_plan_valid_for(plan, space)) {
        cetta_relational_count_cursor_free(cursor);
        return false;
    }
    *out = cursor;
    return true;
}

bool cetta_relational_count_cursor_clone(const CettaRelationalCountCursor *source,
    const Space *space, CettaRelationalCountCursor **out) {
    CETTA_SCOPED_SPACE_OBSERVE(shared_read, space);
    if (!source || !out || source->status == CETTA_RELATIONAL_COUNT_INVALIDATED ||
        !cetta_relational_plan_valid_for(source->plan, space))
        return false;
    CettaRelationalCountCursor *copy = relational_cursor_allocate(source->plan);
    if (!copy)
        return false;
    memcpy(copy, source, source->exclusive_bytes);
    relational_cursor_locate_state(copy);
    if (!cetta_relational_plan_valid_for(copy->plan, space)) {
        cetta_relational_count_cursor_free(copy);
        return false;
    }
    *out = copy;
    return true;
}

static uint64_t relational_iterator_key(const CettaRelationalPlan *plan, const RelationalIterator *it) {
    const RelationalFactor *factor = &plan->factors[it->factor];
    return factor->tuples[it->position * factor->width + it->column];
}

static size_t relational_bound(const RelationalFactor *factor, size_t column,
    size_t begin, size_t end, uint64_t key, bool upper, CettaRelationalWork *work) {
    work->key_seeks++;
    while (begin < end) {
        work->key_comparisons++;
        size_t middle = begin + (end - begin) / 2u;
        uint64_t value = factor->tuples[middle * factor->width + column];
        if (value < key || (upper && value == key))
            begin = middle + 1u;
        else
            end = middle;
    }
    return begin;
}

static inline bool relational_level_start(const CettaRelationalPlan *plan, size_t variable,
    const RelationalRange *ranges, RelationalIterator *iters, RelationalLevel *level) {
    level->count = 0u;
    level->current = 0u;
    for (size_t slot = plan->variable_offsets[variable];
         slot < plan->variable_offsets[variable + 1u]; slot++) {
        RelationalIncidence incidence = plan->incidences[slot];
        if (ranges[incidence.factor].begin == ranges[incidence.factor].end)
            return false;
        RelationalIterator it = {incidence.factor, incidence.column,
            ranges[incidence.factor].begin, ranges[incidence.factor]};
        size_t p = level->count++;
        while (p && relational_iterator_key(plan, &iters[p - 1u]) >
                      relational_iterator_key(plan, &it)) {
            iters[p] = iters[p - 1u];
            p--;
        }
        iters[p] = it;
    }
    return level->count != 0u;
}

static bool relational_leaf_count(const CettaRelationalPlan *plan,
    const RelationalRange *ranges, uint64_t *total, uint64_t *leaf_weight) {
    uint64_t weight = 1u;
    for (size_t f = 0u; f < plan->info.factor_count; f++) {
        if (__builtin_mul_overflow(weight, (uint64_t)(ranges[f].end - ranges[f].begin), &weight))
            return false;
    }
    uint64_t next = 0u;
    if (__builtin_add_overflow(*total, weight, &next))
        return false;
    *total = next;
    *leaf_weight = weight;
    return true;
}

/* One navigation algorithm serves both bounded resumption and direct drain.
 * Inlining specializes the NULL-budget drain: it keeps the same transitions
 * without checking or recording a suspension allowance in its inner loop. */
static inline __attribute__((always_inline)) void relational_cursor_run(
    CettaRelationalCountCursor *cursor, uint64_t *remaining, uint64_t limit) {
    if (cursor->status != CETTA_RELATIONAL_COUNT_PAUSED)
        return;
    const CettaRelationalPlan *plan = cursor->plan;
    size_t variables = plan->info.variable_count;
    size_t depth = cursor->depth, narrow = cursor->narrow_index;
    uint64_t maximum = cursor->maximum, key = cursor->key;
    uint64_t total = cursor->total;
    CettaRelationalWork work = cursor->work;
    RelationalRange *ranges = cursor->ranges;
    RelationalIterator *iters = cursor->iters;
    RelationalLevel *levels = cursor->levels;
    RelationalLevel local_level = {0};
    RelationalLevel *level = &local_level;
    RelationalIterator *current;

#define RELATIONAL_TICK(next_phase) do {                          \
    if (remaining) {                                             \
        if (!*remaining) {                                      \
            cursor->phase = (next_phase);                        \
            goto stopped;                                       \
        }                                                       \
        --*remaining;                                           \
    }                                                           \
} while (0)
#define RELATIONAL_AT_DEPTH() do {                               \
    local_level = levels[depth];                                 \
    current = iters + (variables ? plan->variable_offsets[depth] : 0u); \
} while (0)

    /* The active level stays local until depth changes or a slice stops.
     * Incidence offsets locate its private iterators in the packed trail. */
    RELATIONAL_AT_DEPTH();
    switch (cursor->phase) {
    case RELATIONAL_CURSOR_START: goto start;
    case RELATIONAL_CURSOR_INTERSECT: goto intersect;
    case RELATIONAL_CURSOR_NARROW: goto narrow_range;
    case RELATIONAL_CURSOR_LEAF: goto leaf;
    case RELATIONAL_CURSOR_ADVANCE: goto advance;
    case RELATIONAL_CURSOR_BACKTRACK: goto backtrack;
    }
start:
    RELATIONAL_TICK(RELATIONAL_CURSOR_START);
    RELATIONAL_AT_DEPTH();
    if (!relational_level_start(plan, depth, ranges, current, level))
        goto backtrack;
    maximum = relational_iterator_key(plan, &current[level->count - 1u]);
intersect:
    RELATIONAL_TICK(RELATIONAL_CURSOR_INTERSECT);
    RelationalIterator *it = &current[level->current];
    uint64_t value = relational_iterator_key(plan, it);
    if (value == maximum) {
        work.candidate_prefixes++;
        key = value;
        narrow = 0u;
        goto narrow_range;
    }
    it->position = relational_bound(&plan->factors[it->factor], it->column,
        it->position, it->before.end, maximum, false, &work);
    if (it->position == it->before.end)
        goto backtrack;
    maximum = relational_iterator_key(plan, it);
    level->current = (level->current + 1u) % level->count;
    goto intersect;
narrow_range:
    RELATIONAL_TICK(RELATIONAL_CURSOR_NARROW);
    it = &current[narrow];
    ranges[it->factor].begin = it->position;
    ranges[it->factor].end = relational_bound(&plan->factors[it->factor], it->column,
        it->position, it->before.end, key, true, &work);
    if (++narrow < level->count)
        goto narrow_range;
    if (cursor->values)
        cursor->values[depth] = key;
    if (depth + 1u < variables) {
        levels[depth] = local_level;
        depth++;
        goto start;
    }
leaf:
    RELATIONAL_TICK(RELATIONAL_CURSOR_LEAF);
    work.leaf_assignments++;
    uint64_t leaf_weight = 0u;
    /* Every surviving range is nonempty. An unrepresentable product
     * or sum therefore exceeds every positive machine-sized limit.
     * Full counting still reports overflow and publishes nothing. */
    uint64_t before = total;
    bool exact = relational_leaf_count(plan, ranges, &total, &leaf_weight);
    if (limit && (!exact || total >= limit)) {
        total = limit;
        leaf_weight = limit - before;
    } else if (!exact) {
        cursor->status = CETTA_RELATIONAL_COUNT_OVERFLOW;
        goto stopped;
    }
    if (cursor->visit &&
        !cursor->visit(cursor->visit_context, cursor->values, leaf_weight)) {
        cursor->status = CETTA_RELATIONAL_COUNT_STOPPED;
        goto stopped;
    }
    if (!variables || (limit && total == limit))
        goto complete;
advance:
    RELATIONAL_TICK(RELATIONAL_CURSOR_ADVANCE);
    it = &current[level->current];
    it->position = ranges[it->factor].end;
    if (it->position == it->before.end)
        goto backtrack;
    maximum = relational_iterator_key(plan, it);
    level->current = (level->current + 1u) % level->count;
    goto intersect;
backtrack:
    RELATIONAL_TICK(RELATIONAL_CURSOR_BACKTRACK);
    /* Descendants have restored their ranges before reaching this level.
     * Restore this level's touched factors; all others still belong to its
     * parent. The next sibling must seek within that original parent view. */
    for (size_t i = 0u; i < level->count; i++)
        ranges[current[i].factor] = current[i].before;
    if (!depth)
        goto complete;
    levels[depth] = local_level;
    depth--;
    RELATIONAL_AT_DEPTH();
    goto advance;
complete:
    cursor->status = CETTA_RELATIONAL_COUNT_COMPLETE;
stopped:
    if (remaining) {
        levels[depth] = local_level;
        cursor->depth = depth;
        cursor->narrow_index = narrow;
        cursor->maximum = maximum;
        cursor->key = key;
    }
    cursor->total = total;
    cursor->work = work;
#undef RELATIONAL_AT_DEPTH
#undef RELATIONAL_TICK
}

CettaRelationalCountStatus cetta_relational_count_cursor_status(
    const CettaRelationalCountCursor *cursor) {
    return cursor ? cursor->status : CETTA_RELATIONAL_COUNT_INVALIDATED;
}

CettaRelationalCountStatus cetta_relational_count_cursor_advance(
    CettaRelationalCountCursor *cursor, const Space *space,
    uint64_t quantum, uint64_t *used) {
    CETTA_SCOPED_SPACE_OBSERVE(shared_read, space);
    uint64_t remaining = quantum;
    if (cursor) {
        if (!cetta_relational_plan_valid_for(cursor->plan, space))
            cursor->status = CETTA_RELATIONAL_COUNT_INVALIDATED;
        relational_cursor_run(cursor, &remaining, 0u);
        if (!cetta_relational_plan_valid_for(cursor->plan, space))
            cursor->status = CETTA_RELATIONAL_COUNT_INVALIDATED;
    }
    if (used)
        *used = quantum - remaining;
    return cetta_relational_count_cursor_status(cursor);
}

static bool relational_cursor_publish(const CettaRelationalCountCursor *cursor,
    uint64_t *count, CettaRelationalWork *work) {
    if (!count || cursor->status != CETTA_RELATIONAL_COUNT_COMPLETE)
        return false;
    *count = cursor->total;
    if (work)
        *work = cursor->work;
    return true;
}

bool cetta_relational_count_cursor_result(const CettaRelationalCountCursor *cursor,
    const Space *space, uint64_t *count, CettaRelationalWork *work) {
    CETTA_SCOPED_SPACE_OBSERVE(shared_read, space);
    return cursor && cetta_relational_plan_valid_for(cursor->plan, space) &&
        relational_cursor_publish(cursor, count, work);
}

bool cetta_relational_count_cursor_storage(const CettaRelationalCountCursor *cursor,
    CettaContinuationStorage *storage) {
    if (!cursor || !storage)
        return false;
    *storage = (CettaContinuationStorage){cursor->plan,
        cursor->plan->info.retained_bytes, cursor->exclusive_bytes};
    return true;
}

typedef struct {
    const RelationalOpenPart *part;
    TermUniverse *universe;
    CettaRelationalVisit visit;
    void *context;
    AtomId *values;
    size_t variables;
    /* How many occurrences the visitor still gets, UINT64_MAX for all. */
    uint64_t left;
    /* Room for the elements of one term. */
    AtomId *room;
} RelationalPartVisit;

/* The value of a source under VALUES, which assigns the part plan's variables. */
static AtomId relational_source_id(TermUniverse *universe, const RelationalSource *from,
                                   const AtomId *values, AtomId *room) {
    if (from->source != SIZE_MAX)
        return values[from->source];
    if (from->id != CETTA_ATOM_ID_NONE)
        return from->id;
    size_t top = 0u;
    for (size_t n = 0u; n < from->len; n++) {
        const RelationalNode *node = &from->nodes[n];
        AtomId id = node->source != SIZE_MAX ? values[node->source] : node->id;
        if (id == CETTA_ATOM_ID_NONE) {
            top -= node->len;
            id = tu_expr_from_ids(universe, room + top, node->len);
            if (id == CETTA_ATOM_ID_NONE)
                return id;
        }
        room[top++] = id;
    }
    return room[0];
}

/* A part's solution as one of the enclosing plan's for each of its tuples. */
static bool relational_part_visit(void *context, const AtomId *values,
                                  uint64_t weight) {
    RelationalPartVisit *run = context;
    const RelationalSource *from = run->part->images;
    for (uint64_t k = 0u; k < run->part->times && run->left; k++) {
        for (size_t v = 0u; v < run->variables; v++, from++) {
            run->values[v] = relational_source_id(run->universe, from, values, run->room);
            if (run->values[v] == CETTA_ATOM_ID_NONE)
                return false;
        }
        const uint64_t shown = weight < run->left ? weight : run->left;
        if (run->left != UINT64_MAX)
            run->left -= shown;
        if (!run->visit(run->context, run->values, shown))
            return false;
    }
    return true;
}

/* A ground range and its wildcard parts form a single observation.
 * The caller sees the total and work only after the last part succeeds.
 * Callback effects are visible as they occur. All nested plans own
 * their tuples, so a visitor extending the space cannot change the
 * tail of a prepared enumeration. */
typedef struct {
    uint64_t count;
    CettaRelationalWork work;
} RelationalResult;

static bool relational_accumulate(RelationalResult *sum, const RelationalResult *part) {
    CettaRelationalWork *a = &sum->work;
    const CettaRelationalWork *b = &part->work;
    if (b->peak_bytes > a->peak_bytes) a->peak_bytes = b->peak_bytes;
    return !__builtin_add_overflow(sum->count, part->count, &sum->count) &&
           !__builtin_add_overflow(a->key_seeks, b->key_seeks, &a->key_seeks) &&
           !__builtin_add_overflow(a->key_comparisons, b->key_comparisons, &a->key_comparisons) &&
           !__builtin_add_overflow(a->candidate_prefixes, b->candidate_prefixes, &a->candidate_prefixes) &&
           !__builtin_add_overflow(a->leaf_assignments, b->leaf_assignments, &a->leaf_assignments);
}

static bool relational_drain(const CettaRelationalPlan *plan, TermUniverse *universe,
    CettaRelationalVisit visit, void *context, size_t held, uint64_t limit, RelationalResult *out) {
    CettaRelationalCountCursor *cursor = relational_cursor_initialize(plan);
    if (!cursor)
        return false;
    size_t variables = plan->info.variable_count;
    AtomId *values = NULL;
    if (visit) {
        values = relational_array(variables, sizeof(*values));
        cursor->values = values;
        cursor->visit = visit;
        cursor->visit_context = context;
    }
    /* The outer plan already includes the storage of its parts.
     * Live visitor buffers survive descent, the parent cursor does not. */
    size_t peak = 0u;
    bool ok = (!visit || (values && relational_add_bytes(&held,
        variables ? variables : 1u, sizeof(*values)))) &&
        !__builtin_add_overflow(held, cursor->exclusive_bytes, &peak);
    if (ok) {
        cursor->work.peak_bytes = peak;
        relational_cursor_run(cursor, NULL, limit);
        ok = relational_cursor_publish(cursor, &out->count, &out->work);
    }
    cetta_relational_count_cursor_free(cursor);

    RelationalPartVisit bridge = {.universe = universe,
        .visit = visit, .context = context, .values = values, .variables = variables};
    for (size_t i = 0u; ok && i < plan->open_part_count; ++i) {
        /* A later wildcard branch cannot lower the observed count.
         * Stop before allocating its cursor, even at UINT64_MAX. */
        if (limit && out->count == limit) break;
        bridge.part = &plan->open_parts[i];
        const uint64_t times = bridge.part->times, wanted = limit ? limit - out->count : 0u;
        RelationalResult next = {.count = 1u};
        size_t room = held;
        bridge.left = wanted ? wanted : UINT64_MAX;
        bridge.room = NULL;
        if (visit && bridge.part->term_room) {
            bridge.room = relational_array(bridge.part->term_room, sizeof(*bridge.room));
            ok = bridge.room &&
                relational_add_bytes(&room, bridge.part->term_room, sizeof(*bridge.room));
        }
        if (ok && bridge.part->plan)
            ok = relational_drain(bridge.part->plan, universe,
                                  visit ? relational_part_visit : NULL, &bridge,
                                  room, wanted ? (wanted - 1u) / times + 1u : 0u, &next);
        else if (ok && visit)
            ok = relational_part_visit(&bridge, NULL, 1u);
        free(bridge.room);
        /* The solutions of one plan count for each tuple that leaves it. */
        if (wanted && next.count > (wanted - 1u) / times)
            next.count = wanted;
        else if (ok)
            ok = !__builtin_mul_overflow(next.count, times, &next.count);
        if (ok) ok = relational_accumulate(out, &next);
    }
    free(values);
    return ok;
}

static void relational_result(const RelationalResult *result, uint64_t *count,
                              CettaRelationalWork *work) {
    *count = result->count;
    if (work) *work = result->work;
}

static bool relational_observe(const CettaRelationalPlan *plan, const Space *space,
    uint64_t limit, CettaRelationalVisit visit, void *context,
    uint64_t *count, CettaRelationalWork *work) {
    CETTA_SCOPED_SPACE_ASKED(shared_read, space);
    if (!count || !cetta_relational_plan_valid_for(plan, space) || plan->tuples_unsorted ||
        (visit && !plan->enumerates))
        return false;
    RelationalResult result;
    if (!relational_drain(plan, space->native.universe, visit, context,
                          plan->info.retained_bytes, limit, &result) ||
        !cetta_relational_plan_valid_for(plan, space))
        return false;
    relational_result(&result, count, work);
    return true;
}

bool cetta_relational_plan_count(const CettaRelationalPlan *plan, const Space *space,
    uint64_t *count, CettaRelationalWork *work) {
    return relational_observe(plan, space, 0u, NULL, NULL, count, work);
}

bool cetta_relational_plan_probe(const CettaRelationalPlan *plan, const Space *space,
    uint64_t limit, CettaRelationalVisit visit, void *context,
    uint64_t *count, CettaRelationalWork *work) {
    return limit && relational_observe(plan, space, limit, visit, context, count, work);
}

bool cetta_relational_plan_enumerate(const CettaRelationalPlan *plan,
    const Space *space, CettaRelationalVisit visit, void *context,
    uint64_t *count, CettaRelationalWork *work) {
    CETTA_SCOPED_SPACE_ASKED(shared_read, space);
    if (!visit || !count || !cetta_relational_plan_valid_for(plan, space) || !plan->enumerates)
        return false;
    if (plan->tuples_unsorted) {
        /* One pattern: each tuple below scan_tuples (each candidate the head
         * index gave, where it did) that matches it is a solution of weight
         * one, matched again in turn. */
        const RelationalFactor *factor = &plan->factors[0];
        const TermUniverse *universe = space->native.universe;
        size_t variables = plan->info.variable_count;
        AtomId *values = relational_array(variables, sizeof(*values));
        bool *assigned = relational_array(variables, sizeof(*assigned));
        size_t peak = plan->info.retained_bytes;
        if (!values || !assigned || !relational_add_bytes(&peak, variables ? variables : 1u,
                sizeof(*values) + sizeof(*assigned))) {
            free(values);
            free(assigned);
            return false;
        }
        bool stopped = false;
        uint64_t total = 0u;
        CettaCount candidates = plan->scan_candidates ? plan->scan_candidate_count
                                                      : plan->scan_tuples;
        for (CettaCount at = 0u; !stopped && at < candidates; at++) {
            CettaIndex tuple_index = plan->scan_candidates ? plan->scan_candidates[at] : at;
            AtomId id = space_get_atom_id_at64(space, tuple_index);
            if (tu_kind(universe, id) != ATOM_EXPR ||
                tu_arity(universe, id) != plan->scan_len)
                continue;
            for (size_t v = 0u; v < variables; v++)
                assigned[v] = false;
            bool matched = true;
            for (CettaExprIndex c = 0u; matched && c < plan->scan_len; c++) {
                AtomId value = tu_child(universe, id, c);
                size_t position = plan->scan_positions[c];
                if (position == SIZE_MAX) {
                    matched = plan->scan_constants[c] == value;
                    continue;
                }
                size_t slot = factor->variables[position];
                if (!assigned[slot]) {
                    values[slot] = value;
                    assigned[slot] = true;
                } else {
                    matched = values[slot] == value;
                }
            }
            if (!matched)
                continue;
            total++;
            stopped = !visit(context, values, 1u);
        }
        free(values);
        free(assigned);
        if (stopped)
            return false;
        *count = total;
        if (work)
            *work = (CettaRelationalWork){.leaf_assignments = total, .peak_bytes = peak};
        return true;
    }
    RelationalResult result;
    if (!relational_drain(plan, space->native.universe, visit, context,
                          plan->info.retained_bytes, 0u, &result))
        return false;
    relational_result(&result, count, work);
    return true;
}

static CettaContinuationStatus relational_count_capture(void *machine, void **payload) {
    CettaRelationalCountEndpoint *endpoint = machine;
    if (!endpoint || !endpoint->cursor || !*endpoint->cursor || !payload)
        return CETTA_CONTINUATION_UNSUPPORTED;
    CettaRelationalCountCursor *cursor = *endpoint->cursor, *copy = NULL;
    CETTA_SCOPED_SPACE_OBSERVE(shared_read, endpoint->space);
    if (cursor->status == CETTA_RELATIONAL_COUNT_INVALIDATED ||
        !cetta_relational_plan_valid_for(cursor->plan, endpoint->space))
        return CETTA_CONTINUATION_INVALIDATED;
    if (!cetta_relational_count_cursor_clone(cursor, endpoint->space, &copy))
        return CETTA_CONTINUATION_CAPACITY;
    *payload = copy;
    return CETTA_CONTINUATION_READY;
}

static CettaContinuationStatus relational_count_restore(void *machine, void **payload) {
    CettaRelationalCountEndpoint *endpoint = machine;
    if (!endpoint || !endpoint->cursor || !payload || !*payload)
        return CETTA_CONTINUATION_UNSUPPORTED;
    CettaRelationalCountCursor *cursor = *payload;
    CETTA_SCOPED_SPACE_OBSERVE(shared_read, endpoint->space);
    if (cursor->status == CETTA_RELATIONAL_COUNT_INVALIDATED ||
        !cetta_relational_plan_valid_for(cursor->plan, endpoint->space))
        return CETTA_CONTINUATION_INVALIDATED;
    cetta_relational_count_cursor_free(*endpoint->cursor);
    *endpoint->cursor = cursor;
    *payload = NULL;
    return CETTA_CONTINUATION_READY;
}

static void relational_count_destroy(void *payload) {
    cetta_relational_count_cursor_free(payload);
}

static bool relational_count_storage(const void *payload, CettaContinuationStorage *storage) {
    return cetta_relational_count_cursor_storage(payload, storage);
}

static const CettaContinuationProvider relational_count_provider = {
    .representation_name = "owned-relational-count-cursor",
    .ownership = {.capture=relational_count_capture, .restore=relational_count_restore,
                  .destroy=relational_count_destroy, .storage=relational_count_storage},
};

CettaContinuationMachine cetta_relational_count_continuation_machine(
    CettaRelationalCountEndpoint *endpoint) {
    return (CettaContinuationMachine){endpoint, &relational_count_provider};
}
