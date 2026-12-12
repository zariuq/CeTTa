#define _POSIX_C_SOURCE 200809L
#include "tcalc_compiled.h"
#include "tcalc_binary.h"
#include "tcalc_pool.h"
#include "tcalc_records.h"

#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    TcOccurrence *items;
    size_t count, capacity;
} Occurrences;

typedef struct {
    uint32_t space;
    TcTerm head, first;
} Key;

typedef struct {
    Key key;
    Occurrences occurrences;
    bool occupied;
} Bucket;

typedef struct {
    uint32_t space;
    TcTerm term;
} Placed;

typedef struct {
    Placed value;
    size_t position, by_head, by_first;
} OccurrenceRecord;

enum { WORK_MATCH_GENERAL, WORK_MATCH_ARGUMENTS, WORK_MATCH_NESTED_ARGUMENTS };

typedef struct {
    Placed *ports, *products;
    TcCheck *checks;
    uint32_t takes, reads, makes, nchecks, locals;
    uint32_t flat_product; /* one-based product index */
    uint32_t continuation; /* residual root for the flat product */
    uint8_t work_match;
    bool build;
} GroundPlan;

typedef struct {
    TcTerm head, first;
    uint32_t rule, fresh;
    TcAsk ask;
    TcTerm first_port;
    const char *name;
    GroundPlan plan;
} Dispatch;

typedef struct {
    TcTerm head, first;
    uint32_t begin, end;
} RuleRange;

typedef struct {
    RuleRange ordinary;
    bool keyed;
} HeadRules;

enum { RESIDUAL_INTERPRET, RESIDUAL_DECLINE };

/* Try an interval in its original order. On decline, follow the next node. */
typedef struct {
    uint32_t begin, end, next;
} Residual;

typedef struct {
    Residual *nodes;
    size_t count, capacity;
    uint32_t *index;
    size_t index_capacity;
    bool failed;
} ResidualBuilder;

enum { TC_COLLECTION_SLACK = 131072, TC_RECENT_EXPRESSIONS = 8192 };

typedef struct {
    TcTerm first, second, third, result;
} RecentExpression;

struct TcCompiled {
    TcTerms *terms;
    TcBinder *binder;
    TcProgram *program;
    uint32_t spaces, work, retained;
    Occurrences *space;
    Bucket *buckets;
    size_t bucket_count, bucket_capacity;
    OccurrenceRecord *records;
    size_t occurrence_count, occurrence_capacity;
    Occurrences free_occurrences;
    Dispatch *dispatch;
    size_t dispatch_count, dispatch_capacity;
    HeadRules *head_rules;
    size_t head_count;
    RuleRange *keyed_rules;
    size_t keyed_capacity;
    Residual *residuals;
    size_t residual_count;
    TcBinaryProduct *products;
    size_t product_count;
    uint64_t product_runs, product_firings;
    bool products_prepared;
    Occurrences takes;
    Placed *makes;
    size_t nmake, make_capacity;
    TcTerm *bindings;
    size_t binding_capacity;
    uint32_t *trail;
    size_t trail_capacity, trail_count;
    Occurrences selection;
    TcTerm *flat_items;
    TcTerm *pending_flat;
    uint32_t flat_length;
    uint32_t pending_flat_length;
    uint32_t flat_residual;
    TcOccurrence flat_occurrence;
    RecentExpression recent[TC_RECENT_EXPRESSIONS];
    size_t saved;
    uint64_t fresh, saved_fresh;
    size_t pinned, collect_at;
    uint64_t epoch;
    const Dispatch *last_rule;
    char *solver_witness;
    size_t solver_witness_bytes;
    bool capture_firings;
    bool sealed, prepared, active, work_observed;
};

static void *grow(void *memory, size_t *capacity, size_t needed, size_t stride) {
    if (needed <= *capacity) return memory;
    size_t next = *capacity ? *capacity : 16;
    while (next < needed && next <= SIZE_MAX / 2) next *= 2;
    if (next < needed || next > SIZE_MAX / stride) return NULL;
    void *p = realloc(memory, next * stride);
    if (p) *capacity = next;
    return p;
}

static bool room(Occurrences *occurrences, size_t count) {
    void *p = grow(occurrences->items, &occurrences->capacity, count, sizeof *occurrences->items);
    if (!p && count) return false;
    occurrences->items = p;
    return true;
}

TcCompiled *tc_compiled_new(uint32_t spaces, uint32_t work, uint32_t retained) {
    if (work >= spaces || retained >= spaces || work == retained) return NULL;
    TcCompiled *s = calloc(1, sizeof *s);
    if (!s) return NULL;
    s->spaces = spaces;
    s->work = work;
    s->retained = retained;
    s->fresh = 1;
    s->space = calloc(spaces, sizeof *s->space);
    s->terms = tc_terms_new();
    if (s->terms) {
        s->terms->measure = getenv("CETTA_TCALC_POOL_STATS") != NULL;
        s->binder = tc_binder_new(s->terms);
        s->program = tc_program_new(s->terms);
    }
    if (s->space && s->terms && s->binder && s->program) return s;
    tc_compiled_free(s);
    return NULL;
}

void tc_compiled_free(TcCompiled *s) {
    if (!s) return;
    if (s->space)
        for (uint32_t i = 0; i < s->spaces; ++i) free(s->space[i].items);
    for (size_t i = 0; i < s->bucket_capacity; ++i) free(s->buckets[i].occurrences.items);
    free(s->space);
    free(s->buckets);
    free(s->records);
    free(s->free_occurrences.items);
    for (size_t i = 0; i < s->dispatch_count; ++i) {
        free(s->dispatch[i].plan.ports);
        free(s->dispatch[i].plan.products);
        free(s->dispatch[i].plan.checks);
    }
    free(s->dispatch);
    free(s->head_rules);
    free(s->keyed_rules);
    free(s->residuals);
    free(s->products);
    free(s->takes.items);
    free(s->makes);
    free(s->bindings);
    free(s->trail);
    free(s->selection.items);
    free(s->flat_items);
    free(s->pending_flat);
    free(s->solver_witness);
    tc_program_free(s->program);
    tc_binder_free(s->binder);
    tc_terms_free(s->terms);
    free(s);
}

TcTerms *tc_compiled_terms(TcCompiled *s) { return s->terms; }

TcTerm tc_compiled_placement(TcCompiled *s, uint32_t space, TcTerm term) {
    if (space >= s->spaces || !term) return 0;
    TcTerm box[] = {tc_integer(s->terms, space), term};
    return box[0] ? tc_expression(s->terms, box, 2) : 0;
}

static uint32_t where(const TcCompiled *s, TcTerm placed) {
    return (uint32_t)s->terms->node[s->terms->item[s->terms->node[placed].start]].value;
}

static TcTerm contents(const TcCompiled *s, TcTerm placed) {
    return s->terms->item[s->terms->node[placed].start + 1];
}

static bool placement_ok(const TcCompiled *s, TcTerm placed) {
    const TcTerms *t = s->terms;
    if (!placed || placed >= t->nodes) return false;
    TcNode node = t->node[placed];
    if (node.kind != TC_EXPRESSION || node.length != 2) return false;
    TcNode space = t->node[t->item[node.start]];
    return space.kind == TC_INTEGER && space.value >= 0 && (uint64_t)space.value < s->spaces;
}

static TcTerm head_of(const TcTerms *terms, TcTerm value) {
    const TcNode node = terms->node[value];
    return node.kind == TC_SYMBOL ? value : node.head;
}

static TcTerm first_of(const TcTerms *terms, TcTerm value) {
    const TcNode node = terms->node[value];
    return node.kind == TC_EXPRESSION && node.length > 1 ? terms->item[node.start + 1] : 0;
}

static uint64_t mix(uint64_t bits) {
    bits ^= bits >> 33;
    bits *= UINT64_C(0xff51afd7ed558ccd);
    return bits ^ (bits >> 33);
}

static Bucket *bucket_at(Bucket *table, size_t capacity, Key key) {
    size_t i = (size_t)mix(((uint64_t)key.head << 32 | key.first) ^ mix(key.space)) & (capacity - 1);
    while (table[i].occupied && (table[i].key.space != key.space ||
           table[i].key.head != key.head || table[i].key.first != key.first))
        i = (i + 1) & (capacity - 1);
    return table + i;
}

static Bucket *bucket(TcCompiled *s, Key key, bool create) {
    if (create && (s->bucket_count + 1) * 2 >= s->bucket_capacity) {
        size_t capacity = s->bucket_capacity ? s->bucket_capacity * 2 : 128;
        Bucket *table = calloc(capacity, sizeof *table);
        if (!table) return NULL;
        for (size_t i = 0; i < s->bucket_capacity; ++i)
            if (s->buckets[i].occupied) *bucket_at(table, capacity, s->buckets[i].key) = s->buckets[i];
        free(s->buckets);
        s->buckets = table;
        s->bucket_capacity = capacity;
    }
    if (!s->bucket_capacity) return NULL;
    Bucket *entry = bucket_at(s->buckets, s->bucket_capacity, key);
    if (!entry->occupied) {
        if (!create) return NULL;
        entry->key = key;
        entry->occupied = true;
        ++s->bucket_count;
    }
    return entry;
}

static Placed unbox(const TcCompiled *s, TcTerm placed) {
    return (Placed){where(s, placed), contents(s, placed)};
}

static Key key_of(const TcCompiled *s, Placed value) {
    return (Key){value.space, head_of(s->terms, value.term), first_of(s->terms, value.term)};
}

static bool put(TcCompiled *s, Placed value) {
    Key key = key_of(s, value);
    if (key.space == s->work && !s->work_observed) key.head = key.first = 0;
    Occurrences *space = s->space + key.space;
    if (!room(space, space->count + 1)) return false;
    if (key.head) {
        Bucket *all = bucket(s, (Key){key.space, key.head, 0}, true);
        if (!all || !room(&all->occurrences, all->occurrences.count + 1)) return false;
    }
    if (key.head && key.first) {
        Bucket *exact = bucket(s, key, true);
        if (!exact || !room(&exact->occurrences, exact->occurrences.count + 1)) return false;
    }
    TcOccurrence id;
    if (s->free_occurrences.count) {
        id = s->free_occurrences.items[--s->free_occurrences.count];
    } else {
        void *records = grow(s->records, &s->occurrence_capacity, s->occurrence_count + 1,
                             sizeof *s->records);
        if (!records || !room(&s->free_occurrences, s->occurrence_count + 1)) {
            if (records) s->records = records;
            return false;
        }
        s->records = records;
        id = ++s->occurrence_count;
    }
    OccurrenceRecord *record = s->records + id - 1;
    *record = (OccurrenceRecord){.value = value, .position = space->count};
    space->items[space->count++] = id;
    if (key.head) {
        Bucket *all = bucket(s, (Key){key.space, key.head, 0}, false);
        record->by_head = all->occurrences.count;
        all->occurrences.items[all->occurrences.count++] = id;
    }
    if (key.head && key.first) {
        Bucket *exact = bucket(s, key, false);
        record->by_first = exact->occurrences.count;
        exact->occurrences.items[exact->occurrences.count++] = id;
    }
    return true;
}

static OccurrenceRecord *drop_index(TcCompiled *s, Occurrences *occurrences, size_t position) {
    TcOccurrence tail = occurrences->items[--occurrences->count];
    occurrences->items[position] = tail;
    return s->records + tail - 1;
}

static void remove_occurrence(TcCompiled *s, TcOccurrence id) {
    OccurrenceRecord *record = s->records + id - 1;
    Key key = key_of(s, record->value);
    if (key.space == s->work && !s->work_observed) key.head = key.first = 0;
    drop_index(s, &s->space[key.space], record->position)->position = record->position;
    if (key.head) {
        Bucket *all = bucket(s, (Key){key.space, key.head, 0}, false);
        drop_index(s, &all->occurrences, record->by_head)->by_head = record->by_head;
    }
    if (key.head && key.first) {
        Bucket *exact = bucket(s, key, false);
        drop_index(s, &exact->occurrences, record->by_first)->by_first = record->by_first;
    }
    record->value.term = 0;
    if (id == s->flat_occurrence) {
        s->flat_occurrence = 0;
        s->flat_length = 0;
        s->flat_residual = RESIDUAL_INTERPRET;
    }
    s->free_occurrences.items[s->free_occurrences.count++] = id;
}

bool tc_compiled_put(TcCompiled *s, uint32_t space, TcTerm term) {
    return space < s->spaces && tc_ground(s->terms, term) && put(s, (Placed){space, term});
}

bool tc_compiled_begin(TcCompiled *s) {
    if (!s->sealed || s->active) return false;
    for (uint32_t i = 0; i < s->spaces; ++i)
        if (i != s->retained && s->space[i].count) return false;
    s->saved = s->space[s->retained].count;
    s->saved_fresh = s->fresh;
    s->active = true;
    return true;
}

void tc_compiled_end(TcCompiled *s, bool accepted) {
    if (!s->active) return;
    for (uint32_t i = 0; i < s->spaces; ++i) {
        Occurrences *space = s->space + i;
        size_t keep = i == s->retained ? (accepted ? space->count : s->saved) : 0;
        while (space->count > keep) remove_occurrence(s, space->items[space->count - 1]);
    }
    if (!accepted) s->fresh = s->saved_fresh;
    const TcTerms *t = s->terms;
    if (t->measure) {
        size_t used = t->live * sizeof *t->node + t->items * sizeof *t->item + t->bytes;
        fprintf(stderr, "(TransformPool live=%zu bytes=%zu env=%zu hits=%" PRIu64
                " misses=%" PRIu64 " probes=%" PRIu64 " max-probe=%" PRIu64
                " parent-hits=%" PRIu64 " parent-inserts=%" PRIu64 " comparisons=%" PRIu64 " collections=%" PRIu64 " copied=%" PRIu64 ")\n",
                t->live, used, s->space[s->retained].count, t->hits, t->misses, t->probes,
                t->max_probe, t->parent_hits, t->parent_inserts, t->comparisons, t->collections, t->copied_bytes);
    }
    s->active = false;
}

size_t tc_compiled_count(const TcCompiled *s, uint32_t space) {
    return space < s->spaces ? s->space[space].count : 0;
}

size_t tc_compiled_rule_count(const TcCompiled *s) {
    return s->dispatch_count;
}

uint64_t tc_compiled_epoch(const TcCompiled *s) { return s->epoch; }

static TcTerm occurrence_term(TcCompiled *s, TcOccurrence id) {
    if (id == s->flat_occurrence) return tc_expression(s->terms, s->flat_items, s->flat_length);
    return s->records[id - 1].value.term;
}

TcTerm tc_compiled_at(TcCompiled *s, uint32_t space, size_t index) {
    if (index >= tc_compiled_count(s, space)) return 0;
    return occurrence_term(s, s->space[space].items[index]);
}

TcTerm tc_compiled_find(TcCompiled *s, uint32_t space, TcTerm head, TcTerm first) {
    Bucket *entry = bucket(s, (Key){space, head, first}, false);
    if (!entry || !entry->occurrences.count) return 0;
    return s->records[entry->occurrences.items[0] - 1].value.term;
}

size_t tc_compiled_count_head(TcCompiled *s, uint32_t space, TcTerm head) {
    Bucket *entry = bucket(s, (Key){space, head, 0}, false);
    return entry ? entry->occurrences.count : 0;
}

TcTerm tc_compiled_at_head(TcCompiled *s, uint32_t space, TcTerm head, size_t index) {
    Bucket *entry = bucket(s, (Key){space, head, 0}, false);
    if (!entry || index >= entry->occurrences.count) return 0;
    return s->records[entry->occurrences.items[index] - 1].value.term;
}

static bool template_slots(const TcTerms *t, TcTerm term, TcTerm *slots, bool record) {
    if (tc_ground(t, term)) return true;
    if (tc_kind(t, term) == TC_LOCAL) {
        size_t slot = (size_t)tc_value(t, term);
        if (record) slots[slot] = 1;
        return slots[slot] != 0;
    }
    if (tc_kind(t, term) != TC_EXPRESSION) return false;
    for (uint32_t i = 0; i < tc_length(t, term); ++i)
        if (!template_slots(t, tc_item(t, term, i), slots, record)) return false;
    return true;
}

static bool has_builder(const TcTerms *t, TcTerm term) {
    if (tc_kind(t, term) != TC_EXPRESSION) return false;
    TcBinderTag tag = tc_binder_tag(t, term);
    if (tag == TC_BINDER_BUILD_APPLY || tag == TC_BINDER_BUILD_FRESH) return true;
    for (uint32_t i = 0; i < tc_length(t, term); ++i)
        if (has_builder(t, tc_item(t, term, i))) return true;
    return false;
}

static bool ordered_locals(const TcTerms *t, TcNode pattern, uint32_t begin, uint32_t *slot) {
    for (uint32_t i = begin; i < pattern.length; ++i) {
        const TcNode argument = t->node[t->item[pattern.start + i]];
        if (argument.kind != TC_LOCAL || argument.value != *slot) return false;
        ++*slot;
    }
    return true;
}

static uint8_t compile_work_match(const TcTerms *t, TcTerm term, uint32_t locals) {
    const TcNode pattern = t->node[term];
    if (!pattern.head) return WORK_MATCH_GENERAL;
    if (pattern.length > 1) {
        const TcNode first = t->node[t->item[pattern.start + 1]];
        if (first.head) {
            uint32_t slot = 0;
            if (ordered_locals(t, first, 1, &slot) && ordered_locals(t, pattern, 2, &slot) &&
                slot == locals)
                return WORK_MATCH_NESTED_ARGUMENTS;
            return WORK_MATCH_GENERAL;
        }
    }
    uint32_t slot = 0;
    return ordered_locals(t, pattern, 1, &slot) && slot == locals ?
        WORK_MATCH_ARGUMENTS : WORK_MATCH_GENERAL;
}

static bool compile_ground(TcCompiled *s, const TcRule *rule, GroundPlan *plan) {
    if (rule->tells) return true;
    size_t ports = (size_t)rule->takes + rule->reads;
    size_t slots = (size_t)rule->locals + 1;
    void *bindings = grow(s->bindings, &s->binding_capacity, slots, sizeof *s->bindings);
    if (!bindings) return false;
    s->bindings = bindings;
    memset(s->bindings, 0, slots * sizeof *s->bindings);
    for (uint32_t i = 0; i < rule->takes; ++i)
        if (!template_slots(s->terms, rule->take[i], s->bindings, true)) return true;
    for (uint32_t i = 0; i < rule->reads; ++i)
        if (!template_slots(s->terms, rule->read[i], s->bindings, true)) return true;
    bool build = false;
    for (uint32_t i = 0; i < rule->makes; ++i) {
        if (!template_slots(s->terms, rule->make[i], s->bindings, false)) return true;
        build |= has_builder(s->terms, rule->make[i]);
    }
    for (uint32_t i = 0; i < rule->checks; ++i) {
        TcCheck check = rule->check[i];
        if (check.kind == TC_CHECK_ABSENT) continue;
        if (check.kind != TC_CHECK_DIFFERENT) return true;
        if (!template_slots(s->terms, check.left, s->bindings, false) &&
            !template_slots(s->terms, check.right, s->bindings, false)) return true;
    }
    void *trail = grow(s->trail, &s->trail_capacity, slots, sizeof *s->trail);
    if (!trail) return false;
    s->trail = trail;
    if (!room(&s->selection, ports)) return false;
    Placed *inputs = malloc(ports * sizeof *inputs);
    Placed *products = rule->makes ? malloc((size_t)rule->makes * sizeof *products) : NULL;
    TcCheck *checks = rule->checks ? malloc((size_t)rule->checks * sizeof *checks) : NULL;
    if (!inputs || (rule->makes && !products) || (rule->checks && !checks)) {
        free(inputs); free(products); free(checks); return false;
    }
    for (uint32_t i = 0; i < rule->takes; ++i) inputs[i] = unbox(s, rule->take[i]);
    for (uint32_t i = 0; i < rule->reads; ++i) inputs[rule->takes + i] = unbox(s, rule->read[i]);
    for (uint32_t i = 0; i < rule->makes; ++i) products[i] = unbox(s, rule->make[i]);
    for (uint32_t i = 0; i < rule->checks; ++i) {
        checks[i] = rule->check[i];
        if (checks[i].kind == TC_CHECK_DIFFERENT &&
            !template_slots(s->terms, checks[i].left, s->bindings, false)) {
            TcTerm swap = checks[i].left;
            checks[i].left = checks[i].right;
            checks[i].right = swap;
        }
    }
    *plan = (GroundPlan){.ports = inputs, .products = products, .checks = checks,
                         .takes = rule->takes, .reads = rule->reads, .makes = rule->makes,
                         .nchecks = rule->checks, .locals = rule->locals, .build = build};
    return true;
}

bool tc_compiled_rule(TcCompiled *s, const TcRule *rule, TcAsk ask, uint32_t fresh) {
    if (s->sealed || !rule->takes || !rule->take || !placement_ok(s, rule->take[0]) ||
        where(s, rule->take[0]) != s->work) return false;
    if ((rule->reads && !rule->read) || (rule->makes && !rule->make) || (rule->checks && !rule->check))
        return false;
    for (uint32_t i = 0; i < rule->takes; ++i)
        if (!placement_ok(s, rule->take[i]) || where(s, rule->take[i]) == s->retained) return false;
    for (uint32_t i = 1; i < rule->takes; ++i)
        if (where(s, rule->take[i]) == s->work) s->work_observed = true;
    for (uint32_t i = 0; i < rule->reads; ++i) {
        if (!placement_ok(s, rule->read[i])) return false;
        if (where(s, rule->read[i]) == s->work) s->work_observed = true;
    }
    for (uint32_t i = 0; i < rule->makes; ++i)
        if (!placement_ok(s, rule->make[i])) return false;
    for (uint32_t i = 0; i < rule->checks; ++i) {
        TcCheck check = rule->check[i];
        if (check.kind == TC_CHECK_ABSENT || check.kind == TC_CHECK_COUNT || check.kind == TC_CHECK_QUERY) {
            if (!placement_ok(s, check.left)) return false;
            if (where(s, check.left) == s->work) s->work_observed = true;
        }
    }
    void *d = grow(s->dispatch, &s->dispatch_capacity, s->dispatch_count + 1, sizeof *s->dispatch);
    if (!d) return false;
    s->dispatch = d;
    uint32_t id = tc_program_rules(s->program);
    if (!tc_program_add_ordered_rule(s->program, rule)) return false;
    TcTerm t = contents(s, rule->take[0]);
    TcTerm head = head_of(s->terms, t);
    Dispatch entry = {
        .head = head, .first = head ? head_of(s->terms, first_of(s->terms, t)) : 0,
        .rule = id, .fresh = fresh, .ask = ask, .first_port = t,
    };
    if (!compile_ground(s, rule, &entry.plan)) return false;
    s->dispatch[s->dispatch_count++] = entry;
    return true;
}

static int dispatch_order(const void *left, const void *right) {
    const Dispatch *a = left, *b = right;
    if (a->head != b->head) return a->head < b->head ? -1 : 1;
    if (a->first != b->first) return a->first < b->first ? -1 : 1;
    return (a->rule > b->rule) - (a->rule < b->rule);
}

static RuleRange *keyed_at(RuleRange *table, size_t capacity, TcTerm head, TcTerm first) {
    size_t i = (size_t)mix((uint64_t)head << 32 | first) & (capacity - 1);
    while (table[i].head && (table[i].head != head || table[i].first != first))
        i = (i + 1) & (capacity - 1);
    return table + i;
}

bool tc_compiled_seal(TcCompiled *s) {
    if (s->sealed) return true;
    if (s->dispatch_count > 1)
        qsort(s->dispatch, s->dispatch_count, sizeof *s->dispatch, dispatch_order);
    if (s->dispatch_count >= UINT32_MAX) return false;
    s->head_count = s->dispatch_count ? (size_t)s->dispatch[s->dispatch_count - 1].head + 1 : 1;
    s->keyed_capacity = 16;
    while (s->keyed_capacity / 2 < s->dispatch_count) s->keyed_capacity *= 2;
    s->head_rules = calloc(s->head_count, sizeof *s->head_rules);
    s->keyed_rules = calloc(s->keyed_capacity, sizeof *s->keyed_rules);
    if (!s->head_rules || !s->keyed_rules) return false;
    for (uint32_t begin = 0; begin < s->dispatch_count;) {
        const Dispatch *rule = s->dispatch + begin;
        uint32_t end = begin + 1;
        while (end < s->dispatch_count && s->dispatch[end].head == rule->head &&
               s->dispatch[end].first == rule->first) ++end;
        HeadRules *head = s->head_rules + rule->head;
        RuleRange range = {rule->head, rule->first, begin, end};
        if (rule->first) {
            *keyed_at(s->keyed_rules, s->keyed_capacity, rule->head, rule->first) = range;
            head->keyed = true;
        } else head->ordinary = range;
        begin = end;
    }
    for (size_t i = 0; i < s->dispatch_count; ++i)
        s->dispatch[i].name = tc_program_rule_name(s->program, s->dispatch[i].rule);

    /* Keep a private continuation in its occurrence slot and materialize
     * its label when a whole-term pattern or a store reader needs it. */
    uint32_t flat_length = 0;
    for (size_t i = 0; !s->work_observed && i < s->dispatch_count; ++i) {
        GroundPlan *plan = &s->dispatch[i].plan;
        if (!plan->ports) continue;
        uint32_t product = 0;
        for (uint32_t j = 0; j < plan->makes; ++j) {
            if (plan->products[j].space != s->work) continue;
            if (product) { product = 0; break; }
            product = j + 1;
        }
        if (!product) continue;
        TcTerm term = plan->products[product - 1].term;
        if (tc_kind(s->terms, term) != TC_EXPRESSION || !head_of(s->terms, term)) continue;
        uint32_t length = tc_length(s->terms, term);
        if (length > flat_length) flat_length = length;
        plan->flat_product = product;
    }
    if (flat_length) {
        TcTerm *flat = calloc(flat_length, sizeof *flat);
        TcTerm *pending = calloc(flat_length, sizeof *pending);
        if (!flat || !pending) {
            free(flat);
            free(pending);
            return false;
        }
        s->flat_items = flat;
        s->pending_flat = pending;
    }
    s->sealed = true;
    s->pinned = tc_terms_extent(s->terms);
    s->collect_at = s->pinned + TC_COLLECTION_SLACK;
    return true;
}

static size_t residual_slot(const ResidualBuilder *b, Residual node, size_t capacity,
                            const uint32_t *index) {
    size_t slot = (size_t)mix(((uint64_t)node.begin << 32 | node.end) ^ mix(node.next)) &
                  (capacity - 1);
    for (; index[slot]; slot = (slot + 1) & (capacity - 1)) {
        const Residual *entry = b->nodes + (index[slot] - 2);
        if (node.begin == entry->begin && node.end == entry->end && node.next == entry->next)
            break;
    }
    return slot;
}

static bool grow_residual_index(ResidualBuilder *b) {
    size_t n = b->index_capacity;
    if (n > SIZE_MAX / 2 || (n && n * 2 > SIZE_MAX / sizeof *b->index)) return false;
    size_t capacity = n ? n * 2 : 16;
    uint32_t *index = calloc(capacity, sizeof *index);
    if (!index) return false;
    for (size_t i = 0; i < b->count; ++i)
        index[residual_slot(b, b->nodes[i], capacity, index)] = (uint32_t)i + 2;
    free(b->index);
    b->index = index;
    b->index_capacity = capacity;
    return true;
}

static uint32_t intern_residual(ResidualBuilder *b, uint32_t begin, uint32_t end, uint32_t next) {
    if (begin == end) return next;
    if (b->failed) return RESIDUAL_INTERPRET;
    if (b->count >= b->index_capacity / 2 && !grow_residual_index(b)) {
        b->failed = true;
        return RESIDUAL_INTERPRET;
    }
    Residual node = {begin, end, next};
    size_t slot = residual_slot(b, node, b->index_capacity, b->index);
    if (b->index[slot]) return b->index[slot];
    void *nodes = b->count < UINT32_MAX - 2 ?
        grow(b->nodes, &b->capacity, b->count + 1, sizeof *b->nodes) : NULL;
    if (!nodes) {
        b->failed = true;
        return RESIDUAL_INTERPRET;
    }
    b->nodes = nodes;
    uint32_t id = (uint32_t)b->count + 2;
    b->nodes[b->count++] = node;
    return b->index[slot] = id;
}

/* A clash is evidence about every instantiation of the product. An output
 * local or an evaluated binder operation can supply an arbitrary term. */
static bool product_clash(const TcTerms *t, TcTerm pattern, TcTerm product, size_t *work) {
    if (!*work) return false;
    --*work;
    const TcNode p = t->node[pattern], q = t->node[product];
    if (p.kind == TC_LOCAL || q.kind == TC_LOCAL ||
        p.kind == TC_UNKNOWN || q.kind == TC_UNKNOWN) return false;
    if (q.kind == TC_EXPRESSION) {
        TcBinderTag tag = tc_binder_tag(t, product);
        if (tag == TC_BINDER_BUILD_APPLY || tag == TC_BINDER_BUILD_FRESH) return false;
    }
    if (p.kind != q.kind) return true;
    if (p.kind != TC_EXPRESSION) return pattern != product;
    if (p.length != q.length) return true;
    for (uint32_t i = 0; i < p.length; ++i)
        if (product_clash(t, t->item[p.start + i], t->item[q.start + i], work)) return true;
    return false;
}

static uint32_t prepend_residual(ResidualBuilder *b, const unsigned char *kept,
                                 RuleRange range, uint32_t tail) {
    while (range.end > range.begin) {
        while (range.end > range.begin && !kept[range.end - 1]) --range.end;
        uint32_t end = range.end;
        while (range.end > range.begin && kept[range.end - 1]) --range.end;
        tail = intern_residual(b, range.end, end, tail);
    }
    return tail;
}

static uint32_t compile_continuation(const TcCompiled *s, ResidualBuilder *builder,
                                     unsigned char *kept, TcTerm product, size_t *work) {
    TcTerm head = head_of(s->terms, product);
    if (head >= s->head_count) return RESIDUAL_INTERPRET;
    RuleRange ranges[2] = {{0}, s->head_rules[head].ordinary};
    if (s->head_rules[head].keyed) {
        TcTerm arg = first_of(s->terms, product);
        TcTerm key = head_of(s->terms, arg);
        if (arg && !key) return RESIDUAL_INTERPRET;
        if (key) ranges[0] = *keyed_at(s->keyed_rules, s->keyed_capacity, head, key);
    }
    bool pruned = false;
    for (size_t group = 0; group < 2; ++group) {
        for (uint32_t i = ranges[group].begin; i < ranges[group].end; ++i) {
            const GroundPlan *plan = &s->dispatch[i].plan;
            /* These candidates match this symbolic work head in the pure
             * first-port matcher without materializing the work atom. */
            TcTerm pattern = plan->ports ? plan->ports[0].term : 0;
            bool clash = pattern && s->terms->node[pattern].head &&
                product_clash(s->terms, pattern, product, work);
            kept[i] = !clash;
            pruned |= clash;
        }
    }
    if (!pruned) return RESIDUAL_INTERPRET;
    RuleRange all = s->head_rules[0].ordinary;
    uint32_t tail = intern_residual(builder, all.begin, all.end, RESIDUAL_DECLINE);
    tail = prepend_residual(builder, kept, ranges[1], tail);
    return prepend_residual(builder, kept, ranges[0], tail);
}

bool tc_compiled_prepare(TcCompiled *s) {
    if (!s->sealed || s->active) return false;
    if (s->prepared || !s->flat_items) return true;
    unsigned char *kept = malloc(s->dispatch_count);
    uint32_t *roots = calloc(s->dispatch_count, sizeof *roots);
    if (!kept || !roots) {
        free(kept);
        free(roots);
        return false;
    }
    ResidualBuilder builder = {0};
    /* Spend at most one catalogue-sized pass on proving structural clashes. */
    size_t work = s->terms->items;
    for (size_t i = 0; work && !builder.failed && i < s->dispatch_count; ++i) {
        const GroundPlan *plan = &s->dispatch[i].plan;
        if (plan->flat_product)
            roots[i] = compile_continuation(s, &builder, kept,
                plan->products[plan->flat_product - 1].term, &work);
    }
    if (!builder.failed) {
        for (size_t i = 0; i < s->dispatch_count; ++i) {
            GroundPlan *plan = &s->dispatch[i].plan;
            if (!plan->ports) continue;
            plan->continuation = roots[i];
            plan->work_match = compile_work_match(s->terms, plan->ports[0].term, plan->locals);
        }
        s->residuals = builder.nodes;
        s->residual_count = builder.count;
        s->prepared = true;
    } else free(builder.nodes);
    free(builder.index);
    free(roots);
    free(kept);
    return !builder.failed;
}

size_t tc_compiled_residual_nodes(const TcCompiled *s) { return s->residual_count; }

bool tc_compiled_write_plan(const TcCompiled *s, FILE *out) {
    if (!s->sealed || s->active || !out) return false;
    fputs("{\"version\":1,\"workObserved\":", out);
    fputs(s->work_observed ? "true" : "false", out);
    fputs(",\"terms\":[null", out);
    for (size_t i = 1; i < s->pinned; ++i) {
        const TcNode *term = s->terms->node + i;
        fprintf(out, ",[%u,%" PRId64 ",[", (unsigned)term->kind, tc_value(s->terms, (TcTerm)i));
        if (term->kind == TC_EXPRESSION)
            for (uint32_t arg = 0; arg < term->length; ++arg)
                fprintf(out, "%s%" PRIu32, arg ? "," : "",
                        s->terms->item[term->start + arg]);
        fputs("]]", out);
    }
    fputs("],\"dispatch\":[", out);
    for (size_t i = 0; i < s->dispatch_count; ++i) {
        const Dispatch *rule = s->dispatch + i;
        const GroundPlan *plan = &rule->plan;
        TcTerm port = plan->ports ? plan->ports[0].term : 0;
        TcTerm product = plan->flat_product ? plan->products[plan->flat_product - 1].term : 0;
        fprintf(out, "%s[%" PRIu32 ",%" PRIu32 ",%" PRIu32 ",%" PRIu32 ",%" PRIu32
                ",%" PRIu32 ",%u,%" PRIu32 ",%" PRIu32 "]",
                i ? "," : "", rule->rule, rule->head, rule->first, rule->first_port, port,
                plan->locals, (unsigned)plan->work_match, product, plan->continuation);
    }
    fputs("],\"heads\":[", out);
    for (size_t i = 0; i < s->head_count; ++i) {
        const HeadRules *head = s->head_rules + i;
        fprintf(out, "%s[%" PRIu32 ",%" PRIu32 ",%s]",
                i ? "," : "", head->ordinary.begin, head->ordinary.end,
                head->keyed ? "true" : "false");
    }
    fputs("],\"keyed\":[", out);
    for (size_t i = 0; i < s->keyed_capacity; ++i) {
        const RuleRange *key = s->keyed_rules + i;
        fprintf(out, "%s[%" PRIu32 ",%" PRIu32 ",%" PRIu32 ",%" PRIu32 "]",
                i ? "," : "", key->head, key->first, key->begin, key->end);
    }
    fputs("],\"nodes\":[", out);
    for (size_t i = 0; i < s->residual_count; ++i) {
        const Residual *node = s->residuals + i;
        fprintf(out, "%s[%" PRIu32 ",%" PRIu32 ",%" PRIu32 "]",
                i ? "," : "", node->begin, node->end, node->next);
    }
    fputs("]}\n", out);
    return !ferror(out);
}

typedef struct {
    const Occurrences *occurrences;
    size_t index;
} Cursor;

static TcStoreStatus open_occurrences(void *context, const TcTerms *terms, TcTerm probe, void **out) {
    TcCompiled *s = context;
    if (!placement_ok(s, probe)) return TC_STORE_INVALIDATED;
    Key key = key_of(s, unbox(s, probe));
    if (key.space >= s->spaces) return TC_STORE_INVALIDATED;
    Cursor *cursor = calloc(1, sizeof *cursor);
    if (!cursor) return TC_STORE_NO_MEMORY;
    if (!key.head) {
        cursor->occurrences = s->space + key.space;
    } else {
        if (!tc_ground(terms, key.first)) key.first = 0;
        Bucket *found = bucket(s, key, false);
        if (found) cursor->occurrences = &found->occurrences;
    }
    *out = cursor;
    return TC_STORE_READY;
}

static TcStoreStatus next_occurrence(void *context, TcOccurrence *occ) {
    Cursor *cursor = context;
    if (!cursor->occurrences || cursor->index == cursor->occurrences->count) return TC_STORE_END;
    *occ = cursor->occurrences->items[cursor->index++];
    return TC_STORE_READY;
}

static TcStoreStatus import_atom(void *context, TcDecideScope *scope, TcTerms *terms,
                                TcOccurrence id, TcTerm *out) {
    (void)scope;
    TcCompiled *s = context;
    if (terms != s->terms || !id || id > s->occurrence_count ||
        (id != s->flat_occurrence && !s->records[id - 1].value.term))
        return TC_STORE_INVALIDATED;
    *out = tc_compiled_placement(s, s->records[id - 1].value.space, occurrence_term(s, id));
    return *out ? TC_STORE_READY : TC_STORE_NO_MEMORY;
}

static TcCommitStatus stage(void *context, const TcTerms *terms, const TcOccurrence *taken,
                            size_t ntaken, const TcTerm *made, size_t nmade) {
    (void)terms;
    TcCompiled *s = context;
    if (!room(&s->takes, ntaken)) return TC_COMMIT_NO_MEMORY;
    if (nmade) {
        void *p = grow(s->makes, &s->make_capacity, nmade, sizeof *s->makes);
        if (!p) return TC_COMMIT_NO_MEMORY;
        s->makes = p;
        for (size_t i = 0; i < nmade; ++i) {
            if (!placement_ok(s, made[i])) return TC_COMMIT_HOST_ERROR;
            s->makes[i] = unbox(s, made[i]);
        }
    }
    if (ntaken) memcpy(s->takes.items, taken, ntaken * sizeof *taken);
    s->takes.count = ntaken;
    s->nmake = nmade;
    return TC_COMMIT_DONE;
}

static bool collect(TcCompiled *s) {
    size_t count = s->occurrence_count - s->free_occurrences.count + s->flat_length;
    TcTerm *roots = malloc((count ? count : 1) * sizeof *roots);
    if (!roots) return false;
    size_t write = 0;
    for (size_t i = 0; i < s->occurrence_count; ++i)
        if (s->records[i].value.term) roots[write++] = s->records[i].value.term;
    for (uint32_t i = 0; i < s->flat_length; ++i) roots[write++] = s->flat_items[i];
    size_t used = 0, capacity = 128;
    for (size_t i = 0; i < s->bucket_capacity; ++i)
        if (s->buckets[i].occurrences.count) ++used;
    while ((used + 1) * 2 >= capacity) capacity *= 2;
    Bucket *table = calloc(capacity, sizeof *table);
    if (!table || !tc_terms_collect(s->terms, s->pinned, roots, write)) {
        free(roots);
        free(table);
        return false;
    }
    free(roots);
    for (size_t i = 0; i < s->bucket_capacity; ++i) {
        Bucket *old = s->buckets + i;
        if (old->occurrences.count) *bucket_at(table, capacity, old->key) = *old;
        else free(old->occurrences.items);
    }
    free(s->buckets);
    s->buckets = table;
    s->bucket_count = used;
    s->bucket_capacity = capacity;
    tc_binder_forget_recycled(s->binder);
    memset(s->recent, 0, sizeof s->recent);
    size_t living = tc_terms_live(s->terms);
    /* Allow growth proportional to the live table before rescanning it. */
    s->collect_at = living + (living > TC_COLLECTION_SLACK ? living : TC_COLLECTION_SLACK);
    ++s->epoch;
    return true;
}

static bool match_ground(TcCompiled *s, TcTerm pattern, TcTerm value) {
    const TcTerms *t = s->terms;
    TcNode p = t->node[pattern];
    if (p.ground) return pattern == value;
    if (p.kind == TC_LOCAL) {
        uint32_t slot = (uint32_t)p.value;
        if (!s->bindings[slot]) {
            s->bindings[slot] = value;
            s->trail[s->trail_count++] = slot;
        }
        return s->bindings[slot] == value;
    }
    TcNode v = t->node[value];
    if (p.kind != TC_EXPRESSION || v.kind != TC_EXPRESSION || p.length != v.length)
        return false;
    for (uint32_t i = 0; i < p.length; ++i)
        if (!match_ground(s, t->item[p.start + i], t->item[v.start + i])) return false;
    return true;
}

typedef struct {
    TcBinder *binder;
    uint64_t first_fresh;
    uint32_t fresh;
} Construction;

static TcTerm remember_expression(TcCompiled *s, TcTerm head, const TcTerm *items, uint32_t count) {
    if (count != 2 && count != 3) return tc_ground_expression(s->terms, head, items, count);
    TcTerm a = items[0], b = items[1], c = count == 3 ? items[2] : 0;
    uint32_t hash = a * 0x9e3779b9u ^ b * 0x85ebca6bu ^ c * 0xc2b2ae35u;
    RecentExpression *hit = &s->recent[(hash ^ (hash >> 16)) & (TC_RECENT_EXPRESSIONS - 1)];
    if (hit->first == a && hit->second == b && hit->third == c) return hit->result;
    TcTerm result = tc_ground_expression(s->terms, head, items, count);
    if (result) *hit = (RecentExpression){a, b, c, result};
    return result;
}

static TcTerm make_expression(TcCompiled *s, TcTerm pattern, const Construction *make);

static inline TcTerm make_ground(TcCompiled *s, TcTerm pattern, const Construction *make) {
    const TcNode *p = s->terms->node + pattern;
    if (p->kind == TC_LOCAL) return s->bindings[(size_t)p->value];
    if (p->kind != TC_EXPRESSION || (p->ground && !make)) return pattern;
    return make_expression(s, pattern, make);
}

static TcTerm make_expression(TcCompiled *s, TcTerm pattern, const Construction *make) {
    TcTerms *t = s->terms;
    TcNode p = t->node[pattern];
    TcBinderTag tag = make && !p.head ? tc_binder_tag(t, pattern) : TC_SYNTAX;
    if (tag == TC_BINDER_BUILD_FRESH)
        return tc_binder_make(make->binder, pattern, make->first_fresh, make->fresh);
    uint32_t count = p.length;
    TcTerm small[16];
    TcTerm *items = count <= 16 ? small : malloc((size_t)count * sizeof *items);
    if (!items) return 0;
    uint32_t first = 0;
    if (p.head || tag != TC_SYNTAX) {
        items[0] = t->item[p.start];
        first = 1;
    }
    bool ok = true;
    for (uint32_t i = first; i < count && ok; ++i) {
        items[i] = make_ground(s, t->item[p.start + i], make);
        ok = items[i] != 0;
    }
    TcTerm made = 0;
    if (ok && tag == TC_BINDER_BUILD_APPLY) {
        if (count >= 2) made = tc_binder_apply(make->binder, items[1], items + 2, count - 2);
    } else if (ok) {
        made = remember_expression(s, p.head, items, count);
    }
    if (items != small) free(items);
    return made;
}

static void undo_ground(TcCompiled *s, size_t mark) {
    while (s->trail_count > mark) s->bindings[s->trail[--s->trail_count]] = 0;
}

static bool probe_ground(TcCompiled *s, Placed value, const Occurrences **occurrences) {
    Key key = key_of(s, value);
    if (!key.head) {
        *occurrences = s->space + key.space;
        return true;
    }
    TcTerms *t = s->terms;
    if (key.first && !t->node[key.first].ground) {
        TcNode first = t->node[key.first];
        if (first.kind == TC_LOCAL) key.first = s->bindings[(size_t)first.value];
        else if (template_slots(t, key.first, s->bindings, false)) {
            key.first = make_ground(s, key.first, NULL);
            if (!key.first) return false;
        } else key.first = 0;
    }
    Bucket *found = bucket(s, key, false);
    *occurrences = found ? &found->occurrences : NULL;
    return true;
}

static TcDecision filters_ground(TcCompiled *s, const GroundPlan *plan) {
    for (uint32_t i = 0; i < plan->nchecks; ++i) {
        TcCheck check = plan->checks[i];
        size_t undo_to = s->trail_count;
        if (check.kind == TC_CHECK_DIFFERENT) {
            TcTerm ground = make_ground(s, check.left, NULL);
            if (!ground) return TC_DECIDED_NO_MEMORY;
            bool meets = match_ground(s, check.right, ground);
            undo_ground(s, undo_to);
            if (meets) return TC_DECIDED_DECLINED;
        } else {
            const Occurrences *occurrences = NULL;
            Placed pattern = unbox(s, check.left);
            if (!probe_ground(s, pattern, &occurrences)) return TC_DECIDED_NO_MEMORY;
            for (size_t j = 0; occurrences && j < occurrences->count; ++j) {
                TcTerm value = s->records[occurrences->items[j] - 1].value.term;
                bool meets = match_ground(s, pattern.term, value);
                undo_ground(s, undo_to);
                if (meets) return TC_DECIDED_DECLINED;
            }
        }
    }
    return TC_DECIDED_ADMITTED;
}

static TcDecision find_ground(TcCompiled *s, const GroundPlan *plan, size_t leg) {
    if (leg == (size_t)plan->takes + plan->reads) return filters_ground(s, plan);
    Placed pattern = plan->ports[leg];
    const Occurrences *occurrences = NULL;
    if (!probe_ground(s, pattern, &occurrences)) return TC_DECIDED_NO_MEMORY;
    for (size_t i = 0; occurrences && i < occurrences->count; ++i) {
        TcOccurrence id = occurrences->items[i];
        bool distinct = true;
        for (size_t j = 0; j < leg && j < plan->takes; ++j)
            if (id == s->selection.items[j]) { distinct = false; break; }
        if (!distinct) continue;
        size_t undo_to = s->trail_count;
        if (match_ground(s, pattern.term, s->records[id - 1].value.term)) {
            s->selection.items[leg] = id;
            TcDecision result = find_ground(s, plan, leg + 1);
            if (result != TC_DECIDED_DECLINED) return result;
        }
        undo_ground(s, undo_to);
    }
    return TC_DECIDED_DECLINED;
}

static TcDecision stage_ground(TcCompiled *s, const GroundPlan *plan,
                               TcOccurrence work, uint32_t fresh, uint32_t flat_product) {
    s->trail_count = 0;
    TcTerm pattern = plan->ports[0].term;
    if (work == s->flat_occurrence && s->terms->node[pattern].head) {
        const TcTerms *t = s->terms;
        const TcNode p = t->node[pattern];
        if (p.length != s->flat_length || p.head != s->flat_items[0]) return TC_DECIDED_DECLINED;
        /* A linear pattern assigns every slot exactly once. Later match
         * alternatives may roll back their own bindings, leaving these fixed. */
        if (plan->work_match == WORK_MATCH_ARGUMENTS) {
            memcpy(s->bindings, s->flat_items + 1, (size_t)(p.length - 1) * sizeof *s->bindings);
        } else if (plan->work_match == WORK_MATCH_NESTED_ARGUMENTS) {
            const TcNode child_pattern = t->node[t->item[p.start + 1]];
            const TcNode child = t->node[s->flat_items[1]];
            if (child.length != child_pattern.length || child.head != child_pattern.head)
                return TC_DECIDED_DECLINED;
            uint32_t prefix = child.length - 1;
            memcpy(s->bindings, t->item + child.start + 1, (size_t)prefix * sizeof *s->bindings);
            memcpy(s->bindings + prefix, s->flat_items + 2, (size_t)(p.length - 2) * sizeof *s->bindings);
        } else {
            memset(s->bindings, 0, (size_t)plan->locals * sizeof *s->bindings);
            for (uint32_t i = 1; i < p.length; ++i)
                if (!match_ground(s, t->item[p.start + i], s->flat_items[i]))
                    return TC_DECIDED_DECLINED;
        }
    } else {
        memset(s->bindings, 0, (size_t)plan->locals * sizeof *s->bindings);
        TcTerm value = occurrence_term(s, work);
        if (!value) return TC_DECIDED_NO_MEMORY;
        if (!match_ground(s, pattern, value)) return TC_DECIDED_DECLINED;
    }
    s->selection.items[0] = work;
    TcDecision result = plan->takes == 1 && !plan->reads ? filters_ground(s, plan) :
        find_ground(s, plan, 1);
    if (result != TC_DECIDED_ADMITTED) return result;
    if (fresh > UINT64_MAX - s->fresh) return TC_DECIDED_NO_MEMORY;
    Construction construction = {s->binder, s->fresh, fresh};
    const Construction *make = plan->build ? &construction : NULL;

    if (flat_product) {
        TcTerms *t = s->terms;
        const TcNode p = t->node[plan->products[flat_product - 1].term];
        s->pending_flat[0] = p.head;
        for (uint32_t i = 1; i < p.length; ++i) {
            TcTerm value = make_ground(s, t->item[p.start + i], make);
            if (!value) return TC_DECIDED_NO_MEMORY;
            s->pending_flat[i] = value;
        }
        s->pending_flat_length = p.length;
    }

    size_t skip_take = flat_product ? 1 : 0;
    s->takes.count = plan->takes - skip_take;
    if (s->takes.count) {
        if (!room(&s->takes, s->takes.count)) return TC_DECIDED_NO_MEMORY;
        memcpy(s->takes.items, s->selection.items + skip_take,
               s->takes.count * sizeof *s->takes.items);
    }
    s->nmake = plan->makes - skip_take;
    if (s->nmake) {
        void *p = grow(s->makes, &s->make_capacity, s->nmake, sizeof *s->makes);
        if (!p) return TC_DECIDED_NO_MEMORY;
        s->makes = p;
    }
    for (uint32_t i = 0, out = 0; i < plan->makes; ++i) {
        if (i + 1 == flat_product) continue;
        Placed product = plan->products[i];
        product.term = make_ground(s, product.term, make);
        if (!product.term) return TC_DECIDED_NO_MEMORY;
        s->makes[out++] = product;
    }
    return TC_DECIDED_ADMITTED;
}

static TcDecision mark_firing(TcCompiled *s, const Dispatch *rule) {
    s->last_rule = rule;
    if (tc_terms_live(s->terms) >= s->collect_at && !collect(s)) return TC_DECIDED_HOST_ERROR;
    return TC_DECIDED_ADMITTED;
}

static TcDecision find_with_witness(TcCompiled *s, const Dispatch *rule, const TcInterpretation *how,
                                    const TcStoreOps *ops, const TcOccurrence *work) {
    free(s->solver_witness);
    s->solver_witness = NULL;
    s->solver_witness_bytes = 0;
    FILE *out = open_memstream(&s->solver_witness, &s->solver_witness_bytes);
    TcDecision result = tc_find_firing_traced(s->program, rule->rule, how, ops, work, out);
    if (out && fclose(out)) s->solver_witness_bytes = 0;
    return result;
}

static TcDecision try_rules(TcCompiled *s, const TcStoreOps *ops, TcOccurrence work,
                            RuleRange range) {
    for (uint32_t i = range.begin; i < range.end; ++i) {
        const Dispatch *rule = s->dispatch + i;
        uint32_t flat_product = s->space[s->work].count == 1 ? rule->plan.flat_product : 0;
        TcDecision result;
        if (rule->plan.ports) result = stage_ground(s, &rule->plan, work, rule->fresh, flat_product);
        else {
            TcInterpretation how = {.ask = rule->ask, .store = TC_STORE_MULTISET, .budget = UINT64_MAX};
            result = s->capture_firings ? find_with_witness(s, rule, &how, ops, &work) :
                tc_find_firing(s->program, rule->rule, &how, ops, &work);
        }
        if (result == TC_DECIDED_DECLINED) continue;
        if (result != TC_DECIDED_ADMITTED) return result;
        if (rule->fresh > UINT64_MAX - s->fresh) return TC_DECIDED_NO_MEMORY;
        if (!rule->plan.ports)
            for (size_t j = 0; j < s->nmake; ++j) {
                TcTerm term = tc_binder_make(s->binder, s->makes[j].term, s->fresh, rule->fresh);
                if (!tc_ground(s->terms, term)) return TC_DECIDED_NO_MEMORY;
                s->makes[j].term = term;
            }
        if (!s->work_observed && s->space[s->work].count == 1 && s->takes.count == 1 &&
            s->nmake == 1 && s->makes[0].space == s->work) {
            s->records[work - 1].value = s->makes[0];
            s->flat_occurrence = 0;
            s->flat_length = 0;
            s->flat_residual = RESIDUAL_INTERPRET;
            s->fresh += rule->fresh;
            return mark_firing(s, rule);
        }
        for (size_t j = 0; j < s->takes.count; ++j) remove_occurrence(s, s->takes.items[j]);
        for (size_t j = 0; j < s->nmake; ++j)
            if (!put(s, s->makes[j])) return TC_DECIDED_HOST_ERROR;
        if (flat_product) {
            /* Publish the whole continuation and its root together. */
            TcTerm *old = s->flat_items;
            s->flat_items = s->pending_flat;
            s->pending_flat = old;
            s->flat_length = s->pending_flat_length;
            s->flat_occurrence = work;
            s->flat_residual = rule->plan.continuation;
            s->records[work - 1].value.term = 0;
        }
        s->fresh += rule->fresh;
        return mark_firing(s, rule);
    }
    return TC_DECIDED_DECLINED;
}

static TcStoreOps store_operations(TcCompiled *s) {
    return (TcStoreOps){.store = s, .open = open_occurrences, .next = next_occurrence, .close = free,
                        .import = import_atom, .commit = stage};
}

static TcDecision step_active(TcCompiled *s, const TcStoreOps *ops) {
    const Occurrences *work = s->space + s->work;
    for (size_t i = 0; i < work->count; ++i) {
        TcOccurrence at = work->items[i];
        if (at == s->flat_occurrence && s->flat_residual != RESIDUAL_INTERPRET) {
            for (uint32_t id = s->flat_residual; id != RESIDUAL_DECLINE;) {
                const Residual *node = s->residuals + (id - 2);
                RuleRange range = {.begin = node->begin, .end = node->end};
                TcDecision result = try_rules(s, ops, at, range);
                if (result != TC_DECIDED_DECLINED) return result;
                id = node->next;
            }
            continue;
        }
        TcTerm value = s->records[at - 1].value.term;
        TcTerm head = at == s->flat_occurrence ? s->flat_items[0] : head_of(s->terms, value);
        TcDecision result = TC_DECIDED_DECLINED;
        if (head && head < s->head_count) {
            const HeadRules *rules = s->head_rules + head;
            if (rules->keyed) {
                TcTerm arg = at == s->flat_occurrence ?
                    (s->flat_length > 1 ? s->flat_items[1] : 0) : first_of(s->terms, value);
                TcTerm first = head_of(s->terms, arg);
                if (first) result = try_rules(s, ops, at,
                    *keyed_at(s->keyed_rules, s->keyed_capacity, head, first));
            }
            if (result == TC_DECIDED_DECLINED) result = try_rules(s, ops, at, rules->ordinary);
        }
        if (result == TC_DECIDED_DECLINED)
            result = try_rules(s, ops, at, s->head_rules[0].ordinary);
        if (result != TC_DECIDED_DECLINED) return result;
    }
    return TC_DECIDED_DECLINED;
}

TcDecision tc_compiled_step(TcCompiled *s) {
    if (!s->sealed || !s->active) return TC_DECIDED_STORE_REFUSED;
    TcStoreOps ops = store_operations(s);
    return step_active(s, &ops);
}

const char *tc_compiled_last_rule(const TcCompiled *s) {
    return s->last_rule ? s->last_rule->name : NULL;
}

void tc_compiled_capture_firings(TcCompiled *s) { s->capture_firings = true; }

bool tc_compiled_write_firing(const TcCompiled *s, FILE *out) {
    const Dispatch *rule = s->last_rule;
    if (!rule || !s->active || !out) return false;
    const GroundPlan *plan = &rule->plan;
    bool ground = plan->ports != NULL;
    const TcOccurrence *selected = ground ? s->selection.items : s->takes.items;
    size_t takes = ground ? plan->takes : s->takes.count;
    size_t reads = ground ? plan->reads : 0;
    size_t locals = ground ? plan->locals : 0;
    uint32_t flat = ground && s->flat_occurrence == selected[0] ? plan->flat_product : 0;
    uint32_t length = flat ? s->flat_length : 0;
    size_t witness = ground ? 0 : s->solver_witness_bytes;
    if (!ground && !witness) return false;
    uint64_t header[] = {1, rule->rule, rule->ask, s->epoch, s->fresh, ground,
                         takes, reads, locals, s->nmake, flat, length, witness};
    if (fwrite(header, sizeof *header, sizeof header / sizeof *header, out) !=
        sizeof header / sizeof *header) return false;
    if (fwrite(selected, sizeof *selected, takes + reads, out) != takes + reads) return false;
    if (locals && fwrite(s->bindings, sizeof *s->bindings, locals, out) != locals) return false;
    if (length && fwrite(s->flat_items, sizeof *s->flat_items, length, out) != length) return false;
    if (witness && fwrite(s->solver_witness, 1, witness, out) != witness) return false;
    for (size_t i = 0; i < s->nmake; ++i) {
        Placed product = s->makes[i];
        const Occurrences *space = s->space + product.space;
        size_t later = 0;
        for (size_t j = i + 1; j < s->nmake; ++j)
            if (s->makes[j].space == product.space) ++later;
        uint64_t record[] = {product.space, space->items[space->count - 1 - later], product.term};
        if (fwrite(record, sizeof *record, sizeof record / sizeof *record, out) !=
            sizeof record / sizeof *record) return false;
    }
    return true;
}

static void prepare_products(TcCompiled *s) {
    s->products_prepared = true;
    if (s->work_observed || !s->prepared || !s->dispatch_count) return;
    TcWorkEquation *rules = calloc(s->dispatch_count, sizeof *rules);
    if (!rules) return;
    for (size_t i = 0; i < s->dispatch_count; ++i) {
        const Dispatch *rule = &s->dispatch[i];
        const GroundPlan *p = &rule->plan;
        rules[i].input = rule->first_port;
        if (p->ports && p->takes == 1 && !p->reads && p->makes == 1 && !p->nchecks &&
            !rule->fresh && !p->build && p->flat_product == 1 && p->products[0].space == s->work) {
            rules[i].output = p->products[0].term;
            rules[i].locals = p->locals;
        }
    }
    s->product_count = tc_binary_plans(s->terms, rules, s->dispatch_count, &s->products);
    free(rules);
}

static TcProductStatus run_product(TcCompiled *s, size_t budget, size_t *spent) {
    const Occurrences *work = &s->space[s->work];
    if (work->count != 1) return TC_PRODUCT_ORDINARY;
    TcOccurrence at = work->items[0];
    const TcTerm *args;
    if (s->flat_occurrence == at) {
        if (s->flat_length != 4) return TC_PRODUCT_ORDINARY;
        args = s->flat_items;
    } else {
        TcNode node = s->terms->node[s->records[at - 1].value.term];
        if (node.kind != TC_EXPRESSION || node.length != 4) return TC_PRODUCT_ORDINARY;
        args = s->terms->item + node.start;
    }
    for (size_t i = 0; i < s->product_count; ++i) {
        const TcBinaryProduct *p = &s->products[i];
        if (args[0] != p->multiply) continue;
        TcTerm x = args[1], y = args[2], continuation = args[3], value = 0;
        if (!tc_binary_word_sized(s->terms, p, x) || !tc_binary_word_sized(s->terms, p, y))
            return TC_PRODUCT_ORDINARY;
        TcProductStatus status = tc_binary_product(s->terms, p, x, y, budget, &value, spent);
        if (status != TC_PRODUCT_COMPLETE) return status;
        s->flat_items[0] = p->returned;
        s->flat_items[1] = continuation;
        s->flat_items[2] = value;
        s->flat_length = 3;
        s->flat_occurrence = at;
        s->flat_residual = RESIDUAL_INTERPRET;
        s->records[at - 1].value.term = 0;
        s->last_rule = NULL;
        if (tc_terms_live(s->terms) >= s->collect_at && !collect(s)) return TC_PRODUCT_MEMORY;
        if (s->product_runs < UINT64_MAX) ++s->product_runs;
        s->product_firings = *spent > UINT64_MAX - s->product_firings ?
            UINT64_MAX : s->product_firings + *spent;
        return TC_PRODUCT_COMPLETE;
    }
    return TC_PRODUCT_ORDINARY;
}

static bool run_steps(TcCompiled *s, size_t budget, size_t *committed, bool bulk) {
    *committed = 0;
    if (!s->sealed || !s->active) return false;
    TcStoreOps ops = store_operations(s);
    TcTerm product_head = bulk && s->product_count == 1 ? s->products[0].multiply : 0;
    while (*committed < budget && s->space[s->work].count) {
        if (bulk && (!s->flat_occurrence || !product_head || s->flat_items[0] == product_head)) {
            size_t spent = 0;
            TcProductStatus status = run_product(s, budget - *committed, &spent);
            if (status == TC_PRODUCT_COMPLETE) { *committed += spent; continue; }
            if (status == TC_PRODUCT_MEMORY) return false;
            if (status == TC_PRODUCT_BUDGET) bulk = false;
        }
        TcDecision result = step_active(s, &ops);
        if (result == TC_DECIDED_DECLINED) return true;
        if (result != TC_DECIDED_ADMITTED) return false;
        ++*committed;
    }
    return true;
}

bool tc_compiled_run(TcCompiled *s, size_t budget, size_t *committed) {
    return run_steps(s, budget, committed, false);
}

bool tc_compiled_run_result(TcCompiled *s, size_t budget, size_t *committed) {
    if (!s->products_prepared && s->sealed && s->active) prepare_products(s);
    return run_steps(s, budget, committed, s->product_count && !s->capture_firings);
}

void tc_compiled_product_stats(const TcCompiled *s, uint64_t *regions, uint64_t *firings) {
    *regions = s->product_runs;
    *firings = s->product_firings;
}
