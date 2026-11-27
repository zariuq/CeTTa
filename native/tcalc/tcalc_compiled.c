#include "tcalc_compiled.h"
#include "tcalc_pool.h"
#include "tcalc_records.h"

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
    Occurrences rows;
    bool occupied;
} Bucket;

typedef struct {
    uint32_t space;
    TcTerm term;
} Placed;

typedef struct {
    Placed value;
    size_t position, by_head, by_first;
} Row;

typedef struct {
    Placed *ports, *products;
    TcCheck *checks;
    uint32_t takes, reads, makes, nchecks, locals;
    uint32_t flat_product; /* one-based product index */
    bool build;
} GroundPlan;

typedef struct {
    TcTerm head, first;
    uint32_t rule, fresh;
    TcAsk ask;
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
    Row *rows;
    size_t row_count, row_capacity;
    Occurrences free_rows;
    Dispatch *dispatch;
    size_t dispatch_count, dispatch_capacity;
    HeadRules *head_rules;
    size_t head_count;
    RuleRange *keyed_rules;
    size_t keyed_capacity;
    Occurrences takes;
    Placed *makes;
    size_t nmake, make_capacity;
    TcTerm *bindings;
    size_t binding_capacity;
    uint32_t *trail;
    size_t trail_capacity, trail_count;
    Occurrences selection;
    TcTerm *flat_items;
    uint32_t flat_length;
    TcOccurrence flat_row;
    RecentExpression recent[TC_RECENT_EXPRESSIONS];
    size_t saved;
    uint64_t fresh, saved_fresh;
    size_t pinned, collect_at;
    uint64_t epoch;
    const char *last_rule;
    bool sealed, active, work_observed;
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

static bool room(Occurrences *rows, size_t count) {
    void *p = grow(rows->items, &rows->capacity, count, sizeof *rows->items);
    if (!p && count) return false;
    rows->items = p;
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
    for (size_t i = 0; i < s->bucket_capacity; ++i) free(s->buckets[i].rows.items);
    free(s->space);
    free(s->buckets);
    free(s->rows);
    free(s->free_rows.items);
    for (size_t i = 0; i < s->dispatch_count; ++i) {
        free(s->dispatch[i].plan.ports);
        free(s->dispatch[i].plan.products);
        free(s->dispatch[i].plan.checks);
    }
    free(s->dispatch);
    free(s->head_rules);
    free(s->keyed_rules);
    free(s->takes.items);
    free(s->makes);
    free(s->bindings);
    free(s->trail);
    free(s->selection.items);
    free(s->flat_items);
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

static Key row_key(const TcCompiled *s, Placed value) {
    return (Key){value.space, head_of(s->terms, value.term), first_of(s->terms, value.term)};
}

static bool put(TcCompiled *s, Placed value) {
    Key key = row_key(s, value);
    if (key.space == s->work && !s->work_observed) key.head = key.first = 0;
    Occurrences *space = s->space + key.space;
    if (!room(space, space->count + 1)) return false;
    if (key.head) {
        Bucket *all = bucket(s, (Key){key.space, key.head, 0}, true);
        if (!all || !room(&all->rows, all->rows.count + 1)) return false;
    }
    if (key.head && key.first) {
        Bucket *exact = bucket(s, key, true);
        if (!exact || !room(&exact->rows, exact->rows.count + 1)) return false;
    }
    TcOccurrence id;
    if (s->free_rows.count) {
        id = s->free_rows.items[--s->free_rows.count];
    } else {
        void *rows = grow(s->rows, &s->row_capacity, s->row_count + 1, sizeof *s->rows);
        if (!rows || !room(&s->free_rows, s->row_count + 1)) {
            if (rows) s->rows = rows;
            return false;
        }
        s->rows = rows;
        id = ++s->row_count;
    }
    Row *row = s->rows + id - 1;
    *row = (Row){.value = value, .position = space->count};
    space->items[space->count++] = id;
    if (key.head) {
        Bucket *all = bucket(s, (Key){key.space, key.head, 0}, false);
        row->by_head = all->rows.count;
        all->rows.items[all->rows.count++] = id;
    }
    if (key.head && key.first) {
        Bucket *exact = bucket(s, key, false);
        row->by_first = exact->rows.count;
        exact->rows.items[exact->rows.count++] = id;
    }
    return true;
}

static Row *drop_index(TcCompiled *s, Occurrences *rows, size_t position) {
    TcOccurrence tail = rows->items[--rows->count];
    rows->items[position] = tail;
    return s->rows + tail - 1;
}

static void remove_row(TcCompiled *s, TcOccurrence id) {
    Row *row = s->rows + id - 1;
    Key key = row_key(s, row->value);
    if (key.space == s->work && !s->work_observed) key.head = key.first = 0;
    drop_index(s, &s->space[key.space], row->position)->position = row->position;
    if (key.head) {
        Bucket *all = bucket(s, (Key){key.space, key.head, 0}, false);
        drop_index(s, &all->rows, row->by_head)->by_head = row->by_head;
    }
    if (key.head && key.first) {
        Bucket *exact = bucket(s, key, false);
        drop_index(s, &exact->rows, row->by_first)->by_first = row->by_first;
    }
    row->value.term = 0;
    if (id == s->flat_row) {
        s->flat_row = 0;
        s->flat_length = 0;
    }
    s->free_rows.items[s->free_rows.count++] = id;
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
        Occurrences *rows = s->space + i;
        size_t keep = i == s->retained ? (accepted ? rows->count : s->saved) : 0;
        while (rows->count > keep) remove_row(s, rows->items[rows->count - 1]);
    }
    if (!accepted) s->fresh = s->saved_fresh;
    s->active = false;
}

size_t tc_compiled_count(const TcCompiled *s, uint32_t space) {
    return space < s->spaces ? s->space[space].count : 0;
}

size_t tc_compiled_rule_count(const TcCompiled *s) {
    return s->dispatch_count;
}

uint64_t tc_compiled_epoch(const TcCompiled *s) { return s->epoch; }

static TcTerm row_term(TcCompiled *s, TcOccurrence id) {
    if (id == s->flat_row) return tc_expression(s->terms, s->flat_items, s->flat_length);
    return s->rows[id - 1].value.term;
}

TcTerm tc_compiled_at(TcCompiled *s, uint32_t space, size_t index) {
    if (index >= tc_compiled_count(s, space)) return 0;
    return row_term(s, s->space[space].items[index]);
}

TcTerm tc_compiled_find(TcCompiled *s, uint32_t space, TcTerm head, TcTerm first) {
    Bucket *entry = bucket(s, (Key){space, head, first}, false);
    if (!entry || !entry->rows.count) return 0;
    return s->rows[entry->rows.items[0] - 1].value.term;
}

size_t tc_compiled_count_head(TcCompiled *s, uint32_t space, TcTerm head) {
    Bucket *entry = bucket(s, (Key){space, head, 0}, false);
    return entry ? entry->rows.count : 0;
}

TcTerm tc_compiled_at_head(TcCompiled *s, uint32_t space, TcTerm head, size_t index) {
    Bucket *entry = bucket(s, (Key){space, head, 0}, false);
    if (!entry || index >= entry->rows.count) return 0;
    return s->rows[entry->rows.items[index] - 1].value.term;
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
        if (check.kind == TC_CHECK_ABSENT || check.kind == TC_CHECK_COUNT || check.kind == TC_CHECK_CENSUS) {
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
        .rule = id, .fresh = fresh, .ask = ask,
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
        s->flat_items = malloc((size_t)flat_length * sizeof *s->flat_items);
        if (!s->flat_items) return false;
    }
    s->sealed = true;
    s->pinned = tc_terms_extent(s->terms);
    s->collect_at = s->pinned + TC_COLLECTION_SLACK;
    return true;
}

typedef struct {
    const Occurrences *rows;
    size_t index;
} Cursor;

static TcStoreStatus open_rows(void *context, const TcTerms *terms, TcTerm probe, void **out) {
    TcCompiled *s = context;
    if (!placement_ok(s, probe)) return TC_STORE_INVALIDATED;
    Key key = row_key(s, unbox(s, probe));
    if (key.space >= s->spaces) return TC_STORE_INVALIDATED;
    Cursor *cursor = calloc(1, sizeof *cursor);
    if (!cursor) return TC_STORE_NO_MEMORY;
    if (!key.head) {
        cursor->rows = s->space + key.space;
    } else {
        if (!tc_ground(terms, key.first)) key.first = 0;
        Bucket *found = bucket(s, key, false);
        if (found) cursor->rows = &found->rows;
    }
    *out = cursor;
    return TC_STORE_ROW;
}

static TcStoreStatus next_row(void *context, TcOccurrence *occ) {
    Cursor *cursor = context;
    if (!cursor->rows || cursor->index == cursor->rows->count) return TC_STORE_END;
    *occ = cursor->rows->items[cursor->index++];
    return TC_STORE_ROW;
}

static TcStoreStatus import_row(void *context, TcDecideScope *scope, TcTerms *terms,
                                TcOccurrence id, TcTerm *out) {
    (void)scope;
    TcCompiled *s = context;
    if (terms != s->terms || !id || id > s->row_count ||
        (id != s->flat_row && !s->rows[id - 1].value.term))
        return TC_STORE_INVALIDATED;
    *out = tc_compiled_placement(s, s->rows[id - 1].value.space, row_term(s, id));
    return *out ? TC_STORE_ROW : TC_STORE_NO_MEMORY;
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
    size_t count = s->row_count - s->free_rows.count + s->flat_length;
    TcTerm *roots = malloc((count ? count : 1) * sizeof *roots);
    if (!roots) return false;
    size_t write = 0;
    for (size_t i = 0; i < s->row_count; ++i)
        if (s->rows[i].value.term) roots[write++] = s->rows[i].value.term;
    for (uint32_t i = 0; i < s->flat_length; ++i) roots[write++] = s->flat_items[i];
    size_t used = 0, capacity = 128;
    for (size_t i = 0; i < s->bucket_capacity; ++i)
        if (s->buckets[i].rows.count) ++used;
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
        if (old->rows.count) *bucket_at(table, capacity, old->key) = *old;
        else free(old->rows.items);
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

static TcTerm make_ground(TcCompiled *s, TcTerm pattern, const Construction *make) {
    TcTerms *t = s->terms;
    TcNode p = t->node[pattern];
    if (p.ground && !make) return pattern;
    if (p.kind == TC_LOCAL) return s->bindings[(size_t)p.value];
    if (p.kind != TC_EXPRESSION) return pattern;
    TcBinderTag tag = make ? tc_binder_tag(t, pattern) : TC_SYNTAX;
    if (tag == TC_BINDER_BUILD_FRESH)
        return tc_binder_make(make->binder, pattern, make->first_fresh, make->fresh);
    uint32_t count = p.length;
    TcTerm small[16];
    TcTerm *items = count <= 16 ? small : malloc((size_t)count * sizeof *items);
    if (!items) return 0;
    bool ok = true;
    for (uint32_t i = 0; i < count && ok; ++i) {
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

static bool probe_ground(TcCompiled *s, Placed value, const Occurrences **rows) {
    Key key = row_key(s, value);
    if (!key.head) {
        *rows = s->space + key.space;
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
    *rows = found ? &found->rows : NULL;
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
            const Occurrences *rows = NULL;
            Placed pattern = unbox(s, check.left);
            if (!probe_ground(s, pattern, &rows)) return TC_DECIDED_NO_MEMORY;
            for (size_t j = 0; rows && j < rows->count; ++j) {
                TcTerm value = s->rows[rows->items[j] - 1].value.term;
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
    const Occurrences *rows = NULL;
    if (!probe_ground(s, pattern, &rows)) return TC_DECIDED_NO_MEMORY;
    for (size_t i = 0; rows && i < rows->count; ++i) {
        TcOccurrence id = rows->items[i];
        bool distinct = true;
        for (size_t j = 0; j < leg && j < plan->takes; ++j)
            if (id == s->selection.items[j]) { distinct = false; break; }
        if (!distinct) continue;
        size_t undo_to = s->trail_count;
        if (match_ground(s, pattern.term, s->rows[id - 1].value.term)) {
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
    memset(s->bindings, 0, (size_t)plan->locals * sizeof *s->bindings);
    TcTerm pattern = plan->ports[0].term;
    if (work == s->flat_row && s->terms->node[pattern].head) {
        const TcTerms *t = s->terms;
        const TcNode p = t->node[pattern];
        if (p.length != s->flat_length || p.head != s->flat_items[0]) return TC_DECIDED_DECLINED;
        for (uint32_t i = 1; i < p.length; ++i)
            if (!match_ground(s, t->item[p.start + i], s->flat_items[i]))
                return TC_DECIDED_DECLINED;
    } else {
        TcTerm value = row_term(s, work);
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
        s->flat_items[0] = p.head;
        for (uint32_t i = 1; i < p.length; ++i) {
            TcTerm value = make_ground(s, t->item[p.start + i], make);
            if (!value) return TC_DECIDED_NO_MEMORY;
            s->flat_items[i] = value;
        }
        s->flat_length = p.length;
        s->flat_row = work;
        s->rows[work - 1].value.term = 0;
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
    s->last_rule = rule->name;
    if (tc_terms_live(s->terms) >= s->collect_at && !collect(s)) return TC_DECIDED_HOST_ERROR;
    return TC_DECIDED_ADMITTED;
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
            result = tc_find_firing(s->program, rule->rule, &how, ops, &work);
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
            s->rows[work - 1].value = s->makes[0];
            s->flat_row = 0;
            s->flat_length = 0;
            s->fresh += rule->fresh;
            return mark_firing(s, rule);
        }
        for (size_t j = 0; j < s->takes.count; ++j) remove_row(s, s->takes.items[j]);
        for (size_t j = 0; j < s->nmake; ++j)
            if (!put(s, s->makes[j])) return TC_DECIDED_HOST_ERROR;
        s->fresh += rule->fresh;
        return mark_firing(s, rule);
    }
    return TC_DECIDED_DECLINED;
}

TcDecision tc_compiled_step(TcCompiled *s) {
    if (!s->sealed || !s->active) return TC_DECIDED_STORE_REFUSED;
    const TcStoreOps ops = {.store = s, .open = open_rows, .next = next_row, .close = free,
                            .import = import_row, .commit = stage};
    const Occurrences *work = s->space + s->work;
    for (size_t i = 0; i < work->count; ++i) {
        TcOccurrence at = work->items[i];
        TcTerm value = s->rows[at - 1].value.term;
        TcTerm head = at == s->flat_row ? s->flat_items[0] : head_of(s->terms, value);
        TcDecision result = TC_DECIDED_DECLINED;
        if (head && head < s->head_count) {
            const HeadRules *rules = s->head_rules + head;
            if (rules->keyed) {
                TcTerm arg = at == s->flat_row ?
                    (s->flat_length > 1 ? s->flat_items[1] : 0) : first_of(s->terms, value);
                TcTerm first = head_of(s->terms, arg);
                if (first) result = try_rules(s, &ops, at,
                    *keyed_at(s->keyed_rules, s->keyed_capacity, head, first));
            }
            if (result == TC_DECIDED_DECLINED) result = try_rules(s, &ops, at, rules->ordinary);
        }
        if (result == TC_DECIDED_DECLINED)
            result = try_rules(s, &ops, at, s->head_rules[0].ordinary);
        if (result != TC_DECIDED_DECLINED) return result;
    }
    return TC_DECIDED_DECLINED;
}

const char *tc_compiled_last_rule(const TcCompiled *s) { return s->last_rule; }

bool tc_compiled_run(TcCompiled *s, size_t budget, size_t *committed) {
    *committed = 0;
    if (!s->sealed || !s->active) return false;
    while (*committed < budget && s->space[s->work].count) {
        TcDecision result = tc_compiled_step(s);
        if (result == TC_DECIDED_DECLINED) return true;
        if (result != TC_DECIDED_ADMITTED) return false;
        ++*committed;
    }
    return true;
}
