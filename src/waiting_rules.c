#include "waiting_rules.h"

#include "space.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct WaitingRule {
    CettaLook look;              /* what its last turn asked */
    Space *list;                 /* NULL once the list has ended */
    const TermUniverse *universe;
    AtomId row;                  /* NONE: the list is to be read anew */
    CettaCount copies;           /* of the row in the list */
    RuleMemory memory;
    WaitingRule *peer;           /* the next in its slot of the list */
    WaitingRule *next;           /* the next in the line */
    bool ready;                  /* it stands in the line */
    bool runs;                   /* it has its turn, */
    bool again;                  /* and is to have another */
    WaitingRule *outer;          /* whose turn waits meanwhile */
};

/* What a waiting list keeps beside its atoms: a record for each different row,
 * since equal rules are one another's. */
struct WaitingList {
    Space *home;
    WaitingRule **slots;
    uint32_t len, cap;
    WaitingRule *anew;           /* stands in the line where the rows changed
                                  * and nobody said which */
};

/* The rule whose turn it is on this thread. */
static _Thread_local WaitingRule *g_turn;

/* The rules that are ready, the longest first. */
static struct {
    CettaLeafLock lock;
    _Atomic(WaitingRule *) first;
    WaitingRule *last;
} g_line;

#define LINE_SECTION(name)                                                \
    CETTA_SCOPED_LEAF(name, &g_line.lock, CETTA_LEAF_RANK_LINE)

static void *waiting_alloc(size_t count, size_t size) {
    void *block = calloc(count, size);
    if (!block) {
        fputs("fatal: CeTTa waiting rules exhausted memory\n", stderr);
        abort();
    }
    return block;
}

/* ── The line (its lock is held) ────────────────────────────────────────── */

static void line_join(WaitingRule *rule) {
    if (rule->runs) {
        rule->again = true;
        return;
    }
    if (rule->ready)
        return;
    rule->ready = true;
    rule->next = NULL;
    if (g_line.last)
        g_line.last->next = rule;
    else
        atomic_store_explicit(&g_line.first, rule, memory_order_relaxed);
    g_line.last = rule;
}

static WaitingRule *line_leave(const TermUniverse *universe) {
    WaitingRule *before = NULL;
    WaitingRule *rule = atomic_load_explicit(&g_line.first, memory_order_relaxed);
    while (rule && rule->universe != universe) {
        before = rule;
        rule = rule->next;
    }
    if (!rule)
        return NULL;
    if (before)
        before->next = rule->next;
    else
        atomic_store_explicit(&g_line.first, rule->next, memory_order_relaxed);
    if (g_line.last == rule)
        g_line.last = before;
    rule->next = NULL;
    rule->ready = false;
    return rule;
}

/* ── The rules of a list (the line's lock is held) ──────────────────────── */

static uint32_t row_slot(AtomId row, uint32_t cap) {
    return (uint32_t)(((uint64_t)row * UINT64_C(0x9E3779B97F4A7C15)) >> 32u) & (cap - 1u);
}

static WaitingRule *rule_new(Space *list, AtomId row) {
    WaitingRule *rule = waiting_alloc(1u, sizeof(*rule));
    rule->look.rule = rule;
    rule->list = list;
    rule->universe = rule->memory.universe = list->native.universe;
    rule->memory.rule = row;
    rule->row = row;
    return rule;
}

static WaitingRule *rule_find(const struct WaitingList *rules, AtomId row) {
    WaitingRule *rule = rules->cap ? rules->slots[row_slot(row, rules->cap)] : NULL;
    while (rule && rule->row != row)
        rule = rule->peer;
    return rule;
}

static WaitingRule *rule_add(Space *list, AtomId row) {
    struct WaitingList *rules = list->rules;
    if (rules->len == rules->cap) {
        uint32_t cap = rules->cap ? rules->cap * 2u : 8u;
        WaitingRule **slots = waiting_alloc(cap, sizeof(*slots));
        for (uint32_t i = 0u; i < rules->cap; i++)
            for (WaitingRule *rule = rules->slots[i], *peer; rule; rule = peer) {
                peer = rule->peer;
                rule->peer = slots[row_slot(rule->row, cap)];
                slots[row_slot(rule->row, cap)] = rule;
            }
        free(rules->slots);
        rules->slots = slots;
        rules->cap = cap;
    }
    WaitingRule *rule = rule_new(list, row);
    WaitingRule **slot = &rules->slots[row_slot(row, rules->cap)];
    rule->peer = *slot;
    *slot = rule;
    rules->len++;
    return rule;
}

static void rule_remove(WaitingRule *rule) {
    struct WaitingList *rules = rule->list->rules;
    WaitingRule **at = &rules->slots[row_slot(rule->row, rules->cap)];
    while (*at != rule)
        at = &(*at)->peer;
    *at = rule->peer;
    rules->len--;
}

/* RULE, which no list and no line has any more. */
static void rule_free(WaitingRule *rule) {
    space_look_end(&rule->look);
    rule_memory_free(&rule->memory);
    free(rule);
}

/* ── Lists ──────────────────────────────────────────────────────────────── */

Space *space_waiting_home(const Space *s) {
    return s && s->rules ? s->rules->home : NULL;
}

Space *space_waiting_list(Space *s, TermUniverse *universe) {
    Space *list = atomic_load_explicit(&s->waiting, memory_order_acquire);
    if (list)
        return list;
    list = waiting_alloc(1u, sizeof(*list));
    space_init_with_universe(list, universe);
    list->rules = waiting_alloc(1u, sizeof(*list->rules));
    list->rules->home = s;
    list->rules->anew = rule_new(list, CETTA_ATOM_ID_NONE);
    Space *other = NULL;
    if (atomic_compare_exchange_strong_explicit(&s->waiting, &other, list,
                                                memory_order_acq_rel,
                                                memory_order_acquire))
        return list;
    space_free(list);
    free(list);
    return other;
}

void space_waiting_told(Space *list, AtomId row, int64_t delta) {
    struct WaitingList *rules = list->rules;
    LINE_SECTION(line);
    if (row == CETTA_ATOM_ID_NONE || delta == 0) {
        line_join(rules->anew);
        return;
    }
    WaitingRule *rule = rule_find(rules, row);
    if (delta > 0) {
        if (!rule)
            rule = rule_add(list, row);
        rule->copies += (CettaCount)delta;
        line_join(rule);
    } else if (rule) {
        CettaCount gone = (CettaCount)-delta;
        rule->copies -= gone < rule->copies ? gone : rule->copies;
        /* Its next turn lets it go. */
        if (rule->copies == 0u)
            line_join(rule);
    }
}

/* The rows of LIST changed and nobody said which. */
static void list_read(Space *list) {
    struct WaitingList *rules = list->rules;
    CETTA_SCOPED_SPACE_OBSERVE(reading, list);
    CettaIndex len = space_length64(list);
    AtomId *rows = waiting_alloc((size_t)len + 1u, sizeof(*rows));
    for (CettaIndex i = 0u; i < len; i++)
        rows[i] = space_get_atom_id_at64(list, i);
    {
        LINE_SECTION(line);
        for (uint32_t i = 0u; i < rules->cap; i++)
            for (WaitingRule *rule = rules->slots[i]; rule; rule = rule->peer)
                rule->copies = 0u;
        for (CettaIndex i = 0u; i < len; i++) {
            if (rows[i] == CETTA_ATOM_ID_NONE)
                continue;
            WaitingRule *rule = rule_find(rules, rows[i]);
            if (!rule) {
                rule = rule_add(list, rows[i]);
                line_join(rule);
            }
            rule->copies++;
        }
        for (uint32_t i = 0u; i < rules->cap; i++)
            for (WaitingRule *rule = rules->slots[i]; rule; rule = rule->peer)
                if (rule->copies == 0u)
                    line_join(rule);
    }
    free(rows);
}

/* What a rule asked may be let go of only by who holds nothing, so each rule
 * of a list that ends has one more turn. */
static void list_end(Space *list) {
    struct WaitingList *rules = list->rules;
    {
        LINE_SECTION(line);
        for (uint32_t i = 0u; i < rules->cap; i++)
            for (WaitingRule *rule = rules->slots[i]; rule; rule = rule->peer) {
                rule->list = NULL;
                line_join(rule);
            }
        rules->anew->list = NULL;
        line_join(rules->anew);
    }
    free(rules->slots);
    free(rules);
    list->rules = NULL;
}

void space_waiting_end(Space *s) {
    if (s->rules)
        list_end(s);
    Space *list = atomic_load_explicit(&s->waiting, memory_order_acquire);
    if (!list)
        return;
    atomic_store_explicit(&s->waiting, NULL, memory_order_relaxed);
    space_free(list);
    free(list);
}

bool space_waiting_keeps(const Space *s, SpaceLookVisit visit, void *context) {
    const Space *list = atomic_load_explicit(&s->waiting, memory_order_acquire);
    if (!list)
        return false;
    LINE_SECTION(line);
    bool ready = list->rules->anew->ready;
    for (uint32_t i = 0u; !ready && i < list->rules->cap; i++)
        for (WaitingRule *rule = list->rules->slots[i]; !ready && rule;
             rule = rule->peer) {
            /* It gets no turn meanwhile, so what it asked stays. */
            ready = rule->ready || rule->runs ||
                !space_look_each_space(&rule->look, visit, context);
        }
    return ready;
}

/* ── Turns ──────────────────────────────────────────────────────────────── */

bool waiting_rules_ready(void) {
    return atomic_load_explicit(&g_line.first, memory_order_acquire) != NULL;
}

WaitingRule *waiting_rule_next(const TermUniverse *universe) {
    for (;;) {
        WaitingRule *rule;
        bool over = false;
        {
            LINE_SECTION(line);
            rule = line_leave(universe);
            if (!rule)
                return NULL;
            over = !rule->list ||
                (rule->row != CETTA_ATOM_ID_NONE && rule->copies == 0u);
            if (over && rule->list)
                rule_remove(rule);
            rule->runs = !over && rule->row != CETTA_ATOM_ID_NONE;
            rule_memory_turn(&rule->memory);
        }
        if (over) {
            rule_free(rule);
        } else if (rule->row == CETTA_ATOM_ID_NONE) {
            list_read(rule->list);
        } else {
            space_look_end(&rule->look);
            rule->look.rule = rule;
            rule->outer = g_turn;
            g_turn = rule;
            return rule;
        }
    }
}

WaitingRule *waiting_rule_turn(const Space *list) {
    return g_turn && g_turn->list == list ? g_turn : NULL;
}

Space *waiting_rule_list(const WaitingRule *rule) {
    return rule->list;
}

AtomId waiting_rule_row(const WaitingRule *rule) {
    return rule->row;
}

CettaLook *waiting_rule_look(WaitingRule *rule) {
    return &rule->look;
}

RuleMemory *waiting_rule_memory(WaitingRule *rule) {
    return &rule->memory;
}

void waiting_rule_wake(WaitingRule *rule) {
    LINE_SECTION(line);
    line_join(rule);
}

void waiting_rule_done(WaitingRule *rule) {
    g_turn = rule->outer;
    LINE_SECTION(line);
    rule->runs = false;
    if (rule->again) {
        rule->again = false;
        line_join(rule);
    }
}

void space_waiting_storage_census(const Space *s, CettaStorageCensus *c) {
    const Space *list = atomic_load_explicit(&s->waiting, memory_order_acquire);
    if (list && cetta_storage_object(c, list, sizeof(*list), CETTA_STORAGE_BLOCK))
        space_storage_census(list, c);
    const struct WaitingList *rules = s->rules;
    if (!rules || !cetta_storage_object(c, rules, sizeof(*rules), CETTA_STORAGE_BLOCK))
        return;
    cetta_storage_array(c, rules->slots, rules->cap, sizeof(*rules->slots), 0u);
    cetta_storage_object(c, rules->anew, sizeof(*rules->anew), CETTA_STORAGE_BLOCK);
    for (uint32_t i = 0u; i < rules->cap; i++)
        for (const WaitingRule *rule = rules->slots[i]; rule; rule = rule->peer) {
            cetta_storage_object(c, rule, sizeof(*rule), CETTA_STORAGE_BLOCK);
            rule_memory_storage_census(&rule->memory, c);
        }
}

void waiting_rules_forget(const TermUniverse *universe) {
    for (;;) {
        WaitingRule *rule;
        {
            LINE_SECTION(line);
            rule = line_leave(universe);
        }
        if (!rule)
            return;
        rule_free(rule);
    }
}
