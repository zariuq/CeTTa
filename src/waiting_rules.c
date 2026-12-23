#include "waiting_rules.h"

#include "space.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct WaitingRule {
    CettaLook look;              /* what its last turn asked */
    Space *list;                 /* NULL once the list has ended */
    WaitingLine *line;
    AtomId row;                  /* NONE: the list is to be read anew */
    CettaCount copies;           /* of the row in the list */
    RuleMemory memory;
    WaitingRule *peer;           /* the next in its slot of the list */
    bool filed;                  /* it stands in such a slot */
    uint64_t since;              /* its number: who has waited longer has less */
    WaitingRule *behind;         /* the first of those who stand behind it, */
    WaitingRule *beside;         /* and the next who stands behind the same */
    bool ready;                  /* it stands in the line */
    bool runs;                   /* somebody has taken it from there, */
    bool again;                  /* and it is to have another turn */
    bool at_home;                /* where its first transform found its space */
};

/* The rules of a program that are ready: the first has waited longest, and so has
 * each of those who stand behind it, longer than who stands behind them. */
struct WaitingLine {
    CettaLeafLock lock;
    _Atomic(WaitingRule *) first;
    uint64_t len;
    uint64_t numbers;            /* given so far */
    WaitingAnnounce announce;
    void *context;
};

/* What a waiting list keeps beside its atoms: a record for each different row,
 * since equal rules are one another's. */
struct WaitingList {
    Space *home;
    WaitingLine *line;
    WaitingRule **slots;
    uint32_t len, cap;
    WaitingRule *anew;           /* stands in the line where the rows changed
                                  * and nobody said which */
};

/* The turn on this thread. */
static _Thread_local WaitingTurn *g_turn;

#define LINE_SECTION(name, line)                                          \
    CETTA_SCOPED_LEAF(name, &(line)->lock, CETTA_LEAF_RANK_LINE)

static void *waiting_alloc(size_t count, size_t size) {
    void *block = calloc(count, size);
    if (!block) {
        fputs("fatal: CeTTa waiting rules exhausted memory\n", stderr);
        abort();
    }
    return block;
}

/* ── The line (its lock is held) ────────────────────────────────────────── */

static WaitingLine *line_of(TermUniverse *universe) {
    WaitingLine *line = atomic_load_explicit(&universe->waiting, memory_order_acquire);
    if (line)
        return line;
    WaitingLine *made = waiting_alloc(1u, sizeof(*made));
    if (atomic_compare_exchange_strong_explicit(&universe->waiting, &line, made,
                                                memory_order_acq_rel,
                                                memory_order_acquire))
        return made;
    free(made);
    return line;
}

static WaitingRule *line_first(const WaitingLine *line) {
    return atomic_load_explicit(&line->first, memory_order_relaxed);
}

/* One of two who stand behind nobody comes to stand behind the other. */
static WaitingRule *line_up(WaitingRule *a, WaitingRule *b) {
    if (!a || !b)
        return a ? a : b;
    WaitingRule *first = b->since < a->since ? b : a;
    WaitingRule *second = first == a ? b : a;
    second->beside = first->behind;
    first->behind = second;
    return first;
}

static void line_join(WaitingRule *rule) {
    WaitingLine *line = rule->line;
    if (rule->runs) {
        rule->again = true;
        return;
    }
    if (rule->ready)
        return;
    rule->ready = true;
    line->len++;
    atomic_store_explicit(&line->first, line_up(line_first(line), rule),
                          memory_order_relaxed);
    if (line->announce)
        line->announce(line->context);
}

/* The first leaves.  Those who stood behind it line up two and two, and then all. */
static WaitingRule *line_leave(WaitingLine *line) {
    WaitingRule *rule = line_first(line);
    if (!rule)
        return NULL;
    WaitingRule *pairs = NULL, *next;
    for (WaitingRule *one = rule->behind; one; one = next) {
        WaitingRule *other = one->beside;
        next = other ? other->beside : NULL;
        one->beside = NULL;
        if (other)
            other->beside = NULL;
        one = line_up(one, other);
        one->beside = pairs;
        pairs = one;
    }
    WaitingRule *first = NULL;
    for (; pairs; pairs = next) {
        next = pairs->beside;
        pairs->beside = NULL;
        first = line_up(first, pairs);
    }
    atomic_store_explicit(&line->first, first, memory_order_relaxed);
    line->len--;
    rule->behind = NULL;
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
    rule->line = list->rules->line;
    rule->since = ++rule->line->numbers;
    rule->memory.universe = list->native.universe;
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
    rule->filed = true;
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
    rule->filed = false;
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
    list->rules->line = line_of(universe);
    {
        LINE_SECTION(line, list->rules->line);
        list->rules->anew = rule_new(list, CETTA_ATOM_ID_NONE);
    }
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
    LINE_SECTION(line, rules->line);
    if (row == CETTA_ATOM_ID_NONE || delta == 0) {
        line_join(rules->anew);
        return;
    }
    WaitingRule *rule = rule_find(rules, row);
    if (delta > 0) {
        /* A number is given again: this is another rule than one that has gone. */
        if (rule && rule->copies == 0u) {
            rule_remove(rule);
            rule = NULL;
        }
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
        LINE_SECTION(line, rules->line);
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
        LINE_SECTION(line, rules->line);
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
    LINE_SECTION(line, list->rules->line);
    bool ready = list->rules->anew->ready || list->rules->anew->runs;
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

bool waiting_rules_ready(const TermUniverse *universe) {
    const WaitingLine *line = universe
        ? atomic_load_explicit(&universe->waiting, memory_order_acquire) : NULL;
    return line && atomic_load_explicit(&line->first, memory_order_acquire);
}

/* RULE is done, and stands in the line again if it was told of something. */
static void rule_rests(WaitingRule *rule) {
    LINE_SECTION(section, rule->line);
    rule->runs = false;
    if (rule->again) {
        rule->again = false;
        rule->since = ++rule->line->numbers;
        line_join(rule);
    }
}

bool waiting_turn_begin(WaitingTurn *turn, const TermUniverse *universe) {
    *turn = (WaitingTurn){0};
    while (waiting_rules_ready(universe)) {
        WaitingLine *line = atomic_load_explicit(&universe->waiting, memory_order_acquire);
        WaitingRule *rule;
        bool over = false;
        {
            LINE_SECTION(section, line);
            rule = line_leave(line);
            if (!rule)
                return false;
            /* Told of something meanwhile, it does not stand in the line. */
            rule->runs = true;
            over = !rule->list ||
                (rule->row != CETTA_ATOM_ID_NONE && rule->copies == 0u);
            if (over && rule->list && rule->filed)
                rule_remove(rule);
            rule_memory_turn(&rule->memory);
        }
        if (over) {
            rule_free(rule);
        } else if (rule->row == CETTA_ATOM_ID_NONE) {
            list_read(rule->list);
            rule_rests(rule);
        } else {
            space_look_end(&rule->look);
            rule->look.rule = rule;
            *turn = (WaitingTurn){.rule = rule, .outer = g_turn};
            g_turn = turn;
            return true;
        }
    }
    return false;
}

void waiting_turn_end(WaitingTurn *turn) {
    WaitingRule *rule = turn->rule;
    if (!rule)
        return;
    turn->rule = NULL;
    g_turn = turn->outer;
    rule_rests(rule);
}

WaitingTurn *waiting_turn_of(const Space *list) {
    return g_turn && g_turn->rule->list == list ? g_turn : NULL;
}

void waiting_rules_announce(TermUniverse *universe, WaitingAnnounce announce,
                            void *context) {
    WaitingLine *line = line_of(universe);
    LINE_SECTION(section, line);
    line->announce = announce;
    line->context = context;
    for (uint64_t i = 0u; announce && i < line->len; i++)
        announce(context);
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

bool waiting_rule_moves(WaitingRule *rule, const Space *at) {
    bool home = space_waiting_home(rule->list) == at;
    bool moves = rule->at_home && !home;
    rule->at_home = home;
    return moves;
}

void waiting_rule_wake(WaitingRule *rule) {
    LINE_SECTION(section, rule->line);
    line_join(rule);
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

WaitingLine *waiting_rules_leave(TermUniverse *universe) {
    return atomic_exchange_explicit(&universe->waiting, NULL, memory_order_acq_rel);
}

void waiting_rules_forget(WaitingLine *line) {
    while (line) {
        WaitingRule *rule;
        {
            LINE_SECTION(section, line);
            rule = line_leave(line);
        }
        if (!rule)
            break;
        rule_free(rule);
    }
    free(line);
}
