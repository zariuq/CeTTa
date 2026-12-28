#include "waiting_rules.h"

#include "space.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef WaitingPlace Place;

struct WaitingRule {
    Place place;                 /* first: among those of its list that are ready */
    CettaLook look;              /* what its last turn asked */
    Space *list;                 /* NULL once the list has ended */
    WaitingLine *line;
    AtomId row;                  /* NONE: the list is to be read anew */
    CettaCount copies;           /* of the row in the list */
    RuleMemory memory;
    WaitingRule *peer;           /* the next in its slot of the list */
    bool gone;                   /* the row has left: a turn, and it is freed */
    bool runs;                   /* somebody has given it its turn, */
    bool looks;                  /* it is one of those of its list that look, */
    bool again;                  /* and it is to have another turn */
    bool shares;                 /* it looks beside others who do */
    bool at_home;                /* its first transform names the space of its list, or
                                  * has, and then it goes where that name goes */
};

/* What a waiting list keeps beside its atoms: a record for each different row,
 * since equal rules are one another's. */
struct WaitingList {
    Place place;                 /* first: in the line, with its first rule's number,
                                  * as long as that rule may have its turn */
    Place *ready;                /* its rules that are ready */
    uint32_t looking;            /* how many of its rules look now, */
    bool alone;                  /* and whether that is one that shares with none */
    Space *list, *home;
    WaitingLine *line;
    struct WaitingList *next, **link;    /* among the lists of the program */
    WaitingRule **slots;
    uint32_t len, cap;
    WaitingRule *anew;           /* ready where the rows changed and nobody said
                                  * which */
    uint32_t holds;              /* space_waiting_hold */
};

/* Whose turn is next in a program. */
struct WaitingLine {
    CettaLeafLock lock;
    Place *lists;                /* where a rule may have its turn, */
    Place *work;                 /* what rules have left to be done, */
    Place *ended;                /* and the rules whose list has ended */
    _Atomic uint64_t len;        /* how many stand there */
    uint64_t numbers;            /* given so far */
    WaitingAnnounce announce;
    void *context;
    struct WaitingList *all;     /* the lists of the program */
};

/* The turn on this thread. */
static _Thread_local WaitingTurn *g_turn;
/* waiting_rules_left_at */
static _Thread_local const Space *g_left_at;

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

/* Of two who stand behind nobody the one who has waited longer; the other stands
 * behind it now. */
static Place *line_up(Place *a, Place *b) {
    if (!a || !b)
        return a ? a : b;
    Place *first = b->since < a->since ? b : a;
    Place *second = first == a ? b : a;
    second->beside = first->behind;
    if (second->beside)
        second->beside->at = &second->beside;
    second->at = &first->behind;
    first->behind = second;
    return first;
}

static void place_take(Place **first, Place *place) {
    *first = line_up(*first, place);
    (*first)->at = first;
}

/* PLACE is left.  Those who stood behind it line up two and two, and then all. */
static void place_leave(Place **first, Place *place) {
    *place->at = place->beside;
    if (place->beside)
        place->beside->at = place->at;
    Place *pairs = NULL, *next;
    for (Place *one = place->behind; one; one = next) {
        Place *other = one->beside;
        next = other ? other->beside : NULL;
        one->beside = NULL;
        if (other)
            other->beside = NULL;
        one = line_up(one, other);
        one->beside = pairs;
        pairs = one;
    }
    Place *rest = NULL;
    for (; pairs; pairs = next) {
        next = pairs->beside;
        pairs->beside = NULL;
        rest = line_up(rest, pairs);
    }
    place->behind = place->beside = NULL;
    place->at = NULL;
    *first = line_up(*first, rest);
    if (*first)
        (*first)->at = first;
}

static WaitingRule *rule_at(Place *place) {
    return (WaitingRule *)place;
}

static void line_counts(WaitingLine *line, bool more) {
    atomic_fetch_add_explicit(&line->len, more ? 1u : UINT64_MAX, memory_order_acq_rel);
    if (more && line->announce)
        line->announce(line->context);
}

/* RULES stands in the line where its first rule may have its turn: those that
 * share look together, any other alone, and nobody before those who have waited
 * longer.  STOOD: it has stood there until now. */
static void list_stands(struct WaitingList *rules, bool stood) {
    WaitingLine *line = rules->line;
    const WaitingRule *first = rule_at(rules->ready);
    bool stands = first && (first->gone || !rules->looking ||
                            (first->shares && !rules->alone));
    if (rules->place.at && (!stands || rules->place.since != first->place.since))
        place_leave(&line->lists, &rules->place);
    if (stands && !rules->place.at) {
        rules->place.since = first->place.since;
        place_take(&line->lists, &rules->place);
    }
    if (stands != stood)
        line_counts(line, stands);
}

static void rule_ready(WaitingRule *rule) {
    if (rule->runs) {
        rule->again = true;
    } else if (!rule->place.at && rule->list) {
        struct WaitingList *rules = rule->list->rules;
        bool stood = rules->place.at != NULL;
        place_take(&rules->ready, &rule->place);
        list_stands(rules, stood);
    } else if (!rule->place.at) {
        place_take(&rule->line->ended, &rule->place);
        line_counts(rule->line, true);
    }
}

/* RULE is no longer one of those of its list that look. */
static void rule_looked(WaitingRule *rule) {
    if (rule->looks && rule->list) {
        struct WaitingList *rules = rule->list->rules;
        bool stood = rules->place.at != NULL;
        rules->looking--;
        rules->alone = false;
        list_stands(rules, stood);
    }
    rule->looks = false;
}

/* The next whose turn it is, or who is to be freed, or else *WORK. */
static WaitingRule *line_next(WaitingLine *line, WaitingWork **work) {
    WaitingRule *rule = NULL;
    if (line->ended) {
        rule = rule_at(line->ended);
        place_leave(&line->ended, &rule->place);
        line_counts(line, false);
    } else if (line->work &&
               (!line->lists || line->work->since <= line->lists->since)) {
        *work = (WaitingWork *)line->work;
        place_leave(&line->work, line->work);
        line_counts(line, false);
    } else if (line->lists) {
        struct WaitingList *rules = (struct WaitingList *)line->lists;
        rule = rule_at(rules->ready);
        place_leave(&rules->ready, &rule->place);
        place_leave(&line->lists, &rules->place);
        line_counts(line, false);
        rule->looks = !rule->gone;
        rules->looking += rule->looks;
        rules->alone = rules->alone || (rule->looks && !rule->shares);
        list_stands(rules, false);
    }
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
    rule->place.since = ++rule->line->numbers;
    rule->memory.universe = list->native.universe;
    rule->memory.rule = row;
    rule->row = row;
    return rule;
}

static WaitingRule *rule_find(const struct WaitingList *rules, AtomId row) {
    /* A number is given again: this is another rule than one that has gone. */
    WaitingRule *rule = rules->cap ? rules->slots[row_slot(row, rules->cap)] : NULL;
    while (rule && (rule->row != row || rule->gone))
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

/* RULE, which no list has any more and which stands nowhere. */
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
    struct WaitingList *rules = waiting_alloc(1u, sizeof(*rules));
    *rules = (struct WaitingList){.list = list, .home = s, .line = line_of(universe)};
    list->rules = rules;
    list->waits = true;
    {
        LINE_SECTION(line, rules->line);
        rules->anew = rule_new(list, CETTA_ATOM_ID_NONE);
        rules->next = rules->line->all;
        rules->link = &rules->line->all;
        if (rules->next)
            rules->next->link = &rules->next;
        rules->line->all = rules;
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

/* Where no copy of RULE is left, its next turn lets it go. */
static void rule_goes(WaitingRule *rule) {
    if (rule->copies != 0u || rule->gone || rule->list->rules->holds)
        return;
    rule->gone = true;
    struct WaitingList *rules = rule->list->rules;
    bool stood = rules->place.at != NULL;
    if (rule->place.at)
        list_stands(rules, stood);
    else
        rule_ready(rule);
}

bool space_waiting_told(Space *list, AtomId row, int64_t delta) {
    struct WaitingList *rules = list->rules;
    LINE_SECTION(line, rules->line);
    if (row == CETTA_ATOM_ID_NONE || delta == 0) {
        rule_ready(rules->anew);
        return !rules->holds;
    }
    WaitingRule *rule = rule_find(rules, row);
    if (delta > 0) {
        if (!rule)
            rule = rule_add(list, row);
        rule->copies += (CettaCount)delta;
        rule->at_home = rule->at_home || list == g_left_at;
        rule_ready(rule);
    } else if (rule) {
        CettaCount gone = (CettaCount)-delta;
        rule->copies -= gone < rule->copies ? gone : rule->copies;
        rule_goes(rule);
    }
    return !rules->holds;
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
                rule_ready(rule);
            }
            rule->copies++;
        }
        for (uint32_t i = 0u; i < rules->cap; i++)
            for (WaitingRule *rule = rules->slots[i]; rule; rule = rule->peer)
                rule_goes(rule);
    }
    free(rows);
}

void space_waiting_hold(Space *list, bool held) {
    if (!list || !list->rules)
        return;
    {
        LINE_SECTION(line, list->rules->line);
        list->rules->holds += held ? 1u : UINT32_MAX;
    }
    if (!held)
        list_read(list);
}

/* What a rule asked may be let go of only by who holds nothing, so each rule
 * of a list that ends has one more turn. */
static void list_end(Space *list) {
    struct WaitingList *rules = list->rules;
    {
        LINE_SECTION(line, rules->line);
        bool stood = rules->place.at != NULL;
        while (rules->ready)
            place_leave(&rules->ready, rules->ready);
        list_stands(rules, stood);
        for (uint32_t i = 0u; i < rules->cap; i++)
            for (WaitingRule *rule = rules->slots[i]; rule; rule = rule->peer) {
                rule->list = NULL;
                rule_ready(rule);
            }
        rules->anew->list = NULL;
        rule_ready(rules->anew);
        *rules->link = rules->next;
        if (rules->next)
            rules->next->link = rules->link;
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
    if (!list || !list->rules)
        return false;
    LINE_SECTION(line, list->rules->line);
    bool ready = list->rules->anew->place.at || list->rules->anew->runs;
    for (uint32_t i = 0u; !ready && i < list->rules->cap; i++)
        for (WaitingRule *rule = list->rules->slots[i]; !ready && rule;
             rule = rule->peer) {
            /* It gets no turn meanwhile, so what it asked stays. */
            ready = rule->place.at || rule->runs ||
                !space_look_each_space(&rule->look, visit, context);
        }
    return ready;
}

/* ── Turns ──────────────────────────────────────────────────────────────── */

bool waiting_rules_ready(const TermUniverse *universe) {
    const WaitingLine *line = universe
        ? atomic_load_explicit(&universe->waiting, memory_order_acquire) : NULL;
    return line && atomic_load_explicit(&line->len, memory_order_acquire);
}

/* RULE is done, and stands in the line again if it was told of something. */
static void rule_rests(WaitingRule *rule) {
    LINE_SECTION(section, rule->line);
    rule->runs = false;
    rule_looked(rule);
    if (rule->again) {
        rule->again = false;
        rule->place.since = ++rule->line->numbers;
        rule_ready(rule);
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
            rule = line_next(line, &turn->work);
            if (!rule)
                return turn->work != NULL;
            /* Told of something meanwhile, it does not stand in the line. */
            rule->runs = true;
            over = !rule->list || rule->gone;
            if (over && rule->list)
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
            *turn = (WaitingTurn){
                .rule = rule, .since = rule->place.since, .outer = g_turn};
            g_turn = turn;
            return true;
        }
    }
    return false;
}

void waiting_work_stand(WaitingWork *work, TermUniverse *universe) {
    WaitingLine *line = line_of(universe);
    LINE_SECTION(section, line);
    place_take(&line->work, &work->place);
    line_counts(line, true);
}

void waiting_work_leave(WaitingWork *work, TermUniverse *universe) {
    WaitingLine *line = atomic_load_explicit(&universe->waiting, memory_order_acquire);
    if (!line)
        return;
    LINE_SECTION(section, line);
    if (!work->place.at)
        return;
    place_leave(&line->work, &work->place);
    line_counts(line, false);
}

void waiting_turn_end(WaitingTurn *turn) {
    WaitingRule *rule = turn->rule;
    if (!rule)
        return;
    turn->rule = NULL;
    g_turn = turn->outer;
    rule_rests(rule);
}

void waiting_turn_shares(WaitingTurn *turn) {
    WaitingRule *rule = turn->rule;
    LINE_SECTION(section, rule->line);
    rule->shares = true;
    if (!rule->looks || !rule->list)
        return;
    struct WaitingList *rules = rule->list->rules;
    bool stood = rules->place.at != NULL;
    rules->alone = false;
    list_stands(rules, stood);
}

void waiting_turn_aside(void) {
    if (!g_turn || !g_turn->rule->looks)
        return;
    LINE_SECTION(section, g_turn->rule->line);
    rule_looked(g_turn->rule);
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
    uint64_t len = atomic_load_explicit(&line->len, memory_order_relaxed);
    for (uint64_t i = 0u; announce && i < len; i++)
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
    LINE_SECTION(section, rule->line);
    bool home = space_waiting_home(rule->list) == at;
    /* Each of several equal ones goes in a turn of its own. */
    rule->at_home = rule->at_home || home;
    return rule->at_home && !home;
}

void waiting_rules_left_at(const Space *list) {
    g_left_at = list;
}

void waiting_rule_left(Space *home, AtomId row) {
    Space *list = atomic_load_explicit(&home->waiting, memory_order_acquire);
    if (!list)
        return;
    bool known;
    {
        LINE_SECTION(section, list->rules->line);
        known = rule_find(list->rules, row) != NULL;
    }
    if (!known)
        list_read(list);        /* nobody has said that the row came */
    LINE_SECTION(section, list->rules->line);
    WaitingRule *rule = rule_find(list->rules, row);
    if (!rule || rule->at_home)
        return;
    rule->at_home = true;
    /* Its first turn may be over. */
    rule_ready(rule);
}

void waiting_rule_wake(WaitingRule *rule) {
    LINE_SECTION(section, rule->line);
    rule_ready(rule);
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

void waiting_rules_end(TermUniverse *universe) {
    WaitingLine *line = universe
        ? atomic_exchange_explicit(&universe->waiting, NULL, memory_order_acq_rel) : NULL;
    if (!line)
        return;
    while (line->all)
        list_end(line->all->list);
    for (;;) {
        WaitingRule *rule;
        WaitingWork *work = NULL;
        {
            LINE_SECTION(section, line);
            rule = line_next(line, &work);
        }
        if (rule)
            rule_free(rule);
        else if (work)
            work->drop(work);
        else
            break;
    }
    free(line);
}
