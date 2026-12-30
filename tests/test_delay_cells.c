/* What is known about variables, against a plain model. A model has the set of
 * each variable as bits, and the changes that somebody has seen as text.
 * Every step is one that a client can take: a set is told, a variable gets a
 * value or becomes the same as another one, somebody begins to look at some
 * changes, and all of it is undone, copied or moved to a new history. */
#include "delay_service.h"

#include "symbol.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int failures = 0;
#define CHECK(cond, what) do { \
    if (!(cond)) { \
        fprintf(stderr, "FAIL: %s (line %d)\n", what, __LINE__); \
        failures++; \
    } \
} while (0)

enum { NAMES = 6, VALUES = 8, FULL = (1 << VALUES) - 1 };
static Arena arena;
static CettaIntegers n = {&arena, false};

static const CettaIntegerSet *made(unsigned mask) {
    CettaInterval parts[VALUES];
    size_t count = 0;
    for (int i = 0; i < VALUES; ++i)
        if (mask >> i & 1u)
            parts[count++] = (CettaInterval){cetta_small(i), cetta_small(i)};
    return cetta_set_of(&n, parts, count);
}
static unsigned bits(const CettaIntegerSet *s) {
    unsigned mask = 0;
    for (int i = 0; i < VALUES; ++i)
        mask |= (unsigned)cetta_set_has(s, cetta_small(i)) << i;
    return mask;
}
static VarId name(unsigned i) {
    return var_id_from_base(1u + i);
}

/* ---- One thing after the other ---- */

static void order_of_a_binding(void) {
    const VarId x = name(0), y = name(1);
    CettaDelayService *s = cetta_delay_service_new();
    CettaDelayGoal goal;
    CHECK(!cetta_delay_known(s, x) && !cetta_delay_concerns(s, x), "nothing is known at first");
    CHECK(cetta_delay_suspend(s, 1, CETTA_DELAY_CLIENT_PROLOG, atom_symbol(&arena, "before"), &x, 1, false) &&
          !cetta_delay_tell(s, 2, x, made(0x0e)) &&
          cetta_delay_suspend(s, 3, CETTA_DELAY_CLIENT_PROLOG, atom_symbol(&arena, "after"), &x, 1, false) &&
          cetta_delay_observe(s, 4, CETTA_DELAY_CLIENT_PROLOG, atom_symbol(&arena, "looks"), &x, 1,
                              CETTA_SEES_ONE | CETTA_SEES_SAME), "goals around a cell");
    /* A set is no value from outside: nobody who waits for one is woken. */
    CHECK(!cetta_delay_tell(s, 5, x, made(0x06)) && !cetta_delay_has_woken(s), "a smaller set is not a value");
    CHECK(cetta_delay_bound(s, 6, x, atom_int(&arena, 7)), "x gets a value that it cannot have");
    CHECK(cetta_delay_take_woken(s, 7, &goal) && atom_is_symbol(goal.goal, "before"), "the older goal is first");
    CHECK(cetta_delay_take_woken(s, 7, &goal) && goal.client == CETTA_DELAY_CLIENT_SET &&
          var_id_eq(goal.vars[0], x), "then it is the turn of the cell");
    CHECK(cetta_delay_meet(s, 8, x, atom_int(&arena, 7)) == CETTA_CONTRADICTION, "which refuses the value");
    cetta_delay_rollback(s, 6);
    CHECK(!cetta_delay_has_woken(s) && bits(cetta_delay_known(s, x)) == 0x06, "undone");
    CHECK(cetta_delay_bound(s, 6, x, atom_symbol(&arena, "a")) && cetta_delay_take_woken(s, 6, &goal) &&
          cetta_delay_take_woken(s, 6, &goal) &&
          cetta_delay_meet(s, 6, x, atom_symbol(&arena, "a")) == CETTA_NO_INTEGER, "a is no integer");
    cetta_delay_rollback(s, 6);
    CHECK(cetta_delay_bound(s, 6, x, atom_int(&arena, 2)) && cetta_delay_take_woken(s, 6, &goal) &&
          cetta_delay_take_woken(s, 6, &goal) && !cetta_delay_meet(s, 6, x, atom_int(&arena, 2)),
          "2 is among the values");
    CHECK(cetta_delay_take_woken(s, 6, &goal) && atom_is_symbol(goal.goal, "after") &&
          cetta_delay_take_woken(s, 6, &goal) && atom_is_symbol(goal.goal, "looks") &&
          !cetta_delay_has_woken(s), "the one that looks at sets hears of it from the cell");
    CettaDelayFound found;
    CHECK(!cetta_delay_take_found(s, 6, &found), "whoever bound x need not bind it again");
    cetta_delay_rollback(s, 5);
    /* The other way round the service finds the value, and the client binds. */
    CHECK(!cetta_delay_tell(s, 5, x, made(0x04)) && cetta_delay_take_woken(s, 5, &goal) &&
          atom_is_symbol(goal.goal, "looks") && !cetta_delay_has_woken(s), "one value is left");
    CHECK(cetta_delay_take_found(s, 5, &found) && !found.same && var_id_eq(found.var, x) &&
          found.value == cetta_small(2) && !cetta_delay_take_found(s, 5, &found), "the client is told once");
    CHECK(cetta_delay_bound(s, 5, x, atom_int(&arena, 2)) && cetta_delay_take_woken(s, 5, &goal) &&
          atom_is_symbol(goal.goal, "before") && cetta_delay_take_woken(s, 5, &goal) &&
          atom_is_symbol(goal.goal, "after") && !cetta_delay_has_woken(s),
          "the cell has nothing to learn from its own value");
    cetta_delay_rollback(s, 5);
    /* Only a goal makes a variable an input that somebody outside may give. */
    CHECK(!cetta_delay_tell(s, 5, y, made(0x03)) && cetta_delay_concerns(s, y) && !cetta_delay_watches(s, y) &&
          cetta_delay_watches(s, x), "what is known is no demand");
    bool touches = false;
    CHECK(cetta_delay_touches(s, atom_var_with_id(&arena, "y", y), &touches) && touches, "but it goes with a term");
    cetta_delay_service_free(s);
}

/* What a goal reads goes with it, though it is woken by less: X is shown, Y is
 * hidden, and a law about both is told of X only. Without the cell of Y the
 * answer would say less than it does here. */
static bool only_x(void *context, size_t index, CettaDelayGoal *goal, uint32_t first, uint32_t last) {
    (void)index; (void)first; (void)last;
    /* A collector renames the variables, the hidden one as well. */
    for (uint32_t i = 0; i < goal->var_len; ++i)
        goal->vars[i].base += *(const unsigned *)context;
    return true;
}
static void support(void) {
    const VarId x = name(0), y = name(1), z = name(2), xy[] = {x, y};
    CettaDelayService *s = cetta_delay_service_new();
    CHECK(!cetta_delay_tell(s, 1, y, made(0x0a)) && !cetta_delay_tell(s, 1, z, made(0x03)) &&
          cetta_delay_observe(s, 2, CETTA_DELAY_CLIENT_PROLOG, atom_symbol(&arena, "law"), xy, 2, 0) &&
          !cetta_delay_tell(s, 3, x, made(0x7c)), "a law that nothing wakes");
    const CettaDelayGoal **with = NULL;
    uint32_t count = 0;
    CHECK(cetta_delay_reach(s, &x, 1, &with, &count) && count == 3 &&
          with[0]->client == CETTA_DELAY_CLIENT_SET && var_id_eq(with[0]->vars[0], y) &&
          bits(with[0]->set) == 0x0a && atom_is_symbol(with[1]->goal, "law") &&
          var_id_eq(with[2]->vars[0], x), "x goes with the law and with what is known about y");
    free(with);
    CettaDelayMark marks[] = {1, 2, 3};
    unsigned shift = 100;
    CettaDelayService *moved = cetta_delay_service_project(s, marks, 3, only_x, &shift);
    VarId there = name(100), hidden = name(101);
    CHECK(moved && cetta_delay_reach(moved, &there, 1, &with, &count) && count == 3 &&
          bits(cetta_delay_known(moved, hidden)) == 0x0a && !cetta_delay_known(moved, y),
          "in another history as well, under other names");
    free(with);
    cetta_delay_rollback(moved, 2);
    CHECK(cetta_delay_reach(moved, &there, 1, &with, &count) && count == 2 &&
          !cetta_delay_known(moved, there) && cetta_delay_known(moved, hidden),
          "and in the state before x was known");
    free(with);
    cetta_delay_service_free(moved);
    cetta_delay_service_free(s);
}

static bool keep_all(void *context, size_t index, CettaDelayGoal *goal, uint32_t first, uint32_t last) {
    (void)context; (void)index; (void)goal; (void)first; (void)last;
    return true;
}
/* The client's goal that waits for V. */
static const CettaDelayGoal *first_on(const CettaDelayService *s, VarId v) {
    const CettaDelayGoal *on[4];
    uint32_t count = cetta_delay_goals_on(s, v, on, 4);
    for (uint32_t i = 0; i < count && i < 4; ++i)
        if (on[i]->client == CETTA_DELAY_CLIENT_PROLOG)
            return on[i];
    return NULL;
}
/* What waits is as old as its last change. */
static bool age_of(void *context, const CettaDelayGoal *goal) {
    ((CettaDelayMark *)context)[goal->client == CETTA_DELAY_CLIENT_SET] = goal->since;
    return true;
}
static bool serial_of(void *context, const CettaDelayGoal *goal) {
    ((uint64_t *)context)[goal->client == CETTA_DELAY_CLIENT_SET] = goal->serial;
    return true;
}
static void ages(void) {
    const VarId x = name(0);
    CettaDelayService *s = cetta_delay_service_new();
    CettaDelayMark age[2] = {0};
    CHECK(cetta_delay_suspend(s, 3, CETTA_DELAY_CLIENT_PROLOG, atom_symbol(&arena, "goal"), &x, 1, false) &&
          !cetta_delay_tell(s, 5, x, made(0x0e)) && cetta_delay_visit_live(s, age_of, age) &&
          age[0] == 3 && age[1] == 5, "a goal and a cell have their ages");
    CHECK(!cetta_delay_tell(s, 8, x, made(0x0c)) && !cetta_delay_tell(s, 9, x, made(0x0c)) &&
          cetta_delay_visit_live(s, age_of, age) && age[0] == 3 && age[1] == 8, "news makes a cell younger");
    cetta_delay_rollback(s, 8);
    CHECK(cetta_delay_visit_live(s, age_of, age) && age[1] == 5, "and it is as old as before");
    /* In a history with one state all have the same mark, but not the same age. */
    uint64_t serial[2] = {0}, there[2] = {0};
    CettaDelayMark now = 100;
    CHECK(cetta_delay_revise(s, 9, x, first_on(s, x), atom_symbol(&arena, "younger")), "a goal becomes younger");
    CettaDelayService *moved = cetta_delay_service_project(s, &now, 1, keep_all, NULL), *copy = cetta_delay_service_clone(s);
    CHECK(cetta_delay_visit_live(s, serial_of, serial) && serial[0] > serial[1], "than the cell");
    CHECK(moved && cetta_delay_visit_live(moved, serial_of, there) && !memcmp(there, serial, sizeof(there)), "elsewhere, too");
    CHECK(copy && cetta_delay_visit_live(copy, serial_of, there) && !memcmp(there, serial, sizeof(there)), "and in a copy");
    CHECK(cetta_delay_suspend(moved, 1, CETTA_DELAY_CLIENT_PROLOG, atom_symbol(&arena, "new"), &x, 1, false) &&
          cetta_delay_visit_live(moved, serial_of, there) && there[0] > serial[0], "what comes later is the youngest");
    cetta_delay_service_free(moved);
    cetta_delay_service_free(copy);
    cetta_delay_service_free(s);
}

/* ---- Random histories ---- */

typedef struct {
    int set[NAMES];     /* -1: nothing is known */
    bool gone[NAMES];   /* bound, or the same as another one */
    int views[64];      /* of the observer I, 0 when it has been woken */
    int on[64];
    int observers;
    bool failed;
} Model;
static uint32_t below(uint32_t *seed, uint32_t limit) {
    *seed = *seed * 1103515245u + 12345u;
    return (*seed >> 16) % limit;
}
static int lowest(int mask) {
    int i = 0;
    while (!(mask >> i & 1))
        ++i;
    return i;
}
static int highest(int mask) {
    int i = VALUES - 1;
    while (!(mask >> i & 1))
        --i;
    return i;
}
/* Whoever sees EVENTS on V is woken, the oldest first. */
static void model_events(Model *m, int v, int events, int *woken, int *count) {
    for (int i = 0; i < m->observers; ++i)
        if (m->on[i] == v && (m->views[i] & events)) {
            m->views[i] = 0;
            woken[(*count)++] = i;
        }
}
static void model_learn(Model *m, int v, int mask, int *woken, int *count) {
    if (m->set[v] < 0)
        m->set[v] = 0x10000; /* all integers: known to be one */
    int old = m->set[v], now = old == 0x10000 ? mask : old & mask;
    if (mask == 0x10000 || now == old)
        return;
    if (!now) {
        m->failed = true;
        return;
    }
    bool all = old == 0x10000;
    int events = CETTA_SEES_ANY | (!(now & (now - 1)) ? CETTA_SEES_ONE : 0) |
                 (all || lowest(now) > lowest(old) ? CETTA_SEES_LOW : 0) |
                 (all || highest(now) < highest(old) ? CETTA_SEES_HIGH : 0);
    m->set[v] = now;
    model_events(m, v, events, woken, count);
}
/* V has its value. Unless somebody looks at it still, nothing is left of it. */
static void model_bound(Model *m, int v) {
    bool watched = false;
    m->gone[v] = true;
    for (int i = 0; i < m->observers; ++i)
        watched = watched || (m->on[i] == v && m->views[i]);
    if (!watched)
        m->set[v] = -1;
}
static bool see(void *context, const CettaDelayGoal *goal) {
    int *seen = context;
    if (goal->client == CETTA_DELAY_CLIENT_SET)
        seen[goal->vars[0].base - 1u] = goal->set == cetta_all_integers ? 0x10000 : (int)bits(goal->set);
    else
        seen[NAMES + goal->goal->ground.ival] = goal->views;
    return true;
}
static void same(const CettaDelayService *s, const Model *m, const char *what) {
    int seen[NAMES + 64];
    for (int i = 0; i < NAMES; ++i)
        seen[i] = -1;
    for (int i = 0; i < 64; ++i)
        seen[NAMES + i] = 0;
    CHECK(cetta_delay_visit_live(s, see, seen), "read a state");
    for (int i = 0; i < NAMES; ++i) {
        CHECK(seen[i] == m->set[i], what);
        const CettaIntegerSet *known = cetta_delay_known(s, name(i));
        CHECK(!known == (m->set[i] < 0), "the cell is found by its variable");
    }
    for (int i = 0; i < m->observers; ++i)
        CHECK(seen[NAMES + i] == m->views[i], what);
}
static void take_all(CettaDelayService *s, CettaDelayMark mark, const int *woken, int count) {
    CettaDelayGoal goal;
    for (int i = 0; i < count; ++i)
        CHECK(cetta_delay_take_woken(s, mark, &goal) && goal.client == CETTA_DELAY_CLIENT_PROLOG &&
              goal.goal->ground.ival == woken[i], "who sees a change is woken in order");
    CHECK(!cetta_delay_has_woken(s), "and nobody else");
}
static void histories(void) {
    enum { STATES = 24 };
    int refused = 0, joined = 0, compared = 0, renumbered = 0;
    ArenaMark start = arena_mark(&arena);
    for (uint32_t run = 1; run <= 20000u && !failures; ++run) {
        uint32_t seed = run * 7919u;
        Model states[STATES], m = {.failed = false};
        CettaDelayMark marks[STATES], mark = 0;
        size_t bytes[STATES];
        for (int i = 0; i < NAMES; ++i)
            m.set[i] = -1;
        int count = 0, steps = 4 + (int)below(&seed, 40);
        bool rebased = false;
        CettaDelayService *s = cetta_delay_service_new();
        for (int step = 0; step < steps && !failures; ++step) {
            int woken[64], nwoken = 0, v = (int)below(&seed, NAMES), w = (int)below(&seed, NAMES);
            CettaDelayGoal goal;
            CettaDelayFound found, again;
            /* Several changes can have one mark. */
            mark += below(&seed, 3) != 0;
            CettaSettled said = CETTA_SETTLED;
            switch (below(&seed, 6)) {
            case 0: case 1: {
                if (m.gone[v])
                    break;
                int mask = below(&seed, 12) ? (int)(below(&seed, FULL) | below(&seed, FULL)) : 0x10000;
                if (!mask)
                    break;
                said = cetta_delay_tell(s, mark, name(v), mask == 0x10000 ? cetta_all_integers : made(mask));
                model_learn(&m, v, mask, woken, &nwoken);
                break;
            }
            case 2:
                if (m.gone[v] || m.observers == 64)
                    break;
                m.on[m.observers] = v;
                m.views[m.observers] = 2 << below(&seed, 5) | 2 << below(&seed, 5);
                CHECK(cetta_delay_observe(s, mark, CETTA_DELAY_CLIENT_PROLOG, atom_int(&arena, m.observers),
                                          (VarId[]){name(v)}, 1, m.views[m.observers]), "observe");
                m.observers++;
                break;
            case 3: { /* a value from outside */
                if (m.gone[v] || m.set[v] < 0)
                    break;
                Atom *given = atom_int(&arena, below(&seed, VALUES));
                CHECK(cetta_delay_bound(s, mark, name(v), given), "bind");
                bool told = m.set[v] == 1 << given->ground.ival;
                CHECK(cetta_delay_has_woken(s) == !told, "the cell has a turn unless it knows the value");
                if (!told) {
                    CHECK(cetta_delay_take_woken(s, mark, &goal) && goal.client == CETTA_DELAY_CLIENT_SET, "turn");
                    said = cetta_delay_meet(s, mark, name(v), given);
                    model_learn(&m, v, 1 << given->ground.ival, woken, &nwoken);
                }
                if (!m.failed)
                    model_bound(&m, v);
                break;
            }
            case 4: { /* two variables become one */
                if (v == w || m.gone[v] || m.gone[w] || m.set[v] < 0)
                    break;
                Atom *other = atom_var_with_id(&arena, "w", name(w));
                CHECK(cetta_delay_bound(s, mark, name(v), other) && cetta_delay_take_woken(s, mark, &goal), "join");
                said = cetta_delay_meet(s, mark, name(v), other);
                int set = m.set[v];
                m.set[v] = -1;
                m.gone[v] = true;
                model_events(&m, v, CETTA_SEES_SAME, woken, &nwoken);
                model_learn(&m, w, set, woken, &nwoken);
                joined++;
                break;
            }
            default:
                /* The client gives up some of the places to which it could go
                 * back, or all of them, and numbers the others anew. */
                if (!below(&seed, 4)) {
                    uint32_t kept[STATES];
                    int all = count;
                    count = 0;
                    for (int i = 0; i < all; ++i)
                        if (below(&seed, 3)) {
                            kept[count] = (uint32_t)(marks[i] + 1);
                            states[count] = states[i];
                            marks[count] = (CettaDelayMark)count - 1;
                            bytes[count++] = 0;
                        }
                    if (count)
                        cetta_delay_rebase(s, kept, (uint32_t)count);
                    else
                        cetta_delay_commit(s);
                    mark = (CettaDelayMark)count;
                    rebased = true;
                    renumbered += count > 0;
                    break;
                }
                if (count) {
                    int to = (int)below(&seed, (uint32_t)count);
                    mark = marks[to] + 1;
                    cetta_delay_rollback(s, mark);
                    m = states[to];
                    count = to + 1;
                    same(s, &m, "a rollback restores what was known");
                    CHECK(!bytes[to] || cetta_delay_service_bytes(s) == bytes[to], "and gives all memory back");
                }
            }
            if (m.failed) {
                CHECK(said == CETTA_CONTRADICTION, "no value is left");
                refused++;
                break;
            }
            CHECK(said == CETTA_SETTLED, "nothing contradicts");
            take_all(s, mark, woken, nwoken);
            /* A copy made now has the same to tell. */
            CettaDelayService *early = below(&seed, 4) ? NULL : cetta_delay_service_clone(s);
            while (cetta_delay_take_found(s, mark, &found)) {
                int i = (int)(found.var.base - 1u), value = (int)(found.value / 2);
                CHECK(!found.same && m.set[i] == 1 << value, "a single value is the one that is left");
                CHECK(!early || (cetta_delay_take_found(early, 1, &again) && var_id_eq(again.var, found.var) &&
                                 again.value == found.value), "a copy tells the same single values");
                CHECK(cetta_delay_bound(s, mark, found.var, atom_int(&arena, value)) && !cetta_delay_has_woken(s),
                      "the client gives it back");
                model_bound(&m, i);
            }
            CHECK(!cetta_delay_take_found(early, 1, &found), "and no others");
            cetta_delay_service_free(early);
            for (int i = 0; i < NAMES; ++i)
                if (m.set[i] > 0 && !(m.set[i] & (m.set[i] - 1)) && m.set[i] != 0x10000)
                    CHECK(m.gone[i], "no single value is forgotten");
            same(s, &m, "the service knows what the model knows");
            if (count < STATES && below(&seed, 2)) {
                marks[count] = mark++;
                bytes[count] = cetta_delay_service_bytes(s);
                states[count++] = m;
            }
        }
        if (!m.failed && !failures) {
            /* A copy goes on by itself. */
            CettaDelayService *copy = cetta_delay_service_clone(s);
            same(copy, &m, "a copy has the same knowledge");
            int woken[64], nwoken = 0;
            Model c = m;
            for (int v = 0; v < NAMES && !c.failed; ++v)
                if (!c.gone[v]) {
                    nwoken = 0;
                    model_learn(&c, v, 0x0f, woken, &nwoken);
                    CHECK(cetta_delay_tell(copy, 1, name(v), made(0x0f)) ==
                          (c.failed ? CETTA_CONTRADICTION : CETTA_SETTLED), "a copy learns");
                    if (!c.failed)
                        take_all(copy, 1, woken, nwoken);
                }
            same(s, &m, "and leaves the other as it is");
            cetta_delay_service_free(copy);
            if (count && !rebased && marks[count - 1] + 1 == mark) {
                CettaDelayService *moved = cetta_delay_service_project(s, marks, (uint32_t)count, keep_all, NULL);
                CHECK(moved, "move the history");
                for (int i = count; moved && i-- > 0;) {
                    cetta_delay_rollback(moved, (CettaDelayMark)i + 1u);
                    same(moved, &states[i], "a moved history has the same states");
                }
                cetta_delay_service_free(moved);
                compared++;
            }
        }
        if (failures)
            fprintf(stderr, "in history %u\n", (unsigned)run);
        cetta_delay_service_free(s);
        arena_reset(&arena, start);
    }
    CHECK(failures || (refused > 2000 && joined > 4000 && compared > 2000 && renumbered > 4000),
          "the histories reach everything");
}

int main(void) {
    static SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    arena_init(&arena);
    order_of_a_binding();
    support();
    ages();
    histories();
    arena_free(&arena);
    symbol_table_free(&symbols);
    if (failures) {
        fprintf(stderr, "%d failures\n", failures);
        return 1;
    }
    puts("PASS: cells learn, wake whoever sees the change, and go back, on, and away with their history");
    return 0;
}
