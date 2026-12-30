/* The delay service against the laws of ConstraintPropagation's goal table:
 * binding wakes every goal waiting on the variable, in the order suspended,
 * each once; an unwatched binding does nothing; a goal suspended on a bound
 * variable is queued at once; rollback to a mark restores everything after
 * it; withdrawal removes without waking; after the trail is compacted, a
 * rollback to a kept checkpoint undoes what it undid before; a variable
 * reaches the goals connected to it, in suspension order. */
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

static Atom *goal_named(Arena *arena, const char *name) {
    return atom_symbol(arena, name);
}

static bool except_goal(void *context, const CettaDelayGoal *goal) {
    return !atom_is_symbol(goal->goal, (const char *)context);
}

static bool count_live(void *context, const CettaDelayGoal *goal) {
    (void)goal;
    (*(uint32_t *)context)++;
    return true;
}

static const char *take_name(CettaDelayService *service, CettaDelayMark mark) {
    CettaDelayGoal goal;
    if (!cetta_delay_take_woken(service, mark, &goal))
        return NULL;
    return symbol_bytes(g_symbols, goal.goal->sym_id);
}

static bool keep_version(void *context, size_t index, CettaDelayGoal *goal,
                         uint32_t first, uint32_t last) {
    (void)context; (void)index; (void)goal; (void)first; (void)last;
    return true;
}

static bool proof_is(CettaDelayService *s, const VarId *visible, const char *expected) {
    const CettaDelayGoal **goals = NULL;
    uint32_t n = 0;
    bool ok = s && cetta_delay_answer_goals(s, visible, visible ? 1u : 0u, &goals, &n) &&
              n == strlen(expected);
    for (uint32_t i = 0; ok && i < n; ++i) {
        const char *name = symbol_bytes(g_symbols, goals[i]->goal->sym_id);
        ok = name && *name == expected[i] && !name[1];
    }
    free(goals);
    return ok;
}

/* A proof sees local suspensions, including their links into the
 * surrounding context. A term copy has only its variable roots. */
static void proof_scope(Arena *arena) {
    const VarId x = var_id_from_base(1u), y = var_id_from_base(2u), z = var_id_from_base(3u);
    VarId xy[] = {x, y};
    CettaDelayService *outer = cetta_delay_service_new();
    CHECK(outer && cetta_delay_suspend(outer, 1, CETTA_DELAY_CLIENT_PROLOG,
            goal_named(arena, "a"), xy, 2, false) &&
          cetta_delay_suspend(outer, 2, CETTA_DELAY_CLIENT_PROLOG,
            goal_named(arena, "b"), &z, 1, false), "two independent components");
    CettaDelayService *child = cetta_delay_service_clone(outer);
    CHECK(proof_is(outer, NULL, "ab") && proof_is(child, NULL, "") &&
          proof_is(child, &x, "a"), "only a reached inherited component travels");
    CHECK(cetta_delay_suspend(child, 1, CETTA_DELAY_CLIENT_PROLOG,
              goal_named(arena, "c"), &y, 1, false) &&
          cetta_delay_suspend(child, 2, CETTA_DELAY_CLIENT_PROLOG,
              goal_named(arena, "c"), &y, 1, false), "two equal local occurrences");
    CHECK(proof_is(child, NULL, "acc") && proof_is(child, &x, "acc") &&
          proof_is(child, &z, "abcc"), "ordered union of visible and proof roots");
    const CettaDelayGoal **terms = NULL, *b = NULL;
    uint32_t count = 0;
    CHECK(cetta_delay_reach(child, NULL, 0, &terms, &count) && !count && !terms,
          "a closed term copies no waits");
    CHECK(cetta_delay_goals_on(child, z, &b, 1) == 1 &&
          cetta_delay_revise(child, 3, z, b, goal_named(arena, "d")) &&
          proof_is(child, NULL, "adcc"), "a revised obligation belongs to the new proof");
    CettaDelayMark marks[] = {0, 1, 2, 3};
    CettaDelayService *moved = cetta_delay_service_project(child, marks, 4, keep_version, NULL);
    CHECK(proof_is(moved, NULL, "adcc"), "compaction keeps the last revision");
    cetta_delay_rollback(moved, 3);
    CHECK(proof_is(moved, NULL, "acc"), "retry restores the inherited revision");
    cetta_delay_rollback(moved, 1);
    CHECK(proof_is(moved, NULL, "") && proof_is(moved, &z, "b"),
          "retry before local posts reads only the visible closure");
    CHECK(cetta_delay_unwatch(moved, 4, y) && proof_is(moved, NULL, "a"),
          "a changed watch set belongs to the current proof");
    cetta_delay_rollback(moved, 4);
    CHECK(proof_is(moved, NULL, "") && proof_is(outer, NULL, "ab"),
          "undo restores scope and the parent stays independent");
    cetta_delay_service_free(moved);
    cetta_delay_service_free(child);
    cetta_delay_service_free(outer);
}

/* A multi-variable occurrence keeps one registration position. Replacing
 * its value, deleting a neighbor, and removing one dependency must each
 * rewind independently, even after compacting the trail. */
static void revised_watches(Arena *arena) {
    CettaDelayService *s = cetta_delay_service_new();
    CHECK(s != NULL, "allocate branch for revised goals");
    if (!s) return;
    VarId x = var_id_from_base(1u), y = var_id_from_base(2u), xyx[] = {x, y, x};
    VarId z = var_id_from_base(3u);
    const CettaDelayGoal *items[3];
    CHECK(cetta_delay_suspend(s, 1, CETTA_DELAY_CLIENT_TMETTA,
                              goal_named(arena, "first"), xyx, 3, false) &&
          cetta_delay_suspend(s, 2, CETTA_DELAY_CLIENT_TMETTA,
                              goal_named(arena, "second"), &x, 1, false) &&
          cetta_delay_suspend(s, 3, CETTA_DELAY_CLIENT_TMETTA,
                              goal_named(arena, "third"), &x, 1, false) &&
          cetta_delay_suspend(s, 4, CETTA_DELAY_CLIENT_TMETTA,
                              goal_named(arena, "ready"), &z, 1, true),
          "three suspensions follow a pending answer in the wake queue");
    CettaDelayService *copy = NULL;
    if (cetta_delay_goals_on(s, x, items, 3) != 3) {
        CHECK(false, "x observes all three suspended occurrences");
        goto done;
    }
    CHECK(!cetta_delay_revise(s, 5, y, items[1], NULL),
          "cannot withdraw through an unrelated watch");
    CHECK(cetta_delay_revise(s, 5, x, items[2], goal_named(arena, "updated")) &&
          cetta_delay_unwatch(s, 6, y) &&
          cetta_delay_goals_on(s, x, items, 3) == 3 &&
          cetta_delay_revise(s, 7, x, items[1], NULL),
          "replace the oldest, detach y and withdraw the middle goal");
    copy = cetta_delay_service_clone(s);
    CHECK(copy && cetta_delay_goals_on(s, x, items, 3) == 2 &&
          !cetta_delay_revise(copy, 8, x, items[0], NULL),
          "a branch cannot edit another branch's occurrences");
    const uint32_t kept[] = {5, 6, 8};
    CHECK(cetta_delay_bound(s, 8, x, NULL), "publish a batch behind the previous answer");
    cetta_delay_rebase(s, kept, 3);
    const char *a = take_name(s, 3), *b = take_name(s, 3), *c = take_name(s, 3);
    CHECK(a && b && c && !strcmp(a, "ready") && !strcmp(b, "updated") &&
          !strcmp(c, "third") && !cetta_delay_has_woken(s),
          "replacement preserves position and leaves the queue prefix intact");
    cetta_delay_rollback(s, 2);
    CHECK(cetta_delay_watches(s, x) && !cetta_delay_watches(s, y),
          "retry restores the revised watch set");
    cetta_delay_rollback(s, 1);
    CHECK(cetta_delay_goals_on(s, y, items, 3) == 1 && items[0]->var_len == 3 &&
          var_id_eq(items[0]->vars[1], y) &&
          !strcmp(symbol_bytes(g_symbols, items[0]->goal->sym_id), "updated"),
          "retry through detachment restores repeated occurrences");
    cetta_delay_rollback(s, 0);
    CHECK(cetta_delay_bound(s, 1, y, NULL) && cetta_delay_bound(s, 1, x, NULL),
          "wake from both dependencies after full rollback");
    a = take_name(s, 2);
    b = take_name(s, 2);
    c = take_name(s, 2);
    const char *d = take_name(s, 2);
    CHECK(a && b && c && d && !strcmp(a, "ready") && !strcmp(b, "first") &&
          !strcmp(c, "second") && !strcmp(d, "third") && !cetta_delay_has_woken(s),
          "full rollback restores all original occurrences exactly once");
    CHECK(copy && cetta_delay_bound(copy, 1, x, NULL), "independent branch can still wake");
    a = take_name(copy, 2);
    b = take_name(copy, 2);
    c = take_name(copy, 2);
    CHECK(a && b && c && !strcmp(a, "ready") && !strcmp(b, "updated") &&
          !strcmp(c, "third") && !cetta_delay_has_woken(copy),
          "the copy keeps its own values and dependencies");
done:
    cetta_delay_service_free(copy);
    cetta_delay_service_free(s);
}

static void repeated_watches(Arena *arena) {
    const uint32_t widths[] = {1u, 3u, 65u, 257u, 1025u, 4097u};
    for (unsigned size = 0u; size < sizeof(widths) / sizeof(widths[0]); size++)
    for (uint32_t repeats = 1u; repeats <= 3u; repeats++)
    for (uint32_t copies = 1u; copies <= 3u; copies++)
    for (unsigned withdraw = 0u; withdraw < 2u; withdraw++) {
        uint32_t width = widths[size], count = width * repeats;
        VarId *vars = malloc(sizeof(*vars) * count);
        CHECK(vars != NULL, "allocate repeated watch input");
        if (!vars) return;
        for (uint32_t at = 0u; at < count; at++)
            vars[at] = var_id_from_base(10000u + at % width);
        CettaDelayService *service = cetta_delay_service_new();
        CHECK(service != NULL, "allocate repeated watch service");
        if (!service) { free(vars); return; }
        for (uint32_t copy = 0u; copy < copies; copy++)
            CHECK(cetta_delay_suspend(service, copy + 1u,
                CETTA_DELAY_CLIENT_PROLOG, goal_named(arena, "same-goal"),
                vars, count, false), "retain distinct equal goals");
        /* A clone rebuilds its index from the exact retained lists. */
        CettaDelayService *cloned = cetta_delay_service_clone(service);
        for (unsigned route = 0u; route < 2u; route++) {
            CettaDelayService *current = route ? cloned : service;
            CHECK(current != NULL, "clone repeated watch service");
            if (!current) continue;
            const CettaDelayGoal *goals[3];
            CHECK(cetta_delay_goals_on(current, vars[0], goals, 3u) == copies,
                "watch lookup returns each goal once, retaining equal occurrences");
            const CettaDelayGoal **reached = NULL;
            uint32_t reached_count = 0u;
            CHECK(cetta_delay_reach(current, vars, count, &reached, &reached_count)
                && reached_count == copies, "reach agrees with watch lookup");
            free(reached);
            CHECK(cetta_delay_unwatch(current, 90u, vars[0]) &&
                  !cetta_delay_watches(current, vars[0]) &&
                  !cetta_delay_has_woken(current), "one variable leaves without waking a goal");
            if (width > 1u) {
                CHECK(cetta_delay_goals_on(current, vars[1], goals, 3u) == copies &&
                      goals[0]->var_len == count - repeats,
                      "all other variable occurrences stay in the watch list");
                CHECK(cetta_delay_unwatch(current, 91u, vars[1]), "drop a second watch");
                cetta_delay_rollback(current, 91u);
                CHECK(cetta_delay_bound(current, 92u, vars[1], NULL), "another variable still wakes it");
                for (uint32_t copy = 0u; copy < copies; ++copy) {
                    CettaDelayGoal woke;
                    CHECK(cetta_delay_take_woken(current, 93u, &woke) &&
                          woke.var_len == count - repeats, "wake observes the reduced list");
                }
            } else
                CHECK(!cetta_delay_watching(current), "the last watch withdraws the goal");
            cetta_delay_rollback(current, 90u);
            if (withdraw) {
                CHECK(cetta_delay_withdraw(current, 100u, vars[0]),
                    "withdraw repeated watches once");
                CHECK(!cetta_delay_has_woken(current) && !cetta_delay_watching(current),
                    "withdrawal leaves no watch or counter residue");
                cetta_delay_rollback(current, 100u);
            }
            CHECK(cetta_delay_bound(current, 101u, vars[0], NULL), "bind repeated watches");
            for (uint32_t copy = 0u; copy < copies; copy++) {
                CettaDelayGoal goal;
                bool taken = cetta_delay_take_woken(current, 102u, &goal);
                CHECK(taken && goal.var_len == count,
                    "queue preserves each distinct goal and exact variable list");
                if (taken) CHECK(memcmp(goal.vars, vars, sizeof(*vars) * count) == 0,
                    "retained variable occurrences remain exact");
            }
            CHECK(!cetta_delay_has_woken(current) && !cetta_delay_watching(current),
                "one wake per goal leaves no watch or counter residue");
            cetta_delay_rollback(current, 101u);
            CHECK(cetta_delay_goals_on(current, vars[width - 1u], goals, 3u) == copies,
                "rollback restores every unique watch");
        }
        cetta_delay_service_free(cloned);
        cetta_delay_service_free(service);
        free(vars);
    }
}

/* The goals that wait, as text: a payload such as g7.2 is the second one of
 * the seventh goal, and its variables follow. */
typedef struct { char text[4096]; size_t len; uint32_t shift; } Waiting;
static bool write_goal(void *context, const CettaDelayGoal *goal) {
    Waiting *w = context;
    int n = snprintf(w->text + w->len, sizeof(w->text) - w->len, "%s(",
                     symbol_bytes(g_symbols, goal->goal->sym_id));
    for (uint32_t i = 0u; i < goal->var_len; i++)
        n += snprintf(w->text + w->len + n, sizeof(w->text) - w->len - n, "%u,",
                      (unsigned)(goal->vars[i].base - w->shift));
    w->len += n;
    return true;
}
typedef struct { uint32_t mark; Waiting all; } State;
typedef struct {
    Waiting *seen, *chosen;
    size_t index;
    uint32_t count, last;
    bool ordered;
} Versions;
/* Some goals stay, some go, and others go from a later version on. */
static bool stays(size_t index, uint32_t first) {
    return index % 3u == 0u || (index % 3u == 1u && first <= index % 7u);
}
static bool see_version(void *context, size_t index, const CettaDelayGoal *goal,
                        uint32_t first, uint32_t last) {
    Versions *v = context;
    v->ordered = v->ordered && first <= last && last < v->count &&
                 (index != v->index ? index > v->index || v->index == SIZE_MAX
                                    : first == v->last + 1u);
    v->index = index;
    v->last = last;
    for (uint32_t i = first; i <= last && i < v->count; i++) {
        write_goal(&v->seen[i], goal);
        if (stays(index, first))
            write_goal(&v->chosen[i], goal);
    }
    return true;
}
static bool choose_version(void *context, size_t index, CettaDelayGoal *goal, uint32_t first,
                           uint32_t last) {
    (void)last;
    for (uint32_t i = 0u; i < goal->var_len; i++)
        goal->vars[i].base += *(const uint32_t *)context;
    return stays(index, first);
}
static uint32_t below(uint32_t *seed, uint32_t n) {
    *seed = *seed * 1103515245u + 12345u;
    return (*seed >> 16) % n;
}
static void projected_histories(Arena *arena) {
    enum { STATES = 40, NAMES = 6 };
    State *states = malloc(sizeof(*states) * STATES);
    Waiting *seen = malloc(sizeof(*seen) * STATES), *chosen = malloc(sizeof(*chosen) * STATES);
    CHECK(states && seen && chosen, "allocate the recorded states");
    uint32_t compared = 0u, shorter = 0u;
    for (uint32_t run = 1u; states && seen && chosen && run <= 3000u; run++) {
        uint32_t seed = run, mark = 0u, count = 0u, goals = 0u, texts = 0u;
        CettaDelayService *s = cetta_delay_service_new();
        CHECK(s != NULL, "allocate a service");
        if (!s) break;
        uint32_t steps = 1u + below(&seed, 60u);
        for (uint32_t step = 0u; step <= steps; step++) {
            VarId var = var_id_from_base(1u + below(&seed, NAMES));
            const CettaDelayGoal *on[64];
            uint32_t n = cetta_delay_goals_on(s, var, on, 64u);
            char name[32];
            bool ok = true;
            mark += below(&seed, 3u) != 0u;
            switch (step == steps ? 9u : below(&seed, 9u)) {
            case 0u: case 1u: case 2u: {
                VarId vars[4];
                uint32_t len = 1u + below(&seed, 4u);
                for (uint32_t i = 0u; i < len; i++)
                    vars[i] = var_id_from_base(1u + below(&seed, NAMES));
                snprintf(name, sizeof(name), "g%u.%u", (unsigned)++goals, (unsigned)++texts);
                ok = cetta_delay_suspend(s, mark, CETTA_DELAY_CLIENT_PROLOG,
                                         goal_named(arena, name), vars, len, false);
                break;
            }
            case 3u: case 4u:
                if (n) {
                    const CettaDelayGoal *goal = on[below(&seed, n)];
                    snprintf(name, sizeof(name), "g%d.%u",
                             atoi(symbol_bytes(g_symbols, goal->goal->sym_id) + 1),
                             (unsigned)++texts);
                    ok = cetta_delay_revise(s, mark, var, goal,
                                            below(&seed, 4u) ? goal_named(arena, name) : NULL);
                }
                break;
            case 5u: ok = cetta_delay_unwatch(s, mark, var); break;
            case 6u:
                ok = cetta_delay_bound(s, mark, var, NULL);
                while (take_name(s, mark))
                    ;
                break;
            case 7u:
                if (count) {
                    uint32_t to = below(&seed, count);
                    mark = states[to].mark + 1u;
                    cetta_delay_rollback(s, mark);
                    count = to + 1u;
                }
                break;
            default:
                if (!count && step < steps)
                    cetta_delay_commit(s);
                break;
            }
            CHECK(ok, "change a history");
            if (count < STATES && (step == steps || below(&seed, 3u) == 0u)) {
                /* A state has all changes of its mark. */
                State *now = &states[count++];
                *now = (State){.mark = mark++};
                CHECK(cetta_delay_visit_live(s, write_goal, &now->all), "read a state");
            }
        }
        if (states[count - 1u].mark + 1u != mark) {
            /* No room was left for the last state. */
            cetta_delay_service_free(s);
            continue;
        }
        compared++;
        CettaDelayMark marks[STATES];
        uint32_t shift = 1000u;
        for (uint32_t i = 0u; i < count; i++) {
            marks[i] = states[i].mark;
            seen[i].text[0] = chosen[i].text[0] = 0;
            seen[i].len = seen[i].shift = chosen[i].len = chosen[i].shift = 0u;
        }
        Versions v = {seen, chosen, SIZE_MAX, count, 0u, true};
        CHECK(cetta_delay_visit_versions(s, marks, count, see_version, &v) && v.ordered,
              "visit the versions of each goal in order");
        for (uint32_t i = 0u; i < count; i++)
            CHECK(!strcmp(seen[i].text, states[i].all.text), "the versions are what each state saw");
        CettaDelayService *out =
            cetta_delay_service_project(s, marks, count, choose_version, &shift);
        CHECK(out != NULL, "project a history");
        for (uint32_t i = count; out && i-- > 0u;) {
            Waiting now = {.shift = shift};
            cetta_delay_rollback(out, i + 1u);
            CHECK(cetta_delay_visit_live(out, write_goal, &now), "read a projected state");
            CHECK(!strcmp(now.text, chosen[i].text),
                  "a projected state has the chosen versions, renamed");
            shorter += chosen[i].len < seen[i].len;
        }
        cetta_delay_service_free(out);
        cetta_delay_service_free(s);
        if (failures) {
            fprintf(stderr, "in history %u\n", (unsigned)run);
            break;
        }
    }
    CHECK(failures || compared > 2000u, "most histories are compared to the end");
    CHECK(failures || shorter > 2000u, "many projections leave something out");
    free(states);
    free(seen);
    free(chosen);
}

int main(void) {
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    Arena arena;
    arena_init(&arena);
    CettaDelayService *service = cetta_delay_service_new();
    CHECK(service != NULL, "service allocates");
    CHECK(!cetta_delay_watching(service), "a new service watches nothing");

    const VarId x = var_id_from_base(11u), y = var_id_from_base(12u), z = var_id_from_base(13u);
    VarId xy[2] = {x, y};
    CHECK(cetta_delay_suspend(service, 1u, CETTA_DELAY_CLIENT_PROLOG,
                              goal_named(&arena, "first"), &x, 1u, false),
          "suspend first on x");
    CHECK(cetta_delay_suspend(service, 2u, CETTA_DELAY_CLIENT_PROLOG,
                              goal_named(&arena, "both"), xy, 2u, false),
          "suspend both on x and y");
    CHECK(cetta_delay_suspend(service, 3u, CETTA_DELAY_CLIENT_PROLOG,
                              goal_named(&arena, "second"), &x, 1u, false),
          "suspend second on x");
    CHECK(cetta_delay_watches(service, x) && cetta_delay_watches(service, y),
          "x and y are watched");
    CHECK(!cetta_delay_watches(service, z), "z is not watched");

    /* An unwatched binding changes nothing (table_bind_unwatched). */
    CHECK(cetta_delay_bound(service, 4u, z, NULL), "bind z");
    CHECK(!cetta_delay_has_woken(service), "binding z wakes nothing");

    /* A refinement can matter to only some of the observers of x. */
    CHECK(cetta_delay_notify(service, 5u, x, except_goal, "both") &&
              cetta_delay_notify(service, 5u, x, except_goal, "both"),
          "notify observers of the refinement");
    const char *first = take_name(service, 6u);
    const char *second = take_name(service, 6u);
    CHECK(first && second && !strcmp(first, "first") && !strcmp(second, "second") &&
              !cetta_delay_has_woken(service),
          "each selected occurrence wakes once in order");
    CHECK(cetta_delay_bound(service, 7u, y, NULL), "bind the other variable");
    const char *last = take_name(service, 8u);
    CHECK(last && !strcmp(last, "both") && !cetta_delay_has_woken(service),
          "an untouched observer still sees the binding");
    cetta_delay_rollback(service, 5u);

    /* Binding x wakes its three goals in suspension order
     * (table_bind_wakes); `both` leaves y's index too. */
    CHECK(cetta_delay_bound(service, 5u, x, NULL), "bind x");
    const char *a = take_name(service, 6u);
    const char *b = take_name(service, 6u);
    const char *c = take_name(service, 6u);
    CHECK(a && b && c && strcmp(a, "first") == 0 &&
              strcmp(b, "both") == 0 && strcmp(c, "second") == 0,
          "x's goals wake in the order suspended");
    CHECK(!cetta_delay_has_woken(service), "each goal is queued once");
    CHECK(!cetta_delay_watches(service, y), "a woken goal leaves y's index");
    CHECK(cetta_delay_bound(service, 7u, y, NULL), "bind y");
    CHECK(!cetta_delay_has_woken(service),
          "binding y does not wake `both` again (table_bind_wf)");

    /* Rollback to mark 5 undoes the wakes and takes. */
    cetta_delay_rollback(service, 5u);
    CHECK(!cetta_delay_has_woken(service) && cetta_delay_watches(service, x) &&
              cetta_delay_watches(service, y),
          "rollback to before the binding restores the index");
    /* Rollback to mark 2 removes `both` and `second`. */
    cetta_delay_rollback(service, 2u);
    CHECK(cetta_delay_watches(service, x) && !cetta_delay_watches(service, y),
          "rollback to 2 keeps only `first`");
    CHECK(cetta_delay_bound(service, 8u, x, NULL), "bind x again");
    a = take_name(service, 9u);
    CHECK(a && strcmp(a, "first") == 0 && !cetta_delay_has_woken(service),
          "only `first` wakes after the rollback");

    /* A goal suspended on a bound variable is queued at once
     * (table_suspend_bound). */
    CHECK(cetta_delay_suspend(service, 10u, CETTA_DELAY_CLIENT_PROLOG,
                              goal_named(&arena, "late"), &z, 1u, true),
          "suspend late on bound z");
    a = take_name(service, 11u);
    CHECK(a && strcmp(a, "late") == 0, "a goal on a bound variable is queued");

    /* Withdrawal removes without waking, and rolls back. */
    CHECK(cetta_delay_suspend(service, 12u, CETTA_DELAY_CLIENT_PROLOG,
                              goal_named(&arena, "kept"), &y, 1u, false),
          "suspend kept on y");
    CHECK(cetta_delay_withdraw(service, 13u, y), "withdraw y's goals");
    CHECK(!cetta_delay_watches(service, y) && !cetta_delay_has_woken(service),
          "withdrawal queues nothing and leaves the index");
    cetta_delay_rollback(service, 13u);
    CHECK(cetta_delay_watches(service, y), "rollback restores a withdrawal");

    /* A clone keeps the suspended goals and the queue. */
    CHECK(cetta_delay_bound(service, 14u, y, NULL), "bind y");
    CettaDelayService *copy = cetta_delay_service_clone(service);
    a = copy ? take_name(copy, 1u) : NULL;
    CHECK(a && strcmp(a, "kept") == 0, "the clone keeps the queue");
    cetta_delay_service_free(copy);

    cetta_delay_service_free(service);

    /* Rebase: the trail kept checkpoints 10 and 20 as positions 0 and 1; a
     * change at 5 predates both and stays, one at 12 belongs to 10, one at
     * 25 to 20 (rollback_rebase). */
    CettaDelayService *history = cetta_delay_service_new();
    const VarId p = var_id_from_base(21u), q = var_id_from_base(22u), r = var_id_from_base(23u);
    CHECK(cetta_delay_suspend(history, 5u, CETTA_DELAY_CLIENT_PROLOG,
                              goal_named(&arena, "old"), &p, 1u, false) &&
              cetta_delay_suspend(history, 12u, CETTA_DELAY_CLIENT_PROLOG,
                                  goal_named(&arena, "middle"), &q, 1u,
                                  false) &&
              cetta_delay_suspend(history, 25u, CETTA_DELAY_CLIENT_PROLOG,
                                  goal_named(&arena, "new"), &r, 1u, false),
          "suspend at 5, 12 and 25");
    const uint32_t kept[2] = {10u, 20u};
    cetta_delay_rebase(history, kept, 2u);
    cetta_delay_rollback(history, 1u);
    CHECK(cetta_delay_watches(history, p) && cetta_delay_watches(history, q) &&
              !cetta_delay_watches(history, r),
          "rolling back to the second kept checkpoint undoes only `new`");
    cetta_delay_rollback(history, 0u);
    CHECK(cetta_delay_watches(history, p) && !cetta_delay_watches(history, q),
          "rolling back to the first undoes `middle`, never `old`");

    /* Reach: goals connected to a variable through shared variables, in
     * suspension order; live goals include the woken, untaken ones. */
    VarId pq[2] = {p, q};
    CHECK(cetta_delay_suspend(history, 30u, CETTA_DELAY_CLIENT_PROLOG,
                              goal_named(&arena, "link"), pq, 2u, false) &&
              cetta_delay_suspend(history, 31u, CETTA_DELAY_CLIENT_PROLOG,
                                  goal_named(&arena, "apart"), &r, 1u, false),
          "suspend link on p q, apart on r");
    uint32_t reached_len = 0u;
    const CettaDelayGoal **reached = NULL;
    CHECK(cetta_delay_reach(history, &q, 1u, &reached, &reached_len) &&
              reached_len == 2u && reached &&
              strcmp(symbol_bytes(g_symbols, reached[0]->goal->sym_id),
                     "old") == 0 &&
              strcmp(symbol_bytes(g_symbols, reached[1]->goal->sym_id),
                     "link") == 0,
          "q reaches link and, through p, old, in suspension order");
    free(reached);
    CHECK(cetta_delay_bound(history, 32u, r, NULL), "bind r");
    uint32_t live = 0u;
    CHECK(cetta_delay_visit_live(history, count_live, &live) && live == 3u,
          "live goals: old and link suspended, apart woken");
    cetta_delay_service_free(history);

    /* Only waiting goals are indexed; a rollback across a rehash puts a
     * woken goal back in its place. */
    CettaDelayService *indexed = cetta_delay_service_new();
    const VarId av = var_id_from_base(41u);
    CHECK(cetta_delay_suspend(indexed, 1u, CETTA_DELAY_CLIENT_PROLOG,
                              goal_named(&arena, "a1"), &av, 1u, false) &&
              cetta_delay_suspend(indexed, 2u, CETTA_DELAY_CLIENT_PROLOG,
                                  goal_named(&arena, "a2"), &av, 1u, false) &&
              cetta_delay_bound(indexed, 3u, av, NULL),
          "suspend a1 and a2 on a, bind a");
    const CettaDelayGoal *on_a[4];
    CHECK(cetta_delay_goals_on(indexed, av, on_a, 4u) == 0u,
          "woken goals leave the index");
    bool filled = true;
    for (uint32_t i = 0u; i < 100u; i++) {
        VarId filler = var_id_from_base(100u + i);
        filled = filled &&
            cetta_delay_suspend(indexed, 4u + i, CETTA_DELAY_CLIENT_PROLOG,
                                goal_named(&arena, "filler"), &filler, 1u,
                                false);
    }
    CHECK(filled, "a hundred more suspensions grow the index");
    cetta_delay_rollback(indexed, 3u);
    uint32_t back = cetta_delay_goals_on(indexed, av, on_a, 4u);
    CHECK(back == 2u &&
              strcmp(symbol_bytes(g_symbols, on_a[0]->goal->sym_id), "a2") == 0 &&
              strcmp(symbol_bytes(g_symbols, on_a[1]->goal->sym_id), "a1") == 0,
          "after the rollback both wait on a again, newest first");
    CHECK(cetta_delay_bound(indexed, 4u, av, NULL), "bind a again");
    {
        const char *first = take_name(indexed, 5u);
        const char *second = take_name(indexed, 5u);
        CHECK(first && second && strcmp(first, "a1") == 0 &&
                  strcmp(second, "a2") == 0,
              "and wake in the order they were suspended");
    }
    for (uint32_t i = 0u; i < 1000u; i++) {
        VarId churn = var_id_from_base(7u);
        cetta_delay_suspend(indexed, 10u + 2u * i, CETTA_DELAY_CLIENT_PROLOG,
                            goal_named(&arena, "churn"), &churn, 1u, false);
        cetta_delay_withdraw(indexed, 11u + 2u * i, churn);
    }
    const VarId churn_var = var_id_from_base(7u);
    CHECK(cetta_delay_goals_on(indexed, churn_var, on_a, 4u) == 0u &&
              !cetta_delay_watches(indexed, churn_var),
          "a thousand withdrawn goals leave nothing indexed");
    cetta_delay_service_free(indexed);

    proof_scope(&arena);
    revised_watches(&arena);
    repeated_watches(&arena);
    projected_histories(&arena);
    arena_free(&arena);
    g_symbols = NULL;
    symbol_table_free(&symbols);
    if (failures) {
        fprintf(stderr, "%d failures\n", failures);
        return 1;
    }
    printf("PASS: the delay service wakes each waiting goal once, in order, "
           "and rolls back to any mark, compacted or not\n");
    return 0;
}
