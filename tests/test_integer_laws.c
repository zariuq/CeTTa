/* Laws about integers against plain arithmetic, in both directions. No look at
 * a law takes a value that occurs in a solution, and when every unknown has
 * one value it tells whether the law holds. Sums with factors 1 and -1, orders
 * and disequations give the strongest result there is. */
#include "delay_service.h" /* the names of the changes */
#include "integer_laws.h"
#include "symbol.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int failures = 0;
static const char *running = "";
#define CHECK(cond, what) do { \
    if (!(cond)) { \
        if (failures++ < 12) \
            fprintf(stderr, "FAIL: %s (line %d) %s\n", what, __LINE__, running); \
    } \
} while (0)

static Arena arena;
static CettaIntegers n = {&arena, false};
static uint32_t seed = 1;
static uint32_t below(uint32_t limit) {
    seed = seed * 1103515245u + 12345u;
    return (seed >> 16) % limit;
}
static int between(int low, int high) {
    return low + (int)below((uint32_t)(high - low + 1));
}

/* ---- Plain arithmetic ---- */

typedef long long Int;
static Int floored(Int a, Int b) {
    return a / b - (a % b && (a < 0) != (b < 0));
}
static bool plain(CettaOperation f, Int x, Int y, Int *z) {
    switch (f) {
    case CETTA_TIMES: *z = x * y; return true;
    case CETTA_POWER:
        if (y < 0) {
            *z = y % 2 ? x : 1;
            return x == 1 || x == -1;
        }
        for (*z = 1; y > 0; --y)
            *z *= x;
        return true;
    case CETTA_LEAST: *z = x < y ? x : y; return true;
    case CETTA_GREATEST: *z = x > y ? x : y; return true;
    case CETTA_ABSOLUTE: *z = x < 0 ? -x : x; return true;
    case CETTA_QUOTIENT: *z = y ? x / y : 0; return y;
    case CETTA_REMAINDER: *z = y ? x % y : 0; return y;
    case CETTA_FLOORED: *z = y ? floored(x, y) : 0; return y;
    case CETTA_MODULO: *z = y ? x - floored(x, y) * y : 0; return y;
    case CETTA_BITS_AND: *z = x & y; return true;
    case CETTA_BITS_OR: *z = x | y; return true;
    case CETTA_BITS_XOR: *z = x ^ y; return true;
    case CETTA_SHIFT_LEFT: *z = y >= 0 ? x * (1ll << y) : floored(x, 1ll << -y); return true;
    case CETTA_SHIFT_RIGHT: *z = y <= 0 ? x * (1ll << -y) : floored(x, 1ll << y); return true;
    case CETTA_HIGHEST_BIT: *z = x > 0 ? 63 - __builtin_clzll((unsigned long long)x) : 0; return x > 0;
    case CETTA_LOWEST_BIT: *z = x > 0 ? __builtin_ctzll((unsigned long long)x) : 0; return x > 0;
    case CETTA_BIT_COUNT: *z = x >= 0 ? __builtin_popcountll((unsigned long long)x) : 0; return x >= 0;
    }
    return false;
}
static bool related(CettaRelation relation, Int a, Int b) {
    switch (relation) {
    case CETTA_EQUAL: return a == b;
    case CETTA_DIFFERENT: return a != b;
    case CETTA_UP_TO: return a <= b;
    case CETTA_BELOW: return a < b;
    case CETTA_FROM: return a >= b;
    case CETTA_ABOVE: return a > b;
    }
    return false;
}

/* ---- A law with numbers that a machine word has ---- */

enum { MOST = 4, REACH = 7, WIDTH = 2 * REACH + 1, ROWS = 12 };
typedef struct {
    CettaLaw law;
    CettaEnd numbers[(MOST + 1) * (ROWS + 1)];
    size_t places[MOST + 1];
    Int plain[(MOST + 1) * (ROWS + 1)], constant;
} Law;
static bool is_row(const Int *a, const Int *rows, size_t width, size_t count) {
    for (; count--; rows += width) {
        size_t j = 0;
        while (j < width && a[j] == rows[j])
            ++j;
        if (j == width)
            return true;
    }
    return false;
}
static bool all_differ(const Int *a, size_t count) {
    for (size_t i = 0; i < count; ++i)
        for (size_t j = 0; j < i; ++j)
            if (a[i] == a[j])
                return false;
    return true;
}
static bool solves(const Law *l, const Int *x) {
    if (l->law.kind == CETTA_LAW_SUM) {
        Int sum = l->constant;
        for (size_t i = 0; i < l->law.count; ++i)
            sum += l->plain[i] * x[i];
        return related(l->law.relation, sum, 0);
    }
    Int a[MOST + 1], z;
    for (size_t i = 0; i < l->law.width; ++i)
        a[i] = l->places[i] == CETTA_NO_PLACE ? l->plain[i] : x[l->places[i]];
    if (l->law.kind == CETTA_LAW_DISTINCT)
        return all_differ(a, l->law.width);
    if (l->law.kind == CETTA_LAW_TABLE)
        return is_row(a, l->plain + l->law.width, l->law.width, l->law.rows);
    return plain(l->law.operation, a[0], a[1], &z) && related(l->law.relation, z, a[2]);
}
static void random_sum(Law *l) {
    *l = (Law){.law = {.kind = CETTA_LAW_SUM, .relation = below(3), .count = 1 + below(MOST)}};
    int most = between(1, 5);
    for (size_t i = 0; i < l->law.count; ++i) {
        do
            l->plain[i] = between(-most, most);
        while (!l->plain[i]);
        l->numbers[i] = cetta_small((int)l->plain[i]);
    }
    l->constant = between(-14, 14);
    l->law.constant = cetta_small((int)l->constant);
}
static void random_operation(Law *l) {
    *l = (Law){.law = {.kind = CETTA_LAW_OPERATION, .operation = below(CETTA_BIT_COUNT + 1), .width = 3}};
    bool unary = l->law.operation == CETTA_ABSOLUTE || l->law.operation >= CETTA_HIGHEST_BIT;
    for (int i = 0; i < 3; ++i) {
        l->places[i] = CETTA_NO_PLACE;
        l->plain[i] = i == 1 && unary ? 0 : between(-5, 9);
        l->numbers[i] = cetta_small((int)l->plain[i]);
        if ((i == 1 && unary) || (i < 2 && !below(5)) || (i == 2 && !below(3)))
            continue;
        /* Now and then the same unknown twice. */
        l->places[i] = l->law.count && !below(6) ? below((uint32_t)l->law.count) : l->law.count;
        l->law.count += l->places[i] == l->law.count;
    }
    l->law.relation = l->places[2] == CETTA_NO_PLACE ? below(6) : CETTA_EQUAL;
}
static void random_distinct(Law *l) {
    *l = (Law){.law = {.kind = CETTA_LAW_DISTINCT, .operation = below(2), .width = 1 + below(MOST + 1)}};
    for (size_t i = 0; i < l->law.width; ++i) {
        l->places[i] = CETTA_NO_PLACE;
        l->plain[i] = between(-3, 3);
        l->numbers[i] = cetta_small((int)l->plain[i]);
        if (l->law.count == MOST || !below(5))
            continue;
        l->places[i] = l->law.count && !below(40) ? below((uint32_t)l->law.count) : l->law.count;
        l->law.count += l->places[i] == l->law.count;
    }
}
static void random_table(Law *l) {
    *l = (Law){.law = {.kind = CETTA_LAW_TABLE, .width = 1 + below(MOST + 1), .rows = below(ROWS + 1)}};
    int reach = 1 + (int)below(4);
    for (size_t i = 0; i < l->law.width * (l->law.rows + 1); ++i) {
        l->plain[i] = between(-reach, reach);
        l->numbers[i] = cetta_small((int)l->plain[i]);
    }
    for (size_t i = 0; i < l->law.width; ++i) {
        l->places[i] = CETTA_NO_PLACE;
        if (l->law.count == MOST || !below(6))
            continue;
        l->places[i] = l->law.count && !below(6) ? below((uint32_t)l->law.count) : l->law.count;
        l->law.count += l->places[i] == l->law.count;
    }
}
static const CettaIntegerSet *made(uint32_t mask) {
    CettaInterval parts[WIDTH];
    size_t count = 0;
    for (int i = 0; i < WIDTH; ++i)
        if (mask >> i & 1u)
            parts[count++] = (CettaInterval){cetta_small(i - REACH), cetta_small(i - REACH)};
    return cetta_set_of(&n, parts, count);
}
static uint32_t random_mask(void) {
    uint32_t full = (1u << WIDTH) - 1u;
    if (below(3)) {
        int low = between(0, WIDTH - 1), high = between(low, WIDTH - 1);
        return (full >> (WIDTH - 1 - high)) & (full << low);
    }
    uint32_t mask = (seed * 2654435761u >> 7) & full;
    below(2);
    mask &= below(2) ? full : (seed >> 9) & full;
    return mask ? mask : 1u << below(WIDTH);
}
static uint32_t mask_of(const CettaIntegerSet *s) {
    uint32_t mask = 0;
    for (int i = 0; i < WIDTH; ++i)
        mask |= (uint32_t)cetta_set_has(s, cetta_small(i - REACH)) << i;
    return mask;
}

/* A look, and the looks at what the law becomes. KNOWN has the result. */
static void show(const char *what, const Law *l, const CettaIntegerSet *const *known);
static bool shows;
/* The law that the last look was about, and where its unknowns are. */
static CettaLaw last;
static size_t last_at[MOST];
static CettaLawSays settle(const CettaLaw *law, const CettaIntegerSet **known, size_t *same, bool *became) {
    CettaLaw now = *law;
    size_t at[MOST];
    for (size_t i = 0; i < law->count; ++i)
        at[i] = i;
    *became = false;
    for (int turns = 0; turns < 20; ++turns) {
        const CettaIntegerSet *here[MOST];
        for (size_t i = 0; i < now.count; ++i)
            here[i] = known[at[i]];
        CettaLawTurn t = {.n = &n, .law = &now, .known = here};
        size_t used = arena.live_bytes;
        CettaLawSays says = cetta_law_look(&t);
        /* However large or open the sets are: X = 2^X has no last round. */
        CHECK(arena.live_bytes - used < 4000000, "one look does bounded work");
        /* Whoever keeps the queue compares addresses. */
        for (size_t i = 0; i < now.count; ++i)
            CHECK(here[i] == known[at[i]] || !cetta_set_equal(here[i], known[at[i]]), "the same set is the same one");
        last = now;
        memcpy(last_at, at, sizeof(at));
        if (says == CETTA_LAW_FAILS)
            return says;
        for (size_t i = 0; i < now.count; ++i)
            known[at[i]] = here[i];
        if (says == CETTA_LAW_JOINS) {
            same[0] = at[t.same[0]];
            same[1] = at[t.same[1]];
        }
        if (says != CETTA_LAW_BECOMES)
            return says;
        *became = true;
        size_t next[MOST];
        for (size_t i = 0; i < t.instead.count; ++i)
            next[i] = at[t.from[i]];
        now = t.instead;
        memcpy(at, next, sizeof(next));
    }
    CHECK(false, "a law does not become another one for ever");
    return CETTA_LAW_RESTS;
}

/* The law has its turn as long as it changes something, as in a queue. */
static CettaLawSays until_rest(const CettaLaw *law, const CettaIntegerSet **known, size_t *same, bool *became) {
    for (int turns = 0; turns < 100; ++turns) {
        const CettaIntegerSet *before[MOST];
        memcpy(before, known, law->count * sizeof(*before));
        CettaLawSays says = settle(law, known, same, became);
        if (says != CETTA_LAW_RESTS || !memcmp(before, known, law->count * sizeof(*before)))
            return says;
    }
    CHECK(false, "bounded sets come to rest");
    return CETTA_LAW_RESTS;
}

/* A law at rest has nothing to add after a change that none of its views sees:
 * a gap, for one that looks at ends, or fewer values for a disequation. */
static long unseen_changes = 0;
static void unseen(const CettaIntegerSet *const *known) {
    const CettaIntegerSet *less[MOST], *here[MOST];
    CettaLaw law;
    size_t at[MOST];
    bool other = false;
    CHECK(cetta_law_copy(&n, &last, &law), "copy a law");
    memcpy(at, last_at, sizeof(at));
    for (size_t i = 0; i < law.count; ++i) {
        unsigned views = cetta_law_views(&law, i);
        uint32_t mask = mask_of(known[at[i]]), low = mask & -mask, high = 1u << (31 - __builtin_clz(mask));
        uint32_t part = mask & random_mask();
        if (views & CETTA_SEES_LOW)
            part |= low;
        if (views & CETTA_SEES_HIGH)
            part |= high;
        less[i] = known[at[i]];
        if ((views & CETTA_SEES_ANY) || part == mask || !(part & (part - 1)))
            continue;
        less[i] = made(part);
        other = true;
    }
    if (!other)
        return;
    ++unseen_changes;
    memcpy(here, less, sizeof(here));
    CettaLawTurn t = {.n = &n, .law = &law, .known = here};
    CettaLawSays says = cetta_law_look(&t);
    CHECK(says == CETTA_LAW_RESTS || says == CETTA_LAW_HOLDS, "what no view sees does not matter");
    for (size_t i = 0; i < law.count; ++i)
        CHECK(here[i] == less[i], "and says nothing new");
}
static long strongest = 0, decided = 0, looked = 0, by_images = 0;
static void one_law(const Law *l) {
    size_t count = l->law.count, same[2] = {0, 0};
    uint32_t given[MOST] = {0}, projection[MOST] = {0}, left[MOST] = {0};
    const CettaIntegerSet *known[MOST], *again[MOST];
    double boxes = 1;
    for (size_t i = 0; i < count; ++i) {
        given[i] = random_mask();
        /* Distinct unknowns have something to tell when they have few values. */
        if (l->law.kind == CETTA_LAW_DISTINCT)
            given[i] = (given[i] & 0x1fu << 5) | 1u << (5 + below(5));
        known[i] = made(given[i]);
        boxes *= __builtin_popcount(given[i]);
    }
    if (boxes > 4000)
        return;
    ++looked;
    bool any = false, became;
    Int x[MOST] = {0};
    int at[MOST] = {0};
    for (;;) {
        bool inside = true;
        for (size_t i = 0; i < count; ++i) {
            x[i] = at[i] - REACH;
            inside = inside && (given[i] >> at[i] & 1u);
        }
        if (inside && solves(l, x)) {
            any = true;
            for (size_t i = 0; i < count; ++i)
                projection[i] |= 1u << at[i];
        }
        size_t i = 0;
        while (i < count && ++at[i] == WIDTH)
            at[i++] = 0;
        if (i == count)
            break;
    }
    if (shows)
        show("before", l, known);
    CettaLawSays says = until_rest(&l->law, known, same, &became);
    if (shows)
        show("after ", l, known);
    CHECK(!n.failed, "there is memory");
    if (says == CETTA_LAW_FAILS) {
        CHECK(!any, "it fails only without a solution");
        ++decided;
        return;
    }
    bool all_known = true, best = true;
    for (size_t i = 0; i < count; ++i) {
        left[i] = mask_of(known[i]);
        CHECK(left[i] && !(left[i] & ~given[i]), "it proposes something smaller");
        CHECK(!(projection[i] & ~left[i]), "it keeps every solution");
        all_known = all_known && cetta_set_is_single(known[i]);
        best = best && left[i] == projection[i];
    }
    if (all_known) {
        CHECK(any, "a solved case that is wrong is refused");
        CHECK(says == CETTA_LAW_HOLDS || says == CETTA_LAW_JOINS, "and one that is right is done");
        ++decided;
    }
    bool gaps = false, units = true;
    for (size_t i = 0; i < count; ++i) {
        gaps = gaps || known[i]->count > 1;
        units = units && l->law.kind == CETTA_LAW_SUM && (l->plain[i] == 1 || l->plain[i] == -1);
    }
    if (l->law.kind == CETTA_LAW_SUM &&
        (l->law.relation != CETTA_EQUAL || (units && !gaps) || (units && count <= 2))) {
        CHECK(any && best, "this is all that follows");
        ++strongest;
    }
    if (l->law.kind == CETTA_LAW_DISTINCT && l->law.operation == CETTA_TOGETHER) {
        CHECK(any && best, "each value that is left has a choice of others");
        ++strongest;
    }
    if (l->law.kind == CETTA_LAW_TABLE) {
        CHECK(any && best, "each value that is left has a row");
        ++strongest;
    }
    if (l->law.kind == CETTA_LAW_OPERATION) {
        size_t a = l->places[0], b = l->places[1];
        int pairs = (a == CETTA_NO_PLACE ? 1 : __builtin_popcount(left[a])) * (b == CETTA_NO_PLACE ? 1 : __builtin_popcount(left[b]));
        if (pairs <= 30 && !became) {
            CHECK(any && best, "few pairs give exactly what occurs");
            ++strongest;
        } else
            ++by_images;
    }
    if (says == CETTA_LAW_HOLDS || says == CETTA_LAW_JOINS) {
        /* Everything that is left is a solution. */
        memset(at, 0, sizeof(at));
        for (;;) {
            bool inside = true;
            for (size_t i = 0; i < count; ++i) {
                x[i] = at[i] - REACH;
                inside = inside && (left[i] >> at[i] & 1u);
            }
            if (says == CETTA_LAW_JOINS)
                inside = inside && x[same[0]] == x[same[1]];
            CHECK(!inside || solves(l, x), "a law that leaves holds in all that is left");
            size_t i = 0;
            while (i < count && ++at[i] == WIDTH)
                at[i++] = 0;
            if (i == count)
                break;
        }
    } else {
        memcpy(again, known, sizeof(again));
        CettaLawSays then = settle(&l->law, again, same, &became);
        CHECK(then == CETTA_LAW_RESTS || then == CETTA_LAW_HOLDS, "at rest it goes on to rest");
        for (size_t i = 0; i < count; ++i)
            CHECK(then == CETTA_LAW_FAILS || again[i] == known[i], "a second look finds nothing");
        if (then == CETTA_LAW_RESTS)
            unseen(known);
    }
    /* More knowledge gives no less. */
    if (says != CETTA_LAW_FAILS && count) {
        const CettaIntegerSet *more[MOST];
        for (size_t i = 0; i < count; ++i) {
            uint32_t part = given[i] & (random_mask() | 1u << between(0, WIDTH - 1));
            more[i] = made(part ? part : given[i]);
        }
        if (shows)
            show("more  ", l, more);
        if (until_rest(&l->law, more, same, &became) != CETTA_LAW_FAILS)
            for (size_t i = 0; i < count; ++i)
                CHECK(cetta_set_meet(&n, more[i], known[i]) == more[i], "more knowledge in, more knowledge out");
        if (shows)
            show("gives ", l, more);
    }
}

/* The same sum far away: every unknown is moved by a number of its own. */
static void moved_sum(const Law *l) {
    static const char *const by[] = {"4611686018427387900", "-9223372036854775809", "1000000000000000000000000000000",
                                     "-18446744073709551617", "0"};
    CettaEnd shift[MOST], constant = l->law.constant;
    const CettaIntegerSet *here[MOST], *there[MOST];
    for (size_t i = 0; i < l->law.count; ++i) {
        CettaBigInteger x;
        cetta_big_init(&x);
        cetta_big_set_text(&x, by[below(5)]);
        shift[i] = cetta_end_from_big(&n, &x);
        cetta_big_free(&x);
        here[i] = made(random_mask());
        there[i] = cetta_set_image(&n, here[i], cetta_small(1), shift[i]);
        constant = cetta_end_add(&n, constant, cetta_end_negated(&n, cetta_end_times(&n, l->numbers[i], shift[i])));
    }
    CettaLaw far = l->law;
    far.constant = constant;
    size_t same[2];
    bool became;
    CettaLawSays a = until_rest(&l->law, here, same, &became), b = until_rest(&far, there, same, &became);
    /* Two unknowns that were moved apart are not the same one. */
    CHECK(a == b || (a == CETTA_LAW_JOINS && b == CETTA_LAW_RESTS) || (a == CETTA_LAW_RESTS && b == CETTA_LAW_JOINS) ||
          (a == CETTA_LAW_JOINS && b == CETTA_LAW_HOLDS) || (a == CETTA_LAW_HOLDS && b == CETTA_LAW_JOINS), "large numbers decide like small ones");
    for (size_t i = 0; a != CETTA_LAW_FAILS && b != CETTA_LAW_FAILS && i < l->law.count; ++i)
        CHECK(cetta_set_equal(there[i], cetta_set_image(&n, here[i], cetta_small(1), shift[i])), "and leave the same");
}

/* Values without an end. What is a solution in a window has to stay. */
static void open_ends(Law *l) {
    const CettaIntegerSet *known[MOST];
    size_t same[2];
    bool became;
    for (size_t i = 0; i < l->law.count; ++i) {
        CettaEnd low = below(2) ? CETTA_INF : cetta_small(between(-20, 5)), high = below(2) ? CETTA_SUP : cetta_small(between(5, 20));
        known[i] = cetta_set_interval(&n, low, high);
        if (below(3) == 0)
            known[i] = cetta_set_without(&n, known[i], cetta_small(between(-3, 3)));
    }
    const CettaIntegerSet *before[MOST];
    memcpy(before, known, sizeof(before));
    if (shows)
        show("open  ", l, known);
    CettaLawSays says = settle(&l->law, known, same, &became);
    for (int tries = 0; tries < 60; ++tries) {
        Int x[MOST];
        bool inside = true;
        for (size_t i = 0; i < l->law.count; ++i) {
            x[i] = between(-24, 24);
            inside = inside && cetta_set_has(before[i], cetta_small((int)x[i]));
        }
        if (l->law.kind == CETTA_LAW_OPERATION && l->law.operation == CETTA_POWER)
            for (size_t i = 0; i < l->law.count; ++i)
                x[i] = x[i] % 6;
        for (size_t i = 0; i < l->law.count; ++i)
            inside = inside && cetta_set_has(before[i], cetta_small((int)x[i]));
        if (!inside || !solves(l, x))
            continue;
        CHECK(says != CETTA_LAW_FAILS, "there is a solution");
        for (size_t i = 0; i < l->law.count && says != CETTA_LAW_FAILS; ++i)
            CHECK(cetta_set_has(known[i], cetta_small((int)x[i])), "a solution far out stays");
    }
}

/* ---- Expressions ---- */

static void as_data(const CettaLaw *);
enum { NAMES = 3 };
static uint64_t names_given = 100;
static Atom *as_it_is(void *context, Atom *a) {
    (void)context;
    return a;
}
static Atom *new_name(void *context) {
    (void)context;
    return atom_var_with_id(&arena, "_", var_id_from_base(++names_given));
}
static Atom *apply(void *context, const char *name, Atom *const *args, size_t count) {
    (void)context;
    Atom *parts[3] = {atom_symbol(&arena, name), args[0], count > 1 ? args[1] : NULL};
    return atom_expr(&arena, parts, (CettaExprLen)count + 1);
}
static const CettaLawTerms terms = {NULL, as_it_is, new_name, apply, false};
static const struct { const char *name; int arity; CettaOperation f; } functions[] = {
    {"*", 2, CETTA_TIMES}, {"min", 2, CETTA_LEAST}, {"max", 2, CETTA_GREATEST}, {"abs", 1, CETTA_ABSOLUTE}, {"//", 2, CETTA_QUOTIENT},
    {"rem", 2, CETTA_REMAINDER}, {"div", 2, CETTA_FLOORED}, {"mod", 2, CETTA_MODULO}, {"/\\", 2, CETTA_BITS_AND},
    {"\\/", 2, CETTA_BITS_OR}, {"xor", 2, CETTA_BITS_XOR}};
/* A random expression, and its value for X. */
static Atom *expression(int depth, const Int *x, Int *value, bool *defined) {
    if (!depth || !below(4)) {
        if (below(3)) {
            uint32_t i = below(NAMES);
            *value = x[i];
            return atom_var_with_id(&arena, "x", var_id_from_base(1u + i));
        }
        *value = between(-4, 6);
        return atom_int(&arena, *value);
    }
    Int a, b;
    Atom *args[2] = {expression(depth - 1, x, &a, defined), NULL};
    switch (below(5)) {
    case 0:
        args[1] = expression(depth - 1, x, &b, defined);
        *value = a + b;
        return apply(NULL, "+", args, 2);
    case 1:
        args[1] = expression(depth - 1, x, &b, defined);
        *value = a - b;
        return apply(NULL, "-", args, 2);
    case 2:
        *value = below(2) ? -a : -a - 1;
        return apply(NULL, *value == -a ? "-" : "\\", args, 1);
    default: {
        uint32_t f = below(sizeof(functions) / sizeof(*functions));
        b = 0;
        if (functions[f].arity == 2)
            args[1] = expression(depth - 1, x, &b, defined);
        *defined = plain(functions[f].f, a, b, value) && *defined;
        return apply(NULL, functions[f].name, args, (size_t)functions[f].arity);
    }
    }
}
/* All laws until none of them has anything to add. */
static bool consistent(CettaReading *r, const CettaIntegerSet **known) {
    bool dead[256] = {false};
    for (bool again = true; again;) {
        again = false;
        for (size_t i = 0; i < r->count; ++i) {
            CettaLawOver *l = &r->laws[i];
            const CettaIntegerSet *here[MOST + 8];
            if (dead[i])
                continue;
            for (size_t j = 0; j < l->law.count; ++j)
                here[j] = known[l->over[j]];
            CettaLawTurn t = {.n = &n, .law = &l->law, .known = here};
            CettaLawSays says = cetta_law_look(&t);
            if (says == CETTA_LAW_FAILS)
                return false;
            for (size_t j = 0; j < l->law.count; ++j)
                if (known[l->over[j]] != here[j]) {
                    known[l->over[j]] = here[j];
                    again = true;
                }
            if (says == CETTA_LAW_BECOMES) {
                size_t *over = arena_alloc(&arena, (t.instead.count + 1) * sizeof(*over));
                for (size_t j = 0; j < t.instead.count; ++j)
                    over[j] = l->over[t.from[j]];
                l->law = t.instead;
                l->over = over;
                again = true;
            }
            dead[i] = says == CETTA_LAW_HOLDS;
        }
    }
    return true;
}
/* The value of a term, if it has one. */
static bool value_of_term(const Atom *t, const Int *x, Int *value) {
    Int a = 0, b = 0;
    if (t->kind == ATOM_VAR)
        return *value = x[t->var_id.base - 1u], true;
    if (t->kind != ATOM_EXPR)
        return *value = t->ground.ival, true;
    const char *name = symbol_bytes(g_symbols, atom_symbol_current_id(t->expr.elems[0]));
    bool one = t->expr.len == 2;
    if (!value_of_term(t->expr.elems[1], x, &a) || (!one && !value_of_term(t->expr.elems[2], x, &b)))
        return false;
    if (one && !strcmp(name, "-"))
        return *value = -a, true;
    if (!strcmp(name, "\\"))
        return *value = -a - 1, true;
    if (!strcmp(name, "+") || !strcmp(name, "-"))
        return *value = *name == '+' ? a + b : a - b, true;
    for (size_t f = 0; f < sizeof(functions) / sizeof(*functions); ++f)
        if (!strcmp(name, functions[f].name))
            return plain(functions[f].f, a, b, value);
    return false;
}
/* What is said about a relation for sets of values, against each of them. */
static long always = 0, never = 0, open_verdicts = 0;
static void one_verdict(CettaRelation relation, const Atom *left, const Atom *right, const CettaReading *r) {
    Int low[NAMES], high[NAMES], x[NAMES], a, b;
    const CettaIntegerSet **known = arena_alloc(&arena, (r->variable_count + 1) * sizeof(*known));
    bool all = true, any = false, partial;
    for (int i = 0; i < NAMES; ++i) {
        low[i] = between(-5, 5);
        high[i] = low[i] + (Int)below(3);
        x[i] = low[i];
    }
    for (size_t i = 0; i < r->variable_count; ++i)
        if (!r->variables[i].made) {
            uint64_t v = r->variables[i].id.base - 1u;
            known[i] = cetta_set_interval(&n, cetta_small((int)low[v]), cetta_small((int)high[v]));
        }
    CettaVerdict says = cetta_reading_verdict(&n, r, known, &partial);
    for (int i = 0; i < NAMES;) {
        bool holds = value_of_term(left, x, &a) && value_of_term(right, x, &b) && related(relation, a, b);
        all = all && holds;
        any = any || holds;
        for (i = 0; i < NAMES && ++x[i] > high[i]; ++i)
            x[i] = low[i];
    }
    if (shows) {
        atom_print((Atom *)left, stdout);
        printf("  [%d]  ", relation);
        atom_print((Atom *)right, stdout);
        printf("\nverdict %d, all %d, any %d, partial %d\n", says, all, any, partial);
        for (int i = 0; i < NAMES; ++i)
            printf("x%d in %ld..%ld\n", i + 1, (long)low[i], (long)high[i]);
    }
    CHECK(says != CETTA_ALWAYS || all, "what always holds does so for each value");
    CHECK(says != CETTA_NEVER || !any, "what never holds does so for none");
    *(says == CETTA_ALWAYS ? &always : says == CETTA_NEVER ? &never : &open_verdicts) += 1;
    /* With numbers alone there is always a verdict. */
    for (size_t i = 0; i < r->variable_count; ++i)
        if (!r->variables[i].made) {
            CettaEnd v = cetta_small((int)low[r->variables[i].id.base - 1u]);
            known[i] = cetta_set_interval(&n, v, v);
        }
    says = cetta_reading_verdict(&n, r, known, &partial);
    bool holds = value_of_term(left, low, &a) && value_of_term(right, low, &b) && related(relation, a, b);
    CHECK(says == (holds ? CETTA_ALWAYS : CETTA_NEVER), "numbers decide");
}
static long wrong_cases = 0, right_cases = 0, undefined_cases = 0;
static void one_expression(void) {
    Int x[NAMES], a, b;
    bool defined = true;
    for (int i = 0; i < NAMES; ++i)
        x[i] = between(-5, 5);
    int depth = between(0, 4);
    Atom *left = expression(depth, x, &a, &defined), *right = expression(below(3) ? 0 : 2, x, &b, &defined), *culprit;
    CettaRelation relation = below(6);
    CettaReading r;
    CHECK(cetta_law_read(&n, &terms, relation, left, right, &r, &culprit) == CETTA_READ, "an expression is read");
    if (r.count > 200)
        return;
    one_verdict(relation, left, right, &r);
    const CettaIntegerSet **known = arena_alloc(&arena, r.variable_count * sizeof(*known));
    for (size_t i = 0; i < r.variable_count; ++i) {
        uint64_t base = r.variables[i].id.base;
        CettaEnd v = base <= NAMES ? cetta_small((int)x[base - 1u]) : 0;
        known[i] = base <= NAMES ? cetta_set_interval(&n, v, v) : cetta_all_integers;
    }
    bool holds = defined && related(relation, a, b), found = consistent(&r, known);
    CHECK(holds == found, "an expression says what its numbers say");
    *(holds ? &right_cases : defined ? &wrong_cases : &undefined_cases) += 1;
    /* A law that waits is written and read again, and says the same. */
    for (size_t i = 0; i < r.count && found; ++i) {
        CettaReading other;
        const CettaIntegerSet *every[MOST + 8];
        Atom *written, *over[MOST + 8];
        bool wide = r.laws[i].law.count <= MOST;
        for (size_t j = 0; j < r.laws[i].law.count && wide; ++j) {
            every[j] = cetta_all_integers;
            over[j] = r.variables[r.laws[i].over[j]].atom;
        }
        if (!wide || !r.laws[i].law.count)
            continue;
        as_data(&r.laws[i].law);
        written = cetta_law_write(&n, &terms, &r.laws[i].law, every, over);
        CettaRelation as;
        CHECK(written && cetta_law_relation(symbol_bytes(g_symbols, atom_symbol_current_id(written->expr.elems[0])), &as) &&
              cetta_law_read(&n, &terms, as, written->expr.elems[1], written->expr.elems[2], &other, &culprit) == CETTA_READ,
              "a law is written as a relation");
        /* On numbers both have the same verdict. */
        for (int tries = 0; tries < 6; ++tries) {
            CettaEnd at[MOST + 8];
            const CettaIntegerSet *here[MOST + 8], **there = arena_alloc(&arena, (other.variable_count + 1) * sizeof(*there));
            for (size_t j = 0; j < r.laws[i].law.count; ++j) {
                at[j] = cetta_small(between(-4, 6));
                here[j] = cetta_set_interval(&n, at[j], at[j]);
            }
            for (size_t v = 0; v < other.variable_count; ++v) {
                there[v] = cetta_all_integers;
                for (size_t j = 0; j < r.laws[i].law.count; ++j)
                    if (var_id_eq(other.variables[v].id, over[j]->var_id))
                        there[v] = here[j];
            }
            CettaReading copy = other;
            copy.laws = arena_alloc(&arena, other.count * sizeof(*copy.laws));
            memcpy(copy.laws, other.laws, other.count * sizeof(*copy.laws));
            CettaLawTurn t = {.n = &n, .law = &r.laws[i].law, .known = here};
            CettaLawSays says = cetta_law_look(&t);
            while (says == CETTA_LAW_BECOMES) {
                CettaLaw now = t.instead;
                const CettaIntegerSet *rest[MOST + 8];
                for (size_t j = 0; j < now.count; ++j)
                    rest[j] = t.known[t.from[j]];
                memcpy(here, rest, now.count * sizeof(*rest));
                CettaLaw *held = arena_alloc(&arena, sizeof(*held));
                *held = now;
                t = (CettaLawTurn){.n = &n, .law = held, .known = here};
                says = cetta_law_look(&t);
            }
            CHECK((says != CETTA_LAW_FAILS) == consistent(&copy, there), "written and read again it says the same");
        }
    }
}
/* ---- Values put into the law itself ---- */

/* Whatever a look says about a law, here somebody else puts numbers into it. The
 * sets have gaps and can be open, all operations have their turn, and the numbers
 * are computed without the code that is tested. */
typedef __int128 Wide;
static bool wide_value(CettaOperation f, long long x, long long y, Wide *z) {
    Int plain_z;
    if (f == CETTA_POWER && y >= 0) {
        /* A power beyond all numbers here stays there, with its sign. */
        const Wide far = (Wide)1 << 100;
        for (*z = 1; y > 0; --y) {
            *z *= x;
            *z = *z > far ? far : *z < -far ? -far : *z;
        }
        return true;
    }
    if (f == CETTA_SHIFT_LEFT || f == CETTA_SHIFT_RIGHT) {
        long long by = f == CETTA_SHIFT_LEFT ? y : -y;
        Wide unit = (Wide)1 << (by < 0 ? -by : by), low = by < 0 ? x / unit : 0;
        *z = by >= 0 ? x * unit : low - (low * unit > x);
        return true;
    }
    if (!plain(f, x, y, &plain_z))
        return false;
    *z = plain_z;
    return true;
}
static bool wide_related(CettaRelation relation, Wide a, Wide b) {
    return related(relation, a < b ? -1 : a > b, 0);
}
enum { WIDEST = 5, PICKS = 12 };
static bool is_true(const CettaLaw *law, const long long *x) {
    if (law->kind == CETTA_LAW_SUM) {
        Wide sum = law->constant / 2;
        for (size_t i = 0; i < law->count; ++i)
            sum += (Wide)(law->numbers[i] / 2) * x[i];
        return wide_related(law->relation, sum, 0);
    }
    long long a[WIDEST];
    Wide z;
    for (size_t i = 0; i < law->width; ++i)
        a[i] = law->places[i] == CETTA_NO_PLACE ? law->numbers[i] / 2 : x[law->places[i]];
    if (law->kind == CETTA_LAW_DISTINCT)
        return all_differ(a, law->width);
    if (law->kind == CETTA_LAW_TABLE) {
        long long rows[WIDEST * ROWS];
        for (size_t i = 0; i < law->width * law->rows; ++i)
            rows[i] = law->numbers[law->width + i] / 2;
        return is_row(a, rows, law->width, law->rows);
    }
    return wide_value(law->operation, a[0], a[1], &z) && wide_related(law->relation, z, a[2]);
}
static const CettaIntegerSet *with_gaps(long long member) {
    CettaInterval parts[8];
    size_t count = below(6);
    for (size_t i = 0; i < count; ++i) {
        int low = (int)between(-20, 20);
        parts[i] = (CettaInterval){cetta_small(low), cetta_small(low + (int)below(3))};
    }
    parts[count++] = (CettaInterval){cetta_small((int)member), cetta_small((int)member + (int)below(2))};
    if (!below(12))
        parts[count++] = (CettaInterval){CETTA_INF, cetta_small((int)between(-30, -15))};
    if (!below(12))
        parts[count++] = (CettaInterval){cetta_small((int)between(15, 30)), CETTA_SUP};
    return cetta_set_of(&n, parts, count);
}
static long long some_value(const CettaIntegerSet *set) {
    CettaInterval p = set->at[below((uint32_t)set->count)];
    if (p.low == CETTA_INF)
        return p.high == CETTA_SUP ? between(-40, 40) : p.high / 2 - (long long)below(30);
    long long width = p.high == CETTA_SUP ? 29 : (p.high - p.low) / 2;
    return p.low / 2 + (long long)below((uint32_t)(width > 29 ? 30 : width + 1));
}
/* False if a set has numbers that no machine word has. The test on large sums
 * looks at those. */
static bool some_values(const CettaLaw *law, const CettaIntegerSet *const *sets, long long *x) {
    for (size_t i = 0; i < law->count; ++i) {
        for (size_t j = 0; j < sets[i]->count; ++j)
            if ((sets[i]->at[j].low | sets[i]->at[j].high) & 1)
                return false;
        x[i] = some_value(sets[i]);
    }
    return true;
}
static long put_in = 0, held_after = 0, solved_after = 0, verdicts_put_in = 0;
static void values_put_in(int number) {
    static char where_now[64];
    running = where_now;
    seed = (uint32_t)number * 7919u + 31u;
    snprintf(where_now, sizeof(where_now), "in the law %d with values", number);
    ArenaMark start = arena_mark(&arena);
    CettaEnd numbers[WIDEST * (ROWS + 1)];
    size_t places[WIDEST];
    CettaLaw law = {.numbers = numbers, .places = places};
    long long x[WIDEST], y[WIDEST];
    for (int i = 0; i < WIDEST; ++i)
        x[i] = between(-15, 15);
    if (!below(4)) {
        law.kind = CETTA_LAW_DISTINCT;
        law.operation = below(2);
        law.width = 1 + below(WIDEST);
        for (size_t i = 0; i < law.width; ++i) {
            bool given = !below(6);
            numbers[i] = cetta_small((int)between(-15, 15));
            places[i] = given ? CETTA_NO_PLACE : law.count++;
        }
    } else if (!below(4)) {
        /* Some rows are near to X. */
        law.kind = CETTA_LAW_TABLE;
        law.width = 1 + below(WIDEST);
        law.rows = 1 + below(ROWS);
        for (size_t i = 0; i < law.width; ++i) {
            bool given = !below(6);
            numbers[i] = cetta_small((int)between(-15, 15));
            for (size_t r = 1; r <= law.rows; ++r)
                numbers[r * law.width + i] = below(3) ? (given ? numbers[i] : cetta_small((int)x[law.count]))
                                                      : cetta_small((int)between(-15, 15));
            places[i] = given ? CETTA_NO_PLACE : law.count++;
        }
    } else if (below(2)) {
        long long sum = 0;
        law.kind = CETTA_LAW_SUM;
        law.relation = below(4) ? CETTA_EQUAL : below(3);
        law.count = 1 + below(WIDEST);
        for (size_t i = 0; i < law.count; ++i) {
            long long f;
            do
                f = between(-6, 6);
            while (!f);
            numbers[i] = cetta_small((int)f);
            sum += f * x[i];
        }
        /* X is a solution, or nearly. */
        law.constant = cetta_small((int)(-sum + (below(3) ? 0 : between(-3, 3))));
    } else {
        Wide z;
        law.kind = CETTA_LAW_OPERATION;
        law.width = 3;
        law.operation = below(CETTA_BIT_COUNT + 1);
        bool unary = law.operation == CETTA_ABSOLUTE || law.operation >= CETTA_HIGHEST_BIT;
        long long a[3] = {between(-15, 15), unary ? 0 : between(-9, 15), 0};
        a[2] = wide_value(law.operation, a[0], a[1], &z) && z > -1000000 && z < 1000000 ? (long long)z : between(-20, 20);
        for (int i = 0; i < 3; ++i) {
            numbers[i] = cetta_small((int)a[i]);
            places[i] = CETTA_NO_PLACE;
            if ((i == 1 && unary) || (i < 2 && !below(5)) || (i == 2 && !below(3)))
                continue;
            size_t at = law.count && !below(6) ? below((uint32_t)law.count) : law.count;
            places[i] = at;
            if (at == law.count)
                x[law.count++] = a[i];
        }
        law.relation = places[2] == CETTA_NO_PLACE ? below(6) : CETTA_EQUAL;
    }
    const CettaIntegerSet *given[WIDEST], *known[WIDEST];
    for (size_t i = 0; i < law.count; ++i)
        given[i] = known[i] = with_gaps(x[i]);
    CettaLawTurn t = {.n = &n, .law = &law, .known = known};
    CettaLawSays says = cetta_law_look(&t);
    if (shows) {
        printf("kind %d relation %d operation %d constant %lld, says %d\n", law.kind, law.relation, law.operation,
               (long long)law.constant / 2, says);
        for (size_t i = 0; i < (law.kind == CETTA_LAW_SUM ? law.count : law.width); ++i)
            printf(" number %lld at %d", (long long)numbers[i] / 2, law.width ? (int)places[i] : (int)i);
        puts("");
        for (size_t i = 0; i < law.count; ++i) {
            atom_print(cetta_set_write(&n, &terms, given[i]), stdout);
            fputs("   left ", stdout);
            atom_print(cetta_set_write(&n, &terms, known[i]), stdout);
            puts("");
        }
    }
    ++put_in;
    /* What a law becomes has a look of its own. */
    bool solved = says != CETTA_LAW_FAILS && says != CETTA_LAW_BECOMES;
    for (size_t i = 0; i < law.count && says != CETTA_LAW_FAILS; ++i)
        solved = solved && cetta_set_is_single(known[i]);
    held_after += says == CETTA_LAW_HOLDS;
    if (solved && some_values(&law, known, y)) {
        ++solved_after;
        CHECK(is_true(&law, y), "one value is left for each unknown, and with these the law is true");
    }
    for (int pick = 0; pick < PICKS; ++pick) {
        /* From what there was: no solution is lost. */
        if (pick)
            some_values(&law, given, y);
        else
            memcpy(y, x, sizeof(y));
        bool holds = is_true(&law, y);
        CHECK(!holds || says != CETTA_LAW_FAILS, "a law that fails has no solution");
        /* With a value for each unknown the law is decided. */
        const CettaIntegerSet *values[WIDEST];
        for (size_t i = 0; i < law.count; ++i)
            values[i] = cetta_set_interval(&n, cetta_small((int)y[i]), cetta_small((int)y[i]));
        CettaLawTurn last = {.n = &n, .law = &law, .known = values};
        CettaLawSays decided = cetta_law_look(&last);
        CHECK(decided == (holds ? CETTA_LAW_HOLDS : CETTA_LAW_FAILS) ||
              (decided == CETTA_LAW_BECOMES && holds == is_true(&last.instead, y)), "a law about values is true or false");
        for (size_t i = 0; i < law.count && holds && says != CETTA_LAW_FAILS; ++i)
            CHECK(cetta_set_has(known[i], cetta_small((int)y[i])), "a solution keeps its values");
        if (says == CETTA_LAW_FAILS)
            continue;
        /* From what is left. */
        if (!some_values(&law, known, y))
            continue;
        if (says == CETTA_LAW_HOLDS)
            CHECK(is_true(&law, y), "a law that holds is true for all that is left");
        if (says == CETTA_LAW_JOINS && cetta_set_has(known[t.same[1]], cetta_small((int)y[t.same[0]]))) {
            y[t.same[1]] = y[t.same[0]];
            CHECK(is_true(&law, y), "a law that joins two is true when they are equal");
        }
        if (says == CETTA_LAW_BECOMES) {
            long long z[WIDEST] = {0};
            for (size_t i = 0; i < t.instead.count; ++i)
                z[i] = y[t.from[i]];
            CHECK(is_true(&law, y) == is_true(&t.instead, z), "what a law becomes says the same about all that is left");
        }
    }
    /* The same law as a truth value, if it can be read as a relation. */
    size_t over[WIDEST] = {0, 1, 2, 3, 4};
    if (law.kind != CETTA_LAW_SUM && law.kind != CETTA_LAW_OPERATION) {
        arena_reset(&arena, start);
        return;
    }
    CettaLawVariable variables[WIDEST] = {{.made = false}};
    CettaLawOver one = {.law = law, .over = over};
    CettaReading reading = {.laws = &one, .count = 1, .variables = variables, .variable_count = law.count};
    const CettaIntegerSet *sets[WIDEST];
    bool partial;
    memcpy(sets, given, sizeof(sets));
    CettaVerdict verdict = cetta_reading_verdict(&n, &reading, sets, &partial);
    verdicts_put_in += verdict != CETTA_OPEN;
    for (int pick = 0; pick < PICKS; ++pick) {
        some_values(&law, given, y);
        CHECK(verdict == CETTA_OPEN || is_true(&law, y) == (verdict == CETTA_ALWAYS), "a verdict is right for each value");
        for (size_t i = 0; i < law.count; ++i)
            sets[i] = cetta_set_interval(&n, cetta_small((int)y[i]), cetta_small((int)y[i]));
        CettaVerdict of_numbers = cetta_reading_verdict(&n, &reading, sets, &partial);
        if (shows)
            printf(" with %lld %lld: true %d verdict %d partial %d\n", y[0], law.count > 1 ? y[1] : 0, is_true(&law, y), of_numbers, partial);
        CHECK(of_numbers == (is_true(&law, y) ? CETTA_ALWAYS : CETTA_NEVER), "and numbers alone have one");
    }
    arena_reset(&arena, start);
}

/* A look has a last round. If that round leaves one value for each unknown, these
 * values still have to be put into the sum. */
static void last_round(void) {
    static const struct { int constant, factors[3], count[3], ends[3][6][2]; } cases[] = {
        {-7, {-4, 6, 5}, {4, 4, 1}, {{{-18, -16}, {-2, 2}, {7, 8}, {17, 18}}, {{-7, -5}, {3, 3}, {11, 15}, {18, 18}}, {{1, 3}}}},
        {-5, {6, 5, -4}, {4, 2, 4}, {{{-18, -17}, {-7, -7}, {13, 14}, {19, 20}}, {{-18, -15}, {12, 12}}, {{-5, -4}, {3, 3}, {7, 8}, {15, 17}}}},
        {3, {-5, 4, -6}, {4, 2, 2}, {{{-18, -18}, {3, 3}, {11, 13}, {17, 21}}, {{-19, -17}, {-12, -11}}, {{-19, -17}, {-2, -2}}}}};
    for (size_t c = 0; c < sizeof(cases) / sizeof(*cases); ++c) {
        CettaEnd factors[3];
        const CettaIntegerSet *known[3];
        for (int i = 0; i < 3; ++i) {
            CettaInterval parts[6];
            factors[i] = cetta_small(cases[c].factors[i]);
            for (int j = 0; j < cases[c].count[i]; ++j)
                parts[j] = (CettaInterval){cetta_small(cases[c].ends[i][j][0]), cetta_small(cases[c].ends[i][j][1])};
            known[i] = cetta_set_of(&n, parts, (size_t)cases[c].count[i]);
        }
        CettaLaw law = {.kind = CETTA_LAW_SUM, .relation = CETTA_EQUAL, .count = 3,
                        .constant = cetta_small(cases[c].constant), .numbers = factors};
        CettaLawTurn t = {.n = &n, .law = &law, .known = known};
        CettaEnd sum = law.constant;
        bool single = true;
        CettaLawSays says = cetta_law_look(&t);
        for (int i = 0; i < 3; ++i) {
            single = single && cetta_set_is_single(known[i]);
            sum = cetta_end_add(&n, sum, cetta_end_times(&n, factors[i], cetta_set_low(known[i])));
        }
        CHECK(says != CETTA_LAW_HOLDS || (single && !sum), "what comes last is checked as well");
    }
}
static void texts(void) {
    const struct { const char *name; int left, k; } none[] = {{NULL, 0, 0}};
    (void)none;
    Atom *x = atom_var_with_id(&arena, "x", var_id_from_base(1)), *culprit;
    CettaReading r;
    /* As deep as one likes. */
    Atom *deep = x;
    for (int i = 0; i < 100000; ++i)
        deep = apply(NULL, i % 2 ? "+" : "-", (Atom *[]){deep, atom_int(&arena, 1)}, 2);
    CHECK(cetta_law_read(&n, &terms, CETTA_EQUAL, deep, atom_int(&arena, 7), &r, &culprit) == CETTA_READ && r.count == 1 &&
          r.laws[0].law.count == 1 && r.laws[0].law.constant == cetta_small(-7), "a hundred thousand levels");
    /* Unknowns that cancel are integers still, and what is left is decided. */
    Atom *zero = apply(NULL, "-", (Atom *[]){x, x}, 2);
    CHECK(cetta_law_read(&n, &terms, CETTA_DIFFERENT, zero, atom_int(&arena, 0), &r, &culprit) == CETTA_READ && r.count == 1 &&
          !r.laws[0].law.count && r.variable_count == 1, "x - x is no unknown");
    const CettaIntegerSet *known[1] = {cetta_all_integers};
    CHECK(!consistent(&r, known), "x - x differs from 0: decided at once");
    CHECK(cetta_law_read(&n, &terms, CETTA_EQUAL, x, atom_symbol(&arena, "a"), &r, &culprit) == CETTA_READ_NO_EXPRESSION &&
          atom_is_symbol(culprit, "a"), "a is no expression");
    /* A set as a range, and back. */
    CettaInterval parts[] = {{CETTA_INF, cetta_small(-3)}, {cetta_small(1), cetta_small(1)}, {cetta_small(4), cetta_small(9)}};
    const CettaIntegerSet *set = cetta_set_of(&n, parts, 3), *back;
    CHECK(cetta_set_read(&n, &terms, cetta_set_write(&n, &terms, set), &back, &culprit) == CETTA_READ && cetta_set_equal(set, back),
          "a range has the same set");
    Atom *others = apply(NULL, "\\", (Atom *[]){cetta_set_write(&n, &terms, set)}, 1);
    CHECK(cetta_set_read(&n, &terms, others, &back, &culprit) == CETTA_READ && cetta_set_equal(cetta_set_rest(&n, set), back), "all others");
}

static void show(const char *what, const Law *l, const CettaIntegerSet *const *known) {
    char *end;
    printf("%s kind %d relation %d operation %d constant %lld:", what, l->law.kind, l->law.relation, l->law.operation, l->constant);
    for (size_t i = 0; i < l->law.width; ++i)
        printf(l->places[i] == CETTA_NO_PLACE ? " %lld" : " x%lld", l->places[i] == CETTA_NO_PLACE ? l->plain[i] : (long long)l->places[i]);
    for (size_t i = 0; i < l->law.count; ++i) {
        printf(l->law.kind == CETTA_LAW_SUM ? "  %lld*x%zu in" : "  %.0lld x%zu in", l->law.kind == CETTA_LAW_SUM ? l->plain[i] : 0ll, i);
        for (size_t j = 0; j < known[i]->count; ++j) {
            CettaInterval p = known[i]->at[j];
            for (int k = 0; k < 2; ++k) {
                CettaEnd e = k ? p.high : p.low;
                CettaBigInteger x;
                cetta_big_init(&x);
                end = cetta_end_is_open(e) || !cetta_end_to_big(&x, e) ? NULL : cetta_big_text(&x);
                printf("%s%.40s", k ? ".." : " ", end ? end : "open");
                free(end);
                cetta_big_free(&x);
            }
        }
    }
    puts("");
}
static bool shows = false;

/* Without the unknowns that have their value the law says the same about the
 * others. */
static void folded(const Law *l) {
    const CettaIntegerSet *known[MOST], *rest[MOST];
    size_t from[MOST], same[2];
    Int x[MOST] = {0};
    CettaLaw less;
    bool became;
    for (size_t i = 0; i < l->law.count; ++i) {
        CettaEnd v = cetta_small((int)(x[i] = between(-REACH, REACH)));
        known[i] = below(2) ? cetta_set_interval(&n, v, v) : cetta_all_integers;
    }
    CHECK(cetta_law_fold(&n, &l->law, known, &less, from), "fold a law");
    size_t open = 0;
    for (size_t i = 0; i < l->law.count; ++i)
        open += !cetta_set_is_single(known[i]);
    CHECK(less.count == open, "what is known is no unknown");
    for (size_t i = 0; i < less.count; ++i)
        rest[i] = cetta_set_interval(&n, cetta_small((int)x[from[i]]), cetta_small((int)x[from[i]]));
    CHECK((settle(&less, rest, same, &became) != CETTA_LAW_FAILS) == solves(l, x), "a folded law says the same");
}
/* A law is a row of integers, and is read again from it. */
static void as_data(const CettaLaw *law) {
    size_t size = cetta_law_size(law), numbers = law->kind == CETTA_LAW_SUM ? law->count : law->width * (law->rows + 1);
    CettaEnd *row = arena_alloc(&arena, (size + 1) * sizeof(*row));
    CettaLaw back;
    cetta_law_to_numbers(law, row);
    bool same = cetta_law_from_numbers(&n, row, size, law->count, &back);
    CHECK(same && back.kind == law->kind && back.relation == law->relation && back.operation == law->operation &&
          back.count == law->count && back.width == law->width && back.rows == law->rows &&
          !cetta_end_compare(back.constant, law->constant), "a law is a row of integers");
    for (size_t i = 0; i < numbers && same; ++i)
        CHECK(!cetta_end_compare(back.numbers[i], law->numbers[i]), "with its numbers");
    for (size_t i = 0; i < law->width && same; ++i)
        CHECK(back.places[i] == law->places[i], "and its places");
    row[size] = cetta_small(1);
    CHECK(!cetta_law_from_numbers(&n, row, size, law->count + 1, &back), "about as many unknowns");
    for (size_t other = 0; other <= size + 1; ++other)
        CHECK(other == size || !cetta_law_from_numbers(&n, row, other, law->count, &back) ||
              (law->kind == CETTA_LAW_TABLE && other + law->width * (law->rows - back.rows) == size), "and of its size");
}
static void law_of(int i) {
    static char where[64];
    running = where;
    Law l;
    ArenaMark start = arena_mark(&arena);
    seed = (uint32_t)i * 7919u + 17u;
    snprintf(where, sizeof(where), "in case %d", i);
    if (i % 2)
        random_sum(&l);
    else if (i % 8 == 4)
        random_distinct(&l);
    else if (i % 8 == 2)
        random_table(&l);
    else
        random_operation(&l);
    l.law.numbers = l.numbers;
    l.law.places = l.places;
    one_law(&l);
    if (i % 2 && i % 5 == 0)
        moved_sum(&l);
    if (i % 3 == 0)
        open_ends(&l);
    folded(&l);
    as_data(&l.law);
    arena_reset(&arena, start);
}

int main(int argc, char **argv) {
    static SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    arena_init(&arena);
    ArenaMark start = arena_mark(&arena);
    static char where[64];
    running = where;
    /* l71 is the law 71 alone, with what it looks at, e5 the expression 5, and t the texts. */
    const char *only = argc > 1 ? argv[1] : NULL;
    int chosen = only ? atoi(only + 1) : 0;
    shows = only != NULL;
    if (shows)
        setvbuf(stdout, NULL, _IONBF, 0);
    if (only && *only == 'v') {
        values_put_in(chosen);
        return failures != 0;
    }
    if (only && *only == 'l')
        law_of(chosen);
    for (int i = 0; !only && i < 50000 && failures < 12; ++i)
        law_of(i);
    if (!only)
        law_of(62555);
    running = where;
    for (int i = chosen; (!only || (*only == 'e' && i == chosen)) && i < 30000 && failures < 12; ++i) {
        seed = (uint32_t)i * 104729u + 5u;
        snprintf(where, sizeof(where), "in expression %d", i);
        one_expression();
        arena_reset(&arena, start);
    }
    if (only && *only != 't')
        return failures != 0;
    last_round();
    for (int i = 0; !only && i < 60000 && failures < 12; ++i)
        values_put_in(i);
    texts();
    if (only)
        return failures != 0;
    CHECK(looked > 40000 && strongest > 20000 && decided > 12000 && by_images > 900, "the cases reach everything");
    CHECK(held_after > 10000 && solved_after > 8000 && verdicts_put_in > 5000, "values are put into laws of each kind");
    CHECK(always > 2000 && never > 8000 && open_verdicts > 3000, "there are all verdicts");
    CHECK(wrong_cases > 10000 && right_cases > 10000 && undefined_cases > 1000, "so do the expressions");
    printf("values put into %ld laws: %ld hold, %ld are solved, %ld have a verdict\n", put_in, held_after, solved_after, verdicts_put_in);
    printf("%ld laws, %ld unseen changes, %ld with the strongest result, %ld decided, %ld by images; %ld right, %ld wrong, %ld undefined expressions; "
           "verdicts: %ld always, %ld never, %ld open\n",
           looked, unseen_changes, strongest, decided, by_images, right_cases, wrong_cases, undefined_cases, always, never, open_verdicts);
    arena_free(&arena);
    symbol_table_free(&symbols);
    if (failures) {
        fprintf(stderr, "%d failures\n", failures);
        return 1;
    }
    puts("PASS: the laws keep every solution, refuse every wrong case and rest where they should");
    return 0;
}
