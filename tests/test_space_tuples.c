/* A relation kept as a table of tuples agrees with a plain list of its
 * tuples under random adds, removals, membership tests, walks and counts
 * with random bound columns, for every supported arity and id ranges small enough
 * to collide; walks build sides on the way, which later adds and removals
 * keep in step.  The ids the table tells its caller it holds are exactly the
 * ids the list holds, and trimming after each removal keeps the dead numbers
 * within twice the columns the tuples fill plus 64 and the tuples' room
 * within four times them (at least 64), the hash within twice the room:
 * through random runs, a table emptied down to a few tuples, and churn over
 * ids never seen before.  A dated table shows with each tuple the date it
 * was added with, and walks its tuples in the order of their dates. */
#include "space_tuples.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    CettaDenseId *items;
    uint64_t *dates;
    size_t len, cap;
    uint32_t arity;
    bool dated;
} Plain;

static bool plain_find(const Plain *p, const CettaDenseId *t, size_t *at) {
    for (size_t i = 0; i < p->len; i++)
        if (!memcmp(p->items + i * p->arity, t, p->arity * sizeof(*t))) {
            if (at)
                *at = i;
            return true;
        }
    return false;
}

static bool plain_add(Plain *p, const CettaDenseId *t) {
    if (plain_find(p, t, NULL))
        return false;
    if (p->len == p->cap) {
        p->cap = p->cap ? p->cap * 2 : 64;
        p->items = realloc(p->items, p->cap * p->arity * sizeof(*t));
        p->dates = realloc(p->dates, p->cap * sizeof(*p->dates));
    }
    memcpy(p->items + p->len * p->arity, t, p->arity * sizeof(*t));
    p->dates[p->len] = p->dated ? t[p->arity] : 0u;
    p->len++;
    return true;
}

static bool plain_remove(Plain *p, const CettaDenseId *t) {
    size_t at;
    if (!plain_find(p, t, &at))
        return false;
    p->len--;
    memmove(p->items + at * p->arity, p->items + p->len * p->arity,
            p->arity * sizeof(*t));
    p->dates[at] = p->dates[p->len];
    return true;
}

static bool plain_matches(const Plain *p, size_t i, const CettaDenseId *fixed) {
    for (uint32_t c = 0; c < p->arity; c++)
        if (fixed[c] != CETTA_DENSE_ANY && p->items[i * p->arity + c] != fixed[c])
            return false;
    return true;
}

typedef struct {
    const Plain *plain;
    const CettaDenseId *fixed;
    uint64_t seen;
    bool ok;
} Check;

static bool check_visit(void *context, const CettaDenseId *tuple) {
    Check *check = context;
    check->seen++;
    for (uint32_t c = 0; c < check->plain->arity; c++)
        if (check->fixed[c] != CETTA_DENSE_ANY && tuple[c] != check->fixed[c])
            check->ok = false;
    size_t at = 0u;
    if (!plain_find(check->plain, tuple, &at) ||
        (check->plain->dated &&
         tuple[check->plain->arity] != check->plain->dates[at]))
        check->ok = false;
    return true;
}

typedef struct {
    Check check;
    uint64_t date;
} Dates;

static bool check_date(void *context, const CettaDenseId *tuple) {
    Dates *dates = context;
    if (tuple[dates->check.plain->arity] < dates->date)
        dates->check.ok = false;
    dates->date = tuple[dates->check.plain->arity];
    return check_visit(&dates->check, tuple);
}

static bool stop_at_first(void *context, const CettaDenseId *tuple) {
    (void)tuple;
    ++*(uint32_t *)context;
    return false;
}

/* Every tuple once, that of the earliest date first; a visit can stop it. */
static void check_dates(const CettaTupleTable *table, const Plain *plain) {
    CettaDenseId any[CETTA_TUPLE_MAX_ARITY];
    for (uint32_t c = 0; c < plain->arity; c++)
        any[c] = CETTA_DENSE_ANY;
    Dates dates = {{.plain = plain, .fixed = any, .ok = true}, 0u};
    assert(cetta_tuple_table_each_by_date(table, check_date, &dates));
    assert(dates.check.ok && dates.check.seen == plain->len);
    uint32_t visits = 0u;
    assert(cetta_tuple_table_each_by_date(table, stop_at_first, &visits) ==
           (plain->len == 0u));
    assert(visits == (plain->len != 0u));
}

/* The ids the caller holds, as the table told it: each id told held while
 * not held, released while held. */
typedef struct {
    uint8_t *held;
    size_t cap;
    bool ok;
} Held;

static void held_mark(Held *h, CettaDenseId id, uint8_t value) {
    if (id >= h->cap) {
        size_t cap = h->cap ? h->cap : 1024u;
        while (cap <= id)
            cap *= 2u;
        h->held = realloc(h->held, cap);
        memset(h->held + h->cap, 0, cap - h->cap);
        h->cap = cap;
    }
    if (h->held[id] == value)
        h->ok = false;
    h->held[id] = value;
}

static void on_held(void *context, CettaDenseId id) {
    held_mark(context, id, 1u);
}

static void on_released(void *context, CettaDenseId id) {
    held_mark(context, id, 0u);
}

static void on_numbered(void *context, CettaDenseId id) {
    Held *seen = context;
    held_mark(seen, id, 1u);
}

/* The caller holds exactly the ids the list holds, and the table lists
 * exactly those; its bounds hold after trimming. */
static void check_held(const CettaTupleTable *table, const Plain *plain,
                       const Held *held) {
    assert(held->ok);
    Held listed = {.ok = true};
    cetta_tuple_table_each_numbered(table, on_numbered, &listed);
    assert(listed.ok);
    uint8_t *expected = calloc(held->cap ? held->cap : 1u, 1u);
    for (size_t i = 0; i < plain->len * plain->arity; i++) {
        assert(plain->items[i] < held->cap);
        expected[plain->items[i]] = 1u;
    }
    uint32_t live = 0u;
    for (size_t id = 0; id < held->cap; id++) {
        assert(held->held[id] == expected[id]);
        assert((id < listed.cap ? listed.held[id] : 0u) == expected[id]);
        live += expected[id];
    }
    assert(table->len - table->dead == live);
    free(expected);
    free(listed.held);
}

static void check_trimmed(const CettaTupleTable *table) {
    assert((uint64_t)table->dead <=
           2u * (uint64_t)table->count * table->arity + 64u);
    assert(table->tuple_cap < 128u ||
           4u * (uint64_t)table->count >= table->tuple_cap);
    assert(!table->hash || table->hash_mask + 1u <= 2u * table->tuple_cap);
}

static uint64_t rnd_state = 0x9e3779b97f4a7c15u;
static uint64_t rnd(void) {
    rnd_state ^= rnd_state << 13;
    rnd_state ^= rnd_state >> 7;
    rnd_state ^= rnd_state << 17;
    return rnd_state;
}

static void run(uint32_t arity, uint32_t range, uint32_t steps, bool dated) {
    CettaTupleTable table;
    assert(cetta_tuple_table_init(&table, arity));
    if (dated)
        cetta_tuple_table_date(&table);
    Plain plain = {.arity = arity, .dated = dated};
    Held held = {.ok = true};
    CettaDenseId t[CETTA_TUPLE_MAX_ARITY + 1u], fixed[CETTA_TUPLE_MAX_ARITY];
    /* The first half of the dates in order, then any. */
    for (uint32_t step = 0; step < steps; step++) {
        for (uint32_t c = 0; c < arity; c++)
            t[c] = 1000u + rnd() % range;
        t[arity] = step < steps / 2u ? step + 1u : rnd() % steps;
        uint32_t op = rnd() % 10u;
        if (op < 5) {
            bool oom = false;
            bool added = cetta_tuple_table_add(&table, t, &oom, on_held, &held);
            assert(!oom);
            assert(added == plain_add(&plain, t));
        } else if (op < 8) {
            assert(cetta_tuple_table_remove(&table, t, on_released, &held) ==
                   plain_remove(&plain, t));
            assert(cetta_tuple_table_trim(&table));
            check_trimmed(&table);
        } else {
            assert(cetta_tuple_table_contains(&table, t) == plain_find(&plain, t, NULL));
        }
        assert(cetta_tuple_table_tuples(&table) == plain.len);
        if (step % 7u == 0u) {
            for (uint32_t c = 0; c < arity; c++)
                fixed[c] = rnd() % 3u ? CETTA_DENSE_ANY : 1000u + rnd() % range;
            uint64_t expected = 0;
            for (size_t i = 0; i < plain.len; i++)
                expected += plain_matches(&plain, i, fixed);
            Check check = {.plain = &plain, .fixed = fixed, .ok = true};
            assert(cetta_tuple_table_each(&table, fixed, check_visit, &check));
            assert(check.ok && check.seen == expected);
            assert(cetta_tuple_table_count(&table, fixed) == expected);
            check_held(&table, &plain, &held);
            if (dated)
                check_dates(&table, &plain);
        }
    }
    check_held(&table, &plain, &held);
    printf("arity %u, ids %u, %u steps%s: %zu tuples held, %llu bytes; sides kept:",
           arity, range, steps, dated ? ", dated" : "", plain.len,
           (unsigned long long)cetta_tuple_table_bytes(&table));
    for (uint32_t c = 0; c < arity; c++)
        printf(" %d", table.side_kept[c]);
    printf("\n");
    cetta_tuple_table_free(&table);
    free(plain.items);
    free(plain.dates);
    free(held.held);
}

/* Fill a table with FILL tuples over a wide range, walking to build every
 * side, then remove all but KEEP: the room and the numbering come down to
 * the few, and the tuples left answer as before. */
static void drain(uint32_t arity, uint32_t fill, uint32_t keep) {
    CettaTupleTable table;
    assert(cetta_tuple_table_init(&table, arity));
    Plain plain = {.arity = arity};
    Held held = {.ok = true};
    CettaDenseId t[CETTA_TUPLE_MAX_ARITY], fixed[CETTA_TUPLE_MAX_ARITY];
    while (plain.len < fill) {
        for (uint32_t c = 0; c < arity; c++)
            t[c] = rnd() % (4u * fill);
        bool oom = false;
        assert(cetta_tuple_table_add(&table, t, &oom, on_held, &held) ==
               plain_add(&plain, t));
    }
    for (uint32_t c = 0; c < arity; c++) {
        for (uint32_t d = 0; d < arity; d++)
            fixed[d] = d == c ? plain.items[c] : CETTA_DENSE_ANY;
        for (int probe = 0; probe < 4; probe++)
            (void)cetta_tuple_table_count(&table, fixed);
    }
    uint64_t full = cetta_tuple_table_bytes(&table);
    while (plain.len > keep) {
        size_t at = rnd() % plain.len;
        memcpy(t, plain.items + at * arity, arity * sizeof(*t));
        assert(cetta_tuple_table_remove(&table, t, on_released, &held));
        assert(plain_remove(&plain, t));
        assert(cetta_tuple_table_trim(&table));
        check_trimmed(&table);
    }
    check_held(&table, &plain, &held);
    for (size_t i = 0; i < plain.len; i++) {
        for (uint32_t c = 0; c < arity; c++)
            fixed[c] = rnd() % 2u ? CETTA_DENSE_ANY : plain.items[i * arity + c];
        uint64_t expected = 0;
        for (size_t j = 0; j < plain.len; j++)
            expected += plain_matches(&plain, j, fixed);
        Check check = {.plain = &plain, .fixed = fixed, .ok = true};
        assert(cetta_tuple_table_each(&table, fixed, check_visit, &check));
        assert(check.ok && check.seen == expected);
        assert(cetta_tuple_table_contains(&table, plain.items + i * arity));
    }
    uint64_t left = cetta_tuple_table_bytes(&table);
    assert(table.tuple_cap <= 128u && table.len <= 3u * keep * arity + 64u &&
           table.cap <= (2u * table.len > 64u ? 2u * table.len : 64u));
    printf("arity %u drained from %u to %u tuples: %llu bytes, then %llu\n",
           arity, fill, keep, (unsigned long long)full,
           (unsigned long long)left);
    cetta_tuple_table_free(&table);
    free(plain.items);
    free(plain.dates);
    free(held.held);
}

/* Tuples over ids never seen before, each added and removed: the dead pile
 * up to the bound and are dropped, while a few tuples stay throughout. */
static void churn(uint32_t arity, uint32_t rounds) {
    CettaTupleTable table;
    assert(cetta_tuple_table_init(&table, arity));
    Plain plain = {.arity = arity};
    Held held = {.ok = true};
    CettaDenseId t[CETTA_TUPLE_MAX_ARITY];
    CettaDenseId fresh = 0u;
    uint32_t most = 0u;
    for (uint32_t round = 0; round < rounds; round++) {
        for (uint32_t c = 0; c < arity; c++)
            t[c] = round % 16u == 0u ? rnd() % 8u : 100u + fresh++;
        bool oom = false;
        bool added = cetta_tuple_table_add(&table, t, &oom, on_held, &held);
        assert(added == plain_add(&plain, t));
        if (round % 16u != 0u) {
            assert(cetta_tuple_table_remove(&table, t, on_released, &held));
            assert(plain_remove(&plain, t));
            assert(cetta_tuple_table_trim(&table));
            check_trimmed(&table);
        }
        if (table.len > most)
            most = table.len;
    }
    check_held(&table, &plain, &held);
    assert(most <= 3u * (uint32_t)plain.len * arity + 64u + arity);
    printf("arity %u churned %u rounds over fresh ids: %zu tuples held, at most %u numbered\n",
           arity, rounds, plain.len, most);
    cetta_tuple_table_free(&table);
    free(plain.items);
    free(plain.dates);
    free(held.held);
}

typedef struct {
    uint32_t first;
    uint32_t step;
    uint32_t visits;
    uint32_t stop;
} VisitOrder;

static bool check_position(void *context, const CettaDenseId *tuple) {
    VisitOrder *order = context;
    assert(tuple[2] == order->first + order->step * order->visits);
    order->visits++;
    return order->visits != order->stop;
}

/* Buying a column or switching to a shorter newly built column must
 * preserve the scan's prefix as well as its complete result. */
static void check_promotion(void) {
    CettaTupleTable table;
    assert(cetta_tuple_table_init(&table, 3u));
    for (uint32_t i = 0u; i < 120u; ++i) {
        CettaDenseId tuple[] = {i % 2, i % 5, i};
        assert(cetta_tuple_table_add(&table, tuple, NULL, NULL, NULL));
    }
    const CettaDenseId even[] = {0, CETTA_DENSE_ANY, CETTA_DENSE_ANY};
    const CettaDenseId both[] = {0, 3, CETTA_DENSE_ANY};
    VisitOrder order = {.step = 2u};
    assert(cetta_tuple_table_each(&table, even, check_position, &order));
    assert(order.visits == 60u && !table.side_kept[0]);
    order = (VisitOrder){.step = 2u, .stop = 1u};
    assert(!cetta_tuple_table_each(&table, even, check_position, &order));
    assert(order.visits == 1u && table.side_kept[0]);
    for (unsigned i = 0u; i < 4u; ++i) {
        order = (VisitOrder){.first = 8u, .step = 10u};
        assert(cetta_tuple_table_each(&table, both, check_position, &order));
        assert(order.visits == 12u);
    }
    assert(table.side_kept[1]);
    cetta_tuple_table_free(&table);
}

int main(void) {
    check_promotion();
    setvbuf(stdout, NULL, _IONBF, 0);
    CettaTupleTable bad;
    assert(!cetta_tuple_table_init(&bad, 0u));
    assert(!cetta_tuple_table_init(&bad, CETTA_TUPLE_MAX_ARITY + 1u));
    for (uint32_t arity = 1; arity <= CETTA_TUPLE_MAX_ARITY; arity++) {
        run(arity, 8u, 6000u, false);
        run(arity, 64u, 6000u, false);
        run(arity, 512u, 6000u, false);
        run(arity, 8u, 2000u, true);
        run(arity, 512u, 2000u, true);
        drain(arity, 6000u, 20u);
        churn(arity, 20000u);
    }
    printf("PASS: tables of tuples agree with a list of their tuples under adds, removals, walks and counts\n");
    return 0;
}
