/* Sets of integers against plain enumeration. A set is made of the integers
 * around a centre and of the two open sides, so a word of bits says what it
 * has. The centres lie where a number stops being small, where it leaves
 * 64 bits, and far beyond. */
#include "integer_set.h"
#include "symbol.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { REACH = 6, WIDTH = 2 * REACH + 1, BELOW = WIDTH, ABOVE = WIDTH + 1, BITS = WIDTH + 2, MARGIN = 40 };

static Arena arena;
static CettaIntegers n = {&arena, false};
static CettaEnd centre;

static uint32_t random_word(void) {
    static uint64_t x = 88172645463325252ull;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return (uint32_t)(x >> 16);
}
static CettaEnd at(int i) {
    return cetta_end_add(&n, centre, cetta_small(i));
}
/* Whether MASK has the integer I steps from the centre. */
static bool in(uint32_t mask, int i) {
    return mask >> (i < -REACH ? BELOW : i > REACH ? ABOVE : i + REACH) & 1u;
}
static void well_formed(const CettaIntegerSet *s) {
    for (uint32_t i = 0; i < s->count; ++i) {
        assert(!cetta_end_less(s->at[i].high, s->at[i].low));
        assert(s->at[i].low != CETTA_SUP && s->at[i].high != CETTA_INF);
        assert(!i || cetta_end_less(cetta_end_add(&n, s->at[i - 1].high, cetta_small(1)), s->at[i].low));
    }
    assert(s->count || s == cetta_no_integer);
}
/* The same set in intervals of any order, some of them empty or twice there. */
static const CettaIntegerSet *made(uint32_t mask) {
    CettaInterval parts[3 * BITS];
    size_t count = 0;
    for (int i = -REACH; i <= REACH; ++i)
        if (in(mask, i)) {
            int j = i;
            while (j < REACH && in(mask, j + 1) && random_word() % 4)
                ++j;
            parts[count++] = (CettaInterval){at(i), at(j)};
        } else if (random_word() % 3 == 0)
            parts[count++] = (CettaInterval){at(i), at(i - 1)};
    if (mask >> BELOW & 1u)
        parts[count++] = (CettaInterval){CETTA_INF, at(-REACH - 1)};
    if (mask >> ABOVE & 1u)
        parts[count++] = (CettaInterval){at(REACH + 1), CETTA_SUP};
    for (size_t i = count; i > 1; --i) {
        size_t j = random_word() % i;
        CettaInterval held = parts[i - 1];
        parts[i - 1] = parts[j];
        parts[j] = held;
    }
    return cetta_set_of(&n, parts, count);
}
static void has_exactly(const CettaIntegerSet *s, uint32_t mask) {
    well_formed(s);
    for (int i = -REACH - 3; i <= REACH + 3; ++i)
        assert(cetta_set_has(s, at(i)) == in(mask, i));
    assert((s->count && s->at[0].low == CETTA_INF) == (mask >> BELOW & 1u));
    assert((s->count && cetta_set_high(s) == CETTA_SUP) == (mask >> ABOVE & 1u));
    assert(cetta_set_equal(s, made(mask)));
}
static void observes(uint32_t mask) {
    const CettaIntegerSet *s = made(mask);
    has_exactly(s, mask);
    int size = 0, first = REACH + 1, single = 0;
    for (int i = REACH; i >= -REACH; --i)
        if (in(mask, i))
            ++size, first = i, single = i;
    bool finite = !(mask >> BELOW);
    assert(finite ? cetta_set_size(&n, s) == cetta_small(size) : cetta_set_size(&n, s) == CETTA_SUP);
    assert(cetta_set_is_empty(s) == !mask && cetta_set_is_single(s) == (finite && size == 1));
    if (cetta_set_is_single(s))
        assert(!cetta_end_compare(cetta_set_low(s), at(single)));
    if (!(mask >> BELOW & 1u)) {
        CettaEnd least = cetta_set_above(&n, s, CETTA_INF);
        assert(mask ? !cetta_end_compare(least, at(first)) : least == CETTA_SUP);
    }
    /* One after the other they are the elements in their order. */
    CettaEnd element = at(-REACH - 1);
    for (int i = -REACH; i <= REACH; ++i)
        if (in(mask, i)) {
            element = cetta_set_above(&n, s, element);
            assert(!cetta_end_compare(element, at(i)));
        }
    element = cetta_set_above(&n, s, element);
    assert(mask >> ABOVE & 1u ? !cetta_end_compare(element, at(REACH + 1)) : element == CETTA_SUP);
    Arena other;
    arena_init(&other);
    CettaIntegers there = {&other, false};
    assert(cetta_set_equal(cetta_set_copy(&there, s), s));
    arena_free(&other);
}
static void combines(uint32_t x, uint32_t y) {
    const uint32_t full = (1u << BITS) - 1u;
    const CettaIntegerSet *a = made(x), *b = made(y);
    const CettaIntegerSet *both = cetta_set_meet(&n, a, b), *either = cetta_set_join(&n, a, b);
    has_exactly(both, x & y);
    has_exactly(either, x | y);
    has_exactly(cetta_set_rest(&n, a), ~x & full);
    assert(cetta_set_equal(a, b) == (x == y));
    /* Knowledge that adds nothing leaves the set itself. */
    assert(((x & y) == x) == (both == a || (both == b && x == y)));
    assert(((x | y) == x) == (either == a || (either == b && x == y)));
    int gone = (int)(random_word() % WIDTH) - REACH;
    const CettaIntegerSet *less = cetta_set_without(&n, a, at(gone));
    has_exactly(less, x & ~(1u << (gone + REACH)));
    assert((less == a) == !in(x, gone));
}
/* FACTOR*x + SHIFT around FACTOR times the centre. */
static void moves(uint32_t mask, int factor, int shift) {
    const CettaIntegerSet *a = made(mask);
    CettaEnd f = cetta_small(factor);
    CettaEnd by = cetta_end_add(&n, cetta_end_times(&n, cetta_end_negated(&n, centre), f), at(shift));
    const CettaIntegerSet *image = cetta_set_image(&n, a, f, by), *back = cetta_set_preimage(&n, a, f, by);
    well_formed(image);
    well_formed(back);
    for (int i = -MARGIN; i <= MARGIN; ++i) {
        int y = factor * i + shift;
        assert(!in(mask, i) || cetta_set_has(image, at(y)));
        /* The other way round it is exact. */
        assert(cetta_set_has(back, at(i)) == in(mask, y));
        if (factor == 1 || factor == -1)
            assert(cetta_set_has(image, at(y)) == in(mask, i));
    }
    /* Each end of the image comes from an element. */
    for (uint32_t i = 0; i < image->count; ++i)
        for (int high = 0; high < 2; ++high) {
            CettaEnd e = high ? image->at[i].high : image->at[i].low;
            if (cetta_end_is_open(e))
                continue;
            CettaEnd over = cetta_end_add(&n, e, cetta_end_negated(&n, by));
            assert(!cetta_end_modulo(&n, over, f) && cetta_set_has(a, cetta_end_over(&n, over, f)));
        }
}

/* Numbers against wider machine arithmetic. */
static __int128 wide(CettaEnd a) {
    CettaBigInteger x;
    cetta_big_init(&x);
    assert(cetta_end_to_big(&x, a));
    char *text = cetta_big_text(&x);
    __int128 value = 0;
    for (const char *p = text + (*text == '-'); *p; ++p)
        value = value * 10 + (*p - '0');
    value = *text == '-' ? -value : value;
    free(text);
    cetta_big_free(&x);
    return value;
}
static int64_t edge(void) {
    static const int64_t near[] = {0, 1, 7, 1ll << 31, 1ll << 40, 1ll << 61, (1ll << 62) - 1, 1ll << 62, INT64_MAX};
    int64_t base = near[random_word() % (sizeof(near) / sizeof(*near))];
    int64_t step = (int64_t)(random_word() % 5);
    int64_t value = base - step;
    return random_word() % 2 ? value : -value - (base == INT64_MAX && !step && random_word() % 2);
}
static __int128 floored(__int128 x, __int128 y) {
    __int128 q = x / y;
    return q - (x % y && (x < 0) != (y < 0));
}
static void numbers(void) {
    int64_t x = edge(), y = edge();
    CettaEnd a = cetta_end_from(&n, x), b = cetta_end_from(&n, y);
    assert(wide(a) == x && wide(b) == y);
    assert(cetta_end_is_small(a) == (x > -(1ll << 62) && x < (1ll << 62) - 1));
    assert(cetta_end_compare(a, b) == (x > y) - (x < y));
    assert(cetta_end_less(CETTA_INF, a) && cetta_end_less(a, CETTA_SUP) && cetta_end_sign(a) == (x > 0) - (x < 0));
    assert(wide(cetta_end_add(&n, a, b)) == (__int128)x + y);
    assert(wide(cetta_end_times(&n, a, b)) == (__int128)x * y);
    assert(wide(cetta_end_negated(&n, a)) == -(__int128)x);
    if (y) {
        assert(wide(cetta_end_over(&n, a, b)) == floored(x, y));
        assert(wide(cetta_end_over_up(&n, a, b)) == -floored(-(__int128)x, y));
        assert(wide(cetta_end_modulo(&n, a, b)) == x - floored(x, y) * y);
    }
    __int128 p = x < 0 ? -(__int128)x : x, q = y < 0 ? -(__int128)y : y;
    while (q) {
        __int128 rest = p % q;
        p = q;
        q = rest;
    }
    assert(wide(cetta_end_divisor(&n, a, b)) == p);
    CettaEnd again;
    assert(cetta_end_read(cetta_end_atom(&n, a), &again) && !cetta_end_compare(again, a));
    /* The open ends. */
    assert(cetta_end_add(&n, a, CETTA_SUP) == CETTA_SUP && cetta_end_add(&n, CETTA_INF, a) == CETTA_INF);
    assert(cetta_end_times(&n, a, CETTA_SUP) == (x > 0 ? CETTA_SUP : x < 0 ? CETTA_INF : 0));
    if (y)
        assert(cetta_end_over(&n, CETTA_INF, b) == (y > 0 ? CETTA_INF : CETTA_SUP));
}

int main(void) {
    static SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    arena_init(&arena);
    ArenaMark start = arena_mark(&arena);
    for (int i = 0; i < 200000; ++i) {
        numbers();
        if (i % 64 == 0)
            arena_reset(&arena, start);
    }
    static const char *const centres[] = {
        "0", "2305843009213693952", "4611686018427387903", "-4611686018427387904", "9223372036854775807",
        "-9223372036854775808", "18446744073709551616", "1000000000000000000000000000000"};
    const uint32_t full = (1u << BITS) - 1u;
    for (size_t c = 0; c < sizeof(centres) / sizeof(*centres); ++c) {
        arena_reset(&arena, start);
        CettaBigInteger x;
        cetta_big_init(&x);
        assert(cetta_big_set_text(&x, centres[c]));
        centre = cetta_end_from_big(&n, &x);
        cetta_big_free(&x);
        ArenaMark each = arena_mark(&arena);
        for (uint32_t i = 0; i < (c ? 4000u : 40000u); ++i) {
            uint32_t x = random_word() & full, y = random_word() & full;
            /* Often one of them is part of the other. */
            y = i % 4 == 0 ? x & y : i % 4 == 1 ? x | y : y;
            observes(x);
            combines(x, y);
            moves(x, (int)(random_word() % 9) - 4 ? (int)(random_word() % 4) + 1 : -(int)(random_word() % 4) - 1,
                  (int)(random_word() % 11) - 5);
            arena_reset(&arena, each);
        }
        /* Every set of the few integers around zero. */
        for (uint32_t x = 0; !c && x <= full; ++x) {
            observes(x);
            arena_reset(&arena, each);
        }
    }
    assert(!n.failed);
    arena_free(&arena);
    symbol_table_free(&symbols);
    puts("PASS: integer sets agree with enumeration, at every size of numbers");
    return 0;
}
