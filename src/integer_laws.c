#include "integer_laws.h"

#include "delay_service.h"
#include "native/asp/asp_hall_v1.h"
#include "var_index.h"

#include <stdlib.h>
#include <string.h>

static void *room(CettaIntegers *n, size_t count, size_t size) {
    void *p = count <= SIZE_MAX / size ? arena_alloc(n->arena, count ? count * size : 1u) : NULL;
    n->failed |= !p;
    return p;
}
/* The unknown at PLACE is one of SET. False if this leaves it no value. */
static bool propose(CettaLawTurn *t, size_t place, const CettaIntegerSet *set) {
    const CettaIntegerSet **known = &t->known[place];
    *known = cetta_set_meet(t->n, *known, set);
    return !cetta_set_is_empty(*known);
}
static bool propose_between(CettaLawTurn *t, size_t place, CettaEnd low, CettaEnd high) {
    const CettaIntegerSet *known = t->known[place];
    if (!cetta_end_less(cetta_set_low(known), low) && !cetta_end_less(high, cetta_set_high(known)))
        return true;
    return propose(t, place, cetta_set_interval(t->n, low, high));
}

/* The work of one look has a bound. A law about unbounded sets can go on for
 * ever by itself, as X = 2^X does: 1, 2, 4, 16, 65536 and so on. After so many
 * rounds it rests for now. What it has changed itself brings it another turn,
 * and whoever keeps the queue can see a chase and end it. */
enum { MOST_ROUNDS = 4 };

/* ---- Sums ---- */

/* The terms with an unknown that has more than one value left. All others
 * belong to REST. */
typedef struct {
    CettaLawTurn *t;
    size_t *open, count;
    CettaEnd rest;
} Sum;
static CettaEnd factor(const Sum *s, size_t i) {
    return s->t->law->numbers[s->open[i]];
}
/* The least value of FACTOR times an element. For the greatest one take the
 * other sign. */
static CettaEnd least_term(CettaIntegers *n, CettaEnd factor, const CettaIntegerSet *set) {
    return cetta_end_times(n, factor, cetta_end_sign(factor) > 0 ? cetta_set_low(set) : cetta_set_high(set));
}
/* SIGN times the sum is at most 0. A term exceeds its least value by no more
 * than what the sum of all these stays below 0. If one term has no least
 * value, the others bound it alone, and if two have none, nothing follows.
 * Only the other end of each set can move, so one look is enough. */
static bool trim(Sum *s, int sign) {
    CettaIntegers *n = s->t->n;
    CettaEnd sum = sign > 0 ? s->rest : cetta_end_negated(n, s->rest);
    CettaEnd *least = room(n, s->count, sizeof(*least));
    size_t without = 0, last = 0;
    if (!least)
        return false;
    for (size_t i = 0; i < s->count; ++i) {
        CettaEnd f = factor(s, i);
        least[i] = least_term(n, sign > 0 ? f : cetta_end_negated(n, f), s->t->known[s->open[i]]);
        if (cetta_end_is_open(least[i]))
            ++without, last = i;
        else
            sum = cetta_end_add(n, sum, least[i]);
    }
    if (without > 1)
        return true;
    if (!without && cetta_end_sign(sum) > 0)
        return false;
    CettaEnd slack = cetta_end_negated(n, sum);
    for (size_t i = without ? last : 0; i < (without ? last + 1 : s->count); ++i) {
        CettaEnd f = sign > 0 ? factor(s, i) : cetta_end_negated(n, factor(s, i));
        CettaEnd most = without ? slack : cetta_end_add(n, least[i], slack);
        bool up = cetta_end_sign(f) > 0;
        if (!propose_between(s->t, s->open[i], up ? CETTA_INF : cetta_end_over_up(n, most, f),
                             up ? cetta_end_over(n, most, f) : CETTA_SUP))
            return false;
    }
    return true;
}
/* Whether SIGN times the sum is at most 0 whatever the unknowns are. */
static bool always_up_to(const Sum *s, int sign) {
    CettaIntegers *n = s->t->n;
    CettaEnd sum = sign > 0 ? cetta_end_negated(n, s->rest) : s->rest;
    for (size_t i = 0; i < s->count; ++i) {
        CettaEnd f = factor(s, i);
        CettaEnd least = least_term(n, sign > 0 ? cetta_end_negated(n, f) : f, s->t->known[s->open[i]]);
        if (cetta_end_is_open(least))
            return false;
        sum = cetta_end_add(n, sum, least);
    }
    return cetta_end_sign(sum) >= 0;
}

/* A*X is congruent to 1 modulo M, for an A without a common divisor with M. */
static CettaEnd inverse(CettaIntegers *n, CettaEnd a, CettaEnd m) {
    CettaEnd rest = m, x = cetta_small(1), next = 0;
    a = cetta_end_modulo(n, a, m);
    while (rest && !n->failed) {
        CettaEnd q = cetta_end_over(n, a, rest), held = rest;
        rest = cetta_end_modulo(n, a, rest);
        a = held;
        held = next;
        next = cetta_end_add(n, x, cetta_end_negated(n, cetta_end_times(n, q, next)));
        x = held;
    }
    return cetta_end_modulo(n, x, m);
}
/* From the first to the last number of the interval that leaves the remainder R
 * modulo M. */
static CettaInterval aligned(CettaIntegers *n, CettaInterval p, CettaEnd r, CettaEnd m) {
    CettaEnd less = cetta_end_negated(n, r);
    if (p.low != CETTA_INF)
        p.low = cetta_end_add(n, p.low, cetta_end_modulo(n, cetta_end_negated(n, cetta_end_add(n, p.low, less)), m));
    if (p.high != CETTA_SUP)
        p.high = cetta_end_add(n, p.high, cetta_end_negated(n, cetta_end_modulo(n, cetta_end_add(n, p.high, less), m)));
    return p;
}
/* The elements of SET that leave the remainder R modulo M are what counts. Each
 * interval begins and ends with one. */
static const CettaIntegerSet *congruent(CettaIntegers *n, const CettaIntegerSet *set, CettaEnd r, CettaEnd m) {
    CettaInterval *parts = room(n, set->count, sizeof(*parts));
    if (!parts)
        return cetta_no_integer;
    bool same = true;
    for (size_t i = 0; i < set->count; ++i) {
        parts[i] = aligned(n, set->at[i], r, m);
        same = same && !cetta_end_compare(parts[i].low, set->at[i].low) && !cetta_end_compare(parts[i].high, set->at[i].high);
    }
    return same ? set : cetta_set_of(n, parts, set->count);
}
/* All other open terms together are a multiple of the divisor of their
 * factors. So an unknown has only values with one remainder modulo MODULI[I].
 * If all of these are 1, this says nothing, and the result is false. The sum
 * and all factors are multiples of G. */
static bool have_moduli(const Sum *s, CettaEnd g, CettaEnd *moduli) {
    CettaIntegers *n = s->t->n;
    CettaEnd before = 0, behind = 0;
    bool some = false;
    for (size_t i = s->count; i-- > 0; behind = cetta_end_divisor(n, behind, factor(s, i)))
        moduli[i] = behind;
    for (size_t i = 0; i < s->count; before = cetta_end_divisor(n, before, factor(s, i++))) {
        moduli[i] = cetta_end_over(n, cetta_end_divisor(n, before, moduli[i]), g);
        some = some || moduli[i] != cetta_small(1);
    }
    return some;
}
static bool divided(Sum *s, CettaEnd g, const CettaEnd *moduli) {
    CettaIntegers *n = s->t->n;
    for (size_t i = 0; i < s->count; ++i) {
        CettaEnd m = moduli[i];
        if (m == cetta_small(1))
            continue;
        CettaEnd f = cetta_end_over(n, factor(s, i), g);
        CettaEnd r = cetta_end_times(n, cetta_end_negated(n, cetta_end_over(n, s->rest, g)), inverse(n, f, m));
        if (!propose(s->t, s->open[i], congruent(n, s->t->known[s->open[i]], cetta_end_modulo(n, r, m), m)))
            return false;
    }
    return true;
}
/* Two unknowns, and the factor of Y divides the sum: Y = F*X + K. Then a gap of
 * the one is a gap of the other as well, and Y - K is a multiple of F. */
static bool carried(CettaLawTurn *t, size_t x, size_t y, CettaEnd f, CettaEnd k) {
    CettaIntegers *n = t->n;
    CettaEnd m = cetta_end_sign(f) < 0 ? cetta_end_negated(n, f) : f;
    return (m == cetta_small(1) || propose(t, y, congruent(n, t->known[y], cetta_end_modulo(n, k, m), m))) &&
           propose(t, x, cetta_set_preimage(n, t->known[y], f, k)) &&
           propose(t, y, cetta_set_image(n, t->known[x], f, k));
}
static bool is_unit(CettaEnd a) {
    return a == cetta_small(1) || a == cetta_small(-1);
}
/* Of two unknowns one can always go through the gaps of the other. */
static uint8_t views_of_sum(CettaRelation relation, size_t count) {
    return relation == CETTA_EQUAL && count == 2 ? CETTA_GAPS : CETTA_ENDS;
}
/* A sum looks at the ends of sets only, as long as that is all that counts. If a
 * gap can give it something new, it is another law with other views, about the
 * unknowns that are still open. */
static CettaLawSays sees_gaps(const Sum *s) {
    CettaEnd *numbers = room(s->t->n, s->count, sizeof(*numbers));
    s->t->from = room(s->t->n, s->count, sizeof(*s->t->from));
    if (!numbers || !s->t->from)
        return CETTA_LAW_FAILS;
    for (size_t i = 0; i < s->count; ++i) {
        numbers[i] = factor(s, i);
        s->t->from[i] = s->open[i];
    }
    s->t->instead = (CettaLaw){.kind = CETTA_LAW_SUM, .relation = CETTA_EQUAL, .operation = CETTA_GAPS, .count = s->count,
                               .constant = s->rest, .numbers = numbers};
    return CETTA_LAW_BECOMES;
}
static CettaLawSays equation(Sum *s) {
    CettaLawTurn *t = s->t;
    CettaIntegers *n = t->n;
    CettaEnd g = 0;
    size_t units = 0;
    for (size_t i = 0; i < s->count; ++i)
        g = cetta_end_divisor(n, g, factor(s, i));
    if (cetta_end_modulo(n, s->rest, g))
        return CETTA_LAW_FAILS;
    CettaEnd *moduli = room(n, s->count, sizeof(*moduli));
    if (!moduli)
        return CETTA_LAW_FAILS;
    for (size_t i = 0; i < s->count; ++i)
        units += is_unit(cetta_end_over(n, factor(s, i), g));
    /* With two factors 1 or -1 all moduli are 1. */
    bool filters = units < 2 && have_moduli(s, g, moduli);
    if ((filters || s->count == 2) && t->law->operation != CETTA_GAPS)
        return sees_gaps(s);
    if (s->count == 2 && units) {
        size_t second = is_unit(cetta_end_over(n, factor(s, 1), g)), x = s->open[!second], y = s->open[second];
        CettaEnd over = cetta_end_negated(n, factor(s, second));
        CettaEnd f = cetta_end_over(n, factor(s, !second), over), k = cetta_end_over(n, s->rest, over);
        if (!carried(t, x, y, f, k))
            return CETTA_LAW_FAILS;
        if (f == cetta_small(1) && !k) {
            t->same[0] = x < y ? x : y;
            t->same[1] = x < y ? y : x;
            return CETTA_LAW_JOINS;
        }
        return cetta_set_is_single(t->known[x]) ? CETTA_LAW_HOLDS : CETTA_LAW_RESTS;
    }
    /* What a cut finds in a gap can give the others something new. */
    bool again = true;
    for (unsigned round = 0; again && round < MOST_ROUNDS; ++round) {
        const CettaIntegerSet **before = room(n, s->count, sizeof(*before));
        if (!before)
            return CETTA_LAW_FAILS;
        for (size_t i = 0; i < s->count; ++i)
            before[i] = t->known[s->open[i]];
        if ((filters && !divided(s, g, moduli)) || !trim(s, 1) || !trim(s, -1))
            return CETTA_LAW_FAILS;
        again = false;
        for (size_t i = 0; i < s->count; ++i)
            again = again || before[i] != t->known[s->open[i]];
    }
    /* Values that came with the last round have not been put into the sum yet. */
    for (size_t i = 0; i < s->count; ++i)
        again = again || !cetta_set_is_single(t->known[s->open[i]]);
    return again ? CETTA_LAW_RESTS : CETTA_LAW_HOLDS;
}
/* What the sum says while its open unknowns stay the same. */
static CettaLawSays look_at_open(Sum *s) {
    CettaLawTurn *t = s->t;
    const CettaLaw *law = t->law;
    CettaIntegers *n = t->n;
    if (!s->count) {
        int sign = cetta_end_sign(s->rest);
        bool holds = law->relation == CETTA_EQUAL ? !sign : law->relation == CETTA_DIFFERENT ? sign : sign <= 0;
        return holds ? CETTA_LAW_HOLDS : CETTA_LAW_FAILS;
    }
    if (law->relation == CETTA_UP_TO)
        return !trim(s, 1) ? CETTA_LAW_FAILS : always_up_to(s, 1) ? CETTA_LAW_HOLDS : CETTA_LAW_RESTS;
    if (s->count > 1)
        return law->relation == CETTA_DIFFERENT ? CETTA_LAW_RESTS : equation(s);
    /* One unknown is left: it is this number, or it is any other. */
    CettaEnd f = factor(s, 0), value = cetta_end_over(n, cetta_end_negated(n, s->rest), f);
    bool divides = !cetta_end_modulo(n, s->rest, f);
    if (law->relation == CETTA_EQUAL)
        return divides && propose_between(t, s->open[0], value, value) ? CETTA_LAW_HOLDS : CETTA_LAW_FAILS;
    if (divides)
        t->known[s->open[0]] = cetta_set_without(n, t->known[s->open[0]], value);
    return CETTA_LAW_HOLDS;
}
static CettaLawSays look_at_sum(CettaLawTurn *t) {
    const CettaLaw *law = t->law;
    CettaIntegers *n = t->n;
    size_t *open = room(n, law->count, sizeof(*open));
    if (!open)
        return CETTA_LAW_FAILS;
    /* If an unknown gets its value during the look, the others have fewer
     * partners, and more can follow. This happens at most once for each. */
    for (;;) {
        Sum s = {.t = t, .open = open, .rest = law->constant};
        for (size_t i = 0; i < law->count; ++i)
            if (cetta_set_is_single(t->known[i]))
                s.rest = cetta_end_add(n, s.rest, cetta_end_times(n, law->numbers[i], cetta_set_low(t->known[i])));
            else
                open[s.count++] = i;
        CettaLawSays says = look_at_open(&s);
        size_t left = 0;
        for (size_t i = 0; i < s.count; ++i)
            left += !cetta_set_is_single(t->known[open[i]]);
        if (says != CETTA_LAW_RESTS || law->relation != CETTA_EQUAL || n->failed || left == s.count)
            return says;
    }
}

/* ---- One operation: Z = f(X, Y) ---- */

/* A power of more bits than this, and than its result is known to have, counts
 * as open at the upper end while its arguments are open. This says less and
 * nothing wrong. Known arguments give the exact number. */
enum { POWER_BITS = 4096 };

static bool to_u64(CettaEnd a, uint64_t *value) {
    if (a & 1) {
        const Atom *atom = cetta_end_large(a);
        if (atom->ground.gkind != GV_INT || atom->ground.ival < 0)
            return false;
        *value = (uint64_t)atom->ground.ival;
        return true;
    }
    *value = (uint64_t)(a / 2);
    return a >= 0;
}
/* The bits of a number that is not negative. */
static uint64_t bit_length(CettaIntegers *n, CettaEnd a) {
    if (!(a & 1))
        return a ? 64u - (uint64_t)__builtin_clzll((uint64_t)(a / 2)) : 0u;
    CettaBigInteger x;
    uint64_t bits = 0;
    cetta_big_init(&x);
    n->failed |= !cetta_end_to_big(&x, a) || !cetta_big_bit_length(&x, &bits);
    cetta_big_free(&x);
    return bits;
}
static CettaEnd count_from(CettaIntegers *n, uint64_t value) {
    return cetta_end_from(n, (int64_t)value); /* no number has 2^63 bits */
}
static CettaEnd magnitude(CettaIntegers *n, CettaEnd a) {
    return cetta_end_sign(a) < 0 ? cetta_end_negated(n, a) : a;
}
typedef enum { BIG_POWER, BIG_SHIFT, BIG_AND, BIG_OR, BIG_XOR } BigOperation;
static CettaEnd big(CettaIntegers *n, BigOperation what, CettaEnd a, CettaEnd b) {
    if (cetta_end_is_small(a) && cetta_end_is_small(b)) {
        int64_t v = a / 2, w = b / 2;
        if (what >= BIG_AND)
            return cetta_end_from(n, what == BIG_AND ? v & w : what == BIG_OR ? v | w : v ^ w);
        if (what == BIG_SHIFT && w > -62 && w < 62)
            return w < 0 ? cetta_end_from(n, v >> -w) : cetta_end_times(n, a, cetta_end_from(n, INT64_C(1) << w));
    }
    CettaBigInteger x, y;
    uint64_t by = 0;
    cetta_big_init(&x);
    cetta_big_init(&y);
    bool down = what == BIG_SHIFT && cetta_end_sign(b) < 0;
    bool ok = cetta_end_to_big(&x, a);
    if (what == BIG_POWER || what == BIG_SHIFT)
        ok = ok && to_u64(down ? cetta_end_negated(n, b) : b, &by);
    else
        ok = ok && cetta_end_to_big(&y, b);
    switch (what) {
    /* Do not ask an allocator for a size that no number can have. */
    case BIG_POWER: ok = ok && by <= CETTA_STRING_BYTES_MAX / bit_length(n, magnitude(n, a)) && cetta_big_pow(&x, &x, by); break;
    case BIG_SHIFT:
        ok = ok && (down ? cetta_big_fdiv_2exp(&x, &x, by)
                         : by <= CETTA_STRING_BYTES_MAX && cetta_big_mul_2exp(&x, &x, by));
        break;
    case BIG_AND: ok = ok && cetta_big_bitwise(&x, CETTA_DECINT_AND, &x, &y); break;
    case BIG_OR: ok = ok && cetta_big_bitwise(&x, CETTA_DECINT_OR, &x, &y); break;
    case BIG_XOR: ok = ok && cetta_big_bitwise(&x, CETTA_DECINT_XOR, &x, &y); break;
    }
    CettaEnd out = ok ? cetta_end_from_big(n, &x) : 0;
    n->failed |= !ok;
    cetta_big_free(&x);
    cetta_big_free(&y);
    return out;
}
static CettaEnd shifted(CettaIntegers *n, CettaEnd a, CettaEnd by) {
    uint64_t far;
    /* What is left of a number that is shifted away is its sign. */
    if (!a || (cetta_end_sign(by) < 0 &&
               (!to_u64(cetta_end_negated(n, by), &far) || far >= bit_length(n, magnitude(n, a)))))
        return cetta_end_sign(a) < 0 ? cetta_small(-1) : 0;
    return big(n, BIG_SHIFT, a, by);
}
static CettaEnd power(CettaIntegers *n, CettaEnd a, CettaEnd b) {
    if (!b || a == cetta_small(1))
        return cetta_small(1);
    if (a == cetta_small(-1))
        return cetta_end_modulo(n, b, cetta_small(2)) ? a : cetta_small(1);
    return a ? big(n, BIG_POWER, a, b) : 0;
}

/* The value of the operation. False where it has none. */
static bool value_of(CettaIntegers *n, CettaOperation f, CettaEnd x, CettaEnd y, CettaEnd *z) {
    int sx = cetta_end_sign(x), sy = cetta_end_sign(y);
    switch (f) {
    case CETTA_TIMES: *z = cetta_end_times(n, x, y); return true;
    case CETTA_POWER:
        if (sy < 0 && x != cetta_small(1) && x != cetta_small(-1))
            return false;
        *z = power(n, x, y);
        return true;
    case CETTA_LEAST: *z = cetta_end_least(x, y); return true;
    case CETTA_GREATEST: *z = cetta_end_greatest(x, y); return true;
    case CETTA_ABSOLUTE: *z = magnitude(n, x); return true;
    case CETTA_QUOTIENT:
        *z = !sy ? 0 : cetta_end_over(n, magnitude(n, x), magnitude(n, y));
        *z = sx == sy ? *z : cetta_end_negated(n, *z);
        return sy;
    case CETTA_REMAINDER:
        *z = !sy ? 0 : cetta_end_modulo(n, magnitude(n, x), magnitude(n, y));
        *z = sx < 0 ? cetta_end_negated(n, *z) : *z;
        return sy;
    case CETTA_FLOORED: *z = sy ? cetta_end_over(n, x, y) : 0; return sy;
    case CETTA_MODULO: *z = sy ? cetta_end_modulo(n, x, y) : 0; return sy;
    case CETTA_BITS_AND: *z = big(n, BIG_AND, x, y); return true;
    case CETTA_BITS_OR: *z = big(n, BIG_OR, x, y); return true;
    case CETTA_BITS_XOR: *z = big(n, BIG_XOR, x, y); return true;
    case CETTA_SHIFT_LEFT: *z = shifted(n, x, y); return true;
    case CETTA_SHIFT_RIGHT: *z = shifted(n, x, cetta_end_negated(n, y)); return true;
    case CETTA_HIGHEST_BIT: *z = sx > 0 ? count_from(n, bit_length(n, x) - 1u) : 0; return sx > 0;
    case CETTA_LOWEST_BIT:
        /* X /\ -X is the lowest bit alone. */
        *z = sx > 0 ? count_from(n, bit_length(n, big(n, BIG_AND, x, cetta_end_negated(n, x))) - 1u) : 0;
        return sx > 0;
    case CETTA_BIT_COUNT: {
        uint64_t bits = x & 1 || sx < 0 ? 0 : (uint64_t)__builtin_popcountll((uint64_t)x);
        for (CettaEnd left = x & 1 ? x : 0; sx >= 0 && cetta_end_sign(left) > 0 && !n->failed; ++bits)
            left = big(n, BIG_AND, left, cetta_end_add(n, left, cetta_small(-1)));
        *z = count_from(n, bits);
        return sx >= 0;
    }
    }
    return false;
}

/* The values of an operation on a box lie in a few intervals. */
typedef struct {
    CettaInterval at[2];
    size_t count;
} Image;
static void lies(Image *i, CettaEnd low, CettaEnd high) {
    i->at[i->count++] = (CettaInterval){low, high};
}
static CettaInterval turned(CettaIntegers *n, CettaInterval a) {
    return (CettaInterval){cetta_end_negated(n, a.high), cetta_end_negated(n, a.low)};
}
/* A power with a base from 1 on and a positive exponent, which can be open. If it
 * has more than so many BITS, the upper end is open. For the lower one there is
 * a power of two that is no greater, or just the least power if TOLD: a set need
 * not have a number with a thousand digits for its end. */
static CettaEnd power_end(CettaIntegers *n, CettaEnd x, CettaEnd y, bool upper, uint64_t bits, bool told) {
    if (x == cetta_small(1))
        return x;
    uint64_t by = UINT64_MAX, size = cetta_end_is_open(x) ? UINT64_MAX : bit_length(n, x);
    if (!cetta_end_is_open(y) && !to_u64(y, &by))
        by = UINT64_MAX;
    if (size <= bits && by <= bits / size)
        return power(n, x, y);
    uint64_t least = told ? 1u : by >= bits || size - 1u >= bits ? bits : by * (size - 1u);
    return upper ? CETTA_SUP : shifted(n, cetta_small(1), count_from(n, least < bits ? least : bits));
}
/* The numbers from LOW to HIGH that leave the remainder ODD modulo 2. */
static bool of_parity(CettaIntegers *n, CettaInterval a, int odd, CettaInterval *out) {
    *out = a;
    if ((cetta_end_modulo(n, a.low, cetta_small(2)) != 0) != odd)
        out->low = cetta_end_add(n, a.low, cetta_small(1));
    if (a.high != CETTA_SUP && (cetta_end_modulo(n, a.high, cetta_small(2)) != 0) != odd)
        out->high = cetta_end_add(n, a.high, cetta_small(-1));
    return !cetta_end_less(out->high, out->low);
}
/* X modulo Y, for a Y from 1 on. */
static void remainder_image(CettaIntegers *n, CettaInterval x, CettaInterval y, Image *out) {
    CettaEnd most = cetta_end_add(n, y.high, cetta_small(-1));
    bool natural = cetta_end_sign(x.low) >= 0;
    if (!cetta_end_is_open(x.low) && !cetta_end_is_open(x.high)) {
        /* All quotients are the same number: the remainder goes with X. */
        CettaEnd first = natural ? (y.high == CETTA_SUP ? 0 : cetta_end_over(n, x.low, y.high))
                                 : cetta_end_over(n, x.low, y.low);
        CettaEnd last = cetta_end_sign(x.high) >= 0 ? cetta_end_over(n, x.high, y.low)
                       : y.high == CETTA_SUP       ? cetta_small(-1) : cetta_end_over(n, x.high, y.high);
        if (!cetta_end_compare(first, last)) {
            CettaEnd turns = cetta_end_negated(n, first);
            CettaEnd low = cetta_end_add(n, x.low, cetta_end_times(n, turns, natural ? y.high : y.low));
            CettaEnd high = cetta_end_add(n, x.high, cetta_end_times(n, turns, natural ? y.low : y.high));
            lies(out, cetta_end_greatest(low, 0), cetta_end_least(high, most));
            return;
        }
    }
    lies(out, 0, natural ? cetta_end_least(x.high, most) : most);
}
/* F(X, Y) for an X and a Y that do not change their sign. Of a single X and Y it
 * is the value. It answers a question, or it is TOLD. */
static void image_of(CettaIntegers *n, CettaOperation f, CettaInterval x, CettaInterval y, uint64_t bits, bool told, Image *out) {
    int sx = cetta_end_sign(x.low) > 0 ? 1 : cetta_end_sign(x.high) < 0 ? -1 : 0;
    int sy = cetta_end_sign(y.low) > 0 ? 1 : cetta_end_sign(y.high) < 0 ? -1 : 0;
    out->count = 0;
    if (!cetta_end_is_open(x.low) && !cetta_end_is_open(y.low) && !cetta_end_compare(x.low, x.high) &&
        !cetta_end_compare(y.low, y.high)) {
        CettaEnd z;
        uint64_t by = 0;
        /* Here the numbers only serve to compare, so a power may be left open. */
        if (f == CETTA_POWER && sy > 0 && x.low != 0 && x.low != cetta_small(1) && x.low != cetta_small(-1) &&
            (!to_u64(y.low, &by) || by > bits / bit_length(n, magnitude(n, x.low))))
            ;
        else {
            if (value_of(n, f, x.low, y.low, &z))
                lies(out, z, z);
            return;
        }
    }
    CettaInterval u = sx < 0 ? turned(n, x) : x, v = sy < 0 ? turned(n, y) : y;
    switch (f) {
    case CETTA_TIMES: {
        CettaInterval z = {cetta_end_times(n, u.low, v.low), cetta_end_times(n, u.high, v.high)};
        z = sx * sy < 0 ? turned(n, z) : z;
        lies(out, z.low, z.high);
        return;
    }
    case CETTA_QUOTIENT:
    case CETTA_FLOORED: {
        if (!sy)
            return;
        /* Opposite signs: rounding down is rounding away from 0. */
        bool away = f == CETTA_FLOORED && sx * sy < 0;
        CettaInterval z = {v.high == CETTA_SUP ? (away ? cetta_small(1) : 0)
                           : away              ? cetta_end_over_up(n, u.low, v.high) : cetta_end_over(n, u.low, v.high),
                           away ? cetta_end_over_up(n, u.high, v.low) : cetta_end_over(n, u.high, v.low)};
        z = sx * sy < 0 ? turned(n, z) : z;
        lies(out, z.low, z.high);
        return;
    }
    case CETTA_REMAINDER:
    case CETTA_MODULO: {
        if (!sy)
            return;
        /* Its sign is that of X or that of Y, and turning both turns it. */
        bool turn = f == CETTA_REMAINDER ? sx < 0 : sy < 0;
        remainder_image(n, f == CETTA_REMAINDER ? u : turn ? turned(n, x) : x, v, out);
        if (turn)
            out->at[0] = turned(n, out->at[0]);
        return;
    }
    case CETTA_POWER:
        if (!sy || !sx) {
            if (sy >= 0)
                lies(out, sy ? 0 : cetta_small(1), sy ? 0 : cetta_small(1));
            return;
        }
        if (sy < 0) {
            if (cetta_end_less(cetta_small(1), u.low))
                return;
            v.low = cetta_small(1);
            u.high = u.low;
        }
        for (int odd = 0; odd < (sx < 0 ? 2 : 1); ++odd) {
            CettaInterval by = v;
            if (sx < 0 && !of_parity(n, sy < 0 ? turned(n, y) : v, odd, &by))
                continue;
            CettaInterval z = {power_end(n, u.low, by.low, false, bits, told), power_end(n, u.high, by.high, true, bits, told)};
            z = odd ? turned(n, z) : z;
            lies(out, z.low, z.high);
        }
        return;
    case CETTA_BITS_AND:
        if (sx >= 0 || sy >= 0)
            lies(out, 0, sx < 0 ? y.high : sy < 0 ? x.high : cetta_end_least(x.high, y.high));
        else
            lies(out, CETTA_INF, cetta_small(-1));
        return;
    case CETTA_BITS_OR:
    case CETTA_BITS_XOR: {
        CettaEnd most = cetta_end_greatest(x.high, y.high);
        if (sx < 0 || sy < 0)
            lies(out, CETTA_INF, f == CETTA_BITS_OR ? cetta_small(-1) : CETTA_SUP);
        else
            lies(out, f == CETTA_BITS_OR ? cetta_end_greatest(x.low, y.low) : 0,
                 most == CETTA_SUP ? most
                 : cetta_end_add(n, shifted(n, cetta_small(1), count_from(n, bit_length(n, most))), cetta_small(-1)));
        return;
    }
    case CETTA_HIGHEST_BIT:
    case CETTA_LOWEST_BIT:
    case CETTA_BIT_COUNT:
        if (sx < 0 || (!sx && f != CETTA_BIT_COUNT))
            return;
        if (!sx)
            lies(out, 0, 0);
        else {
            CettaEnd top = x.high == CETTA_SUP ? x.high : count_from(n, bit_length(n, x.high) - 1u);
            lies(out, f == CETTA_HIGHEST_BIT ? count_from(n, bit_length(n, x.low) - 1u) : f == CETTA_BIT_COUNT ? cetta_small(1) : 0,
                 f == CETTA_BIT_COUNT ? cetta_end_add(n, top, cetta_small(1)) : top);
        }
        return;
    default:
        lies(out, CETTA_INF, CETTA_SUP); /* a shift by an open number, and what is done on sets */
    }
}

/* X, Y and Z of an operation, each with the set of what it can be. Powers of so
 * many BITS are computed. */
typedef struct {
    CettaLawTurn *t;
    CettaOperation f;
    const CettaIntegerSet *sets[3];
    uint64_t bits;
} Look;
static const CettaIntegerSet *solutions_of(CettaIntegers *n, CettaRelation relation, CettaEnd k) {
    CettaEnd low = CETTA_INF, high = CETTA_SUP;
    switch (relation) {
    case CETTA_EQUAL: low = high = k; break;
    case CETTA_DIFFERENT: return cetta_set_without(n, cetta_all_integers, k);
    case CETTA_UP_TO: high = k; break;
    case CETTA_BELOW: high = cetta_end_add(n, k, cetta_small(-1)); break;
    case CETTA_FROM: low = k; break;
    case CETTA_ABOVE: low = cetta_end_add(n, k, cetta_small(1)); break;
    }
    return cetta_set_interval(n, low, high);
}
/* The argument I is one of SET. */
static bool narrow(Look *l, unsigned i, const CettaIntegerSet *set) {
    size_t place = l->t->law->places[i];
    l->sets[i] = cetta_set_meet(l->t->n, l->sets[i], set);
    if (cetta_set_is_empty(l->sets[i]))
        return false;
    if (place != CETTA_NO_PLACE) {
        if (!propose(l->t, place, l->sets[i]))
            return false;
        /* The same unknown can be another argument as well. */
        for (unsigned j = 0; j < 3; ++j)
            if (l->t->law->places[j] == place)
                l->sets[j] = l->t->known[place];
    }
    return true;
}
static size_t open_places(const CettaLawTurn *t) {
    size_t open = 0;
    for (size_t i = 0; i < t->law->count; ++i)
        open += !cetta_set_is_single(t->known[i]);
    return open;
}

/* Few pairs of X and Y are all tried. What remains is what occurs in a
 * solution, also if the same unknown is in several places. */
enum { FEW_PAIRS = 30 };
static bool has_few_pairs(const Look *l) {
    CettaIntegers *n = l->t->n;
    CettaEnd a = cetta_set_size(n, l->sets[0]), b = cetta_set_size(n, l->sets[1]);
    if (a > cetta_small(FEW_PAIRS) || b > cetta_small(FEW_PAIRS) || (a / 2) * (b / 2) > FEW_PAIRS)
        return false;
    /* A large power is computed for known arguments only. */
    CettaEnd base = cetta_end_greatest(magnitude(n, cetta_set_low(l->sets[0])), magnitude(n, cetta_set_high(l->sets[0])));
    CettaEnd by = cetta_set_high(l->sets[1]);
    return l->f != CETTA_POWER || (a / 2) * (b / 2) == 1 || base <= cetta_small(1) || cetta_end_sign(by) <= 0 ||
           power_end(n, base, by, true, l->bits, true) != CETTA_SUP;
}
static bool try_all(Look *l) {
    CettaIntegers *n = l->t->n;
    const size_t *places = l->t->law->places;
    CettaInterval found[3][FEW_PAIRS];
    size_t count = 0;
    CettaEnd x = CETTA_INF, y, z;
    while ((x = cetta_set_above(n, l->sets[0], x)) != CETTA_SUP)
        for (y = CETTA_INF; (y = cetta_set_above(n, l->sets[1], y)) != CETTA_SUP;) {
            /* Without memory a number is not what it looks like. */
            if (n->failed)
                return false;
            if ((places[0] == places[1] && places[0] != CETTA_NO_PLACE && cetta_end_compare(x, y)) ||
                !value_of(n, l->f, x, y, &z) || !cetta_set_has(l->sets[2], z) ||
                (places[2] != CETTA_NO_PLACE && ((places[2] == places[0] && cetta_end_compare(x, z)) ||
                                                 (places[2] == places[1] && cetta_end_compare(y, z)))))
                continue;
            found[0][count] = (CettaInterval){x, x};
            found[1][count] = (CettaInterval){y, y};
            found[2][count++] = (CettaInterval){z, z};
        }
    for (unsigned i = 0; i < 3; ++i)
        if (!narrow(l, i, cetta_set_of(n, found[i], count)))
            return false;
    return true;
}

/* The absolute value, the minimum and the maximum are one of their arguments
 * or its opposite, so what is known goes through them set by set. */
static bool exact_on_sets(Look *l) {
    CettaIntegers *n = l->t->n;
    const CettaEnd back = cetta_small(-1);
    if (l->f == CETTA_ABSOLUTE) {
        const CettaIntegerSet *natural = cetta_set_interval(n, 0, CETTA_SUP), *a = l->sets[0];
        if (!narrow(l, 2, cetta_set_join(n, cetta_set_meet(n, a, natural),
                                         cetta_set_meet(n, cetta_set_image(n, a, back, 0), natural))))
            return false;
        return narrow(l, 0, cetta_set_join(n, l->sets[2], cetta_set_image(n, l->sets[2], back, 0)));
    }
    /* A maximum is the opposite of the minimum of the opposites. */
    const CettaIntegerSet *s[3], *out[3];
    bool turn = l->f == CETTA_GREATEST;
    for (unsigned i = 0; i < 3; ++i)
        s[i] = turn ? cetta_set_image(n, l->sets[i], back, 0) : l->sets[i];
    CettaEnd most = cetta_end_least(cetta_set_high(s[0]), cetta_set_high(s[1]));
    out[2] = cetta_set_meet(n, s[2], cetta_set_meet(n, cetta_set_join(n, s[0], s[1]), cetta_set_interval(n, CETTA_INF, most)));
    for (unsigned i = 0; i < 2; ++i) {
        /* It is the minimum itself, or not less than one that the other can be. */
        const CettaIntegerSet *other = cetta_set_meet(n, out[2], s[1 - i]);
        out[i] = cetta_set_meet(n, out[2], cetta_set_interval(n, CETTA_INF, cetta_set_high(s[1 - i])));
        if (!cetta_set_is_empty(other))
            out[i] = cetta_set_join(n, out[i], cetta_set_interval(n, cetta_set_low(other), CETTA_SUP));
    }
    for (unsigned i = 0; i < 3; ++i)
        if (!narrow(l, i, turn ? cetta_set_image(n, out[i], back, 0) : out[i]))
            return false;
    return true;
}

/* The parts of a set below 0, at 0 and above, each as one interval. */
static size_t split(CettaIntegers *n, const CettaIntegerSet *set, CettaInterval *parts) {
    const CettaInterval by[3] = {{CETTA_INF, cetta_small(-1)}, {0, 0}, {cetta_small(1), CETTA_SUP}};
    size_t count = 0;
    for (unsigned i = 0; i < 3; ++i) {
        const CettaIntegerSet *part = cetta_set_meet(n, set, cetta_set_interval(n, by[i].low, by[i].high));
        if (!cetta_set_is_empty(part))
            parts[count++] = (CettaInterval){cetta_set_low(part), cetta_set_high(part)};
    }
    return count;
}
/* Whether the argument I can have a value from PART as far as the images tell. */
typedef struct {
    const Look *l;
    unsigned i;
    CettaInterval others[3];
    size_t count;
    unsigned questions;
} Support;
static bool supported(Support *s, CettaInterval part) {
    CettaIntegers *n = s->l->t->n;
    ++s->questions;
    for (size_t j = 0; j < s->count; ++j) {
        Image z;
        image_of(n, s->l->f, s->i ? s->others[j] : part, s->i ? part : s->others[j], s->l->bits, false, &z);
        for (size_t k = 0; k < z.count; ++k)
            if (cetta_set_meets(s->l->sets[2], z.at[k]))
                return true;
    }
    return false;
}
/* A number between LOW and HIGH, for LOW < HIGH. If HIGH is open it goes away
 * from LOW in steps that double, and the other way round. */
static CettaEnd middle(CettaIntegers *n, CettaInterval p) {
    if (p.high == CETTA_SUP)
        return cetta_end_times(n, p.low, cetta_small(2));
    if (p.low == CETTA_INF)
        return cetta_end_times(n, p.high, cetta_small(2));
    return cetta_end_over(n, cetta_end_add(n, p.low, p.high), cetta_small(2));
}
/* A power of two beyond all that the finite ends of the three sets can lead to
 * by one operation. What is supported out there is supported without end. */
static CettaEnd far_away(const Look *l) {
    CettaIntegers *n = l->t->n;
    uint64_t bits = 4;
    for (unsigned i = 0; i < 3; ++i) {
        CettaEnd low = cetta_set_low(l->sets[i]), high = cetta_set_high(l->sets[i]);
        uint64_t a = cetta_end_is_open(low) ? 0 : bit_length(n, magnitude(n, low));
        uint64_t b = cetta_end_is_open(high) ? 0 : bit_length(n, magnitude(n, high));
        bits += (a > b ? a : b) + 1;
    }
    return shifted(n, cetta_small(1), count_from(n, bits));
}
/* The argument of a product lies between the quotients of the ends. */
static bool quotient(const Support *s, bool least, CettaEnd *out) {
    CettaIntegers *n = s->l->t->n;
    const CettaEnd of[2] = {cetta_set_low(s->l->sets[2]), cetta_set_high(s->l->sets[2])};
    bool any = false;
    for (size_t j = 0; j < s->count; ++j)
        for (unsigned k = 0; k < 4; ++k) {
            CettaEnd by = k & 1 ? s->others[j].high : s->others[j].low, a = of[k >> 1];
            if (!by || cetta_end_is_open(by) || cetta_end_is_open(a))
                return false;
            CettaEnd q = least ? cetta_end_negated(n, cetta_end_over(n, cetta_end_negated(n, a), by)) : cetta_end_over(n, a, by);
            if (!any || cetta_end_less(least ? q : *out, least ? *out : q))
                *out = q;
            any = true;
        }
    return any;
}
/* The first supported value of PART from the end LOW or HIGH, by bisection. An
 * image can promise more than there is, so the other half can have its turn as
 * well. It is right to stop at any time: what was passed over has no support. */
enum { MOST_QUESTIONS = 1000 };
static bool first_supported(Support *s, CettaInterval part, bool from_low, CettaEnd *first) {
    CettaIntegers *n = s->l->t->n;
    const CettaEnd step = cetta_small(from_low ? 1 : -1), end = from_low ? part.high : part.low;
    CettaEnd *near = from_low ? &part.low : &part.high, *far = from_low ? &part.high : &part.low;
    s->questions = 0;
    if (cetta_end_is_open(*near)) {
        CettaEnd edge = far_away(s->l);
        edge = from_low ? cetta_end_negated(n, edge) : edge;
        *far = edge;
        if (supported(s, part))
            return *first = *near, true;
        *near = cetta_end_add(n, edge, step);
        *far = end;
    }
    /* Most often the end itself has support. */
    if (supported(s, (CettaInterval){*near, *near}))
        return *first = *near, true;
    CettaEnd guess;
    if (s->l->f == CETTA_TIMES && quotient(s, from_low, &guess) && cetta_end_less(part.low, guess) && cetta_end_less(guess, part.high)) {
        *far = cetta_end_add(n, guess, cetta_end_negated(n, step));
        if (!supported(s, part)) {
            *near = guess;
            *far = end;
            if (supported(s, (CettaInterval){guess, guess}))
                return *first = guess, true;
        }
    }
    while (s->questions < MOST_QUESTIONS && !n->failed) {
        if (supported(s, part)) {
            if (!cetta_end_compare(part.low, part.high))
                break;
            CettaEnd m = middle(n, part);
            /* Rounding down has to leave the far half shorter. */
            *far = !from_low && part.low != CETTA_INF ? cetta_end_add(n, m, cetta_small(1)) : m;
            continue;
        }
        if (!cetta_end_compare(*far, end))
            return false;
        *near = cetta_end_add(n, *far, step);
        *far = end;
    }
    *first = *near;
    return true;
}
static bool narrow_by_images(Look *l, unsigned i) {
    CettaIntegers *n = l->t->n;
    if (l->t->law->places[i] == CETTA_NO_PLACE)
        return true;
    CettaInterval parts[3];
    size_t count = split(n, l->sets[i], parts), kept = 0;
    Support s = {.l = l, .i = i, .count = split(n, l->sets[1 - i], s.others)};
    for (size_t j = 0; j < count; ++j) {
        CettaInterval p = parts[j];
        if (first_supported(&s, p, true, &p.low) && first_supported(&s, p, false, &p.high))
            parts[kept++] = p;
    }
    return narrow(l, i, cetta_set_of(n, parts, kept));
}
static bool narrow_result(Look *l) {
    CettaIntegers *n = l->t->n;
    CettaInterval x[3], y[3], found[18];
    size_t nx = split(n, l->sets[0], x), ny = split(n, l->sets[1], y), count = 0;
    for (size_t i = 0; i < nx; ++i)
        for (size_t j = 0; j < ny; ++j) {
            Image z;
            image_of(n, l->f, x[i], y[j], l->bits, true, &z);
            for (size_t k = 0; k < z.count; ++k)
                found[count++] = z.at[k];
        }
    return narrow(l, 2, cetta_set_of(n, found, count));
}

/* The operation is FACTOR times the argument I plus K: the law is a sum. */
static bool linear(Look *l, CettaEnd factor, unsigned i, CettaEnd k) {
    CettaLawTurn *t = l->t;
    CettaIntegers *n = t->n;
    const CettaLaw *law = t->law;
    CettaEnd *numbers = room(n, 2, sizeof(*numbers));
    t->from = room(n, 2, sizeof(*t->from));
    if (!numbers || !t->from)
        return false;
    CettaRelation relation = law->relation;
    /* An order is written with the greater side subtracted. */
    bool turn = relation == CETTA_FROM || relation == CETTA_ABOVE;
    CettaLaw sum = {.kind = CETTA_LAW_SUM, .numbers = numbers,
                    .relation = relation == CETTA_EQUAL || relation == CETTA_DIFFERENT ? relation : CETTA_UP_TO,
                    .constant = turn ? cetta_end_negated(n, k) : k};
    if (relation == CETTA_BELOW || relation == CETTA_ABOVE)
        sum.constant = cetta_end_add(n, sum.constant, cetta_small(1));
    const CettaEnd factors[2] = {turn ? cetta_end_negated(n, factor) : factor, cetta_small(turn ? 1 : -1)};
    const unsigned arguments[2] = {i, 2};
    for (unsigned j = 0; j < 2; ++j) {
        size_t place = law->places[arguments[j]];
        if (place == CETTA_NO_PLACE)
            sum.constant = cetta_end_add(n, sum.constant, cetta_end_times(n, factors[j], law->numbers[arguments[j]]));
        else if (sum.count && t->from[0] == place)
            numbers[0] = cetta_end_add(n, numbers[0], factors[j]);
        else if (factors[j]) {
            numbers[sum.count] = factors[j];
            t->from[sum.count++] = place;
        }
    }
    if (sum.count == 1 && !numbers[0])
        sum.count = 0;
    sum.operation = views_of_sum(sum.relation, sum.count);
    t->instead = sum;
    return true;
}
static bool becomes_operation(Look *l, CettaOperation f, CettaEnd second) {
    CettaLawTurn *t = l->t;
    CettaEnd *numbers = room(t->n, 3, sizeof(*numbers));
    size_t *places = room(t->n, 3, sizeof(*places));
    t->from = room(t->n, 3, sizeof(*t->from));
    if (!numbers || !places || !t->from)
        return false;
    t->instead = *t->law;
    t->instead.operation = f;
    t->instead.numbers = numbers;
    t->instead.places = places;
    t->instead.count = 0;
    for (unsigned i = 0; i < 3; ++i) {
        size_t place = i == 1 ? CETTA_NO_PLACE : t->law->places[i];
        numbers[i] = i == 1 ? second : t->law->numbers[i];
        places[i] = place;
        if (place == CETTA_NO_PLACE)
            continue;
        size_t at = 0;
        while (at < t->instead.count && t->from[at] != place)
            ++at;
        t->from[at] = place;
        places[i] = at;
        t->instead.count += at == t->instead.count;
    }
    return true;
}
/* By now the law can be a simpler one. */
static bool simpler(Look *l) {
    CettaIntegers *n = l->t->n;
    const CettaIntegerSet *x = l->sets[0], *y = l->sets[1];
    const CettaEnd one = cetta_small(1);
    const size_t *places = l->t->law->places;
    bool same = places[0] == places[1] && places[0] != CETTA_NO_PLACE;
    bool x_known = cetta_set_is_single(x), y_known = cetta_set_is_single(y);
    CettaEnd v = cetta_set_low(x), w = cetta_set_low(y);
    switch (l->f) {
    case CETTA_TIMES:
        return y_known ? linear(l, w, 0, 0) : x_known ? linear(l, v, 1, 0)
             : same && becomes_operation(l, CETTA_POWER, cetta_small(2));
    case CETTA_POWER:
        return (y_known && !w) || (x_known && v == one) ? linear(l, 0, 0, one)
             : y_known && w == one && linear(l, one, 0, 0);
    case CETTA_LEAST:
    case CETTA_GREATEST: {
        bool first = same || !cetta_end_less(w, cetta_set_high(x)); /* X is not above Y */
        if (!first && cetta_end_less(v, cetta_set_high(y)))
            return false;
        return linear(l, one, same || first == (l->f == CETTA_LEAST) ? 0 : 1, 0);
    }
    case CETTA_ABSOLUTE:
        return cetta_end_sign(v) >= 0 ? linear(l, one, 0, 0)
             : cetta_end_sign(cetta_set_high(x)) <= 0 && linear(l, cetta_small(-1), 0, 0);
    case CETTA_QUOTIENT:
    case CETTA_FLOORED:
        if (same)
            return !cetta_set_has(x, 0) && linear(l, 0, 0, one);
        return y_known && (w == one || w == cetta_small(-1)) && linear(l, w, 0, 0);
    case CETTA_REMAINDER:
    case CETTA_MODULO: {
        if (same)
            return !cetta_set_has(x, 0) && linear(l, 0, 0, 0);
        /* A number nearer to 0 than the divisor is its own remainder. */
        CettaEnd high = cetta_set_high(x), least = cetta_end_sign(w) > 0 ? w : 0, most = cetta_set_high(y);
        bool below = cetta_end_sign(v) >= 0 && cetta_end_less(high, least);
        bool above = cetta_end_sign(high) <= 0 && cetta_end_sign(most) < 0 && cetta_end_less(most, v);
        if (l->f == CETTA_REMAINDER) {
            CettaEnd far = cetta_end_greatest(high, cetta_end_negated(n, v));
            CettaEnd nearest = cetta_end_sign(most) < 0 ? cetta_end_negated(n, most) : least;
            below = cetta_end_less(far, nearest);
            above = false;
        }
        return (below || above) && linear(l, one, 0, 0);
    }
    case CETTA_SHIFT_LEFT:
    case CETTA_SHIFT_RIGHT: {
        if (!y_known)
            return false;
        CettaEnd by = l->f == CETTA_SHIFT_LEFT ? w : cetta_end_negated(n, w);
        bool up = cetta_end_sign(by) >= 0;
        CettaEnd power = shifted(n, one, magnitude(n, by));
        return !n->failed && (up ? linear(l, power, 0, 0) : becomes_operation(l, CETTA_FLOORED, power));
    }
    default: return false;
    }
}
/* X*Y = X says that X is 0 or Y is 1, whatever the numbers are. X is argument I. */
static CettaLawSays product_of_itself(Look *l, unsigned i) {
    CettaIntegers *n = l->t->n;
    const CettaEnd one = cetta_small(1);
    if (l->t->law->places[0] == l->t->law->places[1])
        return narrow(l, 0, cetta_set_interval(n, 0, one)) ? CETTA_LAW_HOLDS : CETTA_LAW_FAILS;
    bool zero = cetta_set_has(l->sets[i], 0), unit = cetta_set_has(l->sets[1 - i], one);
    if (zero && unit)
        return cetta_set_is_single(l->sets[i]) || cetta_set_is_single(l->sets[1 - i]) ? CETTA_LAW_HOLDS : CETTA_LAW_RESTS;
    return unit   ? narrow(l, 1 - i, cetta_set_interval(n, one, one)) ? CETTA_LAW_HOLDS : CETTA_LAW_FAILS
           : zero ? narrow(l, i, cetta_set_interval(n, 0, 0)) ? CETTA_LAW_HOLDS : CETTA_LAW_FAILS : CETTA_LAW_FAILS;
}
static CettaLawSays look_at_operation(CettaLawTurn *t) {
    const CettaLaw *law = t->law;
    CettaIntegers *n = t->n;
    Look l = {.t = t, .f = law->operation, .bits = POWER_BITS};
    for (unsigned i = 0; i < 3; ++i)
        l.sets[i] = law->places[i] != CETTA_NO_PLACE ? t->known[law->places[i]]
                    : i == 2 ? solutions_of(n, law->relation, law->numbers[2])
                             : cetta_set_interval(n, law->numbers[i], law->numbers[i]);
    if (l.f == CETTA_POWER)
        for (unsigned i = 0; i < 2; ++i) {
            /* A result that is known to be larger is looked at in full. */
            CettaEnd end = i ? cetta_set_high(l.sets[2]) : cetta_set_low(l.sets[2]);
            uint64_t size = cetta_end_is_open(end) ? 0 : bit_length(n, magnitude(n, end)) + 1u;
            l.bits = size > l.bits ? size : l.bits;
        }
    bool same = law->places[0] == law->places[1] && law->places[0] != CETTA_NO_PLACE;
    bool on_sets = l.f == CETTA_ABSOLUTE || l.f == CETTA_LEAST || l.f == CETTA_GREATEST;
    size_t used = 0;
    for (unsigned i = 0; i < 3; ++i)
        used += law->places[i] != CETTA_NO_PLACE;
    bool distinct = used == law->count;
    for (unsigned i = 0; i < 2 && l.f == CETTA_TIMES; ++i)
        if (law->places[i] == law->places[2] && law->places[2] != CETTA_NO_PLACE)
            return product_of_itself(&l, i);
    /* A divisor is never 0. */
    if (l.f >= CETTA_QUOTIENT && l.f <= CETTA_MODULO && !narrow(&l, 1, cetta_set_without(n, l.sets[1], 0)))
        return CETTA_LAW_FAILS;
    for (unsigned round = 0; round < MOST_ROUNDS; ++round) {
        const CettaIntegerSet *before[3] = {l.sets[0], l.sets[1], l.sets[2]};
        bool few = has_few_pairs(&l), sets = on_sets && (distinct || !few);
        if (n->failed)
            return CETTA_LAW_FAILS;
        if (!sets && !few && simpler(&l))
            return CETTA_LAW_BECOMES;
        if (sets  ? !exact_on_sets(&l)
            : few ? !try_all(&l)
                  : !narrow_result(&l) || !narrow_by_images(&l, 0) || (!same && !narrow_by_images(&l, 1)))
            return CETTA_LAW_FAILS;
        if ((few || (sets && distinct)) && open_places(t) <= 1)
            return CETTA_LAW_HOLDS;
        /* What was exact so far is so before the law becomes a sum: the result
         * does not depend on who came first. */
        if (simpler(&l))
            return CETTA_LAW_BECOMES;
        if (l.sets[0] == before[0] && l.sets[1] == before[1] && l.sets[2] == before[2])
            break;
    }
    return CETTA_LAW_RESTS;
}

/* ---- Distinct arguments ---- */

/* The unknowns that have several values left are OPEN. */
typedef struct {
    CettaLawTurn *t;
    size_t *open, count;
} Distinct;
static int by_value(const void *a, const void *b) {
    return cetta_end_compare(*(const CettaEnd *)a, *(const CettaEnd *)b);
}
static const CettaIntegerSet *set_of_values(CettaIntegers *n, const CettaEnd *values, size_t count) {
    CettaInterval *parts = room(n, count, sizeof(*parts));
    for (size_t i = 0; i < count && parts; ++i)
        parts[i] = (CettaInterval){values[i], values[i]};
    return parts ? cetta_set_of(n, parts, count) : cetta_no_integer;
}
/* What some have is taken from all others, until nobody gets a value by that.
 * False if two have the same. */
static bool take_away(Distinct *d) {
    const CettaLaw *law = d->t->law;
    const CettaIntegerSet **known = d->t->known;
    CettaIntegers *n = d->t->n;
    for (bool more = true; more && !n->failed;) {
        CettaEnd *taken = room(n, law->width, sizeof(*taken));
        bool *seen = room(n, law->count, sizeof(*seen));
        size_t used = 0;
        if (!taken || !seen)
            return false;
        memset(seen, 0, law->count * sizeof(*seen));
        d->count = 0;
        for (size_t i = 0; i < law->width; ++i) {
            size_t place = law->places[i];
            if (place != CETTA_NO_PLACE && !cetta_set_is_single(known[place])) {
                if (seen[place])
                    return false;
                seen[place] = true;
                d->open[d->count++] = place;
            } else
                taken[used++] = place == CETTA_NO_PLACE ? law->numbers[i] : cetta_set_low(known[place]);
        }
        qsort(taken, used, sizeof(*taken), by_value);
        for (size_t i = 1; i < used; ++i)
            if (!cetta_end_compare(taken[i - 1], taken[i]))
                return false;
        const CettaIntegerSet *left = cetta_set_rest(n, set_of_values(n, taken, used));
        more = false;
        for (size_t i = 0; i < d->count; ++i) {
            if (!propose(d->t, d->open[i], left))
                return false;
            more = more || cetta_set_is_single(known[d->open[i]]);
        }
    }
    return !n->failed;
}
/* Of N unknowns, one that has at least N values left lacks none in any case, and
 * no other one lacks a value because of it. So the others are matched with their
 * values. Each of them keeps those that it has in some matching, and what is
 * taken in every matching goes from the first ones, too, once they have an end. */
static bool match(Distinct *d) {
    const CettaIntegerSet **known = d->t->known, *all = cetta_no_integer;
    CettaIntegers *n = d->t->n;
    const CettaEnd enough = (CettaEnd)(2 * d->count);
    size_t offers = 0, groups = 0;
    bool *few = room(n, d->count, sizeof(*few));
    for (size_t i = 0; i < d->count && few; ++i) {
        const CettaEnd size = cetta_set_size(n, known[d->open[i]]);
        few[i] = size < enough;
        if (few[i]) {
            ++groups;
            offers += (size_t)(size / 2);
            all = cetta_set_join(n, all, known[d->open[i]]);
        }
    }
    const CettaEnd total = few ? cetta_set_size(n, all) : 0;
    if (n->failed)
        return false;
    if (!groups || offers >= UINT32_MAX)
        return true;
    size_t cliques = (size_t)(total / 2), at = 0;
    CettaEnd *values = room(n, cliques, sizeof(*values)), v = CETTA_INF;
    uint32_t *group = room(n, offers, sizeof(*group)), *clique = room(n, offers, sizeof(*clique));
    uint8_t *supported = room(n, offers, 1), *reserved = room(n, cliques, 1);
    if (n->failed)
        return false;
    for (size_t i = 0; i < cliques; ++i)
        values[i] = v = cetta_set_above(n, all, v);
    for (size_t i = 0, g = 0; i < d->count; ++i) {
        const CettaIntegerSet *set = few[i] ? known[d->open[i]] : cetta_no_integer;
        size_t value = 0;
        for (v = CETTA_INF; !n->failed && (v = cetta_set_above(n, set, v)) != CETTA_SUP; ++at) {
            while (cetta_end_less(values[value], v))
                ++value;
            group[at] = (uint32_t)g;
            clique[at] = (uint32_t)value;
        }
        g += few[i];
    }
    const AspHallShape shape = {(uint32_t)offers, group, (uint32_t)groups, clique, (uint32_t)cliques};
    AspHall *h = n->failed ? NULL : asp_hall_new(&shape);
    AspHallWhy why;
    n->failed |= !h;
    bool possible = h && asp_hall_supports(h, supported, reserved, &why);
    asp_hall_free(h);
    if (!possible)
        return false;
    size_t used = 0;
    CettaEnd *some = room(n, cliques, sizeof(*some));
    for (size_t i = 0; i < cliques && some; ++i)
        if (reserved[i])
            some[used++] = values[i];
    const CettaIntegerSet *free = some ? cetta_set_rest(n, set_of_values(n, some, used)) : cetta_no_integer;
    at = 0;
    for (size_t i = 0; i < d->count && !n->failed; ++i) {
        const CettaIntegerSet *set = known[d->open[i]];
        if (few[i]) {
            used = 0;
            for (size_t end = at + (size_t)(cetta_set_size(n, set) / 2); at < end; ++at)
                if (supported[at])
                    some[used++] = values[clique[at]];
            if (!propose(d->t, d->open[i], set_of_values(n, some, used)))
                return false;
        } else if (cetta_set_size(n, set) != CETTA_SUP && !propose(d->t, d->open[i], free))
            return false;
    }
    return !n->failed;
}
static CettaLawSays look_at_distinct(CettaLawTurn *t) {
    Distinct d = {.t = t, .open = room(t->n, t->law->width, sizeof(*d.open))};
    if (!d.open || !take_away(&d) ||
        (t->law->operation == CETTA_TOGETHER && d.count > 1 && (!match(&d) || !take_away(&d))))
        return CETTA_LAW_FAILS;
    return d.count > 1 ? CETTA_LAW_RESTS : CETTA_LAW_HOLDS;
}

/* ---- Tables ---- */

/* A row fits if each argument can have its number there. An unknown keeps the
 * numbers that it has in these rows. */
static CettaLawSays look_at_table(CettaLawTurn *t) {
    const CettaLaw *law = t->law;
    CettaIntegers *n = t->n;
    const size_t width = law->width, *places = law->places;
    const CettaEnd *rows = law->numbers + width;
    size_t *fit = room(n, law->rows, sizeof(*fit)), *first = room(n, law->count, sizeof(*first)), count = 0;
    CettaEnd *values = room(n, law->rows, sizeof(*values));
    t->from = room(n, law->count, sizeof(*t->from));
    if (n->failed)
        return CETTA_LAW_FAILS;
    /* An unknown can be several arguments. */
    for (size_t j = width; j-- > 0;)
        if (places[j] != CETTA_NO_PLACE)
            first[places[j]] = j;
    for (size_t r = 0; r < law->rows; ++r) {
        const CettaEnd *row = rows + r * width;
        size_t j = 0;
        while (j < width && !cetta_end_compare(row[j], places[j] == CETTA_NO_PLACE ? law->numbers[j] : row[first[places[j]]]) &&
               (places[j] == CETTA_NO_PLACE || cetta_set_has(t->known[places[j]], row[j])))
            ++j;
        if (j == width)
            fit[count++] = r;
    }
    if (!count)
        return CETTA_LAW_FAILS;
    if (count == law->rows && law->operation == CETTA_VALUES_WITH_ROWS)
        return CETTA_LAW_RESTS;
    for (size_t i = 0; i < law->count; ++i) {
        for (size_t r = 0; r < count; ++r)
            values[r] = rows[fit[r] * width + first[i]];
        if (!propose(t, i, set_of_values(n, values, count)))
            return CETTA_LAW_FAILS;
    }
    if (open_places(t) <= 1)
        return CETTA_LAW_HOLDS;
    if (!cetta_law_fold(n, law, t->known, &t->instead, t->from))
        return CETTA_LAW_FAILS;
    CettaEnd *left = (CettaEnd *)t->instead.numbers + width;
    for (size_t r = 0; r < count; ++r)
        memmove(left + r * width, left + fit[r] * width, width * sizeof(*left));
    t->instead.rows = count;
    t->instead.operation = CETTA_VALUES_WITH_ROWS;
    return CETTA_LAW_BECOMES;
}

CettaLawSays cetta_law_look(CettaLawTurn *t) {
    switch ((CettaLawKind)t->law->kind) {
    case CETTA_LAW_SUM: return look_at_sum(t);
    case CETTA_LAW_OPERATION: return look_at_operation(t);
    case CETTA_LAW_DISTINCT: return look_at_distinct(t);
    case CETTA_LAW_TABLE: return look_at_table(t);
    default: return cetta_formula_look(t);
    }
}
CettaLawSays cetta_law_look_through(CettaLawTurn *t) {
    const CettaLaw *law = t->law;
    CettaIntegers *n = t->n;
    const CettaIntegerSet **now = room(n, law->count, sizeof(*now));
    size_t *at = room(n, law->count, sizeof(*at));
    if (!now || !at)
        return CETTA_LAW_FAILS;
    CettaLaw latest = *law;
    for (size_t i = 0; i < law->count; ++i)
        at[i] = i;
    for (;;) {
        for (size_t i = 0; i < latest.count; ++i)
            now[i] = t->known[at[i]];
        CettaLawTurn one = {.n = n, .law = &latest, .known = now};
        CettaLawSays says = cetta_law_look(&one);
        for (size_t i = 0; i < latest.count; ++i)
            t->known[at[i]] = now[i];
        if (says != CETTA_LAW_BECOMES || n->failed) {
            for (unsigned i = 0; i < 2 && says == CETTA_LAW_JOINS; ++i)
                t->same[i] = at[one.same[i]];
            return says;
        }
        for (size_t i = 0; i < one.instead.count; ++i)
            one.from[i] = at[one.from[i]];
        at = one.from;
        latest = one.instead;
    }
}
unsigned cetta_law_views(const CettaLaw *law, size_t place) {
    (void)place;
    if (law->kind != CETTA_LAW_SUM)
        return law->kind == CETTA_LAW_DISTINCT && law->operation == CETTA_ONE_BY_ONE ? CETTA_SEES_ONE : CETTA_SEES_ANY;
    /* A disequation waits for the last unknown. An order looks at both ends, for
     * at the other one it sees that it holds. */
    return law->relation == CETTA_DIFFERENT ? CETTA_SEES_ONE
         : law->operation == CETTA_GAPS     ? CETTA_SEES_ANY : CETTA_SEES_LOW | CETTA_SEES_HIGH;
}

static size_t numbers_of(const CettaLaw *law) {
    return law->kind == CETTA_LAW_SUM ? law->count : law->width * (law->rows + 1);
}
static CettaEnd owned(CettaIntegers *n, CettaEnd a) {
    if (!(a & 1))
        return a;
    Atom *atom = atom_deep_copy(n->arena, cetta_end_large(a));
    n->failed |= !atom;
    return atom ? (CettaEnd)(uintptr_t)atom + 1 : 0;
}
bool cetta_law_copy(CettaIntegers *n, const CettaLaw *law, CettaLaw *out) {
    CettaEnd *numbers = room(n, numbers_of(law), sizeof(*numbers));
    size_t *places = room(n, law->width, sizeof(*places));
    if (!numbers || !places)
        return false;
    for (size_t i = 0; i < numbers_of(law); ++i)
        numbers[i] = owned(n, law->numbers[i]);
    if (law->width)
        memcpy(places, law->places, law->width * sizeof(*places));
    *out = *law;
    if (law->term && !(out->term = atom_deep_copy(n->arena, law->term)))
        n->failed = true;
    out->numbers = numbers;
    out->places = places;
    out->constant = owned(n, law->constant);
    return !n->failed;
}
bool cetta_law_unite(CettaIntegers *n, const CettaLaw *law, const size_t *same, CettaLaw *out, size_t *from) {
    size_t *to = room(n, law->count, sizeof(*to));
    if (!to || !cetta_law_copy(n, law, out))
        return false;
    CettaEnd *numbers = (CettaEnd *)out->numbers;
    size_t *places = (size_t *)out->places;
    bool sum = law->kind == CETTA_LAW_SUM;
    for (size_t i = 0; sum && i < law->count; ++i)
        if (same[i] != i)
            numbers[same[i]] = cetta_end_add(n, numbers[same[i]], numbers[i]);
    out->count = 0;
    for (size_t i = 0; i < law->count; ++i) {
        to[i] = same[i] == i ? out->count : to[same[i]];
        if (same[i] != i || (sum && !numbers[i]))
            continue;
        if (sum)
            numbers[out->count] = numbers[i];
        from[out->count++] = i;
    }
    for (size_t j = 0; j < law->width; ++j)
        if (law->places[j] != CETTA_NO_PLACE)
            places[j] = to[law->places[j]];
    if (law->term)
        out->term = cetta_formula_moved(n, law->term, to, NULL);
    return !n->failed;
}

bool cetta_law_fold(CettaIntegers *n, const CettaLaw *law, const CettaIntegerSet *const *known, CettaLaw *out,
                    size_t *from) {
    if (!cetta_law_copy(n, law, out))
        return false;
    CettaEnd *numbers = (CettaEnd *)out->numbers;
    size_t *places = (size_t *)out->places, *to = room(n, law->count, sizeof(*to));
    if (!to)
        return false;
    out->count = 0;
    for (size_t i = 0; i < law->count; ++i) {
        bool single = cetta_set_is_single(known[i]);
        if (law->kind == CETTA_LAW_SUM && single)
            out->constant = cetta_end_add(n, out->constant, cetta_end_times(n, law->numbers[i], cetta_set_low(known[i])));
        else if (law->kind == CETTA_LAW_SUM)
            numbers[out->count] = numbers[i];
        to[i] = single ? CETTA_NO_PLACE : out->count;
        if (!single)
            from[out->count++] = i;
    }
    for (size_t j = 0; j < law->width; ++j) {
        size_t i = law->places[j];
        if (i == CETTA_NO_PLACE)
            continue;
        places[j] = to[i];
        numbers[j] = to[i] == CETTA_NO_PLACE ? cetta_set_low(known[i]) : 0;
    }
    if (law->term) {
        CettaEnd *values = room(n, law->count, sizeof(*values));
        for (size_t i = 0; i < law->count && values; ++i)
            values[i] = to[i] == CETTA_NO_PLACE ? cetta_set_low(known[i]) : 0;
        out->term = values ? cetta_formula_moved(n, law->term, to, values) : NULL;
    }
    return !n->failed;
}

enum { HEAD = 5 };
size_t cetta_law_size(const CettaLaw *law) {
    return HEAD + law->width + numbers_of(law);
}
void cetta_law_to_numbers(const CettaLaw *law, CettaEnd *out) {
    out[0] = cetta_small(law->kind);
    out[1] = cetta_small(law->relation);
    out[2] = cetta_small(law->operation);
    out[3] = law->constant;
    out[4] = (CettaEnd)(2 * law->width);
    for (size_t i = 0; i < law->width; ++i)
        out[HEAD + i] = law->places[i] == CETTA_NO_PLACE ? cetta_small(-1) : (CettaEnd)(2 * law->places[i]);
    memcpy(out + HEAD + law->width, law->numbers, numbers_of(law) * sizeof(*out));
}
static bool below(CettaEnd a, size_t limit, uint8_t *out) {
    if (!cetta_end_is_small(a) || a < 0 || (uint64_t)a >= 2 * (uint64_t)limit)
        return false;
    *out = (uint8_t)(a / 2);
    return true;
}
bool cetta_law_from_numbers(CettaIntegers *n, const CettaEnd *in, size_t size, size_t count, CettaLaw *out) {
    CettaLaw law = {.count = count, .numbers = in + HEAD};
    if (size < HEAD || !below(in[0], CETTA_LAW_TABLE + 1, &law.kind) || !below(in[1], CETTA_ABOVE + 1, &law.relation) ||
        !below(in[2], CETTA_BIT_COUNT + 1, &law.operation) || !cetta_end_is_small(in[4]) || in[4] < 0 ||
        (uint64_t)in[4] > size - HEAD)
        return false;
    law.width = (size_t)(in[4] / 2); /* that many places, and as many numbers at least */
    law.rows = law.kind == CETTA_LAW_TABLE && law.width ? (size - HEAD) / law.width - 2 : 0;
    if (size != cetta_law_size(&law) || (law.kind == CETTA_LAW_SUM && law.width) ||
        (law.kind == CETTA_LAW_OPERATION && law.width != 3))
        return false;
    for (size_t i = 3; i < size; ++i)
        if (cetta_end_is_open(in[i]))
            return false;
    law.constant = in[3];
    size_t used = 0;
    if (law.kind == CETTA_LAW_SUM) {
        if (law.relation > CETTA_UP_TO || law.operation > CETTA_GAPS)
            return false;
        for (size_t i = 0; i < count; ++i)
            if (!in[HEAD + i])
                return false;
        return cetta_law_copy(n, &law, out);
    }
    size_t *places = room(n, law.width, sizeof(*places));
    if (!places)
        return false;
    law.places = places;
    law.numbers += law.width;
    for (size_t i = 0; i < law.width; ++i) {
        CettaEnd place = in[HEAD + i];
        places[i] = CETTA_NO_PLACE;
        if (place == cetta_small(-1))
            continue;
        if (!cetta_end_is_small(place) || place < 0 || (size_t)(place / 2) > used)
            return false;
        places[i] = (size_t)(place / 2);
        used += places[i] == used;
    }
    return used == count && cetta_law_copy(n, &law, out);
}

/* ---- Verdicts ---- */

/* Whether the operation has a value for each pair of arguments. */
static bool is_total(CettaOperation f, const CettaIntegerSet *x, const CettaIntegerSet *y) {
    switch (f) {
    case CETTA_QUOTIENT:
    case CETTA_REMAINDER:
    case CETTA_FLOORED:
    case CETTA_MODULO: return !cetta_set_has(y, 0);
    case CETTA_POWER:
        return cetta_end_sign(cetta_set_low(y)) >= 0 ||
               (!cetta_set_has(x, 0) && !cetta_end_less(cetta_set_low(x), cetta_small(-1)) &&
                !cetta_end_less(cetta_small(1), cetta_set_high(x)));
    case CETTA_HIGHEST_BIT:
    case CETTA_LOWEST_BIT: return cetta_end_sign(cetta_set_low(x)) > 0;
    case CETTA_BIT_COUNT: return cetta_end_sign(cetta_set_low(x)) >= 0;
    default: return true;
    }
}
/* A look that fails has seen that no values will do. One that takes no value and
 * says that the law holds has seen that all of them do. */
static CettaVerdict verdict_on_sum(CettaIntegers *n, const CettaLaw *law, const CettaIntegerSet *const *known) {
    CettaLaw same = *law;
    bool turned = law->relation == CETTA_DIFFERENT, kept = true;
    const CettaIntegerSet **now = room(n, law->count + 1, sizeof(*now));
    if (!now)
        return CETTA_OPEN;
    memcpy(now, known, law->count * sizeof(*now));
    same.relation = turned ? CETTA_EQUAL : law->relation;
    CettaLawTurn t = {.n = n, .law = &same, .known = now};
    CettaLawSays says = cetta_law_look_through(&t);
    for (size_t i = 0; i < law->count; ++i)
        kept = kept && now[i] == known[i];
    return says == CETTA_LAW_FAILS          ? turned ? CETTA_ALWAYS : CETTA_NEVER
         : says != CETTA_LAW_HOLDS || !kept ? CETTA_OPEN
         : turned                           ? CETTA_NEVER : CETTA_ALWAYS;
}
/* A variable of a reading IS another one if both have the same value in any case.
 * It has its PLACE in the law that is counted as LAW from one on. */
typedef struct {
    size_t is, law, place;
} Unknown;
/* The law I of R, whose places have the variables OVER, all of them different. */
static bool law_about(CettaIntegers *n, const CettaReading *r, size_t i, Unknown *all, CettaLaw *law, size_t **over) {
    const CettaLawOver *l = &r->laws[i];
    size_t *same = room(n, l->law.count + 1, sizeof(*same)), *from = room(n, l->law.count + 1, sizeof(*from));
    if (!same || !from)
        return false;
    for (size_t j = 0; j < l->law.count; ++j) {
        Unknown *x = &all[all[l->over[j]].is];
        if (x->law != i + 1) {
            x->law = i + 1;
            x->place = j;
        }
        same[j] = x->place;
    }
    if (!cetta_law_unite(n, &l->law, same, law, from))
        return false;
    for (size_t j = 0; j < law->count; ++j)
        from[j] = all[l->over[from[j]]].is;
    *over = from;
    return true;
}
CettaVerdict cetta_reading_verdict(CettaIntegers *n, const CettaReading *r, const CettaIntegerSet **known,
                                   bool *partial) {
    CettaVerdict all = CETTA_ALWAYS;
    Unknown *unknowns = room(n, r->variable_count + 1, sizeof(*unknowns));
    *partial = false;
    for (size_t i = 0; i < r->variable_count && unknowns; ++i) {
        unknowns[i] = (Unknown){.is = i};
        if (r->variables[i].made)
            known[i] = NULL;
    }
    for (size_t i = 0; i < r->count && !n->failed; ++i) {
        CettaLaw law;
        size_t *over, made = CETTA_NO_PLACE, twin = CETTA_NO_PLACE;
        const CettaIntegerSet **here = room(n, r->laws[i].law.count + 1, sizeof(*here));
        if (!here || !law_about(n, r, i, unknowns, &law, &over))
            return CETTA_OPEN;
        /* The first law about a variable that was made says what it stands for. */
        for (size_t j = 0; j < law.count; ++j) {
            here[j] = known[over[j]] ? known[over[j]] : cetta_all_integers;
            made = known[over[j]] ? made : j;
        }
        if (law.kind == CETTA_LAW_SUM && made == CETTA_NO_PLACE) {
            CettaVerdict v = verdict_on_sum(n, &law, here);
            if (v == CETTA_NEVER)
                return v;
            all = v == CETTA_OPEN ? v : all;
            continue;
        }
        CettaLaw image = law;
        const CettaIntegerSet *sets[2];
        if (law.kind == CETTA_LAW_OPERATION) {
            for (unsigned j = 0; j < 2; ++j)
                sets[j] = law.places[j] == CETTA_NO_PLACE ? cetta_set_interval(n, law.numbers[j], law.numbers[j])
                                                          : here[law.places[j]];
            *partial = *partial || !is_total(law.operation, sets[0], sets[1]);
        }
        const CettaIntegerSet *third = law.kind == CETTA_LAW_SUM || made != CETTA_NO_PLACE ? NULL
            : law.places[2] == CETTA_NO_PLACE ? cetta_set_interval(n, law.numbers[2], law.numbers[2]) : here[law.places[2]];
        if (third) {
            /* The value of the operation is compared with the third. */
            size_t *arguments = room(n, 3, sizeof(*arguments));
            if (!arguments)
                return CETTA_OPEN;
            memcpy(arguments, law.places, 2 * sizeof(*arguments));
            image.relation = CETTA_EQUAL;
            image.places = arguments;
            arguments[2] = made = law.count;
            image.count = law.count + 1;
            here[made] = cetta_all_integers;
        }
        CettaLawTurn t = {.n = n, .law = &image, .known = here};
        CettaLawSays says = cetta_law_look_through(&t);
        if (says == CETTA_LAW_FAILS)
            return CETTA_NEVER;
        for (unsigned j = 0; j < 2 && says == CETTA_LAW_JOINS; ++j)
            twin = t.same[j] == made ? t.same[1 - j] : twin;
        if (!third) {
            known[over[made]] = here[made];
            if (twin != CETTA_NO_PLACE)
                unknowns[over[made]].is = over[twin];
            continue;
        }
        bool turn = law.relation == CETTA_FROM || law.relation == CETTA_ABOVE;
        bool strict = law.relation == CETTA_BELOW || law.relation == CETTA_ABOVE;
        const CettaEnd factors[2] = {cetta_small(turn ? -1 : 1), cetta_small(turn ? 1 : -1)};
        const CettaIntegerSet *both[2] = {here[made], third};
        /* If the two are the same, they cancel. */
        CettaLaw compared = {.kind = CETTA_LAW_SUM, .count = twin != CETTA_NO_PLACE && twin == law.places[2] ? 0 : 2,
                             .numbers = factors, .constant = cetta_small(strict),
                             .relation = turn || strict ? CETTA_UP_TO : law.relation};
        CettaVerdict v = verdict_on_sum(n, &compared, both);
        if (v == CETTA_NEVER)
            return v;
        all = v == CETTA_OPEN ? v : all;
    }
    return *partial && all == CETTA_ALWAYS ? CETTA_OPEN : all;
}

/* ---- As terms ---- */

static const char *const relation_names[] = {"#=", "#\\=", "#=<", "#<", "#>=", "#>"};
bool cetta_law_relation(const char *name, CettaRelation *relation) {
    for (unsigned i = 0; i < sizeof(relation_names) / sizeof(*relation_names); ++i)
        if (!strcmp(name, relation_names[i])) {
            *relation = (CettaRelation)i;
            return true;
        }
    return false;
}
/* A op B is the same as B mirrored(op) A. */
static CettaRelation mirrored(CettaRelation relation) {
    static const CettaRelation other[] = {CETTA_EQUAL, CETTA_DIFFERENT, CETTA_FROM, CETTA_ABOVE, CETTA_UP_TO, CETTA_BELOW};
    return other[relation];
}
typedef enum { PLUS, MINUS, NEGATIVE, COMPLEMENT, MARKED, OPERATION } Word;
static const struct {
    const char *name;
    uint8_t arity, word, operation;
} words[] = {
    {"+", 2, PLUS, 0}, {"-", 2, MINUS, 0}, {"-", 1, NEGATIVE, 0}, {"\\", 1, COMPLEMENT, 0}, {"#", 1, MARKED, 0}, {"?", 1, MARKED, 0},
    {"*", 2, OPERATION, CETTA_TIMES}, {"^", 2, OPERATION, CETTA_POWER}, {"min", 2, OPERATION, CETTA_LEAST},
    {"max", 2, OPERATION, CETTA_GREATEST}, {"abs", 1, OPERATION, CETTA_ABSOLUTE}, {"//", 2, OPERATION, CETTA_QUOTIENT},
    {"rem", 2, OPERATION, CETTA_REMAINDER}, {"div", 2, OPERATION, CETTA_FLOORED}, {"mod", 2, OPERATION, CETTA_MODULO},
    {"/\\", 2, OPERATION, CETTA_BITS_AND}, {"\\/", 2, OPERATION, CETTA_BITS_OR}, {"xor", 2, OPERATION, CETTA_BITS_XOR},
    {"<<", 2, OPERATION, CETTA_SHIFT_LEFT}, {">>", 2, OPERATION, CETTA_SHIFT_RIGHT}, {"msb", 1, OPERATION, CETTA_HIGHEST_BIT},
    {"lsb", 1, OPERATION, CETTA_LOWEST_BIT}, {"popcount", 1, OPERATION, CETTA_BIT_COUNT}};
static const char *operation_name(uint8_t operation, bool *unary) {
    unsigned i = 0;
    while (words[i].word != OPERATION || words[i].operation != operation)
        ++i;
    *unary = words[i].arity == 1;
    return words[i].name;
}

/* An argument of an operation is a variable or a number. */
typedef struct {
    size_t variable; /* or CETTA_NO_PLACE */
    CettaEnd number;
} Argument;
/* The expressions that are read form a stack. Each has a constant and the
 * terms from START up to those of the next one. The latest operation is
 * PENDING: whoever uses it knows whether it needs a variable of its own. */
typedef struct {
    size_t start;
    CettaEnd constant;
    bool pending;
    CettaOperation f;
    Argument x, y;
} Value;
typedef struct {
    Atom *term;
    unsigned word, next; /* the argument to be read next */
} Visit;
typedef struct {
    size_t variable;
    CettaEnd factor;
} Term;
typedef struct {
    CettaIntegers *n;
    const CettaLawTerms *terms;
    CettaReading *out;
    CettaVarIndex index;
    Term *sum;
    size_t sum_len, sum_room;
    Value *values;
    size_t value_len, value_room;
    Visit *visits;
    size_t visit_len, visit_room;
    CettaReadSays says;
    Atom *culprit;
} Reader;
static bool refuse(Reader *r, CettaReadSays says, Atom *culprit) {
    if (r->says == CETTA_READ) {
        r->says = says;
        r->culprit = culprit;
    }
    return false;
}
/* Room for one more item at the end of an array in the arena of the reader. */
static void *more(Reader *r, void *items, size_t len, size_t *now, size_t size) {
    if (len < *now)
        return items;
    size_t next = *now ? *now * 2 : 8;
    void *wider = next > *now ? room(r->n, next, size) : NULL;
    if (!wider) {
        refuse(r, CETTA_READ_NO_MEMORY, NULL);
        return NULL;
    }
    if (len)
        memcpy(wider, items, len * size);
    *now = next;
    return wider;
}
#define MORE(r, items, len, room) (((items) = more(r, items, len, &(room), sizeof(*(items)))) != NULL)

static Atom *opened(const Reader *r, Atom *a) {
    return cetta_term_open(r->terms, a);
}
static size_t variable_of(Reader *r, Atom *v) {
    CettaReading *out = r->out;
    size_t at = cetta_var_index_find_records(&r->index, out->variables, sizeof(*out->variables), out->variable_count, v->var_id);
    if (at != SIZE_MAX)
        return at;
    if (!MORE(r, out->variables, out->variable_count, out->variable_room))
        return CETTA_NO_PLACE;
    out->variables[out->variable_count++] = (CettaLawVariable){.id = v->var_id, .atom = v};
    if (!cetta_var_index_note_records(&r->index, out->variables, sizeof(*out->variables), out->variable_count))
        return refuse(r, CETTA_READ_NO_MEMORY, NULL), CETTA_NO_PLACE;
    return out->variable_count - 1;
}
static size_t new_variable(Reader *r) {
    Atom *v = r->terms->fresh(r->terms->context);
    size_t at = v ? variable_of(r, v) : (refuse(r, CETTA_READ_NO_MEMORY, NULL), CETTA_NO_PLACE);
    if (at != CETTA_NO_PLACE)
        r->out->variables[at].made = true;
    return at;
}
static bool add_term(Reader *r, size_t variable, CettaEnd factor) {
    if (variable == CETTA_NO_PLACE || !MORE(r, r->sum, r->sum_len, r->sum_room))
        return false;
    r->sum[r->sum_len++] = (Term){variable, factor};
    return true;
}
static bool add_value(Reader *r, Value v) {
    if (!MORE(r, r->values, r->value_len, r->value_room))
        return false;
    v.start = r->sum_len;
    r->values[r->value_len++] = v;
    return true;
}
bool cetta_reading_add(CettaIntegers *n, CettaReading *out, const CettaLaw *law, size_t *over) {
    Reader r = {.n = n};
    if (!MORE(&r, out->laws, out->count, out->room))
        return false;
    out->laws[out->count++] = (CettaLawOver){*law, over};
    return true;
}
static CettaLawOver *add_law(Reader *r, size_t count, size_t numbers) {
    const CettaLaw law = {.numbers = room(r->n, numbers, sizeof(CettaEnd))};
    size_t *over = room(r->n, count, sizeof(*over));
    if (!law.numbers || !over || !cetta_reading_add(r->n, r->out, &law, over))
        return refuse(r, CETTA_READ_NO_MEMORY, NULL), NULL;
    return &r->out->laws[r->out->count - 1];
}
/* Equal variables are collected, and those that cancel are left out. */
static Term *collected(Reader *r, size_t start, size_t end, size_t *count) {
    size_t *seen = room(r->n, r->out->variable_count, sizeof(*seen)), len = 0;
    Term *t = room(r->n, end - start + 1, sizeof(*t));
    *count = 0;
    if (!seen || !t)
        return refuse(r, CETTA_READ_NO_MEMORY, NULL), NULL;
    if (r->out->variable_count)
        memset(seen, 0, r->out->variable_count * sizeof(*seen));
    for (size_t i = start; i < end; ++i) {
        size_t v = r->sum[i].variable;
        if (seen[v])
            t[seen[v] - 1].factor = cetta_end_add(r->n, t[seen[v] - 1].factor, r->sum[i].factor);
        else {
            t[len] = r->sum[i];
            seen[v] = ++len;
        }
    }
    for (size_t i = 0; i < len; ++i)
        if (t[i].factor)
            t[(*count)++] = t[i];
    return t;
}
/* The terms and K are in RELATION to 0. */
static bool sum_law(Reader *r, const Term *t, size_t count, CettaEnd k, CettaRelation relation) {
    CettaIntegers *n = r->n;
    CettaLawOver *l = add_law(r, count, count);
    if (!l)
        return false;
    bool exact = relation == CETTA_EQUAL || relation == CETTA_DIFFERENT;
    bool turn = relation == CETTA_FROM || relation == CETTA_ABOVE;
    CettaEnd *numbers = (CettaEnd *)l->law.numbers, divisor = 0;
    for (size_t i = 0; exact && i < count; ++i)
        divisor = cetta_end_divisor(n, divisor, t[i].factor);
    /* If this does not divide the constant, the first look decides. */
    if (!divisor || cetta_end_modulo(n, k, divisor))
        divisor = cetta_small(1);
    k = turn ? cetta_end_negated(n, k) : k;
    if (relation == CETTA_BELOW || relation == CETTA_ABOVE)
        k = cetta_end_add(n, k, cetta_small(1));
    for (size_t i = 0; i < count; ++i) {
        numbers[i] = turn ? cetta_end_negated(n, t[i].factor) : cetta_end_over(n, t[i].factor, divisor);
        l->over[i] = t[i].variable;
    }
    l->law.kind = CETTA_LAW_SUM;
    l->law.relation = exact ? relation : CETTA_UP_TO;
    l->law.operation = views_of_sum(relation, count);
    l->law.count = count;
    l->law.constant = cetta_end_over(n, k, divisor);
    return true;
}
static bool operation_law(Reader *r, CettaOperation f, Argument x, Argument y, CettaRelation relation, Argument z) {
    CettaLawOver *l = add_law(r, 3, 3);
    if (!l)
        return false;
    CettaEnd *numbers = (CettaEnd *)l->law.numbers;
    const Argument all[3] = {x, y, z};
    size_t *places = room(r->n, 3, sizeof(*places));
    if (!places)
        return refuse(r, CETTA_READ_NO_MEMORY, NULL);
    l->law.kind = CETTA_LAW_OPERATION;
    l->law.width = 3;
    l->law.places = places;
    l->law.relation = relation;
    l->law.operation = f;
    for (unsigned i = 0; i < 3; ++i) {
        size_t at = 0;
        numbers[i] = all[i].number;
        places[i] = CETTA_NO_PLACE;
        if (all[i].variable == CETTA_NO_PLACE)
            continue;
        while (at < l->law.count && l->over[at] != all[i].variable)
            ++at;
        l->over[at] = all[i].variable;
        places[i] = at;
        l->law.count += at == l->law.count;
    }
    return true;
}

static Argument number(CettaEnd a) {
    return (Argument){CETTA_NO_PLACE, a};
}
/* The value I as an argument. Unless it is a number or a variable already, a
 * new variable stands for it. */
static bool argument_of(Reader *r, size_t i, Argument *out) {
    const Value v = r->values[i];
    size_t end = i + 1 < r->value_len ? r->values[i + 1].start : r->sum_len, count;
    if (v.pending) {
        *out = (Argument){new_variable(r), 0};
        return out->variable != CETTA_NO_PLACE && operation_law(r, v.f, v.x, v.y, CETTA_EQUAL, *out);
    }
    Term *t = collected(r, v.start, end, &count);
    if (!t)
        return false;
    *out = count ? (Argument){t[0].variable, 0} : number(v.constant);
    if (!count || (count == 1 && t[0].factor == cetta_small(1) && !v.constant))
        return true;
    *out = (Argument){new_variable(r), 0};
    t[count++] = (Term){out->variable, cetta_small(-1)};
    return out->variable != CETTA_NO_PLACE && sum_law(r, t, count, v.constant, CETTA_EQUAL);
}
/* The last value is needed as a sum. */
static bool settle(Reader *r) {
    Value *v = &r->values[r->value_len - 1];
    Argument z;
    if (!v->pending)
        return true;
    if (!argument_of(r, r->value_len - 1, &z))
        return false;
    v->pending = false;
    v->constant = 0;
    return add_term(r, z.variable, cetta_small(1));
}
static void scale(Reader *r, CettaEnd by) {
    Value *v = &r->values[r->value_len - 1];
    v->constant = cetta_end_times(r->n, v->constant, by);
    for (size_t i = v->start; i < r->sum_len; ++i)
        r->sum[i].factor = cetta_end_times(r->n, r->sum[i].factor, by);
}
/* The value is a power of one variable. As a product of this variable with
 * itself its sign would be lost. */
static bool as_power(const Reader *r, size_t i, Argument *x, CettaEnd *exponent) {
    const Value *v = &r->values[i];
    size_t end = i + 1 < r->value_len ? r->values[i + 1].start : r->sum_len;
    if (v->pending) {
        *x = v->x;
        *exponent = v->y.number;
        return v->f == CETTA_POWER && v->x.variable != CETTA_NO_PLACE && v->y.variable == CETTA_NO_PLACE &&
               cetta_end_sign(v->y.number) > 0;
    }
    if (end != v->start + 1 || v->constant || r->sum[v->start].factor != cetta_small(1))
        return false;
    *x = (Argument){r->sum[v->start].variable, 0};
    *exponent = cetta_small(1);
    return true;
}
/* The arguments of an operation have been read. */
static bool operate(Reader *r, CettaOperation f, unsigned arity) {
    CettaIntegers *n = r->n;
    size_t first = r->value_len - arity;
    Argument x, y = number(0), other;
    CettaEnd a, b, z;
    if (f == CETTA_TIMES) {
        Value *l = &r->values[first], *m = &r->values[first + 1];
        if (!l->pending && l->start == m->start) {
            CettaEnd by = l->constant;
            if (!settle(r))
                return false;
            r->values[first] = r->values[first + 1];
            --r->value_len;
            scale(r, by);
            return true;
        }
        if (!m->pending && m->start == r->sum_len) {
            CettaEnd by = m->constant;
            --r->value_len;
            if (!settle(r))
                return false;
            scale(r, by);
            return true;
        }
        if (as_power(r, first, &x, &a) && as_power(r, first + 1, &other, &b) && x.variable == other.variable) {
            f = CETTA_POWER;
            y = number(cetta_end_add(n, a, b));
            goto done;
        }
    }
    if (!argument_of(r, first, &x) || (arity == 2 && !argument_of(r, first + 1, &y)))
        return false;
done:
    r->sum_len = r->values[first].start;
    r->value_len = first;
    if (x.variable == CETTA_NO_PLACE && y.variable == CETTA_NO_PLACE && value_of(n, f, x.number, y.number, &z))
        return add_value(r, (Value){.constant = z});
    return add_value(r, (Value){.pending = true, .f = f, .x = x, .y = y});
}
/* TERM with everything in it becomes the last value. */
static bool read_expression(Reader *r, Atom *term) {
    r->visit_len = 0;
    if (!MORE(r, r->visits, 0, r->visit_room))
        return false;
    r->visits[r->visit_len++] = (Visit){.term = term};
    while (r->visit_len) {
        Visit *v = &r->visits[r->visit_len - 1];
        if (!v->next) {
            Atom *a = opened(r, v->term);
            CettaEnd k;
            bool leaf = true;
            if (a && a->kind == ATOM_VAR) {
                bool bare = r->visit_len < 2 || words[v[-1].word].word != MARKED;
                if (bare && r->terms->bare && !r->terms->bare(r->terms->context, a))
                    return refuse(r, CETTA_READ_NO_MARK, a);
                if (!add_value(r, (Value){0}) || !add_term(r, variable_of(r, a), cetta_small(1)))
                    return false;
            } else if (a && cetta_end_read(a, &k)) {
                if (!add_value(r, (Value){.constant = k}))
                    return false;
            } else {
                const char *name = a && a->kind == ATOM_EXPR && a->expr.len && a->expr.elems[0]->kind == ATOM_SYMBOL
                    ? symbol_bytes(g_symbols, atom_symbol_current_id(a->expr.elems[0])) : NULL;
                unsigned w = 0, all = sizeof(words) / sizeof(*words);
                while (name && w < all && (words[w].arity + 1u != a->expr.len || strcmp(words[w].name, name)))
                    ++w;
                if (!name || w == all)
                    return refuse(r, CETTA_READ_NO_EXPRESSION, v->term);
                v->term = a;
                v->word = w;
                leaf = false;
            }
            if (leaf) {
                --r->visit_len;
                continue;
            }
        }
        unsigned word = words[v->word].word, arity = words[v->word].arity;
        if (v->next && word < MARKED && !settle(r))
            return false;
        if (v->next < arity) {
            Atom *next = v->term->expr.elems[++v->next];
            if (!MORE(r, r->visits, r->visit_len, r->visit_room))
                return false;
            r->visits[r->visit_len++] = (Visit){.term = next};
            continue;
        }
        Value *last = &r->values[r->value_len - 1];
        switch ((Word)word) {
        case MINUS:
            scale(r, cetta_small(-1));
            /* Fall through. */
        case PLUS:
            last[-1].constant = cetta_end_add(r->n, last[-1].constant, last->constant);
            --r->value_len;
            break;
        case NEGATIVE: scale(r, cetta_small(-1)); break;
        case COMPLEMENT:
            scale(r, cetta_small(-1));
            last->constant = cetta_end_add(r->n, last->constant, cetta_small(-1));
            break;
        case MARKED: {
            Atom *a = opened(r, v->term->expr.elems[1]);
            CettaEnd k;
            if (!a || (a->kind != ATOM_VAR && !cetta_end_read(a, &k)))
                return refuse(r, CETTA_READ_NO_INTEGER, v->term->expr.elems[1]);
            break;
        }
        case OPERATION:
            if (!operate(r, (CettaOperation)words[v->word].operation, arity))
                return false;
        }
        --r->visit_len;
    }
    return true;
}

/* The value I is a variable or a number as it is. */
static bool simple(const Reader *r, size_t i, Argument *out) {
    const Value *v = &r->values[i];
    size_t end = i + 1 < r->value_len ? r->values[i + 1].start : r->sum_len;
    *out = end == v->start ? number(v->constant) : (Argument){r->sum[v->start].variable, 0};
    return !v->pending && (end == v->start || (end == v->start + 1 && !v->constant &&
                                               r->sum[v->start].factor == cetta_small(1)));
}
/* The last two values are in the relation. */
static bool compare(Reader *r, CettaRelation relation) {
    Argument z;
    const Value l = r->values[0], m = r->values[1];
    if (l.pending && simple(r, 1, &z) && (relation == CETTA_EQUAL || z.variable == CETTA_NO_PLACE))
        return operation_law(r, l.f, l.x, l.y, relation, z);
    if (m.pending && simple(r, 0, &z) && (relation == CETTA_EQUAL || z.variable == CETTA_NO_PLACE))
        return operation_law(r, m.f, m.x, m.y, mirrored(relation), z);
    if (l.pending) {
        /* It stands before a variable. */
        if (!simple(r, 1, &z))
            return refuse(r, CETTA_READ_NO_MEMORY, NULL);
        r->sum_len = m.start;
        r->value_len = 1;
        if (!settle(r) || !add_value(r, (Value){.constant = m.constant}) ||
            (z.variable != CETTA_NO_PLACE && !add_term(r, z.variable, cetta_small(1))))
            return false;
    } else if (!settle(r))
        return false;
    scale(r, cetta_small(-1));
    size_t count;
    CettaEnd k = cetta_end_add(r->n, r->values[0].constant, r->values[1].constant);
    Term *t = collected(r, 0, r->sum_len, &count);
    return t && sum_law(r, t, count, k, relation);
}
/* The distance of E from 0 is not N: E is neither N nor -N. Both only wait for
 * the last unknown of E. */
static bool other_distance(Reader *r, Atom *distance, Atom *from, bool *is_one) {
    Atom *a = opened(r, distance), *b = opened(r, from);
    CettaEnd k;
    *is_one = a && a->kind == ATOM_EXPR && a->expr.len == 2 && atom_is_symbol(a->expr.elems[0], "abs") && b &&
              cetta_end_read(b, &k) && cetta_end_sign(k) >= 0;
    if (!*is_one)
        return true;
    if (!read_expression(r, a->expr.elems[1]) || !settle(r))
        return false;
    size_t count;
    Term *t = collected(r, 0, r->sum_len, &count);
    CettaEnd e = r->values[0].constant;
    return t && sum_law(r, t, count, cetta_end_add(r->n, e, cetta_end_negated(r->n, k)), CETTA_DIFFERENT) &&
           (!k || sum_law(r, t, count, cetta_end_add(r->n, e, k), CETTA_DIFFERENT));
}
static bool read_relation(Reader *r, CettaRelation relation, Atom *left, Atom *right) {
    bool done = false;
    if (relation == CETTA_DIFFERENT &&
        (!other_distance(r, left, right, &done) || (!done && !other_distance(r, right, left, &done))))
        return false;
    if (done)
        return true;
    if (!read_expression(r, left))
        return false;
    /* An operation compared with a variable or a number needs no other variable. */
    const Atom *other = opened(r, right);
    if (other && other->kind == ATOM_EXPR && !settle(r))
        return false;
    return read_expression(r, right) && compare(r, relation);
}
CettaReadSays cetta_law_read(CettaIntegers *n, const CettaLawTerms *terms, CettaRelation relation, Atom *left,
                             Atom *right, CettaReading *out, Atom **culprit) {
    *out = (CettaReading){0};
    Reader r = {.n = n, .terms = terms, .out = out};
    cetta_var_index_init(&r.index);
    bool ok = read_relation(&r, relation, left, right);
    cetta_var_index_free(&r.index);
    *culprit = r.culprit;
    return n->failed || (!ok && r.says == CETTA_READ) ? CETTA_READ_NO_MEMORY : r.says;
}

/* ---- Writing ---- */

typedef struct {
    CettaIntegers *n;
    const CettaLawTerms *terms;
} Writer;
static Atom *compound(const Writer *w, const char *name, Atom *a, Atom *b) {
    return a ? w->terms->compound(w->terms->context, name, (Atom *[]){a, b}, b ? 2 : 1) : NULL;
}
static Atom *both(const Writer *w, const char *name, Atom *a, Atom *b) {
    return a && b ? compound(w, name, a, b) : NULL;
}
static Atom *marked(const Writer *w, Atom *variable) {
    return w->terms->marked && variable ? compound(w, "#", variable, NULL) : variable;
}
/* One side of a sum: NULL as long as nothing is in it. */
typedef struct {
    Atom *all;
    bool bare; /* a single variable or number */
} Side;
static bool put(const Writer *w, Side *side, CettaEnd factor, Atom *variable) {
    Atom *term = marked(w, variable);
    bool bare = factor == cetta_small(1);
    if (!bare)
        term = both(w, "*", cetta_end_atom(w->n, factor), term);
    side->bare = !side->all && bare;
    side->all = side->all ? both(w, "+", side->all, term) : term;
    return side->all;
}
/* K is added to the side where it is positive, or is a side by itself. */
static bool put_constant(const Writer *w, Side *left, Side *right, CettaEnd k) {
    int sign = cetta_end_sign(k);
    if (left->all && right->all && !sign)
        return true;
    Side *side = !left->all ? left : !right->all || sign < 0 ? right : left;
    Atom *number = cetta_end_atom(w->n, side == right ? cetta_end_negated(w->n, k) : k);
    side->bare = !side->all;
    side->all = side->all ? both(w, "+", side->all, number) : number;
    return side->all;
}
static Atom *write_sum(const Writer *w, const CettaLaw *law, const CettaIntegerSet *const *known, Atom *const *names) {
    CettaIntegers *n = w->n;
    CettaEnd k = law->constant, divisor = 0;
    for (size_t i = 0; i < law->count; ++i)
        if (cetta_set_is_single(known[i]))
            k = cetta_end_add(n, k, cetta_end_times(n, law->numbers[i], cetta_set_low(known[i])));
        else
            divisor = cetta_end_divisor(n, divisor, law->numbers[i]);
    if (law->relation == CETTA_UP_TO || !divisor || cetta_end_modulo(n, k, divisor))
        divisor = cetta_small(1);
    k = cetta_end_over(n, k, divisor);
    Side left = {0}, right = {0};
    for (size_t i = 0; i < law->count; ++i) {
        if (cetta_set_is_single(known[i]))
            continue;
        CettaEnd f = cetta_end_over(n, law->numbers[i], divisor);
        bool positive = cetta_end_sign(f) > 0;
        if (!put(w, positive ? &left : &right, positive ? f : cetta_end_negated(n, f), names[i]))
            return NULL;
    }
    bool variables = left.all && left.bare && right.all && right.bare;
    if (law->relation == CETTA_UP_TO && variables)
        return !k ? both(w, "#>=", right.all, left.all)
                  : both(w, "#=<", left.all, both(w, "+", right.all, cetta_end_atom(n, cetta_end_negated(n, k))));
    if (!put_constant(w, &left, &right, k))
        return NULL;
    if (law->relation == CETTA_EQUAL && left.bare && !right.bare)
        return both(w, "#=", right.all, left.all);
    return both(w, relation_names[law->relation], left.all, right.all);
}
/* An argument that is known is written as its number. */
static Atom *argument(const Writer *w, const CettaLaw *law, size_t i, const CettaIntegerSet *const *known, Atom *const *names) {
    size_t place = law->places[i];
    return place == CETTA_NO_PLACE            ? cetta_end_atom(w->n, law->numbers[i])
         : cetta_set_is_single(known[place]) ? cetta_end_atom(w->n, cetta_set_low(known[place])) : names[place];
}
static Atom *list_of(const Writer *w, Atom *const *items, size_t count) {
    return items ? w->terms->list(w->terms->context, items, count) : NULL;
}
static Atom *list_of_arguments(const Writer *w, const CettaLaw *law, const CettaIntegerSet *const *known, Atom *const *names) {
    Atom **arguments = room(w->n, law->width, sizeof(*arguments));
    bool ok = arguments;
    for (size_t i = 0; i < law->width && ok; ++i)
        ok = (arguments[i] = argument(w, law, i, known, names));
    return ok ? list_of(w, arguments, law->width) : NULL;
}
static Atom *write_distinct(const Writer *w, const CettaLaw *law, Atom *arguments) {
    return arguments ? compound(w, law->operation == CETTA_TOGETHER ? "all_distinct" : "all_different", arguments, NULL) : NULL;
}
static Atom *write_table(const Writer *w, const CettaLaw *law, Atom *arguments) {
    Atom **rows = room(w->n, law->rows, sizeof(*rows)), **row = room(w->n, law->width, sizeof(*row));
    bool ok = rows && row && arguments;
    for (size_t r = 0; r < law->rows && ok; ++r) {
        for (size_t j = 0; j < law->width && ok; ++j)
            ok = (row[j] = cetta_end_atom(w->n, law->numbers[(r + 1) * law->width + j]));
        ok = ok && (rows[r] = list_of(w, row, law->width));
    }
    return ok ? both(w, "tuples_in", list_of(w, &arguments, 1), list_of(w, rows, law->rows)) : NULL;
}
static Atom *write_operation(const Writer *w, const CettaLaw *law, const CettaIntegerSet *const *known, Atom *const *names) {
    Atom *arguments[3];
    for (unsigned i = 0; i < 3; ++i) {
        arguments[i] = argument(w, law, i, known, names);
        if (arguments[i] && arguments[i]->kind == ATOM_VAR)
            arguments[i] = marked(w, arguments[i]);
    }
    bool unary;
    const char *name = operation_name(law->operation, &unary);
    Atom *all = unary ? arguments[0] ? compound(w, name, arguments[0], NULL) : NULL : both(w, name, arguments[0], arguments[1]);
    return both(w, relation_names[law->relation], all, arguments[2]);
}
Atom *cetta_law_write(CettaIntegers *n, const CettaLawTerms *terms, const CettaLaw *law,
                      const CettaIntegerSet *const *known, Atom *const *names) {
    const Writer w = {n, terms};
    switch ((CettaLawKind)law->kind) {
    case CETTA_LAW_SUM: return write_sum(&w, law, known, names);
    case CETTA_LAW_OPERATION: return write_operation(&w, law, known, names);
    case CETTA_LAW_DISTINCT: return write_distinct(&w, law, list_of_arguments(&w, law, known, names));
    case CETTA_LAW_TABLE: return write_table(&w, law, list_of_arguments(&w, law, known, names));
    default: return cetta_formula_write(n, terms, law, known, names);
    }
}

/* ---- Sets as ranges ---- */

Atom *cetta_set_write(CettaIntegers *n, const CettaLawTerms *terms, const CettaIntegerSet *set) {
    const Writer w = {n, terms};
    if (cetta_set_is_empty(set))
        return both(&w, "..", cetta_end_atom(n, cetta_small(1)), cetta_end_atom(n, 0));
    Atom *all = NULL;
    for (size_t i = 0; i < set->count; ++i) {
        CettaInterval p = set->at[i];
        Atom *part = !cetta_end_compare(p.low, p.high) ? cetta_end_atom(n, p.low)
                     : both(&w, "..", cetta_end_atom(n, p.low), cetta_end_atom(n, p.high));
        all = i ? both(&w, "\\/", all, part) : part;
        if (!all)
            return NULL;
    }
    return all;
}
static bool read_end(Atom *a, CettaEnd *end, bool low) {
    if (!a || !atom_is_symbol(a, low ? "inf" : "sup"))
        return a && cetta_end_read(a, end);
    *end = low ? CETTA_INF : CETTA_SUP;
    return true;
}
/* A..B, a number, {A, B, ...}, a union with \/ or all others with \ . */
CettaReadSays cetta_set_read(CettaIntegers *n, const CettaLawTerms *terms, Atom *range, const CettaIntegerSet **out,
                             Atom **culprit) {
    CettaReading none = {0};
    Reader r = {.n = n, .terms = terms, .out = &none};
    const CettaIntegerSet **sets = NULL;
    size_t len = 0, now = 0;
    *culprit = range;
    if (!MORE(&r, r.visits, 0, r.visit_room))
        return CETTA_READ_NO_MEMORY;
    r.visits[r.visit_len++] = (Visit){.term = range};
    while (r.visit_len) {
        Visit *v = &r.visits[r.visit_len - 1];
        Atom *a = v->next ? v->term : opened(&r, v->term);
        CettaEnd low, high;
        bool one = a && cetta_end_read(a, &low), compound = a && !one && a->kind == ATOM_EXPR;
        bool pair = compound && a->expr.len == 3, single = compound && a->expr.len == 2;
        const bool listed = v->word; /* between braces there are only integers */
        bool interval = pair && !listed && atom_is_symbol(a->expr.elems[0], "..");
        if (one || interval) {
            high = one ? low : 0;
            if (interval && (!read_end(opened(&r, a->expr.elems[1]), &low, true) ||
                             !read_end(opened(&r, a->expr.elems[2]), &high, false)))
                return CETTA_READ_NO_EXPRESSION;
            if (!MORE(&r, sets, len, now))
                return CETTA_READ_NO_MEMORY;
            sets[len++] = cetta_set_interval(n, low, high);
            --r.visit_len;
            continue;
        }
        bool many = pair && atom_is_symbol(a->expr.elems[0], listed ? "," : "\\/");
        bool others = single && !listed && atom_is_symbol(a->expr.elems[0], "\\");
        bool braces = single && !listed && atom_is_symbol(a->expr.elems[0], "{}");
        if (!many && !others && !braces)
            return CETTA_READ_NO_EXPRESSION;
        v->term = a;
        if (v->next + 1u < a->expr.len) {
            Atom *next = a->expr.elems[++v->next];
            if (!MORE(&r, r.visits, r.visit_len, r.visit_room))
                return CETTA_READ_NO_MEMORY;
            r.visits[r.visit_len++] = (Visit){.term = next, .word = listed || braces};
            continue;
        }
        if (many) {
            --len;
            sets[len - 1] = cetta_set_join(n, sets[len - 1], sets[len]);
        } else if (others)
            sets[len - 1] = cetta_set_rest(n, sets[len - 1]);
        --r.visit_len;
    }
    *out = sets[0];
    return n->failed ? CETTA_READ_NO_MEMORY : CETTA_READ;
}
