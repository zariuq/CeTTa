#include "integer_set.h"

#include <stdlib.h>

/* The empty set and the set of all integers. */
static const struct {
    size_t count;
    CettaInterval at[1];
} none = {0, {{0, 0}}}, all = {1, {{CETTA_INF, CETTA_SUP}}};
const CettaIntegerSet *const cetta_no_integer = (const CettaIntegerSet *)&none;
const CettaIntegerSet *const cetta_all_integers = (const CettaIntegerSet *)&all;

/* ---- Numbers ---- */

static CettaEnd large(CettaIntegers *n, Atom *a) {
    if (a)
        return (CettaEnd)(uintptr_t)a + 1;
    n->failed = true;
    return 0;
}
/* Twice VALUE, if that is a word and no open end. */
static bool small(int64_t value, CettaEnd *a) {
    return !__builtin_mul_overflow(value, 2, a) && !cetta_end_is_open(*a);
}
CettaEnd cetta_end_from(CettaIntegers *n, int64_t value) {
    CettaEnd a;
    return small(value, &a) ? a : large(n, atom_int(n->arena, value));
}
CettaEnd cetta_end_from_big(CettaIntegers *n, const CettaBigInteger *x) {
    int64_t value;
    return cetta_big_fits_i64(x, &value) ? cetta_end_from(n, value)
                                         : large(n, cetta_big_atom(n->arena, x));
}
bool cetta_end_to_big(CettaBigInteger *x, CettaEnd a) {
    return a & 1 ? cetta_big_set_atom(x, cetta_end_large(a)) : cetta_big_set_i64(x, a / 2);
}
bool cetta_end_read(Atom *atom, CettaEnd *a) {
    if (!atom || atom->kind != ATOM_GROUNDED ||
        (atom->ground.gkind != GV_INT && atom->ground.gkind != GV_BIGINT))
        return false;
    if (atom->ground.gkind == GV_BIGINT || !small(atom->ground.ival, a))
        *a = (CettaEnd)(uintptr_t)atom + 1;
    return true;
}
Atom *cetta_end_atom(CettaIntegers *n, CettaEnd a) {
    Atom *atom = a == CETTA_INF ? atom_symbol(n->arena, "inf")
               : a == CETTA_SUP ? atom_symbol(n->arena, "sup")
               : a & 1          ? atom_deep_copy(n->arena, cetta_end_large(a))
                                : atom_int(n->arena, a / 2);
    n->failed |= !atom;
    return atom;
}

typedef enum { COMPARE, ADD, TIMES, OVER, MODULO, DIVISOR } Operation;
/* The way behind the small numbers. COMPARE gives -1, 0 or 1. */
static CettaEnd exactly(CettaIntegers *n, Operation what, CettaEnd a, CettaEnd b) {
    CettaBigInteger x, y;
    CettaEnd out = 0;
    cetta_big_init(&x);
    cetta_big_init(&y);
    bool ok = cetta_end_to_big(&x, a) && cetta_end_to_big(&y, b);
    switch (what) {
    case COMPARE: out = ok ? cetta_big_cmp(&x, &y) : 0; break;
    case ADD: ok = ok && cetta_big_operation(CETTA_EXACT_INTEGER_V1_ADD, &x, &x, &y); break;
    case TIMES: ok = ok && cetta_big_operation(CETTA_EXACT_INTEGER_V1_MUL, &x, &x, &y); break;
    case OVER: ok = ok && cetta_big_operation(CETTA_EXACT_INTEGER_V1_FQUOT, &x, &x, &y); break;
    case MODULO: ok = ok && cetta_big_operation(CETTA_EXACT_INTEGER_V1_FREM, &x, &x, &y); break;
    case DIVISOR: ok = ok && cetta_big_gcd(&x, &x, &y); break;
    }
    if (ok && what != COMPARE)
        out = cetta_end_from_big(n, &x);
    cetta_big_free(&x);
    cetta_big_free(&y);
    if (!ok && n)
        n->failed = true;
    return out;
}
int cetta_end_compare_large(CettaEnd a, CettaEnd b) {
    if (cetta_end_is_open(a) || cetta_end_is_open(b))
        return a == b ? 0 : a == CETTA_INF || b == CETTA_SUP ? -1 : 1;
    return (int)exactly(NULL, COMPARE, a, b);
}

CettaEnd cetta_end_add(CettaIntegers *n, CettaEnd a, CettaEnd b) {
    CettaEnd out;
    if (cetta_end_is_open(a))
        return a;
    if (cetta_end_is_open(b))
        return b;
    if (!((a | b) & 1) && !__builtin_add_overflow(a, b, &out) && !cetta_end_is_open(out))
        return out;
    return exactly(n, ADD, a, b);
}
CettaEnd cetta_end_times(CettaIntegers *n, CettaEnd a, CettaEnd b) {
    CettaEnd out;
    if (!a || !b)
        return 0;
    if (cetta_end_is_open(a) || cetta_end_is_open(b))
        return cetta_end_sign(a) == cetta_end_sign(b) ? CETTA_SUP : CETTA_INF;
    if (!((a | b) & 1) && !__builtin_mul_overflow(a / 2, b, &out) && !cetta_end_is_open(out))
        return out;
    return exactly(n, TIMES, a, b);
}
CettaEnd cetta_end_negated(CettaIntegers *n, CettaEnd a) {
    return a == CETTA_INF ? CETTA_SUP : a == CETTA_SUP ? CETTA_INF
         : a & 1          ? exactly(n, TIMES, a, cetta_small(-1)) : cetta_end_from(n, -(a / 2));
}
CettaEnd cetta_end_over(CettaIntegers *n, CettaEnd a, CettaEnd b) {
    if (cetta_end_is_open(a))
        return cetta_end_sign(b) > 0 ? a : cetta_end_negated(n, a);
    if ((a | b) & 1)
        return exactly(n, OVER, a, b);
    int64_t quotient = a / b;
    return cetta_end_from(n, quotient - (a % b && (a < 0) != (b < 0)));
}
CettaEnd cetta_end_over_up(CettaIntegers *n, CettaEnd a, CettaEnd b) {
    return cetta_end_negated(n, cetta_end_over(n, cetta_end_negated(n, a), b));
}
CettaEnd cetta_end_modulo(CettaIntegers *n, CettaEnd a, CettaEnd b) {
    if ((a | b) & 1)
        return exactly(n, MODULO, a, b);
    CettaEnd rest = a % b;
    return rest && (rest < 0) != (b < 0) ? rest + b : rest;
}
CettaEnd cetta_end_divisor(CettaIntegers *n, CettaEnd a, CettaEnd b) {
    if ((a | b) & 1)
        return exactly(n, DIVISOR, a, b);
    while (b) {
        CettaEnd rest = a % b;
        a = b;
        b = rest;
    }
    return a < 0 ? cetta_end_negated(n, a) : a;
}

/* ---- Sets ---- */

static CettaIntegerSet *room(CettaIntegers *n, size_t count) {
    CettaIntegerSet *s = count <= (SIZE_MAX - sizeof(*s)) / sizeof(s->at[0])
        ? arena_alloc(n->arena, sizeof(*s) + count * sizeof(s->at[0])) : NULL;
    if (s)
        s->count = 0;
    n->failed |= !s;
    return s;
}
/* No integer is an open end. */
static bool is_void(CettaEnd low, CettaEnd high) {
    return cetta_end_less(high, low) || low == CETTA_SUP || high == CETTA_INF;
}
const CettaIntegerSet *cetta_set_interval(CettaIntegers *n, CettaEnd low, CettaEnd high) {
    if (is_void(low, high))
        return cetta_no_integer;
    if (low == CETTA_INF && high == CETTA_SUP)
        return cetta_all_integers;
    CettaIntegerSet *s = room(n, 1);
    if (!s)
        return cetta_no_integer;
    s->at[s->count++] = (CettaInterval){low, high};
    return s;
}
bool cetta_set_equal(const CettaIntegerSet *a, const CettaIntegerSet *b) {
    if (a == b)
        return true;
    if (a->count != b->count)
        return false;
    for (size_t i = 0; i < a->count; ++i)
        if (cetta_end_compare(a->at[i].low, b->at[i].low) ||
            cetta_end_compare(a->at[i].high, b->at[i].high))
            return false;
    return true;
}
const CettaIntegerSet *cetta_set_copy(CettaIntegers *n, const CettaIntegerSet *s) {
    if (!s->count || s == cetta_all_integers)
        return s;
    CettaIntegerSet *out = room(n, s->count);
    if (!out)
        return cetta_no_integer;
    for (; out->count < s->count; ++out->count) {
        CettaInterval part = s->at[out->count];
        if (part.low & 1)
            part.low = large(n, atom_deep_copy(n->arena, cetta_end_large(part.low)));
        if (part.high & 1)
            part.high = large(n, atom_deep_copy(n->arena, cetta_end_large(part.high)));
        out->at[out->count] = part;
    }
    return out;
}

static int by_low(const void *left, const void *right) {
    return cetta_end_compare(((const CettaInterval *)left)->low, ((const CettaInterval *)right)->low);
}
/* Sorted intervals can overlap or touch. */
static const CettaIntegerSet *joined(CettaIntegers *n, const CettaInterval *v, size_t count) {
    CettaIntegerSet *s = room(n, count);
    if (!s)
        return cetta_no_integer;
    for (size_t i = 0; i < count; ++i) {
        CettaInterval *last = s->count ? &s->at[s->count - 1] : NULL;
        if (last && !cetta_end_less(cetta_end_add(n, last->high, cetta_small(1)), v[i].low))
            last->high = cetta_end_greatest(last->high, v[i].high);
        else
            s->at[s->count++] = v[i];
    }
    return s->count == 1 && s->at[0].low == CETTA_INF && s->at[0].high == CETTA_SUP
        ? cetta_all_integers : s;
}
const CettaIntegerSet *cetta_set_of(CettaIntegers *n, CettaInterval *v, size_t count) {
    size_t kept = 0;
    bool sorted = true;
    for (size_t i = 0; i < count; ++i)
        if (!is_void(v[i].low, v[i].high)) {
            sorted = sorted && (!kept || !cetta_end_less(v[i].low, v[kept - 1].low));
            v[kept++] = v[i];
        }
    if (!sorted)
        qsort(v, kept, sizeof(*v), by_low);
    return kept ? joined(n, v, kept) : cetta_no_integer;
}

/* The first interval that does not end below A, or COUNT. */
static size_t place(const CettaIntegerSet *s, CettaEnd a) {
    size_t low = 0, high = s->count;
    while (low < high) {
        size_t middle = low + (high - low) / 2;
        if (cetta_end_less(s->at[middle].high, a))
            low = middle + 1;
        else
            high = middle;
    }
    return low;
}
bool cetta_set_has(const CettaIntegerSet *s, CettaEnd a) {
    size_t i = place(s, a);
    return i < s->count && !cetta_end_less(a, s->at[i].low);
}
bool cetta_set_meets(const CettaIntegerSet *s, CettaInterval p) {
    size_t i = place(s, p.low);
    return i < s->count && !cetta_end_less(p.high, s->at[i].low);
}
CettaEnd cetta_set_size(CettaIntegers *n, const CettaIntegerSet *s) {
    CettaEnd size = 0;
    for (size_t i = 0; i < s->count; ++i) {
        if (cetta_end_is_open(s->at[i].low) || cetta_end_is_open(s->at[i].high))
            return CETTA_SUP;
        CettaEnd span = cetta_end_add(n, s->at[i].high, cetta_end_negated(n, s->at[i].low));
        size = cetta_end_add(n, size, cetta_end_add(n, span, cetta_small(1)));
    }
    return size;
}
CettaEnd cetta_set_above(CettaIntegers *n, const CettaIntegerSet *s, CettaEnd a) {
    if (a == CETTA_INF)
        return s->count && s->at[0].low != CETTA_INF ? s->at[0].low : CETTA_SUP;
    a = cetta_end_add(n, a, cetta_small(1));
    size_t i = place(s, a);
    return i < s->count ? cetta_end_greatest(a, s->at[i].low) : CETTA_SUP;
}

const CettaIntegerSet *cetta_set_meet(CettaIntegers *n, const CettaIntegerSet *a,
                                      const CettaIntegerSet *b) {
    if (a == b || b == cetta_all_integers || !a->count)
        return a;
    if (a == cetta_all_integers || !b->count)
        return b;
    /* An interval that has all of the other set is the most frequent case. */
    if (b->count == 1 && !cetta_end_less(cetta_set_low(a), cetta_set_low(b)) &&
        !cetta_end_less(cetta_set_high(b), cetta_set_high(a)))
        return a;
    CettaIntegerSet *s = room(n, a->count + b->count);
    if (!s)
        return cetta_no_integer;
    for (size_t i = place(a, cetta_set_low(b)), j = 0; i < a->count && j < b->count;) {
        CettaEnd low = cetta_end_greatest(a->at[i].low, b->at[j].low);
        CettaEnd high = cetta_end_least(a->at[i].high, b->at[j].high);
        if (!cetta_end_less(high, low))
            s->at[s->count++] = (CettaInterval){low, high};
        if (cetta_end_less(a->at[i].high, b->at[j].high))
            ++i;
        else
            ++j;
    }
    return !s->count ? cetta_no_integer : cetta_set_equal(s, a) ? a : cetta_set_equal(s, b) ? b : s;
}
const CettaIntegerSet *cetta_set_join(CettaIntegers *n, const CettaIntegerSet *a,
                                      const CettaIntegerSet *b) {
    if (a == b || !b->count || a == cetta_all_integers)
        return a;
    if (!a->count || b == cetta_all_integers)
        return b;
    CettaIntegerSet *both = room(n, a->count + b->count);
    if (!both)
        return cetta_no_integer;
    for (size_t i = 0, j = 0; i < a->count || j < b->count;)
        both->at[both->count++] =
            j == b->count || (i < a->count && cetta_end_less(a->at[i].low, b->at[j].low)) ? a->at[i++]
                                                                                       : b->at[j++];
    const CettaIntegerSet *s = joined(n, both->at, both->count);
    return cetta_set_equal(s, a) ? a : cetta_set_equal(s, b) ? b : s;
}
const CettaIntegerSet *cetta_set_rest(CettaIntegers *n, const CettaIntegerSet *a) {
    CettaIntegerSet *s = a->count ? room(n, a->count + 1) : NULL;
    if (!s)
        return n->failed ? cetta_no_integer : cetta_all_integers;
    CettaEnd low = CETTA_INF;
    for (size_t i = 0; i <= a->count && low != CETTA_SUP; ++i) {
        bool last = i == a->count;
        if (last || a->at[i].low != CETTA_INF)
            s->at[s->count++] = (CettaInterval){
                low, last ? CETTA_SUP : cetta_end_add(n, a->at[i].low, cetta_small(-1))};
        if (!last)
            low = cetta_end_add(n, a->at[i].high, cetta_small(1));
    }
    return s->count ? s : cetta_no_integer;
}
const CettaIntegerSet *cetta_set_without(CettaIntegers *n, const CettaIntegerSet *a, CettaEnd value) {
    size_t at = place(a, value);
    if (at == a->count || cetta_end_less(value, a->at[at].low))
        return a;
    CettaIntegerSet *s = room(n, a->count + 1);
    if (!s)
        return cetta_no_integer;
    for (size_t i = 0; i < a->count; ++i) {
        CettaInterval part = a->at[i];
        if (i != at) {
            s->at[s->count++] = part;
            continue;
        }
        if (cetta_end_less(part.low, value))
            s->at[s->count++] = (CettaInterval){part.low, cetta_end_add(n, value, cetta_small(-1))};
        if (cetta_end_less(value, part.high))
            s->at[s->count++] = (CettaInterval){cetta_end_add(n, value, cetta_small(1)), part.high};
    }
    return s->count ? s : cetta_no_integer;
}

/* The intervals of A with their ends moved by F, which can turn them round. */
static const CettaIntegerSet *moved(CettaIntegers *n, const CettaIntegerSet *a, CettaEnd factor,
                                    CettaEnd shift, bool back) {
    if (a == cetta_all_integers || !a->count)
        return a;
    CettaIntegerSet *s = room(n, a->count);
    if (!s)
        return cetta_no_integer;
    bool turned = cetta_end_sign(factor) < 0;
    CettaEnd less = back ? cetta_end_negated(n, shift) : shift;
    for (size_t i = 0; i < a->count; ++i) {
        const CettaInterval part = a->at[turned ? a->count - 1 - i : i];
        CettaEnd low = turned ? part.high : part.low, high = turned ? part.low : part.high;
        if (back) {
            low = cetta_end_over_up(n, cetta_end_add(n, low, less), factor);
            high = cetta_end_over(n, cetta_end_add(n, high, less), factor);
        } else {
            low = cetta_end_add(n, cetta_end_times(n, low, factor), less);
            high = cetta_end_add(n, cetta_end_times(n, high, factor), less);
        }
        s->at[i] = (CettaInterval){low, high};
    }
    return cetta_set_of(n, s->at, a->count);
}
const CettaIntegerSet *cetta_set_image(CettaIntegers *n, const CettaIntegerSet *a, CettaEnd factor,
                                       CettaEnd shift) {
    return factor == cetta_small(1) && !shift ? a : moved(n, a, factor, shift, false);
}
const CettaIntegerSet *cetta_set_preimage(CettaIntegers *n, const CettaIntegerSet *a, CettaEnd factor,
                                          CettaEnd shift) {
    return factor == cetta_small(1) && !shift ? a : moved(n, a, factor, shift, true);
}
