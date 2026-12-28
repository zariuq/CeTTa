#include "decimal_integer.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define DECINT_BASE 1000000000u
#define DECINT_DIGITS 9

/* ── magnitudes: limb arrays, least significant first ───────────────────── */

typedef struct {
    uint32_t *limb;
    size_t len;
} DecMag;

static size_t decmag_trim(const uint32_t *limb, size_t len) {
    while (len > 0u && limb[len - 1u] == 0u)
        len--;
    return len;
}

static int decmag_cmp(const uint32_t *a, size_t an, const uint32_t *b, size_t bn) {
    if (an != bn)
        return an < bn ? -1 : 1;
    for (size_t k = an; k-- > 0u;)
        if (a[k] != b[k])
            return a[k] < b[k] ? -1 : 1;
    return 0;
}

/* out = a + b; out holds max(an, bn) + 1 limbs. */
static size_t decmag_add(uint32_t *out, const uint32_t *a, size_t an,
                         const uint32_t *b, size_t bn) {
    size_t n = an > bn ? an : bn;
    uint32_t carry = 0u;
    for (size_t k = 0; k < n; k++) {
        uint32_t v = (k < an ? a[k] : 0u) + (k < bn ? b[k] : 0u) + carry;
        carry = v >= DECINT_BASE;
        out[k] = carry ? v - DECINT_BASE : v;
    }
    out[n] = carry;
    return decmag_trim(out, n + 1u);
}

/* out = a - b, |a| >= |b|; out holds an limbs. */
static size_t decmag_sub(uint32_t *out, const uint32_t *a, size_t an,
                         const uint32_t *b, size_t bn) {
    int64_t borrow = 0;
    for (size_t k = 0; k < an; k++) {
        int64_t v = (int64_t)a[k] - (k < bn ? (int64_t)b[k] : 0) - borrow;
        borrow = v < 0;
        out[k] = (uint32_t)(borrow ? v + DECINT_BASE : v);
    }
    return decmag_trim(out, an);
}

/* out = a * b; out holds an + bn limbs, zeroed here. */
static size_t decmag_mul(uint32_t *out, const uint32_t *a, size_t an,
                         const uint32_t *b, size_t bn) {
    memset(out, 0, (an + bn) * sizeof(*out));
    for (size_t i = 0; i < an; i++) {
        uint64_t carry = 0u;
        for (size_t j = 0; j < bn; j++) {
            uint64_t t = (uint64_t)out[i + j] + (uint64_t)a[i] * b[j] + carry;
            out[i + j] = (uint32_t)(t % DECINT_BASE);
            carry = t / DECINT_BASE;
        }
        size_t k = i + bn;
        while (carry != 0u) {
            uint64_t t = (uint64_t)out[k] + carry;
            out[k] = (uint32_t)(t % DECINT_BASE);
            carry = t / DECINT_BASE;
            k++;
        }
    }
    return decmag_trim(out, an + bn);
}

/* a = a * m + add, in place; a holds len + 1 limbs. */
static size_t decmag_mul_small_add(uint32_t *a, size_t len, uint32_t m, uint32_t add) {
    uint64_t carry = add;
    for (size_t k = 0; k < len; k++) {
        uint64_t t = (uint64_t)a[k] * m + carry;
        a[k] = (uint32_t)(t % DECINT_BASE);
        carry = t / DECINT_BASE;
    }
    a[len] = (uint32_t)carry;
    return decmag_trim(a, len + 1u);
}

/* q = a / d, the remainder returned; q may be a. */
static uint32_t decmag_divmod_small(uint32_t *q, size_t *qn, const uint32_t *a,
                                    size_t an, uint32_t d) {
    uint64_t rem = 0u;
    for (size_t k = an; k-- > 0u;) {
        uint64_t cur = rem * DECINT_BASE + a[k];
        q[k] = (uint32_t)(cur / d);
        rem = cur % d;
    }
    *qn = decmag_trim(q, an);
    return (uint32_t)rem;
}

/* q = a / b, r = a % b on magnitudes, bn >= 1: schoolbook long division,
 * each quotient limb estimated from the leading limbs and then corrected.
 * q holds an limbs, r holds bn + 1. */
static bool decmag_divmod(uint32_t *q, size_t *qn, uint32_t *r, size_t *rn,
                          const uint32_t *a, size_t an, const uint32_t *b, size_t bn) {
    if (bn == 1u) {
        uint32_t rem = decmag_divmod_small(q, qn, a, an, b[0]);
        r[0] = rem;
        *rn = rem ? 1u : 0u;
        return true;
    }
    uint32_t *t = malloc((bn + 2u) * sizeof(*t));
    if (!t)
        return false;
    size_t len = 0u; /* the running remainder in r */
    memset(q, 0, an * sizeof(*q));
    for (size_t k = an; k-- > 0u;) {
        /* r = r * base + a[k] */
        len = decmag_mul_small_add(r, len, DECINT_BASE, a[k]);
        if (decmag_cmp(r, len, b, bn) < 0)
            continue;
        /* Estimate from three leading limbs of r over two of b. */
        unsigned __int128 top = 0u;
        size_t shift = len - bn; /* 0 or 1 */
        for (size_t i = 0; i < 3u; i++) {
            size_t at = len >= 1u + i ? len - 1u - i : SIZE_MAX;
            top = top * DECINT_BASE + (at != SIZE_MAX ? r[at] : 0u);
        }
        unsigned __int128 lead = (unsigned __int128)b[bn - 1u] * DECINT_BASE + b[bn - 2u];
        if (shift == 0u)
            top /= DECINT_BASE;
        uint64_t qhat = (uint64_t)(top / lead);
        if (qhat >= DECINT_BASE)
            qhat = DECINT_BASE - 1u;
        /* t = b * qhat; lower qhat until t <= r. */
        for (;;) {
            memcpy(t, b, bn * sizeof(*t));
            size_t tn = decmag_mul_small_add(t, bn, (uint32_t)qhat, 0u);
            if (decmag_cmp(t, tn, r, len) <= 0) {
                len = decmag_sub(r, r, len, t, tn);
                break;
            }
            qhat--;
        }
        /* Raise it while the remainder still holds b. */
        while (decmag_cmp(r, len, b, bn) >= 0) {
            len = decmag_sub(r, r, len, b, bn);
            qhat++;
        }
        q[k] = (uint32_t)qhat;
    }
    free(t);
    *qn = decmag_trim(q, an);
    *rn = len;
    return true;
}

/* ── values ──────────────────────────────────────────────────────────────── */

void cetta_decint_init(CettaDecInt *x) {
    x->limb = NULL;
    x->len = 0u;
    x->neg = false;
}

void cetta_decint_free(CettaDecInt *x) {
    free(x->limb);
    cetta_decint_init(x);
}

/* Give x the limbs (taking them) and a sign. */
static void decint_take(CettaDecInt *x, uint32_t *limb, size_t len, bool neg) {
    free(x->limb);
    x->limb = limb;
    x->len = len;
    x->neg = len != 0u && neg;
}

bool cetta_decint_set_i64(CettaDecInt *x, int64_t v) {
    uint64_t m = v < 0 ? (uint64_t)0 - (uint64_t)v : (uint64_t)v;
    uint32_t *limb = malloc(3u * sizeof(*limb));
    if (!limb)
        return false;
    size_t n = 0u;
    while (m != 0u) {
        limb[n++] = (uint32_t)(m % DECINT_BASE);
        m /= DECINT_BASE;
    }
    decint_take(x, limb, n, v < 0);
    return true;
}

bool cetta_decint_set(CettaDecInt *x, const CettaDecInt *v) {
    if (x == v)
        return true;
    uint32_t *limb = malloc((v->len ? v->len : 1u) * sizeof(*limb));
    if (!limb)
        return false;
    if (v->len)
        memcpy(limb, v->limb, v->len * sizeof(*limb));
    decint_take(x, limb, v->len, v->neg);
    return true;
}

bool cetta_decint_set_text(CettaDecInt *x, const char *text) {
    if (!text)
        return false;
    bool neg = false;
    if (*text == '-' || *text == '+')
        neg = *text++ == '-';
    size_t digits = strlen(text);
    if (digits == 0u)
        return false;
    for (size_t k = 0; k < digits; k++)
        if (text[k] < '0' || text[k] > '9')
            return false;
    size_t n = (digits + DECINT_DIGITS - 1u) / DECINT_DIGITS;
    uint32_t *limb = malloc(n * sizeof(*limb));
    if (!limb)
        return false;
    for (size_t k = 0; k < n; k++) {
        /* limb k holds the digits [end - 9, end) counted from the right */
        size_t end = digits - k * DECINT_DIGITS;
        size_t begin = end >= DECINT_DIGITS ? end - DECINT_DIGITS : 0u;
        uint32_t v = 0u;
        for (size_t d = begin; d < end; d++)
            v = v * 10u + (uint32_t)(text[d] - '0');
        limb[k] = v;
    }
    decint_take(x, limb, decmag_trim(limb, n), neg);
    return true;
}

char *cetta_decint_text(const CettaDecInt *x) {
    size_t cap = x->len * DECINT_DIGITS + 3u;
    char *text = malloc(cap);
    if (!text)
        return NULL;
    if (x->len == 0u) {
        memcpy(text, "0", 2u);
        return text;
    }
    size_t at = 0u;
    if (x->neg)
        text[at++] = '-';
    at += (size_t)snprintf(text + at, cap - at, "%u", x->limb[x->len - 1u]);
    for (size_t k = x->len - 1u; k-- > 0u;)
        at += (size_t)snprintf(text + at, cap - at, "%09u", x->limb[k]);
    return text;
}

bool cetta_decint_fits_i64(const CettaDecInt *x, int64_t *out) {
    if (x->len > 3u)
        return false;
    unsigned __int128 m = 0u;
    for (size_t k = x->len; k-- > 0u;)
        m = m * DECINT_BASE + x->limb[k];
    if (x->neg ? m > (unsigned __int128)INT64_MAX + 1u : m > (unsigned __int128)INT64_MAX)
        return false;
    if (out)
        *out = x->neg ? (int64_t)((uint64_t)0 - (uint64_t)m) : (int64_t)m;
    return true;
}

int cetta_decint_sign(const CettaDecInt *x) {
    return x->len == 0u ? 0 : x->neg ? -1 : 1;
}

int cetta_decint_cmp(const CettaDecInt *a, const CettaDecInt *b) {
    if (a->neg != b->neg)
        return a->neg ? -1 : 1;
    int c = decmag_cmp(a->limb, a->len, b->limb, b->len);
    return a->neg ? -c : c;
}

bool cetta_decint_neg(CettaDecInt *out, const CettaDecInt *a) {
    if (!cetta_decint_set(out, a))
        return false;
    out->neg = out->len != 0u && !a->neg;
    return true;
}

bool cetta_decint_abs(CettaDecInt *out, const CettaDecInt *a) {
    if (!cetta_decint_set(out, a))
        return false;
    out->neg = false;
    return true;
}

/* out = a + (b with its sign flipped when `negate_b`). */
static bool decint_add_signed(CettaDecInt *out, const CettaDecInt *a,
                              const CettaDecInt *b, bool negate_b) {
    bool bneg = b->len != 0u && (b->neg != negate_b);
    size_t n = (a->len > b->len ? a->len : b->len) + 1u;
    uint32_t *limb = malloc(n * sizeof(*limb));
    if (!limb)
        return false;
    size_t len;
    bool neg;
    if (a->neg == bneg) {
        len = decmag_add(limb, a->limb, a->len, b->limb, b->len);
        neg = a->neg;
    } else if (decmag_cmp(a->limb, a->len, b->limb, b->len) >= 0) {
        len = decmag_sub(limb, a->limb, a->len, b->limb, b->len);
        neg = a->neg;
    } else {
        len = decmag_sub(limb, b->limb, b->len, a->limb, a->len);
        neg = bneg;
    }
    decint_take(out, limb, len, neg);
    return true;
}

bool cetta_decint_add(CettaDecInt *out, const CettaDecInt *a, const CettaDecInt *b) {
    return decint_add_signed(out, a, b, false);
}

bool cetta_decint_sub(CettaDecInt *out, const CettaDecInt *a, const CettaDecInt *b) {
    return decint_add_signed(out, a, b, true);
}

bool cetta_decint_mul(CettaDecInt *out, const CettaDecInt *a, const CettaDecInt *b) {
    if (a->len == 0u || b->len == 0u) {
        decint_take(out, NULL, 0u, false);
        return true;
    }
    uint32_t *limb = malloc((a->len + b->len) * sizeof(*limb));
    if (!limb)
        return false;
    size_t len = decmag_mul(limb, a->limb, a->len, b->limb, b->len);
    decint_take(out, limb, len, a->neg != b->neg);
    return true;
}

bool cetta_decint_fdivmod(CettaDecInt *q, CettaDecInt *r,
                          const CettaDecInt *a, const CettaDecInt *b) {
    if (b->len == 0u)
        return false;
    size_t an = a->len ? a->len : 1u;
    uint32_t *ql = calloc(an, sizeof(*ql));
    uint32_t *rl = calloc(b->len + 2u, sizeof(*rl));
    if (!ql || !rl) {
        free(ql);
        free(rl);
        return false;
    }
    size_t qn = 0u, rn = 0u;
    if (a->len != 0u &&
        !decmag_divmod(ql, &qn, rl, &rn, a->limb, a->len, b->limb, b->len)) {
        free(ql);
        free(rl);
        return false;
    }
    CettaDecInt tq = {ql, qn, qn != 0u && a->neg != b->neg};
    CettaDecInt tr = {rl, rn, rn != 0u && a->neg};
    /* From truncation to floor: a remainder whose sign differs from the
     * divisor's moves the quotient down by one and the remainder by b. */
    if (rn != 0u && a->neg != b->neg) {
        CettaDecInt one = {(uint32_t[]){1u}, 1u, false};
        CettaDecInt q2, r2;
        cetta_decint_init(&q2);
        cetta_decint_init(&r2);
        if (!cetta_decint_sub(&q2, &tq, &one) || !cetta_decint_add(&r2, &tr, b)) {
            cetta_decint_free(&q2);
            cetta_decint_free(&r2);
            free(ql);
            free(rl);
            return false;
        }
        free(ql);
        free(rl);
        tq = q2;
        tr = r2;
    }
    if (q)
        decint_take(q, tq.limb, tq.len, tq.neg);
    else
        free(tq.limb);
    if (r)
        decint_take(r, tr.limb, tr.len, tr.neg);
    else
        free(tr.limb);
    return true;
}

bool cetta_decint_pow(CettaDecInt *out, const CettaDecInt *a, uint64_t e) {
    CettaDecInt result, base;
    cetta_decint_init(&result);
    cetta_decint_init(&base);
    bool ok = cetta_decint_set_i64(&result, 1) && cetta_decint_set(&base, a);
    while (ok && e != 0u) {
        if (e & 1u)
            ok = cetta_decint_mul(&result, &result, &base);
        e >>= 1u;
        if (ok && e != 0u)
            ok = cetta_decint_mul(&base, &base, &base);
    }
    cetta_decint_free(&base);
    if (!ok) {
        cetta_decint_free(&result);
        return false;
    }
    decint_take(out, result.limb, result.len, result.neg);
    return true;
}

bool cetta_decint_mul_2exp(CettaDecInt *out, const CettaDecInt *a, uint64_t n) {
    CettaDecInt two, p;
    cetta_decint_init(&two);
    cetta_decint_init(&p);
    bool ok = cetta_decint_set_i64(&two, 2) && cetta_decint_pow(&p, &two, n) &&
              cetta_decint_mul(out, a, &p);
    cetta_decint_free(&two);
    cetta_decint_free(&p);
    return ok;
}

bool cetta_decint_fdiv_2exp(CettaDecInt *out, const CettaDecInt *a, uint64_t n) {
    uint64_t bits;
    if (!cetta_decint_bit_length(a, &bits))
        return false;
    /* Past the magnitude's bits the quotient is 0, or -1 for a negative. */
    if (n >= bits)
        return cetta_decint_set_i64(out, a->neg ? -1 : 0);
    CettaDecInt two, p;
    cetta_decint_init(&two);
    cetta_decint_init(&p);
    bool ok = cetta_decint_set_i64(&two, 2) && cetta_decint_pow(&p, &two, n) &&
              cetta_decint_fdivmod(out, NULL, a, &p);
    cetta_decint_free(&two);
    cetta_decint_free(&p);
    return ok;
}

uint64_t cetta_decint_mod_u64(const CettaDecInt *a, uint64_t m) {
    unsigned __int128 rem = 0u;
    for (size_t k = a->len; k-- > 0u;)
        rem = (rem * DECINT_BASE + a->limb[k]) % m;
    return (uint64_t)rem;
}

/* ── binary words ────────────────────────────────────────────────────────── */

bool cetta_decint_words(const CettaDecInt *a, uint32_t **words, size_t *count) {
    *words = NULL;
    *count = 0u;
    if (a->len == 0u)
        return true;
    /* 2^32 > 10^9: at most one word per limb, and one more. */
    size_t cap = a->len + 1u;
    uint32_t *w = calloc(cap, sizeof(*w));
    uint32_t *m = malloc(a->len * sizeof(*m));
    if (!w || !m) {
        free(w);
        free(m);
        return false;
    }
    memcpy(m, a->limb, a->len * sizeof(*m));
    size_t mn = a->len, n = 0u;
    while (mn != 0u) {
        uint32_t lo = decmag_divmod_small(m, &mn, m, mn, 65536u);
        uint32_t hi = decmag_divmod_small(m, &mn, m, mn, 65536u);
        w[n++] = (hi << 16) | lo;
    }
    free(m);
    while (n > 0u && w[n - 1u] == 0u)
        n--;
    *words = w;
    *count = n;
    return true;
}

bool cetta_decint_set_words(CettaDecInt *x, const uint32_t *words, size_t count,
                            bool neg) {
    /* Each word adds at most two limbs. */
    size_t cap = 2u * count + 2u;
    uint32_t *limb = calloc(cap, sizeof(*limb));
    if (!limb)
        return false;
    size_t len = 0u;
    for (size_t k = count; k-- > 0u;) {
        len = decmag_mul_small_add(limb, len, 65536u, words[k] >> 16);
        len = decmag_mul_small_add(limb, len, 65536u, words[k] & 0xffffu);
    }
    decint_take(x, limb, len, neg);
    return true;
}

bool cetta_decint_bit_length(const CettaDecInt *a, uint64_t *bits) {
    uint32_t *w;
    size_t n;
    if (!cetta_decint_words(a, &w, &n))
        return false;
    *bits = n == 0u ? 0u : (uint64_t)(n - 1u) * 32u + (32u - (unsigned)__builtin_clz(w[n - 1u]));
    free(w);
    return true;
}

/* The two's complement words of x over n words, and the word its extension
 * repeats: a negative x is the complement of its magnitude less one. */
static bool decint_twos(const CettaDecInt *x, uint32_t *out, size_t n, uint32_t *ext) {
    CettaDecInt m;
    cetta_decint_init(&m);
    bool ok;
    if (x->neg) {
        CettaDecInt one = {(uint32_t[]){1u}, 1u, false};
        CettaDecInt mag = {x->limb, x->len, false};
        ok = cetta_decint_sub(&m, &mag, &one);
    } else {
        ok = cetta_decint_set(&m, x);
    }
    uint32_t *w = NULL;
    size_t wn = 0u;
    ok = ok && cetta_decint_words(&m, &w, &wn);
    cetta_decint_free(&m);
    if (!ok)
        return false;
    for (size_t k = 0; k < n; k++) {
        uint32_t v = k < wn ? w[k] : 0u;
        out[k] = x->neg ? ~v : v;
    }
    *ext = x->neg ? UINT32_MAX : 0u;
    free(w);
    return true;
}

bool cetta_decint_bitwise(CettaDecInt *out, CettaDecIntBitOp op,
                          const CettaDecInt *a, const CettaDecInt *b) {
    /* Words enough for both magnitudes, and one for the sign. */
    size_t n = (a->len > b->len ? a->len : b->len) + 2u;
    uint32_t *wa = malloc(n * sizeof(*wa));
    uint32_t *wb = malloc(n * sizeof(*wb));
    uint32_t ea = 0u, eb = 0u;
    bool ok = wa && wb && decint_twos(a, wa, n, &ea) && decint_twos(b, wb, n, &eb);
    if (ok) {
        uint32_t ext = 0u;
        for (size_t k = 0; k < n; k++)
            wa[k] = op == CETTA_DECINT_AND ? wa[k] & wb[k]
                  : op == CETTA_DECINT_OR ? wa[k] | wb[k] : wa[k] ^ wb[k];
        ext = op == CETTA_DECINT_AND ? ea & eb
            : op == CETTA_DECINT_OR ? ea | eb : ea ^ eb;
        if (ext == 0u) {
            ok = cetta_decint_set_words(out, wa, n, false);
        } else {
            /* Negative: minus (the complement plus one). */
            for (size_t k = 0; k < n; k++)
                wa[k] = ~wa[k];
            CettaDecInt m, one = {(uint32_t[]){1u}, 1u, false};
            cetta_decint_init(&m);
            ok = cetta_decint_set_words(&m, wa, n, false) &&
                 cetta_decint_add(&m, &m, &one) &&
                 cetta_decint_neg(out, &m);
            cetta_decint_free(&m);
        }
    }
    free(wa);
    free(wb);
    return ok;
}

/* ── divisions, roots, doubles ───────────────────────────────────────────── */

bool cetta_decint_tdivmod(CettaDecInt *q, CettaDecInt *r,
                          const CettaDecInt *a, const CettaDecInt *b) {
    CettaDecInt fq, fr;
    cetta_decint_init(&fq);
    cetta_decint_init(&fr);
    bool ok = cetta_decint_fdivmod(&fq, &fr, a, b);
    /* From floor to truncation: a remainder whose sign differs from the
     * dividend's moves the quotient up by one and the remainder by -b. */
    if (ok && fr.len != 0u && fr.neg != a->neg) {
        CettaDecInt one = {(uint32_t[]){1u}, 1u, false};
        ok = cetta_decint_add(&fq, &fq, &one) && cetta_decint_sub(&fr, &fr, b);
    }
    if (ok && q)
        decint_take(q, fq.limb, fq.len, fq.neg);
    else
        cetta_decint_free(&fq);
    if (ok && r)
        decint_take(r, fr.limb, fr.len, fr.neg);
    else
        cetta_decint_free(&fr);
    return ok;
}

bool cetta_decint_cdivmod(CettaDecInt *q, CettaDecInt *r,
                          const CettaDecInt *a, const CettaDecInt *b) {
    CettaDecInt fq, fr;
    cetta_decint_init(&fq);
    cetta_decint_init(&fr);
    bool ok = cetta_decint_fdivmod(&fq, &fr, a, b);
    /* From floor to ceiling: an inexact quotient moves up by one. */
    if (ok && fr.len != 0u) {
        CettaDecInt one = {(uint32_t[]){1u}, 1u, false};
        ok = cetta_decint_add(&fq, &fq, &one) && cetta_decint_sub(&fr, &fr, b);
    }
    if (ok && q)
        decint_take(q, fq.limb, fq.len, fq.neg);
    else
        cetta_decint_free(&fq);
    if (ok && r)
        decint_take(r, fr.limb, fr.len, fr.neg);
    else
        cetta_decint_free(&fr);
    return ok;
}

bool cetta_decint_gcd(CettaDecInt *out, const CettaDecInt *a, const CettaDecInt *b) {
    CettaDecInt x, y, r;
    cetta_decint_init(&x);
    cetta_decint_init(&y);
    cetta_decint_init(&r);
    bool ok = cetta_decint_abs(&x, a) && cetta_decint_abs(&y, b);
    while (ok && y.len != 0u) {
        ok = cetta_decint_fdivmod(NULL, &r, &x, &y);
        if (ok) {
            CettaDecInt t = x;
            x = y;
            y = r;
            r = t;
        }
    }
    cetta_decint_free(&y);
    cetta_decint_free(&r);
    if (!ok) {
        cetta_decint_free(&x);
        return false;
    }
    decint_take(out, x.limb, x.len, false);
    return true;
}

bool cetta_decint_root(CettaDecInt *out, const CettaDecInt *a, uint64_t n, bool *exact) {
    if (n == 0u || (a->neg && n % 2u == 0u))
        return false;
    /* Newton's iteration on the magnitude from above:
     * x' = ((n - 1) x + |a| / x^(n-1)) / n until it stops falling; the
     * first x is 2^ceil(bits / n), at least the root. */
    CettaDecInt x, y, t, p, m, k, nn;
    cetta_decint_init(&x);
    cetta_decint_init(&y);
    cetta_decint_init(&t);
    cetta_decint_init(&p);
    cetta_decint_init(&m);
    cetta_decint_init(&k);
    cetta_decint_init(&nn);
    bool ok = cetta_decint_abs(&m, a) && n <= (uint64_t)INT64_MAX &&
              cetta_decint_set_i64(&nn, (int64_t)n) &&
              cetta_decint_set_i64(&k, (int64_t)(n - 1u));
    if (ok && m.len == 0u) {
        ok = cetta_decint_set_i64(&x, 0);
    } else if (ok && n == 1u) {
        ok = cetta_decint_set(&x, &m);
    } else if (ok) {
        uint64_t bits;
        ok = cetta_decint_bit_length(&m, &bits) && cetta_decint_set_i64(&t, 1) &&
             cetta_decint_mul_2exp(&x, &t, (bits + n - 1u) / n);
        while (ok) {
            ok = cetta_decint_pow(&p, &x, n - 1u) &&
                 cetta_decint_fdivmod(&t, NULL, &m, &p) &&
                 cetta_decint_mul(&y, &x, &k) &&
                 cetta_decint_add(&t, &t, &y) &&
                 cetta_decint_fdivmod(&y, NULL, &t, &nn);
            if (!ok || cetta_decint_cmp(&y, &x) >= 0)
                break;
            CettaDecInt s = x;
            x = y;
            y = s;
        }
    }
    if (ok && exact) {
        ok = cetta_decint_pow(&t, &x, n);
        *exact = ok && cetta_decint_cmp(&t, &m) == 0;
    }
    if (ok && a->neg)
        ok = cetta_decint_neg(&x, &x);
    cetta_decint_free(&y);
    cetta_decint_free(&t);
    cetta_decint_free(&p);
    cetta_decint_free(&m);
    cetta_decint_free(&k);
    cetta_decint_free(&nn);
    if (!ok) {
        cetta_decint_free(&x);
        return false;
    }
    cetta_decint_free(out);
    *out = x;
    return true;
}

bool cetta_decint_sqrt(CettaDecInt *out, const CettaDecInt *a, bool *exact) {
    return !a->neg && cetta_decint_root(out, a, 2u, exact);
}

double cetta_decint_get_d(const CettaDecInt *a) {
    uint32_t *w = NULL;
    size_t n = 0u;
    if (a->len == 0u || !cetta_decint_words(a, &w, &n) || n == 0u) {
        free(w);
        return 0.0;
    }
    uint64_t bits = (uint64_t)(n - 1u) * 32u + (32u - (unsigned)__builtin_clz(w[n - 1u]));
    /* The top three words hold the 53 bits kept: the magnitude truncated
     * to them, then scaled. */
    size_t top = n < 3u ? n : 3u;
    uint64_t base = 32u * (uint64_t)(n - top);
    unsigned __int128 acc = 0u;
    for (size_t k = n; k-- > n - top;)
        acc = (acc << 32) | w[k];
    free(w);
    double d;
    if (bits <= 53u)
        d = (double)(uint64_t)acc;
    else
        d = ldexp((double)(uint64_t)(acc >> (bits - 53u - base)), (int)(bits - 53u));
    return a->neg ? -d : d;
}

bool cetta_decint_set_d(CettaDecInt *x, double d) {
    if (!isfinite(d))
        return false;
    double t = trunc(d);
    if (fabs(t) < 9223372036854775808.0)
        return cetta_decint_set_i64(x, (int64_t)t);
    int e = 0;
    double m = frexp(fabs(t), &e); /* |t| = m 2^e, m in [1/2, 1), e > 63 */
    CettaDecInt mant;
    cetta_decint_init(&mant);
    bool ok = cetta_decint_set_i64(&mant, (int64_t)ldexp(m, 53)) &&
              cetta_decint_mul_2exp(x, &mant, (uint64_t)(e - 53));
    cetta_decint_free(&mant);
    if (ok && t < 0.0)
        x->neg = x->len != 0u;
    return ok;
}

/* ── rationals ───────────────────────────────────────────────────────────── */

void cetta_decrat_init(CettaDecRat *q) {
    cetta_decint_init(&q->num);
    cetta_decint_init(&q->den);
    (void)cetta_decint_set_i64(&q->den, 1);
}

void cetta_decrat_free(CettaDecRat *q) {
    cetta_decint_free(&q->num);
    cetta_decint_free(&q->den);
}

bool cetta_decrat_canonicalize(CettaDecRat *q) {
    if (q->den.len == 0u)
        return false;
    if (q->den.neg) {
        q->den.neg = false;
        q->num.neg = q->num.len != 0u && !q->num.neg;
    }
    CettaDecInt g;
    cetta_decint_init(&g);
    bool ok = cetta_decint_gcd(&g, &q->num, &q->den);
    if (ok && !(g.len == 1u && g.limb[0] == 1u) && g.len != 0u)
        ok = cetta_decint_fdivmod(&q->num, NULL, &q->num, &g) &&
             cetta_decint_fdivmod(&q->den, NULL, &q->den, &g);
    if (ok && q->num.len == 0u)
        ok = cetta_decint_set_i64(&q->den, 1);
    cetta_decint_free(&g);
    return ok;
}

bool cetta_decrat_set_int(CettaDecRat *q, const CettaDecInt *n) {
    return cetta_decint_set(&q->num, n) && cetta_decint_set_i64(&q->den, 1);
}

bool cetta_decrat_set_text(CettaDecRat *q, const char *text) {
    const char *slash = text ? strchr(text, '/') : NULL;
    if (!slash || strchr(slash + 1, '/') || slash == text || !slash[1])
        return false;
    size_t nlen = (size_t)(slash - text);
    char *num = malloc(nlen + 1u);
    if (!num)
        return false;
    memcpy(num, text, nlen);
    num[nlen] = '\0';
    bool ok = cetta_decint_set_text(&q->num, num) &&
              cetta_decint_set_text(&q->den, slash + 1) &&
              cetta_decrat_canonicalize(q);
    free(num);
    return ok;
}

bool cetta_decrat_add(CettaDecRat *out, const CettaDecRat *a, const CettaDecRat *b) {
    CettaDecRat r;
    CettaDecInt t;
    cetta_decrat_init(&r);
    cetta_decint_init(&t);
    bool ok = cetta_decint_mul(&r.num, &a->num, &b->den) &&
              cetta_decint_mul(&t, &b->num, &a->den) &&
              cetta_decint_add(&r.num, &r.num, &t) &&
              cetta_decint_mul(&r.den, &a->den, &b->den) &&
              cetta_decrat_canonicalize(&r);
    cetta_decint_free(&t);
    if (ok) {
        cetta_decrat_free(out);
        *out = r;
    } else {
        cetta_decrat_free(&r);
    }
    return ok;
}

bool cetta_decrat_neg(CettaDecRat *out, const CettaDecRat *a) {
    return cetta_decint_neg(&out->num, &a->num) && cetta_decint_set(&out->den, &a->den);
}

bool cetta_decrat_sub(CettaDecRat *out, const CettaDecRat *a, const CettaDecRat *b) {
    CettaDecRat nb;
    cetta_decrat_init(&nb);
    bool ok = cetta_decrat_neg(&nb, b) && cetta_decrat_add(out, a, &nb);
    cetta_decrat_free(&nb);
    return ok;
}

bool cetta_decrat_mul(CettaDecRat *out, const CettaDecRat *a, const CettaDecRat *b) {
    CettaDecRat r;
    cetta_decrat_init(&r);
    bool ok = cetta_decint_mul(&r.num, &a->num, &b->num) &&
              cetta_decint_mul(&r.den, &a->den, &b->den) &&
              cetta_decrat_canonicalize(&r);
    if (ok) {
        cetta_decrat_free(out);
        *out = r;
    } else {
        cetta_decrat_free(&r);
    }
    return ok;
}

bool cetta_decrat_div(CettaDecRat *out, const CettaDecRat *a, const CettaDecRat *b) {
    if (b->num.len == 0u)
        return false;
    CettaDecRat r;
    cetta_decrat_init(&r);
    bool ok = cetta_decint_mul(&r.num, &a->num, &b->den) &&
              cetta_decint_mul(&r.den, &a->den, &b->num) &&
              cetta_decrat_canonicalize(&r);
    if (ok) {
        cetta_decrat_free(out);
        *out = r;
    } else {
        cetta_decrat_free(&r);
    }
    return ok;
}

int cetta_decrat_sign(const CettaDecRat *q) {
    return cetta_decint_sign(&q->num);
}

int cetta_decrat_cmp(const CettaDecRat *a, const CettaDecRat *b) {
    /* Denominators are positive: a/b against c/d is ad against cb. */
    CettaDecInt l, r;
    cetta_decint_init(&l);
    cetta_decint_init(&r);
    int c = 0;
    if (cetta_decint_mul(&l, &a->num, &b->den) && cetta_decint_mul(&r, &b->num, &a->den))
        c = cetta_decint_cmp(&l, &r);
    cetta_decint_free(&l);
    cetta_decint_free(&r);
    return c;
}

double cetta_decrat_get_d(const CettaDecRat *q) {
    if (q->num.len == 0u)
        return 0.0;
    /* The quotient of the magnitudes scaled to at least 53 bits, truncated
     * to 53, then scaled back: the double toward zero. */
    CettaDecInt n, d, quo;
    cetta_decint_init(&n);
    cetta_decint_init(&d);
    cetta_decint_init(&quo);
    uint64_t above = 0u, below = 0u;
    bool ok = cetta_decint_bit_length(&q->num, &above) && cetta_decint_bit_length(&q->den, &below);
    int64_t shift = 54 + (int64_t)below - (int64_t)above;
    ok = ok && cetta_decint_abs(&n, &q->num) && cetta_decint_set(&d, &q->den) &&
         (shift >= 0 ? cetta_decint_mul_2exp(&n, &n, (uint64_t)shift)
                     : cetta_decint_mul_2exp(&d, &d, (uint64_t)-shift)) &&
         cetta_decint_fdivmod(&quo, NULL, &n, &d);
    double out = 0.0;
    if (ok) {
        uint64_t bits;
        ok = cetta_decint_bit_length(&quo, &bits);
        if (ok && bits > 53u) {
            ok = cetta_decint_fdiv_2exp(&quo, &quo, bits - 53u);
            shift -= (int64_t)(bits - 53u);
        }
        int64_t m = 0;
        if (ok && cetta_decint_fits_i64(&quo, &m))
            out = ldexp((double)m, (int)-shift);
    }
    cetta_decint_free(&n);
    cetta_decint_free(&d);
    cetta_decint_free(&quo);
    return q->num.neg ? -out : out;
}

bool cetta_decrat_set_d(CettaDecRat *q, double d) {
    if (!isfinite(d))
        return false;
    if (d == 0.0)
        return cetta_decint_set_i64(&q->num, 0) && cetta_decint_set_i64(&q->den, 1);
    int e = 0;
    double m = frexp(fabs(d), &e); /* |d| = m 2^e, m in [1/2, 1) */
    CettaDecInt one;
    cetta_decint_init(&one);
    bool ok = cetta_decint_set_i64(&q->num, (int64_t)ldexp(m, 53)) &&
              cetta_decint_set_i64(&one, 1);
    e -= 53;
    if (ok && e >= 0)
        ok = cetta_decint_mul_2exp(&q->num, &q->num, (uint64_t)e) &&
             cetta_decint_set_i64(&q->den, 1);
    else if (ok)
        ok = cetta_decint_mul_2exp(&q->den, &one, (uint64_t)-e);
    cetta_decint_free(&one);
    if (ok && d < 0.0)
        q->num.neg = true;
    return ok && cetta_decrat_canonicalize(q);
}

bool cetta_decrat_floor(CettaDecInt *out, const CettaDecRat *q) {
    return cetta_decint_fdivmod(out, NULL, &q->num, &q->den);
}

bool cetta_decrat_ceil(CettaDecInt *out, const CettaDecRat *q) {
    return cetta_decint_cdivmod(out, NULL, &q->num, &q->den);
}

bool cetta_decrat_trunc(CettaDecInt *out, const CettaDecRat *q) {
    return cetta_decint_tdivmod(out, NULL, &q->num, &q->den);
}

char *cetta_decrat_text(const CettaDecRat *q) {
    char *num = cetta_decint_text(&q->num);
    char *den = cetta_decint_text(&q->den);
    char *out = num && den ? malloc(strlen(num) + strlen(den) + 2u) : NULL;
    if (out)
        sprintf(out, "%s/%s", num, den);
    free(num);
    free(den);
    return out;
}
