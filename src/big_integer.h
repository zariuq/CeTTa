#ifndef CETTA_BIG_INTEGER_H
#define CETTA_BIG_INTEGER_H

#include "atom.h"
#include "decimal_integer.h"
#include "exact_integer.h"

#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* Integers of any size through one interface over the build's engine: GMP's
 * integers in a build with GMP (CETTA_BUILD_WITH_GMP 1), the decimal integers
 * of decimal_integer.h in a build without.  Every operation is exact on both
 * engines, so the two builds give the same answers; GMP's speed is the only
 * difference.  Text is base 10 with an optional sign, as atoms spell a big
 * integer.  A value owns its storage: initialize it, free it.  An operation
 * writes `out`, which may be an operand, and answers false when its call is
 * undefined (a zero divisor) or memory runs out. */

#if CETTA_BUILD_WITH_GMP
typedef struct { mpz_t z; } CettaBigInteger;
#else
typedef struct { CettaDecInt d; } CettaBigInteger;
#endif

static inline void cetta_big_init(CettaBigInteger *x) {
#if CETTA_BUILD_WITH_GMP
    mpz_init(x->z);
#else
    cetta_decint_init(&x->d);
#endif
}

static inline void cetta_big_free(CettaBigInteger *x) {
#if CETTA_BUILD_WITH_GMP
    mpz_clear(x->z);
#else
    cetta_decint_free(&x->d);
#endif
}

static inline bool cetta_big_set_i64(CettaBigInteger *x, int64_t v) {
#if CETTA_BUILD_WITH_GMP
    mpz_set_si(x->z, (long)v);
    return true;
#else
    return cetta_decint_set_i64(&x->d, v);
#endif
}

/* Decimal text with an optional sign; false when the text is not one. */
static inline bool cetta_big_set_text(CettaBigInteger *x, const char *text) {
#if CETTA_BUILD_WITH_GMP
    const char *digits = text[0] == '+' ? text + 1 : text;
    const char *first = digits[0] == '-' ? digits + 1 : digits;
    if (!*first)
        return false;
    for (const char *p = first; *p; p++)
        if (*p < '0' || *p > '9')
            return false;
    return mpz_set_str(x->z, digits, 10) == 0;
#else
    return cetta_decint_set_text(&x->d, text);
#endif
}

/* Its decimal text, allocated with malloc. */
static inline char *cetta_big_text(const CettaBigInteger *x) {
#if CETTA_BUILD_WITH_GMP
    size_t cap = mpz_sizeinbase(x->z, 10) + 2u;
    char *text = malloc(cap);
    return text ? mpz_get_str(text, 10, x->z) : NULL;
#else
    return cetta_decint_text(&x->d);
#endif
}

static inline bool cetta_big_fits_i64(const CettaBigInteger *x, int64_t *out) {
#if CETTA_BUILD_WITH_GMP
    if (!mpz_fits_slong_p(x->z))
        return false;
    *out = (int64_t)mpz_get_si(x->z);
    return true;
#else
    return cetta_decint_fits_i64(&x->d, out);
#endif
}

static inline int cetta_big_sign(const CettaBigInteger *x) {
#if CETTA_BUILD_WITH_GMP
    return mpz_sgn(x->z);
#else
    return cetta_decint_sign(&x->d);
#endif
}

static inline int cetta_big_cmp(const CettaBigInteger *a, const CettaBigInteger *b) {
#if CETTA_BUILD_WITH_GMP
    int c = mpz_cmp(a->z, b->z);
    return c < 0 ? -1 : c > 0 ? 1 : 0;
#else
    return cetta_decint_cmp(&a->d, &b->d);
#endif
}

static inline bool cetta_big_neg(CettaBigInteger *out, const CettaBigInteger *a) {
#if CETTA_BUILD_WITH_GMP
    mpz_neg(out->z, a->z);
    return true;
#else
    return cetta_decint_neg(&out->d, &a->d);
#endif
}

static inline bool cetta_big_abs(CettaBigInteger *out, const CettaBigInteger *a) {
#if CETTA_BUILD_WITH_GMP
    mpz_abs(out->z, a->z);
    return true;
#else
    return cetta_decint_abs(&out->d, &a->d);
#endif
}

static inline bool cetta_big_gcd(CettaBigInteger *out,
                                 const CettaBigInteger *a, const CettaBigInteger *b) {
#if CETTA_BUILD_WITH_GMP
    mpz_gcd(out->z, a->z, b->z);
    return true;
#else
    return cetta_decint_gcd(&out->d, &a->d, &b->d);
#endif
}

/* One operation of the exact-integer theory (exact_integer.h). */
static inline bool cetta_big_operation(CettaExactIntegerV1Operation operation,
                                       CettaBigInteger *out,
                                       const CettaBigInteger *a,
                                       const CettaBigInteger *b) {
#if CETTA_BUILD_WITH_GMP
    return cetta_exact_integer_big(operation, a->z, b->z, out->z);
#else
    return cetta_exact_integer_decimal(operation, &a->d, &b->d, &out->d);
#endif
}

static inline bool cetta_big_pow(CettaBigInteger *out, const CettaBigInteger *a, uint64_t e) {
#if CETTA_BUILD_WITH_GMP
    if (e > (uint64_t)(unsigned long)-1)
        return false;
    mpz_pow_ui(out->z, a->z, (unsigned long)e);
    return true;
#else
    return cetta_decint_pow(&out->d, &a->d, e);
#endif
}

/* a times two to the n; a divided by two to the n, rounded down. */
static inline bool cetta_big_mul_2exp(CettaBigInteger *out, const CettaBigInteger *a, uint64_t n) {
#if CETTA_BUILD_WITH_GMP
    if (n > (uint64_t)(mp_bitcnt_t)-1)
        return false;
    mpz_mul_2exp(out->z, a->z, (mp_bitcnt_t)n);
    return true;
#else
    return cetta_decint_mul_2exp(&out->d, &a->d, n);
#endif
}

static inline bool cetta_big_fdiv_2exp(CettaBigInteger *out, const CettaBigInteger *a, uint64_t n) {
#if CETTA_BUILD_WITH_GMP
    if (n > (uint64_t)(mp_bitcnt_t)-1) {
        mpz_set_si(out->z, mpz_sgn(a->z) < 0 ? -1 : 0);
        return true;
    }
    mpz_fdiv_q_2exp(out->z, a->z, (mp_bitcnt_t)n);
    return true;
#else
    return cetta_decint_fdiv_2exp(&out->d, &a->d, n);
#endif
}

/* a and b as two's complement bit strings extended without end. */
static inline bool cetta_big_bitwise(CettaBigInteger *out, CettaDecIntBitOp op,
                                     const CettaBigInteger *a, const CettaBigInteger *b) {
#if CETTA_BUILD_WITH_GMP
    switch (op) {
    case CETTA_DECINT_AND: mpz_and(out->z, a->z, b->z); return true;
    case CETTA_DECINT_OR: mpz_ior(out->z, a->z, b->z); return true;
    case CETTA_DECINT_XOR: mpz_xor(out->z, a->z, b->z); return true;
    }
    return false;
#else
    return cetta_decint_bitwise(&out->d, op, &a->d, &b->d);
#endif
}

/* The bits of the magnitude (0 for 0). */
static inline bool cetta_big_bit_length(const CettaBigInteger *a, uint64_t *bits) {
#if CETTA_BUILD_WITH_GMP
    *bits = mpz_sgn(a->z) == 0 ? 0u : (uint64_t)mpz_sizeinbase(a->z, 2);
    return true;
#else
    return cetta_decint_bit_length(&a->d, bits);
#endif
}

/* The magnitude modulo m (m at least 1, below two to the 63). */
static inline uint64_t cetta_big_mod_u64(const CettaBigInteger *a, uint64_t m) {
#if CETTA_BUILD_WITH_GMP
    mpz_t magnitude;
    mpz_init(magnitude);
    mpz_abs(magnitude, a->z);
    uint64_t r = (uint64_t)mpz_fdiv_ui(magnitude, (unsigned long)m);
    mpz_clear(magnitude);
    return r;
#else
    return cetta_decint_mod_u64(&a->d, m);
#endif
}

/* ── as atoms ── */

/* A machine integer or a big integer atom. */
static inline bool cetta_big_set_atom(CettaBigInteger *x, const Atom *a) {
    if (!a || a->kind != ATOM_GROUNDED)
        return false;
    if (a->ground.gkind == GV_INT)
        return cetta_big_set_i64(x, a->ground.ival);
    if (a->ground.gkind != GV_BIGINT)
        return false;
#if CETTA_BUILD_WITH_GMP
    return atom_bigint_get_mpz(a, x->z);
#else
    return cetta_decint_set_atom(&x->d, a);
#endif
}

/* The integer as an atom: a machine integer when it fits, else a big one. */
static inline Atom *cetta_big_atom(Arena *arena, const CettaBigInteger *x) {
#if CETTA_BUILD_WITH_GMP
    return atom_bigint_from_mpz(arena, x->z);
#else
    return cetta_decint_atom(arena, &x->d);
#endif
}

#endif /* CETTA_BIG_INTEGER_H */
