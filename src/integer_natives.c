#include "integer_natives.h"

#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if CETTA_BUILD_WITH_GMP
#include <gmp.h>
#endif

static Atom *integer_expects(CettaIntegerRefusal *refusal, const char *expected) {
    refusal->expected = expected;
    return NULL;
}

#if CETTA_BUILD_WITH_GMP

/* An integer argument, machine or big, into `out`, which the caller has
 * initialized and clears. */
static bool integer_arg(Atom *arg, mpz_t out) {
    if (!arg || arg->kind != ATOM_GROUNDED)
        return false;
    if (arg->ground.gkind == GV_INT) {
        mpz_set_si(out, (long)arg->ground.ival);
        return true;
    }
    return arg->ground.gkind == GV_BIGINT && atom_bigint_get_mpz(arg, out);
}

#define INTEGER_BINARY(fname, op)                                              \
    static Atom *fname(Arena *a, Atom *const *args, CettaIntegerRefusal *r) { \
        mpz_t x, y, z;                                                         \
        mpz_inits(x, y, z, NULL);                                              \
        if (!integer_arg(args[0], x) || !integer_arg(args[1], y)) {            \
            mpz_clears(x, y, z, NULL);                                         \
            return integer_expects(r, "expected an integer");                  \
        }                                                                      \
        op(z, x, y);                                                           \
        mpz_clears(x, y, NULL);                                                \
        return atom_bigint_take_mpz(a, z);                                     \
    }

INTEGER_BINARY(integer_and, mpz_and)
INTEGER_BINARY(integer_or, mpz_ior)
INTEGER_BINARY(integer_xor, mpz_xor)

/* Not x: minus x minus one. */
static Atom *integer_not(Arena *a, Atom *const *args, CettaIntegerRefusal *r) {
    mpz_t x;
    mpz_init(x);
    if (!integer_arg(args[0], x)) {
        mpz_clear(x);
        return integer_expects(r, "expected an integer");
    }
    mpz_com(x, x);
    return atom_bigint_take_mpz(a, x);
}

/* A shift count: a non-negative integer that fits a bit count. */
static bool integer_count(Atom *arg, mp_bitcnt_t *out) {
    mpz_t n;
    mpz_init(n);
    bool ok = integer_arg(arg, n) && mpz_sgn(n) >= 0 && mpz_fits_ulong_p(n);
    if (ok)
        *out = (mp_bitcnt_t)mpz_get_ui(n);
    mpz_clear(n);
    return ok;
}

/* X times two to the n. */
static Atom *integer_shift_left(Arena *a, Atom *const *args, CettaIntegerRefusal *r) {
    mpz_t x;
    mp_bitcnt_t n;
    mpz_init(x);
    if (!integer_arg(args[0], x) || !integer_count(args[1], &n)) {
        mpz_clear(x);
        return integer_expects(r, "expected an integer and a non-negative count");
    }
    mpz_mul_2exp(x, x, n);
    return atom_bigint_take_mpz(a, x);
}

/* X divided by two to the n, rounded down. */
static Atom *integer_shift_right(Arena *a, Atom *const *args, CettaIntegerRefusal *r) {
    mpz_t x;
    mp_bitcnt_t n;
    mpz_init(x);
    if (!integer_arg(args[0], x) || !integer_count(args[1], &n)) {
        mpz_clear(x);
        return integer_expects(r, "expected an integer and a non-negative count");
    }
    mpz_fdiv_q_2exp(x, x, n);
    return atom_bigint_take_mpz(a, x);
}

/* The number of bits of x's magnitude (0 for 0). */
static Atom *integer_bit_length(Arena *a, Atom *const *args, CettaIntegerRefusal *r) {
    mpz_t x;
    mpz_init(x);
    if (!integer_arg(args[0], x)) {
        mpz_clear(x);
        return integer_expects(r, "expected an integer");
    }
    size_t bits = mpz_sgn(x) == 0 ? 0u : mpz_sizeinbase(x, 2);
    mpz_clear(x);
    return atom_int(a, (int64_t)bits);
}

/* The number of one bits of x's magnitude. */
static Atom *integer_bit_count(Arena *a, Atom *const *args, CettaIntegerRefusal *r) {
    mpz_t x;
    mpz_init(x);
    if (!integer_arg(args[0], x)) {
        mpz_clear(x);
        return integer_expects(r, "expected an integer");
    }
    mpz_abs(x, x);
    mp_bitcnt_t ones = mpz_popcount(x);
    mpz_clear(x);
    return atom_int(a, (int64_t)ones);
}

/* Base to the exponent modulo m, the result with m's sign (between 0 and m);
 * a negative exponent takes the inverse of base modulo m.  Refused: m zero,
 * or a negative exponent when base has no inverse. */
static Atom *integer_pow_mod(Arena *a, Atom *const *args, CettaIntegerRefusal *r) {
    mpz_t b, e, m, absm, z;
    mpz_inits(b, e, m, absm, z, NULL);
    if (!integer_arg(args[0], b) || !integer_arg(args[1], e) || !integer_arg(args[2], m)) {
        mpz_clears(b, e, m, absm, z, NULL);
        return integer_expects(r, "expected integers");
    }
    if (mpz_sgn(m) == 0) {
        mpz_clears(b, e, m, absm, z, NULL);
        return integer_expects(r, "expected a nonzero modulus");
    }
    mpz_abs(absm, m);
    if (mpz_sgn(e) < 0) {
        if (!mpz_invert(b, b, absm)) {
            mpz_clears(b, e, m, absm, z, NULL);
            return integer_expects(r, "expected a base invertible for the modulus");
        }
        mpz_neg(e, e);
    }
    mpz_powm(z, b, e, absm);
    if (mpz_sgn(m) < 0 && mpz_sgn(z) != 0)
        mpz_add(z, z, m);
    mpz_clears(b, e, m, absm, NULL);
    return atom_bigint_take_mpz(a, z);
}

/* The digits of x's magnitude in a base from 2 to 36, lower case. */
static Atom *integer_digits(Arena *a, Atom *const *args, CettaIntegerRefusal *r) {
    mpz_t x, base;
    mpz_inits(x, base, NULL);
    if (!integer_arg(args[0], x) || !integer_arg(args[1], base) ||
        mpz_cmp_si(base, 2) < 0 || mpz_cmp_si(base, 36) > 0) {
        mpz_clears(x, base, NULL);
        return integer_expects(r, "expected an integer and a base from 2 to 36");
    }
    mpz_abs(x, x);
    char *text = mpz_get_str(NULL, (int)mpz_get_si(base), x);
    mpz_clears(x, base, NULL);
    if (!text)
        return integer_expects(r, "expected an integer and a base from 2 to 36");
    Atom *result = atom_string(a, text);
    void (*free_fn)(void *, size_t);
    mp_get_memory_functions(NULL, NULL, &free_fn);
    free_fn(text, strlen(text) + 1u);
    return result;
}

#else /* !CETTA_BUILD_WITH_GMP */

/* Without GMP a big integer is the decimal text of one beyond the machine
 * integers, as the core keeps it, and the operations compute on it exactly
 * through decimal_integer.h: the same answers as with GMP, slower. */

#include "decimal_integer.h"

/* An integer argument, machine or big, into `out`, which the caller has
 * initialized and frees. */
static bool integer_arg(Atom *arg, CettaDecInt *out) {
    return cetta_decint_set_atom(out, arg);
}

static Atom *integer_result(Arena *a, CettaDecInt *x, bool ok) {
    Atom *result = ok ? cetta_decint_atom(a, x) : NULL;
    cetta_decint_free(x);
    return result;
}

#define INTEGER_BINARY(fname, op)                                              \
    static Atom *fname(Arena *a, Atom *const *args, CettaIntegerRefusal *r) { \
        CettaDecInt x, y;                                                      \
        cetta_decint_init(&x);                                                 \
        cetta_decint_init(&y);                                                 \
        if (!integer_arg(args[0], &x) || !integer_arg(args[1], &y)) {          \
            cetta_decint_free(&x);                                             \
            cetta_decint_free(&y);                                             \
            return integer_expects(r, "expected an integer");                  \
        }                                                                      \
        bool ok = cetta_decint_bitwise(&x, (op), &x, &y);                      \
        cetta_decint_free(&y);                                                 \
        return integer_result(a, &x, ok);                                      \
    }

INTEGER_BINARY(integer_and, CETTA_DECINT_AND)
INTEGER_BINARY(integer_or, CETTA_DECINT_OR)
INTEGER_BINARY(integer_xor, CETTA_DECINT_XOR)

/* Not x: minus x minus one. */
static Atom *integer_not(Arena *a, Atom *const *args, CettaIntegerRefusal *r) {
    CettaDecInt x, one;
    cetta_decint_init(&x);
    cetta_decint_init(&one);
    if (!integer_arg(args[0], &x)) {
        cetta_decint_free(&x);
        return integer_expects(r, "expected an integer");
    }
    bool ok = cetta_decint_set_i64(&one, 1) && cetta_decint_neg(&x, &x) &&
              cetta_decint_sub(&x, &x, &one);
    cetta_decint_free(&one);
    return integer_result(a, &x, ok);
}

/* A shift count: a non-negative integer that fits a bit count. */
static bool integer_count(Atom *arg, uint64_t *out) {
    CettaDecInt n;
    cetta_decint_init(&n);
    uint32_t *words = NULL;
    size_t count = 0u;
    bool ok = integer_arg(arg, &n) && cetta_decint_sign(&n) >= 0 &&
              cetta_decint_words(&n, &words, &count) && count <= 2u;
    if (ok)
        *out = (count > 0u ? words[0] : 0u) |
               (count > 1u ? (uint64_t)words[1] << 32 : 0u);
    free(words);
    cetta_decint_free(&n);
    return ok;
}

/* X times two to the n. */
static Atom *integer_shift_left(Arena *a, Atom *const *args, CettaIntegerRefusal *r) {
    CettaDecInt x;
    uint64_t n;
    cetta_decint_init(&x);
    if (!integer_arg(args[0], &x) || !integer_count(args[1], &n)) {
        cetta_decint_free(&x);
        return integer_expects(r, "expected an integer and a non-negative count");
    }
    bool ok = cetta_decint_sign(&x) == 0 || cetta_decint_mul_2exp(&x, &x, n);
    return integer_result(a, &x, ok);
}

/* X divided by two to the n, rounded down. */
static Atom *integer_shift_right(Arena *a, Atom *const *args, CettaIntegerRefusal *r) {
    CettaDecInt x;
    uint64_t n;
    cetta_decint_init(&x);
    if (!integer_arg(args[0], &x) || !integer_count(args[1], &n)) {
        cetta_decint_free(&x);
        return integer_expects(r, "expected an integer and a non-negative count");
    }
    return integer_result(a, &x, cetta_decint_fdiv_2exp(&x, &x, n));
}

/* The number of bits of x's magnitude (0 for 0). */
static Atom *integer_bit_length(Arena *a, Atom *const *args, CettaIntegerRefusal *r) {
    CettaDecInt x;
    cetta_decint_init(&x);
    if (!integer_arg(args[0], &x)) {
        cetta_decint_free(&x);
        return integer_expects(r, "expected an integer");
    }
    uint64_t bits;
    bool ok = cetta_decint_bit_length(&x, &bits);
    cetta_decint_free(&x);
    return ok ? atom_int(a, (int64_t)bits) : NULL;
}

/* The number of one bits of x's magnitude. */
static Atom *integer_bit_count(Arena *a, Atom *const *args, CettaIntegerRefusal *r) {
    CettaDecInt x;
    cetta_decint_init(&x);
    if (!integer_arg(args[0], &x)) {
        cetta_decint_free(&x);
        return integer_expects(r, "expected an integer");
    }
    uint32_t *words = NULL;
    size_t count = 0u;
    bool ok = cetta_decint_words(&x, &words, &count);
    cetta_decint_free(&x);
    if (!ok)
        return NULL;
    uint64_t ones = 0u;
    for (size_t k = 0; k < count; k++)
        ones += (uint64_t)__builtin_popcount(words[k]);
    free(words);
    return atom_int(a, (int64_t)ones);
}

/* The inverse of b modulo m (m positive), by the extended Euclidean
 * algorithm; false when b and m share a factor. */
static bool integer_inverse_mod(CettaDecInt *out, const CettaDecInt *b,
                                const CettaDecInt *m, bool *ok) {
    CettaDecInt r0, r1, t0, t1, q, tmp;
    cetta_decint_init(&r0);
    cetta_decint_init(&r1);
    cetta_decint_init(&t0);
    cetta_decint_init(&t1);
    cetta_decint_init(&q);
    cetta_decint_init(&tmp);
    *ok = cetta_decint_set(&r0, m) && cetta_decint_fdivmod(NULL, &r1, b, m) &&
          cetta_decint_set_i64(&t0, 0) && cetta_decint_set_i64(&t1, 1);
    while (*ok && cetta_decint_sign(&r1) != 0) {
        /* (r0, r1) = (r1, r0 - q r1); (t0, t1) = (t1, t0 - q t1) */
        *ok = cetta_decint_fdivmod(&q, &tmp, &r0, &r1) &&
              cetta_decint_set(&r0, &r1) && cetta_decint_set(&r1, &tmp) &&
              cetta_decint_mul(&tmp, &q, &t1) && cetta_decint_sub(&tmp, &t0, &tmp) &&
              cetta_decint_set(&t0, &t1) && cetta_decint_set(&t1, &tmp);
    }
    bool invertible = false;
    if (*ok) {
        int64_t g;
        invertible = cetta_decint_fits_i64(&r0, &g) && g == 1;
        if (invertible)
            *ok = cetta_decint_fdivmod(NULL, out, &t0, m);
    }
    cetta_decint_free(&r0);
    cetta_decint_free(&r1);
    cetta_decint_free(&t0);
    cetta_decint_free(&t1);
    cetta_decint_free(&q);
    cetta_decint_free(&tmp);
    return invertible;
}

/* Base to the exponent modulo m, the result with m's sign (between 0 and m);
 * a negative exponent takes the inverse of base modulo m.  Refused: m zero,
 * or a negative exponent when base has no inverse. */
static Atom *integer_pow_mod(Arena *a, Atom *const *args, CettaIntegerRefusal *r) {
    CettaDecInt b, e, m, absm, z;
    cetta_decint_init(&b);
    cetta_decint_init(&e);
    cetta_decint_init(&m);
    cetta_decint_init(&absm);
    cetta_decint_init(&z);
    Atom *result = NULL;
    bool ok = true;
    if (!integer_arg(args[0], &b) || !integer_arg(args[1], &e) || !integer_arg(args[2], &m)) {
        result = integer_expects(r, "expected integers");
        goto done;
    }
    if (cetta_decint_sign(&m) == 0) {
        result = integer_expects(r, "expected a nonzero modulus");
        goto done;
    }
    ok = cetta_decint_abs(&absm, &m) && cetta_decint_fdivmod(NULL, &b, &b, &absm);
    if (ok && cetta_decint_sign(&e) < 0) {
        bool invertible = integer_inverse_mod(&b, &b, &absm, &ok);
        if (ok && !invertible) {
            result = integer_expects(r, "expected a base invertible for the modulus");
            goto done;
        }
        ok = ok && cetta_decint_neg(&e, &e);
    }
    /* Square and multiply over the exponent's bits, high to low. */
    uint32_t *bits = NULL;
    size_t words = 0u;
    ok = ok && cetta_decint_words(&e, &bits, &words) &&
         cetta_decint_set_i64(&z, 1) && cetta_decint_fdivmod(NULL, &z, &z, &absm);
    for (size_t k = words; ok && k-- > 0u;)
        for (int bit = 31; ok && bit >= 0; bit--) {
            ok = cetta_decint_mul(&z, &z, &z) && cetta_decint_fdivmod(NULL, &z, &z, &absm);
            if (ok && (bits[k] >> bit & 1u))
                ok = cetta_decint_mul(&z, &z, &b) && cetta_decint_fdivmod(NULL, &z, &z, &absm);
        }
    free(bits);
    if (ok && cetta_decint_sign(&m) < 0 && cetta_decint_sign(&z) != 0)
        ok = cetta_decint_add(&z, &z, &m);
    if (ok)
        result = cetta_decint_atom(a, &z);
done:
    cetta_decint_free(&b);
    cetta_decint_free(&e);
    cetta_decint_free(&m);
    cetta_decint_free(&absm);
    cetta_decint_free(&z);
    return result;
}

/* The digits of x's magnitude in a base from 2 to 36, lower case. */
static Atom *integer_digits(Arena *a, Atom *const *args, CettaIntegerRefusal *r) {
    CettaDecInt x;
    cetta_decint_init(&x);
    Atom *base_atom = args[1];
    if (!integer_arg(args[0], &x) || !base_atom || base_atom->kind != ATOM_GROUNDED ||
        base_atom->ground.gkind != GV_INT || base_atom->ground.ival < 2 ||
        base_atom->ground.ival > 36) {
        cetta_decint_free(&x);
        return integer_expects(r, "expected an integer and a base from 2 to 36");
    }
    uint32_t base = (uint32_t)base_atom->ground.ival;
    static const char alphabet[] = "0123456789abcdefghijklmnopqrstuvwxyz";
    CettaDecInt q, d, rem;
    cetta_decint_init(&q);
    cetta_decint_init(&d);
    cetta_decint_init(&rem);
    bool ok = cetta_decint_abs(&q, &x) && cetta_decint_set_i64(&d, (int64_t)base);
    /* Digits low to high, then reversed. */
    size_t cap = 16u, n = 0u;
    char *text = malloc(cap);
    ok = ok && text;
    do {
        ok = ok && cetta_decint_fdivmod(&q, &rem, &q, &d);
        if (!ok)
            break;
        int64_t digit = 0;
        (void)cetta_decint_fits_i64(&rem, &digit);
        if (n + 1u >= cap) {
            char *grown = realloc(text, cap * 2u);
            if (!grown) {
                ok = false;
                break;
            }
            text = grown;
            cap *= 2u;
        }
        text[n++] = alphabet[digit];
    } while (cetta_decint_sign(&q) != 0);
    Atom *result = NULL;
    if (ok) {
        for (size_t i = 0, j = n - 1u; i < j; i++, j--) {
            char c = text[i];
            text[i] = text[j];
            text[j] = c;
        }
        text[n] = '\0';
        result = atom_string(a, text);
    }
    free(text);
    cetta_decint_free(&x);
    cetta_decint_free(&q);
    cetta_decint_free(&d);
    cetta_decint_free(&rem);
    return result;
}

#endif /* CETTA_BUILD_WITH_GMP */

static const CettaIntegerNative integer_natives[] = {
    {"and", 2u, integer_and},
    {"or", 2u, integer_or},
    {"xor", 2u, integer_xor},
    {"not", 1u, integer_not},
    {"shift-left", 2u, integer_shift_left},
    {"shift-right", 2u, integer_shift_right},
    {"bit-length", 1u, integer_bit_length},
    {"bit-count", 1u, integer_bit_count},
    {"pow-mod", 3u, integer_pow_mod},
    {"digits", 2u, integer_digits},
};

const CettaIntegerNative *cetta_integer_native(const char *name) {
    if (!name)
        return NULL;
    for (size_t k = 0; k < sizeof(integer_natives) / sizeof(integer_natives[0]); k++)
        if (strcmp(integer_natives[k].name, name) == 0)
            return &integer_natives[k];
    return NULL;
}
