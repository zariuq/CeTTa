#ifndef CETTA_DECIMAL_INTEGER_H
#define CETTA_DECIMAL_INTEGER_H

#include "atom.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

/* Integers of any size, exactly, without GMP: a sign and a magnitude in
 * limbs of nine decimal digits, least significant first, so that a big
 * integer's decimal text, the form a build without GMP keeps it in, reads
 * and writes in linear time.  Arithmetic is schoolbook: addition,
 * subtraction, multiplication, floor division with its remainder, powers;
 * the magnitude in 32-bit words for the bitwise operations, which read an
 * integer as a two's complement bit string extended without end.
 *
 * A value owns its limbs: initialize it, free it.  An operation writes its
 * result into `out`, which may be one of its operands; it answers false
 * only when memory runs out, leaving `out` unchanged. */

typedef struct {
    uint32_t *limb; /* base 10^9, least significant first, no leading zero limb */
    size_t len;     /* 0 for zero */
    bool neg;       /* never for zero */
} CettaDecInt;

void cetta_decint_init(CettaDecInt *x);
void cetta_decint_free(CettaDecInt *x);
bool cetta_decint_set_i64(CettaDecInt *x, int64_t v);
bool cetta_decint_set(CettaDecInt *x, const CettaDecInt *v);
/* Decimal text with an optional sign; false when the text is not one. */
bool cetta_decint_set_text(CettaDecInt *x, const char *text);
/* Its decimal text, allocated with malloc. */
char *cetta_decint_text(const CettaDecInt *x);
bool cetta_decint_fits_i64(const CettaDecInt *x, int64_t *out);
int cetta_decint_sign(const CettaDecInt *x);
int cetta_decint_cmp(const CettaDecInt *a, const CettaDecInt *b);

bool cetta_decint_neg(CettaDecInt *out, const CettaDecInt *a);
bool cetta_decint_abs(CettaDecInt *out, const CettaDecInt *a);
bool cetta_decint_add(CettaDecInt *out, const CettaDecInt *a, const CettaDecInt *b);
bool cetta_decint_sub(CettaDecInt *out, const CettaDecInt *a, const CettaDecInt *b);
bool cetta_decint_mul(CettaDecInt *out, const CettaDecInt *a, const CettaDecInt *b);
/* The floor quotient and its remainder (the remainder takes the divisor's
 * sign); either output may be NULL.  b must not be zero. */
bool cetta_decint_fdivmod(CettaDecInt *q, CettaDecInt *r,
                          const CettaDecInt *a, const CettaDecInt *b);
bool cetta_decint_pow(CettaDecInt *out, const CettaDecInt *a, uint64_t e);
/* a times two to the n; a divided by two to the n, rounded down. */
bool cetta_decint_mul_2exp(CettaDecInt *out, const CettaDecInt *a, uint64_t n);
bool cetta_decint_fdiv_2exp(CettaDecInt *out, const CettaDecInt *a, uint64_t n);
/* The magnitude modulo m (m at least 1, below two to the 63). */
uint64_t cetta_decint_mod_u64(const CettaDecInt *a, uint64_t m);

/* The magnitude in 32-bit words, least significant first, without leading
 * zero words (none for zero); the words are allocated with malloc. */
bool cetta_decint_words(const CettaDecInt *a, uint32_t **words, size_t *count);
bool cetta_decint_set_words(CettaDecInt *x, const uint32_t *words, size_t count,
                            bool neg);
/* The bits of the magnitude (0 for 0). */
bool cetta_decint_bit_length(const CettaDecInt *a, uint64_t *bits);

typedef enum {
    CETTA_DECINT_AND,
    CETTA_DECINT_OR,
    CETTA_DECINT_XOR,
} CettaDecIntBitOp;
/* a and b as two's complement bit strings extended without end. */
bool cetta_decint_bitwise(CettaDecInt *out, CettaDecIntBitOp op,
                          const CettaDecInt *a, const CettaDecInt *b);

/* The truncated quotient and remainder (the remainder takes the dividend's
 * sign), and the ceiling quotient and remainder; b must not be zero. */
bool cetta_decint_tdivmod(CettaDecInt *q, CettaDecInt *r,
                          const CettaDecInt *a, const CettaDecInt *b);
bool cetta_decint_cdivmod(CettaDecInt *q, CettaDecInt *r,
                          const CettaDecInt *a, const CettaDecInt *b);
/* The greatest common divisor of |a| and |b|; 0 for two zeros. */
bool cetta_decint_gcd(CettaDecInt *out, const CettaDecInt *a, const CettaDecInt *b);
/* The floor of the square root of a, a at least 0; *exact (when asked)
 * says whether a is its square. */
bool cetta_decint_sqrt(CettaDecInt *out, const CettaDecInt *a, bool *exact);
/* The n-th root of a truncated toward zero, n at least 1 (a negative a only
 * for an odd n), as GMP's mpz_root gives it; *exact (when asked) says
 * whether a is the root's n-th power. */
bool cetta_decint_root(CettaDecInt *out, const CettaDecInt *a, uint64_t n, bool *exact);
/* The double of a, rounded toward zero, as GMP's mpz_get_d rounds it. */
double cetta_decint_get_d(const CettaDecInt *a);
/* The integer part of a finite double d, toward zero. */
bool cetta_decint_set_d(CettaDecInt *x, double d);

/* Rationals: a numerator and a positive denominator in lowest terms.  A
 * value owns both; operations write `out`, which may be an operand, and
 * answer false only when memory runs out or a divisor is zero. */
typedef struct {
    CettaDecInt num;
    CettaDecInt den;
} CettaDecRat;

void cetta_decrat_init(CettaDecRat *q);  /* 0 */
void cetta_decrat_free(CettaDecRat *q);
/* Lowest terms with a positive denominator; false for a zero one. */
bool cetta_decrat_canonicalize(CettaDecRat *q);
bool cetta_decrat_set_int(CettaDecRat *q, const CettaDecInt *n);
/* "N/D", either term with a sign, D not zero. */
bool cetta_decrat_set_text(CettaDecRat *q, const char *text);
/* A finite double, exactly. */
bool cetta_decrat_set_d(CettaDecRat *q, double d);
bool cetta_decrat_neg(CettaDecRat *out, const CettaDecRat *a);
bool cetta_decrat_add(CettaDecRat *out, const CettaDecRat *a, const CettaDecRat *b);
bool cetta_decrat_sub(CettaDecRat *out, const CettaDecRat *a, const CettaDecRat *b);
bool cetta_decrat_mul(CettaDecRat *out, const CettaDecRat *a, const CettaDecRat *b);
bool cetta_decrat_div(CettaDecRat *out, const CettaDecRat *a, const CettaDecRat *b);
int cetta_decrat_sign(const CettaDecRat *q);
int cetta_decrat_cmp(const CettaDecRat *a, const CettaDecRat *b);
/* Its floor, ceiling and integer part toward zero. */
bool cetta_decrat_floor(CettaDecInt *out, const CettaDecRat *q);
bool cetta_decrat_ceil(CettaDecInt *out, const CettaDecRat *q);
bool cetta_decrat_trunc(CettaDecInt *out, const CettaDecRat *q);
/* The double of q, rounded toward zero, as GMP's mpq_get_d rounds it. */
double cetta_decrat_get_d(const CettaDecRat *q);
/* "N/D" in lowest terms, allocated with malloc. */
char *cetta_decrat_text(const CettaDecRat *q);
/* ── as atoms ──
 * The arithmetic above reads and makes no atom, so it links without the
 * atom layer; these read and make the atoms of numbers. */

/* A machine integer, or a big integer's decimal text. */
static inline bool cetta_decint_set_atom(CettaDecInt *x, const Atom *a) {
    if (!a || a->kind != ATOM_GROUNDED)
        return false;
    if (a->ground.gkind == GV_INT)
        return cetta_decint_set_i64(x, a->ground.ival);
    if (a->ground.gkind == GV_BIGINT)
        return cetta_decint_set_text(x, atom_bigint_cstr(a));
    return false;
}

/* The integer as an atom: a machine integer when it fits, else a big
 * integer of its decimal text. */
static inline Atom *cetta_decint_atom(Arena *a, const CettaDecInt *x) {
    int64_t small;
    if (cetta_decint_fits_i64(x, &small))
        return atom_int(a, small);
    char *text = cetta_decint_text(x);
    if (!text)
        return NULL;
    Atom *result = atom_bigint(a, text);
    free(text);
    return result;
}

/* A machine integer, a big integer or a rational atom. */
static inline bool cetta_decrat_set_atom(CettaDecRat *q, const Atom *a) {
    if (a && a->kind == ATOM_GROUNDED && a->ground.gkind == GV_RATIONAL)
        return cetta_decrat_set_text(q, atom_rational_cstr(a));
    return cetta_decint_set_atom(&q->num, a) && cetta_decint_set_i64(&q->den, 1);
}

/* An integer atom when the denominator is 1, else a rational atom. */
static inline Atom *cetta_decrat_atom(Arena *a, const CettaDecRat *q) {
    if (q->den.len == 1u && q->den.limb[0] == 1u)
        return cetta_decint_atom(a, &q->num);
    char *text = cetta_decrat_text(q);
    Atom *out = text ? atom_rational(a, text) : NULL;
    free(text);
    return out;
}

#endif /* CETTA_DECIMAL_INTEGER_H */
