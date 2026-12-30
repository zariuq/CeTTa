#include "activation.h"
#include <errno.h>
#include <fenv.h>
#include "decimal_integer.h"
#include "exact_integer.h"
#include "big_integer.h"
#include "numeric_bounds.h"

/* Evaluate to a register. Only an escaping result or an error culprit
 * needs storage in the caller's term representation. */
typedef struct {
    GroundedKind kind;
    union {
        int64_t integer;
        double floating;
        Atom *big; /* a large integer or a fraction */
    } as;
} Number;
static bool whole(Number *out, int64_t i) {
    *out = (Number){.kind = GV_INT, .as.integer = i};
    return true;
}
static bool floating(Number *out, double f) {
    *out = (Number){.kind = GV_FLOAT, .as.floating = f};
    return true;
}
static bool integral(Number x) {
    return x.kind == GV_INT;
}
static bool number_atom(Atom *a, Number *out) {
    if (!a || a->kind != ATOM_GROUNDED)
        return false;
    switch (a->ground.gkind) {
    case GV_INT: return whole(out, a->ground.ival);
    case GV_FLOAT: return floating(out, a->ground.fval);
    case GV_BIGINT:
    case GV_RATIONAL: *out = (Number){.kind = a->ground.gkind, .as.big = a}; return true;
    default: return false;
    }
}
static Name digits(Number x) {
    Name text = x.kind == GV_BIGINT ? atom_bigint_cstr(x.as.big) : atom_rational_cstr(x.as.big);
    if (!text)
        pl_exhausted();
    return text;
}
static bool load_ratio(CettaDecRat *q, Number x) {
    switch (x.kind) {
    case GV_INT:
        return cetta_decint_set_i64(&q->num, x.as.integer) && cetta_decint_set_i64(&q->den, 1);
    case GV_FLOAT: return cetta_decrat_set_d(q, x.as.floating);
    default: return cetta_decrat_set_atom(q, x.as.big);
    }
}
/* A fraction as a float, rounded once. The quotient has more bits than a
 * float; its last bit records that something remained. */
static double fraction(Number x) {
    CettaDecRat q;
    CettaDecInt rest;
    cetta_decrat_init(&q);
    cetta_decint_init(&rest);
    if (!load_ratio(&q, x))
        pl_exhausted();
    uint64_t above, below;
    if (!cetta_decint_bit_length(&q.num, &above) || !cetta_decint_bit_length(&q.den, &below))
        pl_exhausted();
    int64_t shift = (int64_t)below - (int64_t)above + 64;
    bool ok = shift >= 0 ? cetta_decint_mul_2exp(&q.num, &q.num, (uint64_t)shift)
                         : cetta_decint_mul_2exp(&q.den, &q.den, (uint64_t)-shift);
    uint32_t *words = NULL;
    size_t n = 0;
    if (!ok || !cetta_decint_tdivmod(&q.num, &rest, &q.num, &q.den) ||
        !cetta_decint_words(&q.num, &words, &n))
        pl_exhausted();
    long double value = 0;
    if (cetta_decint_sign(&rest))
        words[0] |= 1;
    /* The quotient has 64 or 65 bits. A long double holds 64 of them. */
    if (n > 2) {
        words[0] = words[0] >> 1 | words[1] << 31 | (words[0] & 1);
        words[1] = words[1] >> 1 | UINT32_C(1) << 31;
        --shift;
    }
    value = (long double)((uint64_t)words[1] << 32 | words[0]);
    free(words);
    if (cetta_decint_sign(&q.num) < 0)
        value = -value;
    cetta_decint_free(&rest);
    cetta_decrat_free(&q);
    return (double)ldexpl(value, (int)(-shift));
}
static double numeric(Number x) {
    if (x.kind == GV_BIGINT) {
        Name decimal = digits(x);
        double value = strtod(decimal, NULL);
        /* In a directed mode strtod may saturate at the largest finite
         * number. SWI overflows in every direction once the integer
         * itself needs an exponent outside the floating point range. */
        if (fabs(value) == DBL_MAX) {
            if (strlen(decimal + (*decimal == '-')) > DBL_MAX_10_EXP + 1u)
                return copysign(INFINITY, value);
            CettaBigInteger integer;
            cetta_big_init(&integer);
            uint64_t bits;
            bool ok = cetta_big_set_atom(&integer, x.as.big) &&
                      cetta_big_bit_length(&integer, &bits);
            cetta_big_free(&integer);
            if (!ok)
                pl_exhausted();
            if (bits > DBL_MAX_EXP)
                return copysign(INFINITY, value);
        }
        return value;
    }
    if (x.kind == GV_RATIONAL)
        return fraction(x);
    return integral(x) ? (double)x.as.integer : x.as.floating;
}
static Term *as_cell(Pl *p, Number x) {
    if (x.kind == GV_BIGINT || x.kind == GV_RATIONAL)
        return pl_owned_leaf(p, atom_deep_copy(p->heap, x.as.big));
    return integral(x) ? integer(p, x.as.integer) : real(p, x.as.floating);
}
/* The functions of arithmetic. Those from ACOSH on belong to the SWI profile.
 * The reader of arithmetic syntax and current_arithmetic_function/1 see the
 * same signatures. */
#define FUNCTIONS(F)                                                                               \
    F(ABS, "abs", 1) F(ACOS, "acos", 1) F(AND, "/\\", 2) F(ASIN, "asin", 1) F(ATAN, "atan", 1)     \
    F(ATAN2, "atan2", 2) F(NOT, "\\", 1) F(OR, "\\/", 2) F(CEILING, "ceiling", 1)                  \
    F(COS, "cos", 1) F(DIV, "div", 2) F(QUOTIENT, "//", 2) F(RATIO, "/", 2)                        \
    F(POWER_FLOAT, "**", 2) F(EXP, "exp", 1) F(FLOAT, "float", 1)                                  \
    F(FLOAT_FRACTIONAL_PART, "float_fractional_part", 1)                                           \
    F(FLOAT_INTEGER_PART, "float_integer_part", 1) F(FLOOR, "floor", 1) F(POWER, "^", 2)           \
    F(LOG, "log", 1) F(LEFT, "<<", 2) F(MAX, "max", 2) F(MIN, "min", 2) F(MINUS, "-", 1)           \
    F(SUBTRACT, "-", 2) F(MOD, "mod", 2) F(PI, "pi", 0) F(PLUS, "+", 1) F(ADD, "+", 2)             \
    F(REM, "rem", 2) F(ROUND, "round", 1) F(RIGHT, ">>", 2) F(SIGN, "sign", 1) F(SIN, "sin", 1)    \
    F(SQRT, "sqrt", 1) F(MULTIPLY, "*", 2) F(TAN, "tan", 1) F(TRUNCATE, "truncate", 1)             \
    F(XOR, "xor", 2)                                                                               \
    F(ACOSH, "acosh", 1) F(ASINH, "asinh", 1) F(ATAN_2, "atan", 2) F(ATANH, "atanh", 1)            \
    F(CEIL, "ceil", 1) F(CMPR, "cmpr", 2) F(COPYSIGN, "copysign", 2) F(COSH, "cosh", 1)            \
    F(CPUTIME, "cputime", 0) F(DENOMINATOR, "denominator", 1) F(E, "e", 0)                         \
    F(EPSILON, "epsilon", 0) F(ERF, "erf", 1) F(ERFC, "erfc", 1) F(EVAL, "eval", 1)                \
    F(GCD, "gcd", 2) F(GETBIT, "getbit", 2) F(INF, "inf", 0) F(INTEGER, "integer", 1)              \
    F(LCM, "lcm", 2) F(LGAMMA, "lgamma", 1) F(LOG10, "log10", 1) F(LSB, "lsb", 1)                  \
    F(MAXR, "maxr", 2) F(MINR, "minr", 2) F(MSB, "msb", 1) F(NAN, "nan", 0)                        \
    F(NEXTTOWARD, "nexttoward", 2) F(NUMERATOR, "numerator", 1) F(POPCOUNT, "popcount", 1)         \
    F(POWM, "powm", 3) F(RANDOM, "random", 1) F(RANDOM_FLOAT, "random_float", 0)                   \
    F(RATIONAL, "rational", 1) F(RATIONALIZE, "rationalize", 1) F(RDIV, "rdiv", 2)                 \
    F(ROUNDTOWARD, "roundtoward", 2) F(SINH, "sinh", 1) F(TANH, "tanh", 1)
typedef enum {
    NO_FUNCTION,
#define F(code, name, arity) F_##code,
    FUNCTIONS(F)
#undef F
} Function;
static const PlSignature functions[] = {
    {NULL, 0},
#define F(code, name, arity) {name, arity},
    FUNCTIONS(F)
#undef F
};
static const PlSignature *function_at(const Pl *p, size_t i) {
    size_t n = pl_swi(p) ? sizeof(functions) / sizeof(*functions) : F_ACOSH;
    return i < n ? functions + i : NULL;
}
static Function function_of(Pl *p, Name name, unsigned arity) {
    if (arity == 2 && *name && !name[1])
        switch (*name) {
        case '+': return F_ADD;
        case '-': return F_SUBTRACT;
        case '*': return F_MULTIPLY;
        case '/': return F_RATIO;
        }
    uint64_t key = (uint64_t)(uintptr_t)name << 2 | arity;
    uint32_t code = NO_FUNCTION;
    if (arity > 3 || cetta_u64_index_find(&p->functions, key, &code))
        return (Function)code;
    const PlSignature *f;
    for (uint32_t i = 1; !code && (f = function_at(p, i)); ++i)
        if (arity == f->arity && !strcmp(name, f->name))
            code = i;
    (void)cetta_u64_index_insert(&p->functions, key, code);
    return (Function)code;
}
static bool eval_error(Pl *p, Name reason) {
    return pl_error(p, "evaluation_error", reason, NULL);
}
static bool overflow(Pl *p) {
    return eval_error(p, "int_overflow");
}
/* The flags float_undefined, float_overflow and float_zero_div let the
 * special values of IEEE 754 be answers. */
static bool undefined(Pl *p, Number *out) {
    return p->special_floats & PL_FLOAT_UNDEFINED ? floating(out, NAN) : eval_error(p, "undefined");
}
static bool zero_division(Pl *p, Number *out, double infinity) {
    return p->special_floats & PL_FLOAT_ZERO_DIV ? floating(out, infinity)
                                                 : eval_error(p, "zero_divisor");
}
static bool checked_float(Pl *p, Number *out, double value) {
    if (isnan(value))
        return undefined(p, out);
    if (isinf(value) && !(p->special_floats & PL_FLOAT_OVERFLOW))
        return eval_error(p, "float_overflow");
    if (errno == ERANGE && value == 0 && !pl_swi(p))
        return eval_error(p, "underflow");
    if (p->special_floats & PL_FLOAT_UNDERFLOW && fpclassify(value) == FP_SUBNORMAL)
        return eval_error(p, "float_underflow");
    return floating(out, pl_signed(p, value));
}
static bool whole_operand(Pl *p, Number x) {
    if (integral(x) || x.kind == GV_BIGINT)
        return true;
    if (pl_swi(p) && x.kind == GV_FLOAT && !isfinite(x.as.floating)) {
        bool none = isnan(x.as.floating);
        if (!(p->special_floats & (none ? PL_FLOAT_UNDEFINED : PL_FLOAT_OVERFLOW)))
            return eval_error(p, none ? "undefined" : "float_overflow");
    }
    return pl_type(p, "integer", as_cell(p, x));
}

/* Arithmetic comparisons and min/max compare values. Term order and
 * unification separately distinguish integers from floats. */
static int compare_wide(Number big, Number other) {
    Name a = digits(big);
    if (other.kind == GV_BIGINT)
        return cetta_bigint_compare_cstr(a, digits(other));
    if (integral(other) || fabs(other.as.floating) < 0x1p63)
        return *a == '-' ? -1 : 1;
    /* Every finite double outside the small integer range is integral. */
    char b[320];
    snprintf(b, sizeof b, "%.0f", other.as.floating);
    return cetta_bigint_compare_cstr(a, b);
}
static int compare_ratio(Number x, Number y) {
    CettaDecRat a, b;
    CettaDecInt left, right;
    cetta_decrat_init(&a);
    cetta_decrat_init(&b);
    cetta_decint_init(&left);
    cetta_decint_init(&right);
    bool made = load_ratio(&a, x) && load_ratio(&b, y) &&
                cetta_decint_mul(&left, &a.num, &b.den) && cetta_decint_mul(&right, &b.num, &a.den);
    int order = made ? cetta_decint_cmp(&left, &right) : 0;
    cetta_decrat_free(&a);
    cetta_decrat_free(&b);
    cetta_decint_free(&left);
    cetta_decint_free(&right);
    if (!made)
        pl_exhausted();
    return order;
}
static int numeric_order(Number x, Number y) {
    if (x.kind == GV_FLOAT && !isfinite(x.as.floating)) {
        if (y.kind == GV_FLOAT && !isfinite(y.as.floating))
            return (x.as.floating > y.as.floating) - (x.as.floating < y.as.floating);
        return x.as.floating > 0 ? 1 : -1;
    }
    if (y.kind == GV_FLOAT && !isfinite(y.as.floating))
        return y.as.floating > 0 ? -1 : 1;
    if (x.kind == GV_RATIONAL || y.kind == GV_RATIONAL)
        return compare_ratio(x, y);
    if (x.kind == GV_BIGINT)
        return compare_wide(x, y);
    if (y.kind == GV_BIGINT)
        return -compare_wide(y, x);
    if (integral(x)) {
        if (integral(y))
            return (x.as.integer > y.as.integer) - (x.as.integer < y.as.integer);
        return cetta_numeric_compare_int_with_double(x.as.integer, y.as.floating);
    }
    if (integral(y))
        return -cetta_numeric_compare_int_with_double(y.as.integer, x.as.floating);
    return (x.as.floating > y.as.floating) - (x.as.floating < y.as.floating);
}

/* Promotion is a property of the numeric profile. The exact operations
 * and the canonical return to a machine integer belong to CeTTa. */
static bool load_wide(CettaBigInteger *dest, Number x) {
    return integral(x) ? cetta_big_set_i64(dest, x.as.integer) : cetta_big_set_atom(dest, x.as.big);
}
/* The limit belongs to this evaluation. Never change the allocator of
 * another session. Count the same magnitude words as term_size/2. */
static uint64_t magnitude_words(uint64_t bits) {
    return bits / 64 + (bits % 64 != 0);
}
static bool integer_tripwire(Pl *p) {
    Term *limit = integer(p, (int64_t)p->max_integer_size);
    Term *reason = binary(p, "tripwire", atom(p, "max_integer_size"), limit);
    return pl_fault(p, unary(p, "resource_error", reason));
}
/* A short expression can request an arbitrarily large shift or power.
 * Test the shifted allocation including its carry word. For powers use
 * |x| >= 2^(bits-1) before evaluation, then check the exact magnitude. */
static bool exceeds_integer_size(const Pl *p, uint64_t bits, uint64_t other,
                                 Function op, int64_t exponent) {
    uint64_t room = p->max_integer_size / sizeof(uint64_t);
    uint64_t a = magnitude_words(bits), b = magnitude_words(other);
    if (a > room || b > room)
        return true;
    if (!bits)
        return false;
    if (op == F_MULTIPLY)
        return a + b > room;
    if (op == F_POWER || op == F_POWER_FLOAT)
        return bits > 1 && (__uint128_t)(bits - 1) * (uint64_t)exponent >= (__uint128_t)room * 64;
    if ((op == F_LEFT && exponent > 0) || (op == F_RIGHT && exponent < 0)) {
        uint64_t shift = exponent < 0 ? 0 - (uint64_t)exponent : (uint64_t)exponent;
        return a + shift / 64 + 1 > room;
    }
    return false;
}
static bool wide(Pl *p, Number *out, Function op, Number x, Number y) {
    bool power = op == F_POWER || op == F_POWER_FLOAT;
    bool shift = op == F_LEFT || op == F_RIGHT;
    if ((power || shift) && !integral(y)) {
        /* Every bit of the operand is shifted out, or nothing is stored. */
        bool negative = x.kind == GV_BIGINT ? *digits(x) == '-' : x.as.integer < 0;
        if (shift && (op == F_RIGHT) == (*digits(y) != '-'))
            return whole(out, negative ? -1 : 0);
        if (shift && integral(x) && !x.as.integer)
            return whole(out, 0);
        return pl_error(p, "resource_error", "stack", NULL);
    }
    CettaBigInteger a, b, z;
    cetta_big_init(&a);
    cetta_big_init(&b);
    cetta_big_init(&z);
    bool ok = load_wide(&a, x) && load_wide(&b, y);
    bool zero = false, large = false;
    uint64_t bits = 0, other = 0;
    if (ok && (power || shift || p->max_integer_size))
        ok = cetta_big_bit_length(&a, &bits);
    if (ok && p->max_integer_size)
        ok = cetta_big_bit_length(&b, &other);
    bool limited = ok && p->max_integer_size &&
                   exceeds_integer_size(p, bits, other, op, integral(y) ? y.as.integer : 0);
    ok = ok && !limited;
    if (ok && (power || shift)) {
        int64_t n = y.as.integer;
        uint64_t count = n < 0 ? 0 - (uint64_t)n : (uint64_t)n;
        bool right = shift && ((op == F_RIGHT) != (n < 0));
        /* Do not pass an unrepresentable result size to an allocator. */
        large = power ? (bits > 1 && count > CETTA_STRING_BYTES_MAX / bits)
                      : !right && bits && count > CETTA_STRING_BYTES_MAX;
        if (ok && !large)
            ok = power   ? cetta_big_pow(&z, &a, count)
                 : right ? cetta_big_fdiv_2exp(&z, &a, count)
                         : cetta_big_mul_2exp(&z, &a, count);
    } else if (ok && (op == F_AND || op == F_OR || op == F_XOR)) {
        CettaDecIntBitOp bit = op == F_AND  ? CETTA_DECINT_AND
                               : op == F_OR ? CETTA_DECINT_OR
                                            : CETTA_DECINT_XOR;
        ok = cetta_big_bitwise(&z, bit, &a, &b);
    } else if (ok) {
        CettaExactIntegerV1Operation code = op == F_ADD        ? CETTA_EXACT_INTEGER_V1_ADD
                                            : op == F_SUBTRACT ? CETTA_EXACT_INTEGER_V1_SUB
                                            : op == F_MULTIPLY ? CETTA_EXACT_INTEGER_V1_MUL
                                            : op == F_QUOTIENT ? CETTA_EXACT_INTEGER_V1_TQUOT
                                            : op == F_DIV      ? CETTA_EXACT_INTEGER_V1_FQUOT
                                            : op == F_REM      ? CETTA_EXACT_INTEGER_V1_TREM
                                                               : CETTA_EXACT_INTEGER_V1_FREM;
        zero = code >= CETTA_EXACT_INTEGER_V1_TQUOT && !cetta_big_sign(&b);
        ok = !zero && cetta_big_operation(code, &z, &a, &b);
    }
    if (ok && !large && p->max_integer_size) {
        ok = cetta_big_bit_length(&z, &bits);
        limited = ok && magnitude_words(bits) > p->max_integer_size / sizeof(uint64_t);
    }
    Atom *value = ok && !large && !limited ? cetta_big_atom(p->heap, &z) : NULL;
    cetta_big_free(&a);
    cetta_big_free(&b);
    cetta_big_free(&z);
    if (limited)
        return integer_tripwire(p);
    if (zero)
        return eval_error(p, "zero_divisor");
    if (large)
        return pl_error(p, "resource_error", "integer", NULL);
    if (!number_atom(value, out))
        pl_exhausted();
    return true;
}
static Number small(int64_t n) {
    return (Number){.kind = GV_INT, .as.integer = n};
}
/* The ISO bounded profile observes promotion as an evaluation error. */
static bool exact(Pl *p, Number *out, CettaExactIntegerV1Operation op, int64_t a, int64_t b) {
    int64_t result;
    switch (cetta_exact_integer_small(op, a, b, &result)) {
    case CETTA_EXACT_INTEGER_VALUE: return whole(out, result);
    case CETTA_EXACT_INTEGER_UNDEFINED: return eval_error(p, "zero_divisor");
    case CETTA_EXACT_INTEGER_PROMOTE: {
        static const Function operators[] = {F_ADD, F_SUBTRACT, F_MULTIPLY, F_QUOTIENT,
                                             F_DIV, F_REM,      F_MOD};
        return pl_swi(p) ? wide(p, out, operators[op], small(a), small(b)) : overflow(p);
    }
    }
    abort();
}
static bool int_power(Pl *p, Number *out, int64_t base, int64_t n) {
    int64_t result = 1;
    if (n < 0) {
        if (!base)
            return eval_error(p, "undefined");
        if (base == 1 || base == -1)
            return whole(out, n % 2 ? base : 1);
        return pl_type(p, "float", integer(p, base));
    }
    while (n) {
        if ((n & 1) && cetta_exact_integer_small(CETTA_EXACT_INTEGER_V1_MUL, result, base,
                                                 &result) != CETTA_EXACT_INTEGER_VALUE)
            return overflow(p);
        n >>= 1;
        if (n && cetta_exact_integer_small(CETTA_EXACT_INTEGER_V1_MUL, base, base, &base) !=
                     CETTA_EXACT_INTEGER_VALUE)
            return overflow(p);
    }
    return whole(out, result);
}
static bool int_op(Pl *p, Function op, Number x, Number y, Number *out) {
    if (!whole_operand(p, x) || !whole_operand(p, y))
        return false;
    bool shifts = op == F_LEFT || op == F_RIGHT;
    if (x.kind == GV_BIGINT || y.kind == GV_BIGINT || (pl_swi(p) && shifts))
        return wide(p, out, op, x, y);
    int64_t a = x.as.integer, b = y.as.integer;
    if (shifts) {
        bool left = (op == F_LEFT) != (b < 0);
        uint64_t shift = b < 0 ? 0 - (uint64_t)b : (uint64_t)b;
        if (!left)
            return whole(out, shift >= 64 ? (a < 0 ? -1 : 0) : a >> shift);
        if (!a)
            return whole(out, 0);
        if (shift >= 64)
            return overflow(p);
        __int128 z = (__int128)a * ((__int128)1 << shift);
        return z < INT64_MIN || z > INT64_MAX ? overflow(p) : whole(out, (int64_t)z);
    }
    switch (op) {
    case F_AND: return whole(out, a & b);
    case F_OR: return whole(out, a | b);
    case F_XOR: return whole(out, a ^ b);
    case F_QUOTIENT: return exact(p, out, CETTA_EXACT_INTEGER_V1_TQUOT, a, b);
    case F_DIV: return exact(p, out, CETTA_EXACT_INTEGER_V1_FQUOT, a, b);
    case F_REM: return exact(p, out, CETTA_EXACT_INTEGER_V1_TREM, a, b);
    case F_MOD: return exact(p, out, CETTA_EXACT_INTEGER_V1_FREM, a, b);
    default: abort();
    }
}

/* An operation on exact numbers, at least one of them a fraction. */
static bool ratio_too_large(const Pl *p, const CettaDecRat *q, bool *ok) {
    uint64_t num, den, room = p->max_integer_size / sizeof(uint64_t);
    *ok = cetta_decint_bit_length(&q->num, &num) && cetta_decint_bit_length(&q->den, &den);
    return *ok && (magnitude_words(num) > room || magnitude_words(den) > room);
}
static bool ratio(Pl *p, Number *out, char op, Number x, Number y) {
    CettaDecRat a, b;
    cetta_decrat_init(&a);
    cetta_decrat_init(&b);
    bool ok = load_ratio(&a, x) && load_ratio(&b, y);
    bool zero = ok && op == '/' && !cetta_decrat_sign(&b);
    bool limited = ok && p->max_integer_size &&
                   (ratio_too_large(p, &a, &ok) || (ok && ratio_too_large(p, &b, &ok)));
    if (ok && !zero && !limited)
        ok = op == '+'   ? cetta_decrat_add(&a, &a, &b)
             : op == '-' ? cetta_decrat_sub(&a, &a, &b)
             : op == '*' ? cetta_decrat_mul(&a, &a, &b)
                         : cetta_decrat_div(&a, &a, &b);
    if (ok && !zero && !limited && p->max_integer_size)
        limited = ratio_too_large(p, &a, &ok);
    Atom *value = ok && !zero && !limited ? cetta_decrat_atom(p->heap, &a) : NULL;
    cetta_decrat_free(&a);
    cetta_decrat_free(&b);
    if (limited)
        return integer_tripwire(p);
    if (zero)
        return eval_error(p, "zero_divisor");
    if (!number_atom(value, out))
        pl_exhausted();
    return true;
}
/* The flag max_rational_size limits what an operation on fractions gives. It counts
 * the words of both terms, also if the denominator is 1. */
static bool within_room(Pl *p, Number *out) {
    if (!p->ratio_room)
        return true;
    CettaDecRat q;
    uint64_t num, den;
    cetta_decrat_init(&q);
    if (!load_ratio(&q, *out) || !cetta_decint_bit_length(&q.num, &num) ||
        !cetta_decint_bit_length(&q.den, &den))
        pl_exhausted();
    cetta_decrat_free(&q);
    if ((magnitude_words(num) + magnitude_words(den)) * sizeof(uint64_t) < p->ratio_room)
        return true;
    if (p->large_ratios_float)
        return checked_float(p, out, numeric(*out));
    return pl_fault(p, unary(p, "resource_error",
                             binary(p, "tripwire", atom(p, "max_rational_size"), as_cell(p, *out))));
}
static bool is_exact(Number x) {
    return x.kind != GV_FLOAT;
}
static int exact_sign(Number x) {
    if (integral(x))
        return (x.as.integer > 0) - (x.as.integer < 0);
    return *digits(x) == '-' ? -1 : 1;
}
Term *pl_fraction(Pl *p, Name text, bool negative) {
    CettaDecRat q;
    cetta_decrat_init(&q);
    if (!cetta_decrat_set_text(&q, text) || (negative && !cetta_decrat_neg(&q, &q)))
        pl_exhausted();
    Term *t = pl_owned_leaf(p, cetta_decrat_atom(p->heap, &q));
    cetta_decrat_free(&q);
    return t;
}
/* A fraction is spelled 1r3 here and 1/3 in its atom. */
Name pl_exact_text(Pl *p, const Atom *number, Arena *pool) {
    bool integer = number->ground.gkind == GV_BIGINT;
    Name text = integer ? atom_bigint_cstr(number) : atom_rational_cstr(number);
    if (!text)
        pl_exhausted();
    if (integer)
        return text;
    char *copy = strcpy(pl_raw(pool, strlen(text) + 1), text);
    if (!pl_module_syntax(p, pl_syntax_module(p))->natural_rationals)
        *strchr(copy, '/') = 'r';
    return copy;
}
/* The standard order of SWI compares values. A float comes before the
 * exact number with the same value, and nan before every other. */
static int standard_order(const Pl *p, Number x, Number y) {
    if (!is_exact(x) && !is_exact(y))
        return pl_real_order(p, x.as.floating, y.as.floating);
    if (!is_exact(x) && isnan(x.as.floating))
        return -1;
    if (!is_exact(y) && isnan(y.as.floating))
        return 1;
    int order = numeric_order(x, y);
    return order ? order : (int)is_exact(x) - (int)is_exact(y);
}
static Number number_of(Term *t) {
    Number x;
    if (pl_tag(t) == INTEGER)
        whole(&x, pl_i64(t));
    else if (pl_tag(t) == REAL)
        floating(&x, pl_f64(t));
    else
        number_atom(pl_leaf_atom(t), &x);
    return x;
}
int pl_number_order(Pl *p, Term *a, Term *b) {
    return standard_order(p, number_of(a), number_of(b));
}
int pl_number_image_order(Pl *p, Atom *a, Atom *b) {
    Number x, y;
    number_atom(a, &x);
    number_atom(b, &y);
    return standard_order(p, x, y);
}
static bool sum_product(Pl *p, char op, Number x, Number y, Number *out) {
    if (integral(x) && integral(y)) {
        CettaExactIntegerV1Operation code = op == '+'   ? CETTA_EXACT_INTEGER_V1_ADD
                                            : op == '-' ? CETTA_EXACT_INTEGER_V1_SUB
                                                        : CETTA_EXACT_INTEGER_V1_MUL;
        return exact(p, out, code, x.as.integer, y.as.integer);
    }
    if (is_exact(x) && is_exact(y))
        return x.kind == GV_RATIONAL || y.kind == GV_RATIONAL ? ratio(p, out, op, x, y)
                                                             : wide(p, out, op == '+' ? F_ADD : op == '-' ? F_SUBTRACT : F_MULTIPLY, x, y);
    double a = numeric(x), b = numeric(y);
    errno = 0;
    return checked_float(p, out, op == '+' ? a + b : op == '-' ? a - b : a * b);
}
/* The numerator and the denominator of an exact number. */
static bool part_of_ratio(Pl *p, Number x, bool numerator, Number *out) {
    if (!is_exact(x))
        return pl_type(p, "rational", as_cell(p, x));
    if (x.kind != GV_RATIONAL) {
        *out = numerator ? x : small(1);
        return true;
    }
    CettaDecRat q;
    cetta_decrat_init(&q);
    if (!load_ratio(&q, x) ||
        !number_atom(cetta_decint_atom(p->heap, numerator ? &q.num : &q.den), out))
        pl_exhausted();
    cetta_decrat_free(&q);
    return true;
}
/* An integral float as an integer. */
static bool from_float(Pl *p, Number *out, double value) {
    if (value >= -0x1p63 && value < 0x1p63)
        return whole(out, (int64_t)value);
    if (!pl_swi(p))
        return overflow(p);
    CettaDecInt x;
    cetta_decint_init(&x);
    if (!cetta_decint_set_d(&x, value) || !number_atom(cetta_decint_atom(p->heap, &x), out))
        pl_exhausted();
    cetta_decint_free(&x);
    return true;
}
/* ISO 9.1.6.1 rounds half-way cases toward positive infinity.
 * Adding 0.5 before floor would lose the low bit near 2^52. */
static double round_integer(double x) {
    double below = floor(x);
    return x - below >= 0.5 ? below + 1.0 : below;
}
typedef enum { NOT_ROUNDING, FLOOR, CEILING, ROUND, TRUNCATE } Rounding;
static bool to_integer(Pl *p, Rounding how, Number x, Number *out) {
    if (x.kind == GV_RATIONAL) {
        CettaDecRat q, half;
        CettaDecInt i;
        cetta_decrat_init(&q);
        cetta_decint_init(&i);
        bool ok = load_ratio(&q, x);
        if (ok && how == ROUND) {
            cetta_decrat_init(&half);
            ok = cetta_decrat_set_d(&half, cetta_decrat_sign(&q) < 0 ? -0.5 : 0.5) &&
                 cetta_decrat_add(&q, &q, &half);
            cetta_decrat_free(&half);
        }
        ok = ok && (how == FLOOR     ? cetta_decrat_floor(&i, &q)
                    : how == CEILING ? cetta_decrat_ceil(&i, &q)
                                     : cetta_decrat_trunc(&i, &q));
        if (!ok || !number_atom(cetta_decint_atom(p->heap, &i), out))
            pl_exhausted();
        cetta_decint_free(&i);
        cetta_decrat_free(&q);
        return true;
    }
    if (pl_swi(p) && (is_exact(x) || !isfinite(x.as.floating))) {
        *out = x;
        return true;
    }
    if (is_exact(x))
        return pl_type(p, "float", as_cell(p, x));
    double a = x.as.floating;
    if (!isfinite(a))
        return checked_float(p, out, a);
    return from_float(p, out,
                      how == CEILING ? ceil(a)
                      : how == FLOOR ? floor(a)
                      : how == ROUND ? (pl_swi(p) ? round(a) : round_integer(a))
                                     : trunc(a));
}
/* The fraction with the least terms whose nearest float is the given one:
 * the convergents of its continued fraction approach it from both sides. */
static bool simplest_ratio(Pl *p, Number *out, double value) {
    Number x, term, before[2] = {small(0), small(1)}, last[2] = {small(1), small(0)};
    CettaDecRat q;
    cetta_decrat_init(&q);
    if (!cetta_decrat_set_d(&q, value) || !number_atom(cetta_decrat_atom(p->heap, &q), &x))
        pl_exhausted();
    cetta_decrat_free(&q);
    for (;;) {
        to_integer(p, FLOOR, x, &term);
        for (int i = 0; i < 2; i++) {
            Number product, sum;
            sum_product(p, '*', term, last[i], &product);
            sum_product(p, '+', product, before[i], &sum);
            before[i] = last[i];
            last[i] = sum;
        }
        ratio(p, out, '/', last[0], last[1]);
        if (numeric(*out) == value)
            return true;
        sum_product(p, '-', x, term, &x);
        ratio(p, &x, '/', small(1), x);
    }
}
static bool exact_value(Pl *p, bool simplest, Number x, Number *out) {
    *out = x;
    if (is_exact(x))
        return true;
    if (!isfinite(x.as.floating))
        return eval_error(p, isnan(x.as.floating) ? "undefined" : "rational_overflow");
    if (simplest && x.as.floating)
        return simplest_ratio(p, out, x.as.floating);
    CettaDecRat q;
    cetta_decrat_init(&q);
    if (!cetta_decrat_set_d(&q, x.as.floating) ||
        !number_atom(cetta_decrat_atom(p->heap, &q), out))
        pl_exhausted();
    cetta_decrat_free(&q);
    return true;
}
/* The binary digits of an integer that is not negative. */
typedef struct {
    uint32_t *words, local[2];
    size_t n;
} Bits;
static void open_bits(Bits *bits, Number x) {
    bits->words = bits->local;
    if (integral(x)) {
        bits->local[0] = (uint32_t)x.as.integer;
        bits->local[1] = (uint32_t)((uint64_t)x.as.integer >> 32);
        bits->n = 2;
        return;
    }
    CettaDecInt i;
    cetta_decint_init(&i);
    if (!cetta_decint_set_atom(&i, x.as.big) || !cetta_decint_words(&i, &bits->words, &bits->n))
        pl_exhausted();
    cetta_decint_free(&i);
}
static void close_bits(Bits *bits) {
    if (bits->words != bits->local)
        free(bits->words);
}
/* An integer's digits in another radix. */
void pl_radix_text(Pl *p, PlText *out, Term *t, unsigned radix, bool capitals) {
    Number x = number_of(t);
    if (exact_sign(x) < 0) {
        pl_put(out, "-", 1);
        sum_product(p, '-', small(0), x, &x);
    }
    Bits bits;
    open_bits(&bits, x);
    size_t start = out->len, n = bits.n;
    while (n && !bits.words[n - 1])
        n--;
    do {
        uint64_t rest = 0;
        for (size_t i = n; i; i--) {
            rest = rest << 32 | bits.words[i - 1];
            bits.words[i - 1] = (uint32_t)(rest / radix);
            rest %= radix;
        }
        pl_put(out, (capitals ? "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"
                              : "0123456789abcdefghijklmnopqrstuvwxyz") + rest, 1);
        while (n && !bits.words[n - 1])
            n--;
    } while (n);
    close_bits(&bits);
    for (size_t i = start, j = out->len - 1; i < j; i++, j--) {
        char c = out->bytes[i];
        out->bytes[i] = out->bytes[j];
        out->bytes[j] = c;
    }
}
static bool bit_function(Pl *p, Function op, Number x, Number *out) {
    if (!whole_operand(p, x))
        return false;
    bool count = op == F_POPCOUNT;
    if (exact_sign(x) < !count)
        return pl_domain(p, count ? "not_less_than_zero" : "not_less_than_one", as_cell(p, x));
    Bits bits;
    open_bits(&bits, x);
    int64_t result = 0;
    if (count) {
        for (size_t i = 0; i < bits.n; i++)
            result += __builtin_popcount(bits.words[i]);
    } else {
        size_t i = op == F_MSB ? bits.n - 1 : 0;
        while (!bits.words[i])
            i += op == F_MSB ? -1 : 1;
        result = 32 * (int64_t)i +
                 (op == F_MSB ? 31 - __builtin_clz(bits.words[i]) : __builtin_ctz(bits.words[i]));
    }
    close_bits(&bits);
    return whole(out, result);
}
static bool random_integer(Pl *p, Number bound, Number *out) {
    if (bound.kind == GV_FLOAT && bound.as.floating == trunc(bound.as.floating) &&
        isfinite(bound.as.floating) && !from_float(p, &bound, bound.as.floating))
        return false;
    if (!whole_operand(p, bound))
        return false;
    if (exact_sign(bound) <= 0)
        return pl_domain(p, "not_less_than_one", as_cell(p, bound));
    if (integral(bound))
        return whole(out, pl_random_between(p, 0, bound.as.integer - 1));
    /* Draw as many bits as the bound has until the number is below it. */
    Bits bits;
    open_bits(&bits, bound);
    uint32_t top = bits.words[bits.n - 1];
    do {
        for (size_t i = 0; i < bits.n; i++)
            bits.words[i] = (uint32_t)pl_random_between(p, 0, UINT32_MAX);
        bits.words[bits.n - 1] >>= __builtin_clz(top);
        size_t n = bits.n;
        while (n && !bits.words[n - 1])
            --n;
        CettaDecInt i;
        cetta_decint_init(&i);
        if (!cetta_decint_set_words(&i, bits.words, n, false) ||
            !number_atom(cetta_decint_atom(p->heap, &i), out))
            pl_exhausted();
        cetta_decint_free(&i);
    } while (numeric_order(*out, bound) >= 0);
    close_bits(&bits);
    return true;
}
static double log_gamma(double x) {
    return x <= 0 ? INFINITY : lgamma(x);
}
/* The SWI arithmetic contract for transcendental functions evaluates
 * the library function to nearest and steps one representable number
 * towards the requested bound. The step is made on the signed result.
 * The elementary operations and sqrt use hardware rounding directly. */
static int nearest_libm(const Pl *p) {
    int direction = pl_swi(p) ? fegetround() : FE_TONEAREST;
    if (direction != FE_TONEAREST)
        fesetround(FE_TONEAREST);
    return direction;
}
static double restore_bound(int direction, double value) {
    if (direction == FE_TONEAREST)
        return value;
    fesetround(direction);
    if (!isfinite(value))
        return value;
    double toward = direction == FE_UPWARD ? INFINITY : direction == FE_DOWNWARD ? -INFINITY : 0.0;
    return nextafter(value, toward);
}
static bool float_value(Pl *p, Number *out, double (*f)(double), Number x) {
    double a = numeric(x);
    if (f == sqrt || f == asinh || f == acosh || f == atanh || f == erfc)
        return checked_float(p, out, f(a));
    int direction = nearest_libm(p);
    double result = restore_bound(direction, f(a));
    if (direction != FE_TONEAREST) {
        if ((f == sin || f == cos || f == tanh || f == erf) && fabs(result) > 1.0)
            result = copysign(1.0, result);
        if (f == cosh && result < 1.0)
            result = 1.0;
        if (f == exp && result < 0.0)
            result = 0.0;
    }
    return checked_float(p, out, result);
}
static bool unary_value(Pl *p, Function op, Number x, Number *out) {
    errno = 0;
    switch (op) {
    case F_PLUS:
    case F_EVAL: *out = x; return true;
    case F_MINUS:
    case F_ABS:
        if (!is_exact(x)) {
            /* No sign changes what is not a number. */
            double a = x.as.floating;
            return floating(out, isnan(a) ? a : op == F_MINUS ? pl_signed(p, -a) : fabs(a));
        }
        if (op == F_MINUS || exact_sign(x) < 0)
            return sum_product(p, '-', small(0), x, out);
        *out = x;
        return true;
    case F_SIGN: {
        if (is_exact(x))
            return whole(out, exact_sign(x));
        double a = x.as.floating;
        return floating(out, isnan(a) ? a : (a > 0) - (a < 0));
    }
    case F_NOT:
        if (!whole_operand(p, x))
            return false;
        return integral(x) ? whole(out, ~x.as.integer) : wide(p, out, F_XOR, x, small(-1));
    case F_FLOAT:
        return is_exact(x) || !pl_swi(p) ? checked_float(p, out, numeric(x))
                                         : floating(out, x.as.floating);
    case F_FLOOR: return to_integer(p, FLOOR, x, out);
    case F_CEILING:
    case F_CEIL: return to_integer(p, CEILING, x, out);
    case F_ROUND:
    case F_INTEGER: return to_integer(p, ROUND, x, out);
    case F_TRUNCATE: return to_integer(p, TRUNCATE, x, out);
    case F_FLOAT_INTEGER_PART:
    case F_FLOAT_FRACTIONAL_PART: {
        bool fractional = op == F_FLOAT_FRACTIONAL_PART;
        if (is_exact(x)) {
            Number part;
            if (!pl_swi(p))
                return pl_type(p, "float", as_cell(p, x));
            to_integer(p, TRUNCATE, x, &part);
            *out = part;
            return !fractional || sum_product(p, '-', x, part, out);
        }
        double whole_part;
        double remainder = modf(x.as.floating, &whole_part);
        return checked_float(p, out, fractional ? remainder : whole_part);
    }
    case F_MSB:
    case F_LSB:
    case F_POPCOUNT: return bit_function(p, op, x, out);
    case F_NUMERATOR:
    case F_DENOMINATOR: return part_of_ratio(p, x, op == F_NUMERATOR, out);
    case F_RATIONAL:
    case F_RATIONALIZE: return exact_value(p, op == F_RATIONALIZE, x, out);
    case F_RANDOM: return random_integer(p, x, out);
    case F_LOG:
        return numeric(x) == 0 && !pl_swi(p) ? eval_error(p, "undefined")
                                             : float_value(p, out, log, x);
    case F_SIN: return float_value(p, out, sin, x);
    case F_COS: return float_value(p, out, cos, x);
    case F_TAN: return float_value(p, out, tan, x);
    case F_ATAN: return float_value(p, out, atan, x);
    case F_ASIN: return float_value(p, out, asin, x);
    case F_ACOS: return float_value(p, out, acos, x);
    case F_EXP: return float_value(p, out, exp, x);
    case F_SQRT: return float_value(p, out, sqrt, x);
    case F_SINH: return float_value(p, out, sinh, x);
    case F_COSH: return float_value(p, out, cosh, x);
    case F_TANH: return float_value(p, out, tanh, x);
    case F_ASINH: return float_value(p, out, asinh, x);
    case F_ACOSH: return float_value(p, out, acosh, x);
    case F_ATANH: return float_value(p, out, atanh, x);
    case F_LOG10: return float_value(p, out, log10, x);
    case F_ERF: return float_value(p, out, erf, x);
    case F_ERFC: return float_value(p, out, erfc, x);
    case F_LGAMMA: return float_value(p, out, log_gamma, x);
    default: abort();
    }
}

/* A float raised to an integer exponent that is no float keeps the
 * exponent's parity, even beyond 2^53. */
static bool float_power(Pl *p, double a, Number y, Number *out) {
    bool odd = integral(y) ? y.as.integer & 1
                           : y.kind == GV_BIGINT && (digits(y)[strlen(digits(y)) - 1] & 1);
    bool negate = false;
    if (y.kind == GV_RATIONAL && a < 0) {
        /* In a reduced fraction the denominator decides whether a
         * real root exists. The numerator decides the result's sign. */
        Name parts = digits(y);
        if (parts[strlen(parts) - 1] & 1) {
            negate = parts[strcspn(parts, "r/") - 1] & 1;
            a = -a;
        }
    }
    int direction = pl_swi(p) ? fegetround() : FE_TONEAREST;
    /* As a function of its exponent, a^x is decreasing below one.
     * Negating the result reverses monotonicity once more. */
    bool reverse = y.kind == GV_RATIONAL && ((a < 1.0) != negate) &&
                   (direction == FE_UPWARD || direction == FE_DOWNWARD);
    if (reverse)
        fesetround(direction == FE_UPWARD ? FE_DOWNWARD : FE_UPWARD);
    double b = numeric(y);
    if (reverse)
        fesetround(direction);
    if (a == 0 && b < 0)
        return pl_swi(p) ? zero_division(p, out, pow(a, b)) : eval_error(p, "undefined");
    if (a == 1.0 && y.kind != GV_RATIONAL)
        return floating(out, 1.0);
    if (is_exact(y) && y.kind != GV_RATIONAL && fabs(b) >= 0x1p53) {
        long double exponent = integral(y) ? (long double)y.as.integer : (long double)b;
        long double magnitude = powl(fabsl((long double)a), exponent);
        double result = (double)magnitude;
        if (magnitude != 0 && result == 0 && !pl_swi(p))
            return eval_error(p, "underflow");
        return checked_float(p, out, signbit(a) && odd ? -result : result);
    }
    direction = nearest_libm(p);
    double result = pow(a, b);
    return checked_float(p, out, restore_bound(direction, negate ? -result : result));
}
/* An exact number to an integer power, by powers of its two terms. */
static bool ratio_power(Pl *p, Number x, int64_t n, Number *out) {
    if (n >= 0 && x.kind != GV_RATIONAL)
        return wide(p, out, F_POWER, x, small(n));
    Number num, den, a, b;
    part_of_ratio(p, x, true, &num);
    part_of_ratio(p, x, false, &den);
    if (n == INT64_MIN)
        return pl_error(p, "resource_error", "stack", NULL);
    Number count = small(n < 0 ? -n : n);
    return wide(p, &a, F_POWER, num, count) && wide(p, &b, F_POWER, den, count) &&
           (n < 0 ? ratio(p, out, '/', b, a) : ratio(p, out, '/', a, b));
}
/* The exact root of an exact number, if it has one. */
static bool exact_root(Pl *p, Number x, uint64_t n, Number *out) {
    CettaDecRat q;
    bool num = false, den = false;
    cetta_decrat_init(&q);
    if (!load_ratio(&q, x) || !cetta_decint_root(&q.num, &q.num, n, &num) ||
        !cetta_decint_root(&q.den, &q.den, n, &den) ||
        (num && den && !number_atom(cetta_decrat_atom(p->heap, &q), out)))
        pl_exhausted();
    cetta_decrat_free(&q);
    return num && den;
}
static bool swi_power(Pl *p, Number x, Number y, Number *out) {
    if (is_exact(y) ? !exact_sign(y) : !y.as.floating)
        return whole(out, 1);
    if (integral(x) && x.as.integer == 1)
        return whole(out, 1);
    double exponent = numeric(y);
    if (integral(x) && !x.as.integer && !isnan(exponent))
        return exponent < 0 ? zero_division(p, out, INFINITY) : whole(out, 0);
    if (!is_exact(x) || !is_exact(y))
        return float_power(p, numeric(x), y, out);
    if (y.kind == GV_BIGINT && integral(x) && x.as.integer == -1)
        return whole(out, digits(y)[strlen(digits(y)) - 1] & 1 ? -1 : 1);
    if (y.kind == GV_BIGINT)
        return pl_error(p, "resource_error", "stack", NULL);
    if (y.kind == GV_RATIONAL) {
        Number root, num, den;
        part_of_ratio(p, y, true, &num);
        part_of_ratio(p, y, false, &den);
        if (exact_sign(x) < 0 && !(integral(den) && den.as.integer & 1))
            return undefined(p, out);
        if (integral(den) && integral(num) && exact_root(p, x, (uint64_t)den.as.integer, &root))
            return ratio_power(p, root, num.as.integer, out);
        return float_power(p, numeric(x), y, out);
    }
    if (y.as.integer < 0 && x.kind != GV_RATIONAL && !p->prefer_rationals) {
        if (integral(x) && x.as.integer == -1)
            return whole(out, y.as.integer & 1 ? -1 : 1);
        return float_power(p, numeric(x), y, out);
    }
    return ratio_power(p, x, y.as.integer, out);
}
static bool quotient(Pl *p, Number x, Number y, Number *out) {
    double a = numeric(x), b = numeric(y);
    if (!pl_swi(p)) {
        errno = 0;
        return b ? checked_float(p, out, a / b) : eval_error(p, "zero_divisor");
    }
    if (is_exact(x) && is_exact(y)) {
        if (!exact_sign(y) && !exact_sign(x) && p->special_floats & PL_FLOAT_UNDEFINED)
            return floating(out, NAN);
        if (!exact_sign(y) && exact_sign(x))
            return zero_division(p, out, copysign(INFINITY, a));
        if (x.kind == GV_RATIONAL || y.kind == GV_RATIONAL || !exact_sign(y) ||
            (p->prefer_rationals && !p->iso))
            return ratio(p, out, '/', x, y);
        Number rest;
        if (!p->iso && int_op(p, F_REM, x, y, &rest) && integral(rest) && !rest.as.integer)
            return int_op(p, F_QUOTIENT, x, y, out);
        if (isinf(a) || isinf(b))
            return checked_float(p, out, INFINITY);
    }
    if (is_exact(x) && isinf(b))
        return whole(out, 0);
    if (!b)
        return !a || isnan(a) ? undefined(p, out) : zero_division(p, out, a / b);
    return checked_float(p, out, a / b);
}
/* SWI compares an exact number with a float as two floats. */
static int value_order(bool swi, Number x, Number y) {
    if (!swi || is_exact(x) == is_exact(y))
        return numeric_order(x, y);
    double a = numeric(x), b = numeric(y);
    return (a > b) - (a < b);
}
/* Of an exact number and a float with the same value max and min give the
 * float, maxr and minr the exact number. -0.0 is below 0. */
static bool extremum(Function op, Number x, Number y, bool swi, Number *out) {
    bool greatest = op == F_MAX || op == F_MAXR, prefer_exact = op == F_MAXR || op == F_MINR;
    bool undefined_x = !is_exact(x) && isnan(x.as.floating);
    if (undefined_x || (!is_exact(y) && isnan(y.as.floating))) {
        *out = undefined_x != prefer_exact ? x : y;
        return true;
    }
    int order = value_order(swi && !prefer_exact, x, y);
    if (!order && swi) {
        bool below_x = !is_exact(x) && !x.as.floating && signbit(x.as.floating);
        bool below_y = !is_exact(y) && !y.as.floating && signbit(y.as.floating);
        if (is_exact(x) != is_exact(y) && (prefer_exact || below_x == below_y)) {
            *out = is_exact(x) == prefer_exact ? x : y;
            return true;
        }
        order = (int)below_y - (int)below_x;
    }
    *out = (greatest ? order >= 0 : order <= 0) ? x : y;
    return true;
}
static bool common(Pl *p, bool divisor, Number x, Number y, Number *out) {
    if (!whole_operand(p, x) || !whole_operand(p, y))
        return false;
    if (!divisor && (!exact_sign(x) || !exact_sign(y)))
        return whole(out, 0);
    CettaBigInteger a, b, g;
    cetta_big_init(&a);
    cetta_big_init(&b);
    cetta_big_init(&g);
    bool ok = load_wide(&a, x) && load_wide(&b, y) && cetta_big_gcd(&g, &a, &b);
    if (!divisor)
        ok = ok && cetta_big_operation(CETTA_EXACT_INTEGER_V1_TQUOT, &a, &a, &g) &&
             cetta_big_operation(CETTA_EXACT_INTEGER_V1_MUL, &g, &a, &b) && cetta_big_abs(&g, &g);
    if (!ok || !number_atom(cetta_big_atom(p->heap, &g), out))
        pl_exhausted();
    cetta_big_free(&a);
    cetta_big_free(&b);
    cetta_big_free(&g);
    return true;
}
static bool power_modulo(Pl *p, Number x, Number y, Number m, Number *out) {
    Number operands[] = {x, y, m};
    for (int i = 0; i < 3; i++)
        if (!whole_operand(p, operands[i]))
            return false;
    for (int i = 0; i < 3; i++)
        if (exact_sign(operands[i]) < (i == 2))
            return pl_domain(p, i == 2 ? "not_less_than_one" : "not_less_than_zero",
                             as_cell(p, operands[i]));
    CettaBigInteger base, modulus, value;
    Bits bits;
    cetta_big_init(&base);
    cetta_big_init(&modulus);
    cetta_big_init(&value);
    open_bits(&bits, y);
    bool ok = load_wide(&base, x) && load_wide(&modulus, m) && cetta_big_set_i64(&value, 1);
    for (size_t i = 32 * bits.n; ok && i--;) {
        ok = cetta_big_operation(CETTA_EXACT_INTEGER_V1_MUL, &value, &value, &value);
        if (ok && bits.words[i / 32] >> i % 32 & 1)
            ok = cetta_big_operation(CETTA_EXACT_INTEGER_V1_FREM, &value, &value, &modulus) &&
                 cetta_big_operation(CETTA_EXACT_INTEGER_V1_MUL, &value, &value, &base);
        ok = ok && cetta_big_operation(CETTA_EXACT_INTEGER_V1_FREM, &value, &value, &modulus);
    }
    if (!ok || !number_atom(cetta_big_atom(p->heap, &value), out))
        pl_exhausted();
    close_bits(&bits);
    cetta_big_free(&base);
    cetta_big_free(&modulus);
    cetta_big_free(&value);
    return true;
}
static bool binary_value(Pl *p, Function op, Number x, Number y, Number *out) {
    errno = 0;
    switch (op) {
    case F_RATIO: return quotient(p, x, y, out);
    case F_POWER_FLOAT:
    case F_POWER:
        if (pl_swi(p))
            return swi_power(p, x, y, out);
        if (op == F_POWER && integral(x) && integral(y))
            return int_power(p, out, x.as.integer, y.as.integer);
        return float_power(p, numeric(x), y, out);
    case F_ATAN2:
    case F_ATAN_2: {
        double a = numeric(x), b = numeric(y);
        if (!a && !b && !pl_swi(p))
            return eval_error(p, "undefined");
        int direction = nearest_libm(p);
        return checked_float(p, out, restore_bound(direction, atan2(a, b)));
    }
    case F_MAX:
    case F_MIN:
    case F_MAXR:
    case F_MINR: return extremum(op, x, y, pl_swi(p), out);
    case F_GCD:
    case F_LCM: return common(p, op == F_GCD, x, y, out);
    case F_RDIV: {
        if (is_exact(x) && is_exact(y))
            return ratio(p, out, '/', x, y);
        Number wrong = is_exact(x) ? y : x;
        return isfinite(wrong.as.floating) ? pl_type(p, "rational", as_cell(p, wrong))
                                           : whole_operand(p, wrong);
    }
    case F_CMPR:
        if (isnan(numeric(x)) || isnan(numeric(y)))
            return undefined(p, out);
        return whole(out, numeric_order(x, y));
    case F_COPYSIGN: {
        bool negative = signbit(numeric(y));
        if (!is_exact(x))
            return floating(out, isnan(x.as.floating) ? x.as.floating
                                 : copysign(x.as.floating, negative ? -1.0 : 1.0));
        if ((exact_sign(x) < 0) != negative)
            return sum_product(p, '-', small(0), x, out);
        *out = x;
        return true;
    }
    case F_NEXTTOWARD: return checked_float(p, out, nextafter(numeric(x), numeric(y)));
    case F_GETBIT: {
        if (!whole_operand(p, x) || !whole_operand(p, y))
            return false;
        if (exact_sign(x) < 0 || exact_sign(y) < 0)
            return pl_domain(p, "not_less_than_zero", as_cell(p, exact_sign(x) < 0 ? x : y));
        Bits bits;
        open_bits(&bits, x);
        bool set = integral(y) && (uint64_t)y.as.integer < 32 * bits.n &&
                   bits.words[y.as.integer / 32] >> y.as.integer % 32 & 1;
        close_bits(&bits);
        return whole(out, set);
    }
    default: return int_op(p, op, x, y, out);
    }
}

/* A template slot refers to its activation exactly once. An expression
 * supplied through that slot is live and has its own variable identities. */
typedef struct {
    enum { LIVE, TEMPLATE_SLOT, SHARED } kind;
    union {
        Term *cell;
        Atom *atom;
    };
} Expression;
typedef struct {
    Pl *p;
    PlFrame *frame;
    PlMap values;
    size_t operations;
    size_t drawn; /* values that another evaluation would not repeat */
    ArenaMark mark;
    bool scratch;
} Evaluation;

static Expression child(Expression parent, unsigned n) {
    if (parent.kind == SHARED)
        parent.atom = parent.atom->expr.elems[1 + n];
    else
        parent.cell = raw_arg(parent.cell, n);
    return parent;
}

static void scratch(Evaluation *state) {
    if (!state->scratch) {
        state->mark = arena_mark(&state->p->scratch);
        state->scratch = true;
        if (state->p->run.scan)
            pl_new_walk(state->p->run.scan);
    }
}

bool pl_arithmetic_functions(Pl *p, const PlCall *call) {
    Atom *head = pl_value(p, call->args[0]);
    unsigned arity = 0;
    Name name = pl_called(p, head, &arity);
    if (name)
        return function_of(p, name, arity);
    if (head->kind != ATOM_VAR)
        return !cetta_term_is_nil(head, p->lists) && pl_atom_type(p, "callable", head);
    PlAnswers found = {0};
    PlMade made = {0};
    const PlSignature *f;
    for (size_t i = 1; (f = function_at(p, i)); ++i)
        pl_answer(p, call, &found, pl_general(p, f->name, f->arity, &made), NULL, NULL);
    return pl_answers(p, call, &found);
}

/* An operand that is read as a term, for its value or for an error. */
static Term *observed(Evaluation *state, Expression t) {
    Pl *p = state->p;
    if (t.kind == LIVE)
        return deref(t.cell);
    if (t.kind == TEMPLATE_SLOT) {
        pl_complete_slots(p->run.scan, state->frame);
        t.atom = pl_frame_atom(p, &p->run.scan->terms, t.cell, state->frame);
    }
    return t.atom ? pl_observe_term(p, p->run.scan->projection, t.atom) : variable(p);
}
static bool no_character(Pl *p, Term *x) {
    return pl_type(p, "character", x) || (pl_swi(p) && pl_because(p, "\"x\" must hold one character"));
}
static bool character_value(Pl *p, Name text, Term *x, Number *out) {
    const char *rest = text;
    int c = *text ? pl_code(&rest) : 0;
    return *text && !*rest ? whole(out, c) : no_character(p, x);
}
static bool constant(Pl *p, Function op, Number *out) {
    switch (op) {
    case F_PI:
    case F_E: {
        /* Both nearest binary64 constants are below the exact value. */
        double value = op == F_PI ? 0x1.921fb54442d18p1 : 0x1.5bf0a8b145769p1;
        if (pl_swi(p) && fegetround() == FE_UPWARD)
            value = nextafter(value, INFINITY);
        return floating(out, value);
    }
    case F_INF: return floating(out, INFINITY);
    case F_NAN: return floating(out, NAN);
    case F_EPSILON: return floating(out, 0x1p-52);
    case F_CPUTIME: return floating(out, pl_thread_cputime());
    case F_RANDOM_FLOAT:
        return floating(out,
                        (double)pl_random_between(p, 1, INT64_C(9007199254740991)) * 0x1p-53);
    default: abort();
    }
}
static const struct {
    Name name;
    int mode;
} directions[] = {{"to_nearest", FE_TONEAREST},
                  {"to_positive", FE_UPWARD},
                  {"to_negative", FE_DOWNWARD},
                  {"to_zero", FE_TOWARDZERO}};
int pl_rounding_mode(Name name) {
    for (int i = 0; i < 4; i++)
        if (!strcmp(name, directions[i].name))
            return i;
    return -1;
}
Name pl_rounding_name(int mode) {
    return directions[mode].name;
}
/* SWI evaluates a list of one character or code to that code. */
static bool listed_character(Evaluation *state, Expression t, Number *out) {
    Pl *p = state->p;
    Term *x = observed(state, child(t, 0));
    const char *rest = is_atom(x) ? pl_name(x) : "";
    int64_t code = pl_tag(x) == INTEGER ? pl_i64(x) : *rest ? pl_code(&rest) : -1;
    if (*rest || code < 0 || code > 0x10ffff)
        return pl_type(p, "character", x);
    return pl_is_nil(p, observed(state, child(t, 1))) ? whole(out, code)
                                                      : no_character(p, observed(state, t));
}
/* An operation that waits for the values of its operands. */
typedef struct {
    Expression t;
    Name name;
    Function op;
    const void *key; /* what its value belongs to */
    size_t drawn;
    unsigned arity, at, left; /* the operand it waits for, and how many follow */
    int rounding;             /* the direction to restore, or -1 */
    Number values[3];
} Operation;
/* Calls of these functions differ in their values. */
static bool varies(Function op) {
    return op == F_RANDOM || op == F_RANDOM_FLOAT || op == F_CPUTIME;
}
/* The value of an operation inside itself. */
static Number unfinished;
typedef enum { FAILED, VALUE, OPERATION } Found;
static inline Found valued(bool ok) {
    return ok ? VALUE : FAILED;
}
/* An expression can share its parts. From this many operations on, each part
 * is evaluated once, however often it occurs. */
enum { FEW_OPERATIONS = 64 };
/* The value of T, or the operation at its root. */
static Found inspect(Evaluation *state, Expression t, Operation *o, Number *out) {
    Pl *p = state->p;
    const Expression whole_term = t;
    if (t.kind == TEMPLATE_SLOT && pl_tag(t.cell) == VARIABLE) {
        t.kind = SHARED;
        t.atom = state->frame->slots[pl_variable_id(t.cell)];
        if (!t.atom)
            return valued(pl_instantiation(p));
    }
    Name name;
    unsigned arity;
    const void *key;
    if (t.kind == SHARED) {
        Atom *a = t.atom;
        for (;;) {
            if (a->kind == ATOM_VAR)
                a = (Atom *)pl_scan_resolve(p, a);
            key = a;
            if (!atom_is_rational_value(a))
                break;
            /* A reopened graph node may have a new carrier address.
             * Its actual parameters are part of the memoization key. */
            scratch(state);
            key = term_graph_assumption_key(&p->run.scan->keys, a, 0);
            if (!key)
                pl_exhausted();
            a = term_graph_open_compound(&p->scratch, a, p->lists);
            if (!a)
                pl_exhausted();
            if (a->kind != ATOM_VAR)
                break;
        }
        if (a->kind == ATOM_VAR)
            return valued(pl_instantiation(p));
        if (a->kind == ATOM_GROUNDED) {
            if (number_atom(a, out))
                return VALUE;
            Term *x = pl_observe_term(p, p->run.scan->projection, a);
            return valued(pl_swi(p) && pl_tag(x) == PL_TEXT_STRING
                              ? character_value(p, pl_string_spelling(p, x), x, out)
                              : pl_type(p, "evaluable", x));
        }
        t.atom = a;
        bool symbol = a->kind == ATOM_SYMBOL;
        SymbolId id = symbol ? atom_symbol_current_id(a) : atom_symbol_current_id(a->expr.elems[0]);
        name = pl_symbol_spelling(p, id);
        arity = symbol ? 0 : a->expr.len - 1;
    } else {
        Term *a = deref(t.cell);
        switch (pl_tag(a)) {
        case VARIABLE: return valued(pl_instantiation(p));
        case INTEGER: return valued(whole(out, pl_i64(a)));
        case REAL: return valued(floating(out, pl_f64(a)));
        case PL_BIGINT:
        case PL_FRACTION: return valued(number_atom(pl_leaf_atom(a), out));
        case PL_TEXT_STRING:
            if (pl_swi(p))
                return valued(character_value(p, pl_string_spelling(p, a), a, out));
            /* fall through */
        case PL_NIL:
        case PL_OPAQUE: return valued(pl_type(p, "evaluable", a));
        case PL_NULLARY:
        case FUNCTOR: break;
        }
        t.cell = a;
        key = a;
        name = pl_name(a);
        arity = pl_arity(a);
    }
    if (state->operations >= FEW_OPERATIONS) {
        Number *value = pl_lookup(&state->values, key);
        if (value == &unfinished)
            return valued(pl_type(p, "expression", observed(state, whole_term)));
        if (value) {
            *out = *value;
            return VALUE;
        }
    }
    Function op = function_of(p, name, arity);
    if (p->run.producer && p->run.conditioned && varies(op) && !pl_table_allows_sample(p))
        return FAILED;
    if (op && !arity) {
        state->drawn += varies(op);
        return valued(constant(p, op, out));
    }
    if (pl_swi(p) && arity == 2 && name == p->list_cons)
        return valued(listed_character(state, t, out));
    if (!op && !(arity && pl_swi(p))) {
        /* In SWI, [] and foo() are no atoms, and name themselves. */
        Term *x = pl_swi(p) ? observed(state, whole_term) : NULL;
        bool atomic = !x || is_atom(x) || arity;
        return valued(pl_type(p, "evaluable", atomic ? pl_indicator(p, name, arity) : x));
    }
    /* SWI evaluates the last operand first, before it asks for the function. */
    o->t = t;
    o->name = name;
    o->op = op;
    o->key = key;
    o->drawn = state->drawn;
    o->arity = arity;
    o->left = arity - 1;
    o->at = pl_swi(p) ? arity - 1 : 0;
    o->rounding = -1;
    if (op == F_ROUNDTOWARD) {
        Term *mode = observed(state, child(t, 1));
        if (pl_tag(mode) == VARIABLE)
            return valued(pl_instantiation(p));
        if (!is_atom(mode))
            return valued(pl_type(p, "atom", mode));
        int direction = pl_rounding_mode(pl_name(mode));
        if (direction < 0)
            return valued(pl_domain(p, "round", mode));
        o->at = o->left = 0;
        o->rounding = fegetround();
        fesetround(directions[direction].mode);
    }
    return OPERATION;
}
static bool computed(Evaluation *state, Operation *o, Number *out) {
    Pl *p = state->p;
    const Number *x = o->values;
    switch (o->op) {
    case NO_FUNCTION: return pl_type(p, "evaluable", pl_indicator(p, o->name, o->arity));
    case F_ADD: return sum_product(p, '+', x[0], x[1], out);
    case F_SUBTRACT: return sum_product(p, '-', x[0], x[1], out);
    case F_MULTIPLY: return sum_product(p, '*', x[0], x[1], out);
    case F_POWM: return power_modulo(p, x[0], x[1], x[2], out);
    case F_ROUNDTOWARD:
        fesetround(o->rounding);
        *out = x[0];
        return true;
    default:
        if (o->arity == 2)
            return binary_value(p, o->op, x[0], x[1], out);
        state->drawn += varies(o->op);
        return unary_value(p, o->op, x[0], out);
    }
}
/* Whether the flag max_rational_size counts what O has made of its operands. */
static bool makes_fraction(const Operation *o, const Number *out) {
    switch (o->op) {
    case F_ADD:
    case F_SUBTRACT:
    case F_MULTIPLY:
    case F_RATIO:
    case F_RDIV:
    case F_POWER:
    case F_POWER_FLOAT:
    case F_MINUS:
    case F_COPYSIGN:
    case F_RATIONALIZE:
        return out->kind == GV_RATIONAL ||
               (out->kind != GV_FLOAT && (o->values[0].kind == GV_RATIONAL ||
                                          (o->arity == 2 && o->values[1].kind == GV_RATIONAL)));
    default: return false;
    }
}
static bool apply(Evaluation *state, Operation *o, Number *out) {
    return computed(state, o, out) &&
           (!state->p->ratio_room || !makes_fraction(o, out) || within_room(state->p, out));
}
/* In SWI-Prolog an error names the function that does not take its arguments. A value
 * that cannot be told is an error of the whole. */
static bool refuses(Pl *p, const Operation *o) {
    Term *formal = p->error ? arg(p->error, 0) : NULL, *context = p->error ? arg(p->error, 1) : NULL;
    if (!pl_swi(p) || !p->error || o->op == NO_FUNCTION || !has(context, "context", 2))
        return false;
    bool divides = has(formal, "evaluation_error", 1) && has(arg(formal, 0), "zero_divisor", 0);
    if (divides || has(formal, "type_error", 2) || has(formal, "domain_error", 2))
        context->args[0] = pl_indicator(p,
                                        divides && !strcmp(o->name, "rdiv") ? "/"
                                        : divides && !strcmp(o->name, "^")  ? "**"
                                        : !strcmp(o->name, "getbit")        ? "bit"
                                                                            : o->name,
                                        o->arity);
    return false;
}
static inline Number *awaited(Operation *o) {
    return &o->values[o->at < 3 ? o->at : 2];
}
/* The operations inside each other are kept in a list, to any depth. */
static bool eval(Evaluation *state, Expression t, Number *out) {
    Pl *p = state->p;
    Operation few[8], *open = few;
    size_t n = 0, cap = sizeof(few) / sizeof(*few);
    bool ok = true;
    do {
        if (n == cap)
            open = pl_spill(open, few, &cap, sizeof(*open));
        Found found = inspect(state, t, &open[n], n ? awaited(&open[n - 1]) : out);
        if (found == OPERATION) {
            state->operations++;
            if (++n > 1000) {
                scratch(state);
                pl_remember(p, &state->values, open[n - 1].key, &unfinished);
            }
        }
        ok = found != FAILED;
        while (found == VALUE && n && ok) {
            Operation *o = &open[n - 1];
            if (o->left) {
                o->left--;
                o->at += pl_swi(p) ? -1 : 1;
                break;
            }
            Number *value = --n ? awaited(o - 1) : out;
            ok = apply(state, o, value) || refuses(p, o);
            if (state->operations >= FEW_OPERATIONS && ok) {
                scratch(state);
                Number *known = NULL;
                if (o->drawn == state->drawn) {
                    known = pl_raw(&p->scratch, sizeof(*known));
                    *known = *value;
                }
                pl_remember(p, &state->values, o->key, known);
            }
        }
        if (n)
            t = child(open[n - 1].t, open[n - 1].at);
    } while (n && ok);
    while (n--)
        if (open[n].rounding >= 0)
            fesetround(open[n].rounding);
    if (open != few)
        pl_drop(open);
    return ok;
}

Atom *pl_float_atom(Pl *p, double x) {
    Atom *a = atom_float(&p->run.scan->terms, x);
    if (!a)
        pl_exhausted();
    return a;
}
static Atom *shared_number(Pl *p, Number value) {
    if (integral(value))
        return pl_integer_atom(p, value.as.integer);
    if (!is_exact(value))
        return pl_float_atom(p, value.as.floating);
    Atom *a = atom_deep_copy(&p->run.scan->terms, value.as.big);
    if (!a)
        pl_exhausted();
    return a;
}
/* A null slot is a local whose first assignment precedes every
 * possible choice in this clause. A read before that assignment is
 * an instantiation error. All other targets require unification. */
static bool result(Pl *p, PlFrame *frame, Expression lhs, Number value) {
    Atom **dest = NULL;
    if (lhs.kind == TEMPLATE_SLOT) {
        Term *t = lhs.cell;
        if (pl_tag(t) != VARIABLE) {
            if (pl_tag(t) == INTEGER)
                return integral(value) && value.as.integer == pl_i64(t);
            if (pl_exact_leaf(pl_tag(t)))
                return (value.kind == GV_BIGINT || value.kind == GV_RATIONAL) &&
                       atom_eq(pl_leaf_atom(t), value.as.big);
            return pl_tag(t) == REAL && value.kind == GV_FLOAT &&
                   pl_real_order(p, value.as.floating, pl_f64(t)) == 0;
        }
        dest = &frame->slots[pl_variable_id(t)];
    } else if (lhs.kind == LIVE)
        return unify(p, lhs.cell, as_cell(p, value));
    Atom *a = shared_number(p, value);
    if (dest && !*dest) {
        if (frame->delivery > 1 && dest == &frame->slots[frame->inherited - 1])
            dest = pl_result_slot(frame, p->run.todo);
        *dest = a;
        return true;
    }
    return supply(p, dest ? *dest : lhs.atom, a, p->cycles);
}

static bool relation(bool swi, Name name, Number x, Number y) {
    int order;
    if (integral(x) && integral(y))
        order = (x.as.integer > y.as.integer) - (x.as.integer < y.as.integer);
    else if ((x.kind == GV_FLOAT && isnan(x.as.floating)) ||
             (y.kind == GV_FLOAT && isnan(y.as.floating)))
        return !strcmp(name, "=\\=");
    else
        order = value_order(swi, x, y);
    switch (*name) {
    case '<': return order < 0;
    case '>': return name[1] ? order >= 0 : order > 0;
    case '=': return name[1] == ':' ? order == 0 : name[1] == '<' ? order <= 0 : order != 0;
    default: abort();
    }
}
/* Observe only scalar operands here. Expressions carried by a slot
 * need the general evaluator and its graph identity map. */
static bool number_operand(Pl *p, Term *t, PlFrame *frame, Number *out) {
    if (!frame)
        t = deref(t);
    else if (pl_tag(t) == VARIABLE) {
        Atom *value = frame->slots[pl_variable_id(t)];
        if (value && value->kind == ATOM_VAR)
            value = (Atom *)pl_scan_resolve(p, value);
        return number_atom(value, out);
    }
    if (!pl_number(pl_tag(t)))
        return false;
    *out = number_of(t);
    return true;
}
/* An evaluation that went OK or not gives back what it used. */
static bool finished(Evaluation *state, bool ok) {
    Pl *p = state->p;
    if (state->scratch)
        arena_reset(&p->scratch, state->mark);
    return ok;
}
static bool calculate(Evaluation *state, Name name, Expression left, Expression right) {
    Pl *p = state->p;
    bool is = *name == 'i';
    Number a, b;
    if (!finished(state, (is || eval(state, left, &a)) && eval(state, right, &b)))
        return false;
    if (is)
        return result(p, state->frame, left, b);
    return relation(pl_swi(p), name, a, b);
}

/* The rounding direction of the flag float_rounding holds during one
 * evaluation, so no other code of the process ever runs under it. */
static inline int enter_rounding(const Pl *p) {
    if (!p->rounding)
        return -1;
    int before = fegetround();
    fesetround(directions[p->rounding].mode);
    return before;
}
static inline bool leave_rounding(int before, bool ok) {
    if (before >= 0)
        fesetround(before);
    return ok;
}
/* T is a term of its own, or if there is a FRAME, one of the clause. */
static inline bool execute_math(Pl *p, Term *t, PlFrame *frame) {
    Name op = pl_name(t);
    Term *left = raw_arg(t, 0), *right = raw_arg(t, 1);
    Number a, b, z;
    Expression root = {.kind = frame ? TEMPLATE_SLOT : LIVE, .cell = t};
    if (*op != 'i') {
        if (number_operand(p, left, frame, &a) && number_operand(p, right, frame, &b))
            return relation(pl_swi(p), op, a, b);
    } else if (pl_arity(right) == 2) {
        Name name = pl_name(right);
        if ((*name == '+' || *name == '-' || *name == '*') && !name[1] &&
            number_operand(p, raw_arg(right, 0), frame, &a) &&
            number_operand(p, raw_arg(right, 1), frame, &b)) {
            if (!sum_product(p, *name, a, b, &z))
                return false;
            return result(p, frame, child(root, 0), z);
        }
    }
    Evaluation state = {.p = p, .frame = frame};
    return calculate(&state, op, child(root, 0), child(root, 1));
}
/* RESULT is EXPRESSION. Errors name the built-in that asks. */
bool pl_compute(Pl *p, Term *result, Term *expression) {
    int before = enter_rounding(p);
    return leave_rounding(before, execute_math(p, binary(p, "is", result, expression), NULL));
}
bool pl_frame_arithmetic(Pl *p, Term *t, PlFrame *frame) {
    p->context = pl_name(t);
    p->context_arity = 2;
    int before = enter_rounding(p);
    return leave_rounding(before, execute_math(p, t, frame));
}
bool pl_atom_arithmetic(Pl *p, Name name, Atom *const *args) {
    Evaluation state = {.p = p};
    int before = enter_rounding(p);
    return leave_rounding(before,
                          calculate(&state, name, (Expression){.kind = SHARED, .atom = args[0]},
                                    (Expression){.kind = SHARED, .atom = args[1]}));
}

static Atom *evaluated(Pl *p, Expression expression, PlFrame *frame) {
    Evaluation state = {.p = p, .frame = frame};
    Number value;
    int before = enter_rounding(p);
    bool ok = finished(&state, eval(&state, expression, &value));
    return leave_rounding(before, ok) ? shared_number(p, value) : NULL;
}
Atom *pl_evaluated(Pl *p, Atom *x) {
    return evaluated(p, (Expression){.kind = SHARED, .atom = x}, NULL);
}
Atom *pl_frame_evaluated(Pl *p, Term *x, PlFrame *frame) {
    return evaluated(p, (Expression){.kind = TEMPLATE_SLOT, .cell = x}, frame);
}

bool pl_float_argument(Pl *p, Atom *x, Name type, double *out) {
    Atom *v = pl_scan_resolve(p, x);
    if (!pl_is_number(v))
        return pl_atom_type(p, type, x);
    if (!pl_is_float(v) && !(v = pl_evaluated(p, pl_term(p, "float", v))))
        return false;
    *out = v->ground.fval;
    return true;
}
static bool integer_argument(Pl *p, Atom *a, Number *out) {
    return (number_atom(a, out) && (integral(*out) || out->kind == GV_BIGINT)) ||
           pl_atom_type(p, "integer", a);
}
static Number counted_from(Pl *p, Number low, uint64_t n) {
    Number sum;
    int64_t near;
    if (integral(low) && !__builtin_add_overflow(low.as.integer, (int64_t)n, &near))
        return small(near);
    (void)wide(p, &sum, F_ADD, low, small((int64_t)n));
    return sum;
}
/* between(Low, High, X). The position counts the answers that came before. */
bool pl_between(Pl *p, const PlCall *call) {
    Atom *const *args = call->args;
    Atom *end = pl_scan_resolve(p, args[1]), *given = pl_scan_resolve(p, args[2]);
    bool endless = atom_is_symbol(end, "inf") || atom_is_symbol(end, "infinite");
    Number low, high, x;
    if (!integer_argument(p, pl_scan_resolve(p, args[0]), &low) ||
        (!endless && !integer_argument(p, end, &high)) ||
        (given->kind != ATOM_VAR && !integer_argument(p, given, &x)))
        return false;
    if (given->kind != ATOM_VAR)
        return numeric_order(low, x) <= 0 && (endless || numeric_order(x, high) <= 0);
    uint64_t position = call->position;
    Mark before = mark(p);
    x = counted_from(p, low, position);
    int left = endless ? 1 : numeric_order(high, x);
    if (left < 0)
        return false;
    if (left) {
        bool big = !integral(x);
        if (big)
            pl_reset(p, before);
        pl_further(p, call, position + 1);
        if (big)
            x = counted_from(p, low, position);
    }
    return meet(p, args[2], shared_number(p, x));
}
/* plus(X, Y, Z): two of the integers give the third. */
bool pl_plus(Pl *p, const PlCall *call) {
    Number v[3], z;
    int open = 2, missing = 0;
    for (int i = 0; i < 3; ++i) {
        Atom *x = pl_scan_resolve(p, call->args[i]);
        if (x->kind == ATOM_VAR) {
            open = i;
            missing++;
        } else if (!integer_argument(p, x, &v[i]))
            return false;
    }
    if (missing > 1)
        return pl_instantiation(p);
    bool sum = open == 2;
    return sum_product(p, sum ? '+' : '-', v[sum ? 0 : 2], v[open == 1 ? 0 : 1], &z) &&
           meet(p, call->args[open], shared_number(p, z));
}
/* succ(X, Y): Y follows X. Only one of them is looked at, X if it is given. */
bool pl_succ(Pl *p, const PlCall *call) {
    Atom *x = pl_scan_resolve(p, call->args[0]), *y = pl_scan_resolve(p, call->args[1]);
    bool back = x->kind == ATOM_VAR;
    Atom *given = back ? y : x;
    Number n, z;
    if (!integer_argument(p, given, &n))
        return false;
    int sign = numeric_order(n, small(0));
    if (sign < 0)
        return pl_atom_domain(p, "not_less_than_zero", given);
    return (sign || !back) && sum_product(p, back ? '-' : '+', n, small(1), &z) &&
           meet(p, back ? x : y, shared_number(p, z));
}
/* The machine words that the digits of a big integer or a fraction fill. */
size_t pl_number_words(Pl *p, Atom *x) {
    Number number = small(0);
    CettaBigInteger digits;
    size_t words = 0;
    number_atom(x, &number);
    cetta_big_init(&digits);
    for (int i = number.kind == GV_RATIONAL; i >= 0; --i) {
        Number part = number;
        uint64_t bits;
        if (!part_of_ratio(p, number, !i, &part) || !load_wide(&digits, part) ||
            !cetta_big_bit_length(&digits, &bits))
            pl_exhausted();
        words += magnitude_words(bits);
    }
    cetta_big_free(&digits);
    return words;
}
