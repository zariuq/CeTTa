/* An operation on integers of any size gives the right numbers, or it says that there was no memory and leaves its
 * results as they were. Each request for memory is refused once here: alone, and with all later ones. */
#include "tcalc/refused_requests.h"

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "decimal_integer.h"

static size_t requests, refused_at = SIZE_MAX, refused_count;
static bool refuse(size_t bytes) { return bytes && ++requests >= refused_at && requests - refused_at < refused_count; }

typedef struct { CettaDecInt first, second; } Results;
typedef const CettaDecInt *Operand;

static bool sum(Results *r, Operand a, Operand b) { return cetta_decint_add(&r->first, a, b); }
static bool difference(Results *r, Operand a, Operand b) { return cetta_decint_sub(&r->first, a, b); }
static bool product(Results *r, Operand a, Operand b) { return cetta_decint_mul(&r->first, a, b); }
static bool floor_division(Results *r, Operand a, Operand b) {
    return cetta_decint_fdivmod(&r->first, &r->second, a, b);
}
static bool truncated_division(Results *r, Operand a, Operand b) {
    return cetta_decint_tdivmod(&r->first, &r->second, a, b);
}
static bool ceiling_division(Results *r, Operand a, Operand b) {
    return cetta_decint_cdivmod(&r->first, &r->second, a, b);
}
static bool divisor(Results *r, Operand a, Operand b) { return cetta_decint_gcd(&r->first, a, b); }
static bool both_bits(Results *r, Operand a, Operand b) {
    return cetta_decint_bitwise(&r->first, CETTA_DECINT_AND, a, b);
}
static bool either_bit(Results *r, Operand a, Operand b) {
    return cetta_decint_bitwise(&r->first, CETTA_DECINT_OR, a, b);
}
static bool one_bit(Results *r, Operand a, Operand b) {
    return cetta_decint_bitwise(&r->first, CETTA_DECINT_XOR, a, b);
}
static bool negated(Results *r, Operand a) { return cetta_decint_neg(&r->first, a); }
static bool magnitude(Results *r, Operand a) { return cetta_decint_abs(&r->first, a); }
static bool power(Results *r, Operand a) { return cetta_decint_pow(&r->first, a, 5); }
static bool shifted_up(Results *r, Operand a) { return cetta_decint_mul_2exp(&r->first, a, 70); }
static bool shifted_down(Results *r, Operand a) { return cetta_decint_fdiv_2exp(&r->first, a, 3); }
static bool shifted_out(Results *r, Operand a) { return cetta_decint_fdiv_2exp(&r->first, a, 400); }
static bool cube_root(Results *r, Operand a) { return cetta_decint_root(&r->first, a, 3, NULL); }
static bool length_in_bits(Results *r, Operand a) {
    uint64_t bits;
    return cetta_decint_bit_length(a, &bits) && cetta_decint_set_i64(&r->first, (int64_t)bits);
}
static bool read_again(Results *r, Operand a) {
    char *text = cetta_decint_text(a);
    bool read = text && cetta_decint_set_text(&r->first, text);
    free(text);
    return read;
}

static const struct {
    const char *name;
    bool (*of_two)(Results *, Operand, Operand);
    bool (*of_one)(Results *, Operand);
} operations[] = {
    {"sum", sum, NULL}, {"difference", difference, NULL}, {"product", product, NULL},
    {"floor division", floor_division, NULL}, {"truncated division", truncated_division, NULL},
    {"ceiling division", ceiling_division, NULL}, {"greatest divisor", divisor, NULL},
    {"bitwise and", both_bits, NULL}, {"bitwise or", either_bit, NULL}, {"bitwise xor", one_bit, NULL},
    {"negation", NULL, negated}, {"magnitude", NULL, magnitude}, {"power", NULL, power},
    {"shift up", NULL, shifted_up}, {"shift down", NULL, shifted_down}, {"every bit shifted out", NULL, shifted_out},
    {"cube root", NULL, cube_root}, {"length in bits", NULL, length_in_bits}, {"text", NULL, read_again}};
static const char *const numbers[] = {
    "0", "1", "-3", "1024", "1000000000", "18446744073709551616", "-10000000000000000000000000000000000000001",
    "265613988875874769338781322035779626829233452653394495974574961739092490901302182994384699044001"};
enum { OPERATIONS = sizeof operations / sizeof *operations, NUMBERS = sizeof numbers / sizeof *numbers };

static bool run(size_t op, Results *r, Operand a, Operand b) {
    return operations[op].of_two ? operations[op].of_two(r, a, b) : operations[op].of_one(r, a);
}
static void begin(Results *r) {
    cetta_decint_init(&r->first);
    cetta_decint_init(&r->second);
    bool set = cetta_decint_set_i64(&r->first, 7) && cetta_decint_set_i64(&r->second, 8);
    assert(set);
}
static void end(Results *r) {
    cetta_decint_free(&r->first);
    cetta_decint_free(&r->second);
}
static bool same(const Results *r, const Results *s) {
    return !cetta_decint_cmp(&r->first, &s->first) && !cetta_decint_cmp(&r->second, &s->second);
}

int main(void) {
    CettaDecInt number[NUMBERS];
    for (size_t i = 0; i < NUMBERS; ++i) {
        cetta_decint_init(&number[i]);
        bool read = cetta_decint_set_text(&number[i], numbers[i]);
        assert(read);
    }
    Results before;
    begin(&before);
    size_t right = 0, without = 0, wrong = 0;
    for (size_t op = 0; op < OPERATIONS; ++op)
        for (size_t i = 0; i < NUMBERS; ++i)
            for (size_t j = 0; j < (operations[op].of_two ? (size_t)NUMBERS : 1); ++j) {
                Results expected;
                begin(&expected);
                requests = 0;
                bool defined = run(op, &expected, &number[i], &number[j]);
                size_t made = requests;
                for (size_t at = 1; defined && at <= made; ++at)
                    for (int all = 0; all < 2; ++all) {
                        Results got;
                        begin(&got);
                        requests = 0;
                        refused_count = all ? SIZE_MAX : 1;
                        refused_at = at;
                        bool answered = run(op, &got, &number[i], &number[j]);
                        refused_at = SIZE_MAX;
                        if (!same(&got, answered ? &expected : &before)) {
                            printf("FAIL: %s of %s and %s, request %zu of %zu refused: %s\n", operations[op].name,
                                   numbers[i], numbers[j], at, made,
                                   answered ? "another number" : "no answer, but another result");
                            ++wrong;
                        }
                        ++*(answered ? &right : &without);
                        end(&got);
                    }
                end(&expected);
            }
    end(&before);
    for (size_t i = 0; i < NUMBERS; ++i) cetta_decint_free(&number[i]);
    if (wrong) return 1;
    assert(without);
    printf("(DecimalIntegerMemorySummary (right %zu) (no-memory %zu))\n", right, without);
    return 0;
}
