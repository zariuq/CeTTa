/* Arithmetic in words (tcalc_natural.h) against the same operations carried out digit by digit, as one does it on
 * paper: all small numbers, numbers whose length is near that of one word or two, and words in which every carry, every
 * loan and every guess of a long division occurs. */
#include "tcalc_natural.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { MOST = 4200 };
typedef struct { uint32_t count; uint8_t digit[MOST]; } Digits; /* from the lowest on, and the last one is 1 */

static uint64_t seed = 20261224;
static TcNatural found[TC_NATURAL_OUT];

static uint32_t draw(uint32_t below) {
    seed = seed * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
    return (uint32_t)((seed >> 33) % below);
}

#define REQUIRE(what) do { \
    if (!(what)) { fprintf(stderr, "tcalc_natural_test: line %d: %s\n", __LINE__, #what); exit(1); } \
} while (0)

/* The operations on digits. */

static Digits none(void) { return (Digits){0}; }

static void put(Digits *a, uint32_t place, unsigned digit) {
    REQUIRE(place < MOST);
    a->digit[place] = (uint8_t)digit;
    if (digit && a->count <= place) a->count = place + 1;
}

static unsigned at(const Digits *a, uint32_t place) { return place < a->count ? a->digit[place] : 0; }

static Digits number(uint64_t value) {
    Digits a = none();
    for (uint32_t i = 0; value; ++i, value >>= 1) put(&a, i, value & 1);
    return a;
}

static int compared(const Digits *a, const Digits *b) {
    for (uint32_t i = a->count > b->count ? a->count : b->count; i--;)
        if (at(a, i) != at(b, i)) return at(a, i) < at(b, i) ? -1 : 1;
    return 0;
}

/* a and b moved up by some places */
static Digits plus(const Digits *a, const Digits *b, uint32_t up) {
    Digits c = none();
    unsigned carry = 0;
    for (uint32_t i = 0; i < a->count || i < b->count + up || carry; ++i) {
        unsigned s = at(a, i) + (i < up ? 0 : at(b, i - up)) + carry;
        put(&c, i, s & 1);
        carry = s >> 1;
    }
    return c;
}

static Digits minus(const Digits *a, const Digits *b) {
    Digits c = none();
    unsigned loan = 0;
    for (uint32_t i = 0; i < a->count; ++i) {
        unsigned s = 2 + at(a, i) - at(b, i) - loan;
        put(&c, i, s & 1);
        loan = s < 2;
    }
    REQUIRE(!loan);
    return c;
}

static Digits times(const Digits *a, const Digits *b) {
    Digits c = none();
    for (uint32_t i = 0; i < a->count; ++i)
        if (a->digit[i]) c = plus(&c, b, i);
    return c;
}

static void divided(const Digits *a, const Digits *b, Digits *q, Digits *r) {
    *q = none();
    *r = none();
    if (!b->count) {
        *r = *a;
        return;
    }
    for (uint32_t i = a->count; i--;) {
        Digits twice = none();
        put(&twice, 0, a->digit[i]);
        *r = plus(&twice, r, 1);
        if (compared(r, b) < 0) continue;
        *r = minus(r, b);
        put(q, i, 1);
    }
}

/* the power, or its rest for a number that divides */
static Digits raised(const Digits *a, const Digits *b, const Digits *m) {
    Digits c = number(1), q;
    if (m) divided(&(Digits){.count = 1, .digit = {1}}, m, &q, &c);
    for (uint32_t i = b->count; i--;)
        for (unsigned again = 0; again <= b->digit[i]; ++again) {
            Digits next = times(&c, again ? a : &c);
            if (m) divided(&next, m, &q, &c);
            else c = next;
        }
    return c;
}

/* The numbers in words. */

static TcNatural words_of(const Digits *a) {
    TcNatural n = {0};
    size_t count = (a->count + 63) / 64;
    n.word = calloc(count ? count : 1, sizeof *n.word); /* no more room than that, so the sanitizer sees who goes on */
    REQUIRE(n.word);
    for (uint32_t i = 0; i < a->count; ++i) n.word[i / 64] |= (uint64_t)a->digit[i] << i % 64;
    n.count = n.room = count;
    return n;
}

static bool has_digits(const TcNatural *n, const Digits *a) {
    if (n->count != (a->count + 63) / 64) return false;
    for (uint32_t i = 0; i < 64 * n->count; ++i)
        if ((n->word[i / 64] >> i % 64 & 1) != at(a, i)) return false;
    return true;
}

/* What the operation says of these numbers. It pays the same each time, and with one less it says nothing. */
static void check(TcNaturalOperation operation, const bool digit[3], const Digits *const given[], bool exists,
                  const Digits *const result[]) {
    const TcNaturalShape *shape = &tc_natural_shape[operation];
    TcNatural in[TC_NATURAL_IN];
    for (unsigned i = 0; i < shape->in; ++i) in[i] = words_of(given[i]);
    uint64_t left = UINT64_MAX, paid;
    for (int turn = 0; turn < 2; ++turn) {
        TcNaturalAnswer answer = tc_natural_compute(operation, digit, in, found, &left);
        bool right = answer == (exists ? TC_NATURAL_FOUND : TC_NATURAL_NOTHING);
        for (unsigned i = 0; right && exists && i < shape->out; ++i) right = has_digits(&found[i], result[i]);
        if (!right) {
            fprintf(stderr, "tcalc_natural_test: %s of numbers with", shape->name);
            for (unsigned i = 0; i < shape->in; ++i) fprintf(stderr, " %u", given[i]->count);
            fprintf(stderr, " digits, answer %d\n", (int)answer);
            exit(1);
        }
        if (turn) break;
        paid = UINT64_MAX - left;
        left = paid - 1;
        REQUIRE(tc_natural_compute(operation, digit, in, found, &left) == TC_NATURAL_LIMIT);
        left = paid;
    }
    REQUIRE(!left);
    for (unsigned i = 0; i < shape->in; ++i) free(in[i].word);
}

#define GIVEN(...) (const Digits *const[]){__VA_ARGS__}

static void check_one(const Digits *a) {
    Digits one = number(1), next = plus(a, &one, 0), log = number(a->count ? a->count - 1 : 0);
    check(TC_NEXT, NULL, GIVEN(a), true, GIVEN(&next));
    check(TC_PREVIOUS, NULL, GIVEN(&next), true, GIVEN(a));
    check(TC_LOGARITHM, NULL, GIVEN(a), true, GIVEN(&log));
}

static void check_two(const Digits *a, const Digits *b) {
    Digits c = plus(a, b, 0), p = times(a, b), q, r, high = plus(&p, b, 0);
    check(TC_SUM, NULL, GIVEN(a, b), true, GIVEN(&c));
    check(TC_DIFFERENCE, NULL, GIVEN(&c, b), true, GIVEN(a));
    check(TC_DIFFERENCE, NULL, GIVEN(a, &c), !b->count, GIVEN(b));
    check(TC_LESS, NULL, GIVEN(a, b), compared(a, b) < 0, NULL);
    check(TC_PRODUCT, NULL, GIVEN(a, b), true, GIVEN(&p));
    divided(a, b, &q, &r);
    check(TC_QUOTIENT, NULL, GIVEN(a, b), true, GIVEN(&q, &r));
    /* a multiple of b, and the number before the next one */
    if (b->count) {
        Digits one = number(1), no = none(), last = minus(b, &one), before = minus(&high, &one);
        check(TC_QUOTIENT, NULL, GIVEN(&p, b), true, GIVEN(a, &no));
        check(TC_QUOTIENT, NULL, GIVEN(&before, b), true, GIVEN(a, &last));
    }
    for (unsigned kind = 0; kind < 8; ++kind) {
        const bool digit[3] = {kind & 1, kind & 2, kind & 4};
        Digits d = none();
        for (uint32_t i = 0; i < a->count || i < b->count; ++i) {
            unsigned x = at(a, i), y = at(b, i);
            put(&d, i, x || y ? digit[x ? y ? 2 : 1 : 0] : 0);
        }
        check(TC_DIGITWISE, digit, GIVEN(a, b), true, GIVEN(&d));
    }
}

static void check_behind(const Digits *a, const Digits *b) {
    uint64_t digits = 0;
    for (uint32_t i = 0; i < b->count; ++i) digits |= i < 64 ? (uint64_t)b->digit[i] << i : UINT64_MAX;
    Digits c = none();
    for (uint32_t i = 0; i < a->count; ++i)
        if (i >= digits) put(&c, (uint32_t)(i - digits), a->digit[i]);
    check(TC_BEHIND, NULL, GIVEN(a, b), true, GIVEN(&c));
}

static void check_residue(const Digits *a, const Digits *b, const Digits *m) {
    Digits r = raised(a, b, m);
    check(TC_RESIDUE, NULL, GIVEN(a, b, m), true, GIVEN(&r));
}

/* A number of so many digits: any one, all digits 1, a power of two, that and one, or words with few or many ones. */
static Digits some(uint32_t digits, unsigned kind) {
    Digits a = none();
    static const uint64_t WORDS[] = {0, 1, UINT64_MAX, UINT64_MAX - 1, (uint64_t)1 << 63, ((uint64_t)1 << 63) - 1};
    enum { KINDS = sizeof WORDS / sizeof *WORDS };
    uint64_t word = 0;
    for (uint32_t i = 0; i < digits; ++i) {
        if (i % 64 == 0) word = WORDS[draw(KINDS)];
        unsigned digit = kind == 0 ? draw(2) : kind == 1 ? 1 : kind == 2 ? 0 : kind == 3 ? i == 0 : word >> i % 64 & 1;
        put(&a, i, i + 1 == digits ? 1 : digit);
    }
    return a;
}
enum { KINDS_OF_NUMBERS = 5 };

static void check_small(uint64_t most) {
    for (uint64_t a = 0; a <= most; ++a) {
        Digits x = number(a);
        check_one(&x);
        for (uint64_t b = 0; b <= most; ++b) {
            Digits y = number(b);
            check_two(&x, &y);
            check_behind(&x, &y);
            if (a <= 9 && b <= 40) {
                Digits p = raised(&x, &y, NULL);
                check(TC_POWER, NULL, GIVEN(&x, &y), true, GIVEN(&p));
            }
            for (uint64_t m = 0; a <= 9 && b <= 9 && m <= 9; ++m) {
                Digits z = number(m);
                check_residue(&x, &y, &z);
            }
        }
    }
}

static void check_lengths(void) {
    static const uint32_t LENGTH[] = {0, 1, 2, 63, 64, 65, 127, 128, 129, 200, 320};
    enum { LENGTHS = sizeof LENGTH / sizeof *LENGTH };
    for (int i = 0; i < LENGTHS; ++i)
        for (unsigned kind = 0; kind < KINDS_OF_NUMBERS; ++kind) {
            Digits a = some(LENGTH[i], kind);
            check_one(&a);
            for (int j = 0; j < LENGTHS; ++j) {
                Digits b = some(LENGTH[j], draw(KINDS_OF_NUMBERS)), count = number(LENGTH[j]);
                check_two(&a, &b);
                check_behind(&a, &b);
                check_behind(&a, &count);
            }
            Digits by = some(1 + draw(130), draw(KINDS_OF_NUMBERS)), to = some(1 + draw(70), draw(KINDS_OF_NUMBERS)), few = number(draw(9));
            check_residue(&a, &to, &by);
            Digits p = raised(&a, &few, NULL);
            check(TC_POWER, NULL, GIVEN(&a, &few), true, GIVEN(&p));
        }
}

/* Words with few ones or few zeros, where a guess of the long division is too great by one and by two. */
static void check_divisions(int times_over) {
    for (int i = 0; i < times_over; ++i) {
        Digits a = some(1 + draw(520), 4), b = some(1 + draw(330), 4), q, r;
        divided(&a, &b, &q, &r);
        check(TC_QUOTIENT, NULL, GIVEN(&a, &b), true, GIVEN(&q, &r));
    }
}

static uint64_t paid_for(TcNaturalOperation operation, const Digits *a, const Digits *b) {
    TcNatural in[2] = {words_of(a), words_of(b)};
    uint64_t left = UINT64_MAX;
    REQUIRE(tc_natural_compute(operation, (const bool[]){true, true, false}, in, found, &left) == TC_NATURAL_FOUND);
    free(in[0].word);
    free(in[1].word);
    return UINT64_MAX - left;
}

/* What is paid when the numbers are twice as long: twice as much, but four times as much for a product and for a
 * division by a number half as long. A product with a power of two is a move. */
static void check_growth(void) {
    enum { SHORT = 1024, LONG = 2 * SHORT };
    Digits a = some(SHORT, 0), b = some(SHORT, 0), long_a = some(LONG, 0), long_b = some(LONG, 0);
    static const TcNaturalOperation LINEAR[] = {TC_NEXT, TC_SUM, TC_DIFFERENCE, TC_DIGITWISE, TC_LOGARITHM};
    a.digit[SHORT - 2] = long_a.digit[LONG - 2] = 1;
    b.digit[SHORT - 2] = long_b.digit[LONG - 2] = 0; /* b is less than a */
    for (size_t i = 0; i < sizeof LINEAR / sizeof *LINEAR; ++i)
        REQUIRE(2 * paid_for(LINEAR[i], &a, &b) >= paid_for(LINEAR[i], &long_a, &long_b));
    uint64_t product = paid_for(TC_PRODUCT, &a, &b), long_product = paid_for(TC_PRODUCT, &long_a, &long_b);
    REQUIRE(long_product > 3 * product && long_product <= 4 * product);
    Digits half = some(SHORT / 2, 0), long_half = some(LONG / 2, 0);
    uint64_t quotient = paid_for(TC_QUOTIENT, &a, &half), long_quotient = paid_for(TC_QUOTIENT, &long_a, &long_half);
    REQUIRE(long_quotient > 3 * quotient && long_quotient <= 4 * quotient);
    Digits power = some(SHORT, 2), long_power = some(LONG, 2);
    REQUIRE(2 * paid_for(TC_PRODUCT, &a, &power) >= paid_for(TC_PRODUCT, &long_a, &long_power));
    REQUIRE(paid_for(TC_PRODUCT, &a, &power) == paid_for(TC_PRODUCT, &power, &a));
}

/* A power that is too large for any number is not begun, however much is left, and neither is one for which that does not
 * suffice. The powers of zero and one, and what a power leaves when it is divided, are short. */
static void check_limits(void) {
    Digits zero = none(), one = number(1), two = number(2), seven = number(7), great = some(200, 0), greater = number((uint64_t)1 << 40);
    const Digits *base[] = {&two, &seven, &great}, *exponent[] = {&great, &greater};
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 2; ++j)
            for (int divides = 0; divides < 2; ++divides) {
                TcNatural in[] = {words_of(base[i]), words_of(exponent[j]), {0}};
                uint64_t left = UINT64_MAX;
                REQUIRE(tc_natural_compute(divides ? TC_RESIDUE : TC_POWER, NULL, in, found, &left) == TC_NATURAL_TOO_LARGE);
                REQUIRE(UINT64_MAX - left < 1000);
                free(in[0].word);
                free(in[1].word);
            }
    Digits million = number(1000000);
    TcNatural in[] = {words_of(&two), words_of(&million)};
    uint64_t left = 10000;
    REQUIRE(tc_natural_compute(TC_POWER, NULL, in, found, &left) == TC_NATURAL_LIMIT && left > 9000);
    left = 1000000;
    REQUIRE(tc_natural_compute(TC_POWER, NULL, in, found, &left) == TC_NATURAL_FOUND);
    REQUIRE(found->count == 1000000 / 64 + 1 && found->word[found->count - 1] == (uint64_t)1 << 1000000 % 64);
    REQUIRE(!tc_natural_room(found, (size_t)TC_NATURAL_WORDS + 1));
    free(in[0].word);
    free(in[1].word);
    check(TC_POWER, NULL, GIVEN(&zero, &great), true, GIVEN(&zero));
    check(TC_POWER, NULL, GIVEN(&one, &great), true, GIVEN(&one));
    check(TC_POWER, NULL, GIVEN(&great, &zero), true, GIVEN(&one));
    check(TC_POWER, NULL, GIVEN(&great, &one), true, GIVEN(&great));
    check(TC_RESIDUE, NULL, GIVEN(&great, &great, &one), true, GIVEN(&zero));
    check(TC_RESIDUE, NULL, GIVEN(&great, &zero, &one), true, GIVEN(&zero));
    check_residue(&two, &great, &seven);
    check(TC_PREVIOUS, NULL, GIVEN(&zero), false, NULL);
}

int main(void) {
    check_small(40);
    check_lengths();
    check_divisions(20000);
    check_growth();
    check_limits();
    for (int i = 0; i < TC_NATURAL_OUT; ++i) tc_natural_free(&found[i]);
    puts("PASS arithmetic with natural numbers in words");
    return 0;
}
