#include "tcalc_natural.h"

#include <stdlib.h>
#include <string.h>

typedef uint64_t Word;
__extension__ typedef unsigned __int128 Wide;
enum { BITS = 64 };

const TcNaturalShape tc_natural_shape[TC_NATURAL_OPERATIONS] = {
    [TC_NEXT] = {"next", 0, 1, 1},
    [TC_PREVIOUS] = {"previous", 0, 1, 1},
    [TC_SUM] = {"sum", 0, 2, 1},
    [TC_DIFFERENCE] = {"difference", 0, 2, 1},
    [TC_LESS] = {"less", 0, 2, 0},
    [TC_PRODUCT] = {"product", 0, 2, 1},
    [TC_POWER] = {"power", 0, 2, 1},
    [TC_QUOTIENT] = {"quotient", 0, 2, 2},
    [TC_BEHIND] = {"behind", 0, 2, 1},
    [TC_RESIDUE] = {"residue", 0, 3, 1},
    [TC_LOGARITHM] = {"logarithm", 0, 1, 1},
    [TC_DIGITWISE] = {"digitwise", 3, 2, 1},
};

static Word word_of_one = 1;
static const TcNatural one = {&word_of_one, 1, 0};

void tc_natural_free(TcNatural *n) {
    free(n->word);
    *n = (TcNatural){0};
}

bool tc_natural_room(TcNatural *n, size_t words) {
    n->count = 0;
    if (words <= n->room) return true;
    if (words > TC_NATURAL_WORDS) return false;
    tc_natural_free(n);
    n->word = malloc(words * sizeof *n->word);
    if (!n->word) return false;
    n->room = words;
    return true;
}

/* What an operation has: so many words can still be paid for. `stopped` says why it ends without its numbers. */
typedef struct {
    uint64_t left;
    TcNaturalAnswer stopped;
} Means;

static bool pays(Means *means, Wide words) {
    if (words > means->left) return false;
    means->left -= (uint64_t)words;
    return true;
}

static bool has_room(Means *means, TcNatural *n, size_t words) {
    if (tc_natural_room(n, words)) return true;
    means->stopped = words > TC_NATURAL_WORDS ? TC_NATURAL_TOO_LARGE : TC_NATURAL_NO_MEMORY;
    return false;
}

/* The number is in the first `count` words, and the last ones of them can be 0. */
static bool written(TcNatural *n, size_t count) {
    while (count && !n->word[count - 1]) --count;
    n->count = count;
    return true;
}

static bool copy(TcNatural *out, const TcNatural *a, Means *means) {
    if (!pays(means, a->count) || !has_room(means, out, a->count)) return false;
    if (a->count) memcpy(out->word, a->word, a->count * sizeof *a->word);
    return written(out, a->count);
}

static int compare(const TcNatural *a, const TcNatural *b) {
    if (a->count != b->count) return a->count < b->count ? -1 : 1;
    for (size_t i = a->count; i--;)
        if (a->word[i] != b->word[i]) return a->word[i] < b->word[i] ? -1 : 1;
    return 0;
}

static bool is_one(const TcNatural *a) { return a->count == 1 && a->word[0] == 1; }

static unsigned length_of(Word word) { return word ? BITS - (unsigned)__builtin_clzll(word) : 0; }

/* How many digits the number has. */
static uint64_t length(const TcNatural *a) {
    return a->count ? (uint64_t)(a->count - 1) * BITS + length_of(a->word[a->count - 1]) : 0;
}

/* Adds `times` times a to the words from `out` on, and returns what is carried behind them. */
static Word add_times(Word *out, const Word *a, size_t count, Word times) {
    Word carry = 0;
    for (size_t i = 0; i < count; ++i) {
        Wide t = (Wide)a[i] * times + out[i] + carry;
        out[i] = (Word)t;
        carry = (Word)(t >> BITS);
    }
    return carry;
}

/* Takes `times` times a from the words from `out` on, and returns what is still to be taken behind them. */
static Word take_times(Word *out, const Word *a, size_t count, Word times) {
    Word carry = 0;
    for (size_t i = 0; i < count; ++i) {
        Wide t = (Wide)a[i] * times + carry;
        carry = (Word)(t >> BITS) + (out[i] < (Word)t);
        out[i] -= (Word)t;
    }
    return carry;
}

static bool sum(TcNatural *out, const TcNatural *a, const TcNatural *b, Means *means) {
    if (a->count < b->count) return sum(out, b, a, means);
    if (!pays(means, (Wide)a->count + 1) || !has_room(means, out, a->count + 1)) return false;
    Word carry = 0;
    for (size_t i = 0; i < a->count; ++i) {
        Wide t = (Wide)a->word[i] + (i < b->count ? b->word[i] : 0) + carry;
        out->word[i] = (Word)t;
        carry = (Word)(t >> BITS);
    }
    out->word[a->count] = carry;
    return written(out, a->count + 1);
}

/* For a number b that is not greater than a. */
static bool difference(TcNatural *out, const TcNatural *a, const TcNatural *b, Means *means) {
    if (!pays(means, a->count) || !has_room(means, out, a->count)) return false;
    Word carry = 0;
    for (size_t i = 0; i < a->count; ++i) {
        Wide t = (Wide)a->word[i] - (i < b->count ? b->word[i] : 0) - carry;
        out->word[i] = (Word)t;
        carry = (Word)(t >> BITS) & 1;
    }
    return written(out, a->count);
}

static size_t words_that_count(const TcNatural *a) {
    size_t n = 0;
    for (size_t i = 0; i < a->count; ++i) n += a->word[i] != 0;
    return n;
}

/* Each word of one number that is not 0 is multiplied with all words of the other. So a product with a power of two
 * costs as much as a sum. */
static bool product(TcNatural *out, const TcNatural *a, const TcNatural *b, Means *means) {
    size_t words = a->count + b->count;
    Wide pairs = (Wide)words_that_count(a) * b->count, other = (Wide)words_that_count(b) * a->count;
    if (other < pairs) {
        const TcNatural *held = a;
        a = b;
        b = held;
        pairs = other;
    }
    if (!pays(means, pairs + words) || !has_room(means, out, words)) return false;
    if (words) memset(out->word, 0, words * sizeof *out->word);
    for (size_t i = 0; i < a->count; ++i)
        if (a->word[i]) out->word[i + b->count] = add_times(out->word + i, b->word, b->count, a->word[i]);
    return written(out, words);
}

/* The words of a, moved up by less than 64 digits, and returned what is moved out of the last one. */
static Word move_up(Word *out, const Word *a, size_t count, unsigned digits) {
    Word carry = 0;
    for (size_t i = 0; i < count; ++i) {
        Word word = a[i];
        out[i] = word << digits | carry;
        carry = word >> 1 >> (BITS - 1 - digits);
    }
    return carry;
}

static void move_down(Word *out, const Word *a, size_t count, unsigned digits) {
    for (size_t i = 0; i < count; ++i)
        out[i] = a[i] >> digits | (i + 1 < count ? a[i + 1] << 1 << (BITS - 1 - digits) : 0);
}

/* Long division, where b has two words or more and is not greater than a (D. E. Knuth, The Art of Computer Programming,
 * volume 2, 4.3.1, algorithm D). The divisor d and the rest are moved up until the first digit of d is the first one of
 * a word. The first two words of the rest and the first word of d then tell a word of the quotient that is at most two
 * too great. The next words of both leave a few cases where it is still one too great, and there the rest falls below
 * zero and gets d back. */
static bool long_division(TcNatural *q, TcNatural *r, const TcNatural *a, const TcNatural *b, Means *means) {
    size_t n = b->count, places = a->count - n + 1;
    if (!pays(means, (Wide)places * n + a->count + n) || !has_room(means, q, places) || !has_room(means, r, a->count + 1))
        return false;
    TcNatural divisor = {0};
    if (!has_room(means, &divisor, n)) return false;
    Word *d = divisor.word;
    unsigned digits = BITS - length_of(b->word[n - 1]);
    move_up(d, b->word, n, digits);
    r->word[a->count] = move_up(r->word, a->word, a->count, digits);
    Word first = d[n - 1], second = d[n - 2];
    for (size_t i = places; i--;) {
        Word *rest = r->word + i;
        Wide two = (Wide)rest[n] << BITS | rest[n - 1];
        Wide guess = rest[n] < first ? two / first : UINT64_MAX, over = two - guess * first;
        while (!(over >> BITS) && guess * second > (over << BITS | rest[n - 2])) {
            --guess;
            over += first;
        }
        if (rest[n] < take_times(rest, d, n, (Word)guess)) {
            --guess;
            add_times(rest, d, n, 1);
        }
        q->word[i] = (Word)guess;
    }
    move_down(r->word, r->word, n, digits);
    tc_natural_free(&divisor);
    return written(r, n) && written(q, places);
}

static bool quotient(TcNatural *q, TcNatural *r, const TcNatural *a, const TcNatural *b, Means *means) {
    if (!b->count || compare(a, b) < 0) return has_room(means, q, 0) && copy(r, a, means);
    if (b->count > 1) return long_division(q, r, a, b, means);
    if (!pays(means, a->count) || !has_room(means, q, a->count) || !has_room(means, r, 1)) return false;
    Word d = b->word[0], rest = 0;
    for (size_t i = a->count; i--;) {
        Wide two = (Wide)rest << BITS | a->word[i];
        q->word[i] = rest ? (Word)(two / d) : a->word[i] / d;
        rest = a->word[i] - q->word[i] * d;
    }
    r->word[0] = rest;
    return written(r, 1) && written(q, a->count);
}

/* Multiplies a number with a, and takes the rest if there is a number to divide by. */
static bool multiply(TcNatural *out, const TcNatural *a, const TcNatural *m, TcNatural work[2], Means *means) {
    if (!product(&work[0], out, a, means)) return false;
    if (m) return quotient(&work[1], out, &work[0], m, means);
    TcNatural held = *out;
    *out = work[0];
    work[0] = held;
    return true;
}

/* a to the power of b, from the first digit of b to the last one: the square for each, and once more a for a one. */
static bool raise(TcNatural *out, const TcNatural *a, const TcNatural *b, const TcNatural *m, Means *means) {
    TcNatural work[2] = {{0}, {0}};
    bool done = copy(out, &one, means);
    for (uint64_t place = length(b); done && place--;)
        done = pays(means, 1) && multiply(out, out, m, work, means) &&
               (!(b->word[place / BITS] >> place % BITS & 1) || multiply(out, a, m, work, means));
    tc_natural_free(&work[0]);
    tc_natural_free(&work[1]);
    return done;
}

static bool power(TcNatural *out, const TcNatural *a, const TcNatural *b, Means *means) {
    if (!b->count) return copy(out, &one, means);
    if (!a->count || is_one(a)) return copy(out, a, means);
    /* what follows the first digit of a is there b times in the power, at least as long */
    Wide words = b->count > 1 ? TC_NATURAL_WORDS : (Wide)(length(a) - 1) * b->word[0] / BITS;
    if (words >= TC_NATURAL_WORDS) means->stopped = TC_NATURAL_TOO_LARGE;
    if (words >= TC_NATURAL_WORDS || words > means->left) return false;
    return raise(out, a, b, NULL, means);
}

static bool residue(TcNatural *out, const TcNatural *a, const TcNatural *b, const TcNatural *m, Means *means) {
    if (!m->count) return power(out, a, b, means);
    if (is_one(m)) return has_room(means, out, 0);
    TcNatural by = {0}, rest = {0};
    bool done = quotient(&by, &rest, a, m, means) && raise(out, &rest, b, m, means);
    tc_natural_free(&by);
    tc_natural_free(&rest);
    return done;
}

static bool behind(TcNatural *out, const TcNatural *a, const TcNatural *b, Means *means) {
    Word digits = b->count ? b->word[0] : 0;
    if (b->count > 1 || digits / BITS >= a->count) return has_room(means, out, 0);
    size_t words = digits / BITS, count = a->count - words;
    if (!pays(means, count) || !has_room(means, out, count)) return false;
    move_down(out->word, a->word + words, count, digits % BITS);
    return written(out, count);
}

static bool digitwise(TcNatural *out, const TcNatural *a, const TcNatural *b, const bool digit[3], Means *means) {
    size_t count = a->count > b->count ? a->count : b->count;
    if (!pays(means, count) || !has_room(means, out, count)) return false;
    Word only_b = -(Word)digit[0], only_a = -(Word)digit[1], both = -(Word)digit[2];
    for (size_t i = 0; i < count; ++i) {
        Word x = i < a->count ? a->word[i] : 0, y = i < b->count ? b->word[i] : 0;
        out->word[i] = (only_b & ~x & y) | (only_a & x & ~y) | (both & x & y);
    }
    return written(out, count);
}

/* Whether there are such numbers, where that is seen before they are computed. */
static bool there_is(TcNaturalOperation operation, const TcNatural *a, const TcNatural *b) {
    switch (operation) {
    case TC_PREVIOUS: return a->count;
    case TC_DIFFERENCE: return compare(a, b) >= 0;
    case TC_LESS: return compare(a, b) < 0;
    default: return true;
    }
}

static bool carry_out(TcNaturalOperation operation, const bool digit[3], const TcNatural in[], TcNatural out[], Means *means) {
    const TcNatural *a = in, *b = in + 1;
    switch (operation) {
    case TC_NEXT: return sum(out, a, &one, means);
    case TC_PREVIOUS: return difference(out, a, &one, means);
    case TC_SUM: return sum(out, a, b, means);
    case TC_DIFFERENCE: return difference(out, a, b, means);
    case TC_LESS: return true;
    case TC_PRODUCT: return product(out, a, b, means);
    case TC_POWER: return power(out, a, b, means);
    case TC_QUOTIENT: return quotient(out, out + 1, a, b, means);
    case TC_BEHIND: return behind(out, a, b, means);
    case TC_RESIDUE: return residue(out, a, b, in + 2, means);
    case TC_LOGARITHM: {
        Word digits = a->count ? length(a) - 1 : 0;
        return copy(out, &(TcNatural){&digits, 1, 0}, means);
    }
    case TC_DIGITWISE: return digitwise(out, a, b, digit, means);
    case TC_NATURAL_OPERATIONS: break;
    }
    return false;
}

TcNaturalAnswer tc_natural_compute(TcNaturalOperation operation, const bool digit[3], const TcNatural in[], TcNatural out[],
                                   uint64_t *left) {
    Means m = {.left = *left, .stopped = TC_NATURAL_LIMIT};
    Wide words = 1;
    for (unsigned i = 0; i < tc_natural_shape[operation].in; ++i) words += in[i].count;
    if (!pays(&m, words)) return TC_NATURAL_LIMIT;
    bool some = there_is(operation, in, in + 1), done = some && carry_out(operation, digit, in, out, &m);
    *left = m.left;
    return done ? TC_NATURAL_FOUND : some ? m.stopped : TC_NATURAL_NOTHING;
}
