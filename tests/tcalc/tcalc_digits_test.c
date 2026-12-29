/* Natural numbers as entries of a table of terms (tcalc_digits.h) against the lists that they are. The same terms are
 * made in two tables, and only one of them has been told the constructors. Whoever takes a term apart, prints it,
 * compares it, looks into it or makes it again finds the same in both. */
#include "tcalc_binder.h"
#include "tcalc_digits.h"
#include "tcalc_pool.h"
#include "tcalc_records.h"

#include <malloc.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { MOST = 2100, PAIRS = 400 };

typedef struct { TcTerms *terms; TcTerm zero, name[2]; } Side;
typedef struct { TcTerm told, plain; } Pair;
typedef struct { uint32_t count; uint8_t digit[MOST]; } Digits; /* from the highest on */

static Side told, plain;
static Pair pair[PAIRS];
static uint32_t pairs;
static uint64_t seed = 20261224;

static uint32_t draw(uint32_t below) {
    seed = seed * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
    return (uint32_t)((seed >> 33) % below);
}

#define REQUIRE(what) do { \
    if (!(what)) { fprintf(stderr, "tcalc_digits_test: line %d: %s\n", __LINE__, #what); exit(1); } \
} while (0)

/* Zero, twice a number, and that and one: a name in quotes is a string, and in parentheses the list of it. */
static const char *const SHAPES[][3] = {{"(\"Zero\")", "\"Even\"", "\"Odd\""}, {"zero", "even", "odd"}, {"\"0\"", "x0", "\"x1\""}};
enum { KINDS_OF_NAMES = sizeof SHAPES / sizeof *SHAPES };

static TcTerm term_of(TcTerms *t, const char *text) {
    size_t length = strlen(text);
    if (text[0] == '"') return tc_string(t, text + 1, length - 2);
    if (text[0] != '(') return tc_symbol(t, text, length);
    TcTerm name = tc_string(t, text + 2, length - 4);
    return tc_expression(t, &name, 1);
}

static bool declare(const Side *s) { return tc_digits_declare(s->terms, s->zero, s->name[0], s->name[1]); }

static void begin(uint32_t names) {
    Side *side[] = {&told, &plain};
    for (int i = 0; i < 2; ++i) {
        TcTerms *t = tc_terms_new();
        REQUIRE(t);
        *side[i] = (Side){t, term_of(t, SHAPES[names][0]), {term_of(t, SHAPES[names][1]), term_of(t, SHAPES[names][2])}};
    }
    pairs = 0;
}

static void end(void) {
    tc_terms_free(told.terms);
    tc_terms_free(plain.terms);
}

static TcTerm put(const Side *s, unsigned digit, TcTerm half) {
    TcTerm term = tc_expression(s->terms, (TcTerm[]){s->name[digit], half}, 2);
    REQUIRE(term);
    return term;
}

static TcTerm chain(const Side *s, const Digits *d, TcTerm inner) {
    for (uint32_t i = 0; i < d->count; ++i) inner = put(s, d->digit[i], inner);
    return inner;
}

static void words_of(const Digits *d, uint64_t *word) {
    memset(word, 0, (MOST + 63) / 64 * sizeof *word);
    for (uint32_t i = 0; i < d->count; ++i)
        word[(d->count - 1 - i) / 64] |= (uint64_t)d->digit[i] << (d->count - 1 - i) % 64;
}

static TcTerm at_once(const Digits *d) {
    uint64_t word[(MOST + 63) / 64];
    words_of(d, word);
    TcTerm term = tc_digits_term(told.terms, word, (MOST + 63) / 64);
    REQUIRE(term);
    return term;
}

/* The same lists around the same names. */
static void same(TcTerm a, TcTerm b) {
    for (;;) {
        uint32_t length = tc_length(told.terms, a);
        REQUIRE(tc_kind(told.terms, a) == tc_kind(plain.terms, b) && tc_ground(told.terms, a) == tc_ground(plain.terms, b));
        REQUIRE(length == tc_length(plain.terms, b));
        if (tc_kind_has_bytes(tc_kind(told.terms, a))) {
            size_t n, m;
            const char *x = tc_bytes(told.terms, a, &n), *y = tc_bytes(plain.terms, b, &m);
            REQUIRE(n == m && !memcmp(x, y, n));
        }
        if (!length) return;
        for (uint32_t i = 0; i + 1 < length; ++i) same(tc_item(told.terms, a, i), tc_item(plain.terms, b, i));
        TcTerm last = tc_item(told.terms, a, length - 1);
        REQUIRE(last && tc_item(told.terms, a, length - 1) == last);
        a = last;
        b = tc_item(plain.terms, b, length - 1);
    }
}

static char *text_of(const Side *s, TcTerm term) {
    char *text = NULL;
    size_t length = 0;
    FILE *out = open_memstream(&text, &length);
    REQUIRE(out);
    tc_print(s->terms, term, out);
    REQUIRE(!fclose(out));
    return text;
}

static void same_text(TcTerm a, TcTerm b) {
    char *x = text_of(&told, a), *y = text_of(&plain, b);
    REQUIRE(!strcmp(x, y));
    free(x);
    free(y);
}

/* What the number is, by the lists without numbers. */
static bool is_number(TcTerm b) {
    unsigned digit = 0;
    for (; tc_length(plain.terms, b) == 2; b = tc_item(plain.terms, b, 1)) {
        digit = tc_item(plain.terms, b, 0) == plain.name[1];
        if (!digit && tc_item(plain.terms, b, 0) != plain.name[0]) return false;
    }
    return digit && b == plain.zero;
}

static bool occurs(TcTerm b, TcTerm part) {
    for (; tc_length(plain.terms, b); b = tc_item(plain.terms, b, tc_length(plain.terms, b) - 1))
        if (b == part || tc_item(plain.terms, b, 0) == part) return true;
    return b == part;
}

static void remember(TcTerm a, TcTerm b) {
    if (pairs == PAIRS) pair[draw(PAIRS)] = (Pair){a, b};
    else pair[pairs++] = (Pair){a, b};
}

static int sign(int order) { return (order > 0) - (order < 0); }

static void check_pairs(void) {
    for (uint32_t i = 0; i < pairs; ++i) {
        Pair p = pair[i];
        size_t count;
        bool number = is_number(p.plain);
        REQUIRE(tc_digits_count(told.terms, p.told, &count) == (number || p.plain == plain.zero));
        for (uint32_t j = 0; j < pairs; ++j) {
            Pair q = pair[j];
            REQUIRE((p.told == q.told) == (p.plain == q.plain));
            REQUIRE(sign(tc_term_order(told.terms, p.told, q.told)) == sign(tc_term_order(plain.terms, p.plain, q.plain)));
            if (number && j % 7 == i % 7)
                REQUIRE(tc_digits_hold(told.terms, p.told, q.told) == (tc_digits_name(told.terms, q.told) || occurs(p.plain, q.plain)));
        }
        same_text(p.told, p.plain);
        same(p.told, p.plain);
    }
}

/* What the operations on binders make of a term with these two. */
static void check_binders(Pair p, Pair q) {
    const Side *side[] = {&told, &plain};
    Pair both[] = {p, q};
    TcTerm made[2][6];
    uint32_t count[2] = {0, 0};
    unsigned digit = draw(2);
    REQUIRE(tc_locally_closed(told.terms, p.told) == tc_locally_closed(plain.terms, p.plain));
    if (!tc_ground(told.terms, p.told) || !tc_ground(told.terms, q.told)) return;
    for (int i = 0; i < 2; ++i) {
        TcTerms *t = side[i]->terms;
        TcTerm x = i ? both[0].plain : both[0].told, y = i ? both[1].plain : both[1].told, f = tc_symbol(t, "f", 1);
        TcTerm subject = tc_expression(t, (TcTerm[]){f, x, y, x}, 4), zero = side[i]->zero;
        TcTerm name[] = {tc_symbol(t, "none", 4), tc_kind(t, zero) == TC_SYMBOL ? zero : f};
        TcBinder *binder = tc_binder_new(t);
        REQUIRE(subject && binder);
        made[i][0] = tc_binder_capture(t, name, 2, subject);
        made[i][1] = tc_binder_abstract(t, y, subject);
        REQUIRE(made[i][0] && made[i][1] && tc_length(t, made[i][1]) == 2);
        TcTerm body = tc_item(t, made[i][1], 1);
        REQUIRE(tc_binder_substitute(binder, body, y) == subject);
        made[i][2] = tc_binder_substitute(binder, body, f);
        made[i][3] = tc_length(t, y) == 2 ? tc_binder_readback_fields(binder, body, y, 1, 1, 0) : f;
        made[i][4] = tc_length(t, y) == 2 ? tc_binder_append(binder, made[i][1], y, 1) : f;
        made[i][5] = tc_binder_spine(binder, side[i]->name[digit], x, &count[i]);
        tc_binder_free(binder);
    }
    REQUIRE(count[0] == count[1]);
    for (int j = 0; j < 6; ++j) {
        REQUIRE(made[0][j] && made[1][j]);
        same(made[0][j], made[1][j]);
    }
}

/* ---- Numbers of all lengths around those of a word ------------------------------------------------------------- */

static Digits digits_like(uint32_t pattern, uint32_t count) {
    Digits d = {.count = count};
    for (uint32_t i = 0; i < count; ++i)
        d.digit[i] = pattern == 0 || (pattern == 2 && i % 2 == 0) || (pattern > 2 && draw(2));
    if (count) d.digit[0] = 1;
    return d;
}

/* A number is the same term if it is made digit by digit, from its words, or one after the other. Some are only made
 * from their words, so that no part of them is there before somebody looks at it. */
static void check_number(const Digits *d) {
    uint64_t word[(MOST + 63) / 64], read[(MOST + 63) / 64] = {0};
    uint32_t way = draw(3);
    TcTerm b = chain(&plain, d, plain.zero), a = way ? at_once(d) : chain(&told, d, told.zero);
    size_t count;
    REQUIRE(at_once(d) == a && (way == 1 || chain(&told, d, told.zero) == a));
    REQUIRE(tc_digits_count(told.terms, a, &count) && count == d->count);
    words_of(d, word);
    tc_digits_read(told.terms, a, read);
    REQUIRE(!memcmp(word, read, sizeof word));
    remember(a, b);
}

static void check_lengths(uint32_t names) {
    static const uint32_t length[] = {0, 1, 2, 3, 7, 62, 63, 64, 65, 66, 127, 128, 129, 191, 192, 193, 640, 1000};
    begin(names);
    REQUIRE(declare(&told));
    for (uint32_t i = 0; i < sizeof length / sizeof *length; ++i)
        for (uint32_t pattern = 0; pattern < 5; ++pattern) {
            Digits d = digits_like(pattern, length[i]);
            check_number(&d);
            /* the same digits around something else are lists */
            if (pattern % 2) continue;
            TcTerm a = put(&told, 0, told.zero), b = put(&plain, 0, plain.zero);
            remember(chain(&told, &d, a), chain(&plain, &d, b));
            a = pattern ? tc_unknown(told.terms, 3) : tc_symbol(told.terms, "x", 1);
            b = pattern ? tc_unknown(plain.terms, 3) : tc_symbol(plain.terms, "x", 1);
            remember(chain(&told, &d, a), chain(&plain, &d, b));
        }
    for (uint32_t i = 0; i < 30; ++i) {
        Pair p = pair[draw(pairs)], q = pair[draw(pairs)];
        TcTerm a[] = {i % 3 ? told.name[i % 2] : p.told, p.told, q.told};
        TcTerm b[] = {i % 3 ? plain.name[i % 2] : p.plain, p.plain, q.plain};
        remember(tc_expression(told.terms, a, 1 + i % 3), tc_expression(plain.terms, b, 1 + i % 3));
    }
    for (int i = 0; i < 2; ++i) remember(told.name[i], plain.name[i]);
    check_pairs();
    end();
}

/* ---- A walk among numbers -------------------------------------------------------------------------------------- */

/* Between additions the table is told the constructors, and both tables lose the terms that nobody has kept. */
static void check_walk(uint32_t names, uint32_t steps) {
    begin(names);
    uint32_t declared = draw(steps / 2);
    remember(told.zero, plain.zero);
    Pair now = pair[0];
    for (uint32_t step = 0; step < steps; ++step) {
        if (step == declared) REQUIRE(declare(&told));
        uint32_t way = draw(100);
        if (way < 4) {
            now = pair[draw(pairs)];
        } else if (way < 60) {
            unsigned digit = draw(2);
            now = (Pair){put(&told, digit, now.told), put(&plain, digit, now.plain)};
        } else if (way < 75) {
            /* many digits, so that there are numbers of several words */
            for (uint32_t i = draw(90); i; --i) {
                unsigned digit = draw(2);
                now = (Pair){put(&told, digit, now.told), put(&plain, digit, now.plain)};
            }
        } else {
            for (uint32_t i = way < 90 ? 1 : draw(90); i && tc_length(plain.terms, now.plain) == 2; --i)
                now = (Pair){tc_item(told.terms, now.told, 1), tc_item(plain.terms, now.plain, 1)};
        }
        if (step % 3 == 0) remember(now.told, now.plain);
        if (draw(steps / 6)) continue;
        TcTerm kept[2][PAIRS + 4] = {{told.zero, told.name[0], told.name[1]}, {plain.zero, plain.name[0], plain.name[1]}};
        uint32_t count = 3;
        for (uint32_t i = 0; i < pairs; ++i)
            if (draw(3) == 0) {
                pair[count - 3] = pair[i];
                kept[0][count] = pair[i].told;
                kept[1][count++] = pair[i].plain;
            }
        kept[0][count] = now.told;
        kept[1][count] = now.plain;
        pairs = count - 3;
        if (!pairs) pair[pairs++] = now;
        REQUIRE(tc_terms_collect(told.terms, 1, kept[0], count + 1) && tc_terms_collect(plain.terms, 1, kept[1], count + 1));
    }
    for (int i = 0; i < 40; ++i) check_binders(pair[draw(pairs)], pair[draw(pairs)]);
    check_pairs();
    end();
}

/* ---- Digits that a polynomial in a word cannot tell apart ------------------------------------------------------- */

/* Two sequences of 1024 digits, the one of the parity of ones in 0, 1, 2 .. and its opposite, have one value modulo
 * 2^64 at every odd base. */
static void check_alike(uint32_t names) {
    begin(names);
    REQUIRE(declare(&told));
    Digits d[2] = {{.count = 1025, .digit = {1}}, {.count = 1025, .digit = {1}}};
    for (unsigned i = 0; i < 1024; ++i)
        for (unsigned side = 0; side < 2; ++side) d[side].digit[i + 1] = (__builtin_popcount(i) + side) & 1;
    for (int side = 0; side < 2; ++side) check_number(&d[side]);
    for (int side = 0; side < 2; ++side) check_number(&d[side]);
    check_pairs();
    end();
}

/* ---- Readers who look at a half while they hold another term ------------------------------------------------------ */

/* Two digits in front of a parameter are the number if the argument is what the other digits write. Then its half is
 * made while the comparison holds the first of the lists. */
static void check_images(uint32_t names) {
    begin(names);
    REQUIRE(declare(&told));
    const Side *side[] = {&told, &plain};
    TcBinder *binder[2];
    TcTerm index[2];
    for (int i = 0; i < 2; ++i) {
        TcTerm zero = tc_integer(side[i]->terms, 0);
        binder[i] = tc_binder_new(side[i]->terms);
        index[i] = tc_binder_term(side[i]->terms, TC_BINDER_INDEX, &zero, 1);
    }
    for (uint32_t i = 0; i < 1500; ++i) {
        Digits d = digits_like(3, 4 + draw(i % 4 ? 60 : 200));
        TcTerm number[] = {at_once(&d), chain(&plain, &d, plain.zero)};
        unsigned last = d.digit[d.count - 1], next = d.digit[d.count - 2];
        d.count -= 2;
        TcTerm rest[] = {at_once(&d), chain(&plain, &d, plain.zero)};
        --d.count;
        TcTerm other[] = {at_once(&d), chain(&plain, &d, plain.zero)};
        for (int j = 0; j < 2; ++j) {
            TcBinderInstance whole = {number[j], NULL, 0};
            TcTerm body = put(side[j], last, put(side[j], next, index[j])), wrong = put(side[j], last, put(side[j], !next, index[j]));
            REQUIRE(tc_binder_images_agree(binder[j], (TcBinderInstance){body, &rest[j], 1}, whole));
            REQUIRE(!tc_binder_images_agree(binder[j], (TcBinderInstance){wrong, &rest[j], 1}, whole));
            REQUIRE(!tc_binder_images_agree(binder[j], whole, (TcBinderInstance){body, &other[j], 1}));
        }
        same(number[0], number[1]);
    }
    for (int i = 0; i < 2; ++i) tc_binder_free(binder[i]);
    end();
}

/* ---- Constructors ---------------------------------------------------------------------------------------------- */

static void check_declarations(void) {
    begin(0);
    TcTerms *t = told.terms;
    TcTerm zero = told.zero, even = told.name[0], odd = told.name[1], part[3], pair_of[] = {even, odd};
    TcTerm no_name[] = {0, tc_integer(t, 0), tc_unknown(t, 0), tc_local(t, 0), tc_expression(t, pair_of, 2), tc_expression(t, NULL, 0),
                        tc_symbol(t, "@x", 2), tc_symbol(t, "@tuple", 6), even};
    size_t count;
    REQUIRE(!tc_digits_constructors(t, part) && !tc_digits_name(t, even) && !tc_digits_count(t, zero, &count));
    REQUIRE(!tc_digits_term(t, &(uint64_t){1}, 1) && !tc_digits_term(plain.terms, NULL, 0));
    for (uint32_t i = 0; i < sizeof no_name / sizeof *no_name; ++i) {
        REQUIRE(!tc_digits_declare(t, no_name[i], even, odd));
        REQUIRE(!tc_digits_declare(t, zero, even, no_name[i]));
        if (no_name[i] != even) REQUIRE(!tc_digits_declare(t, zero, no_name[i], odd));
    }
    REQUIRE(!tc_digits_declare(t, zero, zero, odd) && !tc_digits_declare(t, zero, tc_item(t, zero, 0), odd));
    REQUIRE(!tc_digits_constructors(t, part) && declare(&told) && declare(&told));
    REQUIRE(tc_digits_constructors(t, part) && part[0] == zero && part[1] == even && part[2] == odd);
    REQUIRE(tc_digits_name(t, even) && tc_digits_name(t, odd) && tc_digits_name(t, tc_item(t, zero, 0)));
    REQUIRE(!tc_digits_name(t, zero) && !tc_digits_name(t, tc_symbol(t, "Even", 4)) && !tc_digits_name(t, 0));
    REQUIRE(tc_digits_term(t, NULL, 0) == zero && tc_digits_term(t, (uint64_t[]){0, 0}, 2) == zero);
    /* the first ones stay, and what is written with others is no number */
    TcTerm other[] = {tc_symbol(t, "s", 1), zero};
    TcTerm one = tc_expression(t, other, 2);
    REQUIRE(tc_digits_declare(t, zero, even, other[0]));
    REQUIRE(tc_digits_constructors(t, part) && part[2] == odd && !tc_digits_count(t, one, &count));
    REQUIRE(tc_digits_count(t, put(&told, 1, zero), &count) && count == 1);
    end();
}

/* ---- Growth ---------------------------------------------------------------------------------------------------- */

/* Nothing where the allocator does not count, as under a sanitizer. */
static size_t held(void) {
    struct mallinfo2 m = mallinfo2();
    return m.uordblks + m.hblkhd;
}

/* What a number of n digits needs that is made digit by digit, or that somebody walks through. */
static size_t memory(uint32_t names, uint32_t n, bool walked) {
    size_t before = held();
    begin(names);
    REQUIRE(declare(&told));
    TcTerm number = told.zero;
    if (walked) {
        uint64_t *word = malloc(n / 64 * sizeof *word);
        REQUIRE(word);
        memset(word, 0xa5, n / 64 * sizeof *word);
        size_t extent = tc_terms_extent(told.terms);
        number = tc_digits_term(told.terms, word, n / 64);
        REQUIRE(number && tc_terms_extent(told.terms) <= extent + 1);
        /* who compares it or prints it makes no term */
        --word[n / 128];
        TcTerm other = tc_digits_term(told.terms, word, n / 64);
        free(word);
        free(text_of(&told, number));
        REQUIRE(tc_term_order(told.terms, number, other) && tc_terms_extent(told.terms) <= extent + 2);
        uint32_t count = 0;
        for (TcTerm rest = number; rest != told.zero; rest = tc_item(told.terms, rest, 1)) ++count;
        REQUIRE(count == n);
    } else {
        for (uint32_t i = 0; i < n; ++i) number = put(&told, i % 5 != 1, number);
    }
    size_t used = held() - before;
    end();
    return used;
}

/* What is left of many numbers that nobody keeps. */
static size_t memory_of_dropped(uint32_t rounds) {
    size_t before = held();
    begin(0);
    REQUIRE(declare(&told));
    const TcTerm kept[] = {told.zero, told.name[0], told.name[1]};
    for (uint32_t i = 0; i < rounds; ++i) {
        TcTerm number = told.zero;
        for (uint32_t j = 0; j < 1000; ++j) number = put(&told, (i >> j % 32 & 1) | !j, number);
        REQUIRE(tc_terms_collect(told.terms, 1, kept, 3));
    }
    size_t used = held() - before;
    end();
    return used;
}

/* The size of a table counts the digits of its numbers, for whoever wants to know when it is worth to drop some: each
 * run of digits once, however many numbers have it, and not any more when it is gone. The kept ones have the same size. */
static void check_size(void) {
    enum { WORDS = 4096, NUMBERS = 40 };
    begin(0);
    REQUIRE(declare(&told));
    TcTerms *t = told.terms;
    TcTerm kept[] = {told.zero, told.name[0], told.name[1], 0};
    static uint64_t word[WORDS];
    memset(word, 0x5a, sizeof word);
    REQUIRE(tc_terms_collect(t, 1, kept, 3));
    size_t before = tc_terms_size(t);
    for (uint32_t i = 0; i < NUMBERS; ++i) {
        word[0] = UINT64_C(1) << 63 | i;
        kept[3] = tc_digits_term(t, word, WORDS);
        size_t size = tc_terms_size(t) - before;
        REQUIRE(kept[3] && size >= (i + 1) * sizeof word && size <= 2 * (i + 1) * sizeof word);
    }
    TcTerm half = tc_item(t, tc_item(t, kept[3], 1), 1);
    size_t all = tc_terms_size(t) - before;
    REQUIRE(half && all <= 2 * NUMBERS * sizeof word); /* the same digits without the last two */
    REQUIRE(tc_terms_collect(t, 1, kept, 4));
    size_t one = tc_terms_size(t) - before;
    REQUIRE(one >= sizeof word && one <= 2 * sizeof word);
    REQUIRE(tc_terms_collect(t, 1, kept, 3) && tc_terms_size(t) <= before);
    end();
}

static void check_growth(void) {
    enum { SIZE = 16384 };
    REQUIRE(memory_of_dropped(100) <= 2 * memory_of_dropped(4));
    for (int walked = 0; walked < 2; ++walked) {
        size_t small = memory(0, SIZE, walked), large = memory(0, 2 * SIZE, walked);
        REQUIRE(large <= 3 * small); /* four times where every number had digits of its own */
    }
}

/* Numbers own their index entry. Neither the vacant parent word nor
 * the ordinary tuple index may acquire a second route to that number.
 * Make zero last so the two cases really do differ at the anchor. */
static void check_digit_index(bool compact, bool occupied, bool known) {
    TcTerms *t = tc_terms_new_compact(compact);
    REQUIRE(t);
    Side s = {.terms = t};
    s.name[0] = term_of(t, SHAPES[0][1]);
    s.name[1] = term_of(t, SHAPES[0][2]);
    s.zero = term_of(t, SHAPES[0][0]);
    REQUIRE(declare(&s));
    const TcTerm ordinary[] = {s.zero, s.zero}, digit[] = {s.name[1], s.zero};
    REQUIRE(tc_parent_anchor(t, digit, 2) == s.zero);
    TcTerm parent = occupied ? tc_expression(t, ordinary, 2) : 0;
    REQUIRE(!occupied || parent);
    const uint64_t word = 1;
    TcTerm one = known ? tc_digits_term(t, &word, 1) : 0;
    REQUIRE(!known || one);
    size_t before = t->indexed;
    for (unsigned i = 0; i < 3; ++i) {
        TcTerm value = put(&s, 1, s.zero);
        REQUIRE(tc_is_number(t, value));
        REQUIRE(t->indexed == before + (known ? 0u : 1u));
        REQUIRE((TcTerm)tc_node_ro(t, s.zero)->value == parent);
        REQUIRE(!one || one == value);
        one = value;
        REQUIRE(tc_digits_term(t, &word, 1) == one);
    }
    TcTerm other = tc_expression(t, ordinary, 2);
    REQUIRE(other && other != one && (!parent || parent == other));
    REQUIRE(tc_item(t, other, 0) == s.zero && tc_item(t, other, 1) == s.zero);
    REQUIRE(tc_item(t, one, 0) == s.name[1] && tc_item(t, one, 1) == s.zero);
    tc_terms_free(t);
}

/* Decimal spellings precede the choice of a small term or a big one.
 * An out-of-range prefix does not excuse a malformed suffix. */
static void decimal_kind(void) {
    static const struct { const char *text; TcKind kind; int64_t value; } cases[] = {
        {"", TC_SYMBOL, 0}, {"-", TC_SYMBOL, 0}, {"+3", TC_SYMBOL, 0},
        {"-0000000000000000000000000", TC_INTEGER, 0},
        {"0000000000000000000000001", TC_INTEGER, 1},
        {"123456781234567890", TC_INTEGER, INT64_C(123456781234567890)},
        {"9223372036854775807", TC_INTEGER, INT64_MAX},
        {"00009223372036854775807", TC_INTEGER, INT64_MAX},
        {"-00009223372036854775808", TC_INTEGER, INT64_MIN},
        {"-9223372036854775808", TC_INTEGER, INT64_MIN},
        {"9223372036854775808", TC_BIG_INTEGER, 0},
        {"-9223372036854775809", TC_BIG_INTEGER, 0},
        {"9999999999999999999", TC_BIG_INTEGER, 0},
        {"00010000000000000000000", TC_BIG_INTEGER, 0},
        {"-1844674407370955161612345", TC_BIG_INTEGER, 0},
        {"-1844674407370955161612345.", TC_SYMBOL, 0},
        {"12345678\3770000000000", TC_SYMBOL, 0},
    };
    for (size_t i = 0; i < sizeof cases / sizeof *cases; ++i) {
        int64_t out = 165;
        REQUIRE(tc_number_kind(cases[i].text, strlen(cases[i].text), &out) == cases[i].kind);
        REQUIRE(out == (cases[i].kind == TC_INTEGER ? cases[i].value : 165));
    }
    int64_t out;
    REQUIRE(tc_number_kind("1234567890123456789\0", 20, &out) == TC_SYMBOL);
}

int main(void) {
    decimal_kind();
    for (unsigned i = 0; i < 8; ++i)
        check_digit_index(i & 1, i & 2, i & 4);
    for (uint32_t names = 0; names < KINDS_OF_NAMES; ++names) {
        check_lengths(names);
        check_alike(names);
        check_images(names);
        for (int round = 0; round < 12; ++round) check_walk(names, 60 + 60 * (uint32_t)round);
    }
    check_declarations();
    check_size();
    check_growth();
    puts("PASS natural numbers in the table of terms");
    return 0;
}
