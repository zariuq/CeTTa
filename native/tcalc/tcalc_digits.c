/* tcalc_digits.c - natural numbers as entries of a table of terms (tcalc_digits.h).
 *
 * The node of a number is a closed expression of two items. The first is the name of its last digit, the second stands
 * for its half and is the place of the number's entry here, marked by TC_HALF. Who reads that item gets the half
 * (tc_half), which is made then if the table does not have it. The items of a number never change. */
#include "tcalc_digits.h"

#include "tcalc_lists.generated.h"
#include "tcalc_memory.h"
#include "tcalc_records.h"

#include <stdlib.h>
#include <string.h>

enum { WORD = 64 };

/* Digits from the highest on, the first one in the highest bit of the first word. Numbers that begin with the same
 * digits can have one run together, and each knows how many of the digits are its own. */
typedef struct {
    size_t users;
    size_t used, room; /* the digits that some number has, and the digits there is place for */
    uint64_t counted;  /* the last count that they were in (tc_digits_of) */
    uint64_t word[];
} Run;

typedef struct {
    TcTerm term;    /* zero for an entry without a number, where `half` is one more than the next such entry */
    TcTerm half;    /* zero as long as nobody has looked at it */
    uint32_t count; /* of its digits */
    uint64_t hash;  /* the sum of BASE^i for each digit one that i digits follow */
    union {
        uint64_t word; /* the digits, where they fill at most a word, with zeros behind them */
        Run *run;
    } digits;
} Number;

typedef struct TcDigits {
    TcTerm zero, zero_name, name[2];
    Number *number;
    size_t numbers, capacity;
    size_t bytes;    /* the runs take so many, and the entries that have a number */
    uint64_t counts; /* so often somebody has begun to count those of some numbers */
    uint32_t unused; /* one more than the first entry without a number */
    TcOldPlaces left; /* what the tables of the terms have left for somebody who looked at a half */
    /* The hash of a number follows from that of its half and back, and from the bytes of its words. */
    uint64_t inverse, power[WORD + 1], byte[8][256];
} TcDigits;

/* Modulo 2^64. It is odd, so it has an inverse. */
static const uint64_t BASE = UINT64_C(0xd1342543de82ef95);

static void prepare_hash(TcDigits *d) {
    d->inverse = BASE;
    for (int i = 0; i < 5; ++i) d->inverse *= 2 - BASE * d->inverse;
    d->power[0] = 1;
    for (int i = 0; i < WORD; ++i) d->power[i + 1] = d->power[i] * BASE;
    for (int i = 0; i < 8; ++i)
        for (unsigned x = 1; x < 256; ++x)
            d->byte[i][x] = d->byte[i][x & (x - 1)] + d->power[8 * i + __builtin_ctz(x)];
}

static uint64_t word_hash(const TcDigits *d, uint64_t word) {
    uint64_t h = 0;
    for (int i = 0; i < 8; ++i) h += d->byte[i][word >> 8 * i & 255];
    return h;
}

/* The hash in the index of the terms. */
static uint32_t slot_hash(uint64_t hash) {
    return (uint32_t)((hash ^ hash >> 32) * UINT64_C(0x9e3779b97f4a7c15) >> 32);
}

static TcDigits *digits_in(const TcTerms *t) { return t->digits; }

static Number *entry_of(const TcTerms *t, TcTerm number) {
    return &digits_in(t)->number[t->item[t->node[number].start + 1] & ~TC_HALF];
}

static const uint64_t *digits_of(const Number *n) {
    return n->count > WORD ? n->digits.run->word : &n->digits.word;
}

static unsigned digit_at(const uint64_t *word, size_t place) {
    return (unsigned)(word[place / WORD] >> (WORD - 1 - place % WORD) & 1);
}

static unsigned last_digit(const Number *n) { return digit_at(digits_of(n), n->count - 1); }

/* A run can hold more digits behind these. */
static bool same_digits(const uint64_t *a, const uint64_t *b, uint32_t count) {
    size_t whole = count / WORD;
    unsigned rest = count % WORD;
    return a == b || (!memcmp(a, b, whole * sizeof *a) && (!rest || !((a[whole] ^ b[whole]) >> (WORD - rest))));
}

static size_t run_bytes(const Run *run) { return sizeof *run + run->room / WORD * sizeof *run->word; }

static void release(TcDigits *d, Number *n) {
    if (n->count <= WORD || !n->digits.run || --n->digits.run->users) return;
    d->bytes -= run_bytes(n->digits.run);
    free(n->digits.run);
}

static Run *new_run(TcDigits *d, size_t words) {
    Run *run = words > (SIZE_MAX - sizeof *run) / sizeof *run->word ? NULL
                                                                    : tc_memory_bytes(NULL, sizeof *run + words * sizeof *run->word);
    if (!run) return NULL;
    *run = (Run){.users = 1, .room = words * WORD};
    d->bytes += run_bytes(run);
    return run;
}

size_t tc_digits_size(const TcTerms *t) { return t->digits ? digits_in(t)->bytes : 0; }

void tc_digits_begin_count(TcTerms *t) { if (t->digits) ++digits_in(t)->counts; }

size_t tc_digits_of(const TcTerms *t, TcTerm number) {
    const Number *n = entry_of(t, number);
    Run *run = n->count > WORD ? n->digits.run : NULL;
    if (!run || run->counted == digits_in(t)->counts) return sizeof *n;
    run->counted = digits_in(t)->counts;
    return sizeof *n + run_bytes(run);
}

/* The number of so many digits, if the table has it: with the digits of `word`, or with those of `half` and one more.
 * There the hash has decided on the last one, since BASE x and BASE x + 1 differ. */
static TcTerm known_number(const TcTerms *t, uint64_t hash, uint32_t count, const uint64_t *word, TcTerm half) {
    uint32_t h = slot_hash(hash);
    if (t->compact_index) {
        size_t mask = t->bucket_count - 1u, bi = cetta_mam_b10_home(h, t->bucket_count);
        uint16_t tag = cetta_mam_b10_filter_tag(h);
        for (size_t step = 0; step < t->bucket_count; ++step, bi = (bi + 1u) & mask) {
            const CettaMamBucket10 *b = t->buckets + bi;
            uint8_t cnt = 0;
            for (uint32_t m = cetta_mam_b10_match_mask10(b, tag, &cnt); m; m &= m - 1u) {
                TcTerm id = b->slot[cetta_mam_b10_ctz10(m)];
                if (!tc_is_number(t, id)) continue;
                const Number *n = entry_of(t, id);
                if (n->hash != hash || n->count != count) continue;
                if (half && n->half ? n->half == half : same_digits(digits_of(n), word, half ? count - 1 : count))
                    return id;
            }
            if (!cetta_mam_b10_overflow(b)) break;
        }
        return 0;
    }
    for (size_t i = h & (t->slots - 1); t->slot[i]; i = (i + 1) & (t->slots - 1)) {
        TcTerm id = (TcTerm)t->slot[i];
        if ((uint32_t)(t->slot[i] >> 32) != h || !tc_is_number(t, id)) continue;
        const Number *n = entry_of(t, id);
        if (n->hash != hash || n->count != count) continue;
        if (half && n->half ? n->half == half : same_digits(digits_of(n), word, half ? count - 1 : count)) return id;
    }
    return 0;
}

/* Room for one number more. Who only reads the table can hold addresses in it, and his looking at a half can make a
 * number: a table of terms that has to grow then gets another place, and the old one stays as it is. */
static bool make_room(TcTerms *t, bool looked_at) {
    TcDigits *d = t->digits;
    if (!d->unused && d->numbers == d->capacity) {
        Number *number = tc_memory_more(d->number, &d->capacity, sizeof *number);
        if (!number) return false;
        d->number = number;
    }
    if (!looked_at) return true;
    if (!(t->recycled && t->recycled < t->nodes) && t->nodes == t->node_cap) {
        TcNode *node = t->node_cap < TC_HALF
            ? tc_memory_beside(&d->left, t->node, t->nodes, &t->node_cap, sizeof *node) : NULL;
        if (!node) return false;
        t->node = node;
    }
    if (t->item_cap - t->items < 2) {
        uint32_t *item = tc_memory_beside(&d->left, t->item, t->items, &t->item_cap, sizeof *item);
        if (!item) return false;
        t->item = item;
    }
    return true;
}

/* An entry for a number that the table does not have, or for the term that is this number. It takes over the number's
 * use of its run. */
static TcTerm add(TcTerms *t, Number n, bool looked_at) {
    TcDigits *d = t->digits;
    uint32_t h = slot_hash(n.hash), at = d->unused ? d->unused - 1 : (uint32_t)d->numbers;
    TcTerm term = 0;
    if (make_room(t, looked_at)) {
        if (!n.term) {
            term = tc_add_number(t, d->name[last_digit(&n)], TC_HALF | at, h, looked_at);
        } else if (tc_index_term(t, n.term, h)) {
            term = n.term;
            t->item[t->node[term].start + 1] = TC_HALF | at;
            t->node[term].ground = TC_NODE_GROUND | TC_NODE_NUMBER;
        }
    }
    if (!term) {
        release(d, &n);
        t->failed = true;
        return 0;
    }
    if (d->unused) d->unused = d->number[at].half;
    else ++d->numbers;
    d->bytes += sizeof n;
    n.term = term;
    d->number[at] = n;
    return term;
}

TcTerm tc_half(const TcTerms *terms, uint32_t item) {
    TcTerms *t = (TcTerms *)terms; /* for its readers the table stays the same: it gets a term that it could have had */
    TcDigits *d = t->digits;
    uint32_t at = item & ~TC_HALF;
    const Number n = d->number[at];
    if (n.half || t->failed) return n.half;
    Number half = {.count = n.count - 1, .hash = (n.hash - last_digit(&n)) * d->inverse, .digits = n.digits};
    if (half.count <= WORD) half.digits.word = digits_of(&n)[0] & UINT64_MAX << (WORD - half.count);
    if (half.count == 1) half.half = d->zero;
    TcTerm known = known_number(t, half.hash, half.count, digits_of(&half), 0);
    if (!known) {
        if (half.count > WORD) ++half.digits.run->users;
        known = add(t, half, true);
    }
    d->number[at].half = known;
    return known;
}

/* Writes a digit behind the first `count` ones. */
static void put_digit(uint64_t *word, size_t count, unsigned digit) {
    size_t k = count / WORD;
    unsigned rest = count % WORD;
    word[k] = (rest ? word[k] & UINT64_MAX << (WORD - rest) : 0) | (uint64_t)digit << (WORD - 1 - rest);
}

/* The digits of a number that fill a word at least, and one more, for one user more. */
static Run *longer_run(TcDigits *d, const Number *half, unsigned digit) {
    size_t count = half->count, words = count / WORD + 1;
    Run *run = count > WORD ? half->digits.run : NULL;
    if (run && run->used > count && digit_at(run->word, count) == digit) {
        ++run->users;
        return run;
    }
    if (run && run->used == count) {
        if (count < run->room) {
            put_digit(run->word, count, digit);
            ++run->used;
            ++run->users;
            return run;
        }
        words *= 2; /* it grows digit by digit */
    }
    Run *fresh = new_run(d, words);
    if (!fresh) return NULL;
    memcpy(fresh->word, digits_of(half), (count + WORD - 1) / WORD * sizeof *fresh->word);
    put_digit(fresh->word, count, digit);
    fresh->used = count + 1;
    return fresh;
}

/* The number that a list of these two items is, but for its digits, and its half. False if it is none. */
static bool number_of(const TcTerms *t, const TcTerm items[2], Number *n, Number *half) {
    const TcDigits *d = t->digits;
    unsigned digit = items[0] == d->name[1];
    if (!digit && items[0] != d->name[0]) return false;
    *n = (Number){.half = items[1], .count = 1, .hash = digit};
    *half = (Number){0};
    if (items[1] == d->zero) return digit;
    if (!tc_is_number(t, items[1])) return false;
    *half = *entry_of(t, items[1]);
    n->count = half->count + 1;
    n->hash += half->hash * BASE;
    return true;
}

/* False without memory, or where a number would have more digits than an entry can count. */
static bool fill_digits(TcDigits *d, Number *n, const Number *half, unsigned digit) {
    if (n->count > WORD) return (n->digits.run = longer_run(d, half, digit)) != NULL;
    if (n->count) n->digits.word = half->digits.word | (uint64_t)digit << (WORD - n->count);
    return n->count != 0;
}

TcTerm tc_digit_on(TcTerms *t, const TcTerm *items) {
    Number n, half;
    tc_memory_forget(&digits_in(t)->left);
    if (!number_of(t, items, &n, &half)) return TC_HALF;
    TcTerm number = known_number(t, n.hash, n.count, digits_of(&half), n.half);
    if (number) {
        entry_of(t, number)->half = n.half;
    } else if (fill_digits(t->digits, &n, &half, items[0] == digits_in(t)->name[1])) {
        number = add(t, n, false);
    } else {
        t->failed = true;
    }
    return number;
}

/* Whether the term is a closed list of a digit and something that can be a number, and no number yet. */
static bool digit_list(const TcTerms *t, TcTerm term) {
    const TcNode *n = &t->node[term];
    return n->kind == TC_EXPRESSION && n->length == 2 &&
           (n->ground & (TC_NODE_GROUND | TC_NODE_NUMBER)) == TC_NODE_GROUND &&
           (t->item[n->start] == digits_in(t)->name[0] || t->item[n->start] == digits_in(t)->name[1]);
}

/* Terms of the table that are numbers get their entries, each after its half. */
static bool adopt_numbers(TcTerms *t) {
    size_t extent = t->nodes, count = 0, capacity = 0;
    uint8_t *other = tc_memory_zero(extent, sizeof *other); /* lists of digits around something else */
    TcTerm *open = NULL;
    bool ok = other != NULL;
    for (size_t i = 1; ok && i < extent; ++i) {
        TcTerm term = (TcTerm)i;
        while (ok && digit_list(t, term) && !other[term]) {
            ok = tc_push_u32(tc_memory_bytes, &open, &count, &capacity, term);
            term = t->item[t->node[term].start + 1];
        }
        while (ok && count) {
            term = open[--count];
            const TcTerm items[2] = {t->item[t->node[term].start], t->item[t->node[term].start + 1]};
            Number n, half;
            if (!number_of(t, items, &n, &half)) {
                other[term] = 1;
            } else {
                n.term = term;
                ok = fill_digits(t->digits, &n, &half, items[0] == digits_in(t)->name[1]) && add(t, n, false);
            }
        }
    }
    free(open);
    free(other);
    return ok;
}

static bool is_name(const TcTerms *t, TcTerm term) {
    if (tc_kind(t, term) == TC_STRING) return true;
    if (tc_kind(t, term) != TC_SYMBOL) return false;
    size_t length;
    const char *bytes = tc_bytes(t, term, &length); /* some symbols are not read as the names of constructors */
    return length && bytes[0] != '@' && !memchr(bytes, 0, length);
}

bool tc_digits_declare(TcTerms *t, TcTerm zero, TcTerm even, TcTerm odd) {
    if (!zero || !even || !odd || t->failed || t->inline_small) return false;
    bool list = tc_kind(t, zero) == TC_EXPRESSION && tc_length(t, zero) == 1 &&
                tc_kind(t, tc_item(t, zero, 0)) == TC_STRING;
    TcTerm name = list ? tc_item(t, zero, 0) : zero;
    if (!is_name(t, name) || !is_name(t, even) || !is_name(t, odd) || even == odd || name == even || name == odd)
        return false;
    if (t->digits) return true;
    TcDigits *d = tc_memory_zero(1, sizeof *d);
    if (!d) { t->failed = true; return false; }
    d->zero = zero;
    d->zero_name = name;
    d->name[0] = even;
    d->name[1] = odd;
    prepare_hash(d);
    t->digits = d;
    if (adopt_numbers(t)) return true;
    t->failed = true;
    return false;
}

bool tc_digits_constructors(const TcTerms *t, TcTerm constructor[3]) {
    if (!t->digits) return false;
    constructor[0] = digits_in(t)->zero;
    constructor[1] = digits_in(t)->name[0];
    constructor[2] = digits_in(t)->name[1];
    return true;
}

bool tc_digits_name(const TcTerms *t, TcTerm term) {
    const TcDigits *d = t->digits;
    return d && term && (term == d->zero_name || term == d->name[0] || term == d->name[1]);
}

bool tc_digits_hold(const TcTerms *t, TcTerm number, TcTerm term) {
    if (term == number || term == digits_in(t)->zero || tc_digits_name(t, term)) return true;
    if (!tc_is_number(t, term)) return false;
    const Number *n = entry_of(t, number), *part = entry_of(t, term);
    return part->count < n->count && same_digits(digits_of(n), digits_of(part), part->count);
}

bool tc_digits_count(const TcTerms *t, TcTerm term, size_t *count) {
    if (!t->digits || !term) return false;
    bool number = tc_is_number(t, term);
    *count = number ? entry_of(t, term)->count : 0;
    return number || term == digits_in(t)->zero;
}

/* The digits from place 64 at on, the lowest in the lowest bit, with zeros above the number. */
static uint64_t low_word(const Number *n, size_t at) {
    const uint64_t *word = digits_of(n);
    size_t words = ((size_t)n->count + WORD - 1) / WORD, k = words - 1 - at;
    unsigned spare = (unsigned)(words * WORD - n->count);
    if (at >= words) return 0;
    return spare && k ? word[k] >> spare | word[k - 1] << (WORD - spare) : word[k] >> spare;
}

void tc_digits_read(const TcTerms *t, TcTerm number, uint64_t *words) {
    if (!tc_is_number(t, number)) return;
    const Number *n = entry_of(t, number);
    for (size_t i = 0; WORD * i < n->count; ++i) words[i] = low_word(n, i);
}

TcTerm tc_digits_term(TcTerms *t, const uint64_t *words, size_t count) {
    TcDigits *d = t->digits;
    if (!d || t->failed) return 0;
    tc_memory_forget(&d->left);
    while (count && !words[count - 1]) --count;
    if (!count) return d->zero;
    unsigned spare = (unsigned)__builtin_clzll(words[count - 1]);
    if (count > UINT32_MAX / WORD) { t->failed = true; return 0; }
    Number n = {.count = (uint32_t)(count * WORD - spare)};
    if (n.count == 1) n.half = d->zero;
    for (size_t i = count; i--;) n.hash = n.hash * d->power[WORD] + word_hash(d, words[i]);
    uint64_t *to = &n.digits.word;
    if (count > 1) {
        n.digits.run = new_run(d, count);
        if (!n.digits.run) { t->failed = true; return 0; }
        n.digits.run->used = n.count;
        to = n.digits.run->word;
    }
    for (size_t i = count; i--;) *to++ = words[i] << spare | (spare && i ? words[i - 1] >> (WORD - spare) : 0);
    TcTerm known = known_number(t, n.hash, n.count, digits_of(&n), 0);
    if (!known) return add(t, n, false);
    release(d, &n);
    return known;
}

/* Both begin with their last digits, and where one of them ends stands its zero. */
int tc_digits_order(const TcTerms *t, TcTerm a, TcTerm b) {
    if (a == b) return 0;
    const TcDigits *d = t->digits;
    const Number *x = entry_of(t, a), *y = entry_of(t, b);
    size_t at = 0, shorter = x->count < y->count ? x->count : y->count;
    uint64_t u, v;
    while ((u = low_word(x, at / WORD)) == (v = low_word(y, at / WORD))) at += WORD;
    at += (unsigned)__builtin_ctzll(u ^ v);
    if (at < shorter)
        return tc_term_order(t, d->name[u >> at % WORD & 1], d->name[v >> at % WORD & 1]);
    bool first = x->count == shorter; /* it is the first that ends here */
    TcTerm rest = d->name[low_word(first ? y : x, shorter / WORD) >> shorter % WORD & 1];
    int order = tc_kind(t, d->zero) == TC_EXPRESSION ? tc_term_order(t, d->zero_name, rest) : -1;
    return first ? order : -order;
}

void tc_digits_print(const TcTerms *t, TcTerm number, FILE *out) {
    const Number *n = entry_of(t, number);
    for (uint32_t i = 0; i < n->count; ++i) {
        fputc('(', out);
        tc_print(t, digits_in(t)->name[digit_at(digits_of(n), n->count - 1 - i)], out);
        fputc(' ', out);
    }
    tc_print(t, digits_in(t)->zero, out);
    for (uint32_t i = 0; i < n->count; ++i) fputc(')', out);
}

static bool gone(const TcTerms *t, TcTerm term) {
    return term >= t->nodes || t->node[term].kind == TC_RECYCLED_NODE;
}

void tc_digits_collected(TcTerms *t) {
    TcDigits *d = t->digits;
    for (size_t at = 0; at < d->numbers; ++at) {
        Number *n = &d->number[at];
        if (!n->term) continue;
        if (gone(t, n->term)) {
            release(d, n);
            d->bytes -= sizeof *n;
            *n = (Number){.half = d->unused};
            d->unused = (uint32_t)at + 1;
        } else if (n->half && gone(t, n->half)) {
            n->half = 0;
        }
    }
}

void tc_digits_free(void *digits) {
    TcDigits *d = digits;
    if (!d) return;
    for (size_t at = 0; at < d->numbers; ++at)
        if (d->number[at].term) release(d, &d->number[at]);
    tc_memory_forget(&d->left);
    free(d->number);
    free(d);
}
