/* The edits of a binder agree with their definition: lifting, opening one or
 * more binders, the simultaneous substitutions given as a row, as images of
 * single indices, as fields of a stored expression and as delayed arguments,
 * and closing a term over names or over a closed part.
 *
 * What one edit found out is kept for the next one, in the binder and, once
 * that is released, with the table of terms. So the edits here are made with
 * binders taken and released at random, one or two at a time. After each
 * round a collection drops all terms, and the terms of the next round get
 * their numbers: the I-th term has the same number in every round and is
 * another term there. A term with shared parts is edited in the number of its
 * parts, not of its paths. */
#include "tcalc_binder.h"
#include "tcalc_pool.h"
#include "tcalc_records.h"
#include "tcalc_term_memo.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { NEAR = 5, LEAVES = 24, TERMS = 64, WEIGHT = 48, HANDS = 2, ROW = 40, ENVIRONMENT = 70, WIDE = 10 };

#ifdef TC_MOVE_TABLES
enum { SEEDS = 1, MANY_EDITS = 400 }; /* each new term moves the tables of all terms */
#else
enum { SEEDS = 4, MANY_EDITS = 2000 };
#endif

typedef struct {
    TcTerms *terms;
    TcBinder *hand[HANDS];
    uint64_t random;
    uint32_t terms_of_round;
    TcTerm leaf[LEAVES], term[TERMS];
    uint32_t weight[TERMS]; /* nodes of the term written as a tree */
    TcTerm constant, name[4];
    bool agreed;
} Edits;

static uint32_t choose(Edits *e, uint32_t count) {
    e->random ^= e->random << 13;
    e->random ^= e->random >> 7;
    e->random ^= e->random << 17;
    return (uint32_t)((e->random >> 11) % count);
}

static TcTerm index_at(TcTerms *t, uint64_t i) {
    if (i > UINT32_MAX) return 0;
    TcTerm n = tc_integer(t, (int64_t)i);
    return tc_binding_form(t, TC_BINDER_INDEX, &n, 1);
}

static TcTerm bind(TcTerms *t, TcTerm body) { return body ? tc_binding_form(t, TC_BINDER_LAMBDA, &body, 1) : 0; }

static TcTerm word(TcTerms *t, const char *text) { return tc_symbol(t, text, strlen(text)); }

/* ----- the definition, by recursion on the term ----- */

typedef enum { LIFT, OPEN, IMAGES, CLOSE } Kind;

/* At depth D an index below D is bound inside the term. LIFT adds COUNT to
 * the others. OPEN removes COUNT binders, whose arguments stand in ROW, the
 * outermost first. IMAGES needs an image of every other index, CLOSE makes
 * the terms of ROW the parameters of COUNT new binders. No term is 0. */
typedef struct {
    Kind kind;
    uint32_t count;
    const TcTerm *row;
    const TcBinderImage *image;
} Definition;

static TcTerm defined(TcTerms *t, const Definition *edit, TcTerm term, uint32_t depth) {
    TcBinderTag tag = tc_binder_tag(t, term);
    if (edit->kind == CLOSE) {
        if (tc_kind(t, term) == TC_UNKNOWN) return 0;
        for (uint32_t i = 0; i < edit->count; ++i)
            if (term == edit->row[i]) return index_at(t, (uint64_t)depth + edit->count - 1 - i);
        if (tag == TC_BINDER_NAME) return term;
    }
    if (tag == TC_BINDER_INDEX) {
        uint64_t index = (uint64_t)tc_value(t, tc_item(t, term, 1));
        if (index < depth) return term;
        const Definition lift = {.kind = LIFT, .count = depth};
        switch (edit->kind) {
        case LIFT: return index_at(t, index + edit->count);
        case OPEN:
            if (index - depth >= edit->count) return index_at(t, index - edit->count);
            term = edit->row[edit->count - 1 - (index - depth)];
            return term ? defined(t, &lift, term, 0) : 0;
        case IMAGES:
            for (uint32_t i = 0; i < edit->count; ++i)
                if (edit->image[i].index == index - depth) return defined(t, &lift, edit->image[i].value, 0);
            return 0;
        default: return 0;
        }
    }
    if (tc_kind(t, term) != TC_EXPRESSION) return term;
    uint32_t length = tc_length(t, term);
    TcTerm items[16];
    assert(length <= 16);
    for (uint32_t i = 0; i < length; ++i) {
        bool mark = !i && tag != TC_SYNTAX;
        items[i] = mark ? tc_item(t, term, 0) : defined(t, edit, tc_item(t, term, i), depth + (tag == TC_BINDER_LAMBDA));
        if (!items[i]) return 0;
    }
    return tc_expression(t, items, length);
}

static TcTerm lifted(TcTerms *t, TcTerm term, uint32_t amount) {
    return defined(t, &(Definition){.kind = LIFT, .count = amount}, term, 0);
}

static TcTerm opened(TcTerms *t, TcTerm term, const TcTerm *row, uint32_t count) {
    return defined(t, &(Definition){.kind = OPEN, .row = row, .count = count}, term, 0);
}

static TcTerm closed_over(TcTerms *t, const TcTerm *row, uint32_t count, TcTerm term) {
    TcTerm body = defined(t, &(Definition){.kind = CLOSE, .row = row, .count = count}, term, 0);
    for (uint32_t i = 0; i < count; ++i) body = bind(t, body);
    return body;
}

/* A slot names a binding and all those that it was added to. VALUE has the
 * values of the bindings before this term. One without a value is not read. */
static TcTerm delayed(TcTerms *t, const TcDelayedBinding *env, const TcTerm *value, TcDelayedTerm term) {
    TcTerm row[ENVIRONMENT];
    uint32_t count = 0;
    for (uint32_t i = term.scope; i; i = env[i - 1].outer) ++count;
    for (uint32_t i = term.scope, at = count; i; i = env[i - 1].outer) row[--at] = value[i - 1];
    return opened(t, term.code, row, count);
}

/* No unknown and no index that is bound outside, and no name unless NAMES. */
static bool closed(const TcTerms *t, TcTerm term, bool names, uint32_t depth) {
    TcBinderTag tag = tc_binder_tag(t, term);
    if (tc_kind(t, term) == TC_UNKNOWN || (tag == TC_BINDER_NAME && !names)) return false;
    if (tag == TC_BINDER_INDEX) return (uint64_t)tc_value(t, tc_item(t, term, 1)) < depth;
    for (uint32_t i = 0; i < tc_length(t, term); ++i)
        if (!closed(t, tc_item(t, term, i), names, depth + (tag == TC_BINDER_LAMBDA))) return false;
    return true;
}

/* ----- random terms ----- */

/* All leaves are made in every round, each time in another order. */
static void make_leaves(Edits *e) {
    TcTerms *t = e->terms;
    static const uint32_t index[] = {0, 1, 2, 3, 4, 5, 7, 30, 31, 32, 33, 63, 64, UINT32_MAX - 2, UINT32_MAX - 1, UINT32_MAX};
    enum { INDICES = sizeof index / sizeof *index };
    uint32_t order[LEAVES];
    for (uint32_t i = 0; i < LEAVES; ++i) {
        uint32_t j = choose(e, i + 1);
        order[i] = order[j];
        order[j] = i;
    }
    for (uint32_t i = 0; i < LEAVES; ++i) {
        uint32_t n = order[i], rest = n - INDICES;
        e->leaf[n] = n < INDICES ? index_at(t, index[n]) : rest < 4 ? tc_integer(t, rest) :
            rest < 6 ? tc_unknown(t, rest) : tc_string(t, "text", rest - 4);
        assert(e->leaf[n]);
    }
}

static TcTerm part(Edits *e, uint32_t made, uint32_t *weight) {
    if (made && choose(e, 2)) {
        uint32_t i = choose(e, made);
        if (*weight + e->weight[i] < WEIGHT) {
            *weight += e->weight[i];
            return e->term[i];
        }
    }
    ++*weight;
    switch (choose(e, 8)) {
    case 0: return e->constant;
    case 1: return e->name[choose(e, 4)];
    case 2: return e->leaf[choose(e, LEAVES)];
    default: return e->leaf[choose(e, NEAR)];
    }
}

/* One new node over the leaves and the terms made before. */
static void make_term(Edits *e, uint32_t made) {
    TcTerms *t = e->terms;
    static const char *const head[] = {"f", "g", "pair", "tuple"};
    size_t extent = tc_terms_extent(t);
    do {
        uint32_t form = choose(e, 10), first = 1, length = 2 + choose(e, 3);
        TcTerm items[16];
        e->weight[made] = 1;
        if (form < 3) items[0] = tc_binding(t, TC_BINDER_LAMBDA), length = 2;
        else if (form == 3) items[0] = tc_binding(t, TC_BINDER_APPLY);
        else if (form == 4) first = 0;
        else items[0] = word(t, head[choose(e, 4)]);
        if (form == 5) length = 1 + choose(e, 12);
        for (uint32_t i = first; i < length; ++i) items[i] = part(e, made, &e->weight[made]);
        e->term[made] = tc_expression(t, items, length);
        assert(e->term[made]);
    } while (tc_terms_extent(t) == extent);
    assert(tc_terms_extent(t) == extent + 1);
}

static uint32_t weigh(const TcTerms *t, TcTerm term) {
    uint32_t weight = 1;
    for (uint32_t i = 0; i < tc_length(t, term) && weight < WEIGHT; ++i) weight += weigh(t, tc_item(t, term, i));
    return weight;
}

/* Now and then an answer takes the place of a term. */
static void same(Edits *e, const char *edit, TcTerm found, TcTerm expected) {
    if (!e->agreed) return;
    if (found != expected) {
        fprintf(stderr, "FAIL: %s gives another term than its definition\n", edit);
        e->agreed = false;
        return;
    }
    uint32_t half = e->terms_of_round / 2;
    if (!expected || !half || choose(e, 4)) return;
    uint32_t weight = weigh(e->terms, expected), place = half + choose(e, half);
    if (weight >= WEIGHT) return;
    e->term[place] = expected;
    e->weight[place] = weight;
}

static TcTerm some(Edits *e) { return e->term[choose(e, e->terms_of_round)]; }

/* A row of arguments. Sometimes a few terms alternate in it. */
static uint32_t row_of(Edits *e, TcTerm *row, uint32_t most) {
    uint32_t count = choose(e, 6) ? 1 + choose(e, 5) : choose(e, most + 1);
    TcTerm few[] = {some(e), some(e), e->constant};
    bool repeated = !choose(e, 3);
    for (uint32_t i = 0; i < count; ++i) row[i] = repeated ? few[choose(e, 3)] : some(e);
    return count;
}

/* An answer proposed by the caller is taken only when it is the answer. */
static TcTerm proposal(Edits *e, TcTerm expected) {
    switch (choose(e, 3)) {
    case 0: return 0;
    case 1: return expected;
    default: return some(e);
    }
}

enum { EDITS = 9 };

static void substitution(Edits *e, TcBinder *binder, uint32_t kind) {
    TcTerms *t = e->terms;
    static const uint32_t amounts[] = {0, 1, 1, 2, 3, 5, 31, 32, 33, 64};
    TcTerm body = some(e), row[ROW + 1];
    uint32_t count;
    switch (kind) {
    case 0: {
        uint32_t amount = amounts[choose(e, 10)];
        same(e, "a lift", tc_binder_shift(binder, body, amount), lifted(t, body, amount));
        break;
    }
    case 1:
        row[0] = some(e);
        same(e, "an opening", tc_binder_substitute(binder, body, row[0]), opened(t, body, row, 1));
        break;
    case 2: {
        uint32_t depth = choose(e, 3);
        row[0] = some(e);
        same(e, "an opening below binders", tc_binder_substitute_at(binder, body, depth, row[0]),
             defined(t, &(Definition){.kind = OPEN, .row = row, .count = 1}, body, depth));
        break;
    }
    case 3: {
        count = row_of(e, row, ROW);
        TcTerm expected = opened(t, body, row, count);
        if (choose(e, 2)) same(e, "an instance", tc_binder_instantiate(binder, body, row, count), expected);
        else same(e, "an instance with a proposed answer",
                  tc_binder_readback(binder, (TcBinderInstance){body, row, count}, proposal(e, expected)), expected);
        break;
    }
    case 4: {
        TcBinderImage image[8];
        count = 1 + choose(e, 8);
        for (uint32_t i = 0; i < count; ++i) image[i] = (TcBinderImage){i, some(e)};
        TcTerm found = 0, expected = defined(t, &(Definition){.kind = IMAGES, .image = image, .count = count}, body, 0);
        TcDecision status = tc_binder_substitute_scope(binder, body, image, count, &found);
        same(e, "a substitution of single indices", status == TC_DECIDED_ADMITTED ? found : 0, expected);
        break;
    }
    default: { /* arguments that are fields of an expression, after its head and some others */
        TcTerm fields[ROW + 4] = {word(t, "call"), some(e), some(e), some(e)};
        uint32_t first = 1 + choose(e, 3);
        count = row_of(e, row, ROW);
        memcpy(fields + first, row, count * sizeof *row);
        TcTerm call = tc_expression(t, fields, first + count), expected = opened(t, body, row, count);
        same(e, "an instance at the fields of an expression",
             tc_binder_readback_fields(binder, body, call, first, count, proposal(e, expected)), expected);
        break;
    }
    }
}

static void delayed_arguments(Edits *e, TcBinder *binder) {
    TcTerms *t = e->terms;
    TcDelayedBinding env[ENVIRONMENT];
    TcDelayedTerm root[3];
    TcTerm value[ENVIRONMENT], answer[3];
    uint32_t count = choose(e, 8) ? 1 + choose(e, 6) : 60 + choose(e, 9);
    bool possible = count <= 64;
    for (uint32_t i = 0; i < count; ++i) {
        /* Arguments of arguments of arguments would be too large to write out. */
        TcTerm code = i < 4 ? some(e) : choose(e, 2) ? e->constant : e->leaf[choose(e, NEAR)];
        env[i] = (TcDelayedBinding){{code, choose(e, i + 1)}, i && !choose(e, 9) ? choose(e, i + 1) : i};
        value[i] = delayed(t, env, value, env[i].argument);
        possible &= value[i] != 0;
    }
    for (int i = 0; i < 3; ++i) root[i] = (TcDelayedTerm){some(e), i ? choose(e, count + 1) : count};
    bool answered = tc_binder_delayed(binder, env, count, root, answer, 3);
    for (int i = 0; i < 3; ++i) {
        TcTerm expected = delayed(t, env, value, root[i]);
        possible &= expected != 0;
        if (answered) same(e, "a delayed argument", answer[i], expected);
    }
    if (possible) assert(answered);
    if (count > 64) assert(!answered);
    env[0].outer = 1; /* a slot cannot come before itself */
    assert(!tc_binder_delayed(binder, env, count, root, answer, 3));
}

static void closures(Edits *e, TcBinder *binder) {
    TcTerms *t = e->terms;
    TcTerm subject = some(e), names[] = {e->name[choose(e, 2)], e->name[2 + choose(e, 2)]};
    uint32_t count = 1 + choose(e, 2);
    TcTerm function = tc_binder_capture(t, names, count, subject);
    same(e, "closing over names", function, closed_over(t, names, count, subject));
    if (function) {
        for (uint32_t i = 0; i < count; ++i) function = tc_item(t, function, 1);
        same(e, "opening what was closed", tc_binder_instantiate(binder, function, names, count), subject);
    }
    /* A part of the subject, or any other term. An open one has no function. */
    TcTerm part = choose(e, 4) ? subject : some(e);
    while (choose(e, 3) && tc_length(t, part) > 1 && tc_binder_tag(t, part) != TC_BINDER_INDEX)
        part = tc_item(t, part, 1 + choose(e, tc_length(t, part) - 1));
    same(e, "closing over a part", tc_binder_abstract(t, part, subject),
         closed(t, part, true, 0) ? closed_over(t, &part, 1, subject) : 0);
    if ((tc_locally_closed(t, subject) == TC_DECIDED_ADMITTED) != closed(t, subject, false, 0)) {
        if (e->agreed) fprintf(stderr, "FAIL: a term is closed when it has no loose index, no name and no unknown\n");
        e->agreed = false;
    }
}

static void spines(Edits *e, TcBinder *binder) {
    TcTerms *t = e->terms;
    TcTerm tag = word(t, choose(e, 2) ? "f" : "app"), call = some(e);
    uint32_t arguments = choose(e, 5), found;
    for (uint32_t i = 0; i < arguments; ++i) call = tc_expression(t, (TcTerm[]){tag, call, some(e)}, 3);
    TcTerm head = call;
    uint32_t count = 0;
    while (tc_length(t, head) == 3 && tc_item(t, head, 0) == tag) {
        head = tc_item(t, head, 1);
        ++count;
    }
    /* A shorter call of the same tag has no function. */
    if (tc_length(t, head) && tc_item(t, head, 0) == tag) return;
    same(e, "the head of a call", tc_binder_spine(binder, tag, call, &found), head);
    if (found != count && e->agreed) {
        fprintf(stderr, "FAIL: a call has another number of arguments\n");
        e->agreed = false;
    }
}

static bool random_edits(uint64_t seed, uint32_t terms, uint32_t rounds, uint32_t edits) {
    Edits e = {.terms = tc_terms_new(), .random = seed, .terms_of_round = terms, .agreed = true};
    assert(e.terms);
    /* Words, names and the marks of the binder forms keep their numbers. */
    static const char *const words[] = {"f", "g", "pair", "tuple", "app", "call"};
    for (size_t i = 0; i < sizeof words / sizeof *words; ++i) assert(word(e.terms, words[i]));
    static const TcBinderTag tags[] = {TC_BINDER_LAMBDA, TC_BINDER_APPLY, TC_BINDER_INDEX};
    for (size_t i = 0; i < sizeof tags / sizeof *tags; ++i) assert(tc_binding(e.terms, tags[i]));
    e.constant = word(e.terms, "c");
    for (int i = 0; i < 2; ++i) {
        TcTerm n = tc_integer(e.terms, i);
        e.name[i] = tc_binding_form(e.terms, TC_BINDER_NAME, &n, 1);
        e.name[2 + i] = word(e.terms, i ? "y" : "x");
    }
    size_t kept = tc_terms_extent(e.terms);
    TcTerm last = 0;
    for (uint32_t round = 0; round < rounds && e.agreed; ++round) {
        make_leaves(&e);
        for (uint32_t i = 0; i < terms; ++i) make_term(&e, i);
        assert(!round || e.term[terms - 1] == last);
        last = e.term[terms - 1];
        /* In most rounds a binder is kept for many edits, over the
         * collection too. In the others it soon has another user. */
        uint32_t kept_for = round % 4 ? 500 : 3;
        for (uint32_t i = 0; i < edits && e.agreed; ++i) {
            TcBinder **hand = &e.hand[choose(&e, HANDS)];
            if (!*hand) *hand = tc_binder_new(e.terms);
            TcBinder *binder = *hand;
            assert(binder);
            /* Each kind of edit has rounds in which it comes first. */
            uint32_t kind = i < edits / 4 ? round % EDITS : choose(&e, EDITS);
            switch (kind) {
            case 6: delayed_arguments(&e, binder); break;
            case 7: closures(&e, binder); break;
            case 8: spines(&e, binder); break;
            default: substitution(&e, binder, kind); break;
            }
            if (choose(&e, kept_for)) continue;
            tc_binder_free(binder);
            *hand = NULL;
        }
        /* The next terms get the numbers of these, whoever holds a binder. */
        assert(tc_terms_collect(e.terms, kept, NULL, 0));
    }
    for (int i = 0; i < HANDS; ++i) tc_binder_free(e.hand[i]);
    tc_terms_free(e.terms);
    return e.agreed;
}

/* A term with the indices FIRST and LAST and all those in ROW. */
static TcTerm with_indices(TcTerms *t, uint32_t first, const TcTerm *row, uint32_t count, uint32_t last) {
    TcTerm items[WIDE + 3] = {word(t, "f"), index_at(t, first)};
    assert(count <= WIDE);
    for (uint32_t i = 0; i < count; ++i) items[i + 2] = row[i];
    items[count + 2] = index_at(t, last);
    return tc_expression(t, items, count + 3);
}

/* So many edits of one term that some of them meet in one place of a table:
 * they differ in the argument, the amount, the number of arguments and the
 * number of binders around the term. */
static bool crowded(void) {
    enum { MANY = 3000, FAR = 31, DEPTH = 700 };
    Edits e = {.terms = tc_terms_new(), .agreed = true};
    TcTerms *t = e.terms;
    TcBinder *binder = tc_binder_new(t);
    TcTerm indices[WIDE], row[WIDE + FAR];
    for (uint32_t i = 0; i < WIDE; ++i) indices[i] = index_at(t, i);
    TcTerm two = with_indices(t, 0, NULL, 0, 1), far = with_indices(t, 0, NULL, 0, FAR);
    TcTerm wide = with_indices(t, 0, indices, WIDE, FAR);
    for (uint32_t i = 0; i < WIDE + FAR; ++i) row[i] = tc_string(t, "argument", i % 8);
    for (uint32_t i = 1; i <= MANY; ++i) {
        TcTerm argument = tc_integer(t, i);
        same(&e, "one of many openings", tc_binder_substitute(binder, two, argument), opened(t, two, &argument, 1));
        same(&e, "one of many lifts", tc_binder_shift(binder, two, i), lifted(t, two, i));
        row[FAR - 1] = argument;
        same(&e, "one of many instances", tc_binder_instantiate(binder, two, row + FAR - 2, 2),
             opened(t, two, row + FAR - 2, 2));
        /* COUNT arguments, of which the term reads the last ones. */
        uint32_t count = 2 + i % (FAR - 1);
        for (uint32_t change = 0; i <= MANY / 6 && count + change <= FAR; ++change) {
            const TcTerm *arguments = row + FAR - (count + change);
            same(&e, "an instance of another width", tc_binder_instantiate(binder, far, arguments, count + change),
                 opened(t, far, arguments, count + change));
            if (count + change <= WIDE) continue;
            same(&e, "an instance with many arguments", tc_binder_instantiate(binder, wide, arguments, count + change),
                 opened(t, wide, arguments, count + change));
        }
    }
    /* The same terms below another number of binders each time, first below
     * more and more, then below fewer and fewer. Their indices lie far apart,
     * so a lift gives them another image below 100 binders more. */
    TcTerm part[] = {word(t, "pair"), 0, 0, word(t, "end")};
    for (uint32_t i = 0; i < WIDE; ++i) {
        indices[i] = index_at(t, (i + 1) * DEPTH / WIDE);
        part[3] = tc_expression(t, (TcTerm[]){word(t, "f"), indices[i], part[3]}, 3);
    }
    part[2] = with_indices(t, 0, indices, WIDE, DEPTH);
    for (uint32_t i = 1; i < 2 * DEPTH; ++i) {
        uint32_t depth = i < DEPTH ? i : 2 * DEPTH - i, amount = i < DEPTH ? 7 : 8;
        part[1] = tc_integer(t, depth);
        TcTerm around = tc_expression(t, part, 4);
        for (uint32_t k = 0; k < depth; ++k) around = bind(t, around);
        same(&e, "a lift below many binders", tc_binder_shift(binder, around, amount), lifted(t, around, amount));
    }
    tc_binder_free(binder);
    tc_terms_free(t);
    return e.agreed;
}

/* The first edit after a collection meets another record at the number of an
 * earlier one. Its indices stand in the opposite order there. Its fields are
 * read without a walk, or else the edit has many arguments. */
static void recycled_record(bool fields) {
    TcTerms *t = tc_terms_new();
    TcBinder *binder = tc_binder_new(t);
    TcTerm call[WIDE + 1], record[WIDE + 1], expected[WIDE + 1], index[WIDE], earlier = 0;
    call[0] = record[0] = expected[0] = word(t, "f");
    for (uint32_t i = 0; i < WIDE; ++i) {
        index[i] = index_at(t, i);
        call[i + 1] = tc_string(t, "argument", i % 8);
    }
    call[WIDE] = word(t, "last");
    TcTerm arguments = tc_expression(t, call, WIDE + 1);
    size_t kept = tc_terms_extent(t);
    for (uint32_t turn = 0; turn < 4; ++turn) {
        for (uint32_t i = 0; i < WIDE; ++i) {
            uint32_t j = turn & 1 ? i : WIDE - 1 - i;
            record[i + 1] = index[j];
            expected[i + 1] = call[WIDE - j]; /* index 0 is the last argument */
        }
        TcTerm term = tc_expression(t, record, WIDE + 1);
        assert(!earlier || term == earlier);
        earlier = term;
        assert((fields ? tc_binder_readback_fields(binder, term, arguments, 1, WIDE, 0) :
                         tc_binder_instantiate(binder, term, call + 1, WIDE)) == tc_expression(t, expected, WIDE + 1));
        assert(tc_terms_collect(t, kept, NULL, 0));
    }
    tc_binder_free(binder);
    tc_terms_free(t);
}

/* The suspended function is open in the state but independent of
 * the surrounding binder. Preserve the presentation of this very
 * occurrence, including a spelling distinct from the node's default. */
static void retained_occurrence(void) {
    TcTerms *t = tc_terms_new();
    TcTerm identity = bind(t, index_at(t, 0)), f = tc_unknown(t, 0);
    TcSpelling x = tc_spell(t, identity, "x.", 2, (TcSpelling[]){0, 0}, 2);
    TcSpelling y = tc_spell(t, identity, "y.", 2, (TcSpelling[]){0, 0}, 2);
    TcTerm waiting = tc_binding_form(t, TC_BINDER_APPLY, (TcTerm[]){f, identity}, 2);
    TcSpelling first = tc_spell_like(t, waiting, 0, (TcSpelling[]){0, 0, x}, 3);
    TcSpelling second = tc_spell_like(t, waiting, 0, (TcSpelling[]){0, 0, y}, 3);
    assert(first && second && first != second && tc_spelling(t, waiting) == first);
    TcTerm ignore = bind(t, waiting), data = identity;
    TcSpelling body = tc_spell(t, ignore, "z.", 2, (TcSpelling[]){0, second}, 2);
    TcTerm redex = tc_binding_form(t, TC_BINDER_APPLY, (TcTerm[]){ignore, data}, 2);
    TcSpelling source = tc_spell_like(t, redex, 0, (TcSpelling[]){0, body, x}, 3);
    size_t entries = t->labels_len;
    for (unsigned i = 0; i < 128; ++i) {
        TcSpelling actual = tc_product_spelling(t, NULL, NULL, 0, 0, 0, redex, source, redex, waiting, 0, NULL);
        assert(actual == second && tc_spell_child(t, actual, 2) == y);
    }
    assert(entries == t->labels_len);
    /* When the argument does supply the loose index, its binder
     * spelling travels with it to the result. */
    TcTerm use = tc_binding_form(t, TC_BINDER_APPLY, (TcTerm[]){f, index_at(t, 0)}, 2);
    assert(!tc_indices_within(t, use, 0));
    TcTerm lambda = bind(t, use);
    TcSpelling fn = tc_spell(t, lambda, "z.", 2, (TcSpelling[]){0, 0}, 2);
    TcTerm call = tc_binding_form(t, TC_BINDER_APPLY, (TcTerm[]){lambda, identity}, 2);
    TcSpelling active = tc_spell_like(t, call, 0, (TcSpelling[]){0, fn, y}, 3);
    TcSpelling got = tc_product_spelling(t, NULL, NULL, 0, 0, 0, call, active, call, waiting, 0, NULL);
    assert(got && tc_spell_child(t, got, 2) == y && tc_spelling(t, waiting) == first);
    /* (p. ((z. z (x. x)) (u. p (y. y)))) reduces to p (y. y)
     * under p. The body of z, and the result under p, have the same
     * term number. They refer to different occurrences of identity. */
    TcTerm local = tc_binding_form(t, TC_BINDER_APPLY, (TcTerm[]){index_at(t, 0), identity}, 2);
    TcTerm distant = tc_binding_form(t, TC_BINDER_APPLY, (TcTerm[]){index_at(t, 1), identity}, 2);
    assert(!tc_indices_within(t, local, 0));
    TcSpelling local_style = tc_spell_like(t, local, 0, (TcSpelling[]){0, 0, x}, 3);
    TcSpelling distant_style = tc_spell_like(t, distant, 0, (TcSpelling[]){0, 0, y}, 3);
    TcTerm left = bind(t, local), right = bind(t, distant);
    TcSpelling left_style = tc_spell(t, left, "z.", 2, (TcSpelling[]){0, local_style}, 2);
    TcSpelling right_style = tc_spell(t, right, "u.", 2, (TcSpelling[]){0, distant_style}, 2);
    TcTerm app = tc_binding_form(t, TC_BINDER_APPLY, (TcTerm[]){left, right}, 2);
    TcSpelling app_style = tc_spell_like(t, app, 0, (TcSpelling[]){0, left_style, right_style}, 3);
    TcTerm wrapped = bind(t, app);
    TcSpelling original = tc_spell(t, wrapped, "p.", 2, (TcSpelling[]){0, app_style}, 2);
    TcTerm reduced = 0;
    uint64_t remaining = 10000;
    assert(tc_frame_value(t, wrapped, &reduced, &remaining) == TC_DECIDED_ADMITTED && reduced == left);
    TcSpelling written = tc_product_spelling(t, NULL, NULL, 0, 0, 0, wrapped, original, wrapped, reduced, 0, NULL);
    assert(tc_spell_child(t, tc_spell_child(t, written, 1), 2) == y);
    tc_terms_free(t);
}

/* Re-entering a shared result can change the name at the root or at
 * either child. Two equally printed binder positions must remain
 * independently substitutable when their actual arguments differ. */
static void shared_spellings(void) {
    TcTerms *t = tc_terms_new();
    TcTerm identity = bind(t, index_at(t, 0));
    TcTerm pair = tc_expression(t, (TcTerm[]){word(t, "pair"), identity, identity}, 3);
    const TcSpelling none[2] = {0};
    TcSpelling x = tc_spell(t, identity, "x.", 2, none, 2);
    TcSpelling y = tc_spell(t, identity, "y.", 2, none, 2);
    TcSpelling both[3] = {0, x, x}, mixed[3] = {0, x, y};
    TcSpelling first = tc_spell_like(t, pair, 0, both, 3);
    size_t entries = t->labels_len;
    for (unsigned i = 0; i < 128; ++i)
        assert(tc_spell_like(t, pair, 0, both, 3) == first);
    assert(t->labels_len == entries);
    TcSpelling actual = tc_spell_like(t, pair, 0, mixed, 3);
    assert(actual != first && tc_spell_child(t, actual, 2) == y);
    TcSpelling parameters = tc_spelling_parameters(t, pair, first);
    TcSpelling left = tc_spell_child(t, parameters, 1), right = tc_spell_child(t, parameters, 2);
    assert(left && right && t->labels[left + 1] != t->labels[right + 1]);
    TcSpelling a = tc_spelling_instance(t, parameters, actual, left);
    TcSpelling b = tc_spelling_instance(t, parameters, actual, right);
    assert(a && b && t->labels[a + 1] == t->labels[x + 1] && t->labels[b + 1] == t->labels[y + 1]);
    TcTerm outer = bind(t, identity);
    TcSpelling canonical = tc_spell(t, outer, "v.", 2, (TcSpelling[]){0, x}, 2);
    TcSpelling sibling = tc_spell(t, outer, "v.", 2, (TcSpelling[]){0, y}, 2);
    TcSpelling rebuilt = tc_spell_like(t, outer, sibling, (TcSpelling[]){0, x}, 2);
    assert(rebuilt && rebuilt != canonical && t->labels[rebuilt + 1] == t->labels[sibling + 1]);
    assert(tc_spell_child(t, rebuilt, 1) == x && tc_spell_child(t, sibling, 1) == y);
    tc_terms_free(t);
}

/* The names that a term was written with go with it. A term that gets its
 * number has none, and one that stays has the names that it had. */
static void names_of_a_term(void) {
    TcTerms *t = tc_terms_new();
    TcTerm f = word(t, "f");
    size_t kept = tc_terms_extent(t);
    TcTerm low = bind(t, f), stays = bind(t, bind(t, low)), high = bind(t, stays), named[] = {low, stays, high};
    const TcSpelling none[] = {0, 0};
    for (int i = 0; i < 3; ++i) assert(tc_spell(t, named[i], "x", 1, none, 2) == tc_spelling(t, named[i]));
    assert(tc_terms_collect(t, kept, &stays, 1));
    assert(tc_spelling(t, low) && tc_spelling(t, stays) && !tc_spelling(t, high));
    TcTerm other = tc_expression(t, (TcTerm[]){f, stays}, 2);
    assert(other == high && !tc_spelling(t, other));
    assert(tc_terms_collect(t, kept, &other, 1));
    assert(tc_spelling(t, stays));
    assert(tc_terms_collect(t, kept, &f, 1));
    for (int i = 0; i < 4; ++i) {
        other = tc_expression(t, (TcTerm[]){f, other, f}, 3);
        assert(other <= high && !tc_spelling(t, other));
    }
    tc_terms_free(t);
}

/* A part is used twice at each level and every third level is a binder.
 * Both parameters and the binder just around them are used at the bottom. */
static TcTerm doubled(TcTerms *t, uint32_t levels, TcTerm first, TcTerm second) {
    TcTerm items[] = {word(t, "pair"), first, tc_expression(t, (TcTerm[]){word(t, "pair"), second, index_at(t, 0)}, 3)};
    TcTerm term = tc_expression(t, items, 3);
    for (uint32_t i = 0; i < levels; ++i) {
        items[1] = items[2] = i % 3 ? term : bind(t, term);
        term = tc_expression(t, items, 3);
    }
    return term;
}

/* A substitution underneath d lambdas inserts its source lifted by d.
 * Check the proposed target against the same surrounding lambdas. */
static bool lifted_image(TcTerms *t, TcBinder *b, TcTerm source, uint32_t d, TcTerm target) {
    TcTerm body = index_at(t, d);
    for (uint32_t j = 0; j < d; ++j) {
        body = bind(t, body);
        target = bind(t, target);
    }
    size_t before = tc_terms_extent(t);
    bool ok = tc_binder_images_agree(b, (TcBinderInstance){body, &source, 1},
                                    (TcBinderInstance){target, NULL, 0});
    assert(tc_terms_extent(t) == before);
    return ok;
}

static void shift_comparisons(bool compact, bool inline_small) {
    TcTerms *t = tc_terms_new_compact(compact);
    assert(t && (!inline_small || tc_terms_enable_inline_small(t)));
    TcBinder *b = tc_binder_new(t);
    assert(b);
    TcTerm f = word(t, "pair"), x = index_at(t, 0), y = index_at(t, 2), z = index_at(t, 5);
    TcTerm under = bind(t, tc_expression(t, (TcTerm[]){f, x, y}, 3));
    TcTerm shifted = bind(t, tc_expression(t, (TcTerm[]){f, x, z}, 3));
    TcTerm captured = bind(t, tc_expression(t, (TcTerm[]){f, index_at(t, 3), z}, 3));
    assert(lifted_image(t, b, under, 3, shifted) && shifted == lifted(t, under, 3));
    assert(!lifted_image(t, b, under, 3, captured));
    assert(!lifted_image(t, b, under, 2, shifted));
    assert(!lifted_image(t, b, under, 3, 0));
    assert(!lifted_image(t, b, UINT32_MAX, 3, shifted));
    TcTerm high = index_at(t, UINT32_MAX);
    assert(lifted_image(t, b, index_at(t, UINT32_MAX-1u), 1, high));
    assert(!lifted_image(t, b, high, 1, x));
    assert(!tc_binder_shift(b, high, UINT32_MAX));
    /* A private binding head must agree, even when both arguments
     * lift identically. An integer with the same code is a scalar. */
    TcTerm q = tc_binding_form(t, TC_BINDER_QUOTE, &y, 1);
    TcTerm quoted = tc_binding_form(t, TC_BINDER_QUOTE, &z, 1);
    TcTerm dropped = tc_binding_form(t, TC_BINDER_DROP, &z, 1);
    TcTerm ordinary = tc_expression(t, (TcTerm[]){tc_integer(t, TC_BINDER_QUOTE), z}, 2);
    assert(lifted_image(t, b, q, 3, quoted));
    assert(quoted == lifted(t, q, 3));
    assert(!lifted_image(t, b, q, 3, dropped));
    assert(!lifted_image(t, b, q, 3, ordinary));
    /* The comparison has a finite work list and a finite step count.
     * A shared closed child takes a single step, whatever its size. */
    TcTerm shared = doubled(t, 90, f, f);
    TcTerm left = tc_expression(t, (TcTerm[]){f, shared, y}, 3);
    TcTerm right = tc_expression(t, (TcTerm[]){f, shared, z}, 3);
    assert(lifted_image(t, b, left, 3, right));
    TcTerm wide[34], wider[34];
    wide[0] = wider[0] = f;
    for (unsigned j = 1; j < 34; ++j) { wide[j] = y; wider[j] = z; }
    left = tc_expression(t, wide, 34);
    right = tc_expression(t, wider, 34);
    assert(!lifted_image(t, b, left, 3, right));
    assert(tc_binder_shift(b, left, 3) == right);
    left = doubled(t, 90, index_at(t, 30), f);
    right = doubled(t, 90, index_at(t, 33), f);
    assert(!lifted_image(t, b, left, 3, right));
    assert(tc_binder_shift(b, left, 3) == right);
    tc_binder_free(b);
    tc_terms_free(t);
}

static void shared_parts(void) {
    enum { LEVELS = 90, BINDERS = 30 };
    TcTerms *t = tc_terms_new();
    TcBinder *binder = tc_binder_new(t);
    TcTerm x = word(t, "x"), y = word(t, "y"), a = index_at(t, BINDERS), b = index_at(t, BINDERS + 1);
    TcTerm open = doubled(t, LEVELS, a, b), closed = doubled(t, LEVELS, x, y), half = doubled(t, LEVELS, x, a);
    assert(open && closed && half);
    assert(tc_binder_shift(binder, open, 5) == doubled(t, LEVELS, index_at(t, BINDERS + 5), index_at(t, BINDERS + 6)));
    assert(tc_binder_substitute(binder, open, x) == half);
    assert(tc_binder_instantiate(binder, open, (TcTerm[]){y, x}, 2) == closed);
    assert(tc_binder_capture(t, (TcTerm[]){y, x}, 2, closed) == bind(t, bind(t, open)));
    assert(tc_binder_abstract(t, x, half) == 0 && tc_binder_abstract(t, y, doubled(t, LEVELS, x, y)));
    assert(tc_locally_closed(t, closed) == TC_DECIDED_ADMITTED && tc_locally_closed(t, open) == TC_DECIDED_DECLINED);
    tc_binder_free(binder);
    tc_terms_free(t);
}

/* Stamped memo rollover (UINT32_MAX -> 0 -> 1), nonempty -> empty -> regrow,
 * backward-shift replacement/deletion, and growth copying only live-epoch keys. */
static void test_stamped_memo_rollover_and_regrow(void) {
    TcStampedMemo m = {0};
    for (uint32_t i = 1; i <= 40; ++i)
        assert(tc_stamped_memo_put(&m, (uint64_t)i * 17u + 3u, i + 100u));
    assert(m.epoch == 1 && m.used == 40 && m.capacity >= 64);
    for (uint32_t i = 1; i <= 40; ++i)
        assert(tc_stamped_memo_get(&m, (uint64_t)i * 17u + 3u) == i + 100u);

    /* Clear in O(1), verify stale misses, insert subset, grow past capacity. */
    tc_stamped_memo_clear(&m);
    assert(m.epoch == 2 && m.used == 0);
    for (uint32_t i = 1; i <= 40; ++i)
        assert(tc_stamped_memo_get(&m, (uint64_t)i * 17u + 3u) == 0);
    size_t cap_before = m.capacity;
    for (uint32_t i = 1; i <= 100; ++i)
        assert(tc_stamped_memo_put(&m, (uint64_t)i * 31u + 5u, i + 500u));
    assert(m.capacity > cap_before && m.used == 100);
    /* Keys from epoch 1 must not reappear after growth. */
    for (uint32_t i = 1; i <= 40; ++i) {
        uint64_t k = (uint64_t)i * 17u + 3u;
        bool collides = false;
        for (uint32_t j = 1; j <= 100; ++j)
            if ((uint64_t)j * 31u + 5u == k) collides = true;
        if (!collides) assert(tc_stamped_memo_get(&m, k) == 0);
    }

    /* Update and backward-shift delete down to empty, then re-insert. */
    for (uint32_t i = 1; i <= 100; ++i)
        tc_stamped_memo_replace(&m, (uint64_t)i * 31u + 5u, i + 700u);
    for (uint32_t i = 1; i <= 100; ++i)
        assert(tc_stamped_memo_get(&m, (uint64_t)i * 31u + 5u) == i + 700u);
    for (uint32_t i = 1; i <= 100; ++i)
        tc_stamped_memo_replace(&m, (uint64_t)i * 31u + 5u, 0);
    assert(m.used == 0);
    for (uint32_t i = 1; i <= 100; ++i)
        assert(tc_stamped_memo_get(&m, (uint64_t)i * 31u + 5u) == 0);

    /* Nonempty -> empty -> regrow via shrink_or_clear. */
    assert(m.capacity > 64);
    assert(tc_stamped_memo_put(&m, 9999u, 42u));
    assert(m.used == 1);
    tc_stamped_memo_shrink_or_clear(&m, 64);
    assert(m.slots == NULL && m.capacity == 0 && m.used == 0 && m.epoch == 1);
    assert(tc_stamped_memo_get(&m, 9999u) == 0);
    for (uint32_t i = 1; i <= 70; ++i)
        assert(tc_stamped_memo_put(&m, (uint64_t)i * 13u, i + 900u));
    assert(m.capacity >= 128 && m.used == 70);

    /* Deliberate 32-bit epoch rollover: epoch 1 -> UINT32_MAX -> 0 -> 1. */
    uint64_t k_e1 = 13u, k_emax = 0x123456789abcdef0ULL;
    assert(tc_stamped_memo_get(&m, k_e1) == 901u);
    m.epoch = UINT32_MAX;
    m.used = 0;
    assert(tc_stamped_memo_put(&m, k_emax, 777u));
    assert(tc_stamped_memo_get(&m, k_emax) == 777u);
    assert(tc_stamped_memo_get(&m, k_e1) == 0);
    tc_stamped_memo_clear(&m);
    assert(m.epoch == 1 && m.used == 0);
    assert(tc_stamped_memo_get(&m, k_e1) == 0);
    assert(tc_stamped_memo_get(&m, k_emax) == 0);
    assert(tc_stamped_memo_put(&m, k_e1, 1234u));
    assert(tc_stamped_memo_get(&m, k_e1) == 1234u);
    tc_stamped_memo_free(&m);

    /* Same suite for TcStampedTripleMemo. */
    TcStampedTripleMemo tm = {0};
    for (uint32_t i = 1; i <= 40; ++i)
        assert(tc_stamped_triple_put(&tm, i & 7u, i * 3u, i * 5u, i + 200u));
    assert(tm.epoch == 1 && tm.used == 40);
    tc_stamped_triple_clear(&tm);
    assert(tm.epoch == 2 && tm.used == 0);
    for (uint32_t i = 1; i <= 40; ++i)
        assert(tc_stamped_triple_get(&tm, i & 7u, i * 3u, i * 5u) == 0);
    for (uint32_t i = 1; i <= 100; ++i)
        assert(tc_stamped_triple_put(&tm, 9u, i, i + 10u, i + 300u));
    assert(tm.capacity > 64 && tm.used == 100);
    for (uint32_t i = 1; i <= 100; ++i)
        tc_stamped_triple_replace(&tm, 9u, i, i + 10u, i + 300u, i + 400u);
    for (uint32_t i = 1; i <= 100; ++i)
        assert(tc_stamped_triple_get(&tm, 9u, i, i + 10u) == i + 400u);
    for (uint32_t i = 1; i <= 100; ++i)
        tc_stamped_triple_replace(&tm, 9u, i, i + 10u, i + 400u, 0);
    assert(tm.used == 0);
    assert(tc_stamped_triple_put(&tm, 1u, 2u, 3u, 88u));
    tc_stamped_triple_shrink_or_clear(&tm, 64);
    assert(tm.slots == NULL && tm.capacity == 0 && tm.used == 0 && tm.epoch == 1);
    for (uint32_t i = 1; i <= 70; ++i)
        assert(tc_stamped_triple_put(&tm, 1u, i, i + 1u, i + 50u));
    assert(tc_stamped_triple_get(&tm, 1u, 1u, 2u) == 51u);
    tm.epoch = UINT32_MAX;
    tm.used = 0;
    assert(tc_stamped_triple_put(&tm, 2u, 7u, 8u, 999u));
    tc_stamped_triple_clear(&tm);
    assert(tm.epoch == 1 && tm.used == 0);
    assert(tc_stamped_triple_get(&tm, 1u, 1u, 2u) == 0);
    assert(tc_stamped_triple_get(&tm, 2u, 7u, 8u) == 0);
    assert(tc_stamped_triple_put(&tm, 1u, 1u, 2u, 61u));
    assert(tc_stamped_triple_get(&tm, 1u, 1u, 2u) == 61u);
    tc_stamped_triple_free(&tm);
}

/* Build a small shared DAG guaranteed to collide in LOCAL_EDIT_ROWS (4096) and hit
 * EditWork.overflow: pick two consecutive IDs (a ^ b == 1) and visit a at depth 0
 * and b twice at depth 1 inside a 5-child expression so edit_records runs. */
static TcTerm make_overflow_dag(TcTerms *t, TcTerm f, TcTerm tag_seed, TcTerm idx0, TcTerm idx1) {
    TcTerm pair_sym = word(t, "pair");
    TcTerm salts[16];
    for (uint32_t k = 0; k < 16; ++k) salts[k] = tc_integer(t, (int64_t)(k + 100));
    TcTerm prev = 0, a = 0, b = 0;
    for (uint32_t k = 0; k < 16; ++k) {
        TcTerm cur = tc_expression(t, (TcTerm[]){f, tag_seed, idx0, salts[k]}, 4);
        assert(cur);
        if (prev && ((prev ^ cur) == 1u)) { a = prev; b = cur; break; }
        prev = cur;
    }
    assert(a && b);
    TcTerm under_lam = bind(t, tc_expression(t, (TcTerm[]){pair_sym, b, b}, 3));
    return tc_expression(t, (TcTerm[]){f, a, under_lam, idx1, tag_seed}, 5);
}

/* Exercise all 13 TcBinder secondary caches + EditWork.overflow + ProductWork.done
 * across a single phase, asserting every answer agrees with the oracle. */
static void exercise_all_binder_tables(TcTerms *t, TcBinder *binder, uint32_t phase,
                                       TcTerm f, TcTerm g, TcTerm app_tag,
                                       TcTerm *out_probe_body) {
    TcTerm tag = tc_integer(t, (int64_t)(10000 + phase * 100));
    TcTerm idx[12];
    for (uint32_t i = 0; i < 12; ++i) idx[i] = index_at(t, i);

    /* Phase-dependent open body at the same recycled IDs across collections. */
    TcTerm open_body = (phase & 1u)
        ? tc_expression(t, (TcTerm[]){f, idx[0], tc_expression(t, (TcTerm[]){g, idx[1], tag}, 3)}, 3)
        : tc_expression(t, (TcTerm[]){g, tc_expression(t, (TcTerm[]){f, idx[1], tag}, 3), idx[0]}, 3);
    if (out_probe_body) *out_probe_body = open_body;

    /* 1. Warm tuple_requests >= 128 and plan_requests >= 256 so tuples + plans allocate. */
    TcTerm base_args[32];
    for (uint32_t i = 0; i < 32; ++i) base_args[i] = tc_integer(t, (int64_t)(phase * 1000 + i + 1));
    for (uint32_t i = 0; i < 16; ++i) {
        for (uint32_t j = 0; j < 18; ++j) {
            TcTerm pair_args[2] = {base_args[i], base_args[j]};
            TcTerm got = tc_binder_instantiate(binder, open_body, pair_args, 2);
            assert(got == opened(t, open_body, pair_args, 2));
        }
    }

    /* 2. substitutions (normal + unused-arg parameter=0) & openings. */
    TcTerm skip0 = (phase & 1u)
        ? tc_expression(t, (TcTerm[]){f, idx[1], tag}, 3)
        : tc_expression(t, (TcTerm[]){g, tag, idx[1]}, 3);
    assert(tc_binder_substitute(binder, open_body, base_args[0]) == opened(t, open_body, &base_args[0], 1));
    assert(tc_binder_substitute(binder, open_body, base_args[0]) == opened(t, open_body, &base_args[0], 1));
    assert(tc_binder_instantiate(binder, skip0, &base_args[1], 1) == opened(t, skip0, &base_args[1], 1));
    assert(tc_binder_instantiate(binder, skip0, &base_args[2], 1) == opened(t, skip0, &base_args[2], 1));

    /* 3. shifts + lifts + origins + indices (chained shifts and inverse shift). */
    TcTerm s1 = tc_binder_shift(binder, open_body, 2);
    assert(s1 == lifted(t, open_body, 2));
    TcTerm s2 = tc_binder_shift(binder, s1, 3);
    assert(s2 == lifted(t, open_body, 5));
    uint32_t amount = 0;
    assert(tc_binder_shift_origin(binder, t, s1, &amount) == open_body && amount == 2);
    assert(tc_binder_shift_origin(binder, t, s2, &amount) == open_body && amount == 5);
    assert(!tc_binder_shift_origin(binder, t, s1, NULL));
    assert(!tc_binder_shift_origin(NULL, t, s1, &amount));
    assert(!tc_binder_shift_origin(binder, t, UINT32_MAX, &amount));
    assert(!tc_binder_shift_origin(binder, t, tag, &amount));
    /* Protecting #0 changes the meaning of this very same displacement. */
    TcTerm shifted_under = tc_item(t, tc_binder_shift(binder, bind(t, open_body), 2), 1);
    assert(shifted_under && shifted_under != open_body && shifted_under != s1);
    assert(!tc_binder_shift_origin(binder, t, shifted_under, &amount));
    assert(amount == 5);
    assert(tc_binder_substitute(binder, s2, base_args[0]) == opened(t, s2, &base_args[0], 1));
    assert(tc_binder_shift(binder, open_body, 2) == s1);

    /* 4. sparse-slot instantiation (count < 32 touching <= 2 slots) & instances (SHORT_SPINE 2..6). */
    TcTerm sparse_body = (phase & 1u)
        ? tc_expression(t, (TcTerm[]){f, idx[0], idx[2]}, 3)
        : tc_expression(t, (TcTerm[]){g, idx[2], idx[0]}, 3);
    TcTerm three[3] = {base_args[3], base_args[4], base_args[5]};
    assert(tc_binder_instantiate(binder, sparse_body, three, 3) == opened(t, sparse_body, three, 3));
    assert(tc_binder_instantiate(binder, sparse_body, three, 3) == opened(t, sparse_body, three, 3));

    /* 5. wide (> SHORT_SPINE = 6 args). */
    TcTerm wide_items[12];
    wide_items[0] = (phase & 1u) ? f : g;
    for (uint32_t i = 0; i < 10; ++i) wide_items[i + 1] = idx[(phase & 1u) ? i : 9 - i];
    wide_items[11] = tag;
    TcTerm wide_body = tc_expression(t, wide_items, 12);
    assert(tc_binder_instantiate(binder, wide_body, base_args, 10) == opened(t, wide_body, base_args, 10));
    assert(tc_binder_instantiate(binder, wide_body, base_args, 10) == opened(t, wide_body, base_args, 10));

    /* 6. fields (direct_fields: 5-child rigid record whose open children are outer indices). */
    TcTerm field_body = (phase & 1u)
        ? tc_expression(t, (TcTerm[]){f, idx[0], idx[1], idx[2], tag}, 5)
        : tc_expression(t, (TcTerm[]){g, idx[2], idx[1], idx[0], tag}, 5);
    TcTerm tuple = tc_expression(t, (TcTerm[]){word(t, "call"), tag, base_args[6], base_args[7], base_args[8]}, 5);
    assert(tc_binder_readback_fields(binder, field_body, tuple, 2, 3, 0) ==
           opened(t, field_body, base_args + 6, 3));
    assert(tc_binder_readback_fields(binder, field_body, tuple, 2, 3, 0) ==
           opened(t, field_body, base_args + 6, 3));

    /* 7. spines. */
    TcTerm head0 = (phase & 1u) ? base_args[0] : base_args[1];
    TcTerm call = head0;
    uint32_t expected_arity = (phase & 1u) ? 3u : 2u;
    for (uint32_t k = 0; k < expected_arity; ++k)
        call = tc_expression(t, (TcTerm[]){app_tag, call, base_args[k + 2]}, 3);
    uint32_t got_arity = 99;
    assert(tc_binder_spine(binder, app_tag, call, &got_arity) == head0 && got_arity == expected_arity);
    assert(tc_binder_spine(binder, app_tag, call, &got_arity) == head0 && got_arity == expected_arity);

    /* 8. EditWork.overflow (guaranteed LOCAL_EDIT_ROWS collision + shared DAG). */
    TcTerm dag = make_overflow_dag(t, f, tag, idx[0], idx[1]);
    TcTerm dag_args[2] = {base_args[9], base_args[10]};
    assert(tc_binder_instantiate(binder, dag, dag_args, 2) == opened(t, dag, dag_args, 2));

    /* 9. ProductWork.done (tc_binder_compute on shared beta DAG > 64 parts). */
    TcTerm id_fn = bind(t, idx[0]);
    TcTerm leaf = tc_binder_term(t, TC_BINDER_APPLY, (TcTerm[]){id_fn, tag}, 2);
    TcTerm redex = leaf;
    TcTerm expected_norm = tag;
    for (uint32_t k = 0; k < 72; ++k) {
        TcTerm step_tag = tc_integer(t, (int64_t)(phase * 200 + k));
        redex = tc_expression(t, (TcTerm[]){f, redex, step_tag}, 3);
        expected_norm = tc_expression(t, (TcTerm[]){f, expected_norm, step_tag}, 3);
    }
    TcTerm computed = 0;
    assert(tc_binder_compute(binder, redex, NULL, &computed) == TC_DECIDED_ADMITTED);
    assert(computed == expected_norm);
}

static void test_binder_all_tables_invalidation_and_rollover(void) {
    TcTerms *t = tc_terms_new();
    TcBinder *binder = tc_binder_new(t);
    assert(t && binder);
    TcTerm f = word(t, "f"), g = word(t, "g"), app_tag = word(t, "app");
    assert(word(t, "call") && word(t, "pair"));
    assert(tc_binding(t, TC_BINDER_LAMBDA) && tc_binding(t, TC_BINDER_APPLY) && tc_binding(t, TC_BINDER_INDEX));
    for (uint32_t i = 0; i < 12; ++i) assert(index_at(t, i));
    size_t kept = tc_terms_extent(t);

    /* Phase 1: populate all 13 tables at epoch 1. */
    TcTerm body1 = 0;
    exercise_all_binder_tables(t, binder, 1, f, g, app_tag, &body1);

    /* Normal O(1) invalidation via collection (epoch 1 -> 2), reusing exact same IDs. */
    assert(tc_terms_collect(t, kept, NULL, 0));
    TcTerm body2 = 0;
    exercise_all_binder_tables(t, binder, 2, f, g, app_tag, &body2);
    assert(body2 == body1);

    /* Deliberate rollover: set epoch = UINT32_MAX, populate all 13 tables at UINT32_MAX,
     * then collect so UINT32_MAX -> 0 -> 1 clears all tables and neither epoch 1, epoch 2,
     * nor UINT32_MAX entries can ever produce a stale hit! */
    assert(tc_terms_collect(t, kept, NULL, 0));
    tc_binder_set_epoch_for_rollover(binder, UINT32_MAX);
    TcTerm body3 = 0;
    exercise_all_binder_tables(t, binder, 3, f, g, app_tag, &body3);
    assert(body3 == body1);

    assert(tc_terms_collect(t, kept, NULL, 0));
    TcTerm body4 = 0;
    exercise_all_binder_tables(t, binder, 4, f, g, app_tag, &body4);
    assert(body4 == body1);

    uint32_t amount = 0;
    TcTerm old = tc_binder_shift(binder, body4, 17);
    assert(tc_binder_shift_origin(binder, t, old, &amount) == body4 && amount == 17);
    tc_binder_set_epoch_for_rollover(binder, UINT32_MAX);
    assert(!tc_binder_shift_origin(binder, t, old, &amount));
    assert(tc_binder_shift(binder, body4, 17) == old);
    assert(tc_binder_shift_origin(binder, t, old, &amount) == body4);
    tc_binder_forget_recycled(binder);
    assert(!tc_binder_shift_origin(binder, t, old, &amount));
    assert(tc_binder_shift(binder, body4, 17) == old);
    assert(tc_binder_shift_origin(binder, t, old, &amount) == body4);
    size_t prefix = tc_terms_extent(t);
    TcTerm later = tc_binder_shift(binder, body4, 23);
    assert(later >= prefix && tc_binder_shift_origin(binder, t, later, &amount) == body4);
    assert(tc_terms_collect(t, prefix, NULL, 0));
    for (size_t j = prefix; j <= later; ++j) assert(tc_integer(t, (int64_t)j + 999999));
    assert(tc_kind(t, later) == TC_INTEGER);
    assert(!tc_binder_shift_origin(binder, t, later, &amount));
    assert(!tc_binder_shift_origin(binder, t, old, &amount));

    /* Also exercise WideCache buffer-overflow epoch rollover directly. */
    TcTerm wide_pool[16], wide_args[4096];
    for (uint32_t i = 0; i < 16; ++i) wide_pool[i] = tc_integer(t, (int64_t)(i + 1));
    for (uint32_t i = 0; i < 4096; ++i) wide_args[i] = wide_pool[i & 15u];
    TcTerm wide_probe = tc_expression(t, (TcTerm[]){f, index_at(t, 0), index_at(t, 4095)}, 3);
    tc_binder_set_epoch_for_rollover(binder, UINT32_MAX);
    for (uint32_t r = 0; r < 34; ++r) {
        wide_args[0] = tc_integer(t, (int64_t)(50000 + r));
        wide_args[4095] = tc_integer(t, (int64_t)(60000 + r));
        TcTerm got = tc_binder_instantiate(binder, wide_probe, wide_args, 4096);
        TcTerm want = tc_expression(t, (TcTerm[]){f, wide_args[4095], wide_args[0]}, 3);
        assert(got == want);
    }

    tc_binder_free(binder);
    tc_terms_free(t);
}

/* Verify no stale reuse across changed scopes in substitute_scope, instantiate/readback,
 * delayed environments, substitute_at depths, and make/fresh offsets. */
static void test_binder_changed_scope_no_reuse(void) {
    TcTerms *t = tc_terms_new();
    TcBinder *binder = tc_binder_new(t);
    assert(t && binder);
    TcTerm f = word(t, "f"), a = word(t, "a"), b = word(t, "b"), c = word(t, "c"), d = word(t, "d");
    TcTerm idx0 = index_at(t, 0), idx1 = index_at(t, 1);
    TcTerm dag = make_overflow_dag(t, f, a, idx0, idx1);

    /* 1. tc_binder_substitute_scope with different images and missing index. */
    TcBinderImage img1[2] = {{0, a}, {1, b}};
    TcBinderImage img2[2] = {{0, c}, {1, d}};
    TcBinderImage img_missing[1] = {{0, a}};
    TcTerm r1 = 0, r2 = 0, r3 = 0, r1_again = 0;
    assert(tc_binder_substitute_scope(binder, dag, img1, 2, &r1) == TC_DECIDED_ADMITTED);
    assert(r1 == defined(t, &(Definition){.kind = IMAGES, .image = img1, .count = 2}, dag, 0));
    assert(tc_binder_substitute_scope(binder, dag, img2, 2, &r2) == TC_DECIDED_ADMITTED);
    assert(r2 == defined(t, &(Definition){.kind = IMAGES, .image = img2, .count = 2}, dag, 0));
    assert(r1 != r2);
    assert(tc_binder_substitute_scope(binder, dag, img_missing, 1, &r3) == TC_DECIDED_DECLINED);
    assert(tc_binder_substitute_scope(binder, dag, img1, 2, &r1_again) == TC_DECIDED_ADMITTED && r1_again == r1);

    /* 2. tc_binder_instantiate & tc_binder_readback (short + wide + false candidate). */
    TcTerm s_args1[2] = {b, a}, s_args2[2] = {d, c};
    TcTerm i1 = tc_binder_readback(binder, (TcBinderInstance){dag, s_args1, 2}, r2);
    TcTerm i2 = tc_binder_readback(binder, (TcBinderInstance){dag, s_args2, 2}, r1);
    assert(i1 == opened(t, dag, s_args1, 2) && i2 == opened(t, dag, s_args2, 2) && i1 != i2);

    TcTerm wide_items[11] = {f};
    for (uint32_t k = 0; k < 10; ++k) wide_items[k + 1] = index_at(t, k);
    TcTerm wide_body = tc_expression(t, wide_items, 11);
    TcTerm w_args1[10], w_args2[10];
    for (uint32_t k = 0; k < 10; ++k) {
        w_args1[k] = tc_integer(t, (int64_t)(k + 1));
        w_args2[k] = tc_integer(t, (int64_t)(k + 101));
    }
    TcTerm wi1 = tc_binder_instantiate(binder, wide_body, w_args1, 10);
    TcTerm wi2 = tc_binder_instantiate(binder, wide_body, w_args2, 10);
    assert(wi1 == opened(t, wide_body, w_args1, 10));
    assert(wi2 == opened(t, wide_body, w_args2, 10));
    assert(wi1 != wi2);

    /* 3. tc_binder_delayed under two distinct environments on the same delayed term. */
    TcDelayedBinding env1[2] = {{{a, 0}, 0}, {{b, 1}, 1}};
    TcDelayedBinding env2[2] = {{{c, 0}, 0}, {{d, 1}, 1}};
    TcDelayedTerm root = {dag, 2};
    TcTerm da1 = 0, da2 = 0;
    assert(tc_binder_delayed(binder, env1, 2, &root, &da1, 1));
    assert(tc_binder_delayed(binder, env2, 2, &root, &da2, 1));
    assert(da1 == opened(t, dag, (TcTerm[]){a, b}, 2));
    assert(da2 == opened(t, dag, (TcTerm[]){c, d}, 2));
    assert(da1 != da2);

    /* 4. tc_binder_substitute_at across depths 0, 1, 2 on the same body and argument. */
    TcTerm body_d = tc_expression(t, (TcTerm[]){f, idx0, idx1, index_at(t, 2)}, 4);
    TcTerm at0 = tc_binder_substitute_at(binder, body_d, 0, a);
    TcTerm at1 = tc_binder_substitute_at(binder, body_d, 1, a);
    TcTerm at2 = tc_binder_substitute_at(binder, body_d, 2, a);
    assert(at0 == defined(t, &(Definition){.kind = OPEN, .row = &a, .count = 1}, body_d, 0));
    assert(at1 == defined(t, &(Definition){.kind = OPEN, .row = &a, .count = 1}, body_d, 1));
    assert(at2 == defined(t, &(Definition){.kind = OPEN, .row = &a, .count = 1}, body_d, 2));
    assert(at0 != at1 && at1 != at2 && at0 != at2);

    /* 5. tc_binder_make on a shared template (> 64 parts) with different fresh offsets. */
    TcTerm z = tc_integer(t, 0);
    TcTerm fresh0 = tc_binder_term(t, TC_BINDER_BUILD_FRESH, &z, 1);
    TcTerm tmpl = fresh0;
    for (uint32_t k = 0; k < 72; ++k)
        tmpl = tc_expression(t, (TcTerm[]){f, tmpl, tc_integer(t, (int64_t)(k + 1))}, 3);
    TcTerm m1 = tc_binder_make(binder, tmpl, 10, 1);
    TcTerm m2 = tc_binder_make(binder, tmpl, 20, 1);
    assert(m1 && m2 && m1 != m2);
    TcTerm n10 = tc_integer(t, 10), n20 = tc_integer(t, 20);
    TcTerm exp1 = tc_binder_term(t, TC_BINDER_NAME, &n10, 1);
    TcTerm exp2 = tc_binder_term(t, TC_BINDER_NAME, &n20, 1);
    for (uint32_t k = 0; k < 72; ++k) {
        TcTerm step = tc_integer(t, (int64_t)(k + 1));
        exp1 = tc_expression(t, (TcTerm[]){f, exp1, step}, 3);
        exp2 = tc_expression(t, (TcTerm[]){f, exp2, step}, 3);
    }
    assert(m1 == exp1 && m2 == exp2);

    tc_binder_free(binder);
    tc_terms_free(t);
}

/* Exercise exact stripe boundary slots 255 (last slot of stripe 0) and 256
 * (first slot of stripe 1) across normal invalidation, all_clean false->true->false
 * self-healing transitions, and 32-bit epoch rollover (UINT32_MAX -> 0 -> 1). */
static void test_stripe_boundary_and_all_clean_transitions(void) {
    TcTerms *t = tc_terms_new();
    TcBinder *binder = tc_binder_new(t);
    assert(t && binder);

    TcTerm app = word(t, "app"), f = word(t, "f");
    TcTerm base_a = word(t, "base_a"), base_b = word(t, "base_b");
    TcTerm idx[10];
    for (uint32_t i = 0; i < 10; ++i) idx[i] = index_at(t, i);
    TcTerm call_a1 = tc_expression(t, (TcTerm[]){app, base_a, f}, 3);
    TcTerm call_b1 = tc_expression(t, (TcTerm[]){app, base_b, f}, 3);
    assert(call_a1 && call_b1);

    /* Pad pool to exact ID 255 so the next two allocations land on slots 255 and 256. */
    for (int64_t k = 1000; tc_terms_extent(t) < 255; ++k) assert(tc_integer(t, k));
    assert(tc_terms_extent(t) == 255);
    size_t kept = tc_terms_extent(t);

    /* Round 1 (all_clean == true): slot 255 has arity 1, slot 256 has arity 2. */
    TcTerm s255_1 = tc_expression(t, (TcTerm[]){app, base_a, base_b}, 3);
    TcTerm s256_1 = tc_expression(t, (TcTerm[]){app, call_a1, base_b}, 3);
    assert(s255_1 == 255 && s256_1 == 256);
    uint32_t arity = 0;
    assert(tc_binder_spine(binder, app, s255_1, &arity) == base_a && arity == 1);
    assert(tc_binder_spine(binder, app, s256_1, &arity) == base_a && arity == 2);

    /* Round 2 (normal invalidation -> all_clean == false): swap arities at exact IDs 255 & 256.
     * Writing slot 255 cleans stripe 0 only; slot 256 in stripe 1 must still miss and recompute. */
    assert(tc_terms_collect(t, kept, NULL, 0));
    TcTerm s255_2 = tc_expression(t, (TcTerm[]){app, call_b1, base_a}, 3);
    TcTerm s256_2 = tc_expression(t, (TcTerm[]){app, base_b, base_a}, 3);
    assert(s255_2 == 255 && s256_2 == 256);
    assert(tc_binder_spine(binder, app, s255_2, &arity) == base_b && arity == 2);
    assert(tc_binder_spine(binder, app, s256_2, &arity) == base_b && arity == 1);
    assert(tc_binder_spine(binder, app, s255_2, &arity) == base_b && arity == 2);
    assert(tc_binder_spine(binder, app, s256_2, &arity) == base_b && arity == 1);

    /* Round 3 (rollover UINT32_MAX -> 0 -> 1): touch ONLY slot 255 at UINT32_MAX so stripe 0
     * holds UINT32_MAX while stripe 1 still holds epoch 2; rollover must invalidate BOTH. */
    assert(tc_terms_collect(t, kept, NULL, 0));
    tc_binder_set_epoch_for_rollover(binder, UINT32_MAX);
    TcTerm s255_3 = tc_expression(t, (TcTerm[]){app, base_a, base_a}, 3);
    TcTerm s256_3 = tc_expression(t, (TcTerm[]){app, call_a1, base_a}, 3);
    assert(s255_3 == 255 && s256_3 == 256);
    assert(tc_binder_spine(binder, app, s255_3, &arity) == base_a && arity == 1);

    assert(tc_terms_collect(t, kept, NULL, 0));
    TcTerm s255_4 = tc_expression(t, (TcTerm[]){app, call_b1, base_b}, 3);
    TcTerm s256_4 = tc_expression(t, (TcTerm[]){app, base_b, base_b}, 3);
    assert(s255_4 == 255 && s256_4 == 256);
    assert(tc_binder_spine(binder, app, s255_4, &arity) == base_b && arity == 2);
    assert(tc_binder_spine(binder, app, s256_4, &arity) == base_b && arity == 1);

    /* Full all_clean transition (false -> true -> false) on WideCache (32 stripes of 256 slots):
     * touch enough distinct wide keys to cover all 32 stripes, verify cached reads,
     * then collect and verify fresh answers on reused IDs. */
    TcTerm wide_items[12] = {f};
    for (uint32_t i = 0; i < 10; ++i) wide_items[i + 1] = idx[i];
    wide_items[11] = base_a;
    assert(tc_terms_collect(t, kept, NULL, 0));
    TcTerm wargs[10];
    for (uint32_t i = 0; i < 10; ++i) wargs[i] = tc_integer(t, (int64_t)(2000 + i));
    size_t wide_kept = tc_terms_extent(t);
    TcTerm wbody = tc_expression(t, wide_items, 12);
    /* Warm all 32 stripes of WideCache (~240 distinct arg-0 values cover all 32 stripes with
     * overwhelming probability, driving clean_count -> 32 -> all_clean == true). */
    TcTerm first_want = 0;
    for (uint32_t r = 0; r < 240; ++r) {
        wargs[0] = tc_integer(t, (int64_t)(3000 + r));
        TcTerm got = tc_binder_instantiate(binder, wbody, wargs, 10);
        TcTerm want = opened(t, wbody, wargs, 10);
        assert(got == want);
        if (r == 0) first_want = want;
    }
    /* Re-query first entry (now under all_clean == true fast path). */
    wargs[0] = tc_integer(t, 3000);
    assert(tc_binder_instantiate(binder, wbody, wargs, 10) == first_want);

    /* Invalidate (all_clean true -> false), keeping first_want alive so its ID stays live
     * while wbody is dropped and reused with reversed indices on the exact same key args. */
    assert(tc_terms_collect(t, wide_kept, &first_want, 1));
    for (uint32_t i = 0; i < 10; ++i) wide_items[i + 1] = idx[9 - i];
    TcTerm wbody2 = tc_expression(t, wide_items, 12);
    assert(wbody2 == wbody);
    wargs[0] = tc_integer(t, 3000);
    TcTerm want2 = opened(t, wbody2, wargs, 10);
    assert(want2 && want2 != first_want);
    assert(tc_binder_instantiate(binder, wbody2, wargs, 10) == want2);

    tc_binder_free(binder);
    tc_terms_free(t);
}

/* Build a rigid binary chain of k open nodes over base_leaf so plan op count
 * crosses the exact 63/64/65 boundary and edit_narrow stack height crosses 63/64/65. */
static TcTerm make_open_chain(TcTerms *t, TcTerm f, TcTerm base_leaf, uint32_t steps, int64_t salt_base) {
    TcTerm cur = base_leaf;
    for (uint32_t k = 0; k < steps; ++k) {
        TcTerm s = tc_integer(t, salt_base + (int64_t)k);
        cur = tc_expression(t, (TcTerm[]){f, cur, s}, 3);
        assert(cur);
    }
    return cur;
}

/* Two distinct parents share an open child. The first can issue the
 * second's exact result in the very walk that allocated the child.
 * Bypassing the tuple cache must still return one canonical address.
 * Changing just one sibling argument must keep two addresses. */
static void test_new_child_two_parents(bool compact, bool overlay) {
    TcTerms *base = tc_terms_new_compact(compact);
    assert(base);
    TcTerm f = word(base, "f"), g = word(base, "g"), pair = word(base, "pair");
    TcTerm x = index_at(base, 0), y = index_at(base, 1), z = index_at(base, 2);
    TcTerm a = word(base, "a"), b = word(base, "b");
    TcTerm warm = tc_expression(base, (TcTerm[]){f, x, y}, 3);
    const uint32_t lengths[] = {2, 70};
    TcTerm body[2];
    for (size_t i = 0; i < 2; ++i) {
        TcTerm shared = make_open_chain(base, g, x, lengths[i], 1000);
        TcTerm left = tc_expression(base, (TcTerm[]){f, shared, y}, 3);
        TcTerm right = tc_expression(base, (TcTerm[]){f, shared, z}, 3);
        body[i] = tc_expression(base, (TcTerm[]){pair, left, right}, 3);
        assert(body[i] && left != right);
    }

    TcTerms *t = overlay ? tc_terms_new_overlay(base) : base;
    assert(t);
    TcBinder *binder = tc_binder_new(t);
    assert(binder);
    for (int64_t j = 0; j < 280; ++j) {
        TcTerm args[] = {a, tc_integer(t, 2000 + j)};
        TcTerm got = tc_binder_instantiate(binder, warm, args, 2);
        assert(got && got == opened(t, warm, args, 2));
    }
    for (size_t i = 0; i < 2; ++i) {
        for (int64_t j = 0; j < 8; ++j) {
            TcTerm args[] = {j % 2 ? b : a, a, tc_integer(t, 3000 + (int64_t)i * 8 + j)};
            size_t before = tc_terms_live(t);
            TcTerm got = tc_binder_instantiate(binder, body[i], args, 3);
            assert(got && tc_item(t, got, 0) == pair);
            TcTerm left = tc_item(t, got, 1), right = tc_item(t, got, 2);
            assert(tc_item(t, left, 1) == tc_item(t, right, 1));
            assert(tc_item(t, left, 2) == args[1] && tc_item(t, right, 2) == args[0]);
            assert((left == right) == (args[0] == args[1]));
            size_t expected = before + lengths[i] + (left == right ? 2u : 3u);
            assert(tc_terms_live(t) == expected);
            assert(got == opened(t, body[i], args, 3));
            assert(tc_terms_live(t) == expected);
        }
    }
    tc_binder_free(binder);
    if (overlay) tc_terms_free(t);
    tc_terms_free(base);
}

/* 1. Exercise exact 63/64/65 boundaries for BOTH edit_narrow stack height
 * (frame_fresh0 bits 0..63 vs frame_fresh1 bits 64..127, plus >128 edit_records fallback)
 * and run_plan op count (<= 64 scalar fast path vs >= 65 run_plan_large). */
static void test_depth_and_plan_length_63_64_65_boundaries(void) {
    TcTerms *t = tc_terms_new();
    TcBinder *binder = tc_binder_new(t);
    assert(t && binder);

    TcTerm f = word(t, "f"), g = word(t, "g");
    TcTerm idx0 = index_at(t, 0), idx1 = index_at(t, 1);

    /* Warm tuple_requests >= 128 and plan_requests >= 256 so tuples + plans are active. */
    TcTerm warmup_body = tc_expression(t, (TcTerm[]){f, idx0, idx1}, 3);
    for (int64_t i = 0; i < 16; ++i) {
        for (int64_t j = 0; j < 18; ++j) {
            TcTerm a[2] = {tc_integer(t, 70000 + i), tc_integer(t, 71000 + j)};
            assert(tc_binder_instantiate(binder, warmup_body, a, 2) == opened(t, warmup_body, a, 2));
        }
    }

    /* Plan lengths 62, 63, 64, 65, 66 (1 index op + N binary ops => plan->count = N + 1). */
    const uint32_t plan_steps[] = {61, 62, 63, 64, 65};
    for (size_t p = 0; p < sizeof plan_steps / sizeof *plan_steps; ++p) {
        TcTerm body = make_open_chain(t, f, idx0, plan_steps[p], 80000 + (int64_t)p * 1000);
        for (int r = 0; r < 6; ++r) {
            /* Alternate fresh closed args, existing args, and open args. */
            TcTerm a0 = (r < 2) ? tc_integer(t, 90000 + (int64_t)p * 10 + r)
                      : (r == 2) ? tc_integer(t, 90000 + (int64_t)p * 10)
                      : (r == 3) ? tc_expression(t, (TcTerm[]){g, idx0, tc_integer(t, 91000 + r)}, 3)
                      : (r == 4) ? bind(t, tc_expression(t, (TcTerm[]){g, idx0, idx1}, 3))
                      : tc_integer(t, 92000 + (int64_t)p * 10 + r);
            TcTerm args2[2] = {tc_integer(t, 95000 + r), a0};
            TcTerm got = tc_binder_instantiate(binder, body, args2, 2);
            TcTerm want = opened(t, body, args2, 2);
            assert(got && got == want);
        }
    }

    /* Stack depths 62, 63, 64, 65, 66, 130 via direct edit_narrow (arity-4 root prevents plan
     * compilation, forcing edit_narrow across heights 62..66 and edit_records at height 128+). */
    const uint32_t stack_depths[] = {62, 63, 64, 65, 66, 130};
    for (size_t s = 0; s < sizeof stack_depths / sizeof *stack_depths; ++s) {
        TcTerm inner = make_open_chain(t, f, idx0, stack_depths[s], 100000 + (int64_t)s * 1000);
        TcTerm root4 = tc_expression(t, (TcTerm[]){g, inner, idx1, tc_integer(t, (int64_t)s + 1)}, 4);
        assert(root4);
        TcTerm fresh_arg = tc_integer(t, 110000 + (int64_t)s);
        TcTerm open_arg = tc_expression(t, (TcTerm[]){f, idx0, tc_integer(t, 111000 + (int64_t)s)}, 3);
        assert(tc_binder_substitute(binder, inner, fresh_arg) == opened(t, inner, &fresh_arg, 1));
        assert(tc_binder_substitute(binder, inner, open_arg) == opened(t, inner, &open_arg, 1));
        assert(tc_binder_shift(binder, inner, 3) == lifted(t, inner, 3));
        TcTerm pair[2] = {open_arg, fresh_arg};
        assert(tc_binder_instantiate(binder, root4, pair, 2) == opened(t, root4, pair, 2));
        /* Repeat with same fresh_arg so cached/existing path also matches. */
        assert(tc_binder_instantiate(binder, root4, pair, 2) == opened(t, root4, pair, 2));
    }

    tc_binder_free(binder);
    tc_terms_free(t);
}

/* 2. Copies of one shared open node under different binder depths (0, 1, 2, 3),
 * shift across shadowing, and arity change with zero slots read. */
static void test_shared_open_node_multi_depth_and_shadowing(void) {
    TcTerms *t = tc_terms_new();
    TcBinder *binder = tc_binder_new(t);
    assert(t && binder);

    TcTerm f = word(t, "f"), g = word(t, "g"), c = word(t, "c");
    TcTerm idx0 = index_at(t, 0), idx1 = index_at(t, 1), idx2 = index_at(t, 2), idx3 = index_at(t, 3);

    /* One shared open node embedded at depths 0, 1, 2, and 3. */
    TcTerm shared = tc_expression(t, (TcTerm[]){f, idx0, idx1}, 3);
    TcTerm at_d3 = bind(t, tc_expression(t, (TcTerm[]){g, shared, idx3}, 3));
    TcTerm at_d2 = bind(t, tc_expression(t, (TcTerm[]){f, shared, at_d3}, 3));
    TcTerm at_d1 = bind(t, tc_expression(t, (TcTerm[]){g, shared, at_d2}, 3));
    TcTerm multi_depth = tc_expression(t, (TcTerm[]){f, shared, at_d1}, 3);

    /* Explicit depth-1 vs depth-3 single-slot separation: same slot 0 under 1 vs 3 binders. */
    TcTerm slot_d1_d3 = tc_expression(
        t, (TcTerm[]){f, bind(t, tc_expression(t, (TcTerm[]){g, idx0, idx1}, 3)),
                      bind(t, bind(t, bind(t, tc_expression(t, (TcTerm[]){g, idx0, idx3}, 3))))},
        3);

    TcTerm open_a = tc_expression(t, (TcTerm[]){f, idx0, idx2}, 3);
    TcTerm open_b = tc_expression(t, (TcTerm[]){g, idx1, c}, 3);

    /* Warm plans so both edit_narrow and run_plan execute on multi-depth templates. */
    for (int r = 0; r < 270; ++r) {
        TcTerm salt = tc_integer(t, 120000 + r);
        TcTerm arg_open = tc_expression(t, (TcTerm[]){f, idx0, salt}, 3);
        TcTerm args2[2] = {open_b, arg_open};
        TcTerm got_m = tc_binder_instantiate(binder, multi_depth, args2, 2);
        assert(got_m && got_m == opened(t, multi_depth, args2, 2));
        TcTerm got_s = tc_binder_instantiate(binder, slot_d1_d3, &arg_open, 1);
        assert(got_s && got_s == opened(t, slot_d1_d3, &arg_open, 1));
        /* Verify the depth-1 image and depth-3 image of slot 0 are strictly distinct. */
        TcTerm left_branch = tc_item(t, tc_item(t, got_s, 1), 1);
        TcTerm right_branch = tc_item(t, tc_item(t, tc_item(t, tc_item(t, got_s, 2), 1), 1), 1);
        assert(tc_item(t, left_branch, 2) == lifted(t, arg_open, 1));
        assert(tc_item(t, right_branch, 2) == lifted(t, arg_open, 3));
        assert(tc_item(t, left_branch, 2) != tc_item(t, right_branch, 2));
    }

    /* Shift across shadowing across the 32-bit loose-slots bitmask boundary. */
    const uint32_t shifts[] = {0, 1, 2, 5, 31, 32, 33};
    for (size_t i = 0; i < sizeof shifts / sizeof *shifts; ++i) {
        assert(tc_binder_shift(binder, multi_depth, shifts[i]) == lifted(t, multi_depth, shifts[i]));
        assert(tc_binder_shift(binder, slot_d1_d3, shifts[i]) == lifted(t, slot_d1_d3, shifts[i]));
    }
    assert(tc_binder_substitute(binder, multi_depth, open_a) == opened(t, multi_depth, &open_a, 1));
    assert(tc_binder_substitute_at(binder, multi_depth, 1, open_a) ==
           defined(t, &(Definition){.kind = OPEN, .row = &open_a, .count = 1}, multi_depth, 1));
    assert(tc_binder_substitute_at(binder, multi_depth, 3, open_a) ==
           defined(t, &(Definition){.kind = OPEN, .row = &open_a, .count = 1}, multi_depth, 3));

    /* Changing arity alters an out-of-range index even when zero argument slots are read. */
    TcTerm out_of_range = tc_expression(t, (TcTerm[]){f, index_at(t, 5), c}, 3);
    TcTerm row4[4] = {c, open_a, open_b, tc_integer(t, 7)};
    TcTerm r_ar1 = tc_binder_instantiate(binder, out_of_range, row4, 1);
    TcTerm r_ar2 = tc_binder_instantiate(binder, out_of_range, row4, 2);
    TcTerm r_ar4 = tc_binder_instantiate(binder, out_of_range, row4, 4);
    assert(r_ar1 == opened(t, out_of_range, row4, 1));
    assert(r_ar2 == opened(t, out_of_range, row4, 2));
    assert(r_ar4 == opened(t, out_of_range, row4, 4));
    assert(r_ar1 != r_ar2 && r_ar2 != r_ar4 && r_ar1 != r_ar4);

    tc_binder_free(binder);
    tc_terms_free(t);
}

/* 3. Failed/cancelled plan compilation (arity-4, dynamic head, > PLAN_LIMIT ops,
 * out-of-range shifted_index, and rollover/wrap) and exact recovery via edit_term. */
static void test_failed_cancelled_plans_and_recovery(void) {
    TcTerms *t = tc_terms_new();
    TcBinder *binder = tc_binder_new(t);
    assert(t && binder);

    TcTerm f = word(t, "f"), g = word(t, "g"), a = word(t, "a"), b = word(t, "b");
    TcTerm idx0 = index_at(t, 0), idx1 = index_at(t, 1), idx5 = index_at(t, 5);
    size_t kept = tc_terms_extent(t);

    /* Warm plan store. */
    TcTerm ok_plan = tc_expression(t, (TcTerm[]){f, idx0, idx1}, 3);
    for (int r = 0; r < 270; ++r) {
        TcTerm args[2] = {tc_integer(t, 130000 + r), tc_integer(t, 131000 + r)};
        assert(tc_binder_instantiate(binder, ok_plan, args, 2) == opened(t, ok_plan, args, 2));
    }

    /* A. Arity-4 node (unplannable). */
    TcTerm wide4 = tc_expression(t, (TcTerm[]){f, idx0, idx1, a}, 4);
    /* B. Dynamic expression head (unplannable). */
    TcTerm dyn_head = tc_expression(t, (TcTerm[]){tc_expression(t, (TcTerm[]){f, idx0, a}, 3), idx1}, 2);
    /* C. Exceeds PLAN_LIMIT (280 > 256 ops -> cancelled mid-make_plan). */
    TcTerm too_big = make_open_chain(t, f, idx0, 280, 140000);
    /* D. Plannable body containing an out-of-range index ^5 under arity 2. */
    TcTerm with_oor = tc_expression(t, (TcTerm[]){f, idx0, tc_expression(t, (TcTerm[]){g, idx5, idx1}, 3)}, 3);

    TcTerm targets[4] = {wide4, dyn_head, too_big, with_oor};
    for (int r = 0; r < 6; ++r) {
        TcTerm args[2] = {tc_integer(t, 150000 + r), tc_expression(t, (TcTerm[]){g, idx0, tc_integer(t, 151000 + r)}, 3)};
        for (int k = 0; k < 4; ++k) {
            TcTerm got = tc_binder_instantiate(binder, targets[k], args, 2);
            TcTerm want = opened(t, targets[k], args, 2);
            assert(got && got == want);
        }
        /* Subsequent normal plannable body still succeeds after cancelled make_plan. */
        TcTerm got_ok = tc_binder_instantiate(binder, ok_plan, args, 2);
        assert(got_ok && got_ok == opened(t, ok_plan, args, 2));
    }

    /* E. Rollover plan epoch + collect, then rebuild a different plan at recycled ID. */
    tc_binder_set_epoch_for_rollover(binder, UINT32_MAX);
    assert(tc_terms_collect(t, kept, NULL, 0));
    TcTerm rebuilt = tc_expression(t, (TcTerm[]){g, idx1, idx0}, 3);
    for (int r = 0; r < 6; ++r) {
        TcTerm args[2] = {b, tc_integer(t, 160000 + r)};
        assert(tc_binder_instantiate(binder, rebuilt, args, 2) == opened(t, rebuilt, args, 2));
    }

    tc_binder_free(binder);
    tc_terms_free(t);
}

/* 4. Changed overlay snapshot & ID collision across overlay reuse (ordinary + bucket10,
 * inline_small on + off): base growth moving base->node/base->item into former overlay IDs
 * AND base collection recycling IDs to different terms. */
static void test_overlay_snapshot_changes_and_id_collision_mode(bool compact, bool inline_small) {
    TcTerms *base = tc_terms_new_compact(compact);
    assert(base);
    if (inline_small) assert(tc_terms_enable_inline_small(base));

    TcTerm f = word(base, "f"), g = word(base, "g"), h = word(base, "h");
    TcTerm a = word(base, "a"), b = word(base, "b");
    TcTerm idx0 = index_at(base, 0), idx1 = index_at(base, 1);
    TcTerm anc_vacant = tc_expression(base, (TcTerm[]){f, a, b}, 3);
    TcTerm anc_single = tc_expression(base, (TcTerm[]){g, a, b}, 3);
    TcTerm anc_single_p1 = tc_expression(base, (TcTerm[]){f, anc_single, a}, 3);
    assert(anc_vacant && anc_single && anc_single_p1);
    size_t kept_base = tc_terms_extent(base);

    TcTerms *ov = tc_terms_new_overlay(base);
    TcBinder *ob = tc_binder_new(ov);
    assert(ov && ob);
    assert(ov->base_node == base->node && ov->base_item == base->item);
    assert(ov->base_nodes == base->nodes && ov->base_items == base->items);

    /* Phase 1: intern overlay-local expressions at base_nodes + {0, 1, 2} and warm binder caches. */
    TcTerm ov_body0 = tc_expression(ov, (TcTerm[]){f, idx0, anc_single}, 3);
    TcTerm ov_body1 = tc_expression(ov, (TcTerm[]){g, ov_body0, idx1}, 3);
    TcTerm ov_sib = tc_expression(ov, (TcTerm[]){h, anc_single, b}, 3);
    assert(ov_body0 >= ov->base_nodes && ov_body1 > ov_body0 && ov_sib > ov_body1);
    /* Verify anchor hit in base still resolves identically through overlay. */
    assert(tc_expression(ov, (TcTerm[]){f, anc_single, a}, 3) == anc_single_p1);
    for (int r = 0; r < 270; ++r) {
        TcTerm args[2] = {tc_integer(ov, 200000 + r), a};
        assert(tc_binder_instantiate(ob, ov_body1, args, 2) == opened(ov, ov_body1, args, 2));
    }
    TcTerm shifted = tc_binder_shift(ob, ov_body1, 4);
    uint32_t amount = 0;
    assert(tc_binder_shift_origin(ob, ov, shifted, &amount) == ov_body1 && amount == 4);
    assert(!tc_binder_shift_origin(ob, base, shifted, &amount));

    /* Phase 2 (ID collision via base growth + realloc): grow base past ov_sib with DIFFERENT terms
     * and add a second sibling on anc_single in base (flipping TC_PARENT_HAS_SLOT!). */
    TcTerm anc_single_p2 = tc_expression(base, (TcTerm[]){f, anc_single, b}, 3);
    assert(anc_single_p2);
    for (int64_t k = 0; k < 512; ++k) {
        TcTerm n = tc_integer(base, 300000 + k);
        assert(tc_expression(base, (TcTerm[]){h, n, idx0, idx1}, 4));
    }
    assert(base->nodes > ov_sib);
    assert(!tc_binder_shift_origin(ob, ov, shifted, &amount));
    /* Reset overlay: base_node/base_item/base_nodes MUST resync, and former overlay IDs
     * ov_body0/ov_body1/ov_sib now name DIFFERENT base terms with zero stale cache hits! */
    tc_terms_overlay_reset(ov);
    assert(!tc_binder_shift_origin(ob, ov, shifted, &amount));
    assert(ov->base_node == base->node && ov->base_item == base->item);
    assert(ov->base_nodes == base->nodes && ov->base_items == base->items);
    assert(tc_expression(ov, (TcTerm[]){f, anc_single, b}, 3) == anc_single_p2);
    assert(tc_expression(ov, (TcTerm[]){f, anc_single, a}, 3) == anc_single_p1);
    TcTerm probe_args[2] = {b, a};
    assert(tc_binder_instantiate(ob, ov_body0, probe_args, 2) == opened(ov, ov_body0, probe_args, 2));
    assert(tc_binder_instantiate(ob, ov_body1, probe_args, 2) == opened(ov, ov_body1, probe_args, 2));
    assert(tc_binder_instantiate(ob, ov_sib, probe_args, 2) == opened(ov, ov_sib, probe_args, 2));

    /* Phase 3 (ID collision via base collection + ID recycling): collect base back to kept_base,
     * intern completely different terms at those exact recycled base IDs, reset overlay, and check. */
    assert(tc_terms_collect(base, kept_base, NULL, 0));
    TcTerm recycled_body = tc_expression(base, (TcTerm[]){h, idx1, idx0}, 3);
    assert(recycled_body >= kept_base && recycled_body < ov_sib);
    tc_terms_overlay_reset(ov);
    assert(ov->base_node == base->node && ov->base_item == base->item);
    assert(ov->base_nodes == base->nodes && ov->base_items == base->items);
    TcTerm got_rec = tc_binder_instantiate(ob, recycled_body, probe_args, 2);
    TcTerm want_rec = tc_expression(ov, (TcTerm[]){h, b, a}, 3);
    assert(got_rec && got_rec == want_rec && got_rec == opened(ov, recycled_body, probe_args, 2));
    /* Fresh overlay-local expression using recycled base term as child. */
    TcTerm ov_after = tc_expression(ov, (TcTerm[]){g, recycled_body, idx0}, 3);
    assert(ov_after >= ov->base_nodes);
    assert(tc_binder_substitute(ob, ov_after, a) == opened(ov, ov_after, &a, 1));

    tc_binder_free(ob);
    tc_terms_free(ov);
    tc_terms_free(base);
}

static void test_overlay_snapshot_changes_and_id_collision(void) {
    test_overlay_snapshot_changes_and_id_collision_mode(false, false);
    test_overlay_snapshot_changes_and_id_collision_mode(false, true);
    test_overlay_snapshot_changes_and_id_collision_mode(true, false);
    test_overlay_snapshot_changes_and_id_collision_mode(true, true);
}

/* The frame shortcut permits a rigid name in this arena. This does
 * not give a closed proof or a value independent of the name table.
 * In particular, building a spelling later must disable the shortcut
 * for old terms as well as newly constructed ones. */
static void frame_names(void) {
    TcTerms *terms = tc_terms_new();
    assert(terms);
    TcTerm zero = tc_integer(terms, 0), name = tc_binding_form(terms, TC_BINDER_NAME, &zero, 1);
    TcTerm var = index_at(terms, 0), id = bind(terms, var);
    TcTerm app = tc_binding_form(terms, TC_BINDER_APPLY, (TcTerm[]){id, name}, 2);
    TcTerm term = bind(terms, tc_expression(terms, (TcTerm[]){word(terms, "pair"), var, app}, 3));
    TcTerm want = bind(terms, tc_expression(terms, (TcTerm[]){word(terms, "pair"), var, name}, 3));
    uint64_t remaining = 10000;
    TcTerm result = 0;
    assert(zero && name && app && term && want);
    assert(tc_frame_value(terms, term, &result, &remaining) == TC_DECIDED_ADMITTED && result == want);
    assert(tc_locally_closed(terms, term) == TC_DECIDED_DECLINED);
    assert(tc_closed_value(terms, term, &result, &remaining) == TC_DECIDED_DECLINED);
    assert(tc_frame_value(terms, var, &result, &remaining) == TC_DECIDED_DECLINED);
    TcTerm suspended = tc_unknown(terms, 0);
    assert(tc_frame_value(terms, suspended, &result, &remaining) == TC_DECIDED_ADMITTED && result == suspended);
    assert(tc_closed_value(terms, suspended, &result, &remaining) == TC_DECIDED_DECLINED);
    TcTerm text = tc_binding_form(terms, TC_BINDER_TEXT, &suspended, 1);
    assert(text && !tc_rigid_names(terms));
    assert(tc_frame_value(terms, term, &result, &remaining) == TC_DECIDED_DECLINED);
    assert(tc_frame_value(terms, name, &result, &remaining) == TC_DECIDED_DECLINED);
    assert(tc_frame_value(terms, id, &result, &remaining) == TC_DECIDED_ADMITTED && result == id);
    assert(tc_locally_closed(terms, id) == TC_DECIDED_ADMITTED);
    assert(tc_closed_value(terms, id, &result, &remaining) == TC_DECIDED_ADMITTED && result == id);
    tc_terms_free(terms);
}

int main(void) {
    test_stamped_memo_rollover_and_regrow();
    test_binder_all_tables_invalidation_and_rollover();
    test_binder_changed_scope_no_reuse();
    test_stripe_boundary_and_all_clean_transitions();
    test_depth_and_plan_length_63_64_65_boundaries();
    test_new_child_two_parents(false, false);
    test_new_child_two_parents(true, false);
    test_new_child_two_parents(false, true);
    test_new_child_two_parents(true, true);
    test_shared_open_node_multi_depth_and_shadowing();
    test_failed_cancelled_plans_and_recovery();
    test_overlay_snapshot_changes_and_id_collision();
    shift_comparisons(false, false);
    shift_comparisons(false, true);
    shift_comparisons(true, false);
    shift_comparisons(true, true);
    shared_parts();
    recycled_record(true);
    recycled_record(false);
    names_of_a_term();
    retained_occurrence();
    frame_names();
    shared_spellings();
    if (SEEDS > 1 && !crowded()) return 1;
    for (uint64_t seed = 1; seed <= SEEDS; ++seed) {
        uint64_t random = seed * UINT64_C(0x9e3779b97f4a7c15);
        /* Many edits of many terms, and few of few terms. */
        if (!random_edits(random, TERMS, 4 * EDITS, MANY_EDITS) || !random_edits(~random, 6, 4 * EDITS, 60)) return 1;
    }
    puts("PASS: tcalc binder edits agree with their definition, whoever used the binder before");
    return 0;
}
