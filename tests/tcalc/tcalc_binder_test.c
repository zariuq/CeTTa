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

int main(void) {
    shared_parts();
    recycled_record(true);
    recycled_record(false);
    names_of_a_term();
    if (SEEDS > 1 && !crowded()) return 1;
    for (uint64_t seed = 1; seed <= SEEDS; ++seed) {
        uint64_t random = seed * UINT64_C(0x9e3779b97f4a7c15);
        /* Many edits of many terms, and few of few terms. */
        if (!random_edits(random, TERMS, 4 * EDITS, MANY_EDITS) || !random_edits(~random, 6, 4 * EDITS, 60)) return 1;
    }
    puts("PASS: tcalc binder edits agree with their definition, whoever used the binder before");
    return 0;
}
