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
#include "tcalc_context.h"
#include "tcalc_derivation.h"
#include "tcalc_pool.h"
#include "tcalc_records.h"
#include "tcalc_syntax.h"
#include "tcalc_term_memo.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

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
        /* A visible prefix must agree with successive unary openings,
         * including intermediate lift failures on open arguments. */
        if (count >= 2 && count <= 5) {
            TcTerm function = body;
            for (uint32_t j = 0; j < count; ++j) function = bind(t, function);
            for (uint32_t at = 0; at < count;) {
                uint32_t used;
                TcTerm found = tc_binder_open_fields(binder, function, call, first + at, count - at, &used);
                assert(used <= count - at && (found != 0) == (used != 0));
                for (uint32_t j = 0; j < (used ? used : 1); ++j) {
                    assert(tc_binder_tag(t, function) == TC_BINDER_LAMBDA);
                    function = opened(t, tc_item(t, function, 1), row + at + j, 1);
                }
                assert(found == function);
                if (!found) break;
                at += used;
            }
        }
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

/* Positions 0, 32 and 64 have the same support bit. The first two
 * read different bindings. Position 64 is outside the environment
 * and must be lowered by the complete chain, including unused holes. */
static void delayed_scope_controls(bool compact, bool inline_small) {
    TcTerms *t = tc_terms_new_compact(compact);
    assert(t && (!inline_small || tc_terms_enable_inline_small(t)));
    TcBinder *binder = tc_binder_new(t);
    assert(binder);
    TcTerm f = word(t, "pair"), x = index_at(t, 0), y = index_at(t, 1);
    TcTerm high = index_at(t, UINT32_MAX), lower = index_at(t, UINT32_MAX - 64u);
    TcTerm outside = index_at(t, 64), far = index_at(t, 97);
    TcTerm body = tc_expression(t, (TcTerm[]){f, x, index_at(t, 32), index_at(t, 63), outside, far}, 6);
    TcTerm nested = bind(t, tc_expression(t, (TcTerm[]){f, x, y, index_at(t, 65)}, 4));
    TcTerm small = tc_expression(t, (TcTerm[]){f, y, x}, 3);
    TcTerm delayed_pair = tc_expression(t, (TcTerm[]){f, index_at(t, 31), index_at(t, 63)}, 3);
    TcTerm invalid = tc_binding_form(t, TC_BINDER_INDEX, (TcTerm[]){f,f}, 2);
    TcDelayedBinding env[64];
    for (unsigned j = 0; j < 64; ++j)
        env[j] = (TcDelayedBinding){{tc_integer(t, 100+j), 0}, j};
    /* The endpoints and middle argument of a wide row stay fixed.
     * Slots 7 and 39 share a support bit. Their raw arguments also
     * coincide, but they close over two distinct bindings. */
    TcDelayedBinding wide[64];
    memcpy(wide, env, sizeof wide);
    wide[24].argument = (TcDelayedTerm){x, 1};
    wide[56].argument = (TcDelayedTerm){x, 2};
    wide[13].argument = (TcDelayedTerm){x, 1};
    TcTerm uses_both = tc_expression(t, (TcTerm[]){f, index_at(t, 7), index_at(t, 39), outside}, 4);
    TcDelayedTerm wide_root = {uses_both, 64};
    TcTerm got;
    for (unsigned j = 0; j < 3; ++j) {
        wide[1].argument.code = tc_integer(t, 500 + j);
        TcTerm want = tc_expression(t, (TcTerm[]){f, wide[1].argument.code, wide[0].argument.code, x}, 4);
        assert(tc_binder_delayed(binder, wide, 64, &wide_root, &got, 1));
        assert(got == want);
        wide[13].argument = (TcDelayedTerm){j ? x : y, 2};
        assert(tc_binder_delayed(binder, wide, 64, &wide_root, &got, 1));
        assert(got == want);
    }

    TcDelayedTerm roots[] = {{body,64}, {nested,64}, {high,64}, {small,64}, {outside,64}};
    TcTerm out[5];
    assert(tc_binder_delayed(binder, env, 64, roots, out, 5));
    assert(out[2] == lower && out[4] == x);
    assert(out[3] == tc_expression(t, (TcTerm[]){f, tc_integer(t,162), tc_integer(t,163)}, 3));
    assert(!tc_binder_delayed(binder, env, 64, &(TcDelayedTerm){invalid,64}, out, 1));
    env[31].argument = (TcDelayedTerm){index_at(t, 30),31};
    env[63].argument = (TcDelayedTerm){delayed_pair,63};
    size_t pinned = tc_terms_extent(t);
    TcTerm old = 0;
    for (unsigned pass = 0; pass < 2; ++pass) {
        TcTerm a = tc_integer(t, 800000 + pass);
        assert(!old || a == old);
        old = a;
        env[0].argument.code = a;
        assert(tc_binder_delayed(binder, env, 64, roots, out, 5));
        TcTerm pair = tc_expression(t, (TcTerm[]){f, a, x}, 3);
        TcTerm raised = tc_expression(t, (TcTerm[]){f, a, y}, 3);
        assert(out[0] == tc_expression(t, (TcTerm[]){f, pair, a, a, x, index_at(t,33)}, 6));
        assert(out[1] == bind(t, tc_expression(t, (TcTerm[]){f, x, raised, y}, 4)));
        assert(out[2] == lower && out[4] == x);
        assert(out[3] == tc_expression(t, (TcTerm[]){f, tc_integer(t,162), pair}, 3));
        if (!pass) assert(tc_terms_collect(t, pinned, NULL, 0));
    }

    /* A scope link can skip rows. Index 3 here is free despite the
     * large physical row number. The argument keeps its own scope. */
    env[63].outer = 2;
    TcTerm choice = tc_expression(t, (TcTerm[]){f, x, y, index_at(t,2), index_at(t,3)}, 5);
    TcTerm wanted = tc_expression(t, (TcTerm[]){f, tc_expression(t, (TcTerm[]){f, old, x}, 3),
                                             tc_integer(t,101), old, x}, 5);
    assert(tc_binder_delayed(binder, env, 64, &(TcDelayedTerm){choice,64}, out, 1));
    assert(out[0] == wanted);

    /* Validation includes rows that no root reads, even with no roots.
     * A recycled ID below the extent must not become a placeholder. */
    pinned = tc_terms_extent(t);
    TcTerm expired = tc_integer(t, 900000), held = tc_integer(t, 900001);
    assert(tc_terms_collect(t, pinned, &held, 1));
    assert(expired < tc_total_nodes(t) && tc_node_ro(t, expired)->kind == TC_RECYCLED_NODE);
    env[59].argument.code = expired;
    assert(!tc_binder_delayed(binder, env, 64, roots, out, 1));
    assert(!tc_binder_delayed(binder, env, 64, NULL, NULL, 0));
    env[59].argument = (TcDelayedTerm){held,60};
    assert(!tc_binder_delayed(binder, env, 64, roots, out, 1));
    env[59].argument.scope = 0;
    env[59].outer = 60;
    assert(!tc_binder_delayed(binder, env, 64, roots, out, 1));
    env[59].outer = 59;
    assert(!tc_binder_delayed(binder, env, 64, &(TcDelayedTerm){x,65}, out, 1));
    assert(!tc_binder_delayed(binder, env, 65, roots, out, 1));
    assert(tc_binder_delayed(binder, env, 64, &(TcDelayedTerm){choice,64}, out, 1));
    assert(out[0] == wanted);
    tc_binder_free(binder);
    tc_terms_free(t);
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
        TcSpelling actual = tc_product_spelling(t, NULL, NULL, 0, 0, 0, redex, source, redex, waiting, 0, NULL, 0);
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
    TcSpelling got = tc_product_spelling(t, NULL, NULL, 0, 0, 0, call, active, call, waiting, 0, NULL, 0);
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
    TcSpelling written = tc_product_spelling(t, NULL, NULL, 0, 0, 0, wrapped, original, wrapped, reduced, 0, NULL, 0);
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

    /* The previous round's function can have the same ID. */
    uint32_t used;
    TcTerm fn = bind(t, bind(t, open_body));
    TcTerm fields = tc_expression(t, (TcTerm[]){f, tag}, 2);
    TcTerm made = tc_binder_open_fields(binder, fn, fields, 0, 2, &used);
    assert(used == 2 && made == opened(t, open_body, (TcTerm[]){f, tag}, 2));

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

    /* 6. A rigid record whose open children are outer indices. */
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

/* Walk both short and long plans across a word boundary. Repeat the
 * comparison at stack depths up to the general traversal fallback. */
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

    /* A late failed lift leaves a newly built left child. The next
     * request keeps that child and changes the right argument. */
    TcTerm part = tc_expression(t, (TcTerm[]){g, idx0, a}, 3);
    TcTerm later = bind(t, index_at(t, 2));
    TcTerm pair = tc_expression(t, (TcTerm[]){f, part, later}, 3);
    TcTerm last = tc_integer(t, 171003);
    for (unsigned j = 0; j < 5; ++j) {
        TcTerm args[] = {j == 3 ? index_at(t, UINT32_MAX) : (j & 1 ? a : b),
                         j < 3 ? tc_integer(t, 171000 + j) : last};
        TcTerm image = tc_binder_instantiate(binder, pair, args, 2);
        if (j == 3) {
            assert(!image && !t->failed);
        } else {
            assert(image && image < TC_HALF && image == opened(t, pair, args, 2));
            assert(tc_item(t, image, 1) == tc_expression(t, (TcTerm[]){g, args[1], a}, 3));
            assert(tc_item(t, image, 2) == bind(t, args[0]));
        }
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
    /* The arguments live in the base and the function in the overlay. */
    uint32_t used;
    TcTerm f2 = bind(ov, bind(ov, ov_body1));
    TcTerm applied = tc_binder_open_fields(ob, f2, anc_single, 1, 2, &used);
    assert(used == 2 && applied == opened(ov, ov_body1, (TcTerm[]){a, b}, 2));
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

/* Every mixture of frozen and private children must carry the same
 * observations as a fresh construction in one table. Handles deliberately
 * agree up to the split. Storage offsets and mutable weak parents need
 * not agree across tables. */
typedef struct {
    TcTerm heads[4], values[7];
} MarkTerms;

static MarkTerms mark_terms(TcTerms *t, bool local) {
    MarkTerms m;
    m.heads[0] = word(t, local ? "local" : "base");
    m.heads[1] = tc_string(t, local ? "local" : "base", local ? 5 : 4);
    m.heads[2] = word(t, local ? "other" : "tracked");
    m.values[0] = word(t, local ? "fresh" : "key");
    if (!local) tc_terms_track_param_head(t, m.heads[2], m.values, 1);
    m.values[1] = index_at(t, local ? 32 : 0);
    m.values[2] = index_at(t, local ? UINT32_MAX : 31);
    m.values[3] = tc_unknown(t, local ? 1 : 0);
    m.values[4] = tc_expression(t, (TcTerm[]){m.heads[2], m.values[0]}, 2);
    m.values[5] = bind(t, m.values[2]);
    m.values[6] = tc_expression(t, (TcTerm[]){m.heads[0], m.values[1]}, 2);
    /* A partial observation has a range but no reliable support bits. */
    TcNode *partial = &t->node[m.values[6] - t->base_nodes];
    partial->binder_flags = TC_INFO_KNOWN;
    partial->hash = 0;
    m.heads[3] = m.values[4];
    return m;
}

static void test_overlay_marks(bool compact, bool inline_small) {
    TcTerms *base = tc_terms_new_compact(compact), *plain = tc_terms_new_compact(compact);
    assert(base && plain);
    if (inline_small) assert(tc_terms_enable_inline_small(base) && tc_terms_enable_inline_small(plain));
    MarkTerms inputs[2], direct[2];
    inputs[0] = mark_terms(base, false);
    direct[0] = mark_terms(plain, false);
    TcTerms *view = tc_terms_new_overlay(base);
    assert(view && view->base_nodes == tc_terms_extent(plain));
    inputs[1] = mark_terms(view, true);
    direct[1] = mark_terms(plain, true);
    for (unsigned n = 2; n <= 3; ++n)
    for (unsigned mask = 0; mask < (1u << n); ++mask)
    for (unsigned h = 0; h < 4; ++h)
    for (unsigned i = 0; i < 7; ++i) {
        unsigned left = mask >> 1 & 1, right = mask >> 2 & 1, j = (i + 2) % 7;
        TcTerm fields[] = {inputs[mask & 1].heads[h], inputs[left].values[i], inputs[right].values[j]};
        TcTerm other[] = {direct[mask & 1].heads[h], direct[left].values[i], direct[right].values[j]};
        for (unsigned k = 0; k < n; ++k)
            assert(fields[k] == other[k] && (fields[k] >= view->base_nodes) == ((mask >> k) & 1));
        TcTerm id = tc_expression(view, fields, n), expected = tc_expression(plain, other, n);
        assert(id && id == expected && tc_expression(view, fields, n) == id);
        const TcNode *a = tc_node_ro(view, id), *b = tc_node_ro(plain, expected);
        assert(a->kind == b->kind && a->ground == b->ground && a->binding == b->binding);
        assert(a->length == n && a->binder_flags == b->binder_flags && a->loose == b->loose);
        assert(tc_node_head_sym(a) == tc_node_head_sym(b));
        if (a->loose || (a->binder_flags & TC_INFO_RANGE_HIGH)) assert(a->hash == b->hash);
        for (unsigned k = 0; k < n; ++k) assert(tc_item(view, id, k) == fields[k]);
    }
    tc_terms_free(view);
    tc_terms_free(plain);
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

/* A partial summary can still hold an ordinary hash. Its low bit
 * says nothing about whether index zero occurs. Prime the unary
 * result cache and the recursive opening cache independently. */
static void partial_support(bool compact, bool inline_small, unsigned warm, uint8_t marks) {
    TcTerms *terms = tc_terms_new_compact(compact);
    assert(terms && (!inline_small || tc_terms_enable_inline_small(terms)));
    TcBinder *binder = tc_binder_new(terms);
    assert(binder);
    TcTerm x = index_at(terms, 0), y = index_at(terms, 1);
    TcTerm fn = word(terms, "f"), g = word(terms, "g");
    TcTerm ready = tc_expression(terms, (TcTerm[]){fn, x, y}, 3);
    for (unsigned i = 0; i < warm; ++i) {
        TcTerm value = tc_integer(terms, 100 + i);
        assert(tc_binder_substitute(binder, ready, value) == opened(terms, ready, &value, 1));
    }
    TcTerm source = tc_expression(terms, (TcTerm[]){g, x, y}, 3);
    TcTerm abstraction = bind(terms, ready);
    TcTerm left = word(terms, "left"), right = word(terms, "right");
    TcTerm goal1 = tc_expression(terms, (TcTerm[]){g, left, x}, 3);
    TcTerm goal2 = tc_expression(terms, (TcTerm[]){g, right, x}, 3);
    TcTerm lam_left = bind(terms, tc_expression(terms, (TcTerm[]){fn, x, left}, 3));
    TcTerm lam_right = bind(terms, tc_expression(terms, (TcTerm[]){fn, x, right}, 3));
    assert(source && goal1 && goal2 && goal1 != goal2);
    terms->node[source].binder_flags = marks;
    terms->node[source].hash = 0;
    assert(tc_binder_instantiate(binder, source, &left, 1) == goal1);
    terms->node[source].binder_flags = marks;
    terms->node[source].hash = 0;
    assert(tc_binder_instantiate(binder, source, &right, 1) == goal2);
    uint8_t partial = marks == TC_INFO_KNOWN ? TC_INFO_KNOWN : TC_INFO_EDIT_LAMBDA;
    terms->node[abstraction].binder_flags = partial;
    terms->node[abstraction].hash = 0;
    assert(tc_binder_instantiate(binder, abstraction, &left, 1) == lam_left);
    terms->node[abstraction].binder_flags = partial;
    terms->node[abstraction].hash = 0;
    assert(tc_binder_instantiate(binder, abstraction, &right, 1) == lam_right);
    tc_binder_free(binder);
    tc_terms_free(terms);
}

/* Run the same call through the compiled and interpreted clients.
 * Only actual contractions consume the allowance. The caller retains any
 * budget left after the last binder. */
static void application_cuts(TcBinder *binder, TcTerms *terms, TcTerm function, const TcTerm *args,
                             uint32_t count, TcTerm expected, unsigned steps) {
    TcTerm input[6] = {function};
    assert(count <= 5 && expected);
    memcpy(input + 1, args, count * sizeof(*args));
    TcTerm application = tc_binder_term(terms, TC_BINDER_APPLY, input, count + 1);
    TcTerm build = tc_binder_term(terms, TC_BINDER_BUILD_APPLY, input, count + 1);
    assert(tc_binder_apply(binder, function, args, count) == expected);
    assert(tc_binder_make(binder, build, 0, 0) == expected);
    for (unsigned budget = 0; budget <= steps + 1; ++budget) {
        uint64_t remaining = budget;
        TcTerm out = 0;
        TcDecision status = tc_binder_compute(binder, application, &remaining, &out);
        if (budget < steps) {
            assert(status == TC_DECIDED_INTERRUPTED && !remaining);
        } else {
            assert(status == TC_DECIDED_ADMITTED && out == expected && remaining == budget - steps);
        }
    }
}

static void visible_prefix_controls(bool compact, bool inline_small, bool legacy) {
    TcTerms *t = tc_terms_new_compact(compact);
    assert(t && (!inline_small || tc_terms_enable_inline_small(t)));
    t->integer_marks = legacy;
    TcBinder *b = tc_binder_new(t);
    assert(b);
    TcTerm x = index_at(t, 0), y = index_at(t, 1), z = index_at(t, 2);
    TcTerm a = word(t, "a"), c = word(t, "c"), d = word(t, "d"), f = word(t, "f");
    TcTerm args[3] = {a, c, d};
    TcTerm tuple = tc_expression(t, (TcTerm[]){f, a, c, d}, 4);
    TcTerm payload = tc_expression(t, (TcTerm[]){f, z, y, y}, 4);
    TcTerm function = bind(t, bind(t, payload));
    TcTerm seen = bind(t, tc_expression(t, (TcTerm[]){f, y, a, a}, 4));
    TcTerm expected = tc_expression(t, (TcTerm[]){f, x, a, a}, 4);
    uint32_t used = UINT32_MAX;
    assert(tc_binder_open_fields(b, function, tuple, 1, 0, &used) == function && used == 0);
    assert(tc_binder_open_fields(b, function, tuple, 1, 1, &used) == seen && used == 1);
    assert(tc_binder_open_fields(b, function, tuple, 1, 2, &used) == expected && used == 2);
    assert(tc_binder_open_fields(b, function, tuple, 1, 3, &used) == expected && used == 2);
    assert(tc_binder_open_fields(b, expected, tuple, 3, 1, &used) == expected && used == 0);
    assert(!tc_binder_open_fields(b, function, tuple, 2, 3, &used) && used == 0);
    assert(!tc_binder_open_fields(b, function, tuple, UINT32_MAX, 1, &used) && used == 0);
    assert(!tc_binder_open_fields(b, function, tuple, 1, 2, NULL));
    assert(tc_binder_open_arguments(b, function, NULL, 0, &used) == function && used == 0);
    assert(tc_binder_open_arguments(b, function, args, 3, &used) == expected && used == 2);
    assert(!tc_binder_open_arguments(b, function, NULL, 2, &used) && !used);
    application_cuts(b, t, function, args, 1, seen, 1);
    application_cuts(b, t, function, args, 2, expected, 2);
    TcTerm pending = tc_binder_term(t, TC_BINDER_APPLY, (TcTerm[]){expected, d}, 2);
    application_cuts(b, t, function, args, 3, pending, 2);

    /* The first argument is duplicated and the second one is unused.
     * An open argument crosses the remaining abstraction before it is read. */
    TcTerm open = tc_expression(t, (TcTerm[]){f, x, c}, 3);
    TcTerm lifted_body = bind(t, tc_expression(t, (TcTerm[]){f, y, y, y}, 4));
    assert(tc_binder_open_fields(b, function, open, 1, 2, &used) == lifted_body && used == 1);
    application_cuts(b, t, function, (TcTerm[]){x, c}, 2,
                     tc_expression(t, (TcTerm[]){f, x, x, x}, 4), 2);

    /* Opening both at once here would conceal an overflowing lift of
     * the first argument through the second binder. */
    TcTerm pick = bind(t, bind(t, y));
    TcTerm far = index_at(t, UINT32_MAX);
    TcTerm distant = tc_expression(t, (TcTerm[]){f, far, c}, 3);
    assert(tc_binder_instantiate(b, y, (TcTerm[]){far, c}, 2) == far);
    assert(!tc_binder_open_fields(b, pick, distant, 1, 2, &used) && !used);
    assert(!tc_binder_apply(b, pick, (TcTerm[]){far, c}, 2));

    TcTerm beyond = bind(t, bind(t, far));
    application_cuts(b, t, beyond, args, 2, index_at(t, UINT32_MAX - 2), 2);

    /* The last opening can reveal a new operator with its own contraction. */
    TcTerm identity = bind(t, x);
    TcTerm exposed = tc_expression(t, (TcTerm[]){f, identity, c, d}, 4);
    assert(tc_binder_open_fields(b, pick, exposed, 1, 3, &used) == identity && used == 2);
    application_cuts(b, t, pick, (TcTerm[]){identity, c, d}, 3, d, 3);
    TcTerm redex = tc_binder_term(t, TC_BINDER_APPLY, (TcTerm[]){identity, d}, 2);
    TcTerm active = tc_expression(t, (TcTerm[]){redex, c}, 2);
    assert(tc_binder_open_fields(b, pick, active, 0, 2, &used) == bind(t, redex) && used == 1);
    application_cuts(b, t, pick, (TcTerm[]){redex, c}, 2, d, 3);

    TcTerm action = tc_binder_term(t, TC_BINDER_APPLY, (TcTerm[]){y, x}, 2);
    TcTerm between = bind(t, bind(t, action));
    TcTerm unfinished = bind(t, tc_binder_term(t, TC_BINDER_APPLY, (TcTerm[]){identity, x}, 2));
    assert(tc_binder_open_fields(b, between, exposed, 1, 2, &used) == unfinished && used == 1);
    application_cuts(b, t, between, (TcTerm[]){identity, c}, 2, c, 3);

    /* Introducing the lambda marker captures the last field. Opening
     * both at once here would incorrectly make a constant function. */
    TcTerm mark = legacy ? tc_integer(t, TC_BINDER_LAMBDA) : tc_binding(t, TC_BINDER_LAMBDA);
    TcTerm wanted = tc_binder_term(t, TC_BINDER_LAMBDA, &x, 1);
    TcTerm wrong = tc_binder_term(t, TC_BINDER_LAMBDA, &c, 1);
    for (unsigned mode = 0; mode < 3; ++mode) {
        TcTerm arg = mark, head = y;
        if (mode) {
            TcBinderTag tag = mode == 1 ? TC_BINDER_QUOTE : TC_BINDER_DROP;
            head = tc_binding_form(t, tag, &y, 1);
            arg = tc_binding_form(t, tc_inverse_tag(tag), &mark, 1);
        }
        TcTerm raw = tc_expression(t, (TcTerm[]){head, x}, 2);
        TcTerm op = bind(t, bind(t, raw));
        TcTerm marked = tc_expression(t, (TcTerm[]){f, arg, c}, 3);
        assert(tc_binder_open_fields(b, op, marked, 1, 2, &used) == bind(t, wanted) && used == 1);
        assert(tc_binder_instantiate(b, raw, (TcTerm[]){arg, c}, 2) == wrong && wrong != wanted);
        application_cuts(b, t, op, (TcTerm[]){arg, c}, 2, wanted, 2);
    }
    TcTerm second = bind(t, bind(t, tc_expression(t, (TcTerm[]){y, x}, 2)));
    TcTerm three = bind(t, second);
    TcTerm delayed_mark = tc_expression(t, (TcTerm[]){a, mark, c}, 3);
    assert(tc_binder_open_fields(b, three, delayed_mark, 0, 3, &used) == second && used == 1);
    application_cuts(b, t, three, (TcTerm[]){a, mark, c}, 3, wanted, 3);
    tc_binder_free(b);
    tc_terms_free(t);
}

static void wide_prefix_control(void) {
    enum { BINDERS = 257 };
    TcTerms *t = tc_terms_new();
    assert(t);
    TcBinder *b = tc_binder_new(t);
    assert(b);
    TcTerm xs[BINDERS + 1], ys[BINDERS + 1];
    TcSortEntry ports[BINDERS];
    xs[0] = ys[0] = word(t, "payload");
    for (unsigned i = 1; i <= BINDERS; ++i) {
        xs[i] = index_at(t, BINDERS - i);
        ys[i] = tc_private_name(t);
        ports[i - 1] = (TcSortEntry){ys[i], xs[0]};
    }
    TcTerm function = tc_expression(t, xs, BINDERS + 1);
    TcTerm expected = tc_expression(t, ys, BINDERS + 1);
    for (unsigned i = 0; i < BINDERS; ++i) function = bind(t, function);
    ys[0] = function;
    TcTerm application = tc_binder_term(t, TC_BINDER_APPLY, ys, BINDERS + 1);
    TcOpenScope scope = {ports, BINDERS};
    TcTerm proof = tc_close_premise_scope(t, expected, scope);
    assert(proof && tc_item(t, proof, 2) == function);
    uint32_t used;
    size_t before = tc_terms_live(t);
    assert(tc_binder_open_fields(b, function, application, 2, BINDERS, &used) == expected);
    assert(used == BINDERS);
    assert(tc_binder_apply(b, function, ys + 1, BINDERS) == expected);
    uint64_t left = BINDERS;
    TcTerm out = 0;
    assert(tc_binder_compute(b, application, &left, &out) == TC_DECIDED_ADMITTED);
    assert(out == expected && !left && tc_terms_live(t) == before);
    out = 0;
    assert(tc_open_premise_proof(t, proof, scope, &out) == TC_DECIDED_ADMITTED);
    assert(out == expected && tc_terms_live(t) == before);
    TcTerm short_body = tc_item(t, function, 1);
    TcTerm invalid[] = {tc_item(t, proof, 0), tc_item(t, proof, 1), short_body};
    out = 0;
    assert(tc_open_premise_proof(t, tc_expression(t, invalid, 3), scope, &out) == TC_DECIDED_DECLINED && !out);
    left = BINDERS - 1;
    assert(tc_binder_compute(b, application, &left, &out) == TC_DECIDED_INTERRUPTED && !left);
    tc_binder_free(b);
    tc_terms_free(t);
}

/* Opening a proof substitutes earlier fresh names into every later
 * domain. A second reading uses distinct names and the same indices. */
static void dependent_scope(void) {
    TcTerms *t = tc_terms_new();
    assert(t);
    TcTerm x = tc_private_name(t), y = tc_private_name(t), z = tc_private_name(t);
    TcTerm type = word(t, "Type"), family = word(t, "Family"), member = word(t, "Member");
    TcTerm pair = word(t, "pair"), zero = index_at(t, 0);
    TcSortEntry ports[] = {{x, type}, {y, tc_expression(t, (TcTerm[]){family, x}, 2)},
                          {z, tc_expression(t, (TcTerm[]){member, x, y}, 3)}};
    TcTerm child = tc_expression(t, (TcTerm[]){pair, z, zero}, 3);
    TcTerm term = tc_expression(t, (TcTerm[]){pair, x, y, bind(t, child)}, 4);
    TcTerm proof = tc_close_premise_scope(t, term, (TcOpenScope){ports, 3});
    assert(proof);
    TcTerm last = x;
    for (unsigned round = 0; round < 2; ++round) {
        TcSortEntry *fresh = NULL;
        size_t count = 0;
        assert(tc_fresh_proof_scope(t, proof, &fresh, &count) == TC_DECIDED_ADMITTED);
        assert(fresh && count == 3);
        TcTerm a = fresh[0].name, b = fresh[1].name, c = fresh[2].name;
        assert(a != last && a != b && b != c && c != a);
        assert(fresh[0].sort == type);
        assert(fresh[1].sort == tc_expression(t, (TcTerm[]){family, a}, 2));
        assert(fresh[2].sort == tc_expression(t, (TcTerm[]){member, a, b}, 3));
        TcTerm out = 0;
        TcOpenScope scope = {fresh, count};
        assert(tc_open_premise_proof(t, proof, scope, &out) == TC_DECIDED_ADMITTED);
        TcTerm inner = tc_expression(t, (TcTerm[]){pair, c, zero}, 3);
        assert(out == tc_expression(t, (TcTerm[]){pair, a, b, bind(t, inner)}, 4));
        /* The same outer type does not license a stale inner dependency. */
        fresh[2].sort = tc_expression(t, (TcTerm[]){member, last, b}, 3);
        out = 0;
        assert(tc_open_premise_proof(t, proof, scope, &out) == TC_DECIDED_DECLINED && !out);
        last = a;
        free(fresh);
    }
    tc_terms_free(t);
}

static void proof_openings(void) {
    const char source[] = "(native-binder lam) (result-sort \"T\" \"Sort\") (result-sort \"a\" \"T\") "
                          "(successors \"T\" (\"a\"))";
    TcTerms *terms = tc_terms_new();
    TcDeclarations declarations;
    TcSyntaxError error = {0};
    TcProgram *program = tc_read_program(terms, source, strlen(source), &declarations, &error);
    assert(program);
    ProgramView view = tc_program_view(program);
    TcInterpretation how = {.budget = 100000};
    TcGoal goal = declarations.goal;
    goal.path = goal.step = true;
    goal.target = goal.source;
    goal.target_sort = goal.sort;
    TcTerm witness = tc_expression(terms, (TcTerm[]){word(terms, "witness")}, 1);
    TcTerm other = tc_expression(terms, (TcTerm[]){word(terms, "other")}, 1);
    TcTerm picked = bind(terms, bind(terms, index_at(terms, 1)));
    TcTerm fields[] = {picked, witness, other};
    TcTerm via = tc_binder_term(terms, TC_BINDER_APPLY, fields, 3);
    TcTerm direct = tc_close_proof_claim(terms, goal, (TcOpenScope){0}, witness);
    TcTerm opened_claim = tc_close_proof_claim(terms, goal, (TcOpenScope){0}, via);
    uint64_t remaining = how.budget;
    assert(tc_check_proof_claim(terms, &view, &how, direct, &remaining, NULL, false) == TC_DECIDED_ADMITTED);
    uint64_t cost = how.budget - remaining + 2;
    for (uint64_t budget = 0; budget <= cost + 1; ++budget) {
        remaining = budget;
        TcTerm returned = 0;
        TcDecision status = tc_check_proof_claim(terms, &view, &how, opened_claim, &remaining, &returned, false);
        if (budget < cost) {
            assert(status == TC_DECIDED_INTERRUPTED && remaining == 0);
        } else {
            assert(status == TC_DECIDED_ADMITTED && remaining == budget - cost && returned == direct);
        }
    }
    for (unsigned j = 0; j < 2; ++j) {
        fields[0] = j ? bind(terms, index_at(terms, 0)) : bind(terms, bind(terms, index_at(terms, 0)));
        via = tc_binder_term(terms, TC_BINDER_APPLY, fields, 3);
        TcTerm rejected = tc_close_proof_claim(terms, goal, (TcOpenScope){0}, via);
        /* Even a non-function with a pending tail pays for the whole
         * application at entry. Neither refusal publishes a reading. */
        for (uint64_t budget = 0; budget <= cost + 1; ++budget) {
            remaining = budget;
            TcTerm returned = 0;
            TcDecision status = tc_check_proof_claim(terms, &view, &how, rejected, &remaining, &returned, false);
            assert(status == (budget < cost ? TC_DECIDED_INTERRUPTED : TC_DECIDED_DECLINED));
            assert(!returned && remaining == (budget < cost ? 0 : budget - cost));
        }
    }
    tc_program_free(program);
    tc_terms_free(terms);
}

/* Two rows agree on the first argument and differ on one read slot.
 * Dropping just bit 0 from (head #2 #0) leaves the same memo key and
 * the second lookup would return the first image again. */
static void triple_marks(bool compact, bool inline_small) {
    TcTerms *t = tc_terms_new_compact(compact);
    assert(t && (!inline_small || tc_terms_enable_inline_small(t)));
    TcBinder *b = tc_binder_new(t);
    assert(b);
    TcTerm heads[] = {word(t, "head"), tc_string(t, "head", 4)};
    TcTerm a = word(t, "a"), c = word(t, "c"), d = word(t, "d");
    TcTerm key = word(t, "track");
    tc_terms_track_param_head(t, key, &a, 1);
    TcTerm x = index_at(t, 0), y = index_at(t, 1), z = index_at(t, 2);
    size_t pinned = tc_terms_extent(t);
    TcTerm previous = 0;
    for (unsigned pass = 0; pass < 2; ++pass) {
        for (unsigned h = 0; h < 2; ++h) {
            TcTerm head = heads[h];
            TcTerm open = tc_expression(t, (TcTerm[]){head, z, pass ? y : x}, 3);
            TcTerm left = tc_expression(t, (TcTerm[]){head, a, c}, 3);
            TcTerm right = tc_expression(t, (TcTerm[]){head, a, d}, 3);
            TcTerm row[] = {a, c, c};
            assert(open && left && right && left != right);
            TcTerm first = tc_binder_instantiate(b, open, row, 3);
            row[2 - pass] = d;
            TcTerm second = tc_binder_instantiate(b, open, row, 3);
            assert(first == left);
            assert(second != first);
            assert(second == right);
            const TcNode *n = t->node + open;
            assert(n->loose == 3 && n->hash == (4u | (1u << pass)));
            assert(tc_node_head_sym(n) == (h ? 0 : head));
            assert(tc_ground(t, open) && tc_has_binding(t, open));
            if (!h) {
                if (pass) assert(previous == open);
                previous = open;
            }
        }
        if (!pass) assert(tc_terms_collect(t, pinned, NULL, 0));
    }
    TcTerm head = heads[0], number = tc_integer(t, 0);
    TcTerm name = tc_binder_term(t, TC_BINDER_NAME, &number, 1);
    TcTerm build = tc_binder_term(t, TC_BINDER_BUILD_FRESH, &number, 1);
    TcTerm call = tc_binder_term(t, TC_BINDER_APPLY, (TcTerm[]){x, name}, 2);
    TcTerm item = tc_expression(t, (TcTerm[]){head, build, z}, 3);
    TcTerm both = tc_expression(t, (TcTerm[]){head, call, item}, 3);
    assert(t->node[both].binder_flags == (TC_INFO_KNOWN | TC_INFO_EDIT_RIGID | TC_INFO_HAS_LOCAL_NAME |
                                          TC_INFO_HAS_APPLICATION | TC_INFO_HAS_BUILDER));
    assert(t->node[both].loose == 3 && t->node[both].hash == 5 && tc_has_binding(t, both));
    TcTerm unknown = tc_unknown(t, 1);
    TcTerm mixed = tc_expression(t, (TcTerm[]){head, both, unknown}, 3);
    assert(mixed && !tc_ground(t, mixed));
    TcTerm tracked = tc_expression(t, (TcTerm[]){key, a, d}, 3);
    TcTerm other = tc_expression(t, (TcTerm[]){key, c, d}, 3);
    assert(tc_param_mask(t, tracked) == 2 && tc_param_mask(t, other) == TC_NODE_PARAM_OTHER);
    TcTerm nested = tc_expression(t, (TcTerm[]){heads[1], tracked, other}, 3);
    assert(tc_param_mask(t, nested) == (2 | TC_NODE_PARAM_OTHER));
    /* Slot 31 is the last bit of the narrow mask. Binding index zero
     * must carry 32 to 31, even though 0 and 32 share a support bit. */
    TcTerm edge = index_at(t, 31), next = index_at(t, 32);
    TcTerm pair = tc_expression(t, (TcTerm[]){head, edge, x}, 3);
    assert(t->node[pair].loose == 32 && t->node[pair].hash == (UINT32_C(1) << 31 | 1u));
    TcTerm wide_row[32];
    for (unsigned j = 0; j < 32; ++j) wide_row[j] = a;
    wide_row[31] = c;
    assert(tc_binder_instantiate(b, pair, wide_row, 32) == tc_expression(t, (TcTerm[]){head, a, c}, 3));
    wide_row[0] = d;
    assert(tc_binder_instantiate(b, pair, wide_row, 32) == tc_expression(t, (TcTerm[]){head, d, c}, 3));
    TcTerm under = bind(t, tc_expression(t, (TcTerm[]){head, next, x}, 3));
    assert(t->node[under].loose == 32 && t->node[under].hash == UINT32_C(1) << 31);
    assert(tc_binder_instantiate(b, under, wide_row, 32) == bind(t, tc_expression(t, (TcTerm[]){head, d, x}, 3)));

    TcTerm high = index_at(t, UINT32_MAX);
    TcTerm wide = tc_expression(t, (TcTerm[]){head, high, y}, 3);
    assert((t->node[wide].binder_flags & TC_INFO_RANGE_HIGH) && !t->node[wide].loose);
    assert(t->node[wide].hash == (UINT32_C(1) << 31 | 2u));
    size_t live = tc_terms_live(t);
    assert(!tc_expression(t, (TcTerm[]){head, y, 0}, 3) && tc_terms_live(t) == live);
    tc_binder_free(b);
    tc_terms_free(t);
}

/* An open child with only a bound can still carry an unrelated hash.
 * Rebuilding a parent must not certify those bytes as its support. */
static void partial_child(bool compact, bool inline_small, bool overlay) {
    TcTerms *base = tc_terms_new_compact(compact);
    assert(base && (!inline_small || tc_terms_enable_inline_small(base)));
    TcTerm f = word(base, "f"), g = word(base, "g");
    TcTerm a = word(base, "left"), c = word(base, "right");
    TcTerm x = index_at(base, 0), y = index_at(base, 1);
    TcTerm source = tc_expression(base, (TcTerm[]){f, y, x}, 3);
    base->node[source].binder_flags = TC_INFO_KNOWN;
    base->node[source].hash = 0;
    TcTerms *t = overlay ? tc_terms_new_overlay(base) : base;
    assert(t);
    TcBinder *b = tc_binder_new(t);
    assert(b);
    TcTerm row[] = {a, a};
    TcTerm fields[] = {g, source, a, c, a};
    for (uint32_t count = 2; count <= 5; ++count) {
        TcTerm parent = tc_expression(t, fields, count);
        row[1] = a;
        TcTerm left = tc_binder_instantiate(b, parent, row, 2);
        assert(left == opened(t, parent, row, 2));
        row[1] = c;
        TcTerm right = tc_binder_instantiate(b, parent, row, 2);
        assert(right != left);
        assert(right == opened(t, parent, row, 2));
    }
    TcTerm abstraction = bind(t, source);
    TcTerm left = tc_binder_instantiate(b, abstraction, &a, 1);
    TcTerm right = tc_binder_instantiate(b, abstraction, &c, 1);
    assert(left == opened(t, abstraction, &a, 1));
    assert(right != left && right == opened(t, abstraction, &c, 1));
    tc_binder_free(b);
    if (overlay) tc_terms_free(t);
    tc_terms_free(base);
}

/* Every selected field of the visible telescope must agree with unary
 * opening. An unrepresentable lift fails before the held body is read. */
static void telescope_prefix(bool legacy, unsigned mode) {
    TcTerms *t = tc_terms_new();
    assert(t);
    t->integer_marks = legacy;
    TcBinder *b = tc_binder_new(t);
    assert(b);
    TcTerm op = word(t, "Pack"), type = word(t, "T"), pi = word(t, "Pi");
    TcTerm first = index_at(t, 7), last = index_at(t, 0), payload = first;
    TcTerm fields[9] = {op};
    for (unsigned j = 1; j <= 8; ++j) fields[j] = tc_integer(t, j);
    if (!mode) {
        fields[1] = index_at(t, UINT32_MAX);
    } else if (mode == 3) {
        fields[1] = index_at(t, UINT32_MAX - 7);
    } else {
        TcTerm marker = legacy ? tc_integer(t, TC_BINDER_LAMBDA) : tc_binding(t, TC_BINDER_LAMBDA);
        TcBinderTag inverse = mode == 1 ? TC_BINDER_QUOTE : TC_BINDER_DROP;
        TcTerm head = tc_binding_form(t, inverse, &first, 1);
        fields[1] = tc_binding_form(t, tc_inverse_tag(inverse), &marker, 1);
        if (mode == 4) {
            head = first;
            fields[1] = marker;
        }
        payload = tc_expression(t, (TcTerm[]){head, last}, 2);
    }
    TcTerm telescope = tc_expression(t, (TcTerm[]){word(t, "result"), payload}, 2);
    for (unsigned j = 0; j < 8; ++j)
        telescope = tc_expression(t, (TcTerm[]){pi, type, bind(t, telescope)}, 3);
    TcConstructor constructor = {.head = op, .fields = 8, .type = telescope, .dependent = true};
    TcTerm row = tc_expression(t, fields, 9);
    TcTerm current = telescope;
    for (unsigned j = 1; j <= 8 && current; ++j) {
        TcTerm domain, abstraction;
        assert(tc_telescope_field(t, current, &domain, &abstraction));
        current = tc_binder_substitute(b, tc_item(t, abstraction, 1), fields[j]);
    }
    TcTerm expected = current ? tc_telescope_result(t, current) : 0;
    TcTerm actual = 0;
    uint64_t remaining = 17;
    TcDecision status = tc_constructor_type_at(t, &constructor, row, 8, &actual, &remaining);
    assert(remaining == 17);
    if (!mode) {
        assert(!expected && !actual && status == TC_DECIDED_NO_MEMORY);
    } else {
        TcTerm witness = mode == 3 ? fields[1] : tc_binder_term(t, TC_BINDER_LAMBDA, &last, 1);
        assert(expected == witness && status == TC_DECIDED_ADMITTED && actual == expected);
        if (mode != 3) {
            TcTerm wrong = tc_binder_term(t, TC_BINDER_LAMBDA, fields + 8, 1);
            assert(wrong != expected && tc_binder_instantiate(b, payload, fields + 1, 8) == wrong);
        }
    }
    tc_binder_free(b);
    tc_terms_free(t);
}

typedef struct {
    TcTerms *terms;
    uint32_t position;
    TcTerm answer;
} RequestedArgument;

static TcTerm requested_argument(const void *view, uint32_t position) {
    const RequestedArgument *r = view;
    assert(position == r->position);
    /* A demanded argument can move both backing tables. */
    TcTerm digit = tc_integer(r->terms, INT64_C(6000000000) + position);
    assert(tc_binding_form(r->terms, TC_BINDER_NAME, &digit, 1));
    return r->answer;
}

/* Direct fields are counted backwards from the end of the selected
 * slice. The first two positions are farther away than a 16-bit slot.
 * Collecting the first image must forget the earlier selection. */
static void wide_field_projection(bool compact, bool inline_small, bool overlay) {
    enum { COUNT = 65538, FIRST = 2 };
    TcTerms *base = tc_terms_new_compact(compact);
    assert(base && (!inline_small || tc_terms_enable_inline_small(base)));
    TcTerm f = word(base, "record"), a = word(base, "a"), c = word(base, "c");
    TcTerm z = index_at(base, 0), x = index_at(base, COUNT - 1), y = index_at(base, COUNT - 2);
    TcTerm *items = malloc((COUNT + FIRST + 1) * sizeof *items);
    assert(items);
    for (unsigned j = 0; j < COUNT + FIRST + 1; ++j) items[j] = a;
    TcTerm *args = items + FIRST;
    items[0] = f;
    args[0] = z;
    args[1] = f;
    args[COUNT - 1] = c;
    args[COUNT - 33] = f;
    args[COUNT - 65] = z;
    TcTerm tuple = tc_expression(base, items, COUNT + FIRST + 1);
    assert(tuple);
    size_t kept = tc_terms_extent(base);
    TcTerms *t = overlay ? tc_terms_new_overlay(base) : base;
    assert(t);
    TcBinder *b = tc_binder_new(t);
    assert(b);
    TcTerm previous = 0;
    for (unsigned pass = 0; pass < 2; ++pass) {
        TcTerm slot = pass ? y : x;
        /* Keep the same maximum index on reuse. A stale choice cannot
         * be rejected just by checking the available row length. */
        TcTerm body = tc_expression(t, (TcTerm[]){f, x, pass ? y : z}, 3);
        assert(body && (!pass || body == previous));
        previous = body;
        TcTerm wrong = tc_expression(t, (TcTerm[]){f, z, pass ? c : f}, 3);
        TcTerm got = tc_binder_readback_fields(b, body, tuple, FIRST, COUNT, wrong);
        assert(got && got != wrong && got == opened(t, body, args, COUNT));
        assert(tc_binder_readback_fields(b, body, tuple, FIRST, COUNT, got) == got);
        assert(tc_binder_readback_fields(b, slot, tuple, FIRST, COUNT, wrong) == args[pass]);
        assert(tc_binder_readback_fields(b, body, tuple, FIRST + 1, COUNT, got) ==
               opened(t, body, args + 1, COUNT));
        if (!pass) {
            if (overlay) tc_terms_overlay_reset(t);
            else assert(tc_terms_collect(t, kept, NULL, 0));
        }
    }
    TcTerm high = index_at(t, UINT32_MAX), after = index_at(t, COUNT);
    TcTerm pattern[] = {
        tc_expression(t, (TcTerm[]){f, x}, 2),
        tc_expression(t, (TcTerm[]){f, x, index_at(t, 64), index_at(t, 32), z}, 5),
        tc_expression(t, (TcTerm[]){x, y, x}, 3),
        tc_expression(t, (TcTerm[]){f, x, high}, 3),
        bind(t, tc_expression(t, (TcTerm[]){f, after, z}, 3))
    };
    for (size_t j = 0; j < sizeof pattern / sizeof *pattern; ++j) {
        TcTerm got = tc_binder_readback_fields(b, pattern[j], tuple, FIRST, COUNT, f);
        assert(got && got == opened(t, pattern[j], args, COUNT));
    }
    for (unsigned j = 0; j < 2; ++j) {
        TcBinderTag mark = j ? TC_BINDER_DROP : TC_BINDER_QUOTE;
        args[0] = tc_binding_form(t, tc_inverse_tag(mark), &c, 1);
        TcTerm marked = tc_expression(t, items, COUNT + FIRST + 1);
        TcTerm code = tc_binding_form(t, mark, &x, 1);
        assert(tc_binder_readback_fields(b, code, marked, FIRST, COUNT, args[0]) == c);
    }
    assert(!tc_binder_readback_fields(b, x, tuple, FIRST + 2, COUNT, c));
    assert(!tc_binder_readback_fields(b, x, tuple, UINT32_MAX, COUNT, c));
    assert(tc_binder_readback_fields(b, x, tuple, FIRST, 0, c) == x);
    /* Full instantiation requires a valid row. Projection can use
     * only requested positions. The same view address can supply
     * another row on the next call. */
    args[3] = 0;
    assert(!tc_binder_instantiate(b, x, args, COUNT));
    RequestedArgument probe = {t, 0, args[0]};
    assert(tc_binder_readback_projection(b, x, COUNT, requested_argument, &probe) == args[0]);
    TcTerm inside = bind(t, index_at(t, COUNT - 3));
    probe = (RequestedArgument){t, 3, 0};
    assert(!tc_binder_readback_projection(b, inside, COUNT, requested_argument, &probe));
    probe.answer = UINT32_MAX;
    assert(!tc_binder_readback_projection(b, inside, COUNT, requested_argument, &probe));
    probe.answer = z;
    assert(tc_binder_readback_projection(b, inside, COUNT, requested_argument, &probe) == bind(t, index_at(t, 1)));
    probe.answer = f;
    assert(tc_binder_readback_projection(b, inside, COUNT, requested_argument, &probe) == bind(t, f));
    free(items);
    tc_binder_free(b);
    if (overlay) tc_terms_free(t);
    tc_terms_free(base);
}

/* Clone into another numbering, then reuse the tuple's number. The
 * outermost argument of the delayed row has identical syntax on both
 * passes, but closes over a different slot. Reading under a lambda
 * lifts it once and lowers an index past the supplied fields. */
static void transferred_field_scope(bool compact) {
    enum { COUNT = 63 };
    TcTerms *source = tc_terms_new(), *t = tc_terms_new_compact(compact);
    assert(source && t);
    TcTerm label = word(source, "pair"), x = index_at(source, 0), y = index_at(source, 1);
    TcTerm inside = tc_expression(source, (TcTerm[]){label, index_at(source, COUNT), x,
                                                    index_at(source, COUNT + 1)}, 4);
    TcTerm outer = bind(source, tc_expression(source, (TcTerm[]){label, inside, inside}, 3));
    TcTerm row[COUNT + 2] = {label, x};
    for (unsigned j = 2; j < COUNT + 2; ++j) row[j] = label;
    TcTerm original = tc_expression(source, row, COUNT + 2);
    for (uint32_t j = 0; j < 32; ++j) assert(tc_integer(t, 100 + j));
    TcTransfer *copy = tc_transfer_open(source, t);
    assert(copy);
    TcTerm body = tc_transfer_term(copy, outer);
    x = tc_transfer_term(copy, x);
    y = tc_transfer_term(copy, y);
    label = tc_transfer_term(copy, label);
    size_t kept = tc_terms_extent(t);
    TcTerm tuple = tc_transfer_term(copy, original);
    assert(tuple && tuple != original && body && body != outer && x && y && label);
    tc_transfer_close(copy);
    tc_terms_free(source);

    TcBinder *b = tc_binder_new(t);
    assert(b);
    for (unsigned j = 0; j < COUNT + 2; ++j) row[j] = label;
    for (unsigned pass = 0; pass < 2; ++pass) {
        row[1] = pass ? y : x;
        if (pass) assert(tc_terms_collect(t, kept, NULL, 0));
        assert(tc_expression(t, row, COUNT + 2) == tuple);
        TcTerm got = tc_binder_readback_fields(b, body, tuple, 1, COUNT, body);
        TcTerm under = tc_expression(t, (TcTerm[]){label, index_at(t, pass + 1), x, y}, 4);
        assert(got && got == bind(t, tc_expression(t, (TcTerm[]){label, under, under}, 3)));
        assert(got == opened(t, body, row + 1, COUNT));
        assert(got == tc_binder_instantiate(b, body, row + 1, COUNT));
        TcDelayedBinding env[COUNT + 1] = {{{row[1], 0}, 0}, {{x, 1}, 0}};
        for (unsigned j = 2; j <= COUNT; ++j) env[j] = (TcDelayedBinding){{row[j], 0}, j};
        TcDelayedTerm request = {body, COUNT + 1};
        TcTerm result = 0;
        assert(tc_binder_delayed(b, env, COUNT + 1, &request, &result, 1) && result == got);
    }
    tc_binder_free(b);
    tc_terms_free(t);
}

/* Shadowed and anonymous abstractions contribute equal distances.
 * Labels are attached to the original occurrences, including the two
 * alpha-equivalent terms after the first scope has closed. */
static void mixed_binder_reading(void) {
    char text[2048] =
        "(native-binder lam) "
        "(x. (box x (lam (box x (α. (box x α (lam (x. (box x α ^4))) x)) x)) x)) "
        "(box x α) (x. (lam x)) (α. (lam α)) (out. ";
    for (unsigned j = 0; j < 33; ++j) strcat(text, "(x. (lam ");
    strcat(text, "(box x out ^0 ^63 ^64 ^65)");
    for (unsigned j = 0; j < 33; ++j) strcat(text, "))");
    strcat(text, ") (box out x) (q. (box x out q (lam (x. (box x q))) q))");
    TcTerms *t = tc_terms_new();
    TcDeclarations declarations;
    TcSyntaxError error = {0};
    TcProgram *program = tc_read_program(t, text, strlen(text), &declarations, &error);
    assert(program);
    size_t count = 0;
    const TcTerm *atom = tc_program_atoms(program, &count);
    assert(count == 7);
    TcTerm f = word(t, "box"), z = index_at(t, 0), x = index_at(t, 1), y = index_at(t, 2);
    TcTerm inner = tc_expression(t, (TcTerm[]){f, z, y, index_at(t, 4)}, 4);
    TcTerm alpha = tc_expression(t, (TcTerm[]){f, y, z, bind(t, bind(t, inner)), y}, 5);
    TcTerm anon = tc_expression(t, (TcTerm[]){f, x, bind(t, alpha), x}, 4);
    assert(atom[0] == bind(t, tc_expression(t, (TcTerm[]){f, z, bind(t, anon), z}, 4)));
    assert(atom[1] == tc_expression(t, (TcTerm[]){f, word(t, "x"), word(t, "α")}, 3));
    assert(atom[2] == bind(t, bind(t, x)) && atom[3] == atom[2]);
    TcSpelling list = tc_program_spellings(program);
    TcSpelling first = tc_spell_get(t, list, atom[2], 1, 0), second = tc_spell_get(t, list, atom[2], 0, 0);
    assert(first && second && first != second && tc_spell_child(t, first, 1) && tc_spell_child(t, second, 1));
    char *printed = NULL;
    size_t bytes = 0;
    FILE *stream = open_memstream(&printed, &bytes);
    assert(stream);
    tc_print_spelling(t, atom[2], first, stream);
    tc_print_spelling(t, atom[3], second, stream);
    assert(!fclose(stream) && !strcmp(printed, "(x. (lam x))(α. (lam α))"));
    free(printed);
    TcTerm deep = tc_expression(t, (TcTerm[]){f, x, index_at(t, 66), z, index_at(t, 63),
                                              index_at(t, 64), index_at(t, 65)}, 7);
    for (unsigned j = 0; j < 67; ++j) deep = bind(t, deep);
    assert(atom[4] == deep);
    assert(atom[5] == tc_expression(t, (TcTerm[]){f, word(t, "out"), word(t, "x")}, 3));
    inner = tc_expression(t, (TcTerm[]){f, z, y}, 3);
    TcTerm after = tc_expression(t, (TcTerm[]){f, word(t, "x"), word(t, "out"), z, bind(t, bind(t, inner)), z}, 6);
    assert(atom[6] == bind(t, after));
    tc_program_free(program);

    const char beyond[] = "(native-binder lam) (x. (lam (x. (box ^3 x))))";
    assert(!tc_read_program(t, beyond, strlen(beyond), &declarations, &error));
    assert(strstr(error.message, "bound variable is outside its binder"));
    tc_terms_free(t);
}

/* At every work cut the written prefix still consumes one unit per
 * port, in order. A hole suspends only checks whose computed sort is
 * open. The same inferred name cannot take two distinct port sorts. */
static void judgment_prefix(TcTerms *base, const ProgramView *program, TcTerm type,
                            const TcTerm values[8], TcTerm family) {
    TcTerm number = tc_integer(base, 701), name = tc_binding_form(base, TC_BINDER_NAME, &number, 1);
    for (unsigned variant = 0; variant < 6; ++variant) {
        TcTerm args[8];
        memcpy(args, values, sizeof args);
        switch (variant) {
        case 1: args[7] = args[6]; break;
        case 2: args[0] = 0; args[4] = args[5]; break;
        case 3: args[0] = 0; args[7] = args[6]; break;
        case 4: args[7] = name; break;
        case 5: args[4] = args[7] = name; break;
        default: break;
        }
        uint64_t cost = args[0] ? 16 : 14;
        for (uint64_t cut = 0; cut <= 17; ++cut) {
            TcTerms *terms = tc_terms_new_overlay(base);
            assert(terms);
            TcInferredScope found = {0};
            uint64_t room = cut;
            TcDecision status = tc_telescope_formed(terms, program, type, args, 8, &found, &room);
            assert(status == (cut < cost ? TC_DECIDED_INTERRUPTED :
                              variant % 2 ? TC_DECIDED_DECLINED : TC_DECIDED_ADMITTED));
            assert(room == (cut < cost ? 0 : cut - cost));
            bool recorded = (variant == 4 && cut >= 16) || (variant == 5 && cut >= 10);
            assert(found.count == (size_t)recorded);
            if (recorded) {
                TcTerm sort = tc_expression(terms, (TcTerm[]){family, values[variant == 4 ? 3 : 0]}, 2);
                assert(sort && tc_name_sort(terms, &found, name) == sort);
            }
            free(found.entry);
            tc_terms_free(terms);
        }
    }
}

static TcTerm constant_domains(TcTerms *terms, uint32_t count, TcTerm body) {
    TcTerm pi = word(terms, "Pi"), t = word(terms, "T");
    while (count--) body = tc_expression(terms, (TcTerm[]){pi, t, bind(terms, body)}, 3);
    return body;
}

static void pending_telescope(void) {
    TcTerms *t = tc_terms_new();
    assert(t);
    TcTerm f = word(t, "F"), a = word(t, "A"), b = word(t, "B"), pi = word(t, "Pi");
    TcTerm args[65], next = 0, z = index_at(t, 0), x = index_at(t, 64);
    for (unsigned j = 0; j < 65; ++j) args[j] = a;
    args[64] = b;
    TcTerm end = bind(t, tc_expression(t, (TcTerm[]){word(t, "result"), f}, 2));
    TcTerm pair = tc_expression(t, (TcTerm[]){f, x, z}, 3);
    TcTerm type = constant_domains(t, 65, tc_expression(t, (TcTerm[]){pi, pair, end}, 3));
    uint64_t room = 65;
    args[32] = 0;
    assert(tc_telescope_domain(t, type, args, 65, &next, &room) == TC_DECIDED_ADMITTED && !room);
    assert(next == tc_expression(t, (TcTerm[]){f, a, b}, 3));
    args[0] = 0;
    room = 65;
    assert(tc_telescope_domain(t, type, args, 65, &next, &room) == TC_DECIDED_ADMITTED && !next && !room);
    TcTerm erase = tc_binder_term(t, TC_BINDER_APPLY, (TcTerm[]){bind(t, f), x}, 2);
    type = constant_domains(t, 65, tc_expression(t, (TcTerm[]){pi, erase, end}, 3));
    room = 66;
    assert(tc_telescope_domain(t, type, args, 65, &next, &room) == TC_DECIDED_ADMITTED && next == f && !room);

    /* The seventh field turns a dynamic head into a binder. Its child
     * is no longer an occurrence of the eighth argument. */
    args[0] = a;
    args[6] = tc_binding(t, TC_BINDER_LAMBDA);
    TcTerm dynamic = tc_expression(t, (TcTerm[]){index_at(t, 1), z}, 2);
    type = constant_domains(t, 8, tc_expression(t, (TcTerm[]){pi, dynamic, end}, 3));
    room = 8;
    assert(tc_telescope_domain(t, type, args, 8, &next, &room) == TC_DECIDED_ADMITTED && !room);
    assert(next == bind(t, z) && next != bind(t, args[7]));

    /* The ninth product itself is supplied by the eighth argument. */
    args[6] = a;
    args[7] = constant_domains(t, 1, tc_expression(t, (TcTerm[]){pi, z, end}, 3));
    args[8] = b;
    type = constant_domains(t, 8, z);
    room = 9;
    assert(tc_telescope_domain(t, type, args, 9, &next, &room) == TC_DECIDED_ADMITTED && !room && next == b);
    tc_terms_free(t);
}

/* The last four ports read the first four through computed sorts.
 * Swapping just one occurrence must change the declared template,
 * even at the last port or in the result after all eight openings. */
static void template_fields(bool compact) {
    const char names[] = "abcdpqrs";
    for (unsigned change = 0; change <= 9; ++change) {
        size_t bytes = 0;
        char *text = NULL;
        FILE *source = open_memstream(&text, &bytes);
        assert(source);
        fputs("(native-binder lam) (step one)\n", source);
        for (unsigned i = 0; i < 4; ++i) {
            fprintf(source, "(result-sort \"%c\" \"T\")\n", names[i]);
            fprintf(source, "(result-sort \"%c\" (\"F\" (\"%c\")))\n", names[i+4], names[i]);
        }
        fputs("(result-sort \"seed\" (\"R\" (\"a\") (\"b\") (\"c\") (\"d\")))\n"
              "(telescope \"row\" ", source);
        for (unsigned i = 0; i < 4; ++i) fprintf(source, "(Pi \"T\" (x%u. ", i);
        for (unsigned i = 0; i < 4; ++i)
            fprintf(source, "(Pi (@apply (k. (\"F\" k)) x%u) (lam ", i);
        fprintf(source, "(result (@apply (k. (\"R\" k x1 x2 x3)) x%u))", change == 9 ? 1u : 0u);
        for (unsigned i = 0; i < 8; ++i) fputs("))", source);
        fputs(")\n(rewrite \"Grow\" (at (\"R\" (\"a\") (\"b\") (\"c\") (\"d\")) (\"seed\") ~> (\"row\"", source);
        for (unsigned i = 0; i < 8; ++i)
            fprintf(source, " (\"%c\")", names[i ^ (i + 1 == change)]);
        fputs(")))\n", source);
        assert(!fclose(source));

        TcTerms *terms = tc_terms_new_compact(compact);
        assert(terms);
        TcDeclarations declarations;
        TcSyntaxError error = {0};
        TcProgram *program = tc_read_program(terms, text, bytes, &declarations, &error);
        free(text);
        if (change) {
            assert(!program && strstr(error.message, "incompatible sorts in the contextual template for Grow"));
        } else {
            assert(program);
            ProgramView view = tc_program_view(program);
            assert(view.rules == 1 && view.rule[0].contextual);
            TcTerm row = view.term[view.rule[0].terms + 1];
            const TcConstructor *op = tc_constructor(&view, tc_string(terms, "row", 3));
            assert(op && op->fields == 8 && tc_length(terms, row) == 9);
            TcTerm values[8];
            for (unsigned i = 0; i < 8; ++i) {
                TcTerm label = tc_string(terms, names + i, 1);
                values[i] = tc_expression(terms, &label, 1);
                assert(values[i] && tc_item(terms, row, i+1) == values[i]);
            }
            TcTerm t = tc_string(terms, "T", 1), f = tc_string(terms, "F", 1), r = tc_string(terms, "R", 1);
            TcTerm result = tc_expression(terms, (TcTerm[]){r, values[0], values[1], values[2], values[3]}, 5);
            judgment_prefix(terms, &view, op->type, values, f);
            for (unsigned i = 0; i <= 8; ++i) {
                uint64_t remaining = 32;
                TcTerm actual = 0;
                TcTerm expected = i < 4 ? t : i == 8 ? result :
                    tc_expression(terms, (TcTerm[]){f, values[i-4]}, 2);
                assert(tc_constructor_type_at(terms, op, row, i, &actual, &remaining) == TC_DECIDED_ADMITTED);
                assert(actual == expected);
            }
            tc_program_free(program);
        }
        tc_terms_free(terms);
    }
}

/* In a compiled rule image the same unary integer head binds the
 * variable. In a source table the integer is an ordinary field. */
static void captured_marks(bool compact, bool inline_small, bool compiled) {
    TcTerms *t = tc_terms_new_compact(compact);
    assert(t && (!inline_small || tc_terms_enable_inline_small(t)));
    t->integer_marks = compiled;
    TcBinder *b = tc_binder_new(t);
    assert(b);
    TcTerm tag = tc_integer(t, TC_BINDER_LAMBDA), digit = tc_integer(t, 7);
    TcTerm names[] = {word(t, "x"), tc_binder_term(t, TC_BINDER_NAME, &digit, 1)};
    TcTerm f = word(t, "pair");
    size_t kept = tc_terms_extent(t);
    TcTerm old = 0;
    for (unsigned j = 0; j < 2; ++j) {
        TcTerm x = names[j];
        TcTerm subject = tc_expression(t, (TcTerm[]){tag, x}, 2);
        assert(subject && (!j || subject == old));
        old = subject;
        TcTerm expected = defined(t, &(Definition){.kind=CLOSE, .row=&x, .count=1}, subject, 0);
        TcTerm answer = subject;
        assert(tc_binder_capture_prefixes(t, &x, 1, NULL, &answer));
        assert(tc_binder_instantiate(b, answer, &x, 1) == subject);
        assert(expected && answer == expected);
        assert(tc_binder_capture(t, &x, 1, subject) == bind(t, expected));
        uint64_t need = compiled ? 2 : 3;
        for (uint64_t left = 0; left <= need + 1; ++left) {
            uint64_t budget = left;
            TcTerm got = tc_binder_abstract_within(t, x, subject, &budget);
            if (left < need) assert(!got && !budget);
            else assert(got == bind(t, expected) && budget == left - need);
        }
        /* The shared child appears at two depths under mixed marks. */
        TcTerm under = bind(t, subject);
        TcTerm shared = tc_expression(t, (TcTerm[]){f, subject, under}, 3);
        TcTerm nested = tc_expression(t, (TcTerm[]){tag, index_at(t, compiled ? 2 : 1)}, 2);
        TcTerm original = tc_expression(t, (TcTerm[]){tag, index_at(t, compiled ? 1 : 0)}, 2);
        answer = shared;
        assert(tc_binder_capture_prefixes(t, &x, 1, NULL, &answer));
        assert(answer == tc_expression(t, (TcTerm[]){f, original, bind(t, nested)}, 3));
        assert(tc_binder_instantiate(b, answer, &x, 1) == shared);
        if (!j) assert(tc_terms_collect(t, kept, NULL, 0));
    }
    TcTerm zero = tc_integer(t, 0);
    TcTerm loose = tc_expression(t, (TcTerm[]){tc_integer(t, TC_BINDER_INDEX), zero}, 2);
    TcTerm result = loose;
    bool ok = tc_binder_capture_prefixes(t, names, 2, NULL, &result);
    assert(ok == !compiled && (!ok || result == loose));
    TcTerm build = tc_integer(t, TC_BINDER_BUILD_FRESH);
    result = tc_expression(t, (TcTerm[]){build, names[0]}, 2);
    assert(result && tc_binder_capture_prefixes(t, names, 2, NULL, &result) == !compiled);
    TcTerm private[] = {tc_binding(t, TC_BINDER_BUILD_FRESH), tc_binding(t, -100)};
    for (unsigned j = 0; j < 2; ++j) {
        result = tc_expression(t, (TcTerm[]){private[j], names[0]}, 2);
        assert(result && !tc_binder_capture_prefixes(t, names, 2, NULL, &result));
    }
    tc_binder_free(b);
    tc_terms_free(t);
}

static TcTerm capture_chain(TcTerms *t, TcOpenScope scope, TcTerm result) {
    TcTerm pi = word(t, "Pi");
    for (size_t i = scope.count; result && i; --i) {
        TcSortEntry field = scope.name[i-1];
        TcTerm body = closed_over(t, &field.name, 1, result);
        result = body ? tc_expression(t, (TcTerm[]){pi, field.sort, body}, 3) : 0;
    }
    return result;
}

/* Reusing one syntax node at several cutoffs must still respect
 * which names have entered scope. A name to the right of a cutoff
 * remains free there. */
static void captured_prefixes(bool compact, bool inline_small, bool overlay) {
    enum { N = 67 };
    TcTerms *base = tc_terms_new_compact(compact);
    assert(base && (!inline_small || tc_terms_enable_inline_small(base)));
    TcTerm head = word(base, "field"), pi = word(base, "Pi"), names[N], domains[N];
    for (uint32_t i = 0; i < N; ++i) {
        TcTerm number = tc_integer(base, i);
        names[i] = tc_binding_form(base, TC_BINDER_NAME, &number, 1);
    }
    names[1] = word(base, "second");
    names[65] = word(base, "outer");
    TcTerm portion = tc_expression(base, (TcTerm[]){head, names[0], names[65]}, 3);
    TcTerm nested = bind(base, tc_expression(base, (TcTerm[]){head, portion, index_at(base, 0)}, 3));
    TcTerm subject = tc_expression(base, (TcTerm[]){names[1], portion, nested}, 3);
    size_t kept = tc_terms_extent(base);
    TcTerms *t = overlay ? tc_terms_new_overlay(base) : base;
    assert(t && subject);
    for (unsigned pass = 0; pass < 2; ++pass) {
        TcSortEntry fields[N];
        for (uint32_t i = 0; i < N; ++i) {
            domains[i] = i ? subject : head;
            fields[i] = (TcSortEntry){names[i], domains[i]};
        }
        TcTerm result = subject;
        assert(tc_binder_capture_prefixes(t, names, N, domains, &result));
        assert(result == defined(t, &(Definition){.kind=CLOSE, .row=names, .count=N}, subject, 0));
        assert(tc_binder_capture(t, names, N, subject) == closed_over(t, names, N, subject));
        assert(opened(t, result, names, N) == subject);
        TcTerm telescope = result;
        for (uint32_t i = N; i; --i) {
            TcTerm expected = defined(t, &(Definition){.kind=CLOSE, .row=names, .count=i-1},
                                      fields[i-1].sort, 0);
            assert(expected && domains[i-1] == expected);
            telescope = tc_expression(t, (TcTerm[]){pi, expected, bind(t, telescope)}, 3);
        }
        assert(tc_close_telescope(t, (TcOpenScope){fields,N}, subject) == telescope);
        /* Only the last binder has no generated Pi below it. Use a
         * real occurrence of its name in the body in both cases. */
        for (uint32_t j = 7; j <= 8; ++j) {
            TcOpenScope scope = {fields, 9};
            fields[j].name = pi;
            TcTerm expected = capture_chain(t, scope, pi);
            assert(expected && tc_close_telescope(t, scope, pi) == expected);
            fields[j].name = names[j];
        }
        /* The generated Pi head and shadowing can each be observed. */
        for (uint32_t j = 0; j < 3; ++j) {
            fields[0].name = j == 0 ? pi : j == 1 ? names[2] : names[0];
            TcOpenScope scope = {fields, 9};
            TcTerm expected = capture_chain(t, scope, subject);
            assert(expected && tc_close_telescope(t, scope, subject) == expected);
        }
        TcTerm saved = names[N-1];
        names[N-1] = names[0];
        result = subject;
        assert(!tc_binder_capture_prefixes(t, names, N, NULL, &result));
        assert(!tc_binder_capture(t, names, N, subject));
        names[N-1] = saved;
        TcTerm bad[] = {index_at(t, 0), tc_unknown(t, 0), tc_local(t, 0), UINT32_MAX, 0};
        for (unsigned j = 0; j < sizeof bad / sizeof *bad; ++j) {
            domains[0] = head;
            domains[1] = result = bad[j];
            assert(!tc_binder_capture_prefixes(t, names, 2, domains, NULL));
            assert(!tc_binder_capture_prefixes(t, names, 2, NULL, &result));
        }
        result = subject;
        assert(tc_binder_capture_prefixes(t, NULL, 0, NULL, &result) && result == subject);
        if (!pass) {
            if (overlay) tc_terms_overlay_reset(t);
            else assert(tc_terms_collect(t, kept, NULL, 0));
            saved = names[0];
            names[0] = names[1];
            names[1] = saved;
        }
    }
    if (!overlay) {
        TcTerm stale = tc_integer(t, 300001), live = tc_integer(t, 300002);
        assert(tc_terms_collect(t, kept, &live, 1));
        assert(stale < tc_total_nodes(t) && tc_node_ro(t, stale)->kind == TC_RECYCLED_NODE);
        domains[0] = stale;
        domains[1] = subject;
        TcTerm result = subject;
        assert(!tc_binder_capture_prefixes(t, names, 2, domains, &result));
        assert(tc_node_ro(t, stale)->kind == TC_RECYCLED_NODE);
    }
    if (overlay) tc_terms_free(t);
    tc_terms_free(base);
}

static TcTerm row_value(const void *view, uint32_t position) {
    const TcTerm *values = view;
    return values[position];
}

/* Each key must be verified before trusting its nominal position.
 * A later duplicate can itself sit at the expected offset. */
static void ordered_scope_images(bool compact) {
    enum { N = 257 };
    TcTerms *terms = tc_terms_new_compact(compact);
    assert(terms && tc_terms_enable_inline_small(terms));
    TcBinder *binder = tc_binder_new(terms);
    assert(binder);
    TcTerm label = word(terms, "row"), bound = index_at(terms, 0), out;
    TcTerm raw[N+1], filled[N+1], args[N];
    TcBinderImage images[N];
    raw[0] = filled[0] = label;
    for (uint32_t j = 0; j < N; ++j) {
        raw[j+1] = index_at(terms, j + 1);
        args[N - 1 - j] = j == 32 ? bound : tc_integer(terms, 1000 + j);
        filled[j+1] = j == 32 ? index_at(terms, 1) : args[N - 1 - j];
    }
    TcTerm body = bind(terms, tc_expression(terms, raw, N+1));
    TcTerm expected = bind(terms, tc_expression(terms, filled, N+1));
    assert(expected && body);
    for (unsigned reverse = 0; reverse < 2; ++reverse) {
        for (uint32_t j = 0; j < N; ++j) {
            uint32_t index = reverse ? N - 1 - j : j;
            images[j] = (TcBinderImage){index, args[N - 1 - index]};
        }
        assert(tc_binder_substitute_scope(binder, body, images, N, &out) == TC_DECIDED_ADMITTED);
        assert(out == expected);
        uint32_t missing = images[3].index;
        images[3] = (TcBinderImage){images[N-4].index, bound};
        images[4] = (TcBinderImage){UINT32_MAX, label};
        TcTerm fields[] = {label, index_at(terms, images[1].index + 1),
                           index_at(terms, images[N-4].index + 1), index_at(terms, images[N-1].index + 1),
                           index_at(terms, images[0].index + 1)};
        TcTerm sample = bind(terms, tc_expression(terms, fields, 5));
        TcTerm first = defined(terms, &(Definition){.kind=IMAGES, .image=images, .count=N}, sample, 0);
        assert(first && tc_binder_substitute_scope(binder, sample, images, N, &out) == TC_DECIDED_ADMITTED);
        assert(out == first);
        assert(tc_binder_substitute_scope(binder, index_at(terms, UINT32_MAX), images, N,
                                          &out) == TC_DECIDED_ADMITTED && out == label);
        assert(tc_binder_substitute_scope(binder, index_at(terms, missing), images, N,
                                          &out) == TC_DECIDED_DECLINED && !out);
        assert(tc_binder_substitute_scope(binder, body, images, N, &out) == TC_DECIDED_DECLINED && !out);
    }
    assert(tc_binder_substitute_projection(binder, body, N, row_value, args, &out) == TC_DECIDED_ADMITTED);
    assert(out == expected);
    args[0] = 0;
    assert(tc_binder_substitute_projection(binder, bound, N, row_value, args, &out) == TC_DECIDED_ADMITTED);
    assert(out == args[N-1]);
    assert(tc_binder_substitute_projection(binder, body, N, row_value, args, &out) ==
           TC_DECIDED_NO_MEMORY && !out);
    args[0] = UINT32_MAX;
    assert(tc_binder_substitute_projection(binder, body, N, row_value, args, &out) ==
           TC_DECIDED_NO_MEMORY && !out);
    assert(tc_binder_substitute_projection(binder, bound, 0, NULL, NULL, &out) == TC_DECIDED_DECLINED && !out);
    assert(tc_binder_substitute_projection(binder, bind(terms, bound), 0, NULL, NULL, &out) ==
           TC_DECIDED_ADMITTED && out == bind(terms, bound));
    /* One operation removes a prefix. A complete scope has no outer
     * variable left to which an out-of-range index could refer. */
    TcTerm high = index_at(terms, UINT32_MAX);
    RequestedArgument probe = {terms, 0, bound};
    assert(tc_binder_readback_projection(binder, high, UINT32_MAX, requested_argument, &probe) == bound);
    assert(tc_binder_substitute_projection(binder, high, UINT32_MAX, requested_argument, &probe, &out) ==
           TC_DECIDED_DECLINED && !out);
    assert(tc_binder_substitute_projection(binder, bind(terms, high), UINT32_MAX, requested_argument,
                                           &probe, &out) == TC_DECIDED_ADMITTED);
    assert(out == bind(terms, index_at(terms, 1)));

    /* Reuse both the requested argument's number and its old answer.
     * The latter now belongs to an integer. */
    TcTerm pair = tc_expression(terms, (TcTerm[]){label, bound}, 2);
    size_t kept = tc_terms_extent(terms);
    args[0] = tc_integer(terms, 65017);
    assert(tc_binder_substitute_projection(binder, pair, 1, row_value, args, &out) == TC_DECIDED_ADMITTED);
    assert(out == tc_expression(terms, (TcTerm[]){label, args[0]}, 2));
    TcTerm stale = out;
    assert(tc_terms_collect(terms, kept, NULL, 0));
    assert(tc_integer(terms, 65018) == args[0] && tc_integer(terms, 65019) == stale);
    assert(tc_binder_substitute_projection(binder, pair, 1, row_value, args, &out) == TC_DECIDED_ADMITTED);
    assert(out != stale && out == tc_expression(terms, (TcTerm[]){label, args[0]}, 2));
    tc_binder_free(binder);
    tc_terms_free(terms);
}

/* The empty signature offers an index, a lambda and an application
 * at each new rank. The bank retains that syntax across calls with
 * different names, a shorter scope and repeated names. */
static void ordered_scope_generation(bool compact) {
    TcTerms *terms = tc_terms_new_compact(compact);
    assert(terms);
    ProgramView program = {0};
    TcTermSupply *bank = NULL;
    TcTerm a = tc_private_name(terms), b = tc_private_name(terms), c = tc_private_name(terms);
    assert(a && b && c && a != b && b != c && c != a);
    TcSortEntry names[] = {{a,0}, {b,0}, {c,0}};
    TcOpenScope scope = {names, 3};
    uint64_t remaining = UINT64_MAX;
    for (unsigned pass = 0; pass < 4; ++pass) {
        if (pass == 1) { names[0].name = c; names[2].name = a; }
        if (pass == 2) names[0].name = a;
        if (pass == 3) scope.count = 1;
        for (size_t j = 0; j < 5; ++j) {
            TcTerm got = UINT32_MAX;
            TcDecision status = tc_term_in_scope(terms, &program, &bank, 3*j, 0,
                                                 false, false, scope, &got, &remaining);
            if (j < scope.count) {
                assert(status == TC_DECIDED_ADMITTED && got == names[scope.count - 1 - j].name);
            } else assert(status == TC_DECIDED_DECLINED && !got);
        }
        TcTerm *prefix = NULL;
        assert(tc_term_prefix(terms, &program, &bank, scope, 0, 0, 15, &prefix, &remaining) ==
               TC_DECIDED_ADMITTED);
        size_t distinct = pass < 2 ? 3 : pass == 2 ? 2 : 1;
        for (size_t j = 0; j < distinct; ++j) assert(prefix[j] == names[j].name);
        for (size_t j = 0; j <= scope.count; ++j)
            assert(prefix[distinct + 3*j] == (j == scope.count ? 0 : names[scope.count - 1 - j].name));
        assert(prefix[distinct + 1] == bind(terms, index_at(terms, 0)));
        free(prefix);
        /* Once the bank is warm, each generated rank costs one unit,
         * including an absent name. No partial prefix escapes. */
        for (uint64_t left = 0; left <= 15 - distinct; ++left) {
            uint64_t fuel = left;
            TcDecision status = tc_term_prefix(terms, &program, &bank, scope, 0, 0, 15, &prefix, &fuel);
            assert(!fuel);
            if (left < 15 - distinct) assert(status == TC_DECIDED_INTERRUPTED && !prefix);
            else { assert(status == TC_DECIDED_ADMITTED && prefix); free(prefix); }
        }
    }
    tc_term_supply_free(bank);
    tc_terms_free(terms);
}

static void test_binder_places_agree_controls(void) {
    TcTerms *t = tc_terms_new();
    TcBinder *b = tc_binder_new(t);
    assert(t && b);
    TcTerm f = word(t, "f"), g = word(t, "g"), a = word(t, "a"), c = word(t, "c");
    TcTerm v0 = index_at(t, 0), v1 = index_at(t, 1), v2 = index_at(t, 2), v3 = index_at(t, 3);
    TcTerm pair01 = tc_expression(t, (TcTerm[]){f, v0, v1}, 3);
    TcTerm lam_body = bind(t, tc_expression(t, (TcTerm[]){f, v0, v1}, 3));
    TcTerm args1[] = {a};
    TcTerm args2[] = {a, c};
    /* Positive: lifted variable reference matches explicit shifted variable. */
    TcBinderPlace p1 = {v0, NULL, 0, 0, 2};
    TcBinderPlace p2 = {v2, NULL, 0, 0, 0};
    assert(tc_binder_places_agree(b, p1, p2));
    assert(tc_binder_materialize_place(b, p1) == v2);
    /* Positive: cut=1 protects Var 0 while substituting Var 1 -> a and lifting Var 2 -> Var 3. */
    TcBinderPlace p_cut = {pair01, args1, 1, 1, 2};
    TcTerm mat_cut = tc_binder_materialize_place(b, p_cut);
    assert(mat_cut == tc_expression(t, (TcTerm[]){f, v0, a}, 3));
    assert(tc_binder_places_agree(b, p_cut, (TcBinderPlace){mat_cut, NULL, 0, 0, 0}));
    /* Negative separating pair: cut=0 vs cut=1 on (f Var0 Var1) with args=[a] MUST disagree! */
    assert(!tc_binder_places_agree(b, (TcBinderPlace){pair01, args1, 1, 0, 0}, p_cut));
    /* Positive: peeling a binder inside a lifted substitution matches materialized body. */
    TcBinderPlace p_lam = {lam_body, args2, 2, 0, 1};
    TcTerm mat_lam = tc_binder_materialize_place(b, p_lam);
    assert(tc_binder_places_agree(b, p_lam, (TcBinderPlace){mat_lam, NULL, 0, 0, 0}));
    /* Negative: different outer lift on open body MUST disagree! */
    assert(!tc_binder_places_agree(b, (TcBinderPlace){v1, args1, 1, 0, 1},
                                      (TcBinderPlace){v1, args1, 1, 0, 2}));
    /* Negative: different head symbol MUST disagree! */
    assert(!tc_binder_places_agree(b, (TcBinderPlace){tc_expression(t, (TcTerm[]){f, v0, a}, 3), args1, 1, 0, 0},
                                      (TcBinderPlace){tc_expression(t, (TcTerm[]){g, a, a}, 3), NULL, 0, 0, 0}));
    /* Randomized soundness sweep: whenever places_agree returns true, materialized terms MUST be identical! */
    TcTerm pool[16];
    pool[0] = a; pool[1] = c; pool[2] = v0; pool[3] = v1; pool[4] = v2; pool[5] = v3;
    pool[6] = pair01; pool[7] = lam_body;
    pool[8] = tc_expression(t, (TcTerm[]){f, v1, v2}, 3);
    pool[9] = tc_expression(t, (TcTerm[]){f, v0, v2}, 3);
    pool[10] = bind(t, tc_expression(t, (TcTerm[]){f, v1, v2}, 3));
    pool[11] = tc_expression(t, (TcTerm[]){g, a, v0}, 3);
    pool[12] = tc_expression(t, (TcTerm[]){f, a, c}, 3);
    pool[13] = bind(t, v0);
    pool[14] = bind(t, v1);
    pool[15] = tc_expression(t, (TcTerm[]){f, pool[10], v0}, 3);
    uint64_t rng = UINT64_C(0x9e3779b97f4a7c15);
    unsigned true_hits = 0, false_hits = 0;
    for (unsigned step = 0; step < 2000; ++step) {
        rng = rng * UINT64_C(6364136223846793005) + 1u;
        TcTerm b1 = pool[(rng >> 32) & 15u], b2 = pool[(rng >> 36) & 15u];
        uint32_t c1 = (uint32_t)((rng >> 40) % 3u), c2 = (uint32_t)((rng >> 42) % 3u);
        uint32_t cut1 = (uint32_t)((rng >> 44) % 3u), cut2 = (uint32_t)((rng >> 46) % 3u);
        uint32_t l1 = (uint32_t)((rng >> 48) % 3u), l2 = (uint32_t)((rng >> 50) % 3u);
        TcTerm r1[2] = {pool[(rng >> 52) & 7u], pool[(rng >> 55) & 7u]};
        TcTerm r2[2] = {pool[(rng >> 58) & 7u], pool[(rng >> 28) & 7u]};
        TcBinderPlace pa = {b1, c1 ? r1 : NULL, c1, cut1, l1};
        TcBinderPlace pb = (step & 1u)
            ? (TcBinderPlace){tc_binder_materialize_place(b, pa), NULL, 0, 0, 0}
            : (TcBinderPlace){b2, c2 ? r2 : NULL, c2, cut2, l2};
        TcTerm ma = tc_binder_materialize_place(b, pa);
        TcTerm mb = tc_binder_materialize_place(b, pb);
        bool eq = tc_binder_places_agree(b, pa, pb);
        if (eq) {
            assert(ma && mb && ma == mb);
            ++true_hits;
        } else {
            ++false_hits;
        }
        if (step & 1u) assert(eq); /* every small place agrees with its own materialization */
    }
    assert(true_hits > 1000 && false_hits > 500);
    /* Shared exponential DAG (> 2^18 tree nodes, 20 distinct DAG nodes):
     * DAG memo must confirm agreement under substitution in O(DAG size),
     * and reject a single-leaf mismatch at the bottom of the DAG. */
    TcTerm dag_open = doubled(t, 18, index_at(t, 6), index_at(t, 7));
    TcTerm dag_closed_ok = doubled(t, 18, a, c);
    TcTerm dag_closed_bad = doubled(t, 18, a, a);
    TcTerm dag_args[2] = {c, a};
    assert(tc_binder_materialize_place(b, (TcBinderPlace){dag_open, dag_args, 2, 0, 0}) == dag_closed_ok);
    assert(tc_binder_places_agree(b, (TcBinderPlace){dag_open, dag_args, 2, 0, 0},
                                     (TcBinderPlace){dag_closed_ok, NULL, 0, 0, 0}));
    assert(tc_binder_places_agree_live(b, (TcBinderPlace){dag_open, dag_args, 2, 0, 0},
                                          (TcBinderPlace){dag_closed_ok, NULL, 0, 0, 0}));
    assert(!tc_binder_places_agree(b, (TcBinderPlace){dag_open, dag_args, 2, 0, 0},
                                      (TcBinderPlace){dag_closed_bad, NULL, 0, 0, 0}));
    assert(!tc_binder_places_agree_live(b, (TcBinderPlace){dag_open, dag_args, 2, 0, 0},
                                           (TcBinderPlace){dag_closed_bad, NULL, 0, 0, 0}));
    /* Deep distinct-node spine (> 64 nodes, <= 256 nodes) must agree without
     * falling back to materialization. */
    {
        TcTerm spine_open = index_at(t, 0);
        TcTerm spine_closed = a;
        for (int i = 1; i <= 90; ++i) {
            TcTerm k = tc_integer(t, i);
            spine_open = tc_expression(t, (TcTerm[]){f, spine_open, k}, 3);
            spine_closed = tc_expression(t, (TcTerm[]){f, spine_closed, k}, 3);
        }
        TcTerm one_arg[1] = {a};
        assert(tc_binder_places_agree(b, (TcBinderPlace){spine_open, one_arg, 1, 0, 0},
                                         (TcBinderPlace){spine_closed, NULL, 0, 0, 0}));
        assert(tc_binder_places_agree_live(b, (TcBinderPlace){spine_open, one_arg, 1, 0, 0},
                                              (TcBinderPlace){spine_closed, NULL, 0, 0, 0}));
        TcTerm wrong_arg[1] = {c};
        assert(!tc_binder_places_agree_live(b, (TcBinderPlace){spine_open, wrong_arg, 1, 0, 0},
                                               (TcBinderPlace){spine_closed, NULL, 0, 0, 0}));
    }
    /* Unused invalid/recycled argument must still be rejected by the public API
     * even when body is closed. */
    TcTerm bad_args[2] = {0, a};
    assert(!tc_binder_places_agree(b, (TcBinderPlace){a, bad_args, 2, 0, 0},
                                      (TcBinderPlace){a, NULL, 0, 0, 0}));
    assert(!tc_binder_places_agree(b, (TcBinderPlace){a, bad_args, 2, 0, 0},
                                      (TcBinderPlace){a, bad_args, 2, 0, 0}));
    assert(tc_binder_materialize_place(b, (TcBinderPlace){a, bad_args, 2, 0, 0}) == 0);
    tc_binder_free(b);
    tc_terms_free(t);
}

/* Controls for locally-nameless TC_BINDER_NAME capture pruning (S3),
 * origin_bloom shift-origin invalidation across rollover/collection (S2),
 * and left-first places_agree_live with TC_BINDER_NAME arguments (P1). */
static void test_locally_nameless_binder_controls(void) {
    TcTerms *t = tc_terms_new();
    assert(t && tc_terms_enable_inline_small(t));
    TcBinder *b = tc_binder_new(t);
    assert(b);
    TcTerm f = word(t, "f"), g = word(t, "g"), a = word(t, "a"), c = word(t, "c");
    TcTerm v0 = index_at(t, 0), v1 = index_at(t, 1);
    TcTerm k1 = tc_integer(t, 1), k2 = tc_integer(t, 2);
    TcTerm n1 = tc_binding_form(t, TC_BINDER_NAME, &k1, 1);
    TcTerm n2 = tc_binding_form(t, TC_BINDER_NAME, &k2, 1);
    assert(n1 && n2 && n1 != n2);

    /* 1. places_agree_live with TC_BINDER_NAME arguments (positive + separating negatives). */
    TcTerm pair01 = tc_expression(t, (TcTerm[]){f, v0, v1}, 3);
    TcTerm args_n[2] = {n1, n2};
    TcTerm mat_n = tc_expression(t, (TcTerm[]){f, n2, n1}, 3);
    assert(tc_binder_materialize_place(b, (TcBinderPlace){pair01, args_n, 2, 0, 0}) == mat_n);
    assert(tc_binder_places_agree_live(b, (TcBinderPlace){pair01, args_n, 2, 0, 0},
                                          (TcBinderPlace){mat_n, NULL, 0, 0, 0}));
    /* Distinct binder names, name vs symbol/int/bvar MUST disagree. */
    TcTerm wrong_swap = tc_expression(t, (TcTerm[]){f, n1, n2}, 3);
    TcTerm wrong_int = tc_expression(t, (TcTerm[]){f, k2, n1}, 3);
    TcTerm wrong_sym = tc_expression(t, (TcTerm[]){f, a, n1}, 3);
    assert(!tc_binder_places_agree_live(b, (TcBinderPlace){pair01, args_n, 2, 0, 0},
                                           (TcBinderPlace){wrong_swap, NULL, 0, 0, 0}));
    assert(!tc_binder_places_agree_live(b, (TcBinderPlace){pair01, args_n, 2, 0, 0},
                                           (TcBinderPlace){wrong_int, NULL, 0, 0, 0}));
    assert(!tc_binder_places_agree_live(b, (TcBinderPlace){pair01, args_n, 2, 0, 0},
                                           (TcBinderPlace){wrong_sym, NULL, 0, 0, 0}));

    /* 2. capture_body binding-free subtree pruning (S3): positive + 3 negative controls. */
    TcTerm big_closed = doubled(t, 40, a, c);
    TcTerm mixed = tc_expression(t, (TcTerm[]){f, big_closed, tc_expression(t, (TcTerm[]){g, n1, n2}, 3)}, 3);
    TcTerm cap_names[2] = {n1, n2};
    TcTerm captured = tc_binder_capture(t, cap_names, 2, mixed);
    TcTerm expected = bind(t, bind(t, tc_expression(t, (TcTerm[]){f, big_closed, tc_expression(t, (TcTerm[]){g, v1, v0}, 3)}, 3)));
    assert(captured && captured == expected);
    /* Wide (> 8 names -> ranks map) capture with binding-free subtree. */
    TcTerm many_n[12];
    TcTerm wide_subj = big_closed;
    TcTerm wide_exp = big_closed;
    for (uint32_t i = 0; i < 12; ++i) {
        TcTerm ki = tc_integer(t, (int64_t)(100 + i));
        many_n[i] = tc_binding_form(t, TC_BINDER_NAME, &ki, 1);
        wide_subj = tc_expression(t, (TcTerm[]){f, wide_subj, many_n[i]}, 3);
        wide_exp = tc_expression(t, (TcTerm[]){f, wide_exp, index_at(t, 11u - i)}, 3);
    }
    TcTerm wide_res = wide_subj;
    assert(tc_binder_capture_prefixes(t, many_n, 12, NULL, &wide_res));
    assert(wide_res == wide_exp);
    /* Negative S3 #1: symbol name MUST NOT be skipped inside a ground binding-free expression. */
    TcTerm sym_in_ground = tc_expression(t, (TcTerm[]){f, a, c}, 3);
    assert(tc_binder_capture(t, &a, 1, sym_in_ground) == bind(t, tc_expression(t, (TcTerm[]){f, v0, c}, 3)));
    /* Negative S3 #2: bare TC_BINDING or TC_LOCAL leaf MUST still fail capture (return 0). */
    TcTerm bare_bind = tc_binding(t, TC_BINDER_NAME);
    TcTerm bad_bind_expr = tc_expression(t, (TcTerm[]){f, bare_bind, n1}, 3);
    TcTerm bad_local_expr = tc_expression(t, (TcTerm[]){f, tc_local(t, 0), n1}, 3);
    assert(tc_binder_capture(t, &n1, 1, bad_bind_expr) == 0);
    assert(tc_binder_capture(t, &n1, 1, bad_local_expr) == 0);
    /* Negative S3 #3: bounded abstract_within MUST honor tight fuel even on ground subtrees. */
    uint64_t tight = 2;
    assert(tc_binder_abstract_within(t, n1, mixed, &tight) == 0 && tight == 0);

    /* 3. origin_bloom + previous_shift across normal use, epoch rollover, and collection (S2).
     * Warm up >= 128 edits so lazy binder->tuples and binder->origins allocate and activate. */
    for (int i = 0; i < 130; ++i) {
        TcTerm w = tc_expression(t, (TcTerm[]){f, v0, tc_integer(t, 200 + i)}, 3);
        assert(tc_binder_shift(b, w, 1) == tc_expression(t, (TcTerm[]){f, v1, tc_integer(t, 200 + i)}, 3));
    }
    TcTerm open_expr = tc_expression(t, (TcTerm[]){f, v0, a}, 3);
    TcTerm shifted = tc_binder_shift(b, open_expr, 2);
    assert(shifted == tc_expression(t, (TcTerm[]){f, index_at(t, 2), a}, 3));
    uint32_t amt = 0;
    assert(tc_binder_shift_origin(b, t, shifted, &amt) == open_expr && amt == 2);
    assert(tc_binder_substitute(b, shifted, c) == tc_expression(t, (TcTerm[]){f, v1, a}, 3));
    assert(tc_binder_instantiate(b, shifted, (TcTerm[]){a, c}, 2) == open_expr);
    /* Rollover invalidates bloom & origins cleanly without stale hits. */
    tc_binder_set_epoch_for_rollover(b, UINT32_MAX);
    assert(tc_binder_shift_origin(b, t, shifted, &amt) == 0);
    tc_binder_forget_recycled(b);
    assert(tc_binder_shift_origin(b, t, shifted, &amt) == 0);
    assert(tc_binder_shift(b, open_expr, 2) == shifted);
    assert(tc_binder_shift_origin(b, t, shifted, &amt) == open_expr && amt == 2);

    tc_binder_free(b);
    tc_terms_free(t);
}

static uint64_t thread_cpu_ns(void) {
    struct timespec ts;
    assert(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts) == 0);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

static uint64_t measure_live_let_chain(uint32_t n) {
    TcTerms *t = tc_terms_new();
    TcBinder *b = tc_binder_new(t);
    TcTerm f = tc_symbol(t, "f", 1);
    TcTerm base = tc_symbol(t, "base", 4);
    TcTerm v0 = index_at(t, 0);
    TcTerm *vals = malloc((size_t)n * sizeof(*vals));
    assert(vals != NULL);

    /* Preserve strict zero-argument contract on tc_binder_instantiate, while
     * tc_binder_instantiate_live stays O(1) on closed/shallow bodies. */
    assert(tc_binder_instantiate(b, base, (TcTerm[]){f, 0}, 2) == 0);
    assert(tc_binder_instantiate_live(b, base, (TcTerm[]){f, base}, 2) == base);

    /* Simulate a chain of n consecutive let-bindings where alternating entries
     * are closed or depend only on the immediately preceding binding (#0). */
    vals[0] = base;
    TcTerm expected = base;
    uint64_t t0 = thread_cpu_ns();
    for (uint32_t i = 1; i < n; ++i) {
        TcTerm k = tc_integer(t, (int64_t)i);
        TcTerm rhs = (i & 1u) ? tc_expression(t, (TcTerm[]){f, v0, k}, 3)
                              : tc_expression(t, (TcTerm[]){f, base, k}, 3);
        vals[i] = tc_binder_instantiate_live(b, rhs, vals, i);
        TcTerm want = (i & 1u) ? tc_expression(t, (TcTerm[]){f, expected, k}, 3)
                               : rhs;
        assert(vals[i] == want);
        expected = want;
    }
    TcTerm final_body = tc_expression(t, (TcTerm[]){f, v0, base}, 3);
    TcTerm out = tc_binder_instantiate_live(b, final_body, vals, n);
    uint64_t dt = thread_cpu_ns() - t0;
    assert(out == tc_expression(t, (TcTerm[]){f, expected, base}, 3));

    free(vals);
    tc_binder_free(b);
    tc_terms_free(t);
    return dt;
}

static void test_instantiate_live_linear_growth(void) {
    /* Warm up once, then compare 16,384 against 65,536 lets (4x length).
     * Quadratic O(N^2) scanning would take ~16x; linear O(N) stays well under 8x. */
    (void)measure_live_let_chain(1024);
    uint64_t t16 = measure_live_let_chain(16384);
    uint64_t t64 = measure_live_let_chain(65536);
    assert(t64 <= t16 * 8u + UINT64_C(50000000));
}

int main(void) {
    test_binder_places_agree_controls();
    test_locally_nameless_binder_controls();
    test_instantiate_live_linear_growth();
    for (unsigned i = 0; i < 8; ++i) captured_prefixes(i & 1, i & 2, i & 4);
    for (unsigned i = 0; i < 8; ++i) captured_marks(i & 1, i & 2, i & 4);
    ordered_scope_images(false);
    ordered_scope_images(true);
    ordered_scope_generation(false);
    ordered_scope_generation(true);
    pending_telescope();
    template_fields(false);
    template_fields(true);
    transferred_field_scope(false);
    transferred_field_scope(true);
    mixed_binder_reading();
    for (unsigned i = 0; i < 8; ++i) wide_field_projection(i & 1, i & 2, i & 4);
    for (unsigned j = 0; j < 5; ++j) {
        telescope_prefix(false, j);
        telescope_prefix(true, j);
    }
    for (unsigned i = 0; i < 8; ++i) partial_child(i & 1, i & 2, i & 4);
    for (unsigned i = 0; i < 4; ++i) triple_marks(i & 1, i & 2);
    for (unsigned i = 0; i < 8; ++i) visible_prefix_controls(i & 1, i & 2, i & 4);
    wide_prefix_control();
    proof_openings();
    dependent_scope();
    for (unsigned mode = 0; mode < 4; ++mode) {
        partial_support(mode & 1, mode & 2, 32, TC_INFO_KNOWN);
        partial_support(mode & 1, mode & 2, 160, TC_INFO_KNOWN);
        partial_support(mode & 1, mode & 2, 32, TC_INFO_EDIT_RIGID);
        partial_support(mode & 1, mode & 2, 160, TC_INFO_EDIT_RIGID);
    }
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
    for (unsigned i = 0; i < 4; ++i) test_overlay_marks(i & 1, i & 2);
    test_overlay_snapshot_changes_and_id_collision();
    delayed_scope_controls(false, false);
    delayed_scope_controls(false, true);
    delayed_scope_controls(true, false);
    delayed_scope_controls(true, true);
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
