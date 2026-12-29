#include "grammar_scan.h"
#include "utf8.h"
#include "../mam/cetta_mam_place.h"

#include <assert.h>

/* A word reader has one input position and two fresh results. Its
 * intermediate code list can be consumed locally by atom_codes/2 or
 * string_codes/2. Keep the span as a position in the input until we
 * know whether the consumer needs the list itself. */
enum { MAX_SLOTS = 32, MAX_RULE_DEPTH = 4, MAX_RENAMES = 8 };
enum Value { FREE, INPUT, REST, CODES, NAME, STRING, RENAMED, LETTER };

typedef struct {
    SymbolId from, to;
} Rename;

struct PlGrammarWord {
    PlGrammarIndex before, letters, after;
    uint8_t source, route[MAX_SLOTS];
    bool nested;
    unsigned left, right;
    bool nonempty;
    bool exclude[RSDFA_V1_ASCII_CARDINALITY];
    unsigned output, count;
    Rename names[MAX_RENAMES];
};

typedef struct {
    Pl *p;
    PlGrammarRead *read;
    void *context;
    const Pred *before, *after;
    PlGrammarWord word;
    const Atom *stops;
    bool scanned, converted;
} Plan;

/* A descriptor can be introduced only once in a scope. Constants used
 * as first-character guards carry their ASCII value above LETTER. */
typedef struct {
    unsigned slots[MAX_SLOTS];
} Scope;

static unsigned *slot(Scope *s, const Term *t) {
    return pl_tag(t) == VARIABLE && pl_variable_id(t) < MAX_SLOTS
               ? &s->slots[pl_variable_id(t)] : NULL;
}

static bool bind(Scope *s, const Term *t, unsigned value) {
    unsigned *place = slot(s, t);
    if (!place || *place || !value)
        return false;
    *place = value;
    return true;
}

static bool holds(Scope *s, const Term *t, unsigned value) {
    unsigned *place = slot(s, t);
    return place && *place == value;
}

static Term *opposite(Scope *s, const Code *eq, unsigned value) {
    Term *a = raw_arg(eq->term, 0), *b = raw_arg(eq->term, 1);
    return holds(s, a, value) ? b : holds(s, b, value) ? a : NULL;
}

static const PlSignature *operation(Plan *plan, const Code *code) {
    if (code->op != CALL)
        return NULL;
    if (code->supply.kind == PL_SUPPLY_STANDARD)
        return code->signature;
    if (!pl_names_procedure(code) || !code->declaration->builtin)
        return NULL;
    const Pred *source = plan->read(plan->context, code, true);
    return source ? source->builtin : NULL;
}

/* The first clause of the callee can commit to the native prefix
 * operation. Its other clauses remain essential for every call that
 * the operation declines. Require a direct forwarding of all arguments. */
static bool prefix_primitive(Plan *plan, const Code *call) {
    const PlSignature *sig = operation(plan, call);
    if (sig)
        return sig->holds == pl_code_prefix;
    const Pred *reader = plan->read(plan->context, call, false);
    if (!reader || reader->dynamic || reader->arity != 4 || !reader->all.first)
        return false;
    const Clause *c = reader->all.first->clause;
    if (!pl_present(plan->p, c) || c->neck || c->code->op != BOTH ||
        c->code->right->op != CUT)
        return false;
    const Code *first = c->code->left;
    sig = operation(plan, first);
    if (!sig || sig->holds != pl_code_prefix)
        return false;
    Term *goal = pl_plain_goal(first);
    Scope local = {0};
    for (unsigned j = 0; j < 4; ++j)
        if (!bind(&local, raw_arg(c->head, j), j + 1) ||
            !holds(&local, raw_arg(goal, j), j + 1))
            return false;
    return true;
}

static bool prefix(Plan *plan, Scope *s, const Code *code) {
    Term *goal = pl_plain_goal(code);
    Term *set = raw_arg(goal, 0);
    if (plan->scanned || pl_tag(set) != PL_TEXT_STRING ||
        !holds(s, raw_arg(goal, 2), INPUT) || !bind(s, raw_arg(goal, 1), CODES) ||
        !bind(s, raw_arg(goal, 3), REST) || !prefix_primitive(plan, code))
        return false;
    plan->stops = pl_leaf_atom(set);
    plan->scanned = true;
    return true;
}

static bool text_call(Plan *plan, Scope *s, const Code *code) {
    const PlSignature *sig = operation(plan, code);
    if (!sig || sig->holds != pl_text_items ||
        (sig->variant != PL_CODES && sig->variant != (PL_STRINGS | PL_CODES)))
        return false;
    Term *goal = pl_plain_goal(code);
    Term *text = raw_arg(goal, 0), *codes = raw_arg(goal, 1);
    bool string = !!(sig->variant & PL_STRINGS);
    if (string && pl_tag(text) == PL_TEXT_STRING && pl_is_cell(plan->p, codes) &&
        pl_is_nil(plan->p, raw_arg(codes, 1))) {
        Atom *constant = pl_leaf_atom(text);
        if (atom_string_len(constant) != 1)
            return false;
        unsigned char c = (unsigned char)constant->ground.sval[0];
        return c < RSDFA_V1_ASCII_CARDINALITY && bind(s, raw_arg(codes, 0), LETTER + c);
    }
    if (!holds(s, codes, CODES) || plan->converted || !bind(s, text, string ? STRING : NAME))
        return false;
    plan->converted = true;
    return true;
}

/* A test on the first code can leave its matching branch to ordinary
 * search. No action in that branch is executed speculatively. */
static bool exclude_first(Plan *plan, Scope *s, const Code *test) {
    Term *pattern = opposite(s, test, CODES);
    if (!pattern || !pl_is_cell(plan->p, pattern) || plan->converted ||
        !holds(s, raw_arg(pattern, 1), FREE))
        return false;
    Term *x = raw_arg(pattern, 0);
    unsigned char code;
    if (pl_tag(x) == INTEGER && (uint64_t)pl_i64(x) < RSDFA_V1_ASCII_CARDINALITY)
        code = (unsigned char)pl_i64(x);
    else {
        unsigned *v = slot(s, x);
        if (!v || *v < LETTER || *v >= LETTER + RSDFA_V1_ASCII_CARDINALITY)
            return false;
        code = (unsigned char)(*v - LETTER);
    }
    plan->word.exclude[code] = true;
    return true;
}

/* A finite ordered case split on a freshly created atom. Every arm
 * supplies the same output position and the last passes the atom on.
 * Duplicated keys keep the first arm. */
static bool rename_atom(Plan *plan, Scope *s, const Code *branch) {
    if (plan->word.count)
        return false;
    unsigned *result = NULL;
    while (branch->op == EITHER && branch->left->op == IF) {
        const Code *test = branch->left->left, *answer = branch->left->right;
        if (test->op != UNIFY || answer->op != UNIFY || plan->word.count == MAX_RENAMES)
            return false;
        Term *key = opposite(s, test, NAME);
        Term *lhs = raw_arg(answer->term, 0), *value = raw_arg(answer->term, 1);
        unsigned *out = slot(s, lhs);
        if (!key || !is_atom(key) || !is_atom(value) || !out || *out ||
            (result && result != out))
            return false;
        result = out;
        plan->word.names[plan->word.count++] = (Rename){
            pl_name_symbol(plan->p, pl_name(key)), pl_name_symbol(plan->p, pl_name(value))};
        branch = branch->right;
    }
    Term *last = branch->op == UNIFY ? opposite(s, branch, NAME) : NULL;
    if (!last || !result || slot(s, last) != result)
        return false;
    *result = RENAMED;
    return true;
}

static bool body(Plan *, Scope *, const Code *, unsigned);

/* A helper has its own private slots. Its result and the exact
 * remaining position are the only two values that may escape. */
static unsigned reader(Plan *plan, const Pred *pred, unsigned depth) {
    if (!depth || !pred || pred->dynamic || pred->arity != 3 || pred->all.count != 1)
        return FREE;
    const Clause *c = pred->all.first->clause;
    if (!pl_present(plan->p, c) || c->neck || c->slots > MAX_SLOTS)
        return FREE;
    Scope s = {0};
    unsigned *value = slot(&s, raw_arg(c->head, 0)), *tail = slot(&s, raw_arg(c->head, 2));
    if (!value || !tail || value == tail || !bind(&s, raw_arg(c->head, 1), INPUT) ||
        *value || *tail || !body(plan, &s, c->code, depth) || *tail != REST)
        return FREE;
    return *value;
}

static bool body(Plan *plan, Scope *s, const Code *code, unsigned depth) {
    while (code) {
        const Code *one = code->op == BOTH ? code->left : code;
        code = code->op == BOTH ? code->right : NULL;
        if (one->op == BOTH) {
            if (depth < 2 || !body(plan, s, one, depth - 1))
                return false;
        } else if (one->op == CALL) {
            Term *t = pl_plain_goal(one);
            switch (pl_arity(t)) {
            case 4:
                if (!prefix(plan, s, one))
                    return false;
                break;
            case 3: {
                if (plan->scanned || !holds(s, raw_arg(t, 1), INPUT))
                    return false;
                unsigned value = reader(plan, plan->read(plan->context, one, false), depth - 1);
                if (!bind(s, raw_arg(t, 0), value) || !bind(s, raw_arg(t, 2), REST))
                    return false;
                break;
            }
            case 2:
                if (!text_call(plan, s, one))
                    return false;
                break;
            default: return false;
            }
        } else if (one->op == UNIFY) {
            unsigned *a = slot(s, raw_arg(one->term, 0)), *b = slot(s, raw_arg(one->term, 1));
            if (!a || !b || (*a == FREE) == (*b == FREE))
                return false;
            if (*a)
                *b = *a;
            else
                *a = *b;
        } else if (one->op == REFUTE_UNIFY && !plan->converted) {
            Term *term = opposite(s, one, CODES);
            if (!term || !pl_is_nil(plan->p, term))
                return false;
            plan->word.nonempty = true;
        } else if (one->op == EITHER && one->left->op == IF && one->left->left->op == UNIFY) {
            if (exclude_first(plan, s, one->left->left)) {
                if (depth < 2 || !body(plan, s, one->right, depth - 1))
                    return false;
            } else if (!rename_atom(plan, s, one))
                return false;
        } else if (one->op != SUCCEED)
            return false;
    }
    return true;
}

/* A clause surrounding one word can also pass inputs to outputs.
 * Every input must have its own variable. The only other outputs
 * are the spelling and remaining position, each exactly once. */
enum { GIVEN = LETTER + RSDFA_V1_ASCII_CARDINALITY };

static const Code *take_call(const Code **sequence) {
    const Code *one = *sequence;
    if (one && one->op == BOTH) {
        *sequence = one->right;
        one = one->left;
    } else
        *sequence = NULL;
    return one && one->op == CALL && pl_names_procedure(one) ? one : NULL;
}

static unsigned outer(Plan *plan, const Clause *c, uint32_t results) {
    if (c->neck || c->slots > MAX_SLOTS || !pl_present(plan->p, c))
        return FREE;
    Scope s = {0};
    unsigned arity = pl_arity(c->head), input = 0;
    for (unsigned i = 0; i < arity; ++i) {
        Term *arg = raw_arg(c->head, i);
        if (!slot(&s, arg))
            return FREE;
        if (!(results & pl_column(i)) && !bind(&s, arg, GIVEN + input++))
            return FREE;
    }

    const Code *goals = c->code;
    const Code *call = take_call(&goals);
    if (!call)
        return FREE;
    Term *t = pl_plain_goal(call);
    unsigned *position;
    if (pl_arity(t) == 2) {
        plan->before = plan->read(plan->context, call, false);
        position = slot(&s, raw_arg(t, 0));
        if (!plan->before || !position || *position < GIVEN ||
            !bind(&s, raw_arg(t, 1), INPUT))
            return FREE;
        plan->word.source = (uint8_t)(*position - GIVEN);
        call = take_call(&goals);
        if (!call)
            return FREE;
        t = pl_plain_goal(call);
    }
    if (pl_arity(t) != 3 || !(position = slot(&s, raw_arg(t, 1))))
        return FREE;
    if (!plan->before && *position >= GIVEN)
        plan->word.source = (uint8_t)(*position - GIVEN);
    else if (!plan->before || *position != INPUT)
        return FREE;
    const Pred *inner = plan->read(plan->context, call, false);
    unsigned value = reader(plan, inner, MAX_RULE_DEPTH);
    if (!bind(&s, raw_arg(t, 0), value) || !bind(&s, raw_arg(t, 2), REST))
        return FREE;
    if (goals) {
        call = take_call(&goals);
        if (!call || goals)
            return FREE;
        t = pl_plain_goal(call);
        if (pl_arity(t) != 2 || !(position = slot(&s, raw_arg(t, 0))) || *position != REST ||
            !bind(&s, raw_arg(t, 1), REST))
            return FREE;
        *position = FREE; /* the untrimmed cursor cannot escape */
        plan->after = plan->read(plan->context, call, false);
        if (!plan->after)
            return FREE;
    }
    unsigned produced = 0, words = 0, tails = 0;
    for (unsigned i = 0; i < arity; ++i) {
        if (!(results & pl_column(i)))
            continue;
        unsigned role = *slot(&s, raw_arg(c->head, i));
        if (role == value)
            ++words;
        else if (role == REST)
            ++tails;
        else if (role < GIVEN)
            return FREE;
        plan->word.route[produced++] = (uint8_t)role;
    }
    return words == 1 && tails == 1 ? value : FREE;
}

/* Delimited groups repeat a category with one result, zero or more
 * carried pairs, and two positions. A word must pass every pair
 * through and cannot accept a delimiter or the empty string. */
static bool carried(const Plan *plan, unsigned arity, uint32_t results) {
    const PlGrammarWord *w = &plan->word;
    if (!(arity & 1u) || plan->before != plan->after || !w->nonempty ||
        w->output == CODES || w->source != arity / 2 - 1 ||
        w->route[0] != w->output || w->route[arity / 2] != REST)
        return false;
    for (unsigned i = 0; i < arity; ++i) {
        if (!!(results & pl_column(i)) != !(i & 1u))
            return false;
        if (i && !(i & 1u) && i + 1 < arity && w->route[i / 2] != GIVEN + i / 2 - 1)
            return false;
    }
    return true;
}

bool pl_grammar_nested(const PlGrammarWord *word) {
    return word && word->nested;
}

/* This is the complement in Unicode scalars, not in encoded bytes.
 * A storage refusal, malformed text or longer set keeps the original
 * code-prefix operation in charge. */
static bool word_index(const Atom *stops, PlGrammarIndex *out) {
    CettaLpNativeUnicodeRange items[PL_CODE_PREFIX_MAX];
    const uint8_t *bytes = (const uint8_t *)stops->ground.sval;
    size_t n = 0, len = atom_string_len(stops);
    for (size_t i = 0; i < len;) {
        uint32_t scalar, width;
        if (n == PL_CODE_PREFIX_MAX || !cetta_utf8_decode_one(bytes, len, i, &scalar, &width))
            return false;
        items[n++] = (CettaLpNativeUnicodeRange){scalar, scalar};
        i += width;
    }
    UnicodeV1Set set = {0};
    bool ok = unicode_v1_set_project(UNICODE_V1_SCALARS, (UnicodeV1Ranges){items, n}, &set) ==
                  UNICODE_V1_OK &&
              unicode_v1_set_complement(&set, &set) == UNICODE_V1_OK &&
              pl_grammar_index(&set, out);
    unicode_v1_set_free(&set);
    return ok;
}

PlGrammarWord *pl_grammar_word(Pl *p, const Pred *pred, uint32_t results,
                               PlGrammarRead *read, void *context) {
    if (pred->dynamic || !pred->all.last || pred->arity > MAX_SLOTS ||
        __builtin_popcount(results) < 2)
        return NULL;
    Plan plan = {.p = p, .read = read, .context = context};
    unsigned output = FREE;
    if (pred->arity == 3 && results == (pl_column(0) | pl_column(2))) {
        output = reader(&plan, pred, MAX_RULE_DEPTH);
        plan.word.route[0] = (uint8_t)output;
        plan.word.route[1] = REST;
    }
    if (!output) {
        plan = (Plan){.p = p, .read = read, .context = context};
        output = outer(&plan, pred->all.last->clause, results);
    }
    if (!plan.scanned || (output != CODES && output != NAME && output != RENAMED && output != STRING) ||
        plan.converted != (output != CODES) || (plan.word.count && output != RENAMED))
        return NULL;
    plan.word.output = output;
    if (carried(&plan, pred->arity, results))
        plan.word.nested = pl_grammar_group(p, pred, plan.before, read, context,
                                             &plan.word.left, &plan.word.right);
    PlGrammarWord *word = malloc(sizeof(*word));
    if (!word)
        return NULL;
    *word = plan.word;
    if (!word_index(plan.stops, &word->letters) ||
        (plan.before && !pl_grammar_repeat(p, plan.before, read, context, &word->before)) ||
        (plan.after && !pl_grammar_repeat(p, plan.after, read, context, &word->after))) {
        pl_free_grammar_word(word);
        return NULL;
    }
    if (word->nested) {
        word->nested = !pl_grammar_accepts(&word->letters, word->left) &&
                       !pl_grammar_accepts(&word->letters, word->right) &&
                       (!word->before.ascii.targets ||
                        (!pl_grammar_accepts(&word->before, word->left) &&
                         !pl_grammar_accepts(&word->before, word->right)));
    }
    return word;
}

void pl_free_grammar_word(PlGrammarWord *word) {
    if (word) {
        pl_free_grammar_index(&word->before);
        pl_free_grammar_index(&word->letters);
        pl_free_grammar_index(&word->after);
        free(word);
    }
}

typedef struct {
    uint8_t data[4 * PL_CODE_PREFIX_MAX];
    size_t len;
} Spelling;

static void add_code(Spelling *text, uint32_t c) {
    if (c < 128)
        text->data[text->len++] = (uint8_t)c;
    else
        text->len += cetta_utf8_encode(c, text->data + text->len);
}

static bool word_span(Pl *p, const PlGrammarWord *word, Atom *input, Atom **items, Spelling *text,
                      Atom **suffix, size_t *length) {
    PlListWalk walk = pl_walk_list(input);
    size_t n = 0;
    for (;;) {
        Atom *at = walk.rest, *head;
        PlListPart part = pl_next_item(p, &walk, &head);
        if (part == PL_LIST_END) {
            *suffix = at;
            break;
        }
        uint32_t c;
        if (part != PL_ITEM || !pl_is_code(head, &c))
            return false;
        if (!pl_grammar_accepts(&word->letters, c)) {
            *suffix = at;
            break;
        }
        if (n == PL_CODE_PREFIX_MAX || (!n && c < RSDFA_V1_ASCII_CARDINALITY && word->exclude[c]))
            return false;
        if (text)
            add_code(text, c);
        if (items)
            items[n] = head;
        ++n;
    }
    *length = n;
    return true;
}

static Atom *emit_word(Pl *p, const PlGrammarWord *word, const Spelling *text) {
    Atom *value = pl_text_atom(p, word->output == STRING, (const char *)text->data, text->len);
    for (unsigned i = 0; i < word->count; ++i)
        if (word->names[i].from == atom_symbol_current_id(value))
            return pl_require_atom(atom_symbol_canonical(word->names[i].to));
    return value;
}

/* Inspect before any unification or interning. An unsupported code,
 * guard or width leaves the original arguments available to search. */
int pl_read_grammar_word(Pl *p, const PlGrammarWord *word, Atom *const *given, unsigned inputs,
                         Atom **values, unsigned outputs, size_t *consumed) {
    for (unsigned i = 0; i < inputs; ++i)
        if (atom_has_vars(given[i]) || atom_structural_has_rational(given[i]))
            return -1;
    Atom *input = given[word->source], *suffix;
    if (word->before.ascii.targets) {
        input = pl_grammar_suffix(p, &word->before, input, consumed);
        if (!input)
            return -1;
    }
    Atom *items[PL_CODE_PREFIX_MAX];
    Spelling text;
    text.len = 0;
    size_t n;
    if (!word_span(p, word, input, items, &text, &suffix, &n))
        return -1;
    *consumed += n;
    if (word->nonempty && !n)
        return 0;
    if (word->after.ascii.targets) {
        suffix = pl_grammar_suffix(p, &word->after, suffix, consumed);
        if (!suffix)
            return -1;
    }
    Atom *value = word->output == CODES ? pl_atom_list(p, items, n, NULL)
                                        : emit_word(p, word, &text);
    for (unsigned i = 0; i < outputs; ++i) {
        unsigned role = word->route[i];
        values[i] = role == REST ? suffix : role == word->output ? value : given[role - GIVEN];
    }
    return 1;
}

/* Before publication a word is an interval of a borrowed, closed
 * code list. Its context names the first cell and its syntax is the
 * span length. A closing operation has no source cell and reduces the
 * indicated number of children. These positions live for this call. */
typedef struct {
    CettaMamPlace *items;
    size_t count, room;
    size_t *parents;
    size_t depth, capacity;
} Groups;

static bool inspect_groups(Pl *p, const PlGrammarWord *word, Atom **at, Groups *g,
                           PlGrammarLast *last, void *context, size_t *work) {
    const size_t budget = p->stack_limit < PL_STACK_LIMIT ? p->stack_limit : PL_STACK_LIMIT;
    const size_t limit = budget / (sizeof(Atom) + 3u * sizeof(Atom *));
    size_t children = 0;
    for (;;) {
        if (g->count + g->depth >= limit || !*at)
            return false;
        if (word->before.ascii.targets) {
            *at = pl_grammar_suffix(p, &word->before, *at, work);
            if (!*at)
                return false;
        }
        if (g->count && !g->depth)
            return true;
        Atom *first;
        PlListWalk front = pl_walk_list(*at);
        uint32_t code;
        if (pl_next_item(p, &front, &first) != PL_ITEM || !pl_is_code(first, &code))
            return false;
        if (code == word->left) {
            PUSH_TEMP(g->parents, g->depth, g->capacity, children);
            children = 0;
            *at = front.rest;
            if (!(++*work % 256u) && pl_waiting_event(p))
                return false;
            continue;
        }
        /* On a closer, the child category must actually fail before
         * its list can take the empty alternative. On every word, the
         * earlier clauses must actually be excluded. */
        if (!g->depth || !last(context, *at))
            return false;
        if (code == word->right) {
            PUSH_TEMP(g->items, g->count, g->room, ((CettaMamPlace){children, 0}));
            children = g->parents[--g->depth] + 1;
            *at = front.rest;
            ++*work;
        } else {
            Atom *start = *at;
            size_t n = 0;
            if (!word_span(p, word, start, NULL, NULL, at, &n) || !n)
                return false;
            PUSH_TEMP(g->items, g->count, g->room, ((CettaMamPlace){n, (uintptr_t)start}));
            *work += n;
            ++children;
        }
    }
}

/* No user code or interning ran during inspection. Read each accepted
 * span from the same immutable input, in source order. The postorder
 * stack contains only complete terms, with a fresh spine per group. */
static Atom *make_group(Pl *p, const PlGrammarWord *word, const Groups *g) {
    Atom **values = NULL;
    size_t n = 0, cap = 0;
    for (size_t i = 0; i < g->count; ++i) {
        CettaMamPlace item = g->items[i];
        size_t width = item.syntax;
        Atom *value;
        if (!item.context) {
            assert(width <= n);
            n -= width;
            value = pl_atom_list(p, width ? values + n : NULL, width, NULL);
        } else {
            Spelling text;
            text.len = 0;
            const Atom *cell = (const Atom *)(uintptr_t)item.context;
            for (size_t j = 0; j < width; ++j) {
                add_code(&text, (uint32_t)cell->expr.elems[1]->ground.ival);
                cell = cell->expr.elems[2];
            }
            value = emit_word(p, word, &text);
        }
        PUSH_TEMP(values, n, cap, value);
    }
    assert(n == 1);
    Atom *result = values[0];
    pl_drop(values);
    return result;
}

bool pl_read_grammar_group(Pl *p, const PlGrammarWord *word, Atom *const *given, unsigned inputs,
                           Atom **values, PlGrammarLast *last, void *context, size_t *work,
                           size_t *entered) {
    if (pl_assigned_before(p, pl_assigned_by_now(p), p->list_cons, 2, false))
        return false;
    for (unsigned i = 0; i < inputs; ++i)
        if (atom_has_vars(given[i]) || atom_structural_has_rational(given[i]))
            return false;
    Groups g = {0};
    Atom *rest = given[word->source];
    bool complete = inspect_groups(p, word, &rest, &g, last, context, work);
    /* Each word or completed group has one operation. An unfinished
     * group still has its frame, even when it contains no words. */
    *entered = g.count + g.depth;
    if (complete) {
        values[0] = make_group(p, word, &g);
        for (unsigned i = 0; i + 1 < inputs; ++i)
            values[i + 1] = given[i];
        values[inputs] = rest;
    }
    pl_drop(g.items);
    pl_drop(g.parents);
    return complete;
}
