#include "grammar_scan.h"
#include "utf8.h"

/* A pure code consumer followed by a cut and the same call implements
 * one transition. Only an identity clause at the end can stop the run.
 * Read the expanded clauses so an explicit difference-list program
 * and a grammar rule have the same test. */
typedef struct {
    Pl *p;
    void *context;
    PlGrammarRead *read;
} Grammar;

typedef struct {
    uint32_t used;
    Term *rest;
    const Code *body;
} Step;

typedef struct {
    const UnicodeV1Set *named;
    CettaLpNativeUnicodeRange range;
} Alphabet;

static bool same_slot(const Term *a, const Term *b) {
    return pl_tag(a) == VARIABLE && pl_tag(b) == VARIABLE &&
           pl_variable_id(a) == pl_variable_id(b);
}

static bool fresh(Step *step, Term *v) {
    if (pl_tag(v) != VARIABLE || pl_variable_id(v) >= 32)
        return false;
    uint32_t bit = UINT32_C(1) << pl_variable_id(v);
    if (step->used & bit)
        return false;
    step->used |= bit;
    return true;
}

static const Code *next(Step *s) {
    const Code *body = s->body;
    if (body && body->op == BOTH) {
        s->body = body->right;
        return body->left;
    }
    s->body = NULL;
    return body;
}

static Term *other_side(const Code *eq, const Term *v) {
    if (!eq || eq->op != UNIFY)
        return NULL;
    Term *a = raw_arg(eq->term, 0), *b = raw_arg(eq->term, 1);
    return same_slot(a, v) ? b : same_slot(b, v) ? a : NULL;
}

static bool identity(Term *in, Term *out, const Code *code) {
    if (pl_tag(in) != VARIABLE || pl_tag(out) != VARIABLE)
        return false;
    if (same_slot(in, out))
        return code && code->op == SUCCEED;
    Term *v = other_side(code, in);
    return v && same_slot(v, out);
}

/* Braces and cuts in a DCG can introduce copies of the input position.
 * Only equations with a genuinely new slot leave the scan unchanged. */
static void aliases(Step *s) {
    while (s->body && s->body->op == BOTH) {
        Term *v = other_side(s->body->left, s->rest);
        if (!v || !fresh(s, v))
            break;
        s->rest = v;
        s->body = s->body->right;
    }
}

/* Read a literal or a variable restricted by tests on its own code.
 * An unsupported goal cannot be crossed, even when it fails. */
static bool terminal(const Grammar *g, Step *s, Term *in, Alphabet *set) {
    if (!pl_is_cell(g->p, in))
        return false;
    Term *head = raw_arg(in, 0);
    s->rest = raw_arg(in, 1);
    if (!fresh(s, s->rest))
        return false;
    if (pl_tag(head) == INTEGER) {
        if ((uint64_t)pl_i64(head) > 0x10ffff ||
            !cetta_utf8_scalar_valid((uint32_t)pl_i64(head)))
            return false;
        set->range.low = set->range.high = (uint32_t)pl_i64(head);
        return true;
    }
    if (!fresh(s, head))
        return false;
    while (s->body && s->body->op == BOTH) {
        const Code *test = s->body->left;
        if (test->op != CALL)
            break;
        Term *goal = pl_plain_goal(test);
        if (!pl_arity(goal) || !same_slot(raw_arg(goal, 0), head))
            return false;
        if (test->supply.kind == PL_SUPPLY_TEST) {
            if (!(test->supply.accepted & (1u << INTEGER)))
                return false;
            s->body = s->body->right;
            continue;
        }
        const Pred *primitive = g->read(g->context, test, true);
        if (!primitive || !primitive->builtin || primitive->builtin->holds != pl_character_type ||
            !has(goal, "code_type", 2) || !is_atom(raw_arg(goal, 1)))
            return false;
        set->named = pl_character_set(pl_name(raw_arg(goal, 1)));
        if (!set->named)
            return false;
        s->body = s->body->right;
        return true;
    }
    set->range = (CettaLpNativeUnicodeRange){0, 0x10ffff};
    return true;
}

/* A fact or a one-clause rule can supply the single terminal. Its
 * output is exactly the tail. No variables escape between the scopes. */
static bool consumer(const Grammar *g, const Pred *pred, Alphabet *set) {
    if (!pred || pred->dynamic || pred->arity != 2 || pred->all.count != 1)
        return false;
    const Clause *c = pred->all.first->clause;
    if (!pl_present(g->p, c) || c->neck)
        return false;
    Step inner = {.body = c->code};
    if (!terminal(g, &inner, raw_arg(c->head, 0), set))
        return false;
    Term *out = raw_arg(c->head, 1);
    if (!same_slot(inner.rest, out) && !fresh(&inner, out))
        return false;
    aliases(&inner);
    return identity(inner.rest, out, inner.body);
}

static bool transition(const Grammar *g, const Clause *c, Alphabet *set) {
    Term *in = raw_arg(c->head, 0), *out = raw_arg(c->head, 1);
    Step s = {.body = c->code};
    if (!fresh(&s, out))
        return false;
    if (pl_tag(in) == VARIABLE) {
        const Code *call = next(&s);
        if (!call || call->op != CALL || !fresh(&s, in) ||
            !consumer(g, g->read(g->context, call, false), set))
            return false;
        Term *t = pl_plain_goal(call);
        if (pl_arity(t) != 2 || !same_slot(raw_arg(t, 0), in) || !fresh(&s, raw_arg(t, 1)))
            return false;
        s.rest = raw_arg(t, 1);
    } else if (!terminal(g, &s, in, set))
        return false;
    aliases(&s);
    const Code *cut = next(&s);
    if (!cut || cut->op != CUT)
        return false;
    aliases(&s);
    const Code *tail = s.body;
    if (!tail || tail->op != CALL || g->read(g->context, tail, false) != c->owner)
        return false;
    Term *call = pl_plain_goal(tail);
    return pl_arity(call) == 2 && same_slot(raw_arg(call, 0), s.rest) &&
           same_slot(raw_arg(call, 1), out);
}

static bool add_letters(UnicodeV1Set *all, const Alphabet *part) {
    UnicodeV1Set literal = {0}, overlap = {0};
    const UnicodeV1Set *add = part->named;
    if (!add) {
        UnicodeV1Ranges ranges = {&part->range, 1};
        if (unicode_v1_set_project(UNICODE_V1_SCALARS, ranges, &literal) != UNICODE_V1_OK)
            return false;
        add = &literal;
    }
    bool ok = unicode_v1_set_combine(UNICODE_V1_INTERSECTION, all, add, &overlap) == UNICODE_V1_OK &&
              !overlap.len && unicode_v1_set_combine(UNICODE_V1_UNION, all, add, all) == UNICODE_V1_OK;
    unicode_v1_set_free(&literal);
    unicode_v1_set_free(&overlap);
    return ok;
}

bool pl_grammar_repeat(Pl *p, const Pred *pred, PlGrammarRead *read, void *context,
                       PlGrammarIndex *result) {
    if (pred->dynamic || pred->arity != 2 || pred->all.count < 2)
        return false;
    Grammar g = {p, context, read};
    UnicodeV1Set all = {.domain = UNICODE_V1_SCALARS};
    bool ready = false;
    for (const Link *link = pred->all.first; link; link = link->next) {
        const Clause *c = link->clause;
        if (!pl_present(p, c) || c->neck)
            break;
        if (!link->next) {
            if (identity(raw_arg(c->head, 0), raw_arg(c->head, 1), c->code))
                ready = pl_grammar_index(&all, result);
            break;
        }
        Alphabet one = {0};
        if (!transition(&g, c, &one) || !add_letters(&all, &one))
            break;
    }
    unicode_v1_set_free(&all);
    return ready;
}

bool pl_grammar_index(UnicodeV1Set *set, PlGrammarIndex *result) {
    /* A single accepting state with self-loops over disjoint scalar
     * intervals. The shared compiler checks all ranges and derives
     * the dense index for the first 128 codes. */
    if (!set->len || set->len > UINT32_MAX ||
        set->len > SIZE_MAX / sizeof(RSDFAV1ProgramTransition))
        return false;
    RSDFAV1ProgramTransition local[16], *edges = set->len <= 16 ? local :
        malloc(set->len * sizeof(*edges));
    if (!edges)
        return false;
    uint32_t count = (uint32_t)set->len, tag = 0;
    for (uint32_t i = 0; i < count; ++i)
        edges[i] = (RSDFAV1ProgramTransition){set->items[i].low, set->items[i].high, 0};
    RSDFAV1ProgramState state = {.transition_len = count, .accept_len = 1};
    RSDFAV1Program program = {.states = &state, .transitions = edges, .accept_tags = &tag,
                              .state_len = 1, .transition_len = count, .accept_tag_len = 1,
                              .tag_len = 1};
    bool ok = rsdfa_v1_ascii_transition_index_build(&program, &result->ascii, NULL, 0);
    if (edges != local)
        free(edges);
    if (ok) {
        result->scalars = *set;
        *set = (UnicodeV1Set){0};
    }
    return ok;
}

void pl_free_grammar_index(PlGrammarIndex *index) {
    rsdfa_v1_ascii_transition_index_free(&index->ascii);
    unicode_v1_set_free(&index->scalars);
}

Atom *pl_grammar_suffix(Pl *p, const PlGrammarIndex *index,
                        Atom *input, size_t *consumed) {
    if (atom_has_vars(input) || atom_structural_has_rational(input))
        return NULL;
    PlListWalk walk = pl_walk_list(input);
    for (;;) {
        Atom *at = walk.rest, *head;
        PlListPart part = pl_next_item(p, &walk, &head);
        if (part == PL_LIST_END)
            return at;
        uint32_t code;
        if (part != PL_ITEM || !pl_is_code(head, &code))
            return NULL;
        if (!pl_grammar_accepts(index, code))
            return at;
        if (!(++*consumed % 256u) && pl_waiting_event(p))
            return NULL;
    }
}
