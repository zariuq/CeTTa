#include "grammar_scan.h"
#include "utf8.h"

/* A committed category can recognize a delimited sequence of its own
 * children. Infer the delimiters, the two position arguments and the
 * carried pairs from ordinary clauses. There is no syntax declaration.
 *
 * The result comes first, then zero or more inherited/synthesized
 * pairs, then the input and remainder. Each recursive step passes the
 * synthesized values of a child to the following children in order. */
typedef struct {
    Pl *p;
    const Pred *root, *skip;
    PlGrammarRead *read;
    void *context;
    unsigned in, out;
} Category;

typedef struct {
    const Code *todo;
    uint32_t used;
} Rule;

static bool same(const Term *a, const Term *b) {
    return pl_tag(a) == VARIABLE && pl_tag(b) == VARIABLE &&
           pl_variable_id(a) == pl_variable_id(b);
}

static bool fresh(Rule *r, const Term *v) {
    if (pl_tag(v) != VARIABLE || pl_variable_id(v) >= 32)
        return false;
    uint32_t mask = UINT32_C(1) << pl_variable_id(v);
    if (r->used & mask)
        return false;
    r->used |= mask;
    return true;
}

static const Code *step(Rule *r) {
    const Code *c = r->todo;
    if (c && c->op == BOTH) {
        r->todo = c->right;
        return c->left;
    }
    r->todo = NULL;
    return c;
}

static const Pred *called(const Category *g, const Code *c) {
    return c && c->op == CALL ? g->read(g->context, c, false) : NULL;
}

static Term *other(const Code *c, Term *v) {
    if (!c || c->op != UNIFY)
        return NULL;
    Term *a = raw_arg(c->term, 0), *b = raw_arg(c->term, 1);
    return same(a, v) ? b : same(b, v) ? a : NULL;
}

static bool result(const Code *c, Term *a, Term *b) {
    Term *x = other(c, a);
    return x && same(x, b);
}

static bool skip(const Category *g, Rule *r, Term **position) {
    if (!g->skip)
        return true;
    const Code *c = step(r);
    if (called(g, c) != g->skip)
        return false;
    Term *t = pl_plain_goal(c);
    if (pl_arity(t) != 2 || !same(raw_arg(t, 0), *position) ||
        !fresh(r, raw_arg(t, 1)))
        return false;
    *position = raw_arg(t, 1);
    return true;
}

static bool literal(const Category *g, Term *pattern, unsigned *out) {
    if (!pattern || !pl_is_cell(g->p, pattern))
        return false;
    Term *head = raw_arg(pattern, 0);
    if (pl_tag(head) != INTEGER || (uint64_t)pl_i64(head) > 0x10ffff ||
        !cetta_utf8_scalar_valid((uint32_t)pl_i64(head)))
        return false;
    *out = (unsigned)pl_i64(head);
    return true;
}

static bool delimiter(const Category *g, Rule *r, Term **position, unsigned *out) {
    Term *pattern = other(step(r), *position);
    if (!literal(g, pattern, out) || !fresh(r, raw_arg(pattern, 1)))
        return false;
    *position = raw_arg(pattern, 1);
    return true;
}

/* Apart from the explicitly admitted pairs, every head slot is
 * distinct. In an empty sequence each pair must be an identity. */
static bool parameters(const Category *g, Rule *r, Term *head, bool paired) {
    for (unsigned i = 1; i < g->in; i += 2) {
        Term *a = raw_arg(head, i), *b = raw_arg(head, i + 1);
        if (!fresh(r, a) || !(paired ? same(a, b) : fresh(r, b)))
            return false;
    }
    return fresh(r, raw_arg(head, g->in)) && fresh(r, raw_arg(head, g->out));
}

static bool ordinary(const Category *g, const Clause *c) {
    return !c->neck && c->slots <= 32 && pl_present(g->p, c);
}

static bool sequence(const Category *g, const Pred *list) {
    if (!list || list->dynamic || list == g->root || list->arity != g->root->arity ||
        list->all.count != 2)
        return false;
    const Clause *one = list->all.first->clause, *empty = list->all.last->clause;
    if (!ordinary(g, one) || !ordinary(g, empty))
        return false;
    Term *nil = empty->head;
    Rule base = {0};
    if (!pl_is_nil(g->p, raw_arg(nil, 0)) || !parameters(g, &base, nil, true) ||
        !result(empty->code, raw_arg(nil, g->in), raw_arg(nil, g->out)))
        return false;
    Term *head = one->head, *cell = raw_arg(head, 0), *position = raw_arg(head, g->in);
    Rule r = {.todo = one->code};
    if (!pl_is_cell(g->p, cell) || !fresh(&r, raw_arg(cell, 0)) ||
        !fresh(&r, raw_arg(cell, 1)) || !parameters(g, &r, head, false))
        return false;
    const Code *child = step(&r);
    if (called(g, child) != g->root)
        return false;
    Term *a = pl_plain_goal(child);
    if (pl_arity(a) != list->arity || !same(raw_arg(a, 0), raw_arg(cell, 0)) ||
        !same(raw_arg(a, g->in), position) || !fresh(&r, raw_arg(a, g->out)))
        return false;
    position = raw_arg(a, g->out);
    if (!skip(g, &r, &position) || called(g, r.todo) != list)
        return false;
    Term *b = pl_plain_goal(r.todo);
    if (pl_arity(b) != list->arity || !same(raw_arg(b, 0), raw_arg(cell, 1)) ||
        !same(raw_arg(b, g->in), position) || !same(raw_arg(b, g->out), raw_arg(head, g->out)))
        return false;
    for (unsigned i = 1; i < g->in; i += 2)
        if (!same(raw_arg(a, i), raw_arg(head, i)) || !fresh(&r, raw_arg(a, i + 1)) ||
            !same(raw_arg(b, i), raw_arg(a, i + 1)) ||
            !same(raw_arg(b, i + 1), raw_arg(head, i + 1)))
            return false;
    return true;
}

static bool group(const Category *g, const Clause *c, unsigned *left, unsigned *right) {
    Term *head = c->head, *position = raw_arg(head, g->in);
    Rule r = {.todo = c->code};
    if (!ordinary(g, c) || !fresh(&r, raw_arg(head, 0)) || !parameters(g, &r, head, false) ||
        !skip(g, &r, &position) || !delimiter(g, &r, &position, left) || !skip(g, &r, &position))
        return false;
    const Code *items = step(&r);
    const Pred *list = called(g, items);
    if (!sequence(g, list))
        return false;
    Term *args = pl_plain_goal(items);
    if (pl_arity(args) != g->root->arity || !same(raw_arg(args, g->in), position) ||
        !fresh(&r, raw_arg(args, g->out)))
        return false;
    for (unsigned i = 0; i < g->in; ++i)
        if (!same(raw_arg(args, i), raw_arg(head, i)))
            return false;
    position = raw_arg(args, g->out);
    if (!skip(g, &r, &position) || !delimiter(g, &r, &position, right) || *left == *right ||
        !skip(g, &r, &position))
        return false;
    const Code *cut = step(&r);
    return cut && cut->op == CUT && result(r.todo, position, raw_arg(head, g->out));
}

/* To enter this clause on the opening code, every earlier clause has
 * to fail before any action. Recognize an incompatible terminal, also
 * through a statically resolved helper with only rigid first codes. */
static bool excludes(const Category *g, const Clause *c, unsigned opener) {
    Rule r = {.todo = c->code};
    Term *head = c->head, *position = raw_arg(head, g->in);
    if (!ordinary(g, c) || !fresh(&r, raw_arg(head, 0)) || !parameters(g, &r, head, true) ||
        !skip(g, &r, &position))
        return false;
    const Code *first = step(&r);
    unsigned letter;
    if (literal(g, other(first, position), &letter))
        return letter != opener;
    const Pred *helper = called(g, first);
    if (!helper || helper->dynamic || !helper->all.count)
        return false;
    Term *call = pl_plain_goal(first);
    unsigned input = helper->arity;
    Rule arguments = {0};
    if (pl_arity(call) != helper->arity)
        return false;
    for (unsigned i = 0; i < helper->arity; ++i) {
        Term *v = raw_arg(call, i);
        if (!fresh(&arguments, v))
            return false;
        if (same(v, position))
            input = i;
    }
    if (input == helper->arity)
        return false;
    for (const Link *link = helper->all.first; link; link = link->next) {
        const Clause *alt = link->clause;
        Rule variables = {0};
        if (!ordinary(g, alt))
            return false;
        for (unsigned i = 0; i < helper->arity; ++i) {
            Term *v = raw_arg(alt->head, i);
            if (i == input) {
                if (!literal(g, v, &letter) || letter == opener)
                    return false;
                v = raw_arg(v, 1);
            }
            if (!fresh(&variables, v))
                return false;
        }
    }
    return true;
}

bool pl_grammar_group(Pl *p, const Pred *root, const Pred *skip_pred, PlGrammarRead *read,
                      void *context, unsigned *left, unsigned *right) {
    if (root->dynamic || root->arity < 3 || !(root->arity & 1u) || root->all.count < 2)
        return false;
    Category g = {p, root, skip_pred, read, context, root->arity - 2, root->arity - 1};
    for (const Link *l = root->all.first; l && l->next; l = l->next) {
        if (!group(&g, l->clause, left, right))
            continue;
        for (const Link *earlier = root->all.first; earlier != l; earlier = earlier->next)
            if (!excludes(&g, earlier->clause, *left))
                return false;
        return true;
    }
    return false;
}
