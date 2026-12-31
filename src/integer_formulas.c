#include "integer_laws.h"

#include "term_canon.h"

#include <string.h>

/* A formula is the law that its TERM is true. The term has the connectives and
 * relations as they are written, and for the unknown at the place I the variable
 * I+1. So a formula that waits is shown as it was stated, less what is decided. */

/* 1 is true, -1 is false, and 0 is open. So -x is the contrary of x. A connective
 * is SIGN times the product of its arguments, if it compares them, or SIGN times
 * the greater one of LEFT*x and RIGHT*y. */
typedef struct {
    const char *name;
    unsigned char arity;
    bool compares;
    signed char sign, left, right;
} Connective;
static const Connective connectives[] = {
    {"#<==>", 2, true, 1, 0, 0},  {"#\\", 2, true, -1, 0, 0},   {"#\\", 1, true, -1, 0, 0}, /* compared with 1 */
    {"#\\/", 2, false, 1, 1, 1},  {"#/\\", 2, false, -1, -1, -1},
    {"#==>", 2, false, 1, -1, 1}, {"#<==", 2, false, 1, 1, -1}};
static int truth_of(const Connective *as, int x, int y) {
    int left = as->left * x, right = as->right * y;
    return as->sign * (as->compares ? x * y : left > right ? left : right);
}

static void *room(CettaIntegers *n, size_t count, size_t size) {
    void *p = count <= SIZE_MAX / size ? arena_alloc(n->arena, count ? count * size : 1u) : NULL;
    n->failed |= !p;
    return p;
}
/* The name of a compound of this arity, or "". */
static const char *name_of(const Atom *a, size_t arity) {
    return a->kind == ATOM_EXPR && a->expr.len == arity + 1u && a->expr.elems[0]->kind == ATOM_SYMBOL
        ? symbol_bytes(g_symbols, atom_symbol_current_id(a->expr.elems[0])) : "";
}
static bool is(const Atom *a, const char *name, size_t arity) {
    return !strcmp(name_of(a, arity), name);
}
static const Connective *connective_of(const Atom *a) {
    const char *names[] = {name_of(a, 1), name_of(a, 2)};
    for (size_t i = 0; i < sizeof(connectives) / sizeof(*connectives); ++i)
        if (!strcmp(names[connectives[i].arity - 1], connectives[i].name))
            return &connectives[i];
    return NULL;
}
static Atom *compound(CettaIntegers *n, const char *name, Atom *x, Atom *y) {
    Atom *all[] = {atom_symbol(n->arena, name), x, y};
    Atom *a = all[0] && x ? atom_expr(n->arena, all, y ? 3 : 2) : NULL;
    n->failed |= !a;
    return a;
}
static Atom *range_part(void *n, const char *name, Atom *const *arguments, size_t count) {
    return compound(n, name, arguments[0], count > 1 ? arguments[1] : NULL);
}
static Atom *unknown(Arena *arena, size_t place) {
    return atom_var_with_id(arena, "_", var_id_from_base((uint64_t)place + 1u));
}
static size_t place_of(VarId id) {
    return (size_t)id.base - 1u;
}
/* A, or its contrary for the SIGN -1. */
static Atom *signed_term(CettaIntegers *n, Atom *a, int sign) {
    return sign > 0 ? a : is(a, "#\\", 1) ? a->expr.elems[1] : compound(n, "#\\", a, NULL);
}
static const CettaIntegerSet *signed_set(CettaIntegers *n, const CettaIntegerSet *set, int sign) {
    return sign > 0 ? set : cetta_set_rest(n, set);
}

/* ---- The parts of a formula ---- */

typedef struct {
    Atom *term;           /* NULL: that the unknown at PLACE is in the SET */
    const Connective *as; /* or NULL */
    size_t left, right, next;
    int truth, wanted;
    const CettaIntegerSet *set; /* it says that the unknown at PLACE is in the SET */
    size_t place, only;         /* it says the same as this argument, or with the SIGN -1 the contrary */
    int sign;
    CettaRelation relation;
    bool partial;
} Part;
typedef struct {
    CettaIntegers *n;
    const CettaLawTerms *terms;
    CettaLawTurn *turn;
    Part *parts;
    size_t count, made;
    bool rests;
} Formula;

/* The arguments of a part come after it, and NEXT leads through all parts from the
 * left to the right. */
static bool take_apart(Formula *f, Atom *term) {
    size_t now = 8;
    Part *p = f->parts = room(f->n, now, sizeof(*p));
    if (p)
        p[f->count++] = (Part){.term = term, .next = CETTA_NO_PLACE};
    for (size_t i = 0; p && i != CETTA_NO_PLACE; i = p[i].next) {
        p[i].term = cetta_term_open(f->terms, p[i].term);
        const Connective *as = p[i].as = connective_of(p[i].term);
        if (!as)
            continue;
        if (f->count + 2 > now) {
            Part *wider = room(f->n, now *= 2, sizeof(*p));
            p = f->parts = wider ? memcpy(wider, p, f->count * sizeof(*p)) : NULL;
            if (!p)
                break;
        }
        size_t left = p[i].left = f->count++, right = p[i].right = f->count++;
        Atom **arguments = p[i].term->expr.elems + 1;
        p[left] = (Part){.term = arguments[0], .next = right};
        p[right] = (Part){.term = as->arity > 1 ? arguments[1] : atom_int(f->n->arena, 1), .next = p[i].next};
        p[i].next = left;
    }
    return p;
}
static Atom *new_unknown(void *context) {
    Formula *f = context;
    return unknown(f->n->arena, f->turn->law->count + f->made++);
}
/* An unknown that has a value stands for it. */
static Atom *value_or_itself(void *context, Atom *a) {
    const Formula *f = context;
    const CettaIntegerSet *set = a->kind == ATOM_VAR ? f->turn->known[place_of(a->var_id)] : NULL;
    return set && cetta_set_is_single(set) ? cetta_end_atom(f->n, cetta_set_low(set)) : a;
}
static bool read_relation(Formula *f, CettaRelation relation, Atom *left, Atom *right, CettaReading *out) {
    Atom *culprit;
    f->n->failed |= cetta_law_read(f->n, f->terms, relation, left, right, out, &culprit) != CETTA_READ;
    return !f->n->failed;
}
/* False if an unknown that has to be 0 or 1 is neither. */
static bool judge_leaf(Formula *f, Part *p) {
    CettaIntegers *n = f->n;
    const CettaIntegerSet **known = f->turn->known;
    CettaReading r;
    CettaEnd value;
    Atom *x = p->term, **arguments = x->kind == ATOM_EXPR ? x->expr.elems + 1 : NULL, *culprit;
    bool range = is(x, "in", 2);
    if (range || !cetta_law_relation(name_of(x, 2), &p->relation)) {
        p->set = cetta_set_interval(n, cetta_small(1), cetta_small(1));
        if (range && cetta_set_read(n, f->terms, arguments[1], &p->set, &culprit))
            return false;
        x = range ? cetta_term_open(f->terms, arguments[0]) : x;
        if (cetta_end_read(x, &value)) {
            p->truth = cetta_set_has(p->set, value) ? 1 : -1;
            p->set = NULL;
            return range || !value || value == cetta_small(1);
        }
        p->place = place_of(x->var_id);
        if (!range)
            known[p->place] = cetta_set_meet(n, known[p->place], cetta_set_interval(n, 0, cetta_small(1)));
        return !cetta_set_is_empty(known[p->place]);
    }
    if (!read_relation(f, p->relation, arguments[0], arguments[1], &r))
        return false;
    if (r.count == 1 && r.variable_count == 1 && r.laws[0].law.kind == CETTA_LAW_SUM && r.laws[0].law.count == 1) {
        p->set = cetta_all_integers;
        p->place = place_of(r.variables[0].id);
        if (cetta_law_look(&(CettaLawTurn){.n = n, .law = &r.laws[0].law, .known = &p->set}) == CETTA_LAW_FAILS)
            p->set = cetta_no_integer;
        return true;
    }
    const CettaIntegerSet **values = room(n, r.variable_count, sizeof(*values));
    for (size_t i = 0; i < r.variable_count && values; ++i)
        values[i] = r.variables[i].made ? NULL : known[place_of(r.variables[i].id)];
    p->truth = values ? cetta_reading_verdict(n, &r, values, &p->partial) : 0;
    return true;
}
static Atom *term_of(Formula *f, Part *p) {
    const CettaLawTerms terms = {.context = f->n, .compound = range_part};
    if (!p->term)
        p->term = compound(f->n, "in", unknown(f->n->arena, p->place), cetta_set_write(f->n, &terms, p->set));
    return p->term;
}
/* What the arguments of P are goes into P. */
static void combine(Formula *f, Part *p) {
    CettaIntegers *n = f->n;
    const Connective *as = p->as;
    Part *x = &f->parts[p->left], *y = &f->parts[p->right];
    Atom **arguments = p->term->expr.elems + 1;
    int both = truth_of(as, 1, 1);
    if ((p->truth = truth_of(as, x->truth, y->truth)))
        return;
    if (x->truth || y->truth || (x->term && y->term && atom_eq(x->term, y->term))) {
        Part *one = x->truth ? y : x;
        p->only = x->truth ? p->right : p->left;
        p->sign = truth_of(as, x->truth ? x->truth : 1, y->truth ? y->truth : 1);
        if (!x->truth && !y->truth && both == truth_of(as, -1, -1)) {
            p->truth = both;
            return;
        }
        p->term = signed_term(n, term_of(f, one), p->sign);
        p->set = one->set ? signed_set(n, one->set, p->sign) : NULL;
        p->place = one->place;
    } else if (x->set && y->set && x->place == y->place) {
        const CettaIntegerSet *set = as->compares
            ? cetta_set_join(n, cetta_set_meet(n, x->set, y->set), cetta_set_rest(n, cetta_set_join(n, x->set, y->set)))
            : cetta_set_join(n, signed_set(n, x->set, as->left), signed_set(n, y->set, as->right));
        p->set = signed_set(n, set, as->sign);
        p->place = x->place;
        p->term = NULL;
    } else if (x->term != arguments[0] || y->term != arguments[1])
        p->term = compound(n, as->name, term_of(f, x), term_of(f, y));
}
/* From the leaves up: what each part says, and what is left of it. */
static bool judge(Formula *f) {
    for (size_t i = f->count; i-- > 0;) {
        Part *p = &f->parts[i];
        if (p->as)
            combine(f, p);
        else if (!judge_leaf(f, p))
            return false;
        if (p->set) {
            const CettaIntegerSet *all = f->turn->known[p->place], *some = cetta_set_meet(f->n, all, p->set);
            p->truth = cetta_set_is_empty(some) ? -1 : some == all;
        }
        if (f->n->failed)
            return false;
    }
    return true;
}

/* ---- What a formula becomes ---- */

static bool has_mark(const Atom *a) {
    return is(a, "#", 1) || is(a, "?", 1);
}
typedef struct {
    const CettaLawTerms *terms;
    CettaVarMap seen;
} Numbering;
/* In the term of a law no variable has a mark. */
static bool own_node(Arena *arena, Atom *a, Atom **view, bool *complete, void *context) {
    Numbering *own = context;
    *view = a = cetta_term_open(own->terms, a);
    if (has_mark(a))
        *view = a = cetta_term_open(own->terms, a->expr.elems[1]);
    *complete = a->kind == ATOM_VAR;
    if (!*complete)
        return true;
    size_t at = cetta_var_map_position(&own->seen, a->var_id);
    if (at == SIZE_MAX) {
        at = own->seen.len;
        if (!cetta_var_map_add(&own->seen, a->var_id, a))
            return false;
    }
    return (*view = unknown(arena, at)) != NULL;
}
/* OUT gets the law that TERM is true. If no law is looked at, the variables of the
 * term come to OUT as well. */
static void add_formula(Formula *f, Atom *term, CettaReading *out) {
    CettaIntegers *n = f->n;
    Numbering own = {.terms = f->terms};
    cetta_var_map_init(&own.seen);
    CettaLaw law = {.kind = CETTA_LAW_FORMULA, .term = atom_deep_copy_observed(n->arena, term, own_node, &own)};
    size_t count = law.count = own.seen.len, *over = room(n, count, sizeof(*over));
    if (!f->turn)
        *out = (CettaReading){.variables = room(n, count, sizeof(*out->variables)), .variable_count = count};
    for (size_t i = 0; i < count && !n->failed; ++i) {
        const CettaVarMapEntry *seen = &own.seen.items[i];
        over[i] = f->turn ? place_of(seen->source_id) : i;
        if (!f->turn)
            out->variables[i] = (CettaLawVariable){.id = seen->source_id, .atom = seen->mapped_var};
    }
    cetta_var_map_free(&own.seen);
    n->failed |= !law.term || !cetta_reading_add(n, out, &law, over);
}
/* The relation is stated: its laws go to MORE. */
static void state(Formula *f, CettaRelation relation, Atom *left, Atom *right) {
    CettaReading r, *more = &f->turn->more;
    if (!read_relation(f, relation, left, right, &r))
        return;
    size_t *index = room(f->n, r.variable_count, sizeof(*index));
    for (size_t i = 0; i < r.variable_count && index; ++i)
        index[i] = r.variables[i].made ? more->variable_count++ : place_of(r.variables[i].id);
    for (size_t i = 0; i < r.count && !f->n->failed; ++i) {
        CettaLawOver *l = &r.laws[i];
        for (size_t j = 0; j < l->law.count; ++j)
            l->over[j] = index[l->over[j]];
        cetta_reading_add(f->n, more, &l->law, l->over);
    }
}
/* From the whole down to its parts: what has to be true or false now. A part that
 * stays open is a formula of its own. False if there is no solution. */
static bool demand(Formula *f) {
    static const CettaRelation contrary[] = {CETTA_DIFFERENT, CETTA_EQUAL, CETTA_ABOVE, CETTA_FROM, CETTA_BELOW, CETTA_UP_TO};
    CettaIntegers *n = f->n;
    f->parts[0].wanted = 1;
    for (size_t i = 0; i < f->count && !n->failed; ++i) {
        const Part *p = &f->parts[i];
        const Connective *as = p->as;
        Part *x = &f->parts[p->left], *y = &f->parts[p->right];
        int wanted = p->wanted;
        if (!wanted || p->truth == wanted)
            continue;
        if (p->truth)
            return false;
        if (p->set) {
            const CettaIntegerSet **known = &f->turn->known[p->place];
            *known = cetta_set_meet(n, *known, signed_set(n, p->set, wanted));
            if (cetta_set_is_empty(*known))
                return false;
        } else if (p->only) {
            f->parts[p->only].wanted = wanted * p->sign;
        } else if (as && !as->compares && wanted != as->sign) {
            x->wanted = -as->left;
            y->wanted = -as->right;
        } else if (as && as->compares && wanted == as->sign && x->term->kind == ATOM_VAR && y->term->kind == ATOM_VAR) {
            state(f, CETTA_EQUAL, x->term, y->term);
        } else if (!as && (wanted > 0 || !p->partial)) {
            state(f, wanted > 0 ? p->relation : contrary[p->relation], p->term->expr.elems[1], p->term->expr.elems[2]);
        } else {
            Atom *rest = as && as->compares && wanted < 0
                ? compound(n, as->sign > 0 ? "#\\" : "#<==>", x->term, y->term) : signed_term(n, p->term, wanted);
            f->rests = rest && atom_eq(rest, f->turn->law->term);
            if (!f->rests && rest)
                add_formula(f, rest, &f->turn->more);
        }
    }
    return !n->failed;
}
CettaLawSays cetta_formula_look(CettaLawTurn *t) {
    Formula f = {.n = t->n, .turn = t};
    const CettaLawTerms terms = {.context = &f, .open = value_or_itself, .fresh = new_unknown};
    f.terms = &terms;
    t->more = (CettaReading){.variable_count = t->law->count};
    if (!take_apart(&f, t->law->term) || !judge(&f) || !demand(&f))
        return CETTA_LAW_FAILS;
    return f.rests ? CETTA_LAW_RESTS : t->more.count ? CETTA_LAW_BECOMES : CETTA_LAW_HOLDS;
}

/* ---- As terms ---- */

/* Whether the leaf A can stand in a formula. */
static CettaReadSays check(CettaIntegers *n, const CettaLawTerms *terms, Atom *a, Atom **culprit) {
    CettaRelation relation;
    CettaReading r;
    const CettaIntegerSet *set;
    CettaEnd value;
    if (cetta_law_relation(name_of(a, 2), &relation))
        return cetta_law_read(n, terms, relation, a->expr.elems[1], a->expr.elems[2], &r, culprit);
    bool range = is(a, "in", 2), mark = has_mark(a);
    if (range && cetta_set_read(n, terms, a->expr.elems[2], &set, culprit))
        return CETTA_READ_NO_RANGE;
    *culprit = a = range || mark ? cetta_term_open(terms, a->expr.elems[1]) : a;
    if (a->kind == ATOM_VAR)
        return range || mark || !terms->bare || terms->bare(terms->context, a) ? CETTA_READ : CETTA_READ_NO_MARK;
    if (!cetta_end_read(a, &value))
        return range || mark ? CETTA_READ_NO_INTEGER : CETTA_READ_NO_FORMULA;
    return range || !value || value == cetta_small(1) ? CETTA_READ : CETTA_READ_NO_FORMULA;
}
CettaReadSays cetta_formula_read(CettaIntegers *n, const CettaLawTerms *terms, Atom *term, CettaReading *out,
                                 Atom **culprit) {
    Formula f = {.n = n, .terms = terms};
    CettaReadSays says = CETTA_READ;
    *out = (CettaReading){0};
    take_apart(&f, term);
    for (size_t i = 0; f.parts && !says && i != CETTA_NO_PLACE; i = f.parts[i].next)
        if (!f.parts[i].as)
            says = check(n, terms, f.parts[i].term, culprit);
    if (!says && !n->failed)
        add_formula(&f, term, out);
    return n->failed ? CETTA_READ_NO_MEMORY : says;
}

typedef struct {
    CettaIntegers *n;
    const size_t *to;
    const CettaEnd *values;
    const CettaLawTerms *terms;
    const CettaIntegerSet *const *known;
    Atom *const *names;
} Change;
static Atom *moved_unknown(Arena *arena, Atom *v, void *context) {
    const Change *c = context;
    size_t place = place_of(v->var_id);
    return c->to[place] == CETTA_NO_PLACE ? cetta_end_atom(c->n, c->values[place]) : unknown(arena, c->to[place]);
}
static Atom *named_unknown(Arena *arena, Atom *v, void *context) {
    const Change *c = context;
    size_t place = place_of(v->var_id);
    (void)arena;
    return cetta_set_is_single(c->known[place]) ? cetta_end_atom(c->n, cetta_set_low(c->known[place]))
         : c->terms->marked                     ? compound(c->n, "#", c->names[place], NULL) : c->names[place];
}
Atom *cetta_formula_moved(CettaIntegers *n, Atom *term, const size_t *to, const CettaEnd *values) {
    Atom *moved = cetta_atom_rewrite_vars(n->arena, term, moved_unknown, &(Change){.n = n, .to = to, .values = values}, false);
    n->failed |= !moved;
    return moved;
}
Atom *cetta_formula_write(CettaIntegers *n, const CettaLawTerms *terms, const CettaLaw *law,
                          const CettaIntegerSet *const *known, Atom *const *names) {
    Change c = {.n = n, .terms = terms, .known = known, .names = names};
    return cetta_atom_rewrite_vars(n->arena, law->term, named_unknown, &c, false);
}
