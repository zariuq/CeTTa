/* What a text is warned of when a clause of it is read. The names say which variables are
 * meant to occur once. The rest follows the ways through the body: a variable that one
 * branch or a negation has for itself, one that not every branch gives a value, and a
 * test whose outcome its arguments decide. */
#include "activation.h"

enum { SINGLETON = 2, NO_EFFECT = 16, VAR_BRANCHES = 32 };

/* A name such as _Var or __var says that the variable occurs once. One such as _var
 * is ordinary, and _ and _1 are not looked at. */
static bool marked(Name name) {
    return name[0] == '_' && (name[1] == '_' || (name[1] >= 'A' && name[1] <= 'Z'));
}
static bool ordinary(Name name) {
    return name[0] != '_' || (name[1] >= 'a' && name[1] <= 'z');
}
/* The names of the variables that occur once and do not say so, or NULL. */
Term *pl_single_names(Pl *p, const Vars *vars) {
    Term *names = NULL;
    for (size_t i = vars ? vars->len : 0; i--;)
        if (vars->items[i].uses == 1 && ordinary(vars->items[i].name))
            names = cons(p, atom(p, vars->items[i].name), names ? names : nil(p));
    return names;
}

/* PASSED counts what was met on the way to this place, where of several branches the one
 * that has most counts. DONE counts everything before this place in the text, and
 * ELSEWHERE what stands in branches that exclude it. */
typedef struct {
    Term *var;
    Name name;
    unsigned uses, passed, done, elsewhere;
    bool told;
} Seen;
typedef struct {
    Pl *p;
    Seen *vars;
    size_t n;
    int style;
    Term **about_vars, **about_tests; /* where the next warning goes */
} Look;

static int by_place(const void *a, const void *b) {
    const Term *x = ((const Seen *)a)->var, *y = ((const Seen *)b)->var;
    return x < y ? -1 : x > y;
}
static Seen *seen(const Look *k, Term *var) {
    Seen key = {.var = var};
    return bsearch(&key, k->vars, k->n, sizeof(Seen), by_place);
}
static void add(Pl *p, Term ***end, Term *warning) {
    **end = cons(p, warning, nil(p));
    *end = pl_arg_slot(**end, 1);
}
/* One of these for a variable is enough. */
static void tell(Look *k, Seen *v, Name what) {
    if (!v->told && (k->style & SINGLETON))
        add(k->p, &k->about_vars, unary(k->p, what, v->var));
    v->told = true;
}

typedef void Visit(Look *, Seen *);
static void meet_use(Look *k, Seen *v) {
    v->done++;
    if (++v->passed == 2 && marked(v->name))
        tell(k, v, "multiton");
}
static void count_use(Look *k, Seen *v) {
    (void)k;
    v->uses++;
}
static void exclude_use(Look *k, Seen *v) {
    (void)k;
    v->elsewhere++;
}
static void include_use(Look *k, Seen *v) {
    (void)k;
    v->elsewhere--;
}
static void each_use(Look *k, Term *t, Visit *visit) {
    struct {
        Term **items;
        size_t len, cap;
    } rest = {0};
    for (;;) {
        t = deref(t);
        if (pl_tag(t) == VARIABLE) {
            Seen *v = seen(k, t);
            if (v)
                visit(k, v);
        }
        for (unsigned i = pl_arity(t); i--;)
            PUSH_TEMP(rest.items, rest.len, rest.cap, arg(t, i));
        if (!rest.len)
            break;
        t = rest.items[--rest.len];
    }
    pl_drop(rest.items);
}

static bool fresh(const Look *k, Term *t) {
    const Seen *v = pl_tag(t) == VARIABLE ? seen(k, t) : NULL;
    return pl_tag(t) == VARIABLE && (!v || !v->passed);
}
/* Whether X passes the test, which its kind alone decides. */
static bool is_of(Pl *p, Name test, Term *x) {
    Tag tag = pl_tag(x);
    bool compound = pl_compound(x), variable = tag == VARIABLE;
    bool whole = tag == INTEGER || tag == PL_BIGINT;
    if (!strcmp(test, "var"))
        return variable;
    if (!strcmp(test, "nonvar"))
        return !variable;
    if (!strcmp(test, "atom"))
        return is_atom(x) && !pl_is_nil(p, x);
    if (!strcmp(test, "atomic"))
        return !variable && !compound;
    if (!strcmp(test, "compound"))
        return compound;
    if (!strcmp(test, "callable"))
        return compound || (is_atom(x) && !pl_is_nil(p, x));
    if (!strcmp(test, "integer"))
        return whole;
    if (!strcmp(test, "rational"))
        return whole || tag == PL_FRACTION;
    if (!strcmp(test, "float"))
        return tag == REAL;
    if (!strcmp(test, "number"))
        return pl_number(tag);
    return tag == PL_TEXT_STRING;
}
static bool tests_kind(Term *goal) {
    static const Name tests[] = {"var", "nonvar", "atom", "atomic", "compound", "callable",
                                 "integer", "rational", "float", "number", "string"};
    for (size_t i = 0; pl_arity(goal) == 1 && i < sizeof(tests) / sizeof(*tests); ++i)
        if (has(goal, tests[i], 1))
            return true;
    return false;
}
static void test(Look *k, Term *goal) {
    Pl *p = k->p;
    if (!(k->style & NO_EFFECT))
        return;
    if (has(goal, "==", 2) || has(goal, "\\==", 2)) {
        Term *a = deref(arg(goal, 0)), *b = deref(arg(goal, 1));
        if (pl_tag(a) != VARIABLE || pl_tag(b) != VARIABLE || (a != b && !fresh(k, a) && !fresh(k, b)))
            return;
        const Seen *x = seen(k, a), *y = seen(k, b);
        bool single = a != b && (!x || x->uses == 1 || !y || y->uses == 1), same = has(goal, "==", 2);
        add(p, &k->about_tests,
            binary(p, same ? single ? "eq_singleton" : "eq_vv" : single ? "neq_singleton" : "neq_vv", a, b));
        return;
    }
    Term *x = tests_kind(goal) ? deref(arg(goal, 0)) : NULL;
    if (!x || (pl_tag(x) == VARIABLE && !fresh(k, x)))
        return;
    Term *always = functor(p, "always", 3);
    *pl_arg_slot(always, 0) = atom(p, is_of(p, pl_name(goal), x) ? "true" : "false");
    *pl_arg_slot(always, 1) = atom(p, pl_name(goal));
    *pl_arg_slot(always, 2) = x;
    add(p, &k->about_tests, always);
}
/* What was met before a branch or a negation, and what its branches make of it. */
typedef struct {
    unsigned before, most;
    bool once, never;
} Ways;
static Ways *ways(Look *k) {
    Ways *w = pl_raw(&k->p->scratch, (k->n + 1) * sizeof(*w));
    for (size_t i = 0; i < k->n; ++i)
        w[i] = (Ways){.before = k->vars[i].passed};
    return w;
}
static void look(Look *k, Term *goal);
/* The alternatives of A ; B ; C one after the other. */
static void branches(Look *k, Term *goal) {
    Ways *w = ways(k);
    each_use(k, goal, exclude_use);
    for (bool more = true; more;) {
        goal = deref(goal);
        more = has(goal, ";", 2);
        Term *branch = more ? arg(goal, 0) : goal;
        each_use(k, branch, include_use);
        look(k, branch);
        for (size_t i = 0; i < k->n; ++i) {
            unsigned passed = k->vars[i].passed;
            w[i].once |= passed == 1;
            w[i].never |= !passed;
            w[i].most = passed > w[i].most ? passed : w[i].most;
            k->vars[i].passed = w[i].before;
        }
        goal = more ? arg(goal, 1) : goal;
    }
    for (size_t i = 0; i < k->n; ++i) {
        Seen *v = &k->vars[i];
        bool later = v->uses > v->done + v->elsewhere;
        v->passed = w[i].most;
        if (w[i].before || !w[i].most)
            continue;
        if (later && w[i].never && (k->style & VAR_BRANCHES))
            add(k->p, &k->about_vars, unary(k->p, "unbalanced_var", v->var));
        if (!later && w[i].once && ordinary(v->name))
            tell(k, v, "branch_singleton");
    }
}
static void look(Look *k, Term *goal) {
    for (;;) {
        goal = deref(goal);
        while (has(goal, ":", 2))
            goal = deref(arg(goal, 1));
        if (has(goal, ",", 2) || has(goal, "->", 2) || has(goal, "*->", 2)) {
            look(k, arg(goal, 0));
            goal = arg(goal, 1);
            continue;
        }
        if (has(goal, ";", 2)) {
            branches(k, goal);
            return;
        }
        if (has(goal, "\\+", 1)) {
            const Ways *w = ways(k);
            look(k, arg(goal, 0));
            for (size_t i = 0; i < k->n; ++i)
                if (!w[i].before && k->vars[i].passed == 1 && ordinary(k->vars[i].name))
                    tell(k, &k->vars[i], "negation_singleton");
            return;
        }
        test(k, goal);
        each_use(k, goal, meet_use);
        return;
    }
}
/* A body without branches, negations and tests leaves nothing to look for but the names. */
static bool says_more(Term *goal) {
    for (;;) {
        goal = deref(goal);
        if (has(goal, ",", 2) || has(goal, "->", 2) || has(goal, ":", 2)) {
            if (says_more(arg(goal, 0)))
                return true;
            goal = arg(goal, 1);
        } else
            return has(goal, ";", 2) || has(goal, "|", 2) || has(goal, "*->", 2) || has(goal, "\\+", 1) ||
                   has(goal, "==", 2) || has(goal, "\\==", 2) || tests_kind(goal);
    }
}
/* The warnings about CLAUSE, or NULL if there are none. */
Term *pl_clause_warnings(Pl *p, Term *clause, const Vars *vars, int style) {
    if (!vars || !(style & (SINGLETON | NO_EFFECT | VAR_BRANCHES)))
        return NULL;
    bool names = false, grammar = has(clause, "-->", 2) || has(clause, "==>", 2);
    for (size_t i = 0; i < vars->len; ++i)
        names |= vars->items[i].uses > 1 && marked(vars->items[i].name);
    bool rule = has(clause, ":-", 2) || has(clause, "=>", 2) || grammar;
    if (!names && !(rule && (says_more(arg(clause, 1)) || has(arg(clause, 0), ",", 2))))
        return NULL;
    if (grammar && !(clause = pl_expand_dcg(p, clause))) {
        p->error = NULL;
        return NULL;
    }
    ArenaMark mark = arena_mark(&p->scratch);
    Look k = {.p = p, .style = style, .vars = pl_raw(&p->scratch, (vars->len + 1) * sizeof(Seen))};
    for (size_t i = 0; i < vars->len; ++i)
        if (strcmp(vars->items[i].name, "_"))
            k.vars[k.n++] = (Seen){.var = deref(vars->items[i].var), .name = vars->items[i].name};
    qsort(k.vars, k.n, sizeof(Seen), by_place);
    Term *first = nil(p), *second = nil(p);
    k.about_vars = &first;
    k.about_tests = &second;
    each_use(&k, clause, count_use);
    Term *head = clause, *body = NULL;
    if (has(clause, ":-", 2) || has(clause, "=>", 2)) {
        head = deref(arg(clause, 0));
        body = arg(clause, 1);
    }
    if (has(clause, "=>", 2) && has(head, ",", 2)) {
        each_use(&k, arg(head, 0), meet_use);
        look(&k, arg(head, 1));
    } else
        each_use(&k, head, meet_use);
    if (body)
        look(&k, body);
    arena_reset(&p->scratch, mark);
    *k.about_vars = second;
    return pl_is_nil(p, first) ? NULL : first;
}
