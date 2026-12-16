#include "activation.h"
#include "term_canon.h"

bool pl_term_operation(Name name, unsigned arity, Op op) {
    switch (arity) {
    case 1:
        return !strcmp(name, "ground") || !strcmp(name, "acyclic_term") ||
               pl_type_test(name, VARIABLE, false) >= 0;
    case 2:
        return op == ARITHMETIC || pl_binary_term_op(op) || !strcmp(name, "subsumes_term") ||
               !strcmp(name, "term_variables") || !strcmp(name, "=..");
    case 3: return !strcmp(name, "arg") || !strcmp(name, "functor");
    default: return false;
    }
}

static Atom *resolved(Pl *p, Atom *term) {
    while (term->kind == ATOM_VAR) {
        Atom *next = pl_scan_image(p, term->var_id);
        if (!next)
            break;
        term = next;
    }
    return term;
}
static Atom *image(Pl *p, Atom *term) {
    Scan *s = p->run.scan;
    if (term->kind == ATOM_VAR)
        term = (Atom *)pl_scan_resolve(p, term);
    if (term->kind == ATOM_VAR || !atom_has_vars(term))
        return term;
    Atom *out = bindings_apply_graph(&s->search.bindings.current, &s->terms, term);
    if (!out)
        pl_exhausted();
    return out;
}
/* Inspect a single constructor. A recursive child remains a graph
 * reference, so arg/3 never unfolds a list spine. */
static Atom *open_term(Scan *s, Atom *value) {
    Atom *node = term_graph_open_compound(&s->terms, value, s->constructors);
    if (!node)
        pl_exhausted();
    return node;
}
static bool cycle(const Atom *a, void *unused) {
    (void)unused;
    const CettaTermGraphRef *ref = atom_term_graph_ref(a);
    return ref && term_graph_infinite(ref->graph, ref->node);
}
static bool unary_test(Pl *p, Name name, Atom *x) {
    if (!strcmp(name, "ground"))
        return !atom_has_vars(image(p, x));
    if (!strcmp(name, "acyclic_term")) {
        Atom *term = image(p, x);
        if (!atom_structural_has_rational(term))
            return true;
        bool complete = false;
        bool found = atom_graph_any_checked(term, cycle, NULL, NULL, SIZE_MAX, &complete);
        if (!complete)
            pl_exhausted();
        return !found;
    }
    Atom *v = open_term(p->run.scan, resolved(p, x));
    Tag tag;
    switch (v->kind) {
    case ATOM_VAR: tag = VARIABLE; break;
    case ATOM_SYMBOL:
    case ATOM_EXPR: tag = FUNCTOR; break;
    case ATOM_GROUNDED:
        if (v->ground.gkind == GV_INT)
            tag = INTEGER;
        else if (v->ground.gkind == GV_FLOAT)
            tag = REAL;
        else if (v->ground.gkind == GV_STRING)
            tag = PL_TEXT_STRING;
        else
            pl_exhausted();
        break;
    default: pl_exhausted();
    }
    return pl_type_test(name, tag, v->kind == ATOM_EXPR) > 0;
}
static bool comparison(Scan *s, Atom *a, Atom *b, bool subsumes) {
    CettaTermMatchStatus status;
    if (subsumes) {
        CettaTermMatchPair pair = {a, b};
        CettaTermMatch images;
        status = term_graph_match_compounds(&s->terms, &pair, 1, CETTA_TERM_MATCH_FORWARD,
                                            s->constructors, same_leaf, &images);
    } else
        status = term_graph_equal_compounds(a, b, s->constructors, same_leaf);
    if (status == CETTA_TERM_MATCH_OK)
        return true;
    if (status == CETTA_TERM_MATCH_MISMATCH)
        return false;
    pl_exhausted();
}

/* Record age in logical first-occurrence order. A copy opens all
 * variables and its root in one frame, including graph parameters. */
static PlFrame *inventory(Scan *s, Atom *value) {
    CettaVarMap vars;
    if (term_graph_compound_variables(value, s->constructors, &vars) != CETTA_TERM_MATCH_OK)
        pl_exhausted();
    size_t bytes = sizeof(PlFrame) + ((size_t)vars.len + 1) * sizeof(Atom *);
    if (!arena_try_reserve(&s->terms, bytes)) {
        cetta_var_map_free(&vars);
        pl_exhausted();
    }
    PlFrame *f = arena_alloc(&s->terms, bytes);
    *f = (PlFrame){.count = vars.len};
    for (uint32_t i = 0; i < vars.len; i++)
        f->slots[i] = vars.items[i].mapped_var;
    cetta_var_map_free(&vars);
    return f;
}
/* Copies and variable enumeration observe where a back edge first
 * closes. A finite prefix added to the same infinite unfolding can
 * change which free variable is encountered first. */
static Atom *ordered_image(Pl *p, Atom *input) {
    Scan *s = p->run.scan;
    Atom *value = image(p, input);
    if (s->equations && atom_structural_has_rational(value)) {
        value = cetta_unify_graph(&s->search, input, s->equations, s->constructors);
        if (!value)
            pl_exhausted();
    }
    return value;
}
static Atom *copy_value(Pl *p, Atom *input) {
    Scan *s = p->run.scan;
    Atom *value = ordered_image(p, input);
    if (!atom_has_vars(value))
        return value;
    PlFrame *f = inventory(s, value);
    f->slots[f->count] = value;
    if (!cetta_instantiate_frame_terms(&s->terms, f->slots, (size_t)f->count + 1))
        pl_exhausted();
    f->parent = s->frames;
    s->frames = f;
    return f->slots[f->count];
}
static Atom *list(Scan *s, Atom *const *items, size_t count) {
    Atom *nil = atom_symbol_id(&s->terms, s->constructors.nil);
    Atom *dot = atom_symbol_id(&s->terms, s->constructors.cell);
    while (count)
        nil = atom_expr3(&s->terms, dot, items[--count], nil);
    return nil;
}
static Term *pl_fault_culprit(Pl *p, Atom *term) {
    return pl_observe_term(p, p->run.scan->projection, term);
}
static bool type_error(Pl *p, Name type, Atom *value) {
    return pl_type(p, type, pl_fault_culprit(p, value));
}
static bool extent(Pl *p, Atom *orig, Atom *xs, size_t *n, bool *open) {
    CettaTermMatchStatus status = term_graph_compound_list(xs, p->run.scan->constructors, n, open);
    if (status == CETTA_TERM_MATCH_OK)
        return true;
    if (status == CETTA_TERM_MATCH_MISMATCH)
        return type_error(p, "list", orig);
    pl_exhausted();
}
static bool construct(Pl *p, Atom *x, Atom *name, uint64_t n, Atom *items) {
    Scan *s = p->run.scan;
    if (name->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (name->kind == ATOM_EXPR)
        return type_error(p, n ? "atom" : "atomic", name);
    if (!n)
        return meet(s, x, name, CETTA_CYCLE_CLOSE);
    if (name->kind != ATOM_SYMBOL)
        return type_error(p, "atom", name);
    if (n > PL_MAX_ARITY)
        return pl_error(p, "representation_error", "max_arity", NULL);
    Atom *term = atom_expr_builder_begin(&s->terms, n + 1);
    if (!term)
        pl_exhausted();
    term->expr.elems[0] = name;
    if (items) {
        for (size_t i = 1; i <= n; i++) {
            Atom *cons = open_term(s, resolved(p, items));
            term->expr.elems[i] = cons->expr.elems[1];
            items = cons->expr.elems[2];
        }
    } else {
        PlFrame *f = pl_raw(&s->terms, sizeof(*f) + n * sizeof(Atom *));
        *f = (PlFrame){.count = n, .parent = s->frames};
        pl_fresh_slots(s, f, 0);
        s->frames = f;
        memcpy(term->expr.elems + 1, f->slots, n * sizeof(Atom *));
    }
    return meet(s, x, atom_expr_builder_finish(&s->terms, term), CETTA_CYCLE_CLOSE);
}
static bool univ(Pl *p, Atom *x, Atom *y) {
    Scan *s = p->run.scan;
    size_t n;
    bool partial;
    Atom *xs = image(p, y);
    if (!extent(p, y, xs, &n, &partial))
        return false;
    /* Traverse the original spine for construction. Applying the
     * substitution to the elements here would lose shared roots. */
    Atom *cell = n ? open_term(s, resolved(p, y)) : NULL;
    Atom *first = n ? open_term(s, resolved(p, cell->expr.elems[1])) : NULL;
    if (x->kind == ATOM_VAR) {
        if (partial)
            return pl_instantiation(p);
        if (!n)
            return pl_domain(p, "non_empty_list", pl_fault_culprit(p, xs));
        return construct(p, x, first, n - 1, cell->expr.elems[2]);
    }
    if (n && !partial) {
        if (n == 1 && first->kind == ATOM_EXPR)
            return type_error(p, "atomic", first);
        if (n > 1 && first->kind != ATOM_VAR && first->kind != ATOM_SYMBOL)
            return type_error(p, "atom", first);
    }
    Atom *values = x->kind == ATOM_EXPR ? list(s, x->expr.elems, x->expr.len) : list(s, &x, 1);
    return meet(s, y, values, CETTA_CYCLE_CLOSE);
}
static bool functor_op(Pl *p, Atom *x, Atom *y, Atom *z) {
    Scan *s = p->run.scan;
    if (x->kind != ATOM_VAR) {
        bool compound = x->kind == ATOM_EXPR;
        Atom *name = compound ? x->expr.elems[0] : x;
        return meet(s, y, name, CETTA_CYCLE_CLOSE) &&
               meet(s, z, atom_int(&s->terms, compound ? x->expr.len - 1 : 0), CETTA_CYCLE_CLOSE);
    }
    if (y->kind == ATOM_VAR || z->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (z->kind != ATOM_GROUNDED || z->ground.gkind != GV_INT)
        return type_error(p, "integer", z);
    if (z->ground.ival < 0)
        return pl_domain(p, "not_less_than_zero", pl_fault_culprit(p, z));
    if (y->kind == ATOM_EXPR)
        return type_error(p, "atomic", y);
    return construct(p, x, y, z->ground.ival, NULL);
}
static bool argument(Pl *p, Atom *x, Atom *y, Atom *z) {
    if (x->kind == ATOM_VAR || y->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (x->kind != ATOM_GROUNDED || x->ground.gkind != GV_INT)
        return type_error(p, "integer", x);
    if (y->kind != ATOM_EXPR)
        return type_error(p, "compound", y);
    int64_t i = x->ground.ival;
    if (i < 0)
        return pl_domain(p, "not_less_than_zero", pl_fault_culprit(p, x));
    return i > 0 && (uint64_t)i < y->expr.len &&
           meet(p->run.scan, z, y->expr.elems[i], CETTA_CYCLE_CLOSE);
}

bool pl_apply_term(Pl *p, Name name, unsigned arity, Op op, Atom *const *args) {
    Scan *s = p->run.scan;
    p->context = name;
    p->context_arity = arity;
    Atom *x = args[0];
    if (arity == 1)
        return unary_test(p, name, x);
    if (op == ARITHMETIC)
        return pl_atom_arithmetic(p, name, args);
    Atom *y = args[1];
    if (op == UNIFY || op == CHECK_UNIFY)
        return meet(s, x, y, op == CHECK_UNIFY ? CETTA_CYCLE_FAIL : CETTA_CYCLE_CLOSE);
    if (op == REFUTE_UNIFY) {
        ChoicePoint before = search_context_save(&s->search);
        CettaCycleEquation *equations = s->equations;
        bool ok = meet(s, x, y, CETTA_CYCLE_CLOSE);
        s->equations = equations;
        search_context_rollback(&s->search, before);
        return !ok;
    }
    if (op == COPY_TERM)
        return meet(s, y, copy_value(p, x), CETTA_CYCLE_CLOSE);
    if (op == IDENTICAL || op == DISTINCT || !strcmp(name, "subsumes_term")) {
        Atom *a = image(p, x), *b = image(p, y);
        return comparison(s, a, b, op == CALL) != (op == DISTINCT);
    }
    if (!strcmp(name, "term_variables")) {
        size_t n;
        bool partial;
        if (!extent(p, y, image(p, y), &n, &partial))
            return false;
        PlFrame *vars = inventory(s, ordered_image(p, x));
        return meet(s, y, list(s, vars->slots, vars->count), CETTA_CYCLE_CLOSE);
    }
    Atom *a = open_term(s, resolved(p, x));
    if (arity == 2)
        return univ(p, a, y);
    Atom *b = open_term(s, resolved(p, y));
    if (!strcmp(name, "arg"))
        return argument(p, a, b, args[2]);
    return functor_op(p, a, b, open_term(s, resolved(p, args[2])));
}
