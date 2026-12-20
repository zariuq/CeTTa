#include "internal.h"
#include "delay_service.h"
#include "petta_clpfd.h"

/* A queue entry identifies a query-owned root. The root is copied with
 * the live graph, so a resumed goal keeps its original variable sharing.
 * Variable serials are unique within this queue's single activation. */
void pl_reset_delays(Pl *p, WakeMark mark, size_t trail) {
    Delays *d = &p->run.delays;
    cetta_delay_rollback(d->service, mark.events);
    d->mark = mark;
    d->seen = trail;
}
void pl_free_delays(Pl *p) {
    Delays *d = &p->run.delays;
    cetta_delay_service_free(d->service);
    free(d->roots);
    *d = (Delays){0};
}

static uint32_t event(Delays *d) {
    if (d->mark.events == UINT32_MAX)
        pl_exhausted();
    return d->mark.events++;
}
static VarId identity(Term *var) {
    return var_id_from_base(pl_variable_id(var));
}

static bool suspend(Pl *p, Term *goal, Term **variables, size_t n) {
    Delays *d = &p->run.delays;
    if (!d->service) {
        d->service = cetta_delay_service_new();
        if (!d->service)
            pl_exhausted();
        d->seen = p->run.trailed;
    }
    if (!n || n > UINT32_MAX || d->mark.count == UINT32_MAX)
        pl_exhausted();
    VarId *ids = pl_raw(p->heap, n * sizeof(*ids));
    for (size_t i = 0; i < n; ++i)
        ids[i] = identity(variables[i]);
    if (d->mark.count == d->capacity)
        d->roots = pl_grow(d->roots, &d->capacity, sizeof(Term *), false);
    Atom *id = atom_int(p->heap, d->mark.count);
    if (!id ||
        !cetta_delay_suspend(d->service, event(d), CETTA_DELAY_CLIENT_PROLOG, id, ids, n, false))
        pl_exhausted();
    d->roots[d->mark.count++] = goal;
    return true;
}

/* Keep updates in the same rewindable history as suspended goals. Each
 * entry retains the original variable (even after binding), the module
 * and optionally a value. A two-field entry hides an earlier value.
 * The delay index returns a variable's entries newest first. */
static bool attribute(Term *t) {
    return has(t, "$attribute", 3) || has(t, "$attribute", 2);
}
typedef struct {
    Term **vars, **goals;
    size_t count, capacity, used;
    bool *observed;
} Residuals;

static Term *attributes(Pl *p, Term *v, Name key, Residuals *residuals) {
    Delays *d = &p->run.delays;
    if (pl_tag(v) != VARIABLE || !d->service)
        return NULL;
    const CettaDelayGoal *local[8], **items = local;
    VarId id = identity(v);
    uint32_t n = cetta_delay_goals_on(d->service, id, local, 8);
    if (!n)
        return NULL;
    if (n == UINT32_MAX)
        pl_exhausted();
    ArenaMark m = arena_mark(&p->scratch);
    if (n > 8) {
        items = pl_raw(&p->scratch, n * sizeof(*items));
        if (cetta_delay_goals_on(d->service, id, items, n) != n)
            pl_exhausted();
    }
    PlMap visited = {0};
    Term *result = NULL;
    for (uint32_t i = 0; i < n; ++i) {
        uint32_t index = items[i]->goal->ground.ival;
        Term *t = d->roots[index];
        bool attr = attribute(t);
        if (attr) {
            Name module = pl_name(arg(t, 1));
            if (key) {
                if (module != key)
                    continue;
                if (pl_arity(t) == 3)
                    result = arg(t, 2);
                break;
            }
            if (pl_lookup(&visited, module))
                continue;
            pl_remember(p, &visited, module, t);
            if (pl_arity(t) != 3)
                continue;
        } else if (key)
            continue;
        result = t;
        if (!residuals)
            break;
        /* One constraint can be indexed by several of its variables. */
        if (residuals->observed[index])
            continue;
        residuals->observed[index] = true;
        if (residuals->goals) {
            Term *goal = t;
            if (attr) {
                goal = functor(p, "put_attr", 3);
                pl_fill(goal, 0, pl_children(t), 3);
            } else if (has(t, "freeze", 2) && !has(arg(t, 1), ":", 2))
                goal = binary(p, "freeze", v, binary(p, ":", atom(p, "user"), arg(t, 1)));
            residuals->goals[residuals->used++] = goal;
        }
        size_t count;
        Term **vars = pl_vars(p, attr ? arg(t, 2) : t, NULL, &count);
        for (size_t j = 0; j < count; ++j)
            PUSH_TEMP(residuals->vars, residuals->count, residuals->capacity, vars[j]);
        pl_drop(vars);
    }
    arena_reset(&p->scratch, m);
    return result;
}

static bool put_attribute(Pl *p, Term *v, Term *module, Term *value) {
    Term *entry = functor(p, "$attribute", value ? 3 : 2);
    *pl_arg_slot(entry, 0) = v;
    *pl_arg_slot(entry, 1) = module;
    if (value)
        *pl_arg_slot(entry, 2) = value;
    return suspend(p, entry, &v, 1);
}

/* Traverse the closure under attributes. A copy carries the source and
 * its residual goals through one renaming, so even variables shared with
 * another attribute and back edges are preserved. */
static Term *residuals(Pl *p, Term *term, bool variables, bool conjunction) {
    Delays *d = &p->run.delays;
    if (!d->service)
        return conjunction ? atom(p, "true") : nil(p);
    ArenaMark m = arena_mark(&p->scratch);
    PlMap seen = {0};
    Residuals r = {.observed = pl_alloc(&p->scratch, d->mark.count * sizeof(bool))};
    r.vars = pl_vars(p, term, NULL, &r.count);
    r.capacity = r.count;
    if (!variables)
        r.goals = pl_raw(&p->scratch, d->mark.count * sizeof(*r.goals));
    size_t used = 0;
    for (size_t i = 0; i < r.count; ++i) {
        Term *var = r.vars[i];
        if (pl_lookup(&seen, var))
            continue;
        pl_remember(p, &seen, var, var);
        size_t start = r.used;
        if (attributes(p, var, NULL, &r))
            r.vars[used++] = var;
        if (!conjunction)
            for (size_t j = r.used; j > start + 1; start++) {
                Term *swap = r.goals[--j];
                r.goals[j] = r.goals[start];
                r.goals[start] = swap;
            }
    }
    Term *out;
    if (conjunction) {
        out = r.used ? r.goals[--r.used] : atom(p, "true");
        while (r.used)
            out = binary(p, ",", r.goals[--r.used], out);
    } else
        out = variables ? pl_list(p, r.vars, used) : pl_list(p, r.goals, r.used);
    pl_drop(r.vars);
    arena_reset(&p->scratch, m);
    return out;
}

Term *pl_residuals(Pl *p, Term *term) {
    return residuals(p, term, false, false);
}

/* Disequality is decided when equality is forced or impossible.
 * A trial unification changes neither the caller nor its wake queue. */
bool pl_dif(Pl *p, Term *t) {
    Term *x = arg(t, 0), *y = arg(t, 1);
    if (!pl_compare(p, x, y))
        return false;
    Mark before = mark(p);
    bool possible = unify(p, x, y);
    pl_reset(p, before);
    if (!possible) return true;
    size_t n;
    Term **vars = pl_vars(p, t, NULL, &n);
    bool ok = n && suspend(p, t, vars, n);
    pl_drop(vars);
    return ok;
}

bool pl_copy_attributes(Pl *p, Term *from, Term *to, Term *goals) {
    Term *list = residuals(p, from, false, false);
    Term *pair = pl_copy(p, p->heap, binary(p, "-", from, list), false);
    list = arg(pair, 1);
    if (goals)
        return unify(p, to, arg(pair, 0)) && unify(p, goals, list);
    while (pl_is_cell(p, list)) {
        Term *t = arg(list, 0);
        if (has(t, "put_attr", 3)) {
            if (!put_attribute(p, arg(t, 0), arg(t, 1), arg(t, 2))) return false;
        } else if (has(t, "freeze", 2)) {
            Term *var = arg(t, 0);
            if (!suspend(p, t, &var, 1)) return false;
        } else if (has(t, "dif", 2)) {
            if (!pl_dif(p, t)) return false;
        } else if (!pl_constraint(p, t))
            return false;
        list = arg(list, 1);
    }
    return unify(p, to, arg(pair, 0));
}

bool pl_attribute(Pl *p, Term *t) {
    Term *v = arg(t, 0);
    if (has(t, "del_attrs", 1)) {
        Delays *d = &p->run.delays;
        if (pl_tag(v) == VARIABLE && d->service &&
            !cetta_delay_unwatch(d->service, event(d), identity(v)))
            pl_exhausted();
        return true;
    }
    if (has(t, "attvar", 1))
        return attributes(p, v, NULL, NULL) != NULL;
    if (has(t, "term_attvars", 2))
        return unify(p, arg(t, 1), residuals(p, v, true, false));
    if (has(t, "frozen", 2))
        return unify(p, arg(t, 1), residuals(p, v, false, true));
    Term *module = arg(t, 1);
    bool put = has(t, "put_attr", 3), get = has(t, "get_attr", 3);
    if (pl_tag(v) != VARIABLE)
        return put ? pl_uninstantiation(p, v) : !get;
    if (!is_atom(module))
        return get && !attributes(p, v, NULL, NULL) ? false
                                                                : pl_type(p, "atom", module);
    if (put)
        return put_attribute(p, v, module, arg(t, 2));
    Term *value = attributes(p, v, pl_name(module), NULL);
    if (get)
        return value && unify(p, arg(t, 2), value);
    return !value || put_attribute(p, v, module, NULL);
}

/* An alias to an ordinary variable transfers the attribute. When two
 * attributed variables meet, the module resolves the merge in its hook. */
static Term *attribute_hook(Pl *p, size_t index, size_t limit, PlMap *transferred) {
    Delays *d = &p->run.delays;
    Term *t = d->roots[index], *var = raw_arg(t, 0), *module = arg(t, 1);
    if (pl_arity(t) == 2)
        return NULL;
    for (size_t j = index + 1; j < limit; ++j) {
        Term *later = d->roots[j];
        if (attribute(later) && raw_arg(later, 0) == var &&
            pl_name(arg(later, 1)) == pl_name(module))
            return NULL;
    }
    Term *target = deref(var), *value = arg(t, 2);
    if (pl_tag(target) == VARIABLE &&
        (pl_lookup(transferred, target) == var || !attributes(p, target, NULL, NULL))) {
        pl_remember(p, transferred, target, var);
        put_attribute(p, target, module, value);
        return NULL;
    }
    return binary(p, ":", module, binary(p, "attr_unify_hook", value, target));
}

/* Observe completed binding steps. Trial unifications for subsumption
 * and handler selection have already released their temporary trail. */
void pl_wake(Pl *p) {
    Delays *d = &p->run.delays;
    while (d->seen < p->run.trailed) {
        Term *var = p->run.trail[d->seen++];
        if (cetta_delay_watches(d->service, identity(var)) &&
            !cetta_delay_bound(d->service, event(d), identity(var)))
            pl_exhausted();
    }
    Goal **next = &p->run.todo;
    Goal *after = *next;
    ArenaMark saved = arena_mark(&p->scratch);
    PlMap transferred = {0};
    size_t limit = d->mark.count;
    while (cetta_delay_has_woken(d->service)) {
        CettaDelayGoal item;
        if (!cetta_delay_take_woken(d->service, event(d), &item))
            pl_exhausted();
        size_t i = item.goal->ground.ival;
        if (i >= d->mark.count)
            pl_exhausted();
        Term *target = d->roots[i];
        if (attribute(target) && !(target = attribute_hook(p, i, limit, &transferred)))
            continue;
        *next = pl_goal(p, CALL, target, after, p->run.step_handler, p->run.depth);
        next = &(*next)->next;
    }
    arena_reset(&p->scratch, saved);
    if (!p->run.depth && !p->run.step_handler && !cetta_delay_watching(d->service))
        pl_free_delays(p);
}

static Atom *side(Pl *p, Term *t, unsigned depth) {
    if (depth > 512) {
        pl_error(p, "resource_error", "term_depth", NULL);
        return NULL;
    }
    if (pl_tag(t) == VARIABLE)
        return atom_var_with_id(p->heap, "_", identity(t));
    if (pl_tag(t) == INTEGER || pl_tag(t) == PL_BIGINT)
        return pl_capture_term(p, t, p->heap);
    unsigned n = pl_arity(t);
    if (!n || n > 2 ||
        !(has(t, "+", n) || has(t, "-", n) || has(t, "*", 2) || has(t, "//", 2) ||
          has(t, "mod", 2) || has(t, "div", 2) || has(t, "min", 2) || has(t, "max", 2))) {
        pl_domain(p, "clpfd_expression", t);
        return NULL;
    }
    Atom *x = side(p, arg(t, 0), depth + 1);
    Atom *y = x && n == 2 ? side(p, arg(t, 1), depth + 1) : NULL;
    if (!x || (n == 2 && !y))
        return NULL;
    Atom *op = atom_symbol(p->heap, pl_name(t));
    Atom *body = y ? atom_expr3(p->heap, op, x, y) : atom_expr2(p->heap, op, x);
    return body ? atom_petta_prolog_compound(p->heap, body) : NULL;
}

bool pl_constraint(Pl *p, Term *call) {
    Term *goal = arg(call, 0);
    if (pl_arity(goal) != 2 || !pl_acyclic(p, goal))
        return pl_domain(p, "clpfd_expression", goal);
    Atom *x = side(p, arg(goal, 0), 0);
    Atom *y = x ? side(p, arg(goal, 1), 0) : NULL;
    if (!y) {
        if (p->error)
            return false;
        pl_exhausted();
    }
    Atom *form = atom_expr3(p->heap, atom_symbol(p->heap, pl_name(goal)), x, y);
    PettaClpfdDecision decision;
    if (!form)
        pl_exhausted();
    if (!petta_clpfd_is_relation_goal(form))
        return pl_domain(p, "clpfd_expression", goal);
    if (!petta_clpfd_decide(p->heap, form, &decision))
        pl_exhausted();
    switch (decision.kind) {
    case PETTA_CLPFD_HOLDS: return true;
    case PETTA_CLPFD_FAILS: return false;
    case PETTA_CLPFD_RAISES: return pl_error(p, "evaluation_error", "int_overflow", NULL);
    case PETTA_CLPFD_BINDS:
    case PETTA_CLPFD_RESIDUAL: break;
    }
    size_t n;
    Term **vars = pl_vars(p, goal, NULL, &n);
    bool ok = false;
    if (decision.kind == PETTA_CLPFD_RESIDUAL)
        ok = suspend(p, call, vars, n);
    else
        for (size_t i = 0; i < n; ++i)
            if (var_id_eq(identity(vars[i]), decision.variable->var_id)) {
                Atom *value = decision.value;
                Term *right = value->ground.gkind == GV_INT ? integer(p, value->ground.ival)
                                                            : pl_owned_leaf(p, value);
                ok = unify(p, vars[i], right);
                break;
            }
    pl_drop(vars);
    return ok;
}

bool pl_freeze(Pl *p, Goal *g, Term *t) {
    Term *var = arg(t, 0);
    if (pl_tag(var) == VARIABLE)
        return suspend(p, t, &var, 1);
    p->run.todo = pl_goal(p, META, unary(p, "call", arg(t, 1)), g->next, g->handler, p->run.depth);
    return true;
}
