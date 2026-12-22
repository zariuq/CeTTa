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
    if (d->seen > trail)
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

/* A rollback can observe only roots in its saved prefix. Once a slot
 * is newer than every such prefix, replacing its value loses no history.
 * Until then the service records a reversible change of root. */
static bool private_root(const Pl *p, size_t i) {
    const PlControl *r = &p->run;
    return i >= p->load_mark.wake.count &&
           (!r->depth || i >= r->choices[r->depth - 1].mark.wake.count) &&
           (!r->step_handler || i >= r->step_handler->mark.wake.count) &&
           (!r->snapshot || i >= r->snapshot->boundary.wake.count);
}

static bool record_delay(Pl *p, Term *goal, Term **variables, size_t n,
                         const CettaDelayGoal *existing) {
    Delays *d = &p->run.delays;
    if (existing) {
        size_t i = existing->goal->ground.ival;
        if (i >= d->mark.count)
            pl_exhausted();
        if (private_root(p, i)) {
            d->roots[i] = goal;
            return true;
        }
    }
    if (!d->service) {
        d->service = cetta_delay_service_new();
        if (!d->service)
            pl_exhausted();
        d->seen = p->run.trailed;
    }
    if (!n || n > UINT32_MAX || d->mark.count == UINT32_MAX)
        pl_exhausted();
    VarId local[4], *ids = n <= 4 ? local : pl_raw(p->heap, n * sizeof(*ids));
    for (size_t i = 0; i < n; ++i)
        ids[i] = identity(variables[i]);
    if (d->mark.count == d->capacity)
        d->roots = pl_grow(d->roots, &d->capacity, sizeof(Term *), false);
    Atom *id = atom_int(p->heap, d->mark.count);
    if (!id)
        pl_exhausted();
    bool ok = existing ? cetta_delay_revise(d->service, event(d), ids[0], existing, id)
                       : cetta_delay_suspend(d->service, event(d), CETTA_DELAY_CLIENT_PROLOG,
                                             id, ids, n, false);
    if (!ok)
        pl_exhausted();
    for (size_t i = 0; i < n; ++i)
        variables[i]->ever_watched = 1;
    d->roots[d->mark.count++] = goal;
    return true;
}

static bool suspend(Pl *p, Term *goal, Term **variables, size_t n) {
    return record_delay(p, goal, variables, n, NULL);
}

/* One suspension per variable and module. Revising its payload keeps
 * the original order of hooks. A deletion followed by a new put creates
 * a new position, and rollback restores the old one. */
static bool attribute(Term *t) {
    return has(t, "$attribute", 3);
}
/* The delay service indexes the live occurrences, newest first. The
 * payloads are query roots so the term graph and its sharing survive GC. */
typedef struct {
    const CettaDelayGoal *local[8], **items;
    uint32_t count;
} Attributes;

static void attributes(Pl *p, Term *v, Attributes *a) {
    Delays *d = &p->run.delays;
    a->items = a->local;
    uint32_t n = cetta_delay_goals_on(d->service, identity(v), a->local, 8);
    if (n == UINT32_MAX)
        pl_exhausted();
    if (n > 8) {
        a->items = pl_raw(&p->scratch, n * sizeof(*a->items));
        if (cetta_delay_goals_on(d->service, identity(v), a->items, n) != n)
            pl_exhausted();
    }
    a->count = n;
}

static Term *root(Pl *p, const CettaDelayGoal *item) {
    Delays *d = &p->run.delays;
    size_t i = item->goal->ground.ival;
    if (i >= d->mark.count)
        pl_exhausted();
    return d->roots[i];
}

static bool watched(Pl *p, Term *v) {
    return pl_tag(v) == VARIABLE && v->ever_watched &&
           cetta_delay_watches(p->run.delays.service, identity(v));
}

static const CettaDelayGoal *lookup(Pl *p, Term *v, Name key) {
    ArenaMark m = arena_mark(&p->scratch);
    Attributes a;
    attributes(p, v, &a);
    const CettaDelayGoal *found = NULL;
    for (uint32_t i = 0; i < a.count; ++i) {
        Term *t = root(p, a.items[i]);
        if (attribute(t) && pl_name(arg(t, 1)) == key) {
            found = a.items[i];
            break;
        }
    }
    arena_reset(&p->scratch, m);
    return found;
}

static bool store_attribute(Pl *p, Term *v, Term *module, Term *value, bool append) {
    bool first = !watched(p, v);
    const CettaDelayGoal *existing = first ? NULL : lookup(p, v, pl_name(module));
    if (!value) {
        Delays *d = &p->run.delays;
        if (existing && !cetta_delay_revise(d->service, event(d), identity(v), existing, NULL))
            pl_exhausted();
        return true;
    }
    if (append && existing)
        value = binary(p, "$and", arg(root(p, existing), 2), value);
    if (first)
        v = pl_attribute_variable(p, v);
    Term *entry = functor(p, "$attribute", 3);
    *pl_arg_slot(entry, 0) = v;
    *pl_arg_slot(entry, 1) = module;
    *pl_arg_slot(entry, 2) = value;
    return record_delay(p, entry, &v, 1, existing);
}

static bool put_attribute(Pl *p, Term *v, Term *module, Term *value) {
    return store_attribute(p, v, module, value, false);
}

static bool freeze(Pl *p, Term *v, Term *goal) {
    return store_attribute(p, v, atom(p, "freeze"), goal, true);
}

/* Frozen goals form one attribute. Each occurrence becomes an independent
 * meta-call so a cut in one body cannot prune another body's choices. */
static Goal *thaw(Pl *p, Goal *g, Term *body, Goal *next) {
    return has(body, "$and", 2)
        ? pl_goal(p, UNFREEZE, body, next, g->handler, g->cut)
        : pl_goal(p, META, unary(p, "call", body), next, g->handler, g->cut);
}

bool pl_unfreeze(Pl *p, Goal *g, Term *t) {
    if (has(t, "$and", 2)) {
        Goal *rest = thaw(p, g, arg(t, 1), g->next);
        p->run.todo = thaw(p, g, arg(t, 0), rest);
    } else {
        Term *v = arg(t, 0), *body = arg(t, 2);
        if (pl_tag(v) == VARIABLE)
            return freeze(p, v, body);
        p->run.todo = thaw(p, g, body, g->next);
    }
    return true;
}

/* term_attvars observes a left-to-right depth-first traversal of the
 * graph, descending into each variable's values at its first occurrence.
 * copy_term/3 instead emits goals in variable order, then module order. */
static Term **attribute_variables(Pl *p, Term *term, size_t *count) {
    Term **vars = NULL, **todo = NULL;
    size_t used = 0, cap = 0, n = 0, room = 0;
    PlMap seen = {0};
    PUSH_TEMP(todo, n, room, term);
    while (n) {
        Term *v = deref(todo[--n]);
        if (pl_tag(v) == VARIABLE) {
            if (!watched(p, v) || !pl_first_visit(p, &seen, v, NULL))
                continue;
            PUSH_TEMP(vars, used, cap, v);
            Attributes a;
            attributes(p, v, &a);
            for (uint32_t i = 0; i < a.count; i++) {
                Term *t = root(p, a.items[i]);
                PUSH_TEMP(todo, n, room, attribute(t) ? arg(t, 2) : t);
            }
        } else if (pl_arity(v) && pl_first_visit(p, &seen, v, NULL)) {
            for (unsigned i = pl_arity(v); i; --i)
                PUSH_TEMP(todo, n, room, raw_arg(v, i - 1));
        }
    }
    pl_drop(todo);
    *count = used;
    return vars;
}

/* A client can also install a rational value directly with put_attr.
 * A cyclic conjunction has no finite sequence of leaves. Preserve it as
 * one graph in that case. Shared acyclic branches still contribute once
 * for each occurrence. */
static bool frozen_goals(Pl *p, Term *var, Term *body, Term ***goals, size_t *used, size_t *room) {
    typedef struct { Term *body; bool leaving; } Visit;
    Visit *todo = NULL;
    PlMap path = {0};
    size_t n = 0, cap = 0, start = *used;
    PUSH_TEMP(todo, n, cap, ((Visit){body, false}));
    while (n) {
        Visit v = todo[--n];
        if (v.leaving)
            pl_remember(p, &path, v.body, NULL);
        else if (!has(v.body, "$and", 2))
            PUSH_TEMP(*goals, *used, *room, binary(p, "freeze", var, v.body));
        else if (pl_lookup(&path, v.body)) {
            *used = start;
            pl_drop(todo);
            return false;
        } else {
            pl_remember(p, &path, v.body, v.body);
            PUSH_TEMP(todo, n, cap, ((Visit){v.body, true}));
            PUSH_TEMP(todo, n, cap, ((Visit){arg(v.body, 1), false}));
            PUSH_TEMP(todo, n, cap, ((Visit){arg(v.body, 0), false}));
        }
    }
    pl_drop(todo);
    return true;
}

static Term *residuals(Pl *p, Term *term, bool variables, bool conjunction) {
    if (!cetta_delay_watching(p->run.delays.service))
        return conjunction ? atom(p, "true") : nil(p);
    ArenaMark m = arena_mark(&p->scratch);
    size_t n, used = 0, room = 0;
    Term **vars = attribute_variables(p, term, &n), **goals = NULL;
    Term *out;
    if (variables)
        out = pl_list(p, vars, n);
    else {
        PlMap seen = {0};
        pl_sort(p, vars, n, false, false);
        for (size_t i = 0; i < n; ++i) {
            Attributes a;
            attributes(p, vars[i], &a);
            for (uint32_t j = a.count; j; --j) {
                const CettaDelayGoal *item = a.items[j - 1];
                if (item->var_len > 1 && !pl_first_visit(p, &seen, item, NULL))
                    continue;
                Term *t = root(p, item);
                if (attribute(t) && has(arg(t, 1), "freeze", 0) &&
                    frozen_goals(p, vars[i], arg(t, 2), &goals, &used, &room))
                    continue;
                Term *goal = t;
                if (attribute(t)) {
                    goal = functor(p, "put_attr", 3);
                    pl_fill(goal, 0, pl_children(t), 3);
                }
                PUSH_TEMP(goals, used, room, goal);
            }
        }
        if (conjunction) {
            used = pl_sort(p, goals, used, false, true);
            out = used ? goals[--used] : atom(p, "true");
            while (used)
                out = binary(p, ",", goals[--used], out);
        } else
            out = pl_list(p, goals, used);
        pl_drop(goals);
    }
    pl_drop(vars);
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
            if (!freeze(p, arg(t, 0), arg(t, 1))) return false;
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
        return watched(p, v);
    if (has(t, "term_attvars", 2))
        return unify(p, arg(t, 1), residuals(p, v, true, false));
    if (has(t, "frozen", 2))
        return unify(p, arg(t, 1), residuals(p, v, false, true));
    Term *module = arg(t, 1);
    bool put = has(t, "put_attr", 3), get = has(t, "get_attr", 3);
    if (pl_tag(v) != VARIABLE)
        return put ? pl_uninstantiation(p, v) : !get;
    if (!is_atom(module))
        return get && !watched(p, v) ? false : pl_type(p, "atom", module);
    if (!get)
        return put_attribute(p, v, module, put ? arg(t, 2) : NULL);
    const CettaDelayGoal *item = lookup(p, v, pl_name(module));
    return item && unify(p, arg(t, 2), arg(root(p, item), 2));
}

/* An alias to an ordinary variable transfers the attribute. When two
 * attributed variables meet, the module resolves the merge in its hook. */
static Term *attribute_hook(Pl *p, Term *t, PlMap *transferred) {
    Term *var = raw_arg(t, 0), *module = arg(t, 1);
    Term *target = deref(var), *value = arg(t, 2);
    if (pl_tag(target) == VARIABLE &&
        (pl_lookup(transferred, target) == var || !watched(p, target))) {
        put_attribute(p, target, module, value);
        pl_remember(p, transferred, deref(target), var);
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
        if (var->ever_watched && cetta_delay_watches(d->service, identity(var)) &&
            !cetta_delay_bound(d->service, event(d), identity(var)))
            pl_exhausted();
    }
    if (cetta_delay_has_woken(d->service)) {
        Goal **next = &p->run.todo;
        Goal *after = *next;
        ArenaMark saved = arena_mark(&p->scratch);
        PlMap transferred = {0};
        while (cetta_delay_has_woken(d->service)) {
            CettaDelayGoal item;
            if (!cetta_delay_take_woken(d->service, event(d), &item))
                pl_exhausted();
            Term *target = root(p, &item);
            Op op = CALL;
            if (attribute(target)) {
                if (has(arg(target, 1), "freeze", 0))
                    op = UNFREEZE;
                else if (!(target = attribute_hook(p, target, &transferred)))
                    continue;
            }
            *next = pl_goal(p, op, target, after, p->run.step_handler, p->run.depth);
            next = &(*next)->next;
        }
        arena_reset(&p->scratch, saved);
    }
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
    if (pl_tag(var) == VARIABLE) {
        Term *goal = arg(t, 1);
        if (!has(goal, ":", 2))
            goal = binary(p, ":", atom(p, "user"), goal);
        return freeze(p, var, goal);
    }
    p->run.todo = pl_goal(p, META, unary(p, "call", arg(t, 1)), g->next, g->handler, p->run.depth);
    return true;
}
