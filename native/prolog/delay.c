#include <assert.h>

#include "activation.h"
#include "answer_index.h"
#include "delay_service.h"
#include "library_csp.h"
#include "integer_laws.h"
#include "term_canon.h"

static bool named(const Atom *a, Name name, unsigned arity) {
    return a->kind == ATOM_EXPR && a->expr.len == arity + 1 &&
           atom_is_symbol(a->expr.elems[0], name);
}
static Atom *field(const Atom *a, unsigned i) {
    return a->expr.elems[i + 1];
}

/* Attributed variables and goals that wait for a variable. The service
 * knows which variables each one waits for, and undoes its own changes.
 * What waits belongs to the query and has a place in ATOMS. An attribute
 * is '$attribute'(Var, Module, Value), and everything else is a goal to run
 * again. What is known about integers belongs to the service itself: cells,
 * which look like an attribute of the module clpfd, and laws about them. */
static bool is_cell(const CettaDelayGoal *item) {
    return item->client == CETTA_DELAY_CLIENT_SET;
}
static bool is_law(const CettaDelayGoal *item) {
    return item->client == CETTA_DELAY_CLIENT_LAW;
}
static void wait_for(Pl *p, size_t slot, const VarId *vars, size_t n, uint64_t event) {
    ArenaMark before = arena_mark(&p->scratch);
    Atom *id = atom_int(&p->scratch, slot);
    unsigned views = CETTA_SEES_BINDING;
    if (p->run.delays.waits[slot].knows)
        views |= CETTA_SEES_ANY | CETTA_SEES_SAME;
    if (!id || !cetta_delay_observe(p->run.delays.service, event, CETTA_DELAY_CLIENT_PROLOG, id, vars, n, views))
        pl_exhausted();
    arena_reset(&p->scratch, before);
}
static bool enter_again(Pl *p, Atom *value, const VarId *vars, size_t n, uint64_t event);
void pl_reset_delays(Pl *p, WakeMark mark) {
    Delays *d = &p->run.delays;
    size_t end = d->lasts ? d->mark.count : 0;
    cetta_delay_rollback(d->service, mark.events + 1);
    d->mark = mark;
    for (size_t i = mark.count; i < end; ++i) {
        PlWait w = d->waits[i];
        if (!w.vars)
            continue;
        size_t at = d->mark.count++;
        if (w.event <= mark.events)
            continue;
        /* This needs no more room than the rollback has released. */
        w.first = at;
        w.event = mark.events;
        d->atoms[at] = d->atoms[i];
        d->waits[at] = w;
        if (!enter_again(p, d->atoms[at], w.vars, w.count, w.event))
            wait_for(p, at, w.vars, w.count, w.event);
    }
    if (d->observed > mark.count)
        d->observed = mark.count;
}
void pl_release_delays(Delays *d) {
    cetta_delay_service_free(d->service);
    free(d->atoms);
    free(d->waits);
    *d = (Delays){0};
}
void pl_free_delays(Pl *p) {
    pl_release_delays(&p->run.delays);
}

static uint64_t event(Delays *d) {
    return ++d->mark.events;
}

/* A rollback can observe only the atoms in its saved prefix. Once a slot
 * is newer than every such prefix, replacing its atom loses no history.
 * Until then the service records a reversible change of it. */
static bool private_slot(const Pl *p, size_t i) {
    const PlControl *r = &p->run;
    return !r->delays.waits[i].vars && i >= p->load_mark.wake.count && i >= r->delays.observed &&
           (!r->depth || i >= r->choices[r->depth - 1].mark.wake.count) &&
           (!r->step_handler || i >= r->step_handler->mark.wake.count) &&
           (!r->snapshot || i >= r->snapshot->boundary.wake.count);
}

/* A run of the laws comes in slices of so many looks. Signals and limits are
 * looked at in between. */
enum { SLICE = 1 << 14 };
static VarId fresh_place(void *engine);
static CettaDelayService *service_of(Pl *p) {
    Delays *d = &p->run.delays;
    if (!d->service) {
        d->service = cetta_delay_service_new();
        if (!d->service)
            pl_exhausted();
        cetta_delay_set_client(d->service, fresh_place, p);
        cetta_delay_set_slice(d->service, SLICE);
        p->run.scan->woken =
            bindings_builder_write_mark(search_context_builder(&p->run.scan->search));
    }
    return d->service;
}
static size_t new_slot(Pl *p, Atom *value) {
    Delays *d = &p->run.delays;
    if (d->mark.count == d->capacity) {
        size_t room = d->capacity;
        d->waits = pl_grow(d->waits, &room, sizeof(PlWait), false);
        d->atoms = pl_grow(d->atoms, &d->capacity, sizeof(Atom *), false);
    }
    d->atoms[d->mark.count] = value;
    return d->mark.count++;
}
/* A goal of the library clpfd is a propagator. It waits for a change of what is
 * known about a variable, or for its value if this is no integer. */
static bool is_propagator(Pl *p, const Atom *t) {
    return named(t, ":", 2) && atom_is_symbol(pl_scan_resolve(p, field(t, 0)), "clpfd");
}
static void record_delay(Pl *p, Atom *value, const VarId *vars, size_t n,
                         const CettaDelayGoal *existing) {
    Delays *d = &p->run.delays;
    if (existing) {
        size_t i = existing->goal->ground.ival;
        if (i >= d->mark.count)
            pl_exhausted();
        if (private_slot(p, i)) {
            d->atoms[i] = value;
            return;
        }
    }
    (void)service_of(p);
    if (!n || n > UINT32_MAX)
        pl_exhausted();
    size_t at = new_slot(p, value);
    if (!existing) {
        d->waits[at] = (PlWait){.first = at, .event = event(d), .knows = is_propagator(p, value)};
        wait_for(p, at, vars, n, d->mark.events);
        return;
    }
    d->waits[at] = d->waits[existing->goal->ground.ival];
    d->waits[at].vars = NULL;
    ArenaMark before = arena_mark(&p->scratch);
    Atom *id = atom_int(&p->scratch, at);
    if (!id || !cetta_delay_revise(d->service, event(d), vars[0], existing, id))
        pl_exhausted();
    arena_reset(&p->scratch, before);
}

/* The delay service indexes the live occurrences, newest first. */
typedef struct {
    const CettaDelayGoal *local[8], **items;
    uint32_t count;
} Attributes;

static void attributes(Pl *p, VarId v, Attributes *a) {
    Delays *d = &p->run.delays;
    a->items = a->local;
    uint32_t n = cetta_delay_goals_on(d->service, v, a->local, 8);
    if (n == UINT32_MAX)
        pl_exhausted();
    if (n > 8) {
        a->items = pl_raw(&p->scratch, n * sizeof(*a->items));
        if (cetta_delay_goals_on(d->service, v, a->items, n) != n)
            pl_exhausted();
    }
    a->count = n;
}

static Atom *make(Pl *p, Name name, Atom *x, Atom *y, Atom *z);
static Atom *open_expression(void *engine, Atom *);
static Atom *fresh_unknown(void *engine);
static Atom *name_of(Pl *p, VarId id) {
    Atom *v = atom_var_with_literal(&p->run.scan->terms, "_", id);
    if (!v)
        pl_exhausted();
    return v;
}
static Atom *module_of_integers(Pl *p) {
    return pl_symbol_atom(p, "clpfd");
}
static Atom *end_atom(Pl *p, CettaEnd a) {
    CettaIntegers n = {&p->run.scan->terms, false};
    Atom *atom = cetta_end_atom(&n, a);
    if (!atom)
        pl_exhausted();
    return atom;
}
/* A set is a list of pairs Low-High, as library(fdset) has it. */
static Atom *set_list(Pl *p, const CettaIntegerSet *set) {
    ArenaMark before = arena_mark(&p->scratch);
    Atom **items = pl_raw(&p->scratch, (set->count + 1) * sizeof(*items));
    for (size_t i = 0; i < set->count; ++i)
        items[i] = make(p, "-", end_atom(p, set->at[i].low), end_atom(p, set->at[i].high), NULL);
    Atom *list = pl_atom_list(p, items, set->count, NULL);
    arena_reset(&p->scratch, before);
    return list;
}
static Atom *written(void *context, const char *name, Atom *const *args, size_t n) {
    return make(context, name, args[0], n > 1 ? args[1] : NULL, NULL);
}
/* What a cell or a law says, as a goal that a program can state. */
static Atom *written_list(void *context, Atom *const *items, size_t count) {
    return pl_atom_list(context, items, count, NULL);
}
static Atom *said(Pl *p, const CettaDelayGoal *item, bool marked) {
    const CettaLawTerms terms = {.context = p, .compound = written, .list = written_list, .marked = marked};
    CettaIntegers n = {&p->run.scan->terms, false};
    Atom *goal = cetta_delay_statement(p->run.delays.service, item, &n, &terms);
    if (!goal || n.failed)
        pl_exhausted();
    return goal;
}
static Atom *statement(Pl *p, const CettaDelayGoal *item) {
    return make(p, ":", module_of_integers(p), said(p, item, pl_is_flag_true(p, "clpfd_monotonic")), NULL);
}
static Atom *held(Pl *p, const CettaDelayGoal *item) {
    Delays *d = &p->run.delays;
    if (is_cell(item))
        return make(p, "$attribute", name_of(p, item->vars[0]), module_of_integers(p), set_list(p, item->set));
    if (is_law(item))
        return statement(p, item);
    size_t i = item->goal->ground.ival;
    if (i >= d->mark.count)
        pl_exhausted();
    return d->atoms[i];
}

static Atom *make(Pl *p, Name name, Atom *x, Atom *y, Atom *z) {
    SymbolId id = symbol_try_intern_cstr(p->symbols, name);
    Atom *parts[] = {id ? atom_symbol_canonical(id) : NULL, x, y, z};
    Atom *out = parts[0] && x ? atom_expr(&p->run.scan->terms, parts, z ? 4 : y ? 3 : 2) : parts[0];
    if (!out)
        pl_exhausted();
    return out;
}
static bool attribution(const Atom *a) {
    return named(a, "$attribute", 3);
}
bool pl_waits(const Pl *p) {
    return cetta_delay_watching(p->run.delays.service);
}
bool pl_is_awaited(const Pl *p, const Atom *v) {
    return v->kind == ATOM_VAR && cetta_delay_concerns(p->run.delays.service, v->var_id);
}
static Term *culprit(Pl *p, Atom *a) {
    return pl_observe_term(p, p->run.scan->projection, a);
}
static void suspend_atom(Pl *p, Atom *value, Atom *const *vars, size_t n,
                         const CettaDelayGoal *existing) {
    ArenaMark before = arena_mark(&p->scratch);
    VarId local[4], *ids = n <= 4 ? local : pl_raw(&p->scratch, n * sizeof(*ids));
    for (size_t i = 0; i < n; ++i)
        ids[i] = vars[i]->var_id;
    record_delay(p, value, ids, n, existing);
    arena_reset(&p->scratch, before);
}
PlFrame *pl_own_place(Scan *s, PlFrame *parent, Atom *own) {
    PlFrame *f = pl_raw(&s->terms, sizeof(*f) + sizeof(Atom *));
    s->own_places = true;
    *f = (PlFrame){.parent = parent, .delivery = PL_OWN_PLACE};
    f->slots[0] = own;
    return f;
}
static void refer(Pl *p, Atom *from, Atom *to) {
    if (!bindings_builder_add_var_fresh(search_context_builder(&p->run.scan->search), from, to))
        pl_exhausted();
}
/* A first attribute gives a variable a new place in standard order. The
 * plain variable refers to it from then on. The new one is never an argument
 * that can be assigned. It cannot lose its value within a branch, so older
 * variables can refer to it. */
static Atom *new_place(Pl *p) {
    Scan *s = p->run.scan;
    if (pl_assigns(p))
        return pl_field(s, &s->terms, pl_new_fields(s, 1));
    PlFrame *f = s->frames = pl_own_place(s, s->frames, NULL);
    f->count = 1;
    pl_fresh_slots(s, f, 0);
    return f->slots[0];
}
static VarId fresh_place(void *engine) {
    return new_place(engine)->var_id;
}
static Atom *attribute_place(Pl *p, Atom *plain) {
    if (pl_assigns(p))
        plain = pl_settle(p, plain);
    Atom *own = new_place(p);
    refer(p, plain, own);
    return own;
}
/* ---- What is known about integers, in the lists of what waits ---- */

static bool read_end(Atom *a, CettaEnd *end) {
    bool low = atom_is_symbol(a, "inf");
    if (!low && !atom_is_symbol(a, "sup"))
        return cetta_end_read(a, end);
    *end = low ? CETTA_INF : CETTA_SUP;
    return true;
}
/* The set that LIST has in the form of set_list(), or NULL. */
static const CettaIntegerSet *read_set(Pl *p, Atom *list, CettaIntegers *n) {
    PlListWalk items = pl_walk_list(list);
    if (pl_list_end(p, &items) != PL_LIST_END)
        return NULL;
    CettaInterval *parts = pl_raw(n->arena, (items.count + 1) * sizeof(*parts));
    size_t count = 0;
    Atom *item;
    for (items = pl_walk_list(list); pl_next_item(p, &items, &item) == PL_ITEM; ++count) {
        Atom *pair = pl_open_term(p->run.scan, pl_scan_resolve(p, item));
        if (!named(pair, "-", 2) || !read_end(pl_scan_resolve(p, field(pair, 0)), &parts[count].low) ||
            !read_end(pl_scan_resolve(p, field(pair, 1)), &parts[count].high))
            return NULL;
    }
    const CettaIntegerSet *set = cetta_set_of(n, parts, count);
    if (n->failed)
        pl_exhausted();
    return set;
}
static bool is_integers(Atom *module) {
    return atom_is_symbol(module, "clpfd");
}
/* The law of ITEM about its open variables, as '$law'(Row), or for a formula as
 * '$law'(Formula). ON gets the variables. A copy of it is a law about the copies. */
static Atom *law_row(Pl *p, const CettaDelayGoal *item, Atom ***on, uint32_t *count) {
    CettaIntegers n = {&p->scratch, false};
    size_t *from = pl_raw(&p->scratch, (item->var_len + 1) * sizeof(*from));
    CettaLaw law;
    if (!cetta_delay_law(p->run.delays.service, item, &n, &law, from) || law.count > UINT32_MAX)
        pl_exhausted();
    *on = pl_raw(&p->scratch, (law.count + 1) * sizeof(**on));
    for (size_t i = 0; i < law.count; ++i)
        (*on)[i] = name_of(p, item->vars[from[i]]);
    *count = (uint32_t)law.count;
    if (law.kind == CETTA_LAW_FORMULA)
        return make(p, "$law", said(p, item, false), NULL, NULL);
    size_t size = cetta_law_size(&law);
    CettaEnd *row = pl_raw(&p->scratch, size * sizeof(*row));
    Atom **numbers = pl_raw(&p->scratch, size * sizeof(*numbers));
    cetta_law_to_numbers(&law, row);
    for (size_t i = 0; i < size; ++i)
        numbers[i] = end_atom(p, row[i]);
    return make(p, "$law", pl_atom_list(p, numbers, size, NULL), NULL, NULL);
}
/* R gets the LAW, whose places stand for the terms ON, variables or integers. Two
 * of them can be the same variable. False with an error if one is neither. */
static bool about(Pl *p, const CettaLaw *law, Atom *const *on, CettaReading *r) {
    CettaIntegers n = {&p->scratch, false};
    size_t room = law->count + 1;
    const CettaIntegerSet **known = pl_raw(&p->scratch, room * sizeof(*known));
    CettaLawVariable *variables = pl_raw(&p->scratch, room * sizeof(*variables));
    CettaLawOver *one = pl_raw(&p->scratch, sizeof(*one));
    size_t *from = pl_raw(&p->scratch, room * sizeof(*from)), *same = pl_raw(&p->scratch, room * sizeof(*same));
    size_t *first = pl_raw(&p->scratch, room * sizeof(*first));
    for (size_t i = 0; i < law->count; ++i) {
        CettaEnd value;
        known[i] = cetta_all_integers;
        if (on[i]->kind == ATOM_VAR)
            continue;
        if (!cetta_end_read(on[i], &value))
            return pl_type(p, "integer", culprit(p, on[i]));
        known[i] = cetta_set_interval(&n, value, value);
    }
    CettaLaw folded;
    if (!cetta_law_fold(&n, law, known, &folded, from))
        pl_exhausted();
    CettaVarMap seen = {0};
    PlVarScope scope;
    pl_guard_vars(&scope, &seen);
    for (size_t i = 0; i < folded.count; ++i) {
        Atom *v = on[from[i]];
        size_t at = cetta_var_map_position(&seen, v->var_id);
        if (at == SIZE_MAX) {
            first[at = seen.len] = i;
            if (!cetta_var_map_add(&seen, v->var_id, v))
                pl_exhausted();
        }
        variables[i] = (CettaLawVariable){.id = v->var_id, .atom = v};
        same[i] = first[at];
    }
    pl_close_vars(&scope);
    if (!cetta_law_unite(&n, &folded, same, &one->law, from))
        pl_exhausted();
    one->over = same;
    for (size_t i = 0; i < one->law.count; ++i) {
        variables[i] = variables[from[i]];
        same[i] = i;
    }
    *r = (CettaReading){.laws = one, .count = 1, .variables = variables, .variable_count = one->law.count};
    return true;
}
/* T is '$law'(Row) or '$law'(Formula) about the N terms ON. False if they do not fit. */
static bool enter_law(Pl *p, Atom *t, Atom *const *on, size_t n_on, uint64_t event, bool news) {
    CettaIntegers n = {&p->scratch, false};
    Atom *list = field(t, 0), *item;
    PlListWalk items = pl_walk_list(list);
    CettaReading r;
    if (pl_list_end(p, &items) == PL_LIST_END) {
        CettaEnd *row = pl_raw(&p->scratch, (items.count + 1) * sizeof(*row));
        size_t size = 0;
        for (items = pl_walk_list(list); pl_next_item(p, &items, &item) == PL_ITEM; ++size)
            if (!cetta_end_read(pl_scan_resolve(p, item), &row[size]))
                return false;
        CettaLaw law;
        if (!cetta_law_from_numbers(&n, row, size, n_on, &law) || !about(p, &law, on, &r))
            return false;
    } else {
        const CettaLawTerms terms = {.context = p, .open = open_expression, .fresh = fresh_unknown};
        if (cetta_formula_read(&n, &terms, list, &r, &item))
            return n.failed ? (pl_exhausted(), false) : false;
    }
    if (!cetta_delay_add_laws(service_of(p), event, &r, news || r.variable_count < n_on))
        pl_exhausted();
    return true;
}
/* VALUE was kept for good. If it is a cell or a law, it is so again. */
static bool enter_again(Pl *p, Atom *value, const VarId *vars, size_t count, uint64_t event) {
    bool law = named(value, "$law", 1);
    if (!law && !(attribution(value) && is_integers(field(value, 1))))
        return false;
    ArenaMark before = arena_mark(&p->scratch);
    CettaIntegers n = {&p->scratch, false};
    bool ok;
    if (law) {
        Atom **on = pl_raw(&p->scratch, (count + 1) * sizeof(*on));
        for (size_t i = 0; i < count; ++i)
            on[i] = name_of(p, vars[i]);
        ok = enter_law(p, value, on, count, event, false);
    } else {
        const CettaIntegerSet *set = read_set(p, field(value, 2), &n);
        ok = set && !cetta_delay_tell(p->run.delays.service, event, vars[0], set);
    }
    if (!ok)
        pl_exhausted();
    arena_reset(&p->scratch, before);
    return true;
}

static const CettaDelayGoal *attribute_of(Pl *p, const Atom *v, const Atom *module) {
    ArenaMark before = arena_mark(&p->scratch);
    Attributes a;
    attributes(p, v->var_id, &a);
    const CettaDelayGoal *found = NULL;
    for (uint32_t i = 0; i < a.count && !found; ++i) {
        if (is_cell(a.items[i]) || is_law(a.items[i])) {
            found = is_cell(a.items[i]) && is_integers((Atom *)module) ? a.items[i] : NULL;
            continue;
        }
        const Atom *t = held(p, a.items[i]);
        if (attribution(t) && atom_symbol_current_id(field(t, 1)) == atom_symbol_current_id(module))
            found = a.items[i];
    }
    arena_reset(&p->scratch, before);
    return found;
}
static bool unsettled(Pl *p, CettaSettled said, Atom *wrong) {
    switch (said) {
    case CETTA_NO_INTEGER: return pl_type(p, "integer", culprit(p, wrong));
    case CETTA_NO_EXPRESSION: return pl_domain(p, "clpfd_expression", culprit(p, wrong));
    case CETTA_NO_MEMORY: pl_exhausted();
    default: return false;
    }
}
static void drop_attribute(Pl *p, const Atom *v, const Atom *module) {
    Delays *d = &p->run.delays;
    const CettaDelayGoal *existing = pl_is_awaited(p, v) ? attribute_of(p, v, module) : NULL;
    if (!existing)
        return;
    /* The laws that read a cell go with it. */
    if (is_cell(existing) ? !cetta_delay_forget(d->service, event(d), v->var_id)
                          : !cetta_delay_revise(d->service, event(d), v->var_id, existing, NULL))
        pl_exhausted();
}
/* The variable V is known to be in SET. It has a place of its own from now on. */
static CettaSettled tell(Pl *p, Atom *v, const CettaIntegerSet *set) {
    CettaDelayService *service = service_of(p);
    if (!pl_is_awaited(p, v))
        v = attribute_place(p, v);
    return cetta_delay_tell(service, event(&p->run.delays), v->var_id, set);
}
static void give_attribute(Pl *p, Atom *v, Atom *module, Atom *value, bool append) {
    if (is_integers(module)) {
        ArenaMark before = arena_mark(&p->scratch);
        CettaIntegers n = {&p->scratch, false};
        const CettaIntegerSet *set = read_set(p, value, &n);
        /* Whoever gives it asks what comes of it. */
        if (set && tell(p, v, set) == CETTA_NO_MEMORY)
            pl_exhausted();
        arena_reset(&p->scratch, before);
        return;
    }
    bool first = !pl_is_awaited(p, v);
    const CettaDelayGoal *existing = first ? NULL : attribute_of(p, v, module);
    if (append && existing)
        value = make(p, "$and", field(held(p, existing), 2), value, NULL);
    if (first)
        v = attribute_place(p, v);
    suspend_atom(p, make(p, "$attribute", v, module, value), &v, 1, existing);
}

/* A frozen goal, or the conjunction of several. */
static Goal *thawed(Pl *p, Goal *g, Atom *body, Goal *next) {
    body = (Atom *)pl_scan_resolve(p, body);
    if (!named(body, "$and", 2))
        return pl_syntax_goal(p, make(p, "call", body, NULL, NULL), next, g->cut);
    Goal *both = pl_goal(p, UNFREEZE, next, g->handler, g->cut);
    both->compiled.syntax = body;
    return both;
}
/* Frozen goals form one attribute. Each occurrence becomes an independent
 * call so a cut in one body cannot prune another body's choices. */
bool pl_unfreeze(Pl *p, Goal *g) {
    Atom *t = g->compiled.syntax;
    if (named(t, "$and", 2)) {
        Goal *rest = thawed(p, g, field(t, 1), g->next);
        p->run.todo = thawed(p, g, field(t, 0), rest);
        return true;
    }
    Atom *v = pl_scan_resolve(p, field(t, 0));
    if (v->kind == ATOM_VAR)
        give_attribute(p, v, field(t, 1), field(t, 2), true);
    else
        p->run.todo = thawed(p, g, field(t, 2), g->next);
    return true;
}

typedef struct {
    Pl *p;
    VarId *vars;
    size_t count, room;
} Bound;
static bool note_bound(void *context, VarId v) {
    Bound *b = context;
    Pl *p = b->p;
    if (cetta_delay_concerns(p->run.delays.service, v))
        PUSH_TEMP(b->vars, b->count, b->room, v);
    return true;
}
static Goal *woken(Pl *p, Atom *t, Goal *next) {
    if (p->cycles == CETTA_CYCLE_REPORT && named(t, "dif", 2))
        t = make(p, "$dif", field(t, 0), field(t, 1), NULL);
    if (!attribution(t))
        return pl_syntax_goal(p, t, next, p->run.depth);
    if (atom_is_symbol(field(t, 1), "freeze")) {
        Goal *g = pl_goal(p, UNFREEZE, next, p->run.step_handler, p->run.depth);
        g->compiled.syntax = t;
        return g;
    }
    Atom *hook = make(p, "attr_unify_hook", field(t, 2), field(t, 0), NULL);
    return pl_syntax_goal(p, make(p, ":", field(t, 1), hook, NULL), next, p->run.depth);
}
/* The first goal of a body makes the variables of the body. What the head has
 * woken runs before that goal, and finds the frame complete. */
static void make_locals(Scan *s) {
    PlFrame *f = s->frames;
    if (!f || !f->pending)
        return;
    uint32_t given = f->count - f->pending;
    f->pending = 0;
    pl_fresh_slots(s, f, given);
}
/* ---- What comes of a run of the laws ---- */

/* The laws have had their turns, and there is more to do: propagators in the
 * text of the library run next, one after the other, while the laws are held.
 * Then the variables get the values that are left for them, and in the end the
 * goals LATER, a list, have their turn. */
static Goal *settling(Pl *p, Atom *later, Goal *next) {
    Goal *g = pl_goal(p, SETTLE, next, p->run.step_handler, p->run.depth);
    g->compiled.syntax = later;
    return g;
}
static Atom *no_goals(Pl *p) {
    return pl_atom_list(p, NULL, 0, NULL);
}
static Goal *settled(Pl *p, Goal *next) {
    const CettaDelayService *service = p->run.delays.service;
    return cetta_delay_is_held(service) || cetta_delay_is_at_rest(service) ? next : settling(p, no_goals(p), next);
}
static Goal *listed(Pl *p, Atom *goals, Goal *next) {
    ArenaMark before = arena_mark(&p->scratch);
    PlListWalk items = pl_walk_list(goals);
    if (pl_list_end(p, &items) != PL_LIST_END)
        pl_exhausted();
    size_t n = items.count;
    Atom **all = pl_raw(&p->scratch, (n + 1) * sizeof(*all));
    items = pl_walk_list(goals);
    for (size_t i = 0; i < n; ++i)
        (void)pl_next_item(p, &items, &all[i]);
    while (n)
        next = woken(p, pl_scan_resolve(p, all[--n]), next);
    arena_reset(&p->scratch, before);
    return next;
}
/* All variables get at once what was found for them, as by one unification. Then
 * whoever waits for one of them finds the others bound as well. */
static void bind_found(Pl *p) {
    Delays *d = &p->run.delays;
    CettaDelayFound found;
    while (cetta_delay_take_found(d->service, event(d), &found)) {
        Atom *to;
        /* It can have got a value in the meantime, which its cell compares. */
        if (!cetta_unify_edge(&p->run.scan->search.bindings.current, found.var, &to))
            pl_exhausted();
        if (!to)
            refer(p, name_of(p, found.var), found.same ? pl_scan_resolve(p, name_of(p, found.other)) : end_atom(p, found.value));
    }
}
static Atom *with_goal(Pl *p, Atom *goals, Atom *goal) {
    ArenaMark before = arena_mark(&p->scratch);
    PlListWalk items = pl_walk_list(goals);
    (void)pl_list_end(p, &items);
    size_t n = items.count;
    Atom **all = pl_raw(&p->scratch, (n + 1) * sizeof(*all));
    items = pl_walk_list(goals);
    for (size_t i = 0; i < n; ++i)
        (void)pl_next_item(p, &items, &all[i]);
    all[n] = goal;
    Atom *list = pl_atom_list(p, all, n + 1, NULL);
    arena_reset(&p->scratch, before);
    return list;
}
/* X has the VALUE, or it is the same as another variable. What was known about
 * it meets that. */
static bool meets(Pl *p, VarId x, Atom *value, Goal *next) {
    Delays *d = &p->run.delays;
    CettaSettled said = cetta_delay_meet(d->service, event(d), x, value);
    if (said)
        return unsettled(p, said, value);
    p->run.todo = settled(p, next);
    return true;
}
bool pl_settle_integers(Pl *p, Goal *g) {
    Delays *d = &p->run.delays;
    Atom *later = g->compiled.syntax;
    CettaSettled said = cetta_delay_settle(service_of(p), event(d));
    if (said)
        return unsettled(p, said, NULL);
    if (cetta_delay_is_pending(d->service)) {
        p->run.todo = g;
        return true;
    }
    while (cetta_delay_has_woken(d->service)) {
        CettaDelayGoal item;
        if (!cetta_delay_take_woken(d->service, event(d), &item))
            pl_exhausted();
        Goal *again = settling(p, later, g->next);
        if (is_cell(&item))
            return meets(p, item.vars[0], pl_scan_resolve(p, name_of(p, item.vars[0])), again);
        Atom *t = held(p, &item);
        if (is_propagator(p, t)) {
            if (!cetta_delay_hold(d->service, event(d)))
                pl_exhausted();
            Atom *goal = make(p, ":", field(t, 0), make(p, "propagate", field(t, 1), NULL, NULL), NULL);
            p->run.todo = pl_syntax_goal(p, make(p, "once", goal, NULL, NULL), again, p->run.depth);
            return true;
        }
        later = with_goal(p, later, t);
    }
    p->run.todo = listed(p, later, g->next);
    bind_found(p);
    return true;
}

/* X has a value, and what follows from it is to come after older goals. */
static Goal *announced(Pl *p, Atom *x, Goal *next) {
    Attributes on;
    Atom **vars = NULL;
    size_t n = 0, room = 0;
    attributes(p, x->var_id, &on);
    for (uint32_t i = 0; i < on.count; ++i)
        for (size_t j = 0; is_law(on.items[i]) && j < on.items[i]->var_len; ++j)
            PUSH_TEMP(vars, n, room, name_of(p, on.items[i]->vars[j]));
    Goal *g = pl_goal(p, ANNOUNCE, next, p->run.step_handler, p->run.depth);
    g->announced.variable = x;
    g->announced.unknowns = pl_atom_list(p, vars, n, NULL);
    pl_drop(vars);
    return g;
}
/* A collection in between can leave no name of X. */
bool pl_announce(Pl *p, Goal *g) {
    Delays *d = &p->run.delays;
    Atom *x = g->announced.variable;
    CettaSettled said = cetta_delay_announce(d->service, event(d), x->kind == ATOM_VAR ? x->var_id : VAR_ID_NONE);
    if (said)
        return unsettled(p, said, NULL);
    p->run.todo = settled(p, g->next);
    return true;
}
/* The turn of the cell of X comes to nothing. */
static Goal *refused(Pl *p, CettaSettled said, Atom *value, Goal *next) {
    if (said == CETTA_NO_MEMORY)
        pl_exhausted();
    if (said != CETTA_NO_INTEGER)
        return pl_goal(p, FAIL, next, p->run.step_handler, p->run.depth);
    Atom *error = make(p, "error", make(p, "type_error", pl_symbol_atom(p, "integer"), value, NULL), new_place(p), NULL);
    return pl_syntax_goal(p, make(p, "throw", error, NULL, NULL), next, p->run.depth);
}

/* The cell of X has its turn, together with those of the variables REST that have
 * got values by the same unification: a law about several of them sees all these
 * values. One that its cell cannot take has a turn of its own. */
static CettaSettled meet_together(Pl *p, VarId x, Atom *value, const VarId *rest, size_t n) {
    Delays *d = &p->run.delays;
    CettaSettled said = CETTA_SETTLED;
    bool several = false;
    for (size_t i = 0; i < n && !said; ++i) {
        const CettaIntegerSet *set = cetta_delay_known(d->service, rest[i]);
        Atom *other = set ? pl_scan_resolve(p, name_of(p, rest[i])) : NULL;
        CettaEnd end;
        if (!set || cetta_set_is_single(set) || !cetta_end_read(other, &end) || !cetta_set_has(set, end))
            continue;
        if (!several && !cetta_delay_hold(d->service, event(d)))
            pl_exhausted();
        several = true;
        said = cetta_delay_meet(d->service, event(d), rest[i], other);
    }
    said = said ? said : cetta_delay_meet(d->service, event(d), x, value);
    return said || !several ? said : cetta_delay_settle(d->service, event(d));
}

/* What waited for a variable that is now bound runs before everything else.
 * A plain variable refers to one that waits, and of two that wait the younger
 * to the older, whichever way the store joined them. Neither depends on a
 * plain variable in between, which can be assigned later. A cell has its turn at
 * once if no other goal comes before it. */
static Goal **deliver(Pl *p, Goal **next, Goal *after, const VarId *rest, size_t n) {
    Delays *d = &p->run.delays;
    while (!cetta_delay_is_held(d->service) && cetta_delay_has_woken(d->service)) {
        CettaDelayGoal item;
        if (!cetta_delay_take_woken(d->service, event(d), &item))
            pl_exhausted();
        if (!is_cell(&item))
            *next = woken(p, held(p, &item), after);
        else {
            Atom *x = name_of(p, item.vars[0]), *value = pl_scan_resolve(p, x);
            /* What becomes the same as another variable has its turn in any case. */
            bool now = next == &p->run.todo || value->kind == ATOM_VAR;
            CettaSettled said = now ? meet_together(p, x->var_id, value, rest, n)
                                    : cetta_delay_note(d->service, event(d), x->var_id, value);
            if (said)
                *next = refused(p, said, value, after);
            else if (now)
                *next = settled(p, after);
            else
                *next = announced(p, x, after);
            if (*next == after)
                continue;
        }
        next = &(*next)->next;
    }
    return next;
}

static void wake_atoms(Pl *p) {
    Delays *d = &p->run.delays;
    Scan *s = p->run.scan;
    BindingsBuilder *bb = search_context_builder(&s->search);
    BindingsBuilderWriteMark now = bindings_builder_write_mark(bb);
    if (now.entries == s->woken.entries && now.frame_writes == s->woken.frame_writes)
        return;
    Bound bound = {.p = p};
    if (!bindings_builder_visit_bound_since(bb, s->woken, note_bound, &bound))
        pl_exhausted();
    Goal **next = &p->run.todo, *after = *next;
    for (size_t i = 0; i < bound.count; ++i) {
        VarId v = bound.vars[i];
        Atom *next_to = pl_scan_image(p, v);
        if (!next_to || !cetta_delay_concerns(d->service, v))
            continue;
        make_locals(s);
        Atom *target = pl_scan_resolve(p, next_to);
        bool open = target->kind == ATOM_VAR, plain = open && !pl_is_awaited(p, target);
        if (plain || (open && pl_variable_precedes(p, v, target->var_id))) {
            Atom *own = atom_var_with_literal(&s->terms, "_", v);
            if (!own || !bindings_builder_unbind(bb, v))
                pl_exhausted();
            refer(p, target, own);
            if (plain)
                continue;
            v = target->var_id;
        } else if (next_to != target) {
            Atom *own = atom_var_with_literal(&s->terms, "_", v);
            CettaUnifyPolicy policy =
                pl_unification(s, CETTA_CYCLE_CLOSE, CETTA_FRAME_IDENTITY_NONE);
            if (!own || (open && !bindings_builder_unbind(bb, v)))
                pl_exhausted();
            if (open)
                refer(p, own, target);
            else if (cetta_unify_replace(&s->search, own, target, &policy) != CETTA_UNIFY_OK)
                pl_exhausted();
        }
        if (!cetta_delay_bound(d->service, event(d), v, target))
            pl_exhausted();
        next = deliver(p, next, after, bound.vars + i + 1, bound.count - i - 1);
    }
    pl_drop(bound.vars);
    s->woken = bindings_builder_write_mark(bb);
}
void pl_wake(Pl *p) {
    Delays *d = &p->run.delays;
    wake_atoms(p);
    if (!p->run.depth && !p->run.step_handler && !d->observed && !d->lasts &&
        !p->load_mark.wake.count && !cetta_delay_watching(d->service) && cetta_delay_is_at_rest(d->service))
        pl_free_delays(p);
}

typedef struct {
    Pl *p;
    CettaVarMap *seen;
} WaitScope;
/* Whether ITEM waited as it is before the query began. */
static bool is_older(const Pl *p, const CettaDelayGoal *item) {
    return is_cell(item) || is_law(item) ? item->since <= p->run.scan->start.wake.events
                                         : (size_t)item->goal->ground.ival < p->run.scan->start.wake.count;
}

/* A fresh atom witnesses any finite family of exclusions X \= ground
 * on a private variable. Only omit it as an extra root. If X occurs
 * in a projection, premise or other restriction the closure still
 * carries all its exclusions. Do not apply this to an inherited or
 * stored restriction, or assume anything about arbitrary attributes. */
static bool private_exclusions(Pl *p, const CettaDelayGoal *item) {
    if (is_cell(item) || is_law(item) || item->var_len != 1 || !named(held(p, item), "dif", 2))
        return false;
    Attributes on;
    attributes(p, item->vars[0], &on);
    for (uint32_t i = 0; i < on.count; ++i) {
        const CettaDelayGoal *other = on.items[i];
        if (is_cell(other) || is_law(other))
            return false;
        Atom *goal = held(p, other);
        size_t slot = other->goal->ground.ival;
        if (other->var_len != 1 || slot < p->run.scan->start.wake.count ||
            p->run.delays.waits[slot].vars || !named(goal, "dif", 2))
            return false;
        Atom *v = pl_scan_resolve(p, field(goal, 0));
        if (v->kind != ATOM_VAR || !var_id_eq(v->var_id, item->vars[0]) ||
            atom_has_vars(pl_scan_resolve(p, field(goal, 1))))
            return false;
    }
    return on.count != 0;
}

/* A delay-aware caller can resume a component only through a variable
 * connected to its arguments or result. Older unrelated globals and
 * the markers of call_residue_vars/2 are outside this proof. */
static bool carried_wait(void *context, const CettaDelayGoal *item) {
    WaitScope *scope = context;
    Pl *p = scope->p;
    if (is_older(p, item) || (!is_cell(item) && !is_law(item) && named(held(p, item), "$residue", 1)))
        return true;
    /* A cell without a law about it has a value for its variable. */
    if (is_cell(item))
        return true;
    for (uint32_t i = 0; i < item->var_len; ++i)
        if (cetta_var_map_lookup(scope->seen, item->vars[i]))
            return true;
    return private_exclusions(p, item);
}

/* The variables of TERM that something waits for, left to right and depth
 * first, each followed by those of what waits for it. SEEN are left out, and
 * so is the part KNOWN. */
static Atom **waiting(Pl *p, Atom *term, Atom *known, size_t *count, bool *detached) {
    Scan *s = p->run.scan;
    CettaVarMap seen = {0};
    PlVarScope scope;
    pl_guard_vars(&scope, &seen);
    Atom **vars = NULL, **todo = NULL;
    size_t used = 0, room = 0, n = 0, cap = 0;
    PlMap visited = {0};
    if (known)
        pl_first_visit(p, &visited, known, NULL);
    PUSH_TEMP(todo, n, cap, term);
    while (n) {
        Atom *a = pl_scan_resolve(p, todo[--n]);
        if (a->kind != ATOM_VAR) {
            if (!atom_has_vars(a) || !pl_first_visit(p, &visited, a, NULL))
                continue;
            if (a->kind == ATOM_EXPR)
                for (CettaExprLen i = a->expr.len; i > 1; --i)
                    PUSH_TEMP(todo, n, cap, a->expr.elems[i - 1]);
            else {
                PlFrame *f = pl_variable_frame(s, pl_ordered_image(p, a));
                for (uint32_t i = f->count; i; --i)
                    PUSH_TEMP(todo, n, cap, f->slots[i - 1]);
            }
        } else if (pl_is_awaited(p, a) && !cetta_var_map_lookup(&seen, a->var_id)) {
            if (!cetta_var_map_add(&seen, a->var_id, a))
                pl_exhausted();
            PUSH_TEMP(vars, used, room, a);
            Attributes on;
            attributes(p, a->var_id, &on);
            for (uint32_t i = 0; i < on.count; ++i) {
                const CettaDelayGoal *item = on.items[i];
                /* Of a cell and a law only the variables count. */
                for (size_t j = 0; is_law(item) && j < item->var_len; ++j)
                    PUSH_TEMP(todo, n, cap, name_of(p, item->vars[j]));
                if (is_cell(item) || is_law(item))
                    continue;
                Atom *t = held(p, item);
                PUSH_TEMP(todo, n, cap, attribution(t) ? field(t, 2) : t);
            }
        }
    }
    pl_drop(todo);
    if (detached)
        *detached = !cetta_delay_visit_live(p->run.delays.service, carried_wait,
                                           &(WaitScope){p, &seen});
    pl_close_vars(&scope);
    *count = used;
    return vars;
}
/* Everything that waits for one of VARS, in their order and then in the
 * order it was suspended. A goal that waits for several comes once. */
static const CettaDelayGoal **suspensions(Pl *p, Atom *const *vars, size_t n, size_t *count) {
    const CettaDelayGoal **items = NULL;
    size_t used = 0, room = 0;
    PlMap seen = {0};
    for (size_t i = 0; i < n; ++i) {
        Attributes on;
        attributes(p, vars[i]->var_id, &on);
        for (uint32_t j = on.count; j; --j) {
            const CettaDelayGoal *item = on.items[j - 1];
            if (is_cell(item) && cetta_delay_adds_nothing(p->run.delays.service, item))
                continue;
            if (item->var_len == 1 || pl_first_visit(p, &seen, item, NULL))
                PUSH_TEMP(items, used, room, item);
        }
    }
    *count = used;
    return items;
}
/* A list of all that waited in the states of a collection. */
typedef struct {
    Pl *p;
    PlWaited *all;
    size_t count, room;
} Waited;
static Atom **own_names(Pl *p, const VarId *vars, uint32_t n) {
    Atom **own = pl_raw(&p->scratch, n * sizeof(*own));
    for (uint32_t i = 0; i < n; ++i)
        own[i] = name_of(p, vars[i]);
    return own;
}
static bool note_waited(void *context, size_t index, const CettaDelayGoal *item, uint32_t first,
                        uint32_t last) {
    Waited *w = context;
    bool known = is_cell(item) || is_law(item);
    PUSH_TEMP(w->all, w->count, w->room,
              ((PlWaited){.value = known ? NULL : held(w->p, item),
                          .vars = own_names(w->p, item->vars, item->var_len),
                          .count = item->var_len, .goal = index, .first = first, .last = last,
                          .since = first, .mark = item->since, .serial = item->serial, .slot = known ? SIZE_MAX : (size_t)item->goal->ground.ival}));
    return true;
}
/* All that waited in one of the states at MARKS, in the order of the service.
 * A slot that waits for good comes again after these: a state from before it
 * was filled has it, too, as soon as the query returns there. */
size_t pl_waited(Pl *p, const uint64_t *marks, uint32_t states, PlWaited **all) {
    const Delays *d = &p->run.delays;
    Waited w = {.p = p};
    PUSH_TEMP(w.all, w.count, w.room, (PlWaited){0});
    w.count = 0;
    if (!cetta_delay_visit_versions(d->service, marks, states, note_waited, &w))
        pl_exhausted();
    uint32_t state = 1;
    for (size_t i = 0; d->lasts && i < d->mark.count; ++i) {
        const PlWait *wait = &d->waits[i];
        if (!wait->vars)
            continue;
        while (marks[state] < wait->event)
            ++state;
        PUSH_TEMP(w.all, w.count, w.room,
                  ((PlWaited){.value = d->atoms[i], .vars = own_names(p, wait->vars, wait->count),
                              .count = wait->count, .goal = SIZE_MAX, .first = 1,
                              .last = state > 1 ? state - 1 : 1, .since = state, .mark = wait->event,
                              .slot = i, .lasts = true}));
    }
    *all = w.all;
    return w.count;
}
/* As long as someone reads this mark, call_residue_vars/2 looks at whatever
 * began to wait after it. */
bool pl_marks_residue(const PlWaited *w) {
    return w->value && named(w->value, "$residue", 1);
}
bool pl_delays_idle(const Pl *p) {
    return cetta_delay_is_idle(p->run.delays.service);
}
/* A variable that has its value in the first state that sees a cell or a law has
 * no name any more. The cell goes, and the laws have the number. */
typedef struct {
    Pl *p;
    const PlWaited *all, *next;
    const size_t *slots;
    CettaVarMap names;
    bool failed;
} Moving;
static VarId moved_name(Moving *m, VarId old, Atom *now) {
    Atom *name = cetta_var_map_lookup(&m->names, old);
    if (!name)
        m->failed |= !cetta_var_map_add(&m->names, old, name = now);
    return name->kind == ATOM_VAR ? name->var_id : VAR_ID_NONE;
}
static bool move_waited(void *context, size_t index, CettaDelayGoal *item, uint32_t first,
                        uint32_t last) {
    Moving *m = context;
    const PlWaited *w = m->next++;
    assert(w->goal == index && w->first == first && w->last == last);
    (void)index, (void)first, (void)last;
    if (!w->stays)
        return false;
    /* The versions of one goal follow each other, and keep its names. */
    for (uint32_t i = 0; i < item->var_len; ++i)
        item->vars[i] = moved_name(m, item->vars[i], w->vars[i]);
    if (is_law(item))
        return !m->failed;
    /* Nobody hears any more of a variable that had to have another value. */
    for (uint32_t i = 0; i < item->var_len; ++i)
        if (var_id_is_none(item->vars[i]))
            return false;
    if (is_cell(item))
        return !m->failed;
    item->goal = atom_int(&m->p->scratch, m->slots[w->slot]);
    m->failed |= !item->goal;
    return item->goal;
}
/* The part of ALL that STAYS, with its new variables, for the same states. The
 * result has the number of these slots before each of the old ones. */
const size_t *pl_move_waits(Pl *p, Delays *to, const uint64_t *marks, uint32_t states,
                              const PlWaited *all, size_t n, Arena *lasting) {
    const Delays *d = &p->run.delays;
    size_t *slots = pl_alloc(&p->scratch, (d->mark.count + 1) * sizeof(*slots));
    for (size_t i = 0; i < n; ++i)
        if (all[i].stays && all[i].slot != SIZE_MAX)
            slots[all[i].slot + 1] = 1;
    for (size_t i = 0; i < d->mark.count; ++i)
        slots[i + 1] += slots[i];
    to->mark = (WakeMark){states - 1, slots[d->mark.count]};
    to->capacity = to->mark.count;
    bool stays = to->capacity || cetta_delay_is_held(d->service);
    for (size_t i = 0; i < n && !stays; ++i)
        stays = all[i].stays;
    if (!stays)
        return slots;
    if (to->capacity) {
        to->atoms = malloc(to->capacity * sizeof(*to->atoms));
        to->waits = malloc(to->capacity * sizeof(*to->waits));
        if (!to->atoms || !to->waits)
            pl_exhausted();
    }
    size_t lead = 0;
    for (size_t i = 0; i < n; ++i) {
        const PlWaited *w = &all[i];
        if (!w->stays || w->slot == SIZE_MAX)
            continue;
        size_t at = slots[w->slot];
        size_t first = d->waits[w->slot].first;
        if (!i || w->lasts || all[i - 1].goal != w->goal)
            lead = at;
        to->atoms[at] = w->value;
        to->waits[at] = (PlWait){.first = slots[first] < slots[first + 1] ? slots[first] : lead, .event = w->since,
                                 .knows = d->waits[w->slot].knows};
        if (pl_marks_residue(w))
            to->observed = slots[d->observed];
        if (!w->lasts)
            continue;
        VarId *vars = pl_raw(lasting, w->count * sizeof(*vars));
        for (uint32_t j = 0; j < w->count; ++j)
            vars[j] = w->vars[j]->var_id;
        to->waits[at].count = w->count;
        to->waits[at].vars = vars;
        to->lasts = true;
    }
    Moving m = {.p = p, .all = all, .next = all, .slots = slots};
    PlVarScope scope;
    pl_guard_vars(&scope, &m.names);
    to->service = cetta_delay_service_project(d->service, marks, states, move_waited, &m);
    pl_close_vars(&scope);
    if (!to->service || m.failed)
        pl_exhausted();
    return slots;
}
size_t pl_delay_bytes(const Delays *d) {
    return d->capacity * (sizeof(*d->atoms) + sizeof(*d->waits)) +
           cetta_delay_service_bytes(d->service);
}
static int by_age(const void *left, const void *right) {
    const CettaDelayGoal *a = *(const CettaDelayGoal *const *)left, *b = *(const CettaDelayGoal *const *)right;
    return (a->serial > b->serial) - (a->serial < b->serial);
}
/* Prepend the waits of TERM to REST, the oldest first if they are AGED. The part KNOWN of the
 * term is not looked at. A null tail gives NULL for an empty result. */
static Atom *waiting_for(Pl *p, Atom *term, Atom *known, bool aged, Atom *rest) {
    if (!cetta_delay_watching(p->run.delays.service))
        return rest;
    Scan *s = p->run.scan;
    ArenaMark before = arena_mark(&p->scratch);
    size_t n, count = 0;
    Atom **vars = waiting(p, term, known, &n, NULL);
    const CettaDelayGoal **items = suspensions(p, vars, n, &count);
    if (aged && count)
        qsort(items, count, sizeof(*items), by_age);
    Atom **values = pl_raw(&p->scratch, count * sizeof(*values));
    for (size_t i = 0; i < count; ++i)
        if (is_law(items[i])) {
            Atom **on;
            uint32_t k;
            Atom *law = law_row(p, items[i], &on, &k);
            values[i] = make(p, "$waits", law, pl_atom_list(p, on, k, NULL), NULL);
        } else if (!attribution(values[i] = held(p, items[i]))) {
            uint32_t k = items[i]->var_len;
            Atom **on = pl_raw(&p->scratch, k * sizeof(*on));
            while (k)
                if (--k, !(on[k] = atom_var_with_literal(&s->terms, "_", items[i]->vars[k])))
                    pl_exhausted();
            on[0] = pl_atom_list(p, on, items[i]->var_len, NULL);
            values[i] = make(p, "$waits", values[i], on[0], NULL);
        }
    Atom *list = count ? pl_atom_list(p, values, count, rest) : rest;
    pl_drop(items);
    pl_drop(vars);
    arena_reset(&p->scratch, before);
    return list;
}
Atom *pl_waiting_for(Pl *p, Atom *term) {
    return waiting_for(p, term, NULL, false, NULL);
}
Atom *pl_prepend_waits(Pl *p, Atom *term, Atom *rest) {
    return waiting_for(p, term, NULL, false, rest);
}
static Atom *part(Pl *p, const Atom *t, unsigned i, bool live) {
    Atom *a = field(t, i);
    return pl_open_term(p->run.scan, live ? pl_scan_resolve(p, a) : a);
}
static void note_waited_for(CettaVarMap *vars, Atom *v) {
    if (v->kind == ATOM_VAR && cetta_var_map_position(vars, v->var_id) == SIZE_MAX && !cetta_var_map_add(vars, v->var_id, v))
        pl_exhausted();
}
/* The variables for which something in LIST waits. They have values in the
 * store if the list is LIVE. */
void pl_waited_variables(Pl *p, Atom *list, bool live, CettaVarMap *vars) {
    Scan *s = p->run.scan;
    list = pl_open_term(s, live ? pl_scan_resolve(p, list) : list);
    for (; !cetta_term_is_nil(list, s->constructors); list = part(p, list, 1, live)) {
        Atom *t = part(p, list, 0, live);
        if (attribution(t)) {
            note_waited_for(vars, part(p, t, 0, live));
            continue;
        }
        Atom *on = part(p, t, 1, live);
        for (; !cetta_term_is_nil(on, s->constructors); on = part(p, on, 1, live))
            note_waited_for(vars, part(p, on, 0, live));
    }
}

/* The value in SLOT waits for VARS for good. */
typedef struct {
    size_t slot;
    VarId *vars;
    uint32_t count;
} Lasting;
static Lasting lasting_wait(Pl *p, size_t slot, const VarId *vars, uint32_t n) {
    VarId *own = pl_raw(pl_kept(p->run.scan), n * sizeof(*own));
    memcpy(own, vars, n * sizeof(*own));
    return (Lasting){slot, own, n};
}
static void wait_for_good(Pl *p, Lasting w) {
    Delays *d = &p->run.delays;
    d->waits[w.slot].count = w.count;
    d->waits[w.slot].vars = w.vars;
    d->lasts = true;
}
/* The variable that ON has for V, or V itself. */
static Atom *waiting_as(const CettaVarMap *on, Atom *v) {
    Atom *own = cetta_var_map_lookup(on, v->var_id);
    return own ? own : v;
}
/* A cell or a law, T about the variables or numbers ON, is in the service again.
 * If it LASTS, a slot keeps it for good. */
static void know_again(Pl *p, Atom *t, Atom *const *on, uint32_t n, bool lasts) {
    Delays *d = &p->run.delays;
    ArenaMark before = arena_mark(&p->scratch);
    CettaIntegers numbers = {&p->scratch, false};
    VarId *ids = pl_raw(&p->scratch, (n + 1) * sizeof(*ids));
    const CettaIntegerSet *set = attribution(t) ? read_set(p, field(t, 2), &numbers) : NULL;
    if (set ? cetta_delay_tell(service_of(p), event(d), on[0]->var_id, set) > CETTA_CONTRADICTION
            : attribution(t) || !enter_law(p, t, on, n, event(d), false))
        pl_exhausted();
    for (uint32_t i = 0; i < n && lasts; ++i)
        lasts = on[i]->kind == ATOM_VAR && (ids[i] = on[i]->var_id, true);
    if (lasts) {
        size_t at = new_slot(p, pl_lasting_term(p, t));
        d->waits[at] = (PlWait){.first = at, .event = event(d)};
        wait_for_good(p, lasting_wait(p, at, ids, n));
    }
    arena_reset(&p->scratch, before);
}
/* What LIST holds waits for the variables that ON has for those of the list,
 * for good if it LASTS. The laws come last, when their cells are there. */
static void wait_on(Pl *p, Atom *list, const CettaVarMap *on, bool lasts) {
    Scan *s = p->run.scan;
    Atom **laws = NULL;
    size_t count = 0, room = 0;
    while (!cetta_term_is_nil(list = pl_open_term(s, pl_scan_resolve(p, list)), s->constructors)) {
        Atom *t = pl_open_term(s, pl_scan_resolve(p, field(list, 0))), *v, **vars = &v;
        list = field(list, 1);
        uint32_t n = 1;
        if (attribution(t)) {
            v = pl_scan_resolve(p, field(t, 0));
            Atom *own = waiting_as(on, v);
            if (own != v)
                t = make(p, "$attribute", own, field(t, 1), field(t, 2));
            if (is_integers(pl_scan_resolve(p, field(t, 1)))) {
                know_again(p, t, &own, 1, lasts);
                continue;
            }
        } else if (named(pl_open_term(s, pl_scan_resolve(p, field(t, 0))), "$law", 1)) {
            PUSH_TEMP(laws, count, room, t);
            continue;
        } else {
            PlFrame *f = pl_variable_frame(s, pl_ordered_image(p, field(t, 1)));
            vars = f->slots;
            n = f->count;
            t = pl_scan_resolve(p, field(t, 0));
        }
        ArenaMark before = arena_mark(&p->scratch);
        VarId *ids = pl_raw(&p->scratch, n * sizeof(*ids));
        for (uint32_t i = 0; i < n; ++i)
            ids[i] = waiting_as(on, vars[i])->var_id;
        record_delay(p, lasts ? pl_lasting_term(p, t) : t, ids, n, NULL);
        if (lasts)
            wait_for_good(p, lasting_wait(p, p->run.delays.mark.count - 1, ids, n));
        arena_reset(&p->scratch, before);
    }
    for (size_t i = 0; i < count; ++i) {
        ArenaMark before = arena_mark(&p->scratch);
        PlListWalk items = pl_walk_list(field(laws[i], 1));
        if (pl_list_end(p, &items) != PL_LIST_END || items.count > UINT32_MAX)
            pl_exhausted();
        Atom **vars = pl_raw(&p->scratch, (items.count + 1) * sizeof(*vars)), *v;
        uint32_t n = 0;
        for (items = pl_walk_list(field(laws[i], 1)); pl_next_item(p, &items, &v) == PL_ITEM; ++n) {
            v = pl_scan_resolve(p, v);
            vars[n] = v->kind == ATOM_VAR ? waiting_as(on, v) : v;
        }
        know_again(p, pl_open_term(s, pl_scan_resolve(p, field(laws[i], 0))), vars, n, lasts);
        arena_reset(&p->scratch, before);
    }
    pl_drop(laws);
}
/* A list from pl_waiting_for was copied together with its term. Let the
 * same things wait for the variables of the copy, for good if it LASTS. */
void pl_wait_again(Pl *p, Atom *list, bool lasts) {
    Scan *s = p->run.scan;
    CettaVarMap on = {0};
    PlVarScope scope;
    pl_guard_vars(&scope, &on);
    pl_waited_variables(p, list, true, &on);
    if (!lasts && !pl_assigns(p))
        for (uint32_t i = 0; i < on.len; ++i)
            s->frames = pl_own_place(s, s->frames, on.items[i].mapped_var);
    wait_on(p, list, &on, lasts);
    pl_close_vars(&scope);
}
static uint32_t wait_hash(void *ctx, Atom *term) {
    (void)ctx;
    uint32_t hash = term_graph_view_hash(term, atom_hash);
    return hash ? hash : 1;
}

static bool same_wait(void *ctx, Atom *left, Atom *right) {
    return pl_identical(ctx, left, right);
}

/* Replay the multiset difference after matching the old argument
 * graph. Count first so that replacing an attribute cannot change
 * the identity of a later item while computing the difference. */
void pl_merge_waiting(Pl *p, Atom *input, Atom *output) {
    if (pl_identical(p, input, output))
        return;
    ArenaMark mark = arena_mark(&p->scratch);
    CettaAnswerIndex prior = {0};
    Atom **add = NULL;
    size_t count = 0, room = 0;
    for (unsigned pass = 0; pass < 2; ++pass) {
        PlListWalk items = pl_walk_list(pass ? output : input);
        Atom *item;
        while (pl_next_item(p, &items, &item) == PL_ITEM) {
            Atom *value = pl_ordered_image(p, item);
            uint32_t hash = wait_hash(p, value);
            CettaAnswerSlot *slot = cetta_answer_index_find(&prior, value, hash, same_wait, p);
            if (!pass) {
                if (slot)
                    ++slot->count;
                else if (!cetta_answer_index_append(&p->scratch, &prior, value, hash, wait_hash, p))
                    pl_exhausted();
            } else if (slot && slot->count)
                --slot->count;
            else
                PUSH_TEMP(add, count, room, item);
        }
    }
    arena_reset(&p->scratch, mark);
    size_t remaining = 0;
    for (size_t i = 0; i < count; ++i) {
        Atom *t = pl_value(p, add[i]);
        if (attribution(t)) {
            Atom *v = pl_value(p, field(t, 0));
            if (v->kind == ATOM_VAR)
                give_attribute(p, v, pl_value(p, field(t, 1)), field(t, 2), false);
        } else {
            add[remaining++] = t;
        }
    }
    if (remaining)
        pl_wait_again(p, pl_atom_list(p, add, remaining, NULL), false);
    pl_drop(add);
    p->run.todo = settled(p, p->run.todo);
}

Goal *pl_equation(Pl *p, Atom *a, Atom *b, Goal *next) {
    return pl_syntax_goal(p, make(p, "=", a, b, NULL), next, p->run.depth);
}
/* The same for the answers of a group, which share the variables of KEY. The
 * last answer's list comes first. If something waits for a variable of the key
 * in several answers, each has a variable of its own for it. The goals before
 * NEXT join these variables, the first answer's with the second's and so on. */
Goal *pl_wait_in_group(Pl *p, Atom *key, Atom *const *lists, size_t n, Goal *next) {
    Scan *s = p->run.scan;
    const PlFrame *f = pl_variable_frame(s, pl_ordered_image(p, key));
    ArenaMark before = arena_mark(&p->scratch);
    size_t bytes = f->count * sizeof(Atom *);
    Atom **latest = pl_alloc(&p->scratch, bytes);
    Atom **own = pl_raw(&p->scratch, bytes), **with = pl_raw(&p->scratch, bytes);
    for (size_t i = 0; i < n; ++i) {
        if (!lists[i])
            continue;
        CettaVarMap on = {0};
        PlVarScope scope;
        pl_guard_vars(&scope, &on);
        pl_waited_variables(p, lists[i], true, &on);
        if (!pl_assigns(p))
            for (uint32_t j = 0; j < on.len; ++j)
                if (!pl_is_awaited(p, on.items[j].mapped_var))
                    s->frames = pl_own_place(s, s->frames, on.items[j].mapped_var);
        uint32_t joined = 0;
        for (uint32_t j = 0; j < f->count; ++j) {
            size_t at = cetta_var_map_position(&on, f->slots[j]->var_id);
            if (at == SIZE_MAX)
                continue;
            Atom **v = &on.items[at].mapped_var;
            if (latest[j]) {
                with[joined] = latest[j];
                own[joined++] = *v = new_place(p);
            }
            latest[j] = *v;
        }
        wait_on(p, lists[i], &on, false);
        pl_close_vars(&scope);
        if (joined)
            next = pl_equation(p, pl_atom_list(p, own, joined, NULL),
                               pl_atom_list(p, with, joined, NULL), next);
    }
    arena_reset(&p->scratch, before);
    return next;
}
/* Whether the query can return to a state after slot A was filled and before
 * slot B was. */
static bool returns_between(const Pl *p, size_t a, size_t b) {
    const PlControl *r = &p->run;
    size_t low = 0, high = r->depth;
    while (low < high) {
        size_t i = low + (high - low) / 2;
        if (r->choices[i].mark.wake.count > a)
            high = i;
        else
            low = i + 1;
    }
    if (low < r->depth && r->choices[low].mark.wake.count <= b)
        return true;
    for (const Handler *h = r->step_handler; h && h->mark.wake.count > a; h = h->outer)
        if (h->mark.wake.count <= b)
            return true;
    size_t inner = r->snapshot ? r->snapshot->boundary.wake.count : 0;
    return inner > a && inner <= b;
}
/* The same for two events. */
static bool returns_since(const Pl *p, uint64_t a, uint64_t b) {
    const PlControl *r = &p->run;
    size_t low = 0, high = r->depth;
    while (low < high) {
        size_t i = low + (high - low) / 2;
        if (r->choices[i].mark.wake.events >= a)
            high = i;
        else
            low = i + 1;
    }
    if (low < r->depth && r->choices[low].mark.wake.events < b)
        return true;
    for (const Handler *h = r->step_handler; h && h->mark.wake.events >= a; h = h->outer)
        if (h->mark.wake.events < b)
            return true;
    return r->snapshot && r->snapshot->boundary.wake.events >= a && r->snapshot->boundary.wake.events < b;
}
/* A slot keeps each of these cells and laws. The cells come first. */
static void keep_known(Pl *p, const CettaDelayGoal *const *items, size_t count) {
    Delays *d = &p->run.delays;
    for (unsigned laws = 0; laws < 2; ++laws)
        for (size_t i = 0; i < count; ++i) {
            if (is_law(items[i]) != (laws != 0))
                continue;
            ArenaMark before = arena_mark(&p->scratch);
            Atom **on, *t, *own;
            uint32_t n = 1;
            if (laws)
                t = law_row(p, items[i], &on, &n);
            else {
                t = held(p, items[i]);
                own = name_of(p, items[i]->vars[0]);
                on = &own;
            }
            VarId *ids = pl_raw(&p->scratch, (n + 1) * sizeof(*ids));
            for (uint32_t j = 0; j < n; ++j)
                ids[j] = on[j]->var_id;
            size_t at = new_slot(p, pl_lasting_term(p, t));
            d->waits[at] = (PlWait){.first = at, .event = event(d)};
            wait_for_good(p, lasting_wait(p, at, ids, n));
            arena_reset(&p->scratch, before);
        }
}
/* TERM is kept for good as it is. A variable of it that waits began to do so
 * when it was made. An older state has never seen it, so what waited for it
 * in the first state that the query can return to waits for good. What waited
 * before the query does so in each of its states. */
void pl_keep_waiting(Pl *p, Atom *term) {
    Delays *d = &p->run.delays;
    if (!cetta_delay_watching(d->service))
        return;
    ArenaMark before = arena_mark(&p->scratch);
    size_t n, found = 0, room = 0;
    Lasting *all = NULL;
    Atom **vars = waiting(p, term, NULL, &n, NULL);
    const CettaDelayGoal **known = NULL;
    size_t known_count = 0, known_room = 0;
    PlMap seen = {0};
    for (size_t i = 0; i < n; ++i) {
        Attributes on;
        attributes(p, vars[i]->var_id, &on);
        size_t first = SIZE_MAX;
        uint64_t began = UINT64_MAX;
        for (uint32_t j = 0; j < on.count; ++j) {
            const CettaDelayGoal *item = on.items[j];
            if (is_cell(item) || is_law(item)) {
                began = item->since < began ? item->since : began;
                continue;
            }
            size_t at = d->waits[item->goal->ground.ival].first;
            first = at < first ? at : first;
        }
        for (uint32_t j = 0; j < on.count; ++j) {
            const CettaDelayGoal *item = on.items[j];
            if (is_cell(item) || is_law(item)) {
                if (!is_older(p, item) && !returns_since(p, began, item->since) && pl_first_visit(p, &seen, item, NULL))
                    PUSH_TEMP(known, known_count, known_room, item);
                continue;
            }
            size_t at = d->waits[item->goal->ground.ival].first;
            if (at >= p->run.scan->start.wake.count && !d->waits[at].vars &&
                !returns_between(p, first, at))
                PUSH_TEMP(all, found, room,
                          lasting_wait(p, at, item->vars, item->var_len));
        }
    }
    keep_known(p, known, known_count);
    pl_drop(known);
    if (found) {
        pl_ready_to_link(p);
        for (size_t i = 0; i < found; ++i)
            wait_for_good(p, all[i]);
        pl_note_linked(p, NULL, NULL, NULL);
    }
    pl_drop(all);
    pl_drop(vars);
    arena_reset(&p->scratch, before);
}
/* TERM and the list of what waits for its variables, or NULL for no such list.
 * A copy of this pair is taken apart again. */
Atom *pl_with_waiting(Pl *p, Atom *term, Atom *known) {
    Atom *list = waiting_for(p, term, known, false, NULL);
    return list ? make(p, "-", term, list, NULL) : NULL;
}
/* What waits for the rest TERM of a branch that goes on elsewhere. call_residue_vars/2 tells by
 * the age what is new. */
Atom *pl_waits_of_branch(Pl *p, Atom *term) {
    return waiting_for(p, term, NULL, true, NULL);
}
Atom *pl_without_waiting(Pl *p, Atom *pair, Atom **list) {
    Scan *s = p->run.scan;
    pair = pl_open_term(s, pl_scan_resolve(p, pair));
    *list = field(pair, 1);
    return pl_scan_resolve(p, field(pair, 0));
}
Atom *pl_copy_waiting(Pl *p, Atom *from, bool duplicate) {
    Atom *pair = pl_with_waiting(p, from, NULL), *list;
    Atom *copy = pl_copied_term(p, pair ? pair : from, duplicate, pair);
    if (pair) {
        copy = pl_without_waiting(p, copy, &list);
        pl_wait_again(p, list, false);
    }
    return copy;
}

/* GOAL waits for the variables of ON. */
static void suspend_on(Pl *p, Atom *goal, Atom *on) {
    PlFrame *vars = pl_variable_frame(p->run.scan, pl_ordered_image(p, on));
    for (uint32_t i = 0; i < vars->count; ++i)
        if (!pl_is_awaited(p, vars->slots[i]))
            vars->slots[i] = attribute_place(p, vars->slots[i]);
    if (vars->count)
        suspend_atom(p, goal, vars->slots, vars->count, NULL);
}

/* ---- an earlier state ---- */
static int by_variable(const void *left, const void *right) {
    const PlPastWait *a = left, *b = right;
    int order = var_id_cmp(a->var, b->var);
    return order ? order : (a->goal > b->goal) - (a->goal < b->goal);
}
typedef struct {
    Pl *p;
    PlPast *past;
} LookBack;
static bool note_past(void *context, const CettaDelayGoal *now, const CettaDelayGoal *then) {
    LookBack *l = context;
    Pl *p = l->p;
    pl_first_visit(p, &l->past->taken, now, NULL);
    if (!then)
        return true;
    VarId *vars = pl_raw(&p->scratch, then->var_len * sizeof(*vars));
    memcpy(vars, then->vars, then->var_len * sizeof(*vars));
    size_t goal = then->serial;
    for (uint32_t i = 0; i < then->var_len; ++i)
        PUSH_TEMP(l->past->changed, l->past->count, l->past->room,
                  ((PlPastWait){.var = vars[i], .goal = goal, .value = held(p, then), .vars = vars,
                                .count = then->var_len}));
    return true;
}
/* What waited in the state of the query at MARK, which it can still return to. */
void pl_look_back(Pl *p, PlPast *past, WakeMark mark) {
    *past = (PlPast){.mark = mark};
    if (!cetta_delay_visit_changes(p->run.delays.service, mark.events, note_past,
                                   &(LookBack){p, past}))
        pl_exhausted();
    if (past->count)
        qsort(past->changed, past->count, sizeof(*past->changed), by_variable);
}
static size_t past_waits(const PlPast *past, VarId v) {
    size_t low = 0, high = past->count;
    while (low < high) {
        size_t i = low + (high - low) / 2;
        if (var_id_cmp(past->changed[i].var, v) < 0)
            low = i + 1;
        else
            high = i;
    }
    return low;
}
/* Whether something waits for V, or did so then. */
bool pl_ever_awaited(const Pl *p, const PlPast *past, const Atom *v) {
    size_t i = past_waits(past, v->var_id);
    return pl_is_awaited(p, v) || (i < past->count && var_id_eq(past->changed[i].var, v->var_id));
}
/* A goal that waited for V then, or an attribute that it had. Each one is told once. */
bool pl_next_past_wait(Pl *p, PlPast *past, const Atom *v, PlPastWait *wait) {
    for (size_t i = past_waits(past, v->var_id);
         i < past->count && var_id_eq(past->changed[i].var, v->var_id); ++i) {
        *wait = past->changed[i];
        if (pl_first_visit(p, &past->taken, (const char *)wait->vars, NULL))
            return true;
    }
    if (!pl_is_awaited(p, v))
        return false;
    ArenaMark before = arena_mark(&p->scratch);
    Attributes on;
    attributes(p, v->var_id, &on);
    bool found = false;
    for (uint32_t i = on.count; i-- && !found;) {
        const CettaDelayGoal *item = on.items[i];
        found = item->since <= past->mark.events && pl_first_visit(p, &past->taken, item, NULL);
        if (found)
            *wait = (PlPastWait){.var = v->var_id, .goal = item->serial, .value = held(p, item),
                                 .vars = item->vars, .count = item->var_len};
    }
    if (!found)
        arena_reset(&p->scratch, before);
    return found;
}
bool pl_is_attribution(const Atom *a) {
    return attribution(a);
}
/* '$wait_again'(List) lets what such a list has wait for its variables, and
 * '$wait_no_more'(Vars) takes everything from these variables. */
bool pl_change_waits(Pl *p, const PlCall *call) {
    Delays *d = &p->run.delays;
    PlListWalk items = pl_walk_list(call->args[0]);
    Atom *item;
    while (pl_next_item(p, &items, &item) == PL_ITEM) {
        Atom *t = pl_value(p, item);
        if (call->signature->variant) {
            if (t->kind == ATOM_VAR && pl_is_awaited(p, t) &&
                !cetta_delay_withdraw(d->service, event(d), t->var_id))
                pl_exhausted();
        } else if (attribution(t))
            give_attribute(p, pl_value(p, field(t, 0)), pl_value(p, field(t, 1)), field(t, 2), false);
        else
            suspend_on(p, pl_scan_resolve(p, field(t, 0)), field(t, 1));
    }
    return true;
}

/* The goals that freeze BODY on V again. A cyclic conjunction, installed by
 * put_attr/3, has no finite sequence of them. */
static bool refreeze(Pl *p, Atom *v, Atom *body, Atom ***goals, size_t *used, size_t *room) {
    if (named(body, "$and", 2) && pl_apply_term(p, "cyclic_term", 1, CALL, &body))
        return false;
    Atom **todo = NULL;
    size_t n = 0, cap = 0;
    PUSH_TEMP(todo, n, cap, body);
    while (n) {
        Atom *a = pl_open_term(p->run.scan, pl_scan_resolve(p, todo[--n]));
        if (named(a, "$and", 2)) {
            PUSH_TEMP(todo, n, cap, field(a, 1));
            PUSH_TEMP(todo, n, cap, field(a, 0));
        } else
            PUSH_TEMP(*goals, *used, *room, make(p, "freeze", v, a, NULL));
    }
    pl_drop(todo);
    return true;
}
/* The goals in standard order, each once. Their images decide. */
static size_t ordered_goals(Pl *p, Atom **goals, size_t n) {
    typedef struct { Atom *image, *goal; } Item;
    Item *items = pl_raw(&p->scratch, n * sizeof(*items));
    for (size_t i = 0; i < n; ++i)
        items[i] = (Item){pl_ordered_image(p, goals[i]), goals[i]};
    n = pl_sort_active(p, (Atom **)items, n, sizeof(*items), false, true);
    for (size_t i = 0; i < n; ++i)
        goals[i] = items[i].goal;
    return n;
}
/* The goal T, dif(X, Y), as it waits: the variables that a unification would
 * bind on one side, and their values on the other, the latest first. */
static Atom *difference(Pl *p, Atom *t, const PlEquation *e, size_t n) {
    Arena *pool = &p->run.scan->terms;
    if (n >= PL_MAX_ARITY || atom_structural_has_rational(t))
        return t;
    Atom *sides[2];
    for (unsigned i = 0; i < 2; ++i) {
        SymbolId f = symbol_try_intern_cstr(p->symbols, "f");
        Atom *all = f ? atom_expr_builder_begin(pool, n + 1) : NULL;
        if (!all)
            pl_exhausted();
        if (!(all->expr.elems[0] = atom_symbol_canonical(f)))
            pl_exhausted();
        for (size_t j = 0; j < n; ++j)
            if (!(all->expr.elems[j + 1] =
                      i ? e[j].value : atom_var_with_literal(pool, "_", e[j].var)))
                pl_exhausted();
        sides[i] = n == 1 ? field(all, 0) : atom_expr_builder_finish(pool, all);
        if (!sides[i])
            pl_exhausted();
    }
    return make(p, "dif", sides[0], sides[1], NULL);
}
typedef struct {
    size_t at; /* the first of the variables that it binds */
    int64_t age;
    Atom *goal;
} Difference;
static int compare_differences(const void *left, const void *right) {
    const Difference *a = left, *b = right;
    return a->at != b->at ? (a->at > b->at) - (a->at < b->at) : (a->age < b->age) - (a->age > b->age);
}
/* The goals dif/2 among ITEMS, by the first of VARS that each would bind, and
 * the latest first. */
static size_t differences(Pl *p, Atom *const *vars, size_t n, const CettaDelayGoal *const *items,
                          size_t count, Difference *out) {
    CettaVarMap known = {0};
    PlVarScope scope;
    pl_guard_vars(&scope, &known);
    size_t used = 0;
    for (size_t i = 0; i < n; ++i)
        if (!cetta_var_map_add(&known, vars[i]->var_id, vars[i]))
            pl_exhausted();
    for (size_t i = 0; i < count; ++i) {
        Atom *t = is_cell(items[i]) || is_law(items[i]) ? NULL : held(p, items[i]);
        if (!t || !named(t, "dif", 2))
            continue;
        Atom *const *bound = t->expr.elems + 1;
        size_t at = SIZE_MAX, several = 0;
        const Atom *side = pl_scan_resolve(p, field(t, 0));
        if (side->kind == ATOM_EXPR) {
            bound = side->expr.elems;
            several = side->expr.len - 1;
        }
        for (size_t j = several > 0; j <= several; ++j) {
            const Atom *v = pl_scan_resolve(p, bound[j]);
            if (v->kind == ATOM_VAR) {
                size_t k = cetta_var_map_position(&known, v->var_id);
                at = k < at ? k : at;
            }
        }
        out[used++] = (Difference){at, items[i]->goal->ground.ival, t};
    }
    pl_close_vars(&scope);
    qsort(out, used, sizeof(*out), compare_differences);
    return used;
}

/* Goals that make the variables of a copy of TERM wait as its own do: a list,
 * or their conjunction in standard order. DESCRIBED tells that a module has
 * its own description of an attribute, in which case it is a list. */
static Atom *residual_goals(Pl *p, Atom *term, bool conjunction, bool *described,
                             Name attach, bool *detached) {
    Scan *s = p->run.scan;
    Atom *none = conjunction ? make(p, "true", NULL, NULL, NULL)
                             : pl_require_atom(cetta_term_nil(&s->terms, s->constructors));
    if (!cetta_delay_watching(p->run.delays.service))
        return none;
    ArenaMark before = arena_mark(&p->scratch);
    size_t n, count, used = 0, room = 0;
    Atom **vars = waiting(p, term, NULL, &n, detached), **goals = NULL;
    if (detached && *detached) {
        pl_drop(vars);
        arena_reset(&p->scratch, before);
        return NULL;
    }
    pl_sort_active(p, vars, n, sizeof(*vars), false, false);
    const CettaDelayGoal **items = suspensions(p, vars, n, &count);
    Difference *left = pl_raw(&p->scratch, count * sizeof(*left));
    size_t differ = differences(p, vars, n, items, count, left), next = 0;
    PlMap others = {0};
    for (size_t i = 0; i < n; ++i) {
        Attributes on;
        attributes(p, vars[i]->var_id, &on);
        for (uint32_t j = on.count; j; --j) {
            const CettaDelayGoal *item = on.items[j - 1];
            if (is_cell(item) || is_law(item)) {
                /* A goal that a program can state, once for all its variables. */
                if (is_cell(item) ? !cetta_delay_adds_nothing(p->run.delays.service, item)
                                  : item->var_len == 1 || pl_first_visit(p, &others, item, NULL))
                    PUSH_TEMP(goals, used, room, statement(p, item));
                continue;
            }
            Atom *t = held(p, item);
            if (named(t, "dif", 2)) {
                for (; next < differ && left[next].at == i; ++next)
                    PUSH_TEMP(goals, used, room, left[next].goal);
                continue;
            }
            if (item->var_len > 1 && !pl_first_visit(p, &others, item, NULL))
                continue;
            if (!attribution(t)) {
                if (named(t, ":", 2) && atom_is_symbol(pl_scan_resolve(p, field(t, 0)), "when"))
                    t = field(t, 1);
                PUSH_TEMP(goals, used, room, t);
            }
            else if (!atom_is_symbol(field(t, 1), "freeze") ||
                     !refreeze(p, field(t, 0), pl_scan_resolve(p, field(t, 2)), &goals, &used, &room)) {
                Pred *own = pl_lookup_procedure(p, pl_symbol_spelling(p, atom_symbol_current_id(field(t, 1))),
                                                intern(p, "attribute_goals"), 3);
                if (described && own && own->defined)
                    *described = true;
                PUSH_TEMP(goals, used, room,
                          make(p, attach, field(t, 0), field(t, 1), field(t, 2)));
            }
        }
    }
    Atom *out = none;
    if (conjunction && !(described && *described)) {
        used = ordered_goals(p, goals, used);
        if (used)
            out = goals[--used];
        while (used)
            out = make(p, ",", goals[--used], out, NULL);
    } else
        out = pl_atom_list(p, goals, used, NULL);
    pl_drop(items);
    pl_drop(goals);
    pl_drop(vars);
    arena_reset(&p->scratch, before);
    return out;
}
Atom *pl_residual_goals(Pl *p, Atom *term, bool *detached) {
    /* The receiver can bind the argument before requesting replay.
     * Its provider must then wake the attribute on that binding. */
    return residual_goals(p, term, false, NULL, "$restore_attribute", detached);
}

/* Describe the reachable restrictions as data. Observing an answer
 * cannot run user attribute hooks. */
Atom *pl_answer_goals(Pl *p, Atom *term) {
    return residual_goals(p, term, false, NULL, "put_attr", NULL);
}

/* Two terms stay undecided until a variable is bound that a unification of
 * them would bind, or refer to. If only a cycle can unify them, that can be
 * an error of the goal, but not of whatever binds a variable later. */
static bool differ(Pl *p, Atom *call, bool again) {
    PlEquation *e;
    size_t n, used = 0;
    CettaCyclePolicy cycles =
        again && p->cycles == CETTA_CYCLE_REPORT ? CETTA_CYCLE_FAIL : p->cycles;
    if (!pl_unifier(p, field(call, 0), field(call, 1), cycles, &e, &n))
        return !p->error;
    if (n) {
        ArenaMark before = arena_mark(&p->scratch);
        Atom *goal = difference(p, call, e, n);
        VarId *vars = pl_raw(&p->scratch, 2 * n * sizeof(*vars));
        CettaVarMap seen = {0};
        PlVarScope scope;
        pl_guard_vars(&scope, &seen);
        for (size_t i = 0; i < 2 * n; ++i) {
            const PlEquation *q = &e[n - 1 - i / 2];
            VarId id = i % 2 ? q->end : q->var;
            if ((i % 2 && !q->open) || cetta_var_map_lookup(&seen, id))
                continue;
            Atom *v = atom_var_with_literal(&p->run.scan->terms, "_", id);
            if (!v || !cetta_var_map_add(&seen, id, v))
                pl_exhausted();
            vars[used++] = (pl_is_awaited(p, v) ? v : attribute_place(p, v))->var_id;
        }
        pl_close_vars(&scope);
        record_delay(p, goal, vars, used, NULL);
        arena_reset(&p->scratch, before);
    }
    pl_drop(e);
    return n;
}

/* ---- Relations between integers, as terms of this engine ---- */

static Atom *open_expression(void *context, Atom *a) {
    Pl *p = context;
    a = pl_open_term(p->run.scan, (Atom *)pl_scan_resolve(p, a));
    if (!named(a, "in_set", 2))
        return a;
    /* It says the same as X in Range. */
    const CettaLawTerms terms = {.context = p, .compound = written};
    CettaIntegers n = {&p->scratch, false};
    const CettaIntegerSet *set = read_set(p, pl_scan_resolve(p, field(a, 1)), &n);
    return set ? make(p, "in", field(a, 0), cetta_set_write(&n, &terms, set), NULL) : a;
}
static Atom *fresh_unknown(void *context) {
    Pl *p = context;
    return atom_var_with_id(&p->scratch, "_", fresh_var_id());
}
/* With the flag clpfd_monotonic a variable needs a mark unless it is known to be
 * an integer. */
static bool is_known(void *context, Atom *v) {
    Pl *p = context;
    return cetta_delay_known(p->run.delays.service, v->var_id);
}
static bool no_range(Pl *p, Atom *range) {
    return pl_apply_term(p, "ground", 1, CALL, &range) ? pl_domain(p, "clpfd_domain", culprit(p, range))
                                                       : pl_instantiation(p);
}
/* A relation or a formula is read into the scratch space. */
static bool read_constraint(Pl *p, Atom *goal, CettaReading *r) {
    Atom *wrong = goal = pl_open_term(p->run.scan, (Atom *)pl_scan_resolve(p, goal));
    CettaRelation as;
    if (pl_apply_term(p, "cyclic_term", 1, CALL, &goal))
        return pl_domain(p, "clpfd_expression", culprit(p, goal));
    const CettaLawTerms terms = {.context = p, .open = open_expression, .fresh = fresh_unknown,
                                 .bare = pl_is_flag_true(p, "clpfd_monotonic") ? is_known : NULL};
    CettaIntegers n = {&p->scratch, false};
    CettaReadSays says;
    if (goal->kind == ATOM_EXPR && goal->expr.len == 3 && goal->expr.elems[0]->kind == ATOM_SYMBOL &&
        cetta_law_relation(pl_symbol_spelling(p, atom_symbol_current_id(goal->expr.elems[0])), &as)) {
        Atom *x = field(goal, 0), *y = field(goal, 1);
        /* The variables get their places in the order in which they are read. That of
         * a value comes after those of its expression, and the greater one of two
         * after the lesser one. */
        bool lone = open_expression(p, x)->kind == ATOM_VAR, other = open_expression(p, y)->kind == ATOM_VAR;
        if (lone && (as == CETTA_EQUAL ? !other : other && (as == CETTA_FROM || as == CETTA_ABOVE))) {
            Atom *left = x;
            x = y;
            y = left;
            as = as == CETTA_FROM ? CETTA_UP_TO : as == CETTA_ABOVE ? CETTA_BELOW : as;
        }
        says = cetta_law_read(&n, &terms, as, x, y, r, &wrong);
    } else
        says = cetta_formula_read(&n, &terms, goal, r, &wrong);
    switch (says) {
    case CETTA_READ: return true;
    case CETTA_READ_NO_MARK: return pl_instantiation(p);
    case CETTA_READ_NO_INTEGER: return pl_type(p, "integer", culprit(p, wrong));
    case CETTA_READ_NO_RANGE: return no_range(p, wrong);
    case CETTA_READ_NO_FORMULA: return pl_domain(p, "clpfd_reifiable_expression", culprit(p, wrong));
    case CETTA_READ_NO_MEMORY: pl_exhausted();
    default: return pl_domain(p, "clpfd_expression", culprit(p, wrong));
    }
}
/* The variables of a reading that is to be entered have places of their own. */
static void give_places(Pl *p, CettaReading *r) {
    for (size_t i = 0; i < r->variable_count; ++i) {
        CettaLawVariable *v = &r->variables[i];
        if (v->made || !pl_is_awaited(p, v->atom))
            v->id = (v->made ? new_place(p) : attribute_place(p, v->atom))->var_id;
    }
}
/* What was read holds from now on, or, to CONSIDER it, only what follows at
 * present is told. */
static bool post(Pl *p, CettaReading *r, bool consider, Goal **next) {
    CettaDelayService *service = service_of(p);
    give_places(p, r);
    CettaSettled said = consider ? cetta_delay_consider(service, event(&p->run.delays), r)
                                 : cetta_delay_enter(service, event(&p->run.delays), r);
    if (said)
        return unsettled(p, said, NULL);
    *next = settled(p, *next);
    return true;
}
static bool constrain(Pl *p, Atom *goal, bool consider, Goal **next) {
    ArenaMark before = arena_mark(&p->scratch);
    CettaReading r;
    bool ok = read_constraint(p, goal, &r) && post(p, &r, consider, next);
    arena_reset(&p->scratch, before);
    return ok;
}
/* The items of the proper list LIST, or NULL. */
static Atom **items_of(Pl *p, Atom *list, size_t *count) {
    PlListWalk items = pl_walk_list(list = pl_scan_resolve(p, list));
    Atom *item, **all = NULL;
    if (pl_list_end(p, &items) != PL_LIST_END)
        return NULL;
    all = pl_raw(&p->scratch, (items.count + 1) * sizeof(*all));
    *count = 0;
    for (items = pl_walk_list(list); pl_next_item(p, &items, &item) == PL_ITEM;)
        all[(*count)++] = pl_scan_resolve(p, item);
    return all;
}
/* LAW says something about the WIDTH arguments ON, in this order. NUMBERS begins
 * with room for the integers among them. */
static bool post_about(Pl *p, CettaLaw law, Atom *const *on, size_t width, CettaEnd *numbers, bool consider, Goal **next) {
    size_t *places = pl_raw(&p->scratch, (width + 1) * sizeof(*places));
    CettaReading r;
    for (size_t i = 0; i < width; ++i) {
        places[i] = i;
        numbers[i] = 0;
    }
    law.count = law.width = width;
    law.numbers = numbers;
    law.places = places;
    return about(p, &law, on, &r) && post(p, &r, consider, next);
}
/* The items of LIST, variables and integers, differ. HOW is the name of the
 * constraint, or anything else to consider it. */
static bool differ_in(Pl *p, Atom *list, Atom *how, Goal **next) {
    ArenaMark before = arena_mark(&p->scratch);
    size_t width;
    Atom **on = items_of(p, list, &width);
    bool weak = atom_is_symbol(how, "all_different");
    const CettaLaw law = {.kind = CETTA_LAW_DISTINCT, .operation = weak ? CETTA_ONE_BY_ONE : CETTA_TOGETHER};
    bool ok = on && post_about(p, law, on, width, pl_raw(&p->scratch, (width + 1) * sizeof(CettaEnd)),
                               !weak && !atom_is_symbol(how, "all_distinct"), next);
    arena_reset(&p->scratch, before);
    return ok;
}
/* The items of LIST are one of the ROWS, which are lists of integers. */
static bool is_in_table(Pl *p, Atom *list, Atom *rows, Goal **next) {
    ArenaMark before = arena_mark(&p->scratch);
    CettaLaw law = {.kind = CETTA_LAW_TABLE};
    size_t width = 0, count = 0, length;
    Atom **on = items_of(p, list, &width), **all = on ? items_of(p, rows, &count) : NULL;
    if (width && count >= SIZE_MAX / sizeof(CettaEnd) / width)
        pl_exhausted();
    bool ok = all;
    CettaEnd *numbers = ok ? pl_raw(&p->scratch, (width * (count + 1) + 1) * sizeof(*numbers)) : NULL;
    for (size_t i = 0; i < count && ok; ++i) {
        ArenaMark row = arena_mark(&p->scratch);
        Atom **items = items_of(p, all[i], &length);
        for (size_t j = 0; items && length == width && j < width && ok; ++j)
            ok = cetta_end_read(items[j], &numbers[(law.rows + 1) * width + j]) || pl_type(p, "integer", culprit(p, items[j]));
        law.rows += items && length == width;
        arena_reset(&p->scratch, row);
    }
    ok = ok && post_about(p, law, on, width, numbers, false, next);
    arena_reset(&p->scratch, before);
    return ok;
}
/* X or each item of a list is in the SET. */
static bool tell_one(Pl *p, Atom *x, const CettaIntegerSet *set) {
    CettaEnd value;
    x = pl_scan_resolve(p, x);
    if (x->kind == ATOM_VAR) {
        CettaSettled said = tell(p, x, set);
        return !said || unsettled(p, said, x);
    }
    return cetta_end_read(x, &value) ? cetta_set_has(set, value) : pl_type(p, "integer", culprit(p, x));
}
/* Each item of the list XS is in the SET. All of them are told before a law has
 * its turn. */
static bool tell_all(Pl *p, Atom *xs, const CettaIntegerSet *set, Goal **next) {
    PlListWalk items = pl_walk_list(xs);
    Atom *item;
    bool ok = true, held = cetta_delay_is_held(p->run.delays.service);
    if (!held && !cetta_delay_hold(service_of(p), event(&p->run.delays)))
        pl_exhausted();
    while (ok && pl_next_item(p, &items, &item) == PL_ITEM)
        ok = tell_one(p, item, set);
    if (ok && !held)
        *next = settling(p, no_goals(p), *next);
    return ok;
}
static bool is_proper_list(Pl *p, Atom *list) {
    PlListWalk items = pl_walk_list(list);
    return pl_list_end(p, &items) == PL_LIST_END;
}
static bool tell_set(Pl *p, Atom *xs, Atom *list, Goal **next) {
    ArenaMark before = arena_mark(&p->scratch);
    CettaIntegers n = {&p->scratch, false};
    const CettaIntegerSet *set = read_set(p, pl_scan_resolve(p, list), &n);
    xs = pl_scan_resolve(p, xs);
    bool ok = !set ? pl_atom_type(p, "fdset", pl_scan_resolve(p, list))
            : is_proper_list(p, xs) ? tell_all(p, xs, set, next) : tell_one(p, xs, set);
    arena_reset(&p->scratch, before);
    if (ok)
        *next = settled(p, *next);
    return ok;
}
/* X, or each item of the list X if there are MANY, is in the RANGE. */
static bool tell_range(Pl *p, Atom *x, Atom *range, bool many, Goal **next) {
    ArenaMark before = arena_mark(&p->scratch);
    CettaIntegers n = {&p->scratch, false};
    const CettaLawTerms terms = {.context = p, .open = open_expression};
    const CettaIntegerSet *set = NULL;
    Atom *item = x = pl_scan_resolve(p, x), *wrong;
    PlListWalk items = pl_walk_list(x);
    bool ok = true;
    range = pl_scan_resolve(p, range);
    while (ok && (!many || pl_next_item(p, &items, &item) == PL_ITEM)) {
        CettaEnd value;
        item = pl_scan_resolve(p, item);
        ok = item->kind == ATOM_VAR || cetta_end_read(item, &value) || pl_type(p, "integer", culprit(p, item));
        if (!many)
            break;
    }
    if (ok && cetta_set_read(&n, &terms, range, &set, &wrong))
        ok = n.failed ? (pl_exhausted(), false) : no_range(p, range);
    ok = ok && (many ? tell_all(p, x, set, next) : tell_one(p, x, set));
    arena_reset(&p->scratch, before);
    if (ok)
        *next = settled(p, *next);
    return ok;
}

/* ---- What a program asks about integers ---- */

/* The set of X, or NULL with an error. */
static const CettaIntegerSet *set_of(Pl *p, Atom *x, CettaIntegers *n) {
    CettaEnd value;
    x = pl_scan_resolve(p, x);
    if (x->kind == ATOM_VAR) {
        const CettaIntegerSet *set = cetta_delay_known(p->run.delays.service, x->var_id);
        return set ? set : cetta_all_integers;
    }
    if (cetta_end_read(x, &value))
        return cetta_set_interval(n, value, value);
    pl_type(p, "integer", culprit(p, x));
    return NULL;
}
static bool meet_end(Pl *p, Atom *to, CettaEnd a) {
    return meet(p, to, end_atom(p, a));
}
/* '$fd_set'(X, Set), '$fd_ends'(X, Low, High), '$fd_size'(X, Size). */
bool pl_ask_set(Pl *p, const PlCall *call) {
    ArenaMark before = arena_mark(&p->scratch);
    CettaIntegers n = {&p->scratch, false};
    const CettaIntegerSet *set = set_of(p, call->args[0], &n);
    bool ok = set;
    switch (ok ? call->signature->variant : 3) {
    case 0: ok = meet(p, call->args[1], set_list(p, set)); break;
    case 1: ok = meet_end(p, call->args[1], cetta_set_low(set)) && meet_end(p, call->args[2], cetta_set_high(set)); break;
    case 2: ok = meet_end(p, call->args[1], cetta_set_size(&n, set)); break;
    default: break;
    }
    if (n.failed)
        pl_exhausted();
    arena_reset(&p->scratch, before);
    return ok;
}
/* '$fd_known'(X): something is known about X as an integer. */
bool pl_ask_known(Pl *p, const PlCall *call) {
    const Atom *x = pl_scan_resolve(p, call->args[0]);
    return x->kind == ATOM_VAR && cetta_delay_known(p->run.delays.service, x->var_id);
}
/* '$fd_verdict'(Relation, Truth, Partial): Truth is 1 or 0 if the relation is
 * decided by what is known, and unbound if it is not. Partial is true if one of
 * its operations has no value for some of the arguments. */
bool pl_ask_verdict(Pl *p, const PlCall *call) {
    ArenaMark before = arena_mark(&p->scratch);
    CettaIntegers n = {&p->scratch, false};
    CettaReading r;
    bool partial = false, ok = read_constraint(p, call->args[0], &r);
    if (ok) {
        const CettaIntegerSet **known = pl_raw(&p->scratch, (r.variable_count + 1) * sizeof(*known));
        for (size_t i = 0; i < r.variable_count && ok; ++i)
            ok = r.variables[i].made || (known[i] = set_of(p, r.variables[i].atom, &n));
        CettaVerdict says = ok ? cetta_reading_verdict(&n, &r, known, &partial) : CETTA_OPEN;
        if (n.failed)
            pl_exhausted();
        ok = ok && (says == CETTA_OPEN || meet_end(p, call->args[1], cetta_small(says == CETTA_ALWAYS))) &&
             meet(p, call->args[2], pl_symbol_atom(p, partial ? "true" : "false"));
    }
    arena_reset(&p->scratch, before);
    return ok;
}
/* '$fd_degree'(X, N): so many constraints wait for X. */
bool pl_ask_degree(Pl *p, const PlCall *call) {
    const Atom *x = pl_scan_resolve(p, call->args[0]);
    size_t degree = x->kind == ATOM_VAR ? cetta_delay_degree(p->run.delays.service, x->var_id) : 0;
    return meet(p, call->args[1], pl_size_atom(p, degree));
}
/* '$fd_select'(By, Xs, X, Rest): X is the variable of the list Xs that a search
 * takes next, and Rest has the others. It fails if there is none. */
bool pl_ask_selected(Pl *p, const PlCall *call) {
    static const char *const names[] = {"leftmost", "ff", "ffc", "min", "max"};
    Scan *s = p->run.scan;
    Atom *by = pl_scan_resolve(p, call->args[0]), *list = call->args[1], *rest = NULL, **open = NULL;
    unsigned how = 0;
    while (how < 4 && !atom_is_symbol(by, names[how]))
        ++how;
    ArenaMark before = arena_mark(&p->scratch);
    VarId *vars = NULL;
    size_t n = 0, room = 0, known = 0, places = 0;
    while (!cetta_term_is_nil(list = pl_open_term(s, pl_scan_resolve(p, list)), s->constructors) && !(rest && !how)) {
        Atom *x = pl_scan_resolve(p, field(list, 0));
        list = field(list, 1);
        if (x->kind != ATOM_VAR)
            continue;
        rest = list;
        PUSH_TEMP(open, n, room, x);
        PUSH_TEMP(vars, known, places, x->var_id);
    }
    CettaIntegers numbers = {&p->scratch, false};
    size_t at = cetta_delay_choose(p->run.delays.service, &numbers, how, vars, n);
    if (numbers.failed)
        pl_exhausted();
    Atom *x = at < n ? open[at] : NULL;
    if (x && how) {
        memmove(open + at, open + at + 1, (n - at - 1) * sizeof(*open));
        rest = pl_atom_list(p, open, n - 1, NULL);
    }
    pl_drop(open);
    pl_drop(vars);
    arena_reset(&p->scratch, before);
    return x && meet(p, call->args[2], x) && meet(p, call->args[3], rest);
}
/* '$fd_queued'(N): so many propagators have been woken and wait for their turn. */
bool pl_ask_queued(Pl *p, const PlCall *call) {
    return meet(p, call->args[0], pl_size_atom(p, cetta_delay_queued(p->run.delays.service)));
}

/* Lists of candidate integer values. A finite list is required at this
 * boundary. Ranges kept symbolic by the caller never enter this graph. */
static bool menu_size(Pl *p, Atom *list, uint32_t *count) {
    PlListWalk walk = pl_walk_list(list);
    PlListPart end = pl_list_end(p, &walk);
    if (end != PL_LIST_END)
        return end == PL_LIST_OPEN ? pl_instantiation(p) : pl_atom_type(p, "list", list);
    if (walk.count >= UINT32_MAX)
        pl_exhausted();
    *count = (uint32_t)walk.count;
    return true;
}

bool pl_distinct_domains(Pl *p, const PlCall *call) {
    uint32_t count = 0;
    if (!menu_size(p, call->args[0], &count))
        return false;
    ArenaMark mark = arena_mark(&p->scratch);
    size_t room = (size_t)count + 1;
    CettaDistinctRow *rows = pl_raw(&p->scratch, room * sizeof(*rows));
    PlListWalk outer = pl_walk_list(call->args[0]);
    size_t total = 0;
    for (uint32_t i = 0; i < count; ++i) {
        Atom *row;
        if (pl_next_item(p, &outer, &row) != PL_ITEM || !menu_size(p, row, &rows[i].count))
            return false;
        total += rows[i].count;
        if (total >= UINT32_MAX)
            pl_exhausted();
        Atom **items = pl_raw(&p->scratch, ((size_t)rows[i].count + 1) * sizeof(*items));
        PlListWalk inner = pl_walk_list(row);
        for (uint32_t j = 0; j < rows[i].count; ++j) {
            Atom *value;
            if (pl_next_item(p, &inner, &value) != PL_ITEM)
                return false;
            items[j] = pl_scan_resolve(p, value);
            if (!pl_is_int64(items[j]) && !pl_is_bigint(items[j]))
                return pl_atom_type(p, "integer", items[j]);
        }
        rows[i].items = items;
    }
    CettaDistinctProjection out = {
        .values = pl_raw(&p->scratch, room * sizeof(*out.values)),
        .supported = pl_raw(&p->scratch, total + 1),
    };
    CettaDistinctStatus status = cetta_distinct_project(NULL, rows, count, NULL, &out);
    if (status == CETTA_DISTINCT_INTERRUPTED)
        pl_exhausted();
    if (status != CETTA_DISTINCT_DOMAINS) {
        arena_reset(&p->scratch, mark);
        return false;
    }
    Atom **kept = pl_raw(&p->scratch, room * sizeof(*kept));
    Atom **items = pl_raw(&p->scratch, (total + 1) * sizeof(*items));
    size_t at = 0;
    for (uint32_t i = 0; i < count; ++i) {
        size_t used = 0;
        for (uint32_t j = 0; j < rows[i].count; ++j)
            if (out.supported[at++])
                items[used++] = rows[i].items[j];
        kept[i] = pl_atom_list(p, items, used, NULL);
        if (!kept[i])
            pl_exhausted();
    }
    Atom *reduced = pl_atom_list(p, kept, count, NULL);
    Atom *reserved = pl_atom_list(p, out.values, out.nvalues, NULL);
    arena_reset(&p->scratch, mark);
    if (!reduced || !reserved)
        pl_exhausted();
    return meet(p, call->args[1], reduced) && meet(p, call->args[2], reserved);
}

typedef struct {
    Pl *p;
    SymbolId module;
} Notification;

/* Notify only the named module's suspended calls. In particular a
 * narrower domain is no reason to thaw a goal waiting for a value. */
static bool observes_change(void *context, const CettaDelayGoal *item) {
    Notification *notice = context;
    if (is_cell(item) || is_law(item))
        return false;
    Atom *t = held(notice->p, item);
    if (!named(t, ":", 2))
        return false;
    Atom *module = pl_scan_resolve(notice->p, field(t, 0));
    return module->kind == ATOM_SYMBOL && atom_symbol_current_id(module) == notice->module;
}

/* The open variables that something has waited for since the mark. */
typedef struct {
    Pl *p;
    int64_t since; /* the slot of the mark, */
    uint64_t serial; /* and the serial number for what has no slot */
    bool projecting;
    Atom **vars;
    size_t count, room;
} Residue;
static bool note_residue(void *context, const CettaDelayGoal *item) {
    Residue *r = context;
    Pl *p = r->p;
    if (is_cell(item) || is_law(item)) {
        for (size_t i = 0; item->serial > r->serial && i < item->var_len; ++i) {
            Atom *v = pl_scan_resolve(p, name_of(p, item->vars[i]));
            if (v->kind == ATOM_VAR)
                PUSH_TEMP(r->vars, r->count, r->room, v);
        }
        return true;
    }
    Atom *t = held(p, item);
    if (item->goal->ground.ival < r->since || named(t, "$residue", 1) ||
        (r->projecting && private_exclusions(p, item)))
        return true;
    if (attribution(t)) {
        PUSH_TEMP(r->vars, r->count, r->room, pl_scan_resolve(p, field(t, 0)));
        return true;
    }
    for (uint32_t i = 0; i < item->var_len; ++i) {
        Atom *v = atom_var_with_literal(&p->run.scan->terms, "_", item->vars[i]);
        if (!v)
            pl_exhausted();
        PUSH_TEMP(r->vars, r->count, r->room, v);
    }
    return true;
}
static Atom *residue_variables(Pl *p, int64_t since, uint64_t serial, bool projecting) {
    Residue r = {.p = p, .since = since, .serial = serial, .projecting = projecting};
    if (!cetta_delay_visit_live(p->run.delays.service, note_residue, &r))
        pl_exhausted();
    r.count = pl_sort_active(p, r.vars, r.count, sizeof(*r.vars), false, true);
    Atom *list = pl_atom_list(p, r.vars, r.count, NULL);
    pl_drop(r.vars);
    return list;
}

/* The last serial number that a change up to EVENT has. */
typedef struct {
    uint64_t event, serial;
} SerialAt;
static bool note_serial(void *context, const CettaDelayGoal *item) {
    SerialAt *at = context;
    if (item->since <= at->event && item->serial > at->serial)
        at->serial = item->serial;
    return true;
}
static uint64_t serial_at(Pl *p, uint64_t event) {
    SerialAt at = {event, 0};
    (void)cetta_delay_visit_live(p->run.delays.service, note_serial, &at);
    return at.serial;
}

/* Restrict the added roots to this query. An earlier global may have
 * its own attributes. They matter only if the answer reaches them.
 * The ordinary closure walk visits each actual suspension just once. */
Atom *pl_proof_root(Pl *p, Atom *visible) {
    Scan *s = p->run.scan;
    size_t first = s->start.wake.count;
    if (!s->observe_residue || !cetta_delay_watching(p->run.delays.service))
        return visible;
    Atom *vars = residue_variables(p, first, serial_at(p, s->start.wake.events), true);
    return cetta_term_is_nil(vars, s->constructors) ? visible : pl_term(p, "-", visible, vars);
}

static bool attribute_operation(Pl *p, Name name, Atom *const *args) {
    Atom *v = (Atom *)pl_scan_resolve(p, args[0]);
    if (!strcmp(name, "attvar"))
        return pl_is_awaited(p, v);
    if (!strcmp(name, "del_attrs")) {
        Delays *d = &p->run.delays;
        if (pl_is_awaited(p, v) && !cetta_delay_unwatch(d->service, event(d), v->var_id))
            pl_exhausted();
        return true;
    }
    if (!strcmp(name, "term_attvars")) {
        size_t n;
        ArenaMark before = arena_mark(&p->scratch);
        Atom **vars = waiting(p, args[0], NULL, &n, NULL);
        Atom *list = pl_atom_list(p, vars, n, NULL);
        pl_drop(vars);
        arena_reset(&p->scratch, before);
        return meet(p, args[1], list);
    }
    if (!strcmp(name, "$waiting"))
        return meet(p, args[1], pl_answer_goals(p, args[0]));
    if (!strcmp(name, "$residue_mark")) {
        /* A goal that is never woken. What waits now is not changed in place
         * from here on. */
        v = attribute_place(p, v);
        suspend_atom(p, make(p, "$residue", v, NULL, NULL), &v, 1, NULL);
        p->run.delays.observed = p->run.delays.mark.count;
        return true;
    }
    if (!strcmp(name, "$residue_variables")) {
        Delays *d = &p->run.delays;
        const CettaDelayGoal *mark;
        if (v->kind != ATOM_VAR || cetta_delay_goals_on(d->service, v->var_id, &mark, 1) != 1)
            return false;
        /* If the goal has another answer, the mark comes back. */
        int64_t since = mark->goal->ground.ival;
        uint64_t serial = mark->serial;
        if (!cetta_delay_revise(d->service, event(d), v->var_id, mark, NULL))
            pl_exhausted();
        return meet(p, args[1], residue_variables(p, since, serial, false));
    }
    if (!strcmp(name, "$suspend")) {
        suspend_on(p, args[0], args[1]);
        return true;
    }
    if (!strcmp(name, "copy_term_nat"))
        return meet(p, args[1], pl_copied_term(p, args[0], false, false));
    bool put = !strcmp(name, "put_attr"), get = !strcmp(name, "get_attr");
    Atom *module = (Atom *)pl_scan_resolve(p, args[1]);
    if (v->kind != ATOM_VAR && (put || get || module->kind == ATOM_SYMBOL))
        return put ? pl_uninstantiation(p, culprit(p, v)) : !get;
    if (module->kind != ATOM_SYMBOL)
        return get && !pl_is_awaited(p, v) ? false : pl_type(p, "atom", culprit(p, module));
    if (put)
        give_attribute(p, v, module, args[2], false);
    else if (!get)
        drop_attribute(p, v, module);
    else {
        const CettaDelayGoal *item = pl_is_awaited(p, v) ? attribute_of(p, v, module) : NULL;
        return item && meet(p, args[2], field(held(p, item), 2));
    }
    return true;
}
bool pl_waits_for(Pl *p, const Atom *v) {
    return pl_is_awaited(p, v);
}
/* An argument that V stands for gets another value. */
bool pl_tries_unification(Name name, unsigned arity) {
    return arity == 2 && (!strcmp(name, "\\=") || !strcmp(name, "subsumes_term"));
}
static Atom *trial(Pl *p, Name name, Atom *x, Atom *y) {
    bool subsumes = !strcmp(name, "subsumes_term");
    /* No term subsumes another by a cycle, whatever the flag makes of one. */
    Atom *equal = make(p, subsumes && p->cycles == CETTA_CYCLE_REPORT ? "unify_with_occurs_check"
                                                                     : "=", x, y, NULL);
    if (!subsumes)
        return make(p, "\\+", equal, NULL, NULL);
    /* The unification leaves the variables of Y as they are. */
    Scan *s = p->run.scan;
    PlFrame *f = pl_raw(&s->terms, sizeof(*f) + 2 * sizeof(Atom *));
    *f = (PlFrame){.count = 2, .parent = s->frames};
    pl_fresh_slots(s, f, 0);
    s->frames = f;
    Atom *before = f->slots[0], *after = f->slots[1];
    Atom *test = make(p, "==", before, after, NULL);
    test = make(p, ",", make(p, "term_variables", before, after, NULL), test, NULL);
    test = make(p, ",", make(p, "term_variables", y, before, NULL), make(p, ",", equal, test, NULL), NULL);
    return make(p, "\\+", make(p, "\\+", test, NULL, NULL), NULL, NULL);
}
/* G calls CALL, which reads or changes what waits for a variable. */
Goal *pl_suspension_goal(Pl *p, Goal *g, Atom *call) {
    Name name = pl_symbol_spelling(p, atom_symbol_current_id(call->expr.elems[0]));
    p->context = name;
    p->context_arity = call->expr.len - 1;
    if (pl_assigns(p)) {
        /* What waits keeps the arguments of this moment, not their places. */
        Atom *now[5] = {call->expr.elems[0]};
        assert(call->expr.len <= 5);
        for (CettaExprLen i = 1; i < call->expr.len; ++i)
            now[i] = pl_settle(p, call->expr.elems[i]);
        if (!(call = atom_expr(&p->run.scan->terms, now, call->expr.len)))
            pl_exhausted();
    }
    bool ok = true;
    Goal *next = g->next;
    if (!strncmp(name, "shift", 5))
        return pl_shift_goal(p, g, field(call, 0));
    if (!strcmp(name, "$commit"))
        return pl_later_commit(p, g, call);
    if (!strcmp(name, "freeze")) {
        Atom *v = (Atom *)pl_scan_resolve(p, field(call, 0)), *body = field(call, 1);
        if (v->kind != ATOM_VAR) {
            next = pl_syntax_goal(p, make(p, "call", body, NULL, NULL), next, p->run.depth);
            goto done;
        }
        if (!named(pl_scan_resolve(p, body), ":", 2))
            body = make(p, ":", make(p, "user", NULL, NULL, NULL), body, NULL);
        give_attribute(p, v, make(p, "freeze", NULL, NULL, NULL), body, true);
    } else if (!strcmp(name, "$constrain") || !strcmp(name, "$consider"))
        ok = constrain(p, field(call, 0), !strcmp(name, "$consider"), &next);
    else if (!strcmp(name, "$distinct"))
        ok = differ_in(p, field(call, 0), pl_scan_resolve(p, field(call, 1)), &next);
    else if (!strcmp(name, "$table"))
        ok = is_in_table(p, field(call, 0), field(call, 1), &next);
    else if (!strcmp(name, "$in") || !strcmp(name, "$ins"))
        ok = tell_range(p, field(call, 0), field(call, 1), !strcmp(name, "$ins"), &next);
    else if (!strcmp(name, "$tell"))
        ok = tell_set(p, field(call, 0), field(call, 1), &next);
    else if (!strcmp(name, "$propagation")) {
        /* What the goal tells is noted, and no law has a turn before its end. */
        if (!cetta_delay_is_held(p->run.delays.service)) {
            if (!cetta_delay_hold(service_of(p), event(&p->run.delays)))
                pl_exhausted();
            next = settling(p, no_goals(p), next);
        }
        next = pl_syntax_goal(p, make(p, "once", field(call, 0), NULL, NULL), next, p->run.depth);
    } else if (!strcmp(name, "$later")) {
        /* The goal has its turn when the laws and the propagators have had theirs. */
        ArenaMark before = arena_mark(&p->scratch);
        size_t slot = new_slot(p, make(p, "call", field(call, 0), NULL, NULL));
        Atom *id = atom_int(&p->scratch, slot);
        p->run.delays.waits[slot] = (PlWait){.first = slot, .event = event(&p->run.delays)};
        if (!id || !cetta_delay_suspend(service_of(p), p->run.delays.mark.events, CETTA_DELAY_CLIENT_PROLOG, id, NULL, 0, true))
            pl_exhausted();
        arena_reset(&p->scratch, before);
        next = settled(p, next);
    } else if (!strcmp(name, "$notify")) {
        Atom *x = pl_scan_resolve(p, field(call, 0));
        Atom *module = pl_scan_resolve(p, field(call, 1));
        if (module->kind != ATOM_SYMBOL)
            ok = pl_atom_type(p, "atom", module);
        else if (pl_is_awaited(p, x)) {
            Delays *d = &p->run.delays;
            Notification notice = {p, atom_symbol_register_id(module)};
            if (!cetta_delay_notify(d->service, event(d), x->var_id, observes_change, &notice))
                pl_exhausted();
            next = settled(p, next);
        }
    } else if (pl_tries_unification(name, p->context_arity))
        next = pl_syntax_goal(p, trial(p, name, field(call, 0), field(call, 1)), next,
                              p->run.depth);
    else if (!strcmp(name, "dif") || !strcmp(name, "$dif"))
        ok = differ(p, call, *name == '$');
    else if (!strcmp(name, "frozen") || (!strcmp(name, "copy_term") && p->context_arity == 3)) {
        Scan *s = p->run.scan;
        bool described = false, copied = *name == 'c';
        Atom *const *args = call->expr.elems + 1;
        Atom *goals = residual_goals(p, args[0], !copied, &described, "put_attr", NULL);
        if (copied)
            goals = make(p, "-", args[0], goals, NULL);
        if (described)
            next = pl_syntax_goal(p, copied ? make(p, "$described_copy", goals, args[1], args[2])
                                            : make(p, "$described_goal", goals, args[1], NULL),
                                  next, p->run.depth);
        else if (copied) {
            goals = pl_open_term(s, pl_copied_term(p, goals, false, false));
            ok = meet(p, args[1], field(goals, 0)) &&
                 meet(p, args[2], field(goals, 1));
        } else
            ok = meet(p, args[1], goals);
    }
    else if (!strcmp(name, "put_attr") && is_integers(pl_scan_resolve(p, field(call, 1))) &&
             pl_scan_resolve(p, field(call, 0))->kind == ATOM_VAR)
        ok = tell_set(p, field(call, 0), field(call, 2), &next);
    else
        ok = attribute_operation(p, name, call->expr.elems + 1);
done:
    return pl_goal(p, ok ? SUCCEED : FAIL, next, g->handler, g->cut);
}
