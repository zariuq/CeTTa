#include <assert.h>

#include "activation.h"
#include "answer_index.h"
#include "delay_service.h"
#include "library_csp.h"
#include "petta_clpfd.h"
#include "term_canon.h"

/* Attributed variables and goals that wait for a variable. The service
 * knows which variables each one waits for, and undoes its own changes.
 * What waits belongs to the query and has a place in ATOMS. An attribute
 * is '$attribute'(Var, Module, Value), and everything else is a goal to run
 * again. */
static void wait_for(Pl *p, size_t slot, const VarId *vars, size_t n, uint32_t event) {
    ArenaMark before = arena_mark(&p->scratch);
    Atom *id = atom_int(&p->scratch, slot);
    if (!id || !cetta_delay_suspend(p->run.delays.service, event, CETTA_DELAY_CLIENT_PROLOG, id,
                                    vars, n, false))
        pl_exhausted();
    arena_reset(&p->scratch, before);
}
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

static uint32_t event(Delays *d) {
    if (d->mark.events >= UINT32_MAX - 1)
        pl_exhausted();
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
    if (!d->service) {
        d->service = cetta_delay_service_new();
        if (!d->service)
            pl_exhausted();
        p->run.scan->woken =
            bindings_builder_write_mark(search_context_builder(&p->run.scan->search));
    }
    if (!n || n > UINT32_MAX || d->mark.count == UINT32_MAX)
        pl_exhausted();
    if (d->mark.count == d->capacity) {
        size_t room = d->capacity;
        d->waits = pl_grow(d->waits, &room, sizeof(PlWait), false);
        d->atoms = pl_grow(d->atoms, &d->capacity, sizeof(Atom *), false);
    }
    size_t at = d->mark.count++;
    d->atoms[at] = value;
    if (!existing) {
        d->waits[at] = (PlWait){at, event(d), 0, NULL};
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

static Atom *held(Pl *p, const CettaDelayGoal *item) {
    Delays *d = &p->run.delays;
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
static bool named(const Atom *a, Name name, unsigned arity) {
    return a->kind == ATOM_EXPR && a->expr.len == arity + 1 &&
           atom_is_symbol(a->expr.elems[0], name);
}
static Atom *field(const Atom *a, unsigned i) {
    return a->expr.elems[i + 1];
}
static bool attribution(const Atom *a) {
    return named(a, "$attribute", 3);
}
bool pl_waits(const Pl *p) {
    return cetta_delay_watching(p->run.delays.service);
}
bool pl_is_awaited(const Pl *p, const Atom *v) {
    return v->kind == ATOM_VAR && cetta_delay_watches(p->run.delays.service, v->var_id);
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
static Atom *attribute_place(Pl *p, Atom *plain) {
    if (pl_assigns(p))
        plain = pl_settle(p, plain);
    Atom *own = new_place(p);
    refer(p, plain, own);
    return own;
}
static const CettaDelayGoal *attribute_of(Pl *p, const Atom *v, const Atom *module) {
    ArenaMark before = arena_mark(&p->scratch);
    Attributes a;
    attributes(p, v->var_id, &a);
    const CettaDelayGoal *found = NULL;
    for (uint32_t i = 0; i < a.count && !found; ++i) {
        const Atom *t = held(p, a.items[i]);
        if (attribution(t) && atom_symbol_current_id(field(t, 1)) == atom_symbol_current_id(module))
            found = a.items[i];
    }
    arena_reset(&p->scratch, before);
    return found;
}
static void drop_attribute(Pl *p, const Atom *v, const Atom *module) {
    Delays *d = &p->run.delays;
    const CettaDelayGoal *existing = pl_is_awaited(p, v) ? attribute_of(p, v, module) : NULL;
    if (existing && !cetta_delay_revise(d->service, event(d), v->var_id, existing, NULL))
        pl_exhausted();
}
static void give_attribute(Pl *p, Atom *v, Atom *module, Atom *value, bool append) {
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
    if (cetta_delay_watches(p->run.delays.service, v))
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
/* What waited for a variable that is now bound runs before everything else.
 * A plain variable refers to one that waits, and of two that wait the younger
 * to the older, whichever way the store joined them. Neither depends on a
 * plain variable in between, which can be assigned later. */
static Goal **deliver(Pl *p, Goal **next, Goal *after) {
    Delays *d = &p->run.delays;
    while (cetta_delay_has_woken(d->service)) {
        CettaDelayGoal item;
        if (!cetta_delay_take_woken(d->service, event(d), &item))
            pl_exhausted();
        *next = woken(p, held(p, &item), after);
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
        if (!next_to || !cetta_delay_watches(d->service, v))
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
        if (!cetta_delay_bound(d->service, event(d), v))
            pl_exhausted();
        next = deliver(p, next, after);
    }
    pl_drop(bound.vars);
    s->woken = bindings_builder_write_mark(bb);
}
void pl_wake(Pl *p) {
    Delays *d = &p->run.delays;
    wake_atoms(p);
    if (!p->run.depth && !p->run.step_handler && !d->observed && !d->lasts &&
        !p->load_mark.wake.count && !cetta_delay_watching(d->service))
        pl_free_delays(p);
}

typedef struct {
    Pl *p;
    CettaVarMap *seen;
} WaitScope;

/* A fresh atom witnesses any finite family of exclusions X \= ground
 * on a private variable. Only omit it as an extra root. If X occurs
 * in a projection, premise or other restriction the closure still
 * carries all its exclusions. Do not apply this to an inherited or
 * stored restriction, or assume anything about arbitrary attributes. */
static bool private_exclusions(Pl *p, const CettaDelayGoal *item) {
    if (item->var_len != 1 || !named(held(p, item), "dif", 2))
        return false;
    Attributes on;
    attributes(p, item->vars[0], &on);
    for (uint32_t i = 0; i < on.count; ++i) {
        const CettaDelayGoal *other = on.items[i];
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
    if (item->goal->ground.ival < p->run.scan->start.wake.count ||
        named(held(p, item), "$residue", 1))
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
                Atom *t = held(p, on.items[i]);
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
        if (!(own[i] = atom_var_with_literal(&p->scratch, "_", vars[i])))
            pl_exhausted();
    return own;
}
static bool note_waited(void *context, uint32_t index, const CettaDelayGoal *item, uint32_t first,
                        uint32_t last) {
    Waited *w = context;
    PUSH_TEMP(w->all, w->count, w->room,
              ((PlWaited){.value = held(w->p, item),
                          .vars = own_names(w->p, item->vars, item->var_len),
                          .count = item->var_len, .goal = index, .first = first, .last = last,
                          .since = first, .slot = item->goal->ground.ival}));
    return true;
}
/* All that waited in one of the states at MARKS, in the order of the service.
 * A slot that waits for good comes again after these: a state from before it
 * was filled has it, too, as soon as the query returns there. */
size_t pl_waited(Pl *p, const uint32_t *marks, uint32_t states, PlWaited **all) {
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
                              .count = wait->count, .goal = UINT32_MAX, .first = 1,
                              .last = state > 1 ? state - 1 : 1, .since = state, .slot = i,
                              .lasts = true}));
    }
    *all = w.all;
    return w.count;
}
/* As long as someone reads this mark, call_residue_vars/2 looks at whatever
 * began to wait after it. */
bool pl_marks_residue(const PlWaited *w) {
    return named(w->value, "$residue", 1);
}
typedef struct {
    Pl *p;
    const PlWaited *next;
    const uint32_t *slots;
    bool failed;
} Moving;
static bool move_waited(void *context, uint32_t index, CettaDelayGoal *item, uint32_t first,
                        uint32_t last) {
    Moving *m = context;
    const PlWaited *w = m->next++;
    assert(w->goal == index && w->first == first && w->last == last);
    (void)index, (void)first, (void)last;
    if (!w->stays)
        return false;
    for (uint32_t i = 0; i < item->var_len; ++i)
        item->vars[i] = w->vars[i]->var_id;
    item->goal = atom_int(&m->p->scratch, m->slots[w->slot]);
    m->failed |= !item->goal;
    return item->goal;
}
/* The part of ALL that STAYS, with its new variables, for the same states. The
 * result has the number of these slots before each of the old ones. */
const uint32_t *pl_move_waits(Pl *p, Delays *to, const uint32_t *marks, uint32_t states,
                              const PlWaited *all, size_t n, Arena *lasting) {
    const Delays *d = &p->run.delays;
    uint32_t *slots = pl_alloc(&p->scratch, (d->mark.count + 1) * sizeof(*slots));
    for (size_t i = 0; i < n; ++i)
        if (all[i].stays)
            slots[all[i].slot + 1] = 1;
    for (size_t i = 0; i < d->mark.count; ++i)
        slots[i + 1] += slots[i];
    to->mark = (WakeMark){states - 1, slots[d->mark.count]};
    to->capacity = to->mark.count;
    if (!to->capacity)
        return slots;
    to->atoms = malloc(to->capacity * sizeof(*to->atoms));
    to->waits = malloc(to->capacity * sizeof(*to->waits));
    if (!to->atoms || !to->waits)
        pl_exhausted();
    uint32_t lead = 0;
    for (size_t i = 0; i < n; ++i) {
        const PlWaited *w = &all[i];
        if (!w->stays)
            continue;
        uint32_t at = slots[w->slot];
        size_t first = d->waits[w->slot].first;
        if (!i || w->lasts || all[i - 1].goal != w->goal)
            lead = at;
        to->atoms[at] = w->value;
        to->waits[at] = (PlWait){slots[first] < slots[first + 1] ? slots[first] : lead, w->since,
                                 0, NULL};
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
    Moving m = {p, all, slots, false};
    to->service = cetta_delay_service_project(d->service, marks, states, move_waited, &m);
    if (!to->service || m.failed)
        pl_exhausted();
    return slots;
}
size_t pl_delay_bytes(const Delays *d) {
    return d->capacity * (sizeof(*d->atoms) + sizeof(*d->waits)) +
           cetta_delay_service_bytes(d->service);
}
static int by_age(const void *left, const void *right) {
    int64_t a = (*(const CettaDelayGoal *const *)left)->goal->ground.ival;
    int64_t b = (*(const CettaDelayGoal *const *)right)->goal->ground.ival;
    return (a > b) - (a < b);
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
        if (!attribution(values[i] = held(p, items[i]))) {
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
    if (cetta_var_map_position(vars, v->var_id) == SIZE_MAX && !cetta_var_map_add(vars, v->var_id, v))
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
/* What LIST holds waits for the variables that ON has for those of the list,
 * for good if it LASTS. */
static void wait_on(Pl *p, Atom *list, const CettaVarMap *on, bool lasts) {
    Scan *s = p->run.scan;
    while (!cetta_term_is_nil(list = pl_open_term(s, pl_scan_resolve(p, list)), s->constructors)) {
        Atom *t = pl_open_term(s, pl_scan_resolve(p, field(list, 0))), *v, **vars = &v;
        uint32_t n = 1;
        if (attribution(t)) {
            v = pl_scan_resolve(p, field(t, 0));
            Atom *own = waiting_as(on, v);
            if (own != v)
                t = make(p, "$attribute", own, field(t, 1), field(t, 2));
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
        list = field(list, 1);
    }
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
    for (size_t i = 0; i < n; ++i) {
        Attributes on;
        attributes(p, vars[i]->var_id, &on);
        size_t first = SIZE_MAX;
        for (uint32_t j = 0; j < on.count; ++j) {
            size_t at = d->waits[on.items[j]->goal->ground.ival].first;
            first = at < first ? at : first;
        }
        for (uint32_t j = 0; j < on.count; ++j) {
            size_t at = d->waits[on.items[j]->goal->ground.ival].first;
            if (at >= p->run.scan->start.wake.count && !d->waits[at].vars &&
                !returns_between(p, first, at))
                PUSH_TEMP(all, found, room,
                          lasting_wait(p, at, on.items[j]->vars, on.items[j]->var_len));
        }
    }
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
    size_t goal = then->goal->ground.ival;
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
        size_t slot = item->goal->ground.ival;
        found = slot < past->mark.count && pl_first_visit(p, &past->taken, item, NULL);
        if (found)
            *wait = (PlPastWait){.var = v->var_id, .goal = slot, .value = held(p, item),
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
        Atom *t = held(p, items[i]);
        if (!named(t, "dif", 2))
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
            Atom *t = held(p, item);
            if (named(t, "dif", 2)) {
                for (; next < differ && left[next].at == i; ++next)
                    PUSH_TEMP(goals, used, room, left[next].goal);
                continue;
            }
            if (item->var_len > 1 && !pl_first_visit(p, &others, item, NULL))
                continue;
            if (named(t, "$clpfd", 1)) {
                /* The suspended call is private. Replay the public relation
                 * in the same variable context as the other residuals. */
                Atom *relation = pl_scan_resolve(p, field(t, 0));
                if (named(relation, "#=", 2)) {
                    Atom *x = pl_scan_resolve(p, field(relation, 0));
                    Atom *y = pl_scan_resolve(p, field(relation, 1));
                    if (x->kind == ATOM_VAR && y->kind == ATOM_EXPR)
                        relation = make(p, "#=", y, x, NULL);
                }
                PUSH_TEMP(goals, used, room,
                          make(p, ":", pl_symbol_atom(p, "clpfd"), relation, NULL));
            } else if (!attribution(t)) {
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

static Atom *constraint_side(Pl *p, Atom *a, unsigned depth, size_t *occurrences) {
    if (depth > 512) {
        pl_error(p, "resource_error", "term_depth", NULL);
        return NULL;
    }
    a = (Atom *)pl_scan_resolve(p, a);
    if (a->kind == ATOM_VAR) {
        ++*occurrences;
        return a;
    }
    if (pl_is_int64(a) || pl_is_bigint(a))
        return a;
    unsigned n = a->kind == ATOM_EXPR ? a->expr.len - 1 : 0;
    if (!n || n > 2 ||
        !(named(a, "+", n) || named(a, "-", n) || named(a, "*", 2) || named(a, "//", 2) ||
          named(a, "mod", 2) || named(a, "div", 2) || named(a, "min", 2) || named(a, "max", 2))) {
        pl_domain(p, "clpfd_expression", culprit(p, a));
        return NULL;
    }
    Atom *x = constraint_side(p, field(a, 0), depth + 1, occurrences);
    Atom *y = x && n == 2 ? constraint_side(p, field(a, 1), depth + 1, occurrences) : NULL;
    if (!x || (n == 2 && !y))
        return NULL;
    Atom *parts[] = {a->expr.elems[0], x, y};
    Atom *body = atom_expr(&p->run.scan->terms, parts, n + 1);
    if (!body || !(body = atom_petta_prolog_compound(&p->run.scan->terms, body)))
        pl_exhausted();
    return body;
}
static bool constrain(Pl *p, Atom *call, Goal **next) {
    Scan *s = p->run.scan;
    Atom *goal = pl_open_term(s, pl_scan_resolve(p, field(call, 0)));
    if (goal->kind != ATOM_EXPR || goal->expr.len != 3 ||
        pl_apply_term(p, "cyclic_term", 1, CALL, &goal))
        return pl_domain(p, "clpfd_expression", culprit(p, goal));
    size_t occurrences = 0;
    Atom *x = constraint_side(p, field(goal, 0), 0, &occurrences);
    Atom *y = x ? constraint_side(p, field(goal, 1), 0, &occurrences) : NULL;
    if (!y)
        return false;
    Atom *form = atom_expr3(&s->terms, goal->expr.elems[0], x, y);
    PettaClpfdDecision decision;
    if (!form)
        pl_exhausted();
    if (!petta_clpfd_is_relation_goal(form))
        return pl_domain(p, "clpfd_expression", culprit(p, goal));
    bool alias = x->kind == ATOM_VAR && y->kind == ATOM_VAR && named(goal, "#=", 2);
    bool simple = alias || (x->kind == ATOM_VAR && (pl_is_int64(y) || pl_is_bigint(y))) ||
                  (y->kind == ATOM_VAR && (pl_is_int64(x) || pl_is_bigint(x)));
    CettaIntegerLinear reduced = {0};
    if (!petta_clpfd_decide(&s->terms, form, &decision, simple ? NULL : &reduced))
        pl_exhausted();
    /* Cancellation can remove a variable from the equation, but it
     * still ranges over integers. Revisit the source only when needed. */
    if (!simple && occurrences > (decision.kind == PETTA_CLPFD_BINDS ? 1u : reduced.count) &&
        decision.kind != PETTA_CLPFD_FAILS && decision.kind != PETTA_CLPFD_RAISES) {
        Atom *types = make(p, "integer_arguments", goal, NULL, NULL);
        Atom *qualified = make(p, ":", pl_symbol_atom(p, "clpfd"), types, NULL);
        *next = pl_syntax_goal(p, qualified, *next, p->run.depth);
    }
    if (alias || (decision.kind == PETTA_CLPFD_RESIDUAL && (simple || reduced.count))) {
        Atom *project;
        if (simple) {
            project = make(p, "bound", goal, NULL, NULL);
        } else {
            ArenaMark mark = arena_mark(&p->scratch);
            Atom **parts = pl_raw(&p->scratch, reduced.count * sizeof(*parts));
            for (uint32_t i = 0; i < reduced.count; ++i)
                parts[i] = make(p, "*", reduced.terms[i].coefficient,
                                reduced.terms[i].variable, NULL);
            Atom *row = pl_atom_list(p, parts, reduced.count, NULL);
            arena_reset(&p->scratch, mark);
            project = make(p, "linear", goal, reduced.constant, row);
        }
        Atom *qualified = make(p, ":", pl_symbol_atom(p, "clpfd"), project, NULL);
        *next = pl_syntax_goal(p, qualified, *next, p->run.depth);
        return true;
    }
    switch (decision.kind) {
    case PETTA_CLPFD_HOLDS: return true;
    case PETTA_CLPFD_FAILS: return false;
    case PETTA_CLPFD_RAISES: return pl_error(p, "evaluation_error", "int_overflow", NULL);
    case PETTA_CLPFD_BINDS: return meet(p, decision.variable, decision.value);
    case PETTA_CLPFD_RESIDUAL: break;
    }
    PlFrame *vars = pl_variable_frame(s, pl_ordered_image(p, goal));
    suspend_atom(p, call, vars->slots, vars->count, NULL);
    return true;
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
    Atom *t = held(notice->p, item);
    if (!named(t, ":", 2))
        return false;
    Atom *module = pl_scan_resolve(notice->p, field(t, 0));
    return module->kind == ATOM_SYMBOL && atom_symbol_current_id(module) == notice->module;
}

/* The open variables that something has waited for since the mark. */
typedef struct {
    Pl *p;
    int64_t since;
    bool projecting;
    Atom **vars;
    size_t count, room;
} Residue;
static bool note_residue(void *context, const CettaDelayGoal *item) {
    Residue *r = context;
    Pl *p = r->p;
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
static Atom *residue_variables(Pl *p, int64_t since, bool projecting) {
    Residue r = {.p = p, .since = since, .projecting = projecting};
    if (!cetta_delay_visit_live(p->run.delays.service, note_residue, &r))
        pl_exhausted();
    r.count = pl_sort_active(p, r.vars, r.count, sizeof(*r.vars), false, true);
    Atom *list = pl_atom_list(p, r.vars, r.count, NULL);
    pl_drop(r.vars);
    return list;
}

/* Restrict the added roots to this query. An earlier global may have
 * its own attributes. They matter only if the answer reaches them.
 * The ordinary closure walk visits each actual suspension just once. */
Atom *pl_proof_root(Pl *p, Atom *visible) {
    Scan *s = p->run.scan;
    uint32_t first = s->start.wake.count;
    if (!s->observe_residue || first >= p->run.delays.mark.count ||
        !cetta_delay_watching(p->run.delays.service))
        return visible;
    Atom *vars = residue_variables(p, first, true);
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
        if (!cetta_delay_revise(d->service, event(d), v->var_id, mark, NULL))
            pl_exhausted();
        return meet(p, args[1], residue_variables(p, since, false));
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
            deliver(p, &next, next);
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
    else if (!strcmp(name, "$clpfd"))
        ok = constrain(p, call, &next);
    else
        ok = attribute_operation(p, name, call->expr.elems + 1);
done:
    return pl_goal(p, ok ? SUCCEED : FAIL, next, g->handler, g->cut);
}
