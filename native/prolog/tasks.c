#include "activation.h"
#include "petta_runtime.h"

/* SWI calls a retained query an engine. The handle owns a suspension of
 * the ordinary search and a single delivery slot. It does not own another
 * evaluator, predicate database or supply of execution credit. */
static size_t display(const void *item, char *out, size_t cap) {
    const PlResourceRef *r = item;
    return (size_t)snprintf(out, cap, "<%s>(%" PRIu64 ")", r->thread ? "thread" : "engine", r->is.id);
}
static Atom *inspect(const void *item, Arena *a) {
    const PlResourceRef *r = item;
    return atom_symbol(a, r->thread ? "PrologThread" : "PrologEngine");
}
static size_t bytes(const void *item) {
    (void)item;
    return sizeof(PlResourceRef);
}
const CettaStructuralClass pl_task_type = {
    "PrologEngine", pl_opaque_retain, pl_opaque_release, pl_opaque_equal,
    pl_opaque_order, pl_opaque_hash, display, inspect, bytes
};

bool pl_is_task(const Atom *a) {
    return atom_is_structural(a) && cetta_structural_class(a->ground.ptr) == &pl_task_type;
}
static bool task_handle(Pl *p, const PlCall *call) {
    return pl_is_task(pl_value(p, call->args[0]));
}
Atom *pl_task_name(Pl *p, PlTask *t) {
    if (!t)
        return pl_symbol_atom(p, "main");
    return t->alias != SYMBOL_ID_NONE
        ? pl_require_atom(atom_symbol_canonical(t->alias))
        : pl_require_atom(atom_structural(&p->run.scan->terms, t->reference));
}
Atom *pl_thread_self(Pl *p) {
    return pl_task_name(p, p->run.self);
}
static bool self(Pl *p, const PlCall *call) {
    return (call->signature->variant || (p->run.self && !p->run.self->thread)) &&
           meet(p, call->args[0], pl_thread_self(p));
}

static PlTask *lookup(Pl *p, Atom *arg, bool report) {
    Atom *x = pl_value(p, arg);
    if (x->kind == ATOM_SYMBOL && !pl_has(x, "main", 0)) {
        for (PlTask *t = p->tasks; t; t = t->next)
            if (t->alias == atom_symbol_register_id(x))
                return t;
    } else if (pl_is_task(x)) {
        const PlResourceRef *h = x->ground.ptr;
        if (h->is.space == pl_space_identity(p) && h->task)
            return h->task;
    } else {
        if (report)
            pl_atom_type(p, "engine", x);
        return NULL;
    }
    if (report)
        pl_atom_existence(p, "engine", x);
    return NULL;
}
PlTask *pl_task(Pl *p, Atom *arg, bool report) {
    PlTask *t = lookup(p, arg, report);
    if (!t || !t->thread)
        return t;
    if (report)
        pl_atom_type(p, "engine", arg);
    return NULL;
}
static bool exists(Pl *p, const PlCall *call) {
    return pl_task(p, call->args[0], false) != NULL;
}
/* Public thread predicates also accept numbers. The engine interface
 * itself accepts only opaque handles or their declared names. */
static bool main_thread(Atom *x) {
    return pl_has(x, "main", 0) || (pl_is_int64(x) && x->ground.ival == 1);
}
PlTask *pl_thread(Pl *p, Atom *x, bool report) {
    PlTask *t = NULL;
    if (pl_is_int64(x)) {
        for (t = p->tasks; t && t->id != (uint64_t)x->ground.ival; t = t->next)
            ;
    } else if (x->kind == ATOM_SYMBOL || pl_is_task(x)) {
        t = lookup(p, x, false);
    } else {
        if (report)
            pl_atom_type(p, "thread", x);
        return NULL;
    }
    if (t && (t->thread || pl_task_live(t)))
        return t;
    if (report)
        pl_atom_existence(p, "thread", x);
    return NULL;
}

static bool is_thread(Pl *p, const PlCall *call) {
    Atom *id = pl_value(p, call->args[0]);
    return main_thread(id) || pl_thread(p, id, false);
}

/* A spy point names the procedure, including future clauses. A restricted
 * point uses the lifetime of a task, independent of changes of alias. */
typedef struct PlSpyPoint {
    struct PlSpyPoint *next;
    Pred *predicate;
    uint64_t task; /* zero means every thread */
} SpyPoint;

bool pl_spied(const Pl *p, const Pred *pred) {
    uint64_t id = p->run.self ? p->run.self->id : 1;
    for (SpyPoint *s = p->spies; s; s = s->next)
        if (s->predicate == pred && (!s->task || s->task == id))
            return true;
    return false;
}

void pl_drop_spies(Pl *p, Pred *pred, uint64_t id) {
    SpyPoint **at = &p->spies;
    while (*at) {
        SpyPoint *s = *at;
        if ((!pred || pred == s->predicate) && (!id || id == s->task)) {
            *at = s->next;
            if (!--s->predicate->spies)
                pl_enclose(s->predicate);
            free(s);
        } else
            at = &s->next;
    }
}

static bool spy_point(Pl *p, const PlCall *call) {
    if (!call->signature->arity) {
        pl_drop_spies(p, NULL, 0);
        return true;
    }
    Name module = NULL;
    Atom *goal = pl_unqualified(p, call->args[0], "module", &module);
    unsigned arity = 0;
    Name name = goal ? pl_called(p, goal, &arity) : NULL;
    if (!name)
        return goal && pl_atom_type(p, "callable", goal);
    Pred *pred = pl_lookup_procedure(p, module, name, arity);
    Atom *scope = pl_value(p, call->args[1]);
    if (pl_has(scope, "off", 0)) {
        if (pred)
            pl_drop_spies(p, pred, 0);
        return true;
    }
    if (!pred || !pred->defined)
        return pl_atom_existence(p, "procedure", pl_indicator_atom(p, name, arity));
    uint64_t id = 0;
    if (!pl_has(scope, "all", 0)) {
        PlTask *t = main_thread(scope) ? NULL : pl_thread(p, scope, true);
        if (p->error)
            return false;
        id = t ? t->id : 1;
    }
    for (SpyPoint *s = p->spies; s; s = s->next)
        if (s->predicate == pred && s->task == id)
            return true;
    SpyPoint *s = malloc(sizeof(*s));
    if (!s)
        pl_exhausted();
    *s = (SpyPoint){p->spies, pred, id};
    p->spies = s;
    ++pred->spies;
    pl_enclose(pred);
    return true;
}

enum Property { NUMBER, ALIAS, STATUS, DETACHED, DEBUGGABLE, DEBUG_MODE,
                ENGINE, RUNNER, SYSTEM_ID, SIZE, CLASS, PROPERTIES };
static const Name names[PROPERTIES] = {
    "id", "alias", "status", "detached", "debug", "debug_mode",
    "engine", "thread", "system_thread_id", "size", "class"
};

/* The result of a join is immutable. It is inspected afresh by each
 * property query and consumed once by the successful join operation. */
static Atom *report_of(Pl *p, const PlTask *t) {
    if (t->status == PL_PENDING)
        return pl_symbol_atom(p, "running");
    if (t->status != PL_EXCEPTION)
        return pl_symbol_atom(p, t->status == PL_ANSWER ? "true" : "false");
    Atom *ball = t->exception.value.term ? pl_restore_term(p, &t->exception.value)
                                       : pl_capture_term(p, p->memory_error, &p->run.scan->terms);
    if (pl_has(ball, "error", 2) && pl_has(pl_part(p, ball, 0), "system_error", 0) &&
        pl_has(pl_part(p, ball, 1), "uncaught", 1))
        ball = pl_part(p, pl_part(p, ball, 1), 0);
    if (pl_has(ball, "unwind", 1) && pl_has(pl_part(p, ball, 0), "thread_exit", 1))
        return pl_term(p, "exited", pl_part(p, pl_part(p, ball, 0), 0));
    return pl_term(p, "exception", ball);
}

static Atom *property(Pl *p, PlTask *t, enum Property key) {
    if (t && t->thread && t->status != PL_PENDING &&
        (key == DEBUG_MODE || key == SIZE || key == SYSTEM_ID))
        return NULL;
    bool running = !t || t->busy || t->runner;
    switch (key) {
    case NUMBER: return pl_integer_atom(p, t ? (int64_t)t->id : 1);
    case ALIAS: return t && t->alias == SYMBOL_ID_NONE ? NULL : pl_task_name(p, t);
    case STATUS: return t && t->thread ? report_of(p, t)
                                     : pl_symbol_atom(p, running ? "running" : "suspended");
    case DETACHED: return pl_symbol_atom(p, t && (!t->thread || t->detached) ? "true" : "false");
    case ENGINE: return pl_symbol_atom(p, t && !t->thread ? "true" : "false");
    case DEBUGGABLE: return pl_symbol_atom(p, (t ? t->no_debug : p->main_no_debug) ? "false" : "true");
    case DEBUG_MODE: return pl_symbol_atom(p, pl_task_debug(p, t) ? "true" : "false");
    case RUNNER:
        if (!t || t->thread || !running)
            return NULL;
        if (t->runner <= 1)
            return pl_symbol_atom(p, "main");
        for (PlTask *worker = p->tasks; worker; worker = worker->next)
            if (worker->id == t->runner)
                return pl_task_name(p, worker);
        return NULL;
    case SYSTEM_ID: {
        int64_t id = !t ? pl_coordinator_id(p) : t->thread ? t->system_id :
                     running ? pl_system_thread_id() : 0;
        return id ? pl_integer_atom(p, id) : NULL;
    }
    case SIZE: return pl_integer_atom(p, (int64_t)pl_task_bytes(p, t));
    case CLASS: return pl_symbol_atom(p, t ? t->thread_class :
                                        p->main_class ? p->main_class : "console");
    default: return NULL;
    }
}

/* An alias changes the directory entry, never the identity held by an
 * existing caller or by the thread's mailbox. Only the owner can release
 * its name. Make the handle first so a refusal leaves that name intact. */
static bool name_task(Pl *p, PlTask *t, Atom *id, Atom *name) {
    if (cetta_term_is_nil(name, p->lists)) {
        if (!t || t != p->run.self)
            return pl_atom_permission(p, "re-alias", "thread", id);
        if (!t->reference) {
            Atom *handle = pl_opaque_atom(p, &p->run.scan->terms, &pl_task_type,
                                          sizeof(PlResourceRef), t->id);
            t->reference = handle->ground.ptr;
            pl_opaque_retain(t->reference);
            t->reference->task = t;
            t->reference->thread = t->thread;
        }
        t->alias = SYMBOL_ID_NONE;
        return true;
    }
    if (name->kind != ATOM_SYMBOL)
        return pl_atom_type(p, "atom", name);
    if (!t || t->alias != SYMBOL_ID_NONE)
        return pl_atom_permission(p, "re-alias", "thread", id);
    if (pl_queue_name(p, name) || lookup(p, name, false))
        return pl_atom_permission(p, "create", "thread", name);
    t->alias = atom_symbol_register_id(name);
    return true;
}

static bool set_thread(Pl *p, const PlCall *call) {
    Atom *id = pl_value(p, call->args[0]), *property = pl_value(p, call->args[1]);
    PlTask *t = main_thread(id) ? NULL : pl_thread(p, id, true);
    if (p->error)
        return false;
    unsigned arity;
    Name key = pl_called(p, property, &arity);
    if (!key || arity != 1)
        return pl_atom_type(p, "property", property);
    Atom *value = pl_part(p, property, 0);
    if (!strcmp(key, "alias"))
        return name_task(p, t, id, value);
    bool enabled;
    if (!strcmp(key, "debug")) {
        if (!pl_switch(p, value, &enabled))
            return false;
        if (t)
            t->no_debug = !enabled;
        else
            p->main_no_debug = !enabled;
        return true;
    }
    if (strcmp(key, "debug_mode") && strcmp(key, "class"))
        return pl_atom_domain(p, "thread_property", property);
    if (t && t->status != PL_PENDING)
        return pl_atom_existence(p, "thread", id);
    if (!strcmp(key, "debug_mode")) {
        if (!pl_switch(p, value, &enabled))
            return false;
        pl_set_task_debug(p, t, enabled);
    } else {
        if (value->kind != ATOM_SYMBOL)
            return pl_atom_type(p, "atom", value);
        Name *where = t ? &t->thread_class : &p->main_class;
        Name next = pl_symbol_spelling(p, atom_symbol_register_id(value));
        if (strcmp(*where ? *where : "console", next))
            pl_set_task_debug(p, t, false);
        *where = next;
    }
    return true;
}

static bool statistics_of(Pl *p, const PlCall *call) {
    Atom *id = pl_value(p, call->args[0]);
    PlTask *t = main_thread(id) ? NULL : pl_thread(p, id, true);
    if (p->error)
        return false;
    if (t && t->thread && t->status != PL_PENDING)
        return pl_atom_permission(p, "statistics", "thread", id);
    PlCall query = *call;
    ++query.args;
    return pl_task_statistics(p, t, &query);
}

static void task_rows(Pl *p, const PlCall *call, PlAnswers *found, PlTask *t,
                      Atom *name, enum Property key) {
    if (call->signature->arity == 1) {
        if (t && !t->thread)
            pl_answer(p, call, found, name, NULL, NULL);
        return;
    }
    unsigned first = key == PROPERTIES ? 0 : key;
    unsigned end = key == PROPERTIES ? PROPERTIES : first + 1;
    for (unsigned i = first; i < end; ++i) {
        Atom *value = property(p, t, i);
        if (value)
            pl_answer(p, call, found, name, pl_term(p, names[i], value), NULL);
    }
}

static bool current(Pl *p, const PlCall *call) {
    Atom *id = pl_value(p, call->args[0]);
    enum Property key = PROPERTIES;
    if (call->signature->arity == 2) {
        Atom *term = pl_value(p, call->args[1]);
        if (term->kind != ATOM_VAR) {
            if (term->kind != ATOM_SYMBOL && term->kind != ATOM_EXPR)
                return pl_atom_type(p, "thread_property", term);
            for (key = 0; key < PROPERTIES && !pl_has(term, names[key], 1); ++key)
                ;
            if (key == PROPERTIES)
                return pl_atom_domain(p, "thread_property", term);
        }
    }
    PlAnswers rows = {0};
    if (id->kind != ATOM_VAR) {
        PlTask *t = main_thread(id) ? NULL : pl_thread(p, id, true);
        if (p->error)
            return false;
        task_rows(p, call, &rows, t, id, key);
    } else {
        task_rows(p, call, &rows, NULL, pl_task_name(p, NULL), key);
        /* Enumerate the live directory in creation order. */
        size_t n = 0;
        for (PlTask *t = p->tasks; t; t = t->next)
            n += t->thread || pl_task_live(t);
        PlTask **tasks = n ? pl_raw(&p->scratch, n * sizeof(*tasks)) : NULL;
        size_t pos = n;
        for (PlTask *t = p->tasks; t; t = t->next)
            if (t->thread || pl_task_live(t))
                tasks[--pos] = t;
        for (; pos < n; ++pos)
            task_rows(p, call, &rows, tasks[pos], pl_task_name(p, tasks[pos]), key);
    }
    return pl_answers(p, call, &rows);
}

void pl_end_task(Pl *p, PlTask *t) {
    /* Keep the caller visible to clause collection during user cleanup. */
    t->busy = true;
    pl_remove_worker(p, t);
    pl_retire_job(p, &t->job);
    pl_drop_flags(&t->options.local_flags);
    pl_release_ports(&t->options.ports);
    if (t->mailbox) {
        pl_detach_mailbox(p, t->mailbox);
        t->mailbox = NULL;
    }
    pl_release_message(&t->request);
    pl_release_message(&t->delivery);
    pl_drop_posted(p, &t->signals);
    if (p->spies)
        pl_drop_spies(p, NULL, t->id);
    pl_end_replies(t);
    pl_work_notify(&t->waiters);
    t->busy = false;
}
void pl_destroy_task(Pl *p, PlTask *t) {
    pl_end_task(p, t);
    pl_release_message(&t->exception);
    if (t->reference) {
        t->reference->task = NULL;
        pl_opaque_release(t->reference);
    }
    *t->previous = t->next;
    if (t->next)
        t->next->previous = t->previous;
    p->parked -= sizeof(*t);
    free(t);
}
void pl_free_tasks(Pl *p) {
    while (p->tasks)
        pl_destroy_task(p, p->tasks);
}
/* Capture the goal and its template as one graph. Until the first
 * pull, no activation, label inventory or search stack is needed. */
static bool create(Pl *p, const PlCall *call) {
    bool thread = call->signature->variant;
    unsigned result = thread ? 1 : 2;
    Atom *out = pl_value(p, call->args[result]);
    Atom *alias = NULL, *exit = NULL;
    Name thread_class = "user";
    PlTask *from = p->run.self;
    bool detached = false, debug = true;
    size_t limit = SIZE_MAX;
    if (thread && p->threading != PL_THREAD_ENABLED) {
        Atom *goal = pl_value(p, call->args[0]);
        if (!pl_has(goal, ":", 2))
            goal = pl_term(p, ":", pl_module_atom(p, call->module), goal);
        p->context_arity = 3;
        pl_atom_permission(p, "create", "thread", goal);
        return pl_because(p, "threading disabled");
    }
    if (!thread && p->threading == PL_THREAD_DISABLED) {
        /* SWI reports this particular refusal at the engine_create
         * adapter as resource_error(memory). It is catchable without
         * taking the allocator's emergency recovery path. */
        Term *at = binary(p, ":", atom(p, "system"), pl_indicator(p, "$engine_create", 3));
        p->error = binary(p, "error", unary(p, "resource_error", atom(p, "memory")),
                          binary(p, "context", at, variable(p)));
        return false;
    }
    if (thread && pl_is_open(p, call->args[0]))
        return pl_instantiation(p);
    if (call->signature->arity >= result + 2) {
        PlListWalk options = pl_walk_list(call->args[result + 1]);
        Atom *opt;
        Name key;
        for (Atom *x; (x = pl_next_option(p, &options, &opt, &key));) {
            if (!strcmp(key, "alias")) {
                if (x->kind != ATOM_SYMBOL)
                    return pl_atom_type(p, "atom", x);
                alias = x;
            } else if (thread && !strcmp(key, "class")) {
                if (x->kind != ATOM_SYMBOL)
                    return pl_atom_type(p, "atom", x);
                thread_class = pl_symbol_spelling(p, atom_symbol_register_id(x));
            } else if (thread && !strcmp(key, "detached")) {
                if (!pl_switch(p, x, &detached))
                    return false;
            } else if (thread && !strcmp(key, "debug")) {
                if (!pl_switch(p, x, &debug))
                    return false;
            } else if (thread && !strcmp(key, "inherit_from")) {
                from = main_thread(x) ? NULL : pl_thread(p, x, true);
                if (p->error)
                    return false;
            } else if (thread && !strcmp(key, "at_exit")) {
                if (!pl_check_callable(p, x))
                    return false;
                exit = pl_term(p, ":", pl_module_atom(p, call->module), x);
            } else if (!strcmp(key, "stack_limit")) {
                if (!pl_is_int64(x))
                    return pl_atom_type(p, "integer", x);
                if (x->ground.ival < 0)
                    return pl_atom_domain(p, "not_less_than_zero", x);
                limit = x->ground.ival ? (size_t)x->ground.ival : SIZE_MAX;
            }
        }
        if (p->error)
            return false;
    } else if (!thread && out->kind == ATOM_SYMBOL)
        alias = out;
    if (out->kind != ATOM_VAR && (!alias || out->kind != ATOM_SYMBOL || atom_symbol_register_id(out) != atom_symbol_register_id(alias)))
        return pl_uninstantiation(p, pl_fault_culprit(p, out));
    pl_resource_creation(p);
    if (alias && (pl_queue_name(p, alias) || lookup(p, alias, false)))
        return pl_atom_permission(p, "create", thread ? "thread" : "engine", alias);
    if (p->last_task == INT64_MAX)
        pl_exhausted();
    uint64_t id = ++p->last_task;
    Atom *name = alias ? alias : pl_opaque_atom(p, &p->run.scan->terms, &pl_task_type,
                                               sizeof(PlResourceRef), id);
    if (!meet(p, name, out))
        return false;
    Atom *goal = call->args[1], *template = call->args[0];
    if (thread) {
        template = pl_symbol_atom(p, "true");
        /* Moving the call under the lifecycle wrapper must preserve
         * its original module, including an unqualified user goal. */
        Atom *body = pl_term(p, ":", pl_module_atom(p, call->module), call->args[0]);
        Atom *at_exit = exit ? exit : template;
        if (call->signature->arity == 4) {
            /* The owner releases its reservation even if a thread's
             * initialization or one of its exit listeners throws. */
            Atom *release = pl_value(p, call->args[3]);
            if (!pl_check_callable(p, release))
                return false;
            release = pl_term(p, ":", pl_module_atom(p, call->module), release);
            goal = pl_term(p, "$run_thread", body, at_exit, release);
        } else
            goal = pl_term(p, "$run_thread", body, at_exit);
    }
    PlMessage request = pl_message(p, pl_term(p, "-", goal, template));
    PlTask *t = calloc(1, sizeof(*t));
    if (!t) {
        pl_release_message(&request);
        pl_exhausted();
    }
    t->request = request;
    t->thread = thread;
    t->thread_class = thread_class;
    if (!cetta_wall_time(&t->started))
        t->started = p->statistics.started;
    t->rank = SIZE_MAX;
    t->detached = detached;
    t->no_debug = !debug;
    t->options = thread ? pl_inherit_options(p, from) : pl_options(p, true);
    p->parked += sizeof(*t);
    t->id = id;
    if (limit != SIZE_MAX)
        t->options.requested_stack = limit;
    t->alias = alias ? atom_symbol_register_id(alias) : SYMBOL_ID_NONE;
    if (!alias) {
        t->reference = name->ground.ptr;
        pl_opaque_retain(t->reference);
        t->reference->task = t;
        t->reference->thread = thread;
    }
    t->next = p->tasks;
    t->previous = &p->tasks;
    if (t->next)
        t->next->previous = &t->next;
    p->tasks = t;
    if (p->parked > p->stack_limit) {
        pl_destroy_task(p, t);
        return pl_stack_exhausted(p);
    }
    if (thread && !pl_schedule_worker(p, t)) {
        pl_destroy_task(p, t);
        pl_exhausted();
    }
    return true;
}

/* Posted goals belong to the receiving execution. Delivery opens a
 * fresh graph after any atomic callback returns. The oldest request
 * runs first and a failure of its goal does not fail the receiver. */
static void discard_post(Pl *p, PlSignalQueue *q) {
    PlPosted *post = q->first;
    q->first = post->next;
    if (!q->first)
        q->last = NULL;
    pl_release_message(&post->message);
    free(post);
    --p->posted;
}

void pl_drop_posted(Pl *p, PlSignalQueue *q) {
    while (q->first)
        discard_post(p, q);
}

bool pl_pending_post(const Pl *p) {
    const PlTask *t = p->run.self;
    /* A thread enters the extent of its exit hooks before accepting
     * an interrupt. A nested producer has its own continuation. */
    return t ? t->signals.first && (!t->thread || p->run.cleanup)
             : !p->caller && p->main_signals.first;
}

Goal *pl_deliver_post(Pl *p, Goal *g) {
    PlSignalQueue *q = p->run.self ? &p->run.self->signals : &p->main_signals;
    p->run.step_handler = g->handler;
    Atom *goal = pl_restore_term(p, &q->first->message.value);
    Atom *once = pl_term(p, "ignore", goal);
    /* A signal runs with delivery masked. A synchronous request can
     * call back into the sender and can itself be interrupted. */
    if (!q->first->interruptible)
        once = pl_term(p, "sig_atomic", once);
    Goal *first = pl_syntax_goal(p, once, g, p->run.depth);
    discard_post(p, q);
    return p->run.todo = first;
}

static bool signal_thread(Pl *p, const PlCall *call) {
    p->context = "thread_signal";
    p->context_arity = 2;
    Atom *id = pl_value(p, call->args[0]), *goal = pl_value(p, call->args[1]);
    PlTask *t = main_thread(id) ? NULL : pl_thread(p, id, true);
    if (p->error)
        return false;
    if (t && t->status != PL_PENDING)
        return pl_atom_existence(p, "thread", id);
    if (goal->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (goal->kind != ATOM_SYMBOL && !pl_is_compound(p->run.scan, goal))
        return pl_atom_domain(p, "signal", goal);
    if (call->signature->variant && !pl_expect_reply(p, t, call->args[2]))
        return false;
    PlSignalQueue *q = t ? &t->signals : &p->main_signals;
    PlMessage message = pl_message(p, pl_term(p, ":", pl_module_atom(p, call->module), goal));
    PlPosted *post = malloc(sizeof(*post));
    if (!post) {
        pl_release_message(&message);
        pl_exhausted();
    }
    *post = (PlPosted){.message = message, .interruptible = call->signature->variant};
    if (q->last)
        q->last->next = post;
    else
        q->first = post;
    q->last = post;
    ++p->posted;
    pl_alert_worker(p, t);
    return true;
}

static bool join_worker(Pl *p, const PlCall *call) {
    Atom *id = pl_value(p, call->args[0]);
    if (main_thread(id))
        return pl_atom_permission(p, "join", "thread", id);
    PlTask *t = pl_thread(p, id, true);
    if (!t)
        return false;
    if (!t->thread || t == p->run.self || t->detached)
        return pl_atom_permission(p, "join", "thread", id);
    if (t->status == PL_PENDING)
        return pl_work_wait(p, call, &t->waiters, INFINITY);
    Atom *outcome = report_of(p, t);
    pl_destroy_task(p, t);
    if (call->signature->arity == 2)
        return meet(p, call->args[1], outcome);
    if (pl_has(outcome, "true", 0))
        return true;
    return pl_fault(p, binary(p, "thread_error", pl_fault_culprit(p, id),
                              pl_fault_culprit(p, outcome)));
}

static bool detach_worker(Pl *p, const PlCall *call) {
    Atom *id = pl_value(p, call->args[0]);
    if (main_thread(id))
        return pl_atom_permission(p, "detach", "thread", id);
    PlTask *t = pl_thread(p, id, true);
    if (!t)
        return false;
    if (!t->thread)
        return pl_atom_permission(p, "detach", "thread", id);
    t->detached = true;
    if (t->status != PL_PENDING)
        pl_destroy_task(p, t);
    else
        pl_work_notify(&t->waiters);
    return true;
}

static bool fetch(Pl *p, const PlCall *call) {
    PlTask *t = p->run.self;
    if (!t || !t->delivery.storage) {
        Term *error = functor(p, "existence_error", 3);
        error->args[0] = atom(p, "term");
        error->args[1] = atom(p, "delivery");
        error->args[2] = pl_fault_culprit(p, pl_thread_self(p));
        return pl_fault(p, error);
    }
    Atom *v = pl_restore_term(p, &t->delivery.value);
    pl_release_message(&t->delivery);
    return meet(p, call->args[0], v);
}
/* An explicit yield hands control back to arbitrary caller code.
 * An ordinary cleanup protects a paused goal. An atomic operation,
 * a transaction, a mutex or redirected output must finish first. */
static bool can_offer(Pl *p, const Goal *g) {
    if (p->run.closing || pl_atomic_context(p, g))
        return false;
    for (Goal *m = p->run.cleanup; m; m = m->cleanup.outer) {
        Atom *call;
        PlProtected scope = pl_protected_by(m, &call);
        if (scope == PL_TRANSACTION || scope == PL_OUTPUT || scope == PL_MUTEX || scope == PL_ENGINE)
            return false;
    }
    return true;
}
static bool offer(Pl *p, const PlCall *call) {
    PlTask *t = p->run.self;
    if (!t || !t->receiver || !can_offer(p, call->goal)) {
        /* These names are the diagnostic observed by the SWI caller. */
        if (p->error)
            return false;
        Term *at = binary(p, ":", atom(p, "$engines"), pl_indicator(p, "$engine_yield", 2));
        Term *why = binary(p, "context", at, atom(p, "not an engine"));
        pl_permission(p, "execute", "vmi", atom(p, "I_YIELD"));
        p->error->args[1] = why;
        return false;
    }
    t->answer = pl_store_term(p, t->receiver, call->args[0]);
    p->run.offered = true;
    return true;
}
/* Posting, pulling and closing all observe the same exclusion boundary.
 * The combined operation offers the input only when it can also pull. */
enum { SEND = 1, RECEIVE = 2 };
static bool engine_call(Pl *p, const PlCall *call) {
    Atom *name = pl_value(p, call->args[0]);
    PlTask *t = pl_task(p, name, true);
    if (!t)
        return false;
    const PlSignature *op = call->signature;
    Goal *g = call->goal;
    Goal *next = pl_goal(p, QUERY_NEXT, g->next, g->handler, g->cut);
    next->query.name = name;
    next->query.id = t->id;
    next->query.message = op->variant & SEND ? call->args[1] : NULL;
    next->query.reply = op->variant & RECEIVE ? call->args[op->arity - 1] : NULL;
    next->query.active = false;
    p->run.asked = next;
    return true;
}
const PlSignature pl_task_operations[] = {
    {"engine_create", 3, PL_COMMAND, .holds = create, .named = 2},
    {"engine_create", 4, PL_COMMAND, .holds = create, .named = 2},
    {"engine_destroy", 1, PL_PAUSES, .holds = engine_call},
    {"engine_next", 2, PL_PAUSES, .holds = engine_call, .variant = RECEIVE},
    {"engine_post", 2, PL_PAUSES, .holds = engine_call, .variant = SEND},
    {"engine_post", 3, PL_PAUSES, .holds = engine_call, .variant = SEND | RECEIVE},
    {"engine_fetch", 1, PL_COMMAND, .holds = fetch},
    {"engine_yield", 1, PL_PAUSES, .holds = offer},
    {"engine_self", 1, PL_COMMAND, .holds = self},
    {"thread_create", 2, PL_COMMAND, .holds = create, .named = 1, .caller = true, .variant = 1},
    {"thread_create", 3, PL_COMMAND, .holds = create, .named = 1, .caller = true, .variant = 1},
    {"$thread_create", 4, PL_COMMAND, .holds = create, .named = 1, .caller = true, .variant = 1},
    {"thread_join", 1, PL_PAUSES, .holds = join_worker},
    {"thread_join", 2, PL_PAUSES, .holds = join_worker},
    {"thread_signal", 2, PL_COMMAND, .holds = signal_thread, .caller = true, .named = 2},
    {"$thread_interrupt", 3, PL_COMMAND, .holds = signal_thread, .caller = true, .named = 2, .variant = 1},
    {"thread_detach", 1, PL_COMMAND, .holds = detach_worker},
    {"thread_self", 1, PL_COMMAND, .holds = self, .variant = 1},
    {"is_thread", 1, PL_COMMAND, .holds = is_thread},
    {"thread_property", 2, PL_ANSWERS, .holds = current},
    {"set_thread", 2, PL_COMMAND, .holds = set_thread},
    {"$spy_point", 2, PL_COMMAND, .holds = spy_point},
    {"$clear_spies", 0, PL_COMMAND, .holds = spy_point},
    {"thread_statistics", 3, PL_COMMAND, .holds = statistics_of},
    {"current_engine", 1, PL_ANSWERS, .holds = current},
    {"is_engine", 1, PL_COMMAND, .holds = exists},
    {"$task_handle", 1, PL_COMMAND, .holds = task_handle},
    {0}};
