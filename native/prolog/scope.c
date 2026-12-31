#include "streams.h"
#include "symbol_index.h"
#include <assert.h>
#include <pthread.h>
#include <search.h>

typedef struct {
    uint64_t locked, collisions;
} LockCounts;

/* A mutex names an exclusive lease, independent of the OS thread
 * moving the continuation. Its depth includes both explicit and
 * protected acquisitions. A finalizer can release only the lease it
 * acquired, even after an explicit unlock and a later reacquisition. */
typedef struct PlMutex {
    PlOpaque is;
    struct PlMutex *next, **previous;
    struct PlMutex *older, *newer; /* held by the same execution */
    CettaTermDomain *domain;
    SymbolId alias;
    Atom *label; /* non-text alias accepted at SWI declaration only */
    PlWaiters readers;
    PlTask *owner;
    uint64_t scope, lease, depth;
    LockCounts counts;
    Name module;
    bool retiring, monitor;
} Mutex;

typedef struct PlMutexSet {
    Mutex *first;
    CettaSymbolIndex names;
    Mutex **entries;
    size_t count, capacity;
    uint64_t last;
    LockCounts registry, user;
} MutexSet;

/* Named locks also exclude another session in the same term domain.
 * A different session advances on its own host, so only live names
 * need coordination. No suspended heap address enters the registry. */
static pthread_mutex_t registry = PTHREAD_MUTEX_INITIALIZER;
static void *active;
static int lock_order(const void *a, const void *b) {
    const Mutex *x = a, *y = b;
    if (x->domain != y->domain)
        return (uintptr_t)x->domain < (uintptr_t)y->domain ? -1 : 1;
    return (x->alias > y->alias) - (x->alias < y->alias);
}

static size_t lock_display(const void *x, char *out, size_t cap) {
    return (size_t)snprintf(out, cap, "<mutex>(0x%" PRIx64 ")", ((const Mutex *)x)->is.id);
}
static Atom *lock_inspect(const void *x, Arena *a) {
    (void)x;
    return atom_symbol(a, "PrologMutex");
}
static size_t lock_bytes(const void *x) {
    (void)x;
    return sizeof(Mutex);
}
static const CettaStructuralClass mutex_type = {
    "PrologMutex", pl_opaque_retain, pl_opaque_release, pl_opaque_equal,
    pl_opaque_order, pl_opaque_hash, lock_display, lock_inspect, lock_bytes
};
bool pl_is_mutex(const Atom *a) {
    return atom_is_structural(a) && cetta_structural_class(a->ground.ptr) == &mutex_type;
}
static bool mutex_handle(Pl *p, const PlCall *call) {
    return pl_is_mutex(pl_value(p, call->args[0]));
}
static Atom *mutex_id(Pl *p, Mutex *m) {
    if (m->label)
        return m->label;
    return m->alias ? pl_require_atom(atom_symbol_canonical(m->alias))
                    : pl_require_atom(atom_structural(&p->run.scan->terms, m));
}
static Mutex *named(Pl *p, SymbolId id) {
    if (!p->mutexes)
        return NULL;
    size_t i = cetta_symbol_index_find(&p->mutexes->names, id);
    return i == SIZE_MAX ? NULL : p->mutexes->entries[i];
}
static Mutex *register_mutex(Pl *p, SymbolId alias) {
    if (!alias)
        pl_resource_creation(p, PL_MUTEX_BLOB);
    if (!p->mutexes) {
        p->mutexes = calloc(1, sizeof(MutexSet));
        if (!p->mutexes)
            pl_exhausted();
    }
    MutexSet *set = p->mutexes;
    if (set->last == UINT64_MAX)
        pl_exhausted();
    Atom *id = pl_opaque_atom(p, &p->scratch, &mutex_type, sizeof(Mutex), ++set->last);
    Mutex *m = id->ground.ptr;
    if (alias) {
        size_t i = cetta_symbol_index_find(&set->names, alias);
        if (i == SIZE_MAX) {
            if (set->count == set->capacity)
                set->entries = pl_grow(set->entries, &set->capacity, sizeof(Mutex *), false);
            if (!cetta_symbol_index_put(&set->names, alias, set->count))
                pl_exhausted();
            i = set->count++;
        }
        set->entries[i] = m;
    }
    m->domain = p->domain;
    m->alias = alias;
    m->next = set->first;
    m->previous = &set->first;
    if (m->next)
        m->next->previous = &m->next;
    set->first = m;
    pl_opaque_retain(m);
    return m;
}
static void retire(Pl *p, Mutex *m) {
    assert(!m->depth);
    if (m->alias)
        p->mutexes->entries[cetta_symbol_index_find(&p->mutexes->names, m->alias)] = NULL;
    *m->previous = m->next;
    if (m->next)
        m->next->previous = m->previous;
    m->previous = NULL;
    pl_work_notify(&m->readers);
    pl_opaque_release(m);
}

/* The module owns a private anonymous mutex. Both the waiter and
 * updater take it through the ordinary scoped acquisition path. */
Atom *pl_monitor_lock(Pl *p, PlModuleWatch *watch, bool *owned) {
    if (!watch->lock) {
        Mutex *m = register_mutex(p, SYMBOL_ID_NONE);
        watch->lock = pl_require_atom(atom_structural(&p->db, m));
        m->monitor = true;
        m->module = watch->module;
    }
    Mutex *m = watch->lock->ground.ptr;
    *owned = m->depth && m->scope == p->owned.scope;
    return watch->lock;
}
void pl_collect_mutexes(Pl *p) {
    for (Mutex *m = p->mutexes->first, *next; m; m = next) {
        next = m->next;
        if (!m->alias && !m->label && !m->depth &&
            atomic_load_explicit(&m->is.holds, memory_order_acquire) == 1)
            retire(p, m);
        else
            ++p->resource_credit;
    }
}
void pl_free_mutexes(Pl *p) {
    MutexSet *set = p->mutexes;
    if (!set)
        return;
    while (set->first)
        retire(p, set->first);
    cetta_symbol_index_free(&set->names);
    free(set->entries);
    free(set);
    p->mutexes = NULL;
}
static Mutex *mutex(Pl *p, Atom *arg, bool create) {
    Atom *x = pl_value(p, arg);
    if (x->kind == ATOM_SYMBOL) {
        Mutex *m = named(p, atom_symbol_register_id(x));
        if (m)
            return m;
        if (create)
            return register_mutex(p, atom_symbol_register_id(x));
    } else if (pl_is_mutex(x)) {
        Mutex *m = x->ground.ptr;
        if (m->is.space == pl_space_identity(p) && m->previous)
            return m;
    } else {
        pl_atom_type(p, "mutex", x);
        return NULL;
    }
    pl_atom_existence(p, "mutex", x);
    return NULL;
}

/* Resolve identity before any effects of a transaction. If a
 * contended name is recycled, the suspended call retains its target. */
Atom *pl_mutex_call(Pl *p, Atom *call, unsigned index) {
    Mutex *m = mutex(p, call->expr.elems[index], true);
    if (!m)
        return NULL;
    if (!m->alias)
        return call;
    Arena *pool = &p->run.scan->terms;
    Atom *parts[4];
    unsigned n = call->expr.len;
    assert(index < n && n <= 4);
    memcpy(parts, call->expr.elems, n * sizeof(*parts));
    parts[index] = pl_require_atom(atom_structural(pool, m));
    return pl_require_atom(atom_expr(pool, parts, n));
}

static void record_lock(LockCounts *counts, bool waited) {
    if (counts->locked < UINT64_MAX)
        ++counts->locked;
    if (waited && counts->collisions < UINT64_MAX)
        ++counts->collisions;
}

static void enter_registry(Pl *p) {
    bool waited = pthread_mutex_trylock(&registry) != 0;
    if (waited)
        pthread_mutex_lock(&registry);
    record_lock(&p->mutexes->registry, waited);
}

/* A failed try is not a wait. A waiter may be parked more than once
 * before acquiring the lock. Charge one collision on acquisition. */
static bool acquired_lock(Pl *p, Mutex *m, Goal *request) {
    bool waited = request && request->waited_for_lock;
    if (request)
        request->waited_for_lock = false;
    record_lock(m->monitor ? &m->counts : &p->mutexes->user, waited);
    return true;
}

static bool take_lock(Pl *p, Mutex *m, Goal *request) {
    if (m->depth) {
        if (m->scope != p->owned.scope) {
            if (request) {
                request->waited_for_lock = true;
                pl_await_notice(p, &m->readers, INFINITY);
            }
            return false;
        }
        if (m->depth == INT64_MAX)
            pl_exhausted();
        ++m->depth;
        return acquired_lock(p, m, request);
    }
    if (m->lease == UINT64_MAX)
        pl_exhausted();
    if (m->alias) {
        enter_registry(p);
        Mutex **entry = tsearch(m, &active, lock_order);
        bool acquired = entry && *entry == m;
        pthread_mutex_unlock(&registry);
        if (!entry)
            pl_exhausted();
        if (!acquired) {
            if (request)
                request->waited_for_lock = true;
            return false;
        }
    }
    m->older = p->run.locks;
    if (m->older)
        m->older->newer = m;
    m->newer = NULL;
    p->run.locks = m;
    m->owner = p->run.self;
    m->scope = p->owned.scope;
    ++m->lease;
    m->depth = 1;
    return acquired_lock(p, m, request);
}

static void give_lock(Pl *p, Mutex *m) {
    assert(m->depth && m->scope == p->owned.scope);
    if (--m->depth)
        return;
    if (m->alias) {
        enter_registry(p);
        tdelete(m, &active, lock_order);
        pthread_mutex_unlock(&registry);
    }
    if (m->newer)
        m->newer->older = m->older;
    else
        p->run.locks = m->older;
    if (m->older)
        m->older->newer = m->newer;
    m->newer = m->older = NULL;
    m->owner = NULL;
    pl_work_notify(&m->readers);
    if (m->retiring)
        retire(p, m);
}

void pl_unlock_all(Pl *p) {
    while (p->run.locks) {
        p->run.locks->depth = 1;
        give_lock(p, p->run.locks);
    }
}

/* An alias may be a non-text atom at declaration. Such an alias
 * can be enumerated but is not a new lifetime for an old handle. */
static bool can_name(Pl *p, Atom *x) {
    return x->kind == ATOM_SYMBOL || cetta_term_is_nil(x, p->lists) || pl_is_opaque(x);
}
static bool registered(Pl *p, Atom *name) {
    if (name->kind == ATOM_SYMBOL)
        return named(p, atom_symbol_register_id(name)) != NULL;
    if (pl_is_mutex(name)) {
        const Mutex *m = name->ground.ptr;
        if (m->is.space == pl_space_identity(p) && m->previous)
            return true;
    }
    for (Mutex *m = p->mutexes ? p->mutexes->first : NULL; m; m = m->next)
        if (m->label && pl_compare_active(p, name, m->label) == 0)
            return true;
    return false;
}
static bool create_mutex(Pl *p, const PlCall *call) {
    Atom *id = pl_value(p, call->args[0]), *alias = NULL;
    if (call->signature->arity == 2) {
        PlListWalk options = pl_walk_list(call->args[1]);
        Atom *opt;
        Name key;
        for (Atom *x; (x = pl_next_option(p, &options, &opt, &key));)
            if (!strcmp(key, "alias")) {
                if (!can_name(p, x))
                    return pl_atom_type(p, "atom", x);
                alias = x;
            }
        if (p->error)
            return false;
    }
    if (id->kind != ATOM_VAR) {
        if (alias && pl_compare_active(p, alias, id) != 0)
            return pl_uninstantiation(p, pl_fault_culprit(p, id));
        if (!can_name(p, id))
            return pl_atom_type(p, "mutex", id);
        alias = id;
    }
    if (alias && registered(p, alias))
        return pl_atom_permission(p, "create", "mutex", alias);
    Atom *label = alias && alias->kind != ATOM_SYMBOL
                      ? pl_require_atom(atom_deep_copy(&p->db, alias)) : NULL;
    Mutex *m = register_mutex(p, alias && !label ? atom_symbol_register_id(alias) : SYMBOL_ID_NONE);
    m->label = label;
    return meet(p, id, mutex_id(p, m));
}
static bool destroy_mutex(Pl *p, const PlCall *call) {
    Mutex *m = mutex(p, call->args[0], false);
    if (!m)
        return false;
    if (m->monitor)
        return pl_atom_permission(p, "destroy", "mutex", call->args[0]);
    if (m->depth)
        m->retiring = true;
    else
        retire(p, m);
    return true;
}
static bool lock_mutex(Pl *p, const PlCall *call) {
    Mutex *m = mutex(p, call->args[0], true);
    if (!m || call->signature->variant)
        return m && take_lock(p, m, NULL);
    const Goal *g = call->goal;
    Goal *later = pl_goal(p, WAIT_MUTEX, g->next, g->handler, g->cut);
    later->work.remaining = pl_require_atom(atom_structural(&p->run.scan->terms, m));
    later->work.result = NULL;
    p->run.asked = later;
    return true;
}
bool pl_mutex_step(Pl *p, Goal *g, int64_t *budget) {
    Mutex *m = mutex(p, g->work.remaining, false);
    if (!m)
        return false;
    if (!take_lock(p, m, g)) {
        p->run.todo = g;
        if (!p->run.wake_at)
            *budget = 0;
    }
    return true;
}
static bool unlock_mutex(Pl *p, const PlCall *call) {
    if (!call->signature->arity) {
        pl_unlock_all(p);
        return true;
    }
    Mutex *m = mutex(p, call->args[0], false);
    if (!m)
        return false;
    if (!m->depth || m->scope != p->owned.scope)
        return pl_atom_permission(p, "unlock", "mutex", call->args[0]);
    give_lock(p, m);
    return true;
}

static bool mutex_property(Pl *p, const PlCall *call) {
    Atom *what = pl_value(p, call->args[1]);
    bool all = what->kind == ATOM_VAR;
    bool alias = all || pl_has(what, "alias", 1), status = all || pl_has(what, "status", 1);
    if (!alias && !status)
        return what->kind == ATOM_SYMBOL || what->kind == ATOM_EXPR
            ? pl_atom_domain(p, "mutex_property", what) : pl_atom_type(p, "mutex_property", what);
    bool every = pl_is_open(p, call->args[0]);
    Mutex *m = every ? (p->mutexes ? p->mutexes->first : NULL) : mutex(p, call->args[0], false);
    if (p->error)
        return false;
    PlAnswers rows = {0};
    for (; m; m = every ? m->next : NULL) {
        if (m->monitor)
            continue;
        Atom *id = mutex_id(p, m);
        if (alias && (m->alias || m->label))
            pl_answer(p, call, &rows, id, pl_term(p, "alias", id), NULL);
        if (status) {
            Atom *value = m->depth
                ? pl_term(p, "locked", pl_task_name(p, m->owner), pl_integer_atom(p, (int64_t)m->depth))
                : pl_symbol_atom(p, "unlocked");
            pl_answer(p, call, &rows, id, pl_term(p, "status", value), NULL);
        }
    }
    return pl_answers(p, call, &rows);
}

static void counts_line(PlText *text, Name name, LockCounts counts) {
    char values[64];
    size_t width = strlen(name);
    pl_put_text(text, name, width);
    if (width < 56)
        memset(pl_extend_text(text, 56 - width), ' ', 56 - width);
    int n = snprintf(values, sizeof(values), " %8" PRIu64 " %8" PRIu64 "\n",
                     counts.locked, counts.collisions);
    pl_put(text, values, (size_t)n);
}

static bool mutex_statistics(Pl *p, const PlCall *call) {
    (void)call;
    Stream *out = pl_select_stream(p, NULL, false, 0);
    if (!out)
        return false;
    static const char header[] =
        "Name                                                       locked collisions\n"
        "----------------------------------------------------------------------------\n";
    PlText text = {0};
    pl_put(&text, header, sizeof(header) - 1);
    MutexSet *locks = p->mutexes;
    for (Mutex *m = locks ? locks->first : NULL; m; m = m->next)
        if (m->monitor)
            counts_line(&text, m->module, m->counts);
    counts_line(&text, "L_MUTEX", locks ? locks->registry : (LockCounts){0});
    counts_line(&text, "L_UMUTEX", locks ? locks->user : (LockCounts){0});
    return pl_finish_text(p, out, &text, true);
}

const PlSignature pl_mutex_operations[] = {
    {"mutex_statistics", 0, PL_COMMAND, .holds = mutex_statistics},
    {"mutex_create", 1, PL_COMMAND, .holds = create_mutex},
    {"mutex_create", 2, PL_COMMAND, .holds = create_mutex},
    {"mutex_destroy", 1, PL_COMMAND, .holds = destroy_mutex},
    {"mutex_lock", 1, PL_PAUSES, .holds = lock_mutex},
    {"mutex_trylock", 1, PL_COMMAND, .holds = lock_mutex, .variant = 1},
    {"mutex_unlock", 1, PL_COMMAND, .holds = unlock_mutex},
    {"mutex_unlock_all", 0, PL_COMMAND, .holds = unlock_mutex},
    {"mutex_property", 2, PL_ANSWERS, .holds = mutex_property},
    {"$mutex_handle", 1, PL_COMMAND, .holds = mutex_handle},
    {0}};

struct PlScope {
    struct PlScope *next;
    Mutex *lock;
    uint64_t lease;
    uint32_t start, enclosing;
    bool transaction, pull, bulk, flushing;
    struct PlOutput *output;
    Atom *call;
    double alarm, earlier;
};

static Name scope_name(Pl *p, const Goal *marker) {
    return pl_symbol_spelling(p, atom_symbol_current_id(marker->cleanup.scope->call->expr.elems[0]));
}
/* The first argument of the call. */
static Atom *subject(Pl *p, const Goal *marker) {
    return pl_value(p, marker->cleanup.scope->call->expr.elems[1]);
}
/* The usual first-answer scope owns the alarm. This makes its lifetime
 * follow the continuation, even on a different worker after a pause. */
bool pl_time_limit(Pl *p, const PlCall *call) {
    double seconds;
    if (!pl_float_argument(p, call->args[1], "number", &seconds))
        return false;
    if (!(seconds > 0))
        return pl_atom_domain(p, "positive_time", call->args[1]);
    Atom *ball = pl_own_image(p, pl_ordered_image(p, call->args[2]));
    Goal *g = call->goal;
    Goal *start = pl_goal(p, SCOPE_BEGIN, g->next, g->handler, g->cut);
    start->cleanup.call = pl_term(p, "$with_time_limit", call->args[0],
                                  pl_float_atom(p, seconds), ball);
    p->run.asked = start;
    return true;
}
static void arm_alarm(Pl *p, struct PlScope *s) {
    s->earlier = p->run.deadline;
    if (s->alarm > 0 && (!s->earlier || s->alarm < s->earlier))
        p->run.deadline = s->alarm;
}
/* A timeout can be caught inside the timed goal. Remove that one
 * alarm and update just the scopes that inherited its deadline. */
Atom *pl_expired_alarm(Pl *p) {
    struct PlScope *inner = NULL;
    for (Goal *m = p->run.cleanup; m; m = m->cleanup.outer) {
        if (m->op != SCOPE_FAIL || !m->cleanup.scope->alarm)
            continue;
        struct PlScope *s = m->cleanup.scope;
        if (s->alarm == p->run.deadline) {
            p->run.deadline = s->earlier;
            s->alarm = -1;
            while (inner) {
                struct PlScope *nested = inner;
                inner = nested->next;
                nested->next = NULL;
                arm_alarm(p, nested);
            }
            return subject(p, m);
        }
        s->next = inner;
        inner = s;
    }
    abort();
}
static bool acquire(Pl *p, struct PlScope *s, Atom *name, Goal *request) {
    Mutex *m = mutex(p, name, true);
    if (!m || !take_lock(p, m, request))
        return false;
    pl_opaque_retain(m);
    s->lock = m;
    s->lease = m->lease;
    return true;
}

/* The first suspension extends the pull beyond the current turn.
 * Register its release with the ordinary unwind path before parking.
 * Keep the handle and birth, never a pointer into another execution. */
void pl_hold_pull(Pl *p, Goal *g) {
    Goal *marker = pl_goal(p, SCOPE_FAIL, NULL, g->handler, p->run.depth + 1);
    struct PlScope *s = pl_alloc(p->heap, sizeof(*s));
    s->pull = true;
    s->call = g->query.name;
    s->lease = g->query.id;
    marker->cleanup.scope = s;
    marker->cleanup.outer = p->run.cleanup;
    marker->cleanup.returned = 0;
    pl_choice(p, marker);
    p->run.cleanup = marker;
    g->query.active = true;
}

bool pl_enter_scope(Pl *p, Goal *marker, Goal *request) {
    Atom *call = request->cleanup.call;
    struct PlScope *s = pl_alloc(p->heap, sizeof(*s));
    s->call = call;
    marker->cleanup.scope = s;
    Name name = scope_name(p, marker);
    if (!strcmp(name, "with_output_to"))
        return pl_begin_output(p, subject(p, marker), marker, &s->output);
    if (!strcmp(name, "$with_time_limit")) {
        s->call = pl_term(p, name, pl_part(p, call, 2));
        pl_choice(p, marker);
        s->alarm = pl_seconds() + pl_part(p, call, 1)->ground.fval;
        arm_alarm(p, s);
        return true;
    }
    pl_choice(p, marker);
    if (*name != 'w') {
        s->transaction = true;
        s->enclosing = p->journal.start;
        s->start = p->journal.start = (uint32_t)p->journal.count;
        if (!p->journal.depth) {
            pl_pin_sources(p);
            ++p->transactions;
        }
        ++p->journal.depth;
        s->bulk = request->bulk && !p->journal.deferred;
        p->journal.deferred |= request->bulk;
        return true;
    }
    if (acquire(p, s, subject(p, marker), request))
        return true;
    --p->run.depth;
    return false;
}

static bool pending_check(const struct PlScope *s) {
    return s->transaction && !s->lock && s->call->expr.len == 4;
}

/* An addition and its removal cancel at their common savepoint. Within
 * a nested scope the removal of an enclosing addition still counts. */
static bool survives(const PlJournal *j, const PlChange *edit) {
    if (edit->kind == PL_CHANGE_UNDONE || edit->row->died != UINT64_MAX)
        return false;
    if (edit->kind == PL_CHANGE_ADDED)
        return !edit->retired;
    return edit->first < j->start || j->items[edit->first].kind != PL_CHANGE_ADDED;
}

/* Finish reading the journal before running any listener. A listener
 * can itself change a predicate, open a transaction or collect. Only
 * occurrence references and the public channel names cross that call. */
static Atom *events(Pl *p, Name mode) {
    const PlJournal *j = &p->journal;
    Atom *list = NULL;
    for (uint32_t i = j->top; i > j->start;) {
        const PlChange *edit = &j->items[i - 1];
        i = edit->previous;
        if (!edit->watched || !survives(j, edit))
            continue;
        Clause *c = edit->row;
        Name how = edit->kind == PL_CHANGE_ERASED ? "retract" : c->front ? "asserta" : "assertz";
        Atom *channel = pl_term(p, ":", pl_module_atom(p, c->owner->module),
                                pl_indicator_atom(p, c->owner->name, c->owner->arity));
        Atom *ref = pl_reference_atom(p, &p->run.scan->terms, c);
        Atom *item = pl_term(p, "change", channel, pl_symbol_atom(p, how), ref);
        list = pl_atom_list(p, &item, 1, list);
    }
    return list ? pl_term(p, ":", pl_symbol_atom(p, "system_listen"),
                          pl_term(p, "transaction_events", pl_symbol_atom(p, mode), list))
                : NULL;
}

Atom *pl_scope_compensation(Pl *p, const Goal *marker, bool success) {
    const struct PlScope *s = marker->cleanup.scope;
    if (!s->transaction || s->bulk || p->journal.deferred ||
        (success && strcmp(scope_name(p, marker), "snapshot")))
        return NULL;
    return events(p, "rollback");
}

/* Once the goal's alternatives and cleanups are gone, transaction/3
 * acquires its mutex and checks the proposed edits over the latest
 * public revision. A nested check stays within its parent's view. */
bool pl_commit_check(Pl *p, Goal *marker, Atom **check) {
    struct PlScope *s = marker->cleanup.scope;
    *check = NULL;
    if (s->bulk && !s->flushing) {
        *check = events(p, "commit");
        s->flushing = true;
        p->journal.deferred = false;
        return true;
    }
    if (!pending_check(s))
        return true;
    if (!acquire(p, s, pl_value(p, s->call->expr.elems[3]), marker))
        return false;
    if (p->views)
        pl_finish_views(p, p->journal.depth, false);
    if (p->journal.depth == 1)
        pl_refresh_sources(p, true);
    *check = s->call->expr.elems[2];
    return true;
}

/* Report surviving edits in assertion order, limited to the innermost
 * scope. A row asserted and erased at this level has no public effect. */
bool pl_transaction_updates(Pl *p, const PlCall *call) {
    const PlJournal *j = &p->journal;
    if (!j->depth)
        return false;
    Atom *list = pl_atom_list(p, NULL, 0, NULL);
    for (uint32_t i = j->top; i > j->start;) {
        const PlChange *edit = &j->items[i - 1];
        const Clause *c = edit->row;
        i = edit->previous;
        if (!survives(j, edit))
            continue;
        Name name = edit->kind == PL_CHANGE_ERASED ? "erased" : c->front ? "asserta" : "assertz";
        Atom *op = pl_term(p, name, pl_reference_atom(p, &p->run.scan->terms, c));
        list = pl_atom_list(p, &op, 1, list);
    }
    return meet(p, call->args[0], list);
}

/* Hand over the text that a scope has collected, if it collects any. */
bool pl_deliver_output(Pl *p, Goal *marker) {
    struct PlScope *s = marker->cleanup.scope;
    return !s->output || pl_collected(p, s->output, subject(p, marker));
}
void pl_leave_scope(Pl *p, Goal *marker, bool success) {
    struct PlScope *s = marker->cleanup.scope;
    if (s->pull) {
        PlTask *task = pl_task(p, s->call, false);
        if (task && task->id == s->lease)
            pl_release_pull(p, task, success);
        return;
    }
    if (s->alarm) {
        p->run.deadline = s->earlier;
        return;
    }
    if (s->output) {
        pl_end_output(p, s->output);
        return;
    }
    if (s->transaction) {
        if (s->bulk)
            p->journal.deferred = false;
        p->journal.start = s->enclosing;
        pl_end_transaction(p, s->start, success && strcmp(scope_name(p, marker), "snapshot"));
        if (!s->lock)
            return;
    }
    Mutex *m = s->lock;
    if (m->depth && m->lease == s->lease)
        give_lock(p, m);
    pl_opaque_release(m);
}

/* The check and mutex remain inputs until the check begins. After
 * that the executing goal and lock own them, and only the transaction
 * goal can still be inspected through current_transaction/1. */
Atom **pl_move_scope(Goal *marker, Arena *pool, bool *whole) {
    struct PlScope *s = pl_raw(pool, sizeof(*s));
    *s = *marker->cleanup.scope;
    marker->cleanup.scope = s;
    *whole = s->pull || pending_check(s);
    return &s->call;
}
/* CALL is the call that opened a scope. */
PlProtected pl_protected_by(const Goal *marker, Atom **call) {
    if (marker->op != SCOPE_FAIL)
        return PL_CLEANUP;
    const struct PlScope *s = marker->cleanup.scope;
    *call = s->call;
    if (s->pull)
        return PL_ENGINE;
    return s->alarm ? PL_TIMER : s->output ? PL_OUTPUT : s->transaction ? PL_TRANSACTION : PL_MUTEX;
}

/* A flag belongs to an integer, or to the name and the arity of its key. */
typedef struct PlCounter {
    struct PlCounter *next; /* the one before it */
    Tag tag; /* of the key */
    SymbolId name;
    int64_t number;
    Atom value;   /* an atom, a float or an integer of one machine word */
    char *digits; /* of another integer, which then is the value */
} Flag;
bool pl_flag(Pl *p, const PlCall *call) {
    Scan *s = p->run.scan;
    Atom *key = pl_value(p, call->args[0]);
    Flag wanted = {.tag = pl_constructor_category(s, key)};
    if (key->kind == ATOM_EXPR && pl_is_compound(s, key)) {
        wanted.name = atom_symbol_current_id(key->expr.elems[0]);
        wanted.number = key->expr.len - 1;
    } else if (key->kind == ATOM_SYMBOL)
        wanted.name = atom_symbol_current_id(key);
    else if (wanted.tag == INTEGER)
        wanted.number = key->ground.ival;
    else if (wanted.tag != PL_NIL)
        return pl_atom_type(p, "key", key);
    Flag *entry = p->flags;
    while (entry && (entry->tag != wanted.tag || entry->name != wanted.name || entry->number != wanted.number))
        entry = entry->next;
    /* What the query has of the value remains when the flag changes. */
    Atom *old = !entry                            ? pl_integer_atom(p, 0)
                : entry->digits                    ? atom_bigint(&s->terms, entry->digits)
                : entry->value.kind == ATOM_SYMBOL ? atom_symbol_canonical(atom_symbol_current_id(&entry->value))
                : pl_is_int64(&entry->value)       ? pl_integer_atom(p, entry->value.ground.ival)
                                                   : atom_float(&s->terms, entry->value.ground.fval);
    if (!old)
        pl_exhausted();
    if (!meet(p, call->args[1], old))
        return false;
    Atom *value = pl_value(p, call->args[2]);
    char *digits = NULL;
    if (value->kind != ATOM_SYMBOL) {
        value = pl_evaluated(p, value);
        if (!value)
            return false;
        if (value->ground.gkind == GV_RATIONAL)
            return pl_atom_type(p, "flag_value", value);
        if (pl_is_bigint(value)) {
            Name text = pl_exact_text(p, value, &p->scratch);
            size_t n = strlen(text) + 1;
            if (!(digits = malloc(n)))
                pl_exhausted();
            memcpy(digits, text, n);
        }
    }
    if (!entry) {
        entry = pl_alloc(&p->db, sizeof(*entry));
        *entry = wanted;
        entry->next = p->flags;
        p->flags = entry;
    }
    free(entry->digits);
    entry->digits = digits;
    if (!digits)
        entry->value = *value;
    return true;
}
void pl_free_counters(Pl *p) {
    for (Flag *f = p->flags; f; f = f->next)
        free(f->digits);
}
/* '$current_flag'(-Key): each key once, with variables as its arguments. */
bool pl_flag_keys(Pl *p, const PlCall *call) {
    PlAnswers found = {0};
    PlMade made = {0};
    for (const Flag *f = p->flags; f; f = f->next) {
        Atom *key;
        if (f->tag == INTEGER)
            key = pl_integer_atom(p, f->number);
        else if (f->tag == PL_NIL)
            key = pl_atom_list(p, NULL, 0, NULL);
        else {
            key = pl_general(p, pl_symbol_spelling(p, f->name), (unsigned)f->number, &made);
            if (f->tag == PL_NULLARY && !f->number)
                key = pl_nullary_atom(&p->run.scan->terms, key);
        }
        pl_answer(p, call, &found, key, NULL, NULL);
    }
    return pl_answers(p, call, &found);
}
