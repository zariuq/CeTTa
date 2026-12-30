#include "internal.h"
#include "continuation.h"
#include "atoms.h"
#include "activation.h"
#include "producer_schedule.h"
#include "parallel_executor.h"
#include <pthread.h>
#include <poll.h>
#include <fcntl.h>
#include "eval.h"
#include "gc_budget.h"
#include <assert.h>
#include <unistd.h>

/* The clause database, streams and flags always belong to the session.
 * The current query exclusively reserves its arenas and captured clause
 * generations, including while its control is held by a scheduler. */
typedef struct PlSuspension {
    Pl *owner;
    PlControl run;
} Suspension;

static CettaContinuationStatus capture(void *machine, void **out) {
    Pl *p = machine;
    if (p->suspended)
        return CETTA_CONTINUATION_DEFERRED;
    if (!p->active || p->halt || p->error || p->run.finished)
        return CETTA_CONTINUATION_INVALIDATED;
    Suspension *saved = malloc(sizeof(*saved));
    if (!saved)
        return CETTA_CONTINUATION_CAPACITY;
    *saved = (Suspension){p, p->run};
    p->run = (PlControl){0};
    p->suspended = saved;
    *out = saved;
    return CETTA_CONTINUATION_READY;
}

/* Return ownership before ordinary close, including when a session
 * closes before the queued handle is dropped. A stale handle has no
 * back pointer and can never acquire a newly opened query. */
void pl_recall(Pl *p) {
    Suspension *saved = p->suspended;
    if (!saved)
        return;
    p->run = saved->run;
    p->suspended = NULL;
    *saved = (Suspension){0};
}

static CettaContinuationStatus restore(void *machine, void **payload) {
    Pl *p = machine;
    Suspension *saved = *payload;
    if (saved->owner != p || p->suspended != saved)
        return CETTA_CONTINUATION_INVALIDATED;
    pl_recall(p);
    free(saved);
    *payload = NULL;
    return CETTA_CONTINUATION_READY;
}
static void discard(void *payload) {
    Suspension *saved = payload;
    if (saved->owner)
        cetta_prolog_close(saved->owner);
    free(saved);
}

static size_t work_bytes(const Pl *);
static size_t control_bytes(const PlControl *q, size_t labels, const Arena *heap,
                            const Arena *saved, const Globals *globals) {
    size_t bytes = labels * sizeof(uint64_t) + q->capacity * sizeof(Choice) +
        q->trail_cap * sizeof(Term *) + q->vars.cap * sizeof(Variable) +
        q->condition_room * sizeof(PlCondition) +
        q->delays.capacity * (sizeof(Atom *) + sizeof(PlWait)) +
        pl_scan_bytes(q->scan) + pl_collected_bytes(q->collecting) + pl_undo_bytes(q) +
        arena_accounted_live_bytes(heap) + arena_accounted_live_bytes(saved);
    if (globals)
        bytes += globals->room * sizeof(PlAssignment) + pl_scan_bytes(globals->scan) +
                 globals->delays.capacity * (sizeof(Atom *) + sizeof(PlWait));
    return bytes;
}
static bool storage(const void *payload, CettaContinuationStorage *out) {
    const Suspension *saved = payload;
    Pl *p = saved->owner;
    *out = (CettaContinuationStorage){.exclusive_bytes = sizeof(*saved)};
    if (!p)
        return true;
    out->exclusive_bytes += control_bytes(&saved->run, p->labels.capacity,
                                         p->heap, p->saved, p->globals) +
                            p->journal.capacity * sizeof(PlChange) +
                            cetta_u64_index_bytes(&p->journal.touched) + work_bytes(p);
    if (p->tables) {
        out->shared_identity = p->tables;
        out->shared_bytes = pl_tables_bytes(p->tables);
    }
    return true;
}

CettaContinuationMachine cetta_prolog_machine(Pl *p) {
    static const CettaContinuationProvider provider = {
        .representation_name = "prolog-ordered",
        .ownership = {.capture = capture,
                      .restore = restore,
                      .destroy = discard,
                      .storage = storage},
    };
    return (CettaContinuationMachine){.machine = p, .provider = &provider};
}

/* Generated tests and explicitly supplied alternatives take turns on
 * the thread advancing the session. The branch that is running borrows
 * its caller's grant. A retry or a suspension cannot multiply it. */
enum { WORK_QUANTUM = 1024 };

/* This list defines the change of execution context in one place.
 * The term domain, program, clause generations and open streams stay
 * with the session. Current stream selections belong to the execution. A load awaiting a directive belongs to the branch that
 * opened the text. Closing a nested query must not pop that load. */
#define PL_JOB_STATE(X)                                                                           \
    X(run) X(heap) X(saved) X(local) X(heads) X(active) X(error) X(labels) X(borrowed_epoch)         \
    X(owned) X(journal) X(load_mark) X(collect_after) X(context) X(context_arity) X(collections) X(globals) \
    X(table_run) X(stacks)                                                                        \
    X(loading) X(load_status) X(load_ended) X(opening) X(reload) X(waiting) X(last_waiting)         \
    X(source_directory) X(source_origin) X(source_unit) X(source_line)

typedef struct PlJob {
    struct PlJob *caller, *root;
    ArenaMark scratch;
#define FIELD(field) __typeof__(((Pl *)0)->field) field;
    PL_JOB_STATE(FIELD)
#undef FIELD
    PlOptions options;
    Arena storage[3];
    size_t charge;
    size_t ceiling, outside; /* caller's grant and the part already in use at entry */
    size_t retained; /* live stack at the last handoff collection */
    struct PlWork *group;
    CettaProducerSchedule *service;
    size_t rank;
    PlWaiters *subscription;
    struct PlIOWait *io_wait;
    struct PlJob *next, **previous;
    bool occupied, independent_stack;
} Job;

/* In SWI, engine_create takes the main thread's flag environment,
 * even inside an engine. The requesting context still supplies the
 * stack request and the module of the call. A worker inherits its
 * creator's flags instead. */
PlOptions pl_options(const Pl *p, bool from_main) {
#define GET(field) .field = p->field,
    PlOptions options = {PL_QUERY_OPTIONS(GET) .ports = pl_capture_ports(p, from_main)};
#undef GET
    if (from_main && p->caller) {
        const PlOptions *main = &p->caller->root->options;
#define INHERIT(field) options.field = main->field;
        PL_FLAG_OPTIONS(INHERIT)
#undef INHERIT
    }
    pl_retain_flags(options.local_flags);
    return options;
}

static size_t exchange(Pl *p, Job *job, bool retain) {
    /* A suspended branch remains charged until resumed or released.
     * Move the charge with the continuation, just like its choice stack.
     * This touches only the branches that change hands. */
    assert(job->charge <= p->parked);
    size_t total = retain ? pl_stack_bytes(p) : p->parked;
    size_t leaving = total - p->parked;
    p->parked = total - job->charge;
    job->charge = leaving;
#define MOVE(field) { __typeof__(p->field) t = p->field; p->field = job->field; job->field = t; }
    PL_JOB_STATE(MOVE)
#undef MOVE
#define SWAP(field) { __typeof__(p->field) t = p->field; p->field = job->options.field; job->options.field = t; }
    PL_QUERY_OPTIONS(SWAP)
#undef SWAP
    pl_exchange_ports(p, &job->options.ports, retain);
    return total;
}
#undef PL_JOB_STATE

/* A nested request can only spend the remaining grant. A thread
 * owns its stack even when it borrows a scheduler turn. The prefix
 * outside that stack includes the caller and is already accounted for. */
void pl_set_stack_limit(Pl *p, size_t limit) {
    p->requested_stack = limit;
    if (p->stacks.active)
        limit = pl_stack_grant(p, limit);
    /* Even a tiny request needs the fixed entry and unwind workspace.
     * The caller's actual remaining grant still bounds that workspace. */
    if (p->run.self && p->run.self->thread && limit < (1u << 14))
        limit = 1u << 14;
    if (p->caller) {
        size_t local = cetta_gc_budget_add(p->caller->outside, limit);
        limit = p->caller->independent_stack || local < p->caller->ceiling
                    ? local : p->caller->ceiling;
    }
    p->stack_limit = limit;
}

const PlTask *pl_running_thread(const Pl *p) {
    const PlTask *self = p->run.self;
    for (const Job *frame = p->caller; self && !self->thread && frame; frame = frame->caller)
        self = frame->run.self;
    return self && self->thread ? self : NULL;
}

/* Borrow only the suffix above the caller's temporary allocations.
 * Opening a query, cancelling one and running its next turn can all
 * close an inner cursor. None may close the surrounding arena. */
static void enter_job(Pl *p, Job *job) {
    job->scratch = arena_mark(&p->scratch);
    job->caller = p->caller;
    job->root = p->caller ? p->caller->root : job;
    p->caller = job;
    job->ceiling = p->stack_limit;
    exchange(p, job, true);
    p->run.enclosed = !(p->run.self && p->run.self->thread) && pl_signals_wait(&job->run);
    if (p->profiler)
        pl_profile_switch(p);
    job->outside = p->parked;
    pl_set_stack_limit(p, p->requested_stack);
}

static size_t leave_job(Pl *p, Job *job, bool retain) {
    assert(p->caller == job);
    size_t held = exchange(p, job, retain);
    /* A suspended thread's terms remain owned by that thread. Its
     * control descriptor stays in the session, while a nested
     * producer's held terms still count against its parent. */
    if (job->independent_stack) {
        assert(job->charge <= p->parked);
        p->parked -= job->charge;
        job->charge = 0;
    }
    p->stack_limit = job->ceiling;
    p->caller = job->caller;
    job->root = job->caller = NULL;
    if (p->profiler)
        pl_profile_switch(p);
    arena_reset(&p->scratch, job->scratch);
    return held;
}

typedef struct PlWork {
    CettaProducerSchedule schedule;
    Arena message;
    /* A group belongs to one choice in one branch. The session can
     * still see the views held by every branch, including siblings. */
    struct PlWork *outer, *next, **previous;
    Job *parent; /* enclosing producer in the same query */
    PlTask *owner; /* another query may borrow this one for a single answer */
    size_t depth;
    size_t slots, running, tests, remaining;
    Job *jobs[];
} Work;

static size_t group_size(size_t slots) {
    return sizeof(Work) + slots * sizeof(Job *);
}

static size_t job_bytes(const Job *j) {
    return j ? sizeof(*j) + arena_accounted_live_bytes(j->local) + pl_table_run_bytes(&j->table_run) +
                   j->journal.capacity * sizeof(PlChange) +
                   cetta_u64_index_bytes(&j->journal.touched) +
                   control_bytes(&j->run, j->labels.capacity, j->heap, j->saved, j->globals)
             : 0;
}
/* On a nested call the slots hold their saved callers. Find the
 * suspended control that actually belongs to the requested identity. */
static Job *task_state(const Pl *p, const PlTask *task) {
    if (task == p->run.self)
        return NULL;
    for (Job *frame = p->caller; frame; frame = frame->caller)
        if (frame->run.self == task)
            return frame;
    return task ? task->job : NULL;
}
PlOptions pl_inherit_options(const Pl *p, const PlTask *owner) {
    if (owner == p->run.self)
        return pl_options(p, false);
    const Job *job = task_state(p, owner);
    if (!job && (!owner || owner->status != PL_PENDING))
        return pl_options(p, true);
    PlOptions options = job ? job->options : owner->options;
    pl_retain_ports(&options.ports);
    pl_retain_flags(options.local_flags);
    return options;
}
bool pl_task_debug(const Pl *p, const PlTask *t) {
    const Job *job = task_state(p, t);
    return job ? job->options.debug : t && !t->job ? t->options.debug : p->debug;
}

void pl_set_task_debug(Pl *p, PlTask *t, bool on) {
    Job *job = task_state(p, t);
    if (job) {
        pl_debug_mode(&job->options.debug, &job->options.trace, on);
        if (!on)
            job->run.tracing = false;
    } else if (t && !t->job) {
        pl_debug_mode(&t->options.debug, &t->options.trace, on);
    } else {
        pl_debug_mode(&p->debug, &p->trace, on);
        if (!on)
            p->run.tracing = false;
    }
}

/* Inspect the saved control without waking or switching to the worker. */
PlRunStorage pl_task_storage(const Pl *p, const PlTask *t) {
    if (t == p->run.self)
        return (PlRunStorage){&p->run, p->heap, p->globals, p->requested_stack};
    const Job *job = task_state(p, t);
    return job ? (PlRunStorage){&job->run, job->heap, job->globals, job->options.requested_stack}
               : (PlRunStorage){.limit = t ? t->options.requested_stack : p->requested_stack};
}

size_t pl_task_bytes(const Pl *p, const PlTask *t) {
    size_t bytes = t ? pl_task_size(t->thread) : sizeof(*p);
    if (t) {
        if (t->request.storage)
            bytes += arena_accounted_live_bytes(&t->request.storage->arena);
        if (t->delivery.storage)
            bytes += arena_accounted_live_bytes(&t->delivery.storage->arena);
    }
    const Job *job = task_state(p, t);
    if (job)
        bytes += job_bytes(job);
    else if (!t || t->job)
        bytes += control_bytes(&p->run, p->labels.capacity, p->heap, p->saved, p->globals) +
                 pl_table_run_bytes(&p->table_run);
    if (!t)
        bytes += pl_tables_bytes(p->tables);
    return bytes;
}

static size_t work_bytes(const Pl *p) {
    size_t total = 0;
    for (const Work *w = p->groups; w; w = w->next) {
        total += group_size(w->slots) + cetta_producer_schedule_bytes(&w->schedule) +
                 arena_accounted_live_bytes(&w->message);
        for (size_t i = 0; i < w->slots; ++i)
            total += job_bytes(w->jobs[i]);
    }
    for (const PlTask *t = p->tasks; t; t = t->next)
        total += pl_task_size(t->thread) + job_bytes(t->job);
    return total;
}

/* These arenas are private while a query is parked. Holds in stores
 * shared with the program or with another continuation stay external. */
void pl_job_owners(const Job *job, ArenaOwnerVisit visit, void *context) {
    pl_flag_owners(job->options.local_flags, visit, context);
    arena_visit_retained_owners(job->heap, visit, context);
    arena_visit_retained_owners(job->saved, visit, context);
    arena_visit_retained_owners(job->local, visit, context);
    if (job->run.scan)
        arena_visit_retained_owners(&job->run.scan->terms, visit, context);
}
bool pl_job_cleanup(const Job *job) {
    if (!job)
        return false;
    const PlControl *r = &job->run;
    return job->loading || r->cleanup || r->finishing || r->undo_pending || r->work ||
           (r->todo && (r->todo->op == ARM_CLEANUP || r->todo->op == UNDO_NEXT));
}

static uint64_t later(uint64_t x, uint64_t y) {
    return x > y ? x : y;
}
static uint64_t held_epoch(const Job *job) {
    return job->globals ? later(job->borrowed_epoch, job->globals->epoch) : job->borrowed_epoch;
}
uint64_t pl_work_epoch(const Pl *p, uint64_t epoch) {
    if (p->views)
        epoch = later(epoch, pl_view_epoch(p));
    if (p->globals)
        epoch = later(epoch, p->globals->epoch);
    for (Job *caller = p->caller; caller; caller = caller->caller)
        epoch = later(epoch, held_epoch(caller));
    for (Work *w = p->groups; w; w = w->next)
        for (size_t i = 0; i < w->slots; ++i)
            if (w->jobs[i])
                epoch = later(epoch, held_epoch(w->jobs[i]));
    for (PlTask *t = p->tasks; t; t = t->next)
        if (t->job)
            epoch = later(epoch, held_epoch(t->job));
    return epoch;
}

/* The caller and each runnable rank can wait on one set of descriptors.
 * The registration owns numbers only. The continuation keeps the actual
 * stream handles and checks them again after every wake. */
typedef struct PlIOWait {
    struct PlIOWait *next, **previous;
    Job *job;
    Pl *p;
    size_t count;
    struct pollfd fds[];
} IOWait;

static void unwatch(IOWait *w) {
    *w->previous = w->next;
    if (w->next)
        w->next->previous = w->previous;
    if (w->job)
        w->job->io_wait = NULL;
    else
        w->p->main_io = NULL;
    w->p->parked -= sizeof(*w) + w->count * sizeof(*w->fds);
    free(w);
}

void pl_drop_io_wait(Pl *p) {
    if (p->main_io)
        unwatch(p->main_io);
}

void pl_defer_io(Pl *p) {
    IOWait *w = p->run.worker ? p->run.worker->io_wait : p->main_io;
    if (w) {
        unwatch(w);
        p->run.wake_at = 0;
    }
}

static void unsubscribe(Job *job) {
    if (job->io_wait)
        unwatch(job->io_wait);
    if (!job->subscription)
        return;
    *job->previous = job->next;
    if (job->next)
        job->next->previous = job->previous;
    --job->subscription->count;
    job->subscription = NULL;
    job->next = NULL;
    job->previous = NULL;
}

static void subscribe(Job *job, PlWaiters *source) {
    assert(!job->subscription);
    job->subscription = source;
    job->next = source->head;
    job->previous = &source->head;
    if (source->head)
        source->head->previous = &job->next;
    source->head = job;
    ++source->count;
}

/* A group with no other ready work may have lent its wait to its
 * own caller. Only already parked ranks need a wake. */
static void notify(Job *job, double now) {
    while (job) {
        if (job->service) {
            cetta_producer_schedule_notify(job->service, job->rank, now);
            return;
        }
        Work *group = job->group;
        if (!group) {
            /* The engine waits on the resource. Its caller waits on
             * the engine, which may also receive a direct signal. */
            assert(job->run.self && !job->run.self->thread);
            pl_work_notify(&job->run.self->waiters);
            return;
        }
        cetta_producer_schedule_notify(&group->schedule, job->rank, now);
        if (group->owner) {
            pl_work_notify(&group->owner->waiters);
            job = group->owner->thread ? group->owner->job : NULL;
        } else
            job = group->parent;
    }
}

void pl_work_notify(PlWaiters *source) {
    if (!source->head)
        return;
    double now = pl_seconds();
    while (source->head) {
        Job *job = source->head;
        unsubscribe(job);
        notify(job, now);
    }
}

/* Closing a stream invalidates the registration before the system
 * can reuse its descriptor. No readiness result authorizes a read. */
static void wake_io(IOWait *w) {
    Pl *p = w->p;
    Job *job = w->job;
    unwatch(w);
    if (job)
        notify(job, pl_seconds());
    else if (p->caller)
        p->caller->root->run.wake_at = 0;
    else
        p->run.wake_at = 0;
}

void pl_io_closed(Pl *p, int fd) {
    for (IOWait *w = p->io_waits, *next; w; w = next) {
        next = w->next;
        for (size_t i = 0; i < w->count; ++i)
            if (w->fds[i].fd == fd) {
                wake_io(w);
                break;
            }
    }
}

/* Wait once for all outstanding descriptors and the earliest timer. While
 * other producers are runnable a zero timeout just samples readiness. */
static int idle(Pl *p, double seconds) {
    if (!p->io_waits)
        return seconds > 0 ? pl_wait(p, NULL, 0, seconds) : 0;
    ArenaMark mark = arena_mark(&p->scratch);
    size_t n = 0;
    for (IOWait *w = p->io_waits; w; w = w->next)
        n += w->count;
    struct pollfd *set = pl_alloc(&p->scratch, n * sizeof(*set));
    n = 0;
    for (IOWait *w = p->io_waits; w; w = w->next) {
        memcpy(set + n, w->fds, w->count * sizeof(*set));
        n += w->count;
    }
    int result = pl_wait(p, set, n, seconds);
    if (result > 0) {
        n = 0;
        for (IOWait *w = p->io_waits, *next; w; w = next) {
            next = w->next;
            bool ready = false;
            for (size_t i = 0; i < w->count; ++i)
                ready |= set[n++].revents != 0;
            if (ready)
                wake_io(w);
        }
    }
    arena_reset(&p->scratch, mark);
    return result;
}

void pl_retire_job(Pl *p, Job **slot) {
    Job *job = *slot;
    if (!job)
        return;
    unsubscribe(job);
    if (job->heap) {
        enter_job(p, job);
        pl_free_execution(p);
        arena_free(p->local);
        leave_job(p, job, false);
    }
    p->parked -= sizeof(*job);
    free(job);
    *slot = NULL;
}

static void end_work(Pl *p, Work *w) {
    p->run.work = w->outer;
    /* Unwind the active producer first, releasing its resources
     * before cancellation runs the other cleanups. */
    if (w->running < w->slots)
        pl_retire_job(p, &w->jobs[w->running]);
    for (size_t i = 0; i < w->slots; ++i)
        pl_retire_job(p, &w->jobs[i]);
    cetta_producer_schedule_free(&w->schedule);
    arena_free(&w->message);
    *w->previous = w->next;
    if (w->next)
        w->next->previous = w->previous;
    p->parked -= group_size(w->slots);
    free(w);
}

void pl_work_prune(Pl *p, size_t depth) {
    while (p->run.work && p->run.work->depth > depth)
        end_work(p, p->run.work);
}

static void wake(Work *w, size_t i) {
    if (!cetta_producer_schedule_wake(&w->schedule, i))
        pl_exhausted();
}

static bool reserve_job(Pl *p, Job *job) {
    if (!job->heap) {
        if (p->last_scope == UINT64_MAX)
            return false;
        job->owned.scope = ++p->last_scope;
        for (size_t n = 0; n < 3; ++n) {
            if (!arena_try_init_detached(&job->storage[n])) {
                while (n)
                    arena_free(&job->storage[--n]);
                return false;
            }
        }
        job->heap = &job->storage[0];
        job->saved = &job->storage[1];
        job->local = &job->storage[2];
        job->options = pl_options(p, false);
    }
    return true;
}

/* A callback can enter another query on the same program. It owns
 * its choices and variable inventory, while the caller continues to
 * pin its program view. Nested work shares the enclosing grant. */
bool pl_nested_query(Pl *p, bool (*run)(void *), void *context) {
    Job frame = {0};
    if (!reserve_job(p, &frame))
        return false;
    enter_job(p, &frame);
    bool ok = run(context);
    pl_free_execution(p);
    arena_free(p->local);
    leave_job(p, &frame, false);
    return ok;
}

ArenaMark pl_scratch_floor(const Pl *p) {
    return p->caller ? p->caller->scratch : (ArenaMark){0};
}

static Job *new_job(Pl *p, Job **slot) {
    Job *job = calloc(1, sizeof(*job));
    if (!job)
        pl_exhausted();
    p->parked += sizeof(*job);
    *slot = job;
    if (!reserve_job(p, job))
        pl_exhausted();
    return job;
}

static bool restore_waits(Pl *p) {
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_leave(&guard);
        return false;
    }
    Scan *s = p->run.scan;
    Atom *list;
    s->projection = pl_without_waiting(p, s->projection, &list);
    pl_wait_again(p, list, false);
    pl_leave(&guard);
    return true;
}

/* The callable and its projection cross together. A single graph
 * transfer preserves aliases inside each query and separates queries. */
static void open_job(Pl *p, Job *job, Arena *a, Atom *packet, bool waiting) {
    job->retained = 0;
    if (waiting) {
        Atom *pair = pl_require_atom(term_graph_open_compound(a, packet->expr.elems[1], p->lists));
        Atom *dash = pl_symbol_atom(p, "-");
        Atom *result = pl_require_atom(atom_expr3(a, dash, pair->expr.elems[2], packet->expr.elems[2]));
        packet = pl_require_atom(atom_expr3(a, dash, pair->expr.elems[1], result));
    }
    Atom *goal, *out, *invoke = pl_symbol_atom(p, "call");
    if (packet->kind == ATOM_EXPR && packet->expr.len == 3 &&
        atom_is_symbol(packet->expr.elems[0], "-")) {
        goal = atom_expr2(a, invoke, packet->expr.elems[1]);
        out = packet->expr.elems[2];
    } else {
        /* A rational packet can be one sealed graph, including the
         * outer pair. Decompose it with ordinary graph unification. */
        Atom *v = pl_require_atom(atom_var_with_id(a, "_", fresh_var_id()));
        out = pl_require_atom(atom_var_with_id(a, "_", fresh_var_id()));
        Atom *pair = pl_require_atom(atom_expr3(a, pl_symbol_atom(p, "-"), v, out));
        Atom *open = pl_require_atom(atom_expr3(a, pl_symbol_atom(p, "="), pair, packet));
        Atom *run = pl_require_atom(atom_expr2(a, invoke, v));
        goal = atom_expr3(a, pl_symbol_atom(p, ","), open, run);
    }
    if (!goal || !out)
        pl_exhausted();
    enter_job(p, job);
    bool ok = cetta_prolog_query_atoms(p, goal, out) && (!waiting || restore_waits(p));
    leave_job(p, job, true);
    if (!ok)
        pl_exhausted();
    job->occupied = true;
}

static void start_task(Pl *p, PlTask *task) {
    PlGuard guard;
    pl_enter(p, &guard);
    task->busy = true;
    if (setjmp(guard.jump)) {
        pl_leave(&guard);
        pl_retire_job(p, &task->job);
        task->busy = false;
        pl_exhausted();
    }
    Job *job = new_job(p, &task->job);
    job->independent_stack = task->thread;
    pl_drop_flags(&job->options.local_flags);
    pl_release_ports(&job->options.ports);
    job->options = task->options;
    pl_retain_ports(&job->options.ports);
    pl_retain_flags(job->options.local_flags);
    PlStoredTerm packet = task->request.value;
    open_job(p, job, &p->run.scan->terms, packet.term, packet.waits);
    job->run.self = task;
    pl_leave(&guard);
    pl_drop_flags(&task->options.local_flags);
    pl_release_ports(&task->options.ports);
    pl_release_message(&task->request);
    task->busy = false;
}

/* The generator returns the test and its output projection together.
 * The test returns just the projection. */
static void submit(Pl *p, size_t i, PlStoredTerm packet) {
    Work *w = p->run.work;
    Job *job = w->jobs[i];
    if (!job) {
        job = new_job(p, &w->jobs[i]);
        job->group = w;
        job->rank = i;
    }
    open_job(p, job, &w->message, packet.term, packet.waits);
    if (i != w->running)
        wake(w, i);
    if (i)
        ++w->tests;
}

/* The generator and the test both receive the restrictions on the
 * arguments they read. A plain packet can borrow the caller's store
 * until open_job has copied it. */
static void submit_live(Pl *p, size_t i, Atom *packet) {
    PlStoredTerm input = p->run.delays.service
                             ? pl_store_term(p, &p->run.work->message, packet)
                             : (PlStoredTerm){.term = pl_ordered_image(p, packet)};
    submit(p, i, input);
}

/* How many producers may take turns; one when they cannot. */
static bool worker_limit(Pl *p, Term *list, size_t *result) {
    Term **options;
    size_t n;
    if (!pl_items(p, list, false, &options, &n))
        return false;
    long online = sysconf(_SC_NPROCESSORS_ONLN);
    size_t available = online > 1 ? (size_t)online : 2;
    size_t limit = available;
    for (size_t i = 0; i < n; ++i) {
        Term *o = options[i];
        if (pl_tag(o) == VARIABLE)
            return pl_instantiation(p);
        if (!has(o, "threads", 1))
            return pl_domain(p, "concurrent_option", o);
        Term *v = arg(o, 0);
        if (pl_tag(v) != INTEGER)
            return pl_type(p, "integer", v);
        if (pl_i64(v) < 1)
            return pl_domain(p, "not_less_than_one", v);
        limit = (uint64_t)pl_i64(v) < available ? (size_t)pl_i64(v) : available;
    }
    *result = p->groups || (p->caller && !p->run.self) || p->journal.depth ? 1 : limit;
    return true;
}

/* STEP receives the answers and resumes after each of them. */
static void open_work(Pl *p, Goal *step, size_t limit) {
    pl_choice(p, step);
    if (limit >= UINT32_MAX - 1 || limit + 1 > (SIZE_MAX - sizeof(Work)) / sizeof(Job *))
        pl_exhausted();
    Work *w = calloc(1, group_size(limit + 1));
    if (!w)
        pl_exhausted();
    if (!arena_try_init_detached(&w->message)) {
        free(w);
        pl_exhausted();
    }
    w->outer = p->run.work;
    /* A retained query can be resumed by another producer. Link
     * only to its own owner, never to the producer of a past pull. */
    w->owner = p->run.self;
    w->parent = w->owner ? NULL : p->run.worker;
    w->depth = p->run.depth;
    w->next = p->groups;
    w->previous = &p->groups;
    if (w->next)
        w->next->previous = &w->next;
    p->groups = p->run.work = w;
    p->parked += group_size(limit + 1);
    w->running = w->slots = limit + 1;
    if (!cetta_producer_schedule_init(&w->schedule, w->slots))
        pl_exhausted();
}

/* A finite disjunction gives each alternative a rank. The queue retains
 * the unstarted tail. Allocate each branch's search only on its first
 * turn, so an early cut does not start the remaining computations. */
static Goal *alternatives(Pl *p, Goal *g, Atom *list, Atom *result) {
    p->context = "$interleave";
    p->context_arity = 2;
    PlListWalk walk = pl_walk_list(list);
    PlListPart end = pl_list_end(p, &walk);
    if (end == PL_LIST_OPEN)
        pl_instantiation(p);
    if (end == PL_NO_LIST)
        pl_atom_type(p, "list", list);
    if (end != PL_LIST_END || !walk.count ||
        !pl_result_fits(p, p->parked + group_size(1), walk.count, sizeof(Job *)))
        return pl_goal(p, FAIL, g->next, g->handler, g->cut);
    Goal *step = pl_goal(p, WORK_STEP, g->next, g->handler, g->cut);
    step->work.remaining = list;
    step->work.result = result;
    open_work(p, step, walk.count);
    wake(p->run.work, 1);
    return step;
}

/* The producer and its consumer capture the incoming goal independently.
 * If an input carries a wake, the producer can fire its own copy. The
 * consumer must still receive the input through ordinary unification,
 * so its copy fires before the test. The caller retains its own waits. */
static void start_conjunction(Pl *p, Atom *generate, Atom *test, Atom *output) {
    Scan *s = p->run.scan;
    Atom *waits = pl_waiting_for(p, generate);
    if (!waits) {
        submit_live(p, 0, pl_term(p, "-", generate, pl_term(p, "-", test, output)));
        return;
    }
    PlFrame *vars = pl_variable_frame(s, pl_ordered_image(p, generate));
    Atom *inputs = pl_atom_list(p, vars->slots, vars->count, NULL);
    Atom *captured = pl_term(p, "-", pl_term(p, "-", generate, inputs), waits);
    Atom *copy = pl_copied_term(p, captured, false, true);
    Atom *job = pl_open_term(s, pl_without_waiting(p, copy, &waits));
    Atom *receive = pl_term(p, "=", inputs, job->expr.elems[2]);
    Atom *body = pl_term(p, ",", receive, pl_term(p, "call", test));
    Atom *packet = pl_term(p, "-", job->expr.elems[1], pl_term(p, "-", body, output));
    Atom *all = pl_term(p, "-", packet, pl_prepend_waits(p, output, waits));
    submit(p, 0, (PlStoredTerm){pl_open_term(s, pl_ordered_image(p, all)), true});
}

Goal *pl_work_goal(Pl *p, Goal *g, Atom *call) {
    Scan *s = p->run.scan;
    Atom **args = call->expr.elems + 1;
    if (p->threading == PL_THREAD_DISABLED) {
        pl_atom_permission(p, "create", "thread", call);
        pl_because(p, "threading disabled");
        return pl_goal(p, FAIL, g->next, g->handler, g->cut);
    }
    if (call->expr.len == 3)
        return alternatives(p, g, args[0], args[1]);
    p->context = "$concurrent_and";
    p->context_arity = 3;
    size_t limit = 1;
    if (!worker_limit(p, pl_image(p, args[2]).goal, &limit))
        return pl_goal(p, FAIL, g->next, g->handler, g->cut);
    if (limit == 1) {
        Atom *both = pl_term(p, ",", pl_term(p, "call", args[0]), pl_term(p, "call", args[1]));
        return pl_goal(p, SUCCEED, pl_syntax_goal(p, both, g->next, g->cut), g->handler,
                       g->cut);
    }
    PlFrame *vars = pl_variable_frame(s, pl_ordered_image(p, call));
    Atom *output = pl_atom_list(p, vars->slots, vars->count, NULL);
    Goal *step = pl_goal(p, WORK_STEP, g->next, g->handler, g->cut);
    step->work.result = output;
    step->work.remaining = NULL;
    open_work(p, step, limit);
    start_conjunction(p, args[0], args[1], output);
    return step;
}

static bool can_park(const Pl *p) {
    const PlControl *run = &p->run;
    /* Deferring signals during a cleanup does not give the cleanup
     * exclusive use of the scheduler. It can wait for another worker. */
    return run->worker || (p->workers && (!p->caller || run->lender || run->closing));
}

/* Sleeping is a request to give up the current turn. */
bool pl_work_sleep(Pl *p, double until) {
    PlControl *run = &p->run;
    if (!can_park(p))
        return false;
    run->wake_at = until;
    return true;
}

/* A single read, a pending write and wait_for_input/3 use the same event.
 * Only the outermost idle scheduler blocks the host. A descriptor can
 * become ready before registration because polling is level triggered. */
int pl_wait_io(Pl *p, struct pollfd *fds, size_t n, double until) {
    double left = fmax(until - pl_seconds(), 0);
    if (!p || !can_park(p) || !left)
        return pl_wait(p, fds, n, left);
    int ready = pl_wait(p, fds, n, 0);
    if (ready)
        return ready;
    if (n) {
        if (n > (SIZE_MAX - sizeof(IOWait) - p->parked) / sizeof(*fds))
            pl_exhausted();
        size_t bytes = sizeof(IOWait) + n * sizeof(*fds);
        Job *job = p->run.worker;
        IOWait **slot = job ? &job->io_wait : &p->main_io;
        assert(!*slot);
        IOWait *w = malloc(bytes);
        if (!w)
            pl_exhausted();
        *w = (IOWait){.p = p, .job = job, .count = n, .next = p->io_waits, .previous = &p->io_waits};
        memcpy(w->fds, fds, n * sizeof(*fds));
        if (w->next)
            w->next->previous = &w->next;
        *slot = p->io_waits = w;
        p->parked += bytes;
    }
    p->run.wake_at = until;
    return -1;
}

/* Resume by checking the condition again. A notice confers no right
 * to consume a particular item. Publication and registration occur
 * under the same exclusive session turn. */
bool pl_work_wait(Pl *p, const PlCall *call, PlWaiters *source, double until) {
    double left = until - pl_seconds();
    if (!(left > 0))
        return false;
    if (!can_park(p))
        return pl_wait(p, NULL, 0, left) < 0 &&
               pl_run_before(p, call, pl_symbol_atom(p, "true"));
    if (!pl_run_before(p, call, pl_symbol_atom(p, "true")))
        return false;
    pl_await_notice(p, source, until);
    return true;
}

void pl_await_notice(Pl *p, PlWaiters *source, double until) {
    if (!pl_work_sleep(p, until))
        return;
    if (p->run.worker)
        subscribe(p->run.worker, source);
    else
        p->run.notice = true;
}

/* Share the first nursery among outstanding alternatives. Collect on
 * doubling above that share, leaving one block of room for small jobs.
 * The stack limit belongs to the whole family. */
void pl_work_park(Pl *p) {
    if (!p->run.todo || p->run.todo->op != ENTER_ATOMS || p->run.failed ||
        p->run.closing || p->run.finishing || p->run.refused_credit)
        return;
    Job *job = p->run.self ? p->run.self->job : p->run.worker;
    if (!job)
        return;
    size_t total = pl_stack_bytes(p), held = total - p->parked;
    size_t share = cetta_gc_nursery_budget(p->stack_limit, job->retained) /
                   (job->group ? 1 + job->group->tests : 1);
    if (total > p->stack_limit ||
        (held > ARENA_BLOCK_SIZE && held > share && held / 2 >= job->retained)) {
        pl_compact_turn(p);
        size_t live = pl_stack_bytes(p);
        job->retained = live - p->parked;
        /* Parking can collect before normal allocation pressure has
         * a chance to deliver a stack exception. Keep that check due
         * at the next ordinary call, with its handler installed. */
        if (live > p->stack_limit)
            pl_ask_collection(p);
    }
}

/* A message in the caller's store, with variables of its own. */
static Atom *received(Pl *p, Atom *message) {
    Atom *own = pl_assigns(p) || atom_has_vars(message)
                    ? pl_fresh_image(p, message) : atom_deep_copy(&p->run.scan->terms, message);
    if (!own)
        pl_exhausted();
    return own;
}

/* Stop exactly at the boundary the caller observes. An explicit offer
 * leaves the next goal intact. A proof leaves an ordinary retry. */
typedef struct {
    PlStatus status;
    size_t held;
    uint64_t spent;
    double until;
    bool refused, offered, early;
    PlStoredTerm value;
} Turn;

static PlStoredTerm projection(Pl *p, Arena *out) {
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_leave(&guard);
        return (PlStoredTerm){0};
    }
    Scan *s = p->run.scan;
    PlStoredTerm answer = pl_store_term(p, out, s->answer ? s->answer : s->projection);
    pl_leave(&guard);
    return answer;
}

/* Only the selected producer can spend its caller's credit. Every
 * nested resume borrows that same balance. Copy out before returning
 * the turn, and handle any failure to copy after restoring the caller. */
static Turn run_job(Pl *p, Job *job, int64_t *budget, size_t quantum, Arena *out) {
    if (*budget >= 0 && (uint64_t)*budget < quantum)
        quantum = (size_t)*budget + 1;
    enter_job(p, job);
    PlTask *task = p->run.self;
    if (task) {
        task->busy = true;
        task->receiver = out;
        task->entered = pl_thread_cputime();
    }
    p->run.worker = job->group || job->service || job->run.worker || p->workers ? job : NULL;
    p->run.lender = &job->run;
    uint64_t before = p->run.steps;
    PlStatus status = cetta_prolog_next(p, (int64_t)quantum);
    Turn result = {.status = status, .spent = p->run.steps - before,
                   .until = p->run.wake_at, .offered = p->run.offered,
                   .refused = p->run.refused_credit};
    result.early = result.spent < quantum;
    p->run.worker = NULL;
    p->run.lender = NULL;
    p->run.wake_at = 0;
    p->run.refused_credit = p->run.offered = false;
    if (task && task->thread) {
        if (status == PL_EXCEPTION) {
            CettaAnswerStorage *storage = cetta_answer_storage_new(&p->records);
            if (storage) {
                task->exception.storage = storage;
                task->exception.value.term = cetta_prolog_exception_atom(p, &storage->arena);
            }
        }
    } else if (status == PL_EXCEPTION)
        result.value.term = cetta_prolog_exception_atom(p, out);
    else if (status == PL_ANSWER)
        result.value = projection(p, out);
    else if (task && result.offered)
        result.value = task->answer;
    else if (!task && status == PL_DONE)
        cetta_prolog_close(p);
    if (task) {
        task->cpu += pl_thread_cputime() - task->entered;
        task->entered = 0;
        task->receiver = NULL;
        task->answer = (PlStoredTerm){0};
        task->busy = false;
    }
    result.held = leave_job(p, job, true);
    if (result.spent > 1) {
        p->run.steps += result.spent - 1;
        if (*budget >= 0)
            *budget -= (int64_t)(result.spent - 1);
    }
    return result;
}

static bool job_exception(Pl *p, Goal *g, Atom *image, bool close_group) {
    Term *err = pl_observe_term(p, NULL, image);
    bool thrown = has(err, "error", 2) && has(arg(err, 0), "system_error", 0) &&
                  has(arg(err, 1), "uncaught", 1);
    /* A group owns the message only up to the cut. */
    Atom *own = thrown ? received(p, image) : NULL;
    if (close_group)
        pl_prune(p, p->run.depth - 1);
    if (thrown) {
        Scan *s = p->run.scan;
        own = pl_open_term(s, (Atom *)pl_scan_resolve(p, own));
        own = pl_open_term(s, (Atom *)pl_scan_resolve(p, own->expr.elems[2]))->expr.elems[1];
        Goal *raise = pl_goal(p, THROW_GOAL, g->next, g->handler, g->cut);
        raise->compiled.code = NULL;
        raise->compiled.syntax = pl_term(p, "throw", own);
        p->run.todo = raise;
        return true;
    }
    p->error = err;
    return false;
}

void pl_release_pull(Pl *p, PlTask *task, bool delivered) {
    assert(task->runner && task->caller_scope == p->owned.scope);
    if (!delivered)
        unsubscribe(task->job);
    task->runner = 0;
    task->abandoned = !delivered;
    pl_work_notify(&task->waiters);
}

/* A finalizer can enter an engine even after the surrounding query
 * has stopped publishing answers. Find the actual enclosing thread. */
static uint64_t runner_id(const Pl *p) {
    if (p->run.self && p->run.self->thread)
        return p->run.self->id;
    for (Job *parent = p->caller; parent; parent = parent->caller)
        if (parent->run.self && parent->run.self->thread)
            return parent->run.self->id;
    return 1;
}

bool pl_task_step(Pl *p, Goal *g, int64_t *budget) {
    Atom *name = g->query.name, *message = g->query.message, *reply = g->query.reply;
    bool destroy = !message && !reply;
    p->context = destroy ? "engine_destroy" : message ? "engine_post" : "engine_next";
    p->context_arity = 1u + (message != NULL) + (reply != NULL);
    PlTask *task = pl_task(p, name, true);
    if (!task)
        return false;
    if (task->id != g->query.id)
        return pl_atom_existence(p, "engine", name);
    if (task->busy || (task->runner && !g->query.active && task->caller_scope == p->owned.scope))
        return pl_atom_permission(p, destroy ? "destroy" : "resume", "engine", name);
    if (task->runner && !g->query.active) {
        p->run.todo = g;
        pl_await_notice(p, &task->waiters, INFINITY);
        if (!p->run.wake_at)
            *budget = 0;
        return true;
    }
    if (destroy) {
        pl_destroy_task(p, task);
        return true;
    }
    if (!pl_task_live(task) && !(reply && task->last))
        return pl_atom_existence(p, "engine", name);
    /* A determinate last answer releases its entire search immediately.
     * The caller may still observe exhaustion once. */
    if (task->last) {
        task->last = false;
        return false;
    }
    /* A cancelled caller has already started this turn. Finish just
     * that turn before accepting a new message. Its reply cannot
     * discharge another caller's request. */
    bool discard_reply = task->abandoned;
    bool send = message && !g->query.active && !discard_reply;
    if (send && task->delivery.storage)
        return pl_atom_permission(p, "post_to", "engine", name);
    if (send && !reply) {
        task->delivery = pl_message(p, message);
        return true;
    }
    CettaEvalCStackBoundary boundary;
    eval_c_stack_boundary_capture(&boundary);
    if (!boundary.budget_bytes)
        return pl_stack_exhausted(p);
    if (task->request.storage)
        start_task(p, task);
    Job *job = task->job;
    if (send)
        task->delivery = pl_message(p, message);
    uint64_t runner = runner_id(p);
    unsubscribe(job);
    task->runner = runner;
    task->caller_scope = p->owned.scope;
    Turn r = run_job(p, job, budget, WORK_QUANTUM, &p->run.scan->terms);
    if (!g->query.active)
        task->runner = 0;
    if (r.refused) {
        task->abandoned = true;
        p->error = atom(p, "inference_limit_exceeded");
        return false;
    }
    if (r.status == PL_PENDING && !r.offered) {
        if (!g->query.active) {
            /* A refusal while arming the scope abandons this reply too. */
            task->abandoned = true;
            pl_hold_pull(p, g);
            task->runner = runner;
            task->abandoned = discard_reply;
        }
        p->run.todo = g;
        if (r.until) {
            if (job->run.deadline && job->run.deadline < r.until)
                r.until = job->run.deadline;
            if (pl_work_sleep(p, r.until)) {
                if (!p->run.worker)
                    p->run.notice = !p->main_io;
                else
                    subscribe(p->run.worker, &task->waiters);
            } else {
                double left = r.until - pl_seconds();
                if (left > 0)
                    (void)pl_wait(p, NULL, 0, left);
            }
        }
        return true;
    }
    if (g->query.active) {
        pl_close_scope(p, p->run.cleanup, true);
        g->query.active = false;
    }
    task->abandoned = false;
    if (r.status == PL_HALT)
        return true;
    task->last = r.status == PL_ANSWER && !job->run.depth;
    if (task->last || r.status == PL_DONE || r.status == PL_EXCEPTION)
        pl_end_task(p, task);
    if (discard_reply) {
        p->run.todo = g;
        return true;
    }
    if (r.status == PL_DONE)
        return false;
    if (!r.value.term)
        pl_exhausted();
    if (r.status == PL_EXCEPTION)
        return job_exception(p, g, r.value.term, false);
    p->run.todo = g->next;
    return meet(p, reply, pl_restore_term(p, &r.value));
}

/* A yield for the caller's fuel does not change the schedule. A yield
 * at the end of a slice lets the next producer advance. Charge actual
 * transitions, including those performed inside a nested conjunction. */
bool pl_work_step(Pl *p, Goal *g, int64_t *budget) {
    Work *w = p->run.work;
    if (p->run.depth < w->depth)
        pl_choice(p, g);
    assert(p->run.depth == w->depth);
    if (w->running == w->slots) {
        if (p->io_waits && !p->workers)
            idle(p, 0);
        if (cetta_producer_schedule_deadline(&w->schedule) &&
            !cetta_producer_schedule_due(&w->schedule, pl_seconds()))
            pl_exhausted();
        if (!cetta_producer_schedule_next(&w->schedule, &w->running, NULL)) {
            double until = cetta_producer_schedule_deadline(&w->schedule);
            if (until) {
                p->run.todo = g;
                double left = until - pl_seconds();
                if (left > 0) {
                    if (!pl_work_sleep(p, until))
                        idle(p, left);
                    else if (!p->run.worker)
                        p->run.notice = true;
                }
                return true;
            }
            pl_prune(p, p->run.depth - 1);
            return false;
        }
        w->remaining = WORK_QUANTUM;
    }
    size_t i = w->running;
    if (p->run.lender) {
        CettaEvalCStackBoundary boundary;
        eval_c_stack_boundary_capture(&boundary);
        if (!boundary.budget_bytes)
            return pl_stack_exhausted(p);
    }
    if (!w->jobs[i]) {
        PlListWalk choices = pl_walk_list(g->work.remaining);
        Atom *alternative;
        if (pl_next_item(p, &choices, &alternative) != PL_ITEM)
            return pl_atom_type(p, "list", g->work.remaining);
        Atom *packet = pl_term(p, "-", alternative, g->work.result);
        submit_live(p, i, packet);
        g->work.remaining = choices.rest;
        if (i + 1 < w->slots)
            wake(w, i + 1);
    }
    Job *job = w->jobs[i];
    assert(job->occupied);
    unsubscribe(job);
    size_t quantum = w->remaining;
    arena_reset(&w->message, (ArenaMark){0});
    Turn turn = run_job(p, job, budget, quantum, &w->message);
    PlStatus status = turn.status;
    Atom *image = turn.value.term;
    double until = turn.until;
    w->remaining -= turn.spent ? turn.spent : 1;
    p->run.todo = g;
    if (turn.refused) {
        p->error = atom(p, "inference_limit_exceeded");
        return false;
    }
    if (status == PL_HALT)
        return true;
    if (status == PL_DONE) {
        w->running = w->slots;
        job->occupied = false;
        if (i && --w->tests == w->slots - 2 && w->jobs[0] && w->jobs[0]->occupied)
            wake(w, 0);
        if (!w->jobs[0])
            pl_retire_job(p, &w->jobs[i]);
        return true;
    }
    if (turn.held > p->stack_limit && status != PL_EXCEPTION)
        return pl_stack_exhausted(p);
    if (status == PL_PENDING) {
        if (until) {
            /* A local limit must still fire when its owner is asleep. */
            if (job->run.deadline && job->run.deadline < until)
                until = job->run.deadline;
            if (!cetta_producer_schedule_alarm(&w->schedule, i, until))
                pl_exhausted();
            w->running = w->slots;
        } else if (!w->remaining || turn.early) {
            w->running = w->slots;
            wake(w, i);
        }
        return true;
    }
    if (!image)
        pl_exhausted();
    if (status == PL_EXCEPTION)
        return job_exception(p, g, image, true);
    if (!i) {
        size_t idle = 1;
        while (idle < w->slots && w->jobs[idle] && w->jobs[idle]->occupied)
            ++idle;
        assert(idle < w->slots);
        submit(p, idle, turn.value);
        w->running = w->slots;
        if (w->tests < w->slots - 1)
            wake(w, 0);
        return true;
    }
    if (!w->remaining) {
        w->running = w->slots;
        wake(w, i);
    }
    p->run.todo = g->next;
    return meet(p, g->work.result, pl_restore_term(p, &turn.value));
}

/* The directory grows with outstanding work. Reusing an empty slot
 * gives a new task neither a previous notice nor a previous timer. */
typedef union {
    PlTask *task;
    size_t available;
} WorkerSlot;

typedef struct PlTeam {
    CettaProducerSchedule pending;
    WorkerSlot *slots;
    size_t available;
} Team;

static bool make_room(Pl *p) {
    if (!p->team) {
        p->team = calloc(1, sizeof(*p->team));
        if (!p->team)
            return false;
    }
    Team *team = p->team;
    size_t n = team->pending.size;
    if (team->available < n)
        return true;
    size_t count = n ? n * 2 : 1;
    if (count < n || count >= UINT32_MAX || count > SIZE_MAX / sizeof(WorkerSlot))
        return false;
    WorkerSlot *slots = realloc(team->slots, count * sizeof(*slots));
    if (!slots)
        return false;
    team->slots = slots;
    if (!cetta_producer_schedule_reserve(&team->pending, count))
        return false;
    for (size_t i = n; i < count; ++i)
        slots[i].available = i + 1;
    return true;
}

static struct PlHandoff *open_handoff(Pl *);

bool pl_schedule_worker(Pl *p, PlTask *t) {
    if ((!p->handoff && !open_handoff(p)) || !make_room(p))
        return false;
    Team *team = p->team;
    size_t i = team->available;
    if (!cetta_producer_schedule_wake(&team->pending, i))
        return false;
    team->available = team->slots[i].available;
    t->rank = i;
    team->slots[i].task = t;
    if (!p->workers++)
        p->next_turn = 0;
    if (p->workers > p->statistics.most_threads)
        p->statistics.most_threads = p->workers;
    return true;
}

void pl_alert_worker(Pl *p, PlTask *t) {
    if (t && t->thread && t->rank != SIZE_MAX)
        cetta_producer_schedule_notify(&p->team->pending, t->rank, pl_seconds());
    if (t)
        pl_work_notify(&t->waiters);
}

void pl_remove_worker(Pl *p, PlTask *t) {
    if (!t->thread || t->rank == SIZE_MAX)
        return;
    Team *team = p->team;
    cetta_producer_schedule_cancel(&team->pending, t->rank);
    team->slots[t->rank].available = team->available;
    team->available = t->rank;
    t->rank = SIZE_MAX;
    --p->workers;
}

/* A worker uses the ordinary retained query, with its own mailbox,
 * private state and completion. Publication happens after cleanup. */
static void advance_worker(Pl *p, PlTask *t, int64_t *budget) {
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_leave(&guard);
        t->status = PL_EXCEPTION;
    } else {
        if (t->request.storage) {
            start_task(p, t);
            t->job->service = &p->team->pending;
            t->job->rank = t->rank;
        }
        t->system_id = pl_system_thread_id();
        Job *job = t->job;
        unsubscribe(job);
        uint64_t steps = p->run.steps;
        Turn r = run_job(p, job, budget, WORK_QUANTUM, NULL);
        p->run.others += p->run.steps - steps;
        pl_leave(&guard);
        if (r.status == PL_PENDING) {
            /* The requesting scope owns the refusal. A borrowed worker
             * cannot catch it, discard it or draw another time slice. */
            if (r.refused)
                p->run.refused_credit = true;
            if (r.until && job->run.deadline && job->run.deadline < r.until)
                r.until = job->run.deadline;
            bool queued = r.until ? cetta_producer_schedule_alarm(job->service, t->rank, r.until)
                                  : cetta_producer_schedule_wake(job->service, t->rank);
            if (queued)
                return;
        }
        t->status = r.status == PL_PENDING ? PL_EXCEPTION : r.status;
    }
}

static void worker_slice(Pl *p, PlTask *t, int64_t *budget) {
    if (pl_enter_cpu(p, t)) {
        advance_worker(p, t, budget);
        if (!pl_leave_cpu(p))
            t->status = PL_EXCEPTION;
        if (t->status == PL_PENDING)
            return;
    } else
        t->status = PL_EXCEPTION;
    const PlControl *run = pl_task_storage(p, t).run;
    t->steps = run ? run->steps - run->others : 0;
    p->statistics.finished_cpu += t->cpu;
    if (t->detached)
        pl_destroy_task(p, t);
    else
        pl_end_task(p, t);
}

/* One coordinator and one borrowed worker exchange exclusive access
 * to the session. A child adds a ready rank, never another executor.
 * The worker and its share of the name supply end before a host return. */
typedef struct PlHandoff {
    CettaParallelExecutor executor;
    pthread_mutex_t lock;
    pthread_cond_t changed;
    Pl *session;
    PlTask *task;
    PlCollector collect;
    void *collection;
    PlHostRequest *request;
    int64_t budget, coordinator;
    bool stop, failed, refused, collector_started, retire_collector;
} Handoff;

int64_t pl_coordinator_id(const Pl *p) {
    return p->handoff ? p->handoff->coordinator : pl_system_thread_id();
}

/* Allocation recovery is thread-local. Release this guard before
 * reporting a refusal to the suspended owner of the collection. */
static void run_collection(Handoff *h) {
    PlGuard guard;
    pl_enter(h->session, &guard);
    if (setjmp(guard.jump))
        h->refused = true;
    else
        h->collect(h->session, h->collection);
    pl_leave(&guard);
}

static bool worker_loop(CettaParallelWorker *worker, void *token, void *user) {
    (void)worker;
    (void)token;
    Handoff *h = user;
    pthread_mutex_lock(&h->lock);
    for (;;) {
        while (!h->stop && !h->task && !h->collect &&
               (!h->request || atomic_load_explicit(&h->request->done, memory_order_acquire)))
            pthread_cond_wait(&h->changed, &h->lock);
        PlHostRequest *r = h->request;
        if (r && !atomic_load_explicit(&r->done, memory_order_acquire)) {
            pthread_mutex_unlock(&h->lock);
            CettaTermDomainScope domain = {0};
            if (cetta_term_domain_enter(h->session->domain, &domain)) {
                r->run(r);
                cetta_term_domain_leave(&domain);
            }
            pthread_mutex_lock(&h->lock);
            atomic_store_explicit(&r->done, true, memory_order_release);
            close(r->signal);
            r->signal = -1;
            continue;
        }
        if (h->stop)
            break;
        pthread_mutex_unlock(&h->lock);
        CettaTermDomainScope domain = {0};
        if (cetta_term_domain_enter(h->session->domain, &domain)) {
            if (h->collect)
                run_collection(h);
            else
                worker_slice(h->session, h->task, &h->budget);
            cetta_term_domain_leave(&domain);
        } else
            h->failed = true;
        pthread_mutex_lock(&h->lock);
        h->task = NULL;
        h->collect = NULL;
        h->collection = NULL;
        pthread_cond_signal(&h->changed);
    }
    pthread_mutex_unlock(&h->lock);
    return true;
}

static Handoff *open_handoff(Pl *p) {
    Handoff *h = calloc(1, sizeof(*h));
    if (!h)
        return NULL;
    h->session = p;
    h->coordinator = pl_system_thread_id();
    CettaParallelExecutorConfig config = {
        .thread_count = 1, .user = h, .task_fn = worker_loop};
    if (pthread_mutex_init(&h->lock, NULL))
        goto release;
    if (pthread_cond_init(&h->changed, NULL))
        goto mutex;
    if (!cetta_parallel_executor_init(&h->executor, &config))
        goto condition;
    if (cetta_parallel_executor_push(&h->executor, h) && cetta_parallel_executor_start(&h->executor))
        return p->handoff = h;
    cetta_parallel_executor_free(&h->executor);
condition:
    pthread_cond_destroy(&h->changed);
mutex:
    pthread_mutex_destroy(&h->lock);
release:
    free(h);
    return NULL;
}

/* The provider receives one hold at submission. The session returns
 * it on acknowledgement, on a later grant, or at shutdown when an
 * abandoned computation has no receiver left. */
static bool settle_request(Pl *p) {
    Handoff *h = p->handoff;
    pthread_mutex_lock(&h->lock);
    PlHostRequest *r = h->request;
    bool available = !r || atomic_load_explicit(&r->done, memory_order_acquire);
    if (available)
        h->request = NULL;
    pthread_mutex_unlock(&h->lock);
    if (r && available) {
        p->parked -= r->charge;
        r->is.type->release(r);
    }
    return available;
}

/* A whole collection turn has exclusive access to the session. A
 * running provider keeps its own lease. A collection requested by a
 * worker already has a turn and must never wait for itself. */
void pl_collection_turn(Pl *p, PlCollector collect, void *state) {
    if (p->gc_thread && p->threading == PL_THREAD_ENABLED && p->exclusive_writer &&
        p->active && p->run.scan && !p->caller && !cetta_parallel_worker_active()) {
        Handoff *h = p->handoff ? p->handoff : open_handoff(p);
        if (h && settle_request(p)) {
            pthread_mutex_lock(&h->lock);
            h->collector_started = true;
            h->refused = h->failed = false;
            h->collection = state;
            h->collect = collect;
            pthread_cond_signal(&h->changed);
            while (h->collect)
                pthread_cond_wait(&h->changed, &h->lock);
            pthread_mutex_unlock(&h->lock);
            if (h->refused || h->failed)
                pl_exhausted();
            return;
        }
    }
    collect(p, state);
}

void pl_stop_collector(Pl *p) {
    Handoff *h = p->handoff;
    if (!h || !h->collector_started)
        return;
    if (p->caller || cetta_parallel_worker_active() || !settle_request(p))
        h->retire_collector = true;
    else
        pl_workers_stop(p);
}

bool pl_host_slot(Pl *p) {
    if (!p->exclusive_writer || !can_park(p))
        return false;
    if (!p->handoff && (cetta_parallel_worker_active() || !open_handoff(p)))
        return false;
    return settle_request(p);
}

bool pl_host_submit(Pl *p, PlHostRequest *r) {
    if (!pl_result_fits(p, pl_stack_bytes(p), r->charge, 1))
        return false;
    int ports[2];
    if (pipe(ports))
        pl_exhausted();
    if (fcntl(ports[0], F_SETFD, FD_CLOEXEC) || fcntl(ports[1], F_SETFD, FD_CLOEXEC)) {
        close(ports[0]);
        close(ports[1]);
        pl_exhausted();
    }
    r->ready = ports[0];
    r->signal = ports[1];
    atomic_init(&r->done, false);
    pl_opaque_retain(r);
    p->parked += r->charge;
    Handoff *h = p->handoff;
    pthread_mutex_lock(&h->lock);
    assert(!h->request);
    h->request = r;
    pthread_cond_signal(&h->changed);
    pthread_mutex_unlock(&h->lock);
    return true;
}

bool pl_host_ready(Pl *p, PlHostRequest *r) {
    if (!atomic_load_explicit(&r->done, memory_order_acquire)) {
        struct pollfd fd = {.fd = r->ready, .events = POLLIN};
        if (pl_wait_io(p, &fd, 1, INFINITY) < 0 ||
            !atomic_load_explicit(&r->done, memory_order_acquire))
            return false;
    }
    if (p->handoff)
        settle_request(p);
    if (r->ready >= 0) {
        close(r->ready);
        r->ready = -1;
    }
    return true;
}

void pl_workers_stop(Pl *p) {
    Handoff *h = p->handoff;
    if (!h)
        return;
    pthread_mutex_lock(&h->lock);
    h->stop = true;
    pthread_cond_signal(&h->changed);
    pthread_mutex_unlock(&h->lock);
    cetta_parallel_executor_join(&h->executor);
    settle_request(p);
    cetta_parallel_executor_free(&h->executor);
    pthread_cond_destroy(&h->changed);
    pthread_mutex_destroy(&h->lock);
    free(h);
    p->handoff = NULL;
}

void pl_workers_free(Pl *p) {
    pl_workers_stop(p);
    pl_drop_io_wait(p);
    assert(!p->io_waits);
    pl_drop_posted(p, &p->main_signals);
    if (p->team) {
        cetta_producer_schedule_free(&p->team->pending);
        free(p->team->slots);
        free(p->team);
        p->team = NULL;
    }
}

static void lend_turn(Pl *p, int64_t *budget, PlTask *t) {
    pl_charge_step(p, budget);
    if (!p->run.self)
        p->statistics.coordinator_cpu = pl_thread_cputime();
    if (cetta_parallel_worker_active()) {
        worker_slice(p, t, budget);
        return;
    }
    Handoff *h = p->handoff ? p->handoff : open_handoff(p);
    if (h) {
        if (!settle_request(p)) {
            /* The worker is inside the provider with a detached
             * request. The coordinator still owns the session. */
            worker_slice(p, t, budget);
            return;
        }
        pthread_mutex_lock(&h->lock);
        h->task = t;
        h->budget = *budget;
        pthread_cond_signal(&h->changed);
        while (h->task)
            pthread_cond_wait(&h->changed, &h->lock);
        *budget = h->budget;
        pthread_mutex_unlock(&h->lock);
        bool success = !h->failed;
        if (h->retire_collector)
            pl_stop_collector(p);
        if (success)
            return;
    }
    /* A refused lease cannot lose the next runnable task. */
    cetta_producer_schedule_wake(&p->team->pending, t->rank);
    pl_exhausted();
}

/* Sleeping waits for a clock. A blocked observation can retry after
 * any worker has published. In either case the earliest alarm bounds
 * the host wait and a finite embedding grant still bounds dispatch. */
void pl_worker_turn(Pl *p, int64_t *budget) {
    CettaProducerSchedule *s = &p->team->pending;
    if (p->io_waits)
        idle(p, 0);
    double now = pl_seconds();
    p->next_turn = p->run.steps + WORK_QUANTUM;
    if ((pl_waiting_event(p) && !p->run.closing && !pl_signals_wait(&p->run)) ||
        (p->run.wake_at && p->run.wake_at <= now)) {
        pl_drop_io_wait(p);
        p->run.wake_at = 0;
        p->run.notice = false;
        return;
    }
    if (!cetta_producer_schedule_due(s, now))
        pl_exhausted();
    size_t rank;
    if (cetta_producer_schedule_next(s, &rank, NULL)) {
        lend_turn(p, budget, p->team->slots[rank].task);
        p->next_turn = p->run.steps + WORK_QUANTUM;
        if (p->run.notice) {
            p->run.wake_at = 0;
            p->run.notice = false;
        }
    } else if (p->run.wake_at) {
        double next = cetta_producer_schedule_deadline(s);
        if (!next || next > p->run.wake_at)
            next = p->run.wake_at;
        int ready = idle(p, next - now);
        if (ready < 0 || p->run.notice || (!ready && next == p->run.wake_at)) {
            pl_drop_io_wait(p);
            p->run.wake_at = 0;
            p->run.notice = false;
        }
    }
}
