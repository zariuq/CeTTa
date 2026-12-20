#include "internal.h"
#include "continuation.h"
#include "atoms.h"
#include "activation.h"
#include "producer_schedule.h"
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

static size_t work_bytes(const struct PlWork *);
static size_t control_bytes(const PlControl *q, size_t labels, const Arena *heap,
                            const Arena *saved, const Globals *globals) {
    size_t bytes = labels * sizeof(uint64_t) + q->capacity * sizeof(Choice) +
        q->trail_cap * sizeof(Term *) + q->vars.cap * sizeof(Variable) +
        q->delays.capacity * sizeof(Term *) +
        pl_scan_bytes(q->scan) + pl_collected_bytes(q->collecting) +
        arena_accounted_live_bytes(heap) + arena_accounted_live_bytes(saved);
    if (globals) {
        bytes += globals->capacity * sizeof(Update) + globals->room * sizeof(PlAssignment);
        if (globals->transfer)
            bytes += arena_accounted_live_bytes(globals->transfer);
    }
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
                            p->journal.capacity * sizeof(PlChange) + work_bytes(p->work);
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

/* A concurrent conjunction is a generator and a bounded set of tests.
 * They take turns on the thread advancing the session. A nested call
 * stays on its current worker. Only the enclosing session can own the
 * grant, so neither retry nor continuation capture can multiply it. */
enum { WORK_QUANTUM = 1024 };

/* This list defines the change of execution context in one place.
 * The term domain, program, clause generations, flags and streams stay
 * with the session. Each branch owns its heap and logical undo state. */
#define PL_JOB_STATE(X)                                                                           \
    X(run) X(heap) X(saved) X(local) X(heads) X(active) X(error) X(labels) X(borrowed_epoch)         \
    X(load_mark) X(collect_after) X(context) X(context_arity) X(collections) X(globals) X(tables)

typedef struct PlJob {
    struct PlJob *caller;
    ArenaMark scratch;
#define FIELD(field) __typeof__(((Pl *)0)->field) field;
    PL_JOB_STATE(FIELD)
#undef FIELD
    Arena storage[3];
    bool occupied;
} Job;

static void exchange(Pl *p, Job *job) {
#define MOVE(field) { __typeof__(p->field) t = p->field; p->field = job->field; job->field = t; }
    PL_JOB_STATE(MOVE)
#undef MOVE
}
#undef PL_JOB_STATE

typedef struct PlWork {
    CettaProducerSchedule schedule;
    Arena message;
    size_t slots, running, tests, remaining;
    Job jobs[];
} Work;

static size_t work_bytes(const Work *w) {
    if (!w)
        return 0;
    size_t bytes = sizeof(*w) + w->slots * sizeof(Job) +
                   cetta_producer_schedule_bytes(&w->schedule) +
                   arena_accounted_live_bytes(&w->message);
    for (size_t i = 0; i < w->slots; ++i) {
        const Job *j = &w->jobs[i];
        if (j->heap)
            bytes += control_bytes(&j->run, j->labels.capacity, j->heap, j->saved, j->globals) +
                     arena_accounted_live_bytes(j->local) + pl_tables_bytes(j->tables);
    }
    return bytes;
}

static uint64_t retain_epoch(uint64_t epoch, const PlControl *run, uint64_t borrowed) {
    if (run->scan && run->scan->paused_epoch > epoch)
        epoch = run->scan->paused_epoch;
    return borrowed > epoch ? borrowed : epoch;
}

uint64_t pl_work_epoch(const Pl *p, uint64_t epoch) {
    const PlControl *active = p->suspended ? &p->suspended->run : &p->run;
    epoch = retain_epoch(epoch, active, 0);
    for (Job *caller = p->caller; caller; caller = caller->caller)
        epoch = retain_epoch(epoch, &caller->run, caller->borrowed_epoch);
    Work *w = p->work;
    for (size_t i = 0; w && i < w->slots; ++i)
        epoch = retain_epoch(epoch, &w->jobs[i].run, w->jobs[i].borrowed_epoch);
    return epoch;
}

static void retire(Pl *p, Job *job) {
    if (!job->heap)
        return;
    exchange(p, job);
    pl_free_execution(p);
    arena_free(p->local);
    exchange(p, job);
    *job = (Job){0};
}

void pl_work_end(Pl *p) {
    Work *w = p->work;
    p->run.work_depth = 0;
    /* A suspended critical section must release its lock or roll back
     * its journal before cancellation runs the other cleanups. */
    if (w->running < w->slots)
        retire(p, &w->jobs[w->running]);
    for (size_t i = 0; i < w->slots; ++i)
        retire(p, &w->jobs[i]);
    cetta_producer_schedule_free(&w->schedule);
    arena_free(&w->message);
    p->work = NULL;
    free(w);
}

static void wake(Work *w, size_t i) {
    if (!cetta_producer_schedule_wake(&w->schedule, i))
        pl_exhausted();
}

static bool reserve_job(Job *job) {
    if (!job->heap) {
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
    }
    return true;
}

/* A callback can enter another query on the same program. It owns
 * its choices and variable inventory, while the caller continues to
 * pin its program view. Nested work shares the enclosing grant. */
bool pl_nested_query(Pl *p, bool (*run)(void *), void *context) {
    Job frame = {.caller = p->caller, .scratch = arena_mark(&p->scratch)};
    if (!reserve_job(&frame))
        return false;
    exchange(p, &frame);
    p->caller = &frame;
    bool ok = run(context);
    pl_free_execution(p);
    arena_free(p->local);
    p->caller = frame.caller;
    exchange(p, &frame);
    arena_reset(&p->scratch, frame.scratch);
    return ok;
}

ArenaMark pl_scratch_floor(const Pl *p) {
    return p->caller ? p->caller->scratch : (ArenaMark){0};
}

/* The generator returns the test and its output projection together.
 * The test returns just the projection. A single graph transfer keeps
 * aliases within a message and separates the variables of two tests. */
static void submit(Pl *p, size_t i, Atom *packet) {
    Work *w = p->work;
    Job *job = &w->jobs[i];
    if (!reserve_job(job))
        pl_exhausted();
    Arena *a = &w->message;
    Atom *goal, *out;
    if (packet->kind == ATOM_EXPR && packet->expr.len == 3 &&
        atom_is_symbol(packet->expr.elems[0], "-")) {
        goal = atom_expr2(a, atom_symbol(a, "call"), packet->expr.elems[1]);
        out = packet->expr.elems[2];
    } else {
        /* A rational packet can be one sealed graph, including the
         * outer pair. Decompose it with ordinary graph unification. */
        Atom *v = atom_var_with_id(a, "_", fresh_var_id());
        out = atom_var_with_id(a, "_", fresh_var_id());
        Atom *pair = atom_expr3(a, atom_symbol(a, "-"), v, out);
        goal = atom_expr3(a, atom_symbol(a, ","),
                          atom_expr3(a, atom_symbol(a, "="), pair, packet),
                          atom_expr2(a, atom_symbol(a, "call"), v));
    }
    if (!goal || !out)
        pl_exhausted();
    exchange(p, job);
    bool ok = cetta_prolog_query_atoms(p, goal, out);
    exchange(p, job);
    if (!ok)
        pl_exhausted();
    job->occupied = true;
    wake(w, i);
    if (i)
        ++w->tests;
}

bool pl_work_begin(Pl *p, Goal *g) {
    Term *call = deref(g->term), *gen = arg(call, 0), *test = arg(call, 1);
    Term **options;
    size_t n;
    if (!pl_items(p, arg(call, 2), false, &options, &n))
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
    if (p->work || p->caller || p->journal.depth || limit == 1) {
        Goal *right = pl_goal(p, META, unary(p, "call", test), g->next, g->handler, g->cut);
        p->run.todo = pl_goal(p, META, unary(p, "call", gen), right, g->handler, g->cut);
        return true;
    }
    Term **vars = pl_vars(p, call, NULL, &n);
    Term *output = pl_list(p, vars, n);
    pl_drop(vars);
    Term *packet = binary(p, "-", gen, binary(p, "-", test, output));
    Goal *step = pl_goal(p, WORK_STEP, output, g->next, g->handler, g->cut);
    pl_choice(p, step);
    if (limit >= UINT32_MAX - 1 || limit + 1 > (SIZE_MAX - sizeof(Work)) / sizeof(Job))
        pl_exhausted();
    Work *w = calloc(1, sizeof(*w) + (limit + 1) * sizeof(Job));
    if (!w)
        pl_exhausted();
    if (!arena_try_init_detached(&w->message)) {
        free(w);
        pl_exhausted();
    }
    p->work = w;
    p->run.work_depth = p->run.depth;
    w->running = w->slots = limit + 1;
    if (!cetta_producer_schedule_init(&w->schedule, w->slots))
        pl_exhausted();
    Atom *input = pl_capture_term(p, packet, &w->message);
    if (!input)
        pl_exhausted();
    submit(p, 0, input);
    p->run.todo = step;
    return true;
}

static bool critical(const Job *job) {
    for (Goal *m = job->run.cleanup; m; m = m->cleanup.outer)
        if (m->op == SCOPE_FAIL && !has(m->term, "with_mutex", 2))
            return true;
    return false;
}

/* A yield for the caller's fuel does not change the schedule. A yield
 * at the end of a slice lets the next producer advance. Charge actual
 * transitions, including those performed inside a nested conjunction. */
bool pl_work_step(Pl *p, Goal *g, int64_t *budget) {
    Work *w = p->work;
    if (p->run.depth < p->run.work_depth)
        pl_choice(p, g);
    assert(p->run.depth == p->run.work_depth);
    if (w->running == w->slots) {
        if (!cetta_producer_schedule_next(&w->schedule, &w->running, NULL)) {
            pl_prune(p, p->run.depth - 1);
            return false;
        }
        w->remaining = WORK_QUANTUM;
    }
    size_t i = w->running;
    Job *job = &w->jobs[i];
    assert(job->occupied);
    size_t quantum = w->remaining;
    if (*budget >= 0 && (uint64_t)*budget < quantum)
        quantum = (size_t)*budget + 1;
    arena_reset(&w->message, (ArenaMark){0});
    exchange(p, job);
    uint64_t before = p->run.steps;
    PlStatus status = cetta_prolog_next(p, (int64_t)quantum);
    uint64_t spent = p->run.steps - before;
    Atom *image = status == PL_ANSWER ? cetta_prolog_answer_atom(p, &w->message)
                  : status == PL_EXCEPTION ? cetta_prolog_exception_atom(p, &w->message) : NULL;
    if (status == PL_DONE)
        cetta_prolog_close(p);
    exchange(p, job);
    if (spent > 1) {
        p->run.steps += spent - 1;
        if (*budget >= 0)
            *budget -= (int64_t)(spent - 1);
    }
    w->remaining -= spent ? spent : 1;
    p->run.todo = g;
    if (status == PL_HALT)
        return true;
    if (status == PL_DONE) {
        w->running = w->slots;
        job->occupied = false;
        if (i && --w->tests == w->slots - 2 && w->jobs[0].occupied)
            wake(w, 0);
        return true;
    }
    if (status == PL_PENDING) {
        if (!w->remaining || spent < quantum) {
            if (critical(job))
                w->remaining = WORK_QUANTUM;
            else {
                w->running = w->slots;
                wake(w, i);
            }
        }
        return true;
    }
    if (!image)
        pl_exhausted();
    if (status == PL_EXCEPTION) {
        Term *err = pl_observe_term(p, NULL, image);
        pl_prune(p, p->run.depth - 1);
        if (has(err, "error", 2) && has(arg(err, 0), "system_error", 0) &&
            has(arg(err, 1), "uncaught", 1)) {
            Term *ball = arg(arg(err, 1), 0);
            p->run.todo = pl_goal(p, THROW_GOAL, unary(p, "throw", ball), g->next,
                                   g->handler, g->cut);
            return true;
        }
        p->error = err;
        return false;
    }
    if (!i) {
        size_t idle = 1;
        while (idle < w->slots && w->jobs[idle].occupied)
            ++idle;
        assert(idle < w->slots);
        submit(p, idle, image);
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
    return unify(p, g->term, pl_observe_term(p, NULL, image));
}
