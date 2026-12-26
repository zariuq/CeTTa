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

static uint64_t later(uint64_t x, uint64_t y) {
    return x > y ? x : y;
}
uint64_t pl_work_epoch(const Pl *p, uint64_t epoch) {
    if (p->globals)
        epoch = later(epoch, p->globals->epoch);
    for (Job *caller = p->caller; caller; caller = caller->caller)
        epoch = later(epoch, caller->borrowed_epoch);
    Work *w = p->work;
    for (size_t i = 0; w && i < w->slots; ++i)
        epoch = later(epoch, w->jobs[i].borrowed_epoch);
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
    *result = p->work || p->caller || p->journal.depth ? 1 : limit;
    return true;
}

/* STEP receives the answers and resumes after each of them. */
static void open_work(Pl *p, Goal *step, size_t limit) {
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
}

Goal *pl_work_goal(Pl *p, Goal *g, Atom *call) {
    Scan *s = p->run.scan;
    Arena *a = &s->terms;
    Atom **args = call->expr.elems + 1;
    p->context = "$concurrent_and";
    p->context_arity = 3;
    size_t limit = 1;
    if (!worker_limit(p, pl_image(p, args[2]).goal, &limit))
        return pl_goal(p, FAIL, g->next, g->handler, g->cut);
    if (limit == 1) {
        Atom *run = atom_symbol(a, "call");
        Atom *both = atom_expr3(a, atom_symbol(a, ","), atom_expr2(a, run, args[0]),
                                atom_expr2(a, run, args[1]));
        if (!both)
            pl_exhausted();
        return pl_goal(p, SUCCEED, pl_syntax_goal(p, both, g->next, g->cut), g->handler,
                       g->cut);
    }
    PlFrame *vars = pl_variable_frame(s, pl_ordered_image(p, call));
    Atom *output = pl_atom_list(p, vars->slots, vars->count, NULL), *pair = atom_symbol(a, "-");
    Atom *packet = atom_expr3(a, pair, args[0], atom_expr3(a, pair, args[1], output));
    if (!packet)
        pl_exhausted();
    Goal *step = pl_goal(p, WORK_STEP, g->next, g->handler, g->cut);
    step->compiled.syntax = output;
    open_work(p, step, limit);
    submit(p, 0, pl_ordered_image(p, packet));
    return step;
}

static bool critical(const Job *job) {
    Atom *call;
    for (Goal *m = job->run.cleanup; m; m = m->cleanup.outer) {
        PlProtected what = pl_protected_by(m, &call);
        if (what == PL_TRANSACTION || what == PL_OUTPUT)
            return true;
    }
    return false;
}

/* A message in the caller's store, with variables of its own. */
static Atom *received(Pl *p, Atom *message) {
    Atom *own = pl_assigns(p) || atom_has_vars(message)
                    ? pl_fresh_image(p, message) : atom_deep_copy(&p->run.scan->terms, message);
    if (!own)
        pl_exhausted();
    return own;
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
    /* Only the selected producer can spend the caller's credit. A
     * suspended producer never owns a copy of the remaining balance. */
    if (job->run.deadline || (g->handler && g->handler->limit))
        p->run.lender = &job->run;
    uint64_t before = p->run.steps;
    PlStatus status = cetta_prolog_next(p, (int64_t)quantum);
    p->run.lender = NULL;
    bool refused = p->run.refused_credit;
    p->run.refused_credit = false;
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
    if (refused) {
        p->error = atom(p, "inference_limit_exceeded");
        return false;
    }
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
        bool thrown = has(err, "error", 2) && has(arg(err, 0), "system_error", 0) &&
                      has(arg(err, 1), "uncaught", 1);
        /* The message goes with the workers. */
        Atom *own = thrown ? received(p, image) : NULL;
        pl_prune(p, p->run.depth - 1);
        if (thrown) {
            Scan *s = p->run.scan;
            own = pl_open_term(s, (Atom *)pl_scan_resolve(p, own));
            own = pl_open_term(s, (Atom *)pl_scan_resolve(p, own->expr.elems[2]))->expr.elems[1];
            Goal *raise = pl_goal(p, THROW_GOAL, g->next, g->handler, g->cut);
            raise->compiled.code = NULL;
            raise->compiled.syntax = atom_expr2(&s->terms, atom_symbol(&s->terms, "throw"), own);
            if (!raise->compiled.syntax)
                pl_exhausted();
            p->run.todo = raise;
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
    return meet(p, g->compiled.syntax, received(p, image));
}
