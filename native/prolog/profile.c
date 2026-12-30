/* The profiler: how often each predicate was called from each other one, how its calls
 * ended, and the time and memory that it took. It follows one thread through the ports
 * that a debugger would show. A call from A to B is counted at the pair of the two, so
 * there are never more pairs than the program has. */
#define _GNU_SOURCE
#include "activation.h"
#include <time.h>

enum { TIME, ALLOCATED, DISCARDED, MEASURES };
/* What passed while something was active, from the first entry to the last exit. */
typedef struct {
    uint64_t start[MEASURES], sum[MEASURES];
    uint64_t depth;
} Span;
typedef struct {
    Name module, name;
    unsigned arity;
    Span span;
} Callee;
typedef struct {
    uint32_t caller, callee;
    uint64_t calls, redos, exits;
    uint64_t self[MEASURES];
    Span span;
} Pair;
struct PlProfile {
    Callee *callees;
    Pair *pairs;
    size_t callee_count, callee_room, pair_count, pair_room;
    CettaU64Index callee_index, pair_index;
    uint32_t current; /* the pair of the call that is running */
    const PlTask *thread;
    bool on, wall, running;
    uint64_t last, held;          /* the clock and the memory after the last port */
    uint64_t total[MEASURES];
    uint64_t moves, overhead, collections, reclaimed;
};

static uint64_t clock_ns(const struct PlProfile *f) {
    struct timespec now;
    clock_gettime(f->wall ? CLOCK_MONOTONIC : CLOCK_THREAD_CPUTIME_ID, &now);
    return (uint64_t)now.tv_sec * UINT64_C(1000000000) + (uint64_t)now.tv_nsec;
}
static uint64_t held(const Pl *p) {
    return p->heap->live_bytes + pl_terms_held(p);
}
static uint64_t collections(const Pl *p) {
    return p->run.self ? p->run.self->collections : p->statistics.collections;
}
/* The time since the last port belongs to the call that was running, and so does the
 * memory. What a collection gives back was not discarded by anybody. */
static uint64_t account(Pl *p) {
    struct PlProfile *f = p->profiler;
    uint64_t now = clock_ns(f), bytes = held(p), spent[MEASURES] = {now - f->last, 0, 0};
    uint64_t swept = collections(p);
    if (bytes >= f->held)
        spent[ALLOCATED] = bytes - f->held;
    else if (swept != f->collections)
        f->reclaimed += f->held - bytes;
    else
        spent[DISCARDED] = f->held - bytes;
    f->collections = swept;
    f->held = bytes;
    for (unsigned k = 0; k < MEASURES; ++k) {
        f->pairs[f->current].self[k] += spent[k];
        f->total[k] += spent[k];
    }
    ++f->moves;
    return now;
}
static void go_on(struct PlProfile *f, uint64_t since) {
    f->last = clock_ns(f);
    f->overhead += f->last - since;
}

static void open_span(const struct PlProfile *f, Span *s) {
    if (!s->depth++)
        memcpy(s->start, f->total, sizeof(s->start));
}
static void close_span(const struct PlProfile *f, Span *s) {
    if (s->depth && !--s->depth)
        for (unsigned k = 0; k < MEASURES; ++k)
            s->sum[k] += f->total[k] - s->start[k];
}
static void open_pair(struct PlProfile *f, uint32_t pair) {
    open_span(f, &f->pairs[pair].span);
    open_span(f, &f->callees[f->pairs[pair].callee].span);
    f->current = pair;
}
static void close_pair(struct PlProfile *f, uint32_t pair) {
    close_span(f, &f->pairs[pair].span);
    close_span(f, &f->callees[f->pairs[pair].callee].span);
}

static void remember(CettaU64Index *index, uint64_t key, uint32_t i) {
    if (cetta_u64_index_insert(index, key, i) != CETTA_GSLT_U32_INDEX_INSERTED_V1)
        pl_exhausted();
}
static uint32_t callee(struct PlProfile *f, Name module, Name name, unsigned arity) {
    uint64_t key = (uint64_t)(uintptr_t)module * UINT64_C(0x9e3779b97f4a7c15) ^
                   (uint64_t)(uintptr_t)name * UINT64_C(0xbf58476d1ce4e5b9) ^ arity;
    uint32_t i;
    /* Two predicates can have the same key. The next one is then free or right. */
    for (; cetta_u64_index_find(&f->callee_index, key, &i); ++key)
        if (f->callees[i].module == module && f->callees[i].name == name && f->callees[i].arity == arity)
            return i;
    if (f->callee_count == f->callee_room)
        f->callees = pl_grow(f->callees, &f->callee_room, sizeof(*f->callees), false);
    i = (uint32_t)f->callee_count;
    f->callees[i] = (Callee){.module = module, .name = name, .arity = arity};
    remember(&f->callee_index, key, i);
    ++f->callee_count;
    return i;
}
static uint32_t pair(struct PlProfile *f, uint32_t from, uint32_t to) {
    uint32_t i;
    uint64_t key = (uint64_t)from << 32 | to;
    if (cetta_u64_index_find(&f->pair_index, key, &i))
        return i;
    if (f->pair_count == f->pair_room)
        f->pairs = pl_grow(f->pairs, &f->pair_room, sizeof(*f->pairs), false);
    i = (uint32_t)f->pair_count;
    f->pairs[i] = (Pair){.caller = from, .callee = to};
    remember(&f->pair_index, key, i);
    ++f->pair_count;
    return i;
}

/* A place names a call: the pair that was running before it, and its own. */
static uint32_t before(uint64_t place) {
    return (uint32_t)(place >> 32);
}
static uint32_t own(uint64_t place) {
    return (uint32_t)place;
}
uint64_t pl_profile_call(Pl *p, Name module, Name name, unsigned arity) {
    struct PlProfile *f = p->profiler;
    uint64_t now = account(p);
    uint32_t caller = f->pairs[f->current].callee, to = callee(f, module, name, arity);
    uint32_t way = pair(f, caller, to);
    uint64_t place = (uint64_t)f->current << 32 | way;
    ++f->pairs[way].calls;
    /* A predicate that calls itself goes on where it is. */
    if (caller == to)
        place = 0;
    else
        open_pair(f, way);
    go_on(f, now);
    return place;
}
void pl_profile_leave(Pl *p, uint64_t place, bool success) {
    struct PlProfile *f = p->profiler;
    uint64_t now = account(p);
    f->pairs[own(place)].exits += success;
    close_pair(f, own(place));
    f->current = before(place);
    go_on(f, now);
}
/* The call is retried through one of its alternatives. */
void pl_profile_retry(Pl *p, uint64_t place) {
    struct PlProfile *f = p->profiler;
    uint64_t now = account(p);
    ++f->pairs[own(place)].redos;
    open_pair(f, own(place));
    go_on(f, now);
}
/* Whatever runs next belongs to the call at PLACE, or to no call that was seen. */
void pl_profile_at(Pl *p, uint64_t place) {
    struct PlProfile *f = p->profiler;
    if (f->current != own(place)) {
        uint64_t now = account(p);
        f->current = own(place);
        go_on(f, now);
    }
}

/* A thread that the scheduler has put aside spends nothing. An engine runs on behalf of
 * the thread that asked it. */
static bool in_thread(const Pl *p) {
    return pl_running_thread(p) == p->profiler->thread;
}
void pl_profile_switch(Pl *p) {
    struct PlProfile *f = p->profiler;
    bool running = f->on && in_thread(p);
    if (running == f->running)
        return;
    if (f->running)
        go_on(f, account(p));
    f->running = running;
    f->held = held(p);
    f->collections = collections(p);
    f->last = clock_ns(f);
}

static void forget(struct PlProfile *f) {
    f->callee_count = f->pair_count = 0;
    cetta_u64_index_free(&f->callee_index);
    cetta_u64_index_free(&f->pair_index);
    memset(f->total, 0, sizeof(f->total));
    f->moves = f->overhead = f->reclaimed = 0;
    f->current = 0;
    /* What calls without being seen itself. */
    (void)pair(f, callee(f, NULL, "<spontaneous>", UINT_MAX), 0);
}
static struct PlProfile *profile(Pl *p) {
    if (!p->profiler) {
        if (!(p->profiler = calloc(1, sizeof(*p->profiler))))
            pl_exhausted();
        forget(p->profiler);
    }
    return p->profiler;
}
void pl_free_profile(Pl *p) {
    if (!p->profiler)
        return;
    free(p->profiler->callees);
    free(p->profiler->pairs);
    cetta_u64_index_free(&p->profiler->callee_index);
    cetta_u64_index_free(&p->profiler->pair_index);
    free(p->profiler);
    p->profiler = NULL;
}

static void stop(Pl *p) {
    struct PlProfile *f = p->profiler;
    go_on(f, account(p));
    /* Calls that are still open have come this far. */
    for (size_t i = 0; i < f->pair_count; ++i)
        for (f->pairs[i].span.depth = !!f->pairs[i].span.depth; f->pairs[i].span.depth;)
            close_span(f, &f->pairs[i].span);
    for (size_t i = 0; i < f->callee_count; ++i)
        for (f->callees[i].span.depth = !!f->callees[i].span.depth; f->callees[i].span.depth;)
            close_span(f, &f->callees[i].span);
    f->on = f->running = false;
    p->run.profiled = false;
    p->run.tracing = p->run.traced;
    p->debug = p->run.debugged;
}
static void start(Pl *p, bool wall) {
    struct PlProfile *f = p->profiler;
    f->wall = wall;
    f->on = f->running = true;
    f->thread = pl_running_thread(p);
    f->current = 0;
    f->held = held(p);
    f->collections = collections(p);
    p->run.traced = p->run.tracing;
    p->run.debugged = p->debug;
    p->run.profiled = p->run.tracing = p->debug = true;
    f->last = clock_ns(f);
}
/* profiler(-Old, +New): false, cputime or walltime */
static bool profiler(Pl *p, const PlCall *call) {
    struct PlProfile *f = profile(p);
    if (!meet(p, call->args[0], pl_symbol_atom(p, !f->on ? "false" : f->wall ? "walltime" : "cputime")))
        return false;
    const Atom *new = pl_value(p, call->args[1]);
    if (new->kind != ATOM_SYMBOL)
        return new->kind == ATOM_VAR ? pl_instantiation(p) : pl_atom_type(p, "atom", call->args[1]);
    bool wall = pl_has(new, "walltime", 0), on = wall || pl_has(new, "cputime", 0) || pl_has(new, "true", 0);
    if (!on && !pl_has(new, "false", 0))
        return pl_atom_domain(p, "profile_status", call->args[1]);
    if (f->on && !in_thread(p))
        return pl_atom_permission(p, "profile", "thread", pl_thread_self(p)) ||
               pl_because(p, "another thread is being profiled");
    if (f->on && (!on || wall != f->wall))
        stop(p);
    if (on && !f->on)
        start(p, wall);
    return true;
}
static bool reset_profiler(Pl *p, const PlCall *call) {
    (void)call;
    if (p->profiler && p->profiler->on)
        stop(p);
    if (p->profiler)
        forget(p->profiler);
    return true;
}

static Atom *number(Pl *p, uint64_t n) {
    return pl_integer_atom(p, (int64_t)n);
}
static Atom *measures(Pl *p, const uint64_t *of) {
    return pl_term(p, "m", number(p, of[TIME]), number(p, of[ALLOCATED]), number(p, of[DISCARDED]));
}
static Atom *indicator(Pl *p, const Callee *c) {
    if (c->arity == UINT_MAX)
        return pl_symbol_atom(p, c->name);
    Atom *plain = pl_term(p, "/", pl_symbol_atom(p, c->name), number(p, c->arity));
    return pl_term(p, ":", pl_module_atom(p, c->module), plain);
}
/* '$profile'(-Summary, -Predicates, -Pairs): s(Clock,Ports,Overhead,Collections,Reclaimed,Total),
 * a list of p(Predicate,Inclusive), and one of c(Caller,Callee,Calls,Redos,Exits,Self,Inclusive)
 * in which these two are numbers of the first list from 1 on. */
static bool profile_data(Pl *p, const PlCall *call) {
    struct PlProfile *f = profile(p);
    if (f->on)
        return pl_atom_permission(p, "read", "profile", pl_thread_self(p));
    Atom **items = pl_raw(&p->scratch, (f->callee_count + f->pair_count + 1) * sizeof(*items));
    for (size_t i = 0; i < f->callee_count; ++i)
        items[i] = pl_term(p, "p", indicator(p, &f->callees[i]), measures(p, f->callees[i].span.sum));
    Atom *callees = pl_atom_list(p, items, f->callee_count, NULL);
    for (size_t i = 1; i < f->pair_count; ++i) {
        const Pair *e = &f->pairs[i];
        items[i] = pl_term(p, "c", number(p, e->caller + 1), number(p, e->callee + 1), number(p, e->calls),
                           number(p, e->redos), number(p, e->exits), measures(p, e->self),
                           measures(p, e->span.sum));
    }
    Atom *pairs = pl_atom_list(p, items + 1, f->pair_count - 1, NULL);
    Atom *summary = pl_term(p, "s", pl_symbol_atom(p, f->wall ? "wall" : "cpu"), number(p, f->moves),
                            number(p, f->overhead), number(p, f->reclaimed), measures(p, f->total));
    return meet(p, call->args[0], summary) && meet(p, call->args[1], callees) && meet(p, call->args[2], pairs);
}

const PlSignature pl_profile_operations[] = {
    {"profiler", 2, PL_PAUSES, .holds = profiler},
    {"reset_profiler", 0, PL_PAUSES, .holds = reset_profiler},
    {"$profile", 3, PL_COMMAND, .holds = profile_data},
    {0}};
