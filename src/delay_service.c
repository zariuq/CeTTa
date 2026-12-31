#include "delay_service.h"

#include <stdlib.h>
#include <string.h>

typedef enum {
    DELAY_UNDO_SUSPEND = 1,
    DELAY_UNDO_WAKE,
    DELAY_UNDO_TAKE,
    DELAY_UNDO_WITHDRAW,
    DELAY_UNDO_UNWATCH,
    DELAY_UNDO_REVISE,
    DELAY_UNDO_CALL,   /* a cell stays where it is and has a place in the queue */
    DELAY_UNDO_FOUND,  /* there is something for the client to bind */
    DELAY_UNDO_GIVEN,  /* and it has been taken */
    DELAY_UNDO_BOUND,  /* the variable of a cell has the value that is left */
    DELAY_UNDO_PENDING, /* a law that has to wait for its turn */
    DELAY_UNDO_RESUMED, /* so many of them have had one */
    DELAY_UNDO_HELD,    /* the client holds the laws, or lets them go */
} DelayUndoKind;

typedef struct {
    CettaDelayMark mark;
    uint64_t kind : 4, goal : 60;
} DelayUndo;

/* A variable of some goal or cell. The watches on it form a chain, the newest
 * first. A record that is woken or withdrawn takes its watches out, and puts
 * them back when that is undone. Changes are undone in the reverse order, so
 * the neighbours that a watch had are its neighbours again. */
typedef struct {
    VarId var;
    size_t next;   /* in its bucket, plus one */
    size_t newest; /* watch, plus one */
    size_t cell;   /* plus one */
} DelayVariable;

typedef struct {
    size_t variable, goal;
    size_t newer, older; /* on the same variable, plus one */
    uint8_t views;
    bool dropped; /* by unwatch: it is in no chain */
} DelayWatch;

/* A law and the record of the cell for each of its places. */
typedef struct CettaDelayLaw {
    CettaLaw law;
    size_t cells[];
} DelayLaw;

typedef struct {
    CettaDelayGoal goal;
    ArenaMark storage;
    size_t first_watch, first_variable;
    /* Its watch records: one per variable while it waits, none when it was
     * queued at once. */
    size_t watch_count;
    /* Where the log has its latest revision, plus one. */
    size_t revision;
    /* During a run: the set of a cell that is not in the record yet, how often
     * it has moved since the time MOVED_IN, and whether a law has a place in
     * the queue. */
    const CettaIntegerSet *now;
    uint64_t moved_in;
    size_t moves;
    bool queued;
    /* The variable of this cell is bound to its last value. */
    bool bound;
} DelayGoalRecord;

/* An edit retains a replaced payload or the positions of one removed
 * watch. Its variable can occur more than once in the retained list. */
typedef struct DelayEdit {
    struct DelayEdit *previous;
    ArenaMark storage;
    union {
        const void *payload;
        struct { size_t watch, count; };
    };
    bool inherited;
    CettaDelayMark since;
    uint64_t serial;
    size_t positions[];
} DelayEdit;

typedef struct {
    size_t *items, head, len, cap;
} DelayQueue;

/* One run of the propagation. Its sets lie in an area of their own. As soon as
 * more than LIMIT is in use there, the current ones move to the other area, so
 * a chase of any length needs room for one set of each cell. The run ends in
 * the records with one revision for each cell, or with nothing at all. */
typedef struct {
    Arena area[2];
    unsigned in;
    size_t limit;
    size_t *moved, moved_len, moved_cap; /* cells with a new set */
    DelayQueue left;                     /* cells that a law has left */
    DelayQueue found;                    /* cells with one value left, or two that are one */
    size_t *laws, first, waiting, room;  /* a ring: each law is in it once at most */
    uint64_t time;                       /* of the last change that is no part of a chase */
    size_t movers;                       /* unbounded cells that have moved since then */
    size_t bound;                        /* the cell, plus one, that the client has just bound */
    bool quiet;                          /* no law with an unknown has a turn */
} DelayRun;
enum { RUN_AREA = 1 << 16 };

struct CettaDelayService {
    CettaDelayOwnerOps owner_ops;
    void *owner;
    Arena arena;
    Arena turn; /* what is computed in one call */
    DelayGoalRecord *goals;
    size_t goal_len, goal_cap;
    DelayWatch *watches;
    size_t watch_len, watch_cap;
    DelayVariable *variables;
    size_t variable_len, variable_cap;
    size_t *buckets, bucket_cap;
    uint64_t changes; /* so many serial numbers have been given */
    size_t suspended, kept; /* the records that wait, and those left by shed() */
    DelayQueue woken, found;
    DelayQueue pending; /* laws that wait for the next run */
    bool held;
    VarId (*fresh)(void *client); /* a new variable, or NULL for any name */
    void *client;
    size_t slice;       /* so many looks at most in one run, or 0 for all */
    DelayRun run;
    DelayUndo *log;
    size_t log_len, log_cap;
    DelayEdit *edits;
};

void cetta_delay_service_storage_census(const CettaDelayService *service,
        CettaStorageCensus *census) {
    if (!service || !cetta_storage_object(census, service, sizeof(*service), CETTA_STORAGE_BLOCK)) return;
    if (service->goal_len > service->goal_cap || service->watch_len > service->watch_cap ||
        service->variable_len > service->variable_cap || service->log_len > service->log_cap ||
        service->woken.len > service->woken.cap || service->found.len > service->found.cap ||
        service->pending.len > service->pending.cap ||
        service->run.moved_len > service->run.moved_cap ||
        service->run.left.len > service->run.left.cap ||
        service->run.found.len > service->run.found.cap ||
        service->run.waiting > service->run.room) {
        cetta_storage_refuse(census, "DelayStorageShape"); return;
    }
    arena_storage_census(&service->arena, census);
    arena_storage_census(&service->turn, census);
    cetta_storage_array(census, service->goals, service->goal_cap, sizeof(*service->goals), 0u);
    cetta_storage_array(census, service->watches, service->watch_cap, sizeof(*service->watches), 0u);
    cetta_storage_array(census, service->variables, service->variable_cap, sizeof(*service->variables), 0u);
    cetta_storage_array(census, service->buckets, service->bucket_cap, sizeof(*service->buckets), 0u);
    cetta_storage_array(census, service->woken.items, service->woken.cap, sizeof(*service->woken.items), 0u);
    cetta_storage_array(census, service->found.items, service->found.cap, sizeof(*service->found.items), 0u);
    cetta_storage_array(census, service->pending.items, service->pending.cap, sizeof(*service->pending.items), 0u);
    cetta_storage_array(census, service->log, service->log_cap, sizeof(*service->log), 0u);
    /* What the last run has left for the next one. */
    arena_storage_census(&service->run.area[0], census);
    arena_storage_census(&service->run.area[1], census);
    cetta_storage_array(census, service->run.moved, service->run.moved_cap, sizeof(*service->run.moved), 0u);
    cetta_storage_array(census, service->run.left.items, service->run.left.cap, sizeof(*service->run.left.items), 0u);
    cetta_storage_array(census, service->run.found.items, service->run.found.cap, sizeof(*service->run.found.items), 0u);
    cetta_storage_array(census, service->run.laws, service->run.room, sizeof(*service->run.laws), 0u);
    if (service->owner) cetta_storage_refuse(census, "OpaqueDelayedSolver");
}

static bool delay_grow(void **items, size_t *cap, size_t need, size_t size) {
    if (need <= *cap)
        return true;
    size_t next = *cap ? *cap : 8u;
    while (next < need) {
        if (next > SIZE_MAX / 2u)
            return false;
        next *= 2u;
    }
    if (next > SIZE_MAX / size)
        return false;
    void *grown = cetta_realloc(*items, size * next);
    if (!grown)
        return false;
    *items = grown;
    *cap = next;
    return true;
}
static bool queue_room(DelayQueue *q, size_t more) {
    return more <= SIZE_MAX - q->len &&
           delay_grow((void **)&q->items, &q->cap, q->len + more, sizeof(*q->items));
}
/* There is always room for one more entry for each thing that was found, so that
 * the client can take it without a refusal. */
static bool log_room(CettaDelayService *s, size_t more) {
    size_t need;
    return !__builtin_add_overflow(s->log_len + (s->found.len - s->found.head) / 2u, more, &need) &&
           delay_grow((void **)&s->log, &s->log_cap, need, sizeof(*s->log));
}
/* There is room in the log. */
static void note(CettaDelayService *s, DelayUndoKind kind, CettaDelayMark mark, size_t goal) {
    s->log[s->log_len++] = (DelayUndo){.mark = mark, .kind = kind, .goal = goal};
}
static bool delay_log(CettaDelayService *s, DelayUndoKind kind, CettaDelayMark mark, size_t goal) {
    if (!log_room(s, 1u))
        return false;
    note(s, kind, mark, goal);
    return true;
}

/* Whoever sees one of these takes part in the propagation: it reads what is known
 * about its variables, and hears of a value from the cell if there is one. */
enum { KNOWLEDGE = CETTA_SEES_LOW | CETTA_SEES_HIGH | CETTA_SEES_ANY | CETTA_SEES_ONE };

/* ---- Variables and their chains ---- */

static size_t delay_bucket(VarId var, size_t cap) {
    uint64_t h = var_id_mix(var) * 0x9E3779B97F4A7C15ull;
    return (size_t)(h >> 32 ^ h) & (cap - 1u);
}
static bool delay_rehash(CettaDelayService *s, size_t cap) {
    size_t *buckets = cap <= SIZE_MAX / sizeof(*buckets) ? cetta_malloc(sizeof(*buckets) * cap) : NULL;
    if (!buckets)
        return false;
    memset(buckets, 0, sizeof(*buckets) * cap);
    /* The newest variable is the first in its bucket, where it is removed. */
    for (size_t i = 0u; i < s->variable_len; i++) {
        size_t bucket = delay_bucket(s->variables[i].var, cap);
        s->variables[i].next = buckets[bucket];
        buckets[bucket] = i + 1u;
    }
    free(s->buckets);
    s->buckets = buckets;
    s->bucket_cap = cap;
    return true;
}
/* The record of VAR plus one, or 0. */
static size_t variable_at(const CettaDelayService *s, VarId var) {
    size_t at = s->buckets[delay_bucket(var, s->bucket_cap)];
    while (at && !var_id_eq(s->variables[at - 1u].var, var))
        at = s->variables[at - 1u].next;
    return at;
}
/* There is room for a new one. */
static size_t variable_for(CettaDelayService *s, VarId var) {
    size_t at = variable_at(s, var);
    if (at)
        return at - 1u;
    size_t *bucket = &s->buckets[delay_bucket(var, s->bucket_cap)];
    s->variables[s->variable_len] = (DelayVariable){.var = var, .next = *bucket};
    *bucket = ++s->variable_len;
    return s->variable_len - 1u;
}
static void drop_variables(CettaDelayService *s, size_t len) {
    while (s->variable_len > len) {
        const DelayVariable *v = &s->variables[--s->variable_len];
        s->buckets[delay_bucket(v->var, s->bucket_cap)] = v->next;
    }
}

static void delay_unlink(CettaDelayService *s, size_t at) {
    DelayWatch *w = &s->watches[at];
    if (w->newer)
        s->watches[w->newer - 1u].older = w->older;
    else
        s->variables[w->variable].newest = w->older;
    if (w->older)
        s->watches[w->older - 1u].newer = w->newer;
}
static void delay_relink(CettaDelayService *s, size_t at) {
    DelayWatch *w = &s->watches[at];
    if (w->newer)
        s->watches[w->newer - 1u].older = at + 1u;
    else
        s->variables[w->variable].newest = at + 1u;
    if (w->older)
        s->watches[w->older - 1u].newer = at + 1u;
}
/* A record leaves the chains, and with it the knowledge that it holds. */
static void leave(CettaDelayService *s, size_t goal) {
    DelayGoalRecord *r = &s->goals[goal];
    r->goal.suspended = false;
    s->suspended--;
    for (size_t w = 0u; w < r->watch_count; w++)
        if (!s->watches[r->first_watch + w].dropped)
            delay_unlink(s, r->first_watch + w);
    if (r->goal.client == CETTA_DELAY_CLIENT_SET)
        s->variables[s->watches[r->first_watch].variable].cell = 0u;
}
static void come_back(CettaDelayService *s, size_t goal) {
    DelayGoalRecord *r = &s->goals[goal];
    r->goal.suspended = true;
    s->suspended++;
    for (size_t w = r->watch_count; w > 0u; w--)
        if (!s->watches[r->first_watch + w - 1u].dropped)
            delay_relink(s, r->first_watch + w - 1u);
    if (r->goal.client == CETTA_DELAY_CLIENT_SET)
        s->variables[s->watches[r->first_watch].variable].cell = goal + 1u;
}

/* ---- The service ---- */

CettaDelayService *cetta_delay_service_new(void) {
    CettaDelayService *service = cetta_malloc(sizeof(*service));
    if (!service)
        return NULL;
    *service = (CettaDelayService){0};
    arena_init_detached(&service->arena);
    arena_init_detached(&service->turn);
    arena_init_detached(&service->run.area[0]);
    arena_init_detached(&service->run.area[1]);
    service->run.limit = RUN_AREA;
    service->run.time = 1u;
    arena_set_block_capacity(&service->arena, 4096u);
    arena_set_block_capacity(&service->turn, 4096u);
    if (!delay_rehash(service, 64u)) {
        cetta_delay_service_free(service);
        return NULL;
    }
    return service;
}

void cetta_delay_service_free(CettaDelayService *service) {
    if (!service)
        return;
    if (service->owner)
        service->owner_ops.free(service->owner);
    arena_free(&service->arena);
    arena_free(&service->turn);
    arena_free(&service->run.area[0]);
    arena_free(&service->run.area[1]);
    free(service->run.moved);
    free(service->run.found.items);
    free(service->run.left.items);
    free(service->run.laws);
    free(service->goals);
    free(service->watches);
    free(service->variables);
    free(service->buckets);
    free(service->woken.items);
    free(service->found.items);
    free(service->pending.items);
    free(service->log);
    free(service);
}

bool cetta_delay_owner_install(CettaDelayService *service,
                               const CettaDelayOwnerOps *ops, void *state) {
    if (!service || service->owner || !ops || !state ||
        ops->client != CETTA_DELAY_CLIENT_PROLOG || !ops->clone || !ops->free || !ops->detach ||
        !ops->frontier || !ops->rollback || !ops->commit || !ops->rebase || !ops->watches ||
        !ops->bound || !ops->withdraw || !ops->reset || !ops->pending || !ops->sync ||
        !ops->roots || !ops->goals)
        return false;
    service->owner_ops = *ops;
    service->owner = state;
    return true;
}

void *cetta_delay_owner(const CettaDelayService *service, CettaDelayClient client) {
    return service && service->owner && service->owner_ops.client == client
        ? service->owner : NULL;
}

bool cetta_delay_holds(const CettaDelayService *service) {
    return service && (service->owner || service->suspended ||
                        service->woken.head < service->woken.len);
}

bool cetta_delay_owner_detach(const CettaDelayService *service) {
    return !service || !service->owner || service->owner_ops.detach(service->owner);
}

bool cetta_delay_owner_frontier(const CettaDelayService *service,
                                const uint32_t *kept, uint32_t count) {
    return !service || !service->owner ||
           service->owner_ops.frontier(service->owner, kept, count);
}

bool cetta_delay_owner_pending(const CettaDelayService *service) {
    return service && service->owner &&
           service->owner_ops.pending(service->owner);
}

CettaDelaySyncStatus cetta_delay_owner_sync(
    CettaDelayService *service, uint32_t mark, const Bindings *bindings, Arena *arena,
    Bindings *delta, Atom **raised) {
    if (!bindings || !arena || !delta || !raised)
        return CETTA_DELAY_SYNC_CAPACITY;
    *raised = NULL;
    if (!cetta_delay_owner_pending(service))
        return CETTA_DELAY_SYNC_READY;
    CettaDelaySyncStatus result = service->owner_ops.sync(
        service->owner, mark, bindings, arena, delta, raised);
    if ((result == CETTA_DELAY_SYNC_RAISED && !*raised) ||
        (result == CETTA_DELAY_SYNC_READY &&
         cetta_delay_owner_pending(service)))
        return CETTA_DELAY_SYNC_CAPACITY;
    return result;
}

bool cetta_delay_visit_owned_roots(
    const CettaDelayService *service,
    bool (*visit)(void *context, Atom *root), void *context) {
    return !service || !service->owner ||
           service->owner_ops.roots(service->owner, visit, context);
}

bool cetta_delay_watching(const CettaDelayService *service) {
    /* An owner may watch variables even when no serialized goal exists. */
    return service && (service->suspended > 0u || service->owner);
}

bool cetta_delay_serialized(const CettaDelayService *service) {
    return service && service->suspended > 0u;
}

bool cetta_delay_concerns(const CettaDelayService *service, VarId var) {
    if (!cetta_delay_watching(service))
        return false;
    if (service->owner && service->owner_ops.watches(service->owner, var))
        return true;
    size_t at = variable_at(service, var);
    return at && service->variables[at - 1u].newest;
}

bool cetta_delay_watches(const CettaDelayService *service, VarId var) {
    if (!cetta_delay_watching(service))
        return false;
    if (service->owner && service->owner_ops.watches(service->owner, var))
        return true;
    size_t at = variable_at(service, var);
    bool cell = at && service->variables[at - 1u].cell;
    for (size_t w = at ? service->variables[at - 1u].newest : 0u; w; w = service->watches[w - 1u].older) {
        const DelayWatch *watch = &service->watches[w - 1u];
        if ((watch->views & CETTA_SEES_BINDING) && !(cell && (watch->views & KNOWLEDGE)) &&
            service->goals[watch->goal].goal.client < CETTA_DELAY_CLIENT_SET)
            return true;
    }
    return false;
}

/* A live goal outside this term remains the caller's responsibility.
 * Stop on the first watched variable. No transitive copy is needed. */
typedef struct {
    const CettaDelayService *service;
    bool failed;
} DelayObservation;

static bool delay_on_leaf(const Atom *x, void *context) {
    DelayObservation *test = context;
    if (x->kind != ATOM_VAR || !cetta_delay_concerns(test->service, x->var_id))
        return false;
    /* A retained solver can still track an identity after discharging
     * its last actual obligation. */
    if (!test->service->owner)
        return true;
    uint32_t count = cetta_delay_goals_on(test->service, x->var_id, NULL, 0);
    test->failed = count == UINT32_MAX;
    return count != 0;
}

bool cetta_delay_touches(const CettaDelayService *service, const Atom *term,
                         bool *touches) {
    DelayObservation test = {.service = service};
    bool complete = true;
    *touches = term && cetta_delay_watching(service) && atom_has_vars(term) &&
        atom_graph_any_checked(term, delay_on_leaf, atom_is_closed, &test, SIZE_MAX, &complete);
    return complete && !test.failed;
}

/* ---- Records ---- */

/* A set, a law or the client's goal in the memory of the service. NULL: there
 * is none left. */
static const void *payload_copy(CettaDelayService *s, const CettaDelayGoal *g) {
    CettaIntegers n = {&s->arena, false};
    if (g->client < CETTA_DELAY_CLIENT_SET)
        return atom_deep_copy(&s->arena, g->goal);
    if (g->client == CETTA_DELAY_CLIENT_SET) {
        const CettaIntegerSet *set = cetta_set_copy(&n, g->set);
        return n.failed ? NULL : set;
    }
    DelayLaw *law = arena_alloc(&s->arena, sizeof(*law) + g->law->law.count * sizeof(law->cells[0]));
    if (!law || !cetta_law_copy(&n, &g->law->law, &law->law))
        return NULL;
    memcpy(law->cells, g->law->cells, g->law->law.count * sizeof(law->cells[0]));
    return law;
}
static void payload_set(CettaDelayGoal *g, const void *payload) {
    if (g->client == CETTA_DELAY_CLIENT_SET)
        g->set = payload;
    else if (g->client == CETTA_DELAY_CLIENT_LAW)
        g->law = payload;
    else
        g->goal = (Atom *)payload;
}
static const void *payload_of(const CettaDelayGoal *g) {
    return g->client == CETTA_DELAY_CLIENT_SET ? (const void *)g->set
         : g->client == CETTA_DELAY_CLIENT_LAW ? (const void *)g->law : g->goal;
}

/* A copy of G is a new record. It waits, or it is QUEUED at once. */
static bool enter(CettaDelayService *s, CettaDelayMark mark, const CettaDelayGoal *g, bool queued) {
    size_t n = g->var_len, most = queued ? 0u : n;
    if (!payload_of(g) || (n && !g->vars) || n > SIZE_MAX - s->watch_len || n > SIZE_MAX - s->variable_len ||
        !delay_grow((void **)&s->goals, &s->goal_cap, s->goal_len + 1u, sizeof(*s->goals)) ||
        !delay_grow((void **)&s->watches, &s->watch_cap, s->watch_len + most, sizeof(*s->watches)) ||
        !delay_grow((void **)&s->variables, &s->variable_cap, s->variable_len + most, sizeof(*s->variables)) ||
        !queue_room(&s->woken, 1u) || !log_room(s, 2u))
        return false;
    /* Reserve for the whole component, including a large first batch.
     * One doubling per call would leave its bucket chains growing with the
     * batch and make goal-local membership construction quadratic. */
    size_t cap = s->bucket_cap;
    while (cap / 2u < s->variable_len + most) {
        if (cap > SIZE_MAX / 2u)
            return false;
        cap *= 2u;
    }
    if (cap != s->bucket_cap && !delay_rehash(s, cap))
        return false;
    ArenaMark storage = arena_mark(&s->arena);
    const void *payload = payload_copy(s, g);
    VarId *vars = n && payload ? arena_alloc(&s->arena, sizeof(*vars) * n) : NULL;
    if (!payload || (n && !vars)) {
        arena_reset(&s->arena, storage);
        return false;
    }
    if (n)
        memcpy(vars, g->vars, sizeof(*vars) * n);
    size_t index = s->goal_len++;
    DelayGoalRecord *r = &s->goals[index];
    *r = (DelayGoalRecord){.goal = *g, .storage = storage, .first_watch = s->watch_len,
                           .first_variable = s->variable_len};
    r->goal.vars = vars;
    r->goal.since = mark;
    r->goal.serial = ++s->changes;
    r->goal.suspended = !queued;
    payload_set(&r->goal, payload);
    note(s, DELAY_UNDO_SUSPEND, mark, index);
    if (queued) {
        note(s, DELAY_UNDO_WAKE, mark, index);
        s->woken.items[s->woken.len++] = index;
        return true;
    }
    for (size_t i = 0u; i < n; i++) {
        size_t v = variable_for(s, vars[i]), newest = s->variables[v].newest;
        /* The retained variable list preserves sharing and occurrences. One
         * change wakes the goal once, so it has one watch on a variable. */
        if (newest && s->watches[newest - 1u].goal == index)
            continue;
        size_t at = s->watch_len++;
        /* A law has its own views of each place. */
        s->watches[at] = (DelayWatch){.variable = v, .goal = index, .older = newest,
            .views = g->client == CETTA_DELAY_CLIENT_LAW ? cetta_law_views(&g->law->law, i) : g->views};
        delay_relink(s, at);
        r->watch_count++;
    }
    s->suspended++;
    if (g->client == CETTA_DELAY_CLIENT_SET)
        s->variables[s->watches[r->first_watch].variable].cell = index + 1u;
    return true;
}

bool cetta_delay_observe(CettaDelayService *service, CettaDelayMark mark, CettaDelayClient client,
                         Atom *goal, const VarId *vars, size_t var_len, unsigned views) {
    return service && enter(service, mark, &(CettaDelayGoal){.client = client, .goal = goal,
                                .vars = (VarId *)vars, .var_len = var_len, .views = views}, false);
}
bool cetta_delay_suspend(CettaDelayService *service, CettaDelayMark mark, CettaDelayClient client,
                         Atom *goal, const VarId *vars, size_t var_len, bool bound_now) {
    return service && enter(service, mark, &(CettaDelayGoal){.client = client, .goal = goal,
                                .vars = (VarId *)vars, .var_len = var_len, .views = CETTA_SEES_BINDING},
                            bound_now);
}

/* ---- Waking ---- */

enum { EVERYONE = -1 };
/* The records that wait for the variable V and see one of EVENTS, the newest
 * first, are written behind the end of the queue. SELECT can leave some out. */
static bool gather(CettaDelayService *s, size_t v, int events, CettaDelaySelect select, void *context,
                   size_t *count) {
    *count = 0u;
    for (size_t w = s->variables[v].newest; w; w = s->watches[w - 1u].older) {
        const DelayWatch *watch = &s->watches[w - 1u];
        if ((events != EVERYONE && !(watch->views & events)) ||
            (select && !select(context, &s->goals[watch->goal].goal)))
            continue;
        if (!queue_room(&s->woken, *count + 1u))
            return false;
        s->woken.items[s->woken.len + (*count)++] = watch->goal;
    }
    return true;
}
/* What was gathered is queued, the oldest first. Remove a batch in index order,
 * newest first. Rolling it back restores the oldest first. A cell keeps its
 * place, since what it knows goes on to hold. */
static bool wake(CettaDelayService *s, CettaDelayMark mark, size_t count) {
    if (!log_room(s, count))
        return false;
    size_t *woken = s->woken.items + s->woken.len;
    for (size_t i = 0u; i < count; i++) {
        bool cell = s->goals[woken[i]].goal.client == CETTA_DELAY_CLIENT_SET;
        note(s, cell ? DELAY_UNDO_CALL : DELAY_UNDO_WAKE, mark, woken[i]);
        if (!cell)
            leave(s, woken[i]);
    }
    for (size_t low = 0u, high = count; low + 1u < high; low++, high--) {
        size_t held = woken[low];
        woken[low] = woken[high - 1u];
        woken[high - 1u] = held;
    }
    s->woken.len += count;
    return true;
}

static bool a_law(void *unused, const CettaDelayGoal *g) {
    (void)unused;
    return g->client == CETTA_DELAY_CLIENT_LAW;
}
static bool not_a_law(void *unused, const CettaDelayGoal *g) {
    return !a_law(unused, g);
}
bool cetta_delay_notify(CettaDelayService *service, CettaDelayMark mark, VarId var,
                        CettaDelaySelect select, void *context) {
    size_t at = service ? variable_at(service, var) : 0u, count;
    return !at || (gather(service, at - 1u, EVERYONE, select, context, &count) && wake(service, mark, count));
}

bool cetta_delay_has_woken(const CettaDelayService *service) {
    return service && service->woken.head < service->woken.len;
}

size_t cetta_delay_queued(const CettaDelayService *service) {
    return service ? service->woken.len - service->woken.head : 0u;
}

bool cetta_delay_take_woken(CettaDelayService *service, CettaDelayMark mark, CettaDelayGoal *goal) {
    if (!cetta_delay_has_woken(service))
        return false;
    size_t index = service->woken.items[service->woken.head];
    if (!delay_log(service, DELAY_UNDO_TAKE, mark, index))
        return false;
    service->woken.head++;
    *goal = service->goals[index].goal;
    return true;
}

/* ---- Changes of one record ---- */

static bool withdraw_one(CettaDelayService *s, CettaDelayMark mark, size_t index) {
    if (!delay_log(s, DELAY_UNDO_WITHDRAW, mark, index))
        return false;
    leave(s, index);
    return true;
}

/* A cell whose variable is bound serves only the laws that read it. When the last
 * of them has gone, it goes as well, and nothing is left of a constraint that has
 * been decided. */
static bool retire(CettaDelayService *s, CettaDelayMark mark, size_t cell) {
    const DelayGoalRecord *r = &s->goals[cell];
    const DelayVariable *v = &s->variables[s->watches[r->first_watch].variable];
    return !r->bound || !r->goal.suspended || v->newest != r->first_watch + 1u || s->watches[r->first_watch].older ||
           withdraw_one(s, mark, cell);
}
static bool leave_cells(CettaDelayService *s, const DelayLaw *l) {
    DelayQueue *left = &s->run.left;
    if (!queue_room(left, l->law.count))
        return false;
    for (size_t i = 0u; i < l->law.count; i++)
        left->items[left->len++] = l->cells[i];
    return true;
}
static bool retire_left(CettaDelayService *s, CettaDelayMark mark) {
    bool ok = true;
    for (size_t i = 0u; i < s->run.left.len && ok; i++)
        ok = retire(s, mark, s->run.left.items[i]);
    s->run.left.len = 0u;
    return ok;
}

/* Several changes at one mark are undone together. The log then has the
 * payload from before this mark already. */
static bool revised_at(const CettaDelayService *s, CettaDelayMark mark, size_t index) {
    size_t at = s->goals[index].revision;
    const DelayUndo *undo = at && at <= s->log_len ? &s->log[at - 1u] : NULL;
    return undo && undo->kind == DELAY_UNDO_REVISE && undo->goal == index && undo->mark == mark;
}
static bool revise_one(CettaDelayService *s, CettaDelayMark mark, size_t index, const void *payload) {
    CettaDelayGoal *g = &s->goals[index].goal, next = *g;
    ArenaMark before = arena_mark(&s->arena);
    payload_set(&next, payload);
    const void *owned = payload_copy(s, &next);
    if (!owned)
        return false;
    if (!revised_at(s, mark, index)) {
        DelayEdit *edit = log_room(s, 1u) ? arena_alloc(&s->arena, sizeof(*edit)) : NULL;
        if (!edit) {
            arena_reset(&s->arena, before);
            return false;
        }
        *edit = (DelayEdit){.previous = s->edits, .storage = before, .payload = payload_of(g),
                            .inherited = g->inherited, .since = g->since, .serial = g->serial};
        s->edits = edit;
        note(s, DELAY_UNDO_REVISE, mark, index);
        s->goals[index].revision = s->log_len;
    }
    payload_set(g, owned);
    g->inherited = false;
    g->since = mark;
    g->serial = ++s->changes;
    return true;
}

bool cetta_delay_revise(CettaDelayService *s, CettaDelayMark mark, VarId var,
                        const CettaDelayGoal *current, Atom *payload) {
    size_t at = s && current ? variable_at(s, var) : 0u;
    for (size_t w = at ? s->variables[at - 1u].newest : 0u; w; w = s->watches[w - 1u].older) {
        size_t index = s->watches[w - 1u].goal;
        if (&s->goals[index].goal == current)
            return payload ? revise_one(s, mark, index, payload) : withdraw_one(s, mark, index);
    }
    return false;
}

static bool is_known(void *unused, const CettaDelayGoal *g) {
    (void)unused;
    return g->client >= CETTA_DELAY_CLIENT_SET;
}
static bool withdraw_all(CettaDelayService *s, CettaDelayMark mark, VarId var, CettaDelaySelect select) {
    size_t at = variable_at(s, var), count = 0u;
    if (at && !gather(s, at - 1u, EVERYONE, select, NULL, &count))
        return false;
    /* The gathered goals sit past the queue's end, which does not move. */
    for (size_t i = 0u; i < count; i++) {
        size_t index = s->woken.items[s->woken.len + i];
        const CettaDelayGoal *g = &s->goals[index].goal;
        if (!withdraw_one(s, mark, index) || (a_law(NULL, g) && !leave_cells(s, g->law)))
            return false;
    }
    return retire_left(s, mark);
}
bool cetta_delay_withdraw(CettaDelayService *service, CettaDelayMark mark, VarId var) {
    if (!cetta_delay_watching(service))
        return true;
    if (service->owner && service->owner_ops.watches(service->owner, var) &&
        !service->owner_ops.withdraw(service->owner, (uint32_t)mark, var))
        return false;
    return withdraw_all(service, mark, var, NULL);
}
bool cetta_delay_forget(CettaDelayService *service, CettaDelayMark mark, VarId var) {
    return !service || withdraw_all(service, mark, var, is_known);
}

static bool unwatch_one(CettaDelayService *s, CettaDelayMark mark, size_t index, VarId var) {
    DelayGoalRecord *record = &s->goals[index];
    CettaDelayGoal *g = &record->goal;
    size_t matches = 0;
    for (size_t j = 0; j < g->var_len; ++j)
        matches += var_id_eq(g->vars[j], var);
    if (matches == g->var_len)
        return withdraw_one(s, mark, index);
    size_t v = variable_at(s, var) - 1u, at = record->first_watch;
    while (s->watches[at].variable != v)
        ++at;
    size_t bytes = sizeof(DelayEdit) + matches * sizeof(size_t);
    ArenaMark before = arena_mark(&s->arena);
    DelayEdit *edit = log_room(s, 1u) ? arena_alloc(&s->arena, bytes) : NULL;
    if (!edit)
        return false;
    note(s, DELAY_UNDO_UNWATCH, mark, index);
    *edit = (DelayEdit){.previous = s->edits, .storage = before, .watch = at, .count = 0,
                        .inherited = g->inherited};
    s->edits = edit;
    g->inherited = false;
    size_t kept = 0;
    for (size_t j = 0; j < g->var_len; ++j) {
        if (var_id_eq(g->vars[j], var))
            edit->positions[edit->count++] = j;
        else
            g->vars[kept++] = g->vars[j];
    }
    g->var_len = kept;
    delay_unlink(s, at);
    s->watches[at].dropped = true;
    return true;
}

bool cetta_delay_unwatch(CettaDelayService *s, CettaDelayMark mark, VarId var) {
    if (!cetta_delay_concerns(s, var))
        return true;
    if (s->owner && s->owner_ops.watches(s->owner, var) && !cetta_delay_materialize(s, mark))
        return false;
    size_t at = variable_at(s, var), count = 0u;
    if (at && !gather(s, at - 1u, EVERYONE, NULL, NULL, &count))
        return false;
    for (size_t i = 0u; i < count; ++i) {
        size_t index = s->woken.items[s->woken.len + i];
        const CettaDelayGoal *g = &s->goals[index].goal;
        if (g->client < CETTA_DELAY_CLIENT_SET ? !unwatch_one(s, mark, index, var)
            : !withdraw_one(s, mark, index) || (a_law(NULL, g) && !leave_cells(s, g->law)))
            return false;
    }
    return retire_left(s, mark);
}

/* ---- One run of the propagation ---- */

static size_t cell_at(const CettaDelayService *s, VarId var) {
    size_t v = s ? variable_at(s, var) : 0u;
    return v ? s->variables[v - 1u].cell : 0u;
}
static const CettaIntegerSet *set_of(const CettaDelayService *s, size_t cell) {
    const DelayGoalRecord *r = &s->goals[cell];
    return r->now ? r->now : r->goal.set;
}
static bool is_bounded(const CettaIntegerSet *set) {
    return cetta_set_low(set) != CETTA_INF && cetta_set_high(set) != CETTA_SUP;
}
static int events_between(const CettaIntegerSet *old, const CettaIntegerSet *now) {
    return CETTA_SEES_ANY | (cetta_set_is_single(now) ? CETTA_SEES_ONE : 0) |
           (cetta_end_less(cetta_set_low(old), cetta_set_low(now)) ? CETTA_SEES_LOW : 0) |
           (cetta_end_less(cetta_set_high(now), cetta_set_high(old)) ? CETTA_SEES_HIGH : 0);
}
static bool queue_law(DelayRun *run, DelayGoalRecord *goals, size_t law) {
    if (goals[law].queued)
        return true;
    if (run->waiting == run->room) {
        size_t room = run->room ? run->room * 2u : 64u;
        size_t *wider = room <= SIZE_MAX / sizeof(*wider) ? cetta_malloc(room * sizeof(*wider)) : NULL;
        if (!wider)
            return false;
        for (size_t i = 0u; i < run->waiting; i++)
            wider[i] = run->laws[(run->first + i) & (run->room - 1u)];
        free(run->laws);
        run->laws = wider;
        run->room = room;
        run->first = 0u;
    }
    run->laws[(run->first + run->waiting++) & (run->room - 1u)] = law;
    goals[law].queued = true;
    return true;
}
/* The laws about the variable V that see one of EVENTS have a turn. */
static bool stir(CettaDelayService *s, size_t v, int events) {
    for (size_t w = s->variables[v].newest; w; w = s->watches[w - 1u].older) {
        const DelayWatch *watch = &s->watches[w - 1u];
        if ((watch->views & events) && s->goals[watch->goal].goal.client == CETTA_DELAY_CLIENT_LAW &&
            !queue_law(&s->run, s->goals, watch->goal))
            return false;
    }
    return true;
}
/* Bounded sets can get smaller only so often. Others could go on for ever, as
 * with X > Y, Y > X, X > 0. If such a set has moved more often than there are
 * cells that have moved at all, some laws chase each other in a circle. The new
 * set stays, but nobody hears of it. */
static bool is_heard(DelayRun *run, DelayGoalRecord *cell, const CettaIntegerSet *now) {
    if (is_bounded(now)) {
        run->time++;
        run->movers = 0u;
        return true;
    }
    if (cell->moved_in != run->time) {
        cell->moved_in = run->time;
        cell->moves = 0u;
        run->movers++;
    }
    return ++cell->moves <= run->movers;
}
/* Only the current sets of a run are of use. A look has read others, so this
 * is done between two turns. */
static bool clean(CettaDelayService *s) {
    DelayRun *run = &s->run;
    CettaIntegers n = {&run->area[!run->in], false};
    if (arena_accounted_live_bytes(&run->area[run->in]) < run->limit)
        return true;
    for (size_t i = 0u; i < run->moved_len; i++) {
        DelayGoalRecord *r = &s->goals[run->moved[i]];
        r->now = cetta_set_copy(&n, r->now);
    }
    arena_reset(&run->area[run->in], (ArenaMark){0});
    run->in = !run->in;
    run->limit = 2u * arena_accounted_live_bytes(&run->area[run->in]) + RUN_AREA;
    return !n.failed;
}
/* CELL has the smaller set NOW. */
static bool move_cell(CettaDelayService *s, size_t cell, const CettaIntegerSet *now) {
    DelayRun *run = &s->run;
    DelayGoalRecord *r = &s->goals[cell];
    CettaIntegers n = {&run->area[run->in], false};
    int events = events_between(set_of(s, cell), now);
    if (!r->now) {
        if (!delay_grow((void **)&run->moved, &run->moved_cap, run->moved_len + 1u, sizeof(*run->moved)))
            return false;
        run->moved[run->moved_len++] = cell;
    }
    r->now = cetta_set_copy(&n, now);
    if (n.failed)
        return false;
    if ((events & CETTA_SEES_ONE) && cell + 1u != run->bound) {
        if (!queue_room(&run->found, 2u))
            return false;
        run->found.items[run->found.len++] = cell;
        run->found.items[run->found.len++] = SIZE_MAX;
    }
    return !is_heard(run, r, now) || stir(s, s->watches[r->first_watch].variable, events);
}
static CettaSettled learn(CettaDelayService *s, size_t cell, const CettaIntegerSet *set) {
    CettaIntegers n = {&s->turn, false};
    const CettaIntegerSet *old = set_of(s, cell), *now = cetta_set_meet(&n, old, set);
    if (n.failed)
        return CETTA_NO_MEMORY;
    if (now == old)
        return CETTA_SETTLED;
    if (cetta_set_is_empty(now))
        return CETTA_CONTRADICTION;
    return move_cell(s, cell, now) ? CETTA_SETTLED : CETTA_NO_MEMORY;
}
static bool is_bound(CettaDelayService *s, CettaDelayMark mark, size_t cell) {
    if (s->goals[cell].bound)
        return true;
    if (!delay_log(s, DELAY_UNDO_BOUND, mark, cell))
        return false;
    s->goals[cell].bound = true;
    return true;
}
/* The law with its place I at CELLS[FROM[I]], or at CELLS[I] without FROM. If it
 * is NEWS it has a turn: a law without unknowns is decided there. */
static bool enter_law(CettaDelayService *s, CettaDelayMark mark, const CettaLaw *law, const size_t *cells,
                      const size_t *from, bool news) {
    DelayLaw *l = arena_alloc(&s->turn, sizeof(*l) + law->count * sizeof(l->cells[0]));
    VarId *vars = arena_alloc(&s->turn, (law->count + 1u) * sizeof(*vars));
    if (!l || !vars)
        return false;
    l->law = *law;
    for (size_t i = 0u; i < law->count; i++) {
        l->cells[i] = cells[from ? from[i] : i];
        vars[i] = s->goals[l->cells[i]].goal.vars[0];
    }
    return enter(s, mark, &(CettaDelayGoal){.client = CETTA_DELAY_CLIENT_LAW, .law = l, .vars = vars,
                                            .var_len = law->count}, false) &&
           (!news || queue_law(&s->run, s->goals, s->goal_len - 1u));
}
static size_t cell_for(CettaDelayService *s, CettaDelayMark mark, VarId var);
/* The laws of READING, which have a turn if they are NEWS. Its first COUNT variables
 * are at CELLS, and a variable without a name is a new one of the client. */
static bool enter_reading(CettaDelayService *s, CettaDelayMark mark, const CettaReading *reading,
                          const size_t *cells, size_t count, bool news) {
    size_t *all = arena_alloc(&s->turn, (reading->variable_count + 1u) * sizeof(*all));
    bool ok = all;
    for (size_t i = 0u; i < reading->variable_count && ok; i++) {
        size_t cell = i < count ? cells[i] + 1u
                    : cell_for(s, mark, reading->variables ? reading->variables[i].id
                                        : s->fresh         ? s->fresh(s->client) : fresh_var_id());
        ok = cell;
        all[i] = cell - 1u;
    }
    for (size_t i = 0u; i < reading->count && ok; i++)
        ok = enter_law(s, mark, &reading->laws[i].law, all, reading->laws[i].over, news);
    return ok;
}
/* One look at a law. */
static CettaSettled turn_of(CettaDelayService *s, CettaDelayMark mark, size_t index) {
    const DelayLaw *l = s->goals[index].goal.law;
    size_t count = l->law.count;
    CettaIntegers n = {&s->turn, false};
    const CettaIntegerSet **known = arena_alloc(&s->turn, (count + 1u) * sizeof(*known));
    if (!known)
        return CETTA_NO_MEMORY;
    for (size_t i = 0u; i < count; i++)
        known[i] = set_of(s, l->cells[i]);
    CettaLawTurn t = {.n = &n, .law = &l->law, .known = known};
    CettaLawSays says = cetta_law_look(&t);
    if (n.failed)
        return CETTA_NO_MEMORY;
    if (says == CETTA_LAW_FAILS)
        return CETTA_CONTRADICTION;
    for (size_t i = 0u; i < count; i++)
        if (known[i] != set_of(s, l->cells[i]) && !move_cell(s, l->cells[i], known[i]))
            return CETTA_NO_MEMORY;
    if (says == CETTA_LAW_RESTS)
        return CETTA_SETTLED;
    if (says == CETTA_LAW_JOINS) {
        /* The law stays until the client has joined the two. Then its terms
         * cancel. If one of them has become the same as a third one by then,
         * the law speaks of that one and says so again. */
        if (!queue_room(&s->run.found, 2u))
            return CETTA_NO_MEMORY;
        s->run.found.items[s->run.found.len++] = l->cells[t.same[0]];
        s->run.found.items[s->run.found.len++] = l->cells[t.same[1]];
        return CETTA_SETTLED;
    }
    if (!withdraw_one(s, mark, index) || !leave_cells(s, l))
        return CETTA_NO_MEMORY;
    if (t.more.count)
        return enter_reading(s, mark, &t.more, l->cells, count, true) ? CETTA_SETTLED : CETTA_NO_MEMORY;
    return says != CETTA_LAW_BECOMES || enter_law(s, mark, &t.instead, l->cells, t.from, true) ? CETTA_SETTLED
                                                                                      : CETTA_NO_MEMORY;
}
/* What the run has found out goes into the records and the queues of the client,
 * or it is forgotten if the branch has failed. */
static CettaSettled finish(CettaDelayService *s, CettaDelayMark mark, CettaSettled said) {
    DelayRun *run = &s->run;
    for (size_t i = 0u; i < run->moved_len; i++) {
        size_t cell = run->moved[i], count;
        DelayGoalRecord *r = &s->goals[cell];
        const CettaIntegerSet *now = r->now;
        r->now = NULL;
        if (said)
            continue;
        int events = events_between(r->goal.set, now);
        if (!revise_one(s, mark, cell, now) ||
            !gather(s, s->watches[r->first_watch].variable, events, not_a_law, NULL, &count) || !wake(s, mark, count))
            said = CETTA_NO_MEMORY;
    }
    for (size_t i = 0u; i < run->found.len && !said; i += 2u) {
        if (!queue_room(&s->found, 2u) || !log_room(s, 2u))
            said = CETTA_NO_MEMORY;
        else {
            note(s, DELAY_UNDO_FOUND, mark, run->found.items[i]);
            s->found.items[s->found.len++] = run->found.items[i];
            s->found.items[s->found.len++] = run->found.items[i + 1u];
        }
    }
    if (run->bound && !said && (!is_bound(s, mark, run->bound - 1u) || !retire(s, mark, run->bound - 1u)))
        said = CETTA_NO_MEMORY;
    if (!said && !retire_left(s, mark))
        said = CETTA_NO_MEMORY;
    for (; run->waiting; run->waiting--) {
        size_t law = run->laws[run->first++ & (run->room - 1u)];
        s->goals[law].queued = false;
        if (said || !s->goals[law].goal.suspended)
            continue;
        if (queue_room(&s->pending, 1u) && delay_log(s, DELAY_UNDO_PENDING, mark, law))
            s->pending.items[s->pending.len++] = law;
        else
            said = CETTA_NO_MEMORY;
    }
    run->moved_len = run->found.len = run->left.len = 0u;
    run->first = 0u;
    run->bound = 0u;
    arena_reset(&run->area[run->in], (ArenaMark){0});
    run->limit = RUN_AREA;
    arena_reset(&s->turn, (ArenaMark){0});
    return said;
}
/* The laws that have waited have a turn now. */
static bool resume(CettaDelayService *s, CettaDelayMark mark) {
    DelayQueue *q = &s->pending;
    size_t count = q->len - q->head;
    if (!count)
        return true;
    if (!delay_log(s, DELAY_UNDO_RESUMED, mark, count))
        return false;
    while (q->head < q->len)
        if (!queue_law(&s->run, s->goals, q->items[q->head++]))
            return false;
    return true;
}
static bool has_unknown(const CettaDelayService *s, size_t law) {
    const DelayLaw *l = s->goals[law].goal.law;
    for (size_t i = 0u; i < l->law.count; i++)
        if (!cetta_set_is_single(set_of(s, l->cells[i])))
            return true;
    return false;
}
/* Every law that has a turn, until nobody has anything to add, or the slice is
 * over, or not at all while the client holds them. */
static CettaSettled settle(CettaDelayService *s, CettaDelayMark mark, CettaSettled said) {
    DelayRun *run = &s->run;
    if (!said && !s->held && !run->quiet && !resume(s, mark))
        said = CETTA_NO_MEMORY;
    for (size_t looks = 0u; !said && run->waiting && !s->held && (!s->slice || run->quiet || looks < s->slice); looks++) {
        size_t law = run->laws[run->first++ & (run->room - 1u)];
        run->waiting--;
        s->goals[law].queued = false;
        if (s->goals[law].goal.suspended && !(run->quiet && has_unknown(s, law)))
            said = turn_of(s, mark, law);
        arena_reset(&s->turn, (ArenaMark){0});
        if (!said && !clean(s))
            said = CETTA_NO_MEMORY;
    }
    return finish(s, mark, said);
}

/* A client tells something of its own. It is no part of a chase. */
static void begin(CettaDelayService *s) {
    if (!s->held) {
        s->run.time++;
        s->run.movers = 0u;
    }
}
void cetta_delay_set_slice(CettaDelayService *service, size_t looks) {
    service->slice = looks;
}
void cetta_delay_set_client(CettaDelayService *service, VarId (*fresh)(void *client), void *client) {
    service->fresh = fresh;
    service->client = client;
}
bool cetta_delay_is_held(const CettaDelayService *service) {
    return service && service->held;
}
bool cetta_delay_is_pending(const CettaDelayService *service) {
    return service && service->pending.head < service->pending.len;
}
bool cetta_delay_is_idle(const CettaDelayService *service) {
    return !service || (!cetta_delay_is_pending(service) && !cetta_delay_has_woken(service) &&
                        service->found.head == service->found.len);
}
bool cetta_delay_is_at_rest(const CettaDelayService *service) {
    return !cetta_delay_is_held(service) && cetta_delay_is_idle(service);
}
static bool turn_hold(CettaDelayService *s, CettaDelayMark mark, bool held) {
    if (s->held == held)
        return true;
    if (!delay_log(s, DELAY_UNDO_HELD, mark, 0u))
        return false;
    s->held = held;
    return true;
}
bool cetta_delay_hold(CettaDelayService *service, CettaDelayMark mark) {
    return turn_hold(service, mark, true);
}
CettaSettled cetta_delay_settle(CettaDelayService *service, CettaDelayMark mark) {
    return settle(service, mark, turn_hold(service, mark, false) ? CETTA_SETTLED : CETTA_NO_MEMORY);
}

/* ---- What the client has bound ---- */

/* What the client binds a variable to, or NULL, and whether it has a cell. */
typedef struct {
    Atom *value;
    bool cell;
} DelayBinding;
static bool not_told_yet(void *binding, const CettaDelayGoal *g) {
    const DelayBinding *b = binding;
    CettaEnd a;
    if (g->client != CETTA_DELAY_CLIENT_SET)
        return !b->cell || !(g->views & KNOWLEDGE);
    return !cetta_set_is_single(g->set) || !cetta_end_read(b->value, &a) || cetta_end_compare(a, cetta_set_low(g->set));
}
bool cetta_delay_bound(CettaDelayService *service, CettaDelayMark mark, VarId var, const Atom *value) {
    if (!cetta_delay_watching(service))
        return true;
    if (service->owner && service->owner_ops.watches(service->owner, var) &&
        !service->owner_ops.bound(service->owner, (uint32_t)mark, var))
        return false;
    size_t at = variable_at(service, var), count, cell = at ? service->variables[at - 1u].cell : 0u;
    DelayBinding binding = {(Atom *)value, cell};
    if (!at)
        return true;
    if (!gather(service, at - 1u, CETTA_SEES_BINDING, not_told_yet, &binding, &count) || !wake(service, mark, count))
        return false;
    return !cell || not_told_yet(&binding, &service->goals[cell - 1u].goal) ||
           (is_bound(service, mark, cell - 1u) && retire(service, mark, cell - 1u));
}

/* ---- What is known about a variable ---- */

const CettaIntegerSet *cetta_delay_known(const CettaDelayService *service, VarId var) {
    size_t cell = cell_at(service, var);
    return cell ? service->goals[cell - 1u].goal.set : NULL;
}
size_t cetta_delay_degree(const CettaDelayService *service, VarId var) {
    size_t at = service ? variable_at(service, var) : 0u, degree = 0u;
    for (size_t w = at ? service->variables[at - 1u].newest : 0u; w; w = service->watches[w - 1u].older) {
        const CettaDelayGoal *g = &service->goals[service->watches[w - 1u].goal].goal;
        if (g->client != CETTA_DELAY_CLIENT_SET && (service->watches[w - 1u].views & KNOWLEDGE))
            degree += 1u + (g->client == CETTA_DELAY_CLIENT_LAW && g->law->law.kind == CETTA_LAW_DISTINCT &&
                            g->law->law.operation == CETTA_TOGETHER);
    }
    return degree;
}
size_t cetta_delay_choose(const CettaDelayService *service, CettaIntegers *n, CettaDelayChoice by,
                          const VarId *vars, size_t count) {
    size_t best = count, most = 0u;
    CettaEnd least = 0;
    for (size_t i = 0u; i < count && (by != CETTA_FIRST || best == count); i++) {
        const CettaIntegerSet *set = by == CETTA_FIRST ? NULL : cetta_delay_known(service, vars[i]);
        set = set ? set : cetta_all_integers;
        CettaEnd rank = by == CETTA_LOWEST  ? cetta_set_low(set)
                      : by == CETTA_HIGHEST ? cetta_end_negated(n, cetta_set_high(set)) : cetta_set_size(n, set);
        int order = best == count ? -1 : cetta_end_compare(rank, least);
        size_t degree = by == CETTA_FEWEST_BUSIEST && order <= 0 ? cetta_delay_degree(service, vars[i]) : 0u;
        if (order > 0 || (!order && degree <= most))
            continue;
        best = i;
        least = rank;
        most = degree;
    }
    return best;
}
/* The cell of VAR plus one. A new cell knows that its variable is an integer. */
static size_t cell_for(CettaDelayService *s, CettaDelayMark mark, VarId var) {
    size_t cell = cell_at(s, var);
    if (cell)
        return cell;
    return enter(s, mark, &(CettaDelayGoal){.client = CETTA_DELAY_CLIENT_SET, .set = cetta_all_integers,
                              .vars = &var, .var_len = 1u, .views = CETTA_SEES_BINDING}, false) ? s->goal_len : 0u;
}
CettaSettled cetta_delay_tell(CettaDelayService *service, CettaDelayMark mark, VarId var,
                              const CettaIntegerSet *set) {
    begin(service);
    size_t cell = cell_for(service, mark, var);
    return settle(service, mark, cell ? learn(service, cell - 1u, set) : CETTA_NO_MEMORY);
}
/* The cell X is no longer there, since its variable has become the one of the
 * cell Y. Each law about X is a law about Y from now on. If it had both, equal
 * terms are collected, and one that has no unknown left is decided. */
static CettaSettled rename_laws(CettaDelayService *s, CettaDelayMark mark, size_t v, size_t x, size_t y) {
    size_t count;
    if (!gather(s, v, EVERYONE, a_law, NULL, &count))
        return CETTA_NO_MEMORY;
    size_t *laws = arena_alloc(&s->turn, (count + 1u) * sizeof(*laws));
    if (!laws)
        return CETTA_NO_MEMORY;
    /* They were gathered newest first. */
    for (size_t i = 0u; i < count; i++)
        laws[i] = s->woken.items[s->woken.len + count - 1u - i];
    for (size_t i = 0u; i < count; i++) {
        const DelayLaw *l = s->goals[laws[i]].goal.law;
        CettaIntegers n = {&s->turn, false};
        CettaLaw law = l->law;
        size_t *cells = arena_alloc(&s->turn, (l->law.count + 1u) * sizeof(*cells));
        size_t *from = arena_alloc(&s->turn, (l->law.count + 1u) * sizeof(*from)), first = SIZE_MAX;
        size_t *same = arena_alloc(&s->turn, (l->law.count + 1u) * sizeof(*same));
        if (!cells || !from || !same)
            return CETTA_NO_MEMORY;
        for (size_t j = 0u; j < l->law.count; j++) {
            cells[j] = l->cells[j] == x ? y : l->cells[j];
            first = cells[j] == y && first == SIZE_MAX ? j : first;
            same[j] = cells[j] == y ? first : j;
        }
        if (!cetta_law_unite(&n, &l->law, same, &law, from) || !withdraw_one(s, mark, laws[i]) ||
            !leave_cells(s, l) || !enter_law(s, mark, &law, cells, from, true))
            return CETTA_NO_MEMORY;
    }
    return CETTA_SETTLED;
}
CettaSettled cetta_delay_meet(CettaDelayService *service, CettaDelayMark mark, VarId var,
                              const Atom *value) {
    size_t x = cell_at(service, var), y, count;
    CettaIntegers n = {service ? &service->turn : NULL, false};
    CettaEnd a;
    if (!x || !value || (value->kind == ATOM_VAR && var_id_eq(value->var_id, var)))
        return CETTA_SETTLED;
    begin(service);
    if (value->kind != ATOM_VAR) {
        if (!cetta_end_read((Atom *)value, &a))
            return CETTA_NO_INTEGER;
        service->run.bound = x;
        const CettaIntegerSet *set = cetta_set_interval(&n, a, a);
        return settle(service, mark, n.failed ? CETTA_NO_MEMORY : learn(service, x - 1u, set));
    }
    /* What is known goes over to the other variable. */
    if (!(y = cell_for(service, mark, value->var_id)))
        return settle(service, mark, CETTA_NO_MEMORY);
    const DelayGoalRecord *r = &service->goals[x - 1u];
    const CettaIntegerSet *set = r->goal.set;
    size_t v = service->watches[r->first_watch].variable;
    CettaSettled said = learn(service, y - 1u, set);
    if (!said && (!gather(service, v, CETTA_SEES_SAME, not_a_law, NULL, &count) || !wake(service, mark, count)))
        said = CETTA_NO_MEMORY;
    if (!said)
        said = rename_laws(service, mark, v, x - 1u, y - 1u);
    if (!said && !withdraw_one(service, mark, x - 1u))
        said = CETTA_NO_MEMORY;
    return settle(service, mark, said);
}
CettaSettled cetta_delay_note(CettaDelayService *service, CettaDelayMark mark, VarId var, const Atom *value) {
    service->run.quiet = true;
    CettaSettled said = cetta_delay_meet(service, mark, var, value);
    service->run.quiet = false;
    return said;
}
CettaSettled cetta_delay_announce(CettaDelayService *service, CettaDelayMark mark, VarId var) {
    if (!service)
        return CETTA_SETTLED;
    size_t at = variable_at(service, var);
    begin(service);
    bool ok = !at || stir(service, at - 1u, EVERYONE);
    for (size_t i = 0u; i < service->goal_len && ok && var_id_is_none(var); i++)
        if (service->goals[i].goal.suspended && service->goals[i].goal.client == CETTA_DELAY_CLIENT_LAW)
            ok = queue_law(&service->run, service->goals, i);
    return settle(service, mark, ok ? CETTA_SETTLED : CETTA_NO_MEMORY);
}
CettaSettled cetta_delay_enter(CettaDelayService *service, CettaDelayMark mark, const CettaReading *reading) {
    begin(service);
    return settle(service, mark, enter_reading(service, mark, reading, NULL, 0u, true) ? CETTA_SETTLED : CETTA_NO_MEMORY);
}
CettaSettled cetta_delay_post(CettaDelayService *service, CettaDelayMark mark, const CettaLawTerms *terms,
                              CettaRelation relation, Atom *left, Atom *right, Atom **culprit) {
    CettaIntegers n = {&service->turn, false};
    CettaReading reading;
    CettaReadSays says = cetta_law_read(&n, terms, relation, left, right, &reading, culprit);
    if (!says)
        return cetta_delay_enter(service, mark, &reading);
    arena_reset(&service->turn, (ArenaMark){0});
    return says == CETTA_READ_NO_INTEGER ? CETTA_NO_INTEGER
         : says == CETTA_READ_NO_MEMORY  ? CETTA_NO_MEMORY : CETTA_NO_EXPRESSION;
}
bool cetta_delay_add_laws(CettaDelayService *service, CettaDelayMark mark, const CettaReading *reading, bool news) {
    begin(service);
    bool ok = enter_reading(service, mark, reading, NULL, 0u, news);
    /* What is news is pending from here on. */
    return !finish(service, mark, ok ? CETTA_SETTLED : CETTA_NO_MEMORY);
}
bool cetta_delay_law(const CettaDelayService *service, const CettaDelayGoal *goal, CettaIntegers *n, CettaLaw *out,
                     size_t *from) {
    const CettaIntegerSet **known = arena_alloc(n->arena, (goal->var_len + 1u) * sizeof(*known));
    for (size_t i = 0u; i < goal->var_len && known; i++)
        known[i] = service->goals[goal->law->cells[i]].goal.set;
    return known && cetta_law_fold(n, &goal->law->law, known, out, from);
}
/* What follows at present if the laws of READING hold. They do not stay. */
CettaSettled cetta_delay_consider(CettaDelayService *service, CettaDelayMark mark, const CettaReading *reading) {
    CettaSettled said = CETTA_SETTLED;
    begin(service);
    for (size_t i = 0u; i < reading->count && !said; i++) {
        const CettaLaw *law = &reading->laws[i].law;
        CettaIntegers n = {&service->turn, false};
        const CettaIntegerSet **known = arena_alloc(&service->turn, (law->count + 1u) * sizeof(*known));
        size_t *cells = arena_alloc(&service->turn, (law->count + 1u) * sizeof(*cells));
        bool ok = known && cells;
        for (size_t j = 0u; j < law->count && ok; j++) {
            ok = (cells[j] = cell_for(service, mark, reading->variables[reading->laws[i].over[j]].id)) != 0u;
            known[j] = ok ? set_of(service, cells[j] - 1u) : NULL;
        }
        CettaLawTurn t = {.n = &n, .law = law, .known = known};
        CettaLawSays says = ok ? cetta_law_look_through(&t) : CETTA_LAW_RESTS;
        said = !ok || n.failed ? CETTA_NO_MEMORY : says == CETTA_LAW_FAILS ? CETTA_CONTRADICTION : CETTA_SETTLED;
        for (size_t j = 0u; j < law->count && !said; j++)
            if (known[j] != set_of(service, cells[j] - 1u) && !move_cell(service, cells[j] - 1u, known[j]))
                said = CETTA_NO_MEMORY;
    }
    return settle(service, mark, said);
}
bool cetta_delay_take_found(CettaDelayService *service, CettaDelayMark mark, CettaDelayFound *found) {
    DelayQueue *q = service ? &service->found : NULL;
    while (q && q->head < q->len) {
        size_t cell = q->items[q->head], other = q->items[q->head + 1u];
        note(service, DELAY_UNDO_GIVEN, mark, cell);
        q->head += 2u;
        /* A cell can have gone over to another variable in the meantime. */
        const CettaDelayGoal *g = &service->goals[cell].goal;
        if (!g->suspended || (other != SIZE_MAX && !service->goals[other].goal.suspended))
            continue;
        *found = (CettaDelayFound){.var = g->vars[0], .same = other != SIZE_MAX,
                                   .value = other == SIZE_MAX ? cetta_set_low(g->set) : 0};
        if (found->same)
            found->other = service->goals[other].goal.vars[0];
        return true;
    }
    return false;
}
Atom *cetta_delay_statement(const CettaDelayService *service, const CettaDelayGoal *goal, CettaIntegers *n,
                            const CettaLawTerms *terms) {
    Atom **names = arena_alloc(n->arena, (goal->var_len + 1u) * sizeof(*names));
    for (size_t i = 0u; i < goal->var_len && names; i++)
        if (!(names[i] = atom_var_with_id(n->arena, "_", goal->vars[i])))
            return NULL;
    if (!names)
        return NULL;
    if (goal->client == CETTA_DELAY_CLIENT_SET) {
        Atom *range = cetta_set_write(n, terms, goal->set);
        return range ? terms->compound(terms->context, "in", (Atom *[]){names[0], range}, 2u) : NULL;
    }
    const CettaIntegerSet **known = arena_alloc(n->arena, (goal->var_len + 1u) * sizeof(*known));
    for (size_t i = 0u; i < goal->var_len && known; i++)
        known[i] = service->goals[goal->law->cells[i]].goal.set;
    return known ? cetta_law_write(n, terms, &goal->law->law, known, names) : NULL;
}

/* ---- History ---- */

/* Give G back the occurrences of the variable that EDIT has removed. */
static void watch_again(const CettaDelayService *s, const DelayEdit *edit, CettaDelayGoal *g) {
    size_t kept = g->var_len, n = edit->count;
    VarId var = s->variables[s->watches[edit->watch].variable].var;
    g->var_len += n;
    for (size_t j = g->var_len; j > 0 && n; --j) {
        if (edit->positions[n - 1] == j - 1) {
            g->vars[j - 1] = var;
            --n;
        } else
            g->vars[j - 1] = g->vars[--kept];
    }
}

void cetta_delay_rollback(CettaDelayService *service, CettaDelayMark mark) {
    if (!service)
        return;
    if (service->owner)
        service->owner_ops.rollback(service->owner, (uint32_t)mark);
    while (service->log_len > 0u && service->log[service->log_len - 1u].mark >= mark) {
        DelayUndo undo = service->log[--service->log_len];
        size_t goal = undo.goal;
        DelayGoalRecord *record = &service->goals[undo.kind == DELAY_UNDO_RESUMED ? 0u : goal];
        switch ((DelayUndoKind)undo.kind) {
        case DELAY_UNDO_SUSPEND:
            /* The newest goal: its records are the newest, each at the head
             * of its chain while it waits. */
            if (record->goal.suspended)
                leave(service, goal);
            service->watch_len = record->first_watch;
            drop_variables(service, record->first_variable);
            arena_reset(&service->arena, record->storage);
            service->goal_len--;
            break;
        case DELAY_UNDO_WAKE:
            /* Undone before its suspension's own entry: back to suspended,
             * which that entry then removes. */
            service->woken.len--;
            come_back(service, goal);
            break;
        case DELAY_UNDO_TAKE: service->woken.head--; break;
        case DELAY_UNDO_CALL: service->woken.len--; break;
        case DELAY_UNDO_FOUND: service->found.len -= 2u; break;
        case DELAY_UNDO_GIVEN: service->found.head -= 2u; break;
        case DELAY_UNDO_BOUND: record->bound = false; break;
        case DELAY_UNDO_PENDING: service->pending.len--; break;
        case DELAY_UNDO_RESUMED: service->pending.head -= goal; break;
        case DELAY_UNDO_HELD: service->held = !service->held; break;
        case DELAY_UNDO_WITHDRAW: come_back(service, goal); break;
        case DELAY_UNDO_REVISE: {
            DelayEdit *edit = service->edits;
            service->edits = edit->previous;
            payload_set(&record->goal, edit->payload);
            record->goal.inherited = edit->inherited;
            record->goal.since = edit->since;
            record->goal.serial = edit->serial;
            arena_reset(&service->arena, edit->storage);
            break;
        }
        case DELAY_UNDO_UNWATCH: {
            DelayEdit *edit = service->edits;
            service->edits = edit->previous;
            service->watches[edit->watch].dropped = false;
            watch_again(service, edit, &record->goal);
            record->goal.inherited = edit->inherited;
            delay_relink(service, edit->watch);
            arena_reset(&service->arena, edit->storage);
            break;
        }
        }
    }
}

static CettaDelayService *copy_of(const CettaDelayService *service);
static CettaDelayService *project(const CettaDelayService *, const CettaDelayMark *, uint32_t,
                                  CettaDelayVersionChoice, void *);
static bool any_version(void *unused, size_t index, CettaDelayGoal *goal, uint32_t first, uint32_t last) {
    (void)unused, (void)index, (void)goal, (void)first, (void)last;
    return true;
}
/* A record that is gone in the present and in each of the states to which the
 * branch can go back stays gone. When there are twice as many records as after
 * the last time, those that are still of use move together, so that a loop does
 * not leave a trace of each round. The marks are 1 to STATES here, and what is
 * recorded there comes back with the state before. */
#ifdef CETTA_TEST_HOOKS
enum { SHED_FROM = 2 };
#else
enum { SHED_FROM = 64 };
#endif
static void shed(CettaDelayService *s, uint32_t states) {
    if (s->goal_len / 2u < s->kept || s->goal_len < SHED_FROM)
        return;
    CettaDelayService *copy = NULL;
    if (!states)
        copy = copy_of(s);
    else if (cetta_delay_is_at_rest(s)) {
        CettaDelayMark *marks = cetta_malloc(((size_t)states + 1u) * sizeof(*marks));
        for (uint32_t i = 0u; marks && i <= states; i++)
            marks[i] = i;
        copy = marks ? project(s, marks, states + 1u, any_version, NULL) : NULL;
        free(marks);
    }
    if (!copy)
        return;
    CettaDelayService old = *s;
    *s = *copy;
    s->kept = s->goal_len;
    s->owner = old.owner;
    s->owner_ops = old.owner_ops;
    *copy = old;
    copy->owner = NULL;
    cetta_delay_service_free(copy);
}

void cetta_delay_commit(CettaDelayService *service) {
    if (service) {
        if (service->owner)
            service->owner_ops.commit(service->owner);
        service->log_len = 0u;
        shed(service, 0u);
    }
}

void cetta_delay_rebase(CettaDelayService *service, const uint32_t *kept,
                        uint32_t kept_len) {
    if (!service)
        return;
    if (service->owner)
        service->owner_ops.rebase(service->owner, kept, kept_len);
    /* Marks along the log never decrease, so the changes older than every
     * kept checkpoint are a prefix, and the map is monotone. */
    size_t from = 0u;
    while (from < service->log_len &&
           (kept_len == 0u || service->log[from].mark < kept[0]))
        from++;
    uint32_t position = 0u;
    for (size_t index = from; index < service->log_len; index++) {
        DelayUndo undo = service->log[index];
        while (position + 1u < kept_len && kept[position + 1u] <= undo.mark)
            position++;
        undo.mark = position + 1u;
        service->log[index - from] = undo;
    }
    service->log_len -= from;
    shed(service, service->log_len ? kept_len : 0u);
    for (from = 0u; from < service->log_len && !service->log[from].mark; from++)
        ;
    for (size_t index = from; index < service->log_len; index++) {
        service->log[index - from] = service->log[index];
        service->log[index - from].mark--;
    }
    service->log_len -= from;
}

/* A goal as it was from the state FIRST on until the state END. ORIGINAL is
 * its payload, which a projection can replace. */
typedef struct {
    CettaDelayGoal goal;
    const void *original;
    size_t index;
    uint32_t first, end;
    bool bound;
} DelayVersion;
typedef struct {
    DelayVersion *items;
    size_t len, cap;
    Arena lists;
} DelayVersions;

static void versions_free(DelayVersions *v) {
    free(v->items);
    arena_free(&v->lists);
}
static bool version_seen(DelayVersions *v, const DelayVersion *open, uint32_t first) {
    if (first >= open->end)
        return true;
    if (!delay_grow((void **)&v->items, &v->cap, v->len + 1u, sizeof(*v->items)))
        return false;
    v->items[v->len] = *open;
    v->items[v->len].original = payload_of(&open->goal);
    v->items[v->len++].first = first;
    return true;
}
/* The first of the states that has a change recorded at MARK. */
static uint32_t state_with(const CettaDelayMark *marks, uint32_t count, CettaDelayMark mark) {
    uint32_t low = 0u, high = count;
    while (low < high) {
        uint32_t middle = low + (high - low) / 2u;
        if (marks[middle] < mark)
            low = middle + 1u;
        else
            high = middle;
    }
    return low;
}
static int by_goal_and_state(const void *left, const void *right) {
    const DelayVersion *a = left, *b = right;
    return a->index != b->index ? (a->index > b->index) - (a->index < b->index)
                                : (a->first > b->first) - (a->first < b->first);
}
/* What was done to a record, and not to a queue. */
static bool changes_goal(DelayUndo undo) {
    return undo.kind == DELAY_UNDO_BOUND || (undo.kind <= DELAY_UNDO_REVISE && undo.kind != DELAY_UNDO_TAKE);
}
/* GOAL was changed by UNDO. Make it what it was before. EDIT is the latest one
 * that has not been read. */
static bool version_before(const CettaDelayService *s, DelayUndo undo, const DelayEdit **edit,
                           CettaDelayGoal *goal, Arena *lists) {
    switch ((DelayUndoKind)undo.kind) {
    case DELAY_UNDO_TAKE:
    case DELAY_UNDO_CALL:
    case DELAY_UNDO_FOUND:
    case DELAY_UNDO_GIVEN:
    case DELAY_UNDO_BOUND:
    case DELAY_UNDO_PENDING:
    case DELAY_UNDO_RESUMED:
    case DELAY_UNDO_HELD: break;
    case DELAY_UNDO_WAKE:
    case DELAY_UNDO_WITHDRAW: goal->suspended = true; break;
    case DELAY_UNDO_SUSPEND: goal->suspended = false; break;
    case DELAY_UNDO_REVISE:
        payload_set(goal, (*edit)->payload);
        goal->inherited = (*edit)->inherited;
        goal->since = (*edit)->since;
        goal->serial = (*edit)->serial;
        *edit = (*edit)->previous;
        break;
    case DELAY_UNDO_UNWATCH: {
        size_t bytes = ((size_t)goal->var_len + (*edit)->count) * sizeof(VarId);
        if (!arena_try_reserve(lists, bytes))
            return false;
        VarId *longer = arena_alloc(lists, bytes);
        memcpy(longer, goal->vars, goal->var_len * sizeof(VarId));
        goal->vars = longer;
        watch_again(s, *edit, goal);
        goal->inherited = (*edit)->inherited;
        *edit = (*edit)->previous;
        break;
    }
    }
    return true;
}
/* Read the history backward. OPEN has each goal as it was then, and the state
 * in which it was no longer so. */
static bool versions_read(const CettaDelayService *s, const CettaDelayMark *marks, uint32_t count,
                          DelayVersions *v) {
    *v = (DelayVersions){0};
    arena_init_detached(&v->lists);
    if (!s || !s->goal_len)
        return true;
    DelayVersion *open = cetta_malloc(s->goal_len * sizeof(*open));
    if (!open)
        return false;
    for (size_t i = 0u; i < s->goal_len; ++i)
        open[i] = (DelayVersion){.goal = s->goals[i].goal, .index = i, .end = count, .bound = s->goals[i].bound};
    bool ok = true;
    const DelayEdit *edit = s->edits;
    for (size_t i = s->log_len; i-- > 0u && ok;) {
        DelayUndo undo = s->log[i];
        DelayVersion *o = &open[undo.goal];
        if (!changes_goal(undo))
            continue;
        uint32_t state = state_with(marks, count, undo.mark);
        ok = (!o->goal.suspended || version_seen(v, o, state)) &&
             version_before(s, undo, &edit, &o->goal, &v->lists);
        o->bound = o->bound && undo.kind != DELAY_UNDO_BOUND;
        o->end = state;
    }
    /* What was suspended before the first change that can be undone. */
    for (size_t i = 0u; i < s->goal_len && ok; ++i)
        ok = !open[i].goal.suspended || version_seen(v, &open[i], 0u);
    free(open);
    if (ok && v->len)
        qsort(v->items, v->len, sizeof(*v->items), by_goal_and_state);
    return ok;
}

bool cetta_delay_visit_versions(const CettaDelayService *service, const CettaDelayMark *marks,
                                uint32_t count, CettaDelayVersionVisit visit, void *context) {
    DelayVersions v;
    bool ok = versions_read(service, marks, count, &v);
    for (size_t i = 0u; i < v.len && ok; ++i)
        ok = visit(context, v.items[i].index, &v.items[i].goal, v.items[i].first,
                   v.items[i].end - 1u);
    versions_free(&v);
    return ok;
}

static int by_goal(const void *left, const void *right) {
    const DelayVersion *a = left, *b = right;
    return (a->index > b->index) - (a->index < b->index);
}
bool cetta_delay_visit_changes(const CettaDelayService *s, CettaDelayMark mark,
                               CettaDelayChangeVisit visit, void *context) {
    size_t from = s ? s->log_len : 0u;
    while (from > 0u && s->log[from - 1u].mark > mark)
        --from;
    size_t len = s ? s->log_len - from : 0u, count = 0u;
    if (!len)
        return true;
    DelayVersion *then = cetta_malloc(len * sizeof(*then));
    if (!then)
        return false;
    for (size_t i = 0u; i < len; ++i)
        then[i].index = s->log[from + i].goal;
    qsort(then, len, sizeof(*then), by_goal);
    for (size_t i = 0u; i < len; ++i)
        if (!count || then[count - 1u].index != then[i].index) {
            then[count] = then[i];
            then[count].goal = s->goals[then[count].index].goal;
            ++count;
        }
    Arena lists;
    arena_init_detached(&lists);
    const DelayEdit *edit = s->edits;
    bool ok = true;
    for (size_t i = s->log_len; i-- > from && ok;) {
        DelayVersion key = {.index = s->log[i].goal};
        DelayVersion *of = bsearch(&key, then, count, sizeof(*then), by_goal);
        ok = version_before(s, s->log[i], &edit, &of->goal, &lists);
    }
    for (size_t i = 0u; i < count && ok; ++i)
        ok = visit(context, &s->goals[then[i].index].goal,
                   then[i].goal.suspended ? &then[i].goal : NULL);
    arena_free(&lists);
    free(then);
    return ok;
}

/* The newest record of S comes from another service. If it is a law, its cells
 * have the places MOVED here, plus one. */
static bool move_places(CettaDelayService *s, const size_t *moved) {
    const CettaDelayGoal *g = &s->goals[s->goal_len - 1u].goal;
    size_t *cells = g->client == CETTA_DELAY_CLIENT_LAW ? ((DelayLaw *)g->law)->cells : NULL;
    for (size_t i = 0u; cells && i < g->law->law.count; i++) {
        if (!moved[cells[i]])
            return false;
        cells[i] = moved[cells[i]] - 1u;
    }
    return true;
}

/* A variable has got a value that its cell cannot take, and nobody has its name.
 * The branch fails as soon as this has its turn, so its laws can go. */
static bool refuted(const CettaDelayService *s, const CettaDelayGoal *version) {
    for (size_t i = 0u; version->client == CETTA_DELAY_CLIENT_LAW && i < version->var_len; ++i)
        if (var_id_is_none(version->vars[i]) && !cetta_set_is_single(s->goals[version->law->cells[i]].goal.set))
            return true;
    return false;
}
/* What has its value in all states has no name in VERSION of a law, and becomes
 * a number there. */
static bool put_in(const CettaDelayService *s, Arena *lists, CettaDelayGoal *version) {
    size_t count = version->client == CETTA_DELAY_CLIENT_LAW ? version->var_len : 0u, named = 0u;
    const DelayLaw *l = version->law;
    while (named < count && !var_id_is_none(version->vars[named]))
        ++named;
    if (named == count)
        return true;
    CettaIntegers n = {lists, false};
    const CettaIntegerSet **known = arena_alloc(lists, count * sizeof(*known));
    size_t *from = arena_alloc(lists, count * sizeof(*from));
    DelayLaw *less = arena_alloc(lists, sizeof(*less) + count * sizeof(less->cells[0]));
    for (size_t i = 0u; i < count && known; ++i)
        known[i] = var_id_is_none(version->vars[i]) ? s->goals[l->cells[i]].goal.set : cetta_all_integers;
    if (!known || !from || !less || !cetta_law_fold(&n, &l->law, known, &less->law, from))
        return false;
    for (size_t i = 0u; i < less->law.count; ++i) {
        less->cells[i] = l->cells[from[i]];
        version->vars[i] = version->vars[from[i]];
    }
    version->var_len = less->law.count;
    version->law = less;
    return true;
}

/* What happens to a goal in the state STATE: it ENDS, or it is a new version
 * from there on. */
typedef struct {
    size_t version;
    uint32_t state;
    bool ends;
} DelayStep;
static int by_state(const void *left, const void *right) {
    const DelayStep *a = left, *b = right;
    if (a->state != b->state)
        return a->state < b->state ? -1 : 1;
    if (a->ends != b->ends)
        return a->ends ? -1 : 1;
    /* The newest goal is the first in its chain. */
    int order = (a->version > b->version) - (a->version < b->version);
    return a->ends ? -order : order;
}
/* From the version WAS of a goal to the version IS. */
static bool version_change(CettaDelayService *s, uint32_t state, size_t index,
                           const DelayVersion *was, const DelayVersion *is) {
    for (size_t i = 0u, j = 0u; i < was->goal.var_len; ++i) {
        VarId var = was->goal.vars[i];
        if (j < is->goal.var_len && var_id_eq(var, is->goal.vars[j])) {
            ++j;
            continue;
        }
        bool watched = false;
        for (size_t k = 0u; k < s->goals[index].goal.var_len && !watched; ++k)
            watched = var_id_eq(s->goals[index].goal.vars[k], var);
        if (watched && !unwatch_one(s, state, index, var))
            return false;
    }
    if (was->original != is->original) {
        if (!revise_one(s, state, index, payload_of(&is->goal)))
            return false;
        s->goals[index].goal.serial = is->goal.serial;
    }
    return !is->bound || is_bound(s, state, index);
}

CettaDelayService *cetta_delay_service_project(const CettaDelayService *service,
                                               const CettaDelayMark *marks, uint32_t count,
                                               CettaDelayVersionChoice choose, void *context) {
    return service && (service->owner || !cetta_delay_is_idle(service))
        ? NULL : project(service, marks, count, choose, context);
}
/* Whether the client held the laws in each of the states at MARKS. */
static bool *read_held(const CettaDelayService *s, const CettaDelayMark *marks, uint32_t count, Arena *lists) {
    bool *held = arena_try_reserve(lists, count + 1u) ? arena_alloc(lists, count + 1u) : NULL, now = cetta_delay_is_held(s);
    size_t at = s ? s->log_len : 0u;
    for (uint32_t i = count; i-- > 0u && held;) {
        while (i + 1u < count && at && s->log[at - 1u].mark > marks[i])
            now ^= s->log[--at].kind == DELAY_UNDO_HELD;
        held[i] = now;
    }
    return held;
}
static CettaDelayService *project(const CettaDelayService *service, const CettaDelayMark *marks, uint32_t count,
                                  CettaDelayVersionChoice choose, void *context) {
    DelayVersions v;
    DelayStep *steps = NULL;
    size_t *moved = NULL, len = 0u, taken = 0u;
    CettaDelayService *out = cetta_delay_service_new();
    bool ok = versions_read(service, marks, count, &v) && out;
    const bool *held = ok ? read_held(service, marks, count, &v.lists) : NULL;
    uint32_t state = 0u;
    ok = held;
    for (size_t i = 0u; i < v.len && ok; ++i) {
        DelayVersion *version = &v.items[i];
        size_t bytes = version->goal.var_len * sizeof(VarId);
        ok = arena_try_reserve(&v.lists, bytes);
        if (!ok)
            break;
        VarId *own = arena_alloc(&v.lists, bytes);
        memcpy(own, version->goal.vars, bytes);
        version->goal.vars = own;
        if (choose(context, version->index, &version->goal, version->first, version->end - 1u) &&
            !refuted(service, &version->goal)) {
            v.items[taken++] = *version;
            ok = put_in(service, &v.lists, &v.items[taken - 1u].goal);
        }
    }
    if (ok && taken) {
        steps = cetta_malloc(2u * taken * sizeof(*steps));
        moved = calloc(service->goal_len, sizeof(*moved));
        ok = steps && moved;
    }
    for (size_t i = 0u; i < taken && ok; ++i) {
        const DelayVersion *version = &v.items[i];
        steps[len++] = (DelayStep){i, version->first, false};
        bool last = i + 1u == taken || v.items[i + 1u].index != version->index;
        if (last && version->end < count)
            steps[len++] = (DelayStep){i, version->end, true};
    }
    if (ok && len)
        qsort(steps, len, sizeof(*steps), by_state);
    for (size_t i = 0u; i < len && ok; ++i) {
        const DelayVersion *version = &v.items[steps[i].version];
        bool first = !steps[i].version || version[-1].index != version->index;
        for (; state <= steps[i].state && ok; ++state)
            ok = turn_hold(out, state, held[state]);
        if (!ok)
            break;
        if (steps[i].ends)
            ok = withdraw_one(out, steps[i].state, moved[version->index] - 1u);
        else if (!first)
            ok = version_change(out, steps[i].state, moved[version->index] - 1u, version - 1, version);
        else {
            ok = enter(out, steps[i].state, &version->goal, false) && move_places(out, moved);
            moved[version->index] = out->goal_len;
            if (ok) {
                out->goals[out->goal_len - 1u].bound = version->bound;
                out->goals[out->goal_len - 1u].goal.serial = version->goal.serial;
            }
        }
    }
    for (; state < count && ok; ++state)
        ok = turn_hold(out, state, held[state]);
    free(steps);
    free(moved);
    versions_free(&v);
    if (ok) {
        out->slice = service ? service->slice : 0u;
        out->fresh = service ? service->fresh : NULL;
        out->client = service ? service->client : NULL;
        out->changes = service ? service->changes : 0u;
        return out;
    }
    cetta_delay_service_free(out);
    return NULL;
}

size_t cetta_delay_service_bytes(const CettaDelayService *s) {
    return !s ? 0u : arena_accounted_live_bytes(&s->arena) + s->goal_len * sizeof(*s->goals) +
                     s->watch_len * sizeof(*s->watches) + s->variable_len * sizeof(*s->variables) +
                     s->log_len * sizeof(*s->log) +
                     (s->woken.len + s->found.len) * sizeof(*s->woken.items);
}

bool cetta_delay_visit_live(const CettaDelayService *service,
                            bool (*visit)(void *context,
                                          const CettaDelayGoal *goal),
                            void *context) {
    if (!service)
        return true;
    for (size_t index = 0u; index < service->goal_len; index++) {
        const CettaDelayGoal *goal = &service->goals[index].goal;
        if (goal->suspended && !visit(context, goal))
            return false;
    }
    /* A cell that waits for its turn is still where it was. */
    for (size_t index = service->woken.head; index < service->woken.len; index++) {
        const CettaDelayGoal *goal = &service->goals[service->woken.items[index]].goal;
        if (!goal->suspended && !visit(context, goal))
            return false;
    }
    return true;
}

typedef struct {
    const CettaDelayGoal **items;
    size_t len, cap;
} DelayReachGoals;

static bool delay_reach_goal(void *context, const CettaDelayGoal *goal) {
    DelayReachGoals *goals = context;
    if (!goal || !payload_of(goal) || (goal->var_len && !goal->vars) ||
        !delay_grow((void **)&goals->items, &goals->cap, goals->len + 1u,
                     sizeof(*goals->items)))
        return false;
    goals->items[goals->len++] = goal;
    return true;
}

bool cetta_delay_materialize(CettaDelayService *service, CettaDelayMark mark) {
    if (!service || !service->owner)
        return true;
    DelayReachGoals owned = {0};
    bool ok = service->owner_ops.goals(service->owner, delay_reach_goal, &owned);
    for (size_t at = 0; ok && at < owned.len; at++) {
        CettaDelayGoal goal = *owned.items[at];
        goal.views = CETTA_SEES_BINDING;
        ok = enter(service, mark, &goal, false);
    }
    free(owned.items);
    return ok && service->owner_ops.reset(service->owner, (uint32_t)mark);
}

typedef struct {
    VarId *pending;
    size_t len, cap, found;
} DelayClosure;

/* A goal is selected by occurrence. Multiple paths to its variables
 * contribute no additional copies or wakeups. */
static bool reach_goal(const CettaDelayService *s, DelayClosure *c, const CettaDelayGoal *goal, bool *seen) {
    if (*seen || !goal->suspended)
        return true;
    if (goal->var_len > SIZE_MAX - c->len ||
        !delay_grow((void **)&c->pending, &c->cap, c->len + goal->var_len, sizeof(*c->pending)))
        return false;
    *seen = true;
    c->found++;
    /* A law goes on to all that it reads, whether that wakes it or not. What has
     * its value is a number in the law, and leads nowhere. */
    for (size_t i = 0u; i < goal->var_len; i++)
        if (goal->client != CETTA_DELAY_CLIENT_LAW ||
            !cetta_set_is_single(s->goals[goal->law->cells[i]].goal.set))
            c->pending[c->len++] = goal->vars[i];
    return true;
}

/* An index of the views of retained goals for one observation. Ordinary goals
 * keep their own; neither inventory is duplicated in the branch state. */
typedef struct {
    VarId var;
    size_t goal, next;
} OwnedWatch;

/* A cell adds nothing to the other goals if its variable has its value, or if
 * it only knows that this is an integer and another goal says so too. */
static bool adds_nothing(const CettaDelayService *s, size_t index) {
    const DelayGoalRecord *r = &s->goals[index];
    if (r->goal.client != CETTA_DELAY_CLIENT_SET || r->bound)
        return r->bound;
    size_t w = !cetta_set_equal(r->goal.set, cetta_all_integers) ? 0u
             : s->variables[s->watches[r->first_watch].variable].newest;
    while (w && !(s->watches[w - 1u].views & KNOWLEDGE))
        w = s->watches[w - 1u].older;
    return w;
}
bool cetta_delay_adds_nothing(const CettaDelayService *service, const CettaDelayGoal *goal) {
    return adds_nothing(service, (size_t)((const DelayGoalRecord *)goal - service->goals));
}
static bool delay_closure(const CettaDelayService *service, const VarId *vars,
                          uint32_t var_len, bool proof, const CettaDelayGoal ***goals,
                          uint32_t *count) {
    *goals = NULL;
    *count = 0u;
    if (!service || (!proof && var_len == 0u))
        return true;
    if (var_len && !vars)
        return false;
    DelayReachGoals owned = {0};
    bool ok = !service->owner || service->owner_ops.goals(
        service->owner, delay_reach_goal, &owned);
    size_t watch_len = 0u, bucket_cap = 64u;
    for (size_t at = 0; ok && at < owned.len; at++)
        watch_len += owned.items[at]->var_len;
    while (bucket_cap / 2u < watch_len)
        bucket_cap *= 2u;
    size_t *buckets = ok && watch_len ? calloc(bucket_cap, sizeof(*buckets)) : NULL;
    OwnedWatch *watches = ok && watch_len ? cetta_malloc(watch_len * sizeof(*watches)) : NULL;
    bool *reached = service->goal_len ? calloc(service->goal_len, sizeof(*reached)) : NULL;
    bool *owned_reached = owned.len ? calloc(owned.len, sizeof(*owned_reached)) : NULL;
    DelayClosure c = {0};
    ok = ok && (!watch_len || (buckets && watches)) &&
         (!service->goal_len || reached) && (!owned.len || owned_reached) &&
         delay_grow((void **)&c.pending, &c.cap, var_len, sizeof(*c.pending));
    size_t used = 0u;
    for (size_t at = 0; ok && at < owned.len; at++) {
        for (uint32_t v = 0; v < owned.items[at]->var_len; v++) {
            VarId var = owned.items[at]->vars[v];
            size_t bucket = delay_bucket(var, bucket_cap);
            watches[used] = (OwnedWatch){var, at, buckets[bucket]};
            buckets[bucket] = ++used;
        }
    }
    if (ok && var_len) {
        memcpy(c.pending, vars, (size_t)var_len * sizeof(*c.pending));
        c.len = var_len;
    }
    if (proof) {
        for (size_t i = 0; ok && i < service->goal_len; ++i) {
            const CettaDelayGoal *goal = &service->goals[i].goal;
            if (!goal->inherited)
                ok = reach_goal(service, &c, goal, &reached[i]);
        }
        for (size_t i = 0; ok && i < owned.len; ++i)
            if (!owned.items[i]->inherited)
                ok = reach_goal(service, &c, owned.items[i], &owned_reached[i]);
    }
    while (ok && c.len) {
        VarId var = c.pending[--c.len];
        size_t at = variable_at(service, var);
        for (size_t w = at ? service->variables[at - 1u].newest : 0u; ok && w;
             w = service->watches[w - 1u].older) {
            size_t goal = service->watches[w - 1u].goal;
            ok = reach_goal(service, &c, &service->goals[goal].goal, &reached[goal]);
        }
        for (size_t w = watch_len ? buckets[delay_bucket(var, bucket_cap)] : 0u; ok && w;
             w = watches[w - 1u].next)
            if (var_id_eq(watches[w - 1u].var, var))
                ok = reach_goal(service, &c, owned.items[watches[w - 1u].goal],
                                &owned_reached[watches[w - 1u].goal]);
    }
    ok = ok && c.found < UINT32_MAX;
    const CettaDelayGoal **out = ok && c.found
        ? cetta_malloc(c.found * sizeof(*out)) : NULL;
    ok = ok && (!c.found || out);
    for (size_t at = 0; ok && at < service->goal_len; at++) {
        if (reached[at] && !adds_nothing(service, at))
            out[(*count)++] = &service->goals[at].goal;
    }
    for (size_t at = 0; ok && at < owned.len; at++) {
        if (owned_reached[at])
            out[(*count)++] = owned.items[at];
    }
    free(c.pending);
    free(reached);
    free(owned_reached);
    free(watches);
    free(buckets);
    free(owned.items);
    if (!ok) {
        free(out);
        *count = 0u;
        return false;
    }
    *goals = out;
    return true;
}

bool cetta_delay_reach(const CettaDelayService *service, const VarId *vars,
                       uint32_t var_len, const CettaDelayGoal ***goals, uint32_t *count) {
    return delay_closure(service, vars, var_len, false, goals, count);
}

bool cetta_delay_answer_goals(const CettaDelayService *service, const VarId *vars,
                              uint32_t var_len, const CettaDelayGoal ***goals, uint32_t *count) {
    return delay_closure(service, vars, var_len, true, goals, count);
}

uint32_t cetta_delay_goals_on(const CettaDelayService *service, VarId var,
                              const CettaDelayGoal **goals,
                              uint32_t capacity) {
    uint32_t count = 0u;
    if (!cetta_delay_watching(service))
        return 0u;
    size_t at = variable_at(service, var);
    for (size_t w = at ? service->variables[at - 1u].newest : 0u; w; w = service->watches[w - 1u].older) {
        if (count < capacity)
            goals[count] = &service->goals[service->watches[w - 1u].goal].goal;
        count++;
    }
    if (service->owner) {
        DelayReachGoals owned = {0};
        if (!service->owner_ops.goals(service->owner, delay_reach_goal, &owned)) {
            free(owned.items);
            return UINT32_MAX;
        }
        for (size_t at = 0; at < owned.len; at++) {
            const CettaDelayGoal *goal = owned.items[at];
            for (uint32_t v = 0; v < goal->var_len; v++) {
                if (!var_id_eq(goal->vars[v], var))
                    continue;
                if (count == UINT32_MAX) {
                    free(owned.items);
                    return UINT32_MAX;
                }
                if (count < capacity)
                    goals[count] = goal;
                count++;
                break;
            }
        }
        free(owned.items);
    }
    return count;
}

/* The goals and the queues as new records in the same order, without a history:
 * what is gone and could only come back through it is not among them. */
static CettaDelayService *copy_of(const CettaDelayService *service) {
    CettaDelayService *copy = cetta_delay_service_new();
    size_t *moved = service->goal_len ? calloc(service->goal_len, sizeof(*moved)) : NULL;
    bool ok = copy && (!service->goal_len || moved);
    /* The suspended goals in their order, then the queue in its order: a
     * copy's goals keep their relative order, so wakeups do too. */
    for (size_t index = 0u; index < service->goal_len && ok; index++) {
        const CettaDelayGoal *goal = &service->goals[index].goal;
        if (!goal->suspended)
            continue;
        ok = enter(copy, 0u, goal, false) && move_places(copy, moved);
        moved[index] = copy->goal_len;
        if (ok) {
            copy->goals[copy->goal_len - 1u].bound = service->goals[index].bound;
            copy->goals[copy->goal_len - 1u].goal.serial = goal->serial;
        }
    }
    for (size_t index = service->woken.head; index < service->woken.len && ok; index++) {
        size_t goal = service->woken.items[index];
        if (service->goals[goal].goal.suspended) {
            ok = queue_room(&copy->woken, 1u);
            if (ok)
                copy->woken.items[copy->woken.len++] = moved[goal] - 1u;
        } else
            ok = enter(copy, 0u, &service->goals[goal].goal, true);
    }
    for (size_t index = service->found.head; index < service->found.len && ok; index += 2u) {
        size_t cell = service->found.items[index], other = service->found.items[index + 1u];
        size_t a = moved[cell], b = other == SIZE_MAX ? 0u : moved[other];
        if (!a || (other != SIZE_MAX && !b))
            continue;
        ok = queue_room(&copy->found, 2u);
        if (ok) {
            copy->found.items[copy->found.len++] = a - 1u;
            copy->found.items[copy->found.len++] = b - 1u;
        }
    }
    for (size_t index = service->pending.head; index < service->pending.len && ok; index++) {
        size_t law = moved[service->pending.items[index]];
        ok = !law || queue_room(&copy->pending, 1u);
        if (ok && law)
            copy->pending.items[copy->pending.len++] = law - 1u;
    }
    free(moved);
    if (!ok || !log_room(copy, 0u)) {
        cetta_delay_service_free(copy);
        return NULL;
    }
    copy->held = service->held;
    copy->slice = service->slice;
    copy->fresh = service->fresh;
    copy->client = service->client;
    copy->changes = service->changes;
    copy->log_len = 0u;
    return copy;
}
CettaDelayService *cetta_delay_service_clone(const CettaDelayService *service) {
    CettaDelayService *copy = service ? copy_of(service) : cetta_delay_service_new();
    if (copy && service && service->owner) {
        copy->owner = service->owner_ops.clone(service->owner);
        copy->owner_ops = service->owner_ops;
        if (!copy->owner) {
            cetta_delay_service_free(copy);
            return NULL;
        }
    }
    for (size_t i = 0u; copy && i < copy->goal_len; ++i)
        copy->goals[i].goal.inherited = true;
    return copy;
}
