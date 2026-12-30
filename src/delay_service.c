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
} DelayUndoKind;

typedef struct {
    DelayUndoKind kind;
    uint32_t trail_mark;
    uint32_t goal;
} DelayUndo;

/* One variable a goal waits on.  A bucket chains the records of the goals
 * still suspended, newest first: a woken or withdrawn goal's records leave
 * their chains, and return to their place in that order when the change is
 * undone, so a chain never holds a goal that no longer waits. */
typedef struct {
    VarId var;
    uint32_t goal;
    uint32_t next;
} DelayWatch;

typedef struct {
    CettaDelayGoal goal;
    ArenaMark storage;
    uint32_t first_watch;
    /* Its watch records: one per variable while it waits, none when it was
     * queued at once. */
    uint32_t watch_count;
} DelayGoalRecord;

/* An edit retains a replaced payload or the positions of one removed
 * watch. Its variable can occur more than once in the retained list. */
typedef struct DelayEdit {
    struct DelayEdit *previous;
    ArenaMark storage;
    union {
        Atom *payload;
        struct { uint32_t watch, count; };
    };
    bool inherited;
    uint32_t positions[];
} DelayEdit;

struct CettaDelayService {
    CettaDelayOwnerOps owner_ops;
    void *owner;
    Arena arena;
    DelayGoalRecord *goals;
    uint32_t goal_len;
    uint32_t goal_cap;
    DelayWatch *watches;
    uint32_t watch_len;
    uint32_t watch_cap;
    /* Records in the chains: those of the suspended goals. */
    uint32_t linked;
    uint32_t *buckets;
    uint32_t bucket_cap;
    uint32_t suspended;
    uint32_t *queue;
    uint32_t queue_head;
    uint32_t queue_len;
    uint32_t queue_cap;
    DelayUndo *log;
    uint32_t log_len;
    uint32_t log_cap;
    DelayEdit *edits;
};

void cetta_delay_service_storage_census(const CettaDelayService *service,
        CettaStorageCensus *census) {
    if (!service || !cetta_storage_object(census, service, sizeof(*service), CETTA_STORAGE_BLOCK)) return;
    if (service->goal_len > service->goal_cap || service->watch_len > service->watch_cap ||
        service->queue_len > service->queue_cap || service->log_len > service->log_cap) {
        cetta_storage_refuse(census, "DelayStorageShape"); return;
    }
    arena_storage_census(&service->arena, census);
    cetta_storage_array(census, service->goals, service->goal_cap, sizeof(*service->goals), 0u);
    cetta_storage_array(census, service->watches, service->watch_cap, sizeof(*service->watches), 0u);
    cetta_storage_array(census, service->buckets, service->bucket_cap, sizeof(*service->buckets), 0u);
    cetta_storage_array(census, service->queue, service->queue_cap, sizeof(*service->queue), 0u);
    cetta_storage_array(census, service->log, service->log_cap, sizeof(*service->log), 0u);
    if (service->owner) cetta_storage_refuse(census, "OpaqueDelayedSolver");
}

static uint32_t delay_bucket(VarId var, uint32_t cap) {
    uint64_t h = var_id_mix(var) * 0x9E3779B97F4A7C15ull;
    return (uint32_t)(h >> 32) & (cap - 1u);
}

static bool delay_grow(void **items, uint32_t *cap, uint32_t need,
                       size_t size) {
    if (need <= *cap)
        return true;
    uint32_t next = *cap ? *cap : 8u;
    while (next < need) {
        if (next > UINT32_MAX / 2u)
            return false;
        next *= 2u;
    }
    void *grown = cetta_realloc(*items, size * (size_t)next);
    if (!grown)
        return false;
    *items = grown;
    *cap = next;
    return true;
}

static bool delay_log(CettaDelayService *service, DelayUndoKind kind,
                      uint32_t trail_mark, uint32_t goal) {
    if (!delay_grow((void **)&service->log, &service->log_cap,
                    service->log_len + 1u, sizeof(*service->log)))
        return false;
    service->log[service->log_len++] =
        (DelayUndo){kind, trail_mark, goal};
    return true;
}

/* Chain the records of every suspended goal into buckets of capacity `cap`,
 * oldest first, so each chain is newest first again. */
static bool delay_rehash(CettaDelayService *service, uint32_t cap) {
    uint32_t *buckets = cetta_malloc(sizeof(*buckets) * (size_t)cap);
    if (!buckets)
        return false;
    memset(buckets, 0, sizeof(*buckets) * (size_t)cap);
    for (uint32_t index = 0u; index < service->watch_len; index++) {
        DelayWatch *watch = &service->watches[index];
        if (watch->goal == UINT32_MAX || !service->goals[watch->goal].goal.suspended)
            continue;
        uint32_t bucket = delay_bucket(watch->var, cap);
        watch->next = buckets[bucket];
        buckets[bucket] = index + 1u;
    }
    free(service->buckets);
    service->buckets = buckets;
    service->bucket_cap = cap;
    return true;
}

/* Take record `index` out of its chain. */
static void delay_unlink(CettaDelayService *service, uint32_t index) {
    uint32_t *link = &service->buckets[
        delay_bucket(service->watches[index].var, service->bucket_cap)];
    while (*link && *link != index + 1u)
        link = &service->watches[*link - 1u].next;
    if (*link)
        *link = service->watches[index].next;
}

/* Put record `index` back in its chain, before the older records. */
static void delay_relink(CettaDelayService *service, uint32_t index) {
    uint32_t *link = &service->buckets[
        delay_bucket(service->watches[index].var, service->bucket_cap)];
    while (*link && *link > index + 1u)
        link = &service->watches[*link - 1u].next;
    service->watches[index].next = *link;
    *link = index + 1u;
}

static void delay_unlink_goal(CettaDelayService *service, uint32_t goal) {
    const DelayGoalRecord *record = &service->goals[goal];
    for (uint32_t w = 0u; w < record->watch_count; w++) {
        uint32_t at = record->first_watch + w;
        if (service->watches[at].goal != UINT32_MAX) {
            delay_unlink(service, at);
            service->linked--;
        }
    }
}

static void delay_relink_goal(CettaDelayService *service, uint32_t goal) {
    const DelayGoalRecord *record = &service->goals[goal];
    for (uint32_t w = record->watch_count; w > 0u; w--) {
        uint32_t at = record->first_watch + w - 1u;
        if (service->watches[at].goal != UINT32_MAX) {
            delay_relink(service, at);
            service->linked++;
        }
    }
}

CettaDelayService *cetta_delay_service_new(void) {
    CettaDelayService *service = cetta_malloc(sizeof(*service));
    if (!service)
        return NULL;
    *service = (CettaDelayService){0};
    arena_init_detached(&service->arena);
    arena_set_block_capacity(&service->arena, 4096u);
    if (!delay_rehash(service, 64u)) {
        arena_free(&service->arena);
        free(service);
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
    free(service->goals);
    free(service->watches);
    free(service->buckets);
    free(service->queue);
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
                        service->queue_head < service->queue_len);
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

bool cetta_delay_watches(const CettaDelayService *service, VarId var) {
    if (!cetta_delay_watching(service))
        return false;
    if (service->owner && service->owner_ops.watches(service->owner, var))
        return true;
    for (uint32_t cursor = service->buckets[
             delay_bucket(var, service->bucket_cap)];
         cursor; cursor = service->watches[cursor - 1u].next) {
        const DelayWatch *watch = &service->watches[cursor - 1u];
        if (var_id_eq(watch->var, var) && service->goals[watch->goal].goal.suspended)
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
    if (x->kind != ATOM_VAR || !cetta_delay_watches(test->service, x->var_id))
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

bool cetta_delay_suspend(CettaDelayService *service, uint32_t trail_mark,
                         CettaDelayClient client, Atom *goal,
                         const VarId *vars, uint32_t var_len,
                         bool bound_now) {
    if (!service || !goal || (var_len && !vars) ||
        service->goal_len == UINT32_MAX ||
        var_len > UINT32_MAX - service->watch_len ||
        !delay_grow((void **)&service->goals, &service->goal_cap,
                    service->goal_len + 1u, sizeof(*service->goals)) ||
        !delay_grow((void **)&service->watches, &service->watch_cap,
                    service->watch_len + var_len, sizeof(*service->watches)))
        return false;
    /* Reserve for the whole component, including a large first batch.
     * One doubling per call would leave its bucket chains growing with the
     * batch and make goal-local membership construction quadratic. */
    uint64_t needed = ((uint64_t)service->linked + var_len) * 2u;
    uint32_t bucket_cap = service->bucket_cap;
    while (bucket_cap < needed) {
        if (bucket_cap > UINT32_MAX / 2u)
            return false;
        bucket_cap *= 2u;
    }
    if (bucket_cap != service->bucket_cap && !delay_rehash(service, bucket_cap))
        return false;
    ArenaMark storage = arena_mark(&service->arena);
    Atom *owned = atom_deep_copy(&service->arena, goal);
    VarId *owned_vars = var_len
        ? arena_alloc(&service->arena, sizeof(*owned_vars) * var_len) : NULL;
    if (!owned || (var_len && !owned_vars)) {
        arena_reset(&service->arena, storage);
        return false;
    }
    if (var_len)
        memcpy(owned_vars, vars, sizeof(*owned_vars) * var_len);
    uint32_t index = service->goal_len;
    if (!delay_log(service, DELAY_UNDO_SUSPEND, trail_mark, index)) {
        arena_reset(&service->arena, storage);
        return false;
    }
    service->goals[service->goal_len++] = (DelayGoalRecord){
        .goal = {client, owned, owned_vars, var_len, !bound_now, false},
        .storage = storage,
        .first_watch = service->watch_len,
        .watch_count = 0u,
    };
    if (bound_now) {
        if (!delay_grow((void **)&service->queue, &service->queue_cap,
                        service->queue_len + 1u, sizeof(*service->queue)) ||
            !delay_log(service, DELAY_UNDO_WAKE, trail_mark, index))
            return false;
        service->queue[service->queue_len++] = index;
        return true;
    }
    for (uint32_t v = 0u; v < var_len; v++) {
        uint32_t bucket = delay_bucket(vars[v], service->bucket_cap);
        /* The retained variable list preserves sharing and occurrences.
         * Its watch index is a set: one binding wakes this goal once.
         * Only this newest goal's entries can contain a duplicate here. */
        uint32_t cursor = service->buckets[bucket];
        while (cursor && service->watches[cursor - 1u].goal == index) {
            if (var_id_eq(service->watches[cursor - 1u].var, vars[v]))
                break;
            cursor = service->watches[cursor - 1u].next;
        }
        if (cursor && service->watches[cursor - 1u].goal == index)
            continue;
        service->watches[service->watch_len] =
            (DelayWatch){vars[v], index, service->buckets[bucket]};
        service->buckets[bucket] = ++service->watch_len;
        service->goals[index].watch_count++;
    }
    service->linked += service->goals[index].watch_count;
    service->suspended++;
    return true;
}

/* The goals suspended on `var`, newest first, appended to the queue's
 * free tail; returns how many. */
static bool delay_gather(CettaDelayService *service, VarId var,
                         uint32_t *count) {
    *count = 0u;
    for (uint32_t cursor = service->buckets[
             delay_bucket(var, service->bucket_cap)];
         cursor; cursor = service->watches[cursor - 1u].next) {
        const DelayWatch *watch = &service->watches[cursor - 1u];
        if (!var_id_eq(watch->var, var) || !service->goals[watch->goal].goal.suspended)
            continue;
        if (!delay_grow((void **)&service->queue, &service->queue_cap,
                        service->queue_len + *count + 1u,
                        sizeof(*service->queue)))
            return false;
        service->queue[service->queue_len + (*count)++] = watch->goal;
    }
    return true;
}

bool cetta_delay_bound(CettaDelayService *service, uint32_t trail_mark,
                       VarId var) {
    if (!cetta_delay_watching(service))
        return true;
    if (service->owner && service->owner_ops.watches(service->owner, var) &&
        !service->owner_ops.bound(service->owner, trail_mark, var))
        return false;
    return cetta_delay_notify(service, trail_mark, var, NULL, NULL);
}

bool cetta_delay_notify(CettaDelayService *service, uint32_t trail_mark, VarId var,
                        CettaDelaySelect select, void *context) {
    if (!service || !service->suspended)
        return true;
    uint32_t count = 0u;
    if (!delay_gather(service, var, &count))
        return false;
    if (select && count) {
        uint32_t *items = service->queue + service->queue_len;
        uint32_t used = 0u;
        for (uint32_t i = 0u; i < count; ++i)
            if (select(context, &service->goals[items[i]].goal))
                items[used++] = items[i];
        count = used;
    }
    if (!count)
        return true;
    /* Remove a batch in index order, newest first. Rolling it back
     * restores the oldest first. Both operations can then work at the
     * head of a long chain for a single variable. All entries have one
     * mark, so reverse only the published queue to deliver FIFO. */
    if (count > UINT32_MAX - service->log_len ||
        !delay_grow((void **)&service->log, &service->log_cap,
                    service->log_len + count, sizeof(*service->log)))
        return false;
    uint32_t *woken = service->queue + service->queue_len;
    for (uint32_t index = 0u; index < count; index++) {
        uint32_t goal = woken[index];
        service->log[service->log_len++] = (DelayUndo){DELAY_UNDO_WAKE, trail_mark, goal};
        service->goals[goal].goal.suspended = false;
        service->suspended--;
        delay_unlink_goal(service, goal);
    }
    for (uint32_t low = 0u, high = count; low + 1u < high; low++, high--) {
        uint32_t held = woken[low];
        woken[low] = woken[high - 1u];
        woken[high - 1u] = held;
    }
    service->queue_len += count;
    return true;
}

static bool withdraw_one(CettaDelayService *s, uint32_t mark, uint32_t index) {
    if (!delay_log(s, DELAY_UNDO_WITHDRAW, mark, index))
        return false;
    s->goals[index].goal.suspended = false;
    s->suspended--;
    delay_unlink_goal(s, index);
    return true;
}

static bool revise_one(CettaDelayService *s, uint32_t mark, uint32_t index, Atom *payload) {
    CettaDelayGoal *g = &s->goals[index].goal;
    ArenaMark before = arena_mark(&s->arena);
    Atom *owned = atom_deep_copy(&s->arena, payload);
    if (!owned || !arena_try_reserve(&s->arena, sizeof(DelayEdit)) ||
        !delay_log(s, DELAY_UNDO_REVISE, mark, index)) {
        arena_reset(&s->arena, before);
        return false;
    }
    DelayEdit *edit = arena_alloc(&s->arena, sizeof(*edit));
    *edit = (DelayEdit){.previous = s->edits, .storage = before, .payload = g->goal,
                        .inherited = g->inherited};
    s->edits = edit;
    g->goal = owned;
    g->inherited = false;
    return true;
}

bool cetta_delay_revise(CettaDelayService *s, uint32_t mark, VarId var,
                        const CettaDelayGoal *current, Atom *payload) {
    if (!s || !current)
        return false;
    for (uint32_t at = s->buckets[delay_bucket(var, s->bucket_cap)]; at;) {
        const DelayWatch *watch = &s->watches[at - 1u];
        at = watch->next;
        uint32_t index = watch->goal;
        if (&s->goals[index].goal != current || !var_id_eq(var, watch->var))
            continue;
        return payload ? revise_one(s, mark, index, payload) : withdraw_one(s, mark, index);
    }
    return false;
}

bool cetta_delay_withdraw(CettaDelayService *service, uint32_t trail_mark,
                          VarId var) {
    if (!cetta_delay_watching(service))
        return true;
    if (service->owner && service->owner_ops.watches(service->owner, var) &&
        !service->owner_ops.withdraw(service->owner, trail_mark, var))
        return false;
    uint32_t count = 0u;
    if (!delay_gather(service, var, &count))
        return false;
    /* The gathered goals sit past the queue's end, which does not move. */
    for (uint32_t index = 0u; index < count; index++) {
        uint32_t goal = service->queue[service->queue_len + index];
        if (!withdraw_one(service, trail_mark, goal))
            return false;
    }
    return true;
}

static bool unwatch_one(CettaDelayService *s, uint32_t mark, uint32_t index, VarId var) {
    DelayGoalRecord *record = &s->goals[index];
    CettaDelayGoal *g = &record->goal;
    uint32_t matches = 0;
    for (uint32_t j = 0; j < g->var_len; ++j)
        matches += var_id_eq(g->vars[j], var);
    if (matches == g->var_len)
        return withdraw_one(s, mark, index);
    uint32_t at = record->first_watch;
    while (!var_id_eq(s->watches[at].var, var))
        ++at;
    size_t bytes = sizeof(DelayEdit) + (size_t)matches * sizeof(uint32_t);
    ArenaMark before = arena_mark(&s->arena);
    if (!arena_try_reserve(&s->arena, bytes) || !delay_log(s, DELAY_UNDO_UNWATCH, mark, index))
        return false;
    DelayEdit *edit = arena_alloc(&s->arena, bytes);
    *edit = (DelayEdit){.previous = s->edits, .storage = before, .watch = at, .count = 0,
                        .inherited = g->inherited};
    s->edits = edit;
    g->inherited = false;
    uint32_t kept = 0;
    for (uint32_t j = 0; j < g->var_len; ++j) {
        if (var_id_eq(g->vars[j], var))
            edit->positions[edit->count++] = j;
        else
            g->vars[kept++] = g->vars[j];
    }
    g->var_len = kept;
    delay_unlink(s, at);
    s->watches[at].goal = UINT32_MAX;
    s->linked--;
    return true;
}

bool cetta_delay_unwatch(CettaDelayService *s, uint32_t mark, VarId var) {
    if (!cetta_delay_watches(s, var))
        return true;
    if (s->owner && s->owner_ops.watches(s->owner, var) && !cetta_delay_materialize(s, mark))
        return false;
    uint32_t count;
    if (!delay_gather(s, var, &count))
        return false;
    for (uint32_t i = 0; i < count; ++i)
        if (!unwatch_one(s, mark, s->queue[s->queue_len + i], var))
            return false;
    return true;
}

bool cetta_delay_has_woken(const CettaDelayService *service) {
    return service && service->queue_head < service->queue_len;
}

bool cetta_delay_take_woken(CettaDelayService *service, uint32_t trail_mark,
                            CettaDelayGoal *goal) {
    if (!cetta_delay_has_woken(service))
        return false;
    uint32_t index = service->queue[service->queue_head];
    if (!delay_log(service, DELAY_UNDO_TAKE, trail_mark, index))
        return false;
    service->queue_head++;
    *goal = service->goals[index].goal;
    return true;
}

/* Give G back the occurrences of the variable that EDIT has removed. */
static void watch_again(const CettaDelayService *s, const DelayEdit *edit, CettaDelayGoal *g) {
    uint32_t kept = g->var_len, n = edit->count;
    g->var_len += n;
    for (uint32_t j = g->var_len; j > 0 && n; --j) {
        if (edit->positions[n - 1] == j - 1) {
            g->vars[j - 1] = s->watches[edit->watch].var;
            --n;
        } else
            g->vars[j - 1] = g->vars[--kept];
    }
}

void cetta_delay_rollback(CettaDelayService *service, uint32_t trail_mark) {
    if (!service)
        return;
    if (service->owner)
        service->owner_ops.rollback(service->owner, trail_mark);
    while (service->log_len > 0u &&
           service->log[service->log_len - 1u].trail_mark >= trail_mark) {
        DelayUndo undo = service->log[--service->log_len];
        DelayGoalRecord *record = &service->goals[undo.goal];
        switch (undo.kind) {
        case DELAY_UNDO_SUSPEND:
            /* The newest goal: its records are the newest, each at the head
             * of its chain while it waits. */
            if (record->goal.suspended) {
                delay_unlink_goal(service, undo.goal);
                service->suspended--;
            }
            service->watch_len = record->first_watch;
            arena_reset(&service->arena, record->storage);
            service->goal_len--;
            break;
        case DELAY_UNDO_WAKE:
            /* Undone before its suspension's own entry: back to suspended,
             * which that entry then removes. */
            service->queue_len--;
            record->goal.suspended = true;
            service->suspended++;
            delay_relink_goal(service, undo.goal);
            break;
        case DELAY_UNDO_TAKE:
            service->queue_head--;
            break;
        case DELAY_UNDO_WITHDRAW:
            record->goal.suspended = true;
            service->suspended++;
            delay_relink_goal(service, undo.goal);
            break;
        case DELAY_UNDO_REVISE: {
            DelayEdit *edit = service->edits;
            service->edits = edit->previous;
            record->goal.goal = edit->payload;
            record->goal.inherited = edit->inherited;
            arena_reset(&service->arena, edit->storage);
            break;
        }
        case DELAY_UNDO_UNWATCH: {
            DelayEdit *edit = service->edits;
            service->edits = edit->previous;
            service->watches[edit->watch].goal = undo.goal;
            watch_again(service, edit, &record->goal);
            record->goal.inherited = edit->inherited;
            delay_relink(service, edit->watch);
            service->linked++;
            arena_reset(&service->arena, edit->storage);
            break;
        }
        }
    }
}

void cetta_delay_commit(CettaDelayService *service) {
    if (service) {
        if (service->owner)
            service->owner_ops.commit(service->owner);
        service->log_len = 0u;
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
    uint32_t from = 0u;
    while (from < service->log_len &&
           (kept_len == 0u || service->log[from].trail_mark < kept[0]))
        from++;
    uint32_t position = 0u;
    for (uint32_t index = from; index < service->log_len; index++) {
        uint32_t mark = service->log[index].trail_mark;
        while (position + 1u < kept_len && kept[position + 1u] <= mark)
            position++;
        DelayUndo undo = service->log[index];
        undo.trail_mark = position;
        service->log[index - from] = undo;
    }
    service->log_len -= from;
}

/* A goal as it was from the state FIRST on until the state END. ORIGINAL is
 * its payload, which a projection can replace. */
typedef struct {
    CettaDelayGoal goal;
    Atom *original;
    uint32_t index, first, end;
} DelayVersion;
typedef struct {
    DelayVersion *items;
    uint32_t len, cap;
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
    v->items[v->len].original = open->goal.goal;
    v->items[v->len++].first = first;
    return true;
}
/* The first of the states that has a change recorded at MARK. */
static uint32_t state_with(const uint32_t *marks, uint32_t count, uint32_t mark) {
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
/* O was changed by UNDO. Make it what it was before. EDIT is the latest one
 * that has not been read. */
static bool version_before(const CettaDelayService *s, DelayUndo undo, const DelayEdit **edit,
                           CettaDelayGoal *goal, Arena *lists) {
    switch (undo.kind) {
    case DELAY_UNDO_TAKE: break;
    case DELAY_UNDO_WAKE:
    case DELAY_UNDO_WITHDRAW: goal->suspended = true; break;
    case DELAY_UNDO_SUSPEND: goal->suspended = false; break;
    case DELAY_UNDO_REVISE:
        goal->goal = (*edit)->payload;
        goal->inherited = (*edit)->inherited;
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
static bool versions_read(const CettaDelayService *s, const uint32_t *marks, uint32_t count,
                          DelayVersions *v) {
    *v = (DelayVersions){0};
    arena_init_detached(&v->lists);
    if (!s || !s->goal_len)
        return true;
    DelayVersion *open = cetta_malloc(s->goal_len * sizeof(*open));
    if (!open)
        return false;
    for (uint32_t i = 0u; i < s->goal_len; ++i)
        open[i] = (DelayVersion){.goal = s->goals[i].goal, .index = i, .end = count};
    bool ok = true;
    const DelayEdit *edit = s->edits;
    for (uint32_t i = s->log_len; i-- > 0u && ok;) {
        DelayUndo undo = s->log[i];
        DelayVersion *o = &open[undo.goal];
        if (undo.kind == DELAY_UNDO_TAKE)
            continue;
        uint32_t state = state_with(marks, count, undo.trail_mark);
        ok = (!o->goal.suspended || version_seen(v, o, state)) &&
             version_before(s, undo, &edit, &o->goal, &v->lists);
        o->end = state;
    }
    /* What was suspended before the first change that can be undone. */
    for (uint32_t i = 0u; i < s->goal_len && ok; ++i)
        ok = !open[i].goal.suspended || version_seen(v, &open[i], 0u);
    free(open);
    if (ok && v->len)
        qsort(v->items, v->len, sizeof(*v->items), by_goal_and_state);
    return ok;
}

bool cetta_delay_visit_versions(const CettaDelayService *service, const uint32_t *marks,
                                uint32_t count, CettaDelayVersionVisit visit, void *context) {
    DelayVersions v;
    bool ok = versions_read(service, marks, count, &v);
    for (uint32_t i = 0u; i < v.len && ok; ++i)
        ok = visit(context, v.items[i].index, &v.items[i].goal, v.items[i].first,
                   v.items[i].end - 1u);
    versions_free(&v);
    return ok;
}

static int by_goal(const void *left, const void *right) {
    const DelayVersion *a = left, *b = right;
    return (a->index > b->index) - (a->index < b->index);
}
bool cetta_delay_visit_changes(const CettaDelayService *s, uint32_t mark,
                               CettaDelayChangeVisit visit, void *context) {
    uint32_t from = s ? s->log_len : 0u;
    while (from > 0u && s->log[from - 1u].trail_mark > mark)
        --from;
    uint32_t len = s ? s->log_len - from : 0u, count = 0u;
    if (!len)
        return true;
    DelayVersion *then = cetta_malloc(len * sizeof(*then));
    if (!then)
        return false;
    for (uint32_t i = 0u; i < len; ++i)
        then[i].index = s->log[from + i].goal;
    qsort(then, len, sizeof(*then), by_goal);
    for (uint32_t i = 0u; i < len; ++i)
        if (!count || then[count - 1u].index != then[i].index) {
            then[count] = then[i];
            then[count].goal = s->goals[then[count].index].goal;
            ++count;
        }
    Arena lists;
    arena_init_detached(&lists);
    const DelayEdit *edit = s->edits;
    bool ok = true;
    for (uint32_t i = s->log_len; i-- > from && ok;) {
        DelayVersion key = {.index = s->log[i].goal};
        DelayVersion *of = bsearch(&key, then, count, sizeof(*then), by_goal);
        ok = version_before(s, s->log[i], &edit, &of->goal, &lists);
    }
    for (uint32_t i = 0u; i < count && ok; ++i)
        ok = visit(context, &s->goals[then[i].index].goal,
                   then[i].goal.suspended ? &then[i].goal : NULL);
    arena_free(&lists);
    free(then);
    return ok;
}

/* What happens to a goal in the state STATE: it ENDS, or it is a new version
 * from there on. */
typedef struct {
    uint32_t state, version;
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
static bool version_change(CettaDelayService *s, uint32_t state, uint32_t index,
                           const DelayVersion *was, const DelayVersion *is) {
    for (uint32_t i = 0u, j = 0u; i < was->goal.var_len; ++i) {
        VarId var = was->goal.vars[i];
        if (j < is->goal.var_len && var_id_eq(var, is->goal.vars[j])) {
            ++j;
            continue;
        }
        bool watched = false;
        for (uint32_t k = 0u; k < s->goals[index].goal.var_len && !watched; ++k)
            watched = var_id_eq(s->goals[index].goal.vars[k], var);
        if (watched && !unwatch_one(s, state, index, var))
            return false;
    }
    return was->original == is->original || revise_one(s, state, index, is->goal.goal);
}

CettaDelayService *cetta_delay_service_project(const CettaDelayService *service,
                                               const uint32_t *marks, uint32_t count,
                                               CettaDelayVersionChoice choose, void *context) {
    if (service && (service->owner || cetta_delay_has_woken(service)))
        return NULL;
    DelayVersions v;
    DelayStep *steps = NULL;
    uint32_t *moved = NULL, len = 0u, taken = 0u;
    CettaDelayService *out = cetta_delay_service_new();
    bool ok = versions_read(service, marks, count, &v) && out;
    for (uint32_t i = 0u; i < v.len && ok; ++i) {
        DelayVersion *version = &v.items[i];
        size_t bytes = version->goal.var_len * sizeof(VarId);
        ok = arena_try_reserve(&v.lists, bytes);
        if (!ok)
            break;
        VarId *own = arena_alloc(&v.lists, bytes);
        memcpy(own, version->goal.vars, bytes);
        version->goal.vars = own;
        if (choose(context, version->index, &version->goal, version->first, version->end - 1u))
            v.items[taken++] = *version;
    }
    if (ok && taken) {
        steps = cetta_malloc(2u * (size_t)taken * sizeof(*steps));
        moved = cetta_malloc(service->goal_len * sizeof(*moved));
        ok = steps && moved;
    }
    for (uint32_t i = 0u; i < taken && ok; ++i) {
        const DelayVersion *version = &v.items[i];
        steps[len++] = (DelayStep){version->first, i, false};
        bool last = i + 1u == taken || v.items[i + 1u].index != version->index;
        if (last && version->end < count)
            steps[len++] = (DelayStep){version->end, i, true};
    }
    if (ok && len)
        qsort(steps, len, sizeof(*steps), by_state);
    for (uint32_t i = 0u; i < len && ok; ++i) {
        const DelayVersion *version = &v.items[steps[i].version];
        const CettaDelayGoal *g = &version->goal;
        bool first = !steps[i].version || version[-1].index != version->index;
        if (steps[i].ends)
            ok = withdraw_one(out, steps[i].state, moved[version->index]);
        else if (!first)
            ok = version_change(out, steps[i].state, moved[version->index], version - 1, version);
        else {
            moved[version->index] = out->goal_len;
            ok = cetta_delay_suspend(out, steps[i].state, g->client, g->goal, g->vars, g->var_len,
                                     false);
            if (ok)
                out->goals[moved[version->index]].goal.inherited = g->inherited;
        }
    }
    free(steps);
    free(moved);
    versions_free(&v);
    if (ok)
        return out;
    cetta_delay_service_free(out);
    return NULL;
}

size_t cetta_delay_service_bytes(const CettaDelayService *s) {
    return !s ? 0u : s->arena.live_bytes + s->goal_len * sizeof(*s->goals) +
                     s->watch_len * sizeof(*s->watches) + s->log_len * sizeof(*s->log) +
                     s->queue_len * sizeof(*s->queue);
}

bool cetta_delay_visit_live(const CettaDelayService *service,
                            bool (*visit)(void *context,
                                          const CettaDelayGoal *goal),
                            void *context) {
    if (!service)
        return true;
    for (uint32_t index = 0u; index < service->goal_len; index++) {
        const CettaDelayGoal *goal = &service->goals[index].goal;
        if (goal->suspended && !visit(context, goal))
            return false;
    }
    for (uint32_t index = service->queue_head; index < service->queue_len;
         index++) {
        if (!visit(context, &service->goals[service->queue[index]].goal))
            return false;
    }
    return true;
}

typedef struct {
    const CettaDelayGoal **items;
    uint32_t len, cap;
} DelayReachGoals;

static bool delay_reach_goal(void *context, const CettaDelayGoal *goal) {
    DelayReachGoals *goals = context;
    if (!goal || !goal->goal || (goal->var_len && !goal->vars) ||
        goals->len == UINT32_MAX ||
        !delay_grow((void **)&goals->items, &goals->cap, goals->len + 1u,
                     sizeof(*goals->items)))
        return false;
    goals->items[goals->len++] = goal;
    return true;
}

bool cetta_delay_materialize(CettaDelayService *service, uint32_t mark) {
    if (!service || !service->owner)
        return true;
    DelayReachGoals owned = {0};
    bool ok = service->owner_ops.goals(service->owner, delay_reach_goal, &owned);
    for (uint32_t at = 0; ok && at < owned.len; at++) {
        const CettaDelayGoal *goal = owned.items[at];
        ok = cetta_delay_suspend(service, mark, goal->client, goal->goal,
                                  goal->vars, goal->var_len, false);
        if (ok)
            service->goals[service->goal_len - 1u].goal.inherited = goal->inherited;
    }
    free(owned.items);
    return ok && service->owner_ops.reset(service->owner, mark);
}

typedef struct {
    VarId *pending;
    uint32_t len, cap, found;
} DelayClosure;

/* A goal is selected by occurrence. Multiple paths to its variables
 * contribute no additional copies or wakeups. */
static bool reach_goal(DelayClosure *c, const CettaDelayGoal *goal, bool *seen) {
    if (*seen || !goal->suspended)
        return true;
    if (c->found == UINT32_MAX || goal->var_len > UINT32_MAX - c->len ||
        !delay_grow((void **)&c->pending, &c->cap, c->len + goal->var_len, sizeof(*c->pending)))
        return false;
    *seen = true;
    c->found++;
    if (goal->var_len)
        memcpy(c->pending + c->len, goal->vars, (size_t)goal->var_len * sizeof(*c->pending));
    c->len += goal->var_len;
    return true;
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
    if (!ok) {
        free(owned.items);
        return false;
    }
    /* Build an observation-local index for retained goal views. Ordinary
     * goals keep their existing index; neither inventory is duplicated in
     * the persistent branch state. Both participate in the same closure. */
    uint32_t watch_len = 0u, bucket_cap = 64u;
    for (uint32_t at = 0; ok && at < owned.len; at++) {
        if (owned.items[at]->var_len > UINT32_MAX - watch_len)
            ok = false;
        else
            watch_len += owned.items[at]->var_len;
    }
    while (ok && bucket_cap / 2u < watch_len) {
        if (bucket_cap > UINT32_MAX / 2u)
            ok = false;
        else
            bucket_cap *= 2u;
    }
    uint32_t *buckets = ok && watch_len
        ? calloc(bucket_cap, sizeof(*buckets)) : NULL;
    DelayWatch *watches = ok && watch_len
        ? cetta_malloc((size_t)watch_len * sizeof(*watches)) : NULL;
    bool *reached = service->goal_len
        ? calloc(service->goal_len, sizeof(*reached)) : NULL;
    bool *owned_reached = owned.len ? calloc(owned.len, sizeof(*owned_reached)) : NULL;
    DelayClosure c = {0};
    ok = ok && (!watch_len || (buckets && watches)) &&
         (!service->goal_len || reached) && (!owned.len || owned_reached) &&
         delay_grow((void **)&c.pending, &c.cap, var_len, sizeof(*c.pending));
    uint32_t used = 0u;
    for (uint32_t at = 0; ok && at < owned.len; at++) {
        for (uint32_t v = 0; v < owned.items[at]->var_len; v++) {
            VarId var = owned.items[at]->vars[v];
            uint32_t bucket = delay_bucket(var, bucket_cap);
            watches[used] = (DelayWatch){var, at, buckets[bucket]};
            buckets[bucket] = ++used;
        }
    }
    if (ok && var_len) {
        memcpy(c.pending, vars, (size_t)var_len * sizeof(*c.pending));
        c.len = var_len;
    }
    if (proof) {
        for (uint32_t i = 0; ok && i < service->goal_len; ++i) {
            const CettaDelayGoal *goal = &service->goals[i].goal;
            if (!goal->inherited)
                ok = reach_goal(&c, goal, &reached[i]);
        }
        for (uint32_t i = 0; ok && i < owned.len; ++i)
            if (!owned.items[i]->inherited)
                ok = reach_goal(&c, owned.items[i], &owned_reached[i]);
    }
    while (ok && c.len) {
        VarId var = c.pending[--c.len];
        for (unsigned family = 0; ok && family < 2; family++) {
            const DelayWatch *index = family ? watches : service->watches;
            uint32_t cursor = family
                ? (watch_len ? buckets[delay_bucket(var, bucket_cap)] : 0u)
                : service->buckets[delay_bucket(var, service->bucket_cap)];
            for (; ok && cursor; cursor = index[cursor - 1u].next) {
                const DelayWatch *watch = &index[cursor - 1u];
                bool *seen = family ? owned_reached : reached;
                const CettaDelayGoal *goal = family ? owned.items[watch->goal]
                    : &service->goals[watch->goal].goal;
                if (var_id_eq(watch->var, var))
                    ok = reach_goal(&c, goal, &seen[watch->goal]);
            }
        }
    }
    const CettaDelayGoal **out = ok && c.found
        ? cetta_malloc((size_t)c.found * sizeof(*out)) : NULL;
    ok = ok && (!c.found || out);
    for (uint32_t at = 0; ok && at < service->goal_len; at++) {
        if (reached[at])
            out[(*count)++] = &service->goals[at].goal;
    }
    for (uint32_t at = 0; ok && at < owned.len; at++) {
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
    for (uint32_t cursor = service->buckets[
             delay_bucket(var, service->bucket_cap)];
         cursor; cursor = service->watches[cursor - 1u].next) {
        const DelayWatch *watch = &service->watches[cursor - 1u];
        const DelayGoalRecord *record = &service->goals[watch->goal];
        if (!var_id_eq(watch->var, var) || !record->goal.suspended)
            continue;
        if (count < capacity)
            goals[count] = &record->goal;
        count++;
    }
    if (service->owner) {
        DelayReachGoals owned = {0};
        if (!service->owner_ops.goals(service->owner, delay_reach_goal, &owned)) {
            free(owned.items);
            return UINT32_MAX;
        }
        for (uint32_t at = 0; at < owned.len; at++) {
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

CettaDelayService *cetta_delay_service_clone(const CettaDelayService *service) {
    CettaDelayService *copy = cetta_delay_service_new();
    if (!copy || !service)
        return copy;
    if (service->owner) {
        copy->owner = service->owner_ops.clone(service->owner);
        if (!copy->owner) {
            cetta_delay_service_free(copy);
            return NULL;
        }
        copy->owner_ops = service->owner_ops;
    }
    /* The suspended goals in their order, then the queue in its order: a
     * copy's goals keep their relative order, so wakeups do too. */
    for (uint32_t index = 0u; index < service->goal_len; index++) {
        const CettaDelayGoal *goal = &service->goals[index].goal;
        if (goal->suspended &&
            !cetta_delay_suspend(copy, 0u, goal->client, goal->goal,
                                 goal->vars, goal->var_len, false)) {
            cetta_delay_service_free(copy);
            return NULL;
        }
    }
    for (uint32_t index = service->queue_head; index < service->queue_len;
         index++) {
        const CettaDelayGoal *goal =
            &service->goals[service->queue[index]].goal;
        if (!cetta_delay_suspend(copy, 0u, goal->client, goal->goal,
                                 goal->vars, goal->var_len, true)) {
            cetta_delay_service_free(copy);
            return NULL;
        }
    }
    /* A fresh history: nothing in the copy is undone past its creation. */
    copy->log_len = 0u;
    for (uint32_t i = 0; i < copy->goal_len; ++i)
        copy->goals[i].goal.inherited = true;
    return copy;
}
