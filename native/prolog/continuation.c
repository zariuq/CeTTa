#include "internal.h"
#include "continuation.h"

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

static bool storage(const void *payload, CettaContinuationStorage *out) {
    const Suspension *saved = payload;
    Pl *p = saved->owner;
    const PlControl *q = &saved->run;
    *out = (CettaContinuationStorage){.exclusive_bytes = sizeof(*saved)};
    if (!p)
        return true;
    out->exclusive_bytes +=
        p->labels.capacity * sizeof(uint64_t) + q->capacity * sizeof(Choice) +
        q->trail_cap * sizeof(Term *) + q->vars.cap * sizeof(Variable) +
        q->delays.capacity * sizeof(Term *) + p->journal.capacity * sizeof(PlChange) +
        pl_scan_bytes(q->scan) + pl_collected_bytes(q->collecting) +
        arena_accounted_live_bytes(p->heap) + arena_accounted_live_bytes(p->saved);
    if (p->globals) {
        out->exclusive_bytes += p->globals->capacity * sizeof(Update);
        if (p->globals->transfer)
            out->exclusive_bytes += arena_accounted_live_bytes(p->globals->transfer);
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
