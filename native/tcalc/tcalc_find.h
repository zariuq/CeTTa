/* Ordered Transform search over a store. The controller owns the order
 * of questions and backtracking. The carrier owns the pinned row cursors
 * and solver checkpoints. See Machines.Cursor.OrderedAlternatives and
 * Machines.Cursor.TransformChoices. */
#ifndef CETTA_TCALC_FIND_H
#define CETTA_TCALC_FIND_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* A bound read projects an ordered list of matches or enforces
 * an exact cardinality on it. A negative may be known from a prefix,
 * a positive always needs the end of the question. A producer which
 * fails or is interrupted has not established exhaustion. */
typedef struct {
    uint64_t expected;
    bool exact;
} TcRegionDemand;

typedef enum {
    TC_REGION_MORE,
    TC_REGION_REFUSED,
    TC_REGION_ANSWERED
} TcRegionResult;

static inline uint64_t tc_region_limit(TcRegionDemand demand) {
    return demand.exact && demand.expected < UINT64_MAX ? demand.expected + 1 : 0;
}

static inline TcRegionResult tc_region_result(TcRegionDemand demand, uint64_t found, bool ended) {
    if (demand.exact && found > demand.expected) return TC_REGION_REFUSED;
    if (!ended) return TC_REGION_MORE;
    return demand.exact && found != demand.expected ? TC_REGION_REFUSED : TC_REGION_ANSWERED;
}

typedef enum {
    TC_FIND_OPEN,       /* open the next port under the preceding bindings */
    TC_FIND_FETCH,      /* next row of its entry view */
    TC_FIND_SOLVE,      /* one substitution for this row */
    TC_FIND_RESTORE,    /* undo the attempt, more solutions for this row? */
    TC_FIND_CLOSE,      /* release the exhausted port */
    TC_FIND_CHECK,      /* validate the entire selection */
    TC_FIND_SELECTED,   /* a result, including one with no outputs */
    TC_FIND_EXHAUSTED
} TcFindAction;

typedef struct {
    size_t count, at;
    TcFindAction action;
} TcFindCursor;

static inline TcFindCursor tc_find_start(size_t count) {
    return (TcFindCursor){count, 0, count ? TC_FIND_OPEN : TC_FIND_CHECK};
}

/* A negative reply is local to the current question. Errors, invalid
 * snapshots and interruption must leave the loop separately. At SELECTED
 * only the consumer of a stream of answers may request another one. */
static inline void tc_find_reply(TcFindCursor *s, bool yes) {
    switch (s->action) {
    case TC_FIND_OPEN:
        if (!yes) break;
        s->action = TC_FIND_FETCH;
        return;
    case TC_FIND_FETCH:
        s->action = yes ? TC_FIND_SOLVE : TC_FIND_CLOSE;
        return;
    case TC_FIND_SOLVE:
        if (!yes) s->action = TC_FIND_RESTORE;
        else {
            ++s->at;
            s->action = s->at == s->count ? TC_FIND_CHECK : TC_FIND_OPEN;
        }
        return;
    case TC_FIND_RESTORE:
        s->action = yes ? TC_FIND_SOLVE : TC_FIND_FETCH;
        return;
    case TC_FIND_CHECK:
        if (!yes) break;
        s->action = TC_FIND_SELECTED;
        return;
    case TC_FIND_SELECTED:
    case TC_FIND_CLOSE:
        break;
    case TC_FIND_EXHAUSTED:
        return;
    }
    if (!s->at) s->action = TC_FIND_EXHAUSTED;
    else {
        --s->at;
        s->action = TC_FIND_RESTORE;
    }
}

/* Number of opened ports. Release them in reverse order when stopping
 * before exhaustion. A failed OPEN must clean up its own partial view. */
static inline size_t tc_find_opened(const TcFindCursor *s) {
    return s->at + (size_t)(s->action == TC_FIND_FETCH || s->action == TC_FIND_SOLVE ||
                            s->action == TC_FIND_RESTORE || s->action == TC_FIND_CLOSE);
}

#endif
