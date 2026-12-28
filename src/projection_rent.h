#ifndef CETTA_PROJECTION_RENT_H
#define CETTA_PROJECTION_RENT_H

#include <stdbool.h>
#include <stdint.h>

/* A projection is paid for by rows that another known coordinate
 * refuted. Credit belongs to that demand. Changing the columns forgets
 * it. Buying a projection never redirects a scan already in progress.
 * See Machines.Cursor.ProjectionRent. */
typedef struct {
    uint32_t columns, rejected;
    uint64_t refuted;
} CettaProjectionRent;

static inline bool cetta_projection_due(CettaProjectionRent *r, uint32_t columns,
                                        uint64_t price) {
    if (r->columns != columns)
        *r = (CettaProjectionRent){.columns = columns};
    return r->refuted && r->refuted >= price;
}

static inline void cetta_projection_refuted(CettaProjectionRent *r, uint32_t rejected) {
    rejected &= r->columns;
    if (rejected && r->refuted < UINT64_MAX) {
        ++r->refuted;
        r->rejected |= rejected;
    }
}

static inline void cetta_projection_spend(CettaProjectionRent *r) {
    r->refuted = 0;
    r->rejected = 0;
}

/* Keep a demand projection while the population is within a factor
 * of two of the last use. For each key, the initial population plus
 * twice the total variation pays for rebuilding at those boundaries
 * (ProjectionRent.Scale.amortized). Division avoids overflow. */
static inline bool cetta_projection_retained(uint64_t observed, uint64_t current) {
    return observed > current / 2 && current > observed / 2;
}

#endif
