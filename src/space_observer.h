#ifndef CETTA_SPACE_OBSERVER_H
#define CETTA_SPACE_OBSERVER_H

#include <stdbool.h>
#include <stdint.h>

/* ── Observation Coarsening Lattice ─────────────────────────────────────── */

/* Exact 7-demand observation lattice on completed runs:
 *   TIMED    : exact completion ticks and every fuel-cutoff prefix
 *   ORDERED  : ordered answer list (preserving order & duplicates)
 *   BAG      : unordered answer multiset (preserving payload & multiplicity)
 *   COUNT    : total cardinality
 *   FIRST    : first answer witness
 *   PRESENCE : non-emptiness on completed run
 *   ABSENCE  : emptiness on completed run (Boolean dual of PRESENCE) */
typedef enum SpaceObserverKind {
    SPACE_OBSERVER_TIMED = 0,
    SPACE_OBSERVER_ORDERED = 1,
    SPACE_OBSERVER_BAG = 2,
    SPACE_OBSERVER_COUNT = 3,
    SPACE_OBSERVER_FIRST = 4,
    SPACE_OBSERVER_PRESENCE = 5,
    SPACE_OBSERVER_ABSENCE = 6,
} SpaceObserverKind;

#define SPACE_OBSERVER_COUNT_KINDS 7u

/* Exact 49-pair classification of whether a fast path proved sound for
 * `proved` automatically serves a caller observing `requested` on completed
 * runs. */
static inline bool space_observer_licenses(SpaceObserverKind proved,
                                           SpaceObserverKind requested) {
    static const uint8_t k_masks[7] = {
        /* TIMED    */ 0x7Fu,
        /* ORDERED  */ (1u << 1) | (1u << 2) | (1u << 3) | (1u << 4) | (1u << 5) | (1u << 6),
        /* BAG      */ (1u << 2) | (1u << 3) | (1u << 5) | (1u << 6),
        /* COUNT    */ (1u << 3) | (1u << 5) | (1u << 6),
        /* FIRST    */ (1u << 4) | (1u << 5) | (1u << 6),
        /* PRESENCE */ (1u << 5) | (1u << 6),
        /* ABSENCE  */ (1u << 5) | (1u << 6),
    };
    unsigned p = (unsigned)proved;
    unsigned r = (unsigned)requested;
    return p < SPACE_OBSERVER_COUNT_KINDS &&
           r < SPACE_OBSERVER_COUNT_KINDS &&
           ((k_masks[p] & (1u << r)) != 0u);
}

/* A caller with an explicit finite fuel budget (`fuel >= 0`) observes exact
 * ticks and fuel cutoffs (`SPACE_OBSERVER_TIMED`), refusing macro-step
 * shortcuts sound only for coarser completed-run observations. */
static inline SpaceObserverKind space_observer_from_fuel(
        SpaceObserverKind base, int fuel) {
    return fuel >= 0 ? SPACE_OBSERVER_TIMED : base;
}

#endif /* CETTA_SPACE_OBSERVER_H */
