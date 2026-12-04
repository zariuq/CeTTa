#ifndef CETTA_MEGALODON_ABY_H
#define CETTA_MEGALODON_ABY_H

/*
 * Bounded aby proof search (oracle mg_aby.c and compiled GSLT MegalodonAbySearch.module):
 * finds a candidate proof of the goal an aby step leaves from the goal's context and
 * named hints within deterministic step and depth budgets (never wall-clock).
 *
 * Graded-check outcome contract:
 *   - MG_ABY_PROVED:          proof found and double-checked against the goal.
 *   - MG_ABY_EXHAUSTED_STEPS: deterministic step budget (or stack guard) ran out.
 *   - MG_ABY_EXHAUSTED_DEPTH: iterative deepening through aby_max_depth finished
 *                             without finding a proof (incomplete, NEVER a refutation).
 *   - MG_ABY_ERROR:           non-fatal search raise or error.
 */

#include "mg_elab_internal.h"

typedef enum {
    MG_ABY_PROVED = 0,
    MG_ABY_EXHAUSTED_STEPS = 1,
    MG_ABY_EXHAUSTED_DEPTH = 2,
    MG_ABY_ERROR = 3
} MgAbyOutcome;

static inline const char *mg_aby_outcome_reason(MgAbyOutcome outcome) {
    switch (outcome) {
    case MG_ABY_PROVED: return "proved";
    case MG_ABY_EXHAUSTED_STEPS: return "aby-exhausted-steps";
    case MG_ABY_EXHAUSTED_DEPTH: return "aby-exhausted-depth";
    case MG_ABY_ERROR: return "aby-error";
    }
    return "aby-error";
}

typedef struct {
    MgAbyOutcome outcome;      /* exact graded-check outcome (never a refutation) */
    uint64_t steps;            /* deterministic search steps taken */
    uint64_t max_steps;        /* deterministic step budget applied */
    uint32_t depth_reached;    /* deepest iterative-deepening level reached */
    uint32_t max_depth;        /* deterministic depth budget applied */
    bool out_of_steps;         /* true iff outcome == MG_ABY_EXHAUSTED_STEPS */
    uint32_t facts;            /* named facts usable as such */
    uint32_t unusable_facts;   /* named facts the search cannot state alone (polymorphic) */
    uint64_t rejected;         /* candidate proofs found that failed double-checking */
    int raised;                /* non-zero raise caught by search, 0 if none */
} MgAbyStats;

/* Native C oracle (mg_aby.c): returns a double-checked proof of g's claim in g's
 * context, or NULL with stats->outcome distinguishing MG_ABY_EXHAUSTED_STEPS,
 * MG_ABY_EXHAUSTED_DEPTH, and MG_ABY_ERROR.  stats may be NULL. */
MgPf *mge_aby_prove(MgElab *e, const PfSt *g, const char *const *names, uint32_t count, MgAbyStats *stats);

#endif
