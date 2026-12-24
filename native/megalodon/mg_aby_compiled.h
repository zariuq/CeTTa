#ifndef CETTA_MEGALODON_ABY_COMPILED_H
#define CETTA_MEGALODON_ABY_COMPILED_H

/*
 * Bridge to the rulec-compiled MegalodonAbySearch.module instance (mg_aby_instance.c).
 * Depends only on mg_core.h so the compiled rulec instance stays isolated from
 * mg_elab_internal.h's internal allocator types.
 */

#include "mg_core.h"

#include <stdbool.h>
#include <stdint.h>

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

typedef const MgTm *(*MgAbyDeltaLookupFn)(void *ctx, uint32_t name_id, uint32_t *out_levels);

typedef struct {
    MgStore *store;
    const MgTm *claim;
    const MgTm *const *hyps;      /* local hypotheses innermost-first (Pf.hyp 0 .. hyp_count-1) */
    uint32_t hyp_count;
    const MgPf *const *hint_pfs;
    const MgTm *const *hint_props;
    uint32_t hint_count;
    MgAbyDeltaLookupFn delta_lookup;
    void *delta_ctx;
    uint64_t max_steps;
    uint32_t max_depth;
} MgAbyCompiledInput;

typedef struct {
    MgAbyOutcome outcome;
    uint64_t steps;
    uint32_t depth_reached;
    bool no_memory;               /* MG_ABY_ERROR for lack of memory, which says nothing of the claim */
} MgAbyCompiledResult;

/* Run rulec-compiled MegalodonAbySearch.module (Theory AbySearch) under deterministic
 * (max_steps, max_depth) budgets.  Returns an UNTRUSTED candidate MgPf interned in
 * in->store when outcome == MG_ABY_PROVED (caller MUST check it with the kernel),
 * or NULL otherwise. */
MgPf *mg_aby_compiled_run(const MgAbyCompiledInput *in, MgAbyCompiledResult *out);

#endif
