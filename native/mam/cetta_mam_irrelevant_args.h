#ifndef CETTA_MAM_IRRELEVANT_ARGS_H
#define CETTA_MAM_IRRELEVANT_ARGS_H

#include "cetta_mam_place_head.h"
#include <stdbool.h>
#include <stdint.h>

/* Shared MAM region: observationally irrelevant argument positions.
 *
 * Admissibility: a host certifies a 64-bit position mask `irrelevant_mask`
 * for an aligned head f(a_0, ..., a_{n-1}) =?= f(b_0, ..., b_{n-1}) iff
 * agreement on the head and every relevant position i not in the mask
 * guarantees that each remaining position j in the mask lies in the same
 * observational equivalence class (e.g., Lean Prop-typed arguments,
 * PeTTaChainer boolean-provability proof slots, pure unread parameters in
 * HE/PeTTa, erased witness parameters in Relay).
 *
 * Counterexamples outside this region:
 *   - PLN evidence combination where distinct proof witnesses alter truth value
 *   - Strict call-by-value arguments carrying side effects or errors
 *   - Dependent/polymorphic data arguments (Vec, Sort u families, Type-valued id)
 *
 * Generic 3-phase schedule over an aligned edge array `edges[0..m-1]`
 * (where edges[m-1] is arg_idx = total_arity - m and edges[0] is total_arity - 1):
 *   Phase 1 (optional): single bounded quick-fail pass over differing
 *           relevant positions when more than one relevant position differs.
 *           Eliminates exponential nested iterative deepening.
 *   Phase 2: full verification of every remaining differing relevant position.
 *           Fails fast without ever inspecting any irrelevant position.
 *   Phase 3: left-to-right discharge of differing irrelevant positions via
 *           the host's irrelevance witness callback, falling back cleanly to
 *           ordinary comparison if the witness callback declines. */

typedef struct {
    uint64_t left_call, right_call;
    uint64_t left_arg, right_arg;
    uint64_t witness;
    bool open;
} CettaMamAlignedEdge;

typedef enum {
    CETTA_MAM_STEP_OK = 0,
    CETTA_MAM_STEP_FAIL,
    CETTA_MAM_STEP_LIMITED,
    CETTA_MAM_STEP_ABORT
} CettaMamStepStatus;

typedef CettaMamStepStatus (*CettaMamCompareBounded)(
    void *ctx, uint64_t left_arg, uint64_t right_arg, uint64_t *witness_out);

typedef CettaMamStepStatus (*CettaMamCompareFull)(
    void *ctx, uint64_t left_arg, uint64_t right_arg, uint64_t *witness_out);

typedef CettaMamStepStatus (*CettaMamDischargeIrrelevant)(
    void *ctx, uint32_t arg_index, uint64_t left_arg, uint64_t right_arg,
    const CettaMamAlignedEdge *edges, uint32_t edge_count, uint64_t *witness_out);

static inline bool cetta_mam_arg_is_irrelevant(uint64_t mask, uint32_t arg_idx) {
    return arg_idx < 64u && ((mask >> arg_idx) & UINT64_C(1)) != 0;
}

/* Execute the 3-phase irrelevance-aware congruence schedule.
 * Returns true iff every differing edge has been discharged with a witness. */
static inline bool cetta_mam_check_aligned_args(
    void *ctx,
    CettaMamAlignedEdge *edges,
    uint32_t m,
    uint32_t total_arity,
    uint64_t irrelevant_mask,
    bool allow_bounded_probe,
    CettaMamCompareBounded probe_fn,
    CettaMamCompareFull full_fn,
    CettaMamDischargeIrrelevant discharge_fn) {
    if (!edges && m) return false;
    uint32_t relevant_open = 0;
    for (uint32_t j = m; j; --j) {
        if (!edges[j - 1u].open) continue;
        uint32_t arg_idx = total_arity - j;
        if (!cetta_mam_arg_is_irrelevant(irrelevant_mask, arg_idx)) ++relevant_open;
    }

    /* Phase 1: one bounded quick-fail pass over differing relevant arguments. */
    if (allow_bounded_probe && probe_fn && relevant_open > 1u) {
        for (uint32_t j = m; j; --j) {
            CettaMamAlignedEdge *e = &edges[j - 1u];
            if (!e->open) continue;
            uint32_t arg_idx = total_arity - j;
            if (cetta_mam_arg_is_irrelevant(irrelevant_mask, arg_idx)) continue;
            uint64_t w = 0;
            CettaMamStepStatus st = probe_fn(ctx, e->left_arg, e->right_arg, &w);
            if (st == CETTA_MAM_STEP_LIMITED) continue;
            if (st == CETTA_MAM_STEP_ABORT || st == CETTA_MAM_STEP_FAIL) return false;
            e->witness = w;
            e->open = false;
            --relevant_open;
        }
    }

    /* Phase 2: prove every remaining relevant argument. */
    for (uint32_t j = m; j; --j) {
        CettaMamAlignedEdge *e = &edges[j - 1u];
        if (!e->open) continue;
        uint32_t arg_idx = total_arity - j;
        if (cetta_mam_arg_is_irrelevant(irrelevant_mask, arg_idx)) continue;
        uint64_t w = 0;
        CettaMamStepStatus st = full_fn(ctx, e->left_arg, e->right_arg, &w);
        if (st != CETTA_MAM_STEP_OK) return false;
        e->witness = w;
        e->open = false;
    }

    /* Phase 3: discharge irrelevant arguments left-to-right (with full_fn fallback). */
    if (irrelevant_mask) {
        for (uint32_t j = m; j; --j) {
            CettaMamAlignedEdge *e = &edges[j - 1u];
            if (!e->open) continue;
            uint32_t arg_idx = total_arity - j;
            uint64_t w = 0;
            CettaMamStepStatus st = CETTA_MAM_STEP_FAIL;
            if (discharge_fn)
                st = discharge_fn(ctx, arg_idx, e->left_arg, e->right_arg, edges, m, &w);
            if (st == CETTA_MAM_STEP_ABORT) return false;
            if (st != CETTA_MAM_STEP_OK) {
                st = full_fn(ctx, e->left_arg, e->right_arg, &w);
                if (st != CETTA_MAM_STEP_OK) return false;
            }
            e->witness = w;
            e->open = false;
        }
    }
    return true;
}

#endif
