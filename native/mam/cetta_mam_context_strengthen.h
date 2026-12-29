#ifndef CETTA_MAM_CONTEXT_STRENGTHEN_H
#define CETTA_MAM_CONTEXT_STRENGTHEN_H

#include "cetta_mam_place_support.h"
#include "cetta_mam_read_memo.h"
#include <stdbool.h>
#include <stdint.h>

/* Shared MAM region: canonical context strengthening / unused-binder peeling.
 *
 * Admissibility:
 *   1. Every subject term t_i is free of the innermost d > 0 binders
 *      (certified by loose-index slot bitmask: (slots_1 | ... | slots_k)
 *      has d trailing zero bits, and every subject has known loose info).
 *   2. The evaluation / judgment is ambient-pure: no ambient read clock
 *      advance (no mutable space, state, I/O, or non-local effect) and
 *      no control-flow barrier (cut, exception escape, multiplicity skew).
 *   3. The host supplies an exact inverse-lift verification (either a
 *      verified structural unshift or an O(1) shift-origin hint checked
 *      by forward lift) and transports result support up by d via
 *      cetta_mam_support_shift_up.
 *
 * Two-tier adaptive policy avoids cloning one-shot open terms on tiny
 * problems while eliminating quadratic/exponential re-checking under deep
 * binder stacks (Lean, Relay, Transform, pure PeTTa/HE let-hoisting). */

typedef enum {
    CETTA_MAM_STRENGTHEN_SKIP = 0,
    CETTA_MAM_STRENGTHEN_HINT_ONLY,
    CETTA_MAM_STRENGTHEN_FULL_UNSHIFT
} CettaMamStrengthenMode;

typedef struct {
    uint64_t hint_threshold;
    uint64_t full_threshold;
} CettaMamStrengthenPolicy;

static inline CettaMamStrengthenMode
cetta_mam_strengthen_mode(CettaMamStrengthenPolicy policy, uint64_t work) {
    if (work >= policy.full_threshold) return CETTA_MAM_STRENGTHEN_FULL_UNSHIFT;
    if (work >= policy.hint_threshold) return CETTA_MAM_STRENGTHEN_HINT_ONLY;
    return CETTA_MAM_STRENGTHEN_SKIP;
}

/* Given a 32-bit mod-32 loose-index summary (where bit (i & 31) is set
 * whenever De Bruijn index i may occur free), return the guaranteed
 * number of unused inner binders d in 0..31.
 * Note: if any index >= 32 occurs and its low 5 bits are 0, bit 0 is set,
 * so ctz conservatively returns 0 (always sound, never over-peels).
 * If range == 0 (closed term), returns max_depth (caller may jump straight
 * to the empty/root context). */
static inline uint32_t cetta_mam_unused_binders_1(uint32_t range, uint32_t slots,
                                                  uint32_t max_depth) {
    if (!range) return max_depth;
    if (!slots || (slots & 1u)) return 0;
    uint32_t d = (uint32_t)__builtin_ctz(slots);
    return d < max_depth ? d : max_depth;
}

static inline uint32_t cetta_mam_unused_binders_2(uint32_t range_a, uint32_t slots_a,
                                                  uint32_t range_b, uint32_t slots_b,
                                                  uint32_t max_depth) {
    if (!range_a && !range_b) return max_depth;
    uint32_t s = (range_a ? slots_a : 0u) | (range_b ? slots_b : 0u);
    if (!s || (s & 1u)) return 0;
    uint32_t d = (uint32_t)__builtin_ctz(s);
    return d < max_depth ? d : max_depth;
}

/* Purity gate for hoisting/strengthening across a binder (PeTTa/HE let,
 * Prolog between/findall, Relay/Lean binder scopes): a cached or hoisted
 * result is admissible iff the ambient read clock did not advance, did
 * not saturate, and no side-effect or non-determinism barrier occurred. */
static inline bool cetta_mam_hoist_admissible(CettaMamReadClock before,
                                              CettaMamReadClock after,
                                              bool has_effect,
                                              bool multiplicity_sensitive) {
    return !has_effect && !multiplicity_sensitive &&
           before.reads == after.reads && before.reads != UINT64_MAX;
}

#endif
