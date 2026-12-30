#ifndef CETTA_MAM_INT_SET_H
#define CETTA_MAM_INT_SET_H

#include <stdbool.h>
#include <stdint.h>

/* A finite set in a movable window. An empty set has no origin.
 * Subtraction in uint64_t gives the exact nonnegative distance between
 * ordered int64_t keys, even when they straddle zero. Refuse a wider
 * span before shifting or losing an old key. See FiniteScan.index_iff. */
typedef struct {
    int64_t least;
    uint64_t bits;
} CettaMamIntSet;

static inline bool cetta_mam_int_set_insert(CettaMamIntSet *set, int64_t key) {
    if (!set->bits) {
        set->least = key;
        set->bits = 1u;
    } else if (key < set->least) {
        uint64_t shift = (uint64_t)set->least - (uint64_t)key;
        if (shift >= 64u || (set->bits >> (64u - shift))) return false;
        set->bits = (set->bits << shift) | 1u;
        set->least = key;
    } else {
        uint64_t shift = (uint64_t)key - (uint64_t)set->least;
        if (shift >= 64u) return false;
        set->bits |= UINT64_C(1) << shift;
    }
    return true;
}

static inline bool cetta_mam_int_set_contains(CettaMamIntSet set, int64_t key) {
    uint64_t shift = (uint64_t)key - (uint64_t)set.least;
    return key >= set.least && shift < 64u && ((set.bits >> shift) & 1u);
}

#endif
