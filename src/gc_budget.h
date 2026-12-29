#ifndef CETTA_GC_BUDGET_H
#define CETTA_GC_BUDGET_H

#include "atom.h"

/* A small first nursery measures survival. Later nurseries grow with the
 * measured live graph and root inventory, up to the caller's configured
 * fresh-allocation budget. Retained work is additional headroom, never a
 * live-data cap.
 * The arithmetic and scheduling laws are in Machines.SurvivorBudget. */
static inline size_t cetta_gc_nursery_budget(size_t configured,
                                             size_t retained_bytes) {
    const size_t seed = 16u * ARENA_BLOCK_SIZE;
    size_t measured = retained_bytes > seed ? retained_bytes : seed;
    return configured < measured ? configured : measured;
}

static inline size_t cetta_gc_budget_add(size_t left, size_t right) {
    return right > SIZE_MAX - left ? SIZE_MAX : left + right;
}

static inline size_t cetta_gc_budget_product(size_t count, size_t width) {
    return width != 0u && count > SIZE_MAX / width
        ? SIZE_MAX : count * width;
}

/* Growth above the last collection and pressure on reserved storage
 * are independent observations. A bound beyond the machine range
 * cannot be crossed by a representable use. */
static inline bool cetta_gc_stack_pressure(size_t used, size_t capacity, size_t retained,
                                           size_t minimum, size_t low, int factor) {
    if (used <= capacity && minimum <= capacity - used)
        return false;
    if (factor < 0) {
        /* Compare by division so neither the absolute value of INT_MIN
         * in a signed word nor the product has to be represented. */
        size_t scale = (size_t)0 - (size_t)factor;
        return used > low || retained > (low - used) / scale;
    }
    return used > cetta_gc_budget_add(cetta_gc_budget_product((size_t)factor, retained), low);
}

static inline size_t cetta_gc_collection_budget(size_t configured,
                                                size_t retained_bytes) {
    return cetta_gc_budget_add(retained_bytes,
        cetta_gc_nursery_budget(configured, retained_bytes));
}

/* Immutable survivors may stay where they are until the destination
 * has doubled since the last full copy. Mutable edges require their
 * own liveness pass and cannot use this bound alone. */
static inline bool cetta_gc_keep_survivors(size_t occupied, size_t last_full) {
    return occupied / 2u < last_full;
}

/* The old region is already in the footprint. Charge it again only
 * when the next pass is expected to move it. Waiting readers add one
 * allowance for the part rebuilt on this pass. See PromotionAllowance. */
static inline size_t cetta_gc_promotion_budget(size_t held, size_t prior,
                                              bool keep, bool waiting) {
    size_t fresh = prior <= held ? held - prior : held;
    size_t work = keep ? fresh : held;
    return cetta_gc_budget_add(held, cetta_gc_budget_add(work, waiting ? fresh : 0));
}

#endif
