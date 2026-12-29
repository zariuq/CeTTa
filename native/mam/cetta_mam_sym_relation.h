#ifndef CETTA_MAM_SYM_RELATION_H
#define CETTA_MAM_SYM_RELATION_H

#include "cetta_mam_row_index.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

/* Shared MAM region: symmetric binary relations indexed by context.
 *
 * Admissibility: a host may enter a relation R(context, a, b) here iff
 *   - Undirected mode (blocked, failure witness, work budget, boolean):
 *     R(g, a, b) = R(g, b, a) identically, OR
 *   - Involution-directed mode (equality/conversion proofs):
 *     there is a cheap total involution inv such that
 *     witness(g, b, a) = inv(witness(g, a, b)).
 *
 * Asymmetric relations (subtyping, one-way reduction, <, directional
 * rewrites) are OUTSIDE this region and must use ordered keys.
 *
 * Canonicalizing (a, b) -> (min(a, b), max(a, b)) collapses both orders
 * into a single open-addressed probe and halves table occupancy. */

typedef struct {
    CettaMamRowKey key;
    bool swapped;
} CettaMamSymKey;

static inline CettaMamSymKey cetta_mam_sym_canonical(uint32_t context,
                                                     uint32_t a, uint32_t b) {
    if (a <= b) return (CettaMamSymKey){{context, a, b}, false};
    return (CettaMamSymKey){{context, b, a}, true};
}

typedef struct {
    uint32_t context, lo, hi, value;
    uint8_t stored_swapped;
} CettaMamSymEntry;

typedef struct {
    CettaMamSymEntry *slots;
    size_t capacity, used;
} CettaMamSymMemo;

typedef struct {
    uint32_t value;
    bool needs_invert;
} CettaMamSymHit;

static inline void cetta_mam_sym_free(CettaMamSymMemo *memo) {
    if (!memo) return;
    free(memo->slots);
    memo->slots = NULL;
    memo->capacity = 0;
    memo->used = 0;
}

static inline void cetta_mam_sym_clear(CettaMamSymMemo *memo) {
    if (!memo || !memo->slots || !memo->used) return;
    memset(memo->slots, 0, memo->capacity * sizeof(*memo->slots));
    memo->used = 0;
}

static inline size_t cetta_mam_sym_home(size_t capacity, CettaMamRowKey key) {
    return (size_t)cetta_mam_row_hash(key) & (capacity - 1u);
}

static inline CettaMamSymEntry *cetta_mam_sym_slot(CettaMamSymEntry *slots,
                                                   size_t capacity,
                                                   CettaMamRowKey key) {
    size_t i = cetta_mam_sym_home(capacity, key);
    while (slots[i].value &&
           (slots[i].lo != key.first || slots[i].hi != key.second ||
            slots[i].context != key.family))
        i = (i + 1u) & (capacity - 1u);
    return slots + i;
}

/* Single-probe symmetric lookup. Zero value means absent.
 * For involution-directed relations, hit.needs_invert is true iff the
 * requested direction (a, b) is opposite to the direction stored. */
static inline CettaMamSymHit cetta_mam_sym_get(const CettaMamSymMemo *memo,
                                               uint32_t context,
                                               uint32_t a, uint32_t b) {
    if (!memo || !memo->used || !memo->capacity) return (CettaMamSymHit){0, false};
    CettaMamSymKey ck = cetta_mam_sym_canonical(context, a, b);
    const CettaMamSymEntry *slot = cetta_mam_sym_slot(memo->slots, memo->capacity, ck.key);
    if (!slot->value) return (CettaMamSymHit){0, false};
    return (CettaMamSymHit){slot->value, (bool)slot->stored_swapped != ck.swapped};
}

/* Store a nonzero value associated with direction (a, b). If an entry
 * already exists for the unordered pair {a, b}, updates it in place. */
static inline bool cetta_mam_sym_put(CettaMamSymMemo *memo, uint32_t context,
                                     uint32_t a, uint32_t b, uint32_t value) {
    if (!memo || !value) return false;
    CettaMamSymKey ck = cetta_mam_sym_canonical(context, a, b);
    if (memo->capacity && memo->used) {
        CettaMamSymEntry *existing = cetta_mam_sym_slot(memo->slots, memo->capacity, ck.key);
        if (existing->value) {
            existing->value = value;
            existing->stored_swapped = (uint8_t)ck.swapped;
            return true;
        }
    }
    if (!memo->capacity || (memo->used + 1u) * 4u >= memo->capacity * 3u) {
        size_t cap = memo->capacity ? memo->capacity * 2u : 16u;
        if (memo->capacity > SIZE_MAX / 2u / sizeof(*memo->slots)) return false;
        CettaMamSymEntry *next = (CettaMamSymEntry *)calloc(cap, sizeof(*next));
        if (!next) {
            if (!memo->capacity || memo->used + 1u >= memo->capacity) return false;
        } else {
            for (size_t i = 0; i < memo->capacity; ++i) {
                CettaMamSymEntry e = memo->slots[i];
                if (e.value)
                    *cetta_mam_sym_slot(next, cap, (CettaMamRowKey){e.context, e.lo, e.hi}) = e;
            }
            free(memo->slots);
            memo->slots = next;
            memo->capacity = cap;
        }
    }
    CettaMamSymEntry *slot = cetta_mam_sym_slot(memo->slots, memo->capacity, ck.key);
    if (!slot->value) ++memo->used;
    *slot = (CettaMamSymEntry){ck.key.family, ck.key.first, ck.key.second, value, (uint8_t)ck.swapped};
    return true;
}

/* Undirected monotonic max update (for bounded attempt work budgets):
 * keeps the larger of the existing and newly observed value for {a, b}. */
static inline bool cetta_mam_sym_put_max(CettaMamSymMemo *memo, uint32_t context,
                                         uint32_t a, uint32_t b, uint32_t value) {
    CettaMamSymHit prior = cetta_mam_sym_get(memo, context, a, b);
    if (prior.value >= value) return true;
    return cetta_mam_sym_put(memo, context, a, b, value);
}

#endif
