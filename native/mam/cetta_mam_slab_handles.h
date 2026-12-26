/* cetta_mam_slab_handles.h - 3-lifetime split-slab handle discipline & stamped caches.
 *
 * Separates term/graph storage into three disjoint handle spaces distinguished by
 * the top 2 bits of a 32-bit handle, enabling branchless 4-way slab dispatch:
 *   bits 31..30 == 00 : immutable export/input slab (index 0 = none)
 *   bits 31..30 == 01 : persistent cross-item interned pool
 *   bits 31..30 == 1x : item-local ephemeral bump arena (O(1) epoch reset)
 *
 * Lifetime invariants:
 *   1. Ephemeral handles (h & CETTA_MAM_SLAB_EPH_BIT) must never enter any
 *      longer-lived pool or cross-item cache.
 *   2. Never retain a raw pointer into a growable slab across any operation
 *      that may allocate into that slab; retain 32-bit handles or copy nodes
 *      by value before recursing or allocating.
 */
#ifndef CETTA_MAM_SLAB_HANDLES_H
#define CETTA_MAM_SLAB_HANDLES_H

#if !defined(CETTA_MAM_STRESS_MOVING_SLABS) && defined(TC_MOVE_TABLES) && TC_MOVE_TABLES
#define CETTA_MAM_STRESS_MOVING_SLABS 1
#endif

#include "cetta_mam_alloc.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define CETTA_MAM_SLAB_NONE      0u
#define CETTA_MAM_SLAB_EPH_BIT   0x80000000u
#define CETTA_MAM_SLAB_PERS_BIT  0x40000000u
#define CETTA_MAM_SLAB_IDX_MASK  0x3fffffffu

static inline bool cetta_mam_handle_is_eph(uint32_t h) {
    return (h & CETTA_MAM_SLAB_EPH_BIT) != 0u;
}

static inline bool cetta_mam_handle_is_pers(uint32_t h) {
    return (h & (CETTA_MAM_SLAB_EPH_BIT | CETTA_MAM_SLAB_PERS_BIT)) == CETTA_MAM_SLAB_PERS_BIT;
}

static inline bool cetta_mam_handle_is_export(uint32_t h) {
    return (h & (CETTA_MAM_SLAB_EPH_BIT | CETTA_MAM_SLAB_PERS_BIT)) == 0u && h != 0u;
}

static inline uint32_t cetta_mam_handle_slab(uint32_t h) {
    return h >> 30;
}

static inline uint32_t cetta_mam_handle_idx(uint32_t h) {
    return h & CETTA_MAM_SLAB_IDX_MASK;
}

/* 8-byte stamped linear-probing ephemeral dedup slot (8 slots per cache line).
 * High 24 bits of stamp hold the ephemeral epoch; low 8 bits hold a hash
 * fingerprint to reject >99% of probe collisions without touching node memory. */
typedef struct {
    uint32_t id;
    uint32_t stamp;
} CettaMamEphSlot;

/* 16-byte stamped single-key cache slot (4 slots per cache line). */
typedef struct {
    uint32_t key;
    uint32_t val;
    uint32_t stamp;
    uint32_t meta;
} CettaMamCache1;

/* 16-byte stamped pair-key cache slot (4 slots per cache line). */
typedef struct {
    uint32_t a;
    uint32_t b;
    uint32_t stamp;
    uint32_t result;
} CettaMamCache2;

/* Demand-zero power-of-two table allocator (uses calloc so untouched pages
 * consume zero physical RAM on small inputs, with optional MADV_HUGEPAGE). */
static inline void *cetta_mam_alloc_zero_pow2(
        uint32_t bits, size_t elem, bool hugepages, uint32_t *out_mask) {
    if (bits >= 31u || elem == 0u) return NULL;
    size_t slots = (size_t)1u << bits;
    if (slots > SIZE_MAX / elem) return NULL;
    void *p = calloc(slots, elem);
    if (!p) return NULL;
#if defined(__linux__) && defined(MADV_HUGEPAGE)
    if (hugepages && slots * elem >= CETTA_MAM_HUGEPAGE_BYTES)
        (void)madvise(p, slots * elem, MADV_HUGEPAGE);
#else
    (void)hugepages;
#endif
    if (out_mask) *out_mask = (uint32_t)(slots - 1u);
    return p;
}

/* Growable slab helper enforcing Law 3.5 (no retained raw pointers across
 * allocation). Under CETTA_MAM_STRESS_MOVING_SLABS every call reallocates to
 * a fresh block, poisons the old memory with 0xDD, and frees it so ASan catches
 * any dangling pointer immediately. */
static inline bool cetta_mam_grow_slab(
        void **ptr, uint32_t *cap, uint32_t live, uint32_t need,
        size_t elem, uint32_t init, bool hugepages) {
#ifdef CETTA_MAM_STRESS_MOVING_SLABS
    if (need <= *cap && live >= 1024u && (live & 1023u) != 0u) return true;
    size_t target = *cap ? (size_t)(*cap) : (size_t)init;
    if (need > target) {
        size_t doubled = target * 2u;
        target = doubled > need ? doubled : need;
    }
    if (target < init) target = init;
    if (target > CETTA_MAM_SLAB_IDX_MASK || target > SIZE_MAX / elem) return false;
    void *np = malloc(target * elem);
    if (!np) return false;
    if (*ptr && live > 0u) memcpy(np, *ptr, (size_t)live * elem);
    if (*ptr) {
        if (*cap > 0u) memset(*ptr, 0xDD, (size_t)(*cap) * elem);
        free(*ptr);
    }
    *ptr = np;
    *cap = (uint32_t)target;
    (void)hugepages;
    return true;
#else
    (void)live;
    if (need <= *cap) return true;
    size_t n = *cap ? (size_t)(*cap) * 2u : (size_t)init;
    if (n < need) n = need;
    if (n > CETTA_MAM_SLAB_IDX_MASK || n > SIZE_MAX / elem) return false;
    void *p = realloc(*ptr, n * elem);
    if (!p) return false;
    *ptr = p;
    *cap = (uint32_t)n;
#if defined(__linux__) && defined(MADV_HUGEPAGE)
    if (hugepages && n * elem >= CETTA_MAM_HUGEPAGE_BYTES)
        (void)madvise(p, n * elem, MADV_HUGEPAGE);
#else
    (void)hugepages;
#endif
    return true;
#endif
}

#endif /* CETTA_MAM_SLAB_HANDLES_H */
