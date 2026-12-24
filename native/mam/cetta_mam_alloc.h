/* cetta_mam_alloc.h - portable aligned and opt-in hugepage slab/table allocator.
 *
 * Allocates 64-byte cache-line aligned memory for small blocks, and upgrades
 * blocks >= 2 MiB to 2 MiB alignment with optional MADV_HUGEPAGE on Linux
 * hosts that expose it. Always frees with standard free().
 */
#ifndef CETTA_MAM_ALLOC_H
#define CETTA_MAM_ALLOC_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

#if defined(__linux__)
#include <sys/mman.h>
#endif

#define CETTA_MAM_HUGEPAGE_BYTES ((size_t)2u << 20)

static inline void *cetta_mam_alloc_aligned64(size_t n, bool hugepages, size_t *actual_out) {
    size_t req = n ? n : 64u;
    if (hugepages && req >= CETTA_MAM_HUGEPAGE_BYTES &&
        req <= ((size_t)-1 - (CETTA_MAM_HUGEPAGE_BYTES - 1u))) {
        size_t alloc_n =
            (req + (CETTA_MAM_HUGEPAGE_BYTES - 1u)) & ~(CETTA_MAM_HUGEPAGE_BYTES - 1u);
        void *p = aligned_alloc(CETTA_MAM_HUGEPAGE_BYTES, alloc_n);
        if (p) {
#if defined(__linux__) && defined(MADV_HUGEPAGE)
            (void)madvise(p, alloc_n, MADV_HUGEPAGE);
#endif
            if (actual_out) *actual_out = alloc_n;
            return p;
        }
    }
    if (req > (size_t)-1 - 63u) return NULL;
    size_t alloc_n = (req + 63u) & ~(size_t)63u;
    void *p = aligned_alloc(64u, alloc_n);
    if (p && actual_out) *actual_out = alloc_n;
    return p;
}

static inline void cetta_mam_free_aligned(void *p) { free(p); }

#endif /* CETTA_MAM_ALLOC_H */
