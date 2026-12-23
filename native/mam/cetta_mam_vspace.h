/* cetta_mam_vspace.h - shared CeTTa MAM flat virtual-memory ID table.
 *
 * Provides O(1) single-load lookup (eliminating 2-level page-directory pointer
 * chases), zero-copy O(1) growth via mremap(MREMAP_MAYMOVE) on Linux, and
 * physical RAM reclamation of fully-dropped 16 KiB chunks via MADV_DONTNEED.
 * Falls back cleanly to portable ISO C11 calloc/memcpy/free on non-Linux hosts
 * or tiny tables <= 16 KiB.
 */
#ifndef CETTA_MAM_VSPACE_H
#define CETTA_MAM_VSPACE_H

#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#if defined(__linux__)
#include <sys/mman.h>
#endif

#define CETTA_MAM_VSPACE_CHUNK_SHIFT 11u /* 2048 slots * 8 B = 16 KiB (4 x 4 KiB OS pages) */
#define CETTA_MAM_VSPACE_CHUNK_SIZE  (1u << CETTA_MAM_VSPACE_CHUNK_SHIFT)
#define CETTA_MAM_VSPACE_CHUNK_MASK  (CETTA_MAM_VSPACE_CHUNK_SIZE - 1u)
#define CETTA_MAM_VSPACE_ALL_DROPPED UINT32_C(0x80000000)

static inline void *cetta_mam_vspace_alloc(size_t nbytes, bool *is_mmap_out) {
#if defined(__linux__) && defined(MAP_ANONYMOUS)
    if (nbytes > (size_t)CETTA_MAM_VSPACE_CHUNK_SIZE * sizeof(void *)) {
        void *p = mmap(NULL, nbytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (p == MAP_FAILED) return NULL;
        *is_mmap_out = true;
        return p;
    }
#endif
    void *p = calloc(1, nbytes ? nbytes : sizeof(void *));
    if (!p) return NULL;
    *is_mmap_out = false;
    return p;
}

static inline void cetta_mam_vspace_free(void *p, size_t nbytes, bool is_mmap) {
    if (!p) return;
#if defined(__linux__)
    if (is_mmap) {
        (void)munmap(p, nbytes);
        return;
    }
#else
    (void)nbytes;
    (void)is_mmap;
#endif
    free(p);
}

/* Zero-copy growth for an already-mmapped table on Linux; returns NULL if
 * unavailable or if growth fails (leaving old_p intact). */
static inline void *cetta_mam_vspace_try_mremap(void *old_p, size_t old_bytes, size_t new_bytes,
                                                bool is_mmap) {
#if defined(__linux__) && defined(MREMAP_MAYMOVE)
    if (is_mmap && old_p && old_bytes > 0) {
        void *np = mremap(old_p, old_bytes, new_bytes, MREMAP_MAYMOVE);
        if (np != MAP_FAILED) return np;
    }
#else
    (void)old_p;
    (void)old_bytes;
    (void)new_bytes;
    (void)is_mmap;
#endif
    return NULL;
}

static inline void cetta_mam_vspace_reclaim_chunk(void **obj, uint64_t chunk_idx, bool is_mmap) {
#if defined(__linux__) && defined(MADV_DONTNEED)
    if (is_mmap) {
        void *base = (void *)(obj + (chunk_idx << CETTA_MAM_VSPACE_CHUNK_SHIFT));
        size_t len = (size_t)CETTA_MAM_VSPACE_CHUNK_SIZE * sizeof(void *);
        (void)madvise(base, len, MADV_DONTNEED);
    }
#else
    (void)obj;
    (void)chunk_idx;
    (void)is_mmap;
#endif
}

#endif /* CETTA_MAM_VSPACE_H */
