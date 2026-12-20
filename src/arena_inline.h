#ifndef CETTA_ARENA_INLINE_H
#define CETTA_ARENA_INLINE_H

#include "atom.h"

/* The caller has checked alignment and available capacity. */
static inline void *arena_take_aligned(Arena *a, size_t size) {
    void *result = a->head->data + a->head->used;
    a->head->used += size;
    a->live_bytes += size;
    return result;
}

/* Allocate only within the current block. The owner chooses how to
 * request more storage and how to handle refusal. Instrumented builds
 * charge all allocations through the ordinary entry point. */
static inline void *arena_alloc_in_block(Arena *a, size_t size) {
    if (size > SIZE_MAX - 7u)
        return NULL;
    size = (size + 7u) & ~(size_t)7u;
    if (!a->head || size > a->head->capacity - a->head->used)
        return NULL;
#if CETTA_BUILD_WITH_RUNTIME_STATS
    return arena_alloc(a, size);
#else
    return arena_take_aligned(a, size);
#endif
}

#endif
