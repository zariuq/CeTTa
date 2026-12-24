/* cetta_mam_nursery.h - shared CeTTa DAG-Gen MAM copying nursery primitives.
 *
 * Algebraic license (Zero-Write-Barrier Generational Copying Nursery):
 *   When an immutable DAG constructor family satisfies:
 *     (1) DAG immutability: child pointers strictly predate parent allocation,
 *         so no tenured (old-generation) node can ever point to a nursery node
 *         -> zero write barrier, zero remembered set, zero card table;
 *     (2) Uninterned scope (CETTA_MAM_HC_OFF): nursery nodes are not indexed
 *         in a global hash-cons table -> promoting survivors requires zero
 *         hash-table rehashing;
 *     (3) Relocatable / watermarked roots: root tables either track an
 *         append-only watermark [minor_start, n) or enumerate live slots.
 *
 * Then newly constructed nodes bump-allocate inside a cache-budgeted L3-hot
 * contiguous nursery chunk; minor collection copies only the tiny surviving
 * fraction (~2-5%) into the tenured slab pool via a side forwarding array
 * (leaving original slots intact for OOM rollback) and resets the nursery
 * bump pointer in O(1) without sweeping dead slots.
 */
#ifndef CETTA_MAM_NURSERY_H
#define CETTA_MAM_NURSERY_H

#include "cetta_mam_alloc.h"

#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

typedef struct CettaMamNurseryChunk {
    struct CettaMamNurseryChunk *next;
    unsigned char *slots; /* 64-byte aligned array of cap * stride bytes */
    void **fwd;           /* cap forwarding pointers (touched only on promotion) */
    size_t used;
    size_t cap;
} CettaMamNurseryChunk;

static inline CettaMamNurseryChunk *cetta_mam_nursery_chunk_new(size_t cap, size_t stride,
                                                                bool hugepages) {
    if (!cap || !stride || cap > ((size_t)-1) / stride || cap > ((size_t)-1) / sizeof(void *))
        return NULL;
    CettaMamNurseryChunk *c = (CettaMamNurseryChunk *)malloc(sizeof *c);
    if (!c) return NULL;
    c->slots = (unsigned char *)cetta_mam_alloc_aligned64(cap * stride, hugepages, NULL);
    if (!c->slots) {
        free(c);
        return NULL;
    }
    c->fwd = (void **)malloc(cap * sizeof(void *));
    if (!c->fwd) {
        cetta_mam_free_aligned(c->slots);
        free(c);
        return NULL;
    }
    c->next = NULL;
    c->used = 0;
    c->cap = cap;
    return c;
}

static inline void cetta_mam_nursery_chunk_free(CettaMamNurseryChunk *c) {
    if (!c) return;
    cetta_mam_free_aligned(c->slots);
    free(c->fwd);
    free(c);
}

static inline void cetta_mam_nursery_list_free(CettaMamNurseryChunk *head) {
    while (head) {
        CettaMamNurseryChunk *next = head->next;
        cetta_mam_nursery_chunk_free(head);
        head = next;
    }
}

#endif /* CETTA_MAM_NURSERY_H */
