#ifndef CETTA_MAM_BLOCKS_H
#define CETTA_MAM_BLOCKS_H

#include "cetta_mam_place.h"

#include <stddef.h>
#include <string.h>

/* A closed sequence in a pinned view. Its context names the stable block
 * containing the current word. Its syntax is a slice (offset, remaining).
 * An empty place ends the sequence. Every nonempty block has its own tail,
 * which can be a slice of a previously published block.
 *
 * The creator keeps both the block and every borrowed tail alive. Once
 * published, all words and links are immutable. Never interpret another
 * view's places here, or use place identity as sequence equality. */
enum { CETTA_MAM_BLOCK_WORDS = 256 };

typedef struct {
    CettaMamPlace tail;
    uint64_t words[];
} CettaMamBlock;

typedef void *(*CettaMamBlockAlloc)(void *owner, size_t bytes);

static inline uint32_t cetta_mam_block_count(CettaMamPlace p) {
    return (uint32_t)p.syntax;
}

static inline const CettaMamBlock *cetta_mam_block_owner(CettaMamPlace p) {
    return (const CettaMamBlock *)(uintptr_t)p.context;
}

static inline const uint64_t *cetta_mam_block_words(CettaMamPlace p) {
    return p.context ? cetta_mam_block_owner(p)->words + (p.syntax >> 32) : NULL;
}

static inline CettaMamPlace cetta_mam_block_tail(CettaMamPlace p) {
    return p.context ? cetta_mam_block_owner(p)->tail : (CettaMamPlace){0};
}

static inline CettaMamPlace cetta_mam_block_drop(CettaMamPlace p, size_t n) {
    while (n && p.context) {
        uint32_t count = cetta_mam_block_count(p);
        if (n < count) {
            p.syntax += ((uint64_t)n << 32) - n;
            return p;
        }
        n -= count;
        p = cetta_mam_block_tail(p);
    }
    return p;
}

static inline bool cetta_mam_block_next(CettaMamPlace *p, uint64_t *word) {
    if (!p->context)
        return false;
    *word = *cetta_mam_block_words(*p);
    *p = cetta_mam_block_drop(*p, 1);
    return true;
}

/* A new prefix never writes to the tail. A failed allocation leaves
 * the destination alone, even when it also holds the old sequence. */
static inline bool cetta_mam_block_prepend(CettaMamBlockAlloc alloc, void *owner,
        const uint64_t *words, size_t n, CettaMamPlace tail, CettaMamPlace *out) {
    if (n > CETTA_MAM_BLOCK_WORDS || (n && !words))
        return false;
    if (!n) {
        *out = tail;
        return true;
    }
    CettaMamBlock *block = alloc(owner, sizeof(*block) + n * sizeof(*words));
    if (!block)
        return false;
    block->tail = tail;
    memcpy(block->words, words, n * sizeof(*words));
    *out = (CettaMamPlace){n, (uintptr_t)block};
    return true;
}

/* A private forward builder. Its only writable link is at the end.
 * The first blocks grow geometrically so short sequences stay small.
 * A builder may move, but its allocated blocks stay put. */
typedef struct {
    CettaMamPlace first;
    CettaMamBlock *previous;
    size_t length;
    uint32_t capacity;
} CettaMamBlockBuilder;

static inline bool cetta_mam_block_append(CettaMamBlockBuilder *b,
        CettaMamBlockAlloc alloc, void *owner, uint64_t word) {
    if (b->length == SIZE_MAX)
        return false;
    CettaMamPlace *at = b->previous ? &b->previous->tail : &b->first;
    CettaMamBlock *last = (CettaMamBlock *)(uintptr_t)at->context;
    if (cetta_mam_block_count(*at) == b->capacity) {
        uint32_t cap = b->capacity ? b->capacity * 2u : 8u;
        if (cap > CETTA_MAM_BLOCK_WORDS)
            cap = CETTA_MAM_BLOCK_WORDS;
        CettaMamBlock *more = alloc(owner, sizeof(*more) + cap * sizeof(word));
        if (!more)
            return false;
        more->tail = (CettaMamPlace){0};
        b->capacity = cap;
        b->previous = last;
        at = last ? &last->tail : &b->first;
        *at = (CettaMamPlace){0, (uintptr_t)more};
        last = more;
    }
    last->words[cetta_mam_block_count(*at)] = word;
    ++at->syntax;
    ++b->length;
    return true;
}

/* Transfer the builder's exclusive right to set the final link. */
static inline CettaMamPlace cetta_mam_block_finish(CettaMamBlockBuilder *b,
                                                   CettaMamPlace tail) {
    CettaMamPlace root = b->first;
    if (!root.context)
        return tail;
    CettaMamPlace at = b->previous ? b->previous->tail : root;
    CettaMamBlock *last = (CettaMamBlock *)(uintptr_t)at.context;
    last->tail = tail;
    *b = (CettaMamBlockBuilder){0};
    return root;
}

#endif
