#ifndef CETTA_MAM_OCCURRENCES_H
#define CETTA_MAM_OCCURRENCES_H

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* A publication has a number within its owner. A slot in an index is
 * reusable, a number is not. Zero is reserved for an absent occurrence.
 * The caller serializes changes and pins the owner for the life of a read.
 *
 * The chain is in insertion order. Each reader holds an upper bound and
 * the deletion clock at entry. A deleted row stays linked until no reader
 * can see it. No reader waits at an invisible row: normalize the successor
 * before returning a result. In particular retiring an old prefix never
 * strands a newer reader or forces it to copy the suffix.
 *
 * See Machines.Cursor.DenseStreamingCursor for the corresponding FIFO
 * entry view, removal, and reclamation laws. A clone shares its entry cut
 * and has its own next position. */
typedef uint64_t CettaMamOccurrence;

/* Deletions sorted by position in an immutable prefix. Select a live
 * ordinal by skipping the first i deletions exactly when the i-th
 * shifted position is at or below it. A contiguous run of deletions
 * has a single shifted position (Machines.Cursor.SparseRanks). */
typedef struct {
    const uint64_t *erased;
    uint64_t count;
} CettaMamHoles;

static inline uint64_t cetta_mam_holes_before(CettaMamHoles holes, uint64_t row) {
    uint64_t lo = 0, hi = holes.count;
    while (lo < hi) {
        uint64_t mid = lo + (hi - lo) / 2;
        if (holes.erased[mid] < row) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

/* Requires ordinal < size - holes.count. */
static inline uint64_t cetta_mam_holes_select(CettaMamHoles holes, uint64_t ordinal) {
    uint64_t lo = 0, hi = holes.count;
    while (lo < hi) {
        uint64_t mid = lo + (hi - lo) / 2;
        if (holes.erased[mid] - mid <= ordinal) lo = mid + 1;
        else hi = mid;
    }
    return ordinal + lo;
}


typedef struct CettaMamReadCut {
    struct CettaMamReadCut *older, *newer;
    uint64_t time;
    uint32_t first, last;
} CettaMamReadCut;

typedef struct {
    CettaMamOccurrence id;
    uint64_t death;
    uint32_t prev, next;
    /* While live, position is the row in the packed store. Its owner
     * can move that row. Once retired the owner can reuse this field
     * for the location of the retained value. */
    uint32_t position, queue;
} CettaMamLink;

typedef struct {
    CettaMamLink *link;
    /* In an append-only prefix, row i stands at i-1. Consecutive
     * numbers need only base. Gaps need numbers but still no links. */
    CettaMamOccurrence base, *numbers;
    uint32_t first, last, first_live, last_live;
    uint32_t pending, tail;
    uint32_t free, used, capacity;
    uint64_t time;
    CettaMamReadCut *oldest, *newest;
} CettaMamChain;

static inline uint64_t cetta_mam_chain_id(const CettaMamChain *q, uint32_t row) {
    return q->link ? q->link[row].id : q->numbers ? q->numbers[row - 1] : q->base + (row - 1);
}

static inline uint32_t cetta_mam_chain_after(const CettaMamChain *q, uint32_t row) {
    return q->link ? q->link[row].next : row < q->last ? row + 1 : 0;
}

/* First edit of the identity layout. No cursor borrows the arrays.
 * The rows, reader horizons and any separate postings keep their numbers.
 * Failure leaves the prefix intact. */
static inline bool cetta_mam_chain_prepare_edit(CettaMamChain *q) {
    if (q->link || !q->used) return true;
    uint64_t bytes = ((uint64_t)q->capacity + 1) * sizeof(*q->link);
    if (bytes > SIZE_MAX) return false;
    CettaMamLink *link = malloc((size_t)bytes);
    if (!link) return false;
    for (uint32_t i = 0; i < q->used; ++i)
        link[i + 1] = (CettaMamLink){.id = cetta_mam_chain_id(q, i + 1), .position = i,
            .prev = i, .next = i + 1 == q->used ? 0u : i + 2};
    q->link = link;
    free(q->numbers);
    q->numbers = NULL;
    q->base = 0;
    return true;
}

static inline bool cetta_mam_chain_reserve(CettaMamChain *chain) {
    if (!cetta_mam_chain_prepare_edit(chain)) return false;
    if (chain->link && (chain->free || chain->used < chain->capacity))
        return true;
    if (chain->used == UINT32_MAX)
        return false;
    uint32_t cap = chain->capacity == 0 ? 16u :
        chain->capacity <= UINT32_MAX / 2 ? 2 * chain->capacity : UINT32_MAX;
    uint64_t bytes = ((uint64_t)cap + 1u) * sizeof(*chain->link);
    if (bytes > SIZE_MAX)
        return false;
    CettaMamLink *p = realloc(chain->link, (size_t)bytes);
    if (!p)
        return false;
    chain->link = p;
    chain->capacity = cap;
    return true;
}

/* Reserve publication of id at the next consecutive position. A
 * producer with arbitrary positions uses cetta_mam_chain_reserve. */
static inline bool cetta_mam_chain_reserve_next(CettaMamChain *q, CettaMamOccurrence id) {
    if (q->link) return cetta_mam_chain_reserve(q);
    if (!id || q->used == UINT32_MAX) return false;
    uint32_t cap = q->capacity;
    if (q->used == cap)
        cap = !cap ? 16u : cap <= UINT32_MAX / 2 ? cap * 2 : UINT32_MAX;
    if (q->numbers ? cap != q->capacity :
        q->used && (id < q->base || id - q->base != q->used)) {
        uint64_t bytes = (uint64_t)cap * sizeof(*q->numbers);
        if (bytes > SIZE_MAX) return false;
        bool fill = !q->numbers;
        CettaMamOccurrence *numbers = realloc(q->numbers, (size_t)bytes);
        if (!numbers) return false;
        if (fill)
            for (uint32_t i = 0; i < q->used; ++i) numbers[i] = q->base + i;
        q->numbers = numbers;
    }
    q->capacity = cap;
    return true;
}

/* Requires a successful reserve before publishing anything. */
static inline uint32_t cetta_mam_chain_append(CettaMamChain *chain,
                                              CettaMamOccurrence id,
                                              uint32_t position) {
    assert(id && (chain->free || chain->used < chain->capacity));
    if (!chain->link) {
        assert(position == chain->used);
        if (chain->numbers) chain->numbers[position] = id;
        else if (!position) chain->base = id;
        else assert(id - chain->base == position);
        chain->first = chain->first_live = 1u;
        chain->last = chain->last_live = ++chain->used;
        return chain->last;
    }
    uint32_t row = chain->free;
    if (row)
        chain->free = chain->link[row].queue;
    else
        row = ++chain->used;
    chain->link[row] = (CettaMamLink){
        .id = id, .prev = chain->last, .position = position
    };
    if (chain->last)
        chain->link[chain->last].next = row;
    else
        chain->first = row;
    chain->last = row;
    if (!chain->first_live)
        chain->first_live = row;
    chain->last_live = row;
    return row;
}

static inline uint32_t cetta_mam_chain_visible(const CettaMamChain *chain,
                                               const CettaMamReadCut *cut,
                                               uint32_t row) {
    if (!chain->link) return row;
    while (row && chain->link[row].death && chain->link[row].death <= cut->time)
        row = row == cut->last ? 0u : chain->link[row].next;
    return row;
}

/* The address of the cut is stable until close. It can be shared by
 * any number of cursors. No access to term storage is needed to open. */
static inline void cetta_mam_chain_open(CettaMamChain *chain, CettaMamReadCut *cut) {
    *cut = (CettaMamReadCut){
        .older = chain->newest, .time = chain->time,
        .first = chain->first_live, .last = chain->last_live
    };
    if (chain->newest)
        chain->newest->newer = cut;
    else
        chain->oldest = cut;
    chain->newest = cut;

}

static inline uint32_t cetta_mam_chain_next(const CettaMamChain *chain,
                                            const CettaMamReadCut *cut,
                                            uint32_t row) {
    return row && row != cut->last
        ? cetta_mam_chain_visible(chain, cut, cetta_mam_chain_after(chain, row)) : 0u;
}

static inline void cetta_mam_chain_unlink(CettaMamChain *chain, uint32_t row) {
    CettaMamLink *p = &chain->link[row];
    if (p->prev)
        chain->link[p->prev].next = p->next;
    else
        chain->first = p->next;
    if (p->next)
        chain->link[p->next].prev = p->prev;
    else
        chain->last = p->prev;
    p->id = 0;
    p->queue = chain->free;
    chain->free = row;
}

/* The caller retains the old value exactly when a cut is open. The
 * deletion clock can restart at quiescence. It must not wrap while a
 * reader can still compare timestamps. */
static inline bool cetta_mam_chain_can_remove(const CettaMamChain *chain) {
    return !chain->oldest || chain->time < UINT64_MAX;
}

static inline void cetta_mam_chain_remove(CettaMamChain *chain, uint32_t row) {
    assert(row && chain->link && chain->link[row].id && !chain->link[row].death);
    assert(cetta_mam_chain_can_remove(chain));
    if (chain->first_live == row) {
        uint32_t p = chain->link[row].next;
        while (p && chain->link[p].death)
            p = chain->link[p].next;
        chain->first_live = p;
    }
    if (chain->last_live == row) {
        uint32_t p = chain->link[row].prev;
        while (p && chain->link[p].death)
            p = chain->link[p].prev;
        chain->last_live = p;
    }
    if (!chain->oldest) {
        cetta_mam_chain_unlink(chain, row);
        return;
    }
    chain->link[row].death = ++chain->time;
    if (chain->tail)
        chain->link[chain->tail].queue = row;
    else
        chain->pending = row;
    chain->tail = row;
}

/* Drop a reader and release each row newly past the horizon. */
static inline void cetta_mam_chain_close(CettaMamChain *chain,
                                         CettaMamReadCut *cut,
                                         void (*release)(void *, uint32_t),
                                         void *context) {
    if (cut->newer)
        cut->newer->older = cut->older;
    else
        chain->newest = cut->older;
    if (cut->older) {
        cut->older->newer = cut->newer;
        return;
    }
    chain->oldest = cut->newer;
    uint64_t horizon = chain->oldest ? chain->oldest->time : chain->time;
    while (chain->pending && chain->link[chain->pending].death <= horizon) {
        uint32_t row = chain->pending;
        chain->pending = chain->link[row].queue;
        if (release)
            release(context, row);
        cetta_mam_chain_unlink(chain, row);
    }
    if (!chain->pending)
        chain->tail = 0;
    if (!chain->oldest)
        chain->time = 0;
}

static inline void cetta_mam_chain_free(CettaMamChain *chain) {
    assert(!chain->oldest);
    free(chain->numbers);
    free(chain->link);
    *chain = (CettaMamChain){0};
}

/* Posting lists over the same numbered occurrences as a chain.
 * All paths can share a cut. A hash collision only grows the offer;
 * every delivered candidate must still match the original columns.
 * The column can be built lazily, even if older readers are open:
 * those readers retain their original route. */
typedef struct {
    uint32_t first, last, first_live, last_live, count;
} CettaMamPosting;

typedef struct {
    uint32_t prev, next, bucket;
} CettaMamPostingLink;

typedef struct {
    CettaMamPosting *buckets;
    CettaMamPostingLink *link;
    uint32_t mask, capacity;
} CettaMamProjection;

static inline uint32_t cetta_mam_bucket(const CettaMamProjection *p, uint64_t key) {
    uint64_t h = (key ^ (key >> 31)) * UINT64_C(0x9E3779B97F4A7C15);
    return (uint32_t)(h >> 32) & p->mask;
}

static inline bool cetta_mam_projection_reserve(CettaMamProjection *p, uint32_t capacity) {
    if (p->capacity >= capacity) return true;
    uint64_t n = (uint64_t)capacity + 1;
    if (n > SIZE_MAX / sizeof(*p->link)) return false;
    CettaMamPostingLink *links = realloc(p->link, (size_t)n * sizeof(*p->link));
    if (!links) return false;
    p->link = links;
    if (!p->capacity) links[0] = (CettaMamPostingLink){0};
    /* A retired row can predate the construction of this projection. */
    memset(&links[p->capacity + 1], 0, (capacity - p->capacity) * sizeof(*links));
    p->capacity = capacity;
    return true;
}

static inline bool cetta_mam_projection_init(CettaMamProjection *p, uint32_t capacity) {
    uint32_t count = 8;
    while ((uint64_t)count * 4 < capacity)
        count *= 2;
    CettaMamPosting *buckets = calloc(count, sizeof(*buckets));
    if (!buckets) return false;
    if (!cetta_mam_projection_reserve(p, capacity)) {
        free(buckets);
        return false;
    }
    p->buckets = buckets;
    p->mask = count - 1;
    return true;
}

static inline void cetta_mam_projection_free(CettaMamProjection *p) {
    free(p->buckets);
    free(p->link);
    *p = (CettaMamProjection){0};
}

static inline void cetta_mam_projection_append(CettaMamProjection *p,
                                               uint32_t row, uint64_t key) {
    uint32_t bucket = cetta_mam_bucket(p, key);
    CettaMamPosting *list = &p->buckets[bucket];
    if (list->last)
        p->link[list->last].next = row;
    else
        list->first = row;
    p->link[row] = (CettaMamPostingLink){list->last, 0, bucket + 1};
    if (!list->first_live) list->first_live = row;
    list->last = list->last_live = row;
    ++list->count;
}

static inline void cetta_mam_projection_retire(CettaMamProjection *p, const CettaMamChain *q,
                                               uint32_t row) {
    CettaMamPostingLink entry = p->link[row];
    CettaMamPosting *list = &p->buckets[entry.bucket - 1];
    if (list->first_live == row) {
        uint32_t n = entry.next;
        while (n && q->link[n].death) n = p->link[n].next;
        list->first_live = n;
    }
    if (list->last_live == row) {
        uint32_t n = entry.prev;
        while (n && q->link[n].death) n = p->link[n].prev;
        list->last_live = n;
    }
    --list->count;
}

static inline void cetta_mam_projection_unlink(CettaMamProjection *p,
                                               uint32_t row) {
    CettaMamPostingLink entry = p->link[row];
    if (!entry.bucket) return;
    CettaMamPosting *list = &p->buckets[entry.bucket - 1];
    if (entry.prev) p->link[entry.prev].next = entry.next;
    else list->first = entry.next;
    if (entry.next) p->link[entry.next].prev = entry.prev;
    else list->last = entry.prev;
    p->link[row].bucket = 0;
}

static inline uint32_t cetta_mam_projection_next(const CettaMamProjection *p,
                                                const CettaMamChain *q,
                                                const CettaMamReadCut *cut, uint32_t row) {
    while (row && row != cut->last) {
        row = p->link[row].next;
        if (row && (!q->link || !q->link[row].death || q->link[row].death > cut->time))
            return row;
    }
    return 0;
}

#endif
