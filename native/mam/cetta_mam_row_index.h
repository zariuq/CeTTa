/* Keys live on the rows that own them. The index borrows only one-based
 * numbers and never retains a pointer across a possible array growth.
 * A row may be renumbered with its key unchanged. Remove the association
 * before recycling its number for a different key. */
#ifndef CETTA_MAM_ROW_INDEX_H
#define CETTA_MAM_ROW_INDEX_H

#include "cetta_mam_compact_index.h"
#include <stdlib.h>
#include <string.h>

typedef struct { uint32_t family, first, second; } CettaMamRowKey;
typedef struct {
    const void *store;
    CettaMamRowKey (*key)(const void *store, uint32_t number);
} CettaMamRowView;

typedef struct {
    CettaMamBucket10 *buckets;
    size_t count, used, overflows, deletes;
} CettaMamRowIndex;

static inline uint64_t cetta_mam_row_hash(CettaMamRowKey key) {
    uint64_t h = (((uint64_t)key.first << 32) | key.second) ^
                 ((uint64_t)key.family * UINT64_C(0x9e3779b97f4a7c15));
    h ^= h >> 29;
    h *= UINT64_C(0xbf58476d1ce4e5b9);
    return h ^ (h >> 32);
}

static inline uint32_t *cetta_mam_row_slot(const CettaMamRowIndex *index,
                                            CettaMamRowView view, CettaMamRowKey key) {
    uint32_t hash = (uint32_t)cetta_mam_row_hash(key);
    uint16_t tag = cetta_mam_b10_filter_tag(hash);
    size_t bi = cetta_mam_b10_home(hash, index->count);
    for (size_t step = 0; step < index->count; ++step, bi = (bi + 1u) & (index->count - 1u)) {
        CettaMamBucket10 *b = index->buckets + bi;
        uint8_t count;
        for (uint32_t mask = cetta_mam_b10_match_mask10(b, tag, &count); mask; mask &= mask - 1u) {
            uint32_t *slot = &b->slot[cetta_mam_b10_ctz10(mask)];
            CettaMamRowKey actual = view.key(view.store, *slot);
            if (actual.family == key.family && actual.first == key.first && actual.second == key.second)
                return slot;
        }
        if (!cetta_mam_b10_overflow(b)) break;
    }
    return NULL;
}

static inline uint32_t cetta_mam_row_get(const CettaMamRowIndex *index, CettaMamRowView view,
                                         CettaMamRowKey key) {
    const uint32_t *slot = cetta_mam_row_slot(index, view, key);
    return slot ? *slot : 0;
}

/* Rebuild from the live rows, without consulting an old slot after
 * releasing it. A failed allocation leaves all lookups available. */
static inline bool cetta_mam_row_rebuild(CettaMamRowIndex *index, CettaMamRowView view, size_t count) {
    if (!count || (count & (count - 1u)) || count > SIZE_MAX / sizeof(CettaMamBucket10) ||
        index->used >= count * CETTA_MAM_B10_SLOTS) return false;
    CettaMamBucket10 *fresh = calloc(count, sizeof(*fresh));
    if (!fresh) return false;
    size_t overflows = 0;
    for (size_t bi = 0; bi < index->count; ++bi) {
        const CettaMamBucket10 *b = index->buckets + bi;
        for (uint8_t s = 0; s < b->count; ++s) {
            uint32_t id = b->slot[s];
            uint32_t hash = (uint32_t)cetta_mam_row_hash(view.key(view.store, id));
            if (!cetta_mam_b10_insert_raw(fresh, count, &overflows, hash, id)) {
                free(fresh);
                return false;
            }
        }
    }
    free(index->buckets);
    *index = (CettaMamRowIndex){fresh, count, index->used, overflows, 0};
    return true;
}

/* Insert after proving absence against the current index. The row can
 * already be present in the carrier but its number must be fresh here. */
static inline bool cetta_mam_row_insert(CettaMamRowIndex *index, CettaMamRowView view,
                                         CettaMamRowKey key, uint32_t id, bool (*reserve)(void)) {
    if (!id) return false;
    bool grow = cetta_mam_b10_needs_grow(index->used, index->count);
    if (grow || cetta_mam_b10_needs_repack(index->count, index->overflows, index->deletes)) {
        size_t count = index->count;
        if (grow || index->used >= count * 5u) count = count ? 2u * count : 2u;
        index->deletes = 0;
        if (!cetta_mam_row_rebuild(index, view, count) &&
            !cetta_mam_b10_has_room(index->used, index->count, false) &&
            !(reserve && reserve() && cetta_mam_b10_has_room(index->used, index->count, true)))
            return false;
    }
    if (!cetta_mam_b10_insert_raw(index->buckets, index->count, &index->overflows,
                                  (uint32_t)cetta_mam_row_hash(key), id)) return false;
    ++index->used;
    return true;
}

/* A later owner may supersede an earlier answer to the same question. */
static inline bool cetta_mam_row_put(CettaMamRowIndex *index, CettaMamRowView view,
                                      CettaMamRowKey key, uint32_t id, bool (*reserve)(void)) {
    if (!id) return false;
    uint32_t *slot = cetta_mam_row_slot(index, view, key);
    if (!slot) return cetta_mam_row_insert(index, view, key, id, reserve);
    *slot = id;
    return true;
}

/* A compaction may already have copied an earlier row into a hole. Use
 * the old number itself to identify its association. A superseded row
 * must never discard the new owner. Zero means that the row is gone. */
static inline bool cetta_mam_row_move(CettaMamRowIndex *index, CettaMamRowKey key,
                                       uint32_t before, uint32_t after) {
    if (!before || !index->used ||
        !cetta_mam_b10_relocate(index->buckets, index->count,
                                (uint32_t)cetta_mam_row_hash(key), before, after)) return false;
    if (!after) {
        --index->used;
        index->deletes = cetta_mam_b10_credit_add(index->deletes, index->count, 1u);
    }
    return true;
}

/* Start a new owner epoch. Every row may acquire a different key. */
static inline void cetta_mam_row_clear(CettaMamRowIndex *index) {
    if (index->used || index->overflows)
        memset(index->buckets, 0, index->count * sizeof *index->buckets);
    index->used = index->deletes = index->overflows = 0;
}

static inline void cetta_mam_row_release(CettaMamRowIndex *index) {
    free(index->buckets);
    *index = (CettaMamRowIndex){0};
}

#endif
