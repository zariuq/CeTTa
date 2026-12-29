#ifndef CETTA_RECORD_INDEX_H
#define CETTA_RECORD_INDEX_H

#include "u64_index.h"

/* Map an external record ID to its position in a stream of checked
 * records. A consecutive prefix needs no table. After the first gap
 * the exact index handles arbitrary order and the full 64-bit range. */
typedef struct {
    uint64_t first;
    uint32_t consecutive, count;
    CettaU64Index extra;
} CettaRecordIndex;

/* The position in the consecutive run, when it belongs to the cut.
 * No expression needs to form the possibly overflowing upper endpoint. */
static inline bool cetta_record_in_run(const CettaRecordIndex *index, uint64_t id,
                                       uint32_t length, uint32_t *position) {
    uint64_t offset = id - index->first;
    if (id < index->first || offset >= length) return false;
    *position = (uint32_t)offset;
    return true;
}

static inline bool cetta_record_find(const CettaRecordIndex *index, uint64_t id, uint32_t *position) {
    return cetta_record_in_run(index, id, index->consecutive, position) ||
        (index->count != index->consecutive && cetta_u64_index_find(&index->extra, id, position));
}

/* A historical cut names a position. Until it passes the first gap
 * even a miss requires no consultation of the sparse tail. */
static inline bool cetta_record_find_before(const CettaRecordIndex *index, uint64_t id,
                                             uint32_t end, uint32_t *position) {
    if (end <= index->consecutive)
        return cetta_record_in_run(index, id, end, position);
    uint32_t pos;
    if (!cetta_record_find(index, id, &pos) || pos >= end) return false;
    *position = pos;
    return true;
}

/* First publication, a duplicate, a gap or an exceptional record. */
static inline CettaGsltU32IndexInsertResultV1 cetta_record_outside_run(CettaRecordIndex *index,
                                                                      uint64_t id) {
    if (index->count == UINT32_MAX) return CETTA_GSLT_U32_INDEX_RESOURCE_V1;
    if (!index->count) {
        index->first = id;
        index->consecutive = index->count = 1u;
        return CETTA_GSLT_U32_INDEX_INSERTED_V1;
    }
    if (id >= index->first && id - index->first < index->consecutive)
        return CETTA_GSLT_U32_INDEX_DUPLICATE_V1;
    CettaGsltU32IndexInsertResultV1 r = cetta_u64_index_insert(&index->extra, id, index->count);
    if (r == CETTA_GSLT_U32_INDEX_INSERTED_V1) ++index->count;
    return r;
}

static inline CettaGsltU32IndexInsertResultV1 cetta_record_append(CettaRecordIndex *index,
                                                                 uint64_t id) {
    uint32_t n = index->count;
    if (n == index->consecutive && id >= index->first && id - index->first == n && n < UINT32_MAX) {
        index->consecutive = index->count = n + 1u;
        return CETTA_GSLT_U32_INDEX_INSERTED_V1;
    }
    return cetta_record_outside_run(index, id);
}

static inline void cetta_record_index_free(CettaRecordIndex *index) {
    cetta_u64_index_free(&index->extra);
    *index = (CettaRecordIndex){0};
}

#endif
