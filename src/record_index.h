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

static inline bool cetta_record_find(const CettaRecordIndex *index, uint64_t id, uint32_t *position) {
    if (id >= index->first && id - index->first < index->consecutive) {
        *position = (uint32_t)(id - index->first);
        return true;
    }
    return index->count > index->consecutive && cetta_u64_index_find(&index->extra, id, position);
}

static inline CettaGsltU32IndexInsertResultV1 cetta_record_append(CettaRecordIndex *index,
                                                                 uint64_t id) {
    if (index->count == UINT32_MAX) return CETTA_GSLT_U32_INDEX_RESOURCE_V1;
    if (!index->count) index->first = id;
    if (id >= index->first && id - index->first < index->consecutive)
        return CETTA_GSLT_U32_INDEX_DUPLICATE_V1;
    if (index->count == index->consecutive && id >= index->first && id - index->first == index->count)
        ++index->consecutive;
    else {
        CettaGsltU32IndexInsertResultV1 r = cetta_u64_index_insert(&index->extra, id, index->count);
        if (r != CETTA_GSLT_U32_INDEX_INSERTED_V1) return r;
    }
    ++index->count;
    return CETTA_GSLT_U32_INDEX_INSERTED_V1;
}

static inline void cetta_record_index_free(CettaRecordIndex *index) {
    cetta_u64_index_free(&index->extra);
    *index = (CettaRecordIndex){0};
}

#endif
