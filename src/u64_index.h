#ifndef CETTA_U64_INDEX_H
#define CETTA_U64_INDEX_H
#include "gslt_u32_index_v1.h"

/* Exact append-only u64 -> u32 indexing backed by a single-level open-addressed
 * 16-byte slot table with bounded linear probing and AVL overflow for worst-case
 * O(log N) lookup. Neither key nor value reserves a sentinel.
 * Mutation is caller-synchronized; returned values confer no ownership. */
typedef struct CettaU64Slot {
    uint64_t key;
    uint32_t value;
    uint8_t occupied;
} CettaU64Slot;

typedef struct CettaU64Overflow CettaU64Overflow;

typedef struct {
    CettaU64Slot *slots;
    CettaU64Overflow *overflow;
    uint64_t placement_salt;
    uint32_t length;
    uint32_t cap;
    uint32_t overflow_len;
} CettaU64Index;

void cetta_u64_index_init(CettaU64Index *);
void cetta_u64_index_free(CettaU64Index *);
size_t cetta_u64_index_bytes(const CettaU64Index *);
bool cetta_u64_index_find(const CettaU64Index *, uint64_t, uint32_t *);
CettaGsltU32IndexInsertResultV1 cetta_u64_index_insert(CettaU64Index *, uint64_t, uint32_t);
/* Initialize fresh storage TO with an independent copy of FROM.
 * Allocation failure leaves TO empty. A self-copy preserves the index. */
bool cetta_u64_index_copy(CettaU64Index *to, const CettaU64Index *from);
#endif
