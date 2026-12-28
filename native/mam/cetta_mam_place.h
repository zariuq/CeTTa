#ifndef CETTA_MAM_PLACE_H
#define CETTA_MAM_PLACE_H

#include <stdbool.h>
#include <stdint.h>

/* A place borrows a node and its lexical environment from one pinned
 * view. The view interprets the words, including zero. A node may be
 * a table index, an offset in an immutable file or a stable address.
 * Relocatable storage uses indices. A child keeps the environment in
 * which it was bound, which can differ from its parent's.
 *
 * The pair is a key only within that view and its lifetime. Before
 * publishing a result, retain the owner or materialize the result.
 * Key equality says nothing about a dialect's equality of terms. */
typedef struct {
    uint64_t syntax;
    uint64_t context;
} CettaMamPlace;

static inline bool cetta_mam_place_same(CettaMamPlace a, CettaMamPlace b) {
    return a.syntax == b.syntax && a.context == b.context;
}

static inline uint64_t cetta_mam_place_hash(CettaMamPlace p) {
    uint64_t h = (p.syntax * UINT64_C(0x9E3779B97F4A7C15)) ^
                 (p.context * UINT64_C(0xC2B2AE3D27D4EB4F));
    h ^= h >> 31;
    h *= UINT64_C(0x165667B19E3779F9);
    return h ^ (h >> 32);
}

#endif
