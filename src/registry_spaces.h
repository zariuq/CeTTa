#ifndef CETTA_REGISTRY_SPACES_H
#define CETTA_REGISTRY_SPACES_H

#include "space.h"
#include "u64_index.h"

/* In a retiring registry several names can own the same space. The first
 * binding releases it. The tracked sets must leave every bound space alone.
 * A short table or an allocation failure uses the original exact scan. */
typedef struct {
    const Registry *scan;
    CettaU64Index first;
} RegistrySpaces;

static inline void registry_spaces_init(RegistrySpaces *spaces, const Registry *table, size_t lookups) {
    *spaces = (RegistrySpaces){.scan = registry_table(table)};
    const Registry *r = spaces->scan;
    if (!r || lookups <= 1u || r->entries == r->inline_entries) return;
    for (uint32_t i = 0; i < r->len; ++i) {
        Atom *value = r->entries[i].value;
        if (!value || value->kind != ATOM_GROUNDED || value->ground.gkind != GV_SPACE) continue;
        CettaGsltU32IndexInsertResultV1 status =
            cetta_u64_index_insert(&spaces->first, (uintptr_t)value->ground.ptr, i);
        if (status != CETTA_GSLT_U32_INDEX_INSERTED_V1 &&
            status != CETTA_GSLT_U32_INDEX_DUPLICATE_V1) {
            cetta_u64_index_free(&spaces->first);
            return;
        }
    }
    spaces->scan = NULL;
}

static inline uint32_t registry_space_first(const RegistrySpaces *spaces, const Space *space) {
    const Registry *r = spaces->scan;
    if (!r) {
        uint32_t first;
        return cetta_u64_index_find(&spaces->first, (uintptr_t)space, &first)
            ? first : UINT32_MAX;
    }
    for (uint32_t i = 0; i < r->len; ++i) {
        Atom *value = r->entries[i].value;
        if (value && value->kind == ATOM_GROUNDED && value->ground.gkind == GV_SPACE &&
            value->ground.ptr == space) return i;
    }
    return UINT32_MAX;
}
#endif
