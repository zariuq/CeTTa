/* cetta_mam_id_table.h - adaptive 3-tier stream export ID map.
 *
 * Maps 64-bit external export IDs to dense 32-bit internal handles while
 * rejecting duplicate IDs and out-of-range/forward references in O(1):
 *   Tier 1 (identity_plus1): zero bytes allocated when IDs 0,1,2,... map to 1,2,3,...
 *   Tier 2 (contiguous):     flat uint32_t array when IDs are contiguous from base.
 *   Tier 3 (sparse):         64-bit open-addressed hash table materialized on demand.
 */
#ifndef CETTA_MAM_ID_TABLE_H
#define CETTA_MAM_ID_TABLE_H

#include "cetta_mam_alloc.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

typedef enum {
    CETTA_MAM_ID_OK = 0,
    CETTA_MAM_ID_DUPLICATE = 1,
    CETTA_MAM_ID_OOM = 2,
    CETTA_MAM_ID_OVERFLOW = 3
} CettaMamIdStatus;

typedef struct {
    uint64_t key;
    uint32_t val; /* 1-based position into vals[] (0 = empty slot) */
    uint32_t pad;
} CettaMamIdSlot;

typedef struct {
    uint32_t       *vals;
    size_t          cap;
    uint64_t        base;
    uint32_t        count;
    bool            contiguous;
    bool            identity_plus1; /* contiguous, base==0, vals[i]==i+1 (vals==NULL) */
    CettaMamIdSlot *hash;
    size_t          hash_cap;
    size_t          hash_used;
} CettaMamIdTable;

static inline void cetta_mam_id_table_init(CettaMamIdTable *t) {
    *t = (CettaMamIdTable){0};
}

static inline void cetta_mam_id_table_free(CettaMamIdTable *t) {
    free(t->vals);
    free(t->hash);
    *t = (CettaMamIdTable){0};
}

static inline uint32_t cetta_mam_id_table_count(const CettaMamIdTable *t) {
    return t->count;
}

static inline size_t cetta_mam_id_hash_slot(uint64_t key, size_t mask) {
    return (size_t)((key ^ (key >> 33)) * UINT64_C(0xff51afd7ed558ccd)) & mask;
}

static inline bool cetta_mam_id_table_grow_vals(CettaMamIdTable *t, size_t need, bool hugepages) {
    if (need <= t->cap) return true;
    size_t n = t->cap ? t->cap * 2u : 1024u;
    if (n < need) n = need;
    if (n > SIZE_MAX / sizeof(*t->vals)) return false;
    uint32_t *p = (uint32_t *)realloc(t->vals, n * sizeof(*t->vals));
    if (!p) return false;
    t->vals = p;
    t->cap = n;
#if defined(__linux__) && defined(MADV_HUGEPAGE)
    if (hugepages && n * sizeof(*t->vals) >= CETTA_MAM_HUGEPAGE_BYTES)
        (void)madvise(p, n * sizeof(*t->vals), MADV_HUGEPAGE);
#else
    (void)hugepages;
#endif
    return true;
}

static inline bool cetta_mam_id_table_hash_grow(CettaMamIdTable *t, size_t want) {
    size_t ncap = t->hash_cap ? t->hash_cap * 2u : 1024u;
    while (ncap < want * 2u) {
        if (ncap > SIZE_MAX / 2u) return false;
        ncap *= 2u;
    }
    if (ncap > SIZE_MAX / sizeof(CettaMamIdSlot)) return false;
    CettaMamIdSlot *nh = (CettaMamIdSlot *)calloc(ncap, sizeof(*nh));
    if (!nh) return false;
    size_t mask = ncap - 1u;
    for (size_t i = 0; i < t->hash_cap; ++i) {
        if (!t->hash[i].val) continue;
        size_t s = cetta_mam_id_hash_slot(t->hash[i].key, mask);
        while (nh[s].val) s = (s + 1u) & mask;
        nh[s] = t->hash[i];
    }
    free(t->hash);
    t->hash = nh;
    t->hash_cap = ncap;
    return true;
}

static inline CettaMamIdStatus cetta_mam_id_table_hash_insert(
        CettaMamIdTable *t, uint64_t id, uint32_t pos1) {
    if ((t->hash_used + 1u) * 2u >= t->hash_cap) {
        if (!cetta_mam_id_table_hash_grow(t, t->hash_used + 1u))
            return CETTA_MAM_ID_OOM;
    }
    size_t mask = t->hash_cap - 1u;
    size_t s = cetta_mam_id_hash_slot(id, mask);
    while (t->hash[s].val) {
        if (t->hash[s].key == id) return CETTA_MAM_ID_DUPLICATE;
        s = (s + 1u) & mask;
    }
    t->hash[s] = (CettaMamIdSlot){id, pos1, 0};
    ++t->hash_used;
    return CETTA_MAM_ID_OK;
}

static inline CettaMamIdStatus cetta_mam_id_table_append(
        CettaMamIdTable *t, uint64_t id, uint32_t val, bool hugepages) {
    uint32_t pos = t->count;
    if (pos == UINT32_MAX) return CETTA_MAM_ID_OVERFLOW;
    if (pos == 0u) {
        if (id == 0u && val == 1u) {
            t->base = 0u;
            t->contiguous = true;
            t->identity_plus1 = true;
            t->count = 1u;
            return CETTA_MAM_ID_OK;
        }
        if (!cetta_mam_id_table_grow_vals(t, 1u, hugepages))
            return CETTA_MAM_ID_OOM;
        t->base = id;
        t->contiguous = true;
        t->identity_plus1 = false;
        t->vals[0] = val;
        t->count = 1u;
        return CETTA_MAM_ID_OK;
    }
    if (t->identity_plus1) {
        if (id == (uint64_t)pos && val == pos + 1u) {
            t->count = pos + 1u;
            return CETTA_MAM_ID_OK;
        }
        if (id < (uint64_t)pos) return CETTA_MAM_ID_DUPLICATE;
        if (!cetta_mam_id_table_grow_vals(t, (size_t)pos + 1u, hugepages))
            return CETTA_MAM_ID_OOM;
        for (uint32_t j = 0; j < pos; ++j) t->vals[j] = j + 1u;
        t->identity_plus1 = false;
    } else {
        if (!cetta_mam_id_table_grow_vals(t, (size_t)pos + 1u, hugepages))
            return CETTA_MAM_ID_OOM;
    }
    if (t->contiguous) {
        if (id == t->base + pos) {
            t->vals[pos] = val;
            t->count = pos + 1u;
            return CETTA_MAM_ID_OK;
        }
        if (id >= t->base && id - t->base < pos)
            return CETTA_MAM_ID_DUPLICATE;
        if (!cetta_mam_id_table_hash_grow(t, (size_t)pos + 2u))
            return CETTA_MAM_ID_OOM;
        for (uint32_t j = 0; j < pos; ++j) {
            CettaMamIdStatus st = cetta_mam_id_table_hash_insert(t, t->base + j, j + 1u);
            if (st != CETTA_MAM_ID_OK) return st;
        }
        t->contiguous = false;
    }
    CettaMamIdStatus st = cetta_mam_id_table_hash_insert(t, id, pos + 1u);
    if (st != CETTA_MAM_ID_OK) return st;
    t->vals[pos] = val;
    t->count = pos + 1u;
    return CETTA_MAM_ID_OK;
}

static inline CettaMamIdStatus cetta_mam_id_table_append_u32_fast(
        CettaMamIdTable *t, uint32_t id, uint32_t val, bool hugepages) {
    uint32_t pos = t->count;
    if (__builtin_expect(t->identity_plus1, 1)) {
        if (__builtin_expect(id == pos && val == pos + 1u && pos < UINT32_MAX, 1)) {
            t->count = pos + 1u;
            return CETTA_MAM_ID_OK;
        }
        return cetta_mam_id_table_append(t, id, val, hugepages);
    }
    if (__builtin_expect(t->contiguous && pos > 0u && pos < t->cap && (uint64_t)id == t->base + pos, 1)) {
        t->vals[pos] = val;
        t->count = pos + 1u;
        return CETTA_MAM_ID_OK;
    }
    return cetta_mam_id_table_append(t, id, val, hugepages);
}

static inline bool cetta_mam_id_table_get(const CettaMamIdTable *t, uint64_t id, uint32_t *out) {
    if (__builtin_expect(t->identity_plus1, 0)) {
        if (__builtin_expect(id >= t->count, 0)) return false;
        *out = (uint32_t)id + 1u;
        return true;
    }
    if (__builtin_expect(t->contiguous, 1)) {
        if (__builtin_expect(id < t->base || id - t->base >= t->count, 0)) return false;
        *out = t->vals[(uint32_t)(id - t->base)];
        return true;
    }
    if (!t->hash_cap) return false;
    size_t mask = t->hash_cap - 1u;
    size_t s = cetta_mam_id_hash_slot(id, mask);
    while (t->hash[s].val) {
        if (t->hash[s].key == id) {
            *out = t->vals[t->hash[s].val - 1u];
            return true;
        }
        s = (s + 1u) & mask;
    }
    return false;
}

#endif /* CETTA_MAM_ID_TABLE_H */
