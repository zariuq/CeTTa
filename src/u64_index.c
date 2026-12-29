#include "u64_index.h"

#include <limits.h>
#include <stdlib.h>
#include <string.h>

enum { U64_INIT_CAP = 16u, U64_PROBE_LIMIT = 32u };

/* The complete runtime supplies its process-key source. Standalone builds
 * remain exact and worst-case bounded with deterministic placement. */
extern uint64_t cetta_placement_key_next(void) __attribute__((weak));

struct CettaU64Overflow {
    CettaU64Overflow *left, *right;
    uint64_t key;
    uint32_t value, height;
};

static inline uint64_t u64_key_hash(uint64_t x) {
    x ^= x >> 30u;
    x *= UINT64_C(0xbf58476d1ce4e5b9);
    x ^= x >> 27u;
    x *= UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31u);
}

static uint32_t u64_height(const CettaU64Overflow *n) { return n ? n->height : 0u; }

static void u64_update(CettaU64Overflow *n) {
    uint32_t l = u64_height(n->left), r = u64_height(n->right);
    n->height = 1u + (l > r ? l : r);
}

static CettaU64Overflow *u64_rot_r(CettaU64Overflow *n) {
    CettaU64Overflow *r = n->left;
    n->left = r->right;
    r->right = n;
    u64_update(n);
    u64_update(r);
    return r;
}

static CettaU64Overflow *u64_rot_l(CettaU64Overflow *n) {
    CettaU64Overflow *r = n->right;
    n->right = r->left;
    r->left = n;
    u64_update(n);
    u64_update(r);
    return r;
}

static CettaU64Overflow *u64_tree_insert(CettaU64Overflow *root, CettaU64Overflow *fresh) {
    if (!root) return fresh;
    if (fresh->key < root->key) root->left = u64_tree_insert(root->left, fresh);
    else root->right = u64_tree_insert(root->right, fresh);
    u64_update(root);
    uint32_t l = u64_height(root->left), r = u64_height(root->right);
    if (l > r + 1u) {
        if (u64_height(root->left->right) > u64_height(root->left->left))
            root->left = u64_rot_l(root->left);
        return u64_rot_r(root);
    }
    if (r > l + 1u) {
        if (u64_height(root->right->left) > u64_height(root->right->right))
            root->right = u64_rot_r(root->right);
        return u64_rot_l(root);
    }
    return root;
}

static void u64_tree_free(CettaU64Overflow *n) {
    if (!n) return;
    u64_tree_free(n->left);
    u64_tree_free(n->right);
    free(n);
}

static const CettaU64Overflow *u64_tree_find(const CettaU64Overflow *n, uint64_t key) {
    while (n) {
        if (n->key == key) return n;
        n = key < n->key ? n->left : n->right;
    }
    return NULL;
}

static bool u64_shape_valid(const CettaU64Index *index) {
    if (!index) return false;
    if (!index->cap)
        return !index->length && !index->slots && !index->overflow && !index->overflow_len;
    return index->cap >= U64_INIT_CAP && (index->cap & (index->cap - 1u)) == 0u &&
           index->length <= index->cap && index->slots &&
           index->overflow_len <= index->length &&
           ((index->overflow == NULL) == (index->overflow_len == 0u));
}

void cetta_u64_index_init(CettaU64Index *index) {
    if (index) memset(index, 0, sizeof(*index));
}

void cetta_u64_index_free(CettaU64Index *index) {
    if (!index) return;
    free(index->slots);
    u64_tree_free(index->overflow);
    cetta_u64_index_init(index);
}

size_t cetta_u64_index_bytes(const CettaU64Index *index) {
    if (!index) return 0u;
    size_t slot_bytes, over_bytes, total;
    if (__builtin_mul_overflow((size_t)index->cap, sizeof(CettaU64Slot), &slot_bytes) ||
        __builtin_mul_overflow((size_t)index->overflow_len, sizeof(CettaU64Overflow), &over_bytes) ||
        __builtin_add_overflow(slot_bytes, over_bytes, &total))
        return SIZE_MAX;
    return total;
}

bool cetta_u64_index_find(const CettaU64Index *index, uint64_t key, uint32_t *value) {
    if (!index || !value || !index->cap || !index->slots) return false;
    uint32_t mask = index->cap - 1u;
    uint32_t start = (uint32_t)u64_key_hash(key ^ index->placement_salt) & mask;
    uint32_t limit = index->cap < U64_PROBE_LIMIT ? index->cap : U64_PROBE_LIMIT;
    const CettaU64Slot *slots = index->slots;
    for (uint32_t p = 0u; p < limit; ++p) {
        const CettaU64Slot *s = &slots[(start + p) & mask];
        if (!s->occupied) return false;
        if (s->key == key) {
            *value = s->value;
            return true;
        }
    }
    if (!index->overflow) return false;
    const CettaU64Overflow *n = u64_tree_find(index->overflow, key);
    if (!n) return false;
    *value = n->value;
    return true;
}

static bool u64_put_absent(CettaU64Index *index, uint64_t key, uint32_t value) {
    uint32_t mask = index->cap - 1u;
    uint32_t start = (uint32_t)u64_key_hash(key ^ index->placement_salt) & mask;
    uint32_t limit = index->cap < U64_PROBE_LIMIT ? index->cap : U64_PROBE_LIMIT;
    CettaU64Slot *slots = index->slots;
    for (uint32_t p = 0u; p < limit; ++p) {
        CettaU64Slot *s = &slots[(start + p) & mask];
        if (!s->occupied) {
            s->key = key;
            s->value = value;
            s->occupied = 1u;
            index->length++;
            return true;
        }
        if (s->key == key) return false;
    }
    CettaU64Overflow *node = (CettaU64Overflow *)malloc(sizeof(*node));
    if (!node) return false;
    *node = (CettaU64Overflow){.key = key, .value = value, .height = 1u};
    index->overflow = u64_tree_insert(index->overflow, node);
    index->overflow_len++;
    index->length++;
    return true;
}

static bool u64_tree_copy(const CettaU64Overflow *n, CettaU64Index *dst) {
    return !n || (u64_tree_copy(n->left, dst) &&
                  u64_put_absent(dst, n->key, n->value) &&
                  u64_tree_copy(n->right, dst));
}

bool cetta_u64_index_copy(CettaU64Index *to, const CettaU64Index *from) {
    if (!to || to == from) return to && u64_shape_valid(from);
    cetta_u64_index_init(to);
    if (!u64_shape_valid(from)) return false;
    if (!from->length) return true;
    size_t bytes;
    if (__builtin_mul_overflow((size_t)from->cap, sizeof(*to->slots), &bytes)) return false;
    to->slots = malloc(bytes);
    if (!to->slots) return false;
    memcpy(to->slots, from->slots, bytes);
    to->cap = from->cap;
    to->placement_salt = from->placement_salt;
    to->length = from->length - from->overflow_len;
    if (u64_tree_copy(from->overflow, to) && to->length == from->length) return true;
    cetta_u64_index_free(to);
    return false;
}

/* Build the resized table and insert key privately; allocation failure
 * leaves the original index untouched. */
static bool u64_rebuild_insert(CettaU64Index *index, uint32_t next_cap,
                               uint64_t key, uint32_t value) {
    size_t alloc_bytes;
    if (__builtin_mul_overflow((size_t)next_cap, sizeof(CettaU64Slot), &alloc_bytes))
        return false;
    CettaU64Index fresh;
    cetta_u64_index_init(&fresh);
    fresh.cap = next_cap;
    fresh.placement_salt = index->placement_salt;
    if (!index->cap && cetta_placement_key_next)
        fresh.placement_salt = cetta_placement_key_next();
    fresh.slots = (CettaU64Slot *)calloc(1u, alloc_bytes);
    if (!fresh.slots) return false;
    bool ok = true;
    for (uint32_t i = 0u; ok && i < index->cap; ++i)
        if (index->slots[i].occupied)
            ok = u64_put_absent(&fresh, index->slots[i].key, index->slots[i].value);
    ok = ok && u64_tree_copy(index->overflow, &fresh) &&
         u64_put_absent(&fresh, key, value) && fresh.length == index->length + 1u;
    if (!ok) {
        cetta_u64_index_free(&fresh);
        return false;
    }
    cetta_u64_index_free(index);
    *index = fresh;
    return true;
}

CettaGsltU32IndexInsertResultV1 cetta_u64_index_insert(CettaU64Index *index,
                                                       uint64_t key, uint32_t value) {
    if (!u64_shape_valid(index)) return CETTA_GSLT_U32_INDEX_INVALID_V1;
    uint32_t existing;
    if (cetta_u64_index_find(index, key, &existing))
        return CETTA_GSLT_U32_INDEX_DUPLICATE_V1;
    if (index->length == UINT32_MAX) return CETTA_GSLT_U32_INDEX_RESOURCE_V1;
    if (!index->cap || ((uint64_t)index->length + 1u) * 10u > (uint64_t)index->cap * 7u) {
        if (index->cap > UINT32_MAX / 2u) return CETTA_GSLT_U32_INDEX_RESOURCE_V1;
        uint32_t next_cap = index->cap ? index->cap * 2u : U64_INIT_CAP;
        return u64_rebuild_insert(index, next_cap, key, value)
            ? CETTA_GSLT_U32_INDEX_INSERTED_V1 : CETTA_GSLT_U32_INDEX_RESOURCE_V1;
    }
    return u64_put_absent(index, key, value)
        ? CETTA_GSLT_U32_INDEX_INSERTED_V1 : CETTA_GSLT_U32_INDEX_RESOURCE_V1;
}
