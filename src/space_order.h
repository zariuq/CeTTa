#ifndef CETTA_SPACE_ORDER_H
#define CETTA_SPACE_ORDER_H

#include "../native/mam/cetta_mam_slot_order.h"

static inline void cetta_order_init(CettaOrder *o) {
    *o = (CettaOrder)CETTA_ORDER_EMPTY;
}

static inline void cetta_order_free(CettaOrder *o) {
    free(o->nodes);
    cetta_order_init(o);
}

static inline void cetta_order_clear(CettaOrder *o) {
    if (o->nodes && o->cap)
        memset(o->nodes, 0, (size_t)o->cap * sizeof(*o->nodes));
    o->root = CETTA_ORDER_NONE;
    o->least = CETTA_ORDER_NONE;
    o->count = 0u;
}

/* Additional operations on the live order of a Space, including
 * carrying that order through a contraction of its rows. */
static inline uint32_t cetta_order_rank(const CettaOrder *o, uint32_t slot);
static inline uint32_t cetta_order_select(const CettaOrder *o, uint32_t rank);

/* The first slot not before the key, sought from SLOT, a held slot before it:
 * by ranks doubling away from SLOT, then halving, so it costs about twice the
 * logarithm of the slots between them in comparisons, however many the order
 * holds; the slot after SLOT, then the greatest slot, are tried first, so the
 * key past SLOT's successor, or past every slot, costs one or two.  False when
 * a comparison could not be made. */
static inline bool cetta_order_lower_bound_from(const CettaOrder *o,
                                                CettaOrderProbe probe,
                                                void *context, uint32_t slot,
                                                uint32_t *slot_out) {
    uint32_t next = cetta_order_next(o, slot);
    int order = 1;
    if (next != CETTA_ORDER_NONE && !probe(context, next, &order))
        return false;
    if (order >= 0) {
        *slot_out = next;
        return true;
    }
    if (!probe(context, cetta_order_rightmost_(o, o->root), &order))
        return false;
    if (order < 0) {
        *slot_out = CETTA_ORDER_NONE;
        return true;
    }
    /* The slot after SLOT is before the key and the greatest slot is not: the
     * key stands at an offset from SLOT in (1, span - 1]. */
    uint64_t base = cetta_order_rank(o, slot);
    uint64_t span = (uint64_t)o->count - base;
    uint64_t before = 1u, after = 2u;
    while (after < span - 1u) {
        if (!probe(context, cetta_order_select(o, (uint32_t)(base + after)),
                   &order))
            return false;
        if (order >= 0)
            break;
        before = after;
        after *= 2u;
    }
    if (after > span - 1u)
        after = span - 1u;
    while (after - before > 1u) {
        uint64_t mid = before + (after - before) / 2u;
        if (!probe(context, cetta_order_select(o, (uint32_t)(base + mid)),
                   &order))
            return false;
        if (order >= 0)
            after = mid;
        else
            before = mid;
    }
    *slot_out = cetta_order_select(o, (uint32_t)(base + after));
    return true;
}

/* How many held slots stand before SLOT, which the order holds. */
static inline uint32_t cetta_order_rank(const CettaOrder *o, uint32_t slot) {
    uint32_t rank = cetta_order_size_(o, o->nodes[slot].left);
    uint32_t parent = o->nodes[slot].parent;
    while (parent != CETTA_ORDER_NONE) {
        if (o->nodes[parent].right == slot)
            rank += cetta_order_size_(o, o->nodes[parent].left) + 1u;
        slot = parent;
        parent = o->nodes[slot].parent;
    }
    return rank;
}

/* The slot with RANK slots before it; none when the order holds no more. */
static inline uint32_t cetta_order_select(const CettaOrder *o,
                                          uint32_t rank) {
    uint32_t at = o->root;
    while (at != CETTA_ORDER_NONE) {
        uint32_t before = cetta_order_size_(o, o->nodes[at].left);
        if (rank < before) {
            at = o->nodes[at].left;
        } else if (rank == before) {
            return at;
        } else {
            rank -= before + 1u;
            at = o->nodes[at].right;
        }
    }
    return CETTA_ORDER_NONE;
}

static inline uint32_t cetta_order_build_(CettaOrder *o, const uint32_t *slots,
                                          uint32_t lo, uint32_t hi,
                                          uint32_t parent) {
    if (lo >= hi)
        return CETTA_ORDER_NONE;
    uint32_t mid = lo + (hi - lo) / 2u;
    uint32_t n = slots[mid];
    o->nodes[n].parent = parent;
    o->nodes[n].size = hi - lo;
    o->nodes[n].left = cetta_order_build_(o, slots, lo, mid, n);
    o->nodes[n].right = cetta_order_build_(o, slots, mid + 1u, hi, n);
    return n;
}

/* Hold exactly SLOTS, COUNT distinct slots below LIMIT given in their order.
 * False, leaving the order empty, when there is no room. */
static inline bool cetta_order_build(CettaOrder *o, const uint32_t *slots,
                                     uint32_t count, uint64_t limit) {
    cetta_order_clear(o);
    if (!cetta_order_reserve(o, limit))
        return false;
    o->root = cetta_order_build_(o, slots, 0u, count, CETTA_ORDER_NONE);
    o->least = count ? slots[0] : CETTA_ORDER_NONE;
    o->count = count;
    return true;
}

/* Make DST the order SRC is.  False, leaving DST empty, without room. */
static inline bool cetta_order_copy(CettaOrder *dst, const CettaOrder *src) {
    cetta_order_free(dst);
    if (src->cap) {
        dst->nodes = malloc((size_t)src->cap * sizeof(*dst->nodes));
        if (!dst->nodes)
            return false;
        memcpy(dst->nodes, src->nodes,
               (size_t)src->cap * sizeof(*dst->nodes));
    }
    dst->cap = src->cap;
    dst->root = src->root;
    dst->least = src->least;
    dst->count = src->count;
    return true;
}

/* Renumber the slots held: slot R becomes TARGET[R], which keeps their order
 * (a slot with TARGET[R] == GONE is given up first).  SOURCE slots are read,
 * LIMIT is one past the greatest new slot.  False, leaving the order empty,
 * without room. */
static inline bool cetta_order_transport(CettaOrder *o, const uint64_t *target,
                                         uint64_t source, uint64_t gone,
                                         uint64_t limit) {
    uint32_t reach = source < o->cap ? (uint32_t)source : o->cap;
    for (uint32_t slot = 0u; slot < reach; slot++) {
        if (o->nodes[slot].size != 0u && target[slot] == gone)
            cetta_order_remove(o, slot);
    }
    /* A slot past the slots read is not renumbered: the caller reads them all. */
    for (uint32_t slot = reach; slot < o->cap; slot++) {
        if (o->nodes[slot].size != 0u)
            cetta_order_remove(o, slot);
    }
    if (limit >= CETTA_ORDER_NONE) {
        cetta_order_clear(o);
        return false;
    }
    uint64_t cap = 16u;
    while (cap < limit)
        cap *= 2u;
    CettaOrderNode *nodes = calloc((size_t)cap, sizeof(*nodes));
    if (!nodes) {
        cetta_order_clear(o);
        return false;
    }
#define CETTA_ORDER_MOVED_(n) \
    ((n) == CETTA_ORDER_NONE ? CETTA_ORDER_NONE : (uint32_t)target[(n)])
    for (uint32_t slot = 0u; slot < reach; slot++) {
        const CettaOrderNode *node = &o->nodes[slot];
        if (node->size == 0u)
            continue;
        nodes[target[slot]] = (CettaOrderNode){
            .left = CETTA_ORDER_MOVED_(node->left),
            .right = CETTA_ORDER_MOVED_(node->right),
            .parent = CETTA_ORDER_MOVED_(node->parent),
            .size = node->size,
        };
    }
    o->root = CETTA_ORDER_MOVED_(o->root);
    o->least = CETTA_ORDER_MOVED_(o->least);
#undef CETTA_ORDER_MOVED_
    free(o->nodes);
    o->nodes = nodes;
    o->cap = (uint32_t)cap;
    return true;
}

static inline size_t cetta_order_bytes(const CettaOrder *o) {
    return (size_t)o->cap * sizeof(*o->nodes);
}

#endif
