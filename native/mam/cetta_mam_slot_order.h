#ifndef CETTA_MAM_SLOT_ORDER_H
#define CETTA_MAM_SLOT_ORDER_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* An order over the slots of a store: a weight-balanced search tree whose
 * nodes are the slot numbers themselves, so a slot is found without a search
 * and nothing is allocated for one beyond its slot.  The tree holds the
 * slots given to it and compares them through its caller; slots the caller's
 * order does not separate stand in slot order.  Every operation is
 * logarithmic in the slots held, in the worst case; none moves a slot.
 *
 * Balance is Adams' as corrected by Hirai and Yamamoto (delta 3, gamma 2):
 * neither subtree of a node holds more than three times the other's slots,
 * two slots or fewer always passing. */

#define CETTA_ORDER_NONE UINT32_MAX

typedef struct {
    uint32_t left, right, parent;
    /* The slots of this node's subtree; 0 for a slot the tree does not hold. */
    uint32_t size;
} CettaOrderNode;

typedef struct {
    CettaOrderNode *nodes; /* by slot */
    uint32_t cap;
    uint32_t root;
    uint32_t least;
    uint32_t count;
} CettaOrder;

/* Whether slot A stands before (negative), with (zero) or after (positive)
 * slot B.  False when the order of the two could not be found. */
typedef bool (*CettaOrderCompare)(void *context, uint32_t a, uint32_t b,
                                  int *order);

#define CETTA_ORDER_EMPTY {.root = CETTA_ORDER_NONE, .least = CETTA_ORDER_NONE}

static inline bool cetta_order_holds(const CettaOrder *o, uint32_t slot) {
    return slot < o->cap && o->nodes[slot].size != 0u;
}

static inline uint32_t cetta_order_size_(const CettaOrder *o, uint32_t n) {
    return n == CETTA_ORDER_NONE ? 0u : o->nodes[n].size;
}

/* Room for slots [0, slots). */
static inline bool cetta_order_reserve(CettaOrder *o, uint64_t slot_count) {
    if (slot_count <= o->cap)
        return true;
    if (slot_count >= CETTA_ORDER_NONE)
        return false;
    uint64_t cap = o->cap ? o->cap : 16u;
    while (cap < slot_count)
        cap *= 2u;
    if (cap >= CETTA_ORDER_NONE)
        cap = CETTA_ORDER_NONE - 1u;
    CettaOrderNode *nodes =
        realloc(o->nodes, (size_t)cap * sizeof(*nodes));
    if (!nodes)
        return false;
    memset(nodes + o->cap, 0, (size_t)(cap - o->cap) * sizeof(*nodes));
    o->nodes = nodes;
    o->cap = (uint32_t)cap;
    return true;
}

/* Put NEW where OLD hung under PARENT (the root when PARENT is none). */
static inline void cetta_order_hang_(CettaOrder *o, uint32_t parent,
                                     uint32_t old, uint32_t new_child) {
    if (parent == CETTA_ORDER_NONE)
        o->root = new_child;
    else if (o->nodes[parent].left == old)
        o->nodes[parent].left = new_child;
    else
        o->nodes[parent].right = new_child;
    if (new_child != CETTA_ORDER_NONE)
        o->nodes[new_child].parent = parent;
}

static inline void cetta_order_resize_(CettaOrder *o, uint32_t n) {
    o->nodes[n].size = cetta_order_size_(o, o->nodes[n].left) +
        cetta_order_size_(o, o->nodes[n].right) + 1u;
}

/* The right child of X rises over it. */
static inline uint32_t cetta_order_rotate_left_(CettaOrder *o, uint32_t x) {
    uint32_t y = o->nodes[x].right;
    uint32_t inner = o->nodes[y].left;
    cetta_order_hang_(o, o->nodes[x].parent, x, y);
    o->nodes[x].right = inner;
    if (inner != CETTA_ORDER_NONE)
        o->nodes[inner].parent = x;
    o->nodes[y].left = x;
    o->nodes[x].parent = y;
    cetta_order_resize_(o, x);
    cetta_order_resize_(o, y);
    return y;
}

static inline uint32_t cetta_order_rotate_right_(CettaOrder *o, uint32_t x) {
    uint32_t y = o->nodes[x].left;
    uint32_t inner = o->nodes[y].right;
    cetta_order_hang_(o, o->nodes[x].parent, x, y);
    o->nodes[x].left = inner;
    if (inner != CETTA_ORDER_NONE)
        o->nodes[inner].parent = x;
    o->nodes[y].right = x;
    o->nodes[x].parent = y;
    cetta_order_resize_(o, x);
    cetta_order_resize_(o, y);
    return y;
}

/* Recount X and restore its balance; the node now heading its subtree. */
static inline uint32_t cetta_order_balance_(CettaOrder *o, uint32_t x) {
    cetta_order_resize_(o, x);
    uint64_t l = cetta_order_size_(o, o->nodes[x].left);
    uint64_t r = cetta_order_size_(o, o->nodes[x].right);
    if (l + r <= 1u)
        return x;
    if (r > 3u * l) {
        uint32_t y = o->nodes[x].right;
        if ((uint64_t)cetta_order_size_(o, o->nodes[y].left) >=
            2u * (uint64_t)cetta_order_size_(o, o->nodes[y].right))
            (void)cetta_order_rotate_right_(o, y);
        return cetta_order_rotate_left_(o, x);
    }
    if (l > 3u * r) {
        uint32_t y = o->nodes[x].left;
        if ((uint64_t)cetta_order_size_(o, o->nodes[y].right) >=
            2u * (uint64_t)cetta_order_size_(o, o->nodes[y].left))
            (void)cetta_order_rotate_left_(o, y);
        return cetta_order_rotate_right_(o, x);
    }
    return x;
}

static inline void cetta_order_rebalance_up_(CettaOrder *o, uint32_t n) {
    while (n != CETTA_ORDER_NONE)
        n = o->nodes[cetta_order_balance_(o, n)].parent;
}

/* Take SLOT into the order.  False, with the order unchanged, when there is
 * no room for it, it is held already, or a comparison could not be made. */
static inline bool cetta_order_insert(CettaOrder *o, uint32_t slot,
                                      CettaOrderCompare compare,
                                      void *context) {
    if (!cetta_order_reserve(o, (uint64_t)slot + 1u) ||
        o->nodes[slot].size != 0u)
        return false;
    uint32_t parent = CETTA_ORDER_NONE;
    uint32_t at = o->root;
    bool leftmost = true;
    bool to_left = false;
    while (at != CETTA_ORDER_NONE) {
        int order = 0;
        if (!compare(context, slot, at, &order))
            return false;
        if (order == 0)
            order = slot < at ? -1 : 1;
        parent = at;
        to_left = order < 0;
        if (to_left) {
            at = o->nodes[at].left;
        } else {
            at = o->nodes[at].right;
            leftmost = false;
        }
    }
    o->nodes[slot] = (CettaOrderNode){
        .left = CETTA_ORDER_NONE, .right = CETTA_ORDER_NONE,
        .parent = parent, .size = 1u};
    if (parent == CETTA_ORDER_NONE)
        o->root = slot;
    else if (to_left)
        o->nodes[parent].left = slot;
    else
        o->nodes[parent].right = slot;
    if (leftmost)
        o->least = slot;
    o->count++;
    cetta_order_rebalance_up_(o, parent);
    return true;
}

static inline uint32_t cetta_order_leftmost_(const CettaOrder *o, uint32_t n) {
    while (o->nodes[n].left != CETTA_ORDER_NONE)
        n = o->nodes[n].left;
    return n;
}

static inline uint32_t cetta_order_rightmost_(const CettaOrder *o,
                                              uint32_t n) {
    while (o->nodes[n].right != CETTA_ORDER_NONE)
        n = o->nodes[n].right;
    return n;
}

/* The least slot held; none when the order is empty. */
static inline uint32_t cetta_order_least(const CettaOrder *o) {
    return o->least;
}

/* The slot after SLOT, which the order holds; none after the greatest. */
static inline uint32_t cetta_order_next(const CettaOrder *o, uint32_t slot) {
    if (o->nodes[slot].right != CETTA_ORDER_NONE)
        return cetta_order_leftmost_(o, o->nodes[slot].right);
    uint32_t parent = o->nodes[slot].parent;
    while (parent != CETTA_ORDER_NONE && o->nodes[parent].right == slot) {
        slot = parent;
        parent = o->nodes[slot].parent;
    }
    return parent;
}

/* Give up SLOT, which the order holds. */
static inline void cetta_order_remove(CettaOrder *o, uint32_t slot) {
    if (!cetta_order_holds(o, slot))
        return;
    if (o->least == slot)
        o->least = cetta_order_next(o, slot);
    CettaOrderNode x = o->nodes[slot];
    uint32_t start;
    if (x.left == CETTA_ORDER_NONE || x.right == CETTA_ORDER_NONE) {
        uint32_t child = x.left != CETTA_ORDER_NONE ? x.left : x.right;
        cetta_order_hang_(o, x.parent, slot, child);
        start = x.parent;
    } else {
        /* The neighbour from the larger side takes its place. */
        bool from_left = cetta_order_size_(o, x.left) >
            cetta_order_size_(o, x.right);
        uint32_t y = from_left ? cetta_order_rightmost_(o, x.left)
                               : cetta_order_leftmost_(o, x.right);
        uint32_t y_parent = o->nodes[y].parent;
        uint32_t y_child = from_left ? o->nodes[y].left : o->nodes[y].right;
        cetta_order_hang_(o, y_parent, y, y_child);
        start = y_parent == slot ? y : y_parent;
        /* SLOT's links as they stand now that Y has left its subtree. */
        x = o->nodes[slot];
        o->nodes[y].left = x.left;
        o->nodes[y].right = x.right;
        if (x.left != CETTA_ORDER_NONE)
            o->nodes[x.left].parent = y;
        if (x.right != CETTA_ORDER_NONE)
            o->nodes[x.right].parent = y;
        cetta_order_hang_(o, x.parent, slot, y);
        o->nodes[y].size = x.size;
    }
    o->nodes[slot] = (CettaOrderNode){0};
    o->count--;
    cetta_order_rebalance_up_(o, start);
}

/* Whether a slot stands before (negative), with (zero) or after (positive) a
 * key the caller holds.  False when the two could not be compared. */
typedef bool (*CettaOrderProbe)(void *context, uint32_t slot, int *order);

/* The first slot not before the key; none when every slot is before it.
 * False when a comparison could not be made. */
static inline bool cetta_order_lower_bound(const CettaOrder *o,
                                           CettaOrderProbe probe,
                                           void *context, uint32_t *slot_out) {
    uint32_t found = CETTA_ORDER_NONE;
    uint32_t at = o->root;
    while (at != CETTA_ORDER_NONE) {
        int order = 0;
        if (!probe(context, at, &order))
            return false;
        if (order >= 0) {
            found = at;
            at = o->nodes[at].left;
        } else {
            at = o->nodes[at].right;
        }
    }
    *slot_out = found;
    return true;
}

#endif
