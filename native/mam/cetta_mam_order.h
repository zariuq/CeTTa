#ifndef CETTA_MAM_ORDER_H
#define CETTA_MAM_ORDER_H

#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

/* Check a traversal of a dense set of occurrence numbers. The values at
 * different positions may be equal. Each position must be taken exactly
 * once. A failed take invalidates the whole traversal, even if a caller
 * goes on to visit all remaining positions. Finish releases the private
 * storage and returns whether the traversal was a permutation. */
typedef struct {
    uint64_t count, remaining, first;
    uint64_t *more;
    bool valid;
} CettaMamOrder;

static inline bool cetta_mam_order_begin(CettaMamOrder *order, uint64_t count) {
    *order = (CettaMamOrder){.count = count, .remaining = count};
    if (count > 64u) {
        uint64_t words = (count - 1u) / 64u;
        if (words > SIZE_MAX / sizeof(*order->more)) return false;
        order->more = calloc((size_t)words, sizeof(*order->more));
        if (!order->more) return false;
    }
    order->valid = true;
    return true;
}

static inline bool cetta_mam_order_take(CettaMamOrder *order, uint64_t index) {
    if (!order->valid || index >= order->count) {
        order->valid = false;
        return false;
    }
    uint64_t word = index / 64u;
    uint64_t *bits = word ? &order->more[word - 1u] : &order->first;
    uint64_t mask = UINT64_C(1) << (index % 64u);
    if (*bits & mask) {
        order->valid = false;
        return false;
    }
    *bits |= mask;
    --order->remaining;
    return true;
}

static inline bool cetta_mam_order_finish(CettaMamOrder *order) {
    bool complete = order->valid && !order->remaining;
    free(order->more);
    *order = (CettaMamOrder){0};
    return complete;
}

#endif
