#ifndef CETTA_ORDERED_PARTITION_H
#define CETTA_ORDERED_PARTITION_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* A partition of an ordered inventory. Each item starts as its own
 * parent. Joining classes keeps the least position as representative,
 * independent of the order and direction of the equations. The caller
 * owns the inventory and the uint32_t parent field of each record. */
typedef struct {
    void *records;
    size_t stride, offset;
    /* A reversible observer saves the old parent before each write,
     * including path shortening. The other observers need no trail. */
    void (*save)(void *, uint32_t, uint32_t);
    void *context;
} CettaOrderedPartition;

static inline uint32_t *cetta_class_parent(CettaOrderedPartition p, uint32_t i) {
    return (uint32_t *)((unsigned char *)p.records + i * p.stride + p.offset);
}

static inline uint32_t cetta_class_first(CettaOrderedPartition p, uint32_t i) {
    for (;;) {
        uint32_t *link = cetta_class_parent(p, i);
        if (*link == i)
            return i;
        /* Path halving preserves the least member. */
        uint32_t next = *cetta_class_parent(p, *link);
        if (*link == next)
            return next;
        if (p.save)
            p.save(p.context, i, *link);
        *link = next;
        i = next;
    }
}

static inline bool cetta_classes_join(CettaOrderedPartition p, uint32_t a, uint32_t b) {
    a = cetta_class_first(p, a);
    b = cetta_class_first(p, b);
    if (a == b)
        return false;
    uint32_t child = a < b ? b : a;
    if (p.save)
        p.save(p.context, child, child);
    *cetta_class_parent(p, child) = a < b ? a : b;
    return true;
}

#endif
