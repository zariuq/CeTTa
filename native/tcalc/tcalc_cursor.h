#ifndef CETTA_TCALC_CURSOR_H
#define CETTA_TCALC_CURSOR_H

#include "tcalc_records.h"

/* A reader may build another term while inspecting a child. Keep an
 * offset into the pool so moving either backing array is harmless.
 * Collection compacts the pool. Reopen cursors on the retained roots. */
typedef struct {
    const TcTerms *pool;
    uint32_t start, count;
} TcChildren;

static inline TcChildren tc_children(const TcTerms *pool, TcTerm term) {
    if (!term || term >= pool->nodes || pool->node[term].kind != TC_EXPRESSION)
        return (TcChildren){pool, 0, 0};
    const TcNode *node = pool->node + term;
    return (TcChildren){pool, node->start, node->length};
}

static inline TcTerm tc_child(TcChildren children, uint32_t index) {
    return index < children.count ? children.pool->item[children.start + index] : 0;
}

#endif
