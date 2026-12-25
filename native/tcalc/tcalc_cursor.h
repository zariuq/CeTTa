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

/* An expression keeps its first item beside the weak parent. A
 * scalar, an empty vector and a released identifier have no label. */
static inline TcTerm tc_first_item(const TcTerms *pool, TcTerm term) {
    if (__builtin_expect(term >= pool->nodes, 0)) return 0;
    const TcNode *node = pool->node + term;
    if (__builtin_expect(node->kind != TC_EXPRESSION, 0)) return 0;
    return tc_expression_label(node->value);
}

/* Single observations can use the current array offsets directly.
 * A caller retaining a view over insertions uses tc_children. */
static inline TcTerm tc_item_at(const TcTerms *pool, TcTerm term, uint32_t i) {
    if (term >= pool->nodes) return 0;
    const TcNode *node = pool->node + term;
    if (node->kind != TC_EXPRESSION || i >= node->length) return 0;
    return tc_read_item(pool, (size_t)node->start + i);
}

static inline int64_t tc_scalar_at(const TcTerms *pool, TcTerm term) {
    if (term >= pool->nodes) return 0;
    const TcNode *node = pool->node + term;
    return node->kind == TC_EXPRESSION ? 0 : node->value;
}

static inline TcTerm tc_child(TcChildren children, uint32_t index) {
    return index < children.count ? tc_read_item(children.pool, (size_t)children.start + index) : 0;
}

#endif
