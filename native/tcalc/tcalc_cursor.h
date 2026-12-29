#ifndef CETTA_TCALC_CURSOR_H
#define CETTA_TCALC_CURSOR_H

#include "tcalc_records.h"
#include <string.h>

/* A reader may build another term while inspecting a child. Keep an
 * offset into the pool so moving either backing array is harmless.
 * Collection compacts the pool. Reopen cursors on the retained roots. */
typedef struct {
    const TcTerms *pool;
    uint32_t start, count;
    TcTerm inline_items[3];
} TcChildren;

static inline __attribute__((always_inline)) const TcTerms *tc_owner(const TcTerms *t, TcTerm id) {
    return __builtin_expect(id < t->base_nodes, 0) ? (const TcTerms *)t->base : t;
}

/* Zero-call inline node lookup: for standalone tables (base_nodes == 0) this
 * folds to a single predicted-taken branch + direct t->node[id], and for
 * concurrent overlays it resolves base/overlay nodes inline with zero calls. */
static inline __attribute__((always_inline)) const TcNode *tc_node_fast(const TcTerms *t, TcTerm id) {
    if (__builtin_expect(t->base_nodes == 0, 1)) return t->node + id;
    if (id < t->base_nodes) return t->base_node + id;
    return t->node + (id - t->base_nodes);
}

static inline __attribute__((always_inline)) uint8_t tc_node_param_mask_fast(const TcTerms *t, TcTerm id) {
    if (__builtin_expect(t->base_nodes == 0, 1))
        return id && id < t->nodes ? (t->node[id].binding & TC_NODE_PARAM_MASK) : TC_NODE_PARAM_OTHER;
    return id && id < t->base_nodes + t->nodes ? (tc_node_fast(t, id)->binding & TC_NODE_PARAM_MASK) : TC_NODE_PARAM_OTHER;
}

static inline __attribute__((always_inline)) TcChildren tc_children(const TcTerms *pool, TcTerm term) {
    if (__builtin_expect(pool->base_nodes == 0, 1)) {
        if (__builtin_expect(!term || term >= pool->nodes, 0))
            return (TcChildren){pool, 0, 0, {0, 0, 0}};
        const TcNode *node = pool->node + term;
        if (node->kind != TC_EXPRESSION)
            return (TcChildren){pool, 0, 0, {0, 0, 0}};
        if (node->head & TC_INLINE_FLAG)
            return (TcChildren){pool, UINT32_MAX, node->length,
                {tc_expression_label(node->value), node->start & ~TC_INLINE_HEAD_SYM, node->head & ~TC_INLINE_FLAG}};
        return (TcChildren){pool, node->start, node->length, {0, 0, 0}};
    }
    if (!term || term >= pool->base_nodes + pool->nodes)
        return (TcChildren){pool, 0, 0, {0, 0, 0}};
    const TcTerms *owner;
    const TcNode *node;
    if (term < pool->base_nodes) {
        owner = (const TcTerms *)pool->base;
        node = pool->base_node + term;
    } else {
        owner = pool;
        node = pool->node + (term - pool->base_nodes);
    }
    if (node->kind != TC_EXPRESSION)
        return (TcChildren){pool, 0, 0, {0, 0, 0}};
    if (node->head & TC_INLINE_FLAG)
        return (TcChildren){owner, UINT32_MAX, node->length,
            {tc_expression_label(node->value), node->start & ~TC_INLINE_HEAD_SYM, node->head & ~TC_INLINE_FLAG}};
    return (TcChildren){owner, node->start, node->length, {0, 0, 0}};
}

/* An expression keeps its first item beside the weak parent. A
 * scalar, an empty vector and a released identifier have no label. */
static inline __attribute__((always_inline)) TcTerm tc_first_item(const TcTerms *pool, TcTerm term) {
    if (__builtin_expect(pool->base_nodes == 0, 1)) {
        if (__builtin_expect(term >= pool->nodes, 0)) return 0;
        const TcNode *node = pool->node + term;
        if (__builtin_expect(node->kind != TC_EXPRESSION, 0)) return 0;
        return tc_expression_label(node->value);
    }
    if (__builtin_expect(term >= pool->base_nodes + pool->nodes, 0)) return 0;
    const TcNode *node = term < pool->base_nodes
        ? pool->base_node + term
        : pool->node + (term - pool->base_nodes);
    if (__builtin_expect(node->kind != TC_EXPRESSION, 0)) return 0;
    return tc_expression_label(node->value);
}

/* The spelling belongs to the owner of the handle, which may be
 * a frozen prefix. A symbol with an embedded zero is never a shorter
 * keyword and an identically spelled string is a different atom. */
static inline bool tc_symbol_is(const TcTerms *pool, TcTerm term, const char *name) {
    if (!term || term >= tc_total_nodes(pool)) return false;
    const TcNode *n = tc_node_fast(pool, term);
    if (n->kind != TC_SYMBOL || n->length != strlen(name)) return false;
    return !n->length || !memcmp(tc_owner(pool, term)->byte + n->start, name, n->length);
}

static inline uint32_t tc_arity(const TcTerms *pool, TcTerm term) {
    if (!term || term >= tc_total_nodes(pool)) return 0;
    const TcNode *n = tc_node_fast(pool, term);
    return n->kind == TC_EXPRESSION ? n->length : 0;
}

/* Single observations can use the current array offsets directly.
 * A caller retaining a view over insertions uses tc_children. */
static inline __attribute__((always_inline)) TcTerm tc_item_at(const TcTerms *pool, TcTerm term, uint32_t i) {
    if (__builtin_expect(pool->base_nodes == 0, 1)) {
        if (__builtin_expect(term >= pool->nodes, 0)) return 0;
        const TcNode *node = pool->node + term;
        if (__builtin_expect(node->kind != TC_EXPRESSION || i >= node->length, 0)) return 0;
        if (node->head & TC_INLINE_FLAG) return tc_node_item_inline(node, i);
        return tc_read_item(pool, (size_t)node->start + i);
    }
    if (__builtin_expect(term >= pool->base_nodes + pool->nodes, 0)) return 0;
    const TcTerms *owner;
    const TcNode *node;
    if (term < pool->base_nodes) {
        owner = (const TcTerms *)pool->base;
        node = pool->base_node + term;
    } else {
        owner = pool;
        node = pool->node + (term - pool->base_nodes);
    }
    if (__builtin_expect(node->kind != TC_EXPRESSION || i >= node->length, 0)) return 0;
    if (node->head & TC_INLINE_FLAG) return tc_node_item_inline(node, i);
    return tc_read_item(owner, (size_t)node->start + i);
}

/* Inspect the label and the first two operands once, preserving the
 * complete width. Missing operands are zero. The result contains only
 * term numbers and survives relocation of either backing array. As
 * with tc_item_at, a packed number can demand its half. */
typedef struct { TcTerm label, first, second; uint32_t width; } TcLeadingItems;

static inline __attribute__((always_inline)) TcLeadingItems tc_read_prefix(
        const TcTerms *pool, TcTerm term, uint32_t required) {
    if (__builtin_expect(!term || term >= tc_total_nodes(pool), 0)) return (TcLeadingItems){0};
    const TcNode *n = tc_node_fast(pool, term);
    if (n->kind != TC_EXPRESSION || (required ? n->length != required : !n->length))
        return (TcLeadingItems){0};
    uint32_t width = n->length;
    TcTerm label = tc_expression_label(n->value);
    if (n->head & TC_INLINE_FLAG) {
        /* Inline records store zero in every unoccupied field. */
        return (TcLeadingItems){label, n->start & ~TC_INLINE_HEAD_SYM, n->head & ~TC_INLINE_FLAG, width};
    }
    const TcTerms *owner = tc_owner(pool, term);
    size_t start = n->start;
    TcTerm x = width >= 2 ? tc_read_item(owner, start + 1) : 0;
    TcTerm y = width >= 3 ? tc_read_item(owner, start + 2) : 0;
    return (TcLeadingItems){label, x, y, width};
}

static inline TcLeadingItems tc_leading_items(const TcTerms *pool, TcTerm term) {
    return tc_read_prefix(pool, term, 0);
}

/* Check the width before looking into the item array. In particular
 * a packed number of width two never has to materialize its half. */
static inline TcLeadingItems tc_binary_items(const TcTerms *pool, TcTerm term) {
    return tc_read_prefix(pool, term, 3);
}

static inline __attribute__((always_inline)) int64_t tc_scalar_at(const TcTerms *pool, TcTerm term) {
    if (__builtin_expect(pool->base_nodes == 0, 1)) {
        if (__builtin_expect(term >= pool->nodes, 0)) return 0;
        const TcNode *node = pool->node + term;
        return node->kind == TC_EXPRESSION ? 0 : node->value;
    }
    if (__builtin_expect(term >= pool->base_nodes + pool->nodes, 0)) return 0;
    const TcNode *node = term < pool->base_nodes
        ? pool->base_node + term
        : pool->node + (term - pool->base_nodes);
    return node->kind == TC_EXPRESSION ? 0 : node->value;
}

static inline TcTerm tc_child(TcChildren children, uint32_t index) {
    if (index >= children.count) return 0;
    if (children.start == UINT32_MAX) return index < 3u ? children.inline_items[index] : 0;
    return tc_read_item(children.pool, (size_t)children.start + index);
}

static inline __attribute__((always_inline)) TcKind tc_kind_fast(const TcTerms *t, TcTerm id) {
    return (TcKind)tc_node_fast(t, id)->kind;
}

static inline __attribute__((always_inline)) uint32_t tc_length_fast(const TcTerms *t, TcTerm id) {
    const TcNode *n = tc_node_fast(t, id);
    return n->kind == TC_EXPRESSION ? n->length : 0;
}

static inline __attribute__((always_inline)) TcTerm tc_item_fast(const TcTerms *t, TcTerm id, uint32_t i) {
    if (__builtin_expect(t->base_nodes == 0, 1)) {
        const TcNode *n = t->node + id;
        if (n->head & TC_INLINE_FLAG) return tc_node_item_inline(n, i);
        return tc_read_item(t, (size_t)n->start + i);
    }
    const TcTerms *owner = tc_owner(t, id);
    const TcNode *n = id < t->base_nodes ? t->base_node + id : t->node + (id - t->base_nodes);
    if (n->head & TC_INLINE_FLAG) return tc_node_item_inline(n, i);
    return tc_read_item(owner, (size_t)n->start + i);
}

static inline __attribute__((always_inline)) int64_t tc_value_fast(const TcTerms *t, TcTerm id) {
    const TcNode *n = tc_node_fast(t, id);
    return n->kind == TC_EXPRESSION ? 0 : n->value;
}

static inline __attribute__((always_inline)) bool tc_ground_fast(const TcTerms *t, TcTerm id) {
    return id && id < tc_total_nodes(t) && tc_node_fast(t, id)->ground != 0;
}

static inline __attribute__((always_inline)) bool tc_has_binding_fast(const TcTerms *t, TcTerm id) {
    return id && id < tc_total_nodes(t) && (tc_node_fast(t, id)->binding & TC_NODE_BINDING) != 0;
}

#ifndef TC_DEFINE_ACCESSORS
#define tc_kind(t, id) tc_kind_fast((t), (id))
#define tc_length(t, id) tc_length_fast((t), (id))
#define tc_item(t, id, i) tc_item_fast((t), (id), (i))
#define tc_value(t, id) tc_value_fast((t), (id))
#define tc_ground(t, id) tc_ground_fast((t), (id))
#define tc_has_binding(t, id) tc_has_binding_fast((t), (id))
#endif

#endif
