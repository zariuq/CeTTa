#ifndef CETTA_DEPENDENT_ARGUMENTS_H
#define CETTA_DEPENDENT_ARGUMENTS_H

#include "atom.h"

/* A projection proposes an argument. Only the caller's ordinary checker
 * can admit the complete application. A logic exposes an initial sequence
 * of injective fields at the same binder depth. Zero hides the entire
 * application. The two sides need not use the same local context. */
typedef struct {
    void *context;
    bool (*visit)(void *context);
    int64_t (*index)(Atom *pattern);
    CettaExprLen (*fields)(void *context, Atom *pattern);
    /* A computed index may expose a rigid head already present in the
     * formal type. Never reduce through a slot or enter another binder. */
    Atom *(*expose)(void *context, Atom *actual);
} CettaDependentProjection;

static inline bool cetta_dependent_same_head(Atom *pattern, Atom *actual) {
    return pattern && pattern->kind == ATOM_EXPR && pattern->expr.len &&
        actual && actual->kind == ATOM_EXPR && actual->expr.len == pattern->expr.len &&
        atom_eq(pattern->expr.elems[0], actual->expr.elems[0]);
}

/* Mark earlier slots that can be read from this field without entering
 * a binder. Domain j has j earlier inputs, in reverse index order. */
static inline bool cetta_dependent_mark(const CettaDependentProjection *p,
        Atom *pattern, unsigned prior, bool *hidden) {
    if (!pattern || !p->visit(p->context)) return false;
    int64_t index = p->index(pattern);
    if (index >= 0) {
        if ((uint64_t)index < prior) hidden[prior - 1 - (unsigned)index] = true;
        return true;
    }
    if (pattern->kind != ATOM_EXPR || !pattern->expr.len) return true;
    CettaExprLen fields = p->fields(p->context, pattern);
    if (fields >= pattern->expr.len) return false;
    for (CettaExprIndex i = 1; i <= fields; ++i)
        if (!cetta_dependent_mark(p, pattern->expr.elems[i], prior, hidden)) return false;
    return true;
}

/* Scan right to left. The result, if present, follows all the operands.
 * A hidden operand never supplies evidence for another omission. The
 * caller supplies a zeroed array and must check the filled call. */
static inline bool cetta_dependent_layout(const CettaDependentProjection *p,
        Atom *const *domains, unsigned count, unsigned written, bool *hidden,
        Atom *result, Atom *expected) {
    if (result && (!cetta_dependent_same_head(result, expected) ||
                   !cetta_dependent_mark(p, result, count, hidden))) return false;
    unsigned visible = 0;
    for (unsigned j = count; j; ) {
        --j;
        if (hidden[j]) continue;
        if (++visible > written || !cetta_dependent_mark(p, domains[j], j, hidden)) return false;
    }
    return visible == written;
}

static inline Atom *cetta_dependent_project(const CettaDependentProjection *p,
        Atom *pattern, Atom *actual, unsigned slot) {
    if (!pattern || !actual || !p->visit(p->context)) return NULL;
    int64_t index = p->index(pattern);
    if (index >= 0) return (uint64_t)index == slot ? actual : NULL;
    if (pattern->kind != ATOM_EXPR || !pattern->expr.len) return NULL;
    CettaExprLen fields = p->fields(p->context, pattern);
    if (!fields || fields >= pattern->expr.len) return NULL;
    if (!cetta_dependent_same_head(pattern, actual)) {
        if (!p->expose) return NULL;
        actual = p->expose(p->context, actual);
        if (!cetta_dependent_same_head(pattern, actual)) return NULL;
    }
    for (CettaExprIndex i = 1; i <= fields; ++i) {
        Atom *value = cetta_dependent_project(p, pattern->expr.elems[i], actual->expr.elems[i], slot);
        if (value) return value;
    }
    return NULL;
}

#endif
