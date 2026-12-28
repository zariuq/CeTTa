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
} CettaDependentProjection;

static inline Atom *cetta_dependent_project(const CettaDependentProjection *p,
        Atom *pattern, Atom *actual, unsigned slot) {
    if (!pattern || !actual || !p->visit(p->context)) return NULL;
    int64_t index = p->index(pattern);
    if (index >= 0) return (uint64_t)index == slot ? actual : NULL;
    if (pattern->kind != ATOM_EXPR || !pattern->expr.len || actual->kind != ATOM_EXPR ||
        actual->expr.len != pattern->expr.len ||
        !atom_eq(pattern->expr.elems[0], actual->expr.elems[0])) return NULL;
    CettaExprLen fields = p->fields(p->context, pattern);
    if (fields >= pattern->expr.len) return NULL;
    for (CettaExprIndex i = 1; i <= fields; ++i) {
        Atom *value = cetta_dependent_project(p, pattern->expr.elems[i], actual->expr.elems[i], slot);
        if (value) return value;
    }
    return NULL;
}

#endif
