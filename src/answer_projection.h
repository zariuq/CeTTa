#ifndef CETTA_ANSWER_PROJECTION_H
#define CETTA_ANSWER_PROJECTION_H

#include "atom.h"

/* A passive observation selects fields, possibly repeating or omitting
 * them. A constant still yields one answer per successful derivation.
 * The caller resolves the outer constructor and decides which names
 * and slots are plain data in its own scope. */
static inline bool cetta_answer_projection(Atom *answer, void *scope,
        bool (*plain)(void *, Atom *)) {
    bool record = answer->kind == ATOM_EXPR;
    if (record && (answer->expr.len < 2u || atom_is_list_form(answer))) return false;
    CettaExprLen end = record ? answer->expr.len : 1u;
    for (CettaExprIndex i = record ? 1u : 0u; i < end; ++i) {
        Atom *field = record ? answer->expr.elems[i] : answer;
        if (field->kind == ATOM_VAR || field->kind == ATOM_SYMBOL) {
            if (!plain(scope, field)) return false;
        } else if (field->kind != ATOM_GROUNDED ||
                   (field->ground.gkind != GV_INT && field->ground.gkind != GV_BOOL))
            return false;
    }
    return true;
}

#endif
