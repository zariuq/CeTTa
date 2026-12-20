#ifndef CETTA_CALL_OUTCOME_H
#define CETTA_CALL_OUTCOME_H

#include "atom.h"
#include "call_outcome_record.h"

/* Check the tag and top-level payload shape under the caller's borrowed
 * storage lifetime. This does not establish pointer ownership or inspect
 * future frontier elements; the cursor validates each element when reached. */
static inline bool cetta_call_outcome_shape_valid(CettaCallOutcome outcome) {
    switch (outcome.kind) {
    case CETTA_CALL_FAILURE:
    case CETTA_CALL_INTERRUPTED:
        return true;
    case CETTA_CALL_RAISED:
        return outcome.term != NULL;
    case CETTA_CALL_SUSPENDED:
        return outcome.term != NULL && outcome.result_form != CETTA_CALL_RESULT_PRESERVED_VALUE;
    case CETTA_CALL_VALUE:
        if (!outcome.term)
            return false;
        if (cetta_call_result_is_frontier(outcome.result_form))
            return outcome.term->kind == ATOM_EXPR &&
                (!outcome.term->expr.len || outcome.term->expr.elems != NULL);
        return outcome.result_form == CETTA_CALL_RESULT_EXPRESSION ||
               outcome.result_form == CETTA_CALL_RESULT_COMPLETED_VALUE ||
               outcome.result_form == CETTA_CALL_RESULT_PRESERVED_VALUE;
    }
    return false;
}

#endif /* CETTA_CALL_OUTCOME_H */
