#ifndef CETTA_TCALC_STABLE_FORM_H
#define CETTA_TCALC_STABLE_FORM_H

#include "tcalc_binder.h"
#include "../../src/atom.h"

/* Stable term constructors shared by native spaces and the evaluator.
 * Match instructions and fresh-name requests have no stored tag. */
static inline CettaInternalTag tcalc_stable_form(int64_t operation) {
    switch (operation) {
    case TC_BINDER_LAMBDA: return CETTA_INTERNAL_TAG_TCALC_LAMBDA;
    case TC_BINDER_INDEX: return CETTA_INTERNAL_TAG_TCALC_BOUND;
    case TC_BINDER_NAME: return CETTA_INTERNAL_TAG_TCALC_NAME;
    case TC_BINDER_APPLY: return CETTA_INTERNAL_TAG_TCALC_APPLY;
    case TC_BINDER_QUOTE: return CETTA_INTERNAL_TAG_TCALC_QUOTE;
    case TC_BINDER_DROP: return CETTA_INTERNAL_TAG_TCALC_ACTIVATE;
    default: return (CettaInternalTag)0;
    }
}

#endif
