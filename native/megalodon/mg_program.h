#ifndef CETTA_MG_PROGRAM_H
#define CETTA_MG_PROGRAM_H

#include "mg_core.h"
#include "mg_cli.h"

/* One question for each term former and each proof former. */
enum {
    MI_TM = 0, MI_PF = MG_TM_TALL, MI_COUNT = MI_PF + MG_PF_TPLAM
};
/* The operands of a former, the operations on types, and those on theorems.
 * infer and prove ask for the answer of a part. */
enum {
    MI_F=PROOF_OPERATIONS, MI_X, MI_A, MI_B, MI_C, MI_P, MI_Q, MI_R, MI_S, MI_U,
    MI_V, MI_H, MI_N, MI_I,
    MI_INFER, MI_LOOKUP, MI_DECLARED, MI_BUILTIN, MI_PROP, MI_PREFIX, MI_PLAIN,
    MI_DOMAIN, MI_RANGE, MI_SPECIALIZE, MI_ARROW, MI_POLYMORPHIC, MI_UNDER_TERM,
    MI_EXPECT, MI_CHECK_CLOSED,
    MI_PROVE, MI_HYP, MI_CITE, MI_MISSING, MI_HEAD, MI_DOMAIN_OF, MI_ANTECEDENT,
    MI_CONSEQUENT, MI_OPEN_TERM, MI_OPEN_TYPE, MI_DISCHARGE, MI_GENERALIZE,
    MI_GENERALIZE_TYPE, MI_CHECK_TYPE, MI_CHECK_CONVERSION, MI_CLOSED
};
#endif
