#ifndef CETTA_LEAN_OPERATIONS_H
#define CETTA_LEAN_OPERATIONS_H

#include "lean_arithmetic.h"

/* Keep the head of each endpoint until it moves. The declaration
 * prefix is fixed throughout a comparison. Only term identifiers
 * refer into the movable syntax table. */
typedef struct {
    LeanTerm term, head;
    uint32_t arity;
    LeanTag op;
    const LeanDecl *decl;
} LeanEndpoint;

LeanProof lean_step_endpoint(LeanKernel *, LeanTerm context, const LeanEndpoint *, bool unfold);

/* Preserve the ordinary order and proof boundaries for diagnostics,
 * equation checking and recursive eta comparisons. */
static inline bool lean_compact_search(const LeanKernel *k) {
    return k->graph.support_only && !k->checking_equations && !k->expanding &&
           !k->trace && k->graph.history && k->graph.history->active;
}

/* What evaluation and comparison use of each other. */
bool lean_expanding(LeanKernel *, LeanTerm, LeanTerm, LeanTerm);
LeanProof lean_conversion(LeanKernel *, LeanTerm, LeanTerm, LeanTerm, LeanTerm *residual);
LeanProof lean_proof_equality(LeanKernel *, LeanTerm, LeanTerm, LeanTerm);
LeanProof lean_computation(LeanKernel *, LeanJustification, LeanTerm, LeanTerm, LeanProof, LeanProof);
bool lean_saturated(const LeanDecl *, uint32_t);

/* Scheduling hints inspect syntax. They cannot establish a judgment. */
bool lean_blocked_case(LeanKernel *, LeanTerm, const LeanDecl *, LeanTerm,
                       const LeanDecl *, LeanTerm);
bool lean_preferred(LeanKernel *, const LeanDecl *, LeanTerm, const LeanDecl *, LeanTerm);

#endif
