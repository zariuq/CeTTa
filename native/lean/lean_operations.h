#ifndef CETTA_LEAN_OPERATIONS_H
#define CETTA_LEAN_OPERATIONS_H

#include "lean_arithmetic.h"

/* What evaluation and comparison use of each other. */
bool lean_expanding(LeanKernel *, LeanTerm, LeanTerm, LeanTerm);
LeanProof lean_conversion(LeanKernel *, LeanTerm, LeanTerm, LeanTerm, LeanTerm *residual);
LeanProof lean_proof_equality(LeanKernel *, LeanTerm, LeanTerm, LeanTerm);
LeanProof lean_computation(LeanKernel *, LeanJustification, LeanTerm, LeanTerm, LeanProof, LeanProof);
bool lean_saturated(const LeanDecl *, uint32_t);

/* Scheduling hints inspect syntax. They cannot establish a judgment. */
bool lean_clash(LeanKernel *, LeanTerm, LeanTerm, LeanTerm *conflict);
bool lean_blocked_case(LeanKernel *, LeanTerm, const LeanDecl *, LeanTerm,
                       const LeanDecl *, LeanTerm);
bool lean_preferred(LeanKernel *, const LeanDecl *, LeanTerm, const LeanDecl *, LeanTerm);

#endif
