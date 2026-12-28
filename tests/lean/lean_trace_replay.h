#ifndef CETTA_LEAN_TRACE_REPLAY_H
#define CETTA_LEAN_TRACE_REPLAY_H

#include "lean_kernel.h"

/* Reconstruct a derivation on the receiving term table and validate its
 * entire proof graph. A zero result carries no authority. */
LeanProof lean_trace_type(LeanKernel *, LeanTerm, const uint8_t *, size_t, LeanTerm *, uint64_t *);
LeanProof lean_trace_check(LeanKernel *, LeanTerm, LeanTerm, const uint8_t *, size_t, uint64_t *);
#endif
