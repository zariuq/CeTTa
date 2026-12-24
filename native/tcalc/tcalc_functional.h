#ifndef CETTA_TCALC_FUNCTIONAL_H
#define CETTA_TCALC_FUNCTIONAL_H

#include "tcalc_context.h"

/* Closed root calls in a fixed presentation. The fast proposal follows
 * uniquely determined ordered premises. Native scope opening, overlapping
 * patterns and general search belong to the existing proof cursor. Every
 * successful answer is replayed by tc_check_proof_claim. */
typedef struct TcFunctional TcFunctional;

typedef enum {
    TC_CALL_CHECKED,
    TC_CALL_UNRESOLVED,
    TC_CALL_AMBIGUOUS,
    TC_CALL_UNFINISHED,
    TC_CALL_FAILED
} TcCallStatus;

typedef struct {
    TcCallStatus status;
    TcTerm value, claim;
    size_t calls, hits;
    bool searched;
} TcCheckedCall;

/* Prepare once per immutable program. The caller retains its arena.
 * By default every call starts with an empty proposal table. */
TcFunctional *tc_functional_prepare(TcTerms *terms, const TcProgram *program);
/* Reuse proposals across sequential calls within one relation snapshot.
 * All complete claims, including repeated ones, still undergo replay. */
void tc_functional_share(TcFunctional *plan);
void tc_functional_free(TcFunctional *plan);
TcCheckedCall tc_functional_call(const TcFunctional *plan, const TcInterpretation *how,
                                 const TcTerm *relations, size_t count,
                                 TcTerm sort, TcTerm input, uint64_t *remaining);

#endif
