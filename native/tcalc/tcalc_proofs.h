#ifndef CETTA_TCALC_PROOFS_H
#define CETTA_TCALC_PROOFS_H

#include "tcalc_calls.h"
#include "tcalc_contexts.h"

/* A slice borrows the operands and local contexts from its report.
 * Parent citations are one-based indices in the slice itself. */
typedef struct {
    tc_call_evidence *nodes;
    size_t *parents;
    size_t count;
    size_t height; /* actual tree height for a ranked selection */
    /* Of a derivation whose steps have names of their own: by node, its
     * context and the names under which it cites its parents. The arrays are
     * the slice's, their elements and the table the report's. Without such
     * names the table is NULL. */
    TcDerivationScopes scopes;
} TcProofSlice;

void tc_proof_slice_free(TcProofSlice *);

/* Regard the table of proved sequents as a grammar of finite proofs.
 * Height one consists of leaves. A caller can use the same subgoal
 * twice and choose different productions at the two occurrences. */
typedef struct TcProofFamily TcProofFamily;

TcProofFamily *tc_proofs_open(const tc_call_report *, tr_term target, size_t height, uint64_t *work);
/* Reuse the earlier counts while exploring deeper finite trees. */
bool tc_proofs_extend(TcProofFamily *, size_t height, uint64_t *work);
void tc_proofs_close(TcProofFamily *);
bool tc_proofs_complete(const TcProofFamily *);
size_t tc_proofs_count(const TcProofFamily *, size_t producer);

/* Select one finite proof of this producer's conclusion, numbered
 * from zero. The caller must replay the slice against its declarations. */
bool tc_proofs_select(const TcProofFamily *, size_t producer, size_t index, uint64_t *work,
                      TcProofSlice *);

#endif
