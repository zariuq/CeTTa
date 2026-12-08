#ifndef CETTA_PREPARED_PURE_RULEC_H
#define CETTA_PREPARED_PURE_RULEC_H

#include "prepared_pure_native.h"

#define CETTA_PREPARED_RULEC_ABI 2u
#define CETTA_PREPARED_RULEC_BIAS (INT64_C(1) << 28)

/* A process-owner-installed worker for one exact paper program. All inputs
 * and intermediate results must fit the worker's signed immediate domain.
 * A declined operation has no effects and leaves the normal plan in charge. */
typedef struct {
    uint32_t abi;
    uint32_t arity;
    uint32_t code_count; /* diagnostic metadata, outside the paper identity */
    uint32_t head_count;
    const char *paper;
    size_t paper_size;
    bool (*run)(const int64_t *arguments, int64_t *result);
} CettaPreparedRulecWorker;

/* Emit/load only when explicitly configured. VIEW already passed the
 * evaluator's preparation and native-fragment checks. */
const CettaPreparedRulecWorker *cetta_prepared_rulec_prepare(const PpnView *view);
/* A cheap negative test before preparing the full view of a cold call. */
bool cetta_prepared_rulec_candidate(size_t arity);

#endif
