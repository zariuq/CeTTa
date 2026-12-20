#ifndef TCALC_NATIVE_PREDICATE_QUERY_H
#define TCALC_NATIVE_PREDICATE_QUERY_H
#include "native_query.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef enum {
    NM_PREDICATE_QUERY_YIELD, NM_PREDICATE_QUERY_DONE, NM_PREDICATE_QUERY_EXHAUSTED,
    NM_PREDICATE_QUERY_RESOURCE, NM_PREDICATE_QUERY_INTERRUPTED, NM_PREDICATE_QUERY_INVALIDATED,
    NM_PREDICATE_QUERY_DEFER, NM_PREDICATE_QUERY_FAULT
} NmPredicateQueryStatus;
typedef enum { NM_REGION_ABSENT, NM_REGION_COUNT, NM_REGION_STABLE } NmRegionCheck;
typedef enum { NM_REGION_UNAVAILABLE=0, NM_REGION_ENABLED, NM_REGION_NOT_ENTAILED } NmRegionDecision;
typedef struct NmPredicateQuery NmPredicateQuery;
typedef struct {
    const uint64_t *certain,*possible;
    size_t certain_count,possible_count;
} NmPredicateQueryObservation;
typedef struct {
    NmPredicateQueryStatus status;
    bool validated,view_valid;
    size_t certain_count,possible_count;
    uint64_t fuel_used;
    NmQueryStats validation,scan;
    bool last_validation,has_occurrence,has_core;
    uint64_t last_occurrence;
    NmConstraintTruth truth;
    NmUnifyResult core;
} NmPredicateQueryReceipt;
typedef struct { bool validation;NmQueryEvent query; } NmPredicateQueryEvent;
typedef void (*NmPredicateQueryTrace)(void *context,const NmPredicateQueryEvent *event);

/* A finite, pinned region under one fixed first-order context. Every
 * occurrence's equation with the pattern is probed independently. Certain
 * occurrences already agree in that context; possible occurrences admit an
 * extension. Occurrence multiplicity is retained. Values, program and pin
 * remain borrowed. The occurrence vector is copied; success returns YIELD
 * and *out. */
NmPredicateQueryStatus nm_predicate_query_open(const NmUnifyProgram *program,NmExecution execution,
                                               NmQueryView view,NmHostValue pattern,
                                               const NmQueryOccurrence *occurrences,
                                               size_t count,NmQueryLimits limits,uint64_t fuel_budget,
                                               uint64_t fuel_used,NmPredicateQuery **out,
                                               char *error,size_t error_size);
/* A quantum bounds query advances. The pattern and initial substitution are
 * validated first, even for an empty region. All validation and scanning fuel
 * is retained in the receipt; an outer admission charges its own activation. */
NmPredicateQueryStatus nm_predicate_query_next(NmPredicateQuery *query,uint64_t quantum,
                                               char *error,size_t error_size);
NmPredicateQueryReceipt nm_predicate_query_receipt(const NmPredicateQuery *query);
/* Borrowed complete observation, only while its source view is still valid. */
const NmPredicateQueryObservation *nm_predicate_query_observation(const NmPredicateQuery *query);
/* ENABLED requires a complete valid scan: no possible occurrence for absence;
 * certain == possible == target for count; certain == possible for a stable
 * region. NOT_ENTAILED does not assert the negation of the underlying claim.
 * Operational failures and unfinished scans always return UNAVAILABLE. */
NmRegionDecision nm_predicate_query_check(const NmPredicateQuery *query,NmRegionCheck check,
                                          uint64_t target);
/* Observation only; the wrapped query event is borrowed for the callback.
 * Do not reenter the predicate query or release its source owners. */
void nm_predicate_query_set_trace(NmPredicateQuery *query,NmPredicateQueryTrace trace,void *context);
void nm_predicate_query_free(NmPredicateQuery *query);

#ifdef __cplusplus
}
#endif
#endif
