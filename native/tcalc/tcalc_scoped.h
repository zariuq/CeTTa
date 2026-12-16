#ifndef CETTA_TCALC_SCOPED_H
#define CETTA_TCALC_SCOPED_H

#include "tcalc_core.h"

typedef enum {
    TC_SCOPED_ADMITTED,
    TC_SCOPED_REFUSED,
    TC_SCOPED_UNDECIDED,
    TC_SCOPED_NO_MEMORY,
    TC_SCOPED_EXHAUSTED
} TcScopedVerdict;

typedef enum { TC_SCOPED_SOLVE, TC_SCOPED_EQUAL, TC_SCOPED_DIFFERENT, TC_SCOPED_NORMALIZE } TcScopedRequest;

/* Rigid matches and direct projections use native scoped substitution.
 * The general solver handles the remaining cases. Inputs contain
 * state unknowns, with rule locals already opened in the caller's frame.
 * An admitted solve gives each old unknown its instance, with new unknowns
 * numbered from `unknowns`. A normalization returns one term in `values`. */
TcScopedVerdict tc_scoped_request(TcTerms *terms, TcScopedRequest request,
                                  TcTerm left, TcTerm right, uint32_t unknowns,
                                  TcTerm *values, uint32_t *total, uint64_t *fuel);

/* A template for the premised-rule reader. Its operator symbols retain the
 * names from the source theory. */
struct tr_ctx;
/* Retain a projection only within one term table and solver context.
 * The caller zero-initializes the table and releases it after the last read. */
typedef struct {
    const TcTerms *terms;
    const struct tr_ctx *context;
    uint32_t *items;
    size_t capacity;
    uint64_t collections;
} TcScopedProjection;
uint32_t tc_scoped_project(TcTerms *terms, struct tr_ctx *context, TcTerm term,
                           TcScopedProjection *projection);
uint32_t tc_scoped_template(TcTerms *terms, struct tr_ctx *context, TcTerm term);
/* An exact proof endpoint retains the shape addressed by its witness. */
uint32_t tc_scoped_operand(TcTerms *terms, struct tr_ctx *context, TcTerm term);
TcTerm tc_scoped_value(TcTerms *terms, struct tr_ctx *context, uint32_t term);
/* Read syntax including local parameters in one context. The caller
 * supplies a zeroed cache, indexed by term number, for this traversal. */
TcTerm tc_scoped_syntax(TcTerms *terms, struct tr_ctx *context, uint32_t term, TcTerm *cache, size_t count);

/* Read a closed term from a fresh context containing only its subterms,
 * entered in child-before-parent order. No stack space depends on depth. */
TcTerm tc_scoped_table_value(TcTerms *terms, struct tr_ctx *context, uint32_t root);

/* Propose a function by abstracting a closed argument, which may be
 * a compound term. Fresh lexical names use tc_binder_capture. */
TcTerm tc_scoped_abstract(TcTerms *terms, TcTerm name, TcTerm body);

#endif
