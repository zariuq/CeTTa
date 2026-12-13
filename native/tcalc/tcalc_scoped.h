#ifndef CETTA_TCALC_SCOPED_H
#define CETTA_TCALC_SCOPED_H

#include "tcalc_core.h"

typedef enum {
    TC_SCOPED_ADMITTED,
    TC_SCOPED_REFUSED,
    TC_SCOPED_UNDECIDED,
    TC_SCOPED_NO_MEMORY
} TcScopedVerdict;

typedef enum { TC_SCOPED_SOLVE, TC_SCOPED_EQUAL, TC_SCOPED_DIFFERENT, TC_SCOPED_NORMALIZE } TcScopedRequest;

/* A scoped equation uses the canonical tcalc solver. Its inputs contain
 * state unknowns, with rule locals already opened in the caller's frame.
 * An admitted solve gives each old unknown its instance, with new unknowns
 * numbered from `unknowns`. A normalization returns one term in `values`. */
TcScopedVerdict tc_scoped_request(TcTerms *terms, TcScopedRequest request,
                                  TcTerm left, TcTerm right, uint32_t unknowns,
                                  TcTerm *values, uint32_t *total, uint64_t *fuel);

/* A template for the premised-rule reader. Its operator symbols retain the
 * names from the source theory. */
struct tr_ctx;
uint32_t tc_scoped_template(TcTerms *terms, struct tr_ctx *context, TcTerm term);
TcTerm tc_scoped_value(TcTerms *terms, struct tr_ctx *context, uint32_t term);

/* Read a closed term from a fresh context containing only its subterms,
 * entered in child-before-parent order. No stack space depends on depth. */
TcTerm tc_scoped_table_value(TcTerms *terms, struct tr_ctx *context, uint32_t root);

/* Inverse of opening a binder at a fresh name. The result is one
 * abstraction over that name, with inner binders left in scope. */
TcTerm tc_scoped_abstract(TcTerms *terms, TcTerm name, TcTerm body);

#endif
