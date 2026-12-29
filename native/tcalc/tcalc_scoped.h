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

typedef enum { TC_SCOPED_SOLVE, TC_SCOPED_EQUAL, TC_SCOPED_DIFFERENT, TC_SCOPED_NORMALIZE, TC_SCOPED_MAKE } TcScopedRequest;

/* Explicit comparison and kernel requests always use the selected backend. */
bool tc_native_pattern_enabled(void);

/* Rigid matches and direct projections use native scoped substitution.
 * The general solver handles the remaining cases. Inputs contain
 * state unknowns, with rule locals already opened in the caller's frame.
 * An admitted solve gives each old unknown its instance, with new unknowns
 * numbered from `unknowns`. A normalization returns one term in `values`, and is
 * refused where an index of that term has no binder. To make a term is to
 * normalize it, refused only where such an index is left at every value of the
 * unknowns. */
TcScopedVerdict tc_scoped_request(TcTerms *terms, TcScopedRequest request,
                                  TcTerm left, TcTerm right, uint32_t unknowns,
                                  TcTerm *values, uint32_t *total, uint64_t *fuel);

/* The term with the value of each unknown that has one, 0 when memory ran out.
 * A value stands for a term outside every binder above the unknown. Behind a
 * text marker it is copied as it stands. */
TcTerm tc_scoped_instance(TcTerms *terms, TcTerm term, const TcTerm *values, uint32_t unknowns);
/* Raise each local of a rule under the surrounding binders. An existing
 * binder in the rule moves the new arguments outward by its own depth. */
TcTerm tc_scoped_raise(TcTerms *terms, TcTerm term, uint32_t count);
/* Split a linear pattern for a quoted continuation from the call.
 * The caller must still check that the slot has no other occurrence. */
typedef struct { TcTerm slot, closure, pattern, subject; } TcScopeCapture;
TcScopeCapture tc_scoped_continuation(TcTerms *terms, TcTerm pattern, TcTerm subject);
/* The term with the text of each value copied where it is written. An unknown of the value is text
 * itself then, but for one below `closed`, which stands for a closed term. 0 where no term says
 * that, as below a binder of the value, and when memory ran out. */
TcTerm tc_scoped_text(TcTerms *terms, TcTerm term, uint32_t closed);
/* Whether the value, or an instance of it, may be x. f x with no x in f, below more
 * binders perhaps. Then f is another value that agrees with it wherever it is
 * applied. An unknown of the value may drop x, or become it. */
bool tc_scoped_shorter_form(TcTerms *terms, TcTerm value);

#endif
