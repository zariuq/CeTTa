#ifndef CETTA_TCALC_BINDER_H
#define CETTA_TCALC_BINDER_H

#include "tcalc_core.h"

/* Binding operations have a distinct head kind in interpreted terms. Older
 * compiled rule images use the equivalent integer tags in their templates. */
typedef enum {
    TC_SYNTAX = 0,
    TC_BINDER_LAMBDA = -1,
    TC_BINDER_INDEX = -2,
    TC_BINDER_NAME = -3,
    TC_BINDER_APPLY = -4,
    TC_BINDER_BUILD_APPLY = -5,
    TC_BINDER_BUILD_FRESH = -6,
    TC_BINDER_TEXT = -7
} TcBinderTag;

typedef struct TcBinder TcBinder;

TcBinder *tc_binder_new(TcTerms *terms);
void tc_binder_free(TcBinder *binder);
void tc_binder_forget_recycled(TcBinder *binder);
TcBinderTag tc_binder_tag(const TcTerms *terms, TcTerm value);
TcTerm tc_binder_term(TcTerms *terms, TcBinderTag tag, const TcTerm *args, uint32_t count);
TcTerm tc_binding_form(TcTerms *terms, TcBinderTag tag, const TcTerm *args, uint32_t count);

/* Capture an opened subject over distinct fresh parameters, outermost first.
 * Zero means the subject or the application spine could not be closed. */
TcTerm tc_binder_capture(TcTerms *terms, const TcTerm *names, uint32_t count, TcTerm subject);
/* Invert scoped applications against a rigid value. False leaves the
 * source allowance intact and asks the caller for general unification. */
bool tc_binder_solve_pattern(TcTerms *terms, TcTerm pattern, TcTerm subject,
                             uint32_t unknowns, TcTerm *values, uint64_t *fuel);
TcTerm tc_binder_shift(TcBinder *binder, TcTerm value, uint32_t amount);
TcTerm tc_binder_substitute(TcBinder *binder, TcTerm body, TcTerm argument);
/* Remove the binder at index; argument is written outside that binder. */
TcTerm tc_binder_substitute_at(TcBinder *binder, TcTerm body, uint32_t index, TcTerm argument);

typedef struct {
    uint32_t index;
    TcTerm value;
} TcBinderImage;

/* Simultaneous substitution on the free indices of body. An index with no
 * image makes the substitution undefined. Images are in the target scope. */
TcDecision tc_binder_substitute_scope(TcBinder *binder, TcTerm body, const TcBinderImage *image,
                                      uint32_t count, TcTerm *result);
TcTerm tc_binder_apply(TcBinder *binder, TcTerm function, const TcTerm *args, uint32_t count);
TcTerm tc_binder_make(TcBinder *binder, TcTerm closed_template, uint64_t first_fresh, uint32_t fresh);

#endif
