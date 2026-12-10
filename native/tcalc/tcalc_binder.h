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

TcTerm tc_binder_substitute(TcBinder *binder, TcTerm body, TcTerm argument);
TcTerm tc_binder_apply(TcBinder *binder, TcTerm function, const TcTerm *args, uint32_t count);
TcTerm tc_binder_make(TcBinder *binder, TcTerm closed_template, uint64_t first_fresh, uint32_t fresh);

#endif
