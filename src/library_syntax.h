#ifndef CETTA_LIBRARY_SYNTAX_H
#define CETTA_LIBRARY_SYNTAX_H
#include "call_outcome.h"
#include "gslt_presentation_v1.h"
struct CettaLibraryContext;
struct Space;
#define CETTA_NATIVE_IMPORT_SYNTAX (UINT64_C(1) << 41)
bool cetta_syntax_module_call(struct CettaLibraryContext *, struct Space *, Arena *,
    Atom *, Atom **, uint32_t, CettaCallOutcome *);
/* The atoms the presentation NAME, compiled into this executable, builds from
 * TEXT with GROUNDING, unevaluated: one expression of them, or the
 * presentation's list (LCons S REST) ... (LNil) when it reads lists.  A
 * reading that fails is (Syntax:Fault ReadFailed "where and why"); without
 * the presentation, (Syntax:Fault NoPresentations) or
 * (Syntax:Fault UnknownPresentation). */
Atom *cetta_syntax_read_presented(Arena *arena, const char *name, const char *text,
                                  size_t len, GSLTPresentationGroundingKindV1 grounding);
#endif
