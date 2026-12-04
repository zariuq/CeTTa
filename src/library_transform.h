#ifndef CETTA_LIBRARY_TRANSFORM_H
#define CETTA_LIBRARY_TRANSFORM_H

#include "call_outcome.h"
#include "library.h"

#define CETTA_NATIVE_IMPORT_TRANSFORM (1ull << 43)

bool cetta_eval_transform_module_call(
    CettaLibraryContext *ctx, Space *space, Arena *a,
    Atom *head, Atom **args, uint32_t nargs, CettaCallOutcome *out);

/* (__cetta_lib_transform_admit add-atom SPACE ATOM) and
 * (__cetta_lib_transform_admit remove-atom SPACE ATOM): whether the host
 * admits a write a firing would make, asked before it is made, with nothing
 * written.  The answer is () where add-atom's or remove-atom's contract
 * admits the write as far as is known before writing, and otherwise the
 * Error the write would answer, raised where the write would raise it
 * (PeTTa).  It is what the native transform asks of every write of a firing
 * before the first (transform_core.h, admit_add and admit_take), given to
 * the transform libraries written in MeTTa, which have only the writes
 * themselves to ask.  No import turns it on: a write can be refused in any
 * session.  False for any other call. */
bool cetta_eval_transform_admit_call(Space *space, Arena *a, Atom *head,
                                     Atom **args, uint32_t nargs,
                                     CettaCallOutcome *out);

/* Read one answer, optionally limiting an effectful transform to one firing. */
bool cetta_eval_transform_first(Space *space, Arena *a, Atom *call,
                                bool first_firing, OutcomeSet *answers);

#endif /* CETTA_LIBRARY_TRANSFORM_H */
