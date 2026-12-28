#ifndef CETTA_LIBRARY_TRANSFORM_H
#define CETTA_LIBRARY_TRANSFORM_H

#include "call_outcome.h"
#include "library.h"

#define CETTA_NATIVE_IMPORT_TRANSFORM (UINT64_C(1) << 54)
/* The library module part (lib/part.metta): its bit in the session's import
 * mask, which turns on its native and transform's part:match. */
#define CETTA_LIBRARY_PART (UINT64_C(1) << 26)
/* The library waiting (lib/waiting.metta): its bit makes await, whenever,
 * choose, else and waiting names of the engine (eval_waiting.inc). */
#define CETTA_LIBRARY_WAITING (UINT64_C(1) << 34)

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
 * themselves to ask.  (__cetta_lib_transform_admit add-atoms SPACE (ATOMS
 * TAKES)) asks it of a firing's makes together (admit_makes): ATOMS the atoms
 * it makes into SPACE, in order, and TAKES its takes, each (FROM ATOM), as
 * SPACE will hold them when each is made.  No import turns it on: a write can
 * be refused in any session.  False for any other call. */
bool cetta_eval_transform_admit_call(Space *space, Arena *a, Atom *head,
                                     Atom **args, uint32_t nargs,
                                     CettaCallOutcome *out);

/* The HE library has already chosen the row. Consume one copy up to
 * renaming under the same write contract as a single Transform take. */
bool cetta_eval_space_take_copy(Space *space, Arena *a, Atom *ref, Atom *row,
                                CettaCallOutcome *out);

/* (__cetta_lib_part OP ARGS...): the operations of the module part, for a
 * session that imported it: at, replace, count and containing, which its
 * equations name part:at and so on; and for the transform libraries written
 * in MeTTa, on (True: the module is imported), parts (a term's parts with
 * their paths), edit-all (a firing's takes of parts written) and refuse (a
 * firing's error, raised in PeTTa).  Every other answer is a value, a
 * refused path's an error value.  False for any other call. */
bool cetta_eval_part_call(Space *space, Arena *a, Atom *head, Atom **args,
                          uint32_t nargs, CettaCallOutcome *out);

/* Read one answer, optionally limiting an effectful transform to one firing. */
bool cetta_eval_transform_first(Space *space, Arena *a, Atom *call,
                                bool first_firing, OutcomeSet *answers);

#endif /* CETTA_LIBRARY_TRANSFORM_H */
