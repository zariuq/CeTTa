#ifndef CETTA_LIBRARY_TAR_H
#define CETTA_LIBRARY_TAR_H

#include "call_outcome.h"
#include "library.h"

/* (__cetta_lib_tar OPERATION (OPERANDS...)), the operations of lib/tar. */
bool cetta_tar_call(CettaLibraryContext *ctx, Arena *arena, Atom *head,
                    Atom **args, uint32_t nargs, CettaCallOutcome *out);

#endif
