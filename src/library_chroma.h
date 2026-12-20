#ifndef CETTA_LIBRARY_CHROMA_H
#define CETTA_LIBRARY_CHROMA_H

#include "atom.h"
#include "library.h"

struct CettaLibraryContext;

bool cetta_chroma_call(struct CettaLibraryContext *ctx, Arena *arena,
                       Atom *head, Atom **args, uint32_t nargs,
                       CettaCallOutcome *out);

#endif /* CETTA_LIBRARY_CHROMA_H */
