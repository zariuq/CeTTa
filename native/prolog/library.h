#ifndef CETTA_PROLOG_LIBRARY_H
#define CETTA_PROLOG_LIBRARY_H

#include "atom.h"

struct CettaLibraryContext;
Atom *cetta_prolog_library_call(struct CettaLibraryContext *, Arena *, Atom *, Atom **, uint32_t);

#endif
