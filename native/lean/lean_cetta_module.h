/* lean_cetta_module.h - CeTTa native module for `lib_lean`. */
#ifndef CETTA_LEAN_CETTA_MODULE_H
#define CETTA_LEAN_CETTA_MODULE_H

#include "atom.h"

struct CettaLibraryContext;
typedef struct Space Space;

Atom *cetta_lean_dispatch(struct CettaLibraryContext *ctx, Space *space,
                          Arena *arena, Atom *head, Atom **args,
                          uint32_t nargs);

#endif /* CETTA_LEAN_CETTA_MODULE_H */
