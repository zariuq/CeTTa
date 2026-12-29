#ifndef CETTA_OSLF_MODULE_H
#define CETTA_OSLF_MODULE_H

#include "native/native_modules.h"

bool cetta_oslf_module_call(struct CettaLibraryContext *ctx, Space *space, Arena *a,
                            Atom *head, Atom **args, uint32_t argc, CettaCallOutcome *out);

#endif
