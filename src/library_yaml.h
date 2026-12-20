#ifndef CETTA_LIBRARY_YAML_H
#define CETTA_LIBRARY_YAML_H

#include "call_outcome.h"
#include "library.h"

/* (__cetta_lib_yaml OPERATION (OPERANDS...)), the reader of lib/yaml. */
bool cetta_yaml_call(CettaLibraryContext *ctx, Arena *arena, Atom *head,
                     Atom **args, uint32_t nargs, CettaCallOutcome *out);

#endif
