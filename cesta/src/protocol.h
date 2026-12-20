#ifndef CESTA_PROTOCOL_H
#define CESTA_PROTOCOL_H

#include "cesta.h"

/* Structured native protocols: checked control flow and explicit ownership. */
int ce_protocol_command(int argc, char **argv);
bool ce_protocol_expand(CeArena *arena, const char *path, const char *theory,
                        CeText *text, CeText **dependencies, size_t *ndependencies,
                        FILE *plan, CeError *error);
/* Validate and render in-memory Protocol atoms through the full cesta-protocol checker. */
bool ce_protocol_expand_atoms(CeArena *arena, const CeText *ids, CeAtom *const *atoms, size_t count,
                              CeText *header_out, CeText *plan_out, CeError *error);

#endif
