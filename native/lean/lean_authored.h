#ifndef CETTA_LEAN_AUTHORED_H
#define CETTA_LEAN_AUTHORED_H

#include "atom.h"
#include "lean_cli.h"

/* Evaluate an export relative to supplied, prepared GSLT presentations.
 * The observation is data only. It never issues a native Lean handle. */
Atom *cetta_lean_authored(Arena *arena, const char *path, const char *kernel,
                          const char *logic, CettaLeanProfile policy, uint64_t fuel, uint64_t budget,
                          const char *output);

#endif
