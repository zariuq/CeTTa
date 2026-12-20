#ifndef CESTA_JIT_H
#define CESTA_JIT_H

#include "cesta.h"

/* Admit a checked-c/1 or ownership-checked native-c/1 unit under Cesta's
   strict C11 JIT-scope contract, emitting a cesta jit-manifest/1 record and
   optionally the verified C11 source and ownership/permission plan. */
int ce_jit_command(int argc, char **argv);

#endif
