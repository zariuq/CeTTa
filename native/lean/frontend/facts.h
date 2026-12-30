#ifndef CETTA_LEAN_FACTS_H
#define CETTA_LEAN_FACTS_H

#include "native/lean/lean_kernel.h"

/* Opens the record in the file PATH, or makes it. Whoever can write to it decides what this kernel does not check. */
bool lean_facts_open(const char *path);

/* What is on record for this kernel, or nothing if there is no record. */
LeanFacts *lean_facts_of(LeanKernel *);

/* Everything that the kernel holds now was accepted by it. */
void lean_facts_publish(LeanFacts *);
void lean_facts_free(LeanFacts *);

#endif
