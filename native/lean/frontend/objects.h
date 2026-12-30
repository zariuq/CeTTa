#ifndef CETTA_LEAN_OBJECTS_H
#define CETTA_LEAN_OBJECTS_H

#include "native/lean/lean_record.h"

/* BLOCKS is an array of arrays of `Declared`, as CettaKernel.lean makes it. */
LeanSource *lean_objects_open(LeanKernel *, void *blocks, const LeanReceiver *);
void lean_judge_symbols(void);

#endif
