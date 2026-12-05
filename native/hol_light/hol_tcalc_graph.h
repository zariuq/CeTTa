#ifndef CETTA_HOL_TCALC_GRAPH_H
#define CETTA_HOL_TCALC_GRAPH_H
#include "atom.h"

/* Invoked by the imported holkernel library. Each issuing session owns one
 * private live HOL theorem store. Only branded values designate its nodes. */
Atom *cetta_hol_graph_dispatch(Arena *arena, const char *op, Atom **args, uint32_t count);

#endif
