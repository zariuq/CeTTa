#ifndef CETTA_PROLOG_LIBRARY_H
#define CETTA_PROLOG_LIBRARY_H

#include "eval.h"

struct CettaLibraryContext;
Atom *cetta_prolog_library_call(struct CettaLibraryContext *, Arena *, Atom *, Atom **, uint32_t);

/* Both providers use the same presentation. Plain batches can omit
 * the per-occurrence tags only while every projection is unconditional. */
typedef struct {
    ResultSet rows;
    bool tagged, open;
} PlAnswerBatch;
bool pl_add_projection(Arena *, PlAnswerBatch *, Atom *value, Atom *goals, Atom *condition);
Atom *pl_projection_list(Arena *, const PlAnswerBatch *);

#endif
