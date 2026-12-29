#ifndef CETTA_ORDERED_SPACE_H
#define CETTA_ORDERED_SPACE_H

#include "space.h"

/* The evaluator supplies evaluated arguments and its reading of a
 * stored row. A pop prepares that value before consuming the row. */
typedef enum {
    ORDERED_SPACE_NONE, ORDERED_SPACE_PEEK, ORDERED_SPACE_POP,
    ORDERED_SPACE_GET, ORDERED_SPACE_TRUNCATE
} OrderedSpaceOperation;

typedef Atom *(*OrderedSpaceView)(void *context, Atom *stored);

OrderedSpaceOperation eval_ordered_space_operation(SymbolId head, SpaceKind *kind);
static inline bool ordered_space_indexed(OrderedSpaceOperation op) {
    return op == ORDERED_SPACE_GET || op == ORDERED_SPACE_TRUNCATE;
}
static inline bool ordered_space_writes(OrderedSpaceOperation op) {
    return op == ORDERED_SPACE_POP || op == ORDERED_SPACE_TRUNCATE;
}

Atom *eval_ordered_space_apply(Arena *arena, Atom *call, Space *target, SpaceKind kind,
                              OrderedSpaceOperation op, Atom *index,
                              OrderedSpaceView view, void *context);
CettaCount eval_space_length_observe(Space *space);
Atom *eval_new_managed_ordered_space(Space *source, Arena *arena, Atom *call);

#endif
