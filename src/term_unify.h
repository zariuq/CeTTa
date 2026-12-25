#ifndef CETTA_TERM_UNIFY_H
#define CETTA_TERM_UNIFY_H

#include "term_constructors.h"
#include "search_machine.h"

typedef enum { CETTA_CYCLE_FAIL, CETTA_CYCLE_REPORT, CETTA_CYCLE_CLOSE } CettaCyclePolicy;
typedef enum {
    CETTA_UNIFY_OK,
    CETTA_UNIFY_MISMATCH,
    CETTA_UNIFY_OCCURS,
    CETTA_UNIFY_INVALID,
    CETTA_UNIFY_CAPACITY
} CettaUnifyStatus;

/* The variable that closes a cycle holds a mark, which the store takes for a
 * constant. So every cycle of the store passes through a mark, and all its
 * walks end there. The mark leads to the term, or variable, that the variable
 * stands for. That one is read where it is, with what its variables hold by
 * then. A copy leads there too, until the arena of the first mark takes that
 * back. What is to outlive the store is sealed instead (cetta_unify_graph). */
Atom *cetta_cycle_mark(Arena *, Atom *value);
/* What a mark leads to, NULL for any other atom. A mark is a foreign value,
 * which A is in the second case. */
Atom *cetta_cycle_foreign_image(const Atom *a);
static inline Atom *cetta_cycle_image(const Atom *a) {
    return a && a->kind == ATOM_GROUNDED && a->ground.gkind == GV_FOREIGN && a->ground.ptr
               ? cetta_cycle_foreign_image(a) : NULL;
}
/* Whether A holds a mark, as a term can after a substitution. */
bool cetta_cycle_marked(const Atom *a);

/* A cycle that was closed: TERM contains VARIABLE, whose value it is. */
typedef struct {
    Atom *variable, *term;
} CettaUnifyCycle;

typedef struct {
    CettaTermConstructors constructors;
    CettaCyclePolicy cycles;
    bool (*leaf_equal)(Atom *, Atom *);
    /* Set by the first cycle that is closed. It stays when that is undone. */
    bool *marked;
    /* Number of constructor visits before recording repeated pairs.
     * On a cycle it can select which back edge supplies a binding. */
    uint8_t prefix;
    /* The frame of the variables whose content can be replaced later, if
     * there is one. Of two free variables the other one refers to such a
     * variable, and of two such variables the younger to the older. */
    CettaFrameIdentity locations;
    /* If not NULL, the last cycle that is closed. */
    CettaUnifyCycle *closed;
} CettaUnifyPolicy;

/* The edge of a visible substitution, behind a mark what that leads to. An
 * unbound slot succeeds with NULL. No contextual value may escape through
 * this API. */
bool cetta_unify_edge(Bindings *bindings, VarId slot, Atom **out);

/* Extend a variable inventory with the support of materialized roots
 * under one fixed substitution. Include the variables along every path,
 * even when their final images are ground. NULL bindings collect syntax
 * alone. Start empty, then reuse only successful prefixes for the same
 * bindings. The inventory borrows atoms. On false discard it, as no
 * conclusion about absence can be drawn. */
bool cetta_unify_support(CettaVarMap *support, Bindings *bindings, Atom *const *roots,
                         size_t count);

/* Seal the graph reachable from one root in the current substitution.
 * Unlike a tree expansion followed by sealing, this retains the identity
 * of constructors shared through several equations. */
Atom *cetta_unify_graph(SearchContext *search, Atom *root, CettaTermConstructors names);

/* Symmetric constructor unification over ordinary atoms and sealed graphs.
 * The caller supplies well-formed syntax and materialized frame identities.
 * Every success extends the shared environment, whose cycles are closed by
 * marks. Cycle policy applies to creation only. Any other status restores both
 * binding and arena marks. Variable images borrow the inputs for the lifetime
 * of those bindings. */
CettaUnifyStatus cetta_unify_compounds(SearchContext *search, Atom *left, Atom *right,
                                       const CettaUnifyPolicy *policy);

/* LOCATION, a framed variable, holds VALUE in place of its content, which
 * a rollback returns. VALUE can contain LOCATION, as in a term that is put
 * into its own argument. */
CettaUnifyStatus cetta_unify_replace(SearchContext *search, Atom *location, Atom *value,
                                     const CettaUnifyPolicy *policy);

#endif
