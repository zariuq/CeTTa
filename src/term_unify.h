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

/* Sealing preserves the unfolding, but a graph observer may also
 * distinguish where a back edge first closed. This optional list
 * records those equations only, with the original input lifetimes. */
typedef struct CettaCycleEquation {
    VarId variable;
    Atom *image, *sealed;
    struct CettaCycleEquation *previous;
} CettaCycleEquation;

typedef struct {
    CettaTermConstructors constructors;
    CettaCyclePolicy cycles;
    bool (*leaf_equal)(Atom *, Atom *);
    /* The head is published only on success. The caller saves and
     * restores it alongside the search checkpoint that owns its arena. */
    CettaCycleEquation **equations;
    /* Number of constructor visits before recording repeated pairs.
     * On a cycle it can select which back edge supplies a binding. */
    uint8_t prefix;
} CettaUnifyPolicy;

/* The original edge of a visible substitution. An unbound slot
 * succeeds with NULL. No contextual value may escape through this API. */
bool cetta_unify_edge(Bindings *bindings, const CettaCycleEquation *equations, VarId slot,
                      Atom **out);

/* Extend a variable inventory with the support of materialized roots
 * under one fixed substitution. Include the variables along every path,
 * even when their final images are ground. NULL bindings collect syntax
 * alone. Start empty, then reuse only successful prefixes for the same
 * bindings and equations. The inventory borrows atoms. On false discard
 * it, as no conclusion about absence can be drawn. */
bool cetta_unify_support(CettaVarMap *support, Bindings *bindings,
                         const CettaCycleEquation *equations,
                         Atom *const *roots, size_t count);

/* Seal the graph reachable from one root in the current substitution.
 * Unlike a tree expansion followed by sealing, this retains the identity
 * of constructors shared through several equations. */
Atom *cetta_unify_graph(SearchContext *search, Atom *root, const CettaCycleEquation *equations,
                        CettaTermConstructors names);

/* Symmetric constructor unification over ordinary atoms and sealed graphs.
 * The caller supplies well-formed syntax and materialized frame identities.
 * Every success extends the shared acyclic environment. Cycle policy applies
 * to creation only. Any other status restores both binding and arena marks.
 * Variable images borrow the inputs for the lifetime of those bindings. */
CettaUnifyStatus cetta_unify_compounds(SearchContext *search, Atom *left, Atom *right,
                                       const CettaUnifyPolicy *policy);

#endif
