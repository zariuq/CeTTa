#ifndef CETTA_PROLOG_ATOMS_H
#define CETTA_PROLOG_ATOMS_H

#include "atom.h"
#include "space.h"
#include "prolog.h"

/* In an active CeTTa symbol session, a UTF-8 symbol denotes an atom and an
 * expression headed by a symbol denotes a compound. The ISO profiles use
 * ./2 and the symbol [] for lists. The SWI profile uses [|]/2 and the
 * nullary expression ([]) so that the symbol [] remains an ordinary atom.
 * Goal and projection share variables by the full VarId, including epoch.
 * Input atoms are borrowed only during open. Each projected answer is
 * copied into the caller's arena and survives redo and cursor closure. */
bool cetta_prolog_query_atoms(PlSession *, const Atom *goal, const Atom *projection);
/* For a text query the projection is a list of Name=Value pairs in
 * first-occurrence order. Anonymous variables are omitted.
 *
 * A conditional projection preserves variable sharing between all
 * three parts. Goals includes live constraints posted during the
 * proof even on variables outside the projection. Condition is the
 * conjunction of outstanding table premises. A null field means no
 * constraint or premise of that kind. These are data. */
typedef struct {
    Atom *value, *goals, *condition;
} PlAnswerParts;
typedef enum { PL_PROJECTION_FAILED, PL_PROJECTION_PLAIN, PL_PROJECTION_OPEN } PlProjectionStatus;
PlProjectionStatus cetta_prolog_answer_parts(PlSession *, Arena *, PlAnswerParts *);
/* A value-only consumer must handle PL_PROJECTION_OPEN explicitly.
 * Only PL_PROJECTION_PLAIN supplies a non-null value. */
PlProjectionStatus cetta_prolog_answer_plain(PlSession *, Arena *, Atom **value);
/* Returns NULL on an open answer or a failed export. The current
 * answer stays available to cetta_prolog_answer_parts. */
Atom *cetta_prolog_answer_atom(PlSession *, Arena *);
Atom *cetta_prolog_exception_atom(PlSession *, Arena *);

/* The session pointer authorizes edits. A read view owns only its
 * frozen Space and can outlive the session. Getters borrow from the view.
 * Row values are (:- Head Body), with true as the body of a fact. */
typedef struct PlClauseView PlClauseView;
typedef struct PlClauseRef {
    uint64_t space, birth;
} PlClauseRef;
typedef enum { PL_PUBLIC_CLAUSES, PL_PROGRAM_CLAUSES } PlClauseAccess;

PlClauseView *cetta_prolog_clauses(PlSession *, PlClauseAccess);
const Space *cetta_prolog_clause_space(const PlClauseView *);
bool cetta_prolog_clause_ref(const PlClauseView *, CettaIndex, PlClauseRef *);
/* Instantiate one shared template using a fresh CeTTa activation.
 * The view's domain must be active. The caller owns the returned term. */
Atom *cetta_prolog_clause_instance(const PlClauseView *, CettaIndex, Arena *);
void cetta_prolog_clauses_free(PlClauseView *);

/* Serialized edits between cursor advances. The caller's active domain
 * supplies the input symbols. A stale or foreign reference erases nothing. */
bool cetta_prolog_assert_atom(PlSession *, const Atom *, bool front, PlClauseRef *);
bool cetta_prolog_erase(PlSession *, PlClauseRef);

#endif
