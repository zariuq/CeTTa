#ifndef CETTA_PETTA_CLPFD_H
#define CETTA_PETTA_CLPFD_H

#include "atom.h"
#include "delay_service.h"
#include "symbol.h"

#include <stdbool.h>

/*
 * PeTTa's integer constraints.  metta.pl defines
 *
 *   (#+ A B) ... (#max A B)   as  R #= A op B   (op: + - * div // mod min max)
 *   (#< A B) (#> A B) (#= A B) (#\= A B)
 *                             as  A rel B, answering true, or false when
 *                                 the constraint cannot hold
 *
 * over SWI's CLP(FD); a program may also post A rel B itself through
 * translatePredicate.  They are laws of the branch's delay service
 * (integer_laws.h).  Here is how PeTTa writes them, and how what waits is
 * written for a copy, an answer or a Prolog goal and is taken in again: as
 * the goals X in 1..3 and 2*Y #= X, with their variables.
 */

/* The operation of PeTTa's integer function `head` (#+ ... #max): its
 * CLP(FD) operator ("+", "div", ...). */
bool petta_clpfd_function(SymbolId head, const char **op);
/* The relation of PeTTa's reified comparison `head` (#< #> #= #\=). */
bool petta_clpfd_reified(SymbolId head, CettaRelation *relation);
/* Name(A, B) as PeTTa reads SWI's terms: a compound, never a list. */
Atom *petta_clpfd_compound(Arena *arena, const char *name, Atom *a, Atom *b);

/* A two-place #=, #\=, #<, #>, #=< or #>= goal, as a Prolog compound or as
 * written, with or without the module clpfd in front. */
bool petta_clpfd_relation_goal(Atom *goal, CettaRelation *relation, Atom **left, Atom **right);
/* Such a relation or X in Range: a goal that the service takes in. */
bool petta_clpfd_is_constraint(Atom *goal);

/* Who takes part: the service of a branch, the mark of this change, and where
 * terms and new variables come from. */
typedef struct {
    CettaDelayService *service;
    CettaDelayMark mark;
    Arena *arena;
    Atom *(*fresh)(void *context);
    void *context;
} PettaClpfdTurn;
CettaSettled petta_clpfd_post(const PettaClpfdTurn *, CettaRelation, Atom *left, Atom *right,
                              Atom **culprit);
/* A goal for which petta_clpfd_is_constraint holds. Its variables have been
 * replaced by their values. */
CettaSettled petta_clpfd_take(const PettaClpfdTurn *, Atom *goal, Atom **culprit);
/* What a cell or a law of the service says, as such a goal. NULL: no memory. */
Atom *petta_clpfd_statement(Arena *arena, const CettaDelayService *service, const CettaDelayGoal *goal);
/* SWI's error for a constraint that cannot be read, or that outgrows the
 * memory; NULL when it only has no solution. */
Atom *petta_clpfd_error(Arena *arena, CettaSettled said, Atom *culprit);

#endif
