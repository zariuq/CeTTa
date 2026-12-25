#ifndef CETTA_TCALC_CLOSED_H
#define CETTA_TCALC_CLOSED_H

#include "tcalc_names.h"
#include "tcalc_solver.h"

/* The schemes of an inference and closed terms.
 *
 * A scheme is a term with the variables of an inference. The inputs of a
 * question without unknowns are closed terms. If each variable stands in the
 * conclusion's inputs, or in what an earlier premise returns, the variables
 * get closed values one after the other, and no unknown ever arises. Two
 * operations are enough then, and neither of them solves an equation:
 *
 *   match  goes through a scheme and a closed term together. A variable takes
 *          the term that stands in its place, and at its next place the terms
 *          are compared. A variable that is applied to different bound
 *          variables, or to names that it cannot see, takes the abstraction
 *          over them.
 *   fill   puts the values in the places of the variables, and computes a
 *          variable at its arguments.
 *
 * Terms are compared as they are written, up to the computation of applied
 * abstractions. So a state that compares them in another way (tr_state_eta,
 * tr_state_has_theory, tr_state_rational, ...) has to use its solver.
 *
 * OPEN says that these operations do not decide it. Nothing has been decided
 * then, and a solver has to look.
 *
 * The operations read closed terms in the table of the context, and make new
 * ones there. A solver that is to look at one of these has to read it first
 * (tr_term_of). */
typedef struct TcClosed TcClosed;

typedef enum { TC_CLOSED_NO, TC_CLOSED_YES, TC_CLOSED_OPEN } TcClosedAnswer;

/* Where a scheme is read. */
typedef struct {
  tr_term *values;         /* of the variables, TR_NONE for one without a value. A value that the caller
                              gives is a closed term, and nothing in it can be computed */
  uint32_t first, opened;  /* the names that the inference has opened: `first`, `first` + 1, ... The
                              scheme writes them as its fresh terms 0, 1, ... */
  const uint32_t *depths;  /* of each variable: the innermost of these names that its value can have,
                              counted from one, or 0. NULL if no variable can have one */
  const uint32_t *parents; /* of each of these names: the next one outside of it, counted in the same
                              way, or 0. NULL if each was opened below the one before */
  bool one_arity;          /* each variable has one number of arguments wherever it stands. Then the
                              value with which X x is n x is the abstraction of n x, not n */
  TcNames *names;          /* the names of the terms of the table, for a match with opened names */
} TcClosedPlace;

/* The context is one that reads by heads (tr_ctx_on_heads), and it has read the schemes. */
TcClosed *tc_closed_new(tr_ctx *ctx);
void tc_closed_free(TcClosed *closed);

/* A number for a scheme, the same one each time, or 0 for a scheme that only a
 * solver can read. The table has to keep the scheme as long as it is in use.
 * tc_closed_clear forgets everything known about terms, the numbers as well:
 * for a table that has given numbers of terms to other ones. */
uint32_t tc_closed_scheme(TcClosed *closed, tr_term scheme);
void tc_closed_clear(TcClosed *closed);

/* YES: the variables of the scheme have got the only values with which it is
 * this term. NO: there are no such values. If the answer is not YES, the values
 * are as before. */
TcClosedAnswer tc_closed_match(TcClosed *closed, uint32_t scheme, const TcClosedPlace *place, tr_term value);
/* Read for the solver the values that the last match has given. False without memory. */
bool tc_closed_read_values(TcClosed *closed, const TcClosedPlace *place);

/* The term that the scheme is with these values: YES and the term, or OPEN.
 * `missing` is then a variable without a value, or UINT32_MAX if there is more
 * to compute than the arguments of the variables. */
TcClosedAnswer tc_closed_fill(TcClosed *closed, uint32_t scheme, const TcClosedPlace *place, tr_term *out,
                              uint32_t *missing);

/* Whether two closed terms are the same. */
TcClosedAnswer tc_closed_same(TcClosed *closed, tr_term a, tr_term b);

#endif
