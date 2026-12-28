#ifndef CETTA_TCALC_CONCLUSIONS_H
#define CETTA_TCALC_CONCLUSIONS_H

#include "tcalc_core.h"

/* The conclusions of a list of inferences, found by the input of a question,
 * and the left sides of a list of rules, found by a term where a rule is to be
 * tried.
 *
 * The unknowns of an inference can have any values. Around them it has
 * operations whose arguments stay at their places at all values, and values
 * without unknowns. So it never answers a question that has another operation
 * or another value at one of these places. The places of a question are looked
 * at one after the other, always at one that tells the inferences apart that
 * are left. What is said about a new constructor is found by this constructor,
 * and the cost of a question does not grow with the number of inferences about
 * other things.
 *
 * Which places these are is found out where questions come. Before that, and
 * where memory is short, a question gets more inferences than it could. */
typedef struct TcConclusions TcConclusions;

/* What a term has outermost, at all values of its unknowns: an operation, or
 * zero for a tuple, with so many arguments, located by term and starting
 * position, or this term as a whole. Where nothing is given, a term with
 * another head can come to stand there. */
typedef struct { TcTerm term; uint32_t first; } TcArguments;

typedef struct {
  bool given;
  uint32_t what, arguments;
  TcArguments items;
} TcHead;
#define TC_WHOLE_TERM UINT32_MAX /* in place of the arguments */

/* The head of a term, or with `whole` the term itself, where no other one is equal to it. */
typedef TcHead (*TcHeadOf)(const void *owner, const TcTerms *terms, TcTerm term, bool whole);

/* The head in a judgment. The terms are read as the table has them: an
 * operation before its arguments, and a tuple as its fields. `keeps` tells
 * whether the arguments of an operation with this name stay at their places
 * when the unknowns in them get values. */
typedef bool (*TcKeepsPlaces)(const TcTerms *terms, TcTerm name);
TcHead tc_operation_head(const TcTerms *terms, TcTerm term, bool whole, TcKeepsPlaces keeps);

/* Whether a term has no unknowns, names and indices and nothing is left to be computed in it. Two of these are equal
 * only if they are one term of the table. */
bool tc_conclusions_value(const TcTerms *terms, TcTerm term);

/* `at_once`: a question always gets the same inferences, however many others have come before it. */
TcConclusions *tc_conclusions_new(const TcTerms *terms, TcHeadOf head_of, const void *owner, bool at_once);
void tc_conclusions_free(TcConclusions *conclusions);

/* The input of an inference for a judgment, with a number that is larger than
 * those of the earlier ones. False without memory for it. */
bool tc_conclusions_add(TcConclusions *conclusions, uint32_t judgment, TcTerm input, size_t number);
/* The numbers of all inferences that can answer this question, in their order.
 * They stay where they are until the next one is added. The input can have
 * unknowns, and zero is one. */
const uint32_t *tc_conclusions_for(TcConclusions *conclusions, uint32_t judgment, TcTerm input, uint32_t *count);
/* The first of them behind `after`, or zero. */
size_t tc_conclusions_next(TcConclusions *conclusions, uint32_t judgment, TcTerm input, size_t after);
/* The number of the last question's input can stand for another term from now
 * on, as after a collection of the table. */
void tc_conclusions_forget(TcConclusions *conclusions);

#endif
