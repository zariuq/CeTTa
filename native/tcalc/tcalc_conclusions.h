#ifndef CETTA_TCALC_CONCLUSIONS_H
#define CETTA_TCALC_CONCLUSIONS_H

#include "tcalc_solver.h"

/* The conclusions of a list of inferences, each found by a part of its input.
 *
 * The unknowns of an inference can have any values. It is filed under a part
 * of its input that is a value, without unknowns and with nothing left to be
 * computed, at the place of this part. Around the part there are only
 * operations whose arguments stay at their places at all values. So the
 * inference never answers a question that has another value at this place, and
 * such a question does not come to it. Where several parts can be taken, it is
 * the one that the fewest inferences are filed under so far: what is said about
 * a new constructor is found by this constructor. The cost of a question then
 * does not grow with the number of inferences about other things. */
typedef struct TcConclusions TcConclusions;

/* Whether the arguments of this application stay at their places when its
 * unknowns get values. */
typedef bool (*TcKeepsPlaces)(const tr_ctx *context, tr_term application);

TcConclusions *tc_conclusions_new(const tr_ctx *context, TcKeepsPlaces keeps);
void tc_conclusions_free(TcConclusions *conclusions);

/* The input of an inference for a judgment, with a number that is larger than
 * those of the earlier ones. False without memory for it. */
bool tc_conclusions_add(TcConclusions *conclusions, uint32_t judgment, tr_term input, size_t number);
/* The smallest number behind `after` of an inference that can answer this
 * question, or zero. The input can have unknowns, and TR_NONE is one. */
size_t tc_conclusions_next(TcConclusions *conclusions, uint32_t judgment, tr_term input, size_t after);
/* The number of the last question's input can stand for another term from now
 * on, as after a collection of the table. */
void tc_conclusions_forget(TcConclusions *conclusions);

#endif
