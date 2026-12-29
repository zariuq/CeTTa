#ifndef CETTA_EQUATION_CHOICE_H
#define CETTA_EQUATION_CHOICE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* The caller owns a fixed ordered view. Each completed, pure probe
 * supplies at most one occurrence with its bindings. Rejection leaves
 * the state unchanged. A missing argument can still supply an occurrence.
 * An unsupported probe or a second hit ends the scan without an answer.
 * A caller that can observe the retry itself must retain that information
 * separately or use its ordinary cursor. */
typedef enum {
    CETTA_EQUATION_EMPTY,
    CETTA_EQUATION_ONE,
    CETTA_EQUATION_NEEDS_ARGUMENT,
    CETTA_EQUATION_MANY,
    CETTA_EQUATION_DECLINED
} CettaEquationState;

typedef struct {
    CettaEquationState state;
    uint32_t demanded_argument;
    const void *saved; /* borrowed until the end of this read view */
} CettaEquationChoice;

/* False stops the scan. A tentative hit is invisible until the last
 * candidate has been examined and all arguments are available. */
static inline bool cetta_equation_stopped(const CettaEquationChoice *choice) {
    return choice->state == CETTA_EQUATION_MANY || choice->state == CETTA_EQUATION_DECLINED;
}

static inline bool cetta_equation_decline(CettaEquationChoice *choice) {
    if (!cetta_equation_stopped(choice))
        choice->state = CETTA_EQUATION_DECLINED;
    return false;
}

static inline bool cetta_equation_need(CettaEquationChoice *choice, uint32_t argument) {
    if (cetta_equation_stopped(choice))
        return false;
    if (choice->state != CETTA_EQUATION_NEEDS_ARGUMENT || argument < choice->demanded_argument)
        choice->demanded_argument = argument;
    choice->state = CETTA_EQUATION_NEEDS_ARGUMENT;
    return true;
}

static inline bool cetta_equation_hit(CettaEquationChoice *choice, const void *occurrence) {
    if (!occurrence || cetta_equation_stopped(choice))
        return cetta_equation_decline(choice);
    if (choice->saved) {
        choice->state = CETTA_EQUATION_MANY;
        return false;
    }
    choice->saved = occurrence;
    if (choice->state == CETTA_EQUATION_EMPTY)
        choice->state = CETTA_EQUATION_ONE;
    return true;
}

static inline const void *cetta_equation_selected(const CettaEquationChoice *choice) {
    return choice->state == CETTA_EQUATION_ONE ? choice->saved : NULL;
}

#endif
