#ifndef CETTA_PETTA_RUNTIME_H
#define CETTA_PETTA_RUNTIME_H

#include "atom.h"
#include "petta_semantics.h"

struct CettaLibraryContext;
struct CettaPettaRuntimeState;
struct tm;

/* The caller chooses the timezone. Formatting observes that civil time
 * and uses the original instant for fractional and epoch directives. */
bool cetta_format_civil_time(const char *format, double instant,
    const struct tm *civil, char *output, size_t capacity);
bool cetta_wall_time(double *instant);
bool cetta_random_between(struct CettaPettaRuntimeState *state,
    int64_t minimum, int64_t maximum, int64_t *value);

/* The state of the generator, from which a sequence can be repeated. */
bool cetta_random_state(struct CettaPettaRuntimeState *state, uint64_t *value);
bool cetta_random_restart(struct CettaPettaRuntimeState *state, uint64_t value);

struct CettaPettaRuntimeState *cetta_petta_runtime_state_new(void);
void cetta_petta_runtime_state_free(struct CettaPettaRuntimeState *state);

/*
 * Native host values of the PeTTa dialect.  These are projections of CeTTa's
 * own process state, not foreign predicates.  A recognized call may produce
 * no result (for example, an argv index outside the available range).
 * An Error constructed by this service is a raised runtime fault.
 */
PeTTaNamedArity cetta_petta_runtime_named_arity(
    const struct CettaLibraryContext *context,
    SymbolId head, CettaExprLen supplied);

bool cetta_petta_runtime_call(
    struct CettaLibraryContext *context,
    Arena *arena, Atom *expression,
    Atom **result, bool *recognized);

#endif
