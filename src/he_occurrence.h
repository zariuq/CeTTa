#ifndef CETTA_HE_OCCURRENCE_H
#define CETTA_HE_OCCURRENCE_H

#include "prepared_pure_machine.h"

/* The HE admission walk and its shared machine must agree where a
 * completion can observe multiple answers. Each walk supplies the
 * reification operation selected by its own profile. */
typedef enum {
    HE_OCCURRENCES_UNDECIDED,
    HE_OCCURRENCES_AT_MOST_ONE,
    HE_OCCURRENCES_KEEP_CHOICES,
} HeOccurrenceBound;

static inline HeOccurrenceBound he_intrinsic_occurrences(SymbolId id, bool reify) {
    if (reify || id == g_builtin_syms.quote ||
        id == g_builtin_syms.add_atom || id == g_builtin_syms.remove_atom)
        return HE_OCCURRENCES_AT_MOST_ONE;
    if (id == g_builtin_syms.superpose || id == g_builtin_syms.match ||
        id == g_builtin_syms.get_atoms)
        return HE_OCCURRENCES_KEEP_CHOICES;
    return HE_OCCURRENCES_UNDECIDED;
}

/* A stuck call may be returned as itself when no rule fires. Either
 * reading gives at most one answer. A repeated target still needs one
 * occurrence per applicable equation. */
static inline HeOccurrenceBound he_data_occurrences(
        const CettaPreparedPureBranching *fact, Space *space, const Atom *call) {
    if (!fact || !fact->value_bodies) return HE_OCCURRENCES_UNDECIDED;
    if (fact->occurrences == CETTA_PREPARED_OCCURRENCES_MANY)
        return cetta_prepared_pure_branching_current(fact, space, call)
            ? HE_OCCURRENCES_KEEP_CHOICES : HE_OCCURRENCES_UNDECIDED;
    return cetta_prepared_pure_single_occurrence(fact, space, call)
        ? HE_OCCURRENCES_AT_MOST_ONE : HE_OCCURRENCES_UNDECIDED;
}

#endif
