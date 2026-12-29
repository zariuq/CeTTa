#ifndef CETTA_DEPENDENT_CHECKED_TERM_H
#define CETTA_DEPENDENT_CHECKED_TERM_H

#include "atom.h"
#include "native/mam/cetta_mam_read_memo.h"

/* A successful check may precede the submission of the same term as
 * a definition. Keep the written question distinct from its answer.
 * The caller owns one slot in a fixed theory and supplies any further
 * logical requirements. A failed trial must never reach this table. */
typedef struct {
    Arena owner;
    CettaMamRead read;
} CettaDependentCheck;

static inline bool cetta_dependent_check_init(CettaDependentCheck *slot,
        Atom *input, Atom *goal, Atom *answer, uint64_t debit) {
    if (!atom_is_exact_data(input) || !atom_is_exact_data(goal) ||
        !atom_is_exact_data(answer) || !arena_try_init_detached(&slot->owner)) return false;
    arena_set_block_growth(&slot->owner, 1024);
    AtomDeepCopySession *copy = atom_deep_copy_session_new(&slot->owner);
    if (copy) {
        input = atom_deep_copy_session_copy(copy, input);
        goal = input ? atom_deep_copy_session_copy(copy, goal) : NULL;
        answer = goal ? atom_deep_copy_session_copy(copy, answer) : NULL;
        atom_deep_copy_session_free(copy);
        if (answer) {
            slot->read = (CettaMamRead){input, goal, answer, debit};
            return true;
        }
    }
    arena_free(&slot->owner);
    return false;
}

/* Source and declaration need not live in the same arena. A converted
 * or normalized term would be an insufficient key for quoted syntax. */
static inline bool cetta_dependent_check_matches(const CettaDependentCheck *slot,
        Atom *input, Atom *goal) {
    return atom_is_exact_data(input) && atom_is_exact_data(goal) &&
        atom_eq(input, (Atom *)slot->read.input) && atom_eq(goal, (Atom *)slot->read.parameter);
}

static inline void cetta_dependent_check_free(CettaDependentCheck *slot) {
    arena_free(&slot->owner);
}

#endif
