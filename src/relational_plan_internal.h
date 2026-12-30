#ifndef CETTA_RELATIONAL_PLAN_INTERNAL_H
#define CETTA_RELATIONAL_PLAN_INTERNAL_H

#include "relational_plan.h"

#include <stdatomic.h>
#include <stdlib.h>

typedef struct {
    size_t width;
    size_t *variables;
    /* One copy per occurrence. Sorting sees only the retained values,
     * so no position cell is needed to distinguish copies. A factor
     * with no retained columns has just a length. */
    uint32_t *tuples;
    size_t length;
    size_t capacity;
} RelationalFactor;

typedef struct {
    size_t factor;
    size_t column;
} RelationalIncidence;

/* A term with variables inside, its nodes after their elements: a closed
 * term, the value of a variable of the part's plan, or an expression of the
 * last `len` ones. */
typedef struct {
    AtomId id;
    size_t source;
    CettaExprLen len;
} RelationalNode;

/* Where an enumeration finds the value that an open tuple gives a variable:
 * at a variable of the part's plan, or with SIZE_MAX there the closed term
 * `id`, or with CETTA_ATOM_ID_NONE there the term of the nodes. */
typedef struct {
    size_t source;
    AtomId id;
    RelationalNode *nodes;
    size_t len;
} RelationalSource;

/* A tuple holding stored variables, joined on its own: by a plan of the
 * other factors with the tuple's bindings applied, the factors before the
 * tuple's own reading only tuples without stored variables, so that each
 * combination of tuples is met in exactly one part. */
typedef struct {
    /* NULL when the tuple's factor is the only one: one solution. */
    CettaRelationalPlan *plan;
    /* How many tuples of the factor leave this same plan of the others. */
    uint64_t times;
    /* For an enumeration what each of these tuples shows: the sources of all
     * variables of the enclosing plan, tuple by tuple. */
    RelationalSource *images;
    size_t source_count, term_room;
} RelationalOpenPart;

/* Published buffers are immutable. Each plan handle or consumer owns one
 * reference; borrowed universe coordinates still require live validation. */
struct CettaRelationalPlan {
    CettaRelationalPlanInfo info;
    VarId *variables;
    RelationalFactor *factors;
    size_t *variable_offsets;
    RelationalIncidence *incidences;
    size_t incidence_count;
    /* An enumeration of one pattern joins nothing: it keeps no tuples, and
     * enumeration matches again, in occurrence order, the tuples below
     * `scan_tuples` that preparation checked.  Per element of the pattern,
     * `scan_positions` holds the factor column of a variable (SIZE_MAX for
     * an atom) and `scan_constants` the id of an atom. */
    bool enumerates, tuples_unsorted;
    CettaExprLen scan_len;
    size_t *scan_positions;
    AtomId *scan_constants;
    CettaIndex scan_tuples;
    /* The tuples below `scan_tuples` that the pattern's head may meet, from
     * the space's head index, in occurrence order; NULL when every tuple is
     * read. */
    CettaIndex *scan_candidates;
    CettaCount scan_candidate_count, scan_capacity;
    /* The tuples holding stored variables, which the factors do not hold. */
    RelationalOpenPart *open_parts;
    size_t open_part_count;
    atomic_size_t references;
};

static inline void *relational_array(size_t count, size_t width) {
    if (width && count > SIZE_MAX / width)
        return NULL;
    return calloc(count ? count : 1u, width);
}

static inline bool relational_add_bytes(size_t *bytes, size_t count, size_t width) {
    size_t part = 0u;
    return !__builtin_mul_overflow(count, width, &part) &&
        !__builtin_add_overflow(*bytes, part, bytes);
}

#endif
