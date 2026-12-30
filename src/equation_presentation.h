#ifndef CETTA_EQUATION_PRESENTATION_H
#define CETTA_EQUATION_PRESENTATION_H

#include "atom.h"
#include "space.h"

#include <stdbool.h>
#include <stddef.h>

/* A native realization of an authored operation replaces one presentation of
 * it: the exact equations it was written for.  Users may redefine, extend or
 * remove those equations at any time, so a realization asks, before each use,
 * whether the live presentation is still that one; otherwise the authored
 * definition runs as written. */

/* One term parsed from source, or NULL when `source` is not exactly one term. */
Atom *cetta_presentation_parse_one(Arena *owner, const char *source);

/* Whether two patterns unify, the verdict alone. */
bool cetta_patterns_overlap(Atom *left, Atom *right);

/* What a part of a pattern says about the terms that it meets. */
typedef enum {
    CETTA_PATTERN_SHOWS_ITSELF,  /* its atom, or its length and its parts */
    CETTA_PATTERN_SHOWS_A_LIST,  /* some list that is not empty, no atom */
    CETTA_PATTERN_SHOWS_NOTHING,
} CettaPatternShows;

typedef struct {
    void *context;
    CettaPatternShows (*shows)(void *context, Atom *part);
    bool (*meet)(void *context, uint32_t left, uint32_t right);
} CettaPatternPairs;

/* Whether two of the patterns, all of them applications, meet one term. MEET
 * decides a pair. It is asked only for pairs that nothing tells apart which
 * both show at the same place, so many patterns cost about as much as reading
 * them, whatever their keys are, and not the square of their number. True
 * also when the memory does not suffice to find out. */
bool cetta_some_patterns_meet(Atom *const *patterns, uint32_t count,
                              const CettaPatternPairs *pairs);

/* A native library specializes the literal, authored heads. When the
 * head participates in a space equation, leave its interpretation to the
 * dialect. Otherwise inspect both kinds of visible function definitions.
 * The caller may use the borrowed cursor only when this returns true. */
bool cetta_presentation_open_cursor(Space *space, SymbolId head, SpaceEquationCursor *cursor);

/* Whether the equations `space` holds for the head `head_name` are exactly
 * `sources` (alpha-equivalent, in order), with no other equation whose left
 * side could match one of theirs. */
bool cetta_equation_presentation_exact(
    Arena *scratch, Space *space, const char *head_name,
    const char *const *sources, size_t count);

/* The same, for equations already parsed: `expected` are `(= lhs rhs)`. */
bool cetta_equation_presentation_exact_atoms(
    Arena *scratch, Space *space, SymbolId head,
    Atom *const *expected, size_t expected_count);

#endif /* CETTA_EQUATION_PRESENTATION_H */
