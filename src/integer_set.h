#ifndef CETTA_INTEGER_SET_H
#define CETTA_INTEGER_SET_H

#include "atom.h"
#include "big_integer.h"

#include <stdbool.h>
#include <stdint.h>

/* Sets of integers as knowledge: what a variable can still be. Two of them
 * are joined by their intersection. */

/* An integer of any size, or one of the two open ends. A small integer is
 * twice its value, any other the address of its atom plus one. Even words
 * compare like what they stand for, with the open ends below and above all
 * others. */
typedef int64_t CettaEnd;
#define CETTA_INF INT64_MIN
#define CETTA_SUP (INT64_MAX - 1)

/* Where large numbers and new sets go. FAILED says that memory ran out.
 * What was computed since then means nothing. */
typedef struct {
    Arena *arena;
    bool failed;
} CettaIntegers;

static inline bool cetta_end_is_open(CettaEnd a) {
    return a == CETTA_INF || a == CETTA_SUP;
}
static inline bool cetta_end_is_small(CettaEnd a) {
    return !(a & 1) && !cetta_end_is_open(a);
}
/* An integer that is small whatever the platform. */
static inline CettaEnd cetta_small(int32_t value) {
    return 2 * (CettaEnd)value;
}
static inline Atom *cetta_end_large(CettaEnd a) {
    return (Atom *)(uintptr_t)(a - 1);
}

int cetta_end_compare_large(CettaEnd, CettaEnd);
static inline int cetta_end_compare(CettaEnd a, CettaEnd b) {
    return (a | b) & 1 ? cetta_end_compare_large(a, b) : (a > b) - (a < b);
}
static inline bool cetta_end_less(CettaEnd a, CettaEnd b) {
    return cetta_end_compare(a, b) < 0;
}
static inline CettaEnd cetta_end_least(CettaEnd a, CettaEnd b) {
    return cetta_end_less(b, a) ? b : a;
}
static inline CettaEnd cetta_end_greatest(CettaEnd a, CettaEnd b) {
    return cetta_end_less(a, b) ? b : a;
}
/* -1, 0 or 1. A large number is never 0. */
static inline int cetta_end_sign(CettaEnd a) {
    return cetta_end_compare(a, 0);
}

CettaEnd cetta_end_from(CettaIntegers *, int64_t);
CettaEnd cetta_end_from_big(CettaIntegers *, const CettaBigInteger *);
bool cetta_end_to_big(CettaBigInteger *, CettaEnd);
/* False if the atom is no integer. The atom has to live as long as the end. */
bool cetta_end_read(Atom *, CettaEnd *);
/* The open ends are the symbols inf and sup. */
Atom *cetta_end_atom(CettaIntegers *, CettaEnd);

/* Sums and products of ends. 0 times an open end is 0. Two open ends that
 * are added have to be the same one. */
CettaEnd cetta_end_add(CettaIntegers *, CettaEnd, CettaEnd);
CettaEnd cetta_end_times(CettaIntegers *, CettaEnd, CettaEnd);
CettaEnd cetta_end_negated(CettaIntegers *, CettaEnd);
/* A / B rounded down or up, for a B that is neither 0 nor open. */
CettaEnd cetta_end_over(CettaIntegers *, CettaEnd a, CettaEnd b);
CettaEnd cetta_end_over_up(CettaIntegers *, CettaEnd a, CettaEnd b);
/* What the rounding down leaves: it has the sign of B. */
CettaEnd cetta_end_modulo(CettaIntegers *, CettaEnd a, CettaEnd b);
/* Not negative. */
CettaEnd cetta_end_divisor(CettaIntegers *, CettaEnd, CettaEnd);

typedef struct {
    CettaEnd low, high;
} CettaInterval;

/* The intervals of a set from below. Between two of them an integer is
 * missing, so a set has one form only. No function changes a set. If the
 * result is an argument, it is that argument itself. */
typedef struct {
    size_t count;
    CettaInterval at[];
} CettaIntegerSet;

extern const CettaIntegerSet *const cetta_no_integer, *const cetta_all_integers;

static inline bool cetta_set_is_empty(const CettaIntegerSet *s) {
    return !s->count;
}
/* The ends of a set that is not empty. */
static inline CettaEnd cetta_set_low(const CettaIntegerSet *s) {
    return s->at[0].low;
}
static inline CettaEnd cetta_set_high(const CettaIntegerSet *s) {
    return s->at[s->count - 1].high;
}
static inline bool cetta_set_is_single(const CettaIntegerSet *s) {
    return s->count == 1 && !cetta_end_compare(s->at[0].low, s->at[0].high);
}

/* Without an integer between LOW and HIGH it is empty. */
const CettaIntegerSet *cetta_set_interval(CettaIntegers *, CettaEnd low, CettaEnd high);
/* The union of any intervals, of which some can be empty. The array is sorted
 * in place. */
const CettaIntegerSet *cetta_set_of(CettaIntegers *, CettaInterval *, size_t count);
const CettaIntegerSet *cetta_set_copy(CettaIntegers *, const CettaIntegerSet *);
bool cetta_set_equal(const CettaIntegerSet *, const CettaIntegerSet *);
bool cetta_set_has(const CettaIntegerSet *, CettaEnd);
/* Whether some element is in the interval. */
bool cetta_set_meets(const CettaIntegerSet *, CettaInterval);
/* SUP if there is no end. */
CettaEnd cetta_set_size(CettaIntegers *, const CettaIntegerSet *);
/* The least element above A, or CETTA_SUP. A set without a least element has
 * none above CETTA_INF either. */
CettaEnd cetta_set_above(CettaIntegers *, const CettaIntegerSet *, CettaEnd a);

const CettaIntegerSet *cetta_set_meet(CettaIntegers *, const CettaIntegerSet *,
                                      const CettaIntegerSet *);
const CettaIntegerSet *cetta_set_join(CettaIntegers *, const CettaIntegerSet *,
                                      const CettaIntegerSet *);
/* All other integers. */
const CettaIntegerSet *cetta_set_rest(CettaIntegers *, const CettaIntegerSet *);
const CettaIntegerSet *cetta_set_without(CettaIntegers *, const CettaIntegerSet *, CettaEnd);
/* FACTOR*x + SHIFT for the x in the set, for a FACTOR that is not 0. Of each
 * interval only the ends are taken, so all of it counts if FACTOR is not 1
 * or -1. */
const CettaIntegerSet *cetta_set_image(CettaIntegers *, const CettaIntegerSet *,
                                       CettaEnd factor, CettaEnd shift);
/* The x for which FACTOR*x + SHIFT is in the set, exactly. */
const CettaIntegerSet *cetta_set_preimage(CettaIntegers *, const CettaIntegerSet *,
                                          CettaEnd factor, CettaEnd shift);

#endif
