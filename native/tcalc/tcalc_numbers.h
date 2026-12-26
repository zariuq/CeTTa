#ifndef CETTA_TCALC_NUMBERS_H
#define CETTA_TCALC_NUMBERS_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Sets of numbers as values. Equal sets of a table are one value, so two sets
 * are compared by comparing two words, and what follows from a set can be
 * remembered under its value. A set is a trie on the leading bits with 64
 * numbers in a leaf. Sets share their equal parts: a set with one number more
 * costs a path of at most 27 nodes, and an operation on two sets does not look
 * into a part that both have. A value lasts until its table is freed. */
typedef struct TcNumbers TcNumbers;
typedef uint32_t TcNumberSet; /* zero is the empty set */

/* A table of sets that the program cannot do without: it ends when there is no
 * memory for one. */
TcNumbers *tc_numbers_new(void);
/* A table for notes, NULL without memory. When there is no memory for a set,
 * the operation gives the empty one and the table has failed: none of its sets
 * is to be used from then on. */
TcNumbers *tc_numbers_for_notes(void);
bool tc_numbers_failed(const TcNumbers *table);
void tc_numbers_free(TcNumbers *table);

TcNumberSet tc_numbers_add(TcNumbers *table, TcNumberSet set, uint32_t number);
/* The set of these numbers, of which each is larger than the one before. */
TcNumberSet tc_numbers_of(TcNumbers *table, const uint32_t *numbers, size_t count);
TcNumberSet tc_numbers_union(TcNumbers *table, TcNumberSet a, TcNumberSet b);
TcNumberSet tc_numbers_common(TcNumbers *table, TcNumberSet a, TcNumberSet b);
/* The numbers of a that b does not have. */
TcNumberSet tc_numbers_without(TcNumbers *table, TcNumberSet a, TcNumberSet b);
/* The numbers of a that the set b of another table has, too. */
TcNumberSet tc_numbers_shared(TcNumbers *table, TcNumberSet a, const TcNumbers *other, TcNumberSet b);
/* The numbers of the set below this one. */
TcNumberSet tc_numbers_below(TcNumbers *table, TcNumberSet set, uint32_t number);

bool tc_numbers_has(const TcNumbers *table, TcNumberSet set, uint32_t number);
/* Whether b has every number of a. */
bool tc_numbers_within(const TcNumbers *table, TcNumberSet a, TcNumberSet b);
uint32_t tc_numbers_count(const TcNumbers *table, TcNumberSet set);
/* How many numbers of the set are below this one. */
uint32_t tc_numbers_rank(const TcNumbers *table, TcNumberSet set, uint32_t number);
/* The number of this rank, which is less than the count of the set. */
uint32_t tc_numbers_at(const TcNumbers *table, TcNumberSet set, uint32_t rank);
/* The number behind the largest one of the set, or zero for the empty set. */
uint64_t tc_numbers_end(const TcNumbers *table, TcNumberSet set);
/* The first number from `from` on that the set does not have. UINT32_MAX if it
 * has all of them. */
uint32_t tc_numbers_gap(const TcNumbers *table, TcNumberSet set, uint32_t from);

/* The place of the lowest bit of a word that is not zero. */
static inline unsigned tc_low_bit(uint64_t bits) {
#if defined(__GNUC__)
  return (unsigned)__builtin_ctzll(bits);
#else
  unsigned n = 0;
  for (; !(bits & 1); bits >>= 1) ++n;
  return n;
#endif
}

/* The numbers of a set as the bits of an array: the number 64 * i + j is bit j of the word i. */
void tc_numbers_put(const TcNumbers *table, TcNumberSet set, uint64_t *words);
/* Whether the array has all of them. If not, `missing` is the first one that it does not have. */
bool tc_numbers_covered(const TcNumbers *table, TcNumberSet set, const uint64_t *words, uint32_t *missing);
/* The set of the numbers in the first `count` words. */
TcNumberSet tc_numbers_from(TcNumbers *table, const uint64_t *words, size_t count);

/* A walk through a set in its order, with up to 64 numbers in a step: bit i of
 * `bits` stands for the number 64 * word + i. */
typedef struct {
  TcNumberSet left[27]; /* the parts that are left, the next one last */
  uint32_t count, word;
  uint64_t bits;
} TcNumbersWalk;

TcNumbersWalk tc_numbers_walk(TcNumberSet set);
/* Take the next step. False at the end. */
bool tc_numbers_step(const TcNumbers *table, TcNumbersWalk *walk);

#endif
