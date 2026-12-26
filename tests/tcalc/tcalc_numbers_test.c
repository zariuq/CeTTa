/* Sets of numbers against sets written out as an array of truth values. The
 * numbers lie close together, at the borders of the parts of a trie, far apart
 * and at the end of the range. */
#include "tcalc_numbers.h"

#include <stdio.h>
#include <stdlib.h>

enum { NUMBERS = 420, SETS = 48 };

typedef struct {
  bool in[NUMBERS];
  TcNumberSet value;
  TcNumberSet beside; /* the same set in a second table */
} known_set;

static uint32_t number[NUMBERS]; /* increasing */
static known_set set[SETS];
static TcNumbers *table, *second;
static uint64_t seed = 20261223;

static uint32_t draw(uint32_t below) {
  seed = seed * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
  return (uint32_t)((seed >> 33) % below);
}

#define REQUIRE(what) do { \
  if (!(what)) { fprintf(stderr, "tcalc_numbers_test: line %d: %s\n", __LINE__, #what); exit(1); } \
} while (0)

static void make_numbers(void) {
  size_t n = 0;
  for (uint32_t i = 0; i < 260; ++i) number[n++] = i;
  for (uint32_t bit = 9; bit < 32; ++bit)
    for (uint32_t i = 0; i < 4; ++i) number[n++] = (UINT32_C(1) << bit) - 2 + i;
  while (n < NUMBERS) {
    number[n] = UINT32_MAX - (uint32_t)(NUMBERS - 1 - n);
    ++n;
  }
  for (size_t i = 1; i < NUMBERS; ++i) REQUIRE(number[i - 1] < number[i]);
}

/* The numbers in some order, so that equal sets are made in different ways. */
static void make_set(known_set *s, uint32_t density) {
  uint32_t order[NUMBERS];
  for (uint32_t i = 0; i < NUMBERS; ++i) order[i] = i;
  s->value = 0;
  for (uint32_t i = 0; i < NUMBERS; ++i) {
    uint32_t j = i + draw(NUMBERS - i), at = order[j];
    order[j] = order[i];
    s->in[at] = draw(100) < density;
    if (s->in[at]) s->value = tc_numbers_add(table, s->value, number[at]);
  }
}

/* The set of the array, made at once. */
static TcNumberSet value_in(TcNumbers *numbers, const bool *in) {
  uint32_t list[NUMBERS], count = 0;
  for (uint32_t i = 0; i < NUMBERS; ++i)
    if (in[i]) list[count++] = number[i];
  return tc_numbers_of(numbers, list, count);
}

static TcNumberSet value_of(const bool *in) { return value_in(table, in); }

static void check_set(const known_set *s) {
  uint32_t count = 0, gap = 0, after = draw(NUMBERS), behind = number[after];
  REQUIRE(value_of(s->in) == s->value);
  for (uint32_t i = 0; i < NUMBERS; ++i) {
    REQUIRE(tc_numbers_has(table, s->value, number[i]) == s->in[i]);
    REQUIRE(tc_numbers_rank(table, s->value, number[i]) == count);
    if (s->in[i]) {
      REQUIRE(tc_numbers_at(table, s->value, count) == number[i]);
      ++count;
      if (gap == number[i] && gap < UINT32_MAX) ++gap;
      if (i >= after && behind == number[i] && behind < UINT32_MAX) ++behind;
    }
  }
  REQUIRE(tc_numbers_count(table, s->value) == count);
  REQUIRE(tc_numbers_end(table, s->value) == (count ? (uint64_t)tc_numbers_at(table, s->value, count - 1) + 1 : 0));
  uint32_t rank = 0;
  for (TcNumbersWalk walk = tc_numbers_walk(s->value); tc_numbers_step(table, &walk);) {
    REQUIRE(walk.bits);
    for (; walk.bits; walk.bits &= walk.bits - 1)
      REQUIRE(tc_numbers_at(table, s->value, rank++) == walk.word * 64 + tc_low_bit(walk.bits));
  }
  REQUIRE(rank == count);
  REQUIRE(tc_numbers_gap(table, s->value, 0) == gap);
  REQUIRE(tc_numbers_gap(table, s->value, number[after]) == behind);
  REQUIRE(!tc_numbers_has(table, s->value, 300) && !tc_numbers_has(table, s->value, 1u << 30 | 12345));
  uint32_t cut = draw(NUMBERS);
  bool below[NUMBERS];
  for (uint32_t i = 0; i < NUMBERS; ++i) below[i] = s->in[i] && i < cut;
  REQUIRE(tc_numbers_below(table, s->value, number[cut]) == value_of(below));
}

/* The numbers of a set that have room in a few words, as bits. */
static void check_words(const known_set *a, const known_set *b) {
  enum { WORDS = 17 };
  uint64_t words[WORDS] = {0};
  uint32_t first = UINT32_MAX, missing = UINT32_MAX;
  TcNumberSet low = tc_numbers_below(table, a->value, 64 * WORDS), other = tc_numbers_below(table, b->value, 64 * WORDS);
  tc_numbers_put(table, low, words);
  for (uint32_t i = NUMBERS; i--;) {
    if (number[i] >= 64 * WORDS) continue;
    REQUIRE((words[number[i] / 64] >> number[i] % 64 & 1) == a->in[i]);
    if (b->in[i] && !a->in[i]) first = number[i];
  }
  REQUIRE(tc_numbers_from(table, words, WORDS) == low);
  REQUIRE(tc_numbers_covered(table, other, words, &missing) == (first == UINT32_MAX) && missing == first);
  tc_numbers_put(table, other, words);
  REQUIRE(tc_numbers_from(table, words, WORDS) == tc_numbers_union(table, low, other));
}

static void check_pair(const known_set *a, const known_set *b) {
  bool both[NUMBERS], either[NUMBERS], only[NUMBERS], within = true, equal = true;
  for (uint32_t i = 0; i < NUMBERS; ++i) {
    both[i] = a->in[i] && b->in[i];
    either[i] = a->in[i] || b->in[i];
    only[i] = a->in[i] && !b->in[i];
    within &= !only[i];
    equal &= a->in[i] == b->in[i];
  }
  TcNumberSet common = tc_numbers_common(table, a->value, b->value);
  TcNumberSet all = tc_numbers_union(table, a->value, b->value);
  REQUIRE(common == value_of(both));
  REQUIRE(all == value_of(either));
  REQUIRE(tc_numbers_without(table, a->value, b->value) == value_of(only));
  REQUIRE(tc_numbers_within(table, a->value, b->value) == within);
  REQUIRE(tc_numbers_within(table, common, a->value) && tc_numbers_within(table, a->value, all));
  REQUIRE((a->value == b->value) == equal);
  REQUIRE(tc_numbers_shared(table, a->value, second, b->beside) == common);
  check_words(a, b);
}

int main(void) {
  make_numbers();
  for (int round = 0; round < 6; ++round) {
    table = tc_numbers_new();
    second = tc_numbers_new();
    for (int i = 0; i < SETS; ++i) {
      const uint32_t density[] = {0, 1, 3, 20, 50, 97, 100};
      make_set(&set[i], density[(uint32_t)i % (sizeof density / sizeof *density)]);
    }
    /* some that are nearly one of the others */
    for (int i = 0; i < SETS / 4; ++i) {
      uint32_t at = draw(NUMBERS);
      set[i] = set[SETS - 1 - i];
      set[i].in[at] = true;
      set[i].value = tc_numbers_add(table, set[i].value, number[at]);
    }
    /* made in the opposite order, so a set has other values in the second table */
    for (int i = SETS; i--;) set[i].beside = value_in(second, set[i].in);
    for (int i = 0; i < SETS; ++i) check_set(&set[i]);
    for (int i = 0; i < SETS; ++i)
      for (int j = 0; j < SETS; ++j) check_pair(&set[i], &set[j]);
    tc_numbers_free(table);
    tc_numbers_free(second);
  }
  puts("PASS sets of numbers");
  return 0;
}
