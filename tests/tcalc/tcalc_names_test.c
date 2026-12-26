/* The names of terms, their ranks and back, against names that are written out as bits. First few terms among many have
 * a name, then most of them. The table of terms grows all the time, and many terms are first asked for as a part. At last
 * it drops terms again and again, and new ones with other names get their numbers. */
#include "tcalc_binder.h"
#include "tcalc_names.h"
#include "tcalc_pool.h"
#include "tcalc_records.h"

#include <stdio.h>
#include <stdlib.h>

enum { NAMES = 12, WITHOUT = 60000, FEW = 300, MANY = 200000, TIMES = 5 };

typedef struct { TcTerm term; uint32_t names; } known;

static TcTerms *terms;
static TcNumbers *numbers;
static TcNames *names;
static const uint32_t number[NAMES] = {0, 1, 2, 3, 5, 8, 64, 65, 1000, 70000, 4000000, UINT32_MAX - 1};
static uint64_t seed = 20261225;

static uint32_t draw(uint32_t below) {
  seed = seed * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
  return (uint32_t)((seed >> 33) % below);
}

#define REQUIRE(what) do { \
  if (!(what)) { fprintf(stderr, "tcalc_names_test: line %d: %s\n", __LINE__, #what); exit(1); } \
} while (0)

static bool below_all(uint32_t name, void *data) {
  *(uint32_t *)data |= 1u << 31;
  return name < number[NAMES / 2];
}

static void check(known k) {
  TcNumberSet set = tc_names_of(names, k.term);
  uint32_t count = 0, before = 0, after = 0, visited = 0;
  for (uint32_t i = 0; i < NAMES; ++i) {
    bool has = k.names >> i & 1;
    REQUIRE(tc_numbers_has(numbers, set, number[i]) == has);
    count += has;
    if (i < NAMES / 2) before |= has;
    else after |= has;
  }
  REQUIRE(tc_numbers_count(numbers, set) == count);
  REQUIRE(tc_names_before(names, k.term, number[NAMES / 2]) == !after);
  REQUIRE(tc_names_visit(names, k.term, 0, below_all, &visited) == !after && !visited == !count);
  TcTerm ranked = tc_names_ranked(names, set, k.term);
  REQUIRE(ranked && tc_names_before(names, ranked, count));
  REQUIRE(tc_numbers_count(numbers, tc_names_of(names, ranked)) == count);
  REQUIRE(tc_names_placed(names, set, ranked) == k.term);
}

/* So many new terms, each over one to three others. One in so many of the parts has names. */
static size_t make(known *made, size_t count, size_t more, uint32_t one_in) {
  char text[16];
  int length = snprintf(text, sizeof text, "f%u", one_in);
  TcTerm head = tc_symbol(terms, text, (size_t)length);
  for (size_t end = count + more; count < end; ++count) {
    TcTerm parts[4] = {head};
    uint32_t arity = 1 + draw(3), bits = 0;
    for (uint32_t i = 1; i <= arity; ++i) {
      uint32_t near = count < 1000 ? (uint32_t)count : 1000;
      known part = draw(one_in) ? made[NAMES + draw((uint32_t)count - NAMES)] : i == 1 ? made[draw(NAMES)] : made[count - 1 - draw(near)];
      parts[i] = part.term;
      bits |= part.names;
    }
    made[count] = (known){tc_expression(terms, parts, arity + 1), bits};
    REQUIRE(made[count].term);
    if (!draw(5)) check(made[count]);
  }
  return count;
}

typedef struct { const known *made; size_t count; } list;

/* The names themselves, and a third of the others. */
static bool keep_some(TcRetainer *kept, const void *data) {
  const list *all = data;
  for (size_t i = 0; i < all->count; ++i)
    if ((i <= NAMES || !draw(3)) && !tc_retain_term(kept, all->made[i].term)) return false;
  return true;
}

/* So many are still there, with the parts of those that were kept. */
static size_t drop(known *made, size_t count) {
  size_t there = 0;
  REQUIRE(tc_terms_collect_from(terms, 1, keep_some, &(list){made, count}));
  for (size_t i = 0; i < count; ++i)
    if (made[i].term < terms->nodes && terms->node[made[i].term].kind != TC_RECYCLED_NODE) made[there++] = made[i];
  return there;
}

int main(void) {
  terms = tc_terms_new();
  numbers = tc_numbers_new();
  names = tc_names_new(terms, numbers);
  known *made = malloc((NAMES + 1 + WITHOUT + FEW + MANY) * sizeof *made);
  REQUIRE(terms && numbers && names && made);
  size_t count = 0;
  for (; count < NAMES; ++count) {
    TcTerm written = tc_integer(terms, number[count]);
    made[count] = (known){tc_binding_form(terms, TC_BINDER_NAME, &written, 1), 1u << count};
    REQUIRE(made[count].term);
  }
  made[count++] = (known){tc_symbol(terms, "c", 1), 0};
  for (size_t end = count + WITHOUT; count < end; ++count) {
    TcTerm parts[] = {made[NAMES].term, tc_integer(terms, (int64_t)count)};
    made[count] = (known){tc_expression(terms, parts, 2), 0};
    REQUIRE(made[count].term);
  }
  count = make(made, count, FEW, 40);
  for (size_t i = 0; i < count; ++i) if (made[i].names || !draw(100)) check(made[i]);
  count = make(made, count, MANY, 2);
  for (size_t i = 0; i < count; ++i) if (!draw(3)) check(made[i]);
  size_t some = 0, all = count;
  for (size_t i = 0; i < count; ++i) some += made[i].names != 0;
  for (int time = 0; time < TIMES; ++time) {
    size_t before = count;
    count = drop(made, count);
    REQUIRE(count < before);
    count = make(made, count, (before - count) / 2, 2 + (uint32_t)time);
    for (size_t i = 0; i < count; ++i) if (!draw(3)) check(made[i]);
  }
  printf("PASS: the names of %zu terms, %zu of them with names, their ranks and back, also of new ones in the place of others\n", all, some);
  free(made);
  tc_names_free(names);
  tc_numbers_free(numbers);
  tc_terms_free(terms);
}
