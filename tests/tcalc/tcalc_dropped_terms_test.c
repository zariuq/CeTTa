/* Collections among the terms that are newer than a mark, against terms that are written out beside the table. Each term
 * that has to stay is afterwards the term that it was, with the same parts, and whoever makes it again gets it. All others
 * are gone, and can be made again. Full collections between them leave free numbers everywhere. */
#include "tcalc_binder.h"
#include "tcalc_digits.h"
#include "tcalc_pool.h"
#include "tcalc_records.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { MOST = 40000, PARTS = 4, ROUNDS = 260 };

typedef struct {
  TcKind kind;
  int64_t value; /* of an integer, an index or an operation */
  char text[24];
  uint32_t count, part[PARTS]; /* their places in the list, before its own */
  TcTerm term;                 /* zero if it is gone */
  bool newer, stays;
} written;

typedef struct {
  TcTermReader reader; /* first */
  uint64_t told;
} listener;

static written list[MOST];
static size_t written_terms;
static uint32_t place[4 * MOST]; /* of an entry in the list, counted from one, by what it says */
static TcTerms *terms;
static bool with_numbers;
static uint32_t digit[3]; /* zero, even, odd in the list */
static uint32_t number[MOST]; /* the entries that the table keeps as numbers */
static size_t numbers;
static uint64_t seed = 20261225;

static uint32_t draw(uint32_t below) {
  seed = seed * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
  return (uint32_t)((seed >> 33) % below);
}

#define REQUIRE(what) do { \
  if (!(what)) { fprintf(stderr, "tcalc_dropped_terms_test: line %d: %s\n", __LINE__, #what); exit(1); } \
} while (0)

/* The term of an entry whose parts are all there. */
static TcTerm build(const written *w) {
  TcTerm parts[PARTS];
  size_t length = strlen(w->text);
  switch (w->kind) {
  case TC_SYMBOL: return tc_symbol(terms, w->text, length);
  case TC_STRING: return tc_string(terms, w->text, length);
  case TC_BIG_INTEGER: return tc_number(terms, w->text, length);
  case TC_INTEGER: return tc_integer(terms, w->value);
  case TC_LOCAL: return tc_local(terms, (uint32_t)w->value);
  case TC_UNKNOWN: return tc_unknown(terms, (uint32_t)w->value);
  case TC_BINDING: return tc_binding(terms, w->value);
  default:
    for (uint32_t i = 0; i < w->count; ++i) parts[i] = list[w->part[i]].term;
    return tc_expression(terms, parts, w->count);
  }
}

static TcTerm make(uint32_t at, bool newer) {
  written *w = &list[at];
  if (w->term) return w->term;
  for (uint32_t i = 0; i < w->count; ++i) make(w->part[i], newer);
  w->term = build(w);
  REQUIRE(w->term);
  w->newer = newer;
  return w->term;
}

static bool same(const written *a, const written *b) {
  return a->kind == b->kind && a->value == b->value && a->count == b->count && !strcmp(a->text, b->text) &&
         !memcmp(a->part, b->part, a->count * sizeof *a->part);
}

/* What is drawn twice is in the list once. */
static uint32_t write(written w, bool newer) {
  uint64_t hash = (uint64_t)w.kind * 31 + (uint64_t)w.value;
  for (const char *c = w.text; *c; ++c) hash = hash * 131 + (uint8_t)*c;
  for (uint32_t i = 0; i < w.count; ++i) hash = (hash + w.part[i]) * UINT64_C(0x9e3779b97f4a7c15);
  size_t slot = (size_t)((hash ^ hash >> 31) % (4 * MOST));
  while (place[slot] && !same(&list[place[slot] - 1], &w)) slot = (slot + 1) % (4 * MOST);
  if (!place[slot]) {
    REQUIRE(written_terms < MOST);
    list[written_terms++] = w;
    place[slot] = (uint32_t)written_terms;
    if (tc_is_number(terms, make(place[slot] - 1, newer))) number[numbers++] = place[slot] - 1;
  }
  make(place[slot] - 1, newer);
  return place[slot] - 1;
}

static uint32_t some_term(void) {
  uint32_t near = written_terms < 200 ? (uint32_t)written_terms : 200;
  return draw(3) ? (uint32_t)written_terms - 1 - draw(near) : draw((uint32_t)written_terms);
}

static written draw_term(void) {
  static const int64_t operations[] = {TC_BINDER_LAMBDA, TC_BINDER_INDEX, TC_BINDER_APPLY, TC_BINDER_NAME};
  written w = {0};
  switch (draw(24)) {
  case 0: w.kind = TC_SYMBOL; break;
  case 1: w.kind = TC_STRING; break;
  case 2: w.kind = TC_BIG_INTEGER; break;
  case 3: w = (written){.kind = TC_INTEGER, .value = draw(5000)}; break;
  case 4: w = (written){.kind = draw(2) ? TC_LOCAL : TC_UNKNOWN, .value = draw(300)}; break;
  case 5: w = (written){.kind = TC_BINDING, .value = operations[draw(4)]}; break;
  default:
    w.kind = TC_EXPRESSION;
    w.count = draw(40) ? 1 + draw(PARTS) : 0;
    for (uint32_t i = 0; i < w.count; ++i) w.part[i] = some_term();
    if (with_numbers && !draw(3)) {
      w.count = 2;
      w.part[0] = digit[1 + draw(2)];
      if (draw(4)) w.part[1] = numbers && draw(8) ? number[numbers - 1 - draw(numbers < 50 ? (uint32_t)numbers : 50)] : digit[0];
    }
    return w;
  }
  if (w.kind == TC_SYMBOL || w.kind == TC_STRING) snprintf(w.text, sizeof w.text, "%.*s", (int)draw(9), "abcdefgh");
  if (w.kind == TC_SYMBOL || (w.kind == TC_STRING && w.text[0])) snprintf(w.text, sizeof w.text, "s%u", draw(4000));
  if (w.kind == TC_BIG_INTEGER) snprintf(w.text, sizeof w.text, "9%09u%09u%03u", draw(1000000000), draw(1000000000), draw(1000));
  return w;
}

static bool is_leaf_without_parts(const written *w) {
  return !w->count && !w->text[0];
}

/* Whether the term is kept as a number, and then without its half. */
static bool is_number(const written *w) { return tc_is_number(terms, w->term); }

/* All that these need, each with its parts. */
static void reach(uint32_t at) {
  written *w = &list[at];
  if (w->stays || !w->term) return;
  w->stays = true;
  for (uint32_t i = 0; i < w->count; ++i) if (!i || !is_number(w)) reach(w->part[i]);
}

typedef struct { const TcTerm *roots; size_t count; bool complete; } wanted;
static size_t retained; /* the table will take so many bytes, by what the last enumeration was told at its end */

static bool keep(TcRetainer *r, const void *data) {
  const wanted *of = data;
  for (size_t i = 0; i < of->count; ++i) if (!tc_retain_term(r, of->roots[i])) return false;
  retained = tc_retained_size(r);
  return of->complete;
}

/* Every term of the list that is there is what is written, and no two of them are one term. */
static void check_all(void) {
  static uint8_t seen[(MOST * 4) / 8];
  size_t there = 0, size = 0;
  memset(seen, 0, sizeof seen);
  for (uint32_t at = 0; at < written_terms; ++at) {
    const written *w = &list[at];
    REQUIRE(!w->term || (w->term < terms->nodes && terms->node[w->term].kind == w->kind));
  }
  for (uint32_t at = 0; at < written_terms; ++at) {
    written *w = &list[at];
    if (!w->term) continue;
    size_t length, before = tc_terms_live(terms);
    TcTerm term = w->term;
    REQUIRE(tc_kind(terms, term) == w->kind);
    if (tc_kind_has_bytes(w->kind)) {
      const char *bytes = tc_bytes(terms, term, &length);
      REQUIRE(length == strlen(w->text) && !memcmp(bytes, w->text, length));
      size += length;
    } else if (w->kind == TC_EXPRESSION) {
      REQUIRE(tc_length(terms, term) == w->count);
      for (uint32_t i = 0; i < w->count; ++i) {
        TcTerm part = tc_item(terms, term, i);
        if (!list[w->part[i]].term && is_number(w)) list[w->part[i]].term = part, list[w->part[i]].newer = true;
        REQUIRE(part == list[w->part[i]].term);
      }
      size += w->count * sizeof(TcTerm);
    }
    REQUIRE(build(w) == term);
    if (!with_numbers) REQUIRE(tc_terms_live(terms) == before);
    REQUIRE(term / 8 < sizeof seen && !(seen[term / 8] >> term % 8 & 1));
    seen[term / 8] |= (uint8_t)(1u << term % 8);
    ++there;
  }
  if (with_numbers) return;
  REQUIRE(tc_terms_live(terms) == there);
  REQUIRE(tc_terms_size(terms) == there * sizeof(TcNode) + size);
}

/* The roots that are drawn one in so many, or none for zero, and what has to stay for them. */
static size_t draw_roots(TcTerm *roots, uint32_t one_in, bool all_of_them) {
  size_t count = 0;
  for (uint32_t at = 0; at < written_terms; ++at) list[at].stays = false;
  for (uint32_t at = 0; at < written_terms; ++at) {
    if (!list[at].term) continue;
    bool older = !all_of_them && !list[at].newer;
    if (older) reach(at);
    else if (one_in && !draw(one_in)) {
      roots[count++] = list[at].term;
      reach(at);
    }
  }
  return count;
}

static void heard(TcTermReader *reader) { ++((listener *)reader)->told; }

static void collections(void) {
  static TcTerm roots[MOST];
  static const uint32_t rates[] = {0, 1, 2, 30, 900};
  static const uint32_t sizes[] = {1, 3, 40, 600, 2500};
  listener ear = {0};
  uint64_t done = 0;
  written_terms = numbers = 0;
  memset(place, 0, sizeof place);
  terms = tc_terms_new();
  REQUIRE(terms);
  tc_add_reader(terms, &ear.reader, heard);
  write((written){.kind = TC_SYMBOL, .text = "first"}, false);
  if (with_numbers) {
    /* the constructors stay also where nobody else needs them */
    TcTermsMark before = tc_terms_mark(terms);
    digit[0] = write((written){.kind = TC_SYMBOL, .text = "zero"}, false);
    digit[1] = write((written){.kind = TC_SYMBOL, .text = "even"}, false);
    digit[2] = write((written){.kind = TC_SYMBOL, .text = "odd"}, false);
    REQUIRE(tc_digits_declare(terms, list[digit[0]].term, list[digit[1]].term, list[digit[2]].term));
    REQUIRE(tc_terms_collect_new(terms, &before, keep, &(wanted){.complete = true}) && ear.told == ++done);
    REQUIRE(tc_terms_size(terms) == retained);
    check_all();
  }
  for (unsigned round = 0; round < ROUNDS && written_terms + 6000 < MOST; ++round) {
    for (uint32_t more = draw(sizes[draw(5)]); more; --more) write(draw_term(), false);
    for (uint32_t at = 0; at < written_terms; ++at) list[at].newer = false;
    TcTermsMark mark = tc_terms_mark(terms);
    wanted of = {.roots = roots};
    for (uint32_t again = 1 + draw(3); again && written_terms + 3000 < MOST; --again) {
      for (uint32_t more = draw(sizes[draw(5)]); more; --more) {
        if (draw(4)) write(draw_term(), true);
        else make(draw((uint32_t)written_terms), true);
      }
      of = (wanted){.roots = roots, .count = draw_roots(roots, rates[draw(5)], false)};
      if (!draw(3)) {
        REQUIRE(!tc_terms_collect_new(terms, &mark, keep, &of) && ear.told == done);
        check_all();
      }
      of.complete = true;
      /* looking at the half of a number has made terms */
      if (with_numbers) of.count = draw_roots(roots, rates[draw(5)], false);
      REQUIRE(tc_terms_collect_new(terms, &mark, keep, &of) && ear.told == ++done && tc_terms_size(terms) == retained);
      for (uint32_t at = 0; at < written_terms; ++at) {
        written *w = &list[at];
        if (w->stays || !w->term) continue;
        w->term = 0;
        if (is_leaf_without_parts(w)) make(at, true); /* the table can still have it */
      }
      check_all();
    }
    if (draw(4)) continue;
    of.count = draw_roots(roots, 1 + draw(6), true);
    for (int i = 0; with_numbers && i < 3; ++i) reach(digit[i]);
    REQUIRE(tc_terms_collect_from(terms, 1, keep, &of) && ear.told == ++done && tc_terms_size(terms) == retained);
    REQUIRE(!tc_terms_collect_new(terms, &mark, keep, &of) && ear.told == done); /* a mark is not good any more after this */
    for (uint32_t at = 0; at < written_terms; ++at) if (!list[at].stays) list[at].term = 0;
    check_all();
  }
  tc_remove_reader(terms, &ear.reader);
  tc_terms_free(terms);
}

/* Reusing discarded binder IDs for ordinary data must not cancel an
 * application. Recreating the real binders must still cancel it. */
static void reused_heads(void) {
  TcTerms *table = tc_terms_new();
  REQUIRE(table);
  TcTerm x = tc_symbol(table, "x", 1);
  TcTermsMark before = tc_terms_mark(table);
  TcTerm quote = tc_binding(table, TC_QUOTE), drop = tc_binding(table, TC_ACTIVATE);
  const wanted none = {.complete = true};
  REQUIRE(tc_terms_collect_new(table, &before, keep, &none));
  TcTerm f = tc_symbol(table, "f", 1), g = tc_symbol(table, "g", 1);
  REQUIRE(f == quote && g == drop);
  TcTerm inner = tc_expression(table, (TcTerm[]){g, x}, 2);
  TcTerm outer = tc_expression(table, (TcTerm[]){f, inner}, 2);
  REQUIRE(outer && outer != x && tc_length(table, outer) == 2);
  REQUIRE(tc_item(table, outer, 0) == f && tc_item(table, outer, 1) == inner);
  TcTerm frozen = tc_binding_form(table, TC_QUOTE, &x, 1);
  REQUIRE(frozen && tc_binding_form(table, TC_ACTIVATE, &frozen, 1) == x);
  tc_terms_free(table);
}

int main(void) {
  reused_heads();
  for (int k = 0; k < 6; ++k) {
    with_numbers = k % 2;
    collections();
  }
  printf("PASS: what a collection among new terms has to keep stays as it was, and nothing else does\n");
  return 0;
}
