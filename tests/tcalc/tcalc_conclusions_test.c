/* Conclusions that are found by a part of what they say. Each of them has to
 * be found for every question that is an instance of it, also when parts of
 * the question are unknown, in the order in which they were added. What is
 * said about one constructor among many does not come to the others. */
#include "tcalc_conclusions.h"
#include "tcalc_solver.h"
#include "tcalc_records.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { CONCLUSIONS = 600, JUDGMENTS = 3, UNKNOWNS = 4, ROUNDS = 12 };

static tr_ctx *ctx;
static uint64_t seed = 20261224;

static uint32_t draw(uint32_t below) {
  seed = seed * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
  return (uint32_t)((seed >> 33) % below);
}

#define REQUIRE(what) do { \
  if (!(what)) { fprintf(stderr, "tcalc_conclusions_test: line %d: %s\n", __LINE__, #what); exit(1); } \
} while (0)

static tr_term apply(const char *operation, uint32_t arity, const tr_term *arguments) {
  return tr_app(ctx, tr_symbol(ctx, operation, arity), arguments);
}

static tr_term text(char letter) { return tr_string(ctx, &letter, 1); }

/* A text or a symbol. A tuple that begins with a symbol has its name in the table. */
static tr_term word(char letter) { return draw(2) ? text(letter) : tr_const(ctx, (char[]){letter, 0}); }

/* (group A B) is a collection, whose members can change their places, and the
 * value of (@apply F X) can be any term. */
static bool keeps_places(const TcTerms *terms, TcTerm name) {
  size_t length;
  const char *bytes = tc_bytes(terms, name, &length);
  return !tr_own_name(bytes, length) && (length != 5 || memcmp(bytes, "group", 5));
}

static TcHead head_of(const void *owner, const TcTerms *terms, TcTerm term, bool whole) {
  (void)owner;
  return tc_operation_head(terms, term, whole, keeps_places);
}

static tr_term term(uint32_t depth, bool open) {
  tr_term part[3];
  switch (depth ? draw(open ? 8 : 5) : 0) {
  case 1:
    part[0] = word((char)('f' + draw(3)));
    part[1] = term(depth - 1, open);
    part[2] = term(depth - 1, open);
    return apply(TR_TUPLE, 3, part);
  case 2:
    part[0] = term(depth - 1, open);
    return apply("next", 1, part);
  case 3:
    part[0] = term(depth - 1, open);
    part[1] = term(depth - 1, open);
    return apply("group", 2, part);
  case 4:
    part[0] = word('n');
    return apply(TR_TUPLE, 1, part);
  case 5:
  case 6:
    return tr_local(ctx, draw(UNKNOWNS));
  case 7:
    part[0] = tr_local(ctx, draw(UNKNOWNS));
    part[1] = term(depth - 1, open);
    return apply("@apply", 2, part);
  default:
    return text((char)('a' + draw(5)));
  }
}

/* An instance of the term: a value for each unknown, any term for an
 * application of one, and the members of a group with unknowns in some order.
 * One without unknowns is in canonical form in both terms. */
static tr_term instance(tr_term t, const tr_term *values) {
  uint32_t names;
  if (tr_term_closed_scope(ctx, t, &names)) return t;
  if (tr_term_kind(ctx, t) == TR_LOCAL) return values[tr_term_index(ctx, t)];
  if (tr_term_kind(ctx, t) != TR_APP) return t;
  const char *name = tr_symbol_name(ctx, tr_term_symbol(ctx, t));
  if (tr_own_operation(name)) return term(2, false);
  uint32_t arity = tr_term_arity(ctx, t);
  tr_term part[4];
  for (uint32_t i = 0; i < arity; ++i) part[i] = instance(tr_term_arg(ctx, t, i), values);
  if (!strcmp(name, "group") && draw(2)) {
    tr_term first = part[0];
    part[0] = part[1];
    part[1] = first;
  }
  return apply(name, arity, part);
}

/* The term with some of its parts unknown. */
static tr_term with_gaps(tr_term t, uint32_t one_in) {
  if (!draw(one_in)) return tr_local(ctx, draw(UNKNOWNS));
  if (tr_term_kind(ctx, t) != TR_APP) return t;
  tr_term part[4];
  uint32_t arity = tr_term_arity(ctx, t);
  for (uint32_t i = 0; i < arity; ++i) part[i] = with_gaps(tr_term_arg(ctx, t, i), one_in);
  return tr_app(ctx, tr_term_symbol(ctx, t), part);
}

static tr_term inputs(bool open) {
  tr_term part[2] = {term(3, open), term(3, open)};
  return apply("arguments", 2, part);
}

typedef struct { uint32_t judgment; tr_term input; size_t number; } conclusion;

static bool found(TcConclusions *index, uint32_t judgment, tr_term question, size_t number) {
  size_t at = 0, next;
  bool seen = false;
  while ((next = tc_conclusions_next(index, judgment, question, at))) {
    REQUIRE(next > at);
    seen |= next == number;
    at = next;
  }
  return seen;
}

static void instances_are_found(bool at_once) {
  TcConclusions *index = tc_conclusions_new(tr_ctx_table(ctx), head_of, NULL, at_once);
  conclusion *said = calloc(CONCLUSIONS, sizeof *said);
  REQUIRE(index && said);
  size_t number = 40;
  for (size_t i = 0; i < CONCLUSIONS; ++i) {
    number += 1 + draw(3);
    said[i] = (conclusion){draw(JUDGMENTS), inputs(draw(4) != 0), number};
    REQUIRE(tc_conclusions_add(index, said[i].judgment, said[i].input, number));
  }
  for (uint32_t round = 0; round < ROUNDS; ++round) {
    for (size_t i = 0; i < CONCLUSIONS; ++i) {
      tr_term values[UNKNOWNS];
      for (uint32_t k = 0; k < UNKNOWNS; ++k) values[k] = term(2, false);
      tr_term question = instance(said[i].input, values);
      REQUIRE(found(index, said[i].judgment, question, said[i].number));
      REQUIRE(found(index, said[i].judgment, with_gaps(question, 3 + draw(20)), said[i].number));
      REQUIRE(found(index, said[i].judgment, TR_NONE, said[i].number));
      REQUIRE(!found(index, said[i].judgment + 1, question, said[i].number) || said[i].judgment + 1 < JUDGMENTS);
    }
  }
  tc_conclusions_free(index);
  free(said);
}

/* The sort of a constant is one of few, and the constant is new. */
static tr_term about_constant(uint32_t constant, tr_term argument) {
  char name[16];
  int length = snprintf(name, sizeof name, "c%" PRIu32, constant);
  tr_term sort[] = {text('F'), argument, tr_const(ctx, "prop")};
  tr_term value[] = {constant % 2 ? tr_const(ctx, name) : tr_string(ctx, name, (size_t)length), argument};
  tr_term part[] = {apply(TR_TUPLE, 3, sort), apply(TR_TUPLE, 2, value)};
  return apply("arguments", 2, part);
}

static size_t candidates(TcConclusions *index, tr_term question) {
  size_t count = 0;
  for (size_t at = 0; (at = tc_conclusions_next(index, 0, question, at));) ++count;
  return count;
}

static void others_are_left_out(uint32_t constants, bool at_once) {
  TcConclusions *index = tc_conclusions_new(tr_ctx_table(ctx), head_of, NULL, at_once);
  REQUIRE(index);
  for (uint32_t i = 0; i < constants; ++i)
    REQUIRE(tc_conclusions_add(index, 0, about_constant(i, tr_local(ctx, 0)), i + 1));
  size_t most = 0;
  for (uint32_t i = 0; i < constants; ++i) {
    tr_term question = about_constant(i, text((char)('a' + draw(5))));
    REQUIRE(found(index, 0, question, i + 1));
    size_t count = candidates(index, question);
    if (count > most) most = count;
  }
  REQUIRE(most <= 3);
  REQUIRE(candidates(index, about_constant(constants, text('a'))) <= 2);
  tc_conclusions_free(index);
}

/* Search through a symbolic head and a tuple inside it. Half of the
 * candidates live in a frozen prefix and half in its local overlay. */
static void mixed_rows(bool compact) {
  TcTerms *base = tc_terms_new_compact(compact);
  REQUIRE(base && tc_terms_enable_inline_small(base));
  TcTerm h = tc_symbol(base, "item", 4), xs[96];
  for (size_t i = 0; i < 48; ++i) {
    TcTerm n = tc_integer(base, i);
    xs[i] = tc_expression(base, (TcTerm[]){h, tc_expression(base, (TcTerm[]){n, n}, 2)}, 2);
  }
  TcTerms *terms = tc_terms_new_overlay(base);
  REQUIRE(terms);
  TcConclusions *index = tc_conclusions_new(terms, head_of, NULL, true);
  REQUIRE(index);
  for (size_t i = 0; i < 96; ++i) {
    if (i >= 48) {
      TcTerm n = tc_integer(terms, i);
      xs[i] = tc_expression(terms, (TcTerm[]){h, tc_expression(terms, (TcTerm[]){n, n}, 2)}, 2);
    }
    REQUIRE(xs[i] && tc_conclusions_add(index, 0, xs[i], i + 1));
  }
  for (size_t i = 0; i < 96; ++i) {
    REQUIRE(found(index, 0, xs[i], i + 1));
    REQUIRE(candidates(index, xs[i]) <= 3);
  }
  tc_conclusions_free(index);
  tc_terms_free(terms);
  tc_terms_free(base);
}

int main(void) {
  mixed_rows(false);
  mixed_rows(true);
  ctx = tr_ctx_new();
  REQUIRE(ctx);
  for (int at_once = 0; at_once < 2; ++at_once) {
    instances_are_found(at_once);
    others_are_left_out(10, at_once);
    others_are_left_out(3000, at_once);
  }
  tr_ctx_free(ctx);
  puts("PASS: conclusions are found by a part of what they say");
  return 0;
}
