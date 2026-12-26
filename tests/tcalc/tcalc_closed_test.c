/* Schemes and closed terms (tcalc_closed.c) against the solver.
 *
 * A scheme and values for its variables are drawn at random. The term is an instance of the scheme, or one with a
 * part changed, or any term. The solver opens the variables as unknowns, each with the names that it can have, and is
 * told that the opened scheme is the term. What it decides, the match has to decide in the same way:
 *   YES   the solver finds the same values,
 *   NO    the solver refuses the equation,
 *   OPEN  is allowed only where the scheme or a value has something that the operations do not read.
 * A fill has to be the term that the solver writes out for the scheme under the same values.
 *
 *   tcalc_closed_test [ROUNDS] [SEED] */
#include "tcalc_closed.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { VARIABLES = 4, OPENED = 3, QUESTION_NAMES = 3, BINDERS = 4 };

#define REQUIRE(what) do { \
  if (!(what)) { fprintf(stderr, "tcalc_closed_test: line %d: %s (round %ld)\n", __LINE__, #what, round_number); exit(1); } \
} while (0)

static long round_number;
static uint64_t seed = 20261224;

static uint32_t draw(uint32_t below) {
  seed = seed * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
  return (uint32_t)((seed >> 33) % below);
}

static tr_ctx *terms;

/* The names of the question are 0, 1, 2 and those that the inference opens 3, 4, 5. */
typedef struct {
  uint32_t arity[VARIABLES]; /* of a variable, where every place has the same number of arguments */
  uint32_t depths[VARIABLES], parents[OPENED];
  bool one_arity, chain;
} setting;

static setting now;

static bool sees(uint32_t variable, uint32_t name) {
  uint32_t at = now.depths[variable];
  while (at && at != name + 1) at = now.chain ? at - 1 : now.parents[at - 1];
  return at != 0;
}

static tr_term operation(const char *name, uint32_t count, const tr_term *parts) {
  return tr_app(terms, tr_symbol(terms, name, count), parts);
}

static tr_term constant(void) {
  static const char *const names[] = {"a", "b", "c"};
  return draw(5) ? tr_const(terms, names[draw(3)]) : tr_code(terms, draw(3));
}

/* A term below some binders. With `variables` it is a scheme: it has variables and the opened names as fresh terms.
 * Otherwise it is a term of a value, with the names that `variable` sees, or all of them (VARIABLES). */
static tr_term drawn(uint32_t size, uint32_t binders, bool scheme, uint32_t variable);

static tr_term name_for(bool scheme, uint32_t variable) {
  uint32_t name = draw(QUESTION_NAMES + OPENED);
  if (name < QUESTION_NAMES) return scheme ? constant() : tr_name(terms, name);
  name -= QUESTION_NAMES;
  if (scheme) return tr_fresh(terms, name);
  if (variable < VARIABLES && !sees(variable, name)) return constant();
  return tr_name(terms, QUESTION_NAMES + name);
}

static tr_term at_arguments(uint32_t size, uint32_t binders) {
  uint32_t v = draw(VARIABLES), count = now.one_arity ? now.arity[v] : draw(3);
  tr_term parts[4];
  if (!count) return tr_local(terms, v);
  bool atoms = draw(4) != 0;
  for (uint32_t i = 0; i < count; ++i) {
    if (atoms && binders >= count && draw(3)) parts[i] = tr_bvar(terms, draw(2) ? count - 1 - i : draw(binders));
    else if (atoms) parts[i] = tr_fresh(terms, draw(OPENED));
    else parts[i] = drawn(size / 2, binders, true, VARIABLES);
  }
  return tr_apply(terms, tr_local(terms, v), parts, count);
}

static tr_term drawn_new(uint32_t size, uint32_t binders, bool scheme, uint32_t variable);

/* Terms that were drawn before stand in several places, below more binders or fewer. */
static tr_term before[VARIABLES + 2][3];

static tr_term drawn(uint32_t size, uint32_t binders, bool scheme, uint32_t variable) {
  tr_term *shared = &before[scheme ? VARIABLES + 1 : variable][draw(3)];
  if (*shared && size && draw(4) == 0 && tr_term_loose(terms, *shared) <= binders) return *shared;
  return *shared = drawn_new(size, binders, scheme, variable);
}

static tr_term drawn_new(uint32_t size, uint32_t binders, bool scheme, uint32_t variable) {
  uint32_t kind = draw(size ? 12 : 5);
  if (kind == 0 && binders) return tr_bvar(terms, draw(binders));
  if (kind <= 1) return name_for(scheme, variable);
  if (kind == 2 && !scheme && draw(3) == 0) return tr_name(terms, draw(QUESTION_NAMES));
  if (scheme && (kind == 3 || kind == 4)) return at_arguments(size, binders);
  if (kind <= 4) return constant();
  tr_term parts[3];
  if (kind <= 6) return tr_lam(terms, drawn(size - 1, binders + 1, scheme, variable));
  if (kind == 7 && !scheme) {
    /* a name or a bound variable at arguments: nothing to compute */
    tr_term head = binders && draw(2) ? tr_bvar(terms, draw(binders)) : tr_name(terms, draw(QUESTION_NAMES));
    uint32_t count = 1 + draw(2);
    for (uint32_t i = 0; i < count; ++i) parts[i] = drawn(size / 2, binders, scheme, variable);
    return tr_apply(terms, head, parts, count);
  }
  uint32_t count = 1 + draw(3);
  for (uint32_t i = 0; i < count; ++i) parts[i] = drawn(size / 2, binders, scheme, variable);
  static const char *const names[] = {"f", "g", TR_TUPLE};
  return operation(names[draw(3)], count, parts);
}

/* A value for a variable: for `arity` arguments mostly a function of so many. */
static tr_term value_for(uint32_t v, uint32_t size) {
  uint32_t binders = draw(6) ? now.arity[v] : draw(3);
  tr_term value = drawn(size, binders, false, v);
  for (uint32_t i = 0; i < binders; ++i) value = tr_lam(terms, value);
  return value;
}

/* The names that are opened each below the one before. */
static uint32_t in_one_line(void) {
  uint32_t line = 0;
  while (line < OPENED && (now.chain || now.parents[line] == line)) ++line;
  return line;
}

/* A variable as the solver reads it: an unknown. The names that it sees beside those in one line are its arguments. */
static tr_term unknown_for(uint32_t v) {
  tr_term unknown = tr_var(terms, v), names[OPENED];
  uint32_t at = now.depths[v], count = OPENED;
  if (at <= in_one_line()) return unknown;
  for (; at; at = now.parents[at - 1]) names[--count] = tr_name(terms, QUESTION_NAMES + at - 1);
  return tr_apply(terms, unknown, names + count, OPENED - count);
}

/* The scheme as the solver reads it: names for the fresh terms. */
static tr_term opened(tr_term t) {
  tr_kind kind = tr_term_kind(terms, t);
  if (kind == TR_LOCAL) return unknown_for(tr_term_index(terms, t));
  if (kind == TR_FRESH) return tr_name(terms, QUESTION_NAMES + tr_term_index(terms, t));
  if (kind == TR_LAM) return tr_lam(terms, opened(tr_term_arg(terms, t, 0)));
  if (kind != TR_APP || !tr_term_arity(terms, t)) return t;
  tr_term parts[8];
  uint32_t arity = tr_term_arity(terms, t);
  for (uint32_t i = 0; i < arity; ++i) parts[i] = opened(tr_term_arg(terms, t, i));
  if (tr_term_kind(terms, tr_term_arg(terms, t, 0)) == TR_LOCAL && !strcmp(tr_symbol_name(terms, tr_term_symbol(terms, t)), "@apply"))
    return tr_beta_reduce(terms, parts[0], parts + 1, arity - 1);
  return tr_app(terms, tr_term_symbol(terms, t), parts);
}

/* A state that knows the names, with an unknown for each variable. A variable that sees a name sees those outside. */
static tr_state *world(void) {
  tr_state *s = tr_state_new(terms);
  tr_term unknowns[VARIABLES];
  tr_firing frame = {.locals = VARIABLES, .fresh = QUESTION_NAMES + OPENED};
  tr_result made = {.locals = unknowns};
  tr_verdict verdict = tr_fire(s, &frame, &made);
  REQUIRE(verdict == TR_ADMITTED && made.first_name == 0);
  for (uint32_t v = 0; v < VARIABLES; ++v) {
    REQUIRE(unknowns[v] == tr_var(terms, v));
    tr_state_set_var_level(s, v, 1 + (now.depths[v] <= in_one_line() ? now.depths[v] : 0));
  }
  for (uint32_t n = 0; n < QUESTION_NAMES; ++n) tr_state_set_name_level(s, n, 1);
  for (uint32_t n = 0; n < OPENED; ++n) tr_state_set_name_level(s, QUESTION_NAMES + n, 2 + n);
  return s;
}

static tr_verdict tell(tr_state *s, tr_term left, tr_term right, bool *chosen) {
  tr_eq equation = {left, right};
  tr_firing told = {.tells = &equation, .ntells = 1};
  tr_result result = {0};
  tr_verdict verdict = tr_fire(s, &told, &result);
  if (chosen) *chosen = result.chosen;
  return verdict;
}

/* One part of the term changed. */
static tr_term changed(tr_term t, uint32_t binders) {
  tr_kind kind = tr_term_kind(terms, t);
  uint32_t arity = kind == TR_APP || kind == TR_LAM ? tr_term_arity(terms, t) : 0;
  if (!arity || draw(5) == 0) return drawn(1, binders, false, VARIABLES);
  if (kind == TR_LAM) return tr_lam(terms, changed(tr_term_arg(terms, t, 0), binders + 1));
  tr_term parts[8];
  uint32_t at = draw(arity);
  bool head = at == 0 && !strcmp(tr_symbol_name(terms, tr_term_symbol(terms, t)), "@apply");
  for (uint32_t i = 0; i < arity; ++i) {
    parts[i] = tr_term_arg(terms, t, i);
    if (i == at) parts[i] = head ? tr_name(terms, draw(QUESTION_NAMES)) : changed(parts[i], binders);
  }
  return tr_app(terms, tr_term_symbol(terms, t), parts);
}

static bool occurs(tr_term t, uint32_t variable) {
  if (tr_term_kind(terms, t) == TR_LOCAL) return tr_term_index(terms, t) == variable;
  uint32_t arity = tr_term_kind(terms, t) == TR_APP || tr_term_kind(terms, t) == TR_LAM ? tr_term_arity(terms, t) : 0;
  for (uint32_t i = 0; i < arity; ++i)
    if (occurs(tr_term_arg(terms, t, i), variable)) return true;
  return false;
}

static void show(tr_term t) {
  if (!t) { printf("?"); return; }
  switch (tr_term_kind(terms, t)) {
  case TR_LOCAL: printf("X%u", tr_term_index(terms, t)); return;
  case TR_VAR: printf("?%u", tr_term_index(terms, t)); return;
  case TR_FRESH: printf("fresh%u", tr_term_index(terms, t)); return;
  case TR_NAME: printf("n%u", tr_term_index(terms, t)); return;
  case TR_BVAR: printf("^%lu", (unsigned long)tr_bvar_index(terms, t)); return;
  case TR_CODE: printf("%ld", (long)tr_term_code(terms, t)); return;
  case TR_LAM: printf("(\\ "); show(tr_term_arg(terms, t, 0)); printf(")"); return;
  case TR_APP:
    if (!tr_term_arity(terms, t)) { printf("%s", tr_symbol_name(terms, tr_term_symbol(terms, t))); return; }
    printf("(%s", tr_symbol_name(terms, tr_term_symbol(terms, t)));
    for (uint32_t i = 0; i < tr_term_arity(terms, t); ++i) { printf(" "); show(tr_term_arg(terms, t, i)); }
    printf(")");
    return;
  default: printf("_");
  }
}

static void explain(const char *what, tr_term scheme, tr_term term) {
  printf("round %ld: %s\n  scheme ", round_number, what);
  show(scheme);
  printf("\n  term   ");
  show(term);
  printf("\n  depths");
  for (uint32_t v = 0; v < VARIABLES; ++v) printf(" %u", now.depths[v]);
  if (!now.chain) printf(" parents %u %u %u", now.parents[0], now.parents[1], now.parents[2]);
  printf(" one arity %d\n", now.one_arity);
}

typedef struct { long yes, no, open, solver_yes, solver_no, solver_open, left_yes, left_no, filled, unfilled; } counts;

/* The outermost binder closes exactly one more index. Both the exact
 * range and the closedness test must survive the compact range boundary. */
static void deep_scope(void) {
  const uint32_t frontier = UINT16_MAX;
  uint32_t names = 0;
  tr_term far = tr_bvar(terms, frontier);
  tr_term near = tr_bvar(terms, frontier - 1);
  tr_term body = operation("two", 2, (tr_term[]){near, far});
  REQUIRE(tr_term_loose(terms, body) == frontier + 1);
  REQUIRE(tr_term_loose(terms, near) == frontier);
  for (uint32_t i = 0; i < frontier; ++i) {
    body = tr_lam(terms, body);
    REQUIRE(body && tr_term_loose(terms, body) == frontier - i);
  }
  REQUIRE(!tr_term_closed_scope(terms, body, &names));
  tr_term bound = tr_lam(terms, body);
  REQUIRE(tr_term_closed_scope(terms, bound, &names) && !names);
  REQUIRE(tr_term_loose(terms, bound) == 0);
  REQUIRE(tr_term_loose(terms, tr_lam(terms, bound)) == 0);
  tr_term term = operation("two", 2, (tr_term[]){bound, tr_name(terms, 2)});
  REQUIRE(tr_term_closed_scope(terms, term, &names) && names == 3);
  REQUIRE(!tr_term_closed_scope(terms, tr_lam(terms, tr_bvar(terms, INT64_MAX)), &names));
}

/* The innermost variable belongs to the outermost of the binders. */
static bool many_binders(TcClosed *closed) {
  enum { MANY = 70000 };
  tr_term inner = tr_bvar(terms, MANY - 1), value = TR_NONE;
  for (uint32_t i = 0; i < MANY; ++i) inner = tr_lam(terms, inner);
  tr_term c = tr_const(terms, "c"), d = tr_const(terms, "d");
  uint32_t scheme = tc_closed_scheme(closed, operation("p", 2, (tr_term[]){tr_local(terms, 0), c}));
  TcClosedPlace place = {.values = &value, .one_arity = true};
  TcClosedAnswer same = tc_closed_match(closed, scheme, &place, operation("p", 2, (tr_term[]){inner, c}));
  bool right = same == TC_CLOSED_YES ? value == inner : same == TC_CLOSED_OPEN && !value;
  value = TR_NONE;
  TcClosedAnswer other = tc_closed_match(closed, scheme, &place, operation("p", 2, (tr_term[]){inner, d}));
  return right && other != TC_CLOSED_YES && !value;
}

/* The term below so many pairs, each of which has the one before twice. The pair `odd` has another term in the
 * second place. */
static tr_term doubled(tr_term t, uint32_t pairs, uint32_t odd, tr_term other) {
  for (uint32_t i = 0; i < pairs; ++i) t = operation("p", 2, (tr_term[]){t, i == odd ? other : t});
  return t;
}

/* A scheme with 2^64 parts when it is written out, and 70 different ones. */
static bool equal_parts(TcClosed *closed) {
  enum { PAIRS = 64 };
  tr_term c = tr_const(terms, "c"), d = tr_const(terms, "d"), b = tr_bvar(terms, 0);
  tr_term g = tr_lam(terms, operation("q", 1, &b));
  tr_term x = operation("p", 2, (tr_term[]){tr_local(terms, 0),
                                            tr_lam(terms, operation("@apply", 2, (tr_term[]){tr_local(terms, 1), b}))});
  tr_term cg = operation("p", 2, (tr_term[]){c, g}), dg = operation("p", 2, (tr_term[]){d, g});
  uint32_t scheme = tc_closed_scheme(closed, doubled(x, PAIRS, PAIRS, 0)), missing;
  tr_term values[2] = {TR_NONE, TR_NONE}, instance = doubled(cg, PAIRS, PAIRS, 0), filled;
  TcClosedPlace place = {.values = values, .one_arity = true};
  bool right = tc_closed_match(closed, scheme, &place, instance) == TC_CLOSED_YES && values[0] == c && values[1] == g &&
               tc_closed_fill(closed, scheme, &place, &filled, &missing) == TC_CLOSED_YES && filled == instance;
  for (uint32_t odd = 0; right && odd < PAIRS; ++odd) {
    values[0] = values[1] = TR_NONE;
    right = tc_closed_match(closed, scheme, &place, doubled(cg, PAIRS, odd, doubled(dg, odd, PAIRS, 0))) == TC_CLOSED_NO &&
            !values[0] && !values[1];
  }
  return right;
}

int main(int argc, char **argv) {
  long rounds = argc > 1 ? atol(argv[1]) : 200000;
  if (argc > 2) seed = strtoull(argv[2], NULL, 10);
  terms = tr_ctx_new();
  TcClosed *closed = tc_closed_new(terms);
  TcNumbers *numbers = tc_numbers_new();
  TcNames *names = tc_names_new(tr_ctx_table(terms), numbers);
  counts n = {0};
  long faults = 0;
  for (round_number = 1; round_number <= rounds && faults < 10; ++round_number) {
    now = (setting){.one_arity = draw(3) != 0, .chain = draw(2)};
    memset(before, 0, sizeof before);
    for (uint32_t i = 0; i < OPENED; ++i) now.parents[i] = draw(2) ? i : draw(i + 1);
    for (uint32_t v = 0; v < VARIABLES; ++v) {
      now.arity[v] = draw(3);
      now.depths[v] = draw(3) ? 0 : draw(OPENED + 1);
    }
    tr_term scheme = drawn(2 + draw(5), 0, true, VARIABLES), values[VARIABLES], known[VARIABLES] = {0};
    for (uint32_t v = 0; v < VARIABLES; ++v) values[v] = value_for(v, 1 + draw(6));
    TcClosedPlace place = {.values = values, .first = QUESTION_NAMES, .opened = OPENED, .depths = now.depths,
                           .parents = now.chain ? NULL : now.parents, .one_arity = now.one_arity, .names = names};
    uint32_t number = tc_closed_scheme(closed, scheme), missing;
    REQUIRE(number == tc_closed_scheme(closed, scheme));

    /* the instance */
    tr_term instance = TR_NONE, written = TR_NONE;
    TcClosedAnswer filled = tc_closed_fill(closed, number, &place, &instance, &missing);
    tr_state *s = world();
    bool stands = true;
    for (uint32_t v = 0; v < VARIABLES; ++v) stands = stands && tell(s, unknown_for(v), values[v], NULL) == TR_ADMITTED;
    REQUIRE(stands);
    tr_verdict resolved = tr_resolve_checked(s, opened(scheme), &written);
    tr_state_free(s);
    if (filled == TC_CLOSED_YES) {
      ++n.filled;
      instance = tr_term_of(terms, instance);
      if (resolved != TR_ADMITTED || written != instance) {
        ++faults;
        explain("a fill differs", scheme, instance);
        printf("  solver ");
        show(written);
        printf("\n");
        continue;
      }
    } else ++n.unfilled;
    if (resolved != TR_ADMITTED) continue;

    tr_term term = draw(3) ? written : draw(3) ? changed(written, 0) : drawn(1 + draw(4), 0, false, VARIABLES);
    place.values = known;
    TcClosedAnswer answer = tc_closed_match(closed, number, &place, term);
    REQUIRE(answer != TC_CLOSED_YES || tc_closed_read_values(closed, &place));
    s = world();
    bool chosen = false;
    tr_verdict verdict = tell(s, opened(scheme), term, &chosen);
    n.yes += answer == TC_CLOSED_YES;
    n.no += answer == TC_CLOSED_NO;
    n.open += answer == TC_CLOSED_OPEN;
    n.solver_yes += verdict == TR_ADMITTED;
    n.solver_no += verdict == TR_REFUSED;
    n.solver_open += verdict != TR_ADMITTED && verdict != TR_REFUSED;
    n.left_yes += answer == TC_CLOSED_OPEN && verdict == TR_ADMITTED && !chosen;
    n.left_no += answer == TC_CLOSED_OPEN && verdict == TR_REFUSED;
    if (getenv("LEFT") && answer == TC_CLOSED_OPEN && (verdict == TR_REFUSED || (verdict == TR_ADMITTED && !chosen)))
      explain(verdict == TR_ADMITTED ? "left, the solver finds it" : "left, the solver refuses it", scheme, term);
    const char *fault = NULL;
    if (answer == TC_CLOSED_YES && verdict != TR_ADMITTED) fault = "a match that the solver does not find";
    if (answer == TC_CLOSED_NO && verdict == TR_ADMITTED) fault = "a match refused that the solver finds";
    for (uint32_t v = 0; v < VARIABLES && !fault; ++v) {
      if (answer != TC_CLOSED_YES) {
        if (known[v]) fault = "a value without a match";
        continue;
      }
      if (!known[v] != !occurs(scheme, v)) fault = "a variable without its value";
      tr_term value = TR_NONE;
      if (known[v] && (tr_resolve_checked(s, unknown_for(v), &value) != TR_ADMITTED || value != known[v]))
        fault = "another value than the solver's";
    }
    if (fault) {
      ++faults;
      explain(fault, scheme, term);
      printf("  answer %d verdict %d chosen %d\n", (int)answer, (int)verdict, chosen);
      for (uint32_t v = 0; v < VARIABLES; ++v) {
        tr_term value = TR_NONE;
        printf("  X%u ", v);
        show(known[v]);
        printf("  solver ");
        if (tr_resolve_checked(s, unknown_for(v), &value) == TR_ADMITTED) show(value);
        printf("\n");
      }
    }
    tr_state_free(s);
  }
  printf("fills: %ld written, %ld left to the solver\n", n.filled, n.unfilled);
  printf("matches: yes %ld, no %ld, open %ld; solver: yes %ld, no %ld, open %ld\n", n.yes, n.no, n.open, n.solver_yes,
         n.solver_no, n.solver_open);
  printf("left to the solver, which decides it without a choice: yes %ld, no %ld\n", n.left_yes, n.left_no);
  deep_scope();
  if (!many_binders(closed)) {
    printf("tcalc_closed_test: a term with many binders\n");
    ++faults;
  }
  if (!equal_parts(closed)) {
    printf("tcalc_closed_test: a scheme with many equal parts\n");
    ++faults;
  }
  tc_closed_free(closed);
  tc_names_free(names);
  tc_numbers_free(numbers);
  tr_ctx_free(terms);
  if (faults) return 1;
  /* what a solver is asked for is the exception */
  if (n.unfilled * 1000 > rounds || (n.left_yes + n.left_no) * 50 > rounds) {
    printf("tcalc_closed_test: too much is left to the solver\n");
    return 1;
  }
  printf("tcalc_closed_test: %ld rounds, all alike\n", rounds);
  return 0;
}
