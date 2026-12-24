/* Searches by a known argument.
 *
 * A search for the atoms that match a pattern may leave out an atom that
 * differs from it in a closed argument (tr_next_match). On random stores,
 * under random knowledge about the unknowns of stored atoms and patterns:
 *
 *   order      what the search gives is a part of what the search through the
 *              whole operation gives (tr_next_candidate), in the same order.
 *   complete   an atom that it leaves out is refused by the pattern.
 *
 * The stores change between the searches: atoms are made, also under numbers
 * that do not increase, and taken, and unknowns of stored atoms get values.
 * The same holds where terms are equal that are written differently: by the
 * value of an application, by an equation between constants that waits, by
 * eta, by the laws of pairs, by a theory that computes, and with values
 * without an end.
 *
 *   growth     k searches by one argument, on 2n atoms as on n, give the same
 *              number of atoms. */
#include "tcalc_solver.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

enum { UNKNOWNS = 6, NAMES = 2, ATOMS = 4096 };
typedef enum { PLAIN, TOLD, ETA, PAIRS, THEORY, RATIONAL, SETTINGS } Setting;

static uint32_t seed;
static uint32_t pick(uint32_t n) {
  seed = seed * UINT32_C(1664525) + UINT32_C(1013904223);
  return (seed >> 16) % n;
}

static tr_term app(tr_ctx *c, const char *name, const tr_term *args, uint32_t n) {
  return tr_app(c, tr_symbol(c, name, n), args);
}

/* A term of a few constants, numbers, names and unknowns. While an equation
 * between constants waits, only first-order terms are decided. */
static bool first_order;
static tr_term term(tr_ctx *c, unsigned depth) {
  static const char *const words[] = {"a", "b", "two", "k"};
  tr_term args[2];
  switch (pick(!depth ? 8 : first_order ? 10 : 17)) {
  case 0: case 1: case 2: return tr_const(c, words[pick(4)]);
  case 3: case 4: return tr_code(c, 1 + pick(3));
  case 5: return tr_name(c, pick(NAMES));
  case 6: case 7: return tr_var(c, pick(UNKNOWNS));
  case 8: args[0] = term(c, depth - 1); return app(c, "k", args, 1);
  case 9: args[0] = term(c, depth - 1); args[1] = term(c, depth - 1); return app(c, "pair", args, 2);
  case 10: args[0] = tr_bvar(c, 0); return tr_lam(c, app(c, "k", args, 1));
  case 11: return tr_lam(c, term(c, depth - 1));
  case 12: args[0] = term(c, depth - 1); return tr_apply(c, tr_var(c, pick(UNKNOWNS)), args, 1);
  case 13: args[0] = term(c, depth - 1); return tr_apply(c, tr_const(c, words[pick(4)]), args, 1);
  case 14: case 15:
    args[0] = tr_bvar(c, 0);
    args[0] = tr_lam(c, pick(2) ? args[0] : app(c, "k", args, 1));
    args[1] = tr_code(c, 1 + pick(3));
    return tr_apply(c, args[0], args + 1, 1);
  default:
    args[0] = tr_code(c, 1);
    args[1] = tr_code(c, 2);
    return pick(2) ? tr_apply(c, tr_const(c, "a"), args, 2)
                   : tr_apply(c, tr_apply(c, tr_const(c, "a"), args, 1), args + 1, 1);
  }
}

static tr_term atom(tr_ctx *c) {
  static const char *const words[] = {"edge", "edge", "edge", "edge", "node", "edge2"};
  tr_term args[3];
  uint32_t n = 1 + pick(3);
  for (uint32_t i = 0; i < n; ++i) args[i] = term(c, 2);
  if (!pick(16)) return tr_var(c, pick(UNKNOWNS));
  return app(c, words[pick(6)], args, n);
}

static void show(const tr_ctx *c, tr_term t) {
  switch (tr_term_kind(c, t)) {
  case TR_CODE: fprintf(stderr, "%lld", (long long)tr_term_code(c, t)); return;
  case TR_NAME: fprintf(stderr, "@%u", tr_term_index(c, t)); return;
  case TR_VAR: fprintf(stderr, "?%u", tr_term_index(c, t)); return;
  case TR_BVAR: fprintf(stderr, "^%llu", (unsigned long long)tr_bvar_index(c, t)); return;
  case TR_LAM: case TR_APP:
    fprintf(stderr, "(%s", tr_term_kind(c, t) == TR_LAM ? "lam" : tr_symbol_name(c, tr_term_symbol(c, t)));
    for (uint32_t i = 0; i < tr_term_arity(c, t); ++i) { fputc(' ', stderr); show(c, tr_term_arg(c, t, i)); }
    fputc(')', stderr);
    return;
  default: fputc('.', stderr);
  }
}

/* What the theory computes: the number after 1 is `two`. */
static tr_term computed(tr_ctx *c, tr_term t, void *env) {
  (void)env;
  return tr_term_kind(c, t) == TR_CODE && tr_term_code(c, t) == 2 ? tr_const(c, "two") : t;
}

/* A state with unknowns and names, which one of its atoms holds. */
static tr_state *opened(tr_ctx *c) {
  tr_state *s = tr_state_new(c);
  tr_term unknowns[UNKNOWNS];
  for (uint32_t i = 0; i < UNKNOWNS; ++i) unknowns[i] = tr_local(c, i);
  tr_make make = {.label = app(c, "unknowns", unknowns, UNKNOWNS)};
  tr_firing open = {.locals = UNKNOWNS, .fresh = NAMES, .makes = &make, .nmakes = 1};
  assert(s && tr_fire(s, &open, NULL) == TR_ADMITTED && tr_vars(s) == UNKNOWNS && tr_names(s) == NAMES);
  return s;
}

static size_t compare(tr_state *s, tr_term pattern) {
  static tr_occ all[ATOMS];
  size_t n = 0, given = 0;
  for (tr_occ at = 0; (at = tr_next_candidate(s, pattern, at, NULL));) {
    assert(n < ATOMS);
    all[n++] = at;
  }
  tr_matches search = {0};
  tr_term label, whole;
  tr_occ at = tr_next_match(s, pattern, &search, &label);
  for (size_t i = 0; i < n; ++i) {
    if (at == all[i]) {
      assert(tr_present(s, at, &whole) && label == whole);
      ++given;
      at = tr_next_match(s, pattern, &search, &label);
      continue;
    }
    tr_use read = {pattern, all[i]};
    tr_firing question = {.reads = &read, .nreads = 1};
    if (tr_admits(s, &question, NULL) == TR_REFUSED) continue;
    fputs("FAIL: the pattern ", stderr);
    show(tr_state_ctx(s), pattern);
    fputs(" does not refuse ", stderr);
    assert(tr_present(s, all[i], &whole));
    show(tr_state_ctx(s), whole);
    fputs(", which its search leaves out\n", stderr);
    exit(1);
  }
  assert(!at);
  return n - given;
}

static size_t check(Setting setting, uint32_t trial) {
  seed = trial * UINT32_C(2654435761) + (uint32_t)setting;
  first_order = setting == TOLD || setting == RATIONAL;
  tr_ctx *c = tr_ctx_new();
  tr_state *s = opened(c);
  if (setting == TOLD) tr_state_add_bubble_eq(s, tr_const(c, "a"), tr_const(c, "b"));
  if (setting == ETA) tr_state_set_eta(s, true);
  if (setting == PAIRS) tr_state_set_pair_eta(s, true);
  if (setting == THEORY) tr_state_set_theory(s, computed, NULL);
  if (setting == RATIONAL) tr_state_set_rational(s, true);
  size_t left_out = 0;
  tr_occ number = 1000000;
  for (unsigned step = 0; step < 160; ++step) {
    unsigned what = pick(8);
    if (what < 4) {
      tr_make make = {.label = atom(c), .id = pick(2) ? number-- : 0};
      tr_firing put = {.makes = &make, .nmakes = 1};
      assert(make.label && tr_fire(s, &put, NULL) == TR_ADMITTED);
    } else if (what == 4) {
      size_t place = pick(64);
      tr_use use = {0};
      for (tr_occ at = 0; place-- && (at = tr_next_present(s, at, &use.pattern));) use.occ = at;
      tr_firing take = {.takes = &use, .ntakes = 1};
      if (use.occ && tr_present(s, use.occ, &use.pattern)) (void)tr_fire(s, &take, NULL);
    } else if (what == 5 && !pick(4)) {
      tr_eq equation = {tr_var(c, pick(UNKNOWNS)), term(c, 1)};
      tr_firing tell = {.tells = &equation, .ntells = 1};
      (void)tr_fire(s, &tell, NULL);
    } else left_out += compare(s, atom(c));
  }
  tr_state *copy = tr_state_clone(s), *frame = tr_state_fork_frame(s);
  for (unsigned i = 0; i < 8; ++i) {
    tr_term pattern = atom(c);
    size_t expected = compare(s, pattern);
    assert(compare(copy, pattern) == expected && compare(frame, pattern) == expected);
  }
  tr_state_free(frame);
  tr_state_free(copy);
  tr_state_free(s);
  tr_ctx_free(c);
  return left_out;
}

/* The atoms that searches give for a known first, second and third argument. */
static size_t given(size_t atoms, uint32_t argument) {
  tr_ctx *c = tr_ctx_new();
  tr_state *s = opened(c);
  for (size_t i = 0; i < atoms; ++i) {
    tr_term args[] = {tr_code(c, (int64_t)i), tr_code(c, (int64_t)(i * 7 % atoms)), tr_code(c, (int64_t)(atoms - i))};
    tr_make make = {.label = app(c, "edge", args, 3)};
    tr_firing put = {.makes = &make, .nmakes = 1};
    assert(tr_fire(s, &put, NULL) == TR_ADMITTED);
  }
  size_t found = 0;
  for (size_t i = 1; i <= 50; ++i) {
    tr_term args[] = {tr_var(c, 0), tr_var(c, 1), tr_var(c, 2)};
    args[argument] = tr_code(c, (int64_t)i);
    tr_matches search = {0};
    while (tr_next_match(s, app(c, "edge", args, 3), &search, NULL)) ++found;
  }
  tr_state_free(s);
  tr_ctx_free(c);
  return found;
}

int main(void) {
  for (Setting setting = PLAIN; setting < SETTINGS; ++setting) {
    size_t left_out = 0;
    for (uint32_t trial = 1; trial <= 120; ++trial) left_out += check(setting, trial);
    printf("setting %d: %zu atoms left out, each refused by its pattern\n", (int)setting, left_out);
    assert(setting != PLAIN || left_out > 1000);
  }
  for (uint32_t argument = 0; argument < 3; ++argument) {
    size_t n = given(500, argument), twice = given(1000, argument);
    assert(n == 50 && twice == 50);
  }
  puts("PASS: a search by a known argument leaves out only atoms that cannot match");
  return 0;
}
