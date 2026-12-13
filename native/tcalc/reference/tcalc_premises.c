/* LogicalFramework's premise kinds as one shared vocabulary of the calculus: canonical finite sets
 * (TCalcSpec/Sets.lean); replacing closed terms, abstracting and opening
 * (TCalcSpec/Substitution.lean). */
#include "tcalc_premises.h"

#include <stdlib.h>
#include <string.h>

/* The kind of a term, as TCalcSpec.Sets.rank orders kinds. */
static int kind_rank(tr_kind k) {
  switch (k) {
    case TR_APP: return 0;
    case TR_CODE:
    case TR_BIGNAT: return 1;
    case TR_STRING: return 2;
    case TR_NAME: return 3;
    case TR_VAR: return 4;
    case TR_LOCAL: return 5;
    case TR_FRESH: return 6;
    case TR_BVAR: return 7;
    case TR_LAM: return 8;
  }
  return 9;
}

static int cmp_u64(uint64_t a, uint64_t b) { return a < b ? -1 : a > b; }

static int cmp_bytes(const char *a, size_t na, const char *b, size_t nb) {
  size_t n = na < nb ? na : nb;
  int c = n ? memcmp(a, b, n) : 0;
  if (c) return c < 0 ? -1 : 1;
  return na < nb ? -1 : na > nb;
}

/* Two numbers by value, of any size: a numeral past 64 bits lies beyond every 64-bit one on its
 * side; two of them compare by sign, then by the length and digits of the magnitude. */
static int number_cmp(const tr_ctx *ctx, tr_term a, tr_term b) {
  bool ba = tr_term_kind(ctx, a) == TR_BIGNAT, bb = tr_term_kind(ctx, b) == TR_BIGNAT;
  if (!ba && !bb) {
    int64_t x = tr_term_code(ctx, a), y = tr_term_code(ctx, b);
    return x < y ? -1 : x > y;
  }
  size_t la = 0, lb = 0;
  const char *da = ba ? tr_term_bignum(ctx, a, &la) : NULL, *db = bb ? tr_term_bignum(ctx, b, &lb) : NULL;
  bool na = ba ? da[0] == '-' : tr_term_code(ctx, a) < 0, nb = bb ? db[0] == '-' : tr_term_code(ctx, b) < 0;
  if (na != nb) return na ? -1 : 1;
  if (!ba) return na ? 1 : -1; /* a 64-bit number against a numeral past 64 bits of its sign */
  if (!bb) return na ? -1 : 1;
  int m = cmp_bytes(da, la, db, lb);
  if (la != lb) m = la < lb ? -1 : 1;
  return na ? -m : m;
}

int tc_term_cmp(const tr_ctx *ctx, tr_term a, tr_term b) {
  if (a == b) return 0; /* hash-consed: one term, one node */
  tr_kind ka = tr_term_kind(ctx, a), kb = tr_term_kind(ctx, b);
  if ((ka == TR_CODE || ka == TR_BIGNAT) && (kb == TR_CODE || kb == TR_BIGNAT)) return number_cmp(ctx, a, b);
  if (ka != kb) return kind_rank(ka) < kind_rank(kb) ? -1 : 1;
  switch (ka) {
    case TR_APP: {
      const char *fa = tr_symbol_name(ctx, tr_term_symbol(ctx, a));
      const char *fb = tr_symbol_name(ctx, tr_term_symbol(ctx, b));
      int c = cmp_bytes(fa, strlen(fa), fb, strlen(fb));
      if (c) return c;
      uint32_t na = tr_term_arity(ctx, a), nb = tr_term_arity(ctx, b);
      for (uint32_t i = 0; i < na && i < nb; i++) {
        c = tc_term_cmp(ctx, tr_term_arg(ctx, a, i), tr_term_arg(ctx, b, i));
        if (c) return c;
      }
      return na < nb ? -1 : na > nb;
    }
    case TR_CODE:
    case TR_BIGNAT: return number_cmp(ctx, a, b);
    case TR_STRING: {
      size_t na = 0, nb = 0;
      const char *sa = tr_term_string(ctx, a, &na), *sb = tr_term_string(ctx, b, &nb);
      return cmp_bytes(sa, na, sb, nb);
    }
    case TR_NAME:
    case TR_VAR:
    case TR_LOCAL:
    case TR_FRESH: return cmp_u64(tr_term_index(ctx, a), tr_term_index(ctx, b));
    case TR_BVAR: return cmp_u64(tr_bvar_index(ctx, a), tr_bvar_index(ctx, b));
    case TR_LAM: return tc_term_cmp(ctx, tr_term_arg(ctx, a, 0), tr_term_arg(ctx, b, 0));
  }
  return 0;
}

/* The members of a set term (any arity of the symbol set), or false. */
static bool set_members(const tr_ctx *ctx, tr_term s, uint32_t *n) {
  if (s == TR_NONE || tr_term_kind(ctx, s) != TR_APP) return false;
  if (strcmp(tr_symbol_name(ctx, tr_term_symbol(ctx, s)), "set")) return false;
  *n = tr_term_arity(ctx, s);
  return true;
}

/* Sort and drop repeats: the canonical list (setC). An insertion sort keeps the order the
 * specification's insertC gives, and n is a set's size. */
static uint32_t canon_list(const tr_ctx *ctx, tr_term *ms, uint32_t n) {
  uint32_t k = 0;
  for (uint32_t i = 0; i < n; i++) {
    tr_term x = ms[i];
    uint32_t lo = 0, hi = k;
    while (lo < hi) {
      uint32_t mid = lo + (hi - lo) / 2;
      int c = tc_term_cmp(ctx, ms[mid], x);
      if (c < 0) lo = mid + 1;
      else hi = mid;
    }
    if (lo < k && tc_term_cmp(ctx, ms[lo], x) == 0) continue;
    memmove(ms + lo + 1, ms + lo, (size_t)(k - lo) * sizeof *ms);
    ms[lo] = x;
    k++;
  }
  return k;
}

static tr_term set_term(tr_ctx *ctx, const tr_term *ms, uint32_t n) {
  return tr_app(ctx, tr_symbol(ctx, "set", n), ms);
}

tr_term tc_set_of(tr_ctx *ctx, tr_term s) {
  uint32_t n = 0;
  if (!set_members(ctx, s, &n)) return TR_NONE;
  tr_term *ms = malloc(((size_t)n + 1) * sizeof *ms);
  if (!ms) abort();
  for (uint32_t i = 0; i < n; i++) ms[i] = tr_term_arg(ctx, s, i);
  uint32_t k = canon_list(ctx, ms, n);
  tr_term out = set_term(ctx, ms, k);
  free(ms);
  return out;
}

tr_term tc_union_of(tr_ctx *ctx, tr_term g, tr_term d) {
  uint32_t ng = 0, nd = 0;
  if (!set_members(ctx, g, &ng) || !set_members(ctx, d, &nd)) return TR_NONE;
  tr_term *ms = malloc(((size_t)ng + nd + 1) * sizeof *ms);
  if (!ms) abort();
  for (uint32_t i = 0; i < ng; i++) ms[i] = tr_term_arg(ctx, g, i);
  for (uint32_t i = 0; i < nd; i++) ms[ng + i] = tr_term_arg(ctx, d, i);
  uint32_t k = canon_list(ctx, ms, ng + nd);
  tr_term out = set_term(ctx, ms, k);
  free(ms);
  return out;
}

tr_term tc_remove_of(tr_ctx *ctx, tr_term x, tr_term g) {
  uint32_t n = 0;
  if (!set_members(ctx, g, &n)) return TR_NONE;
  tr_term *ms = malloc(((size_t)n + 1) * sizeof *ms);
  if (!ms) abort();
  uint32_t m = 0;
  for (uint32_t i = 0; i < n; i++) {
    tr_term y = tr_term_arg(ctx, g, i);
    if (tc_term_cmp(ctx, x, y) != 0) ms[m++] = y;
  }
  uint32_t k = canon_list(ctx, ms, m);
  tr_term out = set_term(ctx, ms, k);
  free(ms);
  return out;
}

tr_term tc_singleton_of(tr_ctx *ctx, tr_term x) { return set_term(ctx, &x, 1); }

int tc_member_of(const tr_ctx *ctx, tr_term x, tr_term g) {
  uint32_t n = 0;
  if (!set_members(ctx, g, &n)) return -1;
  for (uint32_t i = 0; i < n; i++)
    if (tc_term_cmp(ctx, x, tr_term_arg(ctx, g, i)) == 0) return 1;
  return 0;
}

/* ---- replacing, abstracting, opening (TCalcSpec/Substitution.lean) ---- */

/* Terms already rewritten, by term and depth: a shared subterm is rewritten once. */
typedef struct {
  uint64_t *key; /* key + 1; 0 marks an empty slot */
  tr_term *val;
  size_t cap, n;
} memo;

static size_t memo_slot(uint64_t k, size_t cap) {
  k ^= k >> 33;
  k *= 0xff51afd7ed558ccdull;
  k ^= k >> 33;
  k *= 0xc4ceb9fe1a85ec53ull;
  k ^= k >> 33;
  return (size_t)k & (cap - 1);
}

static bool memo_get(const memo *m, uint64_t k, tr_term *v) {
  if (!m->cap) return false;
  for (size_t i = memo_slot(k, m->cap);; i = (i + 1) & (m->cap - 1)) {
    if (!m->key[i]) return false;
    if (m->key[i] == k + 1) {
      *v = m->val[i];
      return true;
    }
  }
}

static void memo_put(memo *m, uint64_t k, tr_term v) {
  if (2 * (m->n + 1) > m->cap) {
    memo bigger = {NULL, NULL, m->cap ? 2 * m->cap : 64, 0};
    bigger.key = calloc(bigger.cap, sizeof *bigger.key);
    bigger.val = malloc(bigger.cap * sizeof *bigger.val);
    if (!bigger.key || !bigger.val) abort();
    for (size_t i = 0; i < m->cap; i++)
      if (m->key[i]) memo_put(&bigger, m->key[i] - 1, m->val[i]);
    free(m->key);
    free(m->val);
    *m = bigger;
  }
  size_t i = memo_slot(k, m->cap);
  while (m->key[i] && m->key[i] != k + 1) i = (i + 1) & (m->cap - 1);
  if (!m->key[i]) m->n++;
  m->key[i] = k + 1;
  m->val[i] = v;
}

static void memo_free(memo *m) {
  free(m->key);
  free(m->val);
}

static bool is_app_named(const tr_ctx *ctx, tr_term t, const char *name, uint32_t arity) {
  return tr_term_kind(ctx, t) == TR_APP && tr_term_arity(ctx, t) == arity &&
         !strcmp(tr_symbol_name(ctx, tr_term_symbol(ctx, t)), name);
}

/* The pairs of a substitution (subst (pair K1 V1) ...), each key and value closed (pairsClosed):
 * their number, or -1. */
static int64_t subst_pairs(const tr_ctx *ctx, tr_term s, tr_term **keys, tr_term **vals) {
  if (tr_term_kind(ctx, s) != TR_APP || strcmp(tr_symbol_name(ctx, tr_term_symbol(ctx, s)), "subst")) return -1;
  uint32_t n = tr_term_arity(ctx, s);
  *keys = malloc(((size_t)n + 1) * sizeof **keys);
  *vals = malloc(((size_t)n + 1) * sizeof **vals);
  if (!*keys || !*vals) abort();
  for (uint32_t i = 0; i < n; i++) {
    tr_term p = tr_term_arg(ctx, s, i);
    if (!is_app_named(ctx, p, "pair", 2)) return -1;
    (*keys)[i] = tr_term_arg(ctx, p, 0);
    (*vals)[i] = tr_term_arg(ctx, p, 1);
    if (tr_term_loose(ctx, (*keys)[i]) || tr_term_loose(ctx, (*vals)[i])) return -1;
  }
  return n;
}

/* Substitution.replace: a subterm that is a key becomes the value of the first pair with that key;
 * keys and values are closed, so the rewriting does not depend on the binders around it. */
static tr_term replace_rec(tr_ctx *ctx, const tr_term *keys, const tr_term *vals, uint32_t n, tr_term t, memo *m) {
  for (uint32_t i = 0; i < n; i++)
    if (keys[i] == t) return vals[i];
  tr_term out = TR_NONE;
  if (memo_get(m, t, &out)) return out;
  out = t;
  tr_kind k = tr_term_kind(ctx, t);
  if (k == TR_LAM) {
    tr_term b = tr_term_arg(ctx, t, 0), b2 = replace_rec(ctx, keys, vals, n, b, m);
    if (b2 != b) out = tr_lam(ctx, b2);
  } else if (k == TR_APP && tr_term_arity(ctx, t) > 0) {
    uint32_t a = tr_term_arity(ctx, t);
    tr_term *args = malloc((size_t)a * sizeof *args);
    if (!args) abort();
    bool changed = false;
    for (uint32_t i = 0; i < a; i++) {
      tr_term x = tr_term_arg(ctx, t, i);
      args[i] = replace_rec(ctx, keys, vals, n, x, m);
      changed |= args[i] != x;
    }
    if (changed) out = tr_app(ctx, tr_term_symbol(ctx, t), args);
    free(args);
  }
  memo_put(m, t, out);
  return out;
}

tr_term tc_subst_of(tr_ctx *ctx, tr_term s, tr_term b) {
  tr_term *keys = NULL, *vals = NULL;
  int64_t n = subst_pairs(ctx, s, &keys, &vals);
  tr_term out = TR_NONE;
  if (n >= 0 && !tr_term_loose(ctx, b)) {
    memo m = {NULL, NULL, 0, 0};
    out = replace_rec(ctx, keys, vals, (uint32_t)n, b, &m);
    memo_free(&m);
  }
  free(keys);
  free(vals);
  return out;
}

tr_term tc_image_of(tr_ctx *ctx, tr_term s, tr_term h) {
  uint32_t nh = 0;
  if (!set_members(ctx, h, &nh)) return TR_NONE;
  tr_term *keys = NULL, *vals = NULL;
  int64_t n = subst_pairs(ctx, s, &keys, &vals);
  tr_term out = TR_NONE;
  bool closed = n >= 0;
  for (uint32_t i = 0; closed && i < nh; i++) closed = !tr_term_loose(ctx, tr_term_arg(ctx, h, i));
  if (closed) {
    tr_term *ms = malloc(((size_t)nh + 1) * sizeof *ms);
    if (!ms) abort();
    memo m = {NULL, NULL, 0, 0};
    for (uint32_t i = 0; i < nh; i++) ms[i] = replace_rec(ctx, keys, vals, (uint32_t)n, tr_term_arg(ctx, h, i), &m);
    memo_free(&m);
    out = set_term(ctx, ms, canon_list(ctx, ms, nh));
    free(ms);
  }
  free(keys);
  free(vals);
  return out;
}

/* Substitution.abstractAt: each occurrence of x below d binders becomes the index of the binder at
 * depth d; an index at or past d moves up by one. */
static tr_term abstract_rec(tr_ctx *ctx, tr_term x, uint64_t d, tr_term t, memo *m) {
  if (t == x) return tr_bvar(ctx, d);
  tr_kind k = tr_term_kind(ctx, t);
  if (k == TR_BVAR) {
    uint64_t i = tr_bvar_index(ctx, t);
    return i < d ? t : tr_bvar(ctx, i + 1);
  }
  if (k != TR_LAM && (k != TR_APP || tr_term_arity(ctx, t) == 0)) return t;
  uint64_t key = ((uint64_t)t << 32) | (d & 0xffffffffu);
  tr_term out = TR_NONE;
  if (d <= 0xffffffffu && memo_get(m, key, &out)) return out;
  out = t;
  if (k == TR_LAM) {
    tr_term b = tr_term_arg(ctx, t, 0), b2 = abstract_rec(ctx, x, d + 1, b, m);
    if (b2 != b) out = tr_lam(ctx, b2);
  } else {
    uint32_t a = tr_term_arity(ctx, t);
    tr_term *args = malloc((size_t)a * sizeof *args);
    if (!args) abort();
    bool changed = false;
    for (uint32_t i = 0; i < a; i++) {
      tr_term y = tr_term_arg(ctx, t, i);
      args[i] = abstract_rec(ctx, x, d, y, m);
      changed |= args[i] != y;
    }
    if (changed) out = tr_app(ctx, tr_term_symbol(ctx, t), args);
    free(args);
  }
  if (d <= 0xffffffffu) memo_put(m, key, out);
  return out;
}

tr_term tc_abstract_of(tr_ctx *ctx, tr_term x, tr_term b) {
  if (tr_term_loose(ctx, x) || tr_term_loose(ctx, b)) return TR_NONE;
  memo m = {NULL, NULL, 0, 0};
  tr_term body = abstract_rec(ctx, x, 0, b, &m);
  memo_free(&m);
  return tr_lam(ctx, body);
}

tr_term tc_open_of(tr_ctx *ctx, tr_term l, tr_term v) {
  if (tr_term_kind(ctx, l) != TR_LAM || tr_term_loose(ctx, l) || tr_term_loose(ctx, v)) return TR_NONE;
  return tr_beta_reduce(ctx, l, &v, 1);
}

/* Substitution.occurs: x is a subterm of t (terms are shared, so one node is one term). */
static bool occurs_rec(const tr_ctx *ctx, tr_term x, tr_term t, memo *seen) {
  if (t == x) return true;
  tr_kind k = tr_term_kind(ctx, t);
  if (k != TR_LAM && (k != TR_APP || tr_term_arity(ctx, t) == 0)) return false;
  tr_term mark = TR_NONE;
  if (memo_get(seen, t, &mark)) return false;
  memo_put(seen, t, 1);
  uint32_t n = k == TR_LAM ? 1 : tr_term_arity(ctx, t);
  for (uint32_t i = 0; i < n; i++)
    if (occurs_rec(ctx, x, tr_term_arg(ctx, t, i), seen)) return true;
  return false;
}

bool tc_absent(const tr_ctx *ctx, tr_term x, tr_term b) {
  memo seen = {NULL, NULL, 0, 0};
  bool found = occurs_rec(ctx, x, b, &seen);
  memo_free(&seen);
  return !found;
}

/* ---- the members of a carrier (TCalcSpec/Sets.lean, members) ---- */

static tr_term tuple_of(tr_ctx *ctx, const tr_term *ms, uint32_t n) {
  return tr_app(ctx, tr_symbol(ctx, "arguments", n), ms);
}

tr_term tc_members(tr_ctx *ctx, const tc_carrier *c, tr_term t) {
  if (!c || t == TR_NONE) return TR_NONE;
  if (c->kind == TC_CARRIER_SET) {
    tr_term s = tc_set_of(ctx, t);
    if (s == TR_NONE) return TR_NONE;
    uint32_t n = tr_term_arity(ctx, s);
    tr_term *ms = malloc(((size_t)n + 1) * sizeof *ms);
    if (!ms) abort();
    for (uint32_t i = 0; i < n; i++) ms[i] = tr_term_arg(ctx, s, i);
    tr_term out = tuple_of(ctx, ms, n);
    free(ms);
    return out;
  }
  if (c->kind == TC_CARRIER_ARGS) {
    if (!c->head || tr_term_kind(ctx, t) != TR_APP || strcmp(tr_symbol_name(ctx, tr_term_symbol(ctx, t)), c->head))
      return TR_NONE;
    uint32_t n = tr_term_arity(ctx, t);
    tr_term *ms = malloc(((size_t)n + 1) * sizeof *ms);
    if (!ms) abort();
    for (uint32_t i = 0; i < n; i++) ms[i] = tr_term_arg(ctx, t, i);
    tr_term out = tuple_of(ctx, ms, n);
    free(ms);
    return out;
  }
  if (c->kind != TC_CARRIER_SPINE || !c->head || !c->nil) return TR_NONE;
  /* the spine is walked as a loop: a list of any length, no recursion */
  size_t n = 0, cap = 16;
  tr_term *ms = malloc(cap * sizeof *ms);
  if (!ms) abort();
  for (;;) {
    if (is_app_named(ctx, t, c->nil, 0)) break;
    if (!is_app_named(ctx, t, c->head, 2) || n == UINT32_MAX) { free(ms); return TR_NONE; }
    if (n == cap) {
      cap *= 2;
      tr_term *grown = realloc(ms, cap * sizeof *ms);
      if (!grown) abort();
      ms = grown;
    }
    ms[n++] = tr_term_arg(ctx, t, 0);
    t = tr_term_arg(ctx, t, 1);
  }
  tr_term out = tuple_of(ctx, ms, (uint32_t)n);
  free(ms);
  return out;
}

/* ---- providers ---- */

static bool args_of(const tr_ctx *ctx, tr_term input, uint32_t n) {
  return tr_term_kind(ctx, input) == TR_APP && tr_term_arity(ctx, input) == n &&
         !strcmp(tr_symbol_name(ctx, tr_term_symbol(ctx, input)), "arguments");
}

/* A computed call returns its result as a tuple: (arguments VALUE) for a value, (arguments) for a
 * check that holds; a value that is none, or a check that fails, is refused. */
static tr_verdict give(tr_ctx *ctx, tr_term out, tr_term input, tr_term *value, tr_term *witness, size_t *work) {
  if (*work == 0) return TR_BUDGET_EXHAUSTED;
  (*work)--;
  if (out == TR_NONE) return TR_REFUSED;
  *value = tr_app(ctx, tr_symbol(ctx, "arguments", 1), &out);
  *witness = input;
  return TR_ADMITTED;
}

static tr_verdict hold(tr_ctx *ctx, bool holds, tr_term input, tr_term *value, tr_term *witness, size_t *work) {
  if (*work == 0) return TR_BUDGET_EXHAUSTED;
  (*work)--;
  if (!holds) return TR_REFUSED;
  *value = tr_app(ctx, tr_symbol(ctx, "arguments", 0), NULL);
  *witness = input;
  return TR_ADMITTED;
}

static tr_verdict p_set_of(const tr_state *s, tr_term input, tr_term *value, tr_term *witness, size_t *work,
                           const tr_firing_ext *auth, void *data) {
  (void)auth;
  (void)data;
  tr_ctx *ctx = tr_state_ctx((tr_state *)s);
  if (!args_of(ctx, input, 1)) return TR_REFUSED;
  return give(ctx, tc_set_of(ctx, tr_term_arg(ctx, input, 0)), input, value, witness, work);
}

static tr_verdict p_union_of(const tr_state *s, tr_term input, tr_term *value, tr_term *witness, size_t *work,
                             const tr_firing_ext *auth, void *data) {
  (void)auth;
  (void)data;
  tr_ctx *ctx = tr_state_ctx((tr_state *)s);
  if (!args_of(ctx, input, 2)) return TR_REFUSED;
  return give(ctx, tc_union_of(ctx, tr_term_arg(ctx, input, 0), tr_term_arg(ctx, input, 1)), input, value, witness, work);
}

static tr_verdict p_remove_of(const tr_state *s, tr_term input, tr_term *value, tr_term *witness, size_t *work,
                              const tr_firing_ext *auth, void *data) {
  (void)auth;
  (void)data;
  tr_ctx *ctx = tr_state_ctx((tr_state *)s);
  if (!args_of(ctx, input, 2)) return TR_REFUSED;
  return give(ctx, tc_remove_of(ctx, tr_term_arg(ctx, input, 0), tr_term_arg(ctx, input, 1)), input, value, witness, work);
}

static tr_verdict p_singleton_of(const tr_state *s, tr_term input, tr_term *value, tr_term *witness, size_t *work,
                                 const tr_firing_ext *auth, void *data) {
  (void)auth;
  (void)data;
  tr_ctx *ctx = tr_state_ctx((tr_state *)s);
  if (!args_of(ctx, input, 1)) return TR_REFUSED;
  return give(ctx, tc_singleton_of(ctx, tr_term_arg(ctx, input, 0)), input, value, witness, work);
}

static tr_verdict p_subst_of(const tr_state *s, tr_term input, tr_term *value, tr_term *witness, size_t *work,
                             const tr_firing_ext *auth, void *data) {
  (void)auth;
  (void)data;
  tr_ctx *ctx = tr_state_ctx((tr_state *)s);
  if (!args_of(ctx, input, 2)) return TR_REFUSED;
  return give(ctx, tc_subst_of(ctx, tr_term_arg(ctx, input, 0), tr_term_arg(ctx, input, 1)), input, value, witness, work);
}

static tr_verdict p_image_of(const tr_state *s, tr_term input, tr_term *value, tr_term *witness, size_t *work,
                             const tr_firing_ext *auth, void *data) {
  (void)auth;
  (void)data;
  tr_ctx *ctx = tr_state_ctx((tr_state *)s);
  if (!args_of(ctx, input, 2)) return TR_REFUSED;
  return give(ctx, tc_image_of(ctx, tr_term_arg(ctx, input, 0), tr_term_arg(ctx, input, 1)), input, value, witness, work);
}

static tr_verdict p_abstract_of(const tr_state *s, tr_term input, tr_term *value, tr_term *witness, size_t *work,
                                const tr_firing_ext *auth, void *data) {
  (void)auth;
  (void)data;
  tr_ctx *ctx = tr_state_ctx((tr_state *)s);
  if (!args_of(ctx, input, 2)) return TR_REFUSED;
  return give(ctx, tc_abstract_of(ctx, tr_term_arg(ctx, input, 0), tr_term_arg(ctx, input, 1)), input, value, witness, work);
}

static tr_verdict p_open_of(const tr_state *s, tr_term input, tr_term *value, tr_term *witness, size_t *work,
                            const tr_firing_ext *auth, void *data) {
  (void)auth;
  (void)data;
  tr_ctx *ctx = tr_state_ctx((tr_state *)s);
  if (!args_of(ctx, input, 2)) return TR_REFUSED;
  return give(ctx, tc_open_of(ctx, tr_term_arg(ctx, input, 0), tr_term_arg(ctx, input, 1)), input, value, witness, work);
}

static tr_verdict p_member_of(const tr_state *s, tr_term input, tr_term *value, tr_term *witness, size_t *work,
                              const tr_firing_ext *auth, void *data) {
  (void)auth;
  (void)data;
  tr_ctx *ctx = tr_state_ctx((tr_state *)s);
  if (!args_of(ctx, input, 2)) return TR_REFUSED;
  return hold(ctx, tc_member_of(ctx, tr_term_arg(ctx, input, 0), tr_term_arg(ctx, input, 1)) == 1, input, value,
              witness, work);
}

static tr_verdict p_absent(const tr_state *s, tr_term input, tr_term *value, tr_term *witness, size_t *work,
                           const tr_firing_ext *auth, void *data) {
  (void)auth;
  (void)data;
  tr_ctx *ctx = tr_state_ctx((tr_state *)s);
  if (!args_of(ctx, input, 2)) return TR_REFUSED;
  return hold(ctx, tc_absent(ctx, tr_term_arg(ctx, input, 0), tr_term_arg(ctx, input, 1)), input, value, witness,
              work);
}

static tr_verdict p_atom_kind(const tr_state *s, tr_term input, tr_term *value, tr_term *witness, size_t *work,
                              const tr_firing_ext *auth, void *data) {
  (void)auth;
  (void)data;
  tr_ctx *ctx = tr_state_ctx((tr_state *)s);
  if (!args_of(ctx, input, 2)) return TR_REFUSED;
  return hold(ctx, tr_atom_kind(ctx, tr_term_arg(ctx, input, 0), tr_term_arg(ctx, input, 1)), input, value, witness,
              work);
}

const tc_call_provider tc_set_providers[] = {
  {"set-of", p_set_of, NULL},
  {"union-of", p_union_of, NULL},
  {"remove-of", p_remove_of, NULL},
  {"singleton-of", p_singleton_of, NULL},
  {"is-subst", p_subst_of, NULL},
  {"image-of", p_image_of, NULL},
  {"is-abstract", p_abstract_of, NULL},
  {"is-open", p_open_of, NULL},
  {"member-of", p_member_of, NULL},
  {"absent", p_absent, NULL},
  {"atom-kind", p_atom_kind, NULL},
};
const size_t tc_set_nproviders = sizeof tc_set_providers / sizeof *tc_set_providers;
