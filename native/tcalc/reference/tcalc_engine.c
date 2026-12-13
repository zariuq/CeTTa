/* tcalc_engine.c: Complete multi-step Transform Calculus engine over tcalc_ref.
 * C11, zero external dependencies. Works identically across TR_BACKEND_C,
 * TR_BACKEND_X86, and TR_BACKEND_CHECKED.
 */
#include "tcalc_engine.h"
#include "tcalc_ref_internal.h"

#include <ctype.h>
#include <errno.h>
#include <stdlib.h>
#include <string.h>

static void *xrealloc(void *p, size_t n) {
  void *q = realloc(p, n ? n : 1);
  if (!q) {
    fputs("tcalc_engine: out of memory\n", stderr);
    abort();
  }
  return q;
}

#define EGROW(arr, len, cap)                                  \
  do {                                                        \
    if ((len) >= (cap)) {                                     \
      (cap) = (cap) ? 2 * (cap) : 16;                         \
      (arr) = xrealloc((arr), (size_t)(cap) * sizeof *(arr)); \
    }                                                         \
  } while (0)

#define EDUP(src, n) ((n) ? memcpy(xrealloc(NULL, (size_t)(n) * sizeof *(src)), (src), (size_t)(n) * sizeof *(src)) : NULL)

/* ============================================================================================
 * S-expression parser & printer.
 * ========================================================================================== */

typedef struct {
  const char *p;
  bool bad;
  tr_ctx *c;
} sexpr_r;

/* What separates tokens: space, tab, return and newline, as TCalcSpec/Oracle.lean reads them
 * (w11 NC-6: isspace also took vertical tab and form feed). */
static bool s_space(char ch) { return ch == ' ' || ch == '\t' || ch == '\r' || ch == '\n'; }

static void s_skip(sexpr_r *r) {
  while (s_space(*r->p)) r->p++;
}

static bool s_atom_char(char ch) {
  return ch != '\0' && !s_space(ch) && ch != '(' && ch != ')';
}

static char *s_read_atom(sexpr_r *r, size_t *len_out) {
  s_skip(r);
  const char *start = r->p;
  while (s_atom_char(*r->p)) r->p++;
  size_t len = (size_t)(r->p - start);
  if (!len) {
    r->bad = true;
    return NULL;
  }
  char *buf = xrealloc(NULL, len + 1);
  memcpy(buf, start, len);
  buf[len] = '\0';
  if (len_out) *len_out = len;
  return buf;
}

static bool parse_u32_str(const char *s, uint32_t *out) {
  uint64_t v;
  if (!tr_parse_count(s, UINT32_MAX, &v)) return false;
  *out = (uint32_t)v;
  return true;
}

/* An index: decimal digits, below 2^61 (the OCaml twin's integers hold every index the step makes
 * from it). A longer token is a symbol. */
static bool parse_index_str(const char *s, uint64_t *out) {
  return tr_parse_count(s, (UINT64_C(1) << 61) - 1, out);
}

static char *estrdup(const char *src) {
  size_t n = strlen(src);
  char *d = xrealloc(NULL, n + 1);
  memcpy(d, src, n + 1);
  return d;
}

/* ---- Notation (TCalcSpec/Notation.lean) ------------------------------------------------------ */

/* A parsed expression: a token, a string literal, or a list whose head is a token. */
typedef struct tc_sx {
  int kind; /* 0 token, 1 string, 2 list */
  char *text;
  size_t len;
  struct tc_sx **args;
  uint32_t n, cap;
} tc_sx;

static void sx_free(tc_sx *x) {
  if (!x) return;
  for (uint32_t i = 0; i < x->n; i++) sx_free(x->args[i]);
  free(x->args);
  free(x->text);
  free(x);
}

static tc_sx *sx_parse(sexpr_r *r) {
  s_skip(r);
  if (*r->p == '\0' || *r->p == ')') {
    r->bad = true;
    return NULL;
  }
  tc_sx *x = xrealloc(NULL, sizeof *x);
  memset(x, 0, sizeof *x);
  if (*r->p == '"') {
    r->p++;
    size_t cap = 0;
    while (*r->p && *r->p != '"') {
      char ch = *r->p++;
      if (ch == '\\' && *r->p) ch = *r->p++;
      EGROW(x->text, x->len, cap);
      x->text[x->len++] = ch;
    }
    if (*r->p == '"') r->p++;
    else r->bad = true;
    EGROW(x->text, x->len, cap);
    x->text[x->len] = '\0';
    x->kind = 1;
    return x;
  }
  if (*r->p == '(') {
    r->p++;
    s_skip(r);
    /* () is the symbol () */
    if (*r->p == ')') {
      r->p++;
      x->text = estrdup("()");
      x->len = 2;
      return x;
    }
    x->kind = 2;
    /* a list whose first item is a list or a string literal is the tuple of its items, (, item ...),
     * as the paper compiler reads :fields ((bind S)) (TCalcSpec/Text.lean, parseSx) */
    if (*r->p == '(' || *r->p == '"') {
      x->text = estrdup(",");
      x->len = 1;
    } else {
      x->text = s_read_atom(r, &x->len);
      if (!x->text) return x;
    }
    for (;;) {
      s_skip(r);
      if (*r->p == ')') {
        r->p++;
        break;
      }
      if (*r->p == '\0') {
        r->bad = true;
        break;
      }
      tc_sx *a = sx_parse(r);
      if (a) {
        EGROW(x->args, x->n, x->cap);
        x->args[x->n++] = a;
      }
      if (r->bad) break;
    }
    return x;
  }
  x->text = s_read_atom(r, &x->len);
  return x;
}

/* What a token reads as by itself: an index below 2^61; a variable, local, name or fresh name below
 * 2^32; a number of any size; anything else a symbol. */
static tr_term atom_term(tr_ctx *c, const char *tok, size_t len) {
  uint32_t idx = 0;
  uint64_t bidx = 0;
  if (len >= 2 && tok[0] == '?' && parse_u32_str(tok + 1, &idx)) return tr_var(c, idx);
  if (len >= 2 && tok[0] == '$' && parse_u32_str(tok + 1, &idx)) return tr_local(c, idx);
  if (len >= 2 && tok[0] == '@' && parse_u32_str(tok + 1, &idx)) return tr_name(c, idx);
  if (len >= 2 && tok[0] == '#' && parse_u32_str(tok + 1, &idx)) return tr_fresh(c, idx);
  if (len >= 2 && tok[0] == '^' && parse_index_str(tok + 1, &bidx)) return tr_bvar(c, bidx);
  if (tr_number_token(tok)) return tr_number(c, tok, len);
  return tr_const(c, tok);
}

tr_term tc_atom_term(tr_ctx *ctx, const char *tok, size_t len) { return atom_term(ctx, tok, len); }

static bool is_unknown_tok(tr_ctx *c, const char *tok) {
  tr_term t = atom_term(c, tok, strlen(tok));
  tr_kind k = tr_term_kind(c, t);
  return k == TR_VAR || k == TR_LOCAL;
}
static bool dot_sym(const char *s) { size_t n = strlen(s); return n > 0 && s[n - 1] == '.'; }

/* The name a binder head "x." binds: a letter, then letters, digits or '_' (length into *len). */
static bool binder_name(const char *h, size_t *len) {
  size_t n = strlen(h);
  if (n < 2 || h[n - 1] != '.' || !isalpha((unsigned char)h[0])) return false;
  for (size_t i = 1; i + 1 < n; i++)
    if (!isalnum((unsigned char)h[i]) && h[i] != '_') return false;
  *len = n - 1;
  return true;
}

/* The symbol of the i-th parameter inside an expansion: no token spells it (it has a space). */
static bool param_idx(const char *s, uint32_t *i) {
  if (strncmp(s, "@param ", 7) != 0) return false;
  return parse_u32_str(s + 7, i);
}

static const tc_notation *find_notation(const tc_notations *nots, const char *h, uint32_t k) {
  if (!nots) return NULL;
  for (size_t i = 0; i < nots->n; i++)
    if (nots->v[i].arity == k && strcmp(nots->v[i].head, h) == 0) return &nots->v[i];
  return NULL;
}

/* An expansion with its arguments: the i-th parameter below e binders is the i-th argument lifted by e. */
static tr_term inst_body(tr_ctx *c, tr_term t, const tr_term *args, uint32_t nargs, uint32_t e) {
  tr_kind k = tr_term_kind(c, t);
  if (k == TR_LAM) return tr_lam(c, inst_body(c, tr_term_arg(c, t, 0), args, nargs, e + 1));
  if (k != TR_APP) return t;
  uint32_t n = tr_term_arity(c, t), sym = tr_term_symbol(c, t), pi = 0;
  if (n == 0) {
    if (param_idx(tr_symbol_name(c, sym), &pi) && pi < nargs) return e ? tr_shift_bvar(c, args[pi], (int32_t)e, 0) : args[pi];
    return t;
  }
  tr_term *buf = xrealloc(NULL, n * sizeof *buf);
  for (uint32_t i = 0; i < n; i++) buf[i] = inst_body(c, tr_term_arg(c, t, i), args, nargs, e);
  tr_term out = tr_app(c, sym, buf);
  free(buf);
  return out;
}

typedef struct {
  const char **v;
  uint32_t n, cap;
} name_env;

static tr_term read_app(tr_ctx *c, const tc_notations *nots, const char *h, tr_term *args, uint32_t n) {
  /* (h) with no arguments is the symbol h: a head that is a token of another kind has no reading */
  if (n == 0 && tr_term_kind(c, atom_term(c, h, strlen(h))) != TR_APP) return TR_NONE;
  if (n > 0 && is_unknown_tok(c, h)) {
    tr_term *full = xrealloc(NULL, (n + 1) * sizeof *full);
    full[0] = atom_term(c, h, strlen(h));
    memcpy(full + 1, args, n * sizeof *args);
    tr_term out = tr_app(c, tr_symbol(c, "@apply", n + 1), full);
    free(full);
    return out;
  }
  const tc_notation *nt = find_notation(nots, h, n);
  if (nt) return inst_body(c, nt->body, args, n, 0);
  return tr_app(c, tr_symbol(c, h, n), args);
}

/* Reading (TCalcSpec/Notation.lean, readSx). TR_NONE: no reading. */
static tr_term read_sx(tr_ctx *c, const tc_notations *nots, name_env *env, const tc_sx *x) {
  if (x->kind == 1) return tr_string(c, x->text, x->len);
  if (x->kind == 0) {
    /* `,` is the generic-tuple marker, not a symbol (TCalcSpec/Notation.lean, readSx) */
    if (dot_sym(x->text) || strcmp(x->text, ",") == 0) return TR_NONE;
    for (uint32_t i = env->n; i-- > 0;)
      if (strcmp(env->v[i], x->text) == 0) return tr_bvar(c, env->n - 1 - i);
    const tc_notation *nt = find_notation(nots, x->text, 0);
    if (nt) return nt->body;
    return atom_term(c, x->text, x->len);
  }
  size_t bl = 0;
  if (x->n == 1) {
    char *nm = NULL;
    const char *bind = NULL;
    if (binder_name(x->text, &bl)) {
      /* a binder name of any length (w11 NC-1: it was cut at 255 bytes) */
      nm = xrealloc(NULL, bl + 1);
      memcpy(nm, x->text, bl);
      nm[bl] = '\0';
      bind = nm;
    } else if (dot_sym(x->text)) return TR_NONE;
    else if (strcmp(x->text, "lam") == 0) bind = "";
    if (bind) {
      EGROW(env->v, env->n, env->cap);
      env->v[env->n++] = bind;
      tr_term b = read_sx(c, nots, env, x->args[0]);
      env->n--;
      free(nm);
      return b == TR_NONE ? TR_NONE : tr_lam(c, b);
    }
  } else if (dot_sym(x->text)) return TR_NONE;
  tr_term *args = x->n ? xrealloc(NULL, x->n * sizeof *args) : NULL;
  for (uint32_t i = 0; i < x->n; i++) {
    args[i] = read_sx(c, nots, env, x->args[i]);
    if (args[i] == TR_NONE) {
      free(args);
      return TR_NONE;
    }
  }
  tr_term out = read_app(c, nots, x->text, args, x->n);
  free(args);
  return out;
}

static tc_sx *sx_of_text(tr_ctx *c, const char *text) {
  sexpr_r r = {text, false, c};
  tc_sx *x = sx_parse(&r);
  s_skip(&r);
  if (r.bad || *r.p) {
    sx_free(x);
    return NULL;
  }
  return x;
}

tr_term tc_parse_sexpr_n(tr_ctx *ctx, const tc_notations *nots, const char *text) {
  tc_sx *x = sx_of_text(ctx, text);
  if (!x) return TR_NONE;
  name_env env = {0};
  tr_term t = read_sx(ctx, nots, &env, x);
  free(env.v);
  sx_free(x);
  return t;
}

tr_term tc_parse_sexpr(tr_ctx *ctx, const char *text) { return tc_parse_sexpr_n(ctx, NULL, text); }

/* ---- The step's own form, (rule NAME CLAUSE ...), read as tuples (TCalcSpec/Text.lean, readTuple) ---- */

/* A rule form as a tree: a token, or a list of items, its first item the head token. */
typedef struct rf_node {
  char *atom; /* NULL: a list */
  struct rf_node **item;
  size_t n;
} rf_node;

static rf_node *rf_atom(const char *a) {
  rf_node *nd = xrealloc(NULL, sizeof *nd);
  memset(nd, 0, sizeof *nd);
  nd->atom = estrdup(a);
  return nd;
}
static rf_node *rf_list(size_t n) {
  rf_node *nd = xrealloc(NULL, sizeof *nd);
  memset(nd, 0, sizeof *nd);
  nd->item = xrealloc(NULL, (n ? n : 1) * sizeof *nd->item);
  nd->n = n;
  return nd;
}
/* Trees are shared between the readings of a tailed rule; they are kept in one pool and freed at once. */
typedef struct { rf_node **v; size_t n, cap; } rf_pool;
static rf_node *rf_keep(rf_pool *pool, rf_node *nd) {
  EGROW(pool->v, pool->n, pool->cap);
  pool->v[pool->n++] = nd;
  return nd;
}
static void rf_pool_free(rf_pool *pool) {
  for (size_t i = 0; i < pool->n; i++) {
    free(pool->v[i]->atom);
    free(pool->v[i]->item);
    free(pool->v[i]);
  }
  free(pool->v);
}
static void rf_keep_tree(rf_pool *pool, rf_node *nd) {
  rf_keep(pool, nd);
  for (size_t i = 0; !nd->atom && i < nd->n; i++) rf_keep_tree(pool, nd->item[i]);
}
/* The rule-form syntax, as rule files and lessons are written: a token is a run of characters other
 * than space, a parenthesis and ';', which starts a comment to the end of the line; a list may be
 * empty, () being the empty tuple. */
typedef struct { const char *p; bool bad; } rf_text;
static void rf_skip(rf_text *r) {
  for (;;) {
    while (*r->p && isspace((unsigned char)*r->p)) r->p++;
    if (*r->p != ';') return;
    while (*r->p && *r->p != '\n') r->p++;
  }
}
static rf_node *rf_parse(rf_text *r) {
  rf_skip(r);
  if (*r->p == '(') {
    r->p++;
    rf_node *nd = rf_list(0);
    size_t cap = 0;
    for (;;) {
      rf_skip(r);
      if (!*r->p) { r->bad = true; return nd; }
      if (*r->p == ')') { r->p++; return nd; }
      rf_node *x = rf_parse(r);
      if (nd->n == cap) {
        cap = cap ? 2 * cap : 4;
        nd->item = xrealloc(nd->item, cap * sizeof *nd->item);
      }
      nd->item[nd->n++] = x;
      if (r->bad) return nd;
    }
  }
  if (!*r->p || *r->p == ')') {
    r->bad = true;
    return rf_atom("");
  }
  const char *start = r->p;
  while (*r->p && !isspace((unsigned char)*r->p) && *r->p != '(' && *r->p != ')' && *r->p != ';') r->p++;
  size_t len = (size_t)(r->p - start);
  char *a = xrealloc(NULL, len + 1);
  memcpy(a, start, len);
  a[len] = '\0';
  rf_node *nd = rf_atom(a);
  free(a);
  return nd;
}
/* The one form of TEXT, or NULL. */
static rf_node *rf_of_text(const char *text) {
  rf_text r = {text, false};
  rf_node *nd = rf_parse(&r);
  rf_skip(&r);
  if (r.bad || *r.p) {
    rf_pool pool = {0};
    rf_keep_tree(&pool, nd);
    rf_pool_free(&pool);
    return NULL;
  }
  return nd;
}
static bool rf_is_list(const rf_node *nd, const char *head) {
  return !nd->atom && nd->n > 0 && nd->item[0]->atom && strcmp(nd->item[0]->atom, head) == 0;
}

#define RF_MAX_LOCALS 64
#define RF_LIST_SYMBOL ","
typedef struct {
  tr_ctx *c;
  const char *binder;
  const char *names[RF_MAX_LOCALS];
  uint32_t nlocals;
  char *err;
} rf_reader;

static void rf_fail(rf_reader *rd, const char *msg, const char *what) {
  if (rd->err) return;
  size_t n = strlen(msg) + (what ? strlen(what) + 3 : 0) + 1;
  rd->err = xrealloc(NULL, n);
  snprintf(rd->err, n, what ? "%s: %s" : "%s", msg, what ? what : "");
}

/* A token of digits, perhaps after -. */
static tr_term rf_term(rf_reader *rd, const rf_node *nd) {
  if (rd->err) return TR_NONE;
  if (nd->atom) {
    if (nd->atom[0] == '$') {
      for (uint32_t i = 0; i < rd->nlocals; i++)
        if (strcmp(rd->names[i], nd->atom) == 0) return tr_local(rd->c, i);
      if (rd->nlocals == RF_MAX_LOCALS) {
        rf_fail(rd, "too many unknowns in one rule", NULL);
        return TR_NONE;
      }
      rd->names[rd->nlocals] = nd->atom;
      return tr_local(rd->c, rd->nlocals++);
    }
    uint64_t index;
    /* an index below 2^61, as the engine's reader reads one; a longer ^k is a symbol */
    if (rd->binder && nd->atom[0] == '^' && parse_index_str(nd->atom + 1, &index)) return tr_bvar(rd->c, index);
    if (tr_number_token(nd->atom)) return tr_number(rd->c, nd->atom, strlen(nd->atom));
    if (strcmp(nd->atom, ",") == 0) {
      rf_fail(rd, "`,` is the tuple marker, not a symbol", NULL);
      return TR_NONE;
    }
    return tr_const(rd->c, nd->atom);
  }
  if (nd->n == 0) return tr_const(rd->c, "()");
  /* (, item ...) is the tuple of its items: the marker is no element (TCalcSpec/Text.lean, readTuple) */
  size_t from = nd->item[0]->atom && strcmp(nd->item[0]->atom, ",") == 0 ? 1 : 0;
  tr_term *arg = xrealloc(NULL, (nd->n ? nd->n : 1) * sizeof *arg);
  for (size_t i = from; i < nd->n; i++) arg[i - from] = rf_term(rd, nd->item[i]);
  tr_term t = TR_NONE;
  if (rd->err) {
    free(arg);
    return TR_NONE;
  }
  if (from) {
    t = tr_app(rd->c, tr_symbol(rd->c, RF_LIST_SYMBOL, (uint32_t)(nd->n - 1)), arg);
    free(arg);
    return t;
  }
  if (rd->binder && rf_is_list(nd, rd->binder)) {
    if (nd->n != 2) rf_fail(rd, "a binder has one body", NULL);
    else t = tr_lam(rd->c, arg[1]);
  } else if (rd->binder && rf_is_list(nd, "@apply")) {
    if (nd->n < 2) rf_fail(rd, "(@apply F T ...) needs F", NULL);
    else t = tr_apply(rd->c, arg[1], arg + 2, (uint32_t)(nd->n - 2));
  } else if (rd->binder && rf_is_list(nd, "@text")) {
    if (nd->n != 2) rf_fail(rd, "(@text $V) takes one unknown", NULL);
    else t = tr_text(rd->c, arg[1]);
  } else {
    t = tr_app(rd->c, tr_symbol(rd->c, RF_LIST_SYMBOL, (uint32_t)nd->n), arg);
  }
  free(arg);
  if (t == TR_NONE) rf_fail(rd, "the step does not build this term", NULL);
  return t;
}

/* A side of an order check: a term, or the sum (+ A B) of two. */
static tr_term rf_guard_side(rf_reader *rd, const rf_node *nd) {
  if (!nd->atom && nd->n == 3 && nd->item[0]->atom && strcmp(nd->item[0]->atom, "+") == 0) {
    tr_term arg[2] = {rf_guard_side(rd, nd->item[1]), rf_guard_side(rd, nd->item[2])};
    return rd->err ? TR_NONE : tr_app(rd->c, tr_symbol(rd->c, "+", 2), arg);
  }
  return rf_term(rd, nd);
}

#define RF_PUSH(arr, n, x) ((arr) = xrealloc((arr), ((n) + 1) * sizeof *(arr)), (arr)[(n)++] = (x))

/* One reading of a rule form without a tail. */
static bool rf_read_one(tr_ctx *c, const char *binder, const rf_node *nd, tc_rule_form *out, char **err) {
  rf_reader rd = {.c = c, .binder = binder};
  memset(out, 0, sizeof *out);
  out->still = TR_NONE;
  if (nd->n < 2 || !nd->item[1]->atom) {
    *err = estrdup("a rule needs a name");
    return false;
  }
  tc_pat *takes = NULL, *reads = NULL;
  tc_make_pat *makes = NULL;
  tr_eq *tells = NULL;
  tr_guard *guards = NULL;
  size_t ntakes = 0, nreads = 0, nmakes = 0, ntells = 0, nguards = 0;
  uint32_t nfresh = 0;
  for (size_t i = 2; i < nd->n && !rd.err; i++) {
    const rf_node *cl = nd->item[i];
    if (cl->atom || cl->n == 0 || !cl->item[0]->atom) {
      rf_fail(&rd, "not a clause", NULL);
      break;
    }
    const char *kw = cl->item[0]->atom;
    if (cl->n == 1 && strcmp(kw, "open") == 0) { out->open = true; continue; }
    if (cl->n == 1 && strcmp(kw, "freeze") == 0) { out->freeze = true; continue; }
    if (cl->n == 1 && strcmp(kw, "general") == 0) { out->general = true; continue; }
    if (cl->n == 2 && strcmp(kw, "still") == 0) { out->still = rf_term(&rd, cl->item[1]); continue; }
    /* (symbol $x): the kind check; (name $x): the kind check and (absent (reserved $x)) */
    if (cl->n == 2 && (strcmp(kw, "symbol") == 0 || strcmp(kw, "name") == 0)) {
      tr_term x = rf_term(&rd, cl->item[1]);
      if (rd.err) continue;
      RF_PUSH(guards, nguards, ((tr_guard){.kind = TR_G_KIND, .a = x, .b = tr_const(c, "symbol")}));
      if (kw[0] == 'n') {
        tr_term fact[2] = {tr_const(c, "reserved"), x};
        RF_PUSH(guards, nguards,
                ((tr_guard){.kind = TR_G_NONE, .a = tr_app(c, tr_symbol(c, RF_LIST_SYMBOL, 2), fact)}));
      }
      continue;
    }
    /* (apart A B): the disequation (check (/= A B)) */
    if (cl->n == 3 && strcmp(kw, "apart") == 0) {
      tr_term a = rf_term(&rd, cl->item[1]), b = rf_term(&rd, cl->item[2]);
      RF_PUSH(guards, nguards, ((tr_guard){.kind = TR_G_DIFFERENT, .a = a, .b = b}));
      continue;
    }
    if (strcmp(kw, "new") == 0) {
      for (size_t j = 1; j < cl->n; j++) {
        tr_term x = rf_term(&rd, cl->item[j]);
        RF_PUSH(tells, ntells, ((tr_eq){x, tr_fresh(c, nfresh++)}));
      }
      continue;
    }
    for (size_t j = 1; j < cl->n && !rd.err; j++) {
      const rf_node *x = cl->item[j];
      if (strcmp(kw, "take") == 0) RF_PUSH(takes, ntakes, ((tc_pat){0, rf_term(&rd, x)}));
      else if (strcmp(kw, "read") == 0) RF_PUSH(reads, nreads, ((tc_pat){0, rf_term(&rd, x)}));
      else if (strcmp(kw, "make") == 0) RF_PUSH(makes, nmakes, ((tc_make_pat){0, rf_term(&rd, x), 0}));
      else if (strcmp(kw, "absent") == 0)
        RF_PUSH(guards, nguards, ((tr_guard){.kind = TR_G_NONE, .a = rf_term(&rd, x)}));
      else if (strcmp(kw, "tell") == 0 || strcmp(kw, "check") == 0) {
        if (x->atom || x->n != 3 || !x->item[0]->atom) {
          rf_fail(&rd, "expected (RELATION A B)", NULL);
          break;
        }
        const char *rel = x->item[0]->atom;
        bool order = strcmp(kw, "check") == 0 && rel[0] == '<';
        tr_term a = order ? rf_guard_side(&rd, x->item[1]) : rf_term(&rd, x->item[1]);
        tr_term b = order ? rf_guard_side(&rd, x->item[2]) : rf_term(&rd, x->item[2]);
        if (strcmp(kw, "tell") == 0) {
          if (strcmp(rel, "=") != 0) rf_fail(&rd, "a rule tells equations only", rel);
          else RF_PUSH(tells, ntells, ((tr_eq){a, b}));
        } else {
          tr_guard_kind k = strcmp(rel, "=") == 0 ? TR_G_EQUAL : strcmp(rel, "/=") == 0 ? TR_G_DIFFERENT
                          : strcmp(rel, "<") == 0 ? TR_G_LESS : strcmp(rel, "<=") == 0 ? TR_G_LE : (tr_guard_kind)-1;
          if ((int)k < 0) rf_fail(&rd, "a check the step does not read", rel);
          else RF_PUSH(guards, nguards, ((tr_guard){.kind = k, .a = a, .b = b}));
        }
      } else rf_fail(&rd, "a clause the step does not read", kw);
    }
  }
  if (!rd.err && out->still != TR_NONE) {
    while (out->still_read < nreads && reads[out->still_read].pattern != out->still) out->still_read++;
    if (out->still_read == nreads) rf_fail(&rd, "(still P): P is one of the rule's read patterns", NULL);
  }
  if (rd.err) {
    free(takes); free(reads); free(makes); free(tells); free(guards);
    *err = rd.err;
    return false;
  }
  tr_guard_ext *exts = xrealloc(NULL, (nguards ? nguards : 1) * sizeof *exts);
  memset(exts, 0, (nguards ? nguards : 1) * sizeof *exts);
  out->rule = (tc_rule){.name = estrdup(nd->item[1]->atom), .locals = rd.nlocals, .fresh = nfresh,
                        .takes = takes, .ntakes = ntakes, .reads = reads, .nreads = nreads, .makes = makes,
                        .nmakes = nmakes, .tells = tells, .ntells = ntells, .guards = guards,
                        .guard_exts = exts, .nguards = nguards};
  return true;
}

static bool rf_same(const rf_node *a, const rf_node *b) {
  if (a->atom || b->atom) return a->atom && b->atom && strcmp(a->atom, b->atom) == 0;
  if (a->n != b->n) return false;
  for (size_t i = 0; i < a->n; i++)
    if (!rf_same(a->item[i], b->item[i])) return false;
  return true;
}
static bool rf_has_tail(const rf_node *nd) {
  return !nd->atom && nd->n >= 2 && nd->item[nd->n - 2]->atom && strcmp(nd->item[nd->n - 2]->atom, ".") == 0 &&
         nd->item[nd->n - 1]->atom && nd->item[nd->n - 1]->atom[0] == '$';
}
static const rf_node *rf_find_tail(const rf_node *nd) {
  if (nd->atom) return NULL;
  if (rf_has_tail(nd)) return nd;
  for (size_t i = 0; i < nd->n; i++) {
    const rf_node *f = rf_find_tail(nd->item[i]);
    if (f) return f;
  }
  return NULL;
}
/* nd with every list equal to `tailed` replaced by `tuple`, and every other `var` by `list` */
static rf_node *rf_with_length(rf_pool *pool, const rf_node *nd, const rf_node *tailed, rf_node *tuple,
                               const char *var, rf_node *list) {
  if (!nd->atom && rf_same(nd, tailed)) return tuple;
  if (nd->atom) return strcmp(nd->atom, var) == 0 ? list : (rf_node *)nd;
  rf_node *out = rf_keep(pool, rf_list(nd->n));
  for (size_t i = 0; i < nd->n; i++) out->item[i] = rf_with_length(pool, nd->item[i], tailed, tuple, var, list);
  return out;
}
static void rf_of_length(rf_pool *pool, const rf_node *tailed, size_t k, const char *tag, rf_node **tuple,
                         rf_node **list) {
  size_t fixed = tailed->n - 2;
  char name[160];
  /* no fixed items, length 0: the atom (), as this parser reads `()` (Lean's ofLength: the empty list); both read as () */
  *tuple = fixed + k == 0 ? rf_keep(pool, rf_atom("()")) : rf_keep(pool, rf_list(fixed + k));
  *list = rf_keep(pool, rf_atom("end"));
  for (size_t i = 0; i < fixed; i++) (*tuple)->item[i] = tailed->item[i];
  for (size_t i = k; i-- > 0;) {
    snprintf(name, sizeof name, "%s%s.%zu", tailed->item[tailed->n - 1]->atom, tag, i + 1);
    rf_node *x = rf_keep(pool, rf_atom(name)), *cell = rf_keep(pool, rf_list(3));
    (*tuple)->item[fixed + i] = x;
    cell->item[0] = rf_keep(pool, rf_atom("more"));
    cell->item[1] = x;
    cell->item[2] = *list;
    *list = cell;
  }
}

typedef struct { tc_rule_form *v; size_t n, cap; } rf_forms;

static bool rf_read_lengths(tr_ctx *c, const char *binder, rf_pool *pool, const rf_node *nd, unsigned *serial,
                            rf_forms *forms, char **err) {
  /* in (check ... (/= A B) ...) a tail means every length: one check for each */
  for (size_t i = 2; i < nd->n; i++) {
    const rf_node *cl = nd->item[i];
    if (!rf_is_list(cl, "check")) continue;
    for (size_t j = 1; j < cl->n; j++) {
      const rf_node *tailed = rf_is_list(cl->item[j], "/=") ? rf_find_tail(cl->item[j]) : NULL;
      if (!tailed) continue;
      rf_node *check = rf_keep(pool, rf_list(cl->n - 1 + TC_MAX_REST + 1));
      rf_node *rule = rf_keep(pool, rf_list(nd->n));
      char tag[32];
      size_t at = 0;
      snprintf(tag, sizeof tag, "~%u", ++*serial);
      for (size_t x = 0; x < cl->n; x++) {
        if (x != j) { check->item[at++] = cl->item[x]; continue; }
        for (size_t k = 0; k <= TC_MAX_REST; k++) {
          rf_node *tuple, *list;
          rf_of_length(pool, tailed, k, tag, &tuple, &list);
          check->item[at++] = rf_with_length(pool, cl->item[j], tailed, tuple, tailed->item[tailed->n - 1]->atom, list);
        }
      }
      check->n = at;
      for (size_t x = 0; x < nd->n; x++) rule->item[x] = x == i ? check : nd->item[x];
      return rf_read_lengths(c, binder, pool, rule, serial, forms, err);
    }
  }
  const rf_node *tailed = rf_find_tail(nd);
  if (!tailed) {
    tc_rule_form f;
    if (!rf_read_one(c, binder, nd, &f, err)) return false;
    EGROW(forms->v, forms->n, forms->cap);
    forms->v[forms->n++] = f;
    return true;
  }
  for (size_t k = 0; k <= TC_MAX_REST; k++) {
    rf_node *tuple, *list;
    rf_of_length(pool, tailed, k, "", &tuple, &list);
    if (!rf_read_lengths(c, binder, pool, rf_with_length(pool, nd, tailed, tuple, tailed->item[tailed->n - 1]->atom, list),
                         serial, forms, err))
      return false;
  }
  return true;
}

void tc_rule_forms_free(tc_rule_form *forms, size_t n) {
  for (size_t i = 0; i < n; i++) {
    free((void *)forms[i].rule.name);
    free((void *)forms[i].rule.takes);
    free((void *)forms[i].rule.reads);
    free((void *)forms[i].rule.makes);
    free((void *)forms[i].rule.tells);
    free((void *)forms[i].rule.guards);
    free((void *)forms[i].rule.guard_exts);
  }
  free(forms);
}

tr_term tc_read_tuple(tr_ctx *ctx, const char *binder, const char *text, uint32_t *nlocals, char **err) {
  rf_node *nd = rf_of_text(text);
  if (!nd) {
    if (err) *err = estrdup("no term");
    return TR_NONE;
  }
  rf_pool pool = {0};
  rf_keep_tree(&pool, nd);
  rf_reader rd = {.c = ctx, .binder = binder};
  tr_term t = rf_term(&rd, nd);
  rf_pool_free(&pool);
  if (rd.err) {
    if (err) *err = rd.err;
    else free(rd.err);
    return TR_NONE;
  }
  if (nlocals) *nlocals = rd.nlocals;
  return t;
}

size_t tc_read_rule(tr_ctx *ctx, const char *binder, const char *text, tc_rule_form **out, char **err) {
  char *msg = NULL;
  *out = NULL;
  rf_node *nd = rf_of_text(text);
  if (!nd || !rf_is_list(nd, "rule")) {
    if (nd) {
      rf_pool p0 = {0};
      rf_keep_tree(&p0, nd);
      rf_pool_free(&p0);
    }
    if (err) *err = estrdup("not a (rule ...) form");
    return 0;
  }
  rf_pool pool = {0};
  rf_keep_tree(&pool, nd);
  rf_forms forms = {0};
  unsigned serial = 0;
  bool ok = rf_read_lengths(ctx, binder, &pool, nd, &serial, &forms, &msg);
  rf_pool_free(&pool);
  if (!ok) {
    tc_rule_forms_free(forms.v, forms.n);
    if (err) *err = msg;
    else free(msg);
    return 0;
  }
  *out = forms.v;
  return forms.n;
}

/* ---- Declaring (TCalcSpec/Notation.lean, declare) ---- */

static tr_term paramize(tr_ctx *c, tr_term t, char *const *ps, uint32_t np) {
  tr_kind k = tr_term_kind(c, t);
  if (k == TR_LAM) return tr_lam(c, paramize(c, tr_term_arg(c, t, 0), ps, np));
  if (k != TR_APP) return t;
  uint32_t n = tr_term_arity(c, t), sym = tr_term_symbol(c, t);
  if (n == 0) {
    const char *nm = tr_symbol_name(c, sym);
    for (uint32_t i = 0; i < np; i++)
      if (strcmp(nm, ps[i]) == 0) {
        char buf[32];
        snprintf(buf, sizeof buf, "@param %u", i);
        return tr_const(c, buf);
      }
    return t;
  }
  tr_term *buf = xrealloc(NULL, n * sizeof *buf);
  for (uint32_t i = 0; i < n; i++) buf[i] = paramize(c, tr_term_arg(c, t, i), ps, np);
  tr_term out = tr_app(c, sym, buf);
  free(buf);
  return out;
}

static bool mentions(tr_ctx *c, tr_term t, const char *f, uint32_t k) {
  tr_kind kd = tr_term_kind(c, t);
  if (kd == TR_LAM) return mentions(c, tr_term_arg(c, t, 0), f, k);
  if (kd != TR_APP) return false;
  uint32_t n = tr_term_arity(c, t);
  if (n == k && strcmp(tr_symbol_name(c, tr_term_symbol(c, t)), f) == 0) return true;
  for (uint32_t i = 0; i < n; i++)
    if (mentions(c, tr_term_arg(c, t, i), f, k)) return true;
  return false;
}

static bool bare_param(tr_ctx *c, tr_term t) {
  uint32_t i;
  return tr_term_kind(c, t) == TR_APP && tr_term_arity(c, t) == 0 &&
         param_idx(tr_symbol_name(c, tr_term_symbol(c, t)), &i);
}

/* (b): the two expansions' forms agree wherever neither has a parameter (an over-approximation). */
static bool may_overlap(tr_ctx *c, tr_term a, tr_term b, uint32_t *fuel) {
  if (*fuel == 0) return true;
  (*fuel)--;
  if (bare_param(c, a) || bare_param(c, b)) return true;
  tr_kind ka = tr_term_kind(c, a), kb = tr_term_kind(c, b);
  if (ka == TR_LAM && kb == TR_LAM) return may_overlap(c, tr_term_arg(c, a, 0), tr_term_arg(c, b, 0), fuel);
  if (ka == TR_APP && kb == TR_APP) {
    uint32_t n = tr_term_arity(c, a);
    if (n != tr_term_arity(c, b) ||
        strcmp(tr_symbol_name(c, tr_term_symbol(c, a)), tr_symbol_name(c, tr_term_symbol(c, b))) != 0)
      return false;
    for (uint32_t i = 0; i < n; i++)
      if (!may_overlap(c, tr_term_arg(c, a, i), tr_term_arg(c, b, i), fuel)) return false;
    return true;
  }
  return a == b;
}

static bool reserved_head(tr_ctx *c, const char *h) {
  if (!*h || strcmp(h, "lam") == 0 || strcmp(h, "notation") == 0 || strcmp(h, ",") == 0 || h[0] == '@' || dot_sym(h))
    return true;
  tr_term t = atom_term(c, h, strlen(h));
  return !(tr_term_kind(c, t) == TR_APP && tr_term_arity(c, t) == 0 && strcmp(tr_symbol_name(c, tr_term_symbol(c, t)), h) == 0);
}

/* An index of t below `depth` binders that points outside t. */
static bool has_loose(tr_ctx *ctx, tr_term t, uint64_t depth) {
  switch (tr_term_kind(ctx, t)) {
  case TR_BVAR: return tr_bvar_index(ctx, t) >= depth;
  case TR_LAM: return has_loose(ctx, tr_term_arg(ctx, t, 0), depth + 1);
  case TR_APP:
    for (uint32_t i = 0; i < tr_term_arity(ctx, t); i++)
      if (has_loose(ctx, tr_term_arg(ctx, t, i), depth)) return true;
    return false;
  default: return false;
  }
}

bool tc_declare_notation(tr_ctx *ctx, tc_notations *nots, const char *text, const char **why) {
  *why = "malformed";
  tc_sx *x = sx_of_text(ctx, text);
  if (!x) return false;
  bool ok = false;
  char **ps = NULL;
  uint32_t np = 0;
  const char *head = NULL;
  if (x->kind != 2 || strcmp(x->text, "notation") != 0 || x->n != 2) goto out;
  const tc_sx *lhs = x->args[0], *rhs = x->args[1];
  if (lhs->kind == 0) head = lhs->text;
  else if (lhs->kind == 2) {
    head = lhs->text;
    ps = xrealloc(NULL, (lhs->n + 1) * sizeof *ps);
    for (uint32_t i = 0; i < lhs->n; i++) {
      const tc_sx *a = lhs->args[i];
      if (a->kind != 0 || a->len < 2 || a->text[0] != '$' || is_unknown_tok(ctx, a->text)) goto out;
      for (uint32_t j = 0; j < np; j++)
        if (strcmp(ps[j], a->text) == 0) goto out;
      ps[np++] = a->text;
    }
  } else goto out;
  if (reserved_head(ctx, head)) {
    *why = "reserved";
    goto out;
  }
  if (find_notation(nots, head, np)) {
    *why = "duplicate";
    goto out;
  }
  name_env env = {0};
  tr_term t = read_sx(ctx, nots, &env, rhs);
  free(env.v);
  if (t == TR_NONE) {
    *why = "unread";
    goto out;
  }
  /* an index no binder of the expansion binds would capture a binder where it is used (w11 NC-4) */
  if (has_loose(ctx, t, 0)) {
    *why = "loose";
    goto out;
  }
  tr_term body = paramize(ctx, t, ps, np);
  bool params_ok = !bare_param(ctx, body);
  for (uint32_t i = 0; params_ok && i < np; i++) {
    char buf[32];
    snprintf(buf, sizeof buf, "@param %u", i);
    params_ok = mentions(ctx, body, buf, 0);
  }
  if (!params_ok) {
    *why = "params";
    goto out;
  }
  bool cyc = mentions(ctx, body, head, np);
  for (size_t i = 0; !cyc && i < nots->n; i++)
    cyc = mentions(ctx, body, nots->v[i].head, nots->v[i].arity) || mentions(ctx, nots->v[i].body, head, np);
  if (cyc) {
    *why = "cycle";
    goto out;
  }
  for (size_t i = 0; i < nots->n; i++) {
    uint32_t fuel = 100000;
    if (may_overlap(ctx, nots->v[i].body, body, &fuel)) {
      *why = "overlap";
      goto out;
    }
  }
  EGROW(nots->v, nots->n, nots->cap);
  nots->v[nots->n].head = estrdup(head);
  nots->v[nots->n].arity = np;
  nots->v[nots->n].body = body;
  nots->n++;
  ok = true;
  *why = NULL;
out:
  free(ps);
  sx_free(x);
  return ok;
}

void tc_notations_free(tc_notations *nots) {
  for (size_t i = 0; i < nots->n; i++) free(nots->v[i].head);
  free(nots->v);
  nots->v = NULL;
  nots->n = nots->cap = 0;
}

/* ---- Printing in notation mode (TCalcSpec/Notation.lean, printSx) ---- */

/* The term with every index below e absent and the others moved e in, below c binders of its own. */
static tr_term unlift_up(tr_ctx *c, tr_term t, uint32_t e, uint32_t cut) {
  tr_kind k = tr_term_kind(c, t);
  if (k == TR_BVAR) {
    uint64_t i = tr_bvar_index(c, t);
    if (i < cut) return t;
    if (i < (uint64_t)cut + e) return TR_NONE;
    return tr_bvar(c, i - e);
  }
  if (k == TR_LAM) {
    tr_term b = unlift_up(c, tr_term_arg(c, t, 0), e, cut + 1);
    return b == TR_NONE ? TR_NONE : tr_lam(c, b);
  }
  if (k != TR_APP) return t;
  uint32_t n = tr_term_arity(c, t);
  if (n == 0) return t;
  tr_term *buf = xrealloc(NULL, n * sizeof *buf);
  for (uint32_t i = 0; i < n; i++) {
    buf[i] = unlift_up(c, tr_term_arg(c, t, i), e, cut);
    if (buf[i] == TR_NONE) {
      free(buf);
      return TR_NONE;
    }
  }
  tr_term out = tr_app(c, tr_term_symbol(c, t), buf);
  free(buf);
  return out;
}

static bool match_body(tr_ctx *c, tr_term p, tr_term t, uint32_t e, tr_term *sigma, uint32_t ns) {
  tr_kind kp = tr_term_kind(c, p);
  if (kp == TR_APP && tr_term_arity(c, p) == 0) {
    uint32_t i;
    if (param_idx(tr_symbol_name(c, tr_term_symbol(c, p)), &i) && i < ns) {
      tr_term u = unlift_up(c, t, e, 0);
      if (u == TR_NONE) return false;
      if (sigma[i] == TR_NONE) sigma[i] = u;
      return sigma[i] == u;
    }
    return t == p;
  }
  if (kp == TR_APP) {
    if (tr_term_kind(c, t) != TR_APP || tr_term_symbol(c, t) != tr_term_symbol(c, p) ||
        tr_term_arity(c, t) != tr_term_arity(c, p))
      return false;
    for (uint32_t i = 0; i < tr_term_arity(c, p); i++)
      if (!match_body(c, tr_term_arg(c, p, i), tr_term_arg(c, t, i), e, sigma, ns)) return false;
    return true;
  }
  if (kp == TR_LAM)
    return tr_term_kind(c, t) == TR_LAM && match_body(c, tr_term_arg(c, p, 0), tr_term_arg(c, t, 0), e + 1, sigma, ns);
  return t == p;
}

static void atoms_of(tr_ctx *c, tr_term t, name_env *out) {
  tr_kind k = tr_term_kind(c, t);
  if (k == TR_LAM) {
    atoms_of(c, tr_term_arg(c, t, 0), out);
    return;
  }
  if (k != TR_APP) return;
  uint32_t n = tr_term_arity(c, t);
  if (n == 0) {
    EGROW(out->v, out->n, out->cap);
    out->v[out->n++] = tr_symbol_name(c, tr_term_symbol(c, t));
    return;
  }
  for (uint32_t i = 0; i < n; i++) atoms_of(c, tr_term_arg(c, t, i), out);
}

static bool env_has(const name_env *a, const char *s) {
  for (uint32_t i = 0; i < a->n; i++)
    if (strcmp(a->v[i], s) == 0) return true;
  return false;
}

/* Whether print_n writes t as a list or a string literal, not a token: a notation of arity above 0
 * folds it, or it is a binder, an application with arguments, the empty tuple or a string. A generic
 * tuple whose first element is so written is written without its `,` (TCalcSpec/Text.lean, sxTokens). */
static bool written_as_list_n(tr_ctx *c, const tc_notations *nots, tr_term t) {
  for (size_t ni = 0; nots && ni < nots->n; ni++) {
    const tc_notation *nt = &nots->v[ni];
    tr_term sig_small[8];
    tr_term *sigma = nt->arity <= 8 ? sig_small : xrealloc(NULL, nt->arity * sizeof *sigma);
    for (uint32_t i = 0; i < nt->arity; i++) sigma[i] = TR_NONE;
    bool m = match_body(c, nt->body, t, 0, sigma, nt->arity);
    for (uint32_t i = 0; m && i < nt->arity; i++) m = sigma[i] != TR_NONE;
    if (sigma != sig_small) free(sigma);
    if (m) return nt->arity > 0;
  }
  tr_kind k = tr_term_kind(c, t);
  if (k == TR_LAM || k == TR_STRING) return true;
  return k == TR_APP && (tr_term_arity(c, t) > 0 || strcmp(tr_symbol_name(c, tr_term_symbol(c, t)), ",") == 0);
}

static bool written_as_list(const tr_ctx *c, tr_term t) {
  tr_kind k = tr_term_kind(c, t);
  if (k == TR_LAM || k == TR_STRING) return true;
  return k == TR_APP && (tr_term_arity(c, t) > 0 || strcmp(tr_symbol_name(c, tr_term_symbol(c, t)), ",") == 0);
}

static void print_n(FILE *out, tr_ctx *c, const tc_notations *nots, name_env *env, tr_term t) {
  for (size_t ni = 0; nots && ni < nots->n; ni++) {
    const tc_notation *nt = &nots->v[ni];
    tr_term sig_small[8];
    tr_term *sigma = nt->arity <= 8 ? sig_small : xrealloc(NULL, nt->arity * sizeof *sigma);
    for (uint32_t i = 0; i < nt->arity; i++) sigma[i] = TR_NONE;
    bool m = match_body(c, nt->body, t, 0, sigma, nt->arity);
    for (uint32_t i = 0; m && i < nt->arity; i++) m = sigma[i] != TR_NONE;
    if (m) {
      if (nt->arity == 0) fputs(nt->head, out);
      else {
        fprintf(out, "(%s", nt->head);
        for (uint32_t i = 0; i < nt->arity; i++) {
          fputc(' ', out);
          print_n(out, c, nots, env, sigma[i]);
        }
        fputc(')', out);
      }
      if (sigma != sig_small) free(sigma);
      return;
    }
    if (sigma != sig_small) free(sigma);
  }
  tr_kind k = tr_term_kind(c, t);
  if (k == TR_LAM) {
    tr_term b = tr_term_arg(c, t, 0);
    name_env avoid = {0};
    for (uint32_t i = 0; i < env->n; i++) {
      EGROW(avoid.v, avoid.n, avoid.cap);
      avoid.v[avoid.n++] = env->v[i];
    }
    atoms_of(c, b, &avoid);
    for (size_t ni = 0; nots && ni < nots->n; ni++)
      if (nots->v[ni].arity == 0) {
        EGROW(avoid.v, avoid.n, avoid.cap);
        avoid.v[avoid.n++] = nots->v[ni].head;
      }
    char *nm;
    if (!env_has(&avoid, "x")) nm = estrdup("x");
    else if (!env_has(&avoid, "y")) nm = estrdup("y");
    else if (!env_has(&avoid, "z")) nm = estrdup("z");
    else {
      /* longer, in characters, than every name to avoid, as Notation.freshName counts (w11 NC-5) */
      size_t mx = 0;
      for (uint32_t i = 0; i < avoid.n; i++) {
        size_t chars = 0;
        for (const unsigned char *q = (const unsigned char *)avoid.v[i]; *q; q++) chars += (*q & 0xC0) != 0x80;
        if (chars > mx) mx = chars;
      }
      nm = xrealloc(NULL, mx + 2);
      memset(nm, 'x', mx + 1);
      nm[mx + 1] = '\0';
    }
    free(avoid.v);
    fprintf(out, "(%s. ", nm);
    EGROW(env->v, env->n, env->cap);
    env->v[env->n++] = nm;
    print_n(out, c, nots, env, b);
    env->n--;
    free(nm);
    fputc(')', out);
    return;
  }
  if (k == TR_BVAR) {
    uint64_t i = tr_bvar_index(c, t);
    if (i < env->n && env->v[env->n - 1 - i][0]) {
      fputs(env->v[env->n - 1 - i], out);
      return;
    }
    tc_print_sexpr(out, c, t);
    return;
  }
  if (k == TR_APP) {
    uint32_t n = tr_term_arity(c, t);
    const char *nm = tr_symbol_name(c, tr_term_symbol(c, t));
    if (strcmp(nm, ",") == 0 && (n == 0 || written_as_list_n(c, nots, tr_term_arg(c, t, 0)))) {
      /* the empty tuple (,), or a tuple written without its marker */
      fputs(n == 0 ? "(," : "(", out);
      for (uint32_t i = 0; i < n; i++) {
        if (i) fputc(' ', out);
        print_n(out, c, nots, env, tr_term_arg(c, t, i));
      }
      fputc(')', out);
      return;
    }
    if (n == 0) {
      fputs(nm, out);
      return;
    }
    uint32_t first = 0;
    if (strcmp(nm, "@apply") == 0 && n >= 2) {
      tr_kind hk = tr_term_kind(c, tr_term_arg(c, t, 0));
      if (hk == TR_VAR || hk == TR_LOCAL) {
        fputc('(', out);
        tc_print_sexpr(out, c, tr_term_arg(c, t, 0));
        first = 1;
      }
    }
    if (!first) fprintf(out, "(%s", nm);
    for (uint32_t i = first; i < n; i++) {
      fputc(' ', out);
      print_n(out, c, nots, env, tr_term_arg(c, t, i));
    }
    fputc(')', out);
    return;
  }
  tc_print_sexpr(out, c, t);
}

void tc_print_sexpr_n(FILE *out, tr_ctx *ctx, const tc_notations *nots, tr_term t) {
  name_env env = {0};
  print_n(out, ctx, nots, &env, t);
  free(env.v);
}

void tc_print_sexpr(FILE *out, const tr_ctx *c, tr_term t) {
  switch (tr_term_kind(c, t)) {
  case TR_CODE: fprintf(out, "%lld", (long long)tr_term_code(c, t)); return;
  case TR_BIGNAT: {
    size_t len = 0;
    const char *d = tr_term_bignum(c, t, &len);
    fwrite(d, 1, len, out);
    return;
  }
  case TR_NAME: fprintf(out, "@%u", tr_term_index(c, t)); return;
  case TR_VAR: fprintf(out, "?%u", tr_term_index(c, t)); return;
  case TR_LOCAL: fprintf(out, "$%u", tr_term_index(c, t)); return;
  case TR_FRESH: fprintf(out, "#%u", tr_term_index(c, t)); return;
  case TR_BVAR: fprintf(out, "^%llu", (unsigned long long)tr_bvar_index(c, t)); return;
  case TR_STRING: {
    size_t len = 0;
    const char *s = tr_term_string(c, t, &len);
    fputc('"', out);
    for (size_t i = 0; i < len; i++) {
      if (s[i] == '"' || s[i] == '\\') fputc('\\', out);
      fputc(s[i], out);
    }
    fputc('"', out);
    return;
  }
  case TR_LAM:
    fputs("(lam ", out);
    tc_print_sexpr(out, c, tr_term_arg(c, t, 0));
    fputc(')', out);
    return;
  case TR_APP: {
    uint32_t n = tr_term_arity(c, t);
    const char *nm = tr_symbol_name(c, tr_term_symbol(c, t));
    if (strcmp(nm, ",") == 0 && (n == 0 || written_as_list(c, tr_term_arg(c, t, 0)))) {
      /* the empty tuple (,), or a tuple written without its marker (TCalcSpec/Text.lean, sxTokens) */
      fputs(n == 0 ? "(," : "(", out);
      for (uint32_t i = 0; i < n; i++) {
        if (i) fputc(' ', out);
        tc_print_sexpr(out, c, tr_term_arg(c, t, i));
      }
      fputc(')', out);
      return;
    }
    if (n == 0) {
      fputs(nm, out);
      return;
    }
    fprintf(out, "(%s", nm);
    for (uint32_t i = 0; i < n; i++) {
      fputc(' ', out);
      tc_print_sexpr(out, c, tr_term_arg(c, t, i));
    }
    fputc(')', out);
    return;
  }
  }
}

/* ============================================================================================
 * Multi-argument occurrence index, planned sideways-binding WAM trail-only matching,
 * all 7 step disciplines, and incremental occurrence-driven sessions.
 * ========================================================================================== */

#define TC_IDX_MAX_ARGS 4u
#define TC_IDX_MAX_MEM  (2u + TC_IDX_MAX_ARGS)
#define TC_BID_NONE     UINT32_MAX

enum {
  TC_TAG_SPACE_ALL = 1u,
  TC_TAG_OPEN_TOP  = 2u,
  TC_TAG_HEAD      = 3u,
  TC_TAG_ARG_EXACT = 4u,
  TC_TAG_ARG_OPEN  = 5u
};

typedef struct {
  uint64_t a, b;
} tc_ikey;

typedef struct {
  tc_ikey  *keys;
  uint32_t *vals;
  size_t    n, cap;
} tc_imap;

typedef struct {
  uint64_t *keys;
  uint32_t *vals;
  size_t    n, tombs, cap;
} tc_occ_map;

typedef struct {
  uint32_t *entries;
  size_t    n, cap;
} tc_bvec;

typedef struct {
  uint32_t bid;
  uint32_t pos;
} tc_bmem;

typedef struct {
  tr_occ   id;
  uint32_t space;
  tr_term  label;
  uint32_t schema_locals;
  bool     alive;
  uint32_t next_free;
  uint8_t  nmem;
  tc_bmem  mem[TC_IDX_MAX_MEM];
} tc_occ_entry;

typedef struct {
  const tr_ctx *ctx;
  tc_imap       bmap;
  tc_bvec      *pool;
  size_t        npool, cappool;
  tc_occ_entry *entries;
  size_t        nentries, capentries;
  uint32_t      free_head;
  tc_occ_map    occ_map;
  uint32_t     *spaces;
  size_t        nspaces, capspaces;
} tc_index;

static uint64_t tc_hash128(uint64_t a, uint64_t b) {
  uint64_t h = a ^ (b * 0x9e3779b97f4a7c15ULL);
  h ^= h >> 30;
  h *= 0xbf58476d1ce4e5b9ULL;
  h ^= h >> 27;
  h *= 0x94d049bb133111ebULL;
  return h ^ (h >> 31);
}

static uint64_t tc_hash64(uint64_t x) {
  x ^= x >> 30;
  x *= 0xbf58476d1ce4e5b9ULL;
  x ^= x >> 27;
  x *= 0x94d049bb133111ebULL;
  return x ^ (x >> 31);
}

static void imap_free(tc_imap *m) {
  free(m->keys);
  free(m->vals);
  memset(m, 0, sizeof *m);
}

static void imap_rehash(tc_imap *m, size_t ncap) {
  tc_ikey *nk = xrealloc(NULL, ncap * sizeof *nk);
  uint32_t *nv = xrealloc(NULL, ncap * sizeof *nv);
  memset(nk, 0, ncap * sizeof *nk);
  size_t mask = ncap - 1;
  for (size_t i = 0; i < m->cap; i++) {
    if (m->keys[i].a == 0) continue;
    size_t j = (size_t)tc_hash128(m->keys[i].a, m->keys[i].b) & mask;
    while (nk[j].a != 0) j = (j + 1) & mask;
    nk[j] = m->keys[i];
    nv[j] = m->vals[i];
  }
  free(m->keys);
  free(m->vals);
  m->keys = nk;
  m->vals = nv;
  m->cap = ncap;
}

static uint32_t imap_find(const tc_imap *m, tc_ikey k) {
  if (!m->cap) return TC_BID_NONE;
  size_t mask = m->cap - 1;
  size_t j = (size_t)tc_hash128(k.a, k.b) & mask;
  for (;;) {
    if (m->keys[j].a == 0) return TC_BID_NONE;
    if (m->keys[j].a == k.a && m->keys[j].b == k.b) return m->vals[j];
    j = (j + 1) & mask;
  }
}

static uint32_t imap_put(tc_imap *m, tc_ikey k, uint32_t v) {
  if (!m->cap || (m->n + 1) * 2 >= m->cap) imap_rehash(m, m->cap ? m->cap * 2 : 64);
  size_t mask = m->cap - 1;
  size_t j = (size_t)tc_hash128(k.a, k.b) & mask;
  for (;;) {
    if (m->keys[j].a == 0) {
      m->keys[j] = k;
      m->vals[j] = v;
      m->n++;
      return v;
    }
    if (m->keys[j].a == k.a && m->keys[j].b == k.b) return m->vals[j];
    j = (j + 1) & mask;
  }
}

static void occ_map_free(tc_occ_map *m) {
  free(m->keys);
  free(m->vals);
  memset(m, 0, sizeof *m);
}

static void occ_map_rehash(tc_occ_map *m, size_t ncap) {
  uint64_t *nk = xrealloc(NULL, ncap * sizeof *nk);
  uint32_t *nv = xrealloc(NULL, ncap * sizeof *nv);
  memset(nk, 0, ncap * sizeof *nk);
  size_t mask = ncap - 1;
  for (size_t i = 0; i < m->cap; i++) {
    uint64_t k = m->keys[i];
    if (k == 0 || k == UINT64_MAX) continue;
    size_t j = (size_t)tc_hash64(k) & mask;
    while (nk[j] != 0) j = (j + 1) & mask;
    nk[j] = k;
    nv[j] = m->vals[i];
  }
  free(m->keys);
  free(m->vals);
  m->keys = nk;
  m->vals = nv;
  m->cap = ncap;
  m->tombs = 0;
}

static uint32_t occ_map_find(const tc_occ_map *m, tr_occ id) {
  if (!m->cap || id == 0) return TC_BID_NONE;
  size_t mask = m->cap - 1;
  size_t j = (size_t)tc_hash64(id) & mask;
  for (;;) {
    uint64_t k = m->keys[j];
    if (k == 0) return TC_BID_NONE;
    if (k == id) return m->vals[j];
    j = (j + 1) & mask;
  }
}

static void occ_map_put(tc_occ_map *m, tr_occ id, uint32_t entry_idx) {
  if (!m->cap || (m->n + m->tombs + 1) * 2 >= m->cap) {
    size_t ncap = m->cap ? m->cap : 64;
    if (m->n * 2 >= ncap) ncap *= 2;
    occ_map_rehash(m, ncap);
  }
  size_t mask = m->cap - 1;
  size_t j = (size_t)tc_hash64(id) & mask;
  size_t first_tomb = SIZE_MAX;
  for (;;) {
    uint64_t k = m->keys[j];
    if (k == 0) {
      size_t slot = first_tomb != SIZE_MAX ? first_tomb : j;
      if (first_tomb != SIZE_MAX) m->tombs--;
      m->keys[slot] = id;
      m->vals[slot] = entry_idx;
      m->n++;
      return;
    }
    if (k == UINT64_MAX && first_tomb == SIZE_MAX) first_tomb = j;
    else if (k == id) {
      m->vals[j] = entry_idx;
      return;
    }
    j = (j + 1) & mask;
  }
}

static void occ_map_del(tc_occ_map *m, tr_occ id) {
  if (!m->cap || id == 0) return;
  size_t mask = m->cap - 1;
  size_t j = (size_t)tc_hash64(id) & mask;
  for (;;) {
    uint64_t k = m->keys[j];
    if (k == 0) return;
    if (k == id) {
      m->keys[j] = UINT64_MAX;
      m->n--;
      m->tombs++;
      return;
    }
    j = (j + 1) & mask;
  }
}

/* (@apply F T ...) and (@text V): what such a term stands for is known only at a solution. */
static bool is_apply_sym(const tr_ctx *c, uint32_t sym) {
  const char *nm = tr_symbol_name(c, sym);
  return nm && nm[0] == '@' && (strcmp(nm, "@apply") == 0 || strcmp(nm, "@text") == 0);
}

static bool term_top_is_open(const tr_ctx *c, tr_term t) {
  if (t == TR_NONE) return true;
  tr_kind k = tr_term_kind(c, t);
  if (k == TR_VAR || k == TR_LOCAL || k == TR_FRESH) return true;
  if (k == TR_APP && is_apply_sym(c, tr_term_symbol(c, t))) return true;
  return false;
}

static tc_ikey make_ikey(uint8_t tag, uint8_t pos, uint32_t space, uint32_t hi, uint32_t lo) {
  return (tc_ikey){
      ((uint64_t)tag << 40) | ((uint64_t)pos << 32) | (uint64_t)space,
      ((uint64_t)hi << 32) | (uint64_t)lo};
}

static tc_ikey make_head_key(const tr_ctx *c, uint32_t space, tr_term t) {
  tr_kind k = tr_term_kind(c, t);
  if (k == TR_APP) return make_ikey(TC_TAG_HEAD, 0, space, 0u, tr_term_symbol(c, t));
  if (k == TR_LAM) return make_ikey(TC_TAG_HEAD, 0, space, 1u, 0u);
  return make_ikey(TC_TAG_HEAD, 0, space, 2u, t);
}

static uint32_t idx_get_or_create_bucket(tc_index *idx, tc_ikey k) {
  uint32_t bid = imap_find(&idx->bmap, k);
  if (bid != TC_BID_NONE) return bid;
  EGROW(idx->pool, idx->npool, idx->cappool);
  bid = (uint32_t)idx->npool++;
  idx->pool[bid] = (tc_bvec){NULL, 0, 0};
  imap_put(&idx->bmap, k, bid);
  return bid;
}

static void idx_register_space(tc_index *idx, uint32_t sp) {
  for (size_t i = 0; i < idx->nspaces; i++)
    if (idx->spaces[i] == sp) return;
  EGROW(idx->spaces, idx->nspaces, idx->capspaces);
  idx->spaces[idx->nspaces++] = sp;
}

static void idx_attach(tc_index *idx, uint32_t eidx, tc_ikey k) {
  uint32_t bid = idx_get_or_create_bucket(idx, k);
  tc_bvec *bv = &idx->pool[bid];
  EGROW(bv->entries, bv->n, bv->cap);
  uint32_t pos = (uint32_t)bv->n;
  bv->entries[bv->n++] = eidx;
  tc_occ_entry *e = &idx->entries[eidx];
  e->mem[e->nmem++] = (tc_bmem){bid, pos};
}

static void tc_index_init(tc_index *idx, const tr_ctx *ctx) {
  memset(idx, 0, sizeof *idx);
  idx->ctx = ctx;
  idx->free_head = TC_BID_NONE;
}

static void tc_index_free(tc_index *idx) {
  for (size_t i = 0; i < idx->npool; i++) free(idx->pool[i].entries);
  free(idx->pool);
  free(idx->entries);
  free(idx->spaces);
  imap_free(&idx->bmap);
  occ_map_free(&idx->occ_map);
  memset(idx, 0, sizeof *idx);
}

static uint32_t tc_index_add_row(tc_index *idx, tr_index_row row) {
  tr_occ id = row.id;
  tr_term lbl = row.label;
  uint32_t sp = row.space;
  uint32_t sl = row.schema;
  uint32_t existing = occ_map_find(&idx->occ_map, id);
  if (existing != TC_BID_NONE) return existing;
  idx_register_space(idx, sp);

  uint32_t eidx;
  if (idx->free_head != TC_BID_NONE) {
    eidx = idx->free_head;
    idx->free_head = idx->entries[eidx].next_free;
  } else {
    EGROW(idx->entries, idx->nentries, idx->capentries);
    eidx = (uint32_t)idx->nentries++;
  }
  idx->entries[eidx] = (tc_occ_entry){id, sp, lbl, sl, true, TC_BID_NONE, 0, {{0, 0}}};
  occ_map_put(&idx->occ_map, id, eidx);

  idx_attach(idx, eidx, make_ikey(TC_TAG_SPACE_ALL, 0, sp, 0, 0));
  if (term_top_is_open(idx->ctx, lbl)) {
    idx_attach(idx, eidx, make_ikey(TC_TAG_OPEN_TOP, 0, sp, 0, 0));
  } else {
    idx_attach(idx, eidx, make_head_key(idx->ctx, sp, lbl));
    if (tr_term_kind(idx->ctx, lbl) == TR_APP) {
      uint32_t sym = tr_term_symbol(idx->ctx, lbl);
      uint32_t nargs = tr_term_arity(idx->ctx, lbl);
      uint32_t lim = nargs < TC_IDX_MAX_ARGS ? nargs : TC_IDX_MAX_ARGS;
      for (uint32_t pos = 0; pos < lim; pos++) {
        tr_term a = tr_term_arg(idx->ctx, lbl, pos);
        if (tr_term_is_rigid(idx->ctx, a))
          idx_attach(idx, eidx, make_ikey(TC_TAG_ARG_EXACT, (uint8_t)pos, sp, sym, a));
        else
          idx_attach(idx, eidx, make_ikey(TC_TAG_ARG_OPEN, (uint8_t)pos, sp, sym, 0));
      }
    }
  }
  return eidx;
}

static void tc_index_add_visited(void *env, tr_index_row row) {
  tc_index_add_row(env, row);
}

static void tc_index_remove(tc_index *idx, tr_occ id) {
  uint32_t eidx = occ_map_find(&idx->occ_map, id);
  if (eidx == TC_BID_NONE) return;
  tc_occ_entry *e = &idx->entries[eidx];
  if (!e->alive) return;
  for (uint8_t m = 0; m < e->nmem; m++) {
    uint32_t bid = e->mem[m].bid;
    uint32_t pos = e->mem[m].pos;
    tc_bvec *bv = &idx->pool[bid];
    uint32_t last = (uint32_t)(--bv->n);
    if (pos != last) {
      uint32_t moved = bv->entries[last];
      bv->entries[pos] = moved;
      tc_occ_entry *me = &idx->entries[moved];
      for (uint8_t k = 0; k < me->nmem; k++) {
        if (me->mem[k].bid == bid) {
          me->mem[k].pos = pos;
          break;
        }
      }
    }
  }
  e->alive = false;
  e->nmem = 0;
  e->next_free = idx->free_head;
  idx->free_head = eidx;
  occ_map_del(&idx->occ_map, id);
}

static void tc_index_build(tc_index *idx, const tr_state *s) {
  tc_index_init(idx, tr_state_ctx(s));
  tr_visit_index_rows(s, tc_index_add_visited, idx);
}

/* Instantiate a pattern node through current bound locals + state frame bindings. */
static tr_term inst_for_index(const tr_state *s, tr_term t, const tr_term *loc_bind, uint32_t nlocals,
                              int depth) {
  if (depth > 16 || t == TR_NONE) return t;
  const tr_ctx *c = tr_state_ctx(s);
  switch (tr_term_kind(c, t)) {
  case TR_LOCAL: {
    uint32_t i = tr_term_index(c, t);
    if (i < nlocals && loc_bind[i] != TR_NONE)
      return inst_for_index(s, loc_bind[i], loc_bind, nlocals, depth + 1);
    return t;
  }
  case TR_VAR: {
    tr_term r = tr_resolve(s, t);
    return r;
  }
  default:
    return t;
  }
}

typedef struct {
  uint32_t  bids_stk[16];
  uint32_t *bids;
  size_t    nbids, capbids;
  size_t    total;
} tc_cand_plan;

static void plan_init(tc_cand_plan *pl) {
  pl->bids = pl->bids_stk;
  pl->nbids = 0;
  pl->capbids = 16;
  pl->total = 0;
}

static void plan_free(tc_cand_plan *pl) {
  if (pl->bids != pl->bids_stk) free(pl->bids);
  pl->bids = pl->bids_stk;
  pl->nbids = 0;
  pl->capbids = 16;
  pl->total = 0;
}

static void plan_move(tc_cand_plan *dst, tc_cand_plan *src) {
  plan_free(dst);
  dst->nbids = src->nbids;
  dst->capbids = src->capbids;
  dst->total = src->total;
  if (src->bids == src->bids_stk) {
    if (src->nbids) memcpy(dst->bids_stk, src->bids_stk, src->nbids * sizeof *dst->bids_stk);
    dst->bids = dst->bids_stk;
  } else {
    dst->bids = src->bids;
    src->bids = src->bids_stk;
    src->nbids = 0;
    src->capbids = 16;
  }
}

static void plan_push(const tc_index *idx, tc_cand_plan *pl, uint32_t bid) {
  if (bid == TC_BID_NONE || idx->pool[bid].n == 0) return;
  if (pl->nbids >= pl->capbids) {
    size_t ncap = pl->capbids * 2;
    uint32_t *nb = xrealloc(pl->bids == pl->bids_stk ? NULL : pl->bids, ncap * sizeof *nb);
    if (pl->bids == pl->bids_stk) memcpy(nb, pl->bids_stk, pl->nbids * sizeof *nb);
    pl->bids = nb;
    pl->capbids = ncap;
  }
  pl->bids[pl->nbids++] = bid;
  pl->total += idx->pool[bid].n;
}

static void plan_space_query(const tc_index *idx, const tr_state *s, uint32_t sp,
                             tr_term pat, const tr_term *loc_bind, uint32_t nlocals,
                             tc_cand_plan *pl) {
  const tr_ctx *c = idx->ctx;
  if (tr_state_has_theory(s)) {
    plan_push(idx, pl, imap_find(&idx->bmap, make_ikey(TC_TAG_SPACE_ALL, 0, sp, 0, 0)));
    return;
  }
  tr_term top = inst_for_index(s, pat, loc_bind, nlocals, 0);
  if (term_top_is_open(c, top)) {
    plan_push(idx, pl, imap_find(&idx->bmap, make_ikey(TC_TAG_SPACE_ALL, 0, sp, 0, 0)));
    return;
  }
  uint32_t b_open_top = imap_find(&idx->bmap, make_ikey(TC_TAG_OPEN_TOP, 0, sp, 0, 0));
  uint32_t b_head = imap_find(&idx->bmap, make_head_key(c, sp, top));
  if (tr_term_kind(c, top) != TR_APP) {
    plan_push(idx, pl, b_head);
    plan_push(idx, pl, b_open_top);
    return;
  }
  uint32_t sym = tr_term_symbol(c, top);
  uint32_t nargs = tr_term_arity(c, top);
  uint32_t lim = nargs < TC_IDX_MAX_ARGS ? nargs : TC_IDX_MAX_ARGS;
  uint32_t best_main = b_head;
  uint32_t best_spill = TC_BID_NONE;
  size_t best_cost = b_head == TC_BID_NONE ? 0 : idx->pool[b_head].n;
  for (uint32_t pos = 0; pos < lim && best_cost > 0; pos++) {
    tr_term pa = inst_for_index(s, tr_term_arg(c, top, pos), loc_bind, nlocals, 0);
    if (tr_term_is_rigid(c, pa)) {
      uint32_t b_ex = imap_find(&idx->bmap, make_ikey(TC_TAG_ARG_EXACT, (uint8_t)pos, sp, sym, pa));
      uint32_t b_op = imap_find(&idx->bmap, make_ikey(TC_TAG_ARG_OPEN, (uint8_t)pos, sp, sym, 0));
      size_t cost = (b_ex == TC_BID_NONE ? 0 : idx->pool[b_ex].n) +
                    (b_op == TC_BID_NONE ? 0 : idx->pool[b_op].n);
      if (cost < best_cost) {
        best_cost = cost;
        best_main = b_ex;
        best_spill = b_op;
      }
    }
  }
  plan_push(idx, pl, best_main);
  plan_push(idx, pl, best_spill);
  plan_push(idx, pl, b_open_top);
}

static void tc_index_plan(const tc_index *idx, const tr_state *s, uint32_t sp,
                          tr_term pat, const tr_term *loc_bind, uint32_t nlocals,
                          tc_cand_plan *pl) {
  plan_init(pl);
  if (sp == TR_SPACE_ANY) {
    for (size_t i = 0; i < idx->nspaces; i++)
      plan_space_query(idx, s, idx->spaces[i], pat, loc_bind, nlocals, pl);
  } else {
    plan_space_query(idx, s, sp, pat, loc_bind, nlocals, pl);
  }
}

/* Sound structural pre-match between a rule leg pattern and a candidate occurrence label.
 * Binds unbound locals ONLY to completely ground subterms so backtracking is O(bindings)
 * and no valid match (including open frame vars, stored schemas, or Miller patterns) can
 * ever be pruned. `under` counts the binders of the pattern around `pat`. An unknown below a
 * binder stands for a term from outside it: its value is the label's subterm lowered, which is
 * that subterm only when no index of it points past the binder, so below a binder an unknown
 * is neither bound here nor compared. */
static bool leg_prematch_at(const tr_state *s, tr_term pat, tr_term lbl, uint32_t schema_locals,
                            tr_term *loc_bind, uint32_t nlocals,
                            uint32_t *loc_trail, size_t *loc_ntrail, int depth, int under) {
  if (depth > 16 || pat == TR_NONE || lbl == TR_NONE) return true;
  const tr_ctx *c = tr_state_ctx(s);
  tr_kind pk = tr_term_kind(c, pat);
  if (pk == TR_LOCAL) {
    if (under > 0) return true;
    uint32_t i = tr_term_index(c, pat);
    if (i < nlocals) {
      if (loc_bind[i] != TR_NONE) {
        pat = loc_bind[i];
        pk = tr_term_kind(c, pat);
      } else {
        if (schema_locals == 0 && tr_term_is_rigid(c, lbl)) {
          loc_bind[i] = lbl;
          loc_trail[(*loc_ntrail)++] = i;
        }
        return true;
      }
    } else {
      return true;
    }
  }
  if (pk == TR_VAR) {
    if (under > 0) return true;
    pat = tr_resolve(s, pat);
    pk = tr_term_kind(c, pat);
    if (pk == TR_VAR) return true;
  }
  if (pk == TR_FRESH) return true;
  if (pk == TR_APP && is_apply_sym(c, tr_term_symbol(c, pat))) return true;

  tr_kind lk = tr_term_kind(c, lbl);
  if (lk == TR_VAR || lk == TR_LOCAL || lk == TR_FRESH) return true;
  if (lk == TR_APP && is_apply_sym(c, tr_term_symbol(c, lbl))) return true;

  if (pk != lk) return false;
  switch (pk) {
  case TR_CODE:
  case TR_BIGNAT:
  case TR_STRING:
  case TR_NAME:
  case TR_BVAR:
    return pat == lbl;
  case TR_LAM:
    return leg_prematch_at(s, tr_term_arg(c, pat, 0), tr_term_arg(c, lbl, 0), schema_locals,
                           loc_bind, nlocals, loc_trail, loc_ntrail, depth + 1, under + 1);
  case TR_APP: {
    uint32_t sym = tr_term_symbol(c, pat);
    uint32_t n = tr_term_arity(c, pat);
    if (sym != tr_term_symbol(c, lbl) || n != tr_term_arity(c, lbl)) return false;
    for (uint32_t i = 0; i < n; i++) {
      if (!leg_prematch_at(s, tr_term_arg(c, pat, i), tr_term_arg(c, lbl, i), schema_locals,
                           loc_bind, nlocals, loc_trail, loc_ntrail, depth + 1, under))
        return false;
    }
    return true;
  }
  default:
    return true;
  }
}

static bool leg_prematch(const tr_state *s, tr_term pat, tr_term lbl, uint32_t schema_locals,
                         tr_term *loc_bind, uint32_t nlocals,
                         uint32_t *loc_trail, size_t *loc_ntrail, int depth) {
  return leg_prematch_at(s, pat, lbl, schema_locals, loc_bind, nlocals, loc_trail, loc_ntrail, depth, 0);
}

void tc_match_list_free(tc_match_list *list) {
  if (!list) return;
  for (size_t i = 0; i < list->count; i++) {
    free(list->items[i].take_ids);
    free(list->items[i].read_ids);
    free(list->items[i].made_ids);
    tr_state_free(list->items[i].next);
  }
  free(list->items);
  list->items = NULL;
  list->count = list->cap = 0;
}

typedef struct {
  tr_state       *work; /* mutable state for zero-clone WAM trail-only tr_admits_ext */
  const tc_index *idx;
  const tc_rule  *r;
  size_t          rule_idx;
  size_t          nlegs;
  tr_occ         *take_ids;
  tr_occ         *read_ids;
  bool           *leg_done;
  tr_term        *loc_bind;
  uint32_t       *loc_trail;
  size_t          loc_ntrail;
  bool            ignore_guards;
  bool            materialize_next;
  bool            structural_prefilter;
  size_t          pin_leg;   /* SIZE_MAX if none */
  uint32_t        pin_eidx;
  tc_match_list  *out;
} match_ctx;

static bool id_in_arr(const tr_occ *arr, size_t n, tr_occ id) {
  for (size_t i = 0; i < n; i++)
    if (arr[i] == id) return true;
  return false;
}

static bool engine_space_matches(uint32_t g_space, uint32_t occ_space) {
  return g_space == TR_SPACE_ANY || g_space == occ_space;
}

static int cmp_match_key(const void *pa, const void *pb) {
  const tc_match *a = (const tc_match *)pa;
  const tc_match *b = (const tc_match *)pb;
  if (a->rule_idx != b->rule_idx) return a->rule_idx < b->rule_idx ? -1 : 1;
  if (a->ntakes != b->ntakes) return a->ntakes < b->ntakes ? -1 : 1;
  for (size_t i = 0; i < a->ntakes; i++)
    if (a->take_ids[i] != b->take_ids[i]) return a->take_ids[i] < b->take_ids[i] ? -1 : 1;
  if (a->nreads != b->nreads) return a->nreads < b->nreads ? -1 : 1;
  for (size_t i = 0; i < a->nreads; i++)
    if (a->read_ids[i] != b->read_ids[i]) return a->read_ids[i] < b->read_ids[i] ? -1 : 1;
  return 0;
}

static void sort_and_dedup_matches(tc_match_list *list) {
  if (!list || list->count <= 1) return;
  qsort(list->items, list->count, sizeof *list->items, cmp_match_key);
  size_t w = 1;
  for (size_t i = 1; i < list->count; i++) {
    if (cmp_match_key(&list->items[w - 1], &list->items[i]) == 0) {
      free(list->items[i].take_ids);
      free(list->items[i].read_ids);
      free(list->items[i].made_ids);
      tr_state_free(list->items[i].next);
    } else {
      if (w != i) list->items[w] = list->items[i];
      w++;
    }
  }
  list->count = w;
}

static void try_rule_instance(match_ctx *mc) {
  const tc_rule *r = mc->r;
  tr_use takes_stk[16], reads_stk[16];
  tr_make makes_stk[16];
  uint32_t msp_stk[16];
  tr_use *takes = r->ntakes <= 16 ? takes_stk : xrealloc(NULL, r->ntakes * sizeof *takes);
  tr_use *reads = r->nreads <= 16 ? reads_stk : xrealloc(NULL, r->nreads * sizeof *reads);
  tr_make *makes = r->nmakes <= 16 ? makes_stk : xrealloc(NULL, r->nmakes * sizeof *makes);
  uint32_t *make_spaces = r->nmakes <= 16 ? msp_stk : xrealloc(NULL, r->nmakes * sizeof *make_spaces);
  for (size_t i = 0; i < r->ntakes; i++) takes[i] = (tr_use){r->takes[i].pattern, mc->take_ids[i]};
  for (size_t i = 0; i < r->nreads; i++) reads[i] = (tr_use){r->reads[i].pattern, mc->read_ids[i]};
  for (size_t i = 0; i < r->nmakes; i++) {
    makes[i] = (tr_make){r->makes[i].label, 0, r->makes[i].schema_locals};
    make_spaces[i] = r->makes[i].space;
  }
  tr_firing f = {
      r->locals, r->fresh, takes, r->ntakes, reads, r->nreads,
      makes, r->nmakes, r->tells, r->ntells, r->apart, r->napart,
      mc->ignore_guards ? NULL : r->guards, mc->ignore_guards ? 0 : r->nguards};
  tr_firing_ext ext = {
      make_spaces, mc->ignore_guards ? NULL : r->guard_exts, r->ask_cut, NULL, NULL, false, 0,
      r->grade == 0.0 ? 1.0 : r->grade, false, NULL, NULL, false};

  /* WAM trail-only admission check: ZERO state cloning on candidates! */
  if (tr_admits_ext(mc->work, &f, &ext, NULL) == TR_ADMITTED) {
    tr_state *next = NULL;
    tr_occ *made_ids = NULL;
    if (mc->materialize_next) {
      next = tr_state_clone(mc->work);
      made_ids = r->nmakes ? xrealloc(NULL, r->nmakes * sizeof *made_ids) : NULL;
      tr_result res = {0};
      res.made = made_ids;
      if (tr_fire_ext(next, &f, &ext, &res) != TR_ADMITTED) {
        tr_state_free(next);
        free(made_ids);
        next = NULL;
        made_ids = NULL;
        goto cleanup;
      }
    }
    EGROW(mc->out->items, mc->out->count, mc->out->cap);
    mc->out->items[mc->out->count++] = (tc_match){
        mc->rule_idx,
        EDUP(mc->take_ids, r->ntakes), r->ntakes,
        EDUP(mc->read_ids, r->nreads), r->nreads,
        next, made_ids, r->nmakes,
        r->rate > 0.0 ? r->rate : 1.0, 0.0};
  }
cleanup:
  if (takes != takes_stk) free(takes);
  if (reads != reads_stk) free(reads);
  if (makes != makes_stk) free(makes);
  if (make_spaces != msp_stk) free(make_spaces);
}

static bool leg_occ_allowed(const match_ctx *mc, size_t leg, tr_occ id) {
  const tc_rule *r = mc->r;
  if (leg < r->ntakes) {
    for (size_t i = 0; i < r->ntakes; i++)
      if (mc->leg_done[i] && mc->take_ids[i] == id) return false;
    for (size_t i = 0; i < r->nreads; i++)
      if (mc->leg_done[r->ntakes + i] && mc->read_ids[i] == id) return false;
    return true;
  }
  for (size_t i = 0; i < r->ntakes; i++)
    if (mc->leg_done[i] && mc->take_ids[i] == id) return false;
  return true;
}

static tc_pat leg_pat(const tc_rule *r, size_t leg) {
  return leg < r->ntakes ? r->takes[leg] : r->reads[leg - r->ntakes];
}

static void enum_legs(match_ctx *mc, size_t depth) {
  const tc_rule *r = mc->r;
  if (depth == mc->nlegs) {
    try_rule_instance(mc);
    return;
  }

  /* Pinned leg at depth 0 for incremental semi-naive delta wakeup. */
  if (depth == 0 && mc->pin_leg != SIZE_MAX) {
    size_t leg = mc->pin_leg;
    const tc_occ_entry *e = &mc->idx->entries[mc->pin_eidx];
    tc_pat lp = leg_pat(r, leg);
    if (!e->alive || (lp.space != TR_SPACE_ANY && e->space != lp.space)) return;
    size_t mark = mc->loc_ntrail;
    if (!mc->structural_prefilter ||
        leg_prematch(mc->work, lp.pattern, e->label, e->schema_locals,
                     mc->loc_bind, r->locals, mc->loc_trail, &mc->loc_ntrail, 0)) {
      mc->leg_done[leg] = true;
      if (leg < r->ntakes) mc->take_ids[leg] = e->id;
      else mc->read_ids[leg - r->ntakes] = e->id;
      enum_legs(mc, 1);
      mc->leg_done[leg] = false;
    }
    while (mc->loc_ntrail > mark) mc->loc_bind[mc->loc_trail[--mc->loc_ntrail]] = TR_NONE;
    return;
  }

  /* Dynamic join planner: pick the unvisited leg with the smallest multi-argument bucket
   * given all locals bound sideways by earlier legs. */
  size_t best_leg = SIZE_MAX;
  size_t best_est = SIZE_MAX;
  tc_cand_plan best_plan;
  plan_init(&best_plan);

  for (size_t i = 0; i < mc->nlegs; i++) {
    if (mc->leg_done[i]) continue;
    tc_pat lp = leg_pat(r, i);
    tc_cand_plan pl;
    tc_index_plan(mc->idx, mc->work, lp.space, lp.pattern, mc->loc_bind, r->locals, &pl);
    if (pl.total < best_est) {
      plan_move(&best_plan, &pl);
      best_est = best_plan.total;
      best_leg = i;
      if (best_est == 0) break;
    } else {
      plan_free(&pl);
    }
  }

  if (best_leg == SIZE_MAX || best_est == 0) {
    plan_free(&best_plan);
    return;
  }

  tc_pat lp = leg_pat(r, best_leg);
  for (size_t bi = 0; bi < best_plan.nbids; bi++) {
    const tc_bvec *bv = &mc->idx->pool[best_plan.bids[bi]];
    for (size_t k = 0; k < bv->n; k++) {
      const tc_occ_entry *e = &mc->idx->entries[bv->entries[k]];
      if (!e->alive) continue;
      if (!leg_occ_allowed(mc, best_leg, e->id)) continue;
      size_t mark = mc->loc_ntrail;
      if (!mc->structural_prefilter ||
          leg_prematch(mc->work, lp.pattern, e->label, e->schema_locals,
                       mc->loc_bind, r->locals, mc->loc_trail, &mc->loc_ntrail, 0)) {
        if (best_leg < r->ntakes) mc->take_ids[best_leg] = e->id;
        else mc->read_ids[best_leg - r->ntakes] = e->id;
        mc->leg_done[best_leg] = true;
        enum_legs(mc, depth + 1);
        mc->leg_done[best_leg] = false;
      }
      while (mc->loc_ntrail > mark) mc->loc_bind[mc->loc_trail[--mc->loc_ntrail]] = TR_NONE;
    }
  }
  plan_free(&best_plan);
}

static void find_rule_matches_indexed(tr_state *work, const tc_index *idx, const tc_rule *r,
                                      size_t rule_idx, bool ignore_guards, bool materialize_next,
                                      size_t pin_leg, uint32_t pin_eidx, tc_match_list *out) {
  size_t nlegs = r->ntakes + r->nreads;
  tr_occ take_stk[16], read_stk[16];
  bool done_stk[32];
  tr_term loc_stk[32];
  uint32_t trail_stk[32];

  tr_occ *take_ids = r->ntakes <= 16 ? take_stk : xrealloc(NULL, r->ntakes * sizeof *take_ids);
  tr_occ *read_ids = r->nreads <= 16 ? read_stk : xrealloc(NULL, r->nreads * sizeof *read_ids);
  bool *leg_done = nlegs <= 32 ? done_stk : xrealloc(NULL, nlegs * sizeof *leg_done);
  tr_term *loc_bind = r->locals <= 32 ? loc_stk : xrealloc(NULL, r->locals * sizeof *loc_bind);
  uint32_t *loc_trail = r->locals <= 32 ? trail_stk : xrealloc(NULL, r->locals * sizeof *loc_trail);
  if (nlegs) memset(leg_done, 0, nlegs * sizeof *leg_done);
  for (uint32_t i = 0; i < r->locals; i++) loc_bind[i] = TR_NONE;

  match_ctx mc = {
      work, idx, r, rule_idx, nlegs,
      take_ids, read_ids, leg_done,
      loc_bind, loc_trail, 0,
      ignore_guards, materialize_next, !tr_state_has_theory(work),
      pin_leg, pin_eidx, out};
  enum_legs(&mc, 0);

  if (take_ids != take_stk) free(take_ids);
  if (read_ids != read_stk) free(read_ids);
  if (leg_done != done_stk) free(leg_done);
  if (loc_bind != loc_stk) free(loc_bind);
  if (loc_trail != trail_stk) free(loc_trail);
}

void tc_find_rule_matches(const tr_state *s, const tc_rule *r, size_t rule_idx,
                          tc_match_list *out) {
  tr_state *work = tr_state_clone(s);
  tc_index idx;
  tc_index_build(&idx, work);
  find_rule_matches_indexed(work, &idx, r, rule_idx, false, true, SIZE_MAX, 0, out);
  sort_and_dedup_matches(out);
  tc_index_free(&idx);
  tr_state_free(work);
}

void tc_find_matches(const tr_state *s, const tc_program *prog, tc_match_list *out) {
  tr_state *work = tr_state_clone(s);
  tc_index idx;
  tc_index_build(&idx, work);
  for (size_t i = 0; i < prog->nrules; i++)
    find_rule_matches_indexed(work, &idx, &prog->rules[i], i, false, true, SIZE_MAX, 0, out);
  sort_and_dedup_matches(out);
  tc_index_free(&idx);
  tr_state_free(work);
}

static void find_matches_mutable(tr_state *s, const tc_index *idx, const tc_program *prog,
                                 bool ignore_guards, tc_match_list *out) {
  for (size_t i = 0; i < prog->nrules; i++)
    find_rule_matches_indexed(s, idx, &prog->rules[i], i, ignore_guards, false, SIZE_MAX, 0, out);
  sort_and_dedup_matches(out);
}

static tr_term shift_term(tr_ctx *c, tr_term t, uint32_t loc_off, uint32_t fresh_off, bool keep_locals) {
  switch (tr_term_kind(c, t)) {
  case TR_LOCAL:
    return keep_locals ? t : tr_local(c, tr_term_index(c, t) + loc_off);
  case TR_FRESH:
    return tr_fresh(c, tr_term_index(c, t) + fresh_off);
  case TR_LAM:
    return tr_lam(c, shift_term(c, tr_term_arg(c, t, 0), loc_off, fresh_off, keep_locals));
  case TR_APP: {
    uint32_t n = tr_term_arity(c, t);
    tr_term stk[16];
    tr_term *args = n <= 16 ? stk : xrealloc(NULL, n * sizeof *args);
    for (uint32_t i = 0; i < n; i++)
      args[i] = shift_term(c, tr_term_arg(c, t, i), loc_off, fresh_off, keep_locals);
    tr_term out = tr_app(c, tr_term_symbol(c, t), args);
    if (args != stk) free(args);
    return out;
  }
  default:
    return t;
  }
}

static tr_term inst_settled_term(tr_ctx *c, tr_term t, const tr_term *locals, uint32_t base_name,
                                 bool keep_locals) {
  switch (tr_term_kind(c, t)) {
  case TR_LOCAL:
    return keep_locals ? t : locals[tr_term_index(c, t)];
  case TR_FRESH:
    return tr_name(c, base_name + tr_term_index(c, t));
  case TR_LAM:
    return tr_lam(c, inst_settled_term(c, tr_term_arg(c, t, 0), locals, base_name, keep_locals));
  case TR_APP: {
    uint32_t n = tr_term_arity(c, t);
    tr_term stk[16];
    tr_term *args = n <= 16 ? stk : xrealloc(NULL, n * sizeof *args);
    for (uint32_t i = 0; i < n; i++)
      args[i] = inst_settled_term(c, tr_term_arg(c, t, i), locals, base_name, keep_locals);
    tr_term out = tr_app(c, tr_term_symbol(c, t), args);
    if (args != stk) free(args);
    return out;
  }
  default:
    return t;
  }
}

typedef struct {
  tr_occ   *removed_ids;
  uint32_t *removed_spaces;
  size_t    nremoved, capremoved;
  tr_occ   *added_ids;
  uint32_t *added_spaces;
  size_t    nadded, capadded;
  bool      wave_had_apart;
} tc_step_delta;

static void delta_free(tc_step_delta *d) {
  free(d->removed_ids);
  free(d->removed_spaces);
  free(d->added_ids);
  free(d->added_spaces);
  memset(d, 0, sizeof *d);
}

static void delta_push_removed(tc_step_delta *d, tr_occ id, uint32_t sp) {
  if (!d) return;
  if (d->nremoved >= d->capremoved) {
    d->capremoved = d->capremoved ? d->capremoved * 2 : 16;
    d->removed_ids = xrealloc(d->removed_ids, d->capremoved * sizeof *d->removed_ids);
    d->removed_spaces = xrealloc(d->removed_spaces, d->capremoved * sizeof *d->removed_spaces);
  }
  d->removed_ids[d->nremoved] = id;
  d->removed_spaces[d->nremoved] = sp;
  d->nremoved++;
}

static void delta_push_added(tc_step_delta *d, tr_occ id, uint32_t sp) {
  if (!d) return;
  if (d->nadded >= d->capadded) {
    d->capadded = d->capadded ? d->capadded * 2 : 16;
    d->added_ids = xrealloc(d->added_ids, d->capadded * sizeof *d->added_ids);
    d->added_spaces = xrealloc(d->added_spaces, d->capadded * sizeof *d->added_spaces);
  }
  d->added_ids[d->nadded] = id;
  d->added_spaces[d->nadded] = sp;
  d->nadded++;
}

/* Composite joint firing on entry snapshot s (Lean JointFirings.Bag.Admits / AdmitsSnapshot).
 * Combines chosen[0..nchosen-1] with disjoint shifted local/fresh scopes into one atomic tr_firing.
 * When allow_read_of_taken is true (SYNCHRONOUS / Bag.AdmitsSnapshot), a member's read of an
 * occurrence taken by another member stays in reads so its matching equation runs in Phase A
 * before either ask cut, never inside authored tells. */
static tr_verdict try_bag_firing_verdict(tr_state *s, const tc_program *prog,
                                         const tc_match *const *chosen, size_t nchosen,
                                         bool allow_read_of_taken, bool commit,
                                         bool has_budget, uint64_t budget,
                                         tc_step_delta *delta) {
  if (nchosen == 0) return TR_REFUSED;
  tr_ctx *c = tr_state_ctx(s);
  size_t tot_takes = 0, tot_reads = 0, tot_makes = 0, tot_tells = 0, tot_apart = 0, tot_guards = 0;
  uint32_t tot_locals = 0, tot_fresh = 0;
  bool all_before_tells = true;
  double grade = 1.0;

  for (size_t k = 0; k < nchosen; k++) {
    const tc_match *m = chosen[k];
    const tc_rule *r = &prog->rules[m->rule_idx];
    tot_takes += r->ntakes;
    tot_reads += r->nreads;
    tot_makes += r->nmakes;
    tot_tells += r->ntells;
    tot_apart += r->napart;
    tot_guards += r->nguards;
    tot_locals += r->locals;
    tot_fresh += r->fresh;
    if (r->ask_cut != TR_ASK_BEFORE_TELLS) all_before_tells = false;
    if (r->grade != 0.0) grade *= r->grade;
  }

  tr_use *takes = tot_takes ? xrealloc(NULL, tot_takes * sizeof *takes) : NULL;
  uint32_t *take_spaces = (commit && delta && tot_takes) ? xrealloc(NULL, tot_takes * sizeof *take_spaces) : NULL;
  tr_use *reads = tot_reads ? xrealloc(NULL, tot_reads * sizeof *reads) : NULL;
  tr_make *makes = tot_makes ? xrealloc(NULL, tot_makes * sizeof *makes) : NULL;
  uint32_t *make_spaces = tot_makes ? xrealloc(NULL, tot_makes * sizeof *make_spaces) : NULL;
  tr_occ *made_ids = (commit && delta && tot_makes) ? xrealloc(NULL, tot_makes * sizeof *made_ids) : NULL;
  tr_eq *tells = tot_tells ? xrealloc(NULL, tot_tells * sizeof *tells) : NULL;
  tr_eq *apart = tot_apart ? xrealloc(NULL, tot_apart * sizeof *apart) : NULL;
  tr_guard *guards = tot_guards ? xrealloc(NULL, tot_guards * sizeof *guards) : NULL;
  tr_guard_ext *guard_exts = tot_guards ? xrealloc(NULL, tot_guards * sizeof *guard_exts) : NULL;

  bool fit_ok = true;
  size_t ti = 0, ri = 0, mi = 0, tli = 0, api = 0, gi = 0;
  uint32_t loc_off = 0, fresh_off = 0;

  /* Pass 1: collect all takes and verify taken.Nodup. */
  for (size_t k = 0; k < nchosen && fit_ok; k++) {
    const tc_match *m = chosen[k];
    const tc_rule *r = &prog->rules[m->rule_idx];
    for (size_t i = 0; i < r->ntakes; i++) {
      tr_occ id = m->take_ids[i];
      for (size_t p = 0; p < ti; p++)
        if (takes[p].occ == id) {
          fit_ok = false;
          break;
        }
      if (!fit_ok) break;
      if (take_spaces) {
        uint32_t osp = TR_SPACE_DEFAULT;
        tr_occ_space(s, id, &osp);
        take_spaces[ti] = osp;
      }
      takes[ti++] = (tr_use){shift_term(c, r->takes[i].pattern, loc_off, fresh_off, false), id};
    }
    loc_off += r->locals;
    fresh_off += r->fresh;
  }

  /* Pass 2: collect reads (preserving snapshot reads in reads when allow_read_of_taken),
     makes, tells, aparts, and guards. */
  loc_off = 0;
  fresh_off = 0;
  for (size_t k = 0; k < nchosen && fit_ok; k++) {
    const tc_match *m = chosen[k];
    const tc_rule *r = &prog->rules[m->rule_idx];
    for (size_t i = 0; i < r->nreads; i++) {
      tr_occ id = m->read_ids[i];
      tr_term pat = shift_term(c, r->reads[i].pattern, loc_off, fresh_off, false);
      bool is_taken = false;
      for (size_t p = 0; p < ti; p++)
        if (takes[p].occ == id) {
          is_taken = true;
          break;
        }
      if (is_taken && !allow_read_of_taken) {
        fit_ok = false;
        break;
      }
      reads[ri++] = (tr_use){pat, id};
    }
    if (!fit_ok) break;
    for (size_t i = 0; i < r->nmakes; i++) {
      bool keep_loc = r->makes[i].schema_locals > 0;
      makes[mi] = (tr_make){
          shift_term(c, r->makes[i].label, loc_off, fresh_off, keep_loc),
          0, r->makes[i].schema_locals};
      make_spaces[mi] = r->makes[i].space;
      mi++;
    }
    for (size_t i = 0; i < r->ntells; i++) {
      tells[tli++] = (tr_eq){
          shift_term(c, r->tells[i].left, loc_off, fresh_off, false),
          shift_term(c, r->tells[i].right, loc_off, fresh_off, false)};
    }
    for (size_t i = 0; i < r->napart; i++) {
      apart[api++] = (tr_eq){
          shift_term(c, r->apart[i].left, loc_off, fresh_off, false),
          shift_term(c, r->apart[i].right, loc_off, fresh_off, false)};
    }
    for (size_t i = 0; i < r->nguards; i++) {
      tr_guard g = r->guards[i];
      if (g.a != TR_NONE) g.a = shift_term(c, g.a, loc_off, fresh_off, false);
      if (g.b != TR_NONE) g.b = shift_term(c, g.b, loc_off, fresh_off, false);
      guards[gi] = g;
      if (r->guard_exts) guard_exts[gi] = r->guard_exts[i];
      else memset(&guard_exts[gi], 0, sizeof guard_exts[gi]);
      gi++;
    }
    loc_off += r->locals;
    fresh_off += r->fresh;
  }

  tr_verdict v = TR_REFUSED;
  if (fit_ok) {
    tr_firing f = {
        tot_locals, tot_fresh, takes, ti, reads, ri,
        makes, mi, tells, tli, apart, api, guards, gi};
    tr_firing_ext ext = {
        make_spaces, gi ? guard_exts : NULL,
        all_before_tells ? TR_ASK_BEFORE_TELLS : TR_ASK_AFTER_TELLS,
        NULL, NULL, has_budget, budget, grade, allow_read_of_taken, NULL, NULL, false};
    tr_result res = {0};
    res.made = made_ids;
    v = commit ? tr_fire_ext(s, &f, &ext, &res) : tr_admits_ext(s, &f, &ext, NULL);
    if (v == TR_ADMITTED && commit && delta) {
      if (api > 0) delta->wave_had_apart = true;
      for (size_t i = 0; i < ti; i++) delta_push_removed(delta, takes[i].occ, take_spaces[i]);
      for (size_t i = 0; i < mi; i++) delta_push_added(delta, made_ids[i], make_spaces[i]);
    }
  }

  free(takes);
  free(take_spaces);
  free(reads);
  free(makes);
  free(make_spaces);
  free(made_ids);
  free(tells);
  free(apart);
  free(guards);
  free(guard_exts);
  return v;
}

static bool try_bag_firing_delta(tr_state *s, const tc_program *prog, const tc_match *const *chosen,
                                 size_t nchosen, bool allow_read_of_taken, bool commit,
                                 tc_step_delta *delta) {
  return try_bag_firing_verdict(s, prog, chosen, nchosen, allow_read_of_taken, commit,
                                false, 0, delta) == TR_ADMITTED;
}

static bool try_bag_firing(tr_state *s, const tc_program *prog, const tc_match *const *chosen,
                           size_t nchosen, bool allow_read_of_taken, bool commit) {
  return try_bag_firing_delta(s, prog, chosen, nchosen, allow_read_of_taken, commit, NULL);
}

static bool guard_ignores_term(tr_state *pair_st, tr_term g_pat, tr_term write_lbl, uint32_t write_sl) {
  tr_guard g = {TR_G_DIFFERENT, g_pat, write_lbl, 0, NULL, NULL, 0, NULL, NULL};
  tr_firing f = {write_sl, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, &g, 1};
  return tr_admits(pair_st, &f, NULL) == TR_ADMITTED;
}

static bool member_guards_ignore_writes(const tr_state *orig, tr_state *pair_st,
                                        const tc_rule *ra, const tr_term *loc_a, uint32_t name_a,
                                        const tc_rule *rb, const tc_match *mb,
                                        const tr_term *loc_b, uint32_t name_b,
                                        bool *need_callback_check) {
  tr_ctx *c = tr_state_ctx(pair_st);
  for (size_t gi = 0; gi < ra->nguards; gi++) {
    const tr_guard *g = &ra->guards[gi];
    uint32_t gsp = ra->guard_exts ? ra->guard_exts[gi].space : TR_SPACE_DEFAULT;
    if (g->kind == TR_G_NONE || g->kind == TR_G_COUNT || g->kind == TR_G_ANY || g->kind == TR_G_COLLECT) {
      tr_term pat = inst_settled_term(c, g->a, loc_a, name_a, false);
      for (size_t ti = 0; ti < mb->ntakes; ti++) {
        uint32_t osp = 0;
        tr_term lbl = TR_NONE;
        if (!tr_occ_space(orig, mb->take_ids[ti], &osp) || !tr_present(orig, mb->take_ids[ti], &lbl))
          return false;
        if (!engine_space_matches(gsp, osp)) continue;
        uint32_t sl = tr_occ_schema(orig, mb->take_ids[ti]);
        if (!guard_ignores_term(pair_st, pat, lbl, sl)) return false;
      }
      for (size_t mi = 0; mi < rb->nmakes; mi++) {
        if (!engine_space_matches(gsp, rb->makes[mi].space)) continue;
        bool keep_loc = rb->makes[mi].schema_locals > 0;
        tr_term lbl = inst_settled_term(c, rb->makes[mi].label, loc_b, name_b, keep_loc);
        if (!guard_ignores_term(pair_st, pat, lbl, rb->makes[mi].schema_locals)) return false;
      }
    } else if (g->kind == TR_G_QUERY || g->kind == TR_G_AGGREGATE ||
               g->kind == TR_G_BEST || g->kind == TR_G_HOST) {
      *need_callback_check = true;
    }
  }
  return true;
}

static bool fire_match_on(tr_state *s, const tc_program *prog, const tc_match *m);

static bool joint_ports_fit(const tc_match *ma, const tc_match *mb,
                            bool allow_read_of_taken) {
  for (size_t i = 0; i < ma->ntakes; i++) {
    if (id_in_arr(mb->take_ids, mb->ntakes, ma->take_ids[i])) return false;
    if (!allow_read_of_taken && id_in_arr(mb->read_ids, mb->nreads, ma->take_ids[i])) return false;
  }
  if (!allow_read_of_taken)
    for (size_t i = 0; i < mb->ntakes; i++)
      if (id_in_arr(ma->read_ids, ma->nreads, mb->take_ids[i])) return false;
  return true;
}

/* Exact paper/Lean pairwise compatibility (AnnotatedRuns.Compatible):
 *   1. Independent footprints: taken_a cap (taken_b cup read_b) = empty, read_a cap taken_b = empty.
 *   2. Pairwise equation/disequation consistency at pairCut(s, a, b).
 *   3. Bidirectional Check.IgnoresWrites at pairCut(s, a, b) for every query/absence/count/collect guard. */
static bool compatible_pair(const tr_state *s, const tc_program *prog,
                            const tc_match *ma, const tc_match *mb) {
  if (!joint_ports_fit(ma, mb, false)) return false;

  const tc_rule *ra = &prog->rules[ma->rule_idx];
  const tc_rule *rb = &prog->rules[mb->rule_idx];
  tr_ctx *c = tr_state_ctx(s);
  uint32_t loc_off = ra->locals, fresh_off = ra->fresh;
  uint32_t tot_locals = ra->locals + rb->locals;
  uint32_t tot_fresh = ra->fresh + rb->fresh;
  size_t nreads = ra->ntakes + ra->nreads + rb->ntakes + rb->nreads;
  size_t ntells = ra->ntells + rb->ntells;
  size_t napart = ra->napart + rb->napart;

  tr_use *reads = nreads ? xrealloc(NULL, nreads * sizeof *reads) : NULL;
  tr_eq *tells = ntells ? xrealloc(NULL, ntells * sizeof *tells) : NULL;
  tr_eq *apart = napart ? xrealloc(NULL, napart * sizeof *apart) : NULL;
  size_t ri = 0, tli = 0, api = 0;

  for (size_t i = 0; i < ra->ntakes; i++) reads[ri++] = (tr_use){ra->takes[i].pattern, ma->take_ids[i]};
  for (size_t i = 0; i < ra->nreads; i++) reads[ri++] = (tr_use){ra->reads[i].pattern, ma->read_ids[i]};
  for (size_t i = 0; i < rb->ntakes; i++)
    reads[ri++] = (tr_use){shift_term(c, rb->takes[i].pattern, loc_off, fresh_off, false), mb->take_ids[i]};
  for (size_t i = 0; i < rb->nreads; i++)
    reads[ri++] = (tr_use){shift_term(c, rb->reads[i].pattern, loc_off, fresh_off, false), mb->read_ids[i]};
  for (size_t i = 0; i < ra->ntells; i++) tells[tli++] = ra->tells[i];
  for (size_t i = 0; i < rb->ntells; i++)
    tells[tli++] = (tr_eq){
        shift_term(c, rb->tells[i].left, loc_off, fresh_off, false),
        shift_term(c, rb->tells[i].right, loc_off, fresh_off, false)};
  for (size_t i = 0; i < ra->napart; i++) apart[api++] = ra->apart[i];
  for (size_t i = 0; i < rb->napart; i++)
    apart[api++] = (tr_eq){
        shift_term(c, rb->apart[i].left, loc_off, fresh_off, false),
        shift_term(c, rb->apart[i].right, loc_off, fresh_off, false)};

  tr_state *pair_st = tr_state_clone(s);
  tr_term *settled_locals = tot_locals ? xrealloc(NULL, tot_locals * sizeof *settled_locals) : NULL;
  tr_firing f_cut = {tot_locals, tot_fresh, NULL, 0, reads, ri, NULL, 0, tells, tli, apart, api, NULL, 0};
  tr_result r_cut = {0};
  r_cut.locals = settled_locals;

  bool compat = false;
  bool need_cb = false;
  if (tr_fire(pair_st, &f_cut, &r_cut) == TR_ADMITTED) {
    uint32_t name_a = r_cut.first_name;
    uint32_t name_b = r_cut.first_name + ra->fresh;
    const tr_term *loc_a = settled_locals;
    const tr_term *loc_b = settled_locals ? settled_locals + ra->locals : NULL;
    compat = member_guards_ignore_writes(s, pair_st, ra, loc_a, name_a, rb, mb, loc_b, name_b, &need_cb) &&
             member_guards_ignore_writes(s, pair_st, rb, loc_b, name_b, ra, ma, loc_a, name_a, &need_cb);
  }

  tr_state_free(pair_st);
  free(settled_locals);
  free(reads);
  free(tells);
  free(apart);

  if (compat && need_cb) {
    tr_state *ab = tr_state_clone(s);
    tr_state *ba = tr_state_clone(s);
    compat = fire_match_on(ab, prog, ma) && fire_match_on(ab, prog, mb) &&
             fire_match_on(ba, prog, mb) && fire_match_on(ba, prog, ma);
    tr_state_free(ab);
    tr_state_free(ba);
  }
  return compat;
}

static bool fire_match_on(tr_state *s, const tc_program *prog, const tc_match *m) {
  return try_bag_firing(s, prog, &m, 1, false, true);
}

static void dedup_set_store(tr_state *s, tc_step_delta *delta) {
  /* Collect present occurrences, removing later duplicates of identical (space, schema, resolved_label). */
  size_t n = tr_present_count(s);
  if (n <= 1) return;
  tr_occ *ids = xrealloc(NULL, n * sizeof *ids);
  tr_term *lbls = xrealloc(NULL, n * sizeof *lbls);
  uint32_t *sps = xrealloc(NULL, n * sizeof *sps);
  uint32_t *sch = xrealloc(NULL, n * sizeof *sch);
  size_t k = 0;
  for (tr_occ o = tr_next_present(s, 0, NULL); o && k < n; o = tr_next_present(s, o, NULL)) {
    tr_term l = TR_NONE;
    uint32_t sp = 0;
    tr_present(s, o, &l);
    tr_occ_space(s, o, &sp);
    ids[k] = o;
    lbls[k] = l;
    sps[k] = sp;
    sch[k] = tr_occ_schema(s, o);
    k++;
  }
  for (size_t i = 0; i < k; i++) {
    bool dup = false;
    for (size_t j = 0; j < i; j++) {
      if (sps[j] == sps[i] && sch[j] == sch[i] && lbls[j] == lbls[i]) {
        dup = true;
        break;
      }
    }
    if (dup) {
      tr_use tk = {lbls[i], ids[i]};
      tr_firing f = {0, 0, &tk, 1, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0};
      if (tr_fire(s, &f, NULL) == TR_ADMITTED && delta) delta_push_removed(delta, ids[i], sps[i]);
    }
  }
  free(ids);
  free(lbls);
  free(sps);
  free(sch);
}

/* Visit extensions in include-first order. A strict superset precedes
 * its subsets. A port conflict persists in every extension of that prefix. */
static size_t maximal_extension(tr_state *s, const tc_program *prog,
                                const tc_match_list *candidates, const bool *in_seed,
                                bool allow_read_of_taken, const tc_match **wave, size_t seed_size) {
  size_t *chosen_at = xrealloc(NULL, candidates->count * sizeof *chosen_at);
  size_t size = seed_size;
  size_t start = 0;
  for (;;) {
    for (size_t i = start; i < candidates->count; i++) {
      if (in_seed[i]) continue;
      const tc_match *candidate = &candidates->items[i];
      size_t j = 0;
      while (j < size && joint_ports_fit(wave[j], candidate, allow_read_of_taken)) j++;
      if (j < size) continue;
      chosen_at[size] = i;
      wave[size++] = candidate;
    }
    if (size == seed_size || try_bag_firing(s, prog, wave, size, allow_read_of_taken, false))
      break;
    /* Exclude the last added match and reconsider its suffix. */
    start = chosen_at[--size] + 1;
  }
  free(chosen_at);
  return size;
}

static bool commit_maximal_or_sync(tr_state *s, const tc_program *prog,
                                   const tc_match_list *all_struct,
                                   bool allow_read_of_taken, tc_step_delta *delta) {
  if (all_struct->count == 0) return false;
  size_t n = all_struct->count;
  bool *indiv = xrealloc(NULL, n * sizeof *indiv);
  bool *in_wave = xrealloc(NULL, n * sizeof *in_wave);
  const tc_match **wave = xrealloc(NULL, n * sizeof *wave);
  size_t nwave = 0;
  for (size_t i = 0; i < n; i++) {
    const tc_match *mi = &all_struct->items[i];
    indiv[i] = try_bag_firing(s, prog, &mi, 1, false, false);
    in_wave[i] = false;
  }

  /* Phase 1: greedily collect individually admitted matches into a jointly admitted wave. */
  for (size_t i = 0; i < n; i++) {
    if (!indiv[i]) continue;
    wave[nwave] = &all_struct->items[i];
    if (try_bag_firing(s, prog, wave, nwave + 1, allow_read_of_taken, false)) {
      in_wave[i] = true;
      nwave++;
    }
  }

  /* Cheap single-member extensions can establish the seed for the search. */
  if (nwave > 0) {
    bool changed = true;
    while (changed) {
      changed = false;
      for (size_t i = 0; i < n; i++) {
        if (in_wave[i]) continue;
        wave[nwave] = &all_struct->items[i];
        if (try_bag_firing(s, prog, wave, nwave + 1, allow_read_of_taken, false)) {
          in_wave[i] = true;
          nwave++;
          changed = true;
        }
      }
    }
  }

  if (nwave < n)
    nwave = maximal_extension(s, prog, all_struct, in_wave, allow_read_of_taken, wave, nwave);
  bool progressed = nwave > 0 && try_bag_firing_delta(s, prog, wave, nwave, allow_read_of_taken, true, delta);
  free(indiv);
  free(in_wave);
  free(wave);
  return progressed;
}

static bool commit_admitted_step(tr_state *s, const tc_program *prog,
                                 const tc_match_list *matches, tc_step_discipline disc,
                                 tc_step_delta *delta) {
  if (matches->count == 0) return false;
  bool progressed = false;
  switch (disc) {
  case TC_STEP_ONE: {
    const tc_match *m0 = &matches->items[0];
    progressed = try_bag_firing_delta(s, prog, &m0, 1, false, true, delta);
    break;
  }
  case TC_STEP_UNIQUE:
    if (matches->count == 1) {
      const tc_match *m0 = &matches->items[0];
      progressed = try_bag_firing_delta(s, prog, &m0, 1, false, true, delta);
    }
    break;
  case TC_STEP_ROUND: {
    /* Paper/Lean AnnotatedRuns.Round: pairwise Compatible + jointly consistent (Round.joint). */
    const tc_match **wave = xrealloc(NULL, matches->count * sizeof *wave);
    size_t nwave = 0;
    for (size_t i = 0; i < matches->count; i++) {
      const tc_match *cand = &matches->items[i];
      bool ok = true;
      for (size_t j = 0; j < nwave; j++) {
        if (!compatible_pair(s, prog, wave[j], cand)) {
          ok = false;
          break;
        }
      }
      if (!ok) continue;
      wave[nwave] = cand;
      if (try_bag_firing(s, prog, wave, nwave + 1, false, false)) nwave++;
    }
    if (nwave > 0) progressed = try_bag_firing_delta(s, prog, wave, nwave, false, true, delta);
    free(wave);
    break;
  }
  case TC_STEP_BAG: {
    /* Lean JointFirings.Bag.AdmitsOwn: jointly admitted bag of individually admitted matches
     * at entry snapshot s (disjoint takes/reads, entry-snapshot queries, joint solvability). */
    const tc_match **wave = xrealloc(NULL, matches->count * sizeof *wave);
    size_t nwave = 0;
    for (size_t i = 0; i < matches->count; i++) {
      wave[nwave] = &matches->items[i];
      if (try_bag_firing(s, prog, wave, nwave + 1, false, false)) nwave++;
    }
    if (nwave > 0) progressed = try_bag_firing_delta(s, prog, wave, nwave, false, true, delta);
    free(wave);
    break;
  }
  case TC_STEP_EVERY: {
    /* Lean JointFirings.Bag.AdmitsEvery: every admitted match of the chosen rule committed at once;
     * never commits a partial clashing subset of a rule's matches. */
    const tc_match **wave = xrealloc(NULL, matches->count * sizeof *wave);
    for (size_t i = 0; i < matches->count && !progressed; ) {
      size_t ridx = matches->items[i].rule_idx;
      size_t nwave = 0;
      while (i < matches->count && matches->items[i].rule_idx == ridx)
        wave[nwave++] = &matches->items[i++];
      if (try_bag_firing_delta(s, prog, wave, nwave, false, true, delta)) progressed = true;
    }
    free(wave);
    break;
  }
  case TC_STEP_SYNCHRONOUS:
  case TC_STEP_MAXIMAL:
    break;
  }
  return progressed;
}

bool tc_step_program(tr_state *s, const tc_program *prog, tc_step_discipline disc,
                     tc_store_mode store_mode) {
  tc_index idx;
  tc_index_build(&idx, s);
  bool progressed = false;
  if (disc == TC_STEP_MAXIMAL || disc == TC_STEP_SYNCHRONOUS) {
    tc_match_list all_struct = {0};
    find_matches_mutable(s, &idx, prog, true, &all_struct);
    progressed = commit_maximal_or_sync(s, prog, &all_struct, disc == TC_STEP_SYNCHRONOUS, NULL);
    tc_match_list_free(&all_struct);
  } else {
    tc_match_list matches = {0};
    find_matches_mutable(s, &idx, prog, false, &matches);
    progressed = commit_admitted_step(s, prog, &matches, disc, NULL);
    tc_match_list_free(&matches);
  }
  tc_index_free(&idx);
  if (progressed && store_mode == TC_STORE_SET) dedup_set_store(s, NULL);
  return progressed;
}

/* ============================================================================================
 * All-incomparable-maximal-groups enumeration (include-first + reachable-set subsumption).
 * Mirrors Lean JointSearch.allMaximalBudgeted 1-to-1.
 * ========================================================================================== */

void tc_outcome_list_free(tc_outcome_list *out) {
  if (!out) return;
  for (size_t i = 0; i < out->count; i++) tr_state_free(out->states[i]);
  free(out->states);
  out->states = NULL;
  out->count = out->cap = 0;
  out->finished = false;
}

typedef struct {
  size_t *idx;
  size_t  len;
} tc_group_rec;

typedef struct {
  tr_state             *work;
  const tc_program     *prog;
  const tc_match_list  *cands;
  bool                  allow_read_of_taken;
  bool                  has_budget;
  uint64_t              budget;
  bool                  has_max_evals;
  uint64_t              max_evals;
  uint64_t              evals;
  bool                  finished;
  size_t               *chosen_idx;
  const tc_match      **chosen_ptr;
  size_t               *reach_buf;
  tc_group_rec         *found;
  size_t                nfound, capfound;
} max_enum_ctx;

static bool group_contains_idx(const tc_group_rec *g, size_t x) {
  for (size_t i = 0; i < g->len; i++)
    if (g->idx[i] == x) return true;
  return false;
}

static bool subsumed_by_found(const max_enum_ctx *mx, const size_t *reach, size_t nreach) {
  for (size_t f = 0; f < mx->nfound; f++) {
    const tc_group_rec *g = &mx->found[f];
    if (g->len < nreach) continue;
    bool sub = true;
    for (size_t i = 0; i < nreach; i++) {
      if (!group_contains_idx(g, reach[i])) {
        sub = false;
        break;
      }
    }
    if (sub) return true;
  }
  return false;
}

static void max_enum_dfs(max_enum_ctx *mx, size_t pos, size_t nchosen) {
  if (!mx->finished) return;
  size_t n = mx->cands->count;
  size_t nreach = 0;
  for (size_t i = 0; i < nchosen; i++) mx->reach_buf[nreach++] = mx->chosen_idx[i];
  for (size_t i = pos; i < n; i++) {
    const tc_match *cand = &mx->cands->items[i];
    bool ok = true;
    for (size_t j = 0; j < nchosen; j++) {
      if (!joint_ports_fit(mx->chosen_ptr[j], cand, mx->allow_read_of_taken)) {
        ok = false;
        break;
      }
    }
    if (ok) mx->reach_buf[nreach++] = i;
  }
  if (subsumed_by_found(mx, mx->reach_buf, nreach)) return;

  if (pos == n) {
    if (nchosen == 0) return;
    if (mx->has_max_evals && mx->evals >= mx->max_evals) {
      mx->finished = false;
      return;
    }
    mx->evals++;
    tr_verdict v = try_bag_firing_verdict(mx->work, mx->prog, mx->chosen_ptr, nchosen,
                                          mx->allow_read_of_taken, false,
                                          mx->has_budget, mx->budget, NULL);
    if (v == TR_BUDGET_EXHAUSTED) {
      mx->finished = false;
      return;
    }
    if (v == TR_ADMITTED) {
      EGROW(mx->found, mx->nfound, mx->capfound);
      mx->found[mx->nfound++] = (tc_group_rec){EDUP(mx->chosen_idx, nchosen), nchosen};
    }
    return;
  }

  const tc_match *cand = &mx->cands->items[pos];
  bool fits = true;
  for (size_t j = 0; j < nchosen; j++) {
    if (!joint_ports_fit(mx->chosen_ptr[j], cand, mx->allow_read_of_taken)) {
      fits = false;
      break;
    }
  }
  if (fits) {
    mx->chosen_idx[nchosen] = pos;
    mx->chosen_ptr[nchosen] = cand;
    max_enum_dfs(mx, pos + 1, nchosen + 1);
    if (!mx->finished) return;
  }
  max_enum_dfs(mx, pos + 1, nchosen);
}

void tc_enumerate_maximal(const tr_state *s, const tc_program *prog,
                          bool allow_read_of_taken, tc_store_mode store_mode,
                          const tc_search_budget *budget, tc_outcome_list *out) {
  out->states = NULL;
  out->count = out->cap = 0;
  out->finished = true;

  tr_state *work = tr_state_clone(s);
  tc_index idx;
  tc_index_build(&idx, work);
  tc_match_list all_struct = {0};
  find_matches_mutable(work, &idx, prog, true, &all_struct);
  tc_index_free(&idx);

  size_t n = all_struct.count;
  if (n > 0) {
    max_enum_ctx mx = {0};
    mx.work = work;
    mx.prog = prog;
    mx.cands = &all_struct;
    mx.allow_read_of_taken = allow_read_of_taken;
    mx.has_budget = budget ? budget->has_budget : false;
    mx.budget = budget ? budget->budget : 0;
    mx.has_max_evals = budget ? budget->has_max_evals : false;
    mx.max_evals = budget ? budget->max_evals : 0;
    mx.finished = true;
    mx.chosen_idx = xrealloc(NULL, n * sizeof *mx.chosen_idx);
    mx.chosen_ptr = xrealloc(NULL, n * sizeof *mx.chosen_ptr);
    mx.reach_buf = xrealloc(NULL, n * sizeof *mx.reach_buf);

    max_enum_dfs(&mx, 0, 0);
    out->finished = mx.finished;

    for (size_t f = 0; f < mx.nfound; f++) {
      const tc_group_rec *g = &mx.found[f];
      for (size_t i = 0; i < g->len; i++) mx.chosen_ptr[i] = &all_struct.items[g->idx[i]];
      tr_state *nxt = tr_state_clone(s);
      tr_verdict v = try_bag_firing_verdict(nxt, prog, mx.chosen_ptr, g->len,
                                            allow_read_of_taken, true,
                                            mx.has_budget, mx.budget, NULL);
      if (v == TR_ADMITTED) {
        if (store_mode == TC_STORE_SET) dedup_set_store(nxt, NULL);
        EGROW(out->states, out->count, out->cap);
        out->states[out->count++] = nxt;
      } else {
        if (v == TR_BUDGET_EXHAUSTED) out->finished = false;
        tr_state_free(nxt);
      }
      free(g->idx);
    }
    free(mx.found);
    free(mx.chosen_idx);
    free(mx.chosen_ptr);
    free(mx.reach_buf);
  }

  tc_match_list_free(&all_struct);
  tr_state_free(work);
}

/* ============================================================================================
 * Incremental occurrence-driven multi-step session (CHR / semi-naive wakeup over tc_index).
 * ========================================================================================== */

typedef struct {
  bool      has_space_guard;
  bool      observes_any_space;
  uint32_t *guard_spaces;
  size_t    nguard_spaces;
  bool      has_frame_dep;
} tc_rule_meta;

struct tc_session {
  tr_state         *s;
  const tc_program *prog;
  tc_index          idx;
  tc_rule_meta     *rmeta;
  tc_match_list     admitted;
  bool              admitted_valid;
  tc_match_list     structural;
  bool              struct_valid;
  uint64_t          last_rev;
  uint32_t          last_nvars;
  uint32_t          last_nnames;
  uint32_t          last_bound;
  size_t            last_apart;
};

static uint32_t count_bound_vars(const tr_state *s) {
  uint32_t n = tr_vars(s), cnt = 0;
  for (uint32_t v = 0; v < n; v++)
    if (tr_bound(s, v)) cnt++;
  return cnt;
}

static bool term_has_var_rec(const tr_ctx *c, tr_term t, int depth) {
  if (depth > 32 || t == TR_NONE) return false;
  switch (tr_term_kind(c, t)) {
  case TR_VAR:
    return true;
  case TR_LAM:
    return term_has_var_rec(c, tr_term_arg(c, t, 0), depth + 1);
  case TR_APP: {
    uint32_t n = tr_term_arity(c, t);
    for (uint32_t i = 0; i < n; i++)
      if (term_has_var_rec(c, tr_term_arg(c, t, i), depth + 1)) return true;
    return false;
  }
  default:
    return false;
  }
}

static void init_rule_meta(tc_session *sess) {
  const tr_ctx *c = tr_state_ctx(sess->s);
  size_t nr = sess->prog->nrules;
  sess->rmeta = nr ? xrealloc(NULL, nr * sizeof *sess->rmeta) : NULL;
  for (size_t i = 0; i < nr; i++) {
    const tc_rule *r = &sess->prog->rules[i];
    tc_rule_meta *rm = &sess->rmeta[i];
    memset(rm, 0, sizeof *rm);
    size_t gcap = 0;
    for (size_t j = 0; j < r->ntakes; j++)
      if (term_has_var_rec(c, r->takes[j].pattern, 0)) rm->has_frame_dep = true;
    for (size_t j = 0; j < r->nreads; j++)
      if (term_has_var_rec(c, r->reads[j].pattern, 0)) rm->has_frame_dep = true;
    for (size_t j = 0; j < r->ntells; j++)
      if (term_has_var_rec(c, r->tells[j].left, 0) || term_has_var_rec(c, r->tells[j].right, 0))
        rm->has_frame_dep = true;
    for (size_t j = 0; j < r->napart; j++)
      if (term_has_var_rec(c, r->apart[j].left, 0) || term_has_var_rec(c, r->apart[j].right, 0))
        rm->has_frame_dep = true;
    for (size_t gi = 0; gi < r->nguards; gi++) {
      const tr_guard *g = &r->guards[gi];
      if (term_has_var_rec(c, g->a, 0) || term_has_var_rec(c, g->b, 0)) rm->has_frame_dep = true;
      switch (g->kind) {
      case TR_G_NONE:
      case TR_G_ANY:
      case TR_G_COUNT:
      case TR_G_COLLECT:
      case TR_G_QUERY:
      case TR_G_AGGREGATE:
      case TR_G_BEST:
      case TR_G_HOST: {
        rm->has_space_guard = true;
        uint32_t gsp = r->guard_exts ? r->guard_exts[gi].space : TR_SPACE_DEFAULT;
        if (g->kind == TR_G_HOST || gsp == TR_SPACE_ANY) {
          rm->observes_any_space = true;
        } else {
          bool dup = false;
          for (size_t k = 0; k < rm->nguard_spaces; k++)
            if (rm->guard_spaces[k] == gsp) dup = true;
          if (!dup) {
            EGROW(rm->guard_spaces, rm->nguard_spaces, gcap);
            rm->guard_spaces[rm->nguard_spaces++] = gsp;
          }
        }
        break;
      }
      case TR_G_EQUAL:
      case TR_G_DIFFERENT:
      case TR_G_LESS:
      case TR_G_LE:
      case TR_G_KIND:
        rm->has_frame_dep = true;
        break;
      }
    }
  }
}

static void session_snapshot_frame_meta(tc_session *sess) {
  sess->last_rev = tr_state_revision(sess->s);
  sess->last_nvars = tr_vars(sess->s);
  sess->last_nnames = tr_names(sess->s);
  sess->last_bound = count_bound_vars(sess->s);
  sess->last_apart = tr_apart_count(sess->s);
}

static void session_full_rebuild(tc_session *sess) {
  tc_index_free(&sess->idx);
  tc_index_build(&sess->idx, sess->s);
  tc_match_list_free(&sess->admitted);
  tc_match_list_free(&sess->structural);
  sess->admitted_valid = false;
  sess->struct_valid = false;
  session_snapshot_frame_meta(sess);
}

tc_session *tc_session_new(tr_state *s, const tc_program *prog) {
  tc_session *sess = xrealloc(NULL, sizeof *sess);
  memset(sess, 0, sizeof *sess);
  sess->s = s;
  sess->prog = prog;
  tc_index_build(&sess->idx, s);
  init_rule_meta(sess);
  session_snapshot_frame_meta(sess);
  return sess;
}

void tc_session_free(tc_session *sess) {
  if (!sess) return;
  if (sess->rmeta) {
    for (size_t i = 0; i < sess->prog->nrules; i++) free(sess->rmeta[i].guard_spaces);
    free(sess->rmeta);
  }
  tc_index_free(&sess->idx);
  tc_match_list_free(&sess->admitted);
  tc_match_list_free(&sess->structural);
  free(sess);
}

static bool delta_touches_space(const tc_step_delta *d, uint32_t gsp) {
  if (gsp == TR_SPACE_ANY) return d->nremoved > 0 || d->nadded > 0;
  for (size_t i = 0; i < d->nremoved; i++)
    if (d->removed_spaces[i] == gsp) return true;
  for (size_t i = 0; i < d->nadded; i++)
    if (d->added_spaces[i] == gsp) return true;
  return false;
}

static bool leg_could_match_occ(const tr_state *s, tc_pat lp, const tc_occ_entry *e) {
  if (!e->alive) return false;
  if (lp.space != TR_SPACE_ANY && lp.space != e->space) return false;
  if (tr_state_has_theory(s)) return true;
  const tr_ctx *c = tr_state_ctx(s);
  tr_term pat = lp.pattern;
  if (tr_term_kind(c, pat) == TR_VAR) pat = tr_resolve(s, pat);
  if (term_top_is_open(c, pat) || term_top_is_open(c, e->label)) return true;
  tr_kind pk = tr_term_kind(c, pat), lk = tr_term_kind(c, e->label);
  if (pk != lk) return false;
  if (pk == TR_APP)
    return tr_term_symbol(c, pat) == tr_term_symbol(c, e->label) &&
           tr_term_arity(c, pat) == tr_term_arity(c, e->label);
  if (pk == TR_LAM) return true;
  return pat == e->label;
}

static bool match_uses_any(const tc_match *m, const tr_occ *ids, size_t nids) {
  for (size_t i = 0; i < m->ntakes; i++)
    if (id_in_arr(ids, nids, m->take_ids[i])) return true;
  for (size_t i = 0; i < m->nreads; i++)
    if (id_in_arr(ids, nids, m->read_ids[i])) return true;
  return false;
}

static void session_update_cache(tc_session *sess, tc_match_list *cache, bool ignore_guards,
                                 const tc_step_delta *d, const bool *rescan_rule,
                                 const uint32_t *live_added_eidx, size_t nlive_added) {
  /* 1. Evict matches referencing removed occurrences or rules scheduled for full rescan. */
  size_t w = 0;
  for (size_t i = 0; i < cache->count; i++) {
    tc_match *m = &cache->items[i];
    if (rescan_rule[m->rule_idx] || match_uses_any(m, d->removed_ids, d->nremoved)) {
      free(m->take_ids);
      free(m->read_ids);
      free(m->made_ids);
      tr_state_free(m->next);
    } else {
      if (w != i) cache->items[w] = *m;
      w++;
    }
  }
  cache->count = w;

  /* 2. Full rescan ONLY for rules whose guards/frame dependencies were affected. */
  for (size_t ri = 0; ri < sess->prog->nrules; ri++) {
    if (!rescan_rule[ri]) continue;
    find_rule_matches_indexed(sess->s, &sess->idx, &sess->prog->rules[ri], ri,
                              ignore_guards, false, SIZE_MAX, 0, cache);
  }

  /* 3. Incremental CHR / semi-naive wakeup ONLY for legs matching newly added occurrences! */
  for (size_t ai = 0; ai < nlive_added; ai++) {
    uint32_t eidx = live_added_eidx[ai];
    const tc_occ_entry *e = &sess->idx.entries[eidx];
    for (size_t ri = 0; ri < sess->prog->nrules; ri++) {
      if (rescan_rule[ri]) continue;
      const tc_rule *r = &sess->prog->rules[ri];
      size_t nlegs = r->ntakes + r->nreads;
      for (size_t leg = 0; leg < nlegs; leg++) {
        if (leg_could_match_occ(sess->s, leg_pat(r, leg), e)) {
          find_rule_matches_indexed(sess->s, &sess->idx, r, ri,
                                    ignore_guards, false, leg, eidx, cache);
        }
      }
    }
  }
  sort_and_dedup_matches(cache);
}

static void session_apply_delta(tc_session *sess, const tc_step_delta *d) {
  uint32_t new_nvars = tr_vars(sess->s);
  uint32_t new_nnames = tr_names(sess->s);
  uint32_t new_bound = count_bound_vars(sess->s);
  size_t new_apart = tr_apart_count(sess->s);
  bool frame_changed = d->wave_had_apart ||
                       new_nvars != sess->last_nvars ||
                       new_bound != sess->last_bound ||
                       new_apart != sess->last_apart;
  if (frame_changed) {
    /* Frame bindings or disequations changed: refresh index (open occurrence labels may have
     * resolved further) and invalidate cached matches cleanly. */
    session_full_rebuild(sess);
    return;
  }
  sess->last_nnames = new_nnames;

  /* Pure multiset delta (-removed_ids, +added_ids): update index in O(|removed| + |added|). */
  for (size_t i = 0; i < d->nremoved; i++) tc_index_remove(&sess->idx, d->removed_ids[i]);
  uint32_t *live_added_eidx = d->nadded ? xrealloc(NULL, d->nadded * sizeof *live_added_eidx) : NULL;
  size_t nlive_added = 0;
  for (size_t i = 0; i < d->nadded; i++) {
    tr_index_row row;
    if (tr_read_index_row(sess->s, d->added_ids[i], &row))
      live_added_eidx[nlive_added++] = tc_index_add_row(&sess->idx, row);
  }

  size_t nr = sess->prog->nrules;
  bool *rescan_adm = nr ? xrealloc(NULL, nr * sizeof *rescan_adm) : NULL;
  bool *rescan_str = nr ? xrealloc(NULL, nr * sizeof *rescan_str) : NULL;
  for (size_t ri = 0; ri < nr; ri++) {
    const tc_rule_meta *rm = &sess->rmeta[ri];
    bool sg_hit = false;
    if (rm->has_space_guard) {
      if (rm->observes_any_space) sg_hit = (d->nremoved > 0 || d->nadded > 0);
      else {
        for (size_t k = 0; k < rm->nguard_spaces; k++)
          if (delta_touches_space(d, rm->guard_spaces[k])) {
            sg_hit = true;
            break;
          }
      }
    }
    rescan_adm[ri] = sg_hit;
    rescan_str[ri] = false;
  }

  if (sess->admitted_valid)
    session_update_cache(sess, &sess->admitted, false, d, rescan_adm, live_added_eidx, nlive_added);
  if (sess->struct_valid)
    session_update_cache(sess, &sess->structural, true, d, rescan_str, live_added_eidx, nlive_added);

  free(live_added_eidx);
  free(rescan_adm);
  free(rescan_str);
  session_snapshot_frame_meta(sess);
}

bool tc_session_step(tc_session *sess, tc_step_discipline disc, tc_store_mode store_mode) {
  if (tr_state_revision(sess->s) != sess->last_rev) session_full_rebuild(sess);

  tc_step_delta delta = {0};
  bool progressed = false;
  if (disc == TC_STEP_MAXIMAL || disc == TC_STEP_SYNCHRONOUS) {
    if (!sess->struct_valid) {
      tc_match_list_free(&sess->structural);
      find_matches_mutable(sess->s, &sess->idx, sess->prog, true, &sess->structural);
      sess->struct_valid = true;
    }
    progressed = commit_maximal_or_sync(sess->s, sess->prog, &sess->structural,
                                        disc == TC_STEP_SYNCHRONOUS, &delta);
  } else {
    if (!sess->admitted_valid) {
      tc_match_list_free(&sess->admitted);
      find_matches_mutable(sess->s, &sess->idx, sess->prog, false, &sess->admitted);
      sess->admitted_valid = true;
    }
    progressed = commit_admitted_step(sess->s, sess->prog, &sess->admitted, disc, &delta);
  }
  if (progressed) {
    if (store_mode == TC_STORE_SET) dedup_set_store(sess->s, &delta);
    session_apply_delta(sess, &delta);
  }
  delta_free(&delta);
  return progressed;
}

size_t tc_session_run(tc_session *sess, tc_step_discipline disc, tc_store_mode store_mode,
                      size_t max_steps) {
  size_t steps = 0;
  while (steps < max_steps && tc_session_step(sess, disc, store_mode)) steps++;
  return steps;
}

/* ============================================================================================
 * Round serializability & hollow-cube verification.
 * ========================================================================================== */

bool tc_run_seq_cloned(const tr_state *s, const tr_firing *fs, size_t n) {
  tr_state *c = tr_state_clone(s);
  bool ok = (tr_run(c, fs, n) == n);
  tr_state_free(c);
  return ok;
}

bool tc_pairwise_consistent(const tr_state *s, const tr_firing *f1, const tr_firing *f2) {
  tr_firing ab[2] = {*f1, *f2};
  tr_firing ba[2] = {*f2, *f1};
  return tc_run_seq_cloned(s, ab, 2) && tc_run_seq_cloned(s, ba, 2);
}

static bool perm_rec(const tr_state *s, const tr_firing *fs, size_t n,
                     size_t depth, bool *used, tr_firing *cur) {
  if (depth == n) return tc_run_seq_cloned(s, cur, n);
  for (size_t i = 0; i < n; i++) {
    if (used[i]) continue;
    used[i] = true;
    cur[depth] = fs[i];
    if (!perm_rec(s, fs, n, depth + 1, used, cur)) {
      used[i] = false;
      return false;
    }
    used[i] = false;
  }
  return true;
}

bool tc_all_permutations_run(const tr_state *s, const tr_firing *fs, size_t n) {
  if (n == 0) return true;
  bool *used = xrealloc(NULL, n * sizeof *used);
  tr_firing *cur = xrealloc(NULL, n * sizeof *cur);
  memset(used, 0, n * sizeof *used);
  bool ok = perm_rec(s, fs, n, 0, used, cur);
  free(used);
  free(cur);
  return ok;
}

/* ============================================================================================
 * Snapshots & Commit Validation (§2: Advice, Eligibility, Maximality, Exact Ranking).
 * ========================================================================================== */

typedef struct {
  tr_member (*region)(tr_view *view, tr_term label, void *env);
  void *env;
  uint32_t space;
  tr_occ *ids;
  size_t n, cap;
} snap_collect_ctx;

static int snap_collect_host(tr_view *v, void *raw) {
  snap_collect_ctx *sc = (snap_collect_ctx *)raw;
  tr_term lbl = TR_NONE;
  for (tr_occ id = tr_view_next_present(v, 0, &lbl); id; id = tr_view_next_present(v, id, &lbl)) {
    if (sc->region(v, lbl, sc->env) == TR_IN) {
      EGROW(sc->ids, sc->n, sc->cap);
      sc->ids[sc->n++] = id;
    }
  }
  return 1;
}

tc_snapshot *tc_snapshot_take(const tr_state *live, uint32_t space,
                              tr_member (*region)(tr_view *view, tr_term label, void *env),
                              void *env) {
  tc_snapshot *snap = xrealloc(NULL, sizeof *snap);
  memset(snap, 0, sizeof *snap);
  snap->frozen = tr_state_clone(live);
  snap->snapshot_rev = tr_state_revision(live);
  if (region) {
    snap_collect_ctx sc = {region, env, space, NULL, 0, 0};
    tr_guard g = {TR_G_HOST, 0, 0, 0, NULL, NULL, 0, snap_collect_host, &sc};
    tr_firing f = {0, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, &g, 1};
    tr_admits(snap->frozen, &f, NULL);
    /* Filter by space if needed */
    tr_occ *filtered = NULL;
    size_t nf = 0, capf = 0;
    for (size_t i = 0; i < sc.n; i++) {
      uint32_t osp = 0;
      if (tr_occ_space(snap->frozen, sc.ids[i], &osp) && (space == TR_SPACE_ANY || osp == space)) {
        EGROW(filtered, nf, capf);
        filtered[nf++] = sc.ids[i];
      }
    }
    free(sc.ids);
    snap->seen_region = filtered;
    snap->nseen_region = nf;
  }
  return snap;
}

void tc_snapshot_free(tc_snapshot *snap) {
  if (!snap) return;
  tr_state_free(snap->frozen);
  free(snap->seen_region);
  free(snap);
}

tr_verdict tc_commit_proposal(tr_state *live, const tc_snapshot *snap,
                              const tc_proposal *prop, tc_commit_contract contract,
                              bool commit) {
  bool add_contract_guard =
      (contract == TC_CONTRACT_MAXIMAL || contract == TC_CONTRACT_EXACT_RANKING);
  size_t nguards = prop->nguards + (add_contract_guard ? 1 : 0);
  tr_guard *gs = nguards ? xrealloc(NULL, nguards * sizeof *gs) : NULL;
  tr_guard_ext *gxs = nguards ? xrealloc(NULL, nguards * sizeof *gxs) : NULL;
  for (size_t i = 0; i < prop->nguards; i++) {
    gs[i] = prop->guards[i];
    if (prop->guard_exts) gxs[i] = prop->guard_exts[i];
    else {
      memset(&gxs[i], 0, sizeof gxs[i]);
      gxs[i].space = prop->space;
    }
  }
  if (contract == TC_CONTRACT_MAXIMAL) {
    tr_guard *g = &gs[prop->nguards];
    tr_guard_ext *gx = &gxs[prop->nguards];
    memset(g, 0, sizeof *g);
    memset(gx, 0, sizeof *gx);
    g->kind = TR_G_BEST;
    g->region = prop->region;
    g->env = prop->env;
    gx->space = prop->space;
    gx->score = prop->score;
    gx->candidate_occ = prop->candidate_occ;
    gx->strict_unique = prop->strict_unique;
  } else if (contract == TC_CONTRACT_EXACT_RANKING) {
    tr_guard *g = &gs[prop->nguards];
    tr_guard_ext *gx = &gxs[prop->nguards];
    memset(g, 0, sizeof *g);
    memset(gx, 0, sizeof *gx);
    g->kind = TR_G_QUERY;
    g->region = prop->region;
    g->seen = snap ? snap->seen_region : NULL;
    g->nseen = snap ? snap->nseen_region : 0;
    g->env = prop->env;
    gx->space = prop->space;
  }
  uint32_t *make_spaces = prop->nmakes ? xrealloc(NULL, prop->nmakes * sizeof *make_spaces) : NULL;
  for (size_t i = 0; i < prop->nmakes; i++) make_spaces[i] = prop->space;
  tr_firing f = {
      prop->locals, prop->fresh, prop->takes, prop->ntakes, prop->reads, prop->nreads,
      prop->makes, prop->nmakes, prop->tells, prop->ntells, prop->apart, prop->napart,
      gs, nguards};
  tr_firing_ext ext = {
      make_spaces, gxs, prop->ask_cut, NULL, NULL, false, 0, 1.0, false, NULL, NULL, false};
  tr_verdict v = commit ? tr_fire_ext(live, &f, &ext, NULL) : tr_admits_ext(live, &f, &ext, NULL);
  free(gs);
  free(gxs);
  free(make_spaces);
  return v;
}

/* ============================================================================================
 * Stochastic Races, Explicit Random-Source Draws, and Metered Runs (§3).
 * ========================================================================================== */

double tc_compute_race(const tr_state *s, const tc_program *prog, tc_match_list *out) {
  tc_find_matches(s, prog, out);
  double total = 0.0;
  for (size_t i = 0; i < out->count; i++) total += out->items[i].rate;
  if (total > 0.0)
    for (size_t i = 0; i < out->count; i++) out->items[i].prob = out->items[i].rate / total;
  return total;
}

void tc_draw_ledger_free(tc_draw_ledger *l) {
  if (!l) return;
  free(l->source_ids);
  free(l->values);
  l->source_ids = NULL;
  l->values = NULL;
  l->count = l->cap = 0;
}

int64_t tc_draw_source(tc_draw_ledger *l, uint32_t source_id, int64_t sample_value) {
  for (size_t i = 0; i < l->count; i++)
    if (l->source_ids[i] == source_id) return l->values[i];
  EGROW(l->source_ids, l->count, l->cap);
  l->values = xrealloc(l->values, l->cap * sizeof *l->values);
  l->source_ids[l->count] = source_id;
  l->values[l->count] = sample_value;
  l->count++;
  return sample_value;
}

bool tc_metered_run(tr_state *s, const tr_firing *fs, const uint64_t *costs,
                    size_t n, uint64_t purse, uint64_t *spent_out) {
  tr_state *work = tr_state_clone(s);
  uint64_t spent = 0;
  for (size_t i = 0; i < n; i++) {
    uint64_t c = costs ? costs[i] : 1;
    if (spent + c > purse || tr_fire(work, &fs[i], NULL) != TR_ADMITTED) {
      tr_state_free(work);
      return false;
    }
    spent += c;
  }
  /* Commit whole metered run */
  for (size_t i = 0; i < n; i++) tr_fire(s, &fs[i], NULL);
  tr_state_free(work);
  if (spent_out) *spent_out = spent;
  return true;
}

/* ============================================================================================
 * Multi-World Constrained Answer Bags & Caller Reflection (§4 / E8 / E10).
 * ========================================================================================== */

void tc_answer_bag_free(tc_answer_bag *bag) {
  if (!bag) return;
  for (size_t i = 0; i < bag->count; i++) tr_state_free(bag->items[i].world);
  free(bag->items);
  bag->items = NULL;
  bag->count = bag->cap = 0;
}

void tc_collect_answers(const tr_state *s, const tc_rule *r, tr_term answer_template,
                        tc_answer_bag *out) {
  tc_match_list ms = {0};
  tc_find_rule_matches(s, r, 0, &ms);
  for (size_t i = 0; i < ms.count; i++) {
    tr_term ans = TR_NONE;
    if (ms.items[i].nmakes > 0) tr_present(ms.items[i].next, ms.items[i].made_ids[0], &ans);
    else ans = tr_resolve(ms.items[i].next, answer_template);
    EGROW(out->items, out->count, out->cap);
    out->items[out->count++] = (tc_answer){ans, tr_state_clone(ms.items[i].next)};
  }
  tc_match_list_free(&ms);
}

size_t tc_reflect_bag(const tr_state *caller, uint32_t caller_var,
                      const tc_answer_bag *bag, tc_answer_bag *surviving_out) {
  tr_ctx *ctx = tr_state_ctx(caller);
  size_t surviving = 0;
  for (size_t i = 0; i < bag->count; i++) {
    /* Conjoin caller's knowledge with answer world's bindings & disequations. */
    tr_state *merged = tr_state_clone(caller);
    const tr_state *aw = bag->items[i].world;
    uint32_t c_nvars = tr_vars(caller);
    uint32_t a_nvars = tr_vars(aw);
    /* Collect equations from answer world's bindings on shared caller vars + caller_var */
    tr_eq *tells = NULL;
    size_t nt = 0, capt = 0;
    for (uint32_t v = 0; v < c_nvars && v < a_nvars; v++) {
      if (tr_bound(aw, v)) {
        tr_term rhs = tr_resolve(aw, tr_var(ctx, v));
        if (tr_term_kind(ctx, rhs) != TR_VAR || tr_term_index(ctx, rhs) < c_nvars) {
          EGROW(tells, nt, capt);
          tells[nt++] = (tr_eq){tr_var(ctx, v), rhs};
        }
      }
    }
    if (caller_var < c_nvars && caller_var < a_nvars) {
      tr_term rhs = tr_resolve(aw, tr_var(ctx, caller_var));
      EGROW(tells, nt, capt);
      tells[nt++] = (tr_eq){tr_var(ctx, caller_var), rhs};
    }
    /* Collect live disequations from answer world referencing caller vars */
    tr_eq *apart = NULL;
    size_t na = 0, capa = 0;
    size_t nd = tr_diseq_raw_count(aw);
    for (size_t d = 0; d < nd; d++) {
      tr_term dl = TR_NONE, dr = TR_NONE;
      if (tr_diseq_at(aw, d, &dl, &dr)) {
        EGROW(apart, na, capa);
        apart[na++] = (tr_eq){dl, dr};
      }
    }
    tr_firing f = {0, 0, NULL, 0, NULL, 0, NULL, 0, tells, nt, apart, na, NULL, 0};
    if (tr_fire(merged, &f, NULL) == TR_ADMITTED) {
      surviving++;
      if (surviving_out) {
        EGROW(surviving_out->items, surviving_out->count, surviving_out->cap);
        surviving_out->items[surviving_out->count++] =
            (tc_answer){tr_resolve(merged, bag->items[i].term), merged};
        merged = NULL;
      }
    }
    tr_state_free(merged);
    free(tells);
    free(apart);
  }
  return surviving;
}
