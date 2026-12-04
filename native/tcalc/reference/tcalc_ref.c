/* tcalc_ref.c: reference implementation of the executable Transform Calculus step.
 * C11 + optional idiomatic x86-64 core (x86/tcalc_x86_core.S), zero external dependencies.
 *
 * Executes firings over hash-consed DAG terms, frames, WAM locals,
 * trail-based unification with pair-memo and Miller higher-order pattern solving,
 * dif/2 variable-watched disequations, born-identity ledger, named spaces & rights,
 * universal-over-all-solutions guards/queries/aggregates/maximality, AfterTells /
 * BeforeTells ask cuts, explicit fuel accounting, and lockstep C11/x86-64 checking.
 * The optional x86 decision core shares the host's preparation and publication.
 */
#include "tcalc_ref_internal.h"
#if defined(__x86_64__) && !defined(TCALC_NO_X86)
#define TCALC_HAVE_X86 1
#include "x86/tcalc_x86_abi.h"
#include "x86/tcalc_x86_ext_abi.h"
#include "x86/tcalc_x86_ho_abi.h"
#include "x86/tcalc_x86_queries_abi.h"
#include "x86/tcalc_x86_eq_abi.h"
#else
#define TCALC_HAVE_X86 0
#define TC_X86_HO_MAX_ARITY 32u
#define TC_X86_NEED_QBUF (-17)
#define TC_X86_NEED_UF (-18)
#endif

/* Internal macro aliases preserved for single-TU specialization (specialize/tcs_inside.h). */
#define NIL       TR_NIL
#define HAS_VAR   TR_FLAG_HAS_VAR
#define HAS_LOCAL TR_FLAG_HAS_LOCAL
#define HAS_FRESH TR_FLAG_HAS_FRESH

#include <ctype.h>
#include <stdlib.h>
#include <string.h>

/* ============================================================================================
 * Allocation and hashing.
 * ========================================================================================== */

static void *xrealloc(void *p, size_t n) {
  void *q = realloc(p, n ? n : 1);
  if (!q) {
    fputs("tcalc_ref: out of memory\n", stderr);
    abort();
  }
  return q;
}

#define GROW(arr, len, cap)                                   \
  do {                                                        \
    if ((len) >= (cap)) {                                     \
      (cap) = (cap) ? 2 * (cap) : 16;                         \
      (arr) = xrealloc((arr), (size_t)(cap) * sizeof *(arr)); \
    }                                                         \
  } while (0)

#define DUP(src, n) ((n) ? memcpy(xrealloc(NULL, (size_t)(n) * sizeof *(src)), (src), (size_t)(n) * sizeof *(src)) : NULL)

static uint64_t mix(uint64_t h, uint64_t x) {
  h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
  return h * 0xff51afd7ed558ccdULL;
}

/* ============================================================================================
 * Hash-consed term DAGs, symbol table, interned strings, and work lists.
 * ========================================================================================== */

typedef struct {
  char *name;
  uint32_t arity;
} symbol;

typedef struct {
  char *bytes;
  size_t len;
  uint64_t hash;
} str_entry;

typedef struct {
  tr_term *v;
  size_t n, cap;
} stack;

struct tr_ctx {
  tr_node *nodes;
  size_t nnodes, capnodes;
  bool prune_all_applications;
  tr_term *argv;
  size_t nargv, capargv;
  tr_term *slots; /* hash-consing table: power-of-two open addressing */
  size_t nslots;
  symbol *syms;
  size_t nsyms, capsyms;
  uint32_t *symtab;
  size_t capsymtab;
  str_entry *strs;
  size_t nstrs, capstrs;
  uint32_t *strtab;
  size_t capstrtab;
  uint32_t plus_sym;  /* cached symbol id for binary "+" if declared, else TR_NIL */
  uint32_t pair_sym;  /* cached symbol id for binary "pair" if declared, else TR_NIL */
  uint32_t fst_sym;   /* cached symbol id for unary "fst" if declared, else TR_NIL */
  uint32_t snd_sym;   /* cached symbol id for unary "snd" if declared, else TR_NIL */
  uint32_t apply_syms[TC_X86_HO_MAX_ARITY + 2]; /* cached "@apply"/0..33 */
  uint8_t *is_apply_sym; /* [capsyms]: 1 iff syms[id].name == "@apply" */
  uint32_t *stamp, *seen;
  tr_term *memo;
  size_t capmemo;
  uint32_t gen, seengen;
  tr_pairslot *pairs;
  size_t npairs, cappairs;
  uint32_t pairgen;
  stack lent[3];
  uint32_t *x86_work;
  size_t x86_work_cap;
  uint32_t *ho_scratch;
  size_t cap_ho_scratch;
};

static stack borrow(tr_ctx *c, int which) {
  stack p = c->lent[which];
  c->lent[which] = (stack){0};
  p.n = 0;
  return p;
}
static void give_back(tr_ctx *c, int which, stack p) {
  free(c->lent[which].v);
  c->lent[which] = p;
}

static const tr_node *ND(const tr_ctx *c, tr_term t) { return &c->nodes[t]; }
static tr_term ARG(const tr_ctx *c, tr_term t, uint32_t i) { return c->argv[c->nodes[t].args + i]; }

static void rehash(tr_ctx *c) {
  size_t n = c->nslots ? 2 * c->nslots : 1024;
  tr_term *slots = xrealloc(NULL, n * sizeof *slots);
  memset(slots, 0, n * sizeof *slots);
  for (size_t t = 1; t < c->nnodes; t++) {
    size_t i = (size_t)c->nodes[t].hash & (n - 1);
    while (slots[i]) i = (i + 1) & (n - 1);
    slots[i] = (tr_term)t;
  }
  free(c->slots);
  c->slots = slots;
  c->nslots = n;
}

static void grow_memo_to(tr_ctx *c, size_t need) {
  if (need <= c->capmemo) return;
  size_t cap = c->capmemo ? c->capmemo : 1024;
  while (cap < need) cap *= 2;
  c->stamp = xrealloc(c->stamp, cap * sizeof *c->stamp);
  c->seen = xrealloc(c->seen, cap * sizeof *c->seen);
  c->memo = xrealloc(c->memo, cap * sizeof *c->memo);
  memset(c->stamp + c->capmemo, 0, (cap - c->capmemo) * sizeof *c->stamp);
  memset(c->seen + c->capmemo, 0, (cap - c->capmemo) * sizeof *c->seen);
  c->capmemo = cap;
}

static void grow_memo(tr_ctx *c) { grow_memo_to(c, c->nnodes); }

#if TCALC_HAVE_X86
static void ensure_nodes_and_memo(tr_ctx *c, size_t min_cap) {
  if (c->capnodes < min_cap) {
    size_t cap = c->capnodes ? c->capnodes : 1024;
    while (cap < min_cap) cap *= 2;
    c->nodes = xrealloc(c->nodes, cap * sizeof *c->nodes);
    c->capnodes = cap;
  }
  grow_memo_to(c, c->capnodes);
}

static void ensure_ho_scratch(tr_ctx *c, size_t min_cap) {
  if (c->cap_ho_scratch >= min_cap) return;
  size_t cap = c->cap_ho_scratch ? c->cap_ho_scratch : 1024;
  while (cap < min_cap) cap *= 2;
  c->ho_scratch = xrealloc(c->ho_scratch, cap * sizeof *c->ho_scratch);
  c->cap_ho_scratch = cap;
}
#endif

static int cmp_occ_u64(const void *a, const void *b) {
  uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
  return (x > y) - (x < y);
}

static void next_gen(tr_ctx *c, uint32_t *gen, uint32_t *table) {
  if (++*gen == 0) {
    memset(table, 0, c->capmemo * sizeof *table);
    *gen = 1;
  }
}

static uint32_t umax(uint32_t a, uint32_t b) { return a > b ? a : b; }

static bool is_apply_symbol(const tr_ctx *c, uint32_t sym) {
  return sym < c->nsyms && c->is_apply_sym[sym] != 0;
}

static uint8_t application_flags(const tr_ctx *c, uint32_t arity, const tr_term *args) {
  if (arity >= 2 && ND(c, args[0])->kind == TR_BVAR)
    return TR_FLAG_HAS_APPLY | (c->prune_all_applications ? TR_FLAG_PRUNE_APPLY : 0);
  return TR_FLAG_HAS_APPLY | TR_FLAG_NONNEUTRAL_APPLY | TR_FLAG_PRUNE_APPLY;
}

static tr_term intern(tr_ctx *c, tr_kind kind, uint64_t val, uint32_t nargs, const tr_term *args) {
  uint64_t h = mix(mix((uint64_t)kind, val), nargs);
  for (uint32_t i = 0; i < nargs; i++) h = mix(h, args[i]);
  if (2 * (c->nnodes + 1) >= c->nslots) rehash(c);
  size_t mask = c->nslots - 1, i = (size_t)h & mask;
  for (; c->slots[i]; i = (i + 1) & mask) {
    const tr_node *n = &c->nodes[c->slots[i]];
    if (n->hash == h && n->kind == kind && n->val == val && n->nargs == nargs &&
        (nargs == 0 || memcmp(&c->argv[n->args], args, nargs * sizeof *args) == 0))
      return c->slots[i];
  }
  if (c->nnodes >= UINT32_MAX - 1 || c->nargv + nargs >= UINT32_MAX) {
    fputs("tcalc_ref: term table full\n", stderr);
    abort();
  }
  tr_node nd = {(uint8_t)kind, 0, 0, nargs, (uint32_t)c->nargv, 0, 0, 0, val, h};
  if (kind == TR_VAR) nd.flags = TR_FLAG_HAS_VAR, nd.maxvar = (uint32_t)val + 1;
  if (kind == TR_LOCAL) nd.flags = TR_FLAG_HAS_LOCAL, nd.maxlocal = (uint32_t)val + 1;
  if (kind == TR_FRESH) nd.flags = TR_FLAG_HAS_FRESH;
  if (kind == TR_NAME) nd.maxname = (uint32_t)val + 1;
  if (kind == TR_BVAR) nd.loose_bvar = val >= 65534u ? 65535u : (uint16_t)(val + 1u);
  if (kind == TR_LAM) nd.flags = TR_FLAG_HAS_LAM;
  if (kind == TR_APP && is_apply_symbol(c, (uint32_t)val))
    nd.flags = application_flags(c, nargs, args);
  uint16_t child_lbv = 0;
  for (uint32_t k = 0; k < nargs; k++) {
    const tr_node *a = &c->nodes[args[k]];
    nd.flags |= a->flags;
    nd.maxvar = umax(nd.maxvar, a->maxvar);
    nd.maxname = umax(nd.maxname, a->maxname);
    nd.maxlocal = umax(nd.maxlocal, a->maxlocal);
    if (a->loose_bvar > child_lbv) child_lbv = a->loose_bvar;
  }
  if (kind == TR_LAM) {
    nd.loose_bvar = child_lbv == 0 ? 0u : (child_lbv == 65535u ? 65535u : (uint16_t)(child_lbv - 1u));
  } else if (kind == TR_APP) {
    nd.loose_bvar = child_lbv;
  }
  while (c->nargv + nargs > c->capargv) {
    c->capargv = c->capargv ? 2 * c->capargv : 1024;
    c->argv = xrealloc(c->argv, c->capargv * sizeof *c->argv);
  }
  if (nargs) memcpy(&c->argv[c->nargv], args, nargs * sizeof *args);
  c->nargv += nargs;
  GROW(c->nodes, c->nnodes, c->capnodes);
  tr_term t = (tr_term)c->nnodes++;
  c->nodes[t] = nd;
  c->slots[i] = t;
  grow_memo(c);
  return t;
}

static void ensure_pairs(tr_ctx *c, size_t min_cap) {
  if (c->cappairs >= min_cap) return;
  size_t cap = c->cappairs ? c->cappairs : 256;
  while (cap < min_cap) cap *= 2;
  tr_pairslot *nw = xrealloc(NULL, cap * sizeof *nw);
  memset(nw, 0, cap * sizeof *nw);
  free(c->pairs);
  c->pairs = nw;
  c->cappairs = cap;
  c->pairgen = 0;
  c->npairs = 0;
}

static void ensure_x86_work(tr_ctx *c, size_t min_cap) {
  if (c->x86_work_cap >= min_cap) return;
  size_t cap = c->x86_work_cap ? c->x86_work_cap : 1024;
  while (cap < min_cap) cap *= 2;
  c->x86_work = xrealloc(c->x86_work, cap * sizeof *c->x86_work);
  c->x86_work_cap = cap;
}

tr_ctx *tr_ctx_new(void) {
  tr_ctx *c = xrealloc(NULL, sizeof *c);
  memset(c, 0, sizeof *c);
  c->plus_sym = TR_NIL;
  c->pair_sym = TR_NIL;
  c->fst_sym = TR_NIL;
  c->snd_sym = TR_NIL;
  for (uint32_t k = 0; k < TC_X86_HO_MAX_ARITY + 2; k++) c->apply_syms[k] = TR_NIL;
  GROW(c->nodes, c->nnodes, c->capnodes);
  c->nodes[0] = (tr_node){0xff, 0, 0, 0, 0, 0, 0, 0, 0, 0}; /* TR_NONE */
  c->nnodes = 1;
  rehash(c);
  grow_memo(c);
  ensure_pairs(c, 256);
  ensure_x86_work(c, 1024);
  return c;
}

void tr_ctx_free(tr_ctx *c) {
  if (!c) return;
  for (size_t i = 0; i < c->nsyms; i++) free(c->syms[i].name);
  free(c->syms);
  free(c->is_apply_sym);
  free(c->symtab);
  for (size_t i = 0; i < c->nstrs; i++) free(c->strs[i].bytes);
  free(c->strs);
  free(c->strtab);
  free(c->nodes);
  free(c->argv);
  free(c->slots);
  free(c->stamp);
  free(c->seen);
  free(c->memo);
  free(c->pairs);
  for (int i = 0; i < 3; i++) free(c->lent[i].v);
  free(c->x86_work);
  free(c->ho_scratch);
  free(c);
}

size_t tr_ctx_terms(const tr_ctx *c) { return c->nnodes - 1; }

static uint64_t symbol_hash(const char *name, uint32_t arity) {
  uint64_t h = arity;
  for (const unsigned char *p = (const unsigned char *)name; *p; p++) h = mix(h, *p);
  return h;
}

uint32_t tr_symbol(tr_ctx *c, const char *name, uint32_t arity) {
  if (2 * (c->nsyms + 1) > c->capsymtab) {
    size_t cap = c->capsymtab ? 2 * c->capsymtab : 64;
    uint32_t *tab = xrealloc(NULL, cap * sizeof *tab);
    memset(tab, 0, cap * sizeof *tab);
    for (size_t i = 0; i < c->nsyms; i++) {
      size_t j = (size_t)symbol_hash(c->syms[i].name, c->syms[i].arity) & (cap - 1);
      while (tab[j]) j = (j + 1) & (cap - 1);
      tab[j] = (uint32_t)i + 1;
    }
    free(c->symtab);
    c->symtab = tab;
    c->capsymtab = cap;
  }
  size_t j = (size_t)symbol_hash(name, arity) & (c->capsymtab - 1);
  for (; c->symtab[j]; j = (j + 1) & (c->capsymtab - 1)) {
    const symbol *s = &c->syms[c->symtab[j] - 1];
    if (s->arity == arity && strcmp(s->name, name) == 0) return c->symtab[j] - 1;
  }
  if (c->nsyms >= c->capsyms) {
    size_t old_cap = c->capsyms;
    c->capsyms = c->capsyms ? 2 * c->capsyms : 16;
    c->syms = xrealloc(c->syms, c->capsyms * sizeof *c->syms);
    c->is_apply_sym = xrealloc(c->is_apply_sym, c->capsyms * sizeof *c->is_apply_sym);
    memset(c->is_apply_sym + old_cap, 0, (c->capsyms - old_cap) * sizeof *c->is_apply_sym);
  }
  size_t len = strlen(name) + 1;
  uint32_t id = (uint32_t)c->nsyms++;
  c->syms[id] = (symbol){memcpy(xrealloc(NULL, len), name, len), arity};
  c->symtab[j] = id + 1;
  bool is_app = (strcmp(name, "@apply") == 0);
  c->is_apply_sym[id] = is_app ? 1u : 0u;
  if (is_app && arity <= TC_X86_HO_MAX_ARITY + 1) c->apply_syms[arity] = id;
  if (arity == 2 && strcmp(name, "+") == 0) c->plus_sym = id;
  if (arity == 2 && strcmp(name, "pair") == 0) c->pair_sym = id;
  if (arity == 1 && strcmp(name, "fst") == 0) c->fst_sym = id;
  if (arity == 1 && strcmp(name, "snd") == 0) c->snd_sym = id;
  return id;
}

static void ensure_ho_symbols(tr_ctx *c, bool need_pairs) {
  for (uint32_t k = 1; k <= TC_X86_HO_MAX_ARITY + 1; k++)
    if (c->apply_syms[k] == TR_NIL) (void)tr_symbol(c, "@apply", k);
  if (need_pairs) {
    if (c->pair_sym == TR_NIL) (void)tr_symbol(c, "pair", 2);
    if (c->fst_sym == TR_NIL) (void)tr_symbol(c, "fst", 1);
    if (c->snd_sym == TR_NIL) (void)tr_symbol(c, "snd", 1);
  }
}

const char *tr_symbol_name(const tr_ctx *c, uint32_t s) { return c->syms[s].name; }
uint32_t tr_symbol_arity(const tr_ctx *c, uint32_t s) { return c->syms[s].arity; }

static uint64_t bytes_hash(const char *bytes, size_t len) {
  uint64_t h = mix(0x517cc1b727220a95ULL, len);
  for (size_t i = 0; i < len; i++) h = mix(h, (unsigned char)bytes[i]);
  return h;
}

static uint32_t intern_string_id(tr_ctx *c, const char *bytes, size_t len) {
  uint64_t h = bytes_hash(bytes, len);
  if (2 * (c->nstrs + 1) > c->capstrtab) {
    size_t cap = c->capstrtab ? 2 * c->capstrtab : 64;
    uint32_t *tab = xrealloc(NULL, cap * sizeof *tab);
    memset(tab, 0, cap * sizeof *tab);
    for (size_t i = 0; i < c->nstrs; i++) {
      size_t j = (size_t)c->strs[i].hash & (cap - 1);
      while (tab[j]) j = (j + 1) & (cap - 1);
      tab[j] = (uint32_t)i + 1;
    }
    free(c->strtab);
    c->strtab = tab;
    c->capstrtab = cap;
  }
  size_t j = (size_t)h & (c->capstrtab - 1);
  for (; c->strtab[j]; j = (j + 1) & (c->capstrtab - 1)) {
    const str_entry *e = &c->strs[c->strtab[j] - 1];
    if (e->hash == h && e->len == len && (len == 0 || memcmp(e->bytes, bytes, len) == 0))
      return c->strtab[j] - 1;
  }
  GROW(c->strs, c->nstrs, c->capstrs);
  char *copy = xrealloc(NULL, len + 1);
  if (len) memcpy(copy, bytes, len);
  copy[len] = '\0';
  uint32_t id = (uint32_t)c->nstrs++;
  c->strs[id] = (str_entry){copy, len, h};
  c->strtab[j] = id + 1;
  return id;
}

tr_term tr_app(tr_ctx *c, uint32_t sym, const tr_term *args) {
  return intern(c, TR_APP, sym, c->syms[sym].arity, args);
}
tr_term tr_const(tr_ctx *c, const char *name) { return tr_app(c, tr_symbol(c, name, 0), NULL); }
tr_term tr_code(tr_ctx *c, int64_t v) { return intern(c, TR_CODE, (uint64_t)v, 0, NULL); }
tr_term tr_string(tr_ctx *c, const char *bytes, size_t len) {
  return intern(c, TR_STRING, intern_string_id(c, bytes ? bytes : "", len), 0, NULL);
}
tr_term tr_name(tr_ctx *c, uint32_t i) { return intern(c, TR_NAME, i, 0, NULL); }
tr_term tr_var(tr_ctx *c, uint32_t i) { return intern(c, TR_VAR, i, 0, NULL); }
tr_term tr_local(tr_ctx *c, uint32_t i) { return intern(c, TR_LOCAL, i, 0, NULL); }
tr_term tr_fresh(tr_ctx *c, uint32_t i) { return intern(c, TR_FRESH, i, 0, NULL); }
tr_term tr_bvar(tr_ctx *c, uint64_t i) { return i <= INT64_MAX ? intern(c, TR_BVAR, i, 0, NULL) : TR_NONE; }
tr_term tr_lam(tr_ctx *c, tr_term body) { return intern(c, TR_LAM, 0, 1, &body); }

tr_term tr_apply(tr_ctx *c, tr_term fn, const tr_term *args, uint32_t nargs) {
  if (nargs == 0) return fn;
  tr_term small[16];
  tr_term *buf = (1 + nargs) <= 16 ? small : xrealloc(NULL, (size_t)(1 + nargs) * sizeof *buf);
  buf[0] = fn;
  for (uint32_t i = 0; i < nargs; i++) buf[1 + i] = args[i];
  uint32_t sym = tr_symbol(c, "@apply", 1 + nargs);
  tr_term out = tr_app(c, sym, buf);
  if (buf != small) free(buf);
  return out;
}

typedef struct {
  uint64_t key;
  tr_term val;
  uint32_t used;
} dag_memo_slot;

typedef struct {
  dag_memo_slot *tab;
  size_t cap;
  size_t len;
} dag_memo;

static bool dag_memo_get(const dag_memo *m, uint64_t key, tr_term *out) {
  if (!m->tab) return false;
  size_t mask = m->cap - 1;
  for (size_t i = (size_t)mix(0, key) & mask; m->tab[i].used; i = (i + 1) & mask) {
    if (m->tab[i].key == key) {
      *out = m->tab[i].val;
      return true;
    }
  }
  return false;
}

static void dag_memo_put(dag_memo *m, uint64_t key, tr_term val) {
  if (2 * (m->len + 1) > m->cap) {
    size_t cap = m->cap ? 2 * m->cap : 64;
    dag_memo_slot *nw = xrealloc(NULL, cap * sizeof *nw);
    memset(nw, 0, cap * sizeof *nw);
    for (size_t i = 0; i < m->cap; i++) {
      if (m->tab[i].used) {
        size_t j = (size_t)mix(0, m->tab[i].key) & (cap - 1);
        while (nw[j].used) j = (j + 1) & (cap - 1);
        nw[j] = m->tab[i];
      }
    }
    free(m->tab);
    m->tab = nw;
    m->cap = cap;
  }
  size_t mask = m->cap - 1;
  size_t i = (size_t)mix(0, key) & mask;
  while (m->tab[i].used) {
    if (m->tab[i].key == key) {
      m->tab[i].val = val;
      return;
    }
    i = (i + 1) & mask;
  }
  m->tab[i] = (dag_memo_slot){key, val, 1u};
  m->len++;
}

static tr_term shift_bvar_rec(tr_ctx *c, tr_term t, int32_t delta, uint64_t cutoff, dag_memo *memo) {
  const tr_node *n = ND(c, t);
  if (delta == 0 || (n->loose_bvar < 65535u && n->loose_bvar <= cutoff)) return t;
  if (n->kind == TR_BVAR) {
    uint64_t idx = n->val;
    if (idx < cutoff) return t;
    uint64_t shifted;
    if (delta < 0) {
      uint64_t amount = (uint64_t)(-(int64_t)delta);
      shifted = idx < amount ? 0 : idx - amount;
    } else {
      /* External indices are at most INT64_MAX and each new index consumes
       * a distinct 32-bit term handle. Shifts increase an index by at most
       * INT32_MAX. Thus every reachable shifted value fits in this field. */
      shifted = idx + (uint32_t)delta;
    }
    return intern(c, TR_BVAR, shifted, 0, NULL);
  }
  /* Within one walk, offsets differ by at most the height of the term DAG,
   * strictly fewer than 2^32 nodes. Their low 32 bits distinguish them. */
  uint64_t mkey = ((uint64_t)t << 32) | (uint32_t)cutoff;
  tr_term cached = TR_NONE;
  if (dag_memo_get(memo, mkey, &cached)) return cached;
  tr_term out = t;
  if (n->kind == TR_LAM) {
    tr_term b = ARG(c, t, 0);
    tr_term b2 = shift_bvar_rec(c, b, delta, cutoff + 1, memo);
    out = b2 == b ? t : tr_lam(c, b2);
  } else if (n->kind == TR_APP && n->nargs > 0) {
    uint32_t k = n->nargs, sym = (uint32_t)n->val;
    tr_term small[8];
    tr_term *buf = k <= 8 ? small : xrealloc(NULL, k * sizeof *buf);
    bool changed = false;
    for (uint32_t i = 0; i < k; i++) {
      tr_term a = ARG(c, t, i);
      buf[i] = shift_bvar_rec(c, a, delta, cutoff, memo);
      changed |= buf[i] != a;
    }
    out = changed ? tr_app(c, sym, buf) : t;
    if (buf != small) free(buf);
  }
  dag_memo_put(memo, mkey, out);
  return out;
}

tr_term tr_shift_bvar(tr_ctx *c, tr_term t, int32_t delta, uint32_t cutoff) {
  const tr_node *n = ND(c, t);
  if (delta == 0 || (n->loose_bvar < 65535u && n->loose_bvar <= cutoff)) return t;
  dag_memo memo = {NULL, 0, 0};
  tr_term out = shift_bvar_rec(c, t, delta, cutoff, &memo);
  free(memo.tab);
  return out;
}

static tr_term subst_bvar_rec(tr_ctx *c, tr_term t, uint64_t idx, tr_term replacement, dag_memo *memo) {
  const tr_node *n = ND(c, t);
  if (n->loose_bvar < 65535u && n->loose_bvar <= idx) return t;
  if (n->kind == TR_BVAR) {
    uint64_t i = n->val;
    if (i == idx) return replacement;
    if (i > idx) return intern(c, TR_BVAR, i - 1, 0, NULL);
    return t;
  }
  /* As for shift, offsets in a single walk differ by less than 2^32. */
  uint64_t mkey = ((uint64_t)t << 32) | (uint32_t)idx;
  tr_term cached = TR_NONE;
  if (dag_memo_get(memo, mkey, &cached)) return cached;
  tr_term out = t;
  if (n->kind == TR_LAM) {
    tr_term b = ARG(c, t, 0);
    const tr_node *nb = ND(c, b);
    if (nb->loose_bvar < 65535u && nb->loose_bvar <= idx + 1) {
      out = t;
    } else {
      tr_term shifted = tr_shift_bvar(c, replacement, 1, 0);
      tr_term b2 = subst_bvar_rec(c, b, idx + 1, shifted, memo);
      out = b2 == b ? t : tr_lam(c, b2);
    }
  } else if (n->kind == TR_APP && n->nargs > 0) {
    uint32_t k = n->nargs, sym = (uint32_t)n->val;
    tr_term small[8];
    tr_term *buf = k <= 8 ? small : xrealloc(NULL, k * sizeof *buf);
    bool changed = false;
    for (uint32_t i = 0; i < k; i++) {
      tr_term a = ARG(c, t, i);
      buf[i] = subst_bvar_rec(c, a, idx, replacement, memo);
      changed |= buf[i] != a;
    }
    out = changed ? tr_app(c, sym, buf) : t;
    if (buf != small) free(buf);
  }
  dag_memo_put(memo, mkey, out);
  return out;
}

tr_term tr_subst_bvar(tr_ctx *c, tr_term t, uint32_t idx, tr_term replacement) {
  const tr_node *n = ND(c, t);
  if (n->loose_bvar < 65535u && n->loose_bvar <= idx) return t;
  dag_memo memo = {NULL, 0, 0};
  tr_term out = subst_bvar_rec(c, t, idx, replacement, &memo);
  free(memo.tab);
  return out;
}

tr_term tr_beta_reduce(tr_ctx *c, tr_term fn, const tr_term *args, uint32_t nargs) {
  tr_term cur = fn;
  uint32_t pos = 0;
  while (pos < nargs && ND(c, cur)->kind == TR_LAM) {
    cur = tr_subst_bvar(c, ARG(c, cur, 0), 0, args[pos]);
    pos++;
  }
  if (pos < nargs) {
    uint32_t rem = nargs - pos;
    const tr_node *nc = ND(c, cur);
    if (nc->kind == TR_APP && is_apply_symbol(c, (uint32_t)nc->val) && nc->nargs > 0) {
      uint32_t prev = nc->nargs;
      uint32_t total = prev + rem;
      tr_term small[16];
      tr_term *buf = total <= 16 ? small : xrealloc(NULL, (size_t)total * sizeof *buf);
      for (uint32_t i = 0; i < prev; i++) buf[i] = ARG(c, cur, i);
      for (uint32_t i = 0; i < rem; i++) buf[prev + i] = args[pos + i];
      uint32_t sym = tr_symbol(c, "@apply", total);
      tr_term out = tr_app(c, sym, buf);
      if (buf != small) free(buf);
      return out;
    }
    return tr_apply(c, cur, args + pos, rem);
  }
  return cur;
}

tr_kind tr_term_kind(const tr_ctx *c, tr_term t) { return (tr_kind)c->nodes[t].kind; }

bool tr_term_is_rigid(const tr_ctx *c, tr_term t) {
  /* Interning collects these flags over the entire DAG. */
  return t != TR_NONE &&
         !(ND(c, t)->flags & (TR_FLAG_OPEN | TR_FLAG_HAS_FRESH | TR_FLAG_HAS_APPLY));
}
uint32_t tr_term_symbol(const tr_ctx *c, tr_term t) { return (uint32_t)c->nodes[t].val; }
uint32_t tr_term_arity(const tr_ctx *c, tr_term t) { return c->nodes[t].nargs; }
tr_term tr_term_arg(const tr_ctx *c, tr_term t, uint32_t i) { return ARG(c, t, i); }
int64_t tr_term_code(const tr_ctx *c, tr_term t) { return (int64_t)c->nodes[t].val; }
const char *tr_term_string(const tr_ctx *c, tr_term t, size_t *len) {
  const str_entry *e = &c->strs[c->nodes[t].val];
  if (len) *len = e->len;
  return e->bytes;
}
uint64_t tr_bvar_index(const tr_ctx *c, tr_term t) { return c->nodes[t].val; }
uint32_t tr_term_index(const tr_ctx *c, tr_term t) { return (uint32_t)c->nodes[t].val; }

static void pairs_begin(tr_ctx *c) {
  if (++c->pairgen == 0) {
    memset(c->pairs, 0, c->cappairs * sizeof *c->pairs);
    c->pairgen = 1;
  }
  c->npairs = 0;
}

static bool pairs_add(tr_ctx *c, tr_term a, tr_term b) {
  if (a > b) {
    tr_term tmp = a;
    a = b;
    b = tmp;
  }
  if (2 * (c->npairs + 1) > c->cappairs) {
    size_t cap = c->cappairs ? 2 * c->cappairs : 256;
    tr_pairslot *old = c->pairs, *nw = xrealloc(NULL, cap * sizeof *nw);
    memset(nw, 0, cap * sizeof *nw);
    for (size_t i = 0; i < c->cappairs; i++)
      if (old[i].gen == c->pairgen) {
        size_t j = (size_t)mix(0, old[i].key) & (cap - 1);
        while (nw[j].gen == c->pairgen) j = (j + 1) & (cap - 1);
        nw[j] = old[i];
      }
    free(old);
    c->pairs = nw;
    c->cappairs = cap;
  }
  uint64_t key = ((uint64_t)a << 32) | b;
  size_t j = (size_t)mix(0, key) & (c->cappairs - 1);
  for (; c->pairs[j].gen == c->pairgen; j = (j + 1) & (c->cappairs - 1))
    if (c->pairs[j].key == key) return false;
  c->pairs[j] = (tr_pairslot){key, c->pairgen, 0};
  c->npairs++;
  return true;
}

typedef struct {
  tr_term small[8];
  tr_term *v;
} argbuf;
static tr_term *argbuf_init(argbuf *b, uint32_t n) {
  b->v = n <= 8 ? b->small : xrealloc(NULL, n * sizeof *b->v);
  return b->v;
}
static void argbuf_done(argbuf *b) {
  if (b->v != b->small) free(b->v);
}

/* ============================================================================================
 * Reader and printer.
 * ========================================================================================== */

struct tr_scope {
  char **names;
  uint32_t n, cap;
};

tr_scope *tr_scope_new(void) {
  tr_scope *s = xrealloc(NULL, sizeof *s);
  memset(s, 0, sizeof *s);
  return s;
}
void tr_scope_free(tr_scope *s) {
  if (!s) return;
  for (uint32_t i = 0; i < s->n; i++) free(s->names[i]);
  free(s->names);
  free(s);
}
uint32_t tr_scope_size(const tr_scope *s) { return s->n; }

static uint32_t scope_local(tr_scope *s, const char *name, size_t len) {
  if (name)
    for (uint32_t i = 0; i < s->n; i++)
      if (s->names[i] && strlen(s->names[i]) == len && memcmp(s->names[i], name, len) == 0) return i;
  GROW(s->names, s->n, s->cap);
  s->names[s->n] = NULL;
  if (name) {
    s->names[s->n] = xrealloc(NULL, len + 1);
    memcpy(s->names[s->n], name, len);
    s->names[s->n][len] = 0;
  }
  return s->n++;
}

typedef struct {
  const char *p;
  bool bad;
  tr_ctx *c;
  tr_scope *sc;
} reader;

static void skip(reader *r) {
  while (isspace((unsigned char)*r->p)) r->p++;
}

static int64_t number(reader *r) {
  bool neg = *r->p == '-';
  if (neg) r->p++;
  if (!isdigit((unsigned char)*r->p)) r->bad = true;
  uint64_t v = 0;
  while (isdigit((unsigned char)*r->p)) v = v * 10 + (uint64_t)(*r->p++ - '0');
  return neg ? -(int64_t)v : (int64_t)v;
}

static tr_term read_term(reader *r) {
  skip(r);
  char ch = *r->p;
  if (ch == '"') {
    r->p++;
    char *buf = NULL;
    size_t len = 0, cap = 0;
    while (*r->p && *r->p != '"') {
      char c = *r->p++;
      if (c == '\\' && *r->p) c = *r->p++;
      GROW(buf, len, cap);
      buf[len++] = c;
    }
    if (*r->p == '"') r->p++;
    else r->bad = true;
    tr_term t = r->bad ? TR_NONE : tr_string(r->c, buf ? buf : "", len);
    free(buf);
    return t;
  }
  if (ch == '-' || isdigit((unsigned char)ch)) return tr_code(r->c, number(r));
  if (ch == '$' || ch == '@' || ch == '#' || ch == '^') {
    r->p++;
    if (ch == '^') {
      uint64_t value = 0;
      if (!isdigit((unsigned char)*r->p)) { r->bad = true; return TR_NONE; }
      while (isdigit((unsigned char)*r->p)) {
        uint32_t digit = (uint32_t)(*r->p++ - '0');
        if (value > ((uint64_t)INT64_MAX - digit) / 10u) r->bad = true;
        else value = 10u * value + digit;
      }
      return r->bad ? TR_NONE : tr_bvar(r->c, value);
    }
    int64_t i = number(r);
    if (i < 0 || i > (int64_t)UINT32_MAX) r->bad = true;
    if (ch == '$') return tr_var(r->c, (uint32_t)i);
    if (ch == '@') return tr_name(r->c, (uint32_t)i);
    return tr_fresh(r->c, (uint32_t)i);
  }
  const char *start = r->p;
  while (isalnum((unsigned char)*r->p) || *r->p == '_') r->p++;
  size_t len = (size_t)(r->p - start);
  if (!len) {
    r->bad = true;
    return TR_NONE;
  }
  if (len == 1 && *start == '_') return tr_local(r->c, scope_local(r->sc, NULL, 0));
  if (isupper((unsigned char)*start) || *start == '_') return tr_local(r->c, scope_local(r->sc, start, len));
  char *name = xrealloc(NULL, len + 1);
  memcpy(name, start, len);
  name[len] = 0;
  skip(r);
  tr_term *args = NULL, t = TR_NONE;
  uint32_t n = 0, cap = 0;
  if (*r->p == '(') {
    r->p++;
    for (;;) {
      tr_term a = read_term(r);
      GROW(args, n, cap);
      args[n++] = a;
      skip(r);
      if (*r->p == ',') {
        r->p++;
        continue;
      }
      if (*r->p == ')') r->p++;
      else r->bad = true;
      break;
    }
  }
  if (!r->bad) {
    if (strcmp(name, "lam") == 0 && n == 1) t = tr_lam(r->c, args[0]);
    else t = tr_app(r->c, tr_symbol(r->c, name, n), args);
  }
  free(args);
  free(name);
  return t;
}

tr_term tr_read(tr_ctx *c, tr_scope *sc, const char *text) {
  reader r = {text, false, c, sc};
  tr_term t = read_term(&r);
  skip(&r);
  return (r.bad || *r.p) ? TR_NONE : t;
}

void tr_print(FILE *out, const tr_ctx *c, tr_term t) {
  const tr_node *n = ND(c, t);
  switch ((tr_kind)n->kind) {
  case TR_CODE: fprintf(out, "%lld", (long long)(int64_t)n->val); return;
  case TR_NAME: fprintf(out, "@%llu", (unsigned long long)n->val); return;
  case TR_VAR: fprintf(out, "$%llu", (unsigned long long)n->val); return;
  case TR_LOCAL: fprintf(out, "L%llu", (unsigned long long)n->val); return;
  case TR_FRESH: fprintf(out, "#%llu", (unsigned long long)n->val); return;
  case TR_BVAR: fprintf(out, "^%llu", (unsigned long long)n->val); return;
  case TR_STRING: {
    const str_entry *e = &c->strs[n->val];
    fputc('"', out);
    for (size_t i = 0; i < e->len; i++) {
      if (e->bytes[i] == '"' || e->bytes[i] == '\\') fputc('\\', out);
      fputc(e->bytes[i], out);
    }
    fputc('"', out);
    return;
  }
  case TR_LAM:
    fputs("lam(", out);
    tr_print(out, c, ARG(c, t, 0));
    fputc(')', out);
    return;
  case TR_APP:
    fputs(c->syms[n->val].name, out);
    if (!n->nargs) return;
    fputc('(', out);
    for (uint32_t i = 0; i < n->nargs; i++) {
      if (i) fputc(',', out);
      tr_print(out, c, ARG(c, t, i));
    }
    fputc(')', out);
    return;
  }
  fputs("?", out);
}

/* ============================================================================================
 * Open-addressing 64-bit hash map (occurrence ids, born ledger, head buckets).
 * ========================================================================================== */

#define TOMB UINT64_MAX

typedef struct {
  uint64_t *key;
  uint32_t *val;
  size_t cap, used;
} u64map;

static size_t u64map_find(const u64map *m, uint64_t k) {
  if (!m->cap) return SIZE_MAX;
  for (size_t j = (size_t)mix(1, k) & (m->cap - 1);; j = (j + 1) & (m->cap - 1)) {
    if (m->key[j] == k) return j;
    if (!m->key[j]) return SIZE_MAX;
  }
}

static void u64map_put(u64map *m, uint64_t k, uint32_t v) {
  if (2 * (m->used + 1) > m->cap) {
    u64map old = *m;
    size_t live = 0;
    for (size_t i = 0; i < old.cap; i++) live += old.key[i] && old.key[i] != TOMB;
    m->cap = 64;
    while (4 * (live + 1) > m->cap) m->cap *= 2;
    m->key = xrealloc(NULL, m->cap * sizeof *m->key);
    m->val = xrealloc(NULL, m->cap * sizeof *m->val);
    memset(m->key, 0, m->cap * sizeof *m->key);
    m->used = 0;
    for (size_t i = 0; i < old.cap; i++)
      if (old.key[i] && old.key[i] != TOMB) u64map_put(m, old.key[i], old.val[i]);
    free(old.key);
    free(old.val);
  }
  size_t j = (size_t)mix(1, k) & (m->cap - 1);
  while (m->key[j] && m->key[j] != TOMB && m->key[j] != k) j = (j + 1) & (m->cap - 1);
  if (!m->key[j]) m->used++;
  m->key[j] = k;
  m->val[j] = v;
}

static void u64map_del(u64map *m, uint64_t k) {
  size_t j = u64map_find(m, k);
  if (j != SIZE_MAX) m->key[j] = TOMB;
}

static void u64map_free(u64map *m) {
  free(m->key);
  free(m->val);
}

static u64map u64map_clone(const u64map *m) {
  u64map c = *m;
  c.key = DUP(m->key, m->cap);
  c.val = DUP(m->val, m->cap);
  return c;
}

/* ============================================================================================
 * States.
 * ========================================================================================== */

struct tr_state {
  tr_ctx *ctx;
  tr_term *bind;
  uint32_t *watched;
  uint32_t *var_level;
  uint32_t nvars, capbind;
  uint32_t nnames;
  uint32_t *name_level;
  uint32_t capnames;
  tr_term *env;
  uint32_t *watched_env;
  uint32_t *local_level;
  uint32_t capenv;
  uint32_t ho_top;
  bool eta_enabled;
  bool pair_eta_enabled;
  bool rational_enabled;
  bool has_any_levels;
  bool firing_levels;
  bool has_ho_terms;
  tr_eq *eq_bubbles;
  size_t neq_bubbles, cap_bubbles;
  uint32_t *uf_parent;
  uint32_t *uf_apps;
  uint32_t *uf_touched;
  size_t cap_uf;
  tr_diseq *ds;
  size_t nds, capds, live_ds;
  tr_watch *ws;
  size_t nws, capws;
  tr_wtrail *wtrail;
  size_t nwtrail, capwtrail;
  uint32_t sep_mark;
  tr_slot *sl;
  size_t nsl, capsl;
  uint32_t freeslot, first, last;
  size_t count;
  size_t n_schema_slots;
  u64map ids;
  u64map born;
  u64map heads;
  tr_bucket *bk;
  size_t nbk, capbk;
  tr_occ next_id;
  tr_trail_entry *trail;
  size_t ntrail, captrail;
  const tr_eq *told;
  size_t ntold;
  /* Extensions */
  tr_backend backend;
  tr_normalize_fn normalize;
  void *theory_env;
  bool enforce_born;
  uint64_t rev;
  double grade;
  /* Active decision fuel state */
  bool has_fuel;
  uint64_t fuel;
  uint64_t last_fuel_remaining;
  bool budget_hit;
};

static tr_backend default_env_backend(void) {
  const char *v = getenv("TCALC_REF_BACKEND");
  if (!v) return TR_BACKEND_C;
  if (strcmp(v, "x86") == 0) return TR_BACKEND_X86;
  if (strcmp(v, "checked") == 0) return TR_BACKEND_CHECKED;
  if (strcmp(v, "vericore") == 0) return TR_BACKEND_VERICORE;
  return TR_BACKEND_C;
}

tr_state *tr_state_new(tr_ctx *c) {
  tr_state *s = xrealloc(NULL, sizeof *s);
  memset(s, 0, sizeof *s);
  s->ctx = c;
  s->next_id = 1;
  s->freeslot = s->first = s->last = TR_NIL;
  s->backend = default_env_backend();
  s->enforce_born = true;
  s->grade = 1.0;
  GROW(s->bk, s->nbk, s->capbk);
  s->bk[s->nbk++] = (tr_bucket){TR_NIL, TR_NIL, 0, 0};
  return s;
}

tr_state *tr_state_clone(const tr_state *s) {
  tr_state *t = xrealloc(NULL, sizeof *t);
  *t = *s;
  t->bind = DUP(s->bind, s->capbind);
  t->watched = DUP(s->watched, s->capbind);
  t->var_level = DUP(s->var_level, s->capbind);
  t->name_level = DUP(s->name_level, s->capnames);
  t->env = NULL;
  t->watched_env = NULL;
  t->local_level = NULL;
  t->capenv = 0;
  t->ho_top = 0;
  t->eq_bubbles = DUP(s->eq_bubbles, s->neq_bubbles);
  t->cap_bubbles = s->neq_bubbles;
  t->uf_parent = NULL;
  t->uf_apps = NULL;
  t->uf_touched = NULL;
  t->cap_uf = 0;
  t->ds = DUP(s->ds, s->nds);
  t->capds = s->nds;
  t->ws = DUP(s->ws, s->nws);
  t->capws = s->nws;
  t->wtrail = NULL;
  t->nwtrail = t->capwtrail = 0;
  t->sep_mark = 0;
  t->sl = DUP(s->sl, s->nsl);
  t->capsl = s->nsl;
  t->ids = u64map_clone(&s->ids);
  t->born = u64map_clone(&s->born);
  t->heads = u64map_clone(&s->heads);
  t->bk = DUP(s->bk, s->nbk);
  t->capbk = s->nbk;
  t->trail = NULL;
  t->ntrail = t->captrail = 0;
  t->told = NULL;
  t->ntold = 0;
  t->has_fuel = false;
  t->fuel = 0;
  t->budget_hit = false;
  return t;
}

void tr_state_free(tr_state *s) {
  if (!s) return;
  free(s->bind);
  free(s->watched);
  free(s->var_level);
  free(s->name_level);
  free(s->env);
  free(s->watched_env);
  free(s->local_level);
  free(s->eq_bubbles);
  free(s->uf_parent);
  free(s->uf_apps);
  free(s->uf_touched);
  free(s->ds);
  free(s->ws);
  free(s->wtrail);
  free(s->sl);
  u64map_free(&s->ids);
  u64map_free(&s->born);
  u64map_free(&s->heads);
  free(s->bk);
  free(s->trail);
  free(s);
}

static uint32_t grow_to(uint32_t cap, uint64_t n);
static void ensure_vars(tr_state *s, uint64_t n);
static void ensure_names(tr_state *s, uint64_t n);

tr_ctx *tr_state_ctx(const tr_state *s) { return s->ctx; }
void tr_state_set_backend(tr_state *s, tr_backend backend) { s->backend = backend; }
tr_backend tr_state_backend(const tr_state *s) { return s->backend; }
void tr_state_set_eta(tr_state *s, bool enabled) {
  if (s->eta_enabled != enabled) {
    s->eta_enabled = enabled;
    s->rev++;
  }
}
bool tr_state_eta(const tr_state *s) { return s->eta_enabled; }
void tr_state_set_pair_eta(tr_state *s, bool enabled) {
  if (enabled) ensure_ho_symbols(s->ctx, true);
  if (s->pair_eta_enabled != enabled) {
    s->pair_eta_enabled = enabled;
    s->rev++;
  }
}
bool tr_state_pair_eta(const tr_state *s) { return s->pair_eta_enabled; }
void tr_state_set_rational(tr_state *s, bool enabled) {
  if (s->rational_enabled != enabled) {
    s->rational_enabled = enabled;
    s->rev++;
  }
}
bool tr_state_rational(const tr_state *s) { return s->rational_enabled; }
void tr_state_add_bubble_eq(tr_state *s, tr_term left, tr_term right) {
  if (!left || !right || left == right) return;
  GROW(s->eq_bubbles, s->neq_bubbles, s->cap_bubbles);
  s->eq_bubbles[s->neq_bubbles++] = (tr_eq){left, right};
  s->rev++;
}
void tr_state_clear_bubbles(tr_state *s) {
  if (s->neq_bubbles) {
    s->neq_bubbles = 0;
    s->rev++;
  }
}
size_t tr_state_bubble_count(const tr_state *s) { return s->neq_bubbles; }
void tr_state_set_var_level(tr_state *s, uint32_t var, uint32_t level) {
  ensure_vars(s, (uint64_t)var + 1);
  s->var_level[var] = level;
  if (level > 0) s->has_any_levels = true;
}
uint32_t tr_state_var_level(const tr_state *s, uint32_t var) {
  return (s->var_level && var < s->capbind) ? s->var_level[var] : 0u;
}
void tr_state_set_name_level(tr_state *s, uint32_t name, uint32_t level) {
  ensure_names(s, (uint64_t)name + 1);
  s->name_level[name] = level;
  if (level > 0) s->has_any_levels = true;
}
uint32_t tr_state_name_level(const tr_state *s, uint32_t name) {
  return (s->name_level && name < s->capnames) ? s->name_level[name] : 0u;
}
void tr_state_set_theory(tr_state *s, tr_normalize_fn norm, void *env) {
  s->normalize = norm;
  s->theory_env = env;
  s->rev++;
}
bool tr_state_has_theory(const tr_state *s) { return s->normalize != NULL; }
void tr_state_set_born_ledger(tr_state *s, bool enforce) { s->enforce_born = enforce; }
bool tr_state_was_born(const tr_state *s, tr_occ id) {
  return id && id != TOMB && u64map_find(&s->born, id) != SIZE_MAX;
}
uint64_t tr_state_revision(const tr_state *s) { return s->rev; }
double tr_state_grade(const tr_state *s) { return s->grade; }
uint64_t tr_state_last_fuel_remaining(const tr_state *s) { return s->last_fuel_remaining; }
uint32_t tr_vars(const tr_state *s) { return s->nvars; }
uint32_t tr_names(const tr_state *s) { return s->nnames; }
size_t tr_present_count(const tr_state *s) { return s->count; }
static int diseq_residual_c(tr_state *s, tr_term a, tr_term b, uint32_t *v1_out, uint32_t *v2_out);

static bool diseq_is_nontrivial(const tr_state *s, size_t idx) {
  if (idx >= s->nds || !s->ds[idx].live) return false;
  if (s->normalize || s->eta_enabled || s->pair_eta_enabled || s->rational_enabled || s->neq_bubbles > 0)
    return true;
  tr_state *ms = (tr_state *)s;
  uint32_t v1 = TR_NIL, v2 = TR_NIL;
  return diseq_residual_c(ms, s->ds[idx].left, s->ds[idx].right, &v1, &v2) != 1;
}

size_t tr_apart_count(const tr_state *s) {
  if (s->live_ds == 0 || s->normalize || s->eta_enabled || s->pair_eta_enabled ||
      s->rational_enabled || s->neq_bubbles > 0)
    return s->live_ds;
  size_t cnt = 0;
  for (size_t i = 0; i < s->nds; i++)
    if (diseq_is_nontrivial(s, i)) cnt++;
  return cnt;
}
bool tr_bound(const tr_state *s, uint32_t v) { return v < s->nvars && s->bind[v] != TR_NONE; }
size_t tr_diseq_raw_count(const tr_state *s) { return s->nds; }
bool tr_diseq_at(const tr_state *s, size_t idx, tr_term *left, tr_term *right) {
  if (!diseq_is_nontrivial(s, idx)) return false;
  if (left) *left = s->ds[idx].left;
  if (right) *right = s->ds[idx].right;
  return true;
}

static uint32_t find_slot(const tr_state *s, tr_occ id) {
  if (!id || id == TOMB) return TR_NIL;
#if TCALC_HAVE_X86
  if (s->backend == TR_BACKEND_X86 || s->backend == TR_BACKEND_VERICORE)
    return tcalc_x86_u64map_find(s->ids.key, s->ids.val, s->ids.cap, id);
  if (s->backend == TR_BACKEND_CHECKED) {
    size_t j = u64map_find(&s->ids, id);
    uint32_t cr = j == SIZE_MAX ? TR_NIL : s->ids.val[j];
    uint32_t xr = tcalc_x86_u64map_find(s->ids.key, s->ids.val, s->ids.cap, id);
    if (cr != xr) {
      fprintf(stderr, "tcalc_ref CHECKED MISMATCH in find_slot(%llu): C=%u x86=%u\n",
              (unsigned long long)id, cr, xr);
      abort();
    }
    return cr;
  }
#endif
  size_t j = u64map_find(&s->ids, id);
  return j == SIZE_MAX ? TR_NIL : s->ids.val[j];
}

bool tr_occ_space(const tr_state *s, tr_occ id, uint32_t *space) {
  uint32_t i = find_slot(s, id);
  if (i == TR_NIL) return false;
  if (space) *space = s->sl[i].space;
  return true;
}

uint32_t tr_occ_schema(const tr_state *s, tr_occ id) {
  uint32_t i = find_slot(s, id);
  return i == TR_NIL ? 0 : s->sl[i].schema;
}

bool tr_state_equal(const tr_state *a, const tr_state *b) {
  if (a->ctx != b->ctx || a->nvars != b->nvars || a->nnames != b->nnames || a->count != b->count ||
      a->live_ds != b->live_ds || a->next_id != b->next_id ||
      a->eta_enabled != b->eta_enabled || a->pair_eta_enabled != b->pair_eta_enabled ||
      a->rational_enabled != b->rational_enabled || a->neq_bubbles != b->neq_bubbles)
    return false;
  for (size_t i = 0; i < a->neq_bubbles; i++)
    if (a->eq_bubbles[i].left != b->eq_bubbles[i].left ||
        a->eq_bubbles[i].right != b->eq_bubbles[i].right)
      return false;
  for (uint32_t v = 0; v < a->nvars; v++)
    if (a->bind[v] != b->bind[v] || tr_state_var_level(a, v) != tr_state_var_level(b, v))
      return false;
  for (uint32_t n = 0; n < a->nnames; n++)
    if (tr_state_name_level(a, n) != tr_state_name_level(b, n))
      return false;
  for (size_t i = 0, j = 0;; i++, j++) {
    while (i < a->nds && !a->ds[i].live) i++;
    while (j < b->nds && !b->ds[j].live) j++;
    if (i >= a->nds || j >= b->nds) {
      if (i < a->nds || j < b->nds) return false;
      break;
    }
    if (a->ds[i].left != b->ds[j].left || a->ds[i].right != b->ds[j].right) return false;
  }
  for (uint32_t i = a->first, j = b->first; i != TR_NIL || j != TR_NIL; i = a->sl[i].next, j = b->sl[j].next) {
    if (i == TR_NIL || j == TR_NIL) return false;
    if (a->sl[i].id != b->sl[j].id || a->sl[i].label != b->sl[j].label ||
        a->sl[i].schema != b->sl[j].schema || a->sl[i].space != b->sl[j].space)
      return false;
  }
  return true;
}

static uint32_t grow_to(uint32_t cap, uint64_t n) {
  if (n > UINT32_MAX) {
    fputs("tcalc_ref: too many variables\n", stderr);
    abort();
  }
  if (!cap) cap = 64;
  while (cap < n) cap = cap > UINT32_MAX / 2 ? UINT32_MAX : 2 * cap;
  return cap;
}

static void ensure_vars(tr_state *s, uint64_t n) {
  if (n <= s->capbind) return;
  uint32_t cap = grow_to(s->capbind, n);
  s->bind = xrealloc(s->bind, (size_t)cap * sizeof *s->bind);
  s->watched = xrealloc(s->watched, (size_t)cap * sizeof *s->watched);
  s->var_level = xrealloc(s->var_level, (size_t)cap * sizeof *s->var_level);
  for (uint32_t v = s->capbind; v < cap; v++) {
    s->bind[v] = TR_NONE;
    s->watched[v] = TR_NIL;
    s->var_level[v] = 0u;
  }
  s->capbind = cap;
}

static void ensure_names(tr_state *s, uint64_t n) {
  if (n <= s->capnames) return;
  uint32_t cap = grow_to(s->capnames, n);
  s->name_level = xrealloc(s->name_level, (size_t)cap * sizeof *s->name_level);
  for (uint32_t i = s->capnames; i < cap; i++) s->name_level[i] = 0u;
  s->capnames = cap;
}

static void ensure_env(tr_state *s, uint64_t n) {
  if (n <= s->capenv) return;
  uint32_t cap = grow_to(s->capenv, n);
  s->env = xrealloc(s->env, (size_t)cap * sizeof *s->env);
  s->watched_env = xrealloc(s->watched_env, (size_t)cap * sizeof *s->watched_env);
  s->local_level = xrealloc(s->local_level, (size_t)cap * sizeof *s->local_level);
  for (uint32_t v = s->capenv; v < cap; v++) {
    s->env[v] = TR_NONE;
    s->watched_env[v] = TR_NIL;
    s->local_level[v] = 0u;
  }
  s->capenv = cap;
}

#if TCALC_HAVE_X86
static void ensure_trail(tr_state *s, size_t min_cap) {
  if (s->captrail >= min_cap) return;
  size_t cap = s->captrail ? s->captrail : 64;
  while (cap < min_cap) cap *= 2;
  s->trail = xrealloc(s->trail, cap * sizeof *s->trail);
  s->captrail = cap;
}
#endif

/* ============================================================================================
 * Fuel helper and x86 VM marshalling.
 * ========================================================================================== */

static bool fuel_tick(tr_state *s) {
  if (!s->has_fuel) return true;
  if (s->fuel == 0) {
    s->budget_hit = true;
    return false;
  }
  s->fuel--;
  return true;
}

#if TCALC_HAVE_X86
static void vm_fill(tr_state *s, tr_x86_vm *vm) {
  tr_ctx *c = s->ctx;
  ensure_pairs(c, 256);
  ensure_x86_work(c, 1024);
  ensure_trail(s, 64);
  vm->nodes = c->nodes;
  vm->argv = c->argv;
  vm->bind = s->bind;
  vm->env = s->env;
  vm->trail = s->trail;
  vm->seen = c->seen;
  vm->work = c->x86_work;
  vm->told = s->told;
  vm->ds = s->ds;
  vm->ws = s->ws;
  vm->watched = s->watched;
  vm->sl = s->sl;
  vm->bk = s->bk;
  vm->pairs = c->pairs;
  vm->ntrail = s->ntrail;
  vm->captrail = s->captrail;
  vm->work_cap = c->x86_work_cap;
  vm->ntold = s->ntold;
  vm->fuel = s->fuel;
  vm->pairs_mask = c->cappairs - 1;
  vm->capbind = s->capbind;
  vm->capenv = s->capenv;
  vm->seengen = c->seengen;
  vm->pairgen = c->pairgen;
  vm->has_fuel = s->has_fuel ? 1u : 0u;
  vm->plus_sym = c->plus_sym;
  vm->first_occ = s->first;
  vm->apply_sym = TR_NIL;
  vm->heads_key = s->heads.key;
  vm->heads_val = s->heads.val;
  vm->heads_cap = s->heads.cap;
  vm->nnodes = (uint32_t)c->nnodes;
  vm->sep_mark = s->sep_mark;
  vm->watched_env = s->watched_env;
}

static void vm_sync(tr_state *s, const tr_x86_vm *vm) {
  s->ntrail = (size_t)vm->ntrail;
  s->fuel = vm->fuel;
  s->ctx->seengen = vm->seengen;
  s->ctx->pairgen = vm->pairgen;
  s->sep_mark = vm->sep_mark;
}

static bool vm_handle_grow(tr_state *s, int64_t code) {
  tr_ctx *c = s->ctx;
  if (code == TC_X86_NEED_WORK) {
    ensure_x86_work(c, c->x86_work_cap * 2);
    return true;
  }
  if (code == TC_X86_NEED_TRAIL) {
    ensure_trail(s, s->captrail ? s->captrail * 2 : 128);
    return true;
  }
  if (code == TC_X86_NEED_PAIRS) {
    ensure_pairs(c, c->cappairs ? c->cappairs * 2 : 512);
    memset(c->pairs, 0, c->cappairs * sizeof *c->pairs);
    c->pairgen = 1;
    return true;
  }
  if (code == TC_X86_NEED_SEENGEN) {
    memset(c->seen, 0, c->capmemo * sizeof *c->seen);
    c->seengen = 1;
    return true;
  }
  return false;
}

static void vm_ext_fill(tr_state *s, tr_x86_ext_vm *ext, const tr_term *slot_opened, size_t nsl) {
  ext->fn_deref = tcalc_x86_deref;
  ext->fn_same = tcalc_x86_same;
  ext->fn_unify = tcalc_x86_unify;
  ext->fn_separated = tcalc_x86_separated;
  ext->fn_possible = tcalc_x86_possible;
  ext->fn_head_bucket = tcalc_x86_head_bucket;
  ext->fn_eval_arith = tcalc_x86_eval_arith;
  ext->fn_undo = tcalc_x86_undo;
  ext->ds = s->ds;
  ext->ws = s->ws;
  ext->watched = s->watched;
  ext->watched_env = s->watched_env;
  ext->wtrail = s->wtrail;
  ext->nds = s->nds;
  ext->capds = s->capds;
  ext->live_ds = s->live_ds;
  ext->nws = s->nws;
  ext->capws = s->capws;
  ext->nwtrail = s->nwtrail;
  ext->capwtrail = s->capwtrail;
  ext->slot_opened = slot_opened;
  ext->nsl = nsl;
}

static void vm_ext_sync(tr_state *s, const tr_x86_ext_vm *ext) {
  s->nds = (size_t)ext->nds;
  s->live_ds = (size_t)ext->live_ds;
  s->nws = (size_t)ext->nws;
  s->nwtrail = (size_t)ext->nwtrail;
}

static bool vm_ext_handle_grow(tr_state *s, int64_t code) {
  if (vm_handle_grow(s, code)) return true;
  if (code == TC_X86_NEED_DS) {
    size_t cap = s->capds ? 2 * s->capds : 16;
    s->ds = xrealloc(s->ds, cap * sizeof *s->ds);
    s->capds = cap;
    return true;
  }
  if (code == TC_X86_NEED_WS) {
    size_t cap = s->capws ? 2 * s->capws : 16;
    s->ws = xrealloc(s->ws, cap * sizeof *s->ws);
    s->capws = cap;
    return true;
  }
  if (code == TC_X86_NEED_WTRAIL) {
    size_t cap = s->capwtrail ? 2 * s->capwtrail : 16;
    s->wtrail = xrealloc(s->wtrail, cap * sizeof *s->wtrail);
    s->capwtrail = cap;
    return true;
  }
  return false;
}

static void ho_vm_fill(tr_state *s, tr_x86_ho_vm *ho, bool has_levels,
                       const tr_term *slot_opened, size_t nsl) {
  tr_ctx *c = s->ctx;
  /* States can share an intern table and select different theories. Keep
   * traversing applications in a profile with fst/snd or a user normalizer.
   * Only the native acceleration bit is mutable. */
  bool visit_applications = s->pair_eta_enabled || s->normalize != NULL;
  if (c->prune_all_applications != visit_applications) {
    c->prune_all_applications = visit_applications;
    for (size_t i = 1; i < c->nnodes; i++) {
      tr_node *n = &c->nodes[i];
      if ((n->flags & (TR_FLAG_HAS_APPLY | TR_FLAG_NONNEUTRAL_APPLY)) != TR_FLAG_HAS_APPLY)
        continue;
      if (visit_applications) n->flags |= TR_FLAG_PRUNE_APPLY;
      else n->flags &= ~TR_FLAG_PRUNE_APPLY;
    }
  }
  ensure_ho_symbols(c, s->pair_eta_enabled);
  ensure_ho_scratch(c, 1024);
  ensure_nodes_and_memo(c, c->nnodes + 1);
  vm_fill(s, &ho->vm);
  ho->mut_nodes = c->nodes;
  ho->mut_argv = c->argv;
  ho->slots = c->slots;
  ho->nnodes = c->nnodes;
  ho->capnodes = c->capnodes < c->capmemo ? c->capnodes : c->capmemo;
  ho->nargv = c->nargv;
  ho->capargv = c->capargv;
  ho->nslots = c->nslots;
  ho->var_level = s->var_level;
  ho->local_level = s->local_level;
  ho->name_level = s->name_level;
  ho->apply_syms = c->apply_syms;
  ho->is_apply_sym = c->is_apply_sym;
  ho->nsyms = c->nsyms;
  ho->capnames = s->capnames;
  ho->ho_top = s->ho_top;
  ho->eta_enabled = s->eta_enabled ? 1u : 0u;
  ho->pair_eta_en = s->pair_eta_enabled ? 1u : 0u;
  ho->pair_sym = c->pair_sym;
  ho->fst_sym = c->fst_sym;
  ho->snd_sym = c->snd_sym;
  ho->has_levels = has_levels ? 1u : 0u;
  ho->fn_undo = tcalc_x86_undo;
  ho->fn_eval_arith = tcalc_x86_eval_arith;
  ho->ho_scratch = c->ho_scratch;
  ho->ho_sp = 0;
  ho->cap_scratch = c->cap_ho_scratch;
  ho->nds = s->nds;
  ho->slot_opened = slot_opened;
  ho->nsl = nsl;
  ho->ho_depth_lim = 256u;
  ho->pad0 = 0;
  ho->pad_reserved = 0;
}

static void ho_vm_sync(tr_state *s, const tr_x86_ho_vm *ho) {
  vm_sync(s, &ho->vm);
  tr_ctx *c = s->ctx;
  /* The native interner conservatively marks every application with bit 4.
   * Refine its new nodes in child-before-parent order at publication. */
  for (size_t i = c->nnodes; i < ho->nnodes; i++) {
    tr_node *n = &c->nodes[i];
    if (!(n->flags & TR_FLAG_PRUNE_APPLY)) continue;
    const tr_term *args = n->nargs ? c->argv + n->args : NULL;
    uint8_t all_apply_bits = TR_FLAG_PRUNE_APPLY | TR_FLAG_HAS_APPLY | TR_FLAG_NONNEUTRAL_APPLY;
    uint8_t flags = n->flags & ~all_apply_bits;
    if (n->kind == TR_APP && is_apply_symbol(c, (uint32_t)n->val))
      flags |= application_flags(c, n->nargs, args);
    for (uint32_t j = 0; j < n->nargs; j++) flags |= ND(c, args[j])->flags & all_apply_bits;
    n->flags = flags;
  }
  c->nnodes = (size_t)ho->nnodes;
  s->ctx->nargv = (size_t)ho->nargv;
  s->ho_top = ho->ho_top;
}

static bool ho_handle_grow(tr_state *s, int64_t code) {
  if (vm_handle_grow(s, code)) return true;
  tr_ctx *c = s->ctx;
  if (code == TC_X86_NEED_NODES) {
    ensure_nodes_and_memo(c, c->capnodes ? c->capnodes * 2 : 1024);
    return true;
  }
  if (code == TC_X86_NEED_ARGV) {
    c->capargv = c->capargv ? 2 * c->capargv : 1024;
    c->argv = xrealloc(c->argv, c->capargv * sizeof *c->argv);
    return true;
  }
  if (code == TC_X86_NEED_SLOTS) {
    rehash(c);
    return true;
  }
  if (code == TC_X86_NEED_ENV) {
    ensure_env(s, s->capenv ? (uint64_t)s->capenv * 2 : 64);
    return true;
  }
  if (code == TC_X86_NEED_SCRATCH) {
    ensure_ho_scratch(c, c->cap_ho_scratch ? c->cap_ho_scratch * 2 : 1024);
    return true;
  }
  return false;
}
#endif

/* ============================================================================================
 * Core theory operations: deref, occurs, unify (with Miller patterns), same, separated, possible.
 * ========================================================================================== */

static tr_term binding(const tr_state *s, const tr_node *n) {
  if (n->kind == TR_VAR) return n->val < s->capbind ? s->bind[n->val] : TR_NONE;
  if (n->kind == TR_LOCAL) return n->val < s->capenv ? s->env[n->val] : TR_NONE;
  return TR_NONE;
}

static tr_term deref_rec(const tr_state *s, tr_term t, uint32_t depth) {
  tr_ctx *c = s->ctx;
  if (depth > 256u) return t;
  for (;;) {
    if (s->normalize) t = s->normalize(c, t, s->theory_env);
    const tr_node *n = ND(c, t);
    tr_term b = binding(s, n);
    if (b != TR_NONE) {
      t = b;
      continue;
    }
    if (n->kind == TR_APP && is_apply_symbol(c, (uint32_t)n->val) && n->nargs >= 1) {
      if (n->nargs == 1) {
        tr_term a0 = ARG(c, t, 0);
        tr_term fn = deref_rec(s, a0, depth + 1);
        if (ND(c, fn)->kind != TR_VAR && ND(c, fn)->kind != TR_LOCAL) {
          t = fn;
          continue;
        }
        return fn == a0 ? t : tr_app(c, (uint32_t)n->val, &fn);
      }
      uint32_t na = n->nargs - 1;
      uint32_t sym = (uint32_t)n->val;
      tr_term a0 = ARG(c, t, 0);
      tr_term fn = deref_rec(s, a0, depth + 1);
      const tr_node *nf = ND(c, fn);
      if (nf->kind == TR_LAM ||
          (nf->kind == TR_APP && nf->nargs > 0 && is_apply_symbol(c, (uint32_t)nf->val))) {
        tr_term small[8];
        tr_term *buf = na <= 8 ? small : xrealloc(NULL, na * sizeof *buf);
        for (uint32_t i = 0; i < na; i++) buf[i] = ARG(c, t, 1 + i);
        tr_term t2 = tr_beta_reduce(c, fn, buf, na);
        if (buf != small) free(buf);
        if (t2 == t) return t;
        t = t2;
        continue;
      }
      if (fn != a0) {
        tr_term small[8];
        tr_term *buf = (na + 1) <= 8 ? small : xrealloc(NULL, (size_t)(na + 1) * sizeof *buf);
        buf[0] = fn;
        for (uint32_t i = 0; i < na; i++) buf[1 + i] = ARG(c, t, 1 + i);
        tr_term out = tr_app(c, sym, buf);
        if (buf != small) free(buf);
        return out;
      }
      return t;
    }
    if (s->pair_eta_enabled && n->kind == TR_APP && n->nargs == 1 && c->pair_sym != TR_NIL &&
        ((uint32_t)n->val == c->fst_sym || (uint32_t)n->val == c->snd_sym)) {
      uint32_t sym = (uint32_t)n->val;
      tr_term p = deref_rec(s, ARG(c, t, 0), depth + 1);
      const tr_node *np = ND(c, p);
      if (np->kind == TR_APP && np->nargs == 2 && (uint32_t)np->val == c->pair_sym) {
        t = ARG(c, p, sym == c->snd_sym ? 1u : 0u);
        continue;
      }
    }
    return t;
  }
}

static tr_term deref(const tr_state *s, tr_term t) { return deref_rec(s, t, 0); }

static bool is_var(const tr_node *n) { return n->kind == TR_VAR || n->kind == TR_LOCAL; }

static void push(stack *p, tr_term a) {
  GROW(p->v, p->n, p->cap);
  p->v[p->n++] = a;
}
static void push2(stack *p, tr_term a, tr_term b) {
  push(p, a);
  push(p, b);
}

static void bind_node(tr_state *s, tr_term x, tr_term t) {
  const tr_node *n = ND(s->ctx, x);
  GROW(s->trail, s->ntrail, s->captrail);
  if (n->kind == TR_VAR) {
    s->bind[n->val] = t;
    s->trail[s->ntrail++] = (tr_trail_entry){(uint32_t)n->val, TR_NONE};
  } else {
    s->env[n->val] = t;
    s->trail[s->ntrail++] = (tr_trail_entry){(uint32_t)n->val | TR_LOCAL_BIT, TR_NONE};
  }
}

static void undo(tr_state *s, size_t mark) {
  while (s->ntrail > mark) {
    tr_trail_entry e = s->trail[--s->ntrail];
    if (e.slot & TR_LOCAL_BIT) s->env[e.slot & ~TR_LOCAL_BIT] = e.old_val;
    else s->bind[e.slot] = e.old_val;
  }
  if (s->sep_mark > mark) s->sep_mark = (uint32_t)mark;
}

/* Reversible union-find path compression along variable chains of length >= 2.
 * Records (slot, old_val) on the value trail so undo(mark) restores every link exactly. */
static tr_term deref_compress_c(tr_state *s, tr_term t) {
  tr_term root = deref(s, t);
  if (t == root) return root;
  tr_ctx *c = s->ctx;
  const tr_node *n0 = ND(c, t);
  if (!is_var(n0)) return root;
  tr_term nxt0 = binding(s, n0);
  if (nxt0 == root || nxt0 == TR_NONE) return root;
  tr_term cur = t;
  while (cur != root) {
    const tr_node *nc = ND(c, cur);
    if (!is_var(nc)) break;
    tr_term nxt = binding(s, nc);
    if (nxt == TR_NONE || nxt == root) break;
    GROW(s->trail, s->ntrail, s->captrail);
    if (nc->kind == TR_VAR) {
      s->trail[s->ntrail++] = (tr_trail_entry){(uint32_t)nc->val, nxt};
      s->bind[nc->val] = root;
    } else {
      s->trail[s->ntrail++] = (tr_trail_entry){(uint32_t)nc->val | TR_LOCAL_BIT, nxt};
      s->env[nc->val] = root;
    }
    cur = nxt;
  }
  return root;
}

/* Huet (1976) single end-of-unification 3-color DFS acyclicity check over newly
 * bound variables trail[entry_mark .. ntrail). Visits each open DAG node at most once. */
static bool acyclic_c(tr_state *s, size_t entry_mark) {
  if (s->ntrail <= entry_mark) return true;
  tr_ctx *c = s->ctx;
  if (c->seengen >= UINT32_MAX - 2u) {
    memset(c->seen, 0, c->capmemo * sizeof *c->seen);
    c->seengen = 0;
  }
  uint32_t gray = ++c->seengen;
  uint32_t black = ++c->seengen;
  stack p = borrow(c, 0);
  bool ok = true;
  for (size_t i = entry_mark; ok && i < s->ntrail; i++) {
    if (s->trail[i].old_val != TR_NONE) continue;
    uint32_t slot = s->trail[i].slot;
    tr_term target = (slot & TR_LOCAL_BIT) ? s->env[slot & ~TR_LOCAL_BIT] : s->bind[slot];
    if (target == TR_NONE) continue;
    tr_term root = deref(s, target);
    const tr_node *nr = ND(c, root);
    if (!(nr->flags & TR_FLAG_OPEN) || c->seen[root] == black) continue;
    if (nr->kind != TR_APP && nr->kind != TR_LAM) continue;
    push(&p, root);
    while (ok && p.n) {
      if (!fuel_tick(s)) {
        ok = false;
        break;
      }
      uint32_t raw = p.v[--p.n];
      if (raw & TR_LOCAL_BIT) {
        c->seen[raw & ~TR_LOCAL_BIT] = black;
        continue;
      }
      tr_term u = deref(s, raw);
      const tr_node *nu = ND(c, u);
      if (!(nu->flags & TR_FLAG_OPEN)) continue;
      if (c->seen[u] == black) continue;
      if (c->seen[u] == gray) {
        ok = false;
        break;
      }
      if (nu->kind != TR_APP && nu->kind != TR_LAM) {
        c->seen[u] = black;
        continue;
      }
      c->seen[u] = gray;
      push(&p, u | TR_LOCAL_BIT);
      for (uint32_t k = 0; k < nu->nargs; k++) push(&p, ARG(c, u, k));
    }
  }
  give_back(c, 0, p);
  return ok;
}

static bool bind_first(const tr_node *x, const tr_node *y) {
  if (x->kind != y->kind) return x->kind == TR_LOCAL;
  return x->val > y->val;
}

/* ============================================================================================
 * M2 Higher-Order Miller Pattern Unification, Scope Levels, Function beta-eta & Pair beta-eta
 * (1-to-1 C11 mirror of x86/tcalc_x86_ho.S).
 * ========================================================================================== */

static uint32_t ho_var_level_c(const tr_state *s, tr_term v) {
  const tr_node *n = ND(s->ctx, v);
  if (n->kind == TR_VAR) return tr_state_var_level(s, (uint32_t)n->val);
  if (n->kind == TR_LOCAL) return (s->local_level && n->val < s->capenv) ? s->local_level[n->val] : 0u;
  return 0u;
}

static uint32_t ho_name_level_c(const tr_state *s, uint32_t idx) {
  return tr_state_name_level(s, idx);
}

static tr_term ho_fresh_local_c(tr_state *s, uint32_t level) {
  uint32_t idx = s->ho_top;
  if (idx >= TR_LOCAL_BIT) return TR_NONE;
  ensure_env(s, (uint64_t)idx + 1);
  tr_term loc = tr_local(s->ctx, idx);
  s->env[idx] = TR_NONE;
  s->local_level[idx] = level;
  s->ho_top = idx + 1;
  return loc;
}

static tr_term ho_wrap_lams_c(tr_ctx *c, uint32_t count, tr_term body) {
  for (uint32_t i = 0; i < count; i++) body = tr_lam(c, body);
  return body;
}

static tr_term ho_build_proj_c(tr_ctx *c, tr_term head, uint32_t wrap_arity,
                               const uint32_t *bvars, uint32_t nb) {
  tr_term body = head;
  if (nb > 0) {
    tr_term args[TC_X86_HO_MAX_ARITY];
    for (uint32_t i = 0; i < nb; i++) args[i] = tr_bvar(c, bvars[i]);
    body = tr_apply(c, head, args, nb);
  }
  return ho_wrap_lams_c(c, wrap_arity, body);
}

static bool ho_is_pair_term(const tr_ctx *c, tr_term t) {
  const tr_node *n = ND(c, t);
  return c->pair_sym != TR_NIL && n->kind == TR_APP && n->nargs == 2 && (uint32_t)n->val == c->pair_sym;
}

static tr_term ho_as_miller_flex_c(const tr_state *s, uint32_t depth, tr_term t,
                                   uint32_t *ys, uint32_t *arity_out, bool *is_miller_out) {
  const tr_ctx *c = s->ctx;
  const tr_node *n = ND(c, t);
  if (is_var(n)) {
    *arity_out = 0;
    *is_miller_out = false;
    return t;
  }
  if (n->kind != TR_APP || !is_apply_symbol(c, (uint32_t)n->val) || n->nargs < 1) {
    *arity_out = 0;
    *is_miller_out = false;
    return TR_NONE;
  }
  uint32_t arity = n->nargs - 1;
  if (arity > TC_X86_HO_MAX_ARITY) {
    *arity_out = 0;
    *is_miller_out = false;
    return TR_NONE;
  }
  tr_term fn = deref(s, ARG(c, t, 0));
  if (!is_var(ND(c, fn))) {
    *arity_out = 0;
    *is_miller_out = false;
    return TR_NONE;
  }
  for (uint32_t i = 0; i < arity; i++) {
    tr_term ai = deref(s, ARG(c, t, 1 + i));
    const tr_node *na = ND(c, ai);
    if (na->kind != TR_BVAR || na->val >= depth) {
      *arity_out = 0;
      *is_miller_out = false;
      return TR_NONE;
    }
    uint32_t y = (uint32_t)na->val;
    for (uint32_t j = 0; j < i; j++)
      if (ys[j] == y) {
        *arity_out = 0;
        *is_miller_out = false;
        return TR_NONE;
      }
    ys[i] = y;
  }
  *arity_out = arity;
  *is_miller_out = true;
  return fn;
}

/* 0 = none, 1 = guarded (only directly inside fst(var)/snd(var)), 2 = bare occurs, -1 = depth */
static int ho_occurs_pair_mode_c(const tr_state *s, tr_term var_term, tr_term term, uint32_t depth) {
  if (depth > 256u) return -1;
  const tr_ctx *c = s->ctx;
  tr_term t = deref(s, term);
  if (t == var_term) return 2;
  const tr_node *n = ND(c, t);
  if (n->kind == TR_LAM) return ho_occurs_pair_mode_c(s, var_term, ARG(c, t, 0), depth + 1);
  if (n->kind != TR_APP) return 0;
  if (n->nargs == 1 && ((uint32_t)n->val == c->fst_sym || (uint32_t)n->val == c->snd_sym)) {
    tr_term arg = deref(s, ARG(c, t, 0));
    if (arg == var_term) return 1;
    return ho_occurs_pair_mode_c(s, var_term, arg, depth + 1);
  }
  int best = 0;
  for (uint32_t i = 0; i < n->nargs; i++) {
    int r = ho_occurs_pair_mode_c(s, var_term, ARG(c, t, i), depth + 1);
    if (r < 0 || r == 2) return r;
    if (r > best) best = r;
  }
  return best;
}

static int ho_same_rec_c(tr_state *s, tr_term a, tr_term b, uint32_t depth) {
  if (depth > 256u) return TC_X86_NEEDS_HOST;
  if (!fuel_tick(s)) return TC_X86_BUDGET;
  tr_ctx *c = s->ctx;
  tr_term x = deref(s, a), y = deref(s, b);
  if (x == y) return TC_X86_TRUE;
  const tr_node *nx = ND(c, x), *ny = ND(c, y);
  if (nx->kind == TR_LAM && ny->kind == TR_LAM)
    return ho_same_rec_c(s, ARG(c, x, 0), ARG(c, y, 0), depth + 1);
  if (nx->kind == TR_LAM) {
    if (!s->eta_enabled) return TC_X86_FALSE;
    tr_term y_sh = tr_shift_bvar(c, y, 1, 0);
    tr_term bv0 = tr_bvar(c, 0);
    tr_term y_exp = tr_beta_reduce(c, y_sh, &bv0, 1);
    return ho_same_rec_c(s, ARG(c, x, 0), y_exp, depth + 1);
  }
  if (ny->kind == TR_LAM) {
    if (!s->eta_enabled) return TC_X86_FALSE;
    return ho_same_rec_c(s, y, x, depth);
  }
  if (s->pair_eta_enabled && c->pair_sym != TR_NIL && c->fst_sym != TR_NIL && c->snd_sym != TR_NIL) {
    bool px = ho_is_pair_term(c, x), py = ho_is_pair_term(c, y);
    if (px && !py) {
      tr_term fy = tr_app(c, c->fst_sym, &y);
      int r = ho_same_rec_c(s, ARG(c, x, 0), fy, depth + 1);
      if (r != TC_X86_TRUE) return r;
      tr_term sy = tr_app(c, c->snd_sym, &y);
      return ho_same_rec_c(s, ARG(c, x, 1), sy, depth + 1);
    }
    if (!px && py) return ho_same_rec_c(s, y, x, depth);
  }
  if (nx->kind == TR_APP && ny->kind == TR_APP && nx->val == ny->val && nx->nargs == ny->nargs) {
    uint32_t k = nx->nargs;
    for (uint32_t i = 0; i < k; i++) {
      int r = ho_same_rec_c(s, ARG(c, x, i), ARG(c, y, i), depth + 1);
      if (r != TC_X86_TRUE) return r;
    }
    return TC_X86_TRUE;
  }
  return TC_X86_FALSE;
}

typedef struct {
  uint32_t depth;
  uint32_t arity;
  tr_term fn_var;
  uint32_t fn_level;
  const uint32_t *ys;
} ho_pctx;

static int64_t ho_prune_rename_rec_c(tr_state *s, const ho_pctx *pc, uint32_t extra,
                                     tr_term term, uint32_t rdepth, dag_memo *memo) {
  tr_ctx *c = s->ctx;
  tr_term t = deref(s, term);
  if (t == pc->fn_var) return 0; /* occurs check */
  const tr_node *n = ND(c, t);
  /* Each bound-variable-headed application is already in head normal form.
   * With fixed indices, no free variables and no level checks, pruning is identity. */
  uint8_t active_apply = s->pair_eta_enabled || s->normalize ? TR_FLAG_HAS_APPLY : TR_FLAG_NONNEUTRAL_APPLY;
  if (!s->has_any_levels && !s->firing_levels &&
      !(n->flags & (TR_FLAG_OPEN | active_apply)) &&
      ((pc->depth == 0 && pc->arity == 0) ||
       (n->loose_bvar < 65535u && n->loose_bvar <= extra)))
    return (int64_t)t;
  if (rdepth > 256u) return TC_X86_NEEDS_HOST;
  bool can_memo = memo != NULL && !(n->flags & TR_FLAG_OPEN);
  uint64_t mkey = ((uint64_t)t << 32) | extra;
  if (can_memo) {
    tr_term cached = TR_NONE;
    if (dag_memo_get(memo, mkey, &cached)) return (int64_t)cached;
  }
  if (n->kind == TR_NAME) {
    if (ho_name_level_c(s, (uint32_t)n->val) > pc->fn_level) return 0; /* eigenvariable escape */
    return (int64_t)t;
  }
  if (n->kind == TR_BVAR) {
    uint64_t k = n->val;
    if (k < extra) return (int64_t)t;
    uint64_t i = k - extra;
    if (i < pc->depth) {
      for (uint32_t pos = 0; pos < pc->arity; pos++)
        if (pc->ys[pos] == i) return (int64_t)intern(c, TR_BVAR, (uint64_t)extra + (pc->arity - 1 - pos), 0, NULL);
      return 0; /* bound variable escape */
    }
    return (int64_t)intern(c, TR_BVAR, k - pc->depth + pc->arity, 0, NULL);
  }
  if (is_var(n)) {
    if (ho_var_level_c(s, t) <= pc->fn_level) return (int64_t)t;
    tr_term z = ho_fresh_local_c(s, pc->fn_level);
    if (z == TR_NONE) return TC_X86_NEEDS_HOST;
    bind_node(s, t, z);
    return (int64_t)z;
  }
  if (n->kind == TR_LAM) {
    int64_t b = ho_prune_rename_rec_c(s, pc, extra + 1, ARG(c, t, 0), rdepth + 1, memo);
    if (b <= 0) return b;
    tr_term res = tr_lam(c, (tr_term)b);
    if (can_memo) dag_memo_put(memo, mkey, res);
    return (int64_t)res;
  }
  if (n->kind == TR_APP) {
    uint32_t nargs = n->nargs;
    uint32_t sym = (uint32_t)n->val;
    if (nargs == 0) return (int64_t)t;
    /* Check Miller pruning opportunity: (@apply g u_0 .. u_{b-1}) */
    if (nargs >= 2 && nargs - 1 <= TC_X86_HO_MAX_ARITY && is_apply_symbol(c, sym)) {
      uint32_t b = nargs - 1;
      tr_term g = deref(s, ARG(c, t, 0));
      if (g == pc->fn_var) return 0; /* occurs */
      if (is_var(ND(c, g))) {
        uint64_t u_buf[TC_X86_HO_MAX_ARITY];
        bool ok_sp = true;
        for (uint32_t j = 0; j < b; j++) {
          tr_term aj = deref(s, ARG(c, t, 1 + j));
          const tr_node *na = ND(c, aj);
          if (na->kind != TR_BVAR || na->val >= (uint64_t)extra + pc->depth) {
            ok_sp = false;
            break;
          }
          uint64_t uj = na->val;
          for (uint32_t q = 0; q < j; q++)
            if (u_buf[q] == uj) {
              ok_sp = false;
              break;
            }
          if (!ok_sp) break;
          u_buf[j] = uj;
        }
        if (ok_sp) {
          uint32_t kept_g[TC_X86_HO_MAX_ARITY];
          uint32_t nkept = 0;
          bool any_dropped = false;
          for (uint32_t j = 0; j < b; j++) {
            uint64_t uj = u_buf[j];
            bool keep = (uj < extra);
            if (!keep) {
              uint64_t idx = uj - extra;
              for (uint32_t pos = 0; pos < pc->arity; pos++)
                if (pc->ys[pos] == idx) {
                  keep = true;
                  break;
                }
            }
            if (keep) kept_g[nkept++] = b - 1 - j;
            else any_dropped = true;
          }
          uint32_t lvl_g = ho_var_level_c(s, g);
          if (any_dropped || lvl_g > pc->fn_level) {
            uint32_t min_lvl = lvl_g < pc->fn_level ? lvl_g : pc->fn_level;
            tr_term H = ho_fresh_local_c(s, min_lvl);
            if (H == TR_NONE) return TC_X86_NEEDS_HOST;
            tr_term g_sol = ho_build_proj_c(c, H, b, kept_g, nkept);
            bind_node(s, g, g_sol);
            uint32_t mapped[TC_X86_HO_MAX_ARITY];
            uint32_t nk = 0;
            for (uint32_t j = 0; j < b; j++) {
              uint64_t uj = u_buf[j];
              if (uj < extra) mapped[nk++] = uj;
              else {
                uint64_t idx = uj - extra;
                for (uint32_t pos = 0; pos < pc->arity; pos++)
                  if (pc->ys[pos] == idx) {
                    mapped[nk++] = extra + (pc->arity - 1 - pos);
                    break;
                  }
              }
            }
            return (int64_t)ho_build_proj_c(c, H, 0, mapped, nk);
          }
        }
      }
    }
    tr_term small[8];
    tr_term *buf = nargs <= 8 ? small : xrealloc(NULL, (size_t)nargs * sizeof *buf);
    for (uint32_t i = 0; i < nargs; i++) {
      int64_t r = ho_prune_rename_rec_c(s, pc, extra, ARG(c, t, i), rdepth + 1, memo);
      if (r <= 0) {
        if (buf != small) free(buf);
        return r;
      }
      buf[i] = (tr_term)r;
    }
    tr_term out;
    if (is_apply_symbol(c, sym) && nargs == 1 && !is_var(ND(c, buf[0]))) {
      out = buf[0];
    } else if (is_apply_symbol(c, sym) && nargs >= 2 &&
        (ND(c, buf[0])->kind == TR_LAM ||
         (ND(c, buf[0])->kind == TR_APP && is_apply_symbol(c, (uint32_t)ND(c, buf[0])->val)))) {
      out = tr_beta_reduce(c, buf[0], buf + 1, nargs - 1);
    } else {
      out = tr_app(c, sym, buf);
    }
    if (buf != small) free(buf);
    if (can_memo) dag_memo_put(memo, mkey, out);
    return (int64_t)out;
  }
  return (int64_t)t;
}

static int64_t ho_prune_rename_c(tr_state *s, const ho_pctx *pc, uint32_t extra,
                                 tr_term term, uint32_t rdepth) {
  dag_memo memo = {NULL, 0, 0};
  int64_t r = ho_prune_rename_rec_c(s, pc, extra, term, rdepth, &memo);
  free(memo.tab);
  return r;
}

static int ho_unify_rec_c(tr_state *s, tr_term a, tr_term b, uint32_t depth, uint32_t rdepth) {
  if (rdepth > 256u) return TC_X86_NEEDS_HOST;
  if (!fuel_tick(s)) return TC_X86_BUDGET;
  tr_ctx *c = s->ctx;
  tr_term x = deref(s, a), y = deref(s, b);
  if (x == y) return TC_X86_TRUE;
  if (s->eta_enabled || s->pair_eta_enabled) {
    int sm = ho_same_rec_c(s, x, y, 0);
    if (sm < 0 || sm == TC_X86_TRUE) return sm;
  }
  uint32_t ys[TC_X86_HO_MAX_ARITY], zs[TC_X86_HO_MAX_ARITY];
  uint32_t ar1 = 0, ar2 = 0;
  bool m1 = false, m2 = false;
  tr_term fn1 = ho_as_miller_flex_c(s, depth, x, ys, &ar1, &m1);
  tr_term fn2 = ho_as_miller_flex_c(s, depth, y, zs, &ar2, &m2);

  if (fn1 != TR_NONE && fn2 != TR_NONE && m1 == m2) {
    if (fn1 == fn2) {
      if (ar1 != ar2) return TC_X86_FALSE;
      uint32_t p1[TC_X86_HO_MAX_ARITY], nk = 0;
      for (uint32_t i = 0; i < ar1; i++)
        if (ys[i] == zs[i]) p1[nk++] = ar1 - 1 - i;
      if (nk == ar1) return TC_X86_TRUE;
      tr_term H = ho_fresh_local_c(s, ho_var_level_c(s, fn1));
      if (H == TR_NONE) return TC_X86_NEEDS_HOST;
      bind_node(s, fn1, ho_build_proj_c(c, H, ar1, p1, nk));
      return TC_X86_TRUE;
    }
    /* Flex-flex distinct head (Wide-Miller) */
    uint32_t p1[TC_X86_HO_MAX_ARITY], p2[TC_X86_HO_MAX_ARITY];
    bool zs_sub_ys = true;
    for (uint32_t j = 0; j < ar2; j++) {
      bool found = false;
      for (uint32_t i = 0; i < ar1; i++)
        if (ys[i] == zs[j]) {
          p1[j] = ar1 - 1 - i;
          found = true;
          break;
        }
      if (!found) {
        zs_sub_ys = false;
        break;
      }
    }
    bool ys_sub_zs = true;
    for (uint32_t i = 0; i < ar1; i++) {
      bool found = false;
      for (uint32_t j = 0; j < ar2; j++)
        if (zs[j] == ys[i]) {
          p2[i] = ar2 - 1 - j;
          found = true;
          break;
        }
      if (!found) {
        ys_sub_zs = false;
        break;
      }
    }
    uint32_t L1 = ho_var_level_c(s, fn1), L2 = ho_var_level_c(s, fn2);
    bool can1 = zs_sub_ys && L2 <= L1;
    bool can2 = ys_sub_zs && L1 <= L2;
    if (can1 && (!can2 || bind_first(ND(c, fn1), ND(c, fn2)))) {
      bind_node(s, fn1, ho_build_proj_c(c, fn2, ar1, p1, ar2));
      return TC_X86_TRUE;
    }
    if (can2) {
      bind_node(s, fn2, ho_build_proj_c(c, fn1, ar2, p2, ar1));
      return TC_X86_TRUE;
    }
    uint32_t min_lvl = L1 < L2 ? L1 : L2;
    tr_term H = ho_fresh_local_c(s, min_lvl);
    if (H == TR_NONE) return TC_X86_NEEDS_HOST;
    uint32_t nw = 0;
    for (uint32_t i = 0; i < ar1; i++) {
      for (uint32_t j = 0; j < ar2; j++) {
        if (ys[i] == zs[j]) {
          p1[nw] = ar1 - 1 - i;
          p2[nw] = ar2 - 1 - j;
          nw++;
          break;
        }
      }
    }
    bind_node(s, fn1, ho_build_proj_c(c, H, ar1, p1, nw));
    bind_node(s, fn2, ho_build_proj_c(c, H, ar2, p2, nw));
    return TC_X86_TRUE;
  }
  if ((fn1 == TR_NONE && fn2 != TR_NONE) || (fn1 != TR_NONE && fn2 != TR_NONE && m1 && !m2))
    return ho_unify_rec_c(s, y, x, depth, rdepth + 1);
  if (fn1 != TR_NONE) {
    /* Left flex vs right rigid (or bare body var vs Miller spine) */
    if (s->pair_eta_enabled && ar1 == 0 && ho_is_pair_term(c, y)) {
      int pm = ho_occurs_pair_mode_c(s, fn1, y, 0);
      if (pm < 0) return TC_X86_NEEDS_HOST;
      if (pm == 2) return TC_X86_FALSE;
      if (pm == 1) {
        uint32_t lvl = ho_var_level_c(s, fn1);
        tr_term z0 = ho_fresh_local_c(s, lvl);
        tr_term z1 = ho_fresh_local_c(s, lvl);
        if (z0 == TR_NONE || z1 == TR_NONE) return TC_X86_NEEDS_HOST;
        tr_term pa[2] = {z0, z1};
        tr_term pz = tr_app(c, c->pair_sym, pa);
        bind_node(s, fn1, pz);
        return ho_unify_rec_c(s, pz, y, depth, rdepth + 1);
      }
    }
    ho_pctx pctx = {m1 ? depth : 0u, ar1, fn1, ho_var_level_c(s, fn1), ys};
    int64_t body = ho_prune_rename_c(s, &pctx, 0, y, rdepth + 1);
    if (body <= 0) return (int)body;
    tr_term sol = ho_wrap_lams_c(c, ar1, (tr_term)body);
    bind_node(s, fn1, sol);
    return TC_X86_TRUE;
  }
  /* Rigid-rigid */
  const tr_node *nx = ND(c, x), *ny = ND(c, y);
  if (nx->kind == TR_LAM && ny->kind == TR_LAM)
    return ho_unify_rec_c(s, ARG(c, x, 0), ARG(c, y, 0), depth + 1, rdepth + 1);
  if (nx->kind == TR_LAM) {
    if (!s->eta_enabled) return TC_X86_FALSE;
    tr_term y_sh = tr_shift_bvar(c, y, 1, 0);
    tr_term bv0 = tr_bvar(c, 0);
    tr_term y_exp = tr_beta_reduce(c, y_sh, &bv0, 1);
    return ho_unify_rec_c(s, ARG(c, x, 0), y_exp, depth + 1, rdepth + 1);
  }
  if (ny->kind == TR_LAM) {
    if (!s->eta_enabled) return TC_X86_FALSE;
    return ho_unify_rec_c(s, y, x, depth, rdepth + 1);
  }
  if (s->pair_eta_enabled && c->pair_sym != TR_NIL && c->fst_sym != TR_NIL && c->snd_sym != TR_NIL) {
    bool px = ho_is_pair_term(c, x), py = ho_is_pair_term(c, y);
    if (px && !py) {
      tr_term fy = tr_app(c, c->fst_sym, &y);
      int r = ho_unify_rec_c(s, ARG(c, x, 0), fy, depth, rdepth + 1);
      if (r != TC_X86_TRUE) return r;
      tr_term sy = tr_app(c, c->snd_sym, &y);
      return ho_unify_rec_c(s, ARG(c, x, 1), sy, depth, rdepth + 1);
    }
    if (!px && py) return ho_unify_rec_c(s, y, x, depth, rdepth + 1);
  }
  if (nx->kind == TR_APP && ny->kind == TR_APP && nx->val == ny->val && nx->nargs == ny->nargs) {
    uint32_t k = nx->nargs;
    for (uint32_t i = 0; i < k; i++) {
      int r = ho_unify_rec_c(s, ARG(c, x, i), ARG(c, y, i), depth, rdepth + 1);
      if (r != TC_X86_TRUE) return r;
    }
    return TC_X86_TRUE;
  }
  return TC_X86_FALSE;
}

static int ho_unify_c(tr_state *s, tr_term a, tr_term b) {
  size_t mark = s->ntrail;
  uint32_t saved_top = s->ho_top;
  int r = ho_unify_rec_c(s, a, b, 0, 0);
  if (r != TC_X86_TRUE) {
    undo(s, mark);
    s->ho_top = saved_top;
  }
  return r;
}

static int ho_separated_c(tr_state *s) {
  for (size_t i = 0; i < s->nds; i++) {
    if (!s->ds[i].live) continue;
    int r = ho_same_rec_c(s, s->ds[i].left, s->ds[i].right, 0);
    if (r < 0) return r;
    if (r == TC_X86_TRUE) return TC_X86_FALSE;
  }
  for (size_t i = 0; i < s->ntold; i++) {
    int r = ho_same_rec_c(s, s->told[i].left, s->told[i].right, 0);
    if (r < 0) return r;
    if (r == TC_X86_TRUE) return TC_X86_FALSE;
  }
  return TC_X86_TRUE;
}

static int ho_possible_c(tr_state *s, tr_term a, tr_term b) {
  size_t mark = s->ntrail;
  uint32_t saved_top = s->ho_top;
  int r = ho_unify_c(s, a, b);
  if (r == TC_X86_TRUE) r = ho_separated_c(s);
  undo(s, mark);
  s->ho_top = saved_top;
  return r;
}

static bool ho_needed_for_pair(const tr_state *s, tr_term a, tr_term b) {
  if (s->eta_enabled || s->pair_eta_enabled || s->has_any_levels || s->firing_levels || s->has_ho_terms) return true;
  return ((ND(s->ctx, a)->flags | ND(s->ctx, b)->flags) & TR_FLAG_HAS_APPLY) != 0;
}

/* Huet (1976) DAG unification with reversible variable path compression and
 * a single end-of-unification 3-color DFS acyclicity check (no per-binding occurs check).
 * Transactionally rolls back to entry_mark on failure, cycle, or budget exhaustion. */
static bool unify_c(tr_state *s, tr_term a, tr_term b) {
  tr_ctx *c = s->ctx;
  if (ho_needed_for_pair(s, a, b)) return ho_unify_c(s, a, b) == TC_X86_TRUE;
  size_t entry_mark = s->ntrail;
  stack p = borrow(c, 1);
  push2(&p, a, b);
  pairs_begin(c);
  bool ok = true;
  while (ok && p.n) {
    if (!fuel_tick(s)) {
      ok = false;
      break;
    }
    tr_term raw_y = p.v[--p.n], raw_x = p.v[--p.n];
    tr_term x = deref_compress_c(s, raw_x);
    tr_term y = deref_compress_c(s, raw_y);
    if (x == y) continue;
    const tr_node *nx = ND(c, x), *ny = ND(c, y);
    if ((nx->flags | ny->flags) & TR_FLAG_HAS_APPLY) {
      give_back(c, 1, p);
      undo(s, entry_mark);
      return ho_unify_c(s, a, b) == TC_X86_TRUE;
    }
    if (!((nx->flags | ny->flags) & TR_FLAG_OPEN)) ok = false;
    else if (is_var(nx) && is_var(ny)) {
      if (bind_first(nx, ny)) bind_node(s, x, y);
      else bind_node(s, y, x);
    } else if (is_var(nx)) {
      bind_node(s, x, y);
    } else if (is_var(ny)) {
      bind_node(s, y, x);
    } else if ((nx->kind == TR_APP || nx->kind == TR_LAM) && nx->kind == ny->kind &&
               nx->val == ny->val && nx->nargs == ny->nargs) {
      if (pairs_add(c, x, y))
        for (uint32_t i = 0; i < nx->nargs; i++) push2(&p, ARG(c, x, i), ARG(c, y, i));
    } else
      ok = false;
  }
  give_back(c, 1, p);
  if (ok && !acyclic_c(s, entry_mark)) ok = false;
  if (!ok) undo(s, entry_mark);
  return ok;
}

static bool same_c(tr_state *s, tr_term a, tr_term b) {
  if (ho_needed_for_pair(s, a, b)) return ho_same_rec_c(s, a, b, 0) == TC_X86_TRUE;
  tr_ctx *c = s->ctx;
  stack p = borrow(c, 1);
  push2(&p, a, b);
  pairs_begin(c);
  bool ok = true;
  while (ok && p.n) {
    if (!fuel_tick(s)) {
      ok = false;
      break;
    }
    tr_term y = deref(s, p.v[--p.n]), x = deref(s, p.v[--p.n]);
    if (x == y) continue;
    const tr_node *nx = ND(c, x), *ny = ND(c, y);
    ok = (nx->kind == TR_APP || nx->kind == TR_LAM) && nx->kind == ny->kind &&
         nx->val == ny->val && nx->nargs == ny->nargs && ((nx->flags | ny->flags) & TR_FLAG_OPEN);
    if (ok && pairs_add(c, x, y))
      for (uint32_t i = 0; i < nx->nargs; i++) push2(&p, ARG(c, x, i), ARG(c, y, i));
  }
  give_back(c, 1, p);
  return ok;
}

/* Chaff / SICStus dif/2 1-or-2-watch residual finder:
 *   0  => identical under current substitution (disequation violated)
 *   1  => structurally separated (distinct non-variable constructors; 0 watches needed)
 *   2  => open residual: *v1_out (and optionally *v2_out) are still-free watched variable keys
 *  -1  => @apply, eta/pair_eta, or custom equational theory present (watch all free vars) */
static int diseq_residual_c(tr_state *s, tr_term a, tr_term b, uint32_t *v1_out, uint32_t *v2_out) {
  *v1_out = TR_NIL;
  *v2_out = TR_NIL;
  if (s->normalize || s->eta_enabled || s->pair_eta_enabled) return -1;
  tr_ctx *c = s->ctx;
  stack p = borrow(c, 1);
  push2(&p, a, b);
  pairs_begin(c);
  bool has_apply = false;
  bool conflict = false;
  while (p.n) {
    tr_term y = deref(s, p.v[--p.n]), x = deref(s, p.v[--p.n]);
    if (x == y) continue;
    const tr_node *nx = ND(c, x), *ny = ND(c, y);
    if ((nx->flags | ny->flags) & TR_FLAG_HAS_APPLY) {
      has_apply = true;
      continue;
    }
    if (!((nx->flags | ny->flags) & TR_FLAG_OPEN)) {
      conflict = true;
      break;
    }
    if (is_var(nx) || is_var(ny)) {
      if (*v1_out == TR_NIL) {
        uint32_t kx = is_var(nx) ? (nx->kind == TR_LOCAL ? ((uint32_t)nx->val | TR_LOCAL_BIT) : (uint32_t)nx->val) : TR_NIL;
        uint32_t ky = is_var(ny) ? (ny->kind == TR_LOCAL ? ((uint32_t)ny->val | TR_LOCAL_BIT) : (uint32_t)ny->val) : TR_NIL;
        if (kx != TR_NIL && ky != TR_NIL) {
          *v1_out = kx;
          *v2_out = ky;
        } else {
          *v1_out = (kx != TR_NIL) ? kx : ky;
          *v2_out = TR_NIL;
        }
      }
      continue;
    }
    if ((nx->kind == TR_APP || nx->kind == TR_LAM) && nx->kind == ny->kind &&
        nx->val == ny->val && nx->nargs == ny->nargs) {
      if (pairs_add(c, x, y))
        for (uint32_t i = 0; i < nx->nargs; i++) push2(&p, ARG(c, x, i), ARG(c, y, i));
    } else {
      conflict = true;
      break;
    }
  }
  give_back(c, 1, p);
  if (conflict) return 1;
  if (has_apply) return -1;
  return *v1_out != TR_NIL ? 2 : 0;
}

static void watch_push_temp(tr_state *s, uint32_t key, uint32_t d) {
  uint32_t *head_ptr = (key & TR_LOCAL_BIT) ? &s->watched_env[key & ~TR_LOCAL_BIT] : &s->watched[key];
  if (*head_ptr != TR_NIL && s->ws[*head_ptr].diseq == d) return;
  GROW(s->wtrail, s->nwtrail, s->capwtrail);
  s->wtrail[s->nwtrail++] = (tr_wtrail){key, *head_ptr};
  GROW(s->ws, s->nws, s->capws);
  s->ws[s->nws] = (tr_watch){d, *head_ptr};
  *head_ptr = (uint32_t)s->nws++;
}

static void watch_all_open_temp(tr_state *s, uint32_t d, tr_term a, tr_term b) {
  tr_ctx *c = s->ctx;
  next_gen(c, &c->seengen, c->seen);
  stack p = borrow(c, 0);
  push2(&p, a, b);
  while (p.n) {
    tr_term u = deref(s, p.v[--p.n]);
    const tr_node *n = ND(c, u);
    if (!(n->flags & TR_FLAG_OPEN) || c->seen[u] == c->seengen) continue;
    c->seen[u] = c->seengen;
    if (n->kind == TR_VAR) watch_push_temp(s, (uint32_t)n->val, d);
    else if (n->kind == TR_LOCAL) watch_push_temp(s, (uint32_t)n->val | TR_LOCAL_BIT, d);
    for (uint32_t i = 0; i < n->nargs; i++) push(&p, ARG(c, u, i));
  }
  give_back(c, 0, p);
}

static void unwind_temp_watches(tr_state *s, size_t base_nwtrail, size_t base_nds,
                                size_t base_live_ds, size_t base_nws) {
  while (s->nwtrail > base_nwtrail) {
    tr_wtrail wt = s->wtrail[--s->nwtrail];
    if (wt.key & TR_LOCAL_BIT) s->watched_env[wt.key & ~TR_LOCAL_BIT] = wt.old_head;
    else s->watched[wt.key] = wt.old_head;
  }
  s->nws = base_nws;
  s->nds = base_nds;
  s->live_ds = base_live_ds;
  s->sep_mark = 0;
}

static bool activate_apart_watches(tr_state *s, const tr_eq *apart, size_t napart) {
  for (size_t i = 0; i < napart; i++) {
    if (s->normalize) {
      if (same_c(s, apart[i].left, apart[i].right)) return false;
      continue;
    }
    uint32_t v1 = TR_NIL, v2 = TR_NIL;
    int rc = diseq_residual_c(s, apart[i].left, apart[i].right, &v1, &v2);
    if (rc == 0) return false;
    if (rc == 1) continue;
    GROW(s->ds, s->nds, s->capds);
    uint32_t d = (uint32_t)s->nds++;
    s->ds[d] = (tr_diseq){apart[i].left, apart[i].right, 1u, 0};
    s->live_ds++;
    if (rc == 2) {
      if (v1 != TR_NIL) watch_push_temp(s, v1, d);
      if (v2 != TR_NIL) watch_push_temp(s, v2, d);
    } else {
      watch_all_open_temp(s, d, apart[i].left, apart[i].right);
    }
  }
  return true;
}

static void rewatch_since(tr_state *s) {
  size_t from = s->sep_mark;
  for (size_t i = from; i < s->ntrail; i++) {
    if (s->trail[i].old_val != TR_NONE) continue;
    uint32_t slot = s->trail[i].slot;
    uint32_t w = (slot & TR_LOCAL_BIT) ? s->watched_env[slot & ~TR_LOCAL_BIT] : s->watched[slot];
    for (; w != TR_NIL; w = s->ws[w].next) {
      uint32_t d = s->ws[w].diseq;
      if (!s->ds[d].live) continue;
      uint32_t v1 = TR_NIL, v2 = TR_NIL;
      int rc = diseq_residual_c(s, s->ds[d].left, s->ds[d].right, &v1, &v2);
      if (rc == 2) {
        if (v1 != TR_NIL) watch_push_temp(s, v1, d);
        if (v2 != TR_NIL) watch_push_temp(s, v2, d);
      } else if (rc == -1) {
        watch_all_open_temp(s, d, s->ds[d].left, s->ds[d].right);
      }
    }
  }
  s->sep_mark = (uint32_t)s->ntrail;
}

/* Incremental trail-mark separation check:
 *   0 => disequation violated (or budget hit)
 *   1 => all clear, 0 open watched disequations woken (sep_mark advanced to ntrail)
 *   2 => all clear, >=1 open watched disequation woken (sep_mark left for rewatch_since) */
static int separated_check_c(tr_state *s) {
  if (s->eta_enabled || s->pair_eta_enabled || s->has_ho_terms || s->has_any_levels) {
    int r = ho_separated_c(s);
    if (r == TC_X86_BUDGET) s->budget_hit = true;
    return r == TC_X86_TRUE ? TC_X86_TRUE : TC_X86_FALSE;
  }
  if (s->normalize) {
    for (size_t i = 0; i < s->ntold; i++) {
      bool eq = same_c(s, s->told[i].left, s->told[i].right);
      if (s->budget_hit || eq) return TC_X86_FALSE;
    }
  }
  tr_ctx *c = s->ctx;
  bool woke_any = false;
  for (size_t i = s->sep_mark; i < s->ntrail; i++) {
    if (s->trail[i].old_val != TR_NONE) continue;
    uint32_t slot = s->trail[i].slot;
    uint32_t w = (slot & TR_LOCAL_BIT) ? s->watched_env[slot & ~TR_LOCAL_BIT] : s->watched[slot];
    for (; w != TR_NIL; w = s->ws[w].next) {
      const tr_diseq *d = &s->ds[s->ws[w].diseq];
      if (d->live) {
        if (!s->normalize && !s->has_fuel) {
          tr_term dl = deref(s, d->left), dr = deref(s, d->right);
          if (dl == dr) return TC_X86_FALSE;
          if (!((ND(c, dl)->flags | ND(c, dr)->flags) & TR_FLAG_OPEN)) continue;
        }
        bool eq = same_c(s, d->left, d->right);
        if (s->budget_hit || eq) return TC_X86_FALSE;
        woke_any = true;
      }
    }
  }
  if (!woke_any) {
    s->sep_mark = (uint32_t)s->ntrail;
    return TC_X86_TRUE;
  }
  return TC_X86_TRUE_REWATCH;
}

/* ---- Dispatchers: C11, idiomatic x86-64, or lockstep CHECKED mode ---- */

#if TCALC_HAVE_X86
static int64_t call_x86_same(tr_state *s, tr_term a, tr_term b) {
  for (;;) {
    tr_x86_vm vm;
    vm_fill(s, &vm);
    int64_t r = tcalc_x86_same(&vm, a, b);
    vm_sync(s, &vm);
    if (vm_handle_grow(s, r)) continue;
    if (r == TC_X86_BUDGET) s->budget_hit = true;
    return r;
  }
}

static int64_t call_x86_ho_same(tr_state *s, tr_term a, tr_term b) {
  if (!tcalc_x86_ho_same) return TC_X86_NEEDS_HOST;
  uint64_t saved_fuel = s->fuel;
  for (;;) {
    tr_x86_ho_vm ho;
    ho_vm_fill(s, &ho, s->has_any_levels, NULL, 0);
    int64_t r = tcalc_x86_ho_same(&ho, a, b);
    ho_vm_sync(s, &ho);
    if (ho_handle_grow(s, r)) {
      s->fuel = saved_fuel;
      continue;
    }
    if (r == TC_X86_BUDGET) s->budget_hit = true;
    return r;
  }
}

static int64_t call_x86_unify(tr_state *s, tr_term a, tr_term b) {
  for (;;) {
    tr_x86_vm vm;
    vm_fill(s, &vm);
    int64_t r = tcalc_x86_unify(&vm, a, b);
    vm_sync(s, &vm);
    if (vm_handle_grow(s, r)) continue;
    if (r == TC_X86_BUDGET) s->budget_hit = true;
    return r;
  }
}

static int64_t call_x86_ho_unify(tr_state *s, tr_term a, tr_term b) {
  if (!tcalc_x86_ho_unify) return TC_X86_NEEDS_HOST;
  uint64_t saved_fuel = s->fuel;
  for (;;) {
    tr_x86_ho_vm ho;
    ho_vm_fill(s, &ho, s->has_any_levels, NULL, 0);
    int64_t r = tcalc_x86_ho_unify(&ho, a, b);
    ho_vm_sync(s, &ho);
    if (ho_handle_grow(s, r)) {
      s->fuel = saved_fuel;
      continue;
    }
    if (r == TC_X86_BUDGET) s->budget_hit = true;
    return r;
  }
}

static int64_t call_x86_separated(tr_state *s) {
  for (;;) {
    tr_x86_vm vm;
    vm_fill(s, &vm);
    int64_t r = tcalc_x86_separated(&vm);
    vm_sync(s, &vm);
    if (vm_handle_grow(s, r)) continue;
    if (r == TC_X86_BUDGET) s->budget_hit = true;
    return r;
  }
}
#endif

static bool same(tr_state *s, tr_term a, tr_term b) {
#if !TCALC_HAVE_X86
  return same_c(s, a, b);
#else
  if (s->normalize || s->backend == TR_BACKEND_C) return same_c(s, a, b);
  bool use_ho = ho_needed_for_pair(s, a, b);
  if (s->backend == TR_BACKEND_X86 || s->backend == TR_BACKEND_VERICORE) {
    int64_t r = use_ho ? call_x86_ho_same(s, a, b) : call_x86_same(s, a, b);
    if (r == TC_X86_NEEDS_HOST && s->backend == TR_BACKEND_X86) return same_c(s, a, b);
    return r == TC_X86_TRUE;
  }
  /* TR_BACKEND_CHECKED: run both C11 and x86-64 and assert exact equality! */
  uint64_t saved_fuel = s->fuel;
  bool saved_hit = s->budget_hit;
  bool c_res = same_c(s, a, b);
  bool c_hit = s->budget_hit;
  s->fuel = saved_fuel;
  s->budget_hit = saved_hit;
  int64_t x_res = use_ho ? call_x86_ho_same(s, a, b) : call_x86_same(s, a, b);
  if (x_res == TC_X86_NEEDS_HOST) return c_res;
  bool x_hit = s->budget_hit;
  if (c_hit != x_hit || (!c_hit && (c_res != (x_res == TC_X86_TRUE)))) {
    fprintf(stderr, "tcalc_ref CHECKED MISMATCH in same(%u,%u): C=(%d,hit=%d) x86=(%lld,hit=%d)\n",
            a, b, c_res, c_hit, (long long)x_res, x_hit);
    abort();
  }
  return c_res;
#endif
}

static bool unify(tr_state *s, tr_term a, tr_term b) {
#if !TCALC_HAVE_X86
  return unify_c(s, a, b);
#else
  if (s->normalize || s->backend == TR_BACKEND_C) return unify_c(s, a, b);
  bool use_ho = ho_needed_for_pair(s, a, b);
  if (s->backend == TR_BACKEND_X86) {
    int64_t r = use_ho ? call_x86_ho_unify(s, a, b) : call_x86_unify(s, a, b);
    if (r == TC_X86_NEEDS_HOST) return unify_c(s, a, b);
    return r == TC_X86_TRUE;
  }
  /* TR_BACKEND_CHECKED: compare C11 vs x86-64 in lockstep (verdict + trail + bindings)! */
  size_t mark = s->ntrail;
  uint32_t saved_ho_top = s->ho_top;
  uint64_t saved_fuel = s->fuel;
  bool saved_hit = s->budget_hit;
  int64_t x_res = use_ho ? call_x86_ho_unify(s, a, b) : call_x86_unify(s, a, b);
  if (x_res == TC_X86_NEEDS_HOST) {
    s->fuel = saved_fuel;
    s->budget_hit = saved_hit;
    s->ho_top = saved_ho_top;
    return unify_c(s, a, b);
  }
  bool x_hit = s->budget_hit;
  size_t x_ntrail = s->ntrail;
  size_t added = x_ntrail - mark;
  tr_trail_entry *x_entries = added ? DUP(s->trail + mark, added) : NULL;
  tr_term *x_vals = added ? xrealloc(NULL, added * sizeof *x_vals) : NULL;
  for (size_t i = 0; i < added; i++) {
    uint32_t e = x_entries[i].slot;
    x_vals[i] = (e & TR_LOCAL_BIT) ? s->env[e & ~TR_LOCAL_BIT] : s->bind[e];
  }
  undo(s, mark);
  s->ho_top = saved_ho_top;
  s->fuel = saved_fuel;
  s->budget_hit = saved_hit;
  bool c_res = unify_c(s, a, b);
  bool c_hit = s->budget_hit;
  bool match = (c_hit == x_hit);
  if (match && !c_hit) {
    match = (c_res == (x_res == TC_X86_TRUE));
    if (match && c_res) {
      match = (s->ntrail == x_ntrail);
      for (size_t i = 0; match && i < added; i++) {
        tr_trail_entry ce = s->trail[mark + i];
        tr_term cv = (ce.slot & TR_LOCAL_BIT) ? s->env[ce.slot & ~TR_LOCAL_BIT] : s->bind[ce.slot];
        if (ce.slot != x_entries[i].slot || ce.old_val != x_entries[i].old_val || cv != x_vals[i])
          match = false;
      }
    }
  }
  if (!match) {
    fprintf(stderr, "tcalc_ref CHECKED MISMATCH in unify(%u,%u): C=(%d,hit=%d,trail=%zu) x86=(%lld,hit=%d,trail=%zu)\n",
            a, b, c_res, c_hit, s->ntrail, (long long)x_res, x_hit, x_ntrail);
    abort();
  }
  free(x_entries);
  free(x_vals);
  return c_res;
#endif
}

static int separated_raw(tr_state *s) {
#if !TCALC_HAVE_X86
  return separated_check_c(s);
#else
  if (s->normalize || s->backend == TR_BACKEND_C ||
      s->eta_enabled || s->pair_eta_enabled || s->has_ho_terms || s->has_any_levels)
    return separated_check_c(s);
  if (s->backend == TR_BACKEND_X86) {
    int64_t r = call_x86_separated(s);
    return r > 0 ? (int)r : TC_X86_FALSE;
  }
  uint64_t saved_fuel = s->fuel;
  bool saved_hit = s->budget_hit;
  uint32_t saved_sep = s->sep_mark;
  int c_res = separated_check_c(s);
  bool c_hit = s->budget_hit;
  uint32_t c_sep = s->sep_mark;
  s->fuel = saved_fuel;
  s->budget_hit = saved_hit;
  s->sep_mark = saved_sep;
  int64_t x_res = call_x86_separated(s);
  bool x_hit = s->budget_hit;
  uint32_t x_sep = s->sep_mark;
  if (c_hit != x_hit || (!c_hit && (c_res != (int)x_res || c_sep != x_sep))) {
    fprintf(stderr, "tcalc_ref CHECKED MISMATCH in separated(): C=(%d,hit=%d,sep=%u) x86=(%lld,hit=%d,sep=%u)\n",
            c_res, c_hit, c_sep, (long long)x_res, x_hit, x_sep);
    abort();
  }
  return c_res;
#endif
}

static bool separated_advance(tr_state *s) {
  int rc = separated_raw(s);
  if (rc <= 0 || s->budget_hit) return false;
  if (rc == TC_X86_TRUE_REWATCH) rewatch_since(s);
  return true;
}

static bool possible(tr_state *s, tr_term a, tr_term b) {
  size_t mark = s->ntrail;
  bool ok = unify(s, a, b) && !s->budget_hit && separated_raw(s) > 0 && !s->budget_hit;
  undo(s, mark);
  return ok;
}

/* ============================================================================================
 * Term rebuilding (RESOLVE, OPEN_FRESH, SCHEMA).
 * ========================================================================================== */

typedef enum { RESOLVE, OPEN_FRESH, SCHEMA } rebuild_mode;
typedef struct {
  rebuild_mode mode;
  bool env;
  uint32_t *promote;
  uint32_t *nvars;
  uint32_t base, n;
} rebuild;

static bool unchanged(const tr_state *s, const rebuild *rb, const tr_node *n) {
  switch (rb->mode) {
  case RESOLVE:
    if (s->normalize || s->pair_eta_enabled) return false;
    if (n->flags & TR_FLAG_HAS_APPLY) return false;
    return !(n->flags & (rb->env ? TR_FLAG_OPEN : TR_FLAG_HAS_VAR));
  case OPEN_FRESH: return !(n->flags & TR_FLAG_HAS_FRESH);
  default: return !(n->flags & TR_FLAG_HAS_LOCAL);
  }
}

static tr_term leaf(tr_state *s, const rebuild *rb, tr_term t, tr_term *via) {
  tr_ctx *c = s->ctx;
  const tr_node *n = ND(c, t);
  uint64_t kind = n->kind, val = n->val;
  *via = TR_NONE;
  if (rb->mode == OPEN_FRESH) return kind == TR_FRESH ? tr_name(c, rb->base + (uint32_t)val) : t;
  if (rb->mode == SCHEMA) return kind == TR_LOCAL && val < rb->n ? tr_local(c, rb->base + (uint32_t)val) : t;
  tr_term b = kind == TR_LOCAL && !rb->env ? TR_NONE : binding(s, n);
  if (b != TR_NONE) {
    *via = b;
    return TR_NONE;
  }
  if (kind != TR_LOCAL || !rb->promote) return t;
  if (rb->promote[val] == TR_NIL) {
    uint32_t nv = (*rb->nvars)++;
    rb->promote[val] = nv;
    ensure_vars(s, *rb->nvars);
    uint32_t lvl = (s->local_level && val < s->capenv) ? s->local_level[val] : 0u;
    s->var_level[nv] = lvl;
    if (lvl > 0) s->has_any_levels = true;
  }
  return tr_var(c, rb->promote[val]);
}

/* Recursively beta/pair-beta normalize a term produced by tr_beta_reduce during RESOLVE. */
static tr_term norm_reduced_c(const tr_state *s, tr_term t, uint32_t depth) {
  if (depth > 256u) return t;
  tr_ctx *c = s->ctx;
  const tr_node *n = ND(c, t);
  if (n->kind == TR_LAM) {
    tr_term b = ARG(c, t, 0);
    tr_term b2 = norm_reduced_c(s, b, depth + 1);
    return b2 == b ? t : tr_lam(c, b2);
  }
  if (n->kind == TR_APP && n->nargs > 0) {
    uint32_t k = n->nargs, sym = (uint32_t)n->val;
    tr_term small[8];
    tr_term *buf = k <= 8 ? small : xrealloc(NULL, (size_t)k * sizeof *buf);
    bool changed = false;
    for (uint32_t i = 0; i < k; i++) {
      tr_term a = ARG(c, t, i);
      buf[i] = norm_reduced_c(s, a, depth + 1);
      changed |= buf[i] != a;
    }
    tr_term out = t;
    if (is_apply_symbol(c, sym) && k >= 2 &&
        (ND(c, buf[0])->kind == TR_LAM ||
         (ND(c, buf[0])->kind == TR_APP && ND(c, buf[0])->nargs > 0 &&
          is_apply_symbol(c, (uint32_t)ND(c, buf[0])->val)))) {
      bool was_lam = ND(c, buf[0])->kind == TR_LAM;
      out = tr_beta_reduce(c, buf[0], buf + 1, k - 1);
      if (was_lam && out != t) out = norm_reduced_c(s, out, depth + 1);
    } else if (s->pair_eta_enabled && k == 1 && c->pair_sym != TR_NIL &&
               (sym == c->fst_sym || sym == c->snd_sym) && ho_is_pair_term(c, buf[0])) {
      out = ARG(c, buf[0], sym == c->snd_sym ? 1u : 0u);
    } else if (changed) {
      out = tr_app(c, sym, buf);
    }
    if (buf != small) free(buf);
    return out;
  }
  return t;
}

static tr_term rebuild_rational_rec(tr_state *s, const rebuild *rb, tr_term t,
                                    uint32_t *act_var, size_t nvar,
                                    uint32_t *act_loc, size_t nloc,
                                    uint32_t depth) {
  tr_ctx *c = s->ctx;
  if (depth > 256u) return t;
  const tr_node *n = ND(c, t);
  if (n->kind == TR_VAR) {
    uint32_t v = (uint32_t)n->val;
    for (size_t i = 0; i < nvar; i++)
      if (act_var[i] == v) return t;
    tr_term b = v < s->capbind ? s->bind[v] : TR_NONE;
    if (b == TR_NONE) return t;
    uint32_t *nv = nvar < 64 ? act_var : xrealloc(NULL, (nvar + 1) * sizeof *nv);
    if (nv != act_var) memcpy(nv, act_var, nvar * sizeof *nv);
    nv[nvar] = v;
    tr_term r = rebuild_rational_rec(s, rb, b, nv, nvar + 1, act_loc, nloc, depth + 1);
    if (nv != act_var) free(nv);
    return r;
  }
  if (n->kind == TR_LOCAL) {
    if (!rb->env) return t;
    uint32_t k = (uint32_t)n->val;
    tr_term b = k < s->capenv ? s->env[k] : TR_NONE;
    if (b == TR_NONE) {
      if (!rb->promote) return t;
      if (rb->promote[k] == TR_NIL) {
        uint32_t nv = (*rb->nvars)++;
        rb->promote[k] = nv;
        ensure_vars(s, *rb->nvars);
        uint32_t lvl = (s->local_level && k < s->capenv) ? s->local_level[k] : 0u;
        s->var_level[nv] = lvl;
        if (lvl > 0) s->has_any_levels = true;
      }
      return tr_var(c, rb->promote[k]);
    }
    for (size_t i = 0; i < nloc; i++) {
      if (act_loc[i] == k) {
        if (!rb->promote) return t;
        if (rb->promote[k] == TR_NIL) {
          uint32_t nv = (*rb->nvars)++;
          rb->promote[k] = nv;
          ensure_vars(s, *rb->nvars);
          uint32_t lvl = (s->local_level && k < s->capenv) ? s->local_level[k] : 0u;
          s->var_level[nv] = lvl;
          if (lvl > 0) s->has_any_levels = true;
        }
        return tr_var(c, rb->promote[k]);
      }
    }
    uint32_t *nl = nloc < 64 ? act_loc : xrealloc(NULL, (nloc + 1) * sizeof *nl);
    if (nl != act_loc) memcpy(nl, act_loc, nloc * sizeof *nl);
    nl[nloc] = k;
    tr_term r = rebuild_rational_rec(s, rb, b, act_var, nvar, nl, nloc + 1, depth + 1);
    if (nl != act_loc) free(nl);
    if (rb->promote && rb->promote[k] != TR_NIL) {
      ensure_vars(s, (uint64_t)rb->promote[k] + 1);
      s->bind[rb->promote[k]] = r;
      return tr_var(c, rb->promote[k]);
    }
    return r;
  }
  if (n->kind == TR_LAM) {
    tr_term b0 = ARG(c, t, 0);
    tr_term b1 = rebuild_rational_rec(s, rb, b0, act_var, nvar, act_loc, nloc, depth + 1);
    return b1 == b0 ? t : tr_lam(c, b1);
  }
  if (n->kind == TR_APP && n->nargs > 0) {
    uint32_t k = n->nargs, sym = (uint32_t)n->val;
    argbuf buf;
    tr_term *args = argbuf_init(&buf, k);
    bool changed = false;
    for (uint32_t i = 0; i < k; i++) {
      tr_term a0 = ARG(c, t, i);
      args[i] = rebuild_rational_rec(s, rb, a0, act_var, nvar, act_loc, nloc, depth + 1);
      changed |= (args[i] != a0);
    }
    tr_term res = changed ? tr_app(c, sym, args) : t;
    argbuf_done(&buf);
    return res;
  }
  return t;
}

static tr_term rebuild_rational_term(tr_state *s, const rebuild *rb, tr_term root, uint32_t init_var) {
  uint32_t av[64], al[64];
  size_t nv = 0;
  if (init_var != TR_NIL) av[nv++] = init_var;
  return rebuild_rational_rec(s, rb, root, av, nv, al, 0, 0);
}

static tr_term rebuild_term(tr_state *s, const rebuild *rb, tr_term root) {
  tr_ctx *c = s->ctx;
  if (s->rational_enabled && rb->mode == RESOLVE)
    return rebuild_rational_term(s, rb, root, TR_NIL);
#if TCALC_HAVE_X86
  int64_t x_fast = -1;
  if (rb->mode == RESOLVE && !s->normalize && !s->eta_enabled && !s->pair_eta_enabled &&
      !s->rational_enabled && !rb->promote && s->backend != TR_BACKEND_C) {
    tr_x86_vm vm;
    vm.nodes = c->nodes;
    vm.bind = s->bind;
    vm.env = s->env;
    vm.capbind = s->capbind;
    vm.capenv = s->capenv;
    x_fast = tcalc_x86_resolve_fast(&vm, root, rb->env ? 1u : 0u);
    if ((s->backend == TR_BACKEND_X86 || s->backend == TR_BACKEND_VERICORE) && x_fast >= 0)
      return (tr_term)x_fast;
  }
#endif
  if (unchanged(s, rb, ND(c, root))) {
#if TCALC_HAVE_X86
    if (s->backend == TR_BACKEND_CHECKED && x_fast >= 0 && (tr_term)x_fast != root) {
      fprintf(stderr, "tcalc_ref CHECKED MISMATCH in resolve_fast(%u): C=%u x86=%lld\n",
              root, root, (long long)x_fast);
      abort();
    }
#endif
    return root;
  }
  next_gen(c, &c->gen, c->stamp);
  stack p = borrow(c, 2);
  push(&p, root);
  while (p.n) {
    tr_term t = p.v[p.n - 1], r = t;
    if (c->stamp[t] == c->gen) {
      p.n--;
      continue;
    }
    uint32_t kind = ND(c, t)->kind, k = ND(c, t)->nargs, sym = (uint32_t)ND(c, t)->val;
    if (unchanged(s, rb, ND(c, t))) {
      /* unchanged */
    } else if (kind != TR_APP && kind != TR_LAM) {
      tr_term via;
      r = leaf(s, rb, t, &via);
      if (r == TR_NONE) {
        if (c->stamp[via] != c->gen && !unchanged(s, rb, ND(c, via))) {
          push(&p, via);
          continue;
        }
        r = c->stamp[via] == c->gen ? c->memo[via] : via;
      }
    } else {
      bool ready = true;
      for (uint32_t i = k; i-- > 0;) {
        tr_term a = ARG(c, t, i);
        if (c->stamp[a] != c->gen && !unchanged(s, rb, ND(c, a))) {
          push(&p, a);
          ready = false;
        }
      }
      if (!ready) continue;
      argbuf b;
      tr_term *args = argbuf_init(&b, k);
      bool changed = false;
      for (uint32_t i = 0; i < k; i++) {
        tr_term a = ARG(c, t, i);
        args[i] = c->stamp[a] == c->gen ? c->memo[a] : a;
        changed |= args[i] != a;
      }
      if (kind == TR_LAM) {
        if (changed) r = tr_lam(c, args[0]);
      } else if (rb->mode == RESOLVE && is_apply_symbol(c, sym) && k == 1 && !is_var(ND(c, args[0]))) {
        r = args[0];
      } else if (rb->mode == RESOLVE && is_apply_symbol(c, sym) && k >= 2 &&
                 (ND(c, args[0])->kind == TR_LAM ||
                  (ND(c, args[0])->kind == TR_APP && ND(c, args[0])->nargs > 0 &&
                   is_apply_symbol(c, (uint32_t)ND(c, args[0])->val)))) {
        bool was_lam = ND(c, args[0])->kind == TR_LAM;
        r = tr_beta_reduce(c, args[0], args + 1, k - 1);
        if (was_lam) r = norm_reduced_c(s, r, 0);
      } else if (rb->mode == RESOLVE && s->pair_eta_enabled && k == 1 && c->pair_sym != TR_NIL &&
                 (sym == c->fst_sym || sym == c->snd_sym) && ho_is_pair_term(c, args[0])) {
        r = ARG(c, args[0], sym == c->snd_sym ? 1u : 0u);
      } else if (changed) {
        r = tr_app(c, sym, args);
      }
      if (rb->mode == RESOLVE && s->normalize) r = s->normalize(c, r, s->theory_env);
      argbuf_done(&b);
    }
    c->stamp[t] = c->gen;
    c->memo[t] = r;
    p.n--;
  }
  give_back(c, 2, p);
  tr_term res = c->memo[root];
#if TCALC_HAVE_X86
  if (s->backend == TR_BACKEND_CHECKED && x_fast >= 0 && (tr_term)x_fast != res) {
    fprintf(stderr, "tcalc_ref CHECKED MISMATCH in resolve_fast(%u): C=%u x86=%lld\n",
            root, res, (long long)x_fast);
    abort();
  }
#endif
  return res;
}

tr_term tr_resolve(const tr_state *s, tr_term t) {
  rebuild rb = {RESOLVE, false, NULL, NULL, 0, 0};
  return rebuild_term((tr_state *)s, &rb, t);
}

static tr_term resolve_in(tr_state *s, tr_term t) {
  rebuild rb = {RESOLVE, true, NULL, NULL, 0, 0};
  return rebuild_term(s, &rb, t);
}

static void watch_push_perm(tr_state *s, uint32_t var, uint32_t d) {
  if (s->watched[var] != TR_NIL && s->ws[s->watched[var]].diseq == d) return;
  GROW(s->ws, s->nws, s->capws);
  s->ws[s->nws] = (tr_watch){d, s->watched[var]};
  s->watched[var] = (uint32_t)s->nws++;
}

static void file_diseq(tr_state *s, uint32_t d) {
  if (s->rational_enabled || s->neq_bubbles > 0) return;
  tr_ctx *c = s->ctx;
  tr_term l = tr_resolve(s, s->ds[d].left), r = tr_resolve(s, s->ds[d].right);
  if (!((ND(c, l)->flags | ND(c, r)->flags) & TR_FLAG_HAS_VAR)) {
    if (s->ds[d].live) s->live_ds--;
    s->ds[d].live = 0;
    return;
  }
  uint32_t v1 = TR_NIL, v2 = TR_NIL;
  int rc = diseq_residual_c(s, l, r, &v1, &v2);
  if (rc == 1) {
    /* Structurally separated: permanently entailed, drop with 0 watches! */
    if (s->ds[d].live) s->live_ds--;
    s->ds[d].live = 0;
    return;
  }
  if (rc == 2) {
    /* Chaff / SICStus dif/2 1-or-2-var residual watching (v1, v2 are unbound TR_VARs). */
    if (v1 != TR_NIL && !(v1 & TR_LOCAL_BIT)) watch_push_perm(s, v1, d);
    if (v2 != TR_NIL && !(v2 & TR_LOCAL_BIT)) watch_push_perm(s, v2, d);
    return;
  }
  /* Conservative fallback for @apply or custom equational theory: watch all free TR_VARs. */
  next_gen(c, &c->seengen, c->seen);
  stack p = borrow(c, 0);
  push2(&p, l, r);
  while (p.n) {
    tr_term t = p.v[--p.n];
    const tr_node *n = ND(c, t);
    if (!(n->flags & TR_FLAG_HAS_VAR) || c->seen[t] == c->seengen) continue;
    c->seen[t] = c->seengen;
    if (n->kind == TR_VAR) watch_push_perm(s, (uint32_t)n->val, d);
    for (uint32_t i = 0; i < n->nargs; i++) push(&p, ARG(c, t, i));
  }
  give_back(c, 0, p);
}

/* ============================================================================================
 * Present occurrences: space-located slots, creation order, and head buckets.
 * ========================================================================================== */

static uint64_t head_key(const tr_state *s, tr_term t) {
  if (s->eta_enabled || s->pair_eta_enabled) return 0;
  const tr_node *n = ND(s->ctx, deref(s, t));
  switch ((tr_kind)n->kind) {
  case TR_APP:
    if (is_apply_symbol(s->ctx, (uint32_t)n->val)) return 0;
    return mix(11, n->val) | 1;
  case TR_CODE: return mix(13, n->val) | 1;
  case TR_NAME: return mix(17, n->val) | 1;
  case TR_STRING: return mix(19, n->val) | 1;
  case TR_BVAR: return mix(23, n->val) | 1;
  case TR_LAM: return mix(29, 0) | 1;
  default: return 0;
  }
}

static uint32_t bucket_of(tr_state *s, uint64_t key, bool create) {
  if (!key) return 0;
  size_t j = u64map_find(&s->heads, key);
  if (j != SIZE_MAX) return s->heads.val[j];
  if (!create) return TR_NIL;
  GROW(s->bk, s->nbk, s->capbk);
  s->bk[s->nbk] = (tr_bucket){TR_NIL, TR_NIL, 0, 0};
  u64map_put(&s->heads, key, (uint32_t)s->nbk);
  return (uint32_t)s->nbk++;
}

static void add_occ_in_space(tr_state *s, tr_occ id, tr_term label, uint32_t schema, uint32_t space) {
  uint32_t i;
  if (s->freeslot != TR_NIL) {
    i = s->freeslot;
    s->freeslot = s->sl[i].next;
  } else {
    GROW(s->sl, s->nsl, s->capsl);
    i = (uint32_t)s->nsl++;
  }
  uint64_t hk = (schema && ND(s->ctx, label)->kind != TR_APP) ? 0 : head_key(s, label);
  uint32_t b = bucket_of(s, hk, true);
  s->sl[i] = (tr_slot){id, label, schema, space, s->last, TR_NIL, s->bk[b].last, TR_NIL, b};
  if (s->last != TR_NIL) s->sl[s->last].next = i;
  else s->first = i;
  s->last = i;
  if (s->bk[b].last != TR_NIL) s->sl[s->bk[b].last].hnext = i;
  else s->bk[b].first = i;
  s->bk[b].last = i;
  s->bk[b].count++;
  s->count++;
  if (schema > 0) s->n_schema_slots++;
  u64map_put(&s->ids, id, i);
  u64map_put(&s->born, id, 1);
}

static void add_occ(tr_state *s, tr_occ id, tr_term label, uint32_t schema) {
  add_occ_in_space(s, id, label, schema, TR_SPACE_DEFAULT);
}

static void remove_occ(tr_state *s, uint32_t i) {
  tr_slot *o = &s->sl[i];
  if (o->schema > 0 && s->n_schema_slots > 0) s->n_schema_slots--;
  tr_bucket *b = &s->bk[o->bucket];
  if (o->prev != TR_NIL) s->sl[o->prev].next = o->next;
  else s->first = o->next;
  if (o->next != TR_NIL) s->sl[o->next].prev = o->prev;
  else s->last = o->prev;
  if (o->hprev != TR_NIL) s->sl[o->hprev].hnext = o->hnext;
  else b->first = o->hnext;
  if (o->hnext != TR_NIL) s->sl[o->hnext].hprev = o->hprev;
  else b->last = o->hprev;
  b->count--;
  s->count--;
  u64map_del(&s->ids, o->id);
  o->next = s->freeslot;
  s->freeslot = i;
}

static tr_term label_at(const tr_state *s, uint32_t i) {
  return s->sl[i].schema ? s->sl[i].label : tr_resolve(s, s->sl[i].label);
}

static tr_index_occurrence index_occurrence_at(const tr_state *s, uint32_t i) {
  const tr_slot *slot = &s->sl[i];
  return (tr_index_occurrence){slot->id, label_at(s, i), slot->space, slot->schema};
}

bool tr_read_index_occurrence(const tr_state *s, tr_occ id, tr_index_occurrence *out) {
  uint32_t i = find_slot(s, id);
  if (i == TR_NIL) return false;
  *out = index_occurrence_at(s, i);
  return true;
}

void tr_visit_index_occurrences(const tr_state *s, void (*visit)(void *, tr_index_occurrence), void *env) {
  for (uint32_t i = s->first; i != TR_NIL; i = s->sl[i].next)
    visit(env, index_occurrence_at(s, i));
}

tr_occ tr_next_present(const tr_state *s, tr_occ after, tr_term *label) {
  uint32_t i = after ? find_slot(s, after) : s->first;
  if (after && i != TR_NIL) i = s->sl[i].next;
  if (i == TR_NIL) return 0;
  if (label) *label = label_at(s, i);
  return s->sl[i].id;
}

static uint32_t next_candidate(const tr_state *s, tr_term pattern, uint32_t cursor) {
  uint64_t key = head_key(s, pattern);
  if (!key) return cursor == TR_NIL ? s->first : s->sl[cursor].next;
  uint32_t b = bucket_of((tr_state *)s, key, false);
  uint32_t i;
  if (cursor == TR_NIL) i = b == TR_NIL ? TR_NIL : s->bk[b].first;
  else i = s->sl[cursor].hnext;
  if (i == TR_NIL && (cursor == TR_NIL || s->sl[cursor].bucket != 0)) i = s->bk[0].first;
  return i;
}

tr_occ tr_next_candidate(const tr_state *s, tr_term pattern, tr_occ after, tr_term *label) {
  uint32_t cur = TR_NIL;
  if (after) {
    cur = find_slot(s, after);
    if (cur == TR_NIL) return 0;
  }
  uint32_t i = next_candidate(s, pattern, cur);
  if (i == TR_NIL) return 0;
  if (label) *label = label_at(s, i);
  return s->sl[i].id;
}

bool tr_present(const tr_state *s, tr_occ id, tr_term *label) {
  uint32_t i = find_slot(s, id);
  if (i == TR_NIL) return false;
  if (label) *label = label_at(s, i);
  return true;
}

/* ============================================================================================
 * Extensions and opening.
 * ========================================================================================== */

typedef struct {
  uint32_t locals;
  uint32_t base_name, fresh;
  uint32_t keep_locals;
} opening;

static tr_term open_term(tr_state *s, const opening *o, tr_term t, bool *ok) {
  uint32_t locals = o->keep_locals ? o->keep_locals : o->locals;
#if TCALC_HAVE_X86
  if (s->backend == TR_BACKEND_X86 || s->backend == TR_BACKEND_VERICORE) {
    tr_x86_vm vm;
    vm.nodes = s->ctx->nodes;
    vm.nnodes = (uint32_t)s->ctx->nnodes;
    int64_t oc = tcalc_x86_open_check(&vm, t, s->nvars, s->nnames, locals, o->fresh);
    if (oc == 0) {
      *ok = false;
      return t == TR_NONE || t >= s->ctx->nnodes ? TR_NONE : t;
    }
    if (oc == 1) return t;
    rebuild rb = {OPEN_FRESH, false, NULL, NULL, o->base_name, 0};
    tr_term r = rebuild_term(s, &rb, t);
    if (ND(s->ctx, r)->maxname > o->base_name + o->fresh) *ok = false;
    return r;
  }
  int64_t x_oc = -1;
  if (s->backend == TR_BACKEND_CHECKED) {
    tr_x86_vm vm;
    vm.nodes = s->ctx->nodes;
    vm.nnodes = (uint32_t)s->ctx->nnodes;
    x_oc = tcalc_x86_open_check(&vm, t, s->nvars, s->nnames, locals, o->fresh);
  }
#endif
  if (t == TR_NONE || t >= s->ctx->nnodes) {
#if TCALC_HAVE_X86
    if (x_oc >= 0 && x_oc != 0) {
      fprintf(stderr, "tcalc_ref CHECKED MISMATCH in open_check(%u): C=0 x86=%lld\n", t, (long long)x_oc);
      abort();
    }
#endif
    *ok = false;
    return TR_NONE;
  }
  const tr_node *n = ND(s->ctx, t);
  if (n->maxvar > s->nvars || n->maxname > s->nnames || n->maxlocal > locals ||
      ((n->flags & TR_FLAG_HAS_FRESH) && o->fresh == 0)) {
#if TCALC_HAVE_X86
    if (x_oc >= 0 && x_oc != 0) {
      fprintf(stderr, "tcalc_ref CHECKED MISMATCH in open_check(%u): C=0 x86=%lld\n", t, (long long)x_oc);
      abort();
    }
#endif
    *ok = false;
    return t;
  }
  if (!(n->flags & TR_FLAG_HAS_FRESH)) {
#if TCALC_HAVE_X86
    if (x_oc >= 0 && x_oc != 1) {
      fprintf(stderr, "tcalc_ref CHECKED MISMATCH in open_check(%u): C=1 x86=%lld\n", t, (long long)x_oc);
      abort();
    }
#endif
    return t;
  }
#if TCALC_HAVE_X86
  if (x_oc >= 0 && x_oc != 2) {
    fprintf(stderr, "tcalc_ref CHECKED MISMATCH in open_check(%u): C=2 x86=%lld\n", t, (long long)x_oc);
    abort();
  }
#endif
  rebuild rb = {OPEN_FRESH, false, NULL, NULL, o->base_name, 0};
  tr_term r = rebuild_term(s, &rb, t);
  if (ND(s->ctx, r)->maxname > o->base_name + o->fresh) *ok = false;
  return r;
}

static tr_term open_schema(tr_state *s, tr_term t, uint32_t n, uint32_t base) {
  rebuild rb = {SCHEMA, false, NULL, NULL, base, n};
  return rebuild_term(s, &rb, t);
}

/* ============================================================================================
 * Universal-over-all-solutions guards, queries, aggregates, and live maximality.
 * ========================================================================================== */

typedef enum { DEFINITE, IMPOSSIBLE, POSSIBLE, UNDETERMINED } match_class;

struct tr_view {
  tr_state *s;
  opening o;
  uint32_t scratch;
};

static bool space_matches(uint32_t filter, uint32_t actual) {
  return filter == TR_SPACE_ANY || filter == actual;
}

static match_class classify(tr_view *v, tr_term pattern, const tr_slot *o) {
  tr_state *s = v->s;
  if (o->schema) {
    uint32_t base = s->ho_top > v->scratch ? s->ho_top : v->scratch;
    ensure_env(s, (uint64_t)base + o->schema);
    tr_term opened = open_schema(s, o->label, o->schema, base);
    uint32_t saved_top = s->ho_top;
    if (s->ho_top < base + o->schema) s->ho_top = base + o->schema;
    bool pos = possible(s, pattern, opened);
    s->ho_top = saved_top;
    return pos ? UNDETERMINED : IMPOSSIBLE;
  }
  if (same(s, pattern, o->label)) return DEFINITE;
  if (s->budget_hit) return IMPOSSIBLE;
  return possible(s, pattern, o->label) ? POSSIBLE : IMPOSSIBLE;
}

static int count_entailed_c(tr_view *v, uint32_t space, tr_term pattern, size_t number) {
  size_t definite = 0;
  bool undetermined = false;
  for (uint32_t i = next_candidate(v->s, pattern, TR_NIL); i != TR_NIL; i = next_candidate(v->s, pattern, i)) {
    if (!fuel_tick(v->s)) return 0;
    if (!space_matches(space, v->s->sl[i].space)) continue;
    match_class m = classify(v, pattern, &v->s->sl[i]);
    if (v->s->budget_hit) return 0;
    if (m == POSSIBLE) return 0;
    definite += m == DEFINITE;
    undetermined |= m == UNDETERMINED;
  }
  if (undetermined) return -1;
  return definite == number;
}

static int any_entailed_c(tr_view *v, uint32_t space, tr_term pattern) {
  for (uint32_t i = next_candidate(v->s, pattern, TR_NIL); i != TR_NIL; i = next_candidate(v->s, pattern, i)) {
    if (!fuel_tick(v->s)) return 0;
    if (!space_matches(space, v->s->sl[i].space)) continue;
    if (v->s->sl[i].schema) continue;
    if (same(v->s, pattern, v->s->sl[i].label)) return 1;
    if (v->s->budget_hit) return 0;
  }
  return 0;
}

static int collect_entailed_c(tr_view *v, uint32_t space, tr_term pattern,
                              const tr_occ *seen_arr, size_t nseen) {
  u64map seen = {0};
  int out = 1;
  for (size_t j = 0; j < nseen; j++) {
    if (!seen_arr[j] || seen_arr[j] == TOMB) out = 0;
    else u64map_put(&seen, seen_arr[j], 0);
  }
  size_t inside = 0;
  bool undetermined = false;
  for (uint32_t i = next_candidate(v->s, pattern, TR_NIL); i != TR_NIL && out;
       i = next_candidate(v->s, pattern, i)) {
    if (!fuel_tick(v->s)) {
      out = 0;
      break;
    }
    if (!space_matches(space, v->s->sl[i].space)) continue;
    match_class m = classify(v, pattern, &v->s->sl[i]);
    if (v->s->budget_hit) {
      out = 0;
      break;
    }
    if (m == POSSIBLE) out = 0;
    else if (m == UNDETERMINED) undetermined = true;
    else if (m == DEFINITE) {
      if (u64map_find(&seen, v->s->sl[i].id) == SIZE_MAX) out = 0;
      inside++;
    }
  }
  size_t distinct = 0;
  for (size_t j = 0; j < seen.cap; j++) distinct += seen.key[j] && seen.key[j] != TOMB;
  u64map_free(&seen);
  if (!out) return 0;
  if (undetermined) return -1;
  return distinct == inside;
}

static bool checked_add_i64(int64_t a, int64_t b, int64_t *out) {
  if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b))
    return false;
  *out = a + b;
  return true;
}

static int eval_arith_c(const tr_state *s, tr_term t, int64_t *out) {
  const tr_ctx *c = s->ctx;
  const tr_node *raw = ND(c, t);
  if (raw->kind == TR_APP && raw->nargs == 2 && c->plus_sym != TR_NIL && raw->val == c->plus_sym) {
    tr_term a = deref(s, ARG(c, t, 0));
    tr_term b = deref(s, ARG(c, t, 1));
    if (ND(c, a)->kind != TR_CODE || ND(c, b)->kind != TR_CODE) return 0;
    if (!checked_add_i64((int64_t)ND(c, a)->val, (int64_t)ND(c, b)->val, out)) return -1;
    return 1;
  }
  tr_term d = deref(s, t);
  if (ND(c, d)->kind != TR_CODE) return 0;
  *out = (int64_t)ND(c, d)->val;
  return 1;
}

static tr_term view_label(tr_view *v, uint32_t i) {
  return v->s->sl[i].schema ? v->s->sl[i].label : resolve_in(v->s, v->s->sl[i].label);
}

static int query_entailed(tr_view *v, const tr_guard *g, const tr_guard_ext *gx) {
  tr_state *s = v->s;
  uint32_t space = gx ? gx->space : TR_SPACE_DEFAULT;
  u64map seen = {0};
  int out = 1;
  for (size_t j = 0; j < g->nseen; j++) {
    if (!g->seen[j] || g->seen[j] == TOMB) out = 0;
    else u64map_put(&seen, g->seen[j], 0);
  }
  size_t inside = 0;
  for (uint32_t i = s->first; i != TR_NIL && out; i = s->sl[i].next) {
    if (!space_matches(space, s->sl[i].space)) continue;
    tr_member m = g->region(v, view_label(v, i), g->env);
    if (m == TR_DEPENDS) out = 0;
    else if (m == TR_IN) {
      if (u64map_find(&seen, s->sl[i].id) == SIZE_MAX) out = 0;
      inside++;
    }
  }
  size_t distinct = 0;
  for (size_t j = 0; j < seen.cap; j++) distinct += seen.key[j] && seen.key[j] != TOMB;
  u64map_free(&seen);
  return out && distinct == inside;
}

static int cmp_term_u32(const void *a, const void *b) {
  uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
  return (x > y) - (x < y);
}

static int aggregate_entailed(tr_view *v, const tr_guard *g, const tr_guard_ext *gx) {
  if (!g->region || !gx) return 0;
  tr_state *s = v->s;
  tr_term *members = NULL;
  size_t nm = 0, capm = 0;
  for (uint32_t i = s->first; i != TR_NIL; i = s->sl[i].next) {
    if (!space_matches(gx->space, s->sl[i].space)) continue;
    tr_term lbl = view_label(v, i);
    tr_member m = g->region(v, lbl, g->env);
    if (m == TR_DEPENDS) {
      free(members);
      return 0;
    }
    if (m == TR_IN) {
      GROW(members, nm, capm);
      members[nm++] = lbl;
    }
  }
  int ok = 0;
  switch (gx->agg_kind) {
  case TR_AGG_SIZE:
    ok = ((int64_t)nm == gx->agg_expected);
    break;
  case TR_AGG_BAG:
    if (nm == gx->agg_nbag) {
      tr_term *exp = DUP(gx->agg_bag, gx->agg_nbag);
      if (nm) {
        qsort(members, nm, sizeof *members, cmp_term_u32);
        qsort(exp, nm, sizeof *exp, cmp_term_u32);
      }
      ok = (nm == 0) || (memcmp(members, exp, nm * sizeof *members) == 0);
      free(exp);
    }
    break;
  case TR_AGG_SUM:
  case TR_AGG_MIN:
  case TR_AGG_MAX:
    if (!gx->score) break;
    if ((gx->agg_kind == TR_AGG_MIN || gx->agg_kind == TR_AGG_MAX) && nm == 0) break;
    int64_t acc = 0;
    bool all_scored = true;
    for (size_t i = 0; i < nm; i++) {
      int64_t val = 0;
      if (!gx->score(v, members[i], &val, g->env)) {
        all_scored = false;
        break;
      }
      if (gx->agg_kind == TR_AGG_SUM) {
        if (!checked_add_i64(acc, val, &acc)) {
          free(members);
          return -1;
        }
      }
      else if (i == 0 || (gx->agg_kind == TR_AGG_MIN ? val < acc : val > acc)) acc = val;
    }
    ok = all_scored && (acc == gx->agg_expected);
    break;
  }
  free(members);
  return ok;
}

static int best_entailed(tr_view *v, const tr_guard *g, const tr_guard_ext *gx) {
  if (!g->region || !gx || !gx->score || !gx->candidate_occ) return 0;
  tr_state *s = v->s;
  bool found_cand = false;
  int64_t cand_score = 0;
  bool have_other = false;
  int64_t best_other = 0;
  for (uint32_t i = s->first; i != TR_NIL; i = s->sl[i].next) {
    if (!space_matches(gx->space, s->sl[i].space)) continue;
    tr_term lbl = view_label(v, i);
    tr_member m = g->region(v, lbl, g->env);
    if (m == TR_DEPENDS) return 0;
    if (m == TR_IN) {
      int64_t sc = 0;
      if (!gx->score(v, lbl, &sc, g->env)) return 0;
      if (s->sl[i].id == gx->candidate_occ) {
        found_cand = true;
        cand_score = sc;
      } else if (!have_other || sc > best_other) {
        have_other = true;
        best_other = sc;
      }
    }
  }
  if (!found_cand) return 0;
  if (!have_other) return 1;
  return gx->strict_unique ? (cand_score > best_other) : (cand_score >= best_other);
}

static bool guard_is_m3_declarative(const tr_guard *g, const tr_guard_ext *gx) {
  if (g->kind == TR_G_QUERY) return g->region == NULL && g->a != TR_NONE;
  if (g->kind == TR_G_AGGREGATE) return g->region == NULL && g->a != TR_NONE && gx != NULL && gx->score == NULL;
  if (g->kind == TR_G_BEST) return g->region == NULL && g->a != TR_NONE && gx != NULL && gx->score == NULL;
  return false;
}

static int32_t gx_score_arg(const tr_guard_ext *gx) {
  return (gx && gx->has_score_arg) ? gx->score_arg : -1;
}

static bool m3_has_wild_c(const tr_ctx *c, tr_term t, uint32_t wild_sym) {
  if (wild_sym == TR_NIL || !t) return false;
  const tr_node *n = ND(c, t);
  if (n->kind == TR_APP && n->nargs == 0 && (uint32_t)n->val == wild_sym) return true;
  if (n->kind == TR_APP || n->kind == TR_LAM) {
    for (uint32_t i = 0; i < n->nargs; i++)
      if (m3_has_wild_c(c, ARG(c, t, i), wild_sym)) return true;
  }
  return false;
}

static tr_term m3_inst_wild_c(tr_state *s, tr_term t, uint32_t wild_sym, uint32_t *next_loc, bool *ok) {
  if (!*ok) return t;
  tr_ctx *c = s->ctx;
  const tr_node *n = ND(c, t);
  if (n->kind == TR_APP && n->nargs == 0 && (uint32_t)n->val == wild_sym) {
    if (*next_loc >= TR_LOCAL_BIT) { *ok = false; return t; }
    uint32_t idx = (*next_loc)++;
    ensure_env(s, (uint64_t)idx + 1u);
    s->local_level[idx] = 0u;
    return tr_local(c, idx);
  }
  if (n->kind == TR_LAM) {
    tr_term b = ARG(c, t, 0);
    tr_term b2 = m3_inst_wild_c(s, b, wild_sym, next_loc, ok);
    return b2 == b ? t : tr_lam(c, b2);
  }
  if (n->kind == TR_APP && n->nargs > 0) {
    uint32_t na = n->nargs, sym = (uint32_t)n->val;
    tr_term small[8];
    tr_term *buf = na <= 8 ? small : xrealloc(NULL, (size_t)na * sizeof *buf);
    bool changed = false;
    for (uint32_t i = 0; i < na; i++) {
      tr_term a = ARG(c, t, i);
      buf[i] = m3_inst_wild_c(s, a, wild_sym, next_loc, ok);
      if (buf[i] != a) changed = true;
    }
    tr_term out = changed ? tr_app(c, sym, buf) : t;
    if (buf != small) free(buf);
    return out;
  }
  return t;
}

static int m3_pat_match_c(tr_state *s, tr_term pat, tr_term lbl, uint32_t wild_sym,
                          bool use_ho, uint32_t depth) {
  if (depth == 0) return TC_X86_NEEDS_HOST;
  tr_ctx *c = s->ctx;
  tr_term dp = deref(s, pat);
  const tr_node *np = ND(c, dp);
  if (np->kind == TR_APP && np->nargs == 0 && (uint32_t)np->val == wild_sym) return TC_X86_TRUE;
  tr_term dl = deref(s, lbl);
  if (dp == dl) return TC_X86_TRUE;
  const tr_node *nl = ND(c, dl);
  if (np->kind == TR_APP && nl->kind == TR_APP && np->val == nl->val && np->nargs == nl->nargs) {
    uint32_t na = np->nargs;
    for (uint32_t i = 0; i < na; i++) {
      int r = m3_pat_match_c(s, ARG(c, dp, i), ARG(c, dl, i), wild_sym, use_ho, depth - 1);
      if (r != TC_X86_TRUE) return r;
    }
    return TC_X86_TRUE;
  }
  if (np->kind == TR_LAM && nl->kind == TR_LAM)
    return m3_pat_match_c(s, ARG(c, dp, 0), ARG(c, dl, 0), wild_sym, use_ho, depth - 1);
  return use_ho ? ho_same_rec_c(s, dp, dl, 0)
                : (same(s, dp, dl) ? TC_X86_TRUE : (s->budget_hit ? TC_X86_BUDGET : TC_X86_FALSE));
}

static int m3_classify_c(tr_state *s, tr_term pat, tr_term pat_wild, uint32_t wild_sym,
                         uint32_t cur, const tr_term *slot_opened, size_t nsl, bool use_ho) {
  if (s->sl[cur].schema) {
    if (!slot_opened || cur >= nsl || !slot_opened[cur]) return TC_X86_NEEDS_HOST;
    int pos = use_ho ? ho_possible_c(s, pat_wild, slot_opened[cur])
                     : (possible(s, pat_wild, slot_opened[cur]) ? TC_X86_TRUE
                                                                : (s->budget_hit ? TC_X86_BUDGET : TC_X86_FALSE));
    if (pos < 0) return pos;
    return pos == TC_X86_TRUE ? 3 : 0; /* CLS_UNDETERMINED : CLS_IMPOSSIBLE */
  }
  int sm = (wild_sym != TR_NIL)
               ? m3_pat_match_c(s, pat, s->sl[cur].label, wild_sym, use_ho, 64u)
               : (use_ho ? ho_same_rec_c(s, pat, s->sl[cur].label, 0)
                         : (same(s, pat, s->sl[cur].label) ? TC_X86_TRUE
                                                           : (s->budget_hit ? TC_X86_BUDGET : TC_X86_FALSE)));
  if (sm < 0) return sm;
  if (sm == TC_X86_TRUE) return 1; /* CLS_DEFINITE */
  int pos = use_ho ? ho_possible_c(s, pat_wild, s->sl[cur].label)
                   : (possible(s, pat_wild, s->sl[cur].label) ? TC_X86_TRUE
                                                              : (s->budget_hit ? TC_X86_BUDGET : TC_X86_FALSE));
  if (pos < 0) return pos;
  return pos == TC_X86_TRUE ? 2 : 0; /* CLS_POSSIBLE : CLS_IMPOSSIBLE */
}

static int m3_score_c(tr_state *s, tr_term label, int32_t score_arg, int64_t *out) {
  tr_term target = label;
  if (score_arg >= 0) {
    tr_term dl = deref(s, label);
    const tr_node *n = ND(s->ctx, dl);
    if (n->kind != TR_APP || (uint32_t)score_arg >= n->nargs) return 0;
    target = ARG(s->ctx, dl, (uint32_t)score_arg);
  }
  return eval_arith_c(s, target, out);
}

static bool m3_bsearch_u64_c(const uint64_t *arr, size_t n, uint64_t target) {
  size_t lo = 0, hi = n;
  while (lo < hi) {
    size_t mid = lo + (hi - lo) / 2;
    if (arr[mid] == target) return true;
    if (arr[mid] < target) lo = mid + 1;
    else hi = mid;
  }
  return false;
}

static int m3_query_eval_c(tr_state *s, uint32_t space, tr_term pat, tr_term pat_wild,
                           uint32_t wild_sym, const uint64_t *seen, size_t nseen,
                           const tr_term *slot_opened, size_t nsl, bool use_ho) {
  if (nseen > 0 && !seen) return TC_X86_FALSE;
  bool undet = false;
  size_t matched = 0;
  for (uint32_t cur = s->first; cur != TR_NIL; cur = s->sl[cur].next) {
    if (!fuel_tick(s)) return TC_X86_BUDGET;
    if (!space_matches(space, s->sl[cur].space)) continue;
    int cls = m3_classify_c(s, pat, pat_wild, wild_sym, cur, slot_opened, nsl, use_ho);
    if (cls < 0) return cls;
    if (cls == 0) continue;
    if (cls == 2) return TC_X86_FALSE;
    if (cls == 3) { undet = true; continue; }
    if (!m3_bsearch_u64_c(seen, nseen, s->sl[cur].id)) return TC_X86_FALSE;
    matched++;
  }
  if (undet) return TC_X86_UNDETERMINED;
  return matched == nseen ? TC_X86_TRUE : TC_X86_FALSE;
}

static int m3_agg_eval_c(tr_state *s, uint32_t space, tr_term pat, tr_term pat_wild,
                         uint32_t wild_sym, tr_agg_kind agg_kind, int64_t expected,
                         int32_t score_arg, const tr_term *bag, size_t nbag,
                         const tr_term *slot_opened, size_t nsl, bool use_ho) {
  uint8_t used_stk[32];
  uint8_t *used = NULL;
  if (agg_kind == TR_AGG_BAG && nbag > 0) {
    used = nbag <= 32 ? used_stk : xrealloc(NULL, nbag);
    memset(used, 0, nbag);
  }
  int64_t accum = 0;
  size_t count = 0;
  bool has_val = false;
  bool undet = false;
  int rc = TC_X86_FALSE;
  for (uint32_t cur = s->first; cur != TR_NIL; cur = s->sl[cur].next) {
    if (!fuel_tick(s)) { rc = TC_X86_BUDGET; goto done; }
    if (!space_matches(space, s->sl[cur].space)) continue;
    int cls = m3_classify_c(s, pat, pat_wild, wild_sym, cur, slot_opened, nsl, use_ho);
    if (cls < 0) { rc = cls; goto done; }
    if (cls == 0) continue;
    if (cls == 2) { rc = TC_X86_FALSE; goto done; }
    if (cls == 3) { undet = true; continue; }
    count++;
    if (agg_kind == TR_AGG_SIZE) continue;
    if (agg_kind == TR_AGG_BAG) {
      bool matched = false;
      for (size_t j = 0; j < nbag; j++) {
        if (used[j]) continue;
        int sm = use_ho ? ho_same_rec_c(s, s->sl[cur].label, bag[j], 0)
                        : (same(s, s->sl[cur].label, bag[j]) ? TC_X86_TRUE
                                                             : (s->budget_hit ? TC_X86_BUDGET : TC_X86_FALSE));
        if (sm < 0) { rc = sm; goto done; }
        if (sm == TC_X86_TRUE) {
          used[j] = 1;
          matched = true;
          break;
        }
      }
      if (!matched) { rc = TC_X86_FALSE; goto done; }
      continue;
    }
    int64_t val = 0;
    int sr = m3_score_c(s, s->sl[cur].label, score_arg, &val);
    if (sr < -1) { rc = sr; goto done; }
    if (sr == -1) { undet = true; continue; }
    if (sr == 0) { rc = TC_X86_FALSE; goto done; }
    if (agg_kind == TR_AGG_SUM) {
      if (!checked_add_i64(accum, val, &accum)) undet = true;
    } else if (agg_kind == TR_AGG_MIN) {
      if (!has_val || val < accum) { accum = val; has_val = true; }
    } else if (agg_kind == TR_AGG_MAX) {
      if (!has_val || val > accum) { accum = val; has_val = true; }
    } else {
      rc = TC_X86_NEEDS_HOST;
      goto done;
    }
  }
  if (undet) { rc = TC_X86_UNDETERMINED; goto done; }
  switch (agg_kind) {
  case TR_AGG_SIZE: rc = (expected >= 0 && (uint64_t)expected == count) ? TC_X86_TRUE : TC_X86_FALSE; break;
  case TR_AGG_SUM:  rc = (accum == expected) ? TC_X86_TRUE : TC_X86_FALSE; break;
  case TR_AGG_MIN:
  case TR_AGG_MAX:  rc = (has_val && accum == expected) ? TC_X86_TRUE : TC_X86_FALSE; break;
  case TR_AGG_BAG:  rc = (count == nbag) ? TC_X86_TRUE : TC_X86_FALSE; break;
  }
done:
  if (used && used != used_stk) free(used);
  return rc;
}

static int m3_best_eval_c(tr_state *s, uint32_t space, tr_term pat, tr_term pat_wild,
                          uint32_t wild_sym, tr_occ cand_occ, int32_t score_arg,
                          bool strict_unique, const tr_term *slot_opened, size_t nsl, bool use_ho) {
  int64_t cand_score = 0, best_other = 0;
  bool found_cand = false, has_other = false, undet = false;
  for (uint32_t cur = s->first; cur != TR_NIL; cur = s->sl[cur].next) {
    if (!fuel_tick(s)) return TC_X86_BUDGET;
    if (!space_matches(space, s->sl[cur].space)) continue;
    int cls = m3_classify_c(s, pat, pat_wild, wild_sym, cur, slot_opened, nsl, use_ho);
    if (cls < 0) return cls;
    if (cls == 0) continue;
    if (cls == 2) return TC_X86_FALSE;
    if (cls == 3) { undet = true; continue; }
    int64_t val = 0;
    int sr = m3_score_c(s, s->sl[cur].label, score_arg, &val);
    if (sr < -1) return sr;
    if (sr == -1) { undet = true; continue; }
    if (sr == 0) return TC_X86_FALSE;
    if (s->sl[cur].id == cand_occ) {
      cand_score = val;
      found_cand = true;
    } else if (!has_other || val > best_other) {
      best_other = val;
      has_other = true;
    }
  }
  if (found_cand && has_other) {
    if (strict_unique ? (cand_score <= best_other) : (cand_score < best_other))
      return TC_X86_FALSE;
  }
  if (undet) return TC_X86_UNDETERMINED;
  return found_cand ? TC_X86_TRUE : TC_X86_FALSE;
}

static int m3_decide_query_guard_c(tr_state *s, const tr_guard *g, const tr_guard_ext *gx,
                                   tr_term pat, tr_term pat_wild, uint32_t wild_sym,
                                   const uint64_t *seen_sorted, size_t seen_count,
                                   const tr_term *bag_opened, size_t nbag,
                                   const tr_term *slot_opened, size_t nsl, bool use_ho) {
  uint32_t space = gx ? gx->space : TR_SPACE_DEFAULT;
  if (g->kind == TR_G_QUERY)
    return m3_query_eval_c(s, space, pat, pat_wild, wild_sym, seen_sorted, seen_count, slot_opened, nsl, use_ho);
  if (g->kind == TR_G_AGGREGATE)
    return m3_agg_eval_c(s, space, pat, pat_wild, wild_sym, gx->agg_kind, gx->agg_expected, gx_score_arg(gx),
                         bag_opened, nbag, slot_opened, nsl, use_ho);
  if (g->kind == TR_G_BEST)
    return m3_best_eval_c(s, space, pat, pat_wild, wild_sym, gx->candidate_occ, gx_score_arg(gx), gx->strict_unique,
                          slot_opened, nsl, use_ho);
  return TC_X86_NEEDS_HOST;
}

#if TCALC_HAVE_X86
static int64_t call_x86_m3_guard(tr_state *s, const tr_guard *g, const tr_guard_ext *gx,
                                 tr_term pat, tr_term pat_wild, uint32_t wild_sym,
                                 const uint64_t *seen_sorted, size_t seen_count,
                                 const tr_term *bag_opened, size_t nbag,
                                 const tr_term *slot_opened, size_t nsl,
                                 bool use_ho, bool has_levels) {
  if (!tcalc_x86_decide_query_guard) return TC_X86_NEEDS_HOST;
  if (use_ho && (!tcalc_x86_ho_deref || !tcalc_x86_ho_same || !tcalc_x86_ho_possible))
    return TC_X86_NEEDS_HOST;
  bool force_ho = use_ho || (s->nds > 0 && tcalc_x86_ho_deref && tcalc_x86_ho_same && tcalc_x86_ho_possible);
  if (force_ho) ensure_ho_symbols(s->ctx, s->pair_eta_enabled);
  tr_x86_query_guard qg = {0};
  qg.kind = (uint32_t)g->kind;
  qg.space = gx ? gx->space : TR_SPACE_DEFAULT;
  qg.pattern = pat;
  qg.agg_kind = gx ? (uint32_t)gx->agg_kind : 0u;
  qg.agg_expected = gx ? gx->agg_expected : 0;
  qg.seen = seen_sorted;
  qg.nseen = seen_count;
  qg.agg_bag = bag_opened;
  qg.agg_nbag = nbag;
  qg.candidate_occ = gx ? gx->candidate_occ : 0;
  qg.score_arg = gx_score_arg(gx);
  qg.strict_unique = (gx && gx->strict_unique) ? 1u : 0u;
  qg.pattern_wild = pat_wild;
  qg.wild_sym = wild_sym;

  uint8_t qbuf_stk[32];
  uint8_t *qbuf = qbuf_stk;
  size_t cap_qbuf = sizeof qbuf_stk;
  uint64_t saved_fuel = s->fuel;
  uint32_t saved_ho_top = s->ho_top;
  int64_t rc = TC_X86_NEEDS_HOST;
  for (;;) {
    tr_x86_query_vm qvm = {0};
    qvm.slot_opened = slot_opened;
    qvm.nsl = nsl;
    qvm.bag_used = qbuf;
    qvm.cap_bag_used = cap_qbuf;
    if (force_ho) {
      tr_x86_ho_vm ho_vm;
      ho_vm_fill(s, &ho_vm, has_levels, slot_opened, nsl);
      qvm.fn_deref = (int64_t (*)(void *, uint32_t))(void (*)(void))tcalc_x86_ho_deref;
      qvm.fn_same = (int64_t (*)(void *, uint32_t, uint32_t))(void (*)(void))tcalc_x86_ho_same;
      qvm.fn_possible = (int64_t (*)(void *, uint32_t, uint32_t))(void (*)(void))tcalc_x86_ho_possible;
      qvm.fn_eval_arith = (int64_t (*)(void *, uint32_t, int64_t *))(void (*)(void))tcalc_x86_eval_arith;
      qvm.cb_ctx = &ho_vm;
      rc = tcalc_x86_decide_query_guard(&ho_vm.vm, &qvm, &qg);
      ho_vm_sync(s, &ho_vm);
      if (rc == TC_X86_NEED_QBUF) {
        size_t need = nbag > cap_qbuf ? nbag : cap_qbuf * 2;
        if (qbuf == qbuf_stk) qbuf = xrealloc(NULL, need);
        else qbuf = xrealloc(qbuf, need);
        cap_qbuf = need;
        s->fuel = saved_fuel;
        s->ho_top = saved_ho_top;
        continue;
      }
      if (ho_handle_grow(s, rc)) {
        s->fuel = saved_fuel;
        s->ho_top = saved_ho_top;
        continue;
      }
      break;
    } else {
      tr_x86_vm vm;
      vm_fill(s, &vm);
      qvm.fn_deref = (int64_t (*)(void *, uint32_t))(void (*)(void))tcalc_x86_deref;
      qvm.fn_same = (int64_t (*)(void *, uint32_t, uint32_t))(void (*)(void))tcalc_x86_same;
      qvm.fn_possible = (int64_t (*)(void *, uint32_t, uint32_t))(void (*)(void))tcalc_x86_possible;
      qvm.fn_eval_arith = (int64_t (*)(void *, uint32_t, int64_t *))(void (*)(void))tcalc_x86_eval_arith;
      qvm.cb_ctx = &vm;
      rc = tcalc_x86_decide_query_guard(&vm, &qvm, &qg);
      vm_sync(s, &vm);
      if (rc == TC_X86_NEED_QBUF) {
        size_t need = nbag > cap_qbuf ? nbag : cap_qbuf * 2;
        if (qbuf == qbuf_stk) qbuf = xrealloc(NULL, need);
        else qbuf = xrealloc(qbuf, need);
        cap_qbuf = need;
        s->fuel = saved_fuel;
        continue;
      }
      if (vm_ext_handle_grow(s, rc)) {
        s->fuel = saved_fuel;
        continue;
      }
      if (rc == TC_X86_NEEDS_HOST && tcalc_x86_ho_deref && tcalc_x86_ho_same && tcalc_x86_ho_possible) {
        force_ho = true;
        ensure_ho_symbols(s->ctx, s->pair_eta_enabled);
        s->fuel = saved_fuel;
        s->ho_top = saved_ho_top;
        continue;
      }
      break;
    }
  }
  if (qbuf != qbuf_stk) free(qbuf);
  return rc;
}
#endif

/* ============================================================================================
 * M4 Rational-Tree Unification (TR_PROFILE_RATIONAL) & Declarative Ground Equality Bubbles
 * (1-to-1 C11 mirror of x86/tcalc_x86_eq.S, keeping TR_PROFILE_FINITE default).
 * ========================================================================================== */

static void eq_ensure_uf(tr_state *s) {
  size_t need = s->ctx->nnodes;
  if (need < 64) need = 64;
  if (s->cap_uf >= need) return;
  size_t cap = s->cap_uf ? s->cap_uf : 64;
  while (cap < need) cap *= 2;
  s->uf_parent = xrealloc(s->uf_parent, cap * sizeof *s->uf_parent);
  s->uf_apps = xrealloc(s->uf_apps, cap * sizeof *s->uf_apps);
  s->uf_touched = xrealloc(s->uf_touched, cap * sizeof *s->uf_touched);
  s->cap_uf = cap;
}

static tr_term eq_deref_c(const tr_state *s, tr_term t) {
  const tr_ctx *c = s->ctx;
  uint32_t lim = (uint32_t)c->nnodes;
  while (lim > 0) {
    const tr_node *n = ND(c, t);
    tr_term b = TR_NONE;
    if (n->kind == TR_VAR) {
      if (n->val < s->capbind && s->bind) b = s->bind[n->val];
    } else if (n->kind == TR_LOCAL) {
      if (n->val < s->capenv && s->env) b = s->env[n->val];
    } else {
      break;
    }
    if (b == TR_NONE) break;
    t = b;
    lim--;
  }
  return t;
}

static uint32_t eq_uf_find_c(const uint32_t *uf, size_t cap, uint32_t x) {
  if (!uf || x >= cap) return x;
  size_t fuel = cap;
  while (fuel > 0) {
    uint32_t p = uf[x];
    if (p == x || p >= cap) break;
    x = p;
    fuel--;
  }
  return x;
}

static bool eq_uf_union_c(uint32_t *uf, uint32_t *touched, size_t cap, uint32_t x, uint32_t y) {
  uint32_t rx = eq_uf_find_c(uf, cap, x);
  uint32_t ry = eq_uf_find_c(uf, cap, y);
  if (rx == ry) return false;
  if (rx < ry) uf[ry] = rx;
  else uf[rx] = ry;
  if (touched) {
    touched[rx] = 1u;
    touched[ry] = 1u;
  }
  return true;
}

static bool eq_cc_equiv_c(const tr_state *s, uint32_t a, uint32_t b) {
  if (a == b) return true;
  if (s->neq_bubbles == 0 || !s->uf_parent) return false;
  return eq_uf_find_c(s->uf_parent, s->cap_uf, a) == eq_uf_find_c(s->uf_parent, s->cap_uf, b);
}

static void eq_cc_close_c(tr_state *s) {
  eq_ensure_uf(s);
  const tr_ctx *c = s->ctx;
  uint32_t nn = (uint32_t)c->nnodes;
  for (uint32_t t = 0; t < nn; t++) {
    s->uf_parent[t] = t;
    s->uf_touched[t] = 0u;
  }
  for (uint32_t t = 1; t < nn; t++) {
    const tr_node *n = ND(c, t);
    if (n->kind == TR_VAR || n->kind == TR_LOCAL) {
      tr_term d = eq_deref_c(s, t);
      if (d != t) eq_uf_union_c(s->uf_parent, s->uf_touched, s->cap_uf, t, d);
    }
  }
  for (size_t i = 0; i < s->neq_bubbles; i++) {
    tr_term l = eq_deref_c(s, s->eq_bubbles[i].left);
    tr_term r = eq_deref_c(s, s->eq_bubbles[i].right);
    eq_uf_union_c(s->uf_parent, s->uf_touched, s->cap_uf, l, r);
  }
  bool changed = true;
  while (changed) {
    changed = false;
    size_t napps = 0;
    for (uint32_t t = 1; t < nn; t++) {
      const tr_node *n = ND(c, t);
      if (n->kind != TR_APP || n->nargs == 0) continue;
      bool active = false;
      for (uint32_t k = 0; k < n->nargs; k++) {
        uint32_t rk = eq_uf_find_c(s->uf_parent, s->cap_uf, ARG(c, t, k));
        if (s->uf_touched[rk]) {
          active = true;
          break;
        }
      }
      if (active) s->uf_apps[napps++] = t;
    }
    for (size_t i = 0; i < napps; i++) {
      uint32_t u = s->uf_apps[i];
      uint32_t ru = eq_uf_find_c(s->uf_parent, s->cap_uf, u);
      const tr_node *nu = ND(c, u);
      for (size_t j = i + 1; j < napps; j++) {
        uint32_t v = s->uf_apps[j];
        if (eq_uf_find_c(s->uf_parent, s->cap_uf, v) == ru) continue;
        const tr_node *nv = ND(c, v);
        if (nu->val != nv->val || nu->nargs != nv->nargs) continue;
        bool match = true;
        for (uint32_t k = 0; k < nu->nargs; k++) {
          uint32_t r1 = eq_uf_find_c(s->uf_parent, s->cap_uf, ARG(c, u, k));
          uint32_t r2 = eq_uf_find_c(s->uf_parent, s->cap_uf, ARG(c, v, k));
          if (r1 != r2) {
            match = false;
            break;
          }
        }
        if (match && eq_uf_union_c(s->uf_parent, s->uf_touched, s->cap_uf, u, v)) {
          changed = true;
          ru = eq_uf_find_c(s->uf_parent, s->cap_uf, u);
        }
      }
    }
  }
}

static int eq_same_rational_c(tr_state *s, tr_term a, tr_term b) {
  tr_ctx *c = s->ctx;
  pairs_begin(c);
  stack p = borrow(c, 1);
  push2(&p, a, b);
  int rc = TC_X86_TRUE;
  while (p.n) {
    if (!fuel_tick(s)) {
      rc = TC_X86_BUDGET;
      break;
    }
    tr_term ry = p.v[--p.n], rx = p.v[--p.n];
    tr_term x = eq_deref_c(s, rx), y = eq_deref_c(s, ry);
    if (x == y) continue;
    if (s->neq_bubbles > 0 && eq_cc_equiv_c(s, x, y)) continue;
    const tr_node *nx = ND(c, x), *ny = ND(c, y);
    if ((nx->flags | ny->flags) & TR_FLAG_HAS_APPLY) {
      rc = TC_X86_NEEDS_HOST;
      break;
    }
    if (nx->kind != ny->kind || (nx->kind != TR_APP && nx->kind != TR_LAM) ||
        nx->val != ny->val || nx->nargs != ny->nargs) {
      rc = TC_X86_FALSE;
      break;
    }
    if (!pairs_add(c, x, y)) continue;
    for (uint32_t i = 0; i < nx->nargs; i++) push2(&p, ARG(c, x, i), ARG(c, y, i));
  }
  give_back(c, 1, p);
  return rc;
}

static int eq_unify_rational_c(tr_state *s, tr_term a, tr_term b) {
  tr_ctx *c = s->ctx;
  size_t mark = s->ntrail;
  pairs_begin(c);
  stack p = borrow(c, 1);
  push2(&p, a, b);
  int rc = TC_X86_TRUE;
  while (p.n) {
    if (!fuel_tick(s)) {
      rc = TC_X86_BUDGET;
      break;
    }
    tr_term ry = p.v[--p.n], rx = p.v[--p.n];
    tr_term x = eq_deref_c(s, rx), y = eq_deref_c(s, ry);
    if (x == y) continue;
    if (s->neq_bubbles > 0 && eq_cc_equiv_c(s, x, y)) continue;
    const tr_node *nx = ND(c, x), *ny = ND(c, y);
    if ((nx->flags | ny->flags) & TR_FLAG_HAS_APPLY) {
      rc = TC_X86_NEEDS_HOST;
      break;
    }
    bool xv = is_var(nx), yv = is_var(ny);
    if (xv && yv) {
      if (bind_first(nx, ny)) bind_node(s, x, y);
      else bind_node(s, y, x);
      continue;
    }
    if (xv) {
      bind_node(s, x, y);
      continue;
    }
    if (yv) {
      bind_node(s, y, x);
      continue;
    }
    bool rigid_ok = (nx->kind == ny->kind) && (nx->kind == TR_APP || nx->kind == TR_LAM) &&
                    (nx->val == ny->val) && (nx->nargs == ny->nargs);
    if (!rigid_ok) {
      if (s->neq_bubbles > 0) {
        eq_cc_close_c(s);
        if (eq_cc_equiv_c(s, x, y)) continue;
      }
      rc = TC_X86_FALSE;
      break;
    }
    if (!pairs_add(c, x, y)) continue;
    for (uint32_t i = 0; i < nx->nargs; i++) push2(&p, ARG(c, x, i), ARG(c, y, i));
  }
  give_back(c, 1, p);
  if (rc == TC_X86_TRUE && !s->rational_enabled) {
    bool ac = acyclic_c(s, mark);
    if (s->budget_hit) rc = TC_X86_BUDGET;
    else if (!ac) rc = TC_X86_FALSE;
  }
  if (rc != TC_X86_TRUE) {
    undo(s, mark);
    if (s->neq_bubbles > 0) eq_cc_close_c(s);
  }
  return rc;
}

static int eq_separated_rational_c(tr_state *s) {
  for (size_t i = 0; i < s->nds; i++) {
    if (!s->ds[i].live) continue;
    int r = eq_same_rational_c(s, s->ds[i].left, s->ds[i].right);
    if (r < 0) return r;
    if (r != 0) return TC_X86_FALSE;
  }
  for (size_t i = 0; i < s->ntold; i++) {
    int r = eq_same_rational_c(s, s->told[i].left, s->told[i].right);
    if (r < 0) return r;
    if (r != 0) return TC_X86_FALSE;
  }
  return TC_X86_TRUE;
}

static int eq_possible_rational_c(tr_state *s, tr_term a, tr_term b) {
  size_t mark = s->ntrail;
  int r = eq_unify_rational_c(s, a, b);
  if (r != TC_X86_TRUE) return r;
  if (s->neq_bubbles > 0) eq_cc_close_c(s);
  int sr = eq_separated_rational_c(s);
  undo(s, mark);
  if (s->neq_bubbles > 0) eq_cc_close_c(s);
  return sr;
}

static bool eq_bsearch_u64_c(const uint64_t *arr, size_t n, uint64_t key) {
  size_t lo = 0, hi = n;
  while (lo < hi) {
    size_t mid = lo + ((hi - lo) >> 1);
    if (arr[mid] == key) return true;
    if (arr[mid] < key) lo = mid + 1;
    else hi = mid;
  }
  return false;
}

typedef struct {
  uint32_t kind;
  uint32_t space;
  tr_term a;
  tr_term b;
  uint64_t number;
  const uint64_t *seen;
} eq_guard_desc;

static int eq_guard_scan_c(tr_state *s, const eq_guard_desc *g,
                           const tr_term *slot_opened, size_t nsl) {
  if (g->kind == TR_G_COLLECT && g->number > 0 && !g->seen) return TC_X86_FALSE;
  uint64_t def_cnt = 0;
  bool undet = false;
  for (uint32_t cur = s->first; cur != TR_NIL; cur = s->sl[cur].next) {
    if (!fuel_tick(s)) return TC_X86_BUDGET;
    if (g->space != TR_SPACE_ANY && s->sl[cur].space != g->space) continue;
    if (s->sl[cur].schema) {
      if (g->kind == TR_G_ANY) continue;
      if (!slot_opened || cur >= nsl || !slot_opened[cur]) return TC_X86_NEEDS_HOST;
      int pr = eq_possible_rational_c(s, g->a, slot_opened[cur]);
      if (pr < 0) return pr;
      if (pr != 0) undet = true;
      continue;
    }
    int sr = eq_same_rational_c(s, g->a, s->sl[cur].label);
    if (sr < 0) return sr;
    if (sr != 0) {
      if (g->kind == TR_G_ANY) return TC_X86_TRUE;
      if (g->kind == TR_G_NONE) return TC_X86_FALSE;
      if (g->kind == TR_G_COLLECT && !eq_bsearch_u64_c(g->seen, (size_t)g->number, s->sl[cur].id))
        return TC_X86_FALSE;
      def_cnt++;
      continue;
    }
    if (g->kind == TR_G_ANY) continue;
    int pr = eq_possible_rational_c(s, g->a, s->sl[cur].label);
    if (pr < 0) return pr;
    if (pr != 0) return TC_X86_FALSE;
  }
  if (g->kind == TR_G_ANY) return TC_X86_FALSE;
  if (undet) return TC_X86_UNDETERMINED;
  if (g->kind == TR_G_NONE) return TC_X86_TRUE;
  return def_cnt == g->number ? TC_X86_TRUE : TC_X86_FALSE;
}

static int eq_eval_arith_c(const tr_state *s, tr_term t, int64_t *out) {
  const tr_ctx *c = s->ctx;
  const tr_node *raw = ND(c, t);
  if (raw->kind == TR_APP && raw->nargs == 2 && c->plus_sym != TR_NIL && raw->val == c->plus_sym) {
    tr_term a = eq_deref_c(s, ARG(c, t, 0));
    tr_term b = eq_deref_c(s, ARG(c, t, 1));
    if (ND(c, a)->kind != TR_CODE || ND(c, b)->kind != TR_CODE) return 0;
    if (!checked_add_i64((int64_t)ND(c, a)->val, (int64_t)ND(c, b)->val, out)) return -1;
    return 1;
  }
  tr_term d = eq_deref_c(s, t);
  if (ND(c, d)->kind != TR_CODE) return 0;
  *out = (int64_t)ND(c, d)->val;
  return 1;
}

static int eq_decide_guards_c(tr_state *s, const eq_guard_desc *xg, size_t nguards,
                              const tr_term *slot_opened, size_t nsl, uint64_t *out_fail) {
  bool any_undet = false;
  for (size_t i = 0; i < nguards; i++) {
    const eq_guard_desc *g = &xg[i];
    int gr = TC_X86_NEEDS_HOST;
    if (g->kind == TR_G_EQUAL) {
      gr = eq_same_rational_c(s, g->a, g->b);
    } else if (g->kind == TR_G_DIFFERENT) {
      int pr = eq_possible_rational_c(s, g->a, g->b);
      gr = (pr < 0) ? pr : (pr == 0 ? TC_X86_TRUE : TC_X86_FALSE);
    } else if (g->kind == TR_G_LESS || g->kind == TR_G_LE) {
      int64_t va = 0, vb = 0;
      int ra = eq_eval_arith_c(s, g->a, &va);
      if (ra == -1) { any_undet = true; continue; }
      if (ra == 0) { if (out_fail) *out_fail = i; return TC_X86_STEP_GUARD_FAIL; }
      int rb = eq_eval_arith_c(s, g->b, &vb);
      if (rb == -1) { any_undet = true; continue; }
      if (rb == 0) { if (out_fail) *out_fail = i; return TC_X86_STEP_GUARD_FAIL; }
      bool ok = (g->kind == TR_G_LESS) ? (va < vb) : (va <= vb);
      gr = ok ? TC_X86_TRUE : TC_X86_FALSE;
    } else if (g->kind == TR_G_NONE || g->kind == TR_G_COUNT ||
               g->kind == TR_G_ANY || g->kind == TR_G_COLLECT) {
      gr = eq_guard_scan_c(s, g, slot_opened, nsl);
    } else {
      return TC_X86_NEEDS_HOST;
    }
    if (gr == TC_X86_UNDETERMINED) { any_undet = true; continue; }
    if (gr < 0) return gr;
    if (gr == TC_X86_FALSE) {
      if (out_fail) *out_fail = i;
      return TC_X86_STEP_GUARD_FAIL;
    }
  }
  return any_undet ? TC_X86_UNDETERMINED : TC_X86_TRUE;
}

static int eq_decide_step_c(tr_state *s, const tr_term *pat, const tr_term *lab, size_t nuse,
                            const tr_term *tells, size_t ntells, const tr_eq *apart, size_t napart,
                            const eq_guard_desc *xg, size_t nguards, tr_ask_cut cut,
                            const tr_term *slot_opened, size_t nsl, uint64_t *out_fail) {
  size_t entry_mark = s->ntrail;
  uint64_t entry_fuel = s->fuel;
  const tr_eq *entry_told = s->told;
  size_t entry_ntold = s->ntold;
  int rc = TC_X86_TRUE;

  if (s->neq_bubbles > 0) eq_cc_close_c(s);
  for (size_t i = 0; i < nuse; i++) {
    rc = eq_unify_rational_c(s, pat[i], lab[i]);
    if (rc != TC_X86_TRUE) goto fail;
  }
  if (cut == TR_ASK_AFTER_TELLS) {
    for (size_t i = 0; i < ntells; i++) {
      rc = eq_unify_rational_c(s, tells[2 * i], tells[2 * i + 1]);
      if (rc != TC_X86_TRUE) goto fail;
    }
    if (s->neq_bubbles > 0) eq_cc_close_c(s);
    s->told = apart;
    s->ntold = napart;
    rc = eq_separated_rational_c(s);
    if (rc != TC_X86_TRUE) goto fail;
    rc = eq_decide_guards_c(s, xg, nguards, slot_opened, nsl, out_fail);
    if (rc != TC_X86_TRUE) goto fail;
  } else {
    if (s->neq_bubbles > 0) eq_cc_close_c(s);
    s->told = NULL;
    s->ntold = 0;
    rc = eq_separated_rational_c(s);
    if (rc != TC_X86_TRUE) goto fail;
    rc = eq_decide_guards_c(s, xg, nguards, slot_opened, nsl, out_fail);
    if (rc != TC_X86_TRUE) goto fail;
    for (size_t i = 0; i < ntells; i++) {
      rc = eq_unify_rational_c(s, tells[2 * i], tells[2 * i + 1]);
      if (rc != TC_X86_TRUE) goto fail;
    }
    if (s->neq_bubbles > 0) eq_cc_close_c(s);
    s->told = apart;
    s->ntold = napart;
    rc = eq_separated_rational_c(s);
    if (rc != TC_X86_TRUE) goto fail;
  }
  s->told = entry_told;
  s->ntold = entry_ntold;
  return TC_X86_TRUE;

fail:
  undo(s, entry_mark);
  if (rc <= TC_X86_NEED_WORK && rc != TC_X86_STEP_GUARD_FAIL) s->fuel = entry_fuel;
  s->told = entry_told;
  s->ntold = entry_ntold;
  return rc;
}

#if TCALC_HAVE_X86
static void eq_vm_fill(tr_state *s, tr_x86_eq_vm *eqv, const tr_term *slot_opened, size_t nsl) {
  eq_ensure_uf(s);
  memset(eqv, 0, sizeof *eqv);
  eqv->uf_parent = s->uf_parent;
  eqv->cap_uf = s->cap_uf;
  eqv->eq_pairs = s->eq_bubbles;
  eqv->neq_pairs = s->neq_bubbles;
  eqv->nds = s->nds;
  eqv->rational_en = s->rational_enabled ? 1u : 0u;
  eqv->bubble_en = s->neq_bubbles > 0 ? 1u : 0u;
  eqv->active_apps = s->uf_apps;
  eqv->slot_opened = slot_opened;
  eqv->nsl = nsl;
  eqv->uf_touched = s->uf_touched;
}

static int64_t call_x86_eq_same(tr_state *s, tr_term a, tr_term b) {
  if (!tcalc_x86_eq_same_rational || !tcalc_x86_eq_cc_close) return TC_X86_NEEDS_HOST;
  uint64_t saved_fuel = s->fuel;
  for (;;) {
    tr_x86_vm vm;
    tr_x86_eq_vm eqv;
    vm_fill(s, &vm);
    eq_vm_fill(s, &eqv, NULL, 0);
    int64_t rc = TC_X86_TRUE;
    if (eqv.bubble_en) {
      rc = tcalc_x86_eq_cc_close(&vm, &eqv);
      if (rc == TC_X86_NEED_UF) {
        eq_ensure_uf(s);
        continue;
      }
      if (rc < 0) return rc;
    }
    rc = tcalc_x86_eq_same_rational(&vm, &eqv, a, b);
    vm_sync(s, &vm);
    if (rc == TC_X86_NEED_UF) {
      eq_ensure_uf(s);
      s->fuel = saved_fuel;
      continue;
    }
    if (vm_ext_handle_grow(s, rc)) {
      s->fuel = saved_fuel;
      continue;
    }
    return rc;
  }
}

static int64_t call_x86_eq_decide_step(tr_state *s, const tr_x86_ext_step *step,
                                       const tr_term *slot_opened, size_t nsl,
                                       uint64_t *out_failed) {
  if (!tcalc_x86_eq_decide_step) return TC_X86_NEEDS_HOST;
  for (;;) {
    tr_x86_vm vm;
    tr_x86_eq_vm eqv;
    vm_fill(s, &vm);
    eq_vm_fill(s, &eqv, slot_opened, nsl);
    int64_t rc = tcalc_x86_eq_decide_step(&vm, &eqv, step, out_failed);
    vm_sync(s, &vm);
    if (rc == TC_X86_NEED_UF) {
      eq_ensure_uf(s);
      continue;
    }
    if (vm_ext_handle_grow(s, rc)) continue;
    return rc;
  }
}
#endif

static int guard_entailed_c(tr_view *v, const tr_guard *g, const tr_guard_ext *gx, tr_term a, tr_term b) {
  uint32_t space = gx ? gx->space : TR_SPACE_DEFAULT;
  switch (g->kind) {
  case TR_G_EQUAL: return same(v->s, a, b);
  case TR_G_ABSENT: return count_entailed_c(v, space, a, 0);
  case TR_G_COUNT: return count_entailed_c(v, space, a, g->number);
  case TR_G_ANY: return any_entailed_c(v, space, a);
  case TR_G_DIFFERENT: {
    bool p = possible(v->s, a, b);
    return v->s->budget_hit ? 0 : !p;
  }
  case TR_G_LESS:
  case TR_G_LE: {
    int64_t va = 0, vb = 0;
    int ra = eval_arith_c(v->s, a, &va);
    if (ra <= 0) return ra;
    int rb = eval_arith_c(v->s, b, &vb);
    if (rb <= 0) return rb;
    return g->kind == TR_G_LESS ? (va < vb) : (va <= vb);
  }
  case TR_G_COLLECT: return collect_entailed_c(v, space, a, g->seen, g->nseen);
  case TR_G_QUERY: return g->region ? query_entailed(v, g, gx) : 0;
  case TR_G_HOST: return g->entailed ? g->entailed(v, g->env) : 0;
  case TR_G_AGGREGATE: return aggregate_entailed(v, g, gx);
  case TR_G_BEST: return best_entailed(v, g, gx);
  }
  return 0;
}

#if TCALC_HAVE_X86
static bool guard_is_x86_native(tr_guard_kind k) {
  return k == TR_G_EQUAL || k == TR_G_NONE || k == TR_G_COUNT || k == TR_G_ANY ||
         k == TR_G_DIFFERENT || k == TR_G_LESS || k == TR_G_LE;
}
#endif

static int guard_entailed(tr_view *v, const tr_guard *g, const tr_guard_ext *gx, tr_term a, tr_term b) {
#if !TCALC_HAVE_X86
  return guard_entailed_c(v, g, gx, a, b);
#else
  tr_state *s = v->s;
  if (s->normalize || s->backend == TR_BACKEND_C || !guard_is_x86_native(g->kind) ||
      s->eta_enabled || s->pair_eta_enabled || s->has_any_levels || s->has_ho_terms)
    return guard_entailed_c(v, g, gx, a, b);
  tr_x86_guard xg = {0};
  xg.kind = (uint32_t)g->kind;
  xg.space = gx ? gx->space : TR_SPACE_DEFAULT;
  xg.a = a;
  xg.b = b;
  xg.number = g->number;
  if (g->kind == TR_G_NONE || g->kind == TR_G_COUNT || g->kind == TR_G_ANY) {
    uint64_t hk = head_key(s, a);
    xg.head_open = (hk == 0) ? 1u : 0u;
    xg.bucket_idx = hk ? bucket_of(s, hk, false) : 0u;
  }
  if (s->backend == TR_BACKEND_X86) {
    for (;;) {
      tr_x86_vm vm;
      uint64_t failed_idx = 0;
      vm_fill(s, &vm);
      int64_t r = tcalc_x86_decide_guards(&vm, &xg, 1, &failed_idx);
      vm_sync(s, &vm);
      if (vm_handle_grow(s, r)) continue;
      if (r == TC_X86_BUDGET) {
        s->budget_hit = true;
        return 0;
      }
      if (r == TC_X86_NEEDS_HOST) return guard_entailed_c(v, g, gx, a, b);
      return (int)r;
    }
  }
  /* TR_BACKEND_CHECKED */
  uint64_t saved_fuel = s->fuel;
  bool saved_hit = s->budget_hit;
  int64_t xr = 0;
  for (;;) {
    tr_x86_vm vm;
    uint64_t failed_idx = 0;
    vm_fill(s, &vm);
    xr = tcalc_x86_decide_guards(&vm, &xg, 1, &failed_idx);
    vm_sync(s, &vm);
    if (vm_handle_grow(s, xr)) continue;
    if (xr == TC_X86_BUDGET) s->budget_hit = true;
    break;
  }
  if (xr == TC_X86_NEEDS_HOST) {
    s->fuel = saved_fuel;
    s->budget_hit = saved_hit;
    return guard_entailed_c(v, g, gx, a, b);
  }
  bool x_hit = s->budget_hit;
  s->fuel = saved_fuel;
  s->budget_hit = saved_hit;
  int cr = guard_entailed_c(v, g, gx, a, b);
  bool c_hit = s->budget_hit;
  if (c_hit != x_hit || (!c_hit && cr != (int)xr)) {
    fprintf(stderr, "tcalc_ref CHECKED MISMATCH in guard(kind=%d): C=(%d,hit=%d) x86=(%lld,hit=%d)\n",
            (int)g->kind, cr, c_hit, (long long)xr, x_hit);
    abort();
  }
  return cr;
#endif
}

tr_ctx *tr_view_ctx(const tr_view *v) { return v->s->ctx; }
static tr_term view_open(tr_view *v, tr_term t, bool *ok) {
  *ok = true;
  return open_term(v->s, &v->o, t, ok);
}
tr_term tr_view_resolve(tr_view *v, tr_term t) {
  bool ok;
  tr_term r = view_open(v, t, &ok);
  return ok ? resolve_in(v->s, r) : TR_NONE;
}
bool tr_view_ground(tr_view *v, tr_term t) {
  tr_term r = tr_view_resolve(v, t);
  return r != TR_NONE && !(ND(v->s->ctx, r)->flags & TR_FLAG_OPEN);
}
bool tr_view_same(tr_view *v, tr_term a, tr_term b) {
  bool oka, okb;
  tr_term x = view_open(v, a, &oka), y = view_open(v, b, &okb);
  return oka && okb && same(v->s, x, y);
}
bool tr_view_possible(tr_view *v, tr_term a, tr_term b) {
  bool oka, okb;
  tr_term x = view_open(v, a, &oka), y = view_open(v, b, &okb);
  return oka && okb && possible(v->s, x, y);
}
bool tr_view_code(tr_view *v, tr_term t, int64_t *value) {
  tr_term r = tr_view_resolve(v, t);
  if (r == TR_NONE || ND(v->s->ctx, r)->kind != TR_CODE) return false;
  *value = (int64_t)ND(v->s->ctx, r)->val;
  return true;
}
tr_occ tr_view_next_present(tr_view *v, tr_occ after, tr_term *label) {
  tr_state *s = v->s;
  uint32_t i = after ? find_slot(s, after) : s->first;
  if (after && i != TR_NIL) i = s->sl[i].next;
  if (i == TR_NIL) return 0;
  if (label) *label = view_label(v, i);
  return s->sl[i].id;
}

/* ============================================================================================
 * The Fire Transition Rule: Shapes, Fits, Permissions, Solvable, Entails, Atomic Publication.
 * ========================================================================================== */

static tr_verdict refuse(tr_result *r, tr_reason why, size_t guard) {
  r->verdict = TR_REFUSED;
  r->reason = why;
  r->guard = guard;
  return TR_REFUSED;
}

static bool guard_opens_a(tr_guard_kind k) {
  return k == TR_G_EQUAL || k == TR_G_ABSENT || k == TR_G_COUNT || k == TR_G_ANY ||
         k == TR_G_DIFFERENT || k == TR_G_LESS || k == TR_G_LE || k == TR_G_COLLECT;
}

static bool guard_opens_b(tr_guard_kind k) {
  return k == TR_G_EQUAL || k == TR_G_DIFFERENT || k == TR_G_LESS || k == TR_G_LE;
}

static bool guard_needs_observe(tr_guard_kind k) {
  return k == TR_G_ABSENT || k == TR_G_COUNT || k == TR_G_ANY || k == TR_G_COLLECT ||
         k == TR_G_QUERY || k == TR_G_AGGREGATE || k == TR_G_BEST;
}

/* Within one firing, explicit requests reserve their identities before any
 * automatic allocation, even if they occur later in the make list. */
static bool plan_make_ids(const tr_state *s, const tr_firing *f, tr_occ *planned,
                          tr_occ *next) {
  u64map reserved = {0};
  const bool indexed = f->nmakes > 8;
  if (indexed) {
    for (size_t i = 0; i < f->nmakes; ++i)
      if (f->makes[i].id) u64map_put(&reserved, f->makes[i].id, 1);
  }
  *next = s->next_id;
  for (size_t i = 0; i < f->nmakes; ++i) {
    tr_occ id = f->makes[i].id;
    if (!id) {
      id = *next;
      for (;;) {
        if (id == TOMB) {
          u64map_free(&reserved);
          return false;
        }
        bool taken = indexed && u64map_find(&reserved, id) != SIZE_MAX;
        if (!indexed)
          for (size_t j = i + 1; !taken && j < f->nmakes; ++j)
            taken = f->makes[j].id == id;
        if (!taken && (!s->enforce_born || !tr_state_was_born(s, id))) break;
        ++id;
      }
    }
    planned[i] = id;
    if (id >= *next) *next = id + 1;
  }
  u64map_free(&reserved);
  return true;
}

static bool ho_bsearch_u64_c(const uint64_t *arr, size_t n, uint64_t target) {
  size_t lo = 0, hi = n;
  while (lo < hi) {
    size_t mid = lo + (hi - lo) / 2;
    if (arr[mid] == target) return true;
    if (arr[mid] < target) lo = mid + 1;
    else hi = mid;
  }
  return false;
}

static int ho_guard_scan_c(tr_state *s, tr_guard_kind kind, uint32_t space, tr_term pat,
                           size_t number, const uint64_t *seen, size_t nseen,
                           const tr_term *slot_opened, size_t nsl) {
  if (kind == TR_G_COLLECT && number > 0 && !seen) return TC_X86_FALSE;
  bool undet = false;
  size_t def_cnt = 0;
  for (uint32_t cur = s->first; cur != TR_NIL; cur = s->sl[cur].next) {
    if (!fuel_tick(s)) return TC_X86_BUDGET;
    if (!space_matches(space, s->sl[cur].space)) continue;
    if (s->sl[cur].schema) {
      if (kind == TR_G_ANY) continue;
      if (!slot_opened || cur >= nsl || !slot_opened[cur]) return TC_X86_NEEDS_HOST;
      int pos = ho_possible_c(s, pat, slot_opened[cur]);
      if (pos < 0) return pos;
      if (pos == TC_X86_TRUE) undet = true;
      continue;
    }
    int sm = ho_same_rec_c(s, pat, s->sl[cur].label, 0);
    if (sm < 0) return sm;
    if (sm == TC_X86_TRUE) {
      if (kind == TR_G_ANY) return TC_X86_TRUE;
      if (kind == TR_G_NONE) return TC_X86_FALSE;
      if (kind == TR_G_COLLECT && !ho_bsearch_u64_c(seen, nseen, s->sl[cur].id))
        return TC_X86_FALSE;
      def_cnt++;
    } else if (kind != TR_G_ANY) {
      int pos = ho_possible_c(s, pat, s->sl[cur].label);
      if (pos < 0) return pos;
      if (pos == TC_X86_TRUE) return TC_X86_FALSE;
    }
  }
  if (kind == TR_G_ANY) return TC_X86_FALSE;
  if (undet) return TC_X86_UNDETERMINED;
  if (kind == TR_G_NONE) return def_cnt == 0 ? TC_X86_TRUE : TC_X86_FALSE;
  return def_cnt == number ? TC_X86_TRUE : TC_X86_FALSE;
}

static int ho_decide_guards_c(tr_state *s, const tr_guard *guards, const tr_guard_ext *gexts,
                              const tr_term *ga, const tr_term *gb,
                              const tr_term *ga_wild, const uint32_t *ga_wild_sym, size_t nguards,
                              const uint64_t *const *seen_sorted, const size_t *seen_counts,
                              const tr_term *const *bag_opened, const size_t *bag_counts,
                              const tr_term *slot_opened, size_t nsl, uint64_t *out_failed) {
  bool undet = false;
  for (size_t i = 0; i < nguards; i++) {
    tr_guard_kind k = guards[i].kind;
    const tr_guard_ext *gx = gexts ? &gexts[i] : NULL;
    uint32_t sp = gx ? gx->space : TR_SPACE_DEFAULT;
    int r = TC_X86_NEEDS_HOST;
    if (k == TR_G_EQUAL) {
      r = ho_same_rec_c(s, ga[i], gb[i], 0);
    } else if (k == TR_G_DIFFERENT) {
      int pos = ho_possible_c(s, ga[i], gb[i]);
      if (pos < 0) return pos;
      r = (pos == TC_X86_TRUE) ? TC_X86_FALSE : TC_X86_TRUE;
    } else if (k == TR_G_LESS || k == TR_G_LE) {
      int64_t va = 0, vb = 0;
      int ra = eval_arith_c(s, ga[i], &va);
      if (ra != 1) r = ra;
      else {
        int rb = eval_arith_c(s, gb[i], &vb);
        if (rb != 1) r = rb;
        else r = (k == TR_G_LESS ? (va < vb) : (va <= vb)) ? TC_X86_TRUE : TC_X86_FALSE;
      }
    } else if (k == TR_G_NONE || k == TR_G_COUNT || k == TR_G_ANY || k == TR_G_COLLECT) {
      size_t num = (k == TR_G_COLLECT) ? seen_counts[i] : guards[i].number;
      const uint64_t *arr = (k == TR_G_COLLECT) ? seen_sorted[i] : NULL;
      r = ho_guard_scan_c(s, k, sp, ga[i], num, arr, num, slot_opened, nsl);
    } else if (guard_is_m3_declarative(&guards[i], gx)) {
      r = m3_decide_query_guard_c(s, &guards[i], gx, ga[i],
                                  ga_wild ? ga_wild[i] : ga[i],
                                  ga_wild_sym ? ga_wild_sym[i] : TR_NIL,
                                  seen_sorted ? seen_sorted[i] : NULL,
                                  seen_counts ? seen_counts[i] : 0,
                                  bag_opened ? bag_opened[i] : NULL,
                                  bag_counts ? bag_counts[i] : 0,
                                  slot_opened, nsl, true);
    }
    if (r == TC_X86_TRUE) continue;
    if (r == TC_X86_FALSE) {
      if (out_failed) *out_failed = i;
      return TC_X86_STEP_GUARD_FAIL;
    }
    if (r == TC_X86_UNDETERMINED) {
      undet = true;
      continue;
    }
    return r;
  }
  return undet ? TC_X86_UNDETERMINED : TC_X86_TRUE;
}

static int ho_decide_step_c(tr_state *s, const tr_term *pat, const tr_term *lab, size_t nuse,
                            const tr_term *tells, size_t ntells,
                            const tr_eq *apart, size_t napart,
                            const tr_guard *guards, const tr_guard_ext *gexts,
                            const tr_term *ga, const tr_term *gb,
                            const tr_term *ga_wild, const uint32_t *ga_wild_sym, size_t nguards,
                            const uint64_t *const *seen_sorted, const size_t *seen_counts,
                            const tr_term *const *bag_opened, const size_t *bag_counts,
                            tr_ask_cut cut, const tr_term *slot_opened, size_t nsl,
                            uint64_t *out_failed) {
  size_t entry_mark = s->ntrail;
  uint32_t entry_ho_top = s->ho_top;
  uint64_t entry_fuel = s->fuel;
  if (cut == TR_ASK_AFTER_TELLS) {
    s->told = apart;
    s->ntold = napart;
  } else {
    s->told = NULL;
    s->ntold = 0;
  }
  int rc = TC_X86_TRUE;
  for (size_t i = 0; i < nuse; i++) {
    rc = ho_unify_c(s, pat[i], lab[i]);
    if (rc != TC_X86_TRUE) goto abort_step;
  }
  if (cut == TR_ASK_AFTER_TELLS) {
    for (size_t i = 0; i < ntells; i++) {
      rc = ho_unify_c(s, tells[2 * i], tells[2 * i + 1]);
      if (rc != TC_X86_TRUE) goto abort_step;
    }
    rc = ho_separated_c(s);
    if (rc != TC_X86_TRUE) goto abort_step;
    rc = ho_decide_guards_c(s, guards, gexts, ga, gb, ga_wild, ga_wild_sym, nguards,
                            seen_sorted, seen_counts, bag_opened, bag_counts,
                            slot_opened, nsl, out_failed);
    if (rc != TC_X86_TRUE) goto abort_step;
  } else {
    rc = ho_separated_c(s);
    if (rc != TC_X86_TRUE) goto abort_step;
    rc = ho_decide_guards_c(s, guards, gexts, ga, gb, ga_wild, ga_wild_sym, nguards,
                            seen_sorted, seen_counts, bag_opened, bag_counts,
                            slot_opened, nsl, out_failed);
    if (rc != TC_X86_TRUE) goto abort_step;
    s->told = apart;
    s->ntold = napart;
    for (size_t i = 0; i < ntells; i++) {
      rc = ho_unify_c(s, tells[2 * i], tells[2 * i + 1]);
      if (rc != TC_X86_TRUE) goto abort_step;
    }
    rc = ho_separated_c(s);
    if (rc != TC_X86_TRUE) goto abort_step;
  }
  s->told = NULL;
  s->ntold = 0;
  return TC_X86_TRUE;
abort_step:
  s->told = NULL;
  s->ntold = 0;
  undo(s, entry_mark);
  s->ho_top = entry_ho_top;
  if (rc == TC_X86_BUDGET) s->budget_hit = true;
  if (rc <= -3 && rc != TC_X86_STEP_GUARD_FAIL) s->fuel = entry_fuel;
  return rc;
}

#if TCALC_HAVE_X86
static int64_t run_x86_substep(tr_state *s, const tr_x86_ext_step *sub, bool ho_needed,
                               bool has_levels, const tr_term *slot_opened, size_t slot_opened_n,
                               uint64_t *out_failed) {
  size_t sub_nwtrail = s->nwtrail, sub_nds = s->nds, sub_live_ds = s->live_ds, sub_nws = s->nws;
  uint32_t sub_ho_top = s->ho_top;
  uint64_t sub_fuel = s->fuel;
  if (ho_needed) {
    if (!tcalc_x86_ho_decide_step) return TC_X86_NEEDS_HOST;
    for (;;) {
      tr_x86_ho_vm ho_vm;
      ho_vm_fill(s, &ho_vm, has_levels, slot_opened, slot_opened_n);
      int64_t rc = tcalc_x86_ho_decide_step(&ho_vm, sub, out_failed);
      ho_vm_sync(s, &ho_vm);
      if (ho_handle_grow(s, rc)) {
        s->ho_top = sub_ho_top;
        s->fuel = sub_fuel;
        continue;
      }
      return rc;
    }
  } else {
    for (;;) {
      tr_x86_vm vm;
      tr_x86_ext_vm ext_vm;
      vm_fill(s, &vm);
      vm_ext_fill(s, &ext_vm, slot_opened, slot_opened_n);
      int64_t rc = tcalc_x86_decide_step_ext(&vm, &ext_vm, sub, out_failed);
      vm_sync(s, &vm);
      vm_ext_sync(s, &ext_vm);
      if (vm_ext_handle_grow(s, rc)) {
        unwind_temp_watches(s, sub_nwtrail, sub_nds, sub_live_ds, sub_nws);
        s->fuel = sub_fuel;
        continue;
      }
      return rc;
    }
  }
}

static int64_t call_x86_m3_step(tr_state *s, const tr_term *pat, const tr_term *lab, size_t nuse,
                                const tr_term *tells, size_t ntells,
                                const tr_eq *apart, size_t napart,
                                const tr_guard *guards, const tr_guard_ext *gexts,
                                const tr_x86_ext_guard *xg,
                                const tr_term *ga, const tr_term *ga_wild,
                                const uint32_t *ga_wild_sym, size_t nguards,
                                const uint64_t *const *seen_sorted, const size_t *seen_counts,
                                const tr_term *const *bag_opened, const size_t *bag_counts,
                                tr_ask_cut cut, bool ho_needed, bool has_levels,
                                const tr_term *slot_opened, size_t slot_opened_n,
                                size_t base_nwtrail, size_t base_nds, size_t base_live_ds,
                                size_t base_nws, uint32_t ho_base_top, uint64_t *out_failed) {
  int64_t rc = TC_X86_TRUE;
  if (cut == TR_ASK_AFTER_TELLS) {
    tr_x86_ext_step pre = {pat, lab, tells, NULL, apart, nuse, ntells, 0, napart,
                           (uint32_t)TR_ASK_AFTER_TELLS, 0};
    rc = run_x86_substep(s, &pre, ho_needed, has_levels, slot_opened, slot_opened_n, out_failed);
    if (rc != TC_X86_TRUE) goto fail;
  } else {
    tr_x86_ext_step pre = {pat, lab, NULL, NULL, NULL, nuse, 0, 0, 0,
                           (uint32_t)TR_ASK_AFTER_TELLS, 0};
    rc = run_x86_substep(s, &pre, ho_needed, has_levels, slot_opened, slot_opened_n, out_failed);
    if (rc != TC_X86_TRUE) goto fail;
  }

  bool undet = false;
  s->told = (cut == TR_ASK_AFTER_TELLS && ho_needed) ? apart : NULL;
  s->ntold = (cut == TR_ASK_AFTER_TELLS && ho_needed) ? napart : 0;
  for (size_t i = 0; i < nguards; i++) {
    const tr_guard *g = &guards[i];
    const tr_guard_ext *gx = gexts ? &gexts[i] : NULL;
    int64_t gr = TC_X86_NEEDS_HOST;
    if (guard_is_m3_declarative(g, gx)) {
      gr = call_x86_m3_guard(s, g, gx, ga[i],
                             ga_wild ? ga_wild[i] : ga[i],
                             ga_wild_sym ? ga_wild_sym[i] : TR_NIL,
                             seen_sorted ? seen_sorted[i] : NULL,
                             seen_counts ? seen_counts[i] : 0,
                             bag_opened ? bag_opened[i] : NULL,
                             bag_counts ? bag_counts[i] : 0,
                             slot_opened, slot_opened_n, ho_needed, has_levels);
    } else if (ho_needed) {
      uint64_t dummy_f = 0;
      tr_x86_ext_step gstep = {NULL, NULL, NULL, &xg[i],
                               (cut == TR_ASK_AFTER_TELLS) ? apart : NULL,
                               0, 0, 1, (cut == TR_ASK_AFTER_TELLS) ? napart : 0,
                               (uint32_t)TR_ASK_AFTER_TELLS, 0};
      gr = run_x86_substep(s, &gstep, true, has_levels, slot_opened, slot_opened_n, &dummy_f);
      if (gr == TC_X86_STEP_GUARD_FAIL) gr = TC_X86_FALSE;
    } else {
      uint64_t dummy_f = 0;
      uint64_t saved_f = s->fuel;
      for (;;) {
        tr_x86_vm vm;
        tr_x86_ext_vm ext_vm;
        vm_fill(s, &vm);
        vm_ext_fill(s, &ext_vm, slot_opened, slot_opened_n);
        gr = tcalc_x86_decide_guards_ext(&vm, &ext_vm, &xg[i], 1, &dummy_f);
        vm_sync(s, &vm);
        vm_ext_sync(s, &ext_vm);
        if (vm_ext_handle_grow(s, gr)) {
          s->fuel = saved_f;
          continue;
        }
        break;
      }
    }
    if (gr == TC_X86_TRUE) continue;
    if (gr == TC_X86_FALSE) {
      if (out_failed) *out_failed = i;
      rc = TC_X86_STEP_GUARD_FAIL;
      goto fail;
    }
    if (gr == TC_X86_UNDETERMINED) {
      undet = true;
      continue;
    }
    rc = gr;
    goto fail;
  }
  s->told = NULL;
  s->ntold = 0;
  if (undet) {
    rc = TC_X86_UNDETERMINED;
    goto fail;
  }

  if (cut == TR_ASK_BEFORE_TELLS && (ntells > 0 || napart > 0)) {
    tr_x86_ext_step post = {NULL, NULL, tells, NULL, apart, 0, ntells, 0, napart,
                            (uint32_t)TR_ASK_AFTER_TELLS, 0};
    rc = run_x86_substep(s, &post, ho_needed, has_levels, slot_opened, slot_opened_n, out_failed);
    if (rc != TC_X86_TRUE) goto fail;
  }
  return TC_X86_TRUE;

fail:
  s->told = NULL;
  s->ntold = 0;
  undo(s, 0);
  unwind_temp_watches(s, base_nwtrail, base_nds, base_live_ds, base_nws);
  s->ho_top = ho_base_top;
  return rc;
}
#endif

static tr_verdict decide(tr_state *s, const tr_firing *f, const tr_firing_ext *ext, tr_result *r, bool commit) {
  size_t nuse = f->ntakes + f->nreads;
  size_t nterms = 2 * nuse + f->nmakes + 2 * f->ntells + 2 * f->nguards;
  tr_term block_stk[33];
  uint32_t at_stk[17];
  tr_eq apart_stk[17];
  tr_occ make_ids_stk[16];
  tr_occ *make_ids = make_ids_stk, next_id = s->next_id;
  uint32_t promote_stk[65];
  tr_term *block = nterms < 33 ? block_stk : xrealloc(NULL, (nterms + 1) * sizeof *block);
  memset(block, 0, (nterms + 1) * sizeof *block);
  uint32_t *at = nuse < 17 ? at_stk : xrealloc(NULL, (nuse + 1) * sizeof *at);
  tr_eq *apart = f->napart < 17 ? apart_stk : xrealloc(NULL, (f->napart + 1) * sizeof *apart);
  uint32_t *promote = NULL;
  tr_term **m3_bags = NULL;
  size_t *m3_bag_counts = NULL;
  tr_term *pat = block, *lab = pat + nuse, *made = lab + nuse, *tells = made + f->nmakes;
  tr_term *ga = tells + 2 * f->ntells, *gb = ga + f->nguards;
  u64map ids = {0};
  r->verdict = TR_REFUSED;
  r->reason = TR_OK;
  r->guard = 0;
  r->decision_route = TR_DECISION_NOT_RUN;
  tr_verdict out = TR_REFUSED;

  s->has_fuel = ext ? ext->has_budget : false;
  s->fuel = ext ? ext->budget : 0;
  s->last_fuel_remaining = s->fuel;
  s->budget_hit = false;
  size_t base_nwtrail = s->nwtrail;
  size_t base_nds = s->nds;
  size_t base_live_ds = s->live_ds;
  size_t base_nws = s->nws;
  s->sep_mark = 0;

  bool ok = (uint64_t)s->nnames + f->fresh <= UINT32_MAX && f->locals < TR_LOCAL_BIT;
  opening o = {f->locals, s->nnames, f->fresh, 0};
  uint64_t top = f->locals;
  bool firing_has_levels = false;
  bool fresh_levels_installed = false;

  /* ---- 1. Shapes ---- */
  if (f->ntakes <= 8) {
    for (size_t i = 0; ok && i < f->ntakes; i++) {
      tr_occ id = f->takes[i].occ;
      if (!id) { ok = false; break; }
      for (size_t j = 0; j < i; j++)
        if (f->takes[j].occ == id) { ok = false; break; }
    }
  } else {
    for (size_t i = 0; ok && i < f->ntakes; i++) {
      if (!f->takes[i].occ || u64map_find(&ids, f->takes[i].occ) != SIZE_MAX) ok = false;
      else u64map_put(&ids, f->takes[i].occ, 1);
    }
    u64map_free(&ids);
    ids = (u64map){0};
  }
  if (f->nmakes <= 8) {
    for (size_t i = 0; ok && i < f->nmakes; i++) {
      tr_occ id = f->makes[i].id;
      if (id == TOMB) ok = false;
      else if (id) {
        for (size_t j = 0; j < i; j++)
          if (f->makes[j].id == id) { ok = false; break; }
      }
      if (ok) {
        opening om = o;
        om.keep_locals = f->makes[i].schema_locals;
        made[i] = open_term(s, &om, f->makes[i].label, &ok);
      }
    }
  } else {
    for (size_t i = 0; ok && i < f->nmakes; i++) {
      tr_occ id = f->makes[i].id;
      if (id == TOMB || (id && u64map_find(&ids, id) != SIZE_MAX)) ok = false;
      else if (id) u64map_put(&ids, id, 1);
      opening om = o;
      om.keep_locals = f->makes[i].schema_locals;
      made[i] = open_term(s, &om, f->makes[i].label, &ok);
    }
    u64map_free(&ids);
    ids = (u64map){0};
  }
  for (size_t i = 0; ok && i < nuse; i++)
    pat[i] = open_term(s, &o, i < f->ntakes ? f->takes[i].pattern : f->reads[i - f->ntakes].pattern, &ok);
  for (size_t i = 0; ok && i < f->ntells; i++) {
    tells[2 * i] = open_term(s, &o, f->tells[i].left, &ok);
    tells[2 * i + 1] = open_term(s, &o, f->tells[i].right, &ok);
  }
  for (size_t i = 0; ok && i < f->nguards; i++) {
    const tr_guard *g = &f->guards[i];
    const tr_guard_ext *gx = (ext && ext->guards) ? &ext->guards[i] : NULL;
    bool is_m3 = guard_is_m3_declarative(g, gx);
    if (guard_opens_a(g->kind) || is_m3) ga[i] = open_term(s, &o, g->a, &ok);
    if (guard_opens_b(g->kind)) gb[i] = open_term(s, &o, g->b, &ok);
    if (ok && is_m3 && g->kind == TR_G_AGGREGATE && gx->agg_kind == TR_AGG_BAG) {
      if (gx->agg_nbag > 0 && !gx->agg_bag) {
        ok = false;
      } else if (gx->agg_nbag > 0) {
        if (!m3_bags) {
          m3_bags = xrealloc(NULL, f->nguards * sizeof *m3_bags);
          m3_bag_counts = xrealloc(NULL, f->nguards * sizeof *m3_bag_counts);
          memset(m3_bags, 0, f->nguards * sizeof *m3_bags);
          memset(m3_bag_counts, 0, f->nguards * sizeof *m3_bag_counts);
        }
        m3_bags[i] = xrealloc(NULL, gx->agg_nbag * sizeof *m3_bags[i]);
        m3_bag_counts[i] = gx->agg_nbag;
        for (size_t j = 0; ok && j < gx->agg_nbag; j++)
          m3_bags[i][j] = open_term(s, &o, gx->agg_bag[j], &ok);
      }
    }
  }
  for (size_t i = 0; ok && i < f->napart; i++) {
    apart[i].left = open_term(s, &o, f->apart[i].left, &ok);
    apart[i].right = open_term(s, &o, f->apart[i].right, &ok);
  }
  bool eq_needed = s->rational_enabled || s->neq_bubbles > 0;
  if (ok) {
    ensure_env(s, top);
    if (eq_needed && f->napart > 0 && s->neq_bubbles > 0) eq_cc_close_c(s);
    for (size_t i = 0; ok && i < f->napart; i++) {
      if (s->backend == TR_BACKEND_VERICORE &&
          (s->normalize
#if TCALC_HAVE_X86
           || (eq_needed && (!tcalc_x86_eq_same_rational || !tcalc_x86_eq_cc_close))
           || (!eq_needed && ho_needed_for_pair(s, apart[i].left, apart[i].right) && !tcalc_x86_ho_same)
#else
           || true
#endif
          )) {
        r->verdict = out = TR_NO_VERDICT;
        r->decision_route = TR_DECISION_VERICORE_DECLINED;
        goto done;
      }
      bool eq = false;
      if (eq_needed) {
#if TCALC_HAVE_X86
        if (s->backend == TR_BACKEND_X86 || s->backend == TR_BACKEND_VERICORE) {
          int64_t xr = call_x86_eq_same(s, apart[i].left, apart[i].right);
          if (xr == TC_X86_BUDGET) goto budget_out;
          if (xr == TC_X86_NEEDS_HOST && s->backend == TR_BACKEND_VERICORE) {
            r->verdict = out = TR_NO_VERDICT;
            r->decision_route = TR_DECISION_VERICORE_DECLINED;
            goto done;
          }
          eq = (xr == TC_X86_TRUE);
        } else if (s->backend == TR_BACKEND_CHECKED) {
          uint64_t saved_fuel = s->fuel;
          bool saved_hit = s->budget_hit;
          int64_t xr = call_x86_eq_same(s, apart[i].left, apart[i].right);
          s->fuel = saved_fuel;
          s->budget_hit = saved_hit;
          int cr = eq_same_rational_c(s, apart[i].left, apart[i].right);
          if (xr != TC_X86_NEEDS_HOST && cr != xr) {
            fprintf(stderr, "tcalc_ref CHECKED MISMATCH in eq_same_rational: C=%d x86=%lld\n",
                    cr, (long long)xr);
            abort();
          }
          if (cr == TC_X86_BUDGET) goto budget_out;
          eq = (cr == TC_X86_TRUE);
        } else {
          int cr = eq_same_rational_c(s, apart[i].left, apart[i].right);
          if (cr == TC_X86_BUDGET) goto budget_out;
          eq = (cr == TC_X86_TRUE);
        }
#else
        int cr = eq_same_rational_c(s, apart[i].left, apart[i].right);
        if (cr == TC_X86_BUDGET) goto budget_out;
        eq = (cr == TC_X86_TRUE);
#endif
      } else {
        eq = same(s, apart[i].left, apart[i].right);
        if (s->budget_hit) goto budget_out;
      }
      ok = !eq;
    }
  }
  if (!ok) {
    refuse(r, TR_SHAPES, 0);
    goto done;
  }

  /* ---- 2. Fits & Born Identities ---- */
  bool allow_rot = ext && ext->allow_read_of_taken;
  if (f->ntakes <= 8) {
    for (size_t i = 0; ok && i < nuse; i++) {
      tr_occ id = i < f->ntakes ? f->takes[i].occ : f->reads[i - f->ntakes].occ;
      at[i] = find_slot(s, id);
      if (at[i] == TR_NIL) ok = false;
      else if (!allow_rot && i >= f->ntakes) {
        for (size_t j = 0; j < f->ntakes; j++)
          if (f->takes[j].occ == id) { ok = false; break; }
      }
    }
  } else {
    for (size_t i = 0; ok && i < nuse; i++) {
      tr_occ id = i < f->ntakes ? f->takes[i].occ : f->reads[i - f->ntakes].occ;
      at[i] = find_slot(s, id);
      if (at[i] == TR_NIL) ok = false;
      else if (!allow_rot && i < f->ntakes) u64map_put(&ids, id, 1);
      else if (!allow_rot && u64map_find(&ids, id) != SIZE_MAX) ok = false;
    }
  }
  for (size_t i = 0; ok && i < f->nmakes; i++) {
    tr_occ id = f->makes[i].id;
    if (id && (find_slot(s, id) != TR_NIL || (s->enforce_born && tr_state_was_born(s, id))))
      ok = false;
  }
  if (!ok) {
    refuse(r, TR_FITS, 0);
    goto done;
  }
  if (f->nmakes > sizeof make_ids_stk / sizeof *make_ids_stk)
    make_ids = xrealloc(NULL, f->nmakes * sizeof *make_ids);
  if (f->nmakes && !plan_make_ids(s, f, make_ids, &next_id)) {
    r->verdict = out = TR_NO_VERDICT;
    goto done;
  }

  /* ---- 3. Named-Space Permissions & Write Tickets (C.11) ---- */
  if (ext && ext->rights) {
    for (size_t i = 0; i < f->ntakes; i++) {
      tr_perm p = ext->rights(s->sl[at[i]].space, ext->rights_env);
      if (!p.receive) {
        refuse(r, TR_PERMISSIONS, 0);
        goto done;
      }
    }
    for (size_t i = f->ntakes; i < nuse; i++) {
      tr_perm p = ext->rights(s->sl[at[i]].space, ext->rights_env);
      if (!p.peek) {
        refuse(r, TR_PERMISSIONS, 0);
        goto done;
      }
    }
    for (size_t i = 0; i < f->nmakes; i++) {
      uint32_t sp = ext->make_spaces ? ext->make_spaces[i] : TR_SPACE_DEFAULT;
      tr_perm p = ext->rights(sp, ext->rights_env);
      if (!p.send) {
        refuse(r, TR_PERMISSIONS, 0);
        goto done;
      }
      if (p.has_tickets) {
        uint32_t cnt = 0;
        for (size_t j = 0; j < f->nmakes; j++) {
          uint32_t spj = ext->make_spaces ? ext->make_spaces[j] : TR_SPACE_DEFAULT;
          cnt += (spj == sp);
        }
        if (cnt > p.tickets) {
          refuse(r, TR_PERMISSIONS, 0);
          goto done;
        }
      }
    }
    for (size_t i = 0; i < f->nguards; i++) {
      uint32_t gsp = (ext->guards) ? ext->guards[i].space : TR_SPACE_DEFAULT;
      if (guard_needs_observe(f->guards[i].kind) && gsp != TR_SPACE_ANY) {
        tr_perm p = ext->rights(gsp, ext->rights_env);
        if (!p.observe) {
          refuse(r, TR_PERMISSIONS, i);
          goto done;
        }
      }
    }
  }

  /* ---- 4. Open stored schemas at distinct per-port scopes & install scope levels ---- */
  for (size_t i = 0; ok && i < nuse; i++) {
    const tr_slot *sl = &s->sl[at[i]];
    lab[i] = sl->label;
    if (sl->schema) {
      if (top + sl->schema > TR_LOCAL_BIT) ok = false;
      else {
        ensure_env(s, top + sl->schema);
        lab[i] = open_schema(s, sl->label, sl->schema, (uint32_t)top);
        top += sl->schema;
      }
    }
  }
  if (!ok) {
    refuse(r, TR_SHAPES, 0);
    goto done;
  }

  if (ext && ext->local_levels && f->locals > 0) {
    ensure_env(s, top);
    for (uint32_t i = 0; i < f->locals; i++) {
      s->local_level[i] = ext->local_levels[i];
      if (ext->local_levels[i] > 0) firing_has_levels = true;
    }
  }
  if (ext && ext->fresh_levels && f->fresh > 0) {
    ensure_names(s, (uint64_t)s->nnames + f->fresh);
    fresh_levels_installed = true;
    for (uint32_t j = 0; j < f->fresh; j++) {
      s->name_level[s->nnames + j] = ext->fresh_levels[j];
      if (ext->fresh_levels[j] > 0) firing_has_levels = true;
    }
  }

  /* ---- 5. Solvable & Entails (AfterTells vs BeforeTells cut) ---- */
  r->decision_route = TR_DECISION_HOST;
  uint32_t max_schema = 0;
  if (s->n_schema_slots > 0) {
    for (uint32_t si = s->first; si != TR_NIL; si = s->sl[si].next)
      if (s->sl[si].schema > max_schema) max_schema = s->sl[si].schema;
  }
  uint64_t ho_base_top_u64 = top + max_schema;
  if (ho_base_top_u64 > TR_LOCAL_BIT) ho_base_top_u64 = top;
  if (ho_base_top_u64 > 0) {
    ensure_env(s, ho_base_top_u64);
    uint32_t zfrom = (ext && ext->local_levels) ? f->locals : 0u;
    for (uint32_t i = zfrom; i < (uint32_t)ho_base_top_u64; i++) s->local_level[i] = 0u;
  }
  uint32_t ho_base_top = (uint32_t)ho_base_top_u64;
  s->ho_top = ho_base_top;

  uint8_t step_ho_flags = 0;
  for (size_t i = 0; i < nuse; i++) step_ho_flags |= ND(s->ctx, pat[i])->flags | ND(s->ctx, lab[i])->flags;
  for (size_t i = 0; i < 2 * f->ntells; i++) step_ho_flags |= ND(s->ctx, tells[i])->flags;
  for (size_t i = 0; i < f->napart; i++) step_ho_flags |= ND(s->ctx, apart[i].left)->flags | ND(s->ctx, apart[i].right)->flags;
  for (size_t i = 0; i < f->nguards; i++) {
    if (ga[i]) step_ho_flags |= ND(s->ctx, ga[i])->flags;
    if (gb[i]) step_ho_flags |= ND(s->ctx, gb[i])->flags;
    if (m3_bags && m3_bags[i])
      for (size_t j = 0; j < m3_bag_counts[i]; j++)
        step_ho_flags |= ND(s->ctx, m3_bags[i][j])->flags;
  }
  bool ho_needed = s->eta_enabled || s->pair_eta_enabled || s->has_any_levels ||
                   firing_has_levels || s->has_ho_terms ||
                   ((step_ho_flags & TR_FLAG_HAS_APPLY) != 0);
  s->firing_levels = firing_has_levels;
  if (ho_needed) ensure_ho_symbols(s->ctx, s->pair_eta_enabled);

  tr_ask_cut cut = ext ? ext->ask_cut : TR_ASK_AFTER_TELLS;
  bool use_told_ho = s->normalize || ho_needed;
  s->told = use_told_ho ? apart : NULL;
  s->ntold = use_told_ho ? f->napart : 0;
  tr_view v = {s, o, (uint32_t)top};
  bool undetermined = false;

  bool all_native = !s->normalize;
  bool any_schema_scan = false;
  bool has_m3_guards = false;
  for (size_t i = 0; i < f->nguards; i++) {
    const tr_guard *g = &f->guards[i];
    const tr_guard_ext *gx = (ext && ext->guards) ? &ext->guards[i] : NULL;
    tr_guard_kind k = g->kind;
    if (guard_is_m3_declarative(g, gx)) {
      has_m3_guards = true;
      any_schema_scan = true;
    } else if (!(k == TR_G_EQUAL || k == TR_G_NONE || k == TR_G_COUNT || k == TR_G_ANY ||
                 k == TR_G_DIFFERENT || k == TR_G_LESS || k == TR_G_LE || k == TR_G_COLLECT)) {
      all_native = false;
    } else if (k == TR_G_NONE || k == TR_G_COUNT || k == TR_G_COLLECT) {
      any_schema_scan = true;
    }
  }

  tr_term ga_wild_stk[16];
  uint32_t ga_wild_sym_stk[16];
  tr_term *ga_wild = NULL;
  uint32_t *ga_wild_sym = NULL;
  if (has_m3_guards && f->nguards > 0) {
    ga_wild = f->nguards <= 16 ? ga_wild_stk : xrealloc(NULL, f->nguards * sizeof *ga_wild);
    ga_wild_sym = f->nguards <= 16 ? ga_wild_sym_stk : xrealloc(NULL, f->nguards * sizeof *ga_wild_sym);
    uint32_t wsym = tr_symbol(s->ctx, "_", 0);
    uint32_t wild_next = ho_base_top;
    bool wild_ok = true;
    for (size_t i = 0; i < f->nguards; i++) {
      const tr_guard *g = &f->guards[i];
      const tr_guard_ext *gx = (ext && ext->guards) ? &ext->guards[i] : NULL;
      if (guard_is_m3_declarative(g, gx) && m3_has_wild_c(s->ctx, ga[i], wsym)) {
        ga_wild_sym[i] = wsym;
        ga_wild[i] = m3_inst_wild_c(s, ga[i], wsym, &wild_next, &wild_ok);
      } else {
        ga_wild_sym[i] = TR_NIL;
        ga_wild[i] = ga[i];
      }
    }
    ho_base_top = wild_next;
    s->ho_top = ho_base_top;
  }

  tr_term *slot_opened = NULL;
  size_t slot_opened_n = 0;
  if ((all_native || has_m3_guards) && any_schema_scan && max_schema > 0 && top + max_schema <= TR_LOCAL_BIT) {
    ensure_env(s, top + max_schema);
    slot_opened_n = s->nsl;
    slot_opened = xrealloc(NULL, slot_opened_n * sizeof *slot_opened);
    memset(slot_opened, 0, slot_opened_n * sizeof *slot_opened);
    for (uint32_t si = s->first; si != TR_NIL; si = s->sl[si].next)
      if (s->sl[si].schema)
        slot_opened[si] = open_schema(s, s->sl[si].label, s->sl[si].schema, (uint32_t)top);
  }

  uint64_t **ho_seen_sorted = NULL;
  size_t *ho_seen_counts = NULL;
  if ((all_native || has_m3_guards) && (ho_needed || eq_needed || has_m3_guards || s->backend != TR_BACKEND_C) && f->nguards > 0) {
    ho_seen_sorted = xrealloc(NULL, f->nguards * sizeof *ho_seen_sorted);
    ho_seen_counts = xrealloc(NULL, f->nguards * sizeof *ho_seen_counts);
    memset(ho_seen_sorted, 0, f->nguards * sizeof *ho_seen_sorted);
    memset(ho_seen_counts, 0, f->nguards * sizeof *ho_seen_counts);
    for (size_t i = 0; i < f->nguards; i++) {
      const tr_guard *g = &f->guards[i];
      const tr_guard_ext *gx = (ext && ext->guards) ? &ext->guards[i] : NULL;
      if (g->kind != TR_G_COLLECT && !(g->kind == TR_G_QUERY && guard_is_m3_declarative(g, gx))) continue;
      bool valid = (g->nseen == 0 || g->seen != NULL);
      for (size_t j = 0; valid && j < g->nseen; j++) {
        if (!g->seen[j] || g->seen[j] == TOMB) {
          valid = false;
          break;
        }
      }
      if (!valid) {
        ho_seen_sorted[i] = NULL;
        ho_seen_counts[i] = 1; /* non-zero count with NULL seen => immediate refusal */
      } else if (g->nseen == 0) {
        ho_seen_sorted[i] = NULL;
        ho_seen_counts[i] = 0;
      } else {
        uint64_t *sorted = xrealloc(NULL, g->nseen * sizeof *sorted);
        memcpy(sorted, g->seen, g->nseen * sizeof *sorted);
        qsort(sorted, g->nseen, sizeof *sorted, cmp_occ_u64);
        size_t nd = 0;
        for (size_t j = 0; j < g->nseen; j++)
          if (j == 0 || sorted[j] != sorted[j - 1]) sorted[nd++] = sorted[j];
        ho_seen_sorted[i] = sorted;
        ho_seen_counts[i] = nd;
      }
    }
  }

#if !TCALC_HAVE_X86
  if (s->backend == TR_BACKEND_VERICORE) {
    r->verdict = out = TR_NO_VERDICT;
    r->decision_route = TR_DECISION_VERICORE_DECLINED;
    goto phase5_free_and_done;
  }
#else
  /* Whole-step batched x86-64 Phase-5 path (core + M1 ext + M2 ho + M3 queries, lockstep CHECKED, strict VERICORE). */
  bool x86_step_ran = false;
  int64_t x_step_rc = TC_X86_NEEDS_HOST;
  uint64_t x_step_failed = 0;
  size_t x_step_ntrail = 0;
  tr_trail_entry *x_step_entries = NULL;
  tr_term *x_step_vals = NULL;
  tr_backend saved_backend_for_c = s->backend;

  if (s->backend == TR_BACKEND_VERICORE &&
      (!all_native || (ho_needed && !tcalc_x86_ho_decide_step) ||
       (eq_needed && (ho_needed || has_m3_guards || !tcalc_x86_eq_decide_step)) ||
       (has_m3_guards && !tcalc_x86_decide_query_guard))) {
    r->verdict = out = TR_NO_VERDICT;
    r->decision_route = TR_DECISION_VERICORE_DECLINED;
    goto phase5_free_and_done;
  }

  if (s->backend != TR_BACKEND_C && all_native) {
    tr_x86_ext_guard xg_stk[16];
    tr_x86_ext_guard *xg = f->nguards <= 16 ? xg_stk : xrealloc(NULL, f->nguards * sizeof *xg);
    for (size_t i = 0; i < f->nguards; i++) {
      const tr_guard *g = &f->guards[i];
      const tr_guard_ext *gx = (ext && ext->guards) ? &ext->guards[i] : NULL;
      xg[i].kind = (uint32_t)g->kind;
      xg[i].space = gx ? gx->space : TR_SPACE_DEFAULT;
      xg[i].a = ga[i];
      xg[i].b = gb[i];
      xg[i].number = (g->kind == TR_G_COLLECT) ? ho_seen_counts[i] : g->number;
      xg[i].bucket_idx = TR_NIL;
      xg[i].head_open = (g->kind == TR_G_NONE || g->kind == TR_G_COUNT ||
                         g->kind == TR_G_ANY || g->kind == TR_G_COLLECT)
                            ? TC_X86_HEAD_DYNAMIC
                            : 0u;
      xg[i].seen = (g->kind == TR_G_COLLECT) ? ho_seen_sorted[i] : NULL;
    }

    tr_x86_ext_step step = {pat, lab, tells, xg, apart, nuse, f->ntells, f->nguards, f->napart, (uint32_t)cut, 0};
    uint64_t saved_fuel_step = s->fuel;
    if (eq_needed && !ho_needed && !has_m3_guards) {
      x_step_rc = call_x86_eq_decide_step(s, &step, slot_opened, slot_opened_n, &x_step_failed);
    } else if (has_m3_guards) {
      x_step_rc = call_x86_m3_step(s, pat, lab, nuse, tells, f->ntells, apart, f->napart,
                                   f->guards, ext ? ext->guards : NULL, xg,
                                   ga, ga_wild, ga_wild_sym, f->nguards,
                                   (const uint64_t *const *)ho_seen_sorted, ho_seen_counts,
                                   (const tr_term *const *)m3_bags, m3_bag_counts,
                                   cut, ho_needed, s->has_any_levels || firing_has_levels,
                                   slot_opened, slot_opened_n,
                                   base_nwtrail, base_nds, base_live_ds, base_nws,
                                   ho_base_top, &x_step_failed);
    } else if (ho_needed) {
      if (tcalc_x86_ho_decide_step) {
        for (;;) {
          tr_x86_ho_vm ho_vm;
          ho_vm_fill(s, &ho_vm, s->has_any_levels || firing_has_levels, slot_opened, slot_opened_n);
          x_step_rc = tcalc_x86_ho_decide_step(&ho_vm, &step, &x_step_failed);
          ho_vm_sync(s, &ho_vm);
          if (ho_handle_grow(s, x_step_rc)) {
            s->ho_top = ho_base_top;
            continue;
          }
          break;
        }
      } else {
        x_step_rc = TC_X86_NEEDS_HOST;
      }
    } else {
      for (;;) {
        tr_x86_vm vm;
        tr_x86_ext_vm ext_vm;
        vm_fill(s, &vm);
        vm_ext_fill(s, &ext_vm, slot_opened, slot_opened_n);
        x_step_rc = tcalc_x86_decide_step_ext(&vm, &ext_vm, &step, &x_step_failed);
        vm_sync(s, &vm);
        vm_ext_sync(s, &ext_vm);
        if (vm_ext_handle_grow(s, x_step_rc)) {
          unwind_temp_watches(s, base_nwtrail, base_nds, base_live_ds, base_nws);
          continue;
        }
        break;
      }
    }
    if (xg != xg_stk) free(xg);

    if (x_step_rc != TC_X86_NEEDS_HOST) {
      if (x_step_rc != TC_X86_TRUE && x_step_rc != TC_X86_FALSE &&
          x_step_rc != TC_X86_BUDGET && x_step_rc != TC_X86_STEP_GUARD_FAIL &&
          x_step_rc != TC_X86_UNDETERMINED) {
        fprintf(stderr, "tcalc_ref: unexpected x86 decision status %lld\n", (long long)x_step_rc);
        abort();
      }
      if (s->backend == TR_BACKEND_X86 || s->backend == TR_BACKEND_VERICORE) {
        r->decision_route = (s->backend == TR_BACKEND_VERICORE) ? TR_DECISION_VERICORE : TR_DECISION_X86;
        if (x_step_rc == TC_X86_BUDGET) {
          for (size_t j = 0; j < f->nguards; j++) free(ho_seen_sorted ? ho_seen_sorted[j] : NULL);
          free(ho_seen_sorted); free(ho_seen_counts); free(slot_opened);
          if (ga_wild && ga_wild != ga_wild_stk) free(ga_wild);
          if (ga_wild_sym && ga_wild_sym != ga_wild_sym_stk) free(ga_wild_sym);
          goto budget_out;
        }
        if (x_step_rc == TC_X86_FALSE) {
          refuse(r, TR_UNSOLVABLE, 0);
          goto phase5_free_and_done;
        }
        if (x_step_rc == TC_X86_STEP_GUARD_FAIL) {
          refuse(r, TR_GUARD, (size_t)x_step_failed);
          goto phase5_free_and_done;
        }
        if (x_step_rc == TC_X86_UNDETERMINED) {
          r->verdict = out = TR_NO_VERDICT;
          goto phase5_free_and_done;
        }
        for (size_t j = 0; j < f->nguards; j++) free(ho_seen_sorted ? ho_seen_sorted[j] : NULL);
        free(ho_seen_sorted); free(ho_seen_counts); free(slot_opened);
        if (ga_wild && ga_wild != ga_wild_stk) free(ga_wild);
        if (ga_wild_sym && ga_wild_sym != ga_wild_sym_stk) free(ga_wild_sym);
        goto phase5_admitted;
      }
      /* TR_BACKEND_CHECKED: snapshot x86-64 step outcome + trail, rewind, run C11, compare! */
      x86_step_ran = true;
      x_step_ntrail = s->ntrail;
      if (x_step_rc == TC_X86_TRUE && x_step_ntrail) {
        x_step_entries = DUP(s->trail, x_step_ntrail);
        x_step_vals = xrealloc(NULL, x_step_ntrail * sizeof *x_step_vals);
        for (size_t i = 0; i < x_step_ntrail; i++) {
          uint32_t e = x_step_entries[i].slot;
          x_step_vals[i] = (e & TR_LOCAL_BIT) ? s->env[e & ~TR_LOCAL_BIT] : s->bind[e];
        }
      }
      undo(s, 0);
      unwind_temp_watches(s, base_nwtrail, base_nds, base_live_ds, base_nws);
      s->ho_top = ho_base_top;
      s->fuel = saved_fuel_step;
      s->budget_hit = false;
      s->backend = TR_BACKEND_C; /* compare cleanly against pure C11 Phase 5 */
    } else {
      unwind_temp_watches(s, base_nwtrail, base_nds, base_live_ds, base_nws);
      s->ho_top = ho_base_top;
      if (s->backend == TR_BACKEND_VERICORE) {
        r->verdict = out = TR_NO_VERDICT;
        r->decision_route = TR_DECISION_VERICORE_DECLINED;
        goto phase5_free_and_done;
      }
      r->decision_route = TR_DECISION_HOST_RESUME;
    }
  }
#endif

  int c_step_rc = TC_X86_TRUE;
  uint64_t c_step_failed = 0;
  if (eq_needed && !ho_needed && !has_m3_guards && all_native) {
    eq_guard_desc cxg_stk[16];
    eq_guard_desc *cxg = f->nguards <= 16 ? cxg_stk : xrealloc(NULL, f->nguards * sizeof *cxg);
    for (size_t i = 0; i < f->nguards; i++) {
      const tr_guard *g = &f->guards[i];
      const tr_guard_ext *gx = (ext && ext->guards) ? &ext->guards[i] : NULL;
      cxg[i].kind = (uint32_t)g->kind;
      cxg[i].space = gx ? gx->space : TR_SPACE_DEFAULT;
      cxg[i].a = ga[i];
      cxg[i].b = gb[i];
      cxg[i].number = (g->kind == TR_G_COLLECT) ? ho_seen_counts[i] : g->number;
      cxg[i].seen = (g->kind == TR_G_COLLECT) ? ho_seen_sorted[i] : NULL;
    }
    c_step_rc = eq_decide_step_c(s, pat, lab, nuse, tells, f->ntells, apart, f->napart,
                                 cxg, f->nguards, cut, slot_opened, slot_opened_n, &c_step_failed);
    if (cxg != cxg_stk) free(cxg);
    if (c_step_rc == TC_X86_UNDETERMINED) {
      c_step_rc = TC_X86_TRUE;
      undetermined = true;
    }
    goto phase5_checked_end;
  }
  if (ho_needed && all_native) {
    c_step_rc = ho_decide_step_c(s, pat, lab, nuse, tells, f->ntells, apart, f->napart,
                                 f->guards, ext ? ext->guards : NULL, ga, gb,
                                 ga_wild, ga_wild_sym, f->nguards,
                                 (const uint64_t *const *)ho_seen_sorted, ho_seen_counts,
                                 (const tr_term *const *)m3_bags, m3_bag_counts,
                                 cut, slot_opened, slot_opened_n, &c_step_failed);
    if (c_step_rc == TC_X86_UNDETERMINED) {
      c_step_rc = TC_X86_TRUE;
      undetermined = true;
    }
    goto phase5_checked_end;
  }
  if (cut == TR_ASK_AFTER_TELLS && f->napart > 0 && !use_told_ho) {
    if (!activate_apart_watches(s, apart, f->napart)) {
      c_step_rc = TC_X86_FALSE;
      goto phase5_checked_end;
    }
  }
  for (size_t i = 0; ok && i < nuse; i++) {
    ok = unify(s, pat[i], lab[i]);
    if (s->budget_hit) {
      c_step_rc = TC_X86_BUDGET;
      goto phase5_checked_end;
    }
  }
  if (!ok) {
    c_step_rc = TC_X86_FALSE;
    goto phase5_checked_end;
  }

  if (cut == TR_ASK_BEFORE_TELLS) {
    s->told = NULL;
    s->ntold = 0;
    if (!separated_advance(s)) {
      c_step_rc = s->budget_hit ? TC_X86_BUDGET : TC_X86_FALSE;
      goto phase5_checked_end;
    }
    for (size_t i = 0; i < f->nguards; i++) {
      const tr_guard_ext *gx = (ext && ext->guards) ? &ext->guards[i] : NULL;
      int e;
      if (guard_is_m3_declarative(&f->guards[i], gx)) {
        int mr = m3_decide_query_guard_c(s, &f->guards[i], gx, ga[i],
                                         ga_wild ? ga_wild[i] : ga[i],
                                         ga_wild_sym ? ga_wild_sym[i] : TR_NIL,
                                         ho_seen_sorted ? ho_seen_sorted[i] : NULL,
                                         ho_seen_counts ? ho_seen_counts[i] : 0,
                                         m3_bags ? m3_bags[i] : NULL,
                                         m3_bag_counts ? m3_bag_counts[i] : 0,
                                         slot_opened, slot_opened_n, false);
        if (mr == TC_X86_BUDGET) {
          s->budget_hit = true;
          c_step_rc = TC_X86_BUDGET;
          goto phase5_checked_end;
        }
        e = (mr == TC_X86_TRUE) ? 1 : (mr == TC_X86_UNDETERMINED ? -1 : 0);
      } else {
        e = guard_entailed(&v, &f->guards[i], gx, ga[i], gb[i]);
      }
      if (s->budget_hit) {
        c_step_rc = TC_X86_BUDGET;
        goto phase5_checked_end;
      }
      if (e == 0) {
        c_step_rc = TC_X86_STEP_GUARD_FAIL;
        c_step_failed = i;
        goto phase5_checked_end;
      }
      undetermined |= e < 0;
    }
    if (undetermined) goto phase5_checked_end;
    if (use_told_ho) {
      s->told = apart;
      s->ntold = f->napart;
    } else if (f->napart > 0) {
      if (!activate_apart_watches(s, apart, f->napart)) {
        c_step_rc = TC_X86_FALSE;
        goto phase5_checked_end;
      }
    }
    for (size_t i = 0; ok && i < f->ntells; i++) {
      ok = unify(s, tells[2 * i], tells[2 * i + 1]);
      if (s->budget_hit) {
        c_step_rc = TC_X86_BUDGET;
        goto phase5_checked_end;
      }
    }
    if (!ok || !separated_advance(s)) {
      c_step_rc = s->budget_hit ? TC_X86_BUDGET : TC_X86_FALSE;
      goto phase5_checked_end;
    }
  } else {
    for (size_t i = 0; ok && i < f->ntells; i++) {
      ok = unify(s, tells[2 * i], tells[2 * i + 1]);
      if (s->budget_hit) {
        c_step_rc = TC_X86_BUDGET;
        goto phase5_checked_end;
      }
    }
    if (!ok || !separated_advance(s)) {
      c_step_rc = s->budget_hit ? TC_X86_BUDGET : TC_X86_FALSE;
      goto phase5_checked_end;
    }
    for (size_t i = 0; i < f->nguards; i++) {
      const tr_guard_ext *gx = (ext && ext->guards) ? &ext->guards[i] : NULL;
      int e;
      if (guard_is_m3_declarative(&f->guards[i], gx)) {
        int mr = m3_decide_query_guard_c(s, &f->guards[i], gx, ga[i],
                                         ga_wild ? ga_wild[i] : ga[i],
                                         ga_wild_sym ? ga_wild_sym[i] : TR_NIL,
                                         ho_seen_sorted ? ho_seen_sorted[i] : NULL,
                                         ho_seen_counts ? ho_seen_counts[i] : 0,
                                         m3_bags ? m3_bags[i] : NULL,
                                         m3_bag_counts ? m3_bag_counts[i] : 0,
                                         slot_opened, slot_opened_n, false);
        if (mr == TC_X86_BUDGET) {
          s->budget_hit = true;
          c_step_rc = TC_X86_BUDGET;
          goto phase5_checked_end;
        }
        e = (mr == TC_X86_TRUE) ? 1 : (mr == TC_X86_UNDETERMINED ? -1 : 0);
      } else {
        e = guard_entailed(&v, &f->guards[i], gx, ga[i], gb[i]);
      }
      if (s->budget_hit) {
        c_step_rc = TC_X86_BUDGET;
        goto phase5_checked_end;
      }
      if (e == 0) {
        c_step_rc = TC_X86_STEP_GUARD_FAIL;
        c_step_failed = i;
        goto phase5_checked_end;
      }
      undetermined |= e < 0;
    }
  }

phase5_checked_end:
  for (size_t j = 0; j < f->nguards; j++) free(ho_seen_sorted ? ho_seen_sorted[j] : NULL);
  free(ho_seen_sorted);
  free(ho_seen_counts);
  free(slot_opened);
  if (ga_wild && ga_wild != ga_wild_stk) free(ga_wild);
  if (ga_wild_sym && ga_wild_sym != ga_wild_sym_stk) free(ga_wild_sym);
  ho_seen_sorted = NULL;
  ho_seen_counts = NULL;
  slot_opened = NULL;
  ga_wild = NULL;
  ga_wild_sym = NULL;
#if TCALC_HAVE_X86
  s->backend = saved_backend_for_c;
  if (x86_step_ran) {
    int c_eff = (c_step_rc == TC_X86_TRUE && undetermined) ? TC_X86_UNDETERMINED : c_step_rc;
    bool match = (x_step_rc == c_eff);
    if (match && c_eff == TC_X86_STEP_GUARD_FAIL) match = (x_step_failed == c_step_failed);
    if (match && c_eff == TC_X86_TRUE) {
      match = (s->ntrail == x_step_ntrail);
      for (size_t i = 0; match && i < x_step_ntrail; i++) {
        tr_trail_entry ce = s->trail[i];
        tr_term cv = (ce.slot & TR_LOCAL_BIT) ? s->env[ce.slot & ~TR_LOCAL_BIT] : s->bind[ce.slot];
        if (ce.slot != x_step_entries[i].slot || ce.old_val != x_step_entries[i].old_val ||
            cv != x_step_vals[i])
          match = false;
      }
    }
    if (!match) {
      fprintf(stderr,
              "tcalc_ref CHECKED MISMATCH in decide_step(ho=%d): C=(rc=%d,g=%llu,undet=%d,trail=%zu) "
              "x86=(rc=%lld,g=%llu,trail=%zu)\n",
              ho_needed ? 1 : 0, c_step_rc, (unsigned long long)c_step_failed, undetermined, s->ntrail,
              (long long)x_step_rc, (unsigned long long)x_step_failed, x_step_ntrail);
      abort();
    }
    free(x_step_entries);
    free(x_step_vals);
    r->decision_route = TR_DECISION_CHECKED;
  }
#endif
  if (c_step_rc == TC_X86_BUDGET) goto budget_out;
  if (c_step_rc == TC_X86_FALSE) {
    refuse(r, TR_UNSOLVABLE, 0);
    goto done;
  }
  if (c_step_rc == TC_X86_STEP_GUARD_FAIL) {
    refuse(r, TR_GUARD, (size_t)c_step_failed);
    goto done;
  }
  if (undetermined) {
    r->verdict = out = TR_NO_VERDICT;
    goto done;
  }

#if TCALC_HAVE_X86
phase5_admitted:
#endif
  r->verdict = out = TR_ADMITTED;
  r->first_name = s->nnames;
  s->last_fuel_remaining = s->fuel;
  if (!commit) goto done;

  /* ---- 6. Atomic Settlement & Publication ---- */
  unwind_temp_watches(s, base_nwtrail, base_nds, base_live_ds, base_nws);
  uint64_t prom_top = top > s->ho_top ? top : s->ho_top;
  promote = prom_top < 65 ? promote_stk : xrealloc(NULL, (prom_top + 1) * sizeof *promote);
  for (uint64_t i = 0; i <= prom_top; i++) promote[i] = TR_NIL;
  uint32_t nvars = s->nvars;
  rebuild inst = {RESOLVE, true, promote, &nvars, 0, 0}, kept = {RESOLVE, false, NULL, NULL, 0, 0};
  for (size_t i = 0; i < s->ntrail; i++) {
    uint32_t slot = s->trail[i].slot;
    if (!(slot & TR_LOCAL_BIT)) {
      tr_term b = s->rational_enabled
                      ? rebuild_rational_term(s, &inst, s->bind[slot], slot)
                      : rebuild_term(s, &inst, s->bind[slot]);
      s->bind[slot] = b;
      if (ND(s->ctx, b)->flags & TR_FLAG_HAS_APPLY) s->has_ho_terms = true;
    }
  }
  for (size_t i = 0; i < f->nmakes; i++) {
    made[i] = rebuild_term(s, f->makes[i].schema_locals ? &kept : &inst, made[i]);
    if (ND(s->ctx, made[i])->flags & TR_FLAG_HAS_APPLY) s->has_ho_terms = true;
  }
  for (size_t i = 0; i < f->napart; i++) {
    apart[i].left = rebuild_term(s, &inst, apart[i].left);
    apart[i].right = rebuild_term(s, &inst, apart[i].right);
    if ((ND(s->ctx, apart[i].left)->flags | ND(s->ctx, apart[i].right)->flags) & TR_FLAG_HAS_APPLY)
      s->has_ho_terms = true;
  }
  if (r->locals)
    for (uint32_t i = 0; i < f->locals; i++) r->locals[i] = rebuild_term(s, &inst, tr_local(s->ctx, i));
  size_t keep = 0;
  for (size_t i = 0; i < s->ntrail; i++) {
    tr_trail_entry e = s->trail[i];
    if (e.slot & TR_LOCAL_BIT) s->env[e.slot & ~TR_LOCAL_BIT] = TR_NONE;
    else if (e.old_val == TR_NONE) s->trail[keep++] = e;
  }
  s->ntrail = keep;
  s->nvars = nvars;
  if (fresh_levels_installed && firing_has_levels) s->has_any_levels = true;
  s->nnames += f->fresh;
  s->told = NULL;
  s->ntold = 0;
  s->firing_levels = false;
  for (size_t i = 0; i < f->ntakes; i++) remove_occ(s, at[i]);
  s->next_id = next_id;
  for (size_t i = 0; i < f->nmakes; i++) {
    tr_occ id = make_ids[i];
    uint32_t sp = (ext && ext->make_spaces) ? ext->make_spaces[i] : TR_SPACE_DEFAULT;
    if (sp == TR_SPACE_DEFAULT) add_occ(s, id, made[i], f->makes[i].schema_locals);
    else add_occ_in_space(s, id, made[i], f->makes[i].schema_locals, sp);
    if (r->made) r->made[i] = id;
  }
  for (size_t i = 0; i < f->napart; i++) {
    GROW(s->ds, s->nds, s->capds);
    s->ds[s->nds] = (tr_diseq){apart[i].left, apart[i].right, 1u, 0};
    s->live_ds++;
    file_diseq(s, (uint32_t)s->nds++);
  }
  for (size_t i = 0; i < s->ntrail; i++) {
    uint32_t var = s->trail[i].slot, w = s->watched[var];
    s->watched[var] = TR_NIL;
    for (; w != TR_NIL; w = s->ws[w].next)
      if (s->ds[s->ws[w].diseq].live) file_diseq(s, s->ws[w].diseq);
  }
  s->ntrail = 0;
  s->rev++;
  if (ext && ext->grade_factor != 0.0) s->grade *= ext->grade_factor;
  goto cleanup;

phase5_free_and_done:
  for (size_t j = 0; j < f->nguards; j++) free(ho_seen_sorted ? ho_seen_sorted[j] : NULL);
  free(ho_seen_sorted);
  free(ho_seen_counts);
  free(slot_opened);
  if (ga_wild && ga_wild != ga_wild_stk) free(ga_wild);
  if (ga_wild_sym && ga_wild_sym != ga_wild_sym_stk) free(ga_wild_sym);
  goto done;

budget_out:
  r->verdict = out = TR_BUDGET_EXHAUSTED;
  r->reason = TR_BUDGET;
  s->last_fuel_remaining = 0;
done:
  undo(s, 0);
  unwind_temp_watches(s, base_nwtrail, base_nds, base_live_ds, base_nws);
  if (fresh_levels_installed && s->name_level) {
    for (uint32_t j = 0; j < f->fresh; j++) s->name_level[s->nnames + j] = 0u;
  }
  s->told = NULL;
  s->ntold = 0;
cleanup:
  s->firing_levels = false;
  if (s->local_level) {
    uint64_t clr = top > s->ho_top ? top : s->ho_top;
    if (clr > s->capenv) clr = s->capenv;
    for (uint64_t i = 0; i < clr; i++) s->local_level[i] = 0u;
  }
  s->ho_top = 0;
  s->has_fuel = false;
  s->budget_hit = false;
  u64map_free(&ids);
  if (m3_bags) {
    for (size_t i = 0; i < f->nguards; i++) free(m3_bags[i]);
    free(m3_bags);
    free(m3_bag_counts);
  }
  if (block != block_stk) free(block);
  if (at != at_stk) free(at);
  if (apart != apart_stk) free(apart);
  if (make_ids != make_ids_stk) free(make_ids);
  if (promote != promote_stk) free(promote);
  return out;
}

tr_verdict tr_admits(tr_state *s, const tr_firing *f, tr_result *r) {
  tr_result scratch = {0};
  return decide(s, f, NULL, r ? r : &scratch, false);
}

tr_verdict tr_fire(tr_state *s, const tr_firing *f, tr_result *r) {
  tr_result scratch = {0};
  return decide(s, f, NULL, r ? r : &scratch, true);
}

tr_verdict tr_admits_ext(tr_state *s, const tr_firing *f, const tr_firing_ext *ext, tr_result *r) {
  tr_result scratch = {0};
  return decide(s, f, ext, r ? r : &scratch, false);
}

tr_verdict tr_fire_ext(tr_state *s, const tr_firing *f, const tr_firing_ext *ext, tr_result *r) {
  tr_result scratch = {0};
  return decide(s, f, ext, r ? r : &scratch, true);
}

size_t tr_run(tr_state *s, const tr_firing *firings, size_t n) {
  size_t i = 0;
  while (i < n && tr_fire(s, &firings[i], NULL) == TR_ADMITTED) i++;
  return i;
}
