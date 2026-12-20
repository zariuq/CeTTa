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
#include <pthread.h>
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
#include <stdatomic.h>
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

static void push(stack *p, tr_term a);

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
  bool has_big;       /* a numeral past 64 bits has been made: arithmetic guards go to the host */
  uint32_t plus_sym;  /* cached symbol id for binary "+" if declared, else TR_NIL */
  uint32_t pair_sym;  /* cached symbol id for binary "pair" if declared, else TR_NIL */
  uint32_t fst_sym;   /* cached symbol id for unary "fst" if declared, else TR_NIL */
  uint32_t snd_sym;   /* cached symbol id for unary "snd" if declared, else TR_NIL */
  uint32_t loose_sym; /* the symbol of a loose index in the first-order reading (nosol_read): it is
                         registered under no name, so no term a reader or tr_symbol builds has it */
  uint64_t pc_steps;  /* the work of the check that knows patterns so far (PC_TICK) */
  bool pc_over;       /* the check gave up: no refutation, no certificate */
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
  uint8_t *bflags;      /* [capmemo]: binder forms of each term (BF_*); NULL until a binder, an
                           application or a text marker is interned */
  uint8_t *is_text_sym; /* [capsyms]: 1 iff syms[id].name == "@text" */
  bool binder_nodes;    /* some term has an unknown below a binder, an applied unknown, a text
                           marker or a parameterless application; until then no firing looks
                           for one */
  bool bv_bounded;      /* a resolve is under way: the walks of substitution and shifting it may
                           make are bounded (bv_left); past the bound bv_out is set and what the
                           walk returns is no value */
  bool bv_out;
  uint64_t bv_left;
  size_t bv_nodes_cap; /* and the terms it may make: past this many the walk is out as well */
};

/* Binder forms of a term. An unknown stands for a term from outside every binder it is written
 * under; "(@text x)" asks for the value of x to be copied as it stands. The x86-64 images and the
 * DAG routines read every unknown as text, which is the same thing wherever none of BF_HOST occurs
 * and no applied unknown below a binder has a value with a loose index. */
enum {
  BF_BARE        = 1u << 0, /* an unknown that is not the head of an application */
  BF_BARE_UNDER  = 1u << 1, /* such an unknown below a binder */
  BF_TEXT        = 1u << 2, /* a text marker */
  BF_TEXT_BAD    = 1u << 3, /* a text marker that is not around one unknown */
  BF_APPLIED     = 1u << 4, /* an application whose head is an unknown */
  BF_APPLY_UNDER = 1u << 5, /* such an application below a binder */
  BF_APPLY0      = 1u << 6, /* a parameterless application "(@apply x)", or "(@apply)" */
  BF_APPLY_OTHER = 1u << 7  /* an application of an unknown that is not to distinct indices: no pattern */
};
#define BF_HOST (BF_BARE_UNDER | BF_TEXT | BF_APPLY0)
#define BF_BINDER (BF_BARE_UNDER | BF_APPLY_UNDER | BF_TEXT | BF_APPLY0)
/* Recursion bound of the host routines that go below binders. The x86-64 images stop at 256 and
 * hand deeper terms to the host. */
#define TR_BINDER_DEPTH 2048u

/* How deeply the host routines may nest. Each walk counts its nesting and stops past the bound.
 * A firing first runs on its caller's stack with the bound TR_BINDER_DEPTH; where a walk reached
 * it, the firing is decided again on a stack of the kernel's own, with the bound TR_DEEP_NESTING,
 * so that a verdict does not depend on the caller's stack: the step has no nesting bound of its
 * own (w11 RB-5). A resolve keeps TR_BINDER_DEPTH, the bound its specification states
 * (ResolveBound.lean). The deep stack holds TR_DEEP_NESTING levels of the largest frames. */
#define TR_DEEP_NESTING (1u << 18)
#define TR_DEEP_STACK ((size_t)2 << 30)
static _Thread_local uint32_t nest_limit = TR_BINDER_DEPTH;
static _Thread_local bool nest_reached;
/* The nesting bound a resolve's specification states (ResolveBound.lean), in force while a resolve
 * runs; none otherwise. It is counted on the writing the specification does, which is not always
 * the recursion of the engine's own walks (see write_value). */
static _Thread_local uint32_t law_bound = UINT32_MAX;

static inline bool nest_past(uint64_t depth) {
  if (depth <= nest_limit) return false;
  nest_reached = true;
  return true;
}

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
  if (c->bflags) {
    c->bflags = xrealloc(c->bflags, cap * sizeof *c->bflags);
    memset(c->bflags + c->capmemo, 0, (cap - c->capmemo) * sizeof *c->bflags);
  }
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

static bool is_text_symbol(const tr_ctx *c, uint32_t sym) {
  return sym < c->nsyms && c->is_text_sym[sym] != 0;
}

static uint8_t BFL(const tr_ctx *c, tr_term t) { return c->bflags ? c->bflags[t] : 0; }

static bool node_is_unknown(const tr_node *n) { return n->kind == TR_VAR || n->kind == TR_LOCAL; }

/* The head of an application that no solution changes: an index, a constant, or a term with a
 * symbol of its own. */
static bool rigid_head_node(const tr_ctx *c, const tr_node *h) {
  if (h->kind == TR_APP)
    return !is_apply_symbol(c, (uint32_t)h->val) && !is_text_symbol(c, (uint32_t)h->val);
  return h->kind == TR_BVAR || h->kind == TR_NAME || h->kind == TR_CODE || h->kind == TR_STRING ||
         h->kind == TR_FRESH || h->kind == TR_BIGNAT;
}

/* The binder forms of a node whose arguments already have theirs. */
static uint8_t binder_flags(const tr_ctx *c, const tr_node *n, const tr_term *args) {
  if (node_is_unknown(n)) return BF_BARE;
  if (n->kind == TR_LAM) {
    uint8_t f = c->bflags[args[0]];
    if (f & BF_BARE) f |= BF_BARE_UNDER;
    if (f & BF_APPLIED) f |= BF_APPLY_UNDER;
    return f;
  }
  if (n->kind != TR_APP) return 0;
  uint8_t f = 0;
  uint32_t first = 0, sym = (uint32_t)n->val;
  if (is_apply_symbol(c, sym)) {
    /* the parameterless (@apply x) is x: its unknown is plain. (@apply) applies nothing: no
     * solver reads it, and the host answers for it (w11 R5-3, 2026-12-05) */
    if (n->nargs <= 1) f |= BF_APPLY0;
    else if (node_is_unknown(&c->nodes[args[0]])) {
      f |= BF_APPLIED;
      first = 1;
      /* the solvers read patterns of at most TC_X86_HO_MAX_ARITY arguments: a longer one is none */
      if (n->nargs - 1 > TC_X86_HO_MAX_ARITY) f |= BF_APPLY_OTHER;
      for (uint32_t i = 1; i < n->nargs; i++) {
        const tr_node *a = &c->nodes[args[i]];
        if (a->kind != TR_BVAR) f |= BF_APPLY_OTHER;
        for (uint32_t j = 1; j < i; j++)
          if (args[j] == args[i]) f |= BF_APPLY_OTHER;
      }
    } else if (!rigid_head_node(c, &c->nodes[args[0]])) {
      /* a head a solution may change that is no unknown (a binder, an application, a text
       * marker): the application may become another term, and it is no pattern */
      f |= BF_APPLIED | BF_APPLY_OTHER;
    }
  } else if (is_text_symbol(c, sym)) {
    f |= BF_TEXT;
    if (!(n->nargs == 1 && node_is_unknown(&c->nodes[args[0]]))) f |= BF_TEXT_BAD;
  }
  for (uint32_t k = first; k < n->nargs; k++) f |= c->bflags[args[k]];
  return f;
}

/* The binder forms of the nodes from `from` on, arguments before the nodes that hold them. The
 * table starts when the first binder, application or text marker is interned. */
static void binder_flags_fill(tr_ctx *c, size_t from) {
  if (!c->bflags) {
    c->bflags = xrealloc(NULL, c->capmemo * sizeof *c->bflags);
    memset(c->bflags, 0, c->capmemo * sizeof *c->bflags);
    from = 1;
  }
  for (size_t i = from; i < c->nnodes; i++) {
    const tr_node *n = &c->nodes[i];
    uint8_t bf = binder_flags(c, n, n->nargs ? c->argv + n->args : NULL);
    c->bflags[i] = bf;
    if (bf & (BF_BINDER | BF_TEXT_BAD | BF_APPLIED | BF_APPLY_OTHER)) c->binder_nodes = true;
  }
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
  /* the count an index needs, held at UINT32_MAX for the index UINT32_MAX (which no state has):
   * a count that wrapped to 0 would pass every shape check (w11, 2026-12-05) */
#define NEED(v) ((uint32_t)(v) == UINT32_MAX ? UINT32_MAX : (uint32_t)(v) + 1u)
  if (kind == TR_VAR) nd.flags = TR_FLAG_HAS_VAR, nd.maxvar = NEED(val);
  if (kind == TR_LOCAL) nd.flags = TR_FLAG_HAS_LOCAL, nd.maxlocal = NEED(val);
  if (kind == TR_FRESH) nd.flags = TR_FLAG_HAS_FRESH;
  if (kind == TR_NAME) nd.maxname = NEED(val);
#undef NEED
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
  if (c->bflags ||
      kind == TR_LAM || (kind == TR_APP && (is_apply_symbol(c, (uint32_t)val) || is_text_symbol(c, (uint32_t)val))))
    binder_flags_fill(c, t);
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
  c->loose_sym = TR_NIL;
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
  free(c->is_text_sym);
  free(c->bflags);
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

/* A new entry in the list of symbols, not yet in the table of names. */
static uint32_t symbol_entry(tr_ctx *c, const char *name, uint32_t arity) {
  if (c->nsyms >= c->capsyms) {
    size_t old_cap = c->capsyms;
    c->capsyms = c->capsyms ? 2 * c->capsyms : 16;
    c->syms = xrealloc(c->syms, c->capsyms * sizeof *c->syms);
    c->is_apply_sym = xrealloc(c->is_apply_sym, c->capsyms * sizeof *c->is_apply_sym);
    memset(c->is_apply_sym + old_cap, 0, (c->capsyms - old_cap) * sizeof *c->is_apply_sym);
    c->is_text_sym = xrealloc(c->is_text_sym, c->capsyms * sizeof *c->is_text_sym);
    memset(c->is_text_sym + old_cap, 0, (c->capsyms - old_cap) * sizeof *c->is_text_sym);
  }
  size_t len = strlen(name) + 1;
  uint32_t id = (uint32_t)c->nsyms++;
  c->syms[id] = (symbol){memcpy(xrealloc(NULL, len), name, len), arity};
  return id;
}

/* The symbol of a loose index in the first-order reading (nosol_read): a symbol of its own, in the
 * list of symbols and in the table of names under no name, so that tr_symbol never returns it and
 * no term a reader or a client builds has it (the specification's HOSym.loose). */
static uint32_t loose_symbol(tr_ctx *c) {
  if (c->loose_sym == TR_NIL) c->loose_sym = symbol_entry(c, "loose index", 1);
  return c->loose_sym;
}

uint32_t tr_symbol(tr_ctx *c, const char *name, uint32_t arity) {
  if (2 * (c->nsyms + 1) > c->capsymtab) {
    size_t cap = c->capsymtab ? 2 * c->capsymtab : 64;
    uint32_t *tab = xrealloc(NULL, cap * sizeof *tab);
    memset(tab, 0, cap * sizeof *tab);
    for (size_t i = 0; i < c->nsyms; i++) {
      if (i == c->loose_sym) continue; /* registered under no name */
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
  uint32_t id = symbol_entry(c, name, arity);
  c->symtab[j] = id + 1;
  bool is_app = (strcmp(name, "@apply") == 0);
  c->is_apply_sym[id] = is_app ? 1u : 0u;
  c->is_text_sym[id] = strcmp(name, "@text") == 0 ? 1u : 0u;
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

/* The canonical decimal text of a number written with an optional '-' and digits: leading zeros
 * gone, and no "-0". False for text that is no number. */
static bool canonical_number(const char *text, size_t len, const char **digits, size_t *ndigits, bool *neg) {
  if (!text) return false;
  *neg = len > 0 && text[0] == '-';
  size_t i = *neg ? 1 : 0;
  if (i == len) return false;
  for (size_t k = i; k < len; k++)
    if (text[k] < '0' || text[k] > '9') return false;
  while (i + 1 < len && text[i] == '0') i++;
  *digits = text + i;
  *ndigits = len - i;
  if (*ndigits == 1 && text[i] == '0') *neg = false;
  return true;
}

/* The number of canonical digits, if it fits in 64 bits with its sign. */
static bool digits_i64(const char *d, size_t n, bool neg, int64_t *out) {
  if (n > 19) return false; /* 19 digits stay below 2^64 */
  uint64_t v = 0;
  for (size_t k = 0; k < n; k++) v = v * 10 + (uint64_t)(d[k] - '0');
  if (!neg && v > (uint64_t)INT64_MAX) return false;
  if (neg && v > (uint64_t)INT64_MAX + 1) return false;
  *out = neg ? (int64_t)(0 - v) : (int64_t)v;
  return true;
}

tr_term tr_number(tr_ctx *c, const char *text, size_t len) {
  const char *d = NULL;
  size_t n = 0;
  bool neg = false;
  if (!canonical_number(text, len, &d, &n, &neg)) return TR_NONE;
  int64_t v = 0;
  if (digits_i64(d, n, neg, &v)) return tr_code(c, v);
  char *canon = xrealloc(NULL, n + 2);
  size_t k = 0;
  if (neg) canon[k++] = '-';
  memcpy(canon + k, d, n);
  k += n;
  tr_term t = intern(c, TR_BIGNAT, intern_string_id(c, canon, k), 0, NULL);
  free(canon);
  c->has_big = true;
  return t;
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

tr_term tr_text(tr_ctx *c, tr_term unknown) {
  return tr_app(c, tr_symbol(c, "@text", 1), &unknown);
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

/* The slot a key starts from. Keys are (term << 32 | offset): a multiplication alone leaves the low
 * bits of the hash to the offset, which is the same for most keys of one walk, so every key would
 * start from one slot. The bits are mixed both ways first (splitmix64's finalizer). */
static size_t dag_hash(uint64_t key) {
  key ^= key >> 30;
  key *= 0xbf58476d1ce4e5b9ULL;
  key ^= key >> 27;
  key *= 0x94d049bb133111ebULL;
  key ^= key >> 31;
  return (size_t)key;
}

static bool dag_memo_get(const dag_memo *m, uint64_t key, tr_term *out) {
  if (!m->tab) return false;
  size_t mask = m->cap - 1;
  for (size_t i = dag_hash(key) & mask; m->tab[i].used; i = (i + 1) & mask) {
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
        size_t j = dag_hash(m->tab[i].key) & (cap - 1);
        while (nw[j].used) j = (j + 1) & (cap - 1);
        nw[j] = m->tab[i];
      }
    }
    free(m->tab);
    m->tab = nw;
    m->cap = cap;
  }
  size_t mask = m->cap - 1;
  size_t i = dag_hash(key) & mask;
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

/* Shifting the loose indices of a term and putting a term for one of them, by walks that keep their
 * own stack, so that a deep term (c65536 id a has terms nested tens of thousands deep) never runs out
 * of the C stack (w11 R6-2, 2026-12-05). SHIFT moves each index at or above the cutoff p by delta;
 * SUBST puts, for the index p, the replacement lifted by the binders crossed, and lowers the indices
 * above p by one. A walk visits each (term, p) once (memo). */
enum { BV_SHIFT, BV_SUBST };

typedef struct {
  tr_term t;
  uint64_t p;
  uint32_t next, k;
  tr_term *buf;
  bool changed;
} bv_frame;

typedef struct {
  int mode;
  int32_t delta;
  uint64_t p0;
  tr_term *repl;      /* SUBST: the replacement below 0, 1, ... binders, made as needed */
  size_t nrepl, crepl;
} bv_walk;

static tr_term bv_shift(tr_ctx *c, tr_term t, int32_t delta, uint64_t cutoff);

static tr_term bv_repl_at(tr_ctx *c, bv_walk *w, uint64_t depth) {
  while (w->nrepl <= depth) {
    if (w->nrepl == w->crepl) {
      w->crepl = w->crepl ? w->crepl * 2 : 8;
      w->repl = xrealloc(w->repl, w->crepl * sizeof *w->repl);
    }
    w->repl[w->nrepl] = bv_shift(c, w->repl[w->nrepl - 1], 1, 0);
    w->nrepl++;
  }
  return w->repl[depth];
}

/* The answer for (t, p) when no walk below t is needed. */
static bool bv_leaf(tr_ctx *c, bv_walk *w, tr_term t, uint64_t p, tr_term *out) {
  const tr_node *n = ND(c, t);
  if (n->loose_bvar < 65535u && n->loose_bvar <= p) { *out = t; return true; }
  if (n->kind == TR_BVAR) {
    uint64_t i = n->val;
    if (w->mode == BV_SHIFT) {
      if (i < p) { *out = t; return true; }
      uint64_t shifted;
      if (w->delta < 0) {
        uint64_t amount = (uint64_t)(-(int64_t)w->delta);
        shifted = i < amount ? 0 : i - amount;
      } else {
        /* External indices are at most INT64_MAX and each new index consumes a distinct 32-bit
         * term handle. Shifts increase an index by at most INT32_MAX. Thus every reachable
         * shifted value fits in this field. */
        shifted = i + (uint32_t)w->delta;
      }
      *out = intern(c, TR_BVAR, shifted, 0, NULL);
      return true;
    }
    if (i == p) { *out = bv_repl_at(c, w, p - w->p0); return true; }
    *out = i > p ? intern(c, TR_BVAR, i - 1, 0, NULL) : t;
    return true;
  }
  if (n->kind != TR_LAM && !(n->kind == TR_APP && n->nargs > 0)) { *out = t; return true; }
  return false;
}

static tr_term bv_run(tr_ctx *c, bv_walk *w, tr_term root, uint64_t p_root) {
  tr_term out;
  if (bv_leaf(c, w, root, p_root, &out)) return out;
  dag_memo memo = {NULL, 0, 0};
  bv_frame *st = NULL;
  size_t n = 0, cap = 0;
#define BV_PUSH(T, P) do { \
    if (n == cap) { cap = cap ? cap * 2 : 64; st = xrealloc(st, cap * sizeof *st); } \
    st[n++] = (bv_frame){(T), (P), 0, 0, NULL, false}; \
  } while (0)
  BV_PUSH(root, p_root);
  tr_term result = root;
  while (n) {
    /* a bounded resolve's walks are counted, one for each step (TCalcSpec/ResolveBound.lean) */
    if (c->bv_bounded) {
      if (c->bv_left == 0 || c->bv_out || c->nnodes > c->bv_nodes_cap) {
        c->bv_out = true;
        for (size_t i = 0; i < n; i++) free(st[i].buf);
        free(st);
        free(memo.tab);
        return root;
      }
      c->bv_left--;
    }
    bv_frame *f = &st[n - 1];
    const tr_node *nd = ND(c, f->t);
    if (f->buf == NULL) {
      f->k = nd->kind == TR_LAM ? 1u : nd->nargs;
      f->buf = xrealloc(NULL, (size_t)f->k * sizeof *f->buf);
    }
    if (f->next < f->k) {
      tr_term child = ARG(c, f->t, f->next);
      uint64_t cp = nd->kind == TR_LAM ? f->p + 1 : f->p;
      tr_term done;
      /* within one walk, offsets differ by fewer than 2^32 (the height of the DAG) */
      uint64_t key = ((uint64_t)child << 32) | (uint32_t)cp;
      if (bv_leaf(c, w, child, cp, &done) || dag_memo_get(&memo, key, &done)) {
        f->buf[f->next] = done;
        f->changed |= done != child;
        f->next++;
      } else {
        BV_PUSH(child, cp);
      }
      continue;
    }
    tr_term built = f->t;
    if (f->changed) built = nd->kind == TR_LAM ? tr_lam(c, f->buf[0]) : tr_app(c, (uint32_t)nd->val, f->buf);
    dag_memo_put(&memo, ((uint64_t)f->t << 32) | (uint32_t)f->p, built);
    free(f->buf);
    n--;
    if (n) {
      bv_frame *parent = &st[n - 1];
      parent->buf[parent->next] = built;
      parent->changed |= built != ARG(c, parent->t, parent->next);
      parent->next++;
    } else {
      result = built;
    }
  }
#undef BV_PUSH
  free(st);
  free(memo.tab);
  return result;
}

static tr_term bv_shift(tr_ctx *c, tr_term t, int32_t delta, uint64_t cutoff) {
  const tr_node *n = ND(c, t);
  if (delta == 0 || (n->loose_bvar < 65535u && n->loose_bvar <= cutoff)) return t;
  bv_walk w = {BV_SHIFT, delta, cutoff, NULL, 0, 0};
  return bv_run(c, &w, t, cutoff);
}

tr_term tr_shift_bvar(tr_ctx *c, tr_term t, int32_t delta, uint32_t cutoff) {
  return bv_shift(c, t, delta, cutoff);
}

tr_term tr_subst_bvar(tr_ctx *c, tr_term t, uint32_t idx, tr_term replacement) {
  const tr_node *n = ND(c, t);
  if (n->loose_bvar < 65535u && n->loose_bvar <= idx) return t;
  bv_walk w = {BV_SUBST, 0, idx, xrealloc(NULL, 8 * sizeof(tr_term)), 1, 8};
  w.repl[0] = replacement;
  tr_term out = bv_run(c, &w, t, idx);
  free(w.repl);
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
uint32_t tr_term_loose(const tr_ctx *c, tr_term t) {
  if (t == TR_NONE || t >= c->nnodes) return 0;
  return ND(c, t)->loose_bvar;
}

bool tr_term_closed_scope(const tr_ctx *c, tr_term t, uint32_t *names) {
  if (t == TR_NONE || t >= c->nnodes) return false;
  const tr_node *n = ND(c, t);
  if ((n->flags & (TR_FLAG_OPEN | TR_FLAG_HAS_FRESH)) || n->loose_bvar || (BFL(c, t) & BF_TEXT))
    return false;
  *names = n->maxname;
  return true;
}

bool tr_term_visit_names(const tr_ctx *c, tr_term term, uint32_t first,
                         bool (*visit)(uint32_t name, void *data), void *data) {
  if (!term || term >= c->nnodes) return false;
  if (ND(c, term)->maxname <= first) return true;
  dag_memo seen = {0};
  stack todo = {0};
  bool ok = true;
  GROW(todo.v, todo.n, todo.cap);
  todo.v[todo.n++] = term;
  while (todo.n && ok) {
    tr_term t = todo.v[--todo.n], mark;
    const tr_node *node = ND(c, t);
    if (node->maxname <= first || dag_memo_get(&seen, t, &mark)) continue;
    dag_memo_put(&seen, t, t);
    if (node->kind == TR_NAME) ok = visit((uint32_t)node->val, data);
    else for (uint32_t i = 0; i < node->nargs; ++i) {
      GROW(todo.v, todo.n, todo.cap);
      todo.v[todo.n++] = ARG(c, t, i);
    }
  }
  free(seen.tab);
  free(todo.v);
  return ok;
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
const char *tr_term_bignum(const tr_ctx *c, tr_term t, size_t *len) {
  const str_entry *e = &c->strs[c->nodes[t].val];
  if (len) *len = e->len;
  return e->bytes;
}
uint64_t tr_bvar_index(const tr_ctx *c, tr_term t) { return c->nodes[t].val; }
uint32_t tr_term_index(const tr_ctx *c, tr_term t) { return (uint32_t)c->nodes[t].val; }

/* ---- Tokens and atoms of a kind (TCalcSpec/Tokens.lean: integerTok?, symbolTok; Core.lean: atomKindOk) */

bool tr_number_token(const char *tok) {
  const char *p = tok;
  if (*p == '-') p++;
  return *p && strspn(p, "0123456789") == strlen(p);
}

bool tr_symbol_token(const char *name) {
  uint64_t index;
  /* a bare token (bareOkIn): not empty, nothing that ends a token, no string literal */
  if (name[0] == '\0' || name[0] == '"' || strpbrk(name, " \t\r\n();") != NULL) return false;
  /* the tuple marker; an engine marker; an unknown's token */
  if (strcmp(name, ",") == 0 || name[0] == '@' || name[0] == '$') return false;
  /* an index below 2^61, and a numeral of any size, read back as an index and a number */
  if (name[0] == '^') return !tr_parse_count(name + 1, (UINT64_C(1) << 61) - 1, &index);
  return !tr_number_token(name);
}

bool tr_atom_kind(const tr_ctx *c, tr_term x, tr_term k) {
  if (x == TR_NONE || k == TR_NONE) return false;
  if (tr_term_kind(c, k) != TR_APP || tr_term_arity(c, k) != 0) return false;
  const char *kind = tr_symbol_name(c, tr_term_symbol(c, k));
  tr_kind xk = tr_term_kind(c, x);
  if (strcmp(kind, "symbol") == 0)
    return xk == TR_APP && tr_term_arity(c, x) == 0 && tr_symbol_token(tr_symbol_name(c, tr_term_symbol(c, x)));
  if (strcmp(kind, "number") == 0) return xk == TR_CODE || xk == TR_BIGNAT;
  if (strcmp(kind, "string") == 0) return xk == TR_STRING;
  if (strcmp(kind, "name") == 0) return xk == TR_NAME;
  return false;
}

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
  case TR_BIGNAT: fwrite(c->strs[n->val].bytes, 1, c->strs[n->val].len, out); return;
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

/* A pair a guard rests on being one term; wild: the first is a pattern with wildcards. */
typedef struct {
  tr_term a, b;
  bool wild;
} tr_rec;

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
  bool cyclic_binds; /* bindings made under rational trees reach back to their variables */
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
  bool borrowed_store;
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
  uint64_t lifetime, settings;
  double grade;
  /* Active decision fuel state */
  bool has_fuel;
  uint64_t fuel;
  uint64_t last_fuel_remaining;
  bool budget_hit;
  uint64_t resolve_steps;  /* applications a resolve performed (bounded, w11 R6-2) */
  uint64_t resolve_nodes0; /* terms made before the resolve */
  /* Binder forms (BF_*) committed so far: of the bindings and disequations, and of the atoms.
   * seen_loose: one of them has a loose index. seen_bind_lam: a binding or disequation has a
   * binder. A firing consults them to choose its routines. */
  uint8_t seen_bind_bf;
  uint8_t seen_atom_bf;
  bool seen_loose;
  bool seen_bind_lam;
  bool firing_binders; /* the firing in progress is decided by the binder-aware host routines */
  bool may_guess;      /* only whether some solution exists is asked: a guessed one counts */
  bool declined_guess; /* the solver met an equation outside what it solves (ho_outside_c) */
  /* The firing in progress: its terms have a text marker (the solver binds text as it stands,
   * which is the value only where the value has no unknown with a loose index of its own, so
   * where the solver's answer would stand alone its "none found" refutes nothing); the binder
   * forms of the terms it decides with; and the pairs its guards rest on being one term (or a
   * pattern with wildcards matching an atom), which the check verifies. */
  bool text_in_play;
  uint8_t firing_bf;
  tr_rec *recs;
  size_t nrecs, caprecs;
};

/* What a guard of the firing in progress rests on: a and b are one term, or (wild) the pattern a
 * with wildcards matches the atom b. */
static void rec_same(tr_state *s, tr_term a, tr_term b, bool wild) {
  if (!s->firing_binders) return;
  GROW(s->recs, s->nrecs, s->caprecs);
  s->recs[s->nrecs++] = (tr_rec){a, b, wild};
}

static tr_backend default_env_backend(void) {
  const char *v = getenv("TCALC_REF_BACKEND");
  if (!v) return TR_BACKEND_C;
  if (strcmp(v, "x86") == 0) return TR_BACKEND_X86;
  if (strcmp(v, "checked") == 0) return TR_BACKEND_CHECKED;
  if (strcmp(v, "vericore") == 0) return TR_BACKEND_VERICORE;
  return TR_BACKEND_C;
}

static uint64_t new_state_lifetime(void) {
  static _Atomic uint64_t next = 1;
  uint64_t lifetime = atomic_fetch_add_explicit(&next, 1, memory_order_relaxed);
  if (!lifetime || lifetime == UINT64_MAX) abort();
  return lifetime;
}

tr_state *tr_state_new(tr_ctx *c) {
  tr_state *s = xrealloc(NULL, sizeof *s);
  memset(s, 0, sizeof *s);
  s->ctx = c;
  s->lifetime = new_state_lifetime();
  s->next_id = 1;
  s->freeslot = s->first = s->last = TR_NIL;
  s->backend = default_env_backend();
  s->enforce_born = true;
  s->grade = 1.0;
  GROW(s->bk, s->nbk, s->capbk);
  s->bk[s->nbk++] = (tr_bucket){TR_NIL, TR_NIL, 0, 0};
  return s;
}

static tr_state *clone_state(const tr_state *s, bool borrow_store) {
  tr_state *t = xrealloc(NULL, sizeof *t);
  *t = *s;
  t->lifetime = borrow_store ? 0 : new_state_lifetime();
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
  t->borrowed_store = borrow_store;
  if (!borrow_store) {
    t->sl = DUP(s->sl, s->nsl);
    t->capsl = s->nsl;
    t->ids = u64map_clone(&s->ids);
    t->born = u64map_clone(&s->born);
    t->heads = u64map_clone(&s->heads);
    t->bk = DUP(s->bk, s->nbk);
    t->capbk = s->nbk;
  }
  t->trail = NULL;
  t->ntrail = t->captrail = 0;
  t->told = NULL;
  t->ntold = 0;
  t->has_fuel = false;
  t->fuel = 0;
  t->budget_hit = false;
  t->recs = NULL;
  t->nrecs = t->caprecs = 0;
  return t;
}

tr_state *tr_state_clone(const tr_state *s) { return clone_state(s, false); }
tr_state *tr_state_fork_frame(const tr_state *s) { return clone_state(s, true); }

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
  if (!s->borrowed_store) {
    free(s->sl);
    u64map_free(&s->ids);
    u64map_free(&s->born);
    u64map_free(&s->heads);
    free(s->bk);
  }
  free(s->trail);
  free(s->recs);
  free(s);
}

static uint32_t grow_to(uint32_t cap, uint64_t n);
static void ensure_vars(tr_state *s, uint64_t n);
static void ensure_names(tr_state *s, uint64_t n);

tr_ctx *tr_state_ctx(const tr_state *s) { return s->ctx; }
void tr_state_set_backend(tr_state *s, tr_backend backend) {
  if (s->backend != backend) {
    s->backend = backend;
    ++s->settings;
  }
}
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
/* A binding of the state reaches back to its own variable through the bindings (?0 = (f ?0)),
 * which rational trees admit. Finite trees read no such state: no finite term is (f t) for itself.
 * Only rational trees bind cyclically, so the answer is fixed while they are off. */
static bool state_binds_cyclic(const tr_state *s) {
  const tr_ctx *c = s->ctx;
  uint32_t nv = s->nvars < s->capbind ? s->nvars : s->capbind;
  if (nv == 0) return false;
  /* the variables each binding mentions, each term node walked once per binding */
  uint32_t *stamp = xrealloc(NULL, (size_t)c->nnodes * sizeof *stamp);
  memset(stamp, 0, (size_t)c->nnodes * sizeof *stamp);
  uint32_t *first = xrealloc(NULL, ((size_t)nv + 1) * sizeof *first);
  uint32_t *succ = NULL;
  size_t nsucc = 0, capsucc = 0;
  tr_term *stk = NULL;
  size_t nstk = 0, capstk = 0;
  for (uint32_t v = 0; v < nv; v++) {
    first[v] = (uint32_t)nsucc;
    if (s->bind[v] == TR_NONE) continue;
    GROW(stk, nstk, capstk);
    stk[nstk++] = s->bind[v];
    while (nstk) {
      tr_term t = stk[--nstk];
      const tr_node *n = ND(c, t);
      if (!(n->flags & TR_FLAG_OPEN) || stamp[t] == v + 1) continue;
      stamp[t] = v + 1;
      if (n->kind == TR_VAR) {
        GROW(succ, nsucc, capsucc);
        succ[nsucc++] = (uint32_t)n->val;
        continue;
      }
      for (uint32_t i = 0; i < n->nargs; i++) {
        GROW(stk, nstk, capstk);
        stk[nstk++] = ARG(c, t, i);
      }
    }
  }
  first[nv] = (uint32_t)nsucc;
  /* a depth-first search over the variables, without recursion: a variable met again while it is
   * on the path closes a cycle */
  uint8_t *colour = xrealloc(NULL, nv);
  memset(colour, 0, nv);
  uint32_t *path = xrealloc(NULL, (size_t)nv * sizeof *path);
  uint32_t *next = xrealloc(NULL, (size_t)nv * sizeof *next);
  bool cyclic = false;
  for (uint32_t r = 0; !cyclic && r < nv; r++) {
    if (colour[r]) continue;
    size_t np = 0;
    path[np] = r;
    next[np++] = first[r];
    colour[r] = 1;
    while (np && !cyclic) {
      uint32_t v = path[np - 1];
      if (next[np - 1] == first[v + 1]) {
        colour[v] = 2;
        np--;
        continue;
      }
      uint32_t w = succ[next[np - 1]++];
      if (w >= nv || colour[w] == 2) continue;
      if (colour[w] == 1) {
        cyclic = true;
      } else {
        colour[w] = 1;
        path[np] = w;
        next[np++] = first[w];
      }
    }
  }
  free(stamp);
  free(first);
  free(succ);
  free(stk);
  free(colour);
  free(path);
  free(next);
  return cyclic;
}

void tr_state_set_rational(tr_state *s, bool enabled) {
  if (s->rational_enabled != enabled) {
    s->rational_enabled = enabled;
    /* w11 R5-8: a cyclic state has no reading with finite trees */
    s->cyclic_binds = !enabled && state_binds_cyclic(s);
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
/* Whether any variable or name of the state has a level above 0: has_any_levels says exactly that
 * (w11 L6-2, 2026-12-05). It becomes true where a level above 0 is written, and is read anew where
 * one is set back to 0. */
static bool state_has_levels(const tr_state *s) {
  for (uint32_t v = 0; v < s->capbind; v++)
    if (s->var_level[v] > 0) return true;
  for (uint32_t i = 0; i < s->capnames; i++)
    if (s->name_level[i] > 0) return true;
  return false;
}
void tr_state_set_var_level(tr_state *s, uint32_t var, uint32_t level) {
  if (var >= s->nvars || tr_state_var_level(s, var) != level) ++s->settings;
  ensure_vars(s, (uint64_t)var + 1);
  s->var_level[var] = level;
  s->has_any_levels = level > 0 || state_has_levels(s);
}
uint32_t tr_state_var_level(const tr_state *s, uint32_t var) {
  return (s->var_level && var < s->capbind) ? s->var_level[var] : 0u;
}
void tr_state_set_name_level(tr_state *s, uint32_t name, uint32_t level) {
  if (name >= s->nnames || tr_state_name_level(s, name) != level) ++s->settings;
  ensure_names(s, (uint64_t)name + 1);
  s->name_level[name] = level;
  s->has_any_levels = level > 0 || state_has_levels(s);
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
void tr_state_set_born_ledger(tr_state *s, bool enforce) {
  if (s->enforce_born != enforce) {
    s->enforce_born = enforce;
    ++s->settings;
  }
}
bool tr_state_was_born(const tr_state *s, tr_occ id) {
  return id && id != TOMB && u64map_find(&s->born, id) != SIZE_MAX;
}
uint64_t tr_state_revision(const tr_state *s) { return s->rev; }
tr_state_cut tr_state_capture(const tr_state *s) { return (tr_state_cut){s->lifetime, s->rev, s->settings}; }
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
  size_t published = c->nnodes;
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
  if (c->nnodes > published) {
    grow_memo_to(c, c->nnodes);
    binder_flags_fill(c, published);
  }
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

/* A value written below bd binders: each of its indices still points at the binder it pointed at. */
static tr_term lift_c(tr_ctx *c, tr_term v, uint32_t bd) {
  if (bd == 0 || ND(c, v)->loose_bvar == 0) return v;
  return tr_shift_bvar(c, v, (int32_t)bd, 0);
}

static tr_term write_resolve(tr_state *s, tr_term t, bool env);

/* The term with each text marker whose unknown has a value replaced by that value, written out,
 * as text is copied where it is written. *ok becomes false if the unknown of a text marker has no
 * value yet. */
static tr_term resolve_text_c(const tr_state *s, tr_term t, bool *ok, uint32_t rd) {
  tr_ctx *c = s->ctx;
  if (!(BFL(c, t) & BF_TEXT)) return t;
  if (nest_past(rd)) {
    *ok = false;
    return t;
  }
  const tr_node *n = ND(c, t);
  if (n->kind == TR_APP && n->nargs == 1 && is_text_symbol(c, (uint32_t)n->val)) {
    /* write_resolve reads the bindings and changes nothing in the state */
    tr_term v = write_resolve((tr_state *)s, ARG(c, t, 0), true);
    /* a value that is an unknown, or still has text in it, cannot be copied yet (w11 E5) */
    if (node_is_unknown(ND(c, v)) || (BFL(c, v) & BF_TEXT)) {
      *ok = false;
      return t;
    }
    return v;
  }
  if (n->kind == TR_LAM) {
    tr_term b = ARG(c, t, 0), b2 = resolve_text_c(s, b, ok, rd + 1);
    return b2 == b ? t : tr_lam(c, b2);
  }
  if (n->kind == TR_APP && n->nargs > 0) {
    uint32_t k = n->nargs;
    tr_term small[8];
    tr_term *buf = k <= 8 ? small : xrealloc(NULL, (size_t)k * sizeof *buf);
    bool changed = false;
    for (uint32_t i = 0; i < k; i++) {
      tr_term a = ARG(c, t, i);
      buf[i] = resolve_text_c(s, a, ok, rd + 1);
      changed |= buf[i] != a;
    }
    tr_term out = changed ? tr_app(c, (uint32_t)n->val, buf) : t;
    if (buf != small) free(buf);
    return out;
  }
  return t;
}

/* The head of a term written below bd binders. An unknown's value is lifted by bd; behind a text
 * marker it is copied as it stands, written out. A parameterless "(@apply x)" is x. An
 * application (@apply (lam b) a ...) is performed after the text in its arguments is copied; if
 * some of that text has no value yet, or the application is its own result, it is left as it is
 * (the solver then takes it for a place it does not solve, or for exhausted steps). */
/* The steps of redexes a deref may perform, as the specification's defaultEvalFuel: a redex whose
 * steps do not end exhausts the budget. */
#define TR_DEREF_STEPS 10000000u
/* The new terms one deref, writing or resolve may make: past this the steps are exhausted (w11
 * R6-2: c(2^256) id a grows without end within the step bound). */
#define TR_GROWTH_NODES (1u << 23)
/* The walks of substitution and shifting one resolve may make: one contraction can walk a large
 * term once for each binder depth it lifts its argument to. */
#define TR_RESOLVE_WALKS (1ull << 23)
/* The terms a rational-tree resolve may visit (it walks the term as a tree, unfolding each
 * binding once on a path): TCalcSpec.ResolveBound.resolveWork. */
#define TR_RATIONAL_WORK (1u << 22)

static tr_term deref_rec(const tr_state *s, tr_term t, uint32_t bd, uint32_t depth) {
  tr_ctx *c = s->ctx;
  const uint64_t nodes0 = c->nnodes;
  /* a head nested past the bound is not looked through: what is returned is no value (w11 R6-1) */
  if (nest_past(depth)) {
    ((tr_state *)s)->budget_hit = true;
    return t;
  }
  uint64_t steps = 0;
  for (;;) {
    if (s->normalize) t = s->normalize(c, t, s->theory_env);
    const tr_node *n = ND(c, t);
    tr_term b = binding(s, n);
    if (b != TR_NONE) {
      /* the text in a value is copied where it is written, in the value, before the value moves
       * below binders, as the commit writes it; text whose unknown has no value yet moves as it
       * stands, and what the solver finds from it refutes nothing (w11 R5-6, 2026-12-05) */
      if (bd != 0 && c->binder_nodes && (BFL(c, b) & BF_TEXT)) {
        bool text_ok = true;
        tr_term r = resolve_text_c(s, b, &text_ok, depth + 1);
        if (text_ok) b = r;
        else ((tr_state *)s)->declined_guess = true;
      }
      t = lift_c(c, b, bd);
      continue;
    }
    if (c->binder_nodes && n->kind == TR_APP && n->nargs == 1 && is_text_symbol(c, (uint32_t)n->val)) {
      tr_term a0 = ARG(c, t, 0);
      tr_term v = deref_rec(s, a0, 0, depth + 1);
      if (bd == 0) return v;
      /* write_resolve reads the bindings and changes nothing in the state */
      if (!node_is_unknown(ND(c, v))) return write_resolve((tr_state *)s, a0, true);
      return v == a0 ? t : tr_app(c, (uint32_t)n->val, &v);
    }
    if (n->kind == TR_APP && is_apply_symbol(c, (uint32_t)n->val) && n->nargs >= 1) {
      if (n->nargs == 1) return deref_rec(s, ARG(c, t, 0), bd, depth + 1);
      uint32_t na = n->nargs - 1;
      uint32_t sym = (uint32_t)n->val;
      tr_term a0 = ARG(c, t, 0);
      tr_term fn = deref_rec(s, a0, bd, depth + 1);
      const tr_node *nf = ND(c, fn);
      if (nf->kind == TR_LAM ||
          (nf->kind == TR_APP && nf->nargs > 0 && is_apply_symbol(c, (uint32_t)nf->val))) {
        tr_term small[8];
        tr_term *buf = na <= 8 ? small : xrealloc(NULL, na * sizeof *buf);
        bool text_ok = true;
        for (uint32_t i = 0; i < na; i++) {
          buf[i] = ARG(c, t, 1 + i);
          /* text in an argument is copied where it is written, before it moves below binders */
          if (nf->kind == TR_LAM && (BFL(c, buf[i]) & BF_TEXT)) buf[i] = resolve_text_c(s, buf[i], &text_ok, depth + 1);
        }
        if (!text_ok) {
          for (uint32_t i = 0; i < na; i++) buf[i] = ARG(c, t, 1 + i);
          tr_term out = t;
          if (fn != a0) {
            tr_term *full = xrealloc(NULL, (size_t)(na + 1) * sizeof *full);
            full[0] = fn;
            for (uint32_t i = 0; i < na; i++) full[1 + i] = buf[i];
            out = tr_app(c, sym, full);
            free(full);
          }
          if (buf != small) free(buf);
          return out;
        }
        tr_term t2 = tr_beta_reduce(c, fn, buf, na);
        if (buf != small) free(buf);
        /* a redex that steps to itself never ends: its steps are exhausted, it is no value
         * (w11 R6-1, 2026-12-05) */
        if (t2 == t) {
          ((tr_state *)s)->budget_hit = true;
          return t;
        }
        /* each step counts against the budget, and the steps are bounded (w11 E4, 2026-12-05), as
         * are the terms they make (w11 R6-2) */
        if (!fuel_tick((tr_state *)s) || ++steps > TR_DEREF_STEPS || c->nnodes - nodes0 > TR_GROWTH_NODES) {
          ((tr_state *)s)->budget_hit = true;
          return t;
        }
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
      tr_term p = deref_rec(s, ARG(c, t, 0), bd, depth + 1);
      const tr_node *np = ND(c, p);
      if (np->kind == TR_APP && np->nargs == 2 && (uint32_t)np->val == c->pair_sym) {
        t = ARG(c, p, sym == c->snd_sym ? 1u : 0u);
        continue;
      }
    }
    return t;
  }
}

static tr_term deref(const tr_state *s, tr_term t) { return deref_rec(s, t, 0, 0); }
static tr_term deref_at(const tr_state *s, tr_term t, uint32_t bd) { return deref_rec(s, t, bd, 0); }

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

/* A spine argument as a term: a bound variable, or a name coded HO_SPINE_NAME | name. */
#define HO_SPINE_NAME 0x80000000u
static tr_term ho_spine_term_c(tr_ctx *c, uint32_t code) {
  return (code & HO_SPINE_NAME) ? intern(c, TR_NAME, code & ~HO_SPINE_NAME, 0, NULL) : tr_bvar(c, code);
}

/* head applied to the terms args below wrap_arity binders; the head alone where there are none. */
static tr_term ho_build_proj_terms_c(tr_ctx *c, tr_term head, uint32_t wrap_arity, const tr_term *args, uint32_t n) {
  return ho_wrap_lams_c(c, wrap_arity, n > 0 ? tr_apply(c, head, args, n) : head);
}

/* An atom of one pattern's arguments (coded as in a spine) written into the body of an unknown of
 * level lvl applied to xs: the binder of its position, or, for a name the unknown can see, the name
 * (HigherOrder.lean, hoAtomInto). TR_NONE where it is neither. */
static tr_term ho_atom_into_c(tr_state *s, const uint32_t *xs, uint32_t n, uint32_t lvl, uint32_t code) {
  tr_ctx *c = s->ctx;
  for (uint32_t i = 0; i < n; i++)
    if (xs[i] == code) return intern(c, TR_BVAR, (uint64_t)(n - 1 - i), 0, NULL);
  if ((code & HO_SPINE_NAME) && ho_name_level_c(s, code & ~HO_SPINE_NAME) <= lvl) return ho_spine_term_c(c, code);
  return TR_NONE;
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
    /* below a binder a plain unknown is the parameterless pattern: it stands for a term from outside */
    *arity_out = 0;
    *is_miller_out = depth != 0;
    return t;
  }
  if (n->kind == TR_APP && n->nargs == 1 && is_text_symbol(c, (uint32_t)n->val) &&
      is_var(ND(c, ARG(c, t, 0)))) {
    *arity_out = 0;
    *is_miller_out = false;
    return ARG(c, t, 0);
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
  tr_term fn = deref_at(s, ARG(c, t, 0), depth);
  if (!is_var(ND(c, fn))) {
    *arity_out = 0;
    *is_miller_out = false;
    return TR_NONE;
  }
  for (uint32_t i = 0; i < arity; i++) {
    tr_term ai = deref_at(s, ARG(c, t, 1 + i), depth);
    const tr_node *na = ND(c, ai);
    /* an argument is a variable bound below the binders, or a name of a level above the unknown's,
     * coded HO_SPINE_NAME | name (HigherOrder.lean, hoAsMillerFlex) */
    uint32_t y;
    if (na->kind == TR_BVAR && na->val < depth) y = (uint32_t)na->val;
    else if (na->kind == TR_NAME && na->val < HO_SPINE_NAME &&
             ho_var_level_c(s, fn) < ho_name_level_c(s, (uint32_t)na->val))
      y = HO_SPINE_NAME | (uint32_t)na->val;
    else {
      *arity_out = 0;
      *is_miller_out = false;
      return TR_NONE;
    }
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
  if (nest_past(depth)) return -1;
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

/* An application (@apply F a ...) that deref_rec left as it is although F, its bindings looked
 * through, is a binder: its own result, too deep, or out of steps, when no argument has text. Such
 * a term has no written form: the steps are exhausted. F may be an unknown bound to the binder
 * (w11 R6-1, 2026-12-05). */
static bool redex_without_form_c(tr_state *s, tr_term x) {
  tr_ctx *c = s->ctx;
  const tr_node *n = ND(c, x);
  if (n->kind != TR_APP || n->nargs < 2 || !is_apply_symbol(c, (uint32_t)n->val)) return false;
  if (ND(c, deref(s, ARG(c, x, 0)))->kind != TR_LAM) return false;
  for (uint32_t i = 1; i < n->nargs; i++)
    if (BFL(c, ARG(c, x, i)) & BF_TEXT) return false;
  return true;
}

/* A term outside what the solver solves, once its bindings are looked through and it is no
 * pattern: a place not spelled out (a text marker, or an application whose head a solution may
 * change), or with the pair laws a projection that is not performed, alone or as the head of an
 * application. A solution may make it a term of another form: an equation with one is not solved
 * by making the parts of the two sides one, and a failure on it refutes nothing. */
static bool ho_outside_c(const tr_state *s, tr_term x) {
  const tr_ctx *c = s->ctx;
  const tr_node *n = ND(c, x);
  if (n->kind != TR_APP) return false;
  uint32_t sym = (uint32_t)n->val;
  bool proj = s->pair_eta_enabled && n->nargs == 1 &&
              ((c->fst_sym != TR_NIL && sym == c->fst_sym) || (c->snd_sym != TR_NIL && sym == c->snd_sym));
  if (proj || is_text_symbol(c, sym)) return true;
  if (!is_apply_symbol(c, sym) || n->nargs == 0) return false;
  if (n->nargs == 1) return true;
  const tr_node *h = ND(c, ARG(c, x, 0));
  if (!rigid_head_node(c, h)) return true;
  return s->pair_eta_enabled && h->kind == TR_APP && h->nargs == 1 &&
         ((c->fst_sym != TR_NIL && (uint32_t)h->val == c->fst_sym) ||
          (c->snd_sym != TR_NIL && (uint32_t)h->val == c->snd_sym));
}

static tr_term ho_as_miller_flex_c(const tr_state *s, uint32_t depth, tr_term t,
                                   uint32_t *ys, uint32_t *arity_out, bool *is_miller_out);

/* Does the term hold, anywhere in it once its bindings are looked through, a part outside what the
 * solver solves? With the recursion bound reached the answer is yes. */
static bool ho_meets_outside_c(tr_state *s, tr_term t, uint32_t depth, uint32_t rd) {
  if (nest_past(rd)) return true;
  tr_ctx *c = s->ctx;
  tr_term x = deref_at(s, t, depth);
  if (ho_outside_c(s, x)) {
    uint32_t ys[TC_X86_HO_MAX_ARITY], ar = 0;
    bool m = false;
    if (ho_as_miller_flex_c(s, depth, x, ys, &ar, &m) == TR_NONE) return true;
  }
  const tr_node *n = ND(c, x);
  if (n->kind == TR_LAM) return ho_meets_outside_c(s, ARG(c, x, 0), depth + 1, rd + 1);
  if (n->kind == TR_APP)
    for (uint32_t i = 0; i < n->nargs; i++)
      if (ho_meets_outside_c(s, ARG(c, x, i), depth, rd + 1)) return true;
  return false;
}

static int ho_same_rec_c(tr_state *s, tr_term a, tr_term b, uint32_t bd, uint32_t depth) {
  if (nest_past(depth)) return TC_X86_NEEDS_HOST;
  if (!fuel_tick(s)) return TC_X86_BUDGET;
  tr_ctx *c = s->ctx;
  tr_term x = deref_at(s, a, bd), y = deref_at(s, b, bd);
  /* a side whose steps were exhausted is no value: it is neither equal to nor apart from the other */
  if (s->budget_hit) return TC_X86_BUDGET;
  if (x == y) return TC_X86_TRUE;
  if (redex_without_form_c(s, x) || redex_without_form_c(s, y)) return TC_X86_BUDGET;
  const tr_node *nx = ND(c, x), *ny = ND(c, y);
  if (nx->kind == TR_LAM && ny->kind == TR_LAM)
    return ho_same_rec_c(s, ARG(c, x, 0), ARG(c, y, 0), bd + 1, depth + 1);
  if (nx->kind == TR_LAM) {
    if (!s->eta_enabled) return TC_X86_FALSE;
    tr_term y_sh = tr_shift_bvar(c, y, 1, 0);
    tr_term bv0 = tr_bvar(c, 0);
    tr_term y_exp = tr_beta_reduce(c, y_sh, &bv0, 1);
    return ho_same_rec_c(s, ARG(c, x, 0), y_exp, bd + 1, depth + 1);
  }
  if (ny->kind == TR_LAM) {
    if (!s->eta_enabled) return TC_X86_FALSE;
    return ho_same_rec_c(s, y, x, bd, depth);
  }
  if (s->pair_eta_enabled && c->pair_sym != TR_NIL && c->fst_sym != TR_NIL && c->snd_sym != TR_NIL) {
    bool px = ho_is_pair_term(c, x), py = ho_is_pair_term(c, y);
    if (px && !py) {
      tr_term fy = tr_app(c, c->fst_sym, &y);
      int r = ho_same_rec_c(s, ARG(c, x, 0), fy, bd, depth + 1);
      if (r != TC_X86_TRUE) return r;
      tr_term sy = tr_app(c, c->snd_sym, &y);
      return ho_same_rec_c(s, ARG(c, x, 1), sy, bd, depth + 1);
    }
    if (!px && py) return ho_same_rec_c(s, y, x, bd, depth);
  }
  if (nx->kind == TR_APP && ny->kind == TR_APP && nx->val == ny->val && nx->nargs == ny->nargs) {
    uint32_t k = nx->nargs;
    for (uint32_t i = 0; i < k; i++) {
      int r = ho_same_rec_c(s, ARG(c, x, i), ARG(c, y, i), bd, depth + 1);
      if (r != TC_X86_TRUE) return r;
    }
    return TC_X86_TRUE;
  }
  return TC_X86_FALSE;
}

typedef struct {
  uint32_t base; /* binders around the term being lowered */
  uint32_t depth;
  uint32_t arity;
  tr_term fn_var;
  uint32_t fn_level;
  const uint32_t *ys;
} ho_pctx;

/* The names of a term the pruning would meet: one the unknown is applied to (spine), or one of a
 * higher level than the unknown's (escape). */
typedef struct {
  const tr_state *s;
  const ho_pctx *pc;
  bool spine, escape;
} prune_names;

static bool prune_name_visit(uint32_t name, void *data) {
  prune_names *pn = data;
  for (uint32_t pos = 0; pos < pn->pc->arity; pos++)
    if (name < HO_SPINE_NAME && pn->pc->ys[pos] == (HO_SPINE_NAME | name)) {
      pn->spine = true;
      return false;
    }
  if (ho_name_level_c(pn->s, name) > pn->pc->fn_level) {
    pn->escape = true;
    return false;
  }
  return true;
}

static int64_t ho_prune_rename_rec_c(tr_state *s, const ho_pctx *pc, uint32_t extra,
                                     tr_term term, uint32_t rdepth, bool prune, dag_memo *memo) {
  tr_ctx *c = s->ctx;
  tr_term t = deref_at(s, term, pc->base + extra);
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
  /* A term with no unknown, no fresh slot, no application a solution may change and no index past
   * its own binders is its own pruning and renaming when no name in it is one the unknown is applied
   * to: then the walk only checks the levels of its names, which a visit of its names does without
   * walking it, however deep it is (w11 RB-3: a deep binder chain was walked to the nesting bound) */
  if (!(n->flags & (TR_FLAG_OPEN | TR_FLAG_HAS_FRESH | active_apply)) && n->loose_bvar < 65535u &&
      n->loose_bvar <= extra) {
    prune_names pn = {s, pc, false, false};
    tr_term_visit_names(c, t, 0, prune_name_visit, &pn);
    if (pn.escape) return 0; /* eigenvariable escape */
    if (!pn.spine) return (int64_t)t;
  }
  if (nest_past(rdepth)) return TC_X86_NEEDS_HOST;
  bool can_memo = memo != NULL && !(n->flags & TR_FLAG_OPEN);
  uint64_t mkey = ((uint64_t)t << 32) | extra;
  if (can_memo) {
    tr_term cached = TR_NONE;
    if (dag_memo_get(memo, mkey, &cached)) return (int64_t)cached;
  }
  if (n->kind == TR_NAME) {
    /* a name the unknown is applied to becomes the binder of its position (closing); another of a
     * higher level escapes */
    if (n->val < HO_SPINE_NAME)
      for (uint32_t pos = 0; pos < pc->arity; pos++)
        if (pc->ys[pos] == (HO_SPINE_NAME | (uint32_t)n->val))
          return (int64_t)intern(c, TR_BVAR, (uint64_t)extra + (pc->arity - 1 - pos), 0, NULL);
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
    if (!prune) return 0;
    tr_term z = ho_fresh_local_c(s, pc->fn_level);
    if (z == TR_NONE) return TC_X86_NEEDS_HOST;
    bind_node(s, t, z);
    return (int64_t)z;
  }
  if (n->kind == TR_LAM) {
    int64_t b = ho_prune_rename_rec_c(s, pc, extra + 1, ARG(c, t, 0), rdepth + 1, prune, memo);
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
      tr_term g = deref_at(s, ARG(c, t, 0), pc->base + extra);
      if (g == pc->fn_var) return 0; /* occurs */
      if (is_var(ND(c, g))) {
        /* g's arguments: variables bound below, or names of a level above g's (coded with the top
         * bit), each distinct */
        const uint64_t u_name = 1ull << 63;
        uint64_t u_buf[TC_X86_HO_MAX_ARITY];
        uint32_t lvl_g0 = ho_var_level_c(s, g);
        bool ok_sp = true;
        for (uint32_t j = 0; j < b; j++) {
          tr_term aj = deref_at(s, ARG(c, t, 1 + j), pc->base + extra);
          const tr_node *na = ND(c, aj);
          uint64_t uj;
          if (na->kind == TR_BVAR && na->val < (uint64_t)extra + pc->depth) uj = na->val;
          else if (na->kind == TR_NAME && na->val < HO_SPINE_NAME && lvl_g0 < ho_name_level_c(s, (uint32_t)na->val))
            uj = u_name | na->val;
          else {
            ok_sp = false;
            break;
          }
          for (uint32_t q = 0; q < j; q++)
            if (u_buf[q] == uj) {
              ok_sp = false;
              break;
            }
          if (!ok_sp) break;
          u_buf[j] = uj;
        }
        if (ok_sp) {
          /* each argument written into the outer value's body: a variable bound inside stays, one
           * the outer unknown is applied to becomes its binder, a name it is applied to becomes its
           * binder, a name it can see stays; any other is dropped from g's arguments */
          uint32_t kept_g[TC_X86_HO_MAX_ARITY];
          tr_term mapped[TC_X86_HO_MAX_ARITY];
          uint32_t nkept = 0;
          bool any_dropped = false;
          for (uint32_t j = 0; j < b; j++) {
            uint64_t uj = u_buf[j];
            tr_term m = TR_NONE;
            if (uj & u_name) {
              uint32_t nm = (uint32_t)(uj & ~u_name);
              for (uint32_t pos = 0; m == TR_NONE && pos < pc->arity; pos++)
                if (pc->ys[pos] == (HO_SPINE_NAME | nm))
                  m = intern(c, TR_BVAR, (uint64_t)extra + (pc->arity - 1 - pos), 0, NULL);
              if (m == TR_NONE && ho_name_level_c(s, nm) <= pc->fn_level) m = intern(c, TR_NAME, nm, 0, NULL);
            } else if (uj < extra) {
              m = intern(c, TR_BVAR, uj, 0, NULL);
            } else {
              uint64_t idx = uj - extra;
              for (uint32_t pos = 0; m == TR_NONE && pos < pc->arity; pos++)
                if (pc->ys[pos] == idx) m = intern(c, TR_BVAR, (uint64_t)extra + (pc->arity - 1 - pos), 0, NULL);
            }
            if (m != TR_NONE) {
              kept_g[nkept] = b - 1 - j;
              mapped[nkept++] = m;
            } else any_dropped = true;
          }
          uint32_t lvl_g = ho_var_level_c(s, g);
          if (any_dropped || lvl_g > pc->fn_level) {
            if (!prune) return 0;
            uint32_t min_lvl = lvl_g < pc->fn_level ? lvl_g : pc->fn_level;
            tr_term H = ho_fresh_local_c(s, min_lvl);
            if (H == TR_NONE) return TC_X86_NEEDS_HOST;
            tr_term g_sol = ho_build_proj_c(c, H, b, kept_g, nkept);
            bind_node(s, g, g_sol);
            return (int64_t)ho_build_proj_terms_c(c, H, 0, mapped, nkept);
          }
        }
      }
    }
    /* A blocked application may discard an argument when its head is bound.
     * Move its syntax if it fits, without narrowing any unknown inside it. */
    bool prune_args = prune && !ho_outside_c(s, t);
    tr_term small[8];
    tr_term *buf = nargs <= 8 ? small : xrealloc(NULL, (size_t)nargs * sizeof *buf);
    for (uint32_t i = 0; i < nargs; i++) {
      int64_t r = ho_prune_rename_rec_c(s, pc, extra, ARG(c, t, i), rdepth + 1, prune_args, memo);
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
      /* text left in the arguments has no value yet: it is not moved below binders */
      bool text = false;
      for (uint32_t i = 1; ND(c, buf[0])->kind == TR_LAM && i < nargs; i++) text |= (BFL(c, buf[i]) & BF_TEXT) != 0;
      out = text ? tr_app(c, sym, buf) : tr_beta_reduce(c, buf[0], buf + 1, nargs - 1);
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
  int64_t r = ho_prune_rename_rec_c(s, pc, extra, term, rdepth, true, &memo);
  free(memo.tab);
  return r;
}

typedef struct {
  tr_term left, right;
  uint32_t depth, nesting;
} ho_equation;

typedef struct {
  ho_equation *items;
  size_t count, capacity;
} ho_pending;

static int ho_schedule_c(tr_state *s, ho_pending *pending, ho_equation equation);

static int ho_unify_rec_c(tr_state *s, ho_pending *pending, tr_term a, tr_term b,
                          uint32_t depth, uint32_t rdepth) {
  if (nest_past(rdepth)) return TC_X86_NEEDS_HOST;
  if (!fuel_tick(s)) return TC_X86_BUDGET;
  tr_ctx *c = s->ctx;
  tr_term x = deref_at(s, a, depth), y = deref_at(s, b, depth);
  if (s->budget_hit) return TC_X86_BUDGET;
  if (x == y) return TC_X86_TRUE;
  if (redex_without_form_c(s, x) || redex_without_form_c(s, y)) return TC_X86_BUDGET;
  if (s->eta_enabled || s->pair_eta_enabled) {
    int sm = ho_same_rec_c(s, x, y, depth, 0);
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
    /* Flex-flex, distinct heads: each argument of one written into the body of the other, as a binder
     * of that one or a name it can see (HigherOrder.lean, hoAtomInto) */
    uint32_t L1 = ho_var_level_c(s, fn1), L2 = ho_var_level_c(s, fn2);
    tr_term p1[TC_X86_HO_MAX_ARITY], p2[TC_X86_HO_MAX_ARITY];
    bool zs_into_ys = true;
    for (uint32_t j = 0; zs_into_ys && j < ar2; j++) {
      p1[j] = ho_atom_into_c(s, ys, ar1, L1, zs[j]);
      zs_into_ys = p1[j] != TR_NONE;
    }
    bool ys_into_zs = true;
    for (uint32_t i = 0; ys_into_zs && i < ar1; i++) {
      p2[i] = ho_atom_into_c(s, zs, ar2, L2, ys[i]);
      ys_into_zs = p2[i] != TR_NONE;
    }
    bool can1 = zs_into_ys && L2 <= L1;
    bool can2 = ys_into_zs && L1 <= L2;
    if (can1 && (!can2 || bind_first(ND(c, fn1), ND(c, fn2)))) {
      bind_node(s, fn1, ho_build_proj_terms_c(c, fn2, ar1, p1, ar2));
      return TC_X86_TRUE;
    }
    if (can2) {
      bind_node(s, fn2, ho_build_proj_terms_c(c, fn1, ar2, p2, ar1));
      return TC_X86_TRUE;
    }
    /* a common unknown of the lower level, applied to the atoms both can express */
    uint32_t min_lvl = L1 < L2 ? L1 : L2;
    tr_term H = ho_fresh_local_c(s, min_lvl);
    if (H == TR_NONE) return TC_X86_NEEDS_HOST;
    uint32_t common[2 * TC_X86_HO_MAX_ARITY], nw = 0;
    for (uint32_t i = 0; i < ar1; i++)
      if (ho_atom_into_c(s, zs, ar2, L2, ys[i]) != TR_NONE) common[nw++] = ys[i];
    for (uint32_t j = 0; j < ar2; j++) {
      bool in_ys = false;
      for (uint32_t i = 0; !in_ys && i < ar1; i++) in_ys = ys[i] == zs[j];
      if (!in_ys && ho_atom_into_c(s, ys, ar1, L1, zs[j]) != TR_NONE) common[nw++] = zs[j];
    }
    tr_term q1[2 * TC_X86_HO_MAX_ARITY], q2[2 * TC_X86_HO_MAX_ARITY];
    for (uint32_t k = 0; k < nw; k++) {
      q1[k] = ho_atom_into_c(s, ys, ar1, L1, common[k]);
      q2[k] = ho_atom_into_c(s, zs, ar2, L2, common[k]);
    }
    bind_node(s, fn1, ho_build_proj_terms_c(c, H, ar1, q1, nw));
    bind_node(s, fn2, ho_build_proj_terms_c(c, H, ar2, q2, nw));
    return TC_X86_TRUE;
  }
  if ((fn1 == TR_NONE && fn2 != TR_NONE) || (fn1 != TR_NONE && fn2 != TR_NONE && m1 && !m2))
    return ho_unify_rec_c(s, pending, y, x, depth, rdepth + 1);
  if (fn1 != TR_NONE) {
    /* Left flex vs right rigid (or bare body var vs Miller spine) */
    if (s->pair_eta_enabled && ar1 == 0 && ho_is_pair_term(c, y)) {
      int pm = ho_occurs_pair_mode_c(s, fn1, y, 0);
      if (pm < 0) return TC_X86_NEEDS_HOST;
      if (pm == 2) {
        /* the unknown occurs in the pair: no value, unless a part a solution may change drops it
         * (w11 E2) */
        if (ho_meets_outside_c(s, y, depth, rdepth + 1)) s->declined_guess = true;
        return TC_X86_FALSE;
      }
      if (pm == 1) {
        uint32_t lvl = ho_var_level_c(s, fn1);
        tr_term z0 = ho_fresh_local_c(s, lvl);
        tr_term z1 = ho_fresh_local_c(s, lvl);
        if (z0 == TR_NONE || z1 == TR_NONE) return TC_X86_NEEDS_HOST;
        tr_term pa[2] = {z0, z1};
        tr_term pz = tr_app(c, c->pair_sym, pa);
        bind_node(s, fn1, pz);
        return ho_unify_rec_c(s, pending, pz, y, depth, rdepth + 1);
      }
    }
    ho_pctx pctx = {depth, m1 ? depth : 0u, ar1, fn1, ho_var_level_c(s, fn1), ys};
    int64_t body = ho_prune_rename_c(s, &pctx, 0, y, rdepth + 1);
    if (body == 0) {
      /* no value: the unknown occurs in y, or y keeps a bound variable the unknown is not applied
       * to. Where y holds a part outside what the solver solves, a solution may drop that part,
       * and nothing is refuted. */
      if (ho_meets_outside_c(s, y, depth, rdepth + 1)) s->declined_guess = true;
      return TC_X86_FALSE;
    }
    if (body < 0) return (int)body;
    /* Text asked for below a binder is bound as it stands; lowering has only checked it. */
    bool as_text = !m1 && depth != 0 && ar1 == 0 && !s->has_any_levels && !s->firing_levels;
    tr_term sol = as_text ? y : ho_wrap_lams_c(c, ar1, (tr_term)body);
    bind_node(s, fn1, sol);
    return TC_X86_TRUE;
  }
  /* Rigid-rigid. A side outside what the solver solves: the firing's own equation is not solved by
   * the form of the two sides, and its failure refutes nothing. Where only existence is asked, the
   * form is still tried: a solution found that way is a solution. */
  if (ho_outside_c(s, x) || ho_outside_c(s, y)) {
    s->declined_guess = true;
    if (!s->may_guess) return TC_X86_FALSE;
  }
  const tr_node *nx = ND(c, x), *ny = ND(c, y);
  if (nx->kind == TR_LAM && ny->kind == TR_LAM)
    return ho_unify_rec_c(s, pending, ARG(c, x, 0), ARG(c, y, 0), depth + 1, rdepth + 1);
  /* With the pair laws every term is the pair of its projections, a binder as well: a binder
   * against a pair is read by the pair laws below, not refused (w11 E-F, as the OCaml twin). */
  bool pair_side = s->pair_eta_enabled && c->pair_sym != TR_NIL && c->fst_sym != TR_NIL &&
                   c->snd_sym != TR_NIL && (ho_is_pair_term(c, x) || ho_is_pair_term(c, y));
  if (nx->kind == TR_LAM && (s->eta_enabled || !pair_side)) {
    if (!s->eta_enabled) return TC_X86_FALSE;
    tr_term y_sh = tr_shift_bvar(c, y, 1, 0);
    tr_term bv0 = tr_bvar(c, 0);
    tr_term y_exp = tr_beta_reduce(c, y_sh, &bv0, 1);
    return ho_unify_rec_c(s, pending, ARG(c, x, 0), y_exp, depth + 1, rdepth + 1);
  }
  if (ny->kind == TR_LAM && (s->eta_enabled || !pair_side)) {
    if (!s->eta_enabled) return TC_X86_FALSE;
    return ho_unify_rec_c(s, pending, y, x, depth, rdepth + 1);
  }
  if (s->pair_eta_enabled && c->pair_sym != TR_NIL && c->fst_sym != TR_NIL && c->snd_sym != TR_NIL) {
    bool px = ho_is_pair_term(c, x), py = ho_is_pair_term(c, y);
    if (px && !py) {
      tr_term fy = tr_app(c, c->fst_sym, &y);
      int r = ho_schedule_c(s, pending, (ho_equation){ARG(c, x, 0), fy, depth, rdepth + 1});
      if (r != TC_X86_TRUE) return r;
      tr_term sy = tr_app(c, c->snd_sym, &y);
      return ho_schedule_c(s, pending, (ho_equation){ARG(c, x, 1), sy, depth, rdepth + 1});
    }
    if (!px && py) return ho_unify_rec_c(s, pending, y, x, depth, rdepth + 1);
  }
  if (nx->kind == TR_APP && ny->kind == TR_APP && nx->val == ny->val && nx->nargs == ny->nargs) {
    uint32_t k = nx->nargs;
    for (uint32_t i = 0; i < k; i++) {
      int r = ho_schedule_c(s, pending, (ho_equation){ARG(c, x, i), ARG(c, y, i), depth, rdepth + 1});
      if (r != TC_X86_TRUE) return r;
    }
    return TC_X86_TRUE;
  }
  return TC_X86_FALSE;
}

/* A declined equation waits with its original scope. Assignments from its
 * inconclusive attempt cannot be used by the rest of the conjunction. */
static int ho_schedule_c(tr_state *s, ho_pending *pending, ho_equation equation) {
  size_t mark = s->ntrail, waiting = pending->count;
  uint32_t top = s->ho_top;
  bool declined = s->declined_guess;
  s->declined_guess = false;
  int r = ho_unify_rec_c(s, pending, equation.left, equation.right, equation.depth, equation.nesting);
  if (r != TC_X86_FALSE || !s->declined_guess) {
    s->declined_guess |= declined;
    return r;
  }
  undo(s, mark);
  s->ho_top = top;
  s->declined_guess = declined;
  pending->count = waiting;
  if (waiting == pending->capacity) {
    if (pending->capacity > SIZE_MAX / 2 / sizeof *pending->items) return TC_X86_NEEDS_HOST;
    size_t capacity = pending->capacity ? 2 * pending->capacity : 8;
    ho_equation *items = realloc(pending->items, capacity * sizeof *items);
    if (!items) return TC_X86_NEEDS_HOST;
    pending->items = items;
    pending->capacity = capacity;
  }
  pending->items[pending->count++] = equation;
  return TC_X86_TRUE;
}

/* Dependent applications become candidates again only after a new binding.
 * The pending tail is appended in the same order as the equations visited. */
static int ho_resume_c(tr_state *s, ho_pending *pending, size_t before) {
  while (pending->count) {
    if (s->ntrail == before) {
      s->declined_guess = true;
      return TC_X86_FALSE;
    }
    before = s->ntrail;
    size_t waiting = pending->count;
    for (size_t i = 0; i < waiting; ++i) {
      ho_equation equation = pending->items[i];
      int r = ho_schedule_c(s, pending, equation);
      if (r != TC_X86_TRUE) return r;
    }
    pending->count -= waiting;
    memmove(pending->items, pending->items + waiting, pending->count * sizeof *pending->items);
  }
  return TC_X86_TRUE;
}

static int ho_unify_equations_c(tr_state *s, const tr_term *pat, const tr_term *lab, size_t nuse,
                                const tr_term *tells, size_t ntells) {
  size_t mark = s->ntrail;
  uint32_t saved_top = s->ho_top;
  ho_pending pending = {0};
  int r = TC_X86_TRUE;
  for (size_t i = 0; r == TC_X86_TRUE && i < nuse; ++i)
    r = ho_schedule_c(s, &pending, (ho_equation){pat[i], lab[i], 0, 0});
  for (size_t i = 0; r == TC_X86_TRUE && i < ntells; ++i)
    r = ho_schedule_c(s, &pending, (ho_equation){tells[2 * i], tells[2 * i + 1], 0, 0});
  if (r == TC_X86_TRUE) r = ho_resume_c(s, &pending, mark);
  free(pending.items);
  if (r != TC_X86_TRUE) {
    undo(s, mark);
    s->ho_top = saved_top;
  }
  return r;
}

static int ho_unify_c(tr_state *s, tr_term a, tr_term b) {
  return ho_unify_equations_c(s, &a, &b, 1, NULL, 0);
}

static int ho_equation_verdict(tr_state *s, const tr_term *pat, const tr_term *lab, size_t nuse,
                               const tr_term *tells, size_t ntells) {
  int r = ho_unify_equations_c(s, pat, lab, nuse, tells, ntells);
  return r == TC_X86_FALSE && s->declined_guess ? TC_X86_UNDETERMINED : r;
}

static int ho_separated_c(tr_state *s) {
  for (size_t i = 0; i < s->nds; i++) {
    if (!s->ds[i].live) continue;
    int r = ho_same_rec_c(s, s->ds[i].left, s->ds[i].right, 0, 0);
    if (r < 0) return r;
    if (r == TC_X86_TRUE) return TC_X86_FALSE;
  }
  for (size_t i = 0; i < s->ntold; i++) {
    int r = ho_same_rec_c(s, s->told[i].left, s->told[i].right, 0, 0);
    if (r < 0) return r;
    if (r == TC_X86_TRUE) return TC_X86_FALSE;
  }
  return TC_X86_TRUE;
}

/* Only existence is asked, so a solution found by making the heads and the arguments of two
 * applications one counts. *inside: the solver stayed inside what it solves; only then does "none
 * found" say that there is none. */
static int ho_possible_c(tr_state *s, tr_term a, tr_term b, bool *inside) {
  size_t mark = s->ntrail;
  uint32_t saved_top = s->ho_top;
  bool saved_guess = s->may_guess, saved_declined = s->declined_guess;
  s->may_guess = true;
  s->declined_guess = false;
  int r = ho_unify_c(s, a, b);
  if (r == TC_X86_TRUE) r = ho_separated_c(s);
  if (inside) *inside = !s->declined_guess;
  undo(s, mark);
  s->ho_top = saved_top;
  s->may_guess = saved_guess;
  s->declined_guess = saved_declined;
  return r;
}

static bool ho_needed_for_pair(const tr_state *s, tr_term a, tr_term b) {
  if (s->eta_enabled || s->pair_eta_enabled || s->has_any_levels || s->firing_levels || s->has_ho_terms) return true;
  /* A firing that can meet a binder form is decided by the binder-aware routines throughout
   * (decide sets firing_binders). Any other firing meets none, and its DAG routines and the
   * x86-64 images stay in lockstep. */
  if (s->firing_binders) return true;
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
  if (ho_needed_for_pair(s, a, b)) return ho_same_rec_c(s, a, b, 0, 0) == TC_X86_TRUE;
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
    /* a text marker is no constructor: like an application, it may become anything */
    if (((nx->flags | ny->flags) & TR_FLAG_HAS_APPLY) ||
        (c->binder_nodes && ((c->bflags[x] | c->bflags[y]) & BF_TEXT))) {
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
          /* a side whose steps were exhausted is no value: nothing is decided (w11 R6-1) */
          if (s->budget_hit) return TC_X86_FALSE;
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

static bool possible(tr_state *s, tr_term a, tr_term b, bool *inside) {
  size_t mark = s->ntrail;
  bool saved_guess = s->may_guess, saved_declined = s->declined_guess;
  s->may_guess = true;
  s->declined_guess = false;
  bool ok = unify(s, a, b) && !s->budget_hit && separated_raw(s) > 0 && !s->budget_hit;
  if (inside) *inside = !s->declined_guess;
  undo(s, mark);
  s->may_guess = saved_guess;
  s->declined_guess = saved_declined;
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

static uint64_t c_nodes_grown(const tr_state *s) { return s->ctx->nnodes - s->resolve_nodes0; }

/* Recursively beta/pair-beta normalize a term produced by tr_beta_reduce during RESOLVE. The
 * applications it performs are bounded as the deref's, and so is its nesting; past a bound the
 * steps are exhausted (budget_hit) and the term is left as it is (w11 R6-2). Each subterm is
 * normalized once (memo): walked as a tree, a shared term is exponential. */
static tr_term norm_reduced_rec(const tr_state *s, tr_term t, uint32_t depth, dag_memo *memo) {
  if (nest_past(depth) || ((tr_state *)s)->resolve_steps > TR_DEREF_STEPS ||
      c_nodes_grown(s) > TR_GROWTH_NODES) {
    ((tr_state *)s)->budget_hit = true;
    return t;
  }
  tr_ctx *c = s->ctx;
  const tr_node *n = ND(c, t);
  if (n->kind != TR_LAM && (n->kind != TR_APP || n->nargs == 0)) return t;
  tr_term done = TR_NONE;
  if (dag_memo_get(memo, t, &done)) return done;
  tr_term out = t;
  if (n->kind == TR_LAM) {
    tr_term b = ARG(c, t, 0);
    tr_term b2 = norm_reduced_rec(s, b, depth + 1, memo);
    out = b2 == b ? t : tr_lam(c, b2);
  } else {
    uint32_t k = n->nargs, sym = (uint32_t)n->val;
    tr_term small[8];
    tr_term *buf = k <= 8 ? small : xrealloc(NULL, (size_t)k * sizeof *buf);
    bool changed = false;
    for (uint32_t i = 0; i < k; i++) {
      tr_term a = ARG(c, t, i);
      buf[i] = norm_reduced_rec(s, a, depth + 1, memo);
      changed |= buf[i] != a;
    }
    if (is_apply_symbol(c, sym) && k >= 2 &&
        (ND(c, buf[0])->kind == TR_LAM ||
         (ND(c, buf[0])->kind == TR_APP && ND(c, buf[0])->nargs > 0 &&
          is_apply_symbol(c, (uint32_t)ND(c, buf[0])->val)))) {
      bool was_lam = ND(c, buf[0])->kind == TR_LAM;
      if (++((tr_state *)s)->resolve_steps > TR_DEREF_STEPS || c_nodes_grown(s) > TR_GROWTH_NODES) {
        ((tr_state *)s)->budget_hit = true;
        out = changed ? tr_app(c, sym, buf) : t;
      } else {
        out = tr_beta_reduce(c, buf[0], buf + 1, k - 1);
        if (c->bv_out) ((tr_state *)s)->budget_hit = true;
        else if (was_lam && out != t) out = norm_reduced_rec(s, out, depth + 1, memo);
      }
    } else if (s->pair_eta_enabled && k == 1 && c->pair_sym != TR_NIL &&
               (sym == c->fst_sym || sym == c->snd_sym) && ho_is_pair_term(c, buf[0])) {
      out = ARG(c, buf[0], sym == c->snd_sym ? 1u : 0u);
    } else if (changed) {
      out = tr_app(c, sym, buf);
    }
    if (buf != small) free(buf);
  }
  dag_memo_put(memo, t, out);
  return out;
}

static tr_term norm_reduced_c(const tr_state *s, tr_term t, uint32_t depth) {
  dag_memo memo = {NULL, 0, 0};
  tr_term out = norm_reduced_rec(s, t, depth, &memo);
  free(memo.tab);
  return out;
}

static tr_term rebuild_rational_rec(tr_state *s, const rebuild *rb, tr_term t,
                                    uint32_t *act_var, size_t nvar,
                                    uint32_t *act_loc, size_t nloc,
                                    uint32_t depth) {
  tr_ctx *c = s->ctx;
  /* past the nesting bound, or past the resolve's work, the writing is cut off: the steps are
   * exhausted, and what is returned is no value (w11 RB-1: it was returned as written) */
  if (depth > law_bound || nest_past(depth) || ++s->resolve_steps > TR_RATIONAL_WORK) {
    s->budget_hit = true;
    return t;
  }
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
  s->resolve_steps = 0;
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
        /* the applications a resolve performs are bounded (w11 R6-2): past the bound the
         * application is left as it is */
        if (++s->resolve_steps > TR_DEREF_STEPS || c_nodes_grown(s) > TR_GROWTH_NODES) {
          r = changed ? tr_app(c, sym, args) : t;
        } else {
          r = tr_beta_reduce(c, args[0], args + 1, k - 1);
          if (was_lam) r = norm_reduced_c(s, r, 0);
        }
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

/* ============================================================================================
 * Writing a term out below binders, and the check that decides a firing.
 *
 * settle_rec proposes what a firing publishes (the bindings, the made atoms). write_term is the
 * instance of a term under the bindings, with the exposed applications performed: an unknown's
 * value is lifted by the number of binders it is written under, and behind a text marker it is
 * copied as it stands. binder_check refuses the firing unless the proposal is that instance and
 * every solved equation holds when both sides are written out. Mirrors hoSettleTermAux,
 * hoInstance, hoNormFuel and hoChecked of lean/TCalcSpec.
 * ========================================================================================== */

static tr_term text_of_c(tr_ctx *c, tr_term v) {
  return node_is_unknown(ND(c, v)) ? tr_app(c, tr_symbol(c, "@text", 1), &v) : v;
}

typedef struct {
  tr_state *s;
  uint32_t *promote; /* frame variable each unbound local becomes */
  uint32_t *nvars;
  bool failed;       /* recursion bound reached */
} settle_ctx;

static tr_term settle_rec(settle_ctx *x, tr_term t, uint32_t bd, bool keep, uint32_t rd);

/* The settled arguments of t into buf. */
static void settle_args(settle_ctx *x, tr_term t, tr_term *buf, uint32_t bd, bool keep, uint32_t rd) {
  tr_ctx *c = x->s->ctx;
  uint32_t k = ND(c, t)->nargs;
  for (uint32_t i = 0; i < k; i++) buf[i] = settle_rec(x, ARG(c, t, i), bd, keep, rd + 1);
}

static bool is_apply_app(const tr_ctx *c, tr_term t) {
  const tr_node *n = ND(c, t);
  return n->kind == TR_APP && is_apply_symbol(c, (uint32_t)n->val);
}

static tr_term settle_rec(settle_ctx *x, tr_term t, uint32_t bd, bool keep, uint32_t rd) {
  tr_state *s = x->s;
  tr_ctx *c = s->ctx;
  const tr_node *n = ND(c, t);
  if (nest_past(rd)) {
    x->failed = true;
    return t;
  }
  if (n->kind == TR_LOCAL) {
    if (keep) return t;
    tr_term b = binding(s, n);
    if (b != TR_NONE) return lift_c(c, settle_rec(x, b, 0, false, rd + 1), bd);
    uint64_t val = n->val;
    if (x->promote[val] == TR_NIL) {
      uint32_t nv = (*x->nvars)++;
      x->promote[val] = nv;
      ensure_vars(s, *x->nvars);
      uint32_t lvl = (s->local_level && val < s->capenv) ? s->local_level[val] : 0u;
      s->var_level[nv] = lvl;
      if (lvl > 0) s->has_any_levels = true;
    }
    return tr_var(c, x->promote[val]);
  }
  if (n->kind == TR_VAR) {
    tr_term b = binding(s, n);
    return b != TR_NONE ? lift_c(c, settle_rec(x, b, 0, false, rd + 1), bd) : t;
  }
  if (n->kind == TR_LAM) {
    tr_term b = ARG(c, t, 0);
    tr_term b2 = settle_rec(x, b, bd + 1, keep, rd + 1);
    return b2 == b ? t : tr_lam(c, b2);
  }
  if (n->kind != TR_APP || n->nargs == 0) return t;
  /* A term without unknowns, applications, markers or pair projections is written as it stands. */
  if (!(n->flags & (TR_FLAG_OPEN | TR_FLAG_HAS_APPLY)) && !(BFL(c, t) & BF_TEXT) && !s->pair_eta_enabled)
    return t;
  uint32_t sym = (uint32_t)n->val, k = n->nargs;
  if (is_text_symbol(c, sym) && k == 1) {
    tr_term v = settle_rec(x, ARG(c, t, 0), 0, keep, rd + 1);
    return bd == 0 ? v : text_of_c(c, v);
  }
  /* The arguments are written out first and the application is performed after, so text asked
   * for inside it is in place when its binder goes. */
  tr_term small[16];
  tr_term *buf = k <= 16 ? small : xrealloc(NULL, (size_t)k * sizeof *buf);
  tr_term out;
  settle_args(x, t, buf, bd, keep, rd);
  if (is_apply_symbol(c, sym)) {
    const tr_node *nh = ND(c, buf[0]);
    if (k == 1) out = buf[0];
    else if (nh->kind == TR_LAM)
      out = settle_rec(x, tr_beta_reduce(c, buf[0], buf + 1, k - 1), bd, keep, rd + 1);
    else if (is_apply_app(c, buf[0]) && nh->nargs >= 2)
      out = tr_beta_reduce(c, buf[0], buf + 1, k - 1);
    else out = tr_app(c, sym, buf);
  } else if (s->pair_eta_enabled && k == 1 && c->pair_sym != TR_NIL &&
             (sym == c->fst_sym || sym == c->snd_sym) && ho_is_pair_term(c, buf[0])) {
    out = ARG(c, buf[0], sym == c->snd_sym ? 1u : 0u);
  } else {
    out = tr_app(c, sym, buf);
  }
  if (buf != small) free(buf);
  return out;
}

typedef struct {
  tr_state *s;
  bool env;                /* look locals up */
  const uint32_t *promote; /* frame variable each unbound local became, or NULL */
  dag_memo values;         /* unknown -> what it stands for */
  dag_memo instances;      /* (term, binders, schema) -> instance */
  dag_memo normal;         /* term -> term with its exposed applications performed */
  bool failed;             /* recursion bound reached */
  uint64_t steps;          /* applications performed: bounded as the deref's (w11 R6-2) */
  uint64_t nodes0;         /* terms made before the writing (0: not yet started) */
  /* How deep each memoized writing nested, from where it started: a writing met again deeper is
   * as deep as if written there, so the nesting bound does not depend on the order in which shared
   * terms are met (w11 RB-2). */
  dag_memo values_h, instances_h, normal_h;
  uint32_t deepest; /* the deepest level entered so far */
  uint32_t in_value; /* values being written: their own writing is measured by their written form */
} write_ctx;

/* Entering a level: past the bound the writing is cut short. */
static bool write_enter(write_ctx *w, uint32_t rd) {
  if (rd > w->deepest) w->deepest = rd;
  /* the bound of a resolve's specification, where the writing is the specification's */
  if (!w->in_value && rd > law_bound) {
    w->failed = true;
    return false;
  }
  /* the stack's */
  if (nest_past(rd)) {
    w->failed = true;
    return false;
  }
  return true;
}

/* A memoized writing met at rd: as deep as it went from where it started, now from rd. */
static void write_reenter(write_ctx *w, const dag_memo *heights, uint64_t key, uint32_t rd) {
  tr_term h = 0;
  if (!dag_memo_get(heights, key, &h)) return;
  uint64_t d = (uint64_t)rd + h;
  if (!w->in_value && d > law_bound) w->failed = true;
  if (d > w->deepest) w->deepest = d > UINT32_MAX ? UINT32_MAX : (uint32_t)d;
}

/* Start a memoized writing at rd: returns the deepest level before it, to restore afterwards. */
static uint32_t write_begin(write_ctx *w, uint32_t rd) {
  uint32_t saved = w->deepest;
  w->deepest = rd;
  return saved;
}

/* End a memoized writing started at rd: record how deep it went, from rd. */
static void write_end(write_ctx *w, dag_memo *heights, uint64_t key, uint32_t rd, uint32_t saved) {
  dag_memo_put(heights, key, (tr_term)(w->deepest - rd));
  if (saved > w->deepest) w->deepest = saved;
}

static tr_term write_inst(write_ctx *w, tr_term t, uint32_t bd, bool schema, uint32_t rd);
static tr_term write_norm(write_ctx *w, tr_term t, uint32_t rd);

/* The specification's writer entering a written value (ResolveBound.enterDepthC): whether a term
 * has what the writer looks for (`flag`) -- an unknown to instantiate (`unknowns`), or else an
 * application or a text marker to perform -- and how deep below the term's root it enters, plus one
 * (0: it enters nothing). It enters a binder or an application with what it looks for below it,
 * and with the pair laws, to perform applications, every binder and every application with
 * arguments. A term whose flags show nothing it looks for is entered nowhere. */
static bool enter_known(write_ctx *w, const dag_memo *memo, tr_term t, bool unknowns, uint32_t *h, bool *flag) {
  tr_ctx *c = w->s->ctx;
  const tr_node *n = ND(c, t);
  tr_term m = 0;
  *h = 0;
  *flag = false;
  if (node_is_unknown(n)) {
    *flag = unknowns;
    *h = unknowns ? 1 : 0;
    return true;
  }
  if (n->kind != TR_LAM && n->kind != TR_APP) return true;
  if (unknowns && !(n->flags & TR_FLAG_OPEN)) return true;
  if (!unknowns && !w->s->pair_eta_enabled && !(n->flags & TR_FLAG_HAS_APPLY) && !(BFL(c, t) & BF_TEXT)) return true;
  if (!dag_memo_get(memo, t, &m)) return false;
  *h = (uint32_t)(m >> 1);
  *flag = (m & 1u) != 0;
  return true;
}

/* The height on a shared term, without recursion: a node's once its children's are known. */
static uint32_t enter_height(write_ctx *w, dag_memo *memo, tr_term root, bool unknowns) {
  tr_ctx *c = w->s->ctx;
  bool pair = w->s->pair_eta_enabled;
  uint32_t h = 0;
  bool flag = false;
  if (enter_known(w, memo, root, unknowns, &h, &flag)) return h;
  typedef struct {
    tr_term t;
    uint32_t next;
  } visit;
  size_t cap = 64, depth = 0;
  visit *todo = xrealloc(NULL, cap * sizeof *todo);
  todo[depth++] = (visit){root, 0};
  while (depth) {
    visit *top = &todo[depth - 1];
    const tr_node *n = ND(c, top->t);
    uint32_t k = n->kind == TR_LAM ? 1u : n->nargs;
    if (top->next < k) {
      tr_term child = ARG(c, top->t, top->next++);
      if (enter_known(w, memo, child, unknowns, &h, &flag)) continue;
      if (depth == cap) todo = xrealloc(todo, (cap *= 2) * sizeof *todo);
      todo[depth++] = (visit){child, 0};
      continue;
    }
    uint32_t below = 0;
    bool fl = false;
    for (uint32_t i = 0; i < k; i++) {
      enter_known(w, memo, ARG(c, top->t, i), unknowns, &h, &flag);
      if (h > below) below = h;
      fl |= flag;
    }
    if (!unknowns && n->kind == TR_APP)
      fl |= is_apply_symbol(c, (uint32_t)n->val) || is_text_symbol(c, (uint32_t)n->val);
    bool entered = n->kind == TR_LAM ? fl || (!unknowns && pair) : unknowns ? fl : n->nargs > 0 && (fl || pair);
    uint32_t height = below ? below + 1 : entered ? 1 : 0;
    dag_memo_put(memo, top->t, ((tr_term)height << 1) | (fl ? 1u : 0u));
    depth--;
  }
  free(todo);
  enter_known(w, memo, root, unknowns, &h, &flag);
  return h;
}

/* Whether a term has a projection (fst or snd of one argument), without recursion. */
static bool has_projection(const tr_ctx *c, tr_term root) {
  if (c->fst_sym == TR_NIL && c->snd_sym == TR_NIL) return false;
  dag_memo seen = {NULL, 0, 0};
  size_t cap = 64, n = 0;
  tr_term *todo = xrealloc(NULL, cap * sizeof *todo);
  todo[n++] = root;
  bool found = false;
  while (n && !found) {
    tr_term t = todo[--n];
    tr_term mark = 0;
    const tr_node *nd = ND(c, t);
    if ((nd->kind != TR_LAM && nd->kind != TR_APP) || dag_memo_get(&seen, t, &mark)) continue;
    dag_memo_put(&seen, t, 1);
    if (nd->kind == TR_APP && nd->nargs == 1 &&
        ((uint32_t)nd->val == c->fst_sym || (uint32_t)nd->val == c->snd_sym)) {
      found = true;
      break;
    }
    uint32_t k = nd->kind == TR_LAM ? 1u : nd->nargs;
    for (uint32_t i = 0; i < k; i++) {
      if (n == cap) todo = xrealloc(todo, (cap *= 2) * sizeof *todo);
      todo[n++] = ARG(c, t, i);
    }
  }
  free(todo);
  free(seen.tab);
  return found;
}

/* How deep below its unknown a value's writing nests as the specification writes it: its binding,
 * kept written out, one level below the unknown, instantiated and, where it needs it, normalized
 * (ResolveBound.solveKeyC). A written value has no bound unknown left and no application left to
 * perform, so only entering it counts. Whether it needs normalizing (ResolveBound.needsNormC: an
 * application, a text marker or a projection) changes its height only where entering it to
 * normalize does: with an application or a text marker, or with the pair laws. */
static uint32_t written_height(write_ctx *w, tr_term v) {
  tr_ctx *c = w->s->ctx;
  dag_memo m1 = {NULL, 0, 0}, m2 = {NULL, 0, 0};
  uint32_t h = enter_height(w, &m1, v, true);
  bool needs = (ND(c, v)->flags & TR_FLAG_HAS_APPLY) || (BFL(c, v) & BF_TEXT) ||
               (w->s->pair_eta_enabled && has_projection(c, v));
  if (needs) {
    uint32_t hn = enter_height(w, &m2, v, false);
    if (hn > h) h = hn;
  }
  free(m1.tab);
  free(m2.tab);
  return h;
}

/* What an unknown stands for: the instance of its binding; for an unbound local, the frame
 * variable it became. TR_NONE: it stands for itself. */
static tr_term write_value(write_ctx *w, tr_term x, uint32_t rd) {
  tr_state *s = w->s;
  tr_ctx *c = s->ctx;
  const tr_node *n = ND(c, x);
  tr_term raw = (n->kind == TR_LOCAL && !w->env) ? TR_NONE : binding(s, n);
  if (raw == TR_NONE) {
    if (n->kind == TR_LOCAL && w->promote && w->promote[n->val] != TR_NIL)
      return tr_var(c, w->promote[n->val]);
    return TR_NONE;
  }
  tr_term v = TR_NONE;
  if (dag_memo_get(&w->values, x, &v)) {
    write_reenter(w, &w->values_h, x, rd);
    return v;
  }
  uint32_t saved = write_begin(w, rd);
  if (!write_enter(w, rd)) return TR_NONE;
  w->in_value++;
  v = write_norm(w, write_inst(w, raw, 0, false, rd + 1), rd + 1);
  w->in_value--;
  if (law_bound != UINT32_MAX && !w->failed) {
    /* The specification keeps each binding written out, so a value nests below its unknown as deep
     * as writing its written form does (ResolveBound.solveKeyC), however the engine keeps it: a
     * chain of bindings it has not written out is no deeper (w11 RB-7). */
    uint64_t d = (uint64_t)rd + written_height(w, v);
    w->deepest = d > UINT32_MAX ? UINT32_MAX : (uint32_t)d;
    if (!w->in_value && d > law_bound) w->failed = true;
  }
  write_end(w, &w->values_h, x, rd, saved);
  dag_memo_put(&w->values, x, v);
  return v;
}

/* The instance of a term written below bd binders. A stored schema keeps its own locals. */
static tr_term write_inst(write_ctx *w, tr_term t, uint32_t bd, bool schema, uint32_t rd) {
  tr_ctx *c = w->s->ctx;
  const tr_node *n = ND(c, t);
  if (!(n->flags & TR_FLAG_OPEN)) return t;
  if (node_is_unknown(n)) {
    if (!write_enter(w, rd)) return t;
    if (schema && n->kind == TR_LOCAL) return t;
    tr_term v = write_value(w, t, rd);
    return v == TR_NONE ? t : lift_c(c, v, bd);
  }
  uint64_t key = ((uint64_t)t << 32) | ((uint64_t)bd << 1) | (schema ? 1u : 0u);
  tr_term out = TR_NONE;
  if (dag_memo_get(&w->instances, key, &out)) {
    write_reenter(w, &w->instances_h, key, rd);
    return out;
  }
  uint32_t saved = write_begin(w, rd);
  if (!write_enter(w, rd)) return t;
  out = t;
  if (n->kind == TR_LAM) {
    tr_term b = ARG(c, t, 0);
    tr_term b2 = write_inst(w, b, bd + 1, schema, rd + 1);
    out = b2 == b ? t : tr_lam(c, b2);
  } else if (n->kind == TR_APP && n->nargs > 0) {
    uint32_t k = n->nargs, sym = (uint32_t)n->val;
    if (is_text_symbol(c, sym) && k == 1 && node_is_unknown(ND(c, ARG(c, t, 0)))) {
      tr_term u = ARG(c, t, 0);
      tr_term v = (schema && ND(c, u)->kind == TR_LOCAL) ? TR_NONE : write_value(w, u, rd);
      if (v != TR_NONE) out = bd == 0 ? v : text_of_c(c, v);
      else out = bd == 0 ? u : t;
    } else {
      tr_term small[16];
      tr_term *buf = k <= 16 ? small : xrealloc(NULL, (size_t)k * sizeof *buf);
      bool changed = false;
      for (uint32_t i = 0; i < k; i++) {
        tr_term a = ARG(c, t, i);
        buf[i] = write_inst(w, a, bd, schema, rd + 1);
        changed |= buf[i] != a;
      }
      if (changed) out = tr_app(c, sym, buf);
      if (buf != small) free(buf);
    }
  }
  write_end(w, &w->instances_h, key, rd, saved);
  dag_memo_put(&w->instances, key, out);
  return out;
}

/* Perform the applications a term exposes: (@apply (lam b) a ...) is b with a for its variable,
 * a parameterless (@apply x) is x, a text marker around a known term is that term, and with the
 * pair laws (fst (pair a b)) is a. */
static tr_term write_norm(write_ctx *w, tr_term t, uint32_t rd) {
  tr_state *s = w->s;
  tr_ctx *c = s->ctx;
  const tr_node *n = ND(c, t);
  if (n->kind != TR_LAM && (n->kind != TR_APP || n->nargs == 0)) return t;
  if (!(n->flags & TR_FLAG_HAS_APPLY) && !(BFL(c, t) & BF_TEXT) && !s->pair_eta_enabled) return t;
  tr_term out = TR_NONE;
  if (dag_memo_get(&w->normal, t, &out)) {
    write_reenter(w, &w->normal_h, t, rd);
    return out;
  }
  uint32_t saved = write_begin(w, rd);
  if (!write_enter(w, rd)) return t;
  out = t;
  if (n->kind == TR_LAM) {
    tr_term b = ARG(c, t, 0);
    tr_term b2 = write_norm(w, b, rd + 1);
    out = b2 == b ? t : tr_lam(c, b2);
  } else {
    uint32_t k = n->nargs, sym = (uint32_t)n->val;
    tr_term small[16] = {TR_NONE};
    tr_term *buf = k <= 16 ? small : xrealloc(NULL, (size_t)k * sizeof *buf);
    bool changed = false;
    for (uint32_t i = 0; i < k; i++) {
      tr_term a = ARG(c, t, i);
      buf[i] = write_norm(w, a, rd + 1);
      changed |= buf[i] != a;
    }
    const tr_node *nh = ND(c, buf[0]);
    if (!w->nodes0) w->nodes0 = c->nnodes;
    if (is_apply_symbol(c, sym)) {
      if (k == 1) out = buf[0];
      else if (nh->kind == TR_LAM && (++w->steps > TR_DEREF_STEPS || c->nnodes - w->nodes0 > TR_GROWTH_NODES)) {
        /* the applications to perform exceed the bound: the writing is cut short (w11 R6-2) */
        w->failed = true;
        out = changed ? tr_app(c, sym, buf) : t;
      } else if (nh->kind == TR_LAM) {
        tr_term reduced = tr_beta_reduce(c, buf[0], buf + 1, k - 1);
        if (c->bv_out) {
          /* the walks of the resolve ran out: the writing is cut short */
          w->failed = true;
          out = changed ? tr_app(c, sym, buf) : t;
        } else out = write_norm(w, reduced, rd + 1);
      }
      else if (is_apply_app(c, buf[0]) && nh->nargs >= 2)
        out = tr_beta_reduce(c, buf[0], buf + 1, k - 1);
      else if (changed) out = tr_app(c, sym, buf);
    } else if (is_text_symbol(c, sym) && k == 1) {
      if (!node_is_unknown(nh)) out = buf[0];
      else if (changed) out = tr_app(c, sym, buf);
    } else if (s->pair_eta_enabled && k == 1 && c->pair_sym != TR_NIL &&
               (sym == c->fst_sym || sym == c->snd_sym) && ho_is_pair_term(c, buf[0])) {
      out = ARG(c, buf[0], sym == c->snd_sym ? 1u : 0u);
    } else if (changed) {
      out = tr_app(c, sym, buf);
    }
    if (buf != small) free(buf);
  }
  write_end(w, &w->normal_h, t, rd, saved);
  dag_memo_put(&w->normal, t, out);
  return out;
}

static tr_term write_term(write_ctx *w, tr_term t, bool schema) {
  return write_norm(w, write_inst(w, t, 0, schema, 0), 0);
}

static void write_ctx_free(write_ctx *w) {
  free(w->values.tab);
  free(w->instances.tab);
  free(w->normal.tab);
  free(w->values_h.tab);
  free(w->instances_h.tab);
  free(w->normal_h.tab);
}



/* A term under the bindings of a state, for terms and states with binder forms. */
static tr_term write_resolve(tr_state *s, tr_term t, bool env) {
  write_ctx w = {s, env, NULL, {NULL, 0, 0}, {NULL, 0, 0}, {NULL, 0, 0}, false, 0, 0, {NULL, 0, 0}, {NULL, 0, 0}, {NULL, 0, 0}, 0, 0};
  tr_term out = write_term(&w, t, false);
  write_ctx_free(&w);
  return out;
}

/* Two written terms are the same term; with the function or pair laws on, the same up to them.
 * Written terms mention no bound unknown, so the bindings in force do not matter. */
static bool written_same(tr_state *s, tr_term a, tr_term b) {
  if (a == b) return true;
  if (!s->eta_enabled && !s->pair_eta_enabled) return false;
  bool has_fuel = s->has_fuel, hit = s->budget_hit;
  s->has_fuel = false;
  int r = ho_same_rec_c(s, a, b, 0, 0);
  s->has_fuel = has_fuel;
  s->budget_hit = hit;
  return r == TC_X86_TRUE;
}

/* ============================================================================================
 * Whether two terms have a common instance: the check behind "no solution".
 *
 * The solver's "no" is not the answer to "is there no solution": it also says no where it cannot
 * solve an equation, as for an application of an unknown that is not a pattern. The answer is a
 * first-order unification of the two terms as they stand under the bindings so far. A binder is a
 * symbol with one argument, an index bound inside the term is a constant, an index that points j
 * binders beyond the whole term is a name of its own, (@loose j) (a value with a loose index reads
 * the same below any number of binders, as it is lifted there), an unknown is a variable, and a
 * text marker or an application whose head a solution may change is a place the term does not
 * spell out: a new variable each time it occurs. An application with a rigid head (an index, a
 * constant, a term with a symbol of its own) is the same application under every solution and is
 * read like any other term; so is (@apply). The equation is refuted when the readings have no
 * unifier, when their most general unifier makes the two sides of a disequation in force one
 * term, or when it gives an unknown a value with an index bound by a binder outside that value,
 * which no value has.
 * ========================================================================================== */

#define NOSOL_PLACE 0x40000000u /* locals from here on are the unread places of one check */

typedef struct {
  tr_state *s;
  u64map bound; /* unknown + 1 -> the term it stands for */
  u64map done;  /* pairs made one term already */
  uint32_t places;
  uint32_t loose_sym; /* the symbol of a loose index j: a symbol of its own, loose_symbol */
  bool gave_up;       /* recursion bound reached: no answer */
} nosol;

static bool nosol_rigid_head(const tr_ctx *c, tr_term h) {
  const tr_node *n = ND(c, h);
  if (n->kind == TR_APP)
    return !is_apply_symbol(c, (uint32_t)n->val) && !is_text_symbol(c, (uint32_t)n->val);
  return n->kind == TR_BVAR || n->kind == TR_NAME || n->kind == TR_CODE || n->kind == TR_STRING ||
         n->kind == TR_FRESH || n->kind == TR_BIGNAT;
}

/* The term, written below d binders of the whole term, with each unread place replaced by a new
 * variable and each index that points past those d binders by the loose index j, j binders beyond
 * them, written with a symbol of its own that no term has (loose_symbol). */
static tr_term nosol_read(nosol *x, tr_term t, uint32_t d, uint32_t rd) {
  tr_ctx *c = x->s->ctx;
  const tr_node *n = ND(c, t);
  if (!(n->flags & TR_FLAG_HAS_APPLY) && !(BFL(c, t) & BF_TEXT) && n->loose_bvar < 65535u &&
      n->loose_bvar <= d)
    return t;
  if (nest_past(rd)) {
    x->gave_up = true;
    return t;
  }
  if (n->kind == TR_BVAR) {
    tr_term j = tr_code(c, (int64_t)(n->val - d));
    return tr_app(c, x->loose_sym, &j);
  }
  if (n->kind == TR_LAM) {
    tr_term b = ARG(c, t, 0);
    tr_term b2 = nosol_read(x, b, d + 1, rd + 1);
    return b2 == b ? t : tr_lam(c, b2);
  }
  if (n->kind != TR_APP) return t;
  uint32_t sym = (uint32_t)n->val, k = n->nargs;
  if (is_text_symbol(c, sym) ||
      (is_apply_symbol(c, sym) && k >= 1 && !(k >= 2 && nosol_rigid_head(c, ARG(c, t, 0)))))
    return tr_local(c, NOSOL_PLACE + x->places++);
  tr_term small[16];
  tr_term *buf = k <= 16 ? small : xrealloc(NULL, (size_t)k * sizeof *buf);
  bool changed = false;
  for (uint32_t i = 0; i < k; i++) {
    tr_term a = ARG(c, t, i);
    buf[i] = nosol_read(x, a, d, rd + 1);
    changed |= buf[i] != a;
  }
  tr_term out = changed ? tr_app(c, sym, buf) : t;
  if (buf != small) free(buf);
  return out;
}

static tr_term nosol_walk(const nosol *x, tr_term t) {
  const tr_ctx *c = x->s->ctx;
  while (is_var(ND(c, t))) {
    size_t j = u64map_find(&x->bound, (uint64_t)t + 1);
    if (j == SIZE_MAX) break;
    t = x->bound.val[j];
  }
  return t;
}

static bool nosol_occurs(nosol *x, tr_term v, tr_term t, u64map *seen, uint32_t rd) {
  const tr_ctx *c = x->s->ctx;
  t = nosol_walk(x, t);
  if (t == v) return true;
  const tr_node *n = ND(c, t);
  if (!(n->flags & TR_FLAG_OPEN) || n->nargs == 0) return false;
  if (nest_past(rd)) {
    x->gave_up = true;
    return false;
  }
  if (u64map_find(seen, (uint64_t)t + 1) != SIZE_MAX) return false;
  u64map_put(seen, (uint64_t)t + 1, 0);
  for (uint32_t i = 0; i < n->nargs; i++)
    if (nosol_occurs(x, v, ARG(c, t, i), seen, rd + 1)) return true;
  return false;
}

/* false: the two terms have no unifier. */
static bool nosol_unify(nosol *x, tr_term a, tr_term b, uint32_t rd) {
  const tr_ctx *c = x->s->ctx;
  a = nosol_walk(x, a);
  b = nosol_walk(x, b);
  if (a == b) return true;
  const tr_node *na = ND(c, a), *nb = ND(c, b);
  if (is_var(na) || is_var(nb)) {
    tr_term v = is_var(na) ? a : b, t = is_var(na) ? b : a;
    u64map seen = {0};
    bool inside = nosol_occurs(x, v, t, &seen, rd);
    u64map_free(&seen);
    if (x->gave_up) return true;
    if (inside) return false;
    u64map_put(&x->bound, (uint64_t)v + 1, t);
    return true;
  }
  if (na->kind != nb->kind || na->val != nb->val || na->nargs != nb->nargs || na->nargs == 0)
    return false;
  if (nest_past(rd)) {
    x->gave_up = true;
    return true;
  }
  uint64_t key = (((uint64_t)a + 1) << 32) | (uint64_t)b;
  if (u64map_find(&x->done, key) != SIZE_MAX) return true;
  for (uint32_t i = 0; i < na->nargs; i++)
    if (!nosol_unify(x, ARG(c, a, i), ARG(c, b, i), rd + 1)) return false;
  u64map_put(&x->done, key, 0);
  return true;
}

/* The unifier makes the two terms one term. */
static bool nosol_same(nosol *x, tr_term a, tr_term b, uint32_t rd) {
  const tr_ctx *c = x->s->ctx;
  a = nosol_walk(x, a);
  b = nosol_walk(x, b);
  if (a == b) return true;
  const tr_node *na = ND(c, a), *nb = ND(c, b);
  if (is_var(na) || is_var(nb)) return false;
  if (na->kind != nb->kind || na->val != nb->val || na->nargs != nb->nargs || na->nargs == 0)
    return false;
  if (nest_past(rd)) {
    x->gave_up = true;
    return false;
  }
  for (uint32_t i = 0; i < na->nargs; i++)
    if (!nosol_same(x, ARG(c, a, i), ARG(c, b, i), rd + 1)) return false;
  return true;
}

/* Under the unifier, every index of the term points at one of its own binders or at one of
 * `under` binders around it. */
static bool nosol_closed(nosol *x, tr_term t, uint32_t under, uint32_t rd) {
  const tr_ctx *c = x->s->ctx;
  t = nosol_walk(x, t);
  const tr_node *n = ND(c, t);
  if (is_var(n)) return true;
  if (!(n->flags & TR_FLAG_OPEN)) return n->loose_bvar <= under;
  if (nest_past(rd)) {
    x->gave_up = true;
    return true;
  }
  if (n->kind == TR_LAM) return nosol_closed(x, ARG(c, t, 0), under + 1, rd + 1);
  for (uint32_t i = 0; i < n->nargs; i++)
    if (!nosol_closed(x, ARG(c, t, i), under, rd + 1)) return false;
  return true;
}

static bool no_solution_c(tr_state *s, tr_term a, tr_term b) {
  write_ctx w = {s, true, NULL, {NULL, 0, 0}, {NULL, 0, 0}, {NULL, 0, 0}, false, 0, 0, {NULL, 0, 0}, {NULL, 0, 0}, {NULL, 0, 0}, 0, 0};
  nosol x = {s, {0}, {0}, 0, loose_symbol(s->ctx), false};
  tr_term wa = nosol_read(&x, write_term(&w, a, false), 0, 0);
  tr_term wb = nosol_read(&x, write_term(&w, b, false), 0, 0);
  bool out = false;
  if (!w.failed && !x.gave_up) {
    if (!nosol_unify(&x, wa, wb, 0)) {
      out = true;
    } else {
      for (size_t i = 0; !out && i < s->nds + s->ntold; i++) {
        if (i < s->nds && !s->ds[i].live) continue;
        tr_term dl = i < s->nds ? s->ds[i].left : s->told[i - s->nds].left;
        tr_term dr = i < s->nds ? s->ds[i].right : s->told[i - s->nds].right;
        tr_term l = nosol_read(&x, write_term(&w, dl, false), 0, 0);
        tr_term r = nosol_read(&x, write_term(&w, dr, false), 0, 0);
        out = nosol_same(&x, l, r, 0);
      }
      for (size_t j = 0; !out && j < x.bound.cap; j++) {
        uint64_t key = x.bound.key[j];
        if (!key || key == TOMB) continue;
        tr_term v = (tr_term)(key - 1);
        const tr_node *nv = ND(s->ctx, v);
        if (nv->kind == TR_LOCAL && nv->val >= NOSOL_PLACE) continue;
        out = !nosol_closed(&x, v, 0, 0);
      }
    }
    if (w.failed || x.gave_up) out = false;
  }
  write_ctx_free(&w);
  u64map_free(&x.bound);
  u64map_free(&x.done);
  return out;
}

/* The two terms differ at a place both spell out, as they stand under the bindings so far: then the check
 * refutes the equation (its first-order reading has the same clash), and need not be run. Only the first levels
 * are looked at, and nothing is claimed at an unknown, an application or a text marker. deref_at reads a term as
 * it is written out: text is copied where it is written (w11 found this read wrong when deref_at moved text below
 * a binder before copying it, 2026-12-05); with text in the firing the fast path is not taken all the same. */
static bool nosol_clash(tr_state *s, tr_term a, tr_term b, uint32_t bd, uint32_t rd) {
  const tr_ctx *c = s->ctx;
  tr_term x = deref_at(s, a, bd), y = deref_at(s, b, bd);
  if (x == y) return false;
  const tr_node *nx = ND(c, x), *ny = ND(c, y);
  if (is_var(nx) || is_var(ny)) return false;
  if (nx->kind == TR_APP && (is_apply_symbol(c, (uint32_t)nx->val) || is_text_symbol(c, (uint32_t)nx->val)))
    return false;
  if (ny->kind == TR_APP && (is_apply_symbol(c, (uint32_t)ny->val) || is_text_symbol(c, (uint32_t)ny->val)))
    return false;
  if (nx->kind != ny->kind) return true;
  if (nx->kind == TR_LAM) return rd < 8 && nosol_clash(s, ARG(c, x, 0), ARG(c, y, 0), bd + 1, rd + 1);
  if (nx->kind != TR_APP || nx->val != ny->val || nx->nargs != ny->nargs) return true;
  if (rd >= 8) return false;
  for (uint32_t i = 0; i < nx->nargs; i++)
    if (nosol_clash(s, ARG(c, x, i), ARG(c, y, i), bd, rd + 1)) return true;
  return false;
}

/* ============================================================================================
 * The check that knows patterns (TCalcSpec.PatternCheck).
 *
 * A pattern is an unknown applied to distinct bound variables; a plain unknown is the pattern with
 * none. An equation with a pattern on one side has one solution for the unknown, up to eta: the
 * other side with the variables turned into the binders of a value. The check solves equations by
 * that step, by taking apart two binders or two applications of one symbol, and by nothing else;
 * a value it finds is written into the rest only where that is a renaming. It answers with the
 * bindings of a most general solution (for solutions whose values have a binder for each argument
 * an unknown is applied to), with "no solution", or with no answer. It refutes an equation whose
 * most general solution makes the two sides of a disequation in force one term, and it decides
 * whether the solver's solution is most general (a firing that asks for that).
 * ========================================================================================== */

#define PC_FUEL 1048576u
/* After PC_STEPS visits a check gives up with no refutation and no
 * certificate. Interning records what each shared subterm contains.
 * A traversal can skip a whole subterm when its answer follows from
 * those flags. The specification itself has no work bound. */
#define PC_STEPS (1u << 22)
#define PC_TICK(c, ret)                                                                          \
  do {                                                                                           \
    tr_ctx *pc_c_ = (tr_ctx *)(c);                                                               \
    if (pc_c_->pc_over || ++pc_c_->pc_steps > PC_STEPS) {                                        \
      pc_c_->pc_over = true;                                                                     \
      return ret;                                                                                \
    }                                                                                            \
  } while (0)

typedef struct { tr_term key, val; } pc_bind;
typedef struct { uint32_t d; tr_term a, b; } pc_eq;
typedef struct { pc_bind *v; size_t n, cap; } pc_binds;
typedef struct { pc_eq *v; size_t n, cap; } pc_eqs;

static void pc_binds_push(pc_binds *b, tr_term key, tr_term val) {
  if (b->n == b->cap) {
    b->cap = b->cap ? 2 * b->cap : 8;
    b->v = xrealloc(b->v, b->cap * sizeof *b->v);
  }
  b->v[b->n++] = (pc_bind){key, val};
}

static void pc_eqs_push(pc_eqs *e, uint32_t d, tr_term a, tr_term b) {
  if (e->n == e->cap) {
    e->cap = e->cap ? 2 * e->cap : 16;
    e->v = xrealloc(e->v, e->cap * sizeof *e->v);
  }
  e->v[e->n++] = (pc_eq){d, a, b};
}

static tr_term pc_lookup(const pc_bind *sol, size_t nsol, tr_term x) {
  for (size_t i = 0; i < nsol; i++)
    if (sol[i].key == x) return sol[i].val;
  return TR_NONE;
}

static bool pc_is_apply(const tr_ctx *c, tr_term t) {
  const tr_node *n = ND(c, t);
  return n->kind == TR_APP && is_apply_symbol(c, (uint32_t)n->val);
}

/* An application of an unknown to arguments. */
static bool pc_flex_app(const tr_ctx *c, tr_term t) {
  return pc_is_apply(c, t) && ND(c, t)->nargs >= 2 && node_is_unknown(ND(c, ARG(c, t, 0)));
}

static bool pc_flex_side(const tr_ctx *c, tr_term t) { return node_is_unknown(ND(c, t)) || pc_flex_app(c, t); }

static tr_term pc_peel(const tr_ctx *c, tr_term v, uint32_t n) {
  for (; n > 0; n--) {
    if (ND(c, v)->kind != TR_LAM) return TR_NONE;
    v = ARG(c, v, 0);
  }
  return v;
}

static tr_term pc_lams(tr_ctx *c, tr_term b, uint32_t n) {
  while (n--) b = tr_lam(c, b);
  return b;
}

static tr_term pc_lift(tr_ctx *c, tr_term v, uint32_t d) { return d ? tr_shift_bvar(c, v, (int32_t)d, 0) : v; }

/* The arguments of an application, from position 1 on, are all bound variables. */
/* The arguments of an application are atoms: bound variables or names (PatternCheck.lean, hoIsAtom). */
static bool pc_atom_args(const tr_ctx *c, tr_term t) {
  for (uint32_t i = 1; i < ND(c, t)->nargs; i++) {
    uint8_t k = ND(c, ARG(c, t, i))->kind;
    if (k != TR_BVAR && k != TR_NAME) return false;
  }
  return true;
}

/* The scope levels the check reads: a state's levels, or none (every level 0) where lv is NULL
 * (PatternCheck.lean, HOScope). A name argument of a pattern is coded PC_NAME | name. */
#define PC_NAME (1ull << 63)
static uint32_t pc_var_level(const tr_state *lv, tr_term t) { return lv ? ho_var_level_c(lv, t) : 0u; }
static uint32_t pc_name_level(const tr_state *lv, uint64_t n) {
  return lv && n < UINT32_MAX ? ho_name_level_c(lv, (uint32_t)n) : 0u;
}
/* A term below level l: its unknowns and names have levels at most l (hoBelow). */
static bool pc_below(const tr_state *lv, const tr_ctx *c, uint32_t l, tr_term t) {
  PC_TICK(c, false);
  const tr_node *nd = ND(c, t);
  if (!lv || (!(nd->flags & TR_FLAG_OPEN) && !nd->maxname)) return true;
  if (node_is_unknown(nd)) return pc_var_level(lv, t) <= l;
  if (nd->kind == TR_NAME) return pc_name_level(lv, nd->val) <= l;
  if (nd->kind != TR_LAM && nd->kind != TR_APP) return true;
  for (uint32_t i = 0; i < nd->nargs; i++)
    if (!pc_below(lv, c, l, ARG(c, t, i))) return false;
  return true;
}

/* The body b of a value, below e binders of its own, with its n arguments args substituted for
 * its binders, the value applied below d binders. */
static tr_term pc_beta(tr_ctx *c, tr_term t, const tr_term *args, uint32_t n, uint32_t d, uint32_t e) {
  PC_TICK(c, t);
  const tr_node *nd = ND(c, t);
  if (nd->loose_bvar != 65535u && nd->loose_bvar <= e) return t;
  if (nd->kind == TR_BVAR) {
    uint64_t i = nd->val;
    if (i < e) return t;
    uint64_t j = i - e;
    if (j < n) return pc_lift(c, args[n - 1 - j], e);
    /* an index the engine made, which may lie past INT64_MAX: the internal constructor (w11 L6-1) */
    return intern(c, TR_BVAR, j - n + d + e, 0, NULL);
  }
  if (nd->kind == TR_LAM) return tr_lam(c, pc_beta(c, ARG(c, t, 0), args, n, d, e + 1));
  if (nd->kind != TR_APP) return t;
  uint32_t k = nd->nargs, sym = (uint32_t)nd->val;
  if (k == 0) return t;
  tr_term small[16];
  tr_term *buf = k <= 16 ? small : xrealloc(NULL, (size_t)k * sizeof *buf);
  for (uint32_t i = 0; i < k; i++) buf[i] = pc_beta(c, ARG(c, t, i), args, n, d, e);
  tr_term out = tr_app(c, sym, buf);
  if (buf != small) free(buf);
  return out;
}

static tr_term pc_sw(tr_ctx *c, const pc_bind *sol, size_t nsol, uint32_t d, tr_term t);

/* The unknown x applied to n written arguments below d binders. */
static tr_term pc_sw_apply(tr_ctx *c, const pc_bind *sol, size_t nsol, uint32_t d, tr_term x, const tr_term *args,
                           uint32_t n) {
  tr_term v = pc_lookup(sol, nsol, x);
  if (v != TR_NONE) {
    tr_term b = pc_peel(c, v, n);
    if (b != TR_NONE) return pc_beta(c, b, args, n, d, 0);
    return tr_apply(c, pc_lift(c, v, d), args, n);
  }
  return tr_apply(c, x, args, n);
}

/* A term below d binders written out by its structure under the bindings sol. */
static tr_term pc_sw(tr_ctx *c, const pc_bind *sol, size_t nsol, uint32_t d, tr_term t) {
  PC_TICK(c, t);
  const tr_node *nd = ND(c, t);
  if (!(nd->flags & TR_FLAG_OPEN)) return t;
  if (node_is_unknown(nd)) {
    tr_term v = pc_lookup(sol, nsol, t);
    return v != TR_NONE ? pc_lift(c, v, d) : t;
  }
  if (nd->kind == TR_LAM) return tr_lam(c, pc_sw(c, sol, nsol, d + 1, ARG(c, t, 0)));
  if (nd->kind != TR_APP) return t;
  uint32_t k = nd->nargs, sym = (uint32_t)nd->val;
  if (k == 0) return t;
  tr_term small[16];
  tr_term *buf = k <= 16 ? small : xrealloc(NULL, (size_t)k * sizeof *buf);
  for (uint32_t i = 0; i < k; i++) buf[i] = pc_sw(c, sol, nsol, d, ARG(c, t, i));
  tr_term out;
  if (is_apply_symbol(c, sym) && k >= 2 && node_is_unknown(ND(c, ARG(c, t, 0))))
    out = pc_sw_apply(c, sol, nsol, d, ARG(c, t, 0), buf + 1, k - 1);
  else
    out = tr_app(c, sym, buf);
  if (buf != small) free(buf);
  return out;
}

/* The term below e binders of its own with each index pointing outside it moved back through the
 * value applied to the distinct variables ys below d binders; TR_NONE where an index bound by the
 * d binders is not among ys, or where the unknown x occurs. */
static tr_term pc_unren(tr_ctx *c, tr_term t, tr_term x, uint32_t d, const uint64_t *ys, uint32_t n, uint32_t e,
                        bool names) {
  PC_TICK(c, TR_NONE);
  const tr_node *nd = ND(c, t);
  if (nd->kind == TR_NAME) {
    /* a name the unknown is applied to becomes the binder of its position: closing (hoUnren) */
    for (uint32_t pos = 0; pos < n; pos++)
      if (ys[pos] == (PC_NAME | nd->val)) return intern(c, TR_BVAR, (uint64_t)e + (n - 1 - pos), 0, NULL);
    return t;
  }
  /* a closed part with no index pointing out stays, unless names are closed in it */
  if (!names && !(nd->flags & TR_FLAG_OPEN) && nd->loose_bvar != 65535u && nd->loose_bvar <= e) return t;
  if (nd->kind == TR_BVAR) {
    uint64_t i = nd->val;
    if (i < e) return t;
    uint64_t k = i - e;
    if (k < d) {
      for (uint32_t pos = 0; pos < n; pos++)
        if (ys[pos] == k) return intern(c, TR_BVAR, (uint64_t)e + (n - 1 - pos), 0, NULL);
      return TR_NONE;
    }
    return intern(c, TR_BVAR, i - d + n, 0, NULL);
  }
  if (node_is_unknown(nd)) return t == x ? TR_NONE : t;
  if (nd->kind == TR_LAM) {
    tr_term b = pc_unren(c, ARG(c, t, 0), x, d, ys, n, e + 1, names);
    return b == TR_NONE ? TR_NONE : tr_lam(c, b);
  }
  if (nd->kind != TR_APP) return t;
  uint32_t k = nd->nargs, sym = (uint32_t)nd->val;
  if (k == 0) return t;
  tr_term small[16];
  tr_term *buf = k <= 16 ? small : xrealloc(NULL, (size_t)k * sizeof *buf);
  bool ok = true;
  for (uint32_t i = 0; ok && i < k; i++) {
    buf[i] = pc_unren(c, ARG(c, t, i), x, d, ys, n, e, names);
    ok = buf[i] != TR_NONE;
  }
  tr_term out = ok ? tr_app(c, sym, buf) : TR_NONE;
  if (buf != small) free(buf);
  return out;
}

/* A side below d binders that is a pattern: its unknown and its arguments, distinct atoms it cannot
 * see, each a variable bound by the d binders or a name of a level above its own (hoPatSide; ys has
 * room for all the arguments). */
static bool pc_pat_side(const tr_state *lv, const tr_ctx *c, uint32_t d, tr_term t, tr_term *x, uint64_t *ys,
                        uint32_t *n) {
  if (node_is_unknown(ND(c, t))) {
    *x = t;
    *n = 0;
    return true;
  }
  if (!pc_flex_app(c, t)) return false;
  tr_term h = ARG(c, t, 0);
  uint32_t k = ND(c, t)->nargs - 1, lh = pc_var_level(lv, h);
  for (uint32_t i = 0; i < k; i++) {
    const tr_node *a = ND(c, ARG(c, t, 1 + i));
    uint64_t code;
    if (a->kind == TR_BVAR && a->val < d) code = a->val;
    else if (a->kind == TR_NAME && a->val < PC_NAME && lh < pc_name_level(lv, a->val)) code = PC_NAME | a->val;
    else return false;
    for (uint32_t j = 0; j < i; j++)
      if (ys[j] == code) return false;
    ys[i] = code;
  }
  *x = h;
  *n = k;
  return true;
}

static bool pc_is_normal(const tr_ctx *c, tr_term t) {
  PC_TICK(c, false);
  const tr_node *nd = ND(c, t);
  /* Only @apply and @text have a shape condition in this judgment. */
  if (!(nd->flags & TR_FLAG_HAS_APPLY) && !(BFL(c, t) & BF_TEXT)) return true;
  if (nd->kind == TR_LAM) return pc_is_normal(c, ARG(c, t, 0));
  if (nd->kind != TR_APP) return true;
  for (uint32_t i = 0; i < nd->nargs; i++)
    if (!pc_is_normal(c, ARG(c, t, i))) return false;
  uint32_t sym = (uint32_t)nd->val;
  if (is_apply_symbol(c, sym)) {
    if (nd->nargs == 1) return false;
    if (nd->nargs >= 2) {
      tr_term h = ARG(c, t, 0);
      if (ND(c, h)->kind == TR_LAM) return false;
      if (pc_is_apply(c, h) && ND(c, h)->nargs >= 2) return false;
    }
  } else if (is_text_symbol(c, sym)) {
    if (nd->nargs == 1) return node_is_unknown(ND(c, ARG(c, t, 0)));
  }
  return true;
}

static bool pc_has_text(const tr_ctx *c, tr_term t) {
  PC_TICK(c, true);
  return (BFL(c, t) & BF_TEXT) != 0;
}

/* The steps writing out needs to reach every part of the term (hoSize); memo: term -> size + 1. */
static uint32_t pc_size(const tr_ctx *c, tr_term t, u64map *memo) {
  size_t j = u64map_find(memo, (uint64_t)t + 1);
  if (j != SIZE_MAX) return memo->val[j];
  const tr_node *nd = ND(c, t);
  uint64_t out;
  if (nd->kind == TR_LAM) out = (uint64_t)pc_size(c, ARG(c, t, 0), memo) + 1;
  else if (nd->kind == TR_APP) {
    uint64_t list = 0;
    for (uint32_t i = nd->nargs; i-- > 0;) {
      uint64_t a = pc_size(c, ARG(c, t, i), memo);
      list = (a > list ? a : list) + 1;
    }
    out = list + 1;
  } else out = 1;
  if (out > PC_FUEL + 1) out = PC_FUEL + 1;
  u64map_put(memo, (uint64_t)t + 1, (uint32_t)out);
  return (uint32_t)out;
}

/* A term the check reads: nothing left to perform, no text, within the check's steps. */
static bool pc_shape(const tr_ctx *c, tr_term t) {
  if (!pc_is_normal(c, t) || pc_has_text(c, t)) return false;
  u64map memo = {0};
  bool ok = pc_size(c, t, &memo) <= PC_FUEL;
  u64map_free(&memo);
  return ok;
}

/* The value w can be written for x into t as a renaming. */
static bool pc_safe_for(const tr_ctx *c, tr_term x, tr_term w, tr_term t) {
  PC_TICK(c, false);
  const tr_node *nd = ND(c, t);
  if (!(nd->flags & TR_FLAG_OPEN)) return true;
  if (nd->kind == TR_LAM) return pc_safe_for(c, x, w, ARG(c, t, 0));
  if (nd->kind != TR_APP) return true;
  if (pc_flex_app(c, t) && ARG(c, t, 0) == x)
    if (!pc_atom_args(c, t) || (pc_peel(c, w, nd->nargs - 1) == TR_NONE && !node_is_unknown(ND(c, w))))
      return false;
  for (uint32_t i = 0; i < nd->nargs; i++)
    if (!pc_safe_for(c, x, w, ARG(c, t, i))) return false;
  return true;
}

/* The bindings sol can be written into t as a renaming. */
static bool pc_safe_b(const tr_ctx *c, const pc_bind *sol, size_t nsol, tr_term t) {
  PC_TICK(c, false);
  const tr_node *nd = ND(c, t);
  if (!(nd->flags & TR_FLAG_OPEN)) return true;
  if (nd->kind == TR_LAM) return pc_safe_b(c, sol, nsol, ARG(c, t, 0));
  if (nd->kind != TR_APP) return true;
  if (pc_flex_app(c, t)) {
    tr_term w = pc_lookup(sol, nsol, ARG(c, t, 0));
    if (w != TR_NONE && !node_is_unknown(ND(c, w)) &&
        (!pc_atom_args(c, t) || pc_peel(c, w, nd->nargs - 1) == TR_NONE))
      return false;
  }
  for (uint32_t i = 0; i < nd->nargs; i++)
    if (!pc_safe_b(c, sol, nsol, ARG(c, t, i))) return false;
  return true;
}

/* A side with w written for x, if that is a renaming and the side has nothing left to perform. */
static tr_term pc_subst_side(tr_ctx *c, tr_term x, tr_term w, uint32_t d, tr_term t) {
  if (!pc_safe_for(c, x, w, t) || !pc_is_normal(c, t)) return TR_NONE;
  pc_bind one = {x, w};
  return pc_sw(c, &one, 1, d, t);
}

/* The pattern step for x applied to ys below d binders against other: the value of x. */
/* where what is left in it is all x can see: a name of a higher level escapes, and an unknown of one
 * would have to be lowered first (hoPatTry) */
static tr_term pc_try(const tr_state *lv, tr_ctx *c, uint32_t d, tr_term x, const uint64_t *ys, uint32_t n,
                      tr_term other) {
  bool names = false;
  for (uint32_t pos = 0; pos < n; pos++) names |= (ys[pos] & PC_NAME) != 0;
  tr_term r = pc_unren(c, other, x, d, ys, n, 0, names);
  if (r == TR_NONE || !pc_below(lv, c, pc_var_level(lv, x), r)) return TR_NONE;
  return pc_lams(c, r, n);
}

enum { PC_SOLVED, PC_CLASH, PC_UNKNOWN };

/* Check the equations independently. A flexible occurrence may need
 * another equation to determine its head, as in F(x,x) and F(x,y).
 * Keep those equations below the active stack, in their original
 * scopes. Substitution visits both parts and wakes all waiting uses. */
static int pc_unify(const tr_state *lv, tr_ctx *c, pc_eqs *eqs, pc_binds *mu) {
  /* the list is kept reversed: its first equation is the last of the array */
  for (size_t i = 0, j = eqs->n ? eqs->n - 1 : 0; eqs->n && i < j; i++, j--) {
    pc_eq tmp = eqs->v[i];
    eqs->v[i] = eqs->v[j];
    eqs->v[j] = tmp;
  }
  size_t waiting = 0;
  for (uint32_t fuel = PC_FUEL; fuel > 0; fuel--) {
    PC_TICK(c, PC_UNKNOWN);
    if (eqs->n == waiting) return waiting ? PC_UNKNOWN : PC_SOLVED;
    pc_eq e = eqs->v[--eqs->n];
    if (e.a == e.b) continue;
    tr_term x = TR_NONE, w = TR_NONE;
    uint64_t ys_stk[32], zs_stk[32];
    uint32_t ka = pc_flex_app(c, e.a) ? ND(c, e.a)->nargs - 1 : 0, kb = pc_flex_app(c, e.b) ? ND(c, e.b)->nargs - 1 : 0;
    uint64_t *ys = ka <= 32 ? ys_stk : xrealloc(NULL, ka * sizeof *ys);
    uint64_t *zs = kb <= 32 ? zs_stk : xrealloc(NULL, kb * sizeof *zs);
    uint32_t ny = 0, nz = 0;
    tr_term xa = TR_NONE, xb = TR_NONE;
    bool pa = pc_pat_side(lv, c, e.d, e.a, &xa, ys, &ny), pb = pc_pat_side(lv, c, e.d, e.b, &xb, zs, &nz);
    /* where both sides can be solved for, the unknown the solver binds */
    tr_term wa = pa ? pc_try(lv, c, e.d, xa, ys, ny, e.b) : TR_NONE;
    tr_term wb = pb ? pc_try(lv, c, e.d, xb, zs, nz, e.a) : TR_NONE;
    if (wa != TR_NONE && (wb == TR_NONE || bind_first(ND(c, xa), ND(c, xb)))) {
      x = xa;
      w = wa;
    } else if (wb != TR_NONE) {
      x = xb;
      w = wb;
    }
    if (ys != ys_stk) free(ys);
    if (zs != zs_stk) free(zs);
    if (w != TR_NONE) {
      for (size_t i = 0; i < eqs->n; i++) {
        tr_term a2 = pc_subst_side(c, x, w, eqs->v[i].d, eqs->v[i].a);
        tr_term b2 = a2 == TR_NONE ? TR_NONE : pc_subst_side(c, x, w, eqs->v[i].d, eqs->v[i].b);
        if (b2 == TR_NONE) return PC_UNKNOWN;
        eqs->v[i].a = a2;
        eqs->v[i].b = b2;
      }
      for (size_t i = 0; i < mu->n; i++) {
        tr_term v2 = pc_subst_side(c, x, w, 0, mu->v[i].val);
        if (v2 == TR_NONE) return PC_UNKNOWN;
        mu->v[i].val = v2;
      }
      pc_binds_push(mu, x, w);
      waiting = 0;
      continue;
    }
    if (pc_flex_side(c, e.a) || pc_flex_side(c, e.b)) {
      /* Swap the unprocessed bottom equation into the vacated slot. */
      eqs->v[eqs->n++] = eqs->v[waiting];
      eqs->v[waiting++] = e;
      continue;
    }
    const tr_node *na = ND(c, e.a), *nb = ND(c, e.b);
    if (na->kind == TR_LAM && nb->kind == TR_LAM) {
      pc_eqs_push(eqs, e.d + 1, ARG(c, e.a, 0), ARG(c, e.b, 0));
      continue;
    }
    if (na->kind == TR_APP && nb->kind == TR_APP && na->val == nb->val && na->nargs == nb->nargs) {
      for (uint32_t i = na->nargs; i-- > 0;) pc_eqs_push(eqs, e.d, ARG(c, e.a, i), ARG(c, e.b, i));
      continue;
    }
    return PC_CLASH;
  }
  return PC_UNKNOWN;
}

/* The check refutes a = b with the disequations in force: its solving clashes, or its most general
 * solution makes the two sides of a disequation one term. a, b and the disequations are written. */
static bool pc_refutes(tr_ctx *c, tr_term a, tr_term b, const tr_eq *apart, size_t napart) {
  if (!pc_shape(c, a) || !pc_shape(c, b)) return false;
  for (size_t i = 0; i < napart; i++)
    if (!pc_shape(c, apart[i].left) || !pc_shape(c, apart[i].right)) return false;
  pc_eqs eqs = {0};
  pc_binds mu = {0};
  pc_eqs_push(&eqs, 0, a, b);
  int r = pc_unify(NULL, c, &eqs, &mu);
  bool out = r == PC_CLASH;
  if (r == PC_SOLVED)
    for (size_t i = 0; !out && i < napart; i++) {
      tr_term l = apart[i].left, rr = apart[i].right;
      out = pc_is_normal(c, l) && pc_is_normal(c, rr) && pc_safe_b(c, mu.v, mu.n, l) && pc_safe_b(c, mu.v, mu.n, rr) &&
            pc_sw(c, mu.v, mu.n, 0, l) == pc_sw(c, mu.v, mu.n, 0, rr);
    }
  free(eqs.v);
  free(mu.v);
  return out;
}

/* No solution makes a and b one term while it keeps the disequations in force, as the check that
 * knows patterns finds: the terms and the disequations written under the bindings so far. */
static bool pat_refutes_c(tr_state *s, tr_term a, tr_term b) {
  tr_ctx *c = s->ctx;
  c->pc_steps = 0;
  c->pc_over = false;
  write_ctx w = {s, true, NULL, {NULL, 0, 0}, {NULL, 0, 0}, {NULL, 0, 0}, false, 0, 0, {NULL, 0, 0}, {NULL, 0, 0}, {NULL, 0, 0}, 0, 0};
  tr_term wa = write_term(&w, a, false), wb = write_term(&w, b, false);
  size_t n = 0;
  tr_eq *ap = xrealloc(NULL, (s->nds + s->ntold + 1) * sizeof *ap);
  for (size_t i = 0; i < s->nds + s->ntold; i++) {
    if (i < s->nds && !s->ds[i].live) continue;
    tr_term dl = i < s->nds ? s->ds[i].left : s->told[i - s->nds].left;
    tr_term dr = i < s->nds ? s->ds[i].right : s->told[i - s->nds].right;
    ap[n].left = write_term(&w, dl, false);
    ap[n].right = write_term(&w, dr, false);
    n++;
  }
  bool out = !w.failed && pc_refutes(c, wa, wb, ap, n) && !c->pc_over;
  free(ap);
  write_ctx_free(&w);
  return out;
}

static tr_term pc_rename(tr_ctx *c, tr_term t, const pc_bind *m, size_t nm) {
  PC_TICK(c, t);
  const tr_node *nd = ND(c, t);
  if (!(nd->flags & TR_FLAG_OPEN)) return t;
  if (node_is_unknown(nd)) {
    tr_term k = pc_lookup(m, nm, t);
    return k != TR_NONE ? k : t;
  }
  if (nd->kind == TR_LAM) return tr_lam(c, pc_rename(c, ARG(c, t, 0), m, nm));
  if (nd->kind != TR_APP) return t;
  uint32_t k = nd->nargs, sym = (uint32_t)nd->val;
  if (k == 0) return t;
  tr_term small[16];
  tr_term *buf = k <= 16 ? small : xrealloc(NULL, (size_t)k * sizeof *buf);
  for (uint32_t i = 0; i < k; i++) buf[i] = pc_rename(c, ARG(c, t, i), m, nm);
  tr_term out = tr_app(c, sym, buf);
  if (buf != small) free(buf);
  return out;
}

static void pc_key_walk(const tr_ctx *c, pc_binds *m, tr_term s, tr_term t) {
  PC_TICK(c, );
  const tr_node *ns = ND(c, s), *nt = ND(c, t);
  /* Keys are unknowns in s. The final renamed equality still checks
   * the whole image, including every closed part. */
  if (!(ns->flags & TR_FLAG_OPEN)) return;
  if (node_is_unknown(ns)) {
    if (node_is_unknown(nt) && pc_lookup(m->v, m->n, s) == TR_NONE) pc_binds_push(m, s, t);
    return;
  }
  if (ns->kind == TR_LAM && nt->kind == TR_LAM) {
    pc_key_walk(c, m, ARG(c, s, 0), ARG(c, t, 0));
    return;
  }
  if (ns->kind == TR_APP && nt->kind == TR_APP)
    for (uint32_t i = 0; i < ns->nargs && i < nt->nargs; i++) pc_key_walk(c, m, ARG(c, s, i), ARG(c, t, i));
}

static void pc_keys_of(const tr_ctx *c, tr_term t, u64map *seen, pc_binds *keys) {
  if (t == TR_NONE) return;
  PC_TICK(c, );
  const tr_node *nd = ND(c, t);
  if (!(nd->flags & TR_FLAG_OPEN)) return;
  if (u64map_find(seen, (uint64_t)t + 1) != SIZE_MAX) return;
  u64map_put(seen, (uint64_t)t + 1, 0);
  if (node_is_unknown(nd)) {
    if (keys) pc_binds_push(keys, t, TR_NONE);
    return;
  }
  for (uint32_t i = 0; i < nd->nargs; i++) pc_keys_of(c, ARG(c, t, i), seen, keys);
}

bool tr_general_scope(tr_ctx *c, const tr_term *equations, size_t nequations,
                      const tr_term *other, size_t nother,
                      const tr_trail_entry *proposal, size_t writes,
                      tr_solution_value value, void *env) {
  c->pc_steps = 0;
  c->pc_over = false;
  u64map support = {0}, mentioned = {0}, images = {0}, used = {0};
  pc_binds keys = {0}, other_keys = {0};
  for (size_t i = 0; i < nequations && !c->pc_over; ++i)
    pc_keys_of(c, equations[i], &support, &keys);
  for (size_t i = 0; i < nother && !c->pc_over; ++i)
    pc_keys_of(c, other[i], &mentioned, &other_keys);
  bool pass = !c->pc_over;
  for (size_t i = 0; pass && i < writes; ++i) {
    uint32_t slot = proposal[i].slot;
    bool local = (slot & TR_LOCAL_BIT) != 0;
    tr_term key = local ? tr_local(c, slot & ~TR_LOCAL_BIT) : tr_var(c, slot);
    uint64_t id = (uint64_t)key + 1;
    pass = u64map_find(&support, id) != SIZE_MAX ||
           (local && u64map_find(&mentioned, id) == SIZE_MAX);
  }
  for (size_t i = 0; pass && i < other_keys.n; ++i) {
    tr_term key = other_keys.v[i].key;
    if (u64map_find(&support, (uint64_t)key + 1) != SIZE_MAX) continue;
    tr_term image = value(env, key);
    uint64_t id = (uint64_t)image + 1;
    pass = image != TR_NONE && node_is_unknown(ND(c, image)) &&
           u64map_find(&images, id) == SIZE_MAX;
    if (pass) u64map_put(&images, id, 0);
  }
  if (pass && images.used) {
    for (size_t i = 0; i < keys.n && pass && !c->pc_over; ++i) {
      tr_term image = value(env, keys.v[i].key);
      pass = image != TR_NONE;
      if (pass) pc_keys_of(c, image, &used, NULL);
    }
    for (size_t i = 0; pass && i < images.cap; ++i)
      if (images.key[i] && u64map_find(&used, images.key[i]) != SIZE_MAX) pass = false;
  }
  u64map_free(&support);
  u64map_free(&mentioned);
  u64map_free(&images);
  u64map_free(&used);
  free(keys.v);
  free(other_keys.v);
  return pass && !c->pc_over;
}

static tr_term general_value(void *env, tr_term unknown) {
  write_ctx *write = env;
  tr_term value = write_term(write, unknown, false);
  return write->failed ? TR_NONE : value;
}

/* The check that the solver's solution is most general for the equations eqs (written under the
 * bindings the state had before the firing): the check solves them itself, and on their unknowns
 * its values are the solver's, written out, with the unknowns renamed. */
static bool general_checked_c(tr_state *s, const tr_eq *eqs, size_t neqs,
                               const stack *equation_terms, const stack *other_terms) {
  tr_ctx *c = s->ctx;
  /* scope levels are read: the check solves under the firing's levels (hoFiringScope) */
  if (s->eta_enabled || s->pair_eta_enabled || s->rational_enabled || s->neq_bubbles > 0 || s->normalize)
    return false;
  write_ctx answer = {.s = s, .env = true};
  bool scoped = tr_general_scope(c, equation_terms->v, equation_terms->n, other_terms->v, other_terms->n,
                                 s->trail, s->ntrail, general_value, &answer);
  write_ctx_free(&answer);
  if (!scoped) return false;
  c->pc_steps = 0;
  c->pc_over = false;
  for (size_t i = 0; i < neqs; i++)
    if (!pc_shape(c, eqs[i].left) || !pc_shape(c, eqs[i].right)) return false;
  pc_eqs work = {0};
  pc_binds mu = {0}, keys = {0}, m = {0};
  for (size_t i = 0; i < neqs; i++) pc_eqs_push(&work, 0, eqs[i].left, eqs[i].right);
  bool out = pc_unify(s, c, &work, &mu) == PC_SOLVED;
  if (out) {
    u64map seen = {0};
    for (size_t i = 0; i < neqs; i++) {
      pc_keys_of(c, eqs[i].left, &seen, &keys);
      pc_keys_of(c, eqs[i].right, &seen, &keys);
    }
    u64map_free(&seen);
    write_ctx w = {s, true, NULL, {NULL, 0, 0}, {NULL, 0, 0}, {NULL, 0, 0}, false, 0, 0, {NULL, 0, 0}, {NULL, 0, 0}, {NULL, 0, 0}, 0, 0};
    for (size_t i = 0; out && i < keys.n; i++) {
      keys.v[i].val = write_term(&w, keys.v[i].key, false);
      out = pc_is_normal(c, keys.v[i].val);
    }
    out = out && !w.failed;
    write_ctx_free(&w);
    for (size_t i = 0; out && i < keys.n; i++) {
      tr_term mv = pc_lookup(mu.v, mu.n, keys.v[i].key);
      pc_key_walk(c, &m, keys.v[i].val, mv != TR_NONE ? mv : keys.v[i].key);
    }
    for (size_t i = 0; out && i < keys.n; i++) {
      tr_term mv = pc_lookup(mu.v, mu.n, keys.v[i].key);
      out = pc_rename(c, keys.v[i].val, m.v, m.n) == (mv != TR_NONE ? mv : keys.v[i].key);
    }
  }
  free(work.v);
  free(mu.v);
  free(keys.v);
  free(m.v);
  return out && !c->pc_over;
}

/* The binder forms the first-order reading of the solver leaves out: anything but a plain unknown. */
#define BF_NOT_FIRST_ORDER ((uint8_t)~BF_BARE)

/* The solver found no solution of a = b: is there none? inside: the solver stayed inside what it
 * solves. With function laws, pair laws, rational trees, equality bubbles or a rewriting theory
 * the answer is the solver's, and it stands only where it stayed inside what it solves and no
 * text is in play. Where the two terms, the bindings and the disequations in force have no binder
 * form at all, the terms are first-order and the solver's failure is the refutation. Otherwise the
 * answer is the check (no_solution_c); with scope levels in use, which the check does not read,
 * the solver's answer also stands where it stayed inside what it solves and no text is in play.
 * The question may come from a host or region callback with terms no routing has seen: the terms
 * themselves are read here. */
static bool refuted(tr_state *s, tr_term a, tr_term b, bool inside) {
  /* Rational trees and equality bubbles are decided by their own solver (eq_*); a firing under them
   * never comes here (profile_outside in decide). An answer asked through a view does: the binder
   * solver does not know the profile's equalities, and its failure refutes nothing. */
  if (s->rational_enabled || s->neq_bubbles > 0) return false;
  bool trusted = inside && !s->text_in_play;
  if (s->eta_enabled || s->pair_eta_enabled || s->normalize) return trusted;
  const tr_ctx *c = s->ctx;
  uint8_t bf = BFL(c, a) | BFL(c, b) | s->seen_bind_bf | s->firing_bf;
  if (!s->firing_binders && !(bf & BF_NOT_FIRST_ORDER)) return true;
  if (!s->text_in_play && !((BFL(c, a) | BFL(c, b)) & BF_TEXT) && nosol_clash(s, a, b, 0, 0)) return true;
  if (no_solution_c(s, a, b) || pat_refutes_c(s, a, b)) return true;
  return (s->has_any_levels || s->firing_levels) && trusted;
}

/* Does a solution make a and b one term and keep the disequations? TC_X86_TRUE: the solver found
 * one. TC_X86_FALSE: there is none. TC_X86_UNDETERMINED: the solver found none and the equation is
 * not refuted. TC_X86_BUDGET: the budget ended. */
static int common_instance(tr_state *s, tr_term a, tr_term b) {
  bool inside = true;
  if (possible(s, a, b, &inside)) return TC_X86_TRUE;
  if (s->budget_hit) return TC_X86_BUDGET;
  return refuted(s, a, b, inside) ? TC_X86_FALSE : TC_X86_UNDETERMINED;
}

static int ho_common_instance_c(tr_state *s, tr_term a, tr_term b) {
  bool inside = true;
  int r = ho_possible_c(s, a, b, &inside);
  if (r != TC_X86_FALSE) return r;
  return refuted(s, a, b, inside) ? TC_X86_FALSE : TC_X86_UNDETERMINED;
}

/* The term, a binding of the state or the firing in progress has a binder form, in a profile
 * where terms are written out below binders. */
static bool resolve_binders(const tr_state *s, tr_term t) {
  return !s->rational_enabled && !s->normalize &&
         (s->firing_binders || ((BFL(s->ctx, t) | s->seen_bind_bf) & BF_BINDER) != 0);
}

tr_term tr_resolve(const tr_state *s, tr_term t) {
  ((tr_state *)s)->resolve_steps = 0;
  ((tr_state *)s)->resolve_nodes0 = s->ctx->nnodes;
  if (resolve_binders(s, t)) return write_resolve((tr_state *)s, t, false);
  rebuild rb = {RESOLVE, false, NULL, NULL, 0, 0};
  return rebuild_term((tr_state *)s, &rb, t);
}

static tr_verdict resolve_checked_run(const tr_state *s, tr_term in, tr_term *out) {
  if (out) *out = TR_NONE;
  if (!s || !out || in == TR_NONE || in >= s->ctx->nnodes) return TR_NO_VERDICT;
  tr_state *m = (tr_state *)s;
  m->resolve_steps = 0;
  m->resolve_nodes0 = s->ctx->nnodes;
  if (s->rational_enabled || s->normalize) {
    /* rational trees and theories of equality keep their own writing, with the resolve's bounds */
    bool hit = m->budget_hit;
    m->budget_hit = false;
    rebuild rb = {RESOLVE, false, NULL, NULL, 0, 0};
    tr_term r = rebuild_term(m, &rb, in);
    bool cut = m->budget_hit || m->resolve_steps > TR_DEREF_STEPS || c_nodes_grown(s) > TR_GROWTH_NODES;
    m->budget_hit = hit;
    if (cut) return TR_BUDGET_EXHAUSTED;
    *out = r;
    return TR_ADMITTED;
  }
  /* every other term is written by the writer, which shares what it has written: its steps,
   * the terms it makes, its walks and its nesting are bounded, and reaching a bound is no value */
  tr_ctx *c = s->ctx;
  bool was_bounded = c->bv_bounded;
  uint64_t was_left = c->bv_left;
  size_t was_cap = c->bv_nodes_cap;
  if (!was_bounded) {
    c->bv_bounded = true;
    c->bv_left = TR_RESOLVE_WALKS;
    c->bv_nodes_cap = c->nnodes + TR_GROWTH_NODES;
    c->bv_out = false;
  }
  write_ctx w = {m, false, NULL, {NULL, 0, 0}, {NULL, 0, 0}, {NULL, 0, 0}, false, 0, 0, {NULL, 0, 0}, {NULL, 0, 0}, {NULL, 0, 0}, 0, 0};
  tr_term r = write_term(&w, in, false);
  bool failed = w.failed || c->bv_out;
  write_ctx_free(&w);
  if (!was_bounded) {
    c->bv_bounded = false;
    c->bv_left = was_left;
    c->bv_nodes_cap = was_cap;
    c->bv_out = false;
  }
  if (failed) return TR_BUDGET_EXHAUSTED;
  *out = r;
  return TR_ADMITTED;
}

/* A resolve run on the kernel's deep stack. */
typedef struct {
  const tr_state *s;
  tr_term in, out;
  tr_verdict v;
} deep_resolve;

static void *resolve_deep(void *arg) {
  deep_resolve *d = arg;
  nest_limit = TR_DEEP_NESTING;
  law_bound = TR_BINDER_DEPTH;
  nest_reached = false;
  d->v = resolve_checked_run(d->s, d->in, &d->out);
  return NULL;
}

/* A resolve nests as deep as its specification lets it (law_bound), counted on the writing the
 * specification does, whatever stack it runs on: where the engine's own walks reach the bound of the
 * caller's stack, it is run again on a stack of the kernel's own. */
tr_verdict tr_resolve_checked(const tr_state *s, tr_term in, tr_term *out) {
  uint32_t limit = nest_limit, law = law_bound;
  bool reached = nest_reached;
  bool shallow = nest_limit < TR_DEEP_NESTING;
  nest_limit = TR_BINDER_DEPTH;
  law_bound = TR_BINDER_DEPTH;
  nest_reached = false;
  tr_verdict v = resolve_checked_run(s, in, out);
  if (shallow && nest_reached && v == TR_BUDGET_EXHAUSTED) {
    deep_resolve d = {s, in, TR_NONE, v};
    pthread_attr_t attr;
    pthread_t deep;
    if (pthread_attr_init(&attr) == 0) {
      bool started = pthread_attr_setstacksize(&attr, TR_DEEP_STACK) == 0 &&
                     pthread_create(&deep, &attr, resolve_deep, &d) == 0;
      pthread_attr_destroy(&attr);
      if (started && pthread_join(deep, NULL) == 0) {
        v = d.v;
        if (out) *out = v == TR_ADMITTED ? d.out : TR_NONE;
      }
    }
  }
  nest_limit = limit;
  law_bound = law;
  nest_reached = reached;
  return v;
}

static tr_term resolve_in(tr_state *s, tr_term t) {
  s->resolve_steps = 0;
  s->resolve_nodes0 = s->ctx->nnodes;
  if (resolve_binders(s, t)) return write_resolve(s, t, true);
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

static tr_index_row index_row_at(const tr_state *s, uint32_t i) {
  const tr_slot *slot = &s->sl[i];
  return (tr_index_row){slot->id, label_at(s, i), slot->space, slot->schema};
}

bool tr_read_index_row(const tr_state *s, tr_occ id, tr_index_row *out) {
  uint32_t i = find_slot(s, id);
  if (i == TR_NIL) return false;
  *out = index_row_at(s, i);
  return true;
}

void tr_visit_index_rows(const tr_state *s, void (*visit)(void *, tr_index_row), void *env) {
  for (uint32_t i = s->first; i != TR_NIL; i = s->sl[i].next)
    visit(env, index_row_at(s, i));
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
    int pos = common_instance(s, pattern, opened);
    s->ho_top = saved_top;
    return (pos == TC_X86_TRUE || pos == TC_X86_UNDETERMINED) ? UNDETERMINED : IMPOSSIBLE;
  }
  if (same(s, pattern, o->label)) {
    rec_same(s, pattern, o->label, false);
    return DEFINITE;
  }
  if (s->budget_hit) return IMPOSSIBLE;
  int pos = common_instance(s, pattern, o->label);
  return pos == TC_X86_TRUE ? POSSIBLE : pos == TC_X86_UNDETERMINED ? UNDETERMINED : IMPOSSIBLE;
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
    if (same(v->s, pattern, v->s->sl[i].label)) {
      rec_same(v->s, pattern, v->s->sl[i].label, false);
      return 1;
    }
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

/* ---- Numbers of any size in the rule arithmetic (TCalcSpec Core.evalArith) ----
 * A number is a 64-bit code or a numeral past 64 bits, compared exactly. A rule-written sum (+ A B)
 * is exact too, and declines (overflow) when it leaves 64 bits. Only the host routines read numerals
 * past 64 bits: a firing with an arithmetic guard in a context that has made one goes to them. */
typedef struct {
  int64_t v;
  tr_term big; /* the numeral past 64 bits, or TR_NONE for the 64-bit value v */
} tr_numv;

/* The number a dereferenced term is: 1, or 0 for a term that is no number. */
static int numv_of(const tr_ctx *c, tr_term d, tr_numv *out) {
  const tr_node *n = ND(c, d);
  if (n->kind == TR_CODE) { out->v = (int64_t)n->val; out->big = TR_NONE; return 1; }
  if (n->kind == TR_BIGNAT) { out->v = 0; out->big = d; return 1; }
  return 0;
}

/* A number's sign and magnitude digits (canonical); a 64-bit one is written into buf. */
static void numv_parts(const tr_ctx *c, const tr_numv *x, char buf[24], bool *neg, const char **d, size_t *n) {
  if (x->big != TR_NONE) {
    const str_entry *e = &c->strs[ND(c, x->big)->val];
    *neg = e->bytes[0] == '-';
    *d = e->bytes + (*neg ? 1 : 0);
    *n = e->len - (*neg ? 1 : 0);
    return;
  }
  uint64_t m = x->v < 0 ? (uint64_t)0 - (uint64_t)x->v : (uint64_t)x->v;
  *neg = x->v < 0;
  *n = (size_t)snprintf(buf, 24, "%llu", (unsigned long long)m);
  *d = buf;
}

static int mag_cmp(const char *a, size_t na, const char *b, size_t nb) {
  if (na != nb) return na < nb ? -1 : 1;
  int r = memcmp(a, b, na);
  return r < 0 ? -1 : r > 0;
}

/* Exact comparison of two numbers: -1, 0 or 1. */
static int numv_cmp(const tr_ctx *c, const tr_numv *x, const tr_numv *y) {
  if (x->big == TR_NONE && y->big == TR_NONE) return x->v < y->v ? -1 : x->v > y->v;
  char bx[24], by[24];
  bool nx, ny;
  const char *dx, *dy;
  size_t lx, ly;
  numv_parts(c, x, bx, &nx, &dx, &lx);
  numv_parts(c, y, by, &ny, &dy, &ly);
  if (nx != ny) return nx ? -1 : 1;
  int m = mag_cmp(dx, lx, dy, ly);
  return nx ? -m : m;
}

/* The exact sum of two numbers: 1 with it when it fits in 64 bits, -1 when it does not. */
static int numv_add_i64(const tr_ctx *c, const tr_numv *x, const tr_numv *y, int64_t *out) {
  if (x->big == TR_NONE && y->big == TR_NONE) return checked_add_i64(x->v, y->v, out) ? 1 : -1;
  char bx[24], by[24];
  bool nx, ny;
  const char *dx, *dy;
  size_t lx, ly;
  numv_parts(c, x, bx, &nx, &dx, &lx);
  numv_parts(c, y, by, &ny, &dy, &ly);
  /* a numeral past 64 bits is past their range, and a sum of one sign is as far out as either part */
  if (nx == ny) return -1;
  int m = mag_cmp(dx, lx, dy, ly);
  if (m == 0) { *out = 0; return 1; }
  const char *a = m > 0 ? dx : dy, *b = m > 0 ? dy : dx;
  size_t la = m > 0 ? lx : ly, lb = m > 0 ? ly : lx;
  bool neg = m > 0 ? nx : ny;
  /* the difference of the magnitudes, digit by digit from the right */
  char *diff = xrealloc(NULL, la + 1);
  int borrow = 0;
  for (size_t i = 0; i < la; i++) {
    int da = a[la - 1 - i] - '0' - borrow;
    int db = i < lb ? b[lb - 1 - i] - '0' : 0;
    borrow = da < db;
    diff[la - 1 - i] = (char)('0' + (da < db ? da + 10 - db : da - db));
  }
  size_t z = 0;
  while (z + 1 < la && diff[z] == '0') z++;
  int ok = digits_i64(diff + z, la - z, neg, out) ? 1 : -1;
  free(diff);
  return ok;
}

/* Rule arithmetic: a number, or a rule-written (+ A B) of two numbers. 1 with the number, 0 for a
 * term that is no number, -1 for a sum past 64 bits (it declines). */
static int eval_arith_c(const tr_state *s, tr_term t, tr_numv *out) {
  const tr_ctx *c = s->ctx;
  const tr_node *raw = ND(c, t);
  if (raw->kind == TR_APP && raw->nargs == 2 && c->plus_sym != TR_NIL && raw->val == c->plus_sym) {
    tr_numv a, b;
    if (!numv_of(c, deref(s, ARG(c, t, 0)), &a) || !numv_of(c, deref(s, ARG(c, t, 1)), &b)) return 0;
    out->big = TR_NONE;
    return numv_add_i64(c, &a, &b, &out->v);
  }
  return numv_of(c, deref(s, t), out);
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
                          bool use_ho, uint32_t bd, uint32_t depth) {
  if (depth == 0) return TC_X86_NEEDS_HOST;
  tr_ctx *c = s->ctx;
  tr_term dp = deref_at(s, pat, bd);
  const tr_node *np = ND(c, dp);
  if (np->kind == TR_APP && np->nargs == 0 && (uint32_t)np->val == wild_sym) return TC_X86_TRUE;
  tr_term dl = deref_at(s, lbl, bd);
  if (dp == dl) return TC_X86_TRUE;
  const tr_node *nl = ND(c, dl);
  if (np->kind == TR_APP && nl->kind == TR_APP && np->val == nl->val && np->nargs == nl->nargs) {
    uint32_t na = np->nargs;
    for (uint32_t i = 0; i < na; i++) {
      int r = m3_pat_match_c(s, ARG(c, dp, i), ARG(c, dl, i), wild_sym, use_ho, bd, depth - 1);
      if (r != TC_X86_TRUE) return r;
    }
    return TC_X86_TRUE;
  }
  if (np->kind == TR_LAM && nl->kind == TR_LAM)
    return m3_pat_match_c(s, ARG(c, dp, 0), ARG(c, dl, 0), wild_sym, use_ho, bd + 1, depth - 1);
  return use_ho ? ho_same_rec_c(s, dp, dl, bd, 0)
                : (same(s, dp, dl) ? TC_X86_TRUE : (s->budget_hit ? TC_X86_BUDGET : TC_X86_FALSE));
}

static int m3_classify_c(tr_state *s, tr_term pat, tr_term pat_wild, uint32_t wild_sym,
                         uint32_t cur, const tr_term *slot_opened, size_t nsl, bool use_ho) {
  if (s->sl[cur].schema) {
    if (!slot_opened || cur >= nsl || !slot_opened[cur]) return TC_X86_NEEDS_HOST;
    int pos = use_ho ? ho_common_instance_c(s, pat_wild, slot_opened[cur])
                     : common_instance(s, pat_wild, slot_opened[cur]);
    if (pos < 0 && pos != TC_X86_UNDETERMINED) return pos;
    return pos == TC_X86_FALSE ? 0 : 3; /* CLS_IMPOSSIBLE : CLS_UNDETERMINED */
  }
  int sm = (wild_sym != TR_NIL)
               ? m3_pat_match_c(s, pat, s->sl[cur].label, wild_sym, use_ho, 0, 64u)
               : (use_ho ? ho_same_rec_c(s, pat, s->sl[cur].label, 0, 0)
                         : (same(s, pat, s->sl[cur].label) ? TC_X86_TRUE
                                                           : (s->budget_hit ? TC_X86_BUDGET : TC_X86_FALSE)));
  if (sm < 0) return sm;
  if (sm == TC_X86_TRUE) { /* CLS_DEFINITE */
    rec_same(s, pat, s->sl[cur].label, wild_sym != TR_NIL);
    return 1;
  }
  int pos = use_ho ? ho_common_instance_c(s, pat_wild, s->sl[cur].label)
                   : common_instance(s, pat_wild, s->sl[cur].label);
  if (pos == TC_X86_UNDETERMINED) return 3; /* CLS_UNDETERMINED */
  if (pos < 0) return pos;
  return pos == TC_X86_TRUE ? 2 : 0; /* CLS_POSSIBLE : CLS_IMPOSSIBLE */
}

static int m3_score_c(tr_state *s, tr_term label, int32_t score_arg, tr_numv *out) {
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
  tr_numv extreme = {0, TR_NONE}; /* MIN and MAX: the least or greatest number, of any size */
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
        int sm = use_ho ? ho_same_rec_c(s, s->sl[cur].label, bag[j], 0, 0)
                        : (same(s, s->sl[cur].label, bag[j]) ? TC_X86_TRUE
                                                             : (s->budget_hit ? TC_X86_BUDGET : TC_X86_FALSE));
        if (sm < 0) { rc = sm; goto done; }
        if (sm == TC_X86_TRUE) {
          rec_same(s, s->sl[cur].label, bag[j], false);
          used[j] = 1;
          matched = true;
          break;
        }
      }
      if (!matched) { rc = TC_X86_FALSE; goto done; }
      continue;
    }
    tr_numv val = {0, TR_NONE};
    int sr = m3_score_c(s, s->sl[cur].label, score_arg, &val);
    if (sr < -1) { rc = sr; goto done; }
    if (sr == -1) { undet = true; continue; }
    if (sr == 0) { rc = TC_X86_FALSE; goto done; }
    if (agg_kind == TR_AGG_SUM) {
      tr_numv acc = {accum, TR_NONE};
      if (numv_add_i64(s->ctx, &acc, &val, &accum) < 0) undet = true;
    } else if (agg_kind == TR_AGG_MIN) {
      if (!has_val || numv_cmp(s->ctx, &val, &extreme) < 0) { extreme = val; has_val = true; }
    } else if (agg_kind == TR_AGG_MAX) {
      if (!has_val || numv_cmp(s->ctx, &val, &extreme) > 0) { extreme = val; has_val = true; }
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
  case TR_AGG_MAX:
    rc = (has_val && extreme.big == TR_NONE && extreme.v == expected) ? TC_X86_TRUE : TC_X86_FALSE;
    break;
  case TR_AGG_BAG:  rc = (count == nbag) ? TC_X86_TRUE : TC_X86_FALSE; break;
  }
done:
  if (used && used != used_stk) free(used);
  return rc;
}

static int m3_best_eval_c(tr_state *s, uint32_t space, tr_term pat, tr_term pat_wild,
                          uint32_t wild_sym, tr_occ cand_occ, int32_t score_arg,
                          bool strict_unique, const tr_term *slot_opened, size_t nsl, bool use_ho) {
  tr_numv cand_score = {0, TR_NONE}, best_other = {0, TR_NONE};
  bool found_cand = false, has_other = false, undet = false;
  for (uint32_t cur = s->first; cur != TR_NIL; cur = s->sl[cur].next) {
    if (!fuel_tick(s)) return TC_X86_BUDGET;
    if (!space_matches(space, s->sl[cur].space)) continue;
    int cls = m3_classify_c(s, pat, pat_wild, wild_sym, cur, slot_opened, nsl, use_ho);
    if (cls < 0) return cls;
    if (cls == 0) continue;
    if (cls == 2) return TC_X86_FALSE;
    if (cls == 3) { undet = true; continue; }
    tr_numv val = {0, TR_NONE};
    int sr = m3_score_c(s, s->sl[cur].label, score_arg, &val);
    if (sr < -1) return sr;
    if (sr == -1) { undet = true; continue; }
    if (sr == 0) return TC_X86_FALSE;
    if (s->sl[cur].id == cand_occ) {
      cand_score = val;
      found_cand = true;
    } else if (!has_other || numv_cmp(s->ctx, &val, &best_other) > 0) {
      best_other = val;
      has_other = true;
    }
  }
  if (found_cand && has_other) {
    int cmp = numv_cmp(s->ctx, &cand_score, &best_other);
    if (strict_unique ? (cmp <= 0) : (cmp < 0))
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

static int eq_eval_arith_c(const tr_state *s, tr_term t, tr_numv *out) {
  const tr_ctx *c = s->ctx;
  const tr_node *raw = ND(c, t);
  if (raw->kind == TR_APP && raw->nargs == 2 && c->plus_sym != TR_NIL && raw->val == c->plus_sym) {
    tr_numv a, b;
    if (!numv_of(c, eq_deref_c(s, ARG(c, t, 0)), &a) || !numv_of(c, eq_deref_c(s, ARG(c, t, 1)), &b)) return 0;
    out->big = TR_NONE;
    return numv_add_i64(c, &a, &b, &out->v);
  }
  return numv_of(c, eq_deref_c(s, t), out);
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
      tr_numv va, vb;
      int ra = eq_eval_arith_c(s, g->a, &va);
      if (ra == -1) { any_undet = true; continue; }
      if (ra == 0) { if (out_fail) *out_fail = i; return TC_X86_STEP_GUARD_FAIL; }
      int rb = eq_eval_arith_c(s, g->b, &vb);
      if (rb == -1) { any_undet = true; continue; }
      if (rb == 0) { if (out_fail) *out_fail = i; return TC_X86_STEP_GUARD_FAIL; }
      int cmp = numv_cmp(s->ctx, &va, &vb);
      bool ok = (g->kind == TR_G_LESS) ? (cmp < 0) : (cmp <= 0);
      gr = ok ? TC_X86_TRUE : TC_X86_FALSE;
    } else if (g->kind == TR_G_NONE || g->kind == TR_G_COUNT ||
               g->kind == TR_G_ANY || g->kind == TR_G_COLLECT) {
      gr = eq_guard_scan_c(s, g, slot_opened, nsl);
    } else if (g->kind == TR_G_KIND) {
      gr = tr_atom_kind(s->ctx, eq_deref_c(s, g->a), eq_deref_c(s, g->b)) ? TC_X86_TRUE : TC_X86_FALSE;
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
    int p = common_instance(v->s, a, b);
    if (v->s->budget_hit) return 0;
    return p == TC_X86_TRUE ? 0 : p == TC_X86_FALSE ? 1 : -1;
  }
  case TR_G_LESS:
  case TR_G_LE: {
    tr_numv va, vb;
    int ra = eval_arith_c(v->s, a, &va);
    if (ra <= 0) return ra;
    int rb = eval_arith_c(v->s, b, &vb);
    if (rb <= 0) return rb;
    int cmp = numv_cmp(v->s->ctx, &va, &vb);
    return g->kind == TR_G_LESS ? (cmp < 0) : (cmp <= 0);
  }
  case TR_G_COLLECT: return collect_entailed_c(v, space, a, g->seen, g->nseen);
  case TR_G_QUERY: return g->region ? query_entailed(v, g, gx) : 0;
  case TR_G_HOST: return g->entailed ? g->entailed(v, g->env) : 0;
  case TR_G_AGGREGATE: return aggregate_entailed(v, g, gx);
  case TR_G_BEST: return best_entailed(v, g, gx);
  case TR_G_KIND: {
    /* an atom has no unknown and no application to perform: its head is what it is */
    tr_term x = deref(v->s, a), k = deref(v->s, b);
    if (v->s->budget_hit) return 0;
    return tr_atom_kind(v->s->ctx, x, k) ? 1 : 0;
  }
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
  if (!oka || !okb) return false;
  int r = common_instance(v->s, x, y);
  return r == TC_X86_TRUE || r == TC_X86_UNDETERMINED;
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
         k == TR_G_DIFFERENT || k == TR_G_LESS || k == TR_G_LE || k == TR_G_COLLECT || k == TR_G_KIND;
}

static bool guard_opens_b(tr_guard_kind k) {
  return k == TR_G_EQUAL || k == TR_G_DIFFERENT || k == TR_G_LESS || k == TR_G_LE || k == TR_G_KIND;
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
      int pos = ho_common_instance_c(s, pat, slot_opened[cur]);
      if (pos < 0 && pos != TC_X86_UNDETERMINED) return pos;
      if (pos != TC_X86_FALSE) undet = true;
      continue;
    }
    int sm = ho_same_rec_c(s, pat, s->sl[cur].label, 0, 0);
    if (sm < 0) return sm;
    if (sm == TC_X86_TRUE) {
      rec_same(s, pat, s->sl[cur].label, false);
      if (kind == TR_G_ANY) return TC_X86_TRUE;
      if (kind == TR_G_NONE) return TC_X86_FALSE;
      if (kind == TR_G_COLLECT && !ho_bsearch_u64_c(seen, nseen, s->sl[cur].id))
        return TC_X86_FALSE;
      def_cnt++;
    } else if (kind != TR_G_ANY) {
      int pos = ho_common_instance_c(s, pat, s->sl[cur].label);
      if (pos == TC_X86_UNDETERMINED) {
        undet = true;
        continue;
      }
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
      r = ho_same_rec_c(s, ga[i], gb[i], 0, 0);
    } else if (k == TR_G_DIFFERENT) {
      int pos = ho_common_instance_c(s, ga[i], gb[i]);
      if (pos < 0 && pos != TC_X86_UNDETERMINED) return pos;
      r = pos == TC_X86_TRUE ? TC_X86_FALSE : pos == TC_X86_FALSE ? TC_X86_TRUE : TC_X86_UNDETERMINED;
    } else if (k == TR_G_LESS || k == TR_G_LE) {
      tr_numv va, vb;
      int ra = eval_arith_c(s, ga[i], &va);
      if (ra != 1) r = ra;
      else {
        int rb = eval_arith_c(s, gb[i], &vb);
        if (rb != 1) r = rb;
        else {
          int cmp = numv_cmp(s->ctx, &va, &vb);
          r = (k == TR_G_LESS ? (cmp < 0) : (cmp <= 0)) ? TC_X86_TRUE : TC_X86_FALSE;
        }
      }
    } else if (k == TR_G_NONE || k == TR_G_COUNT || k == TR_G_ANY || k == TR_G_COLLECT) {
      size_t num = (k == TR_G_COLLECT) ? seen_counts[i] : guards[i].number;
      const uint64_t *arr = (k == TR_G_COLLECT) ? seen_sorted[i] : NULL;
      r = ho_guard_scan_c(s, k, sp, ga[i], num, arr, num, slot_opened, nsl);
    } else if (k == TR_G_KIND) {
      /* an atom has no unknown and no application to perform: its head is what it is */
      tr_term x = deref(s, ga[i]), kd = deref(s, gb[i]);
      if (s->budget_hit) return TC_X86_BUDGET;
      r = tr_atom_kind(s->ctx, x, kd) ? TC_X86_TRUE : TC_X86_FALSE;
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
  /* Reads and tells form one conjunction when the guard sees both. A
   * before-tells guard keeps the two equation phases separate. */
  int rc = ho_equation_verdict(s, pat, lab, nuse, tells, cut == TR_ASK_AFTER_TELLS ? ntells : 0);
  if (rc != TC_X86_TRUE) goto abort_step;
  if (cut == TR_ASK_AFTER_TELLS) {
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
    rc = ho_equation_verdict(s, NULL, NULL, 0, tells, ntells);
    if (rc != TC_X86_TRUE) goto abort_step;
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

/* A written pattern with wildcards matches a written atom: a wildcard matches any term, and the
 * rest is the same term (up to the function or pair laws where they are on). */
static bool written_wild_match(tr_state *s, tr_term p, tr_term l, uint32_t wsym, uint32_t rd) {
  tr_ctx *c = s->ctx;
  const tr_node *np = ND(c, p), *nl = ND(c, l);
  if (np->kind == TR_APP && np->nargs == 0 && (uint32_t)np->val == wsym) return true;
  if (nest_past(rd)) return false;
  if (np->kind == TR_APP && nl->kind == TR_APP && np->val == nl->val && np->nargs == nl->nargs) {
    for (uint32_t i = 0; i < np->nargs; i++)
      if (!written_wild_match(s, ARG(c, p, i), ARG(c, l, i), wsym, rd + 1)) return false;
    return true;
  }
  if (np->kind == TR_LAM && nl->kind == TR_LAM)
    return written_wild_match(s, ARG(c, p, 0), ARG(c, l, 0), wsym, rd + 1);
  return written_same(s, p, l);
}

/* ---- What a guard means, under the firing's own solution (HigherOrder.lean, hoGuardHolds) ----
 * The check decides each guard of a firing with a binder form on the terms the solution writes out
 * and the atoms of the store. */

/* The number a side of an order guard is, under the solution: as the guard reads it (eval_arith_c), a
 * rule-written sum (+ A B) of two numbers, or a number, each part written out (hoArithUnder). 1 with
 * the number, 0 for a side that is no number, -1 for a sum past 64 bits. */
static int written_arith(write_ctx *w, tr_term t, tr_numv *out) {
  const tr_ctx *c = w->s->ctx;
  const tr_node *raw = ND(c, t);
  if (raw->kind == TR_APP && raw->nargs == 2 && c->plus_sym != TR_NIL && raw->val == c->plus_sym) {
    tr_term a0 = ARG(c, t, 0), a1 = ARG(c, t, 1);
    tr_numv a, b;
    if (!numv_of(c, write_term(w, a0, false), &a) || !numv_of(c, write_term(w, a1, false), &b)) return 0;
    out->big = TR_NONE;
    return numv_add_i64(c, &a, &b, &out->v);
  }
  return numv_of(c, write_term(w, t, false), out);
}

/* An order guard: its two sides are numbers in its order. */
static bool written_order(write_ctx *w, tr_guard_kind k, tr_term a, tr_term b) {
  tr_numv va, vb;
  if (written_arith(w, a, &va) != 1 || written_arith(w, b, &vb) != 1) return false;
  int cmp = numv_cmp(w->s->ctx, &va, &vb);
  return k == TR_G_LESS ? cmp < 0 : cmp <= 0;
}

/* The atom in slot cur, written out, if the pattern (written out) is it, or, with wildcards wsym,
 * matches it: one of the atoms a scan finds (hoScanHits). TR_NONE otherwise. */
static tr_term written_hit(write_ctx *w, tr_term wp, uint32_t cur, uint32_t wsym) {
  tr_state *s = w->s;
  tr_term wl = write_term(w, s->sl[cur].label, false);
  bool hit = wsym != TR_NIL ? written_wild_match(s, wp, wl, wsym, 0) : written_same(s, wp, wl);
  return hit ? wl : TR_NONE;
}

/* The identifiers a collect or a query lists, as a set; false where one is no identifier. */
static bool seen_set(const tr_guard *g, u64map *seen, size_t *distinct) {
  if (g->nseen > 0 && !g->seen) return false;
  for (size_t j = 0; j < g->nseen; j++) {
    if (!g->seen[j] || g->seen[j] == TOMB) return false;
    u64map_put(seen, g->seen[j], 0);
  }
  *distinct = 0;
  for (size_t j = 0; j < seen->cap; j++) *distinct += seen->key[j] && seen->key[j] != TOMB;
  return true;
}

/* A scan of the store (none, count, any, collect), on the atoms it finds under the solution: those of
 * its space, other than schemas, that its pattern is, both written out. The firing's takes are still
 * in the store here, as when the scan was asked. */
static bool written_scan(write_ctx *w, const tr_guard *g, uint32_t space, tr_term pat) {
  tr_state *s = w->s;
  u64map seen = {0};
  size_t distinct = 0;
  bool ok = g->kind != TR_G_COLLECT || seen_set(g, &seen, &distinct);
  tr_term wp = write_term(w, pat, false);
  size_t hits = 0;
  for (uint32_t cur = s->first; ok && cur != TR_NIL; cur = s->sl[cur].next) {
    if (!space_matches(space, s->sl[cur].space) || s->sl[cur].schema) continue;
    if (written_hit(w, wp, cur, TR_NIL) == TR_NONE) continue;
    hits++;
    if (g->kind == TR_G_COLLECT && u64map_find(&seen, s->sl[cur].id) == SIZE_MAX) ok = false;
  }
  u64map_free(&seen);
  if (!ok) return false;
  switch (g->kind) {
  case TR_G_ANY: return hits > 0;
  case TR_G_ABSENT: return hits == 0;
  case TR_G_COUNT: return hits == g->number;
  case TR_G_COLLECT: return hits == distinct;
  default: return false;
  }
}

/* A declarative query, aggregate or best (M3), on the atoms it finds under the solution: those of its
 * space (or every space), other than schemas, that its pattern is, or with wildcards matches, both
 * written out; the scores and the bag read off them written out. */
static bool written_m3(write_ctx *w, const tr_guard *g, const tr_guard_ext *gx, tr_term pat,
                       const tr_term *bag, size_t nbag) {
  tr_state *s = w->s;
  tr_ctx *c = s->ctx;
  uint32_t space = gx ? gx->space : TR_SPACE_DEFAULT;
  uint32_t wsym = tr_symbol(c, "_", 0);
  uint32_t wild = m3_has_wild_c(c, pat, wsym) ? wsym : TR_NIL;
  int32_t score_arg = gx_score_arg(gx);
  tr_agg_kind agg = gx ? gx->agg_kind : TR_AGG_SIZE;
  u64map seen = {0};
  size_t distinct = 0;
  bool ok = g->kind != TR_G_QUERY || seen_set(g, &seen, &distinct);
  bool is_bag = g->kind == TR_G_AGGREGATE && agg == TR_AGG_BAG;
  tr_term *wbag = is_bag && nbag ? xrealloc(NULL, nbag * sizeof *wbag) : NULL;
  uint8_t *used = is_bag && nbag ? xrealloc(NULL, nbag) : NULL;
  for (size_t j = 0; wbag && j < nbag; j++) {
    wbag[j] = write_term(w, bag[j], false);
    used[j] = 0;
  }
  tr_term wp = write_term(w, pat, false);
  size_t count = 0;
  int64_t accum = 0;
  tr_numv extreme = {0, TR_NONE}, cand = {0, TR_NONE}, other = {0, TR_NONE};
  bool has_val = false, found_cand = false, has_other = false;
  for (uint32_t cur = s->first; ok && cur != TR_NIL; cur = s->sl[cur].next) {
    if (!space_matches(space, s->sl[cur].space) || s->sl[cur].schema) continue;
    tr_term wl = written_hit(w, wp, cur, wild);
    if (wl == TR_NONE) continue;
    count++;
    if (g->kind == TR_G_QUERY) {
      if (u64map_find(&seen, s->sl[cur].id) == SIZE_MAX) ok = false;
      continue;
    }
    if (g->kind == TR_G_AGGREGATE && agg == TR_AGG_SIZE) continue;
    if (is_bag) {
      bool matched = false;
      for (size_t j = 0; !matched && j < nbag; j++)
        if (!used[j] && written_same(s, wl, wbag[j])) used[j] = 1, matched = true;
      ok = matched;
      continue;
    }
    tr_numv val = {0, TR_NONE};
    if (m3_score_c(s, wl, score_arg, &val) != 1) {
      ok = false;
      continue;
    }
    if (g->kind == TR_G_BEST) {
      if (s->sl[cur].id == gx->candidate_occ) cand = val, found_cand = true;
      else if (!has_other || numv_cmp(c, &val, &other) > 0) other = val, has_other = true;
    } else if (agg == TR_AGG_SUM) {
      tr_numv acc = {accum, TR_NONE};
      if (numv_add_i64(c, &acc, &val, &accum) < 0) ok = false;
    } else if (agg == TR_AGG_MIN) {
      if (!has_val || numv_cmp(c, &val, &extreme) < 0) extreme = val, has_val = true;
    } else if (agg == TR_AGG_MAX) {
      if (!has_val || numv_cmp(c, &val, &extreme) > 0) extreme = val, has_val = true;
    }
  }
  u64map_free(&seen);
  free(wbag);
  free(used);
  if (!ok) return false;
  if (g->kind == TR_G_QUERY) return count == distinct;
  if (g->kind == TR_G_BEST) {
    if (!found_cand) return false;
    if (!has_other) return true;
    int cmp = numv_cmp(c, &cand, &other);
    return gx->strict_unique ? cmp > 0 : cmp >= 0;
  }
  switch (agg) {
  case TR_AGG_SIZE: return gx->agg_expected >= 0 && (uint64_t)gx->agg_expected == count;
  case TR_AGG_SUM: return accum == gx->agg_expected;
  case TR_AGG_MIN:
  case TR_AGG_MAX: return has_val && extreme.big == TR_NONE && extreme.v == gx->agg_expected;
  case TR_AGG_BAG: return count == nbag;
  }
  return false;
}

/* A guard the client decides: a host predicate, or a region query, aggregate or best. */
static bool guard_is_client(const tr_guard *g, const tr_guard_ext *gx) {
  return g->kind == TR_G_HOST ||
         ((g->kind == TR_G_QUERY || g->kind == TR_G_AGGREGATE || g->kind == TR_G_BEST) &&
          !guard_is_m3_declarative(g, gx));
}

static tr_verdict decide_run(tr_state *s, const tr_firing *f, const tr_firing_ext *ext, tr_result *r, bool commit) {
  if (s->borrowed_store && (f->ntakes || f->nmakes)) {
    r->decision_route = TR_DECISION_NOT_RUN;
    return refuse(r, TR_PERMISSIONS, 0);
  }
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
  tr_eq *equations = NULL;
  size_t nequations = 0;
  stack equation_terms = {0}, other_terms = {0};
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
  tr_backend entry_backend = s->backend;
  uint8_t dec_bf = 0, make_bf = 0; /* binder forms of the terms the decision reads; of the made labels */
  uint8_t pos_bf = 0;              /* of the terms the solver makes one: patterns, atoms used, told pairs */
  uint8_t dec_flags = 0;
  bool dec_loose = false;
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
  bool binder_nodes = s->ctx->binder_nodes;
  if (ok && binder_nodes) {
    const tr_ctx *bc = s->ctx;
#define SEE(t) (dec_bf |= BFL(bc, (t)), dec_flags |= ND(bc, (t))->flags, dec_loose |= ND(bc, (t))->loose_bvar != 0)
    for (size_t i = 0; i < nuse; i++) SEE(pat[i]), pos_bf |= BFL(bc, pat[i]);
    for (size_t i = 0; i < 2 * f->ntells; i++) SEE(tells[i]), pos_bf |= BFL(bc, tells[i]);
    for (size_t i = 0; i < f->nguards; i++) {
      SEE(ga[i]);
      SEE(gb[i]);
      if (m3_bags && m3_bags[i])
        for (size_t j = 0; j < m3_bag_counts[i]; j++) SEE(m3_bags[i][j]);
    }
    for (size_t i = 0; i < f->napart; i++) {
      SEE(apart[i].left);
      SEE(apart[i].right);
    }
    for (size_t i = 0; i < f->nmakes; i++) make_bf |= BFL(bc, made[i]);
    /* A text marker is around one unknown. The rational-tree and equality-bubble profiles have no
     * reading for a plain unknown below a binder. */
    if (((dec_bf | make_bf) & BF_TEXT_BAD) ||
        (eq_needed && ((dec_bf | make_bf) & (BF_BARE_UNDER | BF_TEXT))))
      ok = false;
  }
  /* The x86-64 images and the DAG routines read every unknown as text. That differs from the
   * binder reading where a plain unknown below a binder, a text marker or a parameterless
   * application is met, or where an applied unknown below a binder gets a value with a loose
   * index. Such a form can be met in the firing's own terms and the atoms it uses, in a binding
   * (reached through a frame variable, a disequation or a scanned atom), or in an atom that a
   * guard scans (a pattern without a binder still matches two parts of one atom against each
   * other when it repeats an unknown). Then
   * the firing is decided by the binder-aware host routines; the x86-only backend declines it.
   * So is a firing with a guard that asks whether no solution exists (a disequation, a scan of
   * the store) where an applied unknown can be met: the images take the solver's failure for the
   * answer, and the host asks the check (refuted). And so is a firing whose solver can meet an
   * application of an unknown that is no pattern (not to distinct indices, or with a loose
   * index): the images solve an equation between two such applications by making the heads and
   * the arguments one, where the host declines it and the firing gets no verdict. */
  bool scans_store = false, asks_none = false;
  for (size_t i = 0; i < f->nguards; i++) {
    tr_guard_kind gk = f->guards[i].kind;
    if (!(gk == TR_G_EQUAL || gk == TR_G_DIFFERENT || gk == TR_G_LESS || gk == TR_G_LE || gk == TR_G_KIND))
      scans_store = true;
    if (!(gk == TR_G_EQUAL || gk == TR_G_LESS || gk == TR_G_LE || gk == TR_G_KIND)) asks_none = true;
  }
#define BF_RISKY(bf, loose) (((bf) & BF_HOST) || (((bf) & BF_APPLY_UNDER) && (loose)))
#define ROUTE_BINDERS()                                                                          \
  do {                                                                                           \
    bool loose_ = dec_loose || s->seen_loose;                                                    \
    if (!s->firing_binders &&                                                                    \
        (BF_RISKY(dec_bf, loose_) ||                                                             \
         (BF_RISKY(s->seen_bind_bf, loose_) &&                                                   \
          ((dec_flags & TR_FLAG_HAS_VAR) || s->live_ds > 0 || scans_store)) ||                   \
         (BF_RISKY(s->seen_atom_bf, loose_) && scans_store) ||                                   \
         (asks_none && ((dec_bf | s->seen_bind_bf | s->seen_atom_bf) &                           \
                        (BF_APPLIED | BF_APPLY_UNDER))) ||                                       \
         ((pos_bf | s->seen_bind_bf) & BF_APPLY_OTHER) ||                                        \
         (((pos_bf | s->seen_bind_bf) & BF_APPLIED) && loose_))) {                               \
      if (s->backend == TR_BACKEND_VERICORE) {                                                   \
        r->verdict = out = TR_NO_VERDICT;                                                        \
        r->decision_route = TR_DECISION_VERICORE_DECLINED;                                       \
        goto done;                                                                               \
      }                                                                                          \
      s->firing_binders = true;                                                                  \
      s->backend = TR_BACKEND_C;                                                                 \
    }                                                                                            \
  } while (0)
  if (ok && binder_nodes) ROUTE_BINDERS();
  /* With the pair laws a projection of an unknown, alone or as the head of an application, may
   * become a term of another form: the images take it for a symbol of its own. Such a firing is
   * decided by the host routines, which read it as a place they do not solve. */
  if (ok && s->pair_eta_enabled && !s->firing_binders) {
    if (s->backend == TR_BACKEND_VERICORE) {
      r->verdict = out = TR_NO_VERDICT;
      r->decision_route = TR_DECISION_VERICORE_DECLINED;
      goto done;
    }
    s->firing_binders = true;
    s->backend = TR_BACKEND_C;
  }
  /* A numeral past 64 bits is read by the host routines' arithmetic alone: the images know 64-bit
   * codes. A firing with an arithmetic guard, in a context that has made such a numeral, is decided
   * by the host routines. */
  if (ok && s->ctx->has_big && !s->firing_binders) {
    bool arith = false;
    for (size_t i = 0; i < f->nguards; i++) {
      tr_guard_kind gk = f->guards[i].kind;
      arith = arith || gk == TR_G_LESS || gk == TR_G_LE || gk == TR_G_AGGREGATE || gk == TR_G_BEST;
    }
    if (arith) {
      if (s->backend == TR_BACKEND_VERICORE) {
        r->verdict = out = TR_NO_VERDICT;
        r->decision_route = TR_DECISION_VERICORE_DECLINED;
        goto done;
      }
      s->firing_binders = true;
      s->backend = TR_BACKEND_C;
    }
  }
  /* Rational trees and equality bubbles are decided by their own solver (eq_*), which knows no
   * application, neither the function nor the pair laws, and no scope levels, and decides the
   * guards of the base kinds. A firing under one of them outside that gets no verdict: the binder
   * solver and the host routines do not know the profile's equalities (an equation they cannot
   * solve may have a solution, and two terms they keep apart may be one). HigherOrder.lean,
   * hoProfileOutside (w11 E3, 2026-12-05). The applications and levels of the state are read from
   * has_ho_terms and has_any_levels, set when one enters the state and kept, where the specification
   * reads the state as it is. */
  /* A state whose bindings reach back to their own variables, made under rational trees, has no
   * reading with finite trees: a firing over it gets no verdict (w11 R5-8, 2026-12-05). */
  if (ok && !s->rational_enabled && s->cyclic_binds) {
    r->verdict = out = TR_NO_VERDICT;
    if (s->backend == TR_BACKEND_VERICORE) r->decision_route = TR_DECISION_VERICORE_DECLINED;
    goto done;
  }
  if (ok && eq_needed) {
    tr_ctx *pc = s->ctx;
    uint8_t pfl = 0;
    for (size_t i = 0; i < nuse; i++) pfl |= ND(pc, pat[i])->flags;
    for (size_t i = 0; i < 2 * f->ntells; i++) pfl |= ND(pc, tells[i])->flags;
    for (size_t i = 0; i < f->napart; i++) pfl |= ND(pc, apart[i].left)->flags | ND(pc, apart[i].right)->flags;
    for (size_t i = 0; i < f->nmakes; i++) pfl |= ND(pc, made[i])->flags;
    /* the bubbles as they stand: (@apply (lam ^0) a) = b makes a and b one term by a step the
     * congruence closure does not know (w11 R5-2, 2026-12-05) */
    for (size_t i = 0; i < s->neq_bubbles; i++)
      pfl |= ND(pc, s->eq_bubbles[i].left)->flags | ND(pc, s->eq_bubbles[i].right)->flags;
    bool other_guard = false;
    for (size_t i = 0; i < f->nguards; i++) {
      const tr_guard_ext *gx = (ext && ext->guards) ? &ext->guards[i] : NULL;
      tr_guard_kind k = f->guards[i].kind;
      if (ga[i]) pfl |= ND(pc, ga[i])->flags;
      if (gb[i]) pfl |= ND(pc, gb[i])->flags;
      if (m3_bags && m3_bags[i])
        for (size_t j = 0; j < m3_bag_counts[i]; j++) pfl |= ND(pc, m3_bags[i][j])->flags;
      if (guard_is_m3_declarative(&f->guards[i], gx) ||
          !(k == TR_G_EQUAL || k == TR_G_NONE || k == TR_G_COUNT || k == TR_G_ANY || k == TR_G_DIFFERENT ||
            k == TR_G_LESS || k == TR_G_LE || k == TR_G_COLLECT || k == TR_G_KIND))
        other_guard = true;
    }
    bool levels = s->has_any_levels;
    if (ext && ext->local_levels)
      for (uint32_t i = 0; i < f->locals; i++) levels = levels || ext->local_levels[i] > 0;
    if (ext && ext->fresh_levels)
      for (uint32_t j = 0; j < f->fresh; j++) levels = levels || ext->fresh_levels[j] > 0;
    /* a theory of the client (tr_state_set_theory) rewrites terms the congruence closure reads as
     * they stand (w11 R5-9) */
    if (s->eta_enabled || s->pair_eta_enabled || levels || s->has_ho_terms || (pfl & TR_FLAG_HAS_APPLY) ||
        other_guard || s->normalize) {
      r->verdict = out = TR_NO_VERDICT;
      if (s->backend == TR_BACKEND_VERICORE) r->decision_route = TR_DECISION_VERICORE_DECLINED;
      goto done;
    }
  }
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
  /* the flag is read again: opening a stored schema may have made the first binder form */
  if (s->ctx->binder_nodes) {
    const tr_ctx *bc = s->ctx;
    for (size_t i = 0; i < nuse; i++) SEE(lab[i]), pos_bf |= BFL(bc, lab[i]);
    ROUTE_BINDERS();
  }
  s->firing_bf = dec_bf;
  s->text_in_play = ((dec_bf | make_bf) & BF_TEXT) != 0;
  s->nrecs = 0;
  bool below_binders = !s->rational_enabled && !s->normalize &&
                       ((dec_bf | make_bf | s->seen_bind_bf) & BF_BINDER) != 0;
  bool check_answer = below_binders && s->neq_bubbles == 0;
  bool general = ext && ext->general;
  if (general && s->backend == TR_BACKEND_VERICORE) {
    r->verdict = out = TR_NO_VERDICT;
    r->decision_route = TR_DECISION_VERICORE_DECLINED;
    goto done;
  }
  /* The independent pattern solver sees the equations with the entry
   * bindings written in. The support check uses the original terms. */
  if (general) {
    nequations = nuse + f->ntells;
    equations = xrealloc(NULL, (nequations + 1) * sizeof *equations);
    write_ctx entry = {.s = s, .env = true};
    bool pair_eta = s->pair_eta_enabled;
    s->pair_eta_enabled = false;
    for (size_t i = 0; i < nuse && !entry.failed; i++) {
      push(&equation_terms, pat[i]);
      push(&equation_terms, lab[i]);
      equations[i] = (tr_eq){write_term(&entry, pat[i], false), write_term(&entry, lab[i], false)};
    }
    for (size_t i = 0; i < f->ntells && !entry.failed; i++) {
      push(&equation_terms, tells[2 * i]);
      push(&equation_terms, tells[2 * i + 1]);
      equations[nuse + i] = (tr_eq){write_term(&entry, tells[2 * i], false), write_term(&entry, tells[2 * i + 1], false)};
    }
    s->pair_eta_enabled = pair_eta;
    bool truncated = entry.failed || s->budget_hit;
    write_ctx_free(&entry);
    if (truncated) goto budget_out;
    for (uint32_t i = 0; i < s->nvars; ++i) {
      if (s->bind[i] == TR_NONE) continue;
      push(&equation_terms, tr_var(s->ctx, i));
      push(&equation_terms, s->bind[i]);
    }
    for (size_t i = 0; i < f->nmakes; ++i) push(&other_terms, made[i]);
    for (size_t i = 0; i < f->napart; ++i) {
      push(&other_terms, apart[i].left);
      push(&other_terms, apart[i].right);
    }
    for (size_t i = 0; i < f->nguards; ++i) {
      push(&other_terms, ga[i]);
      push(&other_terms, gb[i]);
      for (size_t j = 0; m3_bags && j < m3_bag_counts[i]; ++j)
        push(&other_terms, m3_bags[i][j]);
    }
  }
#undef SEE
#undef ROUTE_BINDERS
#undef BF_RISKY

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
                   firing_has_levels || s->has_ho_terms || s->firing_binders ||
                   ((step_ho_flags & TR_FLAG_HAS_APPLY) != 0);
  s->firing_levels = firing_has_levels;
  if (ho_needed) ensure_ho_symbols(s->ctx, s->pair_eta_enabled);


  tr_ask_cut cut = ext ? ext->ask_cut : TR_ASK_AFTER_TELLS;
  bool use_told_ho = s->normalize || ho_needed;
  s->told = use_told_ho ? apart : NULL;
  s->ntold = use_told_ho ? f->napart : 0;
  tr_view v = {s, o, (uint32_t)top};
  bool undetermined = false;

  /* all_native: every guard is of a kind the x86-64 images decide. step_native: every guard is of a
   * kind the step routines of the profiles (eq_decide_step_c, ho_decide_step_c) decide: those, and
   * the kind check (TR_G_KIND), which the images do not know. */
  bool all_native = !s->normalize;
  bool step_native = !s->normalize;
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
      if (k != TR_G_KIND) step_native = false;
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
  if ((step_native || has_m3_guards) && any_schema_scan && max_schema > 0 && top + max_schema <= TR_LOCAL_BIT) {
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
  if ((step_native || has_m3_guards) && (ho_needed || eq_needed || has_m3_guards || s->backend != TR_BACKEND_C) && f->nguards > 0) {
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
      /* An undecided higher-order native image may leave work for the host.
       * Its admitted and refused results still have to agree. */
      x86_step_ran = !ho_needed || x_step_rc != TC_X86_UNDETERMINED;
      if (!x86_step_ran) r->decision_route = TR_DECISION_HOST_RESUME;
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
  if (eq_needed && !ho_needed && !has_m3_guards && step_native) {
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
  if (ho_needed && step_native) {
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
  if (ho_needed) {
    c_step_rc = ho_equation_verdict(s, pat, lab, nuse, tells, cut == TR_ASK_AFTER_TELLS ? f->ntells : 0);
    if (c_step_rc != TC_X86_TRUE) goto phase5_checked_end;
  } else {
    for (size_t i = 0; ok && i < nuse; i++) {
      ok = unify(s, pat[i], lab[i]);
      if (s->budget_hit) {
        c_step_rc = TC_X86_BUDGET;
        goto phase5_checked_end;
      }
    }
  }
  if (!ok) {
    if (s->declined_guess) undetermined = true;
    else c_step_rc = TC_X86_FALSE;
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
    if (ho_needed) {
      c_step_rc = ho_equation_verdict(s, NULL, NULL, 0, tells, f->ntells);
      if (c_step_rc != TC_X86_TRUE) goto phase5_checked_end;
    } else {
      for (size_t i = 0; ok && i < f->ntells; i++) {
        ok = unify(s, tells[2 * i], tells[2 * i + 1]);
        if (s->budget_hit) {
          c_step_rc = TC_X86_BUDGET;
          goto phase5_checked_end;
        }
      }
    }
    if (!ok && s->declined_guess) {
      undetermined = true;
      goto phase5_checked_end;
    }
    if (!ok || !separated_advance(s)) {
      c_step_rc = s->budget_hit ? TC_X86_BUDGET : TC_X86_FALSE;
      goto phase5_checked_end;
    }
  } else {
    for (size_t i = 0; !ho_needed && ok && i < f->ntells; i++) {
      ok = unify(s, tells[2 * i], tells[2 * i + 1]);
      if (s->budget_hit) {
        c_step_rc = TC_X86_BUDGET;
        goto phase5_checked_end;
      }
    }
    if (!ok && s->declined_guess) {
      undetermined = true;
      goto phase5_checked_end;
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
  /* any other status of the step decides nothing: a term nested past what the solver walks, or a
   * resource the step asked for, is no solution and no refutation (w11 R6-1: such a status was
   * read as admitted, with the solved equations undone) */
  if (c_step_rc < 0 && c_step_rc != TC_X86_STEP_GUARD_FAIL) {
    r->verdict = out = TR_NO_VERDICT;
    goto done;
  }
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
  /* A guard the client decides reads the terms as the solution resolves them: asked after the tells,
   * it was asked under the solution itself; asked before them, it is asked again now, the solution's
   * bindings in place, in the default profile (the check's own reading of a guard, as of every other
   * kind: HigherOrder.lean, hoChecked). A guard of the engine's own kinds on a firing with no binder
   * form is not asked again: its terms are first-order, read as the solution writes them, and an
   * answer it gave holds under every later binding (a term found to be the pattern stays it, a
   * refuted equation stays refuted, a number stays that number, an atom of a kind stays one). */
  if (cut == TR_ASK_BEFORE_TELLS && !s->rational_enabled && s->neq_bubbles == 0 && !s->normalize)
    for (size_t i = 0; i < f->nguards; i++) {
      const tr_guard *g = &f->guards[i];
      const tr_guard_ext *gx = (ext && ext->guards) ? &ext->guards[i] : NULL;
      if (!guard_is_client(g, gx)) continue;
      if (guard_entailed_c(&v, g, gx, ga[i], gb[i]) != 1) {
        out = refuse(r, TR_UNSOLVABLE, 0);
        goto done;
      }
    }
  r->verdict = out = TR_ADMITTED;
  r->first_name = s->nnames;
  s->last_fuel_remaining = s->fuel;
  /* With a binder form in play the terms are written out below binders, and in the default
   * profile the check decides the firing: also when it is only asked whether it would fire. */
  /* Where the check below does not run, a firing that asks for a most general solution is decided
   * here; where it runs, after it. */
  if (general && !check_answer && !general_checked_c(s, equations, nequations, &equation_terms, &other_terms)) {
    if (s->budget_hit) goto budget_out;
    r->verdict = out = TR_NO_VERDICT;
    goto done;
  }
  if (!commit && !check_answer) goto done;

  /* ---- 6. Atomic Settlement & Publication ---- */
  unwind_temp_watches(s, base_nwtrail, base_nds, base_live_ds, base_nws);
  uint64_t prom_top = top > s->ho_top ? top : s->ho_top;
  promote = prom_top < 65 ? promote_stk : xrealloc(NULL, (prom_top + 1) * sizeof *promote);
  for (uint64_t i = 0; i <= prom_top; i++) promote[i] = TR_NIL;
  uint32_t nvars = s->nvars;
  rebuild inst = {RESOLVE, true, promote, &nvars, 0, 0}, kept = {RESOLVE, false, NULL, NULL, 0, 0};
  if (below_binders) {
    tr_ctx *bc = s->ctx;
    settle_ctx sx = {s, promote, &nvars, false};
    bool levels_before = s->has_any_levels;
    uint32_t nv0 = s->nvars;
    tr_term *settled = xrealloc(NULL, ((size_t)nv0 + 1) * sizeof *settled);
    tr_term *made_new = xrealloc(NULL, (f->nmakes + 1) * sizeof *made_new);
    tr_eq *apart_new = xrealloc(NULL, (f->napart + 1) * sizeof *apart_new);
    tr_term *locals_new = r->locals ? xrealloc(NULL, ((size_t)f->locals + 1) * sizeof *locals_new) : NULL;
    for (uint32_t v = 0; v < nv0; v++)
      settled[v] = s->bind[v] != TR_NONE ? settle_rec(&sx, s->bind[v], 0, false, 0) : TR_NONE;
    for (size_t i = 0; i < f->nmakes; i++)
      made_new[i] = settle_rec(&sx, made[i], 0, f->makes[i].schema_locals != 0, 0);
    for (size_t i = 0; i < f->napart; i++) {
      apart_new[i].left = settle_rec(&sx, apart[i].left, 0, false, 0);
      apart_new[i].right = settle_rec(&sx, apart[i].right, 0, false, 0);
    }
    if (locals_new)
      for (uint32_t i = 0; i < f->locals; i++) locals_new[i] = settle_rec(&sx, tr_local(bc, i), 0, false, 0);
    /* settling or writing that reaches its bound was cut short: a redex whose steps do not end,
     * as one that is its own result, has no written form, and the steps are exhausted (w11 R5-7);
     * so is a value whose redex the deref left as it was (w11 R6-1) */
    bool pass = !sx.failed && !s->budget_hit;
    bool exhausted = sx.failed || s->budget_hit;
    if (pass && s->neq_bubbles == 0) {
      /* The check. The solver proposed the bindings; nothing is published unless, written out
       * under them, each take and read is the atom it uses, both sides of each told equation
       * agree, each made atom is the instance of its label, each binding is the solution's
       * value, no text is left to copy later, and closed inputs give closed atoms. */
      write_ctx w = {s, true, promote, {NULL, 0, 0}, {NULL, 0, 0}, {NULL, 0, 0}, false, 0, 0, {NULL, 0, 0}, {NULL, 0, 0}, {NULL, 0, 0}, 0, 0};
      bool inputs_closed = true;
#define PLAIN(t) (ND(bc, (t))->loose_bvar == 0 && !(BFL(bc, (t)) & BF_TEXT))
      for (size_t i = 0; pass && i < nuse; i++) {
        pass = written_same(s, write_term(&w, pat[i], false), write_term(&w, lab[i], false));
        inputs_closed &= PLAIN(pat[i]) && PLAIN(lab[i]);
      }
      for (size_t i = 0; pass && i < f->ntells; i++) {
        pass = written_same(s, write_term(&w, tells[2 * i], false), write_term(&w, tells[2 * i + 1], false));
        inputs_closed &= PLAIN(tells[2 * i]) && PLAIN(tells[2 * i + 1]);
      }
      for (size_t i = 0; pass && i < f->nmakes; i++) {
        pass = made_new[i] == write_term(&w, made[i], f->makes[i].schema_locals != 0) &&
               !(BFL(bc, made_new[i]) & BF_TEXT);
        inputs_closed &= PLAIN(made[i]);
      }
#undef PLAIN
      for (uint32_t v = 0; pass && v < nv0; v++)
        if (settled[v] != TR_NONE)
          pass = settled[v] == write_term(&w, tr_var(bc, v), false) && !(BFL(bc, settled[v]) & BF_TEXT);
      for (size_t i = 0; pass && i < f->napart; i++)
        pass = !((BFL(bc, apart_new[i].left) | BFL(bc, apart_new[i].right)) & BF_TEXT);
      /* Each guard of the firing, of every kind, means what it means here, under the firing's own
       * solution (HigherOrder.lean, hoChecked, hoGuardHolds): the two sides of an equality guard are
       * one term, of a disequation guard two; the term of a kind guard is an atom of its kind; the
       * two sides of an order guard are numbers in its order; a scan gives its answer on the atoms
       * it finds, those of its space, other than schemas, that its pattern is (with wildcards,
       * matches), both written out; a guard the client decides was asked under the solution (at
       * the admission above). The answer when the guard was asked is an early decision (a refusal
       * sound: a refuted equation has no solution), so this refuses only a firing whose early
       * answer was wrong. What a scan rests on, written out: each pair it found to be one term is
       * one term, and each pattern with wildcards matches its atom; and the two sides of each
       * disequation in force, and of each the firing adds, differ. */
      for (size_t i = 0; pass && i < f->nguards; i++) {
        const tr_guard *g = &f->guards[i];
        const tr_guard_ext *gx = (ext && ext->guards) ? &ext->guards[i] : NULL;
        tr_guard_kind k = g->kind;
        if (k == TR_G_EQUAL)
          pass = written_same(s, write_term(&w, ga[i], false), write_term(&w, gb[i], false));
        else if (k == TR_G_DIFFERENT) {
          /* no solution makes the sides one term, with the disequations in force when the guard was
           * asked (HigherOrder.lean, hoDiffers): sides with no unknown differ; sides with unknowns
           * differ and the check refutes their equation; with the function or pair laws, which the
           * refutation does not read, the sides differ up to them */
          tr_term wa = write_term(&w, ga[i], false), wb = write_term(&w, gb[i], false);
          pass = !written_same(s, wa, wb);
          if (pass && !s->eta_enabled && !s->pair_eta_enabled &&
              ((ND(bc, wa)->flags | ND(bc, wb)->flags) & TR_FLAG_OPEN)) {
            bool after = cut == TR_ASK_AFTER_TELLS;
            const tr_eq *told0 = s->told;
            size_t ntold0 = s->ntold;
            s->told = after ? apart : NULL;
            s->ntold = after ? f->napart : 0;
            pass = no_solution_c(s, ga[i], gb[i]) || pat_refutes_c(s, ga[i], gb[i]);
            s->told = told0;
            s->ntold = ntold0;
          }
        } else if (k == TR_G_KIND)
          pass = tr_atom_kind(bc, write_term(&w, ga[i], false), write_term(&w, gb[i], false));
        else if (k == TR_G_LESS || k == TR_G_LE)
          pass = written_order(&w, k, ga[i], gb[i]);
        else if (guard_is_m3_declarative(g, gx))
          pass = written_m3(&w, g, gx, ga[i], m3_bags ? m3_bags[i] : NULL, m3_bag_counts ? m3_bag_counts[i] : 0);
        else if (k == TR_G_ABSENT || k == TR_G_COUNT || k == TR_G_ANY || k == TR_G_COLLECT)
          pass = written_scan(&w, g, gx ? gx->space : TR_SPACE_DEFAULT, ga[i]);
      }
      if (pass && s->nrecs > 0) {
        uint32_t wsym = tr_symbol(bc, "_", 0);
        for (size_t i = 0; pass && i < s->nrecs; i++) {
          tr_term ra = write_term(&w, s->recs[i].a, false), rb = write_term(&w, s->recs[i].b, false);
          pass = s->recs[i].wild ? written_wild_match(s, ra, rb, wsym, 0) : written_same(s, ra, rb);
        }
      }
      for (size_t i = 0; pass && i < s->nds; i++)
        if (s->ds[i].live)
          pass = !written_same(s, write_term(&w, s->ds[i].left, false), write_term(&w, s->ds[i].right, false));
      for (size_t i = 0; pass && i < f->napart; i++)
        pass = !written_same(s, write_term(&w, apart[i].left, false), write_term(&w, apart[i].right, false));
      if (pass && inputs_closed) {
        /* the bindings the state had before the firing */
        bool *fresh = xrealloc(NULL, ((size_t)nv0 + 1) * sizeof *fresh);
        memset(fresh, 0, ((size_t)nv0 + 1) * sizeof *fresh);
        for (size_t i = 0; i < s->ntrail; i++)
          if (!(s->trail[i].slot & TR_LOCAL_BIT) && s->trail[i].old_val == TR_NONE) fresh[s->trail[i].slot] = true;
        for (uint32_t v = 0; v < nv0; v++)
          if (s->bind[v] != TR_NONE && !fresh[v] && ND(bc, s->bind[v])->loose_bvar != 0) inputs_closed = false;
        free(fresh);
      }
      if (pass && inputs_closed) {
        for (size_t i = 0; pass && i < f->nmakes; i++) pass = ND(bc, made_new[i])->loose_bvar == 0;
        for (uint32_t v = 0; pass && v < nv0; v++)
          if (settled[v] != TR_NONE) pass = ND(bc, settled[v])->loose_bvar == 0;
      }
      if (w.failed || s->budget_hit) pass = false, exhausted = true;
      write_ctx_free(&w);
    }
    if (pass && general && !general_checked_c(s, equations, nequations, &equation_terms, &other_terms)) {
      for (uint32_t v = nv0; v < nvars; v++) s->var_level[v] = 0u;
      s->has_any_levels = levels_before;
      free(settled);
      free(made_new);
      free(apart_new);
      free(locals_new);
      if (s->budget_hit) goto budget_out;
      r->verdict = out = TR_NO_VERDICT;
      goto done;
    }
    if (!pass || !commit) {
      for (uint32_t v = nv0; v < nvars; v++) s->var_level[v] = 0u;
      s->has_any_levels = levels_before;
      free(settled);
      free(made_new);
      free(apart_new);
      free(locals_new);
      if (!pass && exhausted) {
        r->verdict = out = TR_BUDGET_EXHAUSTED;
        r->reason = TR_BUDGET;
      } else if (!pass) {
        if (entry_backend == TR_BACKEND_VERICORE) {
          /* the images admitted; the host check did not confirm, and the x86-only backend takes
           * no decision from the host */
          r->verdict = out = TR_NO_VERDICT;
          r->reason = TR_OK;
          r->decision_route = TR_DECISION_VERICORE_DECLINED;
        } else {
          out = refuse(r, TR_UNSOLVABLE, 0);
        }
      }
      goto done;
    }
    for (size_t i = 0; i < s->ntrail; i++) {
      uint32_t slot = s->trail[i].slot;
      if (!(slot & TR_LOCAL_BIT)) {
        s->bind[slot] = settled[slot];
        if (ND(bc, settled[slot])->flags & TR_FLAG_HAS_APPLY) s->has_ho_terms = true;
      }
    }
    for (size_t i = 0; i < f->nmakes; i++) {
      made[i] = made_new[i];
      if (ND(bc, made[i])->flags & TR_FLAG_HAS_APPLY) s->has_ho_terms = true;
    }
    for (size_t i = 0; i < f->napart; i++) {
      apart[i] = apart_new[i];
      if ((ND(bc, apart[i].left)->flags | ND(bc, apart[i].right)->flags) & TR_FLAG_HAS_APPLY)
        s->has_ho_terms = true;
    }
    if (locals_new)
      for (uint32_t i = 0; i < f->locals; i++) r->locals[i] = locals_new[i];
    free(settled);
    free(made_new);
    free(apart_new);
    free(locals_new);
  } else {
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
  }
  /* a writing cut off is no value: nothing is published (w11 RB-1) */
  if (s->budget_hit) goto budget_out;
  /* The binder forms now in the state, and whether it has a loose index or a bound binder. */
  for (size_t i = 0; i < s->ntrail; i++) {
    uint32_t slot = s->trail[i].slot;
    if (!(slot & TR_LOCAL_BIT)) {
      const tr_node *nb = ND(s->ctx, s->bind[slot]);
      if (s->ctx->binder_nodes) s->seen_bind_bf |= BFL(s->ctx, s->bind[slot]);
      s->seen_loose |= nb->loose_bvar != 0;
      s->seen_bind_lam |= (nb->flags & TR_FLAG_HAS_LAM) != 0;
    }
  }
  for (size_t i = 0; i < f->nmakes; i++) {
    if (s->ctx->binder_nodes) s->seen_atom_bf |= BFL(s->ctx, made[i]);
    s->seen_loose |= ND(s->ctx, made[i])->loose_bvar != 0;
  }
  for (size_t i = 0; i < f->napart; i++) {
    const tr_node *nl = ND(s->ctx, apart[i].left), *nr = ND(s->ctx, apart[i].right);
    if (s->ctx->binder_nodes) s->seen_bind_bf |= BFL(s->ctx, apart[i].left) | BFL(s->ctx, apart[i].right);
    s->seen_loose |= (nl->loose_bvar | nr->loose_bvar) != 0;
    s->seen_bind_lam |= ((nl->flags | nr->flags) & TR_FLAG_HAS_LAM) != 0;
  }
  size_t keep = 0;
  for (size_t i = 0; i < s->ntrail; i++) {
    tr_trail_entry e = s->trail[i];
    if (e.slot & TR_LOCAL_BIT) s->env[e.slot & ~TR_LOCAL_BIT] = TR_NONE;
    else if (e.old_val == TR_NONE) s->trail[keep++] = e;
  }
  s->ntrail = keep;
  s->nvars = nvars;
  /* the new names keep their levels; a level of a local the firing did not keep is gone with it */
  if (fresh_levels_installed)
    for (uint32_t j = 0; j < f->fresh; j++)
      if (s->name_level[s->nnames + j] > 0) s->has_any_levels = true;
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
  s->firing_binders = false;
  s->may_guess = false;
  s->declined_guess = false;
  s->text_in_play = false;
  s->firing_bf = 0;
  s->nrecs = 0;
  s->backend = entry_backend;
  if (s->local_level) {
    uint64_t clr = top > s->ho_top ? top : s->ho_top;
    if (clr > s->capenv) clr = s->capenv;
    for (uint64_t i = 0; i < clr; i++) s->local_level[i] = 0u;
  }
  s->ho_top = 0;
  s->has_fuel = false;
  s->budget_hit = false;
  u64map_free(&ids);
  free(equations);
  free(equation_terms.v);
  free(other_terms.v);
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

/* A firing decided on the kernel's deep stack. */
typedef struct {
  tr_state *s;
  const tr_firing *f;
  const tr_firing_ext *ext;
  tr_result *r;
  bool commit;
  tr_verdict out;
} deep_decision;

static void *decide_deep(void *arg) {
  deep_decision *d = arg;
  nest_limit = TR_DEEP_NESTING;
  nest_reached = false;
  d->out = decide_run(d->s, d->f, d->ext, d->r, d->commit);
  return NULL;
}

/* A firing whose walks reached the bound of the caller's stack is decided again on a stack of the
 * kernel's own: one not admitted has left the state as it was. */
static tr_verdict decide(tr_state *s, const tr_firing *f, const tr_firing_ext *ext, tr_result *r, bool commit) {
  bool shallow = nest_limit < TR_DEEP_NESTING;
  nest_reached = false;
  tr_verdict v = decide_run(s, f, ext, r, commit);
  if (!shallow || !nest_reached || v == TR_ADMITTED) return v;
  deep_decision d = {s, f, ext, r, commit, v};
  pthread_attr_t attr;
  pthread_t deep;
  if (pthread_attr_init(&attr) != 0) return v;
  bool started = pthread_attr_setstacksize(&attr, TR_DEEP_STACK) == 0 &&
                 pthread_create(&deep, &attr, decide_deep, &d) == 0;
  pthread_attr_destroy(&attr);
  if (!started || pthread_join(deep, NULL) != 0) return v;
  return d.out;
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
