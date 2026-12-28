/* tcalc_solver.c: the solver of the Transform Calculus, on the terms of the core's table
 * (tcalc_core.h). C11 + optional x86-64 core (reference/x86/tcalc_x86_core.S).
 *
 * Executes firings over the table's shared terms, frames, WAM locals,
 * trail-based unification with pair-memo and Miller higher-order pattern solving,
 * dif/2 variable-watched disequations, born-identity ledger, named spaces & rights,
 * universal-over-all-solutions guards/queries/aggregates/maximality, AfterTells /
 * BeforeTells ask cuts, explicit fuel accounting, and lockstep C11/x86-64 checking.
 * The optional x86 decision core shares the host's preparation and publication.
 */
#include "tcalc_solver_internal.h"
#include "tcalc_binder.h"
#include "tcalc_formation.h"
#include "tcalc_memory.h"
#include "tcalc_records.h"
#include "tcalc_term_memo.h"
#include "../../src/deep_call.h"
#if defined(__x86_64__) && !defined(TCALC_NO_X86)
#define TCALC_HAVE_X86 1
#include "reference/x86/tcalc_x86_abi.h"
#include "reference/x86/tcalc_x86_ext_abi.h"
#include "reference/x86/tcalc_x86_ho_abi.h"
#include "reference/x86/tcalc_x86_queries_abi.h"
#include "reference/x86/tcalc_x86_eq_abi.h"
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

#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>

/* ============================================================================================
 * Allocation and hashing.
 * ========================================================================================== */

static void *xrealloc(void *p, size_t n) {
  void *q = tc_memory(p, n, 1);
  if (!q) tc_out_of_memory();
  return q;
}

static void *xcalloc(size_t n, size_t size) {
  void *p = tc_memory_zero(n, size);
  if (!p) tc_out_of_memory();
  return p;
}

static void *more_room(void *p, size_t *cap, size_t size) {
  void *q = tc_memory_more(p, cap, size);
  if (!q) tc_out_of_memory();
  return q;
}

#define GROW(arr, len, cap)                                \
  do {                                                     \
    if ((len) >= (cap)) {                                  \
      size_t cap_ = (cap);                                 \
      (arr) = more_room((arr), &cap_, sizeof *(arr));      \
      (cap) = cap_;                                        \
    }                                                      \
  } while (0)

#define DUP(src, n) ((n) ? memcpy(xrealloc(NULL, (size_t)(n) * sizeof *(src)), (src), (size_t)(n) * sizeof *(src)) : NULL)

static uint64_t mix(uint64_t h, uint64_t x) {
  h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
  return h * 0xff51afd7ed558ccdULL;
}

/* ============================================================================================
 * Terms, operators, and work lists.
 *
 * The solver has no terms of its own. It reads and makes them in the calculus's table (TcTerms),
 * where equal terms are one term, and keeps a record for each term it has read: its shape and what
 * is free in it. The record is a tr_node, the layout the x86-64 images read.
 * ========================================================================================== */

/* An operator: a name with a number of arguments. In the table an application is its head and then
 * its arguments. The head is the symbol of the name, or the mark of a binding form for an applied
 * function and for a text marker; a constant is its symbol alone. A tuple, the operator TR_TUPLE, is
 * its fields alone: its name stands first only where the first field is a symbol, which would otherwise
 * be read as a head. A context that reads by fields has only the tuples and the binding forms: a
 * symbol is a value there, and no field of a tuple is its head. */
typedef struct {
  char *name;
  uint32_t arity;
  uint32_t hash; /* the table's hash of the head, which a new copy of a collected head has as well */
  tr_term head;  /* TR_NIL from the collection that takes it until it is made again (operator_head) */
  bool tuple;
  int64_t form; /* stable across collection, distinct from a data symbol with the same spelling */
} symbol;

typedef struct {
  tr_term *v;
  size_t n, cap;
} stack;

static void push(stack *p, tr_term a);

/* What the solver keeps of a term it has read. */
typedef struct {
  tr_node node;          /* its shape and what is free in it */
  tr_term term;
  uint32_t stamp, seen;  /* the notes of the walks */
  tr_term memo;
  uint16_t bflags;       /* its binder forms (BF_*), filled in from the first binder, application, text
                            marker or named tuple on */
  uint32_t binders;      /* full reach in this table, even when node.loose_bvar saturates */
} term_record;

struct tr_ctx {
  TcTermReader reader; /* told of the table's collections (after_collection) */
  TcTerms *terms;     /* the table whose terms the solver reads and makes */
  bool own_terms;     /* made by tr_ctx_new, freed with the context */
  bool no_memory;     /* the table has made no term where one was needed (made_term) */
  tr_reason limit;    /* tr_ctx_limit */
  bool by_fields;     /* the reading of tr_ctx_on_fields */
  TcTermMemo written[2]; /* what a term written otherwise than the solver writes it is read as:
                            as a judgment has it, and as an operand of a proof */
  term_record *read;  /* [capread]: the terms read, each after its arguments; the first is none */
  size_t nread, capread;
  size_t prefix_read; /* prefix of `read` already committed in an active monotone root prefix */
  TcOldPlaces left;   /* what `read` has left for a reader who looked at the half of a number (half_of) */
  uint64_t recorded;  /* the terms read so far, each with its arguments: an application may have any
                         number of them, so the growth bounds count both */
  uint32_t *place;    /* [capplace]: where a term of the table stands in `read`, 0 if it does not */
  size_t capplace;
#if TCALC_HAVE_X86
  tr_node *nodes;     /* [capnodes]: the records by the terms' numbers, as the images read them, all
                         zero for a term not read; none until an image runs */
  uint32_t *seen;     /* [capnodes]: the notes of the images */
  size_t capnodes;
#endif
  bool prune_all_applications;
  tr_term *slots;     /* the terms read by the hash of the image that makes terms (index_terms) */
  size_t nslots, nindexed;
  symbol *syms;       /* operator 0 is none, so that a record of zeros is no term's */
  size_t nsyms, capsyms;
  uint32_t *symtab;   /* the head's hash and the arity -> operator */
  size_t capsymtab;
  bool has_big;       /* a numeral past 64 bits has been made: arithmetic guards go to the host */
  uint32_t plus_sym;  /* cached symbol id for binary "+" if declared, else TR_NIL */
  uint32_t pair_sym;  /* cached symbol id for binary "pair" if declared, else TR_NIL */
  uint32_t fst_sym;   /* cached symbol id for unary "fst" if declared, else TR_NIL */
  uint32_t snd_sym;   /* cached symbol id for unary "snd" if declared, else TR_NIL */
  uint32_t quote_sym, drop_sym; /* private unary operations, zero until read */
  uint32_t loose_sym; /* the operator of a loose index in the first-order reading (nosol_read) */
  tr_term tuple_name; /* the head of the operators of tuples, or TR_NONE until it is needed */
  uint64_t pc_steps;  /* the work of the check that knows patterns so far (PC_TICK) */
  bool pc_over;       /* the check gave up: no refutation, no certificate */
  bool pc_eta;        /* a clash may rest on a value that has one with fewer binders beside it */
  bool pc_drops;      /* an unknown took such a value */
  uint32_t apply_syms[TC_X86_HO_MAX_ARITY + 2]; /* cached "@apply"/0..33 */
  uint8_t *is_apply_sym; /* [capsyms]: 1 iff syms[id].name == "@apply" */
  uint32_t gen, seengen;
  tr_pairslot *pairs;
  size_t npairs, cappairs;
  uint32_t pairgen;
  stack lent[3];
  uint32_t *x86_work;
  size_t x86_work_cap;
  uint32_t *ho_scratch;
  size_t cap_ho_scratch;
  bool has_bflags;      /* the binder forms of the terms read are filled in */
  uint8_t *is_text_sym; /* [capsyms]: 1 iff syms[id].name == "@text" */
  bool binder_nodes;    /* some term has an unknown below a binder, an applied unknown, a text
                           marker or a parameterless application; until then no firing looks
                           for one */
  bool bv_bounded;      /* a resolve is under way: the walks of substitution and shifting it may
                           make are bounded (bv_left); past the bound bv_out is set and what the
                           walk returns is no value */
  bool bv_out;
  uint64_t bv_left;
  uint64_t bv_recorded_cap; /* and the terms it may make: past this many the walk is out as well */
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
  BF_APPLY_OTHER = 1u << 7, /* an application of an unknown that is not to distinct indices: no pattern */
  BF_NAMED_TUPLE = 1u << 8, /* a tuple whose name stands before its fields */
  BF_INVERSE     = 1u << 9  /* the mutually inverse unary operations */
};
#define BF_HOST (BF_BARE_UNDER | BF_TEXT | BF_APPLY0 | BF_INVERSE)
#define BF_BINDER (BF_BARE_UNDER | BF_APPLY_UNDER | BF_TEXT | BF_APPLY0 | BF_INVERSE)
/* Recursion bound of the host routines that go below binders. The x86-64 images stop at 256 and
 * hand deeper terms to the host. */
#define TR_BINDER_DEPTH 2048u

/* How deeply the host routines may nest. Each walk counts its nesting and stops past the bound.
 * A firing or a resolve first runs on its caller's stack with the bound TR_BINDER_DEPTH; where a
 * walk reached it, it is run again on the large stack of a deep call with the bound that this stack
 * holds. So a verdict does not depend on the caller's stack, and neither has a nesting bound of its
 * own. Past the bound of the large stack the limit is told as TR_NESTING. One level takes at most
 * TR_LEVEL_STACK bytes, also where a walk calls another one. */
#define TR_LEVEL_STACK 4096u
static _Thread_local uint32_t nest_limit = TR_BINDER_DEPTH;
static _Thread_local bool nest_reached;
static uint32_t deep_nesting(void) { return (uint32_t)(cetta_deep_call_stack() / TR_LEVEL_STACK); }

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

/* Whether the solver has read the term: its record is there. */
static bool is_read(const tr_ctx *c, tr_term t) { return t < c->capplace && c->place[t] != 0; }

/* Whoever has the solver look at a term of the table has let it read the term. This is false for TR_NONE and for what
 * is no term. */
static bool has_read(const tr_ctx *c, tr_term t) {
  bool read = is_read(c, t);
#ifdef TC_MOVE_TABLES /* a setting for tests */
  if (!read && t && t < c->terms->nodes) tc_internal_fault("the solver looks at a term that it has not read");
#endif
  return read;
}

static inline term_record *REC(const tr_ctx *c, tr_term t) {
#ifdef TC_MOVE_TABLES
  (void)has_read(c, t);
#endif
  return &c->read[c->place[t]];
}
static inline const tr_node *ND(const tr_ctx *c, tr_term t) { return &REC(c, t)->node; }
static __attribute__((noinline, cold)) tr_term half_of(const tr_ctx *c, uint32_t item);
static inline tr_term ARG(const tr_ctx *c, tr_term t, uint32_t i) {
  uint32_t item = c->terms->item[ND(c, t)->args + i];
  return item < TC_HALF ? item : half_of(c, item);
}
/* The same for a term that is no number, since something in it is open or it is a binder or an application. */
static inline tr_term PART(const tr_ctx *c, tr_term t, uint32_t i) { return c->terms->item[ND(c, t)->args + i]; }
/* Two numbers that are two terms differ, and nothing makes them equal. */
static inline bool two_numbers(const tr_node *a, const tr_node *b) { return (a->flags & b->flags & TR_FLAG_NUMBER) != 0; }

/* Room for the places of the terms below `need`, false without memory for them. Only those of the
 * terms read are written: the pages of a large table the solver never looks at cost nothing. */
static bool reserve_places(tr_ctx *c, size_t need) {
  if (need <= c->capplace) return true;
  size_t cap = c->capplace ? c->capplace : 1024;
  while (cap < need) cap *= 2;
  uint32_t *place = calloc(cap, sizeof *place);
  if (!place) {
    cap = need + need / 8;
    place = tc_memory_zero(cap, sizeof *place);
  }
  if (!place) return false;
  for (size_t i = 1; i < c->nread; i++) place[c->read[i].term] = (uint32_t)i;
  free(c->place);
  c->place = place;
  c->capplace = cap;
  return true;
}

/* Room for one more record. */
static bool reserve_record(tr_ctx *c) {
  if (c->nread < c->capread) return true;
  tc_memory_forget(&c->left);
  term_record *read = tc_memory_more(c->read, &c->capread, sizeof *read);
  if (!read) return false;
  c->read = read;
  return true;
}

/* The number the table gives its next term, with a place for each term before it: what the walks
 * that go through the terms by number need. */
static size_t terms_end(tr_ctx *c) {
  if (!reserve_places(c, c->terms->nodes)) tc_out_of_memory();
  return c->terms->nodes;
}

#if TCALC_HAVE_X86
/* Room for the records of the terms below `need` by number. From the first image that runs on they
 * are kept with the others. */
static void reserve_nodes(tr_ctx *c, size_t need) {
  if (need <= c->capnodes) return;
  size_t cap = c->capnodes ? c->capnodes : 1024;
  while (cap < need) cap *= 2;
  free(c->nodes);
  free(c->seen);
  c->nodes = xcalloc(cap, sizeof *c->nodes);
  c->seen = xcalloc(cap, sizeof *c->seen);
  c->capnodes = cap;
  c->nodes[TR_NONE].kind = 0xff;
  for (size_t i = 1; i < c->nread; i++) c->nodes[c->read[i].term] = c->read[i].node;
}

/* The number of the table's next term, for an image that reads the records by number. */
static uint32_t nodes_end(tr_ctx *c) {
  reserve_nodes(c, c->terms->nodes);
  return (uint32_t)c->terms->nodes;
}
#endif

#if TCALC_HAVE_X86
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

/* A walk notes the terms it meets with a mark of its own. Once the marks run out, the notes left at
 * the terms are taken away. */
static void next_stamp(tr_ctx *c) {
  if (++c->gen == 0) {
    for (size_t i = 0; i < c->nread; i++) c->read[i].stamp = 0;
    c->gen = 1;
  }
}

static void forget_seen(tr_ctx *c) {
  for (size_t i = 0; i < c->nread; i++) c->read[i].seen = 0;
#if TCALC_HAVE_X86
  if (c->seen) memset(c->seen, 0, c->capnodes * sizeof *c->seen);
#endif
  c->seengen = 0;
}

static void next_seen(tr_ctx *c) {
  if (c->seengen == UINT32_MAX) forget_seen(c);
  c->seengen++;
}

static uint32_t umax(uint32_t a, uint32_t b) { return a > b ? a : b; }

static bool is_apply_symbol(const tr_ctx *c, uint32_t sym) {
  return sym < c->nsyms && c->is_apply_sym[sym] != 0;
}

static bool is_text_symbol(const tr_ctx *c, uint32_t sym) {
  return sym < c->nsyms && c->is_text_sym[sym] != 0;
}

/* The forms the solver looks at: BF_NAMED_TUPLE is about how a term is written. */
static uint16_t BFL(const tr_ctx *c, tr_term t) { return REC(c, t)->bflags; }

static bool node_is_unknown(const tr_node *n) { return n->kind == TR_VAR || n->kind == TR_LOCAL; }

/* The head of an application that no solution changes: an index, a constant, or a term with a
 * symbol of its own. */
static bool rigid_head_node(const tr_ctx *c, const tr_node *h) {
  if (h->kind == TR_APP)
    return !is_apply_symbol(c, (uint32_t)h->val) && !is_text_symbol(c, (uint32_t)h->val);
  return h->kind == TR_BVAR || h->kind == TR_NAME || h->kind == TR_CODE || h->kind == TR_STRING ||
         h->kind == TR_FRESH || h->kind == TR_BIGNAT;
}

/* Whether a tuple with these fields is written with its name before them. */
static bool names_tuple(const tr_ctx *c, uint32_t sym, uint32_t nargs, const tr_term *args) {
  return c->syms[sym].tuple && !c->by_fields && nargs && c->terms->node[args[0]].kind == TC_SYMBOL;
}

/* The binder forms of a node whose arguments already have theirs. */
static uint16_t binder_flags(const tr_ctx *c, const tr_node *n, const tr_term *args) {
  if (n->flags & TR_FLAG_NUMBER) return 0;
  if (node_is_unknown(n)) return BF_BARE;
  if (n->kind == TR_LAM) {
    uint16_t f = REC(c, args[0])->bflags;
    if (f & BF_BARE) f |= BF_BARE_UNDER;
    if (f & BF_APPLIED) f |= BF_APPLY_UNDER;
    return f;
  }
  if (n->kind != TR_APP) return 0;
  uint16_t f = 0;
  uint32_t first = 0, sym = (uint32_t)n->val;
  if (is_apply_symbol(c, sym)) {
    /* the parameterless (@apply x) is x: its unknown is plain. (@apply) applies nothing: no
     * solver reads it, and the host answers for it */
    if (n->nargs <= 1) f |= BF_APPLY0;
    else if (node_is_unknown(ND(c, args[0]))) {
      f |= BF_APPLIED;
      first = 1;
      /* the solvers read patterns of at most TC_X86_HO_MAX_ARITY arguments: a longer one is none */
      if (n->nargs - 1 > TC_X86_HO_MAX_ARITY) f |= BF_APPLY_OTHER;
      for (uint32_t i = 1; i < n->nargs; i++) {
        const tr_node *a = ND(c, args[i]);
        if (a->kind != TR_BVAR) f |= BF_APPLY_OTHER;
        for (uint32_t j = 1; j < i; j++)
          if (args[j] == args[i]) f |= BF_APPLY_OTHER;
      }
    } else if (!rigid_head_node(c, ND(c, args[0]))) {
      /* a head a solution may change that is no unknown (a binder, an application, a text
       * marker): the application may become another term, and it is no pattern */
      f |= BF_APPLIED | BF_APPLY_OTHER;
    }
  } else if (is_text_symbol(c, sym)) {
    f |= BF_TEXT;
    if (!(n->nargs == 1 && node_is_unknown(ND(c, args[0])))) f |= BF_TEXT_BAD;
  } else if (sym == c->quote_sym || sym == c->drop_sym) {
    f |= BF_INVERSE;
  } else if (names_tuple(c, sym, n->nargs, args)) {
    f |= BF_NAMED_TUPLE;
  }
  for (uint32_t k = first; k < n->nargs; k++) f |= REC(c, args[k])->bflags;
  return f;
}

/* The binder forms of the terms read from the from-th on; the first time, of all of them. */
static void binder_flags_fill(tr_ctx *c, size_t from) {
  if (!c->has_bflags) {
    c->has_bflags = true;
    from = 1;
  }
  for (size_t i = from; i < c->nread; i++) {
    term_record *r = &c->read[i];
    r->bflags = binder_flags(c, &r->node, r->node.nargs ? c->terms->item + r->node.args : NULL);
    if (r->bflags & (BF_BINDER | BF_TEXT_BAD | BF_APPLIED | BF_APPLY_OTHER)) c->binder_nodes = true;
  }
}

static uint8_t application_flags(const tr_ctx *c, uint32_t arity, const tr_term *args) {
  if (arity >= 2 && ND(c, args[0])->kind == TR_BVAR)
    return TR_FLAG_HAS_APPLY | (c->prune_all_applications ? TR_FLAG_PRUNE_APPLY : 0);
  return TR_FLAG_HAS_APPLY | TR_FLAG_NONNEUTRAL_APPLY | TR_FLAG_PRUNE_APPLY;
}

/* Record a term of the table whose arguments, the items from args_at on, have been read. False
 * without memory for the record. */
static bool record(tr_ctx *c, tr_term t, tr_kind kind, uint64_t val, uint32_t nargs, uint32_t args_at) {
  if (!reserve_places(c, (size_t)t + 1) || !reserve_record(c)) return false;
  const tr_term *args = nargs ? c->terms->item + args_at : NULL;
  tr_node nd = {(uint8_t)kind, 0, 0, nargs, args_at, 0, 0, 0, val, 0};
  /* the count an index needs, held at UINT32_MAX for the index UINT32_MAX (which no state has):
   * a count that wrapped to 0 would pass every shape check */
#define NEED(v) ((uint32_t)(v) == UINT32_MAX ? UINT32_MAX : (uint32_t)(v) + 1u)
  if (kind == TR_VAR) nd.flags = TR_FLAG_HAS_VAR, nd.maxvar = NEED(val);
  if (kind == TR_LOCAL) nd.flags = TR_FLAG_HAS_LOCAL, nd.maxlocal = NEED(val);
  if (kind == TR_FRESH) nd.flags = TR_FLAG_HAS_FRESH;
  if (kind == TR_NAME) nd.maxname = NEED(val);
#undef NEED
  /* A large index can become closed after enough abstractions. Keep the
   * full range in the reader record and project it onto the compact node
   * only after accounting for a binder. A term table has fewer than
   * TC_HALF terms. An index needing UINT32_MAX or more binders can never
   * reach a binder in this table, even at its greatest possible depth. */
  uint32_t binders = kind != TR_BVAR ? 0u : val >= UINT32_MAX ? UINT32_MAX : (uint32_t)val + 1u;
  if (kind == TR_LAM) nd.flags = TR_FLAG_HAS_LAM;
  if (kind == TR_APP && is_apply_symbol(c, (uint32_t)val))
    nd.flags = application_flags(c, nargs, args);
  /* a number is closed, and its half is not read before somebody looks at it */
  const bool number = nargs && args[nargs - 1] >= TC_HALF;
  for (uint32_t k = number ? nargs : 0; k < nargs; k++) {
    const term_record *child = REC(c, args[k]);
    const tr_node *a = &child->node;
    nd.flags |= a->flags;
    nd.maxvar = umax(nd.maxvar, a->maxvar);
    nd.maxname = umax(nd.maxname, a->maxname);
    nd.maxlocal = umax(nd.maxlocal, a->maxlocal);
    binders = umax(binders, child->binders);
  }
  if (kind == TR_LAM && binders && binders != UINT32_MAX) --binders;
  nd.loose_bvar = binders >= UINT16_MAX ? UINT16_MAX : (uint16_t)binders;
  nd.flags = number ? TR_FLAG_NUMBER : nd.flags & (uint8_t)~TR_FLAG_NUMBER;
  c->place[t] = (uint32_t)c->nread;
  c->read[c->nread++] = (term_record){.node = nd, .term = t, .binders = binders};
  c->recorded += 1 + (uint64_t)nargs;
#if TCALC_HAVE_X86
  if (c->nodes) {
    reserve_nodes(c, (size_t)t + 1);
    c->nodes[t] = nd;
  }
#endif
  if (c->has_bflags || kind == TR_LAM ||
      (kind == TR_APP && (is_apply_symbol(c, (uint32_t)val) || is_text_symbol(c, (uint32_t)val) ||
                          val == c->quote_sym || val == c->drop_sym ||
                          names_tuple(c, (uint32_t)val, nargs, args))))
    binder_flags_fill(c, c->nread - 1);
  return true;
}

/* A term the table has made. Without memory it makes none, now and from then on, and its owner
 * finds it `failed`: the solver has no more steps (fuel_tick), and what it has found is no answer
 * (decide). The table of a context's own has no owner to look at it. */
static tr_term made_term(tr_ctx *c, tr_term t) {
  if (t == TR_NONE) {
    if (c->own_terms) tc_out_of_memory();
    c->no_memory = true;
  }
  return t;
}

/* No term, where the notes about one had no memory. */
static tr_term no_term(tr_ctx *c) {
  c->terms->failed = true;
  return made_term(c, TR_NONE);
}

/* The table's term for a head with arguments. */
static tr_term headed_term(tr_ctx *c, tr_term head, const tr_term *args, uint32_t nargs) {
  tr_term small[16];
  tr_term *items = nargs < 16 ? small : xrealloc(NULL, ((size_t)nargs + 1) * sizeof *items);
  items[0] = head;
  if (nargs) memcpy(items + 1, args, nargs * sizeof *args);
  tr_term t = made_term(c, tc_expression(c->terms, items, nargs + 1));
  if (items != small) free(items);
  return t;
}

/* The mark that opens a binding form in the table. */
static tr_term form_mark(tr_ctx *c, int64_t form) { return made_term(c, tc_binding(c->terms, form)); }

/* The term at the head of an operator's applications; none for a tuple read by fields. */
static tr_term head_term(tr_ctx *c, const char *name, uint32_t arity) {
  if (strcmp(name, "@apply") == 0 && (arity > 0 || c->by_fields)) return form_mark(c, TC_BINDER_APPLY);
  if (strcmp(name, "@text") == 0 && arity == 1) return form_mark(c, TC_BINDER_TEXT);
  if (strcmp(name, TR_TUPLE) == 0 && c->by_fields) return TR_NONE;
  return made_term(c, tc_symbol(c->terms, name, strlen(name)));
}

/* The operator of a loose index in the first-order reading (nosol_read). Its head is a mark of its
 * own, which tr_symbol never returns, so no term a reader or a client builds has it (the
 * specification's HOSym.loose). */
#define LOOSE_INDEX INT64_MIN

/* The head of an operator, made again if a collection has taken it. */
static tr_term operator_head(tr_ctx *c, uint32_t op) {
  symbol *s = &c->syms[op];
  if (s->head == TR_NIL)
    s->head = s->form ? form_mark(c, s->form) : head_term(c, s->name, s->arity);
  return s->head;
}

/* A name, an index or a fresh name: its form around its number. */
static tr_term numbered_term(tr_ctx *c, int64_t form, uint64_t number) {
  tr_term n = made_term(c, tc_integer(c->terms, (int64_t)number));
  return headed_term(c, form_mark(c, form), &n, 1);
}

/* The term of a kind with a value (an operator, a number or an index) and arguments, all read
 * already: made in the table if it is not there, and read. */
static tr_term intern(tr_ctx *c, tr_kind kind, uint64_t val, uint32_t nargs, const tr_term *args) {
  TcTerms *terms = c->terms;
  tr_term t = TR_NONE;
  uint32_t head = 0; /* the items before the arguments */
  switch (kind) {
  case TR_APP:
    if (c->syms[val].tuple && !names_tuple(c, (uint32_t)val, nargs, args)) {
      t = made_term(c, tc_expression(terms, args, nargs));
    } else if (nargs == 0 && !c->by_fields) {
      t = operator_head(c, (uint32_t)val);
    } else {
      t = headed_term(c, operator_head(c, (uint32_t)val), args, nargs);
      head = 1;
    }
    break;
  case TR_LAM:
    t = headed_term(c, form_mark(c, TC_BINDER_LAMBDA), args, 1);
    head = 1;
    break;
  case TR_CODE: t = made_term(c, tc_integer(terms, (int64_t)val)); break;
  case TR_VAR:
  case TR_LOCAL: t = made_term(c, (kind == TR_VAR) != c->by_fields ? tc_unknown(terms, (uint32_t)val)
                                                               : tc_local(terms, (uint32_t)val)); break;
  case TR_NAME: t = numbered_term(c, TC_BINDER_NAME, val); break;
  case TR_FRESH: t = numbered_term(c, TC_BINDER_BUILD_FRESH, val); break;
  case TR_BVAR: t = numbered_term(c, TC_BINDER_INDEX, val); break;
  case TR_STRING:
  case TR_BIGNAT: t = (tr_term)val; break; /* its own value: the table keeps the text */
  }
  /* A suffix spliced while substituting changes the tuple arity. Its
   * record must describe the result of substitution. */
  if (t && terms->clause_patterns && kind == TR_APP && nargs && !is_read(c, t) &&
      tc_length(terms, t) != nargs + head) return tr_term_of(c, t);
  if (t && !is_read(c, t) && !record(c, t, kind, val, nargs, nargs ? terms->node[t].start + head : 0))
    return no_term(c);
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

static uint32_t head_hash(const tr_ctx *c, tr_term head) { return head ? c->terms->node[head].hash : 0; }

/* A new entry in the list of operators. */
static uint32_t symbol_entry(tr_ctx *c, const char *name, uint32_t arity, tr_term head) {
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
  c->syms[id] = (symbol){memcpy(xrealloc(NULL, len), name, len), arity, head_hash(c, head), head,
                         strcmp(name, TR_TUPLE) == 0,
                         head && tc_kind(c->terms, head) == TC_BINDING ? tc_value(c->terms, head) : 0};
  return id;
}

/* A collection has given the numbers of the terms it dropped to others and moved the items of those
 * it kept. A term is kept with its arguments, so the records of those kept stand but for that. */
static void after_collection(TcTermReader *reader) {
  tr_ctx *c = (tr_ctx *)reader;
  const TcTerms *terms = c->terms;
#define KEPT(t) ((t) < terms->nodes && terms->node[t].kind != TC_RECYCLED_NODE)
  size_t start = (terms->last_collect_preserved_prefix && c->prefix_read >= 1 && c->prefix_read <= c->nread)
      ? c->prefix_read : 1;
  size_t kept = start;
  tc_memory_forget(&c->left);
  for (size_t i = start; i < c->nread; i++) {
    term_record r = c->read[i];
    bool stays = KEPT(r.term);
    if (stays && r.node.nargs)
      r.node.args = terms->node[r.term].start + (terms->node[r.term].length - r.node.nargs);
    c->place[r.term] = stays ? (uint32_t)kept : 0;
#if TCALC_HAVE_X86
    if (c->nodes) c->nodes[r.term] = stays ? r.node : (tr_node){0};
#endif
    if (stays) c->read[kept++] = r;
  }
  c->nread = kept;
  c->prefix_read = terms->last_collect_has_prefix ? kept : 1;
  for (uint32_t i = 1; i < c->nsyms; i++)
    if (c->syms[i].head != TR_NIL && !KEPT(c->syms[i].head)) c->syms[i].head = TR_NIL;
  if (!KEPT(c->tuple_name)) c->tuple_name = TR_NONE;
#undef KEPT
  for (int i = 0; i < 2; i++) {
    free(c->written[i].slots);
    c->written[i] = (TcTermMemo){0};
  }
  free(c->slots);
  c->slots = NULL;
  c->nslots = c->nindexed = 0;
}

static tr_ctx *context_on(TcTerms *terms, bool own_terms, bool by_fields) {
  if (!terms) tc_out_of_memory();
  if (!tc_has_item_offsets(terms)) return NULL;
  tr_ctx *c = xcalloc(1, sizeof *c);
  c->reader = (TcTermReader){terms->readers, after_collection};
  terms->readers = &c->reader;
  c->terms = terms;
  c->own_terms = own_terms;
  c->by_fields = by_fields;
  c->plus_sym = TR_NIL;
  c->pair_sym = TR_NIL;
  c->fst_sym = TR_NIL;
  c->snd_sym = TR_NIL;
  c->loose_sym = TR_NIL;
  for (uint32_t k = 0; k < TC_X86_HO_MAX_ARITY + 2; k++) c->apply_syms[k] = TR_NIL;
  if (!reserve_places(c, 1) || !reserve_record(c)) tc_out_of_memory();
  c->read[c->nread++] = (term_record){.node.kind = 0xff};
  c->prefix_read = 1;
  symbol_entry(c, "", 0, TR_NONE);
  return c;
}

tr_ctx *tr_ctx_new(void) { return context_on(tc_terms_new(), true, false); }
tr_ctx *tr_ctx_on_heads(TcTerms *terms) { return context_on(terms, false, false); }
tr_ctx *tr_ctx_on_fields(TcTerms *terms) { return context_on(terms, false, true); }

void tr_ctx_free(tr_ctx *c) {
  if (!c) return;
  TcTermReader **at = &c->terms->readers;
  while (*at != &c->reader) at = &(*at)->next;
  *at = c->reader.next;
  for (size_t i = 0; i < c->nsyms; i++) free(c->syms[i].name);
  free(c->syms);
  free(c->is_apply_sym);
  free(c->is_text_sym);
  free(c->symtab);
  tc_memory_forget(&c->left);
  free(c->read);
  free(c->place);
#if TCALC_HAVE_X86
  free(c->nodes);
  free(c->seen);
#endif
  free(c->slots);
  free(c->pairs);
  for (int i = 0; i < 3; i++) free(c->lent[i].v);
  for (int i = 0; i < 2; i++) free(c->written[i].slots);
  free(c->x86_work);
  free(c->ho_scratch);
  if (c->own_terms) tc_terms_free(c->terms);
  free(c);
}

TcTerms *tr_ctx_table(const tr_ctx *c) { return c->terms; }

size_t tr_ctx_terms(const tr_ctx *c) { return c->terms->nodes - 1; }

/* The operator with a head and a number of arguments, 0 if there is none yet. */
static uint32_t operator_of(tr_ctx *c, uint32_t arity, tr_term head) {
  if (!c->capsymtab) return 0;
  uint32_t hash = head_hash(c, head);
  size_t j = (size_t)mix(hash, arity) & (c->capsymtab - 1);
  for (; c->symtab[j]; j = (j + 1) & (c->capsymtab - 1)) {
    uint32_t op = c->symtab[j];
    if (c->syms[op].hash == hash && c->syms[op].arity == arity && operator_head(c, op) == head) return op;
  }
  return 0;
}

/* The same, made if there is none yet. */
static uint32_t operator_at(tr_ctx *c, const char *name, uint32_t arity, tr_term head) {
  uint32_t op = operator_of(c, arity, head);
  if (op) return op;
  if (2 * (c->nsyms + 1) > c->capsymtab) {
    size_t cap = c->capsymtab ? 2 * c->capsymtab : 64;
    free(c->symtab);
    c->symtab = xcalloc(cap, sizeof *c->symtab);
    c->capsymtab = cap;
    for (uint32_t i = 1; i < c->nsyms; i++) {
      size_t j = (size_t)mix(c->syms[i].hash, c->syms[i].arity) & (cap - 1);
      while (c->symtab[j]) j = (j + 1) & (cap - 1);
      c->symtab[j] = i;
    }
  }
  op = symbol_entry(c, name, arity, head);
  size_t j = (size_t)mix(c->syms[op].hash, arity) & (c->capsymtab - 1);
  while (c->symtab[j]) j = (j + 1) & (c->capsymtab - 1);
  return c->symtab[j] = op;
}

/* Symbol IDs for these operations use private heads. A field whose value
 * is the ordinary symbol @ or * is still data after substitution. */
static uint32_t unary_operator(tr_ctx *c, TcBinderTag tag, tr_term head) {
  uint32_t *op = tag == TC_BINDER_QUOTE ? &c->quote_sym : &c->drop_sym;
  if (!*op) {
    if (!head) head = form_mark(c, tag);
    if (!head) return 0;
    *op = operator_at(c, tag == TC_BINDER_QUOTE ? "@" : "*", 1, head);
  }
  return *op;
}

static TcBinderTag unary_tag(const tr_ctx *c, tr_term t) {
  const tr_node *n = ND(c, t);
  if (n->kind != TR_APP || n->nargs != 1) return TC_SYNTAX;
  if (n->val == c->quote_sym) return TC_BINDER_QUOTE;
  if (n->val == c->drop_sym) return TC_BINDER_DROP;
  return TC_SYNTAX;
}

static uint32_t loose_symbol(tr_ctx *c) {
  if (c->loose_sym == TR_NIL) c->loose_sym = operator_at(c, "loose index", 1, form_mark(c, LOOSE_INDEX));
  return c->loose_sym;
}

/* The operator, which the solver knows by its name if it has a meaning of its own. */
static uint32_t named_operator(tr_ctx *c, const char *name, uint32_t arity, tr_term head) {
  size_t known = c->nsyms;
  uint32_t id = operator_at(c, name, arity, head);
  if (id < known) return id;
  bool is_app = strcmp(name, "@apply") == 0, is_text = strcmp(name, "@text") == 0;
  c->is_apply_sym[id] = is_app ? 1u : 0u;
  c->is_text_sym[id] = is_text ? 1u : 0u;
  if (is_app && arity <= TC_X86_HO_MAX_ARITY + 1) c->apply_syms[arity] = id;
  if (arity == 2 && strcmp(name, "+") == 0) c->plus_sym = id;
  if (arity == 2 && strcmp(name, "pair") == 0) c->pair_sym = id;
  if (arity == 1 && strcmp(name, "fst") == 0) c->fst_sym = id;
  if (arity == 1 && strcmp(name, "snd") == 0) c->snd_sym = id;
  return id;
}

uint32_t tr_symbol(tr_ctx *c, const char *name, uint32_t arity) {
  return named_operator(c, name, arity, head_term(c, name, arity));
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

/* The operator of the tuples with so many fields. */
static uint32_t tuple_operator(tr_ctx *c, uint32_t arity) {
  if (!c->by_fields && !c->tuple_name) c->tuple_name = head_term(c, TR_TUPLE, arity);
  return operator_at(c, TR_TUPLE, arity, c->tuple_name);
}

/* A term of the table as the solver reads it: its kind, its value, and the items that are its
 * arguments, all after the first `skip`. `same` if the solver writes the term so too, where its
 * arguments are read as themselves. */
typedef struct {
  tr_kind kind;
  uint64_t val;
  uint32_t skip, nargs;
  bool same;
} shape;

/* The shape of the application of an operator a symbol of the table names. */
static bool named_shape(tr_ctx *c, tr_term name, uint32_t skip, uint32_t nargs, shape *out) {
  uint32_t op = operator_of(c, nargs, name);
  if (!op) {
    size_t length;
    const char *bytes = tc_bytes(c->terms, name, &length);
    if (memchr(bytes, 0, length)) return false; /* a private name */
    char *copy = xrealloc(NULL, length + 1);
    memcpy(copy, bytes, length);
    copy[length] = 0;
    op = tr_symbol(c, copy, nargs);
    free(copy);
  }
  *out = (shape){TR_APP, op, skip, nargs, !c->syms[op].tuple && operator_head(c, op) == name};
  return true;
}

/* How a term is read. By fields a symbol is a value, and an expression is the tuple of its items. By
 * heads the symbol at the head of an expression is its operator, and one term may be written in
 * several ways: "(f)" is f, "(@tuple a b)" is the tuple of a and b, an "@apply" or "@text" written as
 * a symbol is the mark, and an unknown of a caller is a parameter. A literal and an
 * operand of a proof keep "(f)" as the tuple of f: the literal would otherwise pass for its value
 * before it is formed, and a witness addresses the operand as it is written. False for what is no term
 * of the solver. */
static bool term_shape(tr_ctx *c, tr_term t, bool operand, shape *out) {
  const TcTerms *terms = c->terms;
  const TcNode *n = &terms->node[t];
  *out = (shape){TR_STRING, t, 0, 0, true};
  switch (n->kind) {
  case TC_SYMBOL: return c->by_fields || named_shape(c, t, 0, 0, out);
  case TC_STRING:
  case TC_ISSUED: return true; /* rigid leaf, compared by its interned handle */
  case TC_INTEGER: *out = (shape){TR_CODE, (uint64_t)n->value, 0, 0, true}; return true;
  case TC_BIG_INTEGER: out->kind = TR_BIGNAT; c->has_big = true; return true;
  case TC_UNKNOWN: *out = (shape){TR_LOCAL, (uint32_t)n->value, 0, 0, c->by_fields}; return true;
  case TC_LOCAL: *out = (shape){c->by_fields ? TR_VAR : TR_LOCAL, (uint32_t)n->value, 0, 0, true}; return true;
  case TC_EXPRESSION: break;
  default: return false;
  }
  uint32_t length = n->length;
  const tr_term *item = terms->item + n->start;
  const TcNode *head = length ? &terms->node[item[0]] : NULL;
  if (!head || head->kind != TC_BINDING) {
    bool symbol = !c->by_fields && head && head->kind == TC_SYMBOL;
    if (symbol && (length > 1 || (!operand && !tc_literal_class(terms, item[0])))) {
      bool named = length > 1 && item[1] < TC_HALF && terms->node[item[1]].kind == TC_SYMBOL;
      if (!named_shape(c, item[0], 1, length - 1, out)) return false;
      if (length == 1) out->same = false;
      else if (c->syms[out->val].tuple) out->same = named;
    } else {
      *out = (shape){TR_APP, tuple_operator(c, length), 0, length, !symbol};
    }
    return true;
  }
  if (head->value == TC_BINDER_APPLY) {
    bool applied = length > 1 || c->by_fields;
    uint32_t op = applied ? named_operator(c, "@apply", length - 1, item[0]) : tr_symbol(c, "@apply", 0);
    *out = (shape){TR_APP, op, 1, length - 1, applied};
    return true;
  }
  if (length != 2) return false;
  const TcNode *number = &terms->node[item[1]];
  uint64_t index = number->kind == TC_INTEGER && number->value >= 0 ? (uint64_t)number->value : UINT64_MAX;
  switch (head->value) {
  case TC_BINDER_QUOTE:
  case TC_BINDER_DROP:
    *out = (shape){TR_APP, unary_operator(c, (TcBinderTag)head->value, item[0]), 1, 1, true};
    return out->val != 0;
  case TC_BINDER_LAMBDA: *out = (shape){TR_LAM, 0, 1, 1, true}; return true;
  case TC_BINDER_TEXT: *out = (shape){TR_APP, named_operator(c, "@text", 1, item[0]), 1, 1, true}; return true;
  case TC_BINDER_INDEX: *out = (shape){TR_BVAR, index, 0, 0, true}; return index != UINT64_MAX;
  case TC_BINDER_NAME: *out = (shape){TR_NAME, index, 0, 0, true}; return index <= UINT32_MAX;
  case TC_BINDER_BUILD_FRESH:
    *out = (shape){TR_FRESH, index, 0, 0, true};
    return !c->by_fields && index <= UINT32_MAX;
  default: return false;
  }
}

/* What a term is read as, if it has been read: itself, unless the solver writes it otherwise. An
 * unknown the solver has made is not a caller's, though both have one number. */
static inline tr_term read_as(const tr_ctx *c, tr_term t, bool operand) {
  if (is_read(c, t) && (c->by_fields || !ND(c, t)->maxvar)) return t;
  return tc_memo_get(&c->written[operand], t);
}

static tr_term reading_of(tr_ctx *c, tr_term root, bool operand) {
  if (root == TR_NONE || root >= c->terms->nodes || c->terms->node[root].kind == TC_RECYCLED_NODE) return TR_NONE;
  tr_term result = read_as(c, root, operand);
  if (result) return result;
  stack open = borrow(c, 0), args = borrow(c, 1);
  push(&open, root);
  while (open.n) {
    tr_term t = open.v[open.n - 1];
    shape as;
    if ((result = read_as(c, t, operand))) {
      open.n--;
      continue;
    }
    if (!term_shape(c, t, operand, &as)) {
      result = TR_NONE;
      break;
    }
    size_t parts = open.n;
    uint32_t args_at = c->terms->node[t].start + as.skip;
    if (args.cap < as.nargs) args.v = xrealloc(args.v, (args.cap = as.nargs) * sizeof *args.v);
    /* A number is read without its half, which is read when somebody looks at it. */
    for (uint32_t i = as.nargs; i-- > 0;) {
      uint32_t part = c->terms->item[args_at + i];
      args.v[i] = part < TC_HALF ? read_as(c, part, operand) : part;
      if (!args.v[i]) push(&open, part);
      as.same &= args.v[i] == part;
    }
    if (open.n > parts) continue;
    if (as.same) {
      result = record(c, t, as.kind, as.val, as.nargs, as.nargs ? args_at : 0) ? t : no_term(c);
    } else {
      result = intern(c, as.kind, as.val, as.nargs, args.v);
      if (result && !tc_memo_put(&c->written[operand], t, result)) result = no_term(c);
    }
    if (!result) break;
    open.n--;
  }
  give_back(c, 1, args);
  give_back(c, 0, open);
  return result;
}

/* The half of a number, read as well. Who asks can hold records of other terms: records that need more room get it at
 * another place, and the old ones stay readable where they are. */
static tr_term half_of(const tr_ctx *reader, uint32_t item) {
  enum { PARTS = 4 }; /* the half, or zero, and the names that they are written with */
  tr_ctx *c = (tr_ctx *)reader;
  tr_term half = tc_half(c->terms, item);
  if (half && is_read(c, half)) return half;
  while (half && c->capread - c->nread < PARTS) {
    term_record *read = tc_memory_beside(&c->left, c->read, c->nread, &c->capread, sizeof *read);
    if (read) c->read = read;
    else half = TR_NONE;
  }
  if (half) half = reading_of(c, half, false);
  return half ? half : no_term(c);
}

tr_term tr_term_of(tr_ctx *c, tr_term term) { return reading_of(c, term, false); }
tr_term tr_operand_of(tr_ctx *c, tr_term term) { return reading_of(c, term, true); }

/* A term as the table's other readers write it, which reads back as the same term. A tuple whose
 * first field is a symbol is named here, and there has that field in parentheses: "((a) b)". An
 * operand has the tuple of a alone as "(a)" (term_shape). The name stays where parentheses would say
 * something else: around a literal, and before the further fields of an operand. */
static tr_term without_tuple_names(tr_ctx *c, tr_term root, bool operand) {
#define NAMED(t) ((REC(c, t)->bflags & BF_NAMED_TUPLE) != 0)
  if (!NAMED(root)) return root;
  TcTermMemo done = {0};
  stack open = borrow(c, 0), items = borrow(c, 1);
  push(&open, root);
  while (open.n) {
    tr_term t = open.v[open.n - 1];
    const uint32_t nargs = ND(c, t)->nargs;
    size_t parts = open.n;
    for (uint32_t i = 0; i < nargs; i++)
      if (NAMED(ARG(c, t, i)) && !tc_memo_get(&done, ARG(c, t, i))) push(&open, ARG(c, t, i));
    if (open.n > parts) continue;
    open.n--;
    items.n = 0;
    bool head = c->terms->node[t].length > nargs;
    bool unnamed = head && ND(c, t)->kind == TR_APP && c->syms[ND(c, t)->val].tuple &&
                   (operand ? nargs == 1 : !tc_literal_class(c->terms, ARG(c, t, 0)));
    if (head && !unnamed) push(&items, c->terms->item[c->terms->node[t].start]);
    for (uint32_t i = 0; i < nargs; i++)
      push(&items, NAMED(ARG(c, t, i)) ? tc_memo_get(&done, ARG(c, t, i)) : ARG(c, t, i));
    if (unnamed && !operand) items.v[0] = made_term(c, tc_expression(c->terms, items.v, 1));
    root = made_term(c, tc_expression(c->terms, items.v, (uint32_t)items.n));
    if (root && !tc_memo_put(&done, t, root)) root = no_term(c);
    if (!root) break;
  }
#undef NAMED
  free(done.slots);
  give_back(c, 1, items);
  give_back(c, 0, open);
  return root;
}

tr_term tr_term_written(tr_ctx *c, tr_term t) {
  return has_read(c, t) && !(ND(c, t)->flags & TR_FLAG_HAS_VAR) ? without_tuple_names(c, t, false) : TR_NONE;
}

tr_term tr_value_written(tr_ctx *c, tr_term t) {
  uint32_t names;
  return tr_term_closed_scope(c, t, &names) ? without_tuple_names(c, t, false) : TR_NONE;
}

tr_term tr_operand_written(tr_ctx *c, tr_term t) {
  uint32_t names;
  return tr_term_closed_scope(c, t, &names) ? without_tuple_names(c, t, true) : TR_NONE;
}

tr_term tr_pattern_written(tr_ctx *c, tr_term t) {
  return has_read(c, t) ? without_tuple_names(c, t, false) : TR_NONE;
}

const char *tr_symbol_name(const tr_ctx *c, uint32_t s) { return c->syms[s].name; }

tr_term tr_app(tr_ctx *c, uint32_t sym, const tr_term *args) {
  return intern(c, TR_APP, sym, c->syms[sym].arity, args);
}
tr_term tr_const(tr_ctx *c, const char *name) { return tr_app(c, tr_symbol(c, name, 0), NULL); }
tr_term tr_code(tr_ctx *c, int64_t v) { return intern(c, TR_CODE, (uint64_t)v, 0, NULL); }
tr_term tr_string(tr_ctx *c, const char *bytes, size_t len) {
  return intern(c, TR_STRING, made_term(c, tc_string(c->terms, bytes ? bytes : "", len)), 0, NULL);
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
  int64_t v = 0;
  TcKind kind = text ? tc_number_kind(text, len, &v) : TC_SYMBOL;
  if (kind == TC_INTEGER) return tr_code(c, v);
  if (kind != TC_BIG_INTEGER) return TR_NONE;
  c->has_big = true;
  return intern(c, TR_BIGNAT, made_term(c, tc_number(c->terms, text, len)), 0, NULL);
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
 * of the C stack. SHIFT moves each index at or above the cutoff p by delta;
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
      if (c->bv_left == 0 || c->bv_out || c->recorded > c->bv_recorded_cap) {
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
      tr_term child = PART(c, f->t, f->next);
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
      parent->changed |= built != PART(c, parent->t, parent->next);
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

tr_term tr_subst_bvar_within(tr_ctx *c, tr_term t, uint32_t idx, tr_term replacement, uint64_t *steps) {
  c->bv_bounded = true;
  c->bv_left = *steps;
  c->bv_recorded_cap = UINT64_MAX;
  c->bv_out = false;
  tr_term out = tr_subst_bvar(c, t, idx, replacement);
  if (c->bv_out) out = TR_NONE;
  *steps = c->bv_left;
  c->bv_bounded = c->bv_out = false;
  return out;
}

tr_term tr_beta_reduce(tr_ctx *c, tr_term fn, const tr_term *args, uint32_t nargs) {
  tr_term cur = fn;
  uint32_t pos = 0;
  while (pos < nargs && ND(c, cur)->kind == TR_LAM) {
    cur = tr_subst_bvar(c, PART(c, cur, 0), 0, args[pos]);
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
      for (uint32_t i = 0; i < prev; i++) buf[i] = PART(c, cur, i);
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

tr_kind tr_term_kind(const tr_ctx *c, tr_term t) { return (tr_kind)ND(c, t)->kind; }

bool tr_term_is_rigid(const tr_ctx *c, tr_term t) {
  /* Interning collects these flags over the entire DAG. */
  return t != TR_NONE &&
         !(ND(c, t)->flags & (TR_FLAG_OPEN | TR_FLAG_HAS_FRESH | TR_FLAG_HAS_APPLY));
}
uint32_t tr_term_loose(const tr_ctx *c, tr_term t) {
  if (!has_read(c, t)) return 0;
  return REC(c, t)->binders;
}

uint32_t tr_term_names(const tr_ctx *c, tr_term t) { return has_read(c, t) ? ND(c, t)->maxname : 0; }
bool tr_term_has_var(const tr_ctx *c, tr_term t) { return has_read(c, t) && (ND(c, t)->flags & TR_FLAG_HAS_VAR); }
bool tr_term_has_text(const tr_ctx *c, tr_term t) { return has_read(c, t) && (BFL(c, t) & BF_TEXT); }

bool tr_term_closed_scope(const tr_ctx *c, tr_term t, uint32_t *names) {
  if (!has_read(c, t)) return false;
  const tr_node *n = ND(c, t);
  if ((n->flags & (TR_FLAG_OPEN | TR_FLAG_HAS_FRESH)) || n->loose_bvar || (BFL(c, t) & BF_TEXT))
    return false;
  *names = n->maxname;
  return true;
}

bool tr_term_visit_names(const tr_ctx *c, tr_term term, uint32_t first,
                         bool (*visit)(uint32_t name, void *data), void *data) {
  if (!has_read(c, term)) return false;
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
uint32_t tr_term_symbol(const tr_ctx *c, tr_term t) { return (uint32_t)ND(c, t)->val; }
uint32_t tr_term_arity(const tr_ctx *c, tr_term t) { return ND(c, t)->nargs; }
tr_term tr_term_arg(const tr_ctx *c, tr_term t, uint32_t i) { return ARG(c, t, i); }
int64_t tr_term_code(const tr_ctx *c, tr_term t) { return (int64_t)ND(c, t)->val; }
const char *tr_term_string(const tr_ctx *c, tr_term t, size_t *len) {
  size_t n;
  const char *bytes = tc_bytes(c->terms, t, &n);
  if (len) *len = n;
  return n ? bytes : "";
}
const char *tr_term_bignum(const tr_ctx *c, tr_term t, size_t *len) {
  size_t n;
  const char *bytes = tc_bytes(c->terms, t, &n);
  if (len) *len = n;
  return n ? bytes : "";
}
uint64_t tr_bvar_index(const tr_ctx *c, tr_term t) { return ND(c, t)->val; }
uint32_t tr_term_index(const tr_ctx *c, tr_term t) { return (uint32_t)ND(c, t)->val; }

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
  /* an engine marker; an unknown's token */
  if (name[0] == '@' || name[0] == '$') return false;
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
    if (c->pairs) memset(c->pairs, 0, c->cappairs * sizeof *c->pairs);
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

typedef struct tr_index tr_index;
static tr_index *index_new(void);
static void index_free(tr_index *x);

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
  uint32_t ordered_names; /* the levels of the names below this number grow with the name */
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
  tr_index *index;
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
  bool endless;            /* writing met a redex that is its own result, and left it */
  uint64_t resolve_steps;  /* applications a resolve performed (bounded) */
  uint64_t resolve_recorded0; /* terms made before the resolve */
  /* Binder forms (BF_*) committed so far: of the bindings and disequations, and of the atoms.
   * seen_loose: one of them has a loose index. seen_bind_lam: a binding or disequation has a
   * binder. A firing consults them to choose its routines. */
  uint16_t seen_bind_bf;
  uint16_t seen_atom_bf;
  bool seen_loose;
  bool seen_bind_lam;
  bool firing_binders; /* the firing in progress is decided by the binder-aware host routines */
  bool may_guess;      /* only whether some solution exists is asked: a guessed one counts */
  bool declined_guess; /* the solver met an equation outside what it solves (ho_outside_c) */
  bool eta_choice;     /* an equation took a value that has one with fewer binders beside it */
  bool chosen;         /* the firing's own equations took such a value */
  bool copied;         /* text was copied from a value with an unknown in it */
  /* The firing in progress: its terms have a text marker (the solver binds text as it stands,
   * which is the value only where the value has no unknown with a loose index of its own, so
   * where the solver's answer would stand alone its "none found" refutes nothing); the binder
   * forms of the terms it decides with; and the pairs its guards rest on being one term (or a
   * pattern with wildcards matching an atom), which the check verifies. */
  bool text_in_play;
  uint16_t firing_bf;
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

/* The images read the arguments of a term where they lie, and there a number has none for its half. */
static tr_backend backend_for(const tr_ctx *c, tr_backend wanted) {
  return c->terms->digits ? TR_BACKEND_C : wanted;
}

static tr_backend default_env_backend(void) {
  static _Atomic int cached = -1;
  int v = atomic_load_explicit(&cached, memory_order_relaxed);
  if (v < 0) {
    const char *env = getenv("TCALC_REF_BACKEND");
    tr_backend b = TR_BACKEND_C;
    if (env) {
      if (strcmp(env, "x86") == 0) b = TR_BACKEND_X86;
      else if (strcmp(env, "checked") == 0) b = TR_BACKEND_CHECKED;
      else if (strcmp(env, "vericore") == 0) b = TR_BACKEND_VERICORE;
    }
    v = (int)b;
    atomic_store_explicit(&cached, v, memory_order_relaxed);
  }
  return (tr_backend)v;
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
  s->backend = backend_for(c, default_env_backend());
  s->enforce_born = true;
  s->grade = 1.0;
  GROW(s->bk, s->nbk, s->capbk);
  s->bk[s->nbk++] = (tr_bucket){TR_NIL, TR_NIL, 0, 0};
  s->index = index_new();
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
    t->index = index_new();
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
    index_free(s->index);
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
  backend = backend_for(s->ctx, backend);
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
  uint32_t *stamp = xcalloc(c->nread, sizeof *stamp); /* by the terms' places */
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
      if (!(n->flags & TR_FLAG_OPEN) || stamp[c->place[t]] == v + 1) continue;
      stamp[c->place[t]] = v + 1;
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
    /* a cyclic state has no reading with finite trees */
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
/* Whether any variable or name of the state has a level above 0: has_any_levels says exactly that.
 * It becomes true where a level above 0 is written, and is read anew where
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
  if (name < s->ordered_names) s->ordered_names = name;
  s->has_any_levels = level > 0 || state_has_levels(s);
}
uint32_t *tr_state_open_name_levels(tr_state *s, uint32_t first, uint32_t count) {
  if (!count) return NULL;
  ensure_names(s, (uint64_t)first + count);
  s->has_any_levels = true;
  ++s->settings;
  if (first < s->ordered_names) s->ordered_names = first;
  return s->name_level + first;
}
void tr_state_order_names(tr_state *s, uint32_t ordered) { s->ordered_names = ordered; }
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
      fprintf(stderr, "tcalc_solver CHECKED MISMATCH in find_slot(%llu): C=%u x86=%u\n",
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
    fputs("tcalc_solver: too many variables\n", stderr);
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
  if (s->ctx->no_memory) {
    s->budget_hit = true;
    return false;
  }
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
  vm->nnodes = nodes_end(c);
  vm->nodes = c->nodes;
  vm->argv = c->terms->item;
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
    forget_seen(c);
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

/* The terms read, by the hash the image that makes terms gives them, in a table of at least `size`
 * slots. The image asks for more room once half of them are filled. */
static void index_terms(tr_ctx *c, size_t size) {
  if (c->nslots < size) {
    size_t cap = c->nslots ? c->nslots : 4096;
    while (cap < size) cap *= 2;
    free(c->slots);
    c->slots = xcalloc(cap, sizeof *c->slots);
    c->nslots = cap;
    c->nindexed = 1;
  }
  for (; c->nindexed < c->nread; c->nindexed++) {
    tr_term t = c->read[c->nindexed].term;
    tr_node *n = &c->read[c->nindexed].node;
    uint64_t h = mix(mix(n->kind, n->val), n->nargs);
    for (uint32_t k = 0; k < n->nargs; k++) h = mix(h, ARG(c, t, k));
    n->hash = c->nodes[t].hash = h;
    size_t i = (size_t)h & (c->nslots - 1);
    while (c->slots[i]) i = (i + 1) & (c->nslots - 1);
    c->slots[i] = t;
  }
}

/* A slot's value and the one its trail entry keeps change places: the entry undone, or done again. */
static void trade_value(tr_state *s, tr_trail_entry *e) {
  tr_term *slot = e->slot & TR_LOCAL_BIT ? &s->env[e->slot & ~TR_LOCAL_BIT] : &s->bind[e->slot];
  tr_term value = *slot;
  *slot = e->old_val;
  e->old_val = value;
}

/* The image that makes terms numbers them on from the table's last term and writes them behind the
 * table's items. Here they are made in the table, each after its arguments, and the values the image
 * gave to unknowns, those on the trail from `mark` on, are renamed to the terms made. */
static void take_made_terms(tr_state *s, const tr_x86_ho_vm *ho, size_t mark) {
  tr_ctx *c = s->ctx;
  const tr_term first = (tr_term)c->terms->nodes;
  const uint32_t first_item = (uint32_t)c->terms->items;
  size_t made = (size_t)ho->nnodes - first;
  if (!made) return;
  /* the table's slots as they were: the last one filled is emptied first */
  for (size_t k = made; k-- > 0;) {
    size_t i = (size_t)c->nodes[first + k].hash & (c->nslots - 1);
    while (c->slots[i] != first + k) i = (i + 1) & (c->nslots - 1);
    c->slots[i] = TR_NONE;
  }
  tr_node *nodes = DUP(c->nodes + first, made);
  tr_term *items = DUP(c->terms->item + first_item, (size_t)ho->nargv - first_item);
  tr_term *term = xrealloc(NULL, made * sizeof *term);
  memset(c->nodes + first, 0, made * sizeof *c->nodes);
  for (size_t k = 0; k < made; k++) {
    const tr_node *n = &nodes[k];
    tr_term *args = n->nargs ? items + (n->args - first_item) : NULL;
    for (uint32_t i = 0; i < n->nargs; i++)
      if (args[i] >= first) args[i] = term[args[i] - first];
    term[k] = intern(c, (tr_kind)n->kind, n->val, n->nargs, args);
  }
  /* undone, each value stands once on the trail; there it is renamed, and put back */
  for (size_t i = s->ntrail; i-- > mark;) trade_value(s, &s->trail[i]);
  for (size_t i = mark; i < s->ntrail; i++) {
    tr_trail_entry *e = &s->trail[i];
    if (e->old_val >= first) e->old_val = term[e->old_val - first];
    trade_value(s, e);
  }
  free(term);
  free(items);
  free(nodes);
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
    for (size_t i = 1; i < c->nread; i++) {
      tr_node *n = &c->read[i].node;
      if ((n->flags & (TR_FLAG_HAS_APPLY | TR_FLAG_NONNEUTRAL_APPLY)) != TR_FLAG_HAS_APPLY)
        continue;
      if (visit_applications) n->flags |= TR_FLAG_PRUNE_APPLY;
      else n->flags &= ~TR_FLAG_PRUNE_APPLY;
      if (c->nodes) c->nodes[c->read[i].term].flags = n->flags;
    }
  }
  ensure_ho_symbols(c, s->pair_eta_enabled);
  ensure_ho_scratch(c, 1024);
  reserve_nodes(c, c->terms->nodes + 1);
  index_terms(c, 2 * c->terms->nodes + 4);
  vm_fill(s, &ho->vm);
  ho->mut_nodes = c->nodes;
  ho->mut_argv = c->terms->item;
  ho->slots = c->slots;
  ho->nnodes = c->terms->nodes;
  ho->capnodes = c->capnodes;
  ho->nargv = c->terms->items;
  ho->capargv = c->terms->item_cap;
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
  size_t mark = s->ntrail;
  vm_sync(s, &ho->vm);
  s->ho_top = ho->ho_top;
  take_made_terms(s, ho, mark);
}

static bool ho_handle_grow(tr_state *s, int64_t code) {
  if (vm_handle_grow(s, code)) return true;
  tr_ctx *c = s->ctx;
  if (code == TC_X86_NEED_NODES) {
    reserve_nodes(c, c->capnodes + 1);
    return true;
  }
  if (code == TC_X86_NEED_ARGV) {
    TcTerms *terms = c->terms;
    terms->item_cap = terms->item_cap ? 2 * terms->item_cap : 1024;
    terms->item = xrealloc(terms->item, terms->item_cap * sizeof *terms->item);
    return true;
  }
  if (code == TC_X86_NEED_SLOTS) {
    index_terms(c, 2 * c->nslots);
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

/* Whether t uses the variable `index` below a binder of its own. */
static bool used_below(const tr_ctx *c, tr_term t, uint32_t index) {
  const uint32_t own = index;
  stack waiting = {0};   /* a part, and what the variable is called there */
  dag_memo seen = {NULL, 0, 0};
  bool used = false;
  push(&waiting, t);
  push(&waiting, index);
  while (!used && waiting.n) {
    index = waiting.v[--waiting.n];
    t = waiting.v[--waiting.n];
    const tr_node *n = ND(c, t);
    const uint64_t key = ((uint64_t)t << 32) | index;
    tr_term done;
    if (n->loose_bvar < 65535u && n->loose_bvar <= index) continue;
    if (n->kind == TR_BVAR) used = index > own && n->val == index;
    if (n->kind == TR_BVAR || dag_memo_get(&seen, key, &done)) continue;
    dag_memo_put(&seen, key, t);
    for (uint32_t i = 0; i < n->nargs; i++) {
      push(&waiting, ARG(c, t, i));
      push(&waiting, n->kind == TR_LAM ? index + 1 : index);
    }
  }
  free(waiting.v);
  free(seen.tab);
  return used;
}

/* Whether performing f a1 ... an moves text to another binder: text in f, or in an argument that f
 * uses below a binder. Text whose unknown has no value must stay, since the value may mention the
 * binders above it. An argument that comes to the head takes the arguments left over. */
static bool moves_text(const tr_ctx *c, const tr_term *part, uint32_t count) {
  for (tr_term function = part[0]; ND(c, function)->kind == TR_LAM;) {
    if (BFL(c, function) & BF_TEXT) return true;
    tr_term body = function;
    uint32_t bound = 0;
    for (; bound + 1 < count && ND(c, body)->kind == TR_LAM; bound++) body = ARG(c, body, 0);
    for (uint32_t i = 1; i <= bound; i++)
      if ((BFL(c, part[i]) & BF_TEXT) && used_below(c, body, bound - i)) return true;
    const tr_node *head = ND(c, body);
    if (bound + 1 == count || head->kind != TR_BVAR || head->val >= bound) return false;
    function = part[bound - head->val];
    part += bound;
    count -= bound;
  }
  return false;
}

/* A value written below bd binders: each of its indices still points at the binder it pointed at. */
static tr_term lift_c(tr_ctx *c, tr_term v, uint32_t bd) {
  if (bd == 0 || ND(c, v)->loose_bvar == 0) return v;
  return tr_shift_bvar(c, v, (int32_t)bd, 0);
}

static tr_term write_resolve(tr_state *s, tr_term t, bool env);

/* A value written out, copied as text. */
static tr_term copied_text(const tr_state *s, tr_term v) {
  if (ND(s->ctx, v)->flags & TR_FLAG_OPEN) ((tr_state *)s)->copied = true;
  return v;
}

/* The term with each text marker whose unknown has a value replaced by that value, written out,
 * as text is copied where it is written; a shared term once (done). While the unknown of a text
 * marker has no value it is the term itself, and *ok becomes false. */
static tr_term resolve_text_rec(const tr_state *s, tr_term t, bool *ok, uint32_t rd, dag_memo *done) {
  tr_ctx *c = s->ctx;
  tr_term out = TR_NONE;
  if (!(BFL(c, t) & BF_TEXT)) return t;
  if (dag_memo_get(done, t, &out)) return out;
  if (nest_past(rd)) {
    *ok = false;
    return t;
  }
  const tr_node *n = ND(c, t);
  if (n->kind == TR_APP && n->nargs == 1 && is_text_symbol(c, (uint32_t)n->val)) {
    /* write_resolve reads the bindings and changes nothing in the state */
    tr_term v = write_resolve((tr_state *)s, ARG(c, t, 0), true);
    /* a value that is an unknown, or still has text in it, cannot be copied yet */
    if (node_is_unknown(ND(c, v)) || (BFL(c, v) & BF_TEXT)) {
      *ok = false;
      return t;
    }
    return copied_text(s, v);
  }
  if (n->kind == TR_LAM) {
    tr_term b = ARG(c, t, 0), b2 = resolve_text_rec(s, b, ok, rd + 1, done);
    out = b2 == b ? t : tr_lam(c, b2);
  } else {
    uint32_t sym = (uint32_t)n->val, k = n->nargs;
    tr_term small[8];
    tr_term *buf = k <= 8 ? small : xrealloc(NULL, (size_t)k * sizeof *buf);
    bool changed = false;
    for (uint32_t i = k; *ok && i-- > 0;) {
      tr_term a = ARG(c, t, i);
      buf[i] = resolve_text_rec(s, a, ok, rd + 1, done);
      changed |= buf[i] != a;
    }
    out = *ok && changed ? tr_app(c, sym, buf) : t;
    if (buf != small) free(buf);
  }
  if (*ok) dag_memo_put(done, t, out);
  return out;
}

static tr_term resolve_text_c(const tr_state *s, tr_term t, bool *ok, uint32_t rd) {
  dag_memo done = {NULL, 0, 0};
  tr_term out = resolve_text_rec(s, t, ok, rd, &done);
  free(done.tab);
  return out;
}

/* The head of a term written below bd binders. An unknown's value is lifted by bd; behind a text
 * marker it is copied as it stands, written out. A parameterless "(@apply x)" is x. An
 * application (@apply (lam b) a ...) is performed after the text in its arguments is copied; if
 * some of that text has no value yet, or the application is its own result, it is left as it is
 * (the solver then takes it for a place it does not solve, or for exhausted steps). */
/* The steps of redexes a deref may perform, as the specification's defaultEvalFuel: a redex whose
 * steps do not end exhausts the budget. */
#define TR_DEREF_STEPS 10000000u
/* The new terms one deref, writing or resolve may make: past this the steps are exhausted
 * (c(2^256) id a grows without end within the step bound). */
#define TR_GROWTH_NODES (1u << 23)
/* The walks of substitution and shifting one resolve may make: one contraction can walk a large
 * term once for each binder depth it lifts its argument to. */
#define TR_RESOLVE_WALKS (1ull << 23)
/* The terms a rational-tree resolve may visit (it walks the term as a tree, unfolding each
 * binding once on a path): TCalcSpec.ResolveBound.resolveWork. */
#define TR_RATIONAL_WORK (1u << 22)

static tr_term deref_rec(const tr_state *s, tr_term t, uint32_t bd, uint32_t depth) {
  tr_ctx *c = s->ctx;
  const uint64_t recorded0 = c->recorded;
  /* a head nested past the bound is not looked through: what is returned is no value */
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
       * stands, and what the solver finds from it refutes nothing */
      if (bd != 0 && c->binder_nodes && (BFL(c, b) & BF_TEXT)) {
        bool found = true;
        b = resolve_text_c(s, b, &found, depth + 1);
        if (!found) ((tr_state *)s)->declined_guess = true;
      }
      t = lift_c(c, b, bd);
      continue;
    }
    if (c->binder_nodes && n->kind == TR_APP && n->nargs == 1 &&
        (n->val == c->quote_sym || n->val == c->drop_sym)) {
      /* A solution can expose an inverse right below this node. Keep
       * binder depth unchanged. Rebuilding the boundary cancels once. */
      uint32_t op = (uint32_t)n->val;
      tr_term child = ARG(c, t, 0);
      if (!(ND(c, child)->flags & (TR_FLAG_OPEN | TR_FLAG_HAS_APPLY))) return t;
      tr_term value = deref_rec(s, child, bd, depth + 1);
      if (value == child || s->budget_hit) return t;
      return tr_app(c, op, &value);
    }
    if (c->binder_nodes && n->kind == TR_APP && n->nargs == 1 && is_text_symbol(c, (uint32_t)n->val)) {
      uint32_t sym = (uint32_t)n->val;
      tr_term a0 = ARG(c, t, 0);
      tr_term v = deref_rec(s, a0, 0, depth + 1);
      if (bd == 0) return v;
      /* write_resolve reads the bindings and changes nothing in the state */
      if (!node_is_unknown(ND(c, v))) return copied_text(s, write_resolve((tr_state *)s, a0, true));
      return v == a0 ? t : tr_app(c, sym, &v);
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
        tr_term *part = na < 8 ? small : xrealloc(NULL, (size_t)(na + 1) * sizeof *part);
        part[0] = fn;
        for (uint32_t i = 1; i <= na; i++) part[i] = ARG(c, t, i);
        if (nf->kind == TR_LAM && moves_text(c, part, na + 1)) {
          /* text is copied where it is written, before it moves to another binder */
          for (uint32_t i = 0; i <= na; i++) {
            bool found = true;
            part[i] = resolve_text_c(s, part[i], &found, depth + 1);
          }
          if (moves_text(c, part, na + 1)) {
            for (uint32_t i = 1; i <= na; i++) part[i] = ARG(c, t, i);
            tr_term out = part[0] == a0 ? t : tr_app(c, sym, part);
            if (part != small) free(part);
            return out;
          }
        }
        tr_term t2 = tr_beta_reduce(c, part[0], part + 1, na);
        if (part != small) free(part);
        /* a redex that steps to itself never ends: its steps are exhausted, it is no value */
        if (t2 == t) {
          ((tr_state *)s)->budget_hit = true;
          return t;
        }
        /* each step counts against the budget, and the steps are bounded, as
         * are the terms they make */
        if (!fuel_tick((tr_state *)s) || ++steps > TR_DEREF_STEPS || c->recorded - recorded0 > TR_GROWTH_NODES) {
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
  if (c->seengen >= UINT32_MAX - 2u) forget_seen(c);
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
    if (!(nr->flags & TR_FLAG_OPEN) || REC(c, root)->seen == black) continue;
    if (nr->kind != TR_APP && nr->kind != TR_LAM) continue;
    push(&p, root);
    while (ok && p.n) {
      if (!fuel_tick(s)) {
        ok = false;
        break;
      }
      uint32_t raw = p.v[--p.n];
      if (raw & TR_LOCAL_BIT) {
        REC(c, raw & ~TR_LOCAL_BIT)->seen = black;
        continue;
      }
      tr_term u = deref(s, raw);
      const tr_node *nu = ND(c, u);
      if (!(nu->flags & TR_FLAG_OPEN)) continue;
      if (REC(c, u)->seen == black) continue;
      if (REC(c, u)->seen == gray) {
        ok = false;
        break;
      }
      if (nu->kind != TR_APP && nu->kind != TR_LAM) {
        REC(c, u)->seen = black;
        continue;
      }
      REC(c, u)->seen = gray;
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
  if (!(n->flags & TR_FLAG_OPEN)) return 0;
  if (n->kind == TR_LAM) return ho_occurs_pair_mode_c(s, var_term, ARG(c, t, 0), depth + 1);
  if (n->kind != TR_APP) return 0;
  if (n->nargs == 1 && ((uint32_t)n->val == c->fst_sym || (uint32_t)n->val == c->snd_sym)) {
    tr_term arg = deref(s, ARG(c, t, 0));
    if (arg == var_term) return 1;
    return ho_occurs_pair_mode_c(s, var_term, arg, depth + 1);
  }
  int best = 0;
  for (uint32_t i = 0, k = n->nargs; i < k; i++) {
    int r = ho_occurs_pair_mode_c(s, var_term, ARG(c, t, i), depth + 1);
    if (r < 0 || r == 2) return r;
    if (r > best) best = r;
  }
  return best;
}

/* An application (@apply F a ...) that deref_rec left as it is although F, its bindings looked
 * through, is a binder: its own result, too deep, or out of steps, when no argument has text. Such
 * a term has no written form: the steps are exhausted. F may be an unknown bound to the binder. */
static bool redex_without_form_c(tr_state *s, tr_term x) {
  tr_ctx *c = s->ctx;
  const tr_node *n = ND(c, x);
  if (n->kind != TR_APP || n->nargs < 2 || !is_apply_symbol(c, (uint32_t)n->val)) return false;
  uint32_t count = n->nargs;
  tr_term function = deref(s, ARG(c, x, 0));
  if (ND(c, function)->kind != TR_LAM) return false;
  tr_term *part = xrealloc(NULL, (size_t)count * sizeof *part);
  part[0] = function;
  for (uint32_t i = 1; i < count; i++) part[i] = ARG(c, x, i);
  bool waits = moves_text(c, part, count);
  free(part);
  return !waits;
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


/* Does the term hold, anywhere in it once its bindings are looked through, a part outside what the
 * solver solves? With the recursion bound reached the answer is yes. A shared term is looked through
 * once below each number of binders (seen). */
static bool ho_meets_outside_rec_c(tr_state *s, tr_term t, uint32_t depth, uint32_t rd, dag_memo *seen) {
  if (nest_past(rd)) return true;
  tr_ctx *c = s->ctx;
  tr_term x = deref_at(s, t, depth), known = TR_NONE;
  uint32_t kind = ND(c, x)->kind, count = ND(c, x)->nargs;
  if ((kind != TR_APP && kind != TR_LAM) || (ND(c, x)->flags & TR_FLAG_NUMBER)) return false;
  uint64_t key = ((uint64_t)x << 32) | depth;
  if (dag_memo_get(seen, key, &known)) return false;
  dag_memo_put(seen, key, x);
  if (ho_outside_c(s, x)) {
    uint32_t ys[TC_X86_HO_MAX_ARITY], ar = 0;
    bool m = false;
    if (ho_as_miller_flex_c(s, depth, x, ys, &ar, &m) == TR_NONE) return true;
  }
  for (uint32_t i = 0; i < count; i++)
    if (ho_meets_outside_rec_c(s, ARG(c, x, i), depth + (kind == TR_LAM), rd + 1, seen)) return true;
  return false;
}

static bool ho_meets_outside_c(tr_state *s, tr_term t, uint32_t depth, uint32_t rd) {
  dag_memo seen = {NULL, 0, 0};
  bool found = ho_meets_outside_rec_c(s, t, depth, rd, &seen);
  free(seen.tab);
  return found;
}

/* A redex left as it is until the text in its arguments has a value. */
static bool waits_for_text_c(tr_state *s, tr_term x) {
  tr_ctx *c = s->ctx;
  const tr_node *n = ND(c, x);
  return n->kind == TR_APP && n->nargs >= 2 && is_apply_symbol(c, (uint32_t)n->val) &&
         ND(c, deref(s, ARG(c, x, 0)))->kind == TR_LAM;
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
  if (waits_for_text_c(s, x) || waits_for_text_c(s, y)) return TC_X86_UNDETERMINED;
  const tr_node *nx = ND(c, x), *ny = ND(c, y);
  if (two_numbers(nx, ny)) return TC_X86_FALSE;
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
    bool open = false;
    for (uint32_t i = 0; i < k; i++) {
      int r = ho_same_rec_c(s, ARG(c, x, i), ARG(c, y, i), bd, depth + 1);
      if (r == TC_X86_UNDETERMINED) open = true;
      else if (r != TC_X86_TRUE) return r;
    }
    return open ? TC_X86_UNDETERMINED : TC_X86_TRUE;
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
  uint32_t seen; /* the unknown sees each name below this number, so it is applied to none of them */
} ho_pctx;

/* The number of the first names that an unknown of this level sees, as far as their levels are in order. */
static uint32_t ho_seen_names(const tr_state *s, uint32_t level) {
  uint32_t low = 0, high = s->ordered_names;
  if (high && s->name_level[high - 1] <= level) low = high;
  while (low < high) {
    uint32_t mid = low + (high - low) / 2;
    if (s->name_level[mid] <= level) low = mid + 1;
    else high = mid;
  }
  return low;
}

/* The names of a term the pruning would meet: the least of those the unknown is applied to (spine,
 * UINT32_MAX without one), or one of a higher level than the unknown's (escape). */
typedef struct {
  const tr_state *s;
  const ho_pctx *pc;
  uint32_t spine;
  bool escape;
} prune_names;

/* The place of a name among those the unknown is applied to; the arity where it is none of them. */
static uint32_t ho_spine_place(const ho_pctx *pc, uint64_t name) {
  uint32_t pos = 0;
  while (pos < pc->arity && !(name < HO_SPINE_NAME && pc->ys[pos] == (HO_SPINE_NAME | (uint32_t)name))) pos++;
  return pos;
}

static bool prune_name_visit(uint32_t name, void *data) {
  prune_names *pn = data;
  if (ho_spine_place(pn->pc, name) < pn->pc->arity) {
    if (name < pn->spine) pn->spine = name;
    return true;
  }
  pn->escape = ho_name_level_c(pn->s, name) > pn->pc->fn_level;
  return !pn->escape;
}

/* The results for the terms met since an unknown was bound last (trail). */
typedef struct {
  dag_memo done;
  size_t trail;
} prune_memo;

/* A term with nothing in it for a solution to change, whose names the unknown sees or is applied
 * to, below extra binders: each name it is applied to becomes the binder of its position (closing).
 * No other part changes, so one with no name from `least` on, the least of those names in the whole
 * term, stays as it is. The names of the whole term have been looked at, those of its parts are not
 * looked at again. */
static int64_t ho_close_names_c(tr_state *s, const ho_pctx *pc, uint32_t extra, tr_term t, uint32_t least,
                                uint32_t rdepth, dag_memo *done) {
  tr_ctx *c = s->ctx;
  const tr_node *n = ND(c, t);
  if (n->maxname <= least) return (int64_t)t;
  if (n->kind == TR_NAME) {
    uint32_t pos = ho_spine_place(pc, n->val);
    return pos < pc->arity ? (int64_t)intern(c, TR_BVAR, (uint64_t)extra + (pc->arity - 1 - pos), 0, NULL) : (int64_t)t;
  }
  if (nest_past(rdepth)) return TC_X86_NEEDS_HOST;
  uint64_t key = ((uint64_t)t << 32) | extra;
  tr_term out = TR_NONE;
  if (dag_memo_get(done, key, &out)) return (int64_t)out;
  bool lam = n->kind == TR_LAM;
  uint32_t nargs = n->nargs, sym = (uint32_t)n->val;
  tr_term small[8];
  tr_term *buf = nargs <= 8 ? small : xrealloc(NULL, (size_t)nargs * sizeof *buf);
  int64_t r = 1;
  for (uint32_t i = 0; r > 0 && i < nargs; i++) {
    r = ho_close_names_c(s, pc, extra + lam, ARG(c, t, i), least, rdepth + 1, done);
    if (r > 0) buf[i] = (tr_term)r;
  }
  if (r > 0) {
    out = lam ? tr_lam(c, buf[0]) : tr_app(c, sym, buf);
    dag_memo_put(done, key, out);
    r = (int64_t)out;
  }
  if (buf != small) free(buf);
  return r;
}

static int64_t ho_prune_rename_rec_c(tr_state *s, const ho_pctx *pc, uint32_t extra,
                                     tr_term term, uint32_t rdepth, bool prune, prune_memo *memo) {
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
  size_t trail = s->ntrail;
  uint64_t key = ((uint64_t)t << 32) | extra;
  tr_term known = TR_NONE;
  if (memo->trail != trail) {
    free(memo->done.tab);
    *memo = (prune_memo){.trail = trail};
  }
  if (n->nargs && dag_memo_get(&memo->done, key, &known)) return (int64_t)known;
  if (n->kind == TR_NAME) {
    uint32_t pos = ho_spine_place(pc, n->val);
    if (pos < pc->arity) return (int64_t)intern(c, TR_BVAR, (uint64_t)extra + (pc->arity - 1 - pos), 0, NULL);
    return ho_name_level_c(s, (uint32_t)n->val) > pc->fn_level ? 0 : (int64_t)t; /* eigenvariable escape */
  }
  /* A term with no unknown, no fresh slot, no application a solution may change and no index past
   * its own binders is its own pruning and renaming but for the names the unknown is applied to:
   * one visit of its names, however deep it is, checks their levels and finds those */
  if (!(n->flags & (TR_FLAG_OPEN | TR_FLAG_HAS_FRESH | active_apply)) && n->loose_bvar < 65535u &&
      n->loose_bvar <= extra) {
    if (n->maxname <= pc->seen) return (int64_t)t;
    prune_names pn = {s, pc, UINT32_MAX, false};
    tr_term_visit_names(c, t, pc->seen, prune_name_visit, &pn);
    if (pn.escape) return 0; /* eigenvariable escape */
    if (pn.spine == UINT32_MAX) {
      dag_memo_put(&memo->done, key, t);
      return (int64_t)t;
    }
    /* a theory may write the parts anew, and text is copied where it is written */
    if (!s->normalize && !(BFL(c, t) & BF_TEXT))
      return ho_close_names_c(s, pc, extra, t, pn.spine, rdepth, &memo->done);
  }
  if (nest_past(rdepth)) return TC_X86_NEEDS_HOST;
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
    if (s->ntrail == trail) dag_memo_put(&memo->done, key, res);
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
      if (g == pc->fn_var) { /* occurs */
        /* a value is no part of itself, but F x y may be larger than F y */
        if (b < pc->arity) s->declined_guess = true;
        return 0;
      }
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
            s->eta_choice |= nkept > 0 && kept_g[nkept - 1] == 0;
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
      bool text = moves_text(c, buf, nargs);
      out = text ? tr_app(c, sym, buf) : tr_beta_reduce(c, buf[0], buf + 1, nargs - 1);
    } else {
      out = tr_app(c, sym, buf);
    }
    if (buf != small) free(buf);
    if (s->ntrail == trail) dag_memo_put(&memo->done, key, out);
    return (int64_t)out;
  }
  return (int64_t)t;
}

static int64_t ho_prune_rename_c(tr_state *s, const ho_pctx *pc, uint32_t extra,
                                 tr_term term, uint32_t rdepth) {
  prune_memo memo = {.trail = s->ntrail};
  int64_t r = ho_prune_rename_rec_c(s, pc, extra, term, rdepth, true, &memo);
  free(memo.done.tab);
  return r;
}

typedef struct {
  tr_term left, right;
  uint32_t depth, nesting;
} ho_equation;

typedef struct {
  ho_equation *items;
  size_t count, capacity;
  bool waits;  /* an equation with several solutions waits, until no other one binds an unknown */
  bool chosen; /* one of several solutions was taken */
} ho_pending;

static int ho_schedule_c(tr_state *s, ho_pending *pending, ho_equation equation);

/* A body n x, under the binder of x, where n does not need x: x. n x and n
 * agree wherever they are applied. The last argument of an open body may
 * still become x. */
static bool drops_a_binder(const tr_ctx *c, tr_term body) {
  const tr_node *n = ND(c, body);
  if (n->kind != TR_APP || n->nargs < 2 || !is_apply_symbol(c, (uint32_t)n->val)) return false;
  tr_term last = ARG(c, body, n->nargs - 1);
  const tr_node *l = ND(c, last);
  if (!(l->kind == TR_BVAR && l->val == 0) && !(l->flags & TR_FLAG_OPEN)) return node_is_unknown(ND(c, ARG(c, body, 0)));
  return true;
}

static bool is_apply_app(const tr_ctx *c, tr_term t) {
  const tr_node *n = ND(c, t);
  return n->kind == TR_APP && n->nargs >= 1 && is_apply_symbol(c, (uint32_t)n->val);
}

/* Move a word of inverse constructors across an equation only to
 * expose a flexible head. For example @X = p iff X = *p. Moving the
 * prefix on a rigid side instead could hide the variable to solve.
 * The two sides stay in their original scope. */
static bool move_unary(tr_ctx *c, tr_term *side, tr_term *opposite) {
  TcBinderTag outer = unary_tag(c, *side);
  if (!outer) return true;
  tr_term base = *side;
  uint32_t count = 0;
  do {
    if (nest_past(++count)) return false;
    base = ARG(c, base, 0);
  } while (unary_tag(c, base) == outer);
  const tr_node *n = ND(c, base);
  if (!node_is_unknown(n) && !is_apply_app(c, base) &&
      !(n->kind == TR_APP && is_text_symbol(c, (uint32_t)n->val))) return true;
  uint32_t op = unary_operator(c, tc_inverse_tag(outer), TR_NONE);
  if (!op) return false;
  tr_term target = *opposite;
  for (uint32_t i = 0; i < count; ++i) {
    target = tr_app(c, op, &target);
    if (!target) return false;
  }
  *side = base;
  *opposite = target;
  return true;
}

static bool expose_unary(tr_ctx *c, tr_term *x, tr_term *y) {
  if (!c->quote_sym && !c->drop_sym) return true;
  if (!((BFL(c, *x) | BFL(c, *y)) & BF_INVERSE)) return true;
  if (unary_tag(c, *x) == unary_tag(c, *y) ||
      node_is_unknown(ND(c, *x)) || node_is_unknown(ND(c, *y))) return true;
  tr_term before = *x;
  if (!move_unary(c, x, y)) return false;
  return *x != before || move_unary(c, y, x);
}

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
  if (!expose_unary(c, &x, &y)) return TC_X86_NEEDS_HOST;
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
      s->eta_choice |= nk > 0 && p1[nk - 1] == 0;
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
      s->eta_choice |= ar1 > 0 && ar2 > 0;
      return TC_X86_TRUE;
    }
    if (can2) {
      bind_node(s, fn2, ho_build_proj_terms_c(c, fn1, ar2, p2, ar1));
      s->eta_choice |= ar1 > 0 && ar2 > 0;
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
    s->eta_choice |= nw > 0;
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
        /* the unknown occurs in the pair: no value, unless a part a solution may change drops it */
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
    uint32_t level = ho_var_level_c(s, fn1);
    ho_pctx pctx = {depth, m1 ? depth : 0u, ar1, fn1, level, ys, ho_seen_names(s, level)};
    int64_t body = ho_prune_rename_c(s, &pctx, 0, y, rdepth + 1);
    if (body == 0) {
      /* no value: the unknown occurs in y, or y keeps a bound variable the unknown is not applied
       * to. Where y holds a part outside what the solver solves, a solution may drop that part,
       * and nothing is refuted. */
      if (ho_meets_outside_c(s, y, depth, rdepth + 1)) s->declined_guess = true;
      /* x = y1 ... yn. x a1 ... am has solutions where it applies x to more arguments: every
       * binder is one of x = y. x y. */
      uint32_t under = depth;
      tr_term inner = y;
      while (ND(c, inner)->kind == TR_LAM) inner = deref_at(s, ARG(c, inner, 0), ++under);
      if (under > depth && is_apply_app(c, inner) && deref_at(s, ARG(c, inner, 0), under) == fn1 &&
          ND(c, inner)->nargs - 1 > ar1)
        s->declined_guess = true;
      return TC_X86_FALSE;
    }
    if (body < 0) return (int)body;
    if (m1 && ar1 > 0 && drops_a_binder(c, (tr_term)body)) s->eta_choice = true;
    bind_node(s, fn1, ho_wrap_lams_c(c, ar1, (tr_term)body));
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
  if (two_numbers(nx, ny)) return TC_X86_FALSE;
  if (nx->kind == TR_LAM && ny->kind == TR_LAM)
    return ho_unify_rec_c(s, pending, ARG(c, x, 0), ARG(c, y, 0), depth + 1, rdepth + 1);
  /* With the pair laws every term is the pair of its projections, a binder as well: a binder
   * against a pair is read by the pair laws below, not refused. */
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

/* A declined equation waits with its original scope, and so does one with
 * several solutions, of which another equation may determine one. Assignments
 * from such an attempt cannot be used by the rest of the conjunction. */
static int ho_schedule_c(tr_state *s, ho_pending *pending, ho_equation equation) {
  size_t mark = s->ntrail, waiting = pending->count;
  uint32_t top = s->ho_top;
  bool declined = s->declined_guess;
  s->declined_guess = s->eta_choice = false;
  int r = ho_unify_rec_c(s, pending, equation.left, equation.right, equation.depth, equation.nesting);
  bool waits = r == TC_X86_TRUE && s->eta_choice && pending->waits;
  pending->chosen |= s->eta_choice && !waits;
  s->eta_choice = false;
  if (!waits && (r != TC_X86_FALSE || !s->declined_guess)) {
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
    if (!items) { no_term(s->ctx); return TC_X86_NEEDS_HOST; }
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
      if (!pending->waits) {
        s->declined_guess = true;
        return TC_X86_FALSE;
      }
      pending->waits = false;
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

static bool one_arity_c(tr_state *s, const tr_term *pat, const tr_term *lab, size_t nuse,
                        const tr_term *tells, size_t ntells, bool apart);

static int ho_attempt_c(tr_state *s, const tr_term *pat, const tr_term *lab, size_t nuse,
                        const tr_term *tells, size_t ntells, bool waits) {
  size_t mark = s->ntrail;
  uint32_t saved_top = s->ho_top;
  ho_pending pending = {.waits = waits};
  int r = TC_X86_TRUE;
  for (size_t i = 0; r == TC_X86_TRUE && i < nuse; ++i)
    r = ho_schedule_c(s, &pending, (ho_equation){pat[i], lab[i], 0, 0});
  for (size_t i = 0; r == TC_X86_TRUE && i < ntells; ++i)
    r = ho_schedule_c(s, &pending, (ho_equation){tells[2 * i], tells[2 * i + 1], 0, 0});
  if (r == TC_X86_TRUE) r = ho_resume_c(s, &pending, mark);
  free(pending.items);
  s->eta_choice = pending.chosen;
  /* a term cut short may fail for that reason alone */
  if (s->budget_hit) r = TC_X86_BUDGET;
  if (r != TC_X86_TRUE) {
    undo(s, mark);
    s->ho_top = saved_top;
  }
  return r;
}

/* Where an attempt fails after it took one of several values, another value may solve the
 * equations: those that determine a value then go first. Values that differ by eta give the same
 * terms where every unknown has one number of arguments. */
static int ho_unify_equations_c(tr_state *s, const tr_term *pat, const tr_term *lab, size_t nuse,
                                const tr_term *tells, size_t ntells) {
  bool declined = s->declined_guess;
  int r = ho_attempt_c(s, pat, lab, nuse, tells, ntells, false);
  if (r != TC_X86_FALSE || !s->eta_choice) return r;
  s->eta_choice = !s->eta_enabled && !one_arity_c(s, pat, lab, nuse, tells, ntells, false);
  if (!s->eta_choice) return r;
  s->declined_guess = declined;
  return ho_attempt_c(s, pat, lab, nuse, tells, ntells, true);
}

static int ho_unify_c(tr_state *s, tr_term a, tr_term b) {
  return ho_unify_equations_c(s, &a, &b, 1, NULL, 0);
}

static bool refuted(tr_state *s, tr_term a, tr_term b, bool inside);

/* Text below an application, which may move it before its unknown has a value. */
static bool text_may_move(const tr_ctx *c, tr_term t) {
  if (!(BFL(c, t) & BF_TEXT)) return false;
  stack waiting = {0};
  dag_memo seen = {NULL, 0, 0};
  bool moves = false;
  push(&waiting, t);
  while (!moves && waiting.n) {
    t = waiting.v[--waiting.n];
    const tr_node *n = ND(c, t);
    tr_term done;
    if (!(BFL(c, t) & BF_TEXT) || (n->kind == TR_APP && n->nargs == 1 && is_text_symbol(c, (uint32_t)n->val))) continue;
    moves = is_apply_app(c, t);
    if (moves || dag_memo_get(&seen, t, &done)) continue;
    dag_memo_put(&seen, t, t);
    for (uint32_t i = 0; i < n->nargs; i++) push(&waiting, ARG(c, t, i));
  }
  free(waiting.v);
  free(seen.tab);
  return moves;
}

/* A match against a term without unknowns: each step determines a value. */
static bool one_way_c(const tr_ctx *c, tr_term a, tr_term b) {
  bool open = (ND(c, a)->flags & TR_FLAG_OPEN) != 0;
  if (open && (ND(c, b)->flags & TR_FLAG_OPEN)) return false;
  return !text_may_move(c, open ? a : b);
}

static int ho_equation_verdict(tr_state *s, const tr_term *pat, const tr_term *lab, size_t nuse,
                               const tr_term *tells, size_t ntells) {
  int r = ho_unify_equations_c(s, pat, lab, nuse, tells, ntells);
  s->chosen |= r == TC_X86_TRUE && s->eta_choice;
  if (r != TC_X86_FALSE) return r;
  if (s->declined_guess) return TC_X86_UNDETERMINED;
  /* The solver's failure is the answer where it lost no solution on the way. Text is copied into
   * place before its unknown has a value, or from a value with unknowns in it, and an eta-sensitive
   * choice is one of several. */
  bool text = s->text_in_play, one_way = true;
  for (size_t i = 0; i < nuse; i++) {
    text |= ((BFL(s->ctx, pat[i]) | BFL(s->ctx, lab[i])) & BF_TEXT) != 0;
    one_way = one_way && one_way_c(s->ctx, pat[i], lab[i]);
  }
  for (size_t i = 0; i < ntells; i++) {
    text |= ((BFL(s->ctx, tells[2 * i]) | BFL(s->ctx, tells[2 * i + 1])) & BF_TEXT) != 0;
    one_way = one_way && one_way_c(s->ctx, tells[2 * i], tells[2 * i + 1]);
  }
  text = text && (!one_way || s->copied);
  if (!text && !s->eta_choice) return r;
  /* the equations as one, refuted for every value */
  size_t n = nuse + ntells;
  tr_term *left = xrealloc(NULL, (n + 1) * sizeof *left), *right = xrealloc(NULL, (n + 1) * sizeof *right);
  for (size_t i = 0; i < nuse; i++) left[i] = pat[i], right[i] = lab[i];
  for (size_t i = 0; i < ntells; i++) left[nuse + i] = tells[2 * i], right[nuse + i] = tells[2 * i + 1];
  uint32_t all = tr_symbol(s->ctx, TR_TUPLE, (uint32_t)n);
  tr_term a = tr_app(s->ctx, all, left), b = tr_app(s->ctx, all, right);
  free(left);
  free(right);
  if (refuted(s, a, b, false)) return TC_X86_FALSE;
  return s->budget_hit ? TC_X86_BUDGET : TC_X86_UNDETERMINED;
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
  bool saved_guess = s->may_guess, saved_declined = s->declined_guess, saved_choice = s->eta_choice;
  s->may_guess = true;
  s->declined_guess = false;
  int r = ho_unify_c(s, a, b);
  if (r == TC_X86_TRUE) r = ho_separated_c(s);
  if (r == TC_X86_TRUE && (s->text_in_play || ((BFL(s->ctx, a) | BFL(s->ctx, b)) & BF_TEXT))) {
    if (write_resolve(s, a, true) != write_resolve(s, b, true)) r = TC_X86_UNDETERMINED;
    if (s->budget_hit) r = TC_X86_BUDGET;
  }
  if (inside) *inside = !s->declined_guess && !s->eta_choice;
  s->eta_choice = saved_choice;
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
        (c->binder_nodes && ((BFL(c, x) | BFL(c, y)) & BF_TEXT))) {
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
  next_seen(c);
  stack p = borrow(c, 0);
  push2(&p, a, b);
  while (p.n) {
    tr_term u = deref(s, p.v[--p.n]);
    const tr_node *n = ND(c, u);
    if (!(n->flags & TR_FLAG_OPEN) || REC(c, u)->seen == c->seengen) continue;
    REC(c, u)->seen = c->seengen;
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
          /* a side whose steps were exhausted is no value: nothing is decided */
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
    fprintf(stderr, "tcalc_solver CHECKED MISMATCH in same(%u,%u): C=(%d,hit=%d) x86=(%lld,hit=%d)\n",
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
    fprintf(stderr, "tcalc_solver CHECKED MISMATCH in unify(%u,%u): C=(%d,hit=%d,trail=%zu) x86=(%lld,hit=%d,trail=%zu)\n",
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
    fprintf(stderr, "tcalc_solver CHECKED MISMATCH in separated(): C=(%d,hit=%d,sep=%u) x86=(%lld,hit=%d,sep=%u)\n",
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

static uint64_t c_recorded_since(const tr_state *s) { return s->ctx->recorded - s->resolve_recorded0; }

/* Whether no application and no pair law can change the term. */
static bool written_as_it_stands(const tr_state *s, const tr_node *n) {
  return !(n->flags & TR_FLAG_HAS_APPLY) &&
         (!s->pair_eta_enabled || (n->flags & TR_FLAG_NUMBER) || n->nargs == 0);
}

/* Recursively beta/pair-beta normalize a term produced by tr_beta_reduce during RESOLVE. The
 * applications it performs are bounded as the deref's, and so is its nesting; past a bound the
 * steps are exhausted (budget_hit) and the term is left as it is. Each term is normalized once
 * in a resolve (memo): walked as a tree, a shared term is exponential. */
static tr_term norm_reduced_rec(const tr_state *s, tr_term t, uint32_t depth, dag_memo *memo) {
  if (nest_past(depth) || ((tr_state *)s)->resolve_steps > TR_DEREF_STEPS ||
      c_recorded_since(s) > TR_GROWTH_NODES) {
    ((tr_state *)s)->budget_hit = true;
    return t;
  }
  tr_ctx *c = s->ctx;
  const tr_node *n = ND(c, t);
  if (written_as_it_stands(s, n)) return t;
  tr_term done = TR_NONE;
  if (dag_memo_get(memo, t, &done)) return done;
  tr_term out = t;
  if (n->kind == TR_LAM) {
    tr_term b = PART(c, t, 0);
    tr_term b2 = norm_reduced_rec(s, b, depth + 1, memo);
    out = b2 == b ? t : tr_lam(c, b2);
  } else {
    uint32_t k = n->nargs, sym = (uint32_t)n->val;
    tr_term small[8];
    tr_term *buf = k <= 8 ? small : xrealloc(NULL, (size_t)k * sizeof *buf);
    bool changed = false;
    for (uint32_t i = 0; i < k; i++) {
      tr_term a = PART(c, t, i);
      buf[i] = norm_reduced_rec(s, a, depth + 1, memo);
      changed |= buf[i] != a;
    }
    if (is_apply_symbol(c, sym) && k >= 2 &&
        (ND(c, buf[0])->kind == TR_LAM ||
         (ND(c, buf[0])->kind == TR_APP && ND(c, buf[0])->nargs > 0 &&
          is_apply_symbol(c, (uint32_t)ND(c, buf[0])->val)))) {
      bool was_lam = ND(c, buf[0])->kind == TR_LAM;
      if (++((tr_state *)s)->resolve_steps > TR_DEREF_STEPS || c_recorded_since(s) > TR_GROWTH_NODES) {
        ((tr_state *)s)->budget_hit = true;
        out = changed ? tr_app(c, sym, buf) : t;
      } else {
        out = tr_beta_reduce(c, buf[0], buf + 1, k - 1);
        /* a redex that is its own result has no normal form; the term around it has one if it
         * drops the redex (keeps_redex) */
        if (c->bv_out) ((tr_state *)s)->budget_hit = true;
        else if (was_lam && out == t) ((tr_state *)s)->endless = true;
        else if (was_lam) out = norm_reduced_rec(s, out, depth + 1, memo);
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

static tr_term rebuild_rational_rec(tr_state *s, const rebuild *rb, tr_term t,
                                    uint32_t *act_var, size_t nvar,
                                    uint32_t *act_loc, size_t nloc,
                                    uint32_t depth) {
  tr_ctx *c = s->ctx;
  /* past the nesting bound, or past the resolve's work, the writing is cut off: the steps are
   * exhausted, and what is returned is no value */
  if (nest_past(depth) || ++s->resolve_steps > TR_RATIONAL_WORK) {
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
    vm.nnodes = nodes_end(c);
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
      fprintf(stderr, "tcalc_solver CHECKED MISMATCH in resolve_fast(%u): C=%u x86=%lld\n",
              root, root, (long long)x_fast);
      abort();
    }
#endif
    return root;
  }
  next_stamp(c);
  stack p = borrow(c, 2);
  dag_memo normal = {NULL, 0, 0};
  push(&p, root);
  while (p.n) {
    tr_term t = p.v[p.n - 1], r = t;
    if (REC(c, t)->stamp == c->gen) {
      p.n--;
      continue;
    }
    uint32_t kind = ND(c, t)->kind, k = ND(c, t)->nargs, sym = (uint32_t)ND(c, t)->val;
    if (unchanged(s, rb, ND(c, t))) {
      /* unchanged */
    } else if (kind != TR_APP && kind != TR_LAM) {
      tr_term via;
      r = leaf(s, rb, t, &via);
      if (via) {
        if (REC(c, via)->stamp != c->gen && !unchanged(s, rb, ND(c, via))) {
          push(&p, via);
          continue;
        }
        r = REC(c, via)->stamp == c->gen ? REC(c, via)->memo : via;
      }
    } else {
      bool ready = true;
      for (uint32_t i = k; i-- > 0;) {
        tr_term a = ARG(c, t, i);
        if (REC(c, a)->stamp != c->gen && !unchanged(s, rb, ND(c, a))) {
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
        args[i] = REC(c, a)->stamp == c->gen ? REC(c, a)->memo : a;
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
        /* the applications a resolve performs are bounded: past the bound the
         * application is left as it is */
        if (++s->resolve_steps > TR_DEREF_STEPS || c_recorded_since(s) > TR_GROWTH_NODES) {
          s->budget_hit = true;
          r = changed ? tr_app(c, sym, args) : t;
        } else {
          r = tr_beta_reduce(c, args[0], args + 1, k - 1);
          if (was_lam) r = norm_reduced_rec(s, r, 0, &normal);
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
    REC(c, t)->stamp = c->gen;
    REC(c, t)->memo = r;
    p.n--;
  }
  give_back(c, 2, p);
  free(normal.tab);
  tr_term res = REC(c, root)->memo;
#if TCALC_HAVE_X86
  if (s->backend == TR_BACKEND_CHECKED && x_fast >= 0 && (tr_term)x_fast != res) {
    fprintf(stderr, "tcalc_solver CHECKED MISMATCH in resolve_fast(%u): C=%u x86=%lld\n",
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

static tr_term text_of_c(const tr_state *s, tr_term v) {
  return node_is_unknown(ND(s->ctx, v)) ? tr_app(s->ctx, tr_symbol(s->ctx, "@text", 1), &v) : copied_text(s, v);
}

typedef struct {
  tr_state *s;
  uint32_t *promote; /* frame variable each unbound local becomes */
  uint32_t *nvars;
  bool failed;       /* a bound reached */
  uint64_t steps;    /* applications performed: bounded as the deref's */
  uint64_t recorded0; /* what was recorded before the writing */
  dag_memo done;     /* (term, binders, keep) -> the term settled: bounded as the walks of a resolve */
} settle_ctx;

static tr_term settle_rec(settle_ctx *x, tr_term t, uint32_t bd, bool keep, uint32_t rd);

/* The settled arguments of t into buf. */
static void settle_args(settle_ctx *x, tr_term t, tr_term *buf, uint32_t bd, bool keep, uint32_t rd) {
  tr_ctx *c = x->s->ctx;
  uint32_t k = ND(c, t)->nargs;
  for (uint32_t i = 0; i < k; i++) buf[i] = settle_rec(x, ARG(c, t, i), bd, keep, rd + 1);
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
  if (n->kind != TR_LAM && (n->kind != TR_APP || n->nargs == 0)) return t;
  /* A term without unknowns, applications, markers or pair projections is written as it stands. */
  if (!(n->flags & TR_FLAG_OPEN) && written_as_it_stands(s, n) && !(BFL(c, t) & BF_TEXT)) return t;
  uint64_t key = ((uint64_t)t << 32) | ((uint64_t)bd << 1) | (keep ? 1u : 0u);
  tr_term out = TR_NONE;
  if (dag_memo_get(&x->done, key, &out)) return out;
  if (x->done.len > TR_RESOLVE_WALKS) {
    x->failed = true;
    return t;
  }
  uint32_t sym = (uint32_t)n->val, k = n->nargs;
  if (n->kind == TR_LAM) {
    tr_term b = ARG(c, t, 0);
    tr_term b2 = settle_rec(x, b, bd + 1, keep, rd + 1);
    out = b2 == b ? t : tr_lam(c, b2);
    dag_memo_put(&x->done, key, out);
    return out;
  }
  if (is_text_symbol(c, sym) && k == 1) {
    out = settle_rec(x, ARG(c, t, 0), 0, keep, rd + 1);
    return bd == 0 ? out : text_of_c(s, out);
  }
  /* The arguments are written out first and the application is performed after, so text asked
   * for inside it is in place when its binder goes. */
  tr_term small[16] = {TR_NONE};
  tr_term *buf = k <= 16 ? small : xrealloc(NULL, (size_t)k * sizeof *buf);
  settle_args(x, t, buf, bd, keep, rd);
  if (is_apply_symbol(c, sym)) {
    const tr_node *nh = ND(c, buf[0]);
    if (k == 1) out = buf[0];
    else if (nh->kind == TR_LAM && moves_text(c, buf, k)) out = tr_app(c, sym, buf);
    else if (nh->kind == TR_LAM && (++x->steps > TR_DEREF_STEPS || c->recorded - x->recorded0 > TR_GROWTH_NODES)) {
      x->failed = true;
      out = t;
    } else if (nh->kind == TR_LAM)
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
  dag_memo_put(&x->done, key, out);
  return out;
}

typedef struct {
  tr_state *s;
  bool env;                /* look locals up */
  const uint32_t *promote; /* frame variable each unbound local became, or NULL */
  dag_memo values;         /* unknown -> what it stands for */
  dag_memo instances;      /* (term, binders, schema) -> instance */
  dag_memo normal;         /* term -> term with its exposed applications performed */
  bool failed;             /* recursion bound reached, or a term without a written form */
  bool endless;            /* a redex was its own result */
  bool drops;              /* perform an application that moves text: right where no text is left */
  uint64_t steps;          /* applications performed: bounded as the deref's */
  uint64_t recorded0;      /* what was recorded before the writing (0: not yet started) */
} write_ctx;

/* Entering a level: past the bound the writing is cut short. */
static bool write_enter(write_ctx *w, uint32_t rd) {
  if (!nest_past(rd)) return true;
  w->failed = true;
  return false;
}

static tr_term write_inst(write_ctx *w, tr_term t, uint32_t bd, bool schema, uint32_t rd);
static tr_term write_norm(write_ctx *w, tr_term t, uint32_t rd);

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
  if (dag_memo_get(&w->values, x, &v)) return v;
  if (!write_enter(w, rd)) return TR_NONE;
  v = write_norm(w, write_inst(w, raw, 0, false, rd + 1), rd + 1);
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
  if (dag_memo_get(&w->instances, key, &out)) return out;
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
      if (v != TR_NONE) out = bd == 0 ? v : text_of_c(w->s, v);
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
  if (written_as_it_stands(s, n) && !(BFL(c, t) & BF_TEXT)) return t;
  tr_term out = TR_NONE;
  if (dag_memo_get(&w->normal, t, &out)) return out;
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
    if (!w->recorded0) w->recorded0 = c->recorded;
    if (is_apply_symbol(c, sym)) {
      if (k == 1) out = buf[0];
      else if (nh->kind == TR_LAM && !w->drops && moves_text(c, buf, k)) out = changed ? tr_app(c, sym, buf) : t;
      else if (nh->kind == TR_LAM && (++w->steps > TR_DEREF_STEPS || c->recorded - w->recorded0 > TR_GROWTH_NODES)) {
        /* the applications to perform exceed the bound: the writing is cut short */
        w->failed = true;
        out = changed ? tr_app(c, sym, buf) : t;
      } else if (nh->kind == TR_LAM) {
        tr_term reduced = tr_beta_reduce(c, buf[0], buf + 1, k - 1);
        if (c->bv_out) {
          /* the walks of the resolve ran out: the writing is cut short */
          w->failed = true;
          out = changed ? tr_app(c, sym, buf) : t;
        } else if (reduced == t) w->endless = true;
        else out = write_norm(w, reduced, rd + 1);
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
  dag_memo_put(&w->normal, t, out);
  return out;
}

static bool keeps_redex(tr_ctx *c, tr_term t);

static tr_term write_term(write_ctx *w, tr_term t, bool schema) {
  tr_term out = write_norm(w, write_inst(w, t, 0, schema, 0), 0);
  /* a term that keeps a redex without end has no written form */
  if (w->endless && keeps_redex(w->s->ctx, out)) w->failed = true;
  return out;
}

static void write_ctx_free(write_ctx *w) {
  free(w->values.tab);
  free(w->instances.tab);
  free(w->normal.tab);
}



/* A term under the bindings of a state, for terms and states with binder forms. */
static tr_term write_resolve(tr_state *s, tr_term t, bool env) {
  write_ctx w = {.s = s, .env = env};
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
 * spell out: a variable for that term below that many binders. An application with a rigid head (an index, a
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
  dag_memo read, closed; /* by term and number of binders around it */
  uint32_t places;
  uint32_t loose_sym; /* the symbol of a loose index j: a symbol of its own, loose_symbol */
  bool gave_up;       /* recursion bound reached: no answer */
} nosol;

/* The term, written below d binders of the whole term, with each unread place replaced by a
 * variable, the same one wherever the same place stands below d binders, and each index that points
 * past those d binders by the loose index j, j binders beyond them, written with a symbol of its own
 * that no term has (loose_symbol). */
static tr_term nosol_read(nosol *x, tr_term t, uint32_t d, uint32_t rd) {
  tr_ctx *c = x->s->ctx;
  const tr_node *n = ND(c, t);
  if (!(n->flags & TR_FLAG_HAS_APPLY) && !(BFL(c, t) & (BF_TEXT | BF_INVERSE)) && n->loose_bvar < 65535u &&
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
  if (n->kind != TR_LAM && n->kind != TR_APP) return t;
  uint64_t key = ((uint64_t)t << 32) | d;
  tr_term out;
  if (dag_memo_get(&x->read, key, &out)) return out;
  if (n->kind == TR_LAM) {
    tr_term b = ARG(c, t, 0);
    tr_term b2 = nosol_read(x, b, d + 1, rd + 1);
    out = b2 == b ? t : tr_lam(c, b2);
    dag_memo_put(&x->read, key, out);
    return out;
  }
  uint32_t sym = (uint32_t)n->val, k = n->nargs;
  /* Substitution can expose a cancelling quote/drop pair. Like an
   * application with a flexible head, that subterm has no fixed shape.
   * Keep the rigid positions elsewhere, including their binder slots. */
  if (unary_tag(c, t) || is_text_symbol(c, sym) ||
      (is_apply_symbol(c, sym) && k >= 1 &&
       !(k >= 2 && !unary_tag(c, ARG(c, t, 0)) && rigid_head_node(c, ND(c, ARG(c, t, 0)))))) {
    out = tr_local(c, NOSOL_PLACE + x->places++);
    dag_memo_put(&x->read, key, out);
    return out;
  }
  tr_term small[16];
  tr_term *buf = k <= 16 ? small : xrealloc(NULL, (size_t)k * sizeof *buf);
  bool changed = false;
  for (uint32_t i = 0; i < k; i++) {
    tr_term a = ARG(c, t, i);
    buf[i] = nosol_read(x, a, d, rd + 1);
    changed |= buf[i] != a;
  }
  out = changed ? tr_app(c, sym, buf) : t;
  if (buf != small) free(buf);
  dag_memo_put(&x->read, key, out);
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
  if (na->kind != nb->kind || na->val != nb->val || na->nargs != nb->nargs || na->nargs == 0 || two_numbers(na, nb))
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
  if (na->kind != nb->kind || na->val != nb->val || na->nargs != nb->nargs || na->nargs == 0 || two_numbers(na, nb))
    return false;
  if (nest_past(rd)) {
    x->gave_up = true;
    return false;
  }
  uint64_t key = (((uint64_t)a + 1) << 32) | (uint64_t)b;
  if (u64map_find(&x->done, key) != SIZE_MAX) return true;
  for (uint32_t i = 0; i < na->nargs; i++)
    if (!nosol_same(x, ARG(c, a, i), ARG(c, b, i), rd + 1)) return false;
  u64map_put(&x->done, key, 0);
  return true;
}

/* A value under its own binders can use only the ambient slots supplied
 * by the caller. A bare unknown has no such slots. Each different spine
 * requires its own memo of successful checks. */
static bool nosol_supported(nosol *x, tr_term t, uint32_t under, uint32_t rd,
                            tr_term call, dag_memo *memo) {
  const tr_ctx *c = x->s->ctx;
  t = nosol_walk(x, t);
  const tr_node *n = ND(c, t);
  if (is_var(n)) return true;
  if (!(n->flags & TR_FLAG_OPEN) && (call == TR_NONE || REC(c, t)->binders <= under))
    return REC(c, t)->binders <= under;
  if (n->kind == TR_BVAR) {
    if (n->val < under) return true;
    for (uint32_t j = 1; call && j < ND(c, call)->nargs; ++j)
      if (ND(c, ARG(c, call, j))->val == n->val - under) return true;
    return false;
  }
  if (nest_past(rd)) {
    x->gave_up = true;
    return true;
  }
  uint64_t key = ((uint64_t)t << 32) | under;
  tr_term known;
  if (dag_memo_get(memo, key, &known)) return true;
  uint32_t inner = n->kind == TR_LAM ? under + 1 : under;
  for (uint32_t i = 0; i < n->nargs; i++)
    if (!nosol_supported(x, ARG(c, t, i), inner, rd + 1, call, memo)) return false;
  dag_memo_put(memo, key, t);
  return true;
}

/* An unread application was replaced by a fresh variable. Once the
 * first-order reading has a solution, its rigid indices are forced.
 * F applied to local slots cannot introduce another slot. A hole still
 * unresolved in the reading can lose dependencies, so proves no clash. */
static bool nosol_missing_slot(nosol *x) {
  const tr_ctx *c = x->s->ctx;
  for (size_t i = 0; i < x->read.cap; ++i) {
    dag_memo_slot entry = x->read.tab[i];
    if (!entry.used || ND(c, entry.val)->kind != TR_LOCAL || ND(c, entry.val)->val < NOSOL_PLACE) continue;
    tr_term call = (tr_term)(entry.key >> 32);
    uint32_t depth = (uint32_t)entry.key;
    if (!depth || !is_apply_app(c, call) || ND(c, call)->nargs < 2 ||
        !node_is_unknown(ND(c, ARG(c, call, 0)))) continue;
    bool slots = true;
    for (uint32_t j = 1; j < ND(c, call)->nargs; ++j) {
      const tr_node *arg = ND(c, ARG(c, call, j));
      if (arg->kind != TR_BVAR || arg->val >= depth) { slots = false; break; }
    }
    if (!slots) continue;
    dag_memo memo = {0};
    bool supported = nosol_supported(x, entry.val, 0, 0, call, &memo);
    free(memo.tab);
    if (!supported) return true;
  }
  return false;
}

static bool no_solution_c(tr_state *s, tr_term a, tr_term b) {
  write_ctx w = {.s = s, .env = true};
  nosol x = {.s = s, .loose_sym = loose_symbol(s->ctx)};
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
        out = !nosol_supported(&x, v, 0, 0, TR_NONE, &x.closed);
      }
      if (!out && x.places && !s->text_in_play && !((BFL(s->ctx, a) | BFL(s->ctx, b)) & BF_TEXT))
        out = nosol_missing_slot(&x);
    }
    if (w.failed || x.gave_up) out = false;
  }
  if (w.failed) s->budget_hit = true;
  write_ctx_free(&w);
  u64map_free(&x.bound);
  u64map_free(&x.done);
  free(x.read.tab);
  free(x.closed.tab);
  return out;
}

/* The two terms differ at a place both spell out, as they stand under the bindings so far: then the check
 * refutes the equation (its first-order reading has the same clash), and need not be run. Only the first levels
 * are looked at, and nothing is claimed at an unknown, an application or a text marker. deref_at reads a term as
 * it is written out: text is copied where it is written. With text in the firing the fast path is not taken. */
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
  if (nx->kind != ny->kind || two_numbers(nx, ny)) return true;
  if (nx->kind == TR_LAM) return rd < 8 && nosol_clash(s, ARG(c, x, 0), ARG(c, y, 0), bd + 1, rd + 1);
  if (nx->kind != TR_APP || nx->val != ny->val || nx->nargs != ny->nargs) return true;
  if (rd >= 8) return false;
  for (uint32_t i = 0, count = nx->nargs; i < count; i++)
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
 * a value it finds is written into the rest only where that leaves nothing to perform. It answers
 * with the bindings of a most general solution (for solutions whose values have a binder for each
 * argument an unknown is applied to), with "no solution", or with no answer. It refutes an equation
 * whose most general solution makes the two sides of a disequation in force one term, and it
 * decides whether the solver's solution is most general (a firing that asks for that).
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

/* An application of an unknown to arguments. */
static bool pc_flex_app(const tr_ctx *c, tr_term t) {
  return is_apply_app(c, t) && ND(c, t)->nargs >= 2 && node_is_unknown(ND(c, ARG(c, t, 0)));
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
    /* an index the engine made, which may lie past INT64_MAX: the internal constructor */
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
  if (!(names && nd->maxname) && !(nd->flags & TR_FLAG_OPEN) && nd->loose_bvar != 65535u && nd->loose_bvar <= e) return t;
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

/* Only @apply and @text have a shape condition in this judgment. */
static bool pc_has_conditions(const tr_ctx *c, tr_term t) {
  return (ND(c, t)->flags & TR_FLAG_HAS_APPLY) || (BFL(c, t) & BF_TEXT);
}

/* The condition of the term itself, not those of its parts. */
static bool pc_normal_here(const tr_ctx *c, tr_term t) {
  const tr_node *nd = ND(c, t);
  if (nd->kind != TR_APP) return true;
  uint32_t sym = (uint32_t)nd->val;
  if (is_apply_symbol(c, sym)) {
    if (nd->nargs == 1) return false;
    if (nd->nargs >= 2) {
      tr_term h = ARG(c, t, 0);
      if (ND(c, h)->kind == TR_LAM) return false;
      if (is_apply_app(c, h) && ND(c, h)->nargs >= 2) return false;
    }
  } else if (is_text_symbol(c, sym)) {
    if (nd->nargs == 1) return node_is_unknown(ND(c, ARG(c, t, 0)));
  }
  return true;
}

static bool pc_is_normal(const tr_ctx *c, tr_term t) {
  PC_TICK(c, false);
  const tr_node *nd = ND(c, t);
  if (!pc_has_conditions(c, t)) return true;
  if (nd->kind == TR_LAM) return pc_is_normal(c, ARG(c, t, 0));
  if (nd->kind != TR_APP) return true;
  for (uint32_t i = 0; i < nd->nargs; i++)
    if (!pc_is_normal(c, ARG(c, t, i))) return false;
  return pc_normal_here(c, t);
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
  else if (nd->kind == TR_APP && !(nd->flags & TR_FLAG_NUMBER)) {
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
  /* hoSize follows one path. Each node on it contributes at most one
   * plus its arity, already counted when the solver read that node. */
  if (c->recorded <= PC_FUEL) return true;
  u64map memo = {0};
  bool ok = pc_size(c, t, &memo) <= PC_FUEL;
  u64map_free(&memo);
  return ok;
}

/* The value w applied to the arguments of t leaves nothing to perform: it is neither a function nor
 * an application itself, or it has a binder for each argument, and these are atoms. */
static bool pc_stands(const tr_ctx *c, tr_term w, tr_term t) {
  if (ND(c, w)->kind != TR_LAM && !is_apply_app(c, w)) return true;
  return pc_atom_args(c, t) && pc_peel(c, w, ND(c, t)->nargs - 1) != TR_NONE;
}

/* The value w can be written for x into t with nothing left to perform. */
static bool pc_safe_for(const tr_ctx *c, tr_term x, tr_term w, tr_term t) {
  PC_TICK(c, false);
  const tr_node *nd = ND(c, t);
  if (!(nd->flags & TR_FLAG_OPEN)) return true;
  if (nd->kind == TR_LAM) return pc_safe_for(c, x, w, ARG(c, t, 0));
  if (nd->kind != TR_APP) return true;
  if (pc_flex_app(c, t) && ARG(c, t, 0) == x && !pc_stands(c, w, t)) return false;
  for (uint32_t i = 0; i < nd->nargs; i++)
    if (!pc_safe_for(c, x, w, ARG(c, t, i))) return false;
  return true;
}

/* The bindings sol can be written into t with nothing left to perform. */
static bool pc_safe_b(const tr_ctx *c, const pc_bind *sol, size_t nsol, tr_term t) {
  PC_TICK(c, false);
  const tr_node *nd = ND(c, t);
  if (!(nd->flags & TR_FLAG_OPEN)) return true;
  if (nd->kind == TR_LAM) return pc_safe_b(c, sol, nsol, ARG(c, t, 0));
  if (nd->kind != TR_APP) return true;
  if (pc_flex_app(c, t)) {
    tr_term w = pc_lookup(sol, nsol, ARG(c, t, 0));
    if (w != TR_NONE && !pc_stands(c, w, t)) return false;
  }
  for (uint32_t i = 0; i < nd->nargs; i++)
    if (!pc_safe_b(c, sol, nsol, ARG(c, t, i))) return false;
  return true;
}

/* A side with w written for x, if neither the side nor what is written has anything to perform. */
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

/* An occurrence of x with fewer than n arguments. */
static bool pc_bare_use(const tr_ctx *c, tr_term x, uint32_t n, tr_term t) {
  PC_TICK(c, true);
  const tr_node *nd = ND(c, t);
  if (!(nd->flags & TR_FLAG_OPEN)) return false;
  if (t == x) return n > 0;
  if (nd->kind == TR_LAM) return pc_bare_use(c, x, n, ARG(c, t, 0));
  if (nd->kind != TR_APP) return false;
  uint32_t from = pc_flex_app(c, t) && ARG(c, t, 0) == x ? 1 : 0;
  if (from && nd->nargs - 1 < n) return true;
  for (uint32_t i = from; i < nd->nargs; i++)
    if (pc_bare_use(c, x, n, ARG(c, t, i))) return true;
  return false;
}

/* Check the equations independently. A flexible occurrence may need
 * another equation to determine its head, as in F(x,x) and F(x,y), and
 * F x = g x leaves open whether F is g or x. g x where F also stands alone.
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
  bool waits = true;
  c->pc_eta = c->pc_drops = false;
  for (uint32_t fuel = PC_FUEL; fuel > 0; fuel--) {
    PC_TICK(c, PC_UNKNOWN);
    if (eqs->n == waiting) {
      if (!waiting) return PC_SOLVED;
      if (!waits) return PC_UNKNOWN;
      waits = false;
      waiting = 0;
    }
    pc_eq e = eqs->v[--eqs->n];
    if (e.a == e.b) continue;
    if (!expose_unary(c, &e.a, &e.b)) return PC_UNKNOWN;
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
    uint32_t nw = 0;
    if (wa != TR_NONE && (wb == TR_NONE || bind_first(ND(c, xa), ND(c, xb)))) {
      x = xa;
      w = wa;
      nw = ny;
    } else if (wb != TR_NONE) {
      x = xb;
      w = wb;
      nw = nz;
    }
    bool drops = w != TR_NONE && nw > 0 && drops_a_binder(c, pc_peel(c, w, nw)), open = false;
    for (size_t i = 0; drops && i < eqs->n && !open; i++)
      open = pc_bare_use(c, x, nw, eqs->v[i].a) || pc_bare_use(c, x, nw, eqs->v[i].b);
    if (ys != ys_stk) free(ys);
    if (zs != zs_stk) free(zs);
    if (w != TR_NONE && !(open && waits)) {
      c->pc_eta |= open;
      c->pc_drops |= drops;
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
    if (open || pc_flex_side(c, e.a) || pc_flex_side(c, e.b)) {
      /* Swap the unprocessed bottom equation into the vacated slot. */
      eqs->v[eqs->n++] = eqs->v[waiting];
      eqs->v[waiting++] = e;
      continue;
    }
    const tr_node *na = ND(c, e.a), *nb = ND(c, e.b);
    if (two_numbers(na, nb)) return PC_CLASH;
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

/* What an unknown may be applied to: only to variables where the solver is to solve for it, only to
 * closed terms where its value must not be applied to more arguments than are written. */
typedef enum { ARGS_ANY, ARGS_CLOSED, ARGS_VARIABLES } args_form;
static bool pc_one_arity(const tr_ctx *c, tr_term t, u64map *arity, args_form args);

/* The check refutes a = b with the disequations in force: its solving clashes, or its most general
 * solution makes the two sides of a disequation one term, and so does every value that differs from
 * it by eta. a, b and the disequations are written. */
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
  if (out && r == PC_SOLVED && c->pc_drops) {
    u64map arity = {0};
    out = pc_one_arity(c, a, &arity, ARGS_VARIABLES) && pc_one_arity(c, b, &arity, ARGS_VARIABLES);
    for (size_t i = 0; out && i < napart; i++)
      out = pc_one_arity(c, apart[i].left, &arity, ARGS_ANY) && pc_one_arity(c, apart[i].right, &arity, ARGS_ANY);
    u64map_free(&arity);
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
  write_ctx w = {.s = s, .env = true};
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
  bool out = !w.failed && pc_refutes(c, wa, wb, ap, n) && !c->pc_over && !c->pc_eta;
  if (w.failed) s->budget_hit = true;
  free(ap);
  write_ctx_free(&w);
  return out;
}

/* The unknown that the term is, or that it applies, has the number of arguments that `arity` has for
 * it, and arguments of the given form. */
static bool pc_arity_here(const tr_ctx *c, tr_term t, bool flex, u64map *arity, args_form args) {
  const tr_node *nd = ND(c, t);
  if (!flex && !node_is_unknown(nd)) return true;
  uint64_t key = (uint64_t)(flex ? ARG(c, t, 0) : t) + 1;
  uint32_t n = flex ? nd->nargs - 1 : 0;
  size_t j = u64map_find(arity, key);
  if (j == SIZE_MAX) u64map_put(arity, key, n);
  else if (arity->val[j] != n) return false;
  for (uint32_t i = 1; args != ARGS_ANY && i <= n; i++) {
    const tr_node *arg = ND(c, ARG(c, t, i));
    if (args == ARGS_VARIABLES ? arg->kind != TR_BVAR : (arg->flags & TR_FLAG_OPEN) != 0) return false;
  }
  return true;
}

/* The same for each unknown of the term, each time. */
static bool pc_one_arity(const tr_ctx *c, tr_term t, u64map *arity, args_form args) {
  PC_TICK(c, false);
  const tr_node *nd = ND(c, t);
  if (!(nd->flags & TR_FLAG_OPEN)) return true;
  bool flex = pc_flex_app(c, t);
  if (!pc_arity_here(c, t, flex, arity, args)) return false;
  if (nd->kind == TR_LAM) return pc_one_arity(c, ARG(c, t, 0), arity, args);
  if (nd->kind != TR_APP) return true;
  for (uint32_t i = flex ? 1 : 0; i < nd->nargs; i++)
    if (!pc_one_arity(c, ARG(c, t, i), arity, args)) return false;
  return true;
}

/* The unknown that the term is, or that it applies, does not have fewer arguments than `arity` has for
 * it. With as many or more, f and (v. f v) give the same term. */
static bool pc_enough_here(const tr_ctx *c, tr_term t, bool flex, const u64map *arity) {
  const tr_node *nd = ND(c, t);
  if (!flex && !node_is_unknown(nd)) return true;
  size_t j = u64map_find(arity, (uint64_t)(flex ? ARG(c, t, 0) : t) + 1);
  return j == SIZE_MAX || arity->val[j] <= (flex ? nd->nargs - 1 : 0);
}

/* A term can nest deeply and have very many equal parts: each is looked at once, by a loop. */
bool tr_terms_one_arity(tr_ctx *c, const tr_term *terms, size_t matched, size_t count) {
  u64map arity = {0}, seen = {0};
  tr_term *todo = NULL;
  size_t ntodo = 0, cap = 0;
  bool one = true;
  for (size_t i = 0; one && i < count; i++) {
    if (terms[i] == TR_NONE) continue;
    const bool match = i < matched;
    GROW(todo, ntodo, cap);
    todo[ntodo++] = terms[i];
    while (one && ntodo) {
      tr_term t = todo[--ntodo];
      const tr_node *nd = ND(c, t);
      const bool open = (nd->flags & TR_FLAG_OPEN) != 0;
      if (!open && !(match && pc_has_conditions(c, t))) continue;
      const uint64_t key = 2 * (uint64_t)t + match + 1;
      if (u64map_find(&seen, key) != SIZE_MAX) continue;
      u64map_put(&seen, key, 1);
      const bool flex = pc_flex_app(c, t);
      one = match ? pc_normal_here(c, t) && pc_arity_here(c, t, flex, &arity, ARGS_CLOSED) : pc_enough_here(c, t, flex, &arity);
      if (nd->kind == TR_LAM || nd->kind == TR_APP)
        for (uint32_t k = nd->nargs; one && k-- > flex;) {
          GROW(todo, ntodo, cap);
          todo[ntodo++] = ARG(c, t, k);
        }
    }
  }
  free(todo);
  u64map_free(&seen);
  u64map_free(&arity);
  return one;
}

/* A side of a disequation in force, two for each. */
static tr_term apart_side(const tr_state *s, size_t i) {
  const size_t j = i / 2;
  if (j >= s->nds) return i % 2 ? s->told[j - s->nds].right : s->told[j - s->nds].left;
  return !s->ds[j].live ? TR_NONE : i % 2 ? s->ds[j].right : s->ds[j].left;
}

/* Every unknown of the equations, and of the disequations in force where they are asked for,
 * always has one number of arguments, whatever the values are. Its value may then be taken with
 * that many binders: a value that differs from it by eta alone gives the same terms. */
static bool one_arity_c(tr_state *s, const tr_term *pat, const tr_term *lab, size_t nuse,
                        const tr_term *tells, size_t ntells, bool apart) {
  tr_ctx *c = s->ctx;
  c->pc_steps = 0;
  c->pc_over = false;
  write_ctx w = {.s = s, .env = true};
  u64map arity = {0};
  bool one = true;
  size_t told = 2 * (nuse + ntells), n = told + (apart ? 2 * (s->nds + s->ntold) : 0);
  for (size_t i = 0; one && i < n; i++) {
    tr_term t = i < nuse ? pat[i] : i < 2 * nuse ? lab[i - nuse] : i < told ? tells[i - 2 * nuse] : apart_side(s, i - told);
    if (t == TR_NONE) continue;
    t = write_term(&w, t, false);
    one = !w.failed && pc_is_normal(c, t) && pc_one_arity(c, t, &arity, i < told ? ARGS_VARIABLES : ARGS_ANY);
  }
  u64map_free(&arity);
  write_ctx_free(&w);
  return one && !c->pc_over;
}

/* Whether the images solve these equations: a match against terms without unknowns, with one number
 * of arguments for each unknown throughout, in the disequations too. They bind an unknown of an
 * equation between two open terms without regard to the binders around it, and try one of several
 * values that differ by eta. */
static bool images_solve(const tr_state *s, const tr_term *pat, const tr_term *lab, size_t nuse,
                         const tr_term *tells, size_t ntells) {
  tr_ctx *c = s->ctx;
  c->pc_steps = 0;
  c->pc_over = false;
  u64map arity = {0};
  bool solve = true;
  for (size_t i = 0; solve && i < nuse + ntells; i++) {
    tr_term a = i < nuse ? pat[i] : tells[2 * (i - nuse)], b = i < nuse ? lab[i] : tells[2 * (i - nuse) + 1];
    solve = one_way_c(c, a, b) && pc_one_arity(c, a, &arity, ARGS_VARIABLES) && pc_one_arity(c, b, &arity, ARGS_VARIABLES) &&
            !((s->seen_bind_bf & BF_APPLIED) && ((ND(c, a)->flags | ND(c, b)->flags) & TR_FLAG_HAS_VAR));
  }
  for (size_t i = 0; solve && i < 2 * (s->nds + s->ntold); i++) {
    tr_term t = apart_side(s, i);
    solve = t == TR_NONE || pc_one_arity(c, t, &arity, ARGS_ANY);
  }
  u64map_free(&arity);
  return solve && !c->pc_over;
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
    write_ctx w = {.s = s, .env = true};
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
#define BF_NOT_FIRST_ORDER ((uint16_t)~(BF_BARE | BF_NAMED_TUPLE))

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
  uint16_t bf = BFL(c, a) | BFL(c, b) | s->seen_bind_bf | s->firing_bf;
  if (!s->firing_binders && !(bf & BF_NOT_FIRST_ORDER)) return true;
  if (!(bf & BF_INVERSE) && !s->text_in_play && !((BFL(c, a) | BFL(c, b)) & BF_TEXT) && nosol_clash(s, a, b, 0, 0)) return true;
  /* The checks read a copied value as it stands: with unknowns in it, they speak for some values. */
  bool copied = s->copied;
  s->copied = false;
  bool none = no_solution_c(s, a, b) || pat_refutes_c(s, a, b);
  none = none && !s->copied;
  s->copied |= copied;
  return none || ((s->has_any_levels || s->firing_levels) && trusted);
}

/* Does a solution make a and b one term and keep the disequations? TC_X86_TRUE: the solver found
 * one. TC_X86_FALSE: there is none. TC_X86_UNDETERMINED: the solver found none and the equation is
 * not refuted. TC_X86_BUDGET: the budget ended. */
static int common_instance(tr_state *s, tr_term a, tr_term b) {
  bool inside = true;
  if (possible(s, a, b, &inside)) return TC_X86_TRUE;
  if (s->budget_hit) return TC_X86_BUDGET;
  if (refuted(s, a, b, inside)) return TC_X86_FALSE;
  return s->budget_hit ? TC_X86_BUDGET : TC_X86_UNDETERMINED;
}

static int ho_common_instance_c(tr_state *s, tr_term a, tr_term b) {
  bool inside = true;
  int r = ho_possible_c(s, a, b, &inside);
  if (r != TC_X86_FALSE) return r;
  if (refuted(s, a, b, inside)) return TC_X86_FALSE;
  return s->budget_hit ? TC_X86_BUDGET : TC_X86_UNDETERMINED;
}

/* The term, a binding of the state or the firing in progress has a binder form, in a profile
 * where terms are written out below binders. */
static bool resolve_binders(const tr_state *s, tr_term t) {
  return !s->rational_enabled && !s->normalize &&
         (s->firing_binders || ((BFL(s->ctx, t) | s->seen_bind_bf) & BF_BINDER) != 0);
}

tr_term tr_resolve(const tr_state *s, tr_term t) {
  ((tr_state *)s)->resolve_steps = 0;
  ((tr_state *)s)->resolve_recorded0 = s->ctx->recorded;
  if (resolve_binders(s, t)) return write_resolve((tr_state *)s, t, false);
  rebuild rb = {RESOLVE, false, NULL, NULL, 0, 0};
  return rebuild_term((tr_state *)s, &rb, t);
}

static tr_verdict resolve_checked_run(const tr_state *s, tr_term in, tr_term *out) {
  if (out) *out = TR_NONE;
  if (!s || !out || !has_read(s->ctx, in)) return TR_NO_VERDICT;
  tr_ctx *c = s->ctx;
  tr_state *m = (tr_state *)s;
  m->resolve_steps = 0;
  m->resolve_recorded0 = s->ctx->recorded;
  if (s->rational_enabled || s->normalize) {
    /* rational trees and theories of equality keep their own writing, with the resolve's bounds */
    bool hit = m->budget_hit;
    m->budget_hit = m->endless = false;
    rebuild rb = {RESOLVE, false, NULL, NULL, 0, 0};
    tr_term r = rebuild_term(m, &rb, in);
    bool cut = c->no_memory || m->budget_hit || m->resolve_steps > TR_DEREF_STEPS ||
               c_recorded_since(s) > TR_GROWTH_NODES || (m->endless && keeps_redex(c, r));
    m->budget_hit = hit;
    if (cut) return TR_BUDGET_EXHAUSTED;
    *out = r;
    return TR_ADMITTED;
  }
  /* every other term is written by the writer, which shares what it has written: its steps,
   * the terms it makes, its walks and its nesting are bounded, and reaching a bound is no value */
  bool was_bounded = c->bv_bounded;
  uint64_t was_left = c->bv_left;
  uint64_t was_cap = c->bv_recorded_cap;
  if (!was_bounded) {
    c->bv_bounded = true;
    c->bv_left = TR_RESOLVE_WALKS;
    c->bv_recorded_cap = c->recorded + TR_GROWTH_NODES;
    c->bv_out = false;
  }
  write_ctx w = {.s = m, .env = false};
  tr_term r = write_term(&w, in, false);
  bool failed = c->no_memory || w.failed || c->bv_out;
  write_ctx_free(&w);
  if (!was_bounded) {
    c->bv_bounded = false;
    c->bv_left = was_left;
    c->bv_recorded_cap = was_cap;
    c->bv_out = false;
  }
  if (failed) return TR_BUDGET_EXHAUSTED;
  *out = r;
  return TR_ADMITTED;
}

/* A resolve on the large stack of a deep call. */
typedef struct {
  const tr_state *s;
  tr_term in, out;
  tr_verdict v;
  bool past; /* a walk reached the bound of this stack, too */
} deep_resolve;

static void resolve_deep(CettaDeepCall *call) {
  deep_resolve *d = call->context;
  nest_limit = deep_nesting();
  nest_reached = false;
  d->v = resolve_checked_run(d->s, d->in, &d->out);
  d->past = nest_reached;
  nest_limit = TR_BINDER_DEPTH;
}

tr_verdict tr_resolve_checked(const tr_state *s, tr_term in, tr_term *out) {
  bool reached = nest_reached;
  nest_reached = false;
  tr_verdict v = resolve_checked_run(s, in, out);
  bool past = nest_reached;
  nest_reached = reached;
  if (v != TR_BUDGET_EXHAUSTED) return v;
  if (past && nest_limit == TR_BINDER_DEPTH && !s->ctx->no_memory) {
    deep_resolve d = {.s = s, .in = in, .v = v, .past = true};
    CettaDeepCall call = {.run = resolve_deep, .context = &d};
    if (cetta_deep_call(&call, NULL) && d.v == TR_ADMITTED) *out = d.out;
    v = d.v;
    past = d.past;
  }
  if (v == TR_BUDGET_EXHAUSTED) s->ctx->limit = s->ctx->no_memory ? TR_MEMORY : past ? TR_NESTING : TR_SIZE;
  return v;
}

/* Whether the written term keeps a redex. */
static bool keeps_redex(tr_ctx *c, tr_term t) {
  c->pc_steps = 0;
  c->pc_over = false;
  return t != TR_NONE && !pc_is_normal(c, t);
}

static tr_term resolve_in(tr_state *s, tr_term t) {
  s->resolve_steps = 0;
  s->resolve_recorded0 = s->ctx->recorded;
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
  next_seen(c);
  stack p = borrow(c, 0);
  push2(&p, l, r);
  while (p.n) {
    tr_term t = p.v[--p.n];
    const tr_node *n = ND(c, t);
    if (!(n->flags & TR_FLAG_HAS_VAR) || REC(c, t)->seen == c->seengen) continue;
    REC(c, t)->seen = c->seengen;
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

/* The occurrences of an operation by an argument.
 *
 * Where nothing computes and no law extends equality, two different closed
 * terms without applications are apart. A search that knows such an argument
 * can then meet only the occurrences that have the same term there, and those
 * where the argument is not closed: an unknown can become that term, and an
 * application can have it as its value. A chain links the ones and another
 * the others, and the search goes through both in the order of creation.
 * The chains of an argument are made when a search first knows it. They are
 * part of the store, so the frames that borrow the store share them. */
typedef struct { uint32_t first, last, count; } tr_chain;
typedef struct { uint32_t slot, chain, prev, next, beside; } tr_link; /* beside: the same occurrence by another argument */
typedef struct {
  uint32_t argument;
  uint32_t beside; /* another argument of the same operation */
  uint32_t open;   /* the chain of the occurrences whose argument is not closed */
  u64map closed;   /* the chain of each closed argument */
} tr_argument;
struct tr_index {
  tr_argument *argument;
  size_t narguments, caparguments;
  uint32_t *of_bucket; /* an argument of the bucket's operation */
  size_t nbuckets;
  tr_chain *chain;
  size_t nchains, capchains;
  tr_link *link;
  size_t nlinks, caplinks;
  uint32_t freelink;
  uint64_t *created; /* of each slot, its place in the order of creation */
  uint32_t *links;   /* of each slot, a link of its occurrence */
  size_t nslots;
  uint64_t last;
};

static tr_index *index_new(void) {
  tr_index *x = xrealloc(NULL, sizeof *x);
  memset(x, 0, sizeof *x);
  x->freelink = TR_NIL;
  return x;
}

static void index_free(tr_index *x) {
  if (!x) return;
  for (size_t i = 0; i < x->narguments; i++) u64map_free(&x->argument[i].closed);
  free(x->argument);
  free(x->of_bucket);
  free(x->chain);
  free(x->link);
  free(x->created);
  free(x->links);
  free(x);
}

/* The term if it is closed and without applications, or TR_NONE. */
static tr_term closed_term(const tr_ctx *c, tr_term t) {
  uint32_t names;
  return tr_term_is_rigid(c, t) && tr_term_closed_scope(c, t, &names) ? t : TR_NONE;
}

static uint32_t new_chain(tr_index *x) {
  GROW(x->chain, x->nchains, x->capchains);
  x->chain[x->nchains] = (tr_chain){TR_NIL, TR_NIL, 0};
  return (uint32_t)x->nchains++;
}

/* The occurrence in the slot I joins the chain of its argument. Without that
 * argument it matches no pattern that has one. */
static void index_link(tr_state *s, tr_argument *by, uint32_t i) {
  tr_index *x = s->index;
  tr_term label = s->sl[i].label;
  if (by->argument >= ND(s->ctx, label)->nargs) return;
  tr_term key = closed_term(s->ctx, ARG(s->ctx, label, by->argument));
  uint32_t chain = by->open;
  if (key != TR_NONE) {
    size_t j = u64map_find(&by->closed, key);
    chain = j == SIZE_MAX ? new_chain(x) : by->closed.val[j];
    if (j == SIZE_MAX) u64map_put(&by->closed, key, chain);
  }
  uint32_t link = x->freelink;
  if (link != TR_NIL) x->freelink = x->link[link].next;
  else {
    GROW(x->link, x->nlinks, x->caplinks);
    link = (uint32_t)x->nlinks++;
  }
  tr_chain *to = &x->chain[chain];
  x->link[link] = (tr_link){i, chain, to->last, TR_NIL, x->links[i]};
  if (to->last != TR_NIL) x->link[to->last].next = link;
  else to->first = link;
  to->last = link;
  to->count++;
  x->links[i] = link;
}

static void index_created(tr_index *x, uint32_t i) {
  if (i >= x->nslots) {
    size_t slots = x->nslots ? x->nslots : 64;
    while (slots <= i) slots *= 2;
    x->created = xrealloc(x->created, slots * sizeof *x->created);
    x->links = xrealloc(x->links, slots * sizeof *x->links);
    x->nslots = slots;
  }
  x->created[i] = ++x->last;
  x->links[i] = TR_NIL;
}

static void index_add(tr_state *s, uint32_t i) {
  tr_index *x = s->index;
  if (!x->narguments) return;
  index_created(x, i);
  uint32_t b = s->sl[i].bucket;
  if (b >= x->nbuckets) return;
  for (uint32_t a = x->of_bucket[b]; a != TR_NIL; a = x->argument[a].beside) index_link(s, &x->argument[a], i);
}

static void index_remove(tr_state *s, uint32_t i) {
  tr_index *x = s->index;
  if (!x->narguments) return;
  for (uint32_t k = x->links[i], beside; k != TR_NIL; k = beside) {
    tr_link *link = &x->link[k];
    tr_chain *from = &x->chain[link->chain];
    if (link->prev != TR_NIL) x->link[link->prev].next = link->next;
    else from->first = link->next;
    if (link->next != TR_NIL) x->link[link->next].prev = link->prev;
    else from->last = link->prev;
    from->count--;
    beside = link->beside;
    link->next = x->freelink;
    x->freelink = k;
  }
  x->links[i] = TR_NIL;
}

/* The chains of an argument of the bucket's operation. */
static tr_argument *index_argument(tr_state *s, uint32_t b, uint32_t argument) {
  tr_index *x = s->index;
  if (!x->narguments)
    for (uint32_t i = s->first; i != TR_NIL; i = s->sl[i].next) index_created(x, i);
  if (b >= x->nbuckets) {
    x->of_bucket = xrealloc(x->of_bucket, s->nbk * sizeof *x->of_bucket);
    while (x->nbuckets < s->nbk) x->of_bucket[x->nbuckets++] = TR_NIL;
  }
  for (uint32_t a = x->of_bucket[b]; a != TR_NIL; a = x->argument[a].beside)
    if (x->argument[a].argument == argument) return &x->argument[a];
  GROW(x->argument, x->narguments, x->caparguments);
  tr_argument *by = &x->argument[x->narguments];
  *by = (tr_argument){.argument = argument, .beside = x->of_bucket[b], .open = new_chain(x)};
  x->of_bucket[b] = (uint32_t)x->narguments++;
  for (uint32_t i = s->bk[b].first; i != TR_NIL; i = s->sl[i].hnext) index_link(s, by, i);
  return by;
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
  index_add(s, i);
}

static void add_occ(tr_state *s, tr_occ id, tr_term label, uint32_t schema) {
  add_occ_in_space(s, id, label, schema, TR_SPACE_DEFAULT);
}

static void remove_occ(tr_state *s, uint32_t i) {
  tr_slot *o = &s->sl[i];
  index_remove(s, i);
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

tr_occ tr_last_present(const tr_state *s) { return s->last == TR_NIL ? 0 : s->sl[s->last].id; }

bool tr_state_visit_terms(const tr_state *s, bool (*visit)(tr_term term, void *data), void *data) {
  bool ok = true;
  for (uint32_t i = 0; ok && i < s->nvars; ++i) ok = !s->bind[i] || visit(s->bind[i], data);
  for (size_t i = 0; ok && i < s->neq_bubbles; ++i)
    ok = visit(s->eq_bubbles[i].left, data) && visit(s->eq_bubbles[i].right, data);
  for (size_t i = 0; ok && i < s->nds; ++i) ok = visit(s->ds[i].left, data) && visit(s->ds[i].right, data);
  for (uint32_t i = s->first; ok && i != TR_NIL; i = s->sl[i].next) ok = visit(s->sl[i].label, data);
  return ok;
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

/* The value of a term in the state if it is closed and without applications,
 * or TR_NONE. The walk ends at the first unknown. */
static tr_term known_term(const tr_state *s, tr_term t) {
  tr_ctx *c = s->ctx;
  t = deref(s, t);
  if (ND(c, t)->flags & TR_FLAG_OPEN) {
    bool unknown = false;
    next_seen(c);
    stack p = borrow(c, 0);
    push(&p, t);
    while (p.n && !unknown) {
      tr_term u = deref(s, p.v[--p.n]);
      const tr_node *n = ND(c, u);
      if (!(n->flags & TR_FLAG_OPEN) || REC(c, u)->seen == c->seengen) continue;
      REC(c, u)->seen = c->seengen;
      unknown = is_var(n);
      for (uint32_t i = 0; i < n->nargs; i++) push(&p, ARG(c, u, i));
    }
    give_back(c, 0, p);
    if (unknown || tr_resolve_checked(s, t, &t) != TR_ADMITTED) return TR_NONE;
  }
  return closed_term(c, t);
}

/* The search takes the chains of the known argument, among the first
 * `arguments`, that leaves the fewest occurrences. False when it has to go
 * through all of them. That is so where a theory computes or an equation
 * waits, under eta and the pair laws, where a pattern has no bucket, and with
 * the other backends, which go through all of them themselves. */
static bool search_by_argument(tr_state *s, tr_term pattern, uint32_t b, uint32_t arguments, tr_matches *search) {
  enum { FEW = 8 };
  if (b == TR_NIL || s->bk[b].count <= FEW || s->backend != TR_BACKEND_C || s->normalize || s->neq_bubbles) return false;
  pattern = deref(s, pattern);
  uint32_t left = s->bk[b].count;
  bool found = false;
  if (arguments > ND(s->ctx, pattern)->nargs) arguments = ND(s->ctx, pattern)->nargs;
  for (uint32_t i = 0; i < arguments && left > FEW; i++) {
    tr_term key = known_term(s, ARG(s->ctx, pattern, i));
    if (key == TR_NONE) continue;
    const tr_argument *by = index_argument(s, b, i);
    size_t j = u64map_find(&by->closed, key);
    tr_chain none = {TR_NIL, TR_NIL, 0};
    tr_chain known = j == SIZE_MAX ? none : s->index->chain[by->closed.val[j]], open = s->index->chain[by->open];
    if (known.count + open.count >= left) continue;
    left = known.count + open.count;
    search->known = known.first;
    search->open = open.first;
    found = true;
  }
  return found;
}

enum { SEARCH_BUCKET = 1, SEARCH_CHAINS, SEARCH_UNKNOWN };

/* The next slot of a search, or TR_NIL. The occurrences with an unknown
 * operation, those of the bucket 0, come after the ones of the operation. */
static uint32_t next_match(const tr_state *s, tr_term pattern, uint32_t arguments, tr_matches *search, uint32_t cursor) {
  if (!search->begun) {
    uint64_t key = head_key(s, pattern);
    uint32_t b = key ? bucket_of((tr_state *)s, key, false) : TR_NIL;
    search->begun = search_by_argument((tr_state *)s, pattern, b, arguments, search) ? SEARCH_CHAINS : SEARCH_BUCKET;
  }
  if (search->begun == SEARCH_CHAINS) {
    const tr_index *x = s->index;
    uint32_t *next = search->known == TR_NIL ? &search->open : &search->known;
    if (search->known != TR_NIL && search->open != TR_NIL &&
        x->created[x->link[search->open].slot] < x->created[x->link[search->known].slot]) next = &search->open;
    if (*next != TR_NIL) {
      uint32_t i = x->link[*next].slot;
      *next = x->link[*next].next;
      return i;
    }
    search->begun = SEARCH_UNKNOWN;
    return s->bk[0].first;
  }
  return search->begun == SEARCH_UNKNOWN ? s->sl[cursor].hnext : next_candidate(s, pattern, cursor);
}

static tr_occ next_found(const tr_state *s, tr_term pattern, uint32_t arguments, tr_matches *search, tr_term *label) {
  uint32_t cursor = TR_NIL;
  if (search->after) {
    cursor = find_slot(s, search->after);
    if (cursor == TR_NIL) return 0;
  }
  uint32_t i = next_match(s, pattern, arguments, search, cursor);
  if (i == TR_NIL) return 0;
  if (label) *label = label_at(s, i);
  return search->after = s->sl[i].id;
}

tr_occ tr_next_match(const tr_state *s, tr_term pattern, tr_matches *search, tr_term *label) {
  return next_found(s, pattern, UINT32_MAX, search, label);
}

tr_occ tr_next_entry(const tr_state *s, tr_term atom, tr_matches *search, tr_term *label) {
  return next_found(s, atom, 1, search, label);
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
  if (!has_read(s->ctx, t)) {
    *ok = false;
    return TR_NONE;
  }
#if TCALC_HAVE_X86
  if (s->backend == TR_BACKEND_X86 || s->backend == TR_BACKEND_VERICORE) {
    tr_x86_vm vm;
    vm.nnodes = nodes_end(s->ctx);
    vm.nodes = s->ctx->nodes;
    int64_t oc = tcalc_x86_open_check(&vm, t, s->nvars, s->nnames, locals, o->fresh);
    if (oc == 0) {
      *ok = false;
      return t;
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
    vm.nnodes = nodes_end(s->ctx);
    vm.nodes = s->ctx->nodes;
    x_oc = tcalc_x86_open_check(&vm, t, s->nvars, s->nnames, locals, o->fresh);
  }
#endif
  const tr_node *n = ND(s->ctx, t);
  if (n->maxvar > s->nvars || n->maxname > s->nnames || n->maxlocal > locals ||
      ((n->flags & TR_FLAG_HAS_FRESH) && o->fresh == 0)) {
#if TCALC_HAVE_X86
    if (x_oc >= 0 && x_oc != 0) {
      fprintf(stderr, "tcalc_solver CHECKED MISMATCH in open_check(%u): C=0 x86=%lld\n", t, (long long)x_oc);
      abort();
    }
#endif
    *ok = false;
    return t;
  }
  if (!(n->flags & TR_FLAG_HAS_FRESH)) {
#if TCALC_HAVE_X86
    if (x_oc >= 0 && x_oc != 1) {
      fprintf(stderr, "tcalc_solver CHECKED MISMATCH in open_check(%u): C=1 x86=%lld\n", t, (long long)x_oc);
      abort();
    }
#endif
    return t;
  }
#if TCALC_HAVE_X86
  if (x_oc >= 0 && x_oc != 2) {
    fprintf(stderr, "tcalc_solver CHECKED MISMATCH in open_check(%u): C=2 x86=%lld\n", t, (long long)x_oc);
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
  tr_matches search = {0};
  for (uint32_t i = TR_NIL; (i = next_match(v->s, pattern, UINT32_MAX, &search, i)) != TR_NIL;) {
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
  tr_matches search = {0};
  for (uint32_t i = TR_NIL; (i = next_match(v->s, pattern, UINT32_MAX, &search, i)) != TR_NIL;) {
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
  tr_matches search = {0};
  for (uint32_t i = TR_NIL; out && (i = next_match(v->s, pattern, UINT32_MAX, &search, i)) != TR_NIL;) {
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
    size_t len;
    const char *text = tr_term_bignum(c, x->big, &len);
    *neg = text[0] == '-';
    *d = text + (*neg ? 1 : 0);
    *n = len - (*neg ? 1 : 0);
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
  if ((n->kind == TR_APP || n->kind == TR_LAM) && !(n->flags & TR_FLAG_NUMBER)) {
    for (uint32_t i = 0; i < n->nargs; i++)
      if (m3_has_wild_c(c, ARG(c, t, i), wild_sym)) return true;
  }
  return false;
}

static tr_term m3_inst_wild_c(tr_state *s, tr_term t, uint32_t wild_sym, uint32_t *next_loc, bool *ok) {
  if (!*ok) return t;
  tr_ctx *c = s->ctx;
  const tr_node *n = ND(c, t);
  if (n->flags & TR_FLAG_NUMBER) return t;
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
  np = ND(c, dp);
  if (two_numbers(np, nl)) return TC_X86_FALSE;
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
  size_t need = terms_end(s->ctx);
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
  uint32_t lim = (uint32_t)c->terms->nodes;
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
  const tr_ctx *c = s->ctx;
  /* An equation about a part of a number is one about the number, so the numbers count with all their parts. */
  for (size_t i = 1; c->terms->digits && i < c->nread; i++)
    if (tc_is_number(c->terms, c->read[i].term)) (void)ARG(c, c->read[i].term, c->read[i].node.nargs - 1);
  eq_ensure_uf(s);
  uint32_t nn = (uint32_t)terms_end(s->ctx);
  for (uint32_t t = 0; t < nn; t++) {
    s->uf_parent[t] = t;
    s->uf_touched[t] = 0u;
  }
  /* The table has terms that the solver has not read: the name at the head of an application, and what others have made.
   * No equation is missed without them. The sides of the equations and all that is compared have been read, and a term is
   * read after its arguments; what follows for terms of a set that has the arguments of each of its terms follows by
   * steps inside the set. */
  for (uint32_t t = 1; t < nn; t++) {
    if (!is_read(c, t)) continue;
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
      if (!is_read(c, t)) continue;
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
    fprintf(stderr, "tcalc_solver CHECKED MISMATCH in guard(kind=%d): C=(%d,hit=%d) x86=(%lld,hit=%d)\n",
            (int)g->kind, cr, c_hit, (long long)xr, x_hit);
    abort();
  }
  return cr;
#endif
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
/* Whether a value the images bound may have one with fewer binders beside it. */
static bool images_chose(const tr_state *s) {
  const tr_ctx *c = s->ctx;
  for (size_t i = 0; i < s->ntrail; i++) {
    uint32_t slot = s->trail[i].slot;
    tr_term value = slot & TR_LOCAL_BIT ? s->env[slot & ~TR_LOCAL_BIT] : s->bind[slot];
    if (value == TR_NONE || ND(c, value)->kind != TR_LAM) continue;
    while (ND(c, value)->kind == TR_LAM) value = ARG(c, value, 0);
    if (drops_a_binder(c, value)) return true;
  }
  return false;
}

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
    for (uint32_t i = 0, k = np->nargs; i < k; i++)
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
  r->chosen = r->copied = false;
  tr_verdict out = TR_REFUSED;

  s->has_fuel = ext ? ext->has_budget : false;
  s->fuel = ext ? ext->budget : 0;
  s->last_fuel_remaining = s->fuel;
  s->budget_hit = false;
  s->endless = false;
  s->resolve_steps = 0;
  s->resolve_recorded0 = s->ctx->recorded;
  size_t base_nwtrail = s->nwtrail;
  size_t base_nds = s->nds;
  size_t base_live_ds = s->live_ds;
  size_t base_nws = s->nws;
  s->sep_mark = 0;

  bool ok = (uint64_t)s->nnames + f->fresh <= UINT32_MAX && f->locals < TR_LOCAL_BIT;
  tr_backend entry_backend = s->backend;
  uint16_t dec_bf = 0, make_bf = 0; /* binder forms of the terms the decision reads; of the made labels */
  uint16_t pos_bf = 0;              /* of the terms the solver makes one: patterns, atoms used, told pairs */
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
        (eq_needed && ((dec_bf | make_bf) & (BF_BARE_UNDER | BF_TEXT | BF_INVERSE))))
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
   * hoProfileOutside. The applications and levels of the state are read from
   * has_ho_terms and has_any_levels, set when one enters the state and kept, where the specification
   * reads the state as it is. */
  /* A state whose bindings reach back to their own variables, made under rational trees, has no
   * reading with finite trees: a firing over it gets no verdict. */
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
     * congruence closure does not know */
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
     * they stand */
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
            fprintf(stderr, "tcalc_solver CHECKED MISMATCH in eq_same_rational: C=%d x86=%lld\n",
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
  s->told = apart;
  s->ntold = f->napart;
  if (s->backend != TR_BACKEND_C && ((pos_bf | s->seen_bind_bf) & BF_APPLIED) &&
      !images_solve(s, pat, lab, nuse, tells, f->ntells)) {
    if (s->backend == TR_BACKEND_VERICORE) {
      r->verdict = out = TR_NO_VERDICT;
      r->decision_route = TR_DECISION_VERICORE_DECLINED;
      goto done;
    }
    s->backend = TR_BACKEND_C;
  }
  s->told = NULL;
  s->ntold = 0;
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
        fprintf(stderr, "tcalc_solver: unexpected x86 decision status %lld\n", (long long)x_step_rc);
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
        s->chosen = ho_needed && images_chose(s);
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
    /* where the table ran out of memory the two stopped at different terms, and there is no answer */
    if (!match && !s->ctx->no_memory) {
      fprintf(stderr,
              "tcalc_solver CHECKED MISMATCH in decide_step(ho=%d): C=(rc=%d,g=%llu,undet=%d,trail=%zu) "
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
  /* What comes after a choice refutes the value taken, and any other one only where each unknown
   * has one number of arguments throughout. */
  if (c_step_rc == TC_X86_FALSE && s->chosen) {
    undo(s, 0);
    s->told = apart;
    s->ntold = f->napart;
    if (!one_arity_c(s, pat, lab, nuse, tells, f->ntells, true)) c_step_rc = TC_X86_UNDETERMINED;
  }
  if (c_step_rc == TC_X86_BUDGET) goto budget_out;
  /* any other status of the step decides nothing: a term nested past what the solver walks, or a
   * resource the step asked for, is no solution and no refutation */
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
  r->chosen = s->chosen;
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
    settle_ctx sx = {.s = s, .promote = promote, .nvars = &nvars, .recorded0 = bc->recorded};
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
    free(sx.done.tab);
    /* settling or writing that reaches its bound was cut short: a redex whose steps do not end,
     * as one that is its own result, has no written form, and the steps are exhausted;
     * so is a value whose redex the deref left as it was */
    bool pass = !sx.failed && !s->budget_hit;
    bool exhausted = sx.failed || s->budget_hit;
    /* whether the proposal solves the equations: where it does not, nothing is refuted */
    bool solved = true, text_left = false;
    if (pass && s->neq_bubbles == 0) {
      /* The check. The solver proposed the bindings; nothing is published unless, written out
       * under them, each take and read is the atom it uses, both sides of each told equation
       * agree, each made atom is the instance of its label, each binding is the solution's
       * value, no text is left to copy later, and closed inputs give closed atoms. */
      write_ctx w = {.s = s, .env = true, .promote = promote};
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
        pass = made_new[i] == write_term(&w, made[i], f->makes[i].schema_locals != 0);
        if (pass && (BFL(bc, made_new[i]) & BF_TEXT)) {
          /* an application held back for its text may drop it, whatever the text is */
          write_ctx dropping = {.s = s, .env = true, .promote = promote, .drops = true};
          made_new[i] = write_term(&dropping, made[i], f->makes[i].schema_locals != 0);
          w.failed |= dropping.failed;
          write_ctx_free(&dropping);
          text_left = (BFL(bc, made_new[i]) & BF_TEXT) != 0;
        }
        pass = pass && !text_left;
        inputs_closed &= PLAIN(made[i]);
      }
#undef PLAIN
      for (uint32_t v = 0; pass && v < nv0; v++)
        if (settled[v] != TR_NONE)
          pass = settled[v] == write_term(&w, tr_var(bc, v), false) && !(BFL(bc, settled[v]) & BF_TEXT);
      for (size_t i = 0; pass && i < f->napart; i++)
        pass = !((BFL(bc, apart_new[i].left) | BFL(bc, apart_new[i].right)) & BF_TEXT);
      solved = pass;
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
        } else if (!solved && !text_left) {
          r->verdict = out = TR_NO_VERDICT;
          r->reason = TR_OK;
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
  /* a term that keeps an endless redex has no written form either */
  if (s->endless) {
    bool kept = false;
    for (size_t i = 0; i < s->ntrail && !kept; i++)
      kept = !(s->trail[i].slot & TR_LOCAL_BIT) && keeps_redex(s->ctx, s->bind[s->trail[i].slot]);
    for (size_t i = 0; i < f->nmakes && !kept; i++) kept = keeps_redex(s->ctx, made[i]);
    for (size_t i = 0; i < f->napart && !kept; i++)
      kept = keeps_redex(s->ctx, apart[i].left) || keeps_redex(s->ctx, apart[i].right);
    for (uint32_t i = 0; r->locals && i < f->locals && !kept; i++) kept = keeps_redex(s->ctx, r->locals[i]);
    if (kept) s->budget_hit = true;
  }
  }
  /* a writing cut off is no value: nothing is published */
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
  s->chosen = false;
  r->copied = s->copied;
  s->copied = false;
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

/* A firing decided on the large stack of a deep call. */
typedef struct {
  tr_state *s;
  const tr_firing *f;
  const tr_firing_ext *ext;
  tr_result *r;
  bool commit, past; /* a walk reached the bound of this stack, too */
  tr_verdict out;
} deep_decision;

static void decide_deep(CettaDeepCall *call) {
  deep_decision *d = call->context;
  nest_limit = deep_nesting();
  nest_reached = false;
  d->out = decide_run(d->s, d->f, d->ext, d->r, d->commit);
  d->past = nest_reached;
  nest_limit = TR_BINDER_DEPTH;
}

/* A firing whose walks reached the bound of the caller's stack is decided again on that of a deep
 * call: one not admitted has left the state as it was. Where no such stack can be had, and where a
 * walk reaches its bound, only an admission is a verdict. */
static tr_verdict decide(tr_state *s, const tr_firing *f, const tr_firing_ext *ext, tr_result *r, bool commit) {
  nest_reached = false;
  tr_verdict v = decide_run(s, f, ext, r, commit);
  bool past = nest_reached;
  if (past && nest_limit == TR_BINDER_DEPTH && v != TR_ADMITTED && !s->ctx->no_memory) {
    deep_decision d = {s, f, ext, r, commit, true, v};
    CettaDeepCall call = {.run = decide_deep, .context = &d};
    if (cetta_deep_call(&call, NULL)) v = d.out;
    past = d.past;
  }
  if (s->ctx->no_memory || (past && v != TR_ADMITTED)) r->verdict = v = TR_BUDGET_EXHAUSTED;
  if (v == TR_BUDGET_EXHAUSTED) {
    bool spent = s->has_fuel && !s->fuel;
    s->ctx->limit = r->reason = s->ctx->no_memory ? TR_MEMORY : spent ? TR_BUDGET : past ? TR_NESTING : TR_SIZE;
  }
  return v;
}

tr_reason tr_ctx_limit(const tr_ctx *ctx) { return ctx->limit; }
void tr_ctx_set_limit(tr_ctx *ctx, tr_reason limit) { ctx->limit = limit; }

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
