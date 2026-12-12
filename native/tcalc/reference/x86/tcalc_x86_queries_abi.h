/* tcalc_x86_queries_abi.h: System V AMD64 ABI contract for companion verified
 * declarative region-query / aggregate / live-maximality x86-64 module
 * x86/tcalc_x86_queries.S (zero ELF relocations, zero .data/.bss, zero 0xff /2).
 *
 * Implements Mettapedia's pure declarative region queries (RegionQueries.lean)
 * without C callbacks:
 *   - Region membership by declarative pattern `g->a` via universal `classify`
 *     (DEFINITE -> IN, IMPOSSIBLE -> OUT, POSSIBLE -> guard fails,
 *      stored-schema UNDETERMINED -> TC_X86_UNDETERMINED).
 *   - Exact overflow-declining integer scoring via `score_arg`:
 *       -1   => score occurrence label itself via eval_arith
 *       k>=0 => require deref(label) is TR_APP with nargs > k, score arg[k]
 *   - Guards: TR_G_QUERY (exact sorted identity set), TR_G_AGGREGATE
 *     (SIZE, SUM, MIN, MAX, BAG), and TR_G_BEST (argmax + strict_unique).
 */
#ifndef TCALC_X86_QUERIES_ABI_H
#define TCALC_X86_QUERIES_ABI_H

#include "tcalc_x86_ext_abi.h"

#define TC_X86_NEED_QBUF (-17)

/* 96-byte declarative query / aggregate / maximality guard descriptor. */
typedef struct {
  uint32_t        kind;          /* +0:  TR_G_QUERY (3), TR_G_AGGREGATE (10), TR_G_BEST (11) */
  uint32_t        space;         /* +4:  space filter (or TR_SPACE_ANY) */
  tr_term         pattern;       /* +8:  declarative region pattern (opened g->a) */
  uint32_t        agg_kind;      /* +12: TR_AGG_SIZE..TR_AGG_BAG */
  int64_t         agg_expected;  /* +16: expected SIZE / SUM / MIN / MAX value */
  const uint64_t *seen;          /* +24: strictly increasing tr_occ[] for TR_G_QUERY */
  uint64_t        nseen;         /* +32: length of seen[] (or >0 with NULL => invalid) */
  const tr_term  *agg_bag;       /* +40: opened expected multiset labels for TR_AGG_BAG */
  uint64_t        agg_nbag;      /* +48: length of agg_bag[] */
  tr_occ          candidate_occ; /* +56: candidate occurrence id for TR_G_BEST */
  int32_t         score_arg;     /* +64: -1 => label itself, k >= 0 => k-th arg of APP */
  uint32_t        strict_unique; /* +68: 1 => cand > best_other, 0 => cand >= best_other */
  tr_term         pattern_wild;  /* +72: pattern with each "_" replaced by a distinct fresh local */
  uint32_t        wild_sym;      /* +76: symbol id of "_" (arity 0), or TR_NIL if no wildcards */
  uint64_t        pad[2];        /* +80..95 */
} tr_x86_query_guard;

/* 96-byte query evaluation environment (zero-reloc callback table + scratch). */
typedef struct {
  int64_t       (*fn_deref)(void *ctx, uint32_t term);                    /* +0  */
  int64_t       (*fn_same)(void *ctx, uint32_t a, uint32_t b);            /* +8  */
  int64_t       (*fn_possible)(void *ctx, uint32_t a, uint32_t b);        /* +16 */
  int64_t       (*fn_eval_arith)(void *ctx, uint32_t t, int64_t *out);    /* +24 */
  void           *cb_ctx;        /* +32: first arg passed to fn_* (tr_x86_vm* or tr_x86_ho_vm*) */
  const tr_term  *slot_opened;   /* +40: pre-opened schema labels [nsl] or NULL */
  uint64_t        nsl;           /* +48: length of slot_opened[] */
  uint8_t        *bag_used;      /* +56: scratch marker array [cap_bag_used] for TR_AGG_BAG */
  uint64_t        cap_bag_used;  /* +64: capacity of bag_used[] */
  uint64_t        pad[3];        /* +72..95 */
} tr_x86_query_vm;

_Static_assert(sizeof(tr_x86_query_guard) == 96, "tr_x86_query_guard size");
_Static_assert(offsetof(tr_x86_query_guard, kind)          == 0,  "qg.kind");
_Static_assert(offsetof(tr_x86_query_guard, space)         == 4,  "qg.space");
_Static_assert(offsetof(tr_x86_query_guard, pattern)       == 8,  "qg.pattern");
_Static_assert(offsetof(tr_x86_query_guard, agg_kind)      == 12, "qg.agg_kind");
_Static_assert(offsetof(tr_x86_query_guard, agg_expected)  == 16, "qg.agg_expected");
_Static_assert(offsetof(tr_x86_query_guard, seen)          == 24, "qg.seen");
_Static_assert(offsetof(tr_x86_query_guard, nseen)         == 32, "qg.nseen");
_Static_assert(offsetof(tr_x86_query_guard, agg_bag)       == 40, "qg.agg_bag");
_Static_assert(offsetof(tr_x86_query_guard, agg_nbag)      == 48, "qg.agg_nbag");
_Static_assert(offsetof(tr_x86_query_guard, candidate_occ) == 56, "qg.candidate_occ");
_Static_assert(offsetof(tr_x86_query_guard, score_arg)     == 64, "qg.score_arg");
_Static_assert(offsetof(tr_x86_query_guard, strict_unique) == 68, "qg.strict_unique");
_Static_assert(offsetof(tr_x86_query_guard, pattern_wild)  == 72, "qg.pattern_wild");
_Static_assert(offsetof(tr_x86_query_guard, wild_sym)      == 76, "qg.wild_sym");

_Static_assert(sizeof(tr_x86_query_vm) == 96, "tr_x86_query_vm size");
_Static_assert(offsetof(tr_x86_query_vm, fn_deref)      == 0,  "qvm.fn_deref");
_Static_assert(offsetof(tr_x86_query_vm, fn_same)       == 8,  "qvm.fn_same");
_Static_assert(offsetof(tr_x86_query_vm, fn_possible)   == 16, "qvm.fn_possible");
_Static_assert(offsetof(tr_x86_query_vm, fn_eval_arith) == 24, "qvm.fn_eval_arith");
_Static_assert(offsetof(tr_x86_query_vm, cb_ctx)        == 32, "qvm.cb_ctx");
_Static_assert(offsetof(tr_x86_query_vm, slot_opened)   == 40, "qvm.slot_opened");
_Static_assert(offsetof(tr_x86_query_vm, nsl)           == 48, "qvm.nsl");
_Static_assert(offsetof(tr_x86_query_vm, bag_used)      == 56, "qvm.bag_used");
_Static_assert(offsetof(tr_x86_query_vm, cap_bag_used)  == 64, "qvm.cap_bag_used");

#ifndef TCALC_WEAK
#if defined(__GNUC__) || defined(__clang__)
#define TCALC_WEAK __attribute__((weak))
#else
#define TCALC_WEAK
#endif
#endif

/* Zero-relocation companion entry points (defined in x86/tcalc_x86_queries.S). */
TCALC_WEAK int64_t tcalc_x86_query_eval(tr_x86_vm *vm, const tr_x86_query_vm *qvm,
                                        const tr_x86_query_guard *g);
TCALC_WEAK int64_t tcalc_x86_agg_eval(tr_x86_vm *vm, const tr_x86_query_vm *qvm,
                                      const tr_x86_query_guard *g);
TCALC_WEAK int64_t tcalc_x86_best_eval(tr_x86_vm *vm, const tr_x86_query_vm *qvm,
                                       const tr_x86_query_guard *g);
TCALC_WEAK int64_t tcalc_x86_decide_query_guard(tr_x86_vm *vm, const tr_x86_query_vm *qvm,
                                                const tr_x86_query_guard *g);

#endif
