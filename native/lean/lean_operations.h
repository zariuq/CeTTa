#ifndef CETTA_LEAN_OPERATIONS_H
#define CETTA_LEAN_OPERATIONS_H

#include "lean_arithmetic.h"

/* Keep the head of each endpoint until it moves. The declaration
 * prefix is fixed throughout a comparison. Only term identifiers
 * refer into the movable syntax table. */
typedef struct {
    LeanTerm term, head;
    uint32_t arity;
    LeanTag op;
    const LeanDecl *decl;
} LeanEndpoint;

LeanProof lean_step_endpoint(LeanKernel *, LeanTerm context, const LeanEndpoint *, bool unfold);

bool lean_factor_candidate(LeanKernel *, LeanTerm);
LeanTerm lean_factor_conflict(LeanKernel *, LeanTerm, LeanTerm);

/* The caller has a nonempty application opposite a literal. */
static inline bool lean_large_recursor(LeanKernel *k, LeanTerm call) {
    LeanTerm arg = second(k, call);
    return tag(k, arg) == L_NAT && tc_kind(k->terms, first(k, arg)) == TC_BIG_INTEGER &&
           lean_factor_candidate(k, call);
}

/* Preserve the ordinary order and proof boundaries for diagnostics,
 * equation checking and recursive eta comparisons. */
static inline bool lean_compact_search(const LeanKernel *k) {
    return k->graph.support_only && !k->checking_equations && !k->expanding &&
           !k->trace && k->graph.history && k->graph.history->active;
}

/* What evaluation and comparison use of each other. */
LeanTerm lean_take_observation_request(LeanKernel *);

/* Try a search that may be the short way and may never end. It spends
 * part of the work that is left. Running out is not an answer: keep what
 * was proved and go on another way. */
typedef struct {
    uint64_t left, start;
    bool limited;
} LeanAttempt;

static inline LeanAttempt lean_begin_attempt(LeanKernel *k, uint64_t size) {
    LeanAttempt t = {.left=k->remaining, .start=k->work, .limited=size < k->remaining};
    if (t.limited) k->remaining = size;
    k->attempts += t.limited;
    return t;
}

/* Did the search end without an answer, so that another may follow? */
static inline bool lean_end_attempt(LeanKernel *k, LeanAttempt t) {
    uint64_t spent = k->work - t.start;
    k->remaining = t.left == UINT64_MAX ? UINT64_MAX : (spent < t.left ? t.left - spent : 0);
    k->attempts -= t.limited;
    if (k->status != LEAN_RESOURCE || !k->remaining ||
        !(k->limit == LEAN_TOO_LARGE || (k->limit == LEAN_SPENT && t.limited))) return false;
    k->status = LEAN_ACCEPT;
    k->reason = NULL;
    k->limit = LEAN_NO_LIMIT;
    ++k->attempt_truncations;
    k->observed = 0;
    (void)lean_take_observation_request(k);
    return true;
}
bool lean_expanding(LeanKernel *, LeanTerm, LeanTerm, LeanTerm);
LeanProof lean_conversion(LeanKernel *, LeanTerm, LeanTerm, LeanTerm, LeanTerm *residual);
LeanProof lean_proof_equality(LeanKernel *, LeanTerm, LeanTerm, LeanTerm);
LeanProof lean_computation(LeanKernel *, LeanJustification, LeanTerm, LeanTerm, LeanProof, LeanProof);
uint32_t lean_eliminator_arity(const LeanDecl *);
bool lean_saturated(const LeanDecl *, uint32_t);
LeanTerm lean_sole_constructor(LeanKernel *, const LeanDecl *rec, LeanTerm levels);
LeanTerm lean_singleton_ctor(LeanKernel *, const LeanDecl *rec, LeanTerm levels,
                             LeanTerm a, uint32_t n);
LeanTerm lean_structure_eta(LeanKernel *, LeanTerm a, LeanTerm type);
LeanTerm lean_iota_raw(LeanKernel *, const LeanDecl *rec, LeanTerm levels,
                       LeanTerm a, uint32_t arity, LeanTerm value);
LeanTerm lean_quot_raw(LeanKernel *, const LeanDecl *d, LeanTerm a, uint32_t n, LeanTerm value);
LeanTerm lean_field_raw(LeanKernel *, LeanTerm a, LeanTerm obj);
LeanTerm lean_offset_raw(LeanKernel *, LeanTerm a, LeanTerm value);
LeanTerm lean_indexed_proof_candidate(LeanKernel *, const LeanDecl *rec, LeanTerm major_type);
bool lean_field_application(LeanKernel *, const LeanDecl *d, uint32_t n);
LeanTerm lean_suspended_head_ex(LeanKernel *, LeanTerm start, bool full, bool reuse_one);
bool lean_observe_image(LeanKernel *, LeanTerm call, LeanTerm value, LeanTerm target);

/* Scheduling hints inspect syntax. They cannot establish a judgment. */
bool lean_blocked_case(LeanKernel *, LeanTerm, const LeanDecl *, LeanTerm,
                       const LeanDecl *, LeanTerm);
bool lean_preferred(LeanKernel *, const LeanDecl *, LeanTerm, const LeanDecl *, LeanTerm);

/* Canonical context strengthening (TypedDefEq.weakN): peel unused inner
 * binders so open terms share typing, WHNF and conversion caches across
 * all nested binder depths. */
bool lean_can_strengthen(const LeanKernel *);
uint32_t lean_unused_prefix_1(LeanKernel *, LeanTerm);
uint32_t lean_unused_prefix_2(LeanKernel *, LeanTerm, LeanTerm);
LeanTerm lean_ancestor_ctx(const LeanKernel *, LeanTerm g, uint32_t d);
LeanTerm lean_unshift_hint(LeanKernel *, LeanTerm term, uint32_t d, bool *verified);
LeanTerm lean_unshift(LeanKernel *, LeanTerm term, uint32_t d);
LeanProof lean_weaken_typing_n(LeanKernel *, LeanTerm g, LeanTerm a, LeanProof p0, uint32_t d);
LeanProof lean_weaken_conv_n(LeanKernel *, LeanTerm g, LeanTerm a, LeanTerm b, LeanProof eq0, uint32_t d);
LeanProof lean_mk_spine_prop_irrel(LeanKernel *, LeanTerm g, LeanTerm lx, LeanTerm rx,
                                   LeanTerm prefix_term, LeanProof prefix_proof,
                                   const LeanComparedEdge *edges, unsigned count);

#endif
