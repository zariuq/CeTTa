/* A proof-producing evaluator. Inference synthesizes a type. Checking
 * fits that type to an expected one, exposing only a demanded head.
 * The evaluator can choose how to find a conversion. lean_issue checks
 * the resulting evidence before a parent can use it. */
#include "lean_operations.h"
#include "native/mam/cetta_mam_context_strengthen.h"

#define PROVE(why,g,a,b,...) lean_issue(k,(LeanStep){why,0,g,a,b,{__VA_ARGS__}})

static LeanProof formation(LeanKernel *, LeanTerm, LeanTerm);

LeanProof lean_cast(LeanKernel *k, LeanProof p, LeanProof eq) {
    if (!p || !eq) return 0;
    LeanStep h = *lean_step(k, p);
    const LeanStep *sq = lean_step(k, eq);
    LeanTerm type = sq->b;
    if (h.b == type) return p;
    if (sq->directions & LE_FORWARD)
        return lean_mk_conv(k, p, eq, 0);
    LeanTerm ctx = h.context != k->nil ? h.context : sq->context;
    LeanProof formed = formation(k, ctx, type);
    return formed ? lean_mk_conv(k, p, eq, formed) : 0;
}

static LeanProof check_lambda(LeanKernel *, LeanTerm, LeanTerm, LeanTerm, const LeanFilling *, unsigned);
static LeanProof infer_fresh(LeanKernel *, LeanTerm, LeanTerm, bool);

LeanProof lean_check(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm expected) {
    return lean_check_domain(k, g, a, expected, NULL, 0);
}

typedef struct {
    LeanKernel *k;
    LeanTerm g, a, expected;
    const LeanFilling *filling;
    unsigned depth;
    LeanProof out;
} CheckDomainHop;

static void check_domain_hop_run(void *ctx) {
    CheckDomainHop *h = (CheckDomainHop *)ctx;
    h->out = lean_check_domain(h->k, h->g, h->a, h->expected, h->filling, h->depth);
}

LeanProof lean_check_domain(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm expected,
                            const LeanFilling *filling, unsigned depth) {
    if (lean_stack_low(k)) {
        CheckDomainHop hop = {k, g, a, expected, filling, depth, 0};
        return lean_stack_hop(k, check_domain_hop_run, &hop) ? hop.out : 0;
    }
    LeanTypingLookup lookup = filling && !depth ? lean_filling_lookup(filling) : (LeanTypingLookup){0};
    if (tag(k, a) == L_LAM && tag(k, expected) == L_PI &&
        domain(k, a) == domain(k, expected) && k->graph.history &&
        k->graph.history->active && !k->expanding && !k->graph.replay) {
        LeanProof exact = check_lambda(k, g, a, expected, filling, depth);
        if (exact || k->status) return exact;
        /* Checking the lambda may have added a typing to this graph. */
        lookup.context = 0;
    }
    LeanProof p;
    if (lookup.context) {
        if (!a || !lean_tick(k)) return 0;
        p = lookup.answer ? lookup.answer : infer_fresh(k, lookup.context, a, lean_fuse_closed_weaken(k));
    } else p = lean_infer(k, g, a);
    if (!p || !expected) return 0;
    LeanTerm type = result(k, p);
    if (type == expected) return p;
    LeanProof eq = lean_compare(k, g, type, expected);
    if (filling && eq && !(lean_step(k, eq)->directions & LE_FORWARD)) {
        LeanProof cast = lean_filled_cast(k, g, p, eq, filling, depth);
        if (cast || k->status) return cast;
    }
    return lean_cast(k, p, eq);
}

/* L_NONE means expose the head without demanding a particular form. */
LeanProof lean_expose(LeanKernel *k, LeanProof p, LeanTag want) {
    if (!p) return 0;
    LeanStep h = *lean_step(k, p);
    if (want != L_NONE && tag(k, h.b) == want) return p;
    LeanProof eq = lean_whnf(k, h.context, h.b);
    if (!eq || (want != L_NONE && tag(k, result(k, eq)) != want)) return 0;
    return lean_cast(k, p, eq);
}

static LeanProof formation(LeanKernel *k, LeanTerm g, LeanTerm a) {
    return lean_expose(k, lean_infer(k, g, a), L_SORT);
}

/* A visible telescope can supply several domains before the remaining
 * type is needed. Open each domain in the preceding arguments and the
 * result in all of them. Stop at a shared prefix or a change of scope. */
static void infer_app_fail(LeanKernel *k, LeanTerm g, LeanTerm term, unsigned count) {
    if (!k->status && count) lean_infer(k, g, first(k, term));
}

static LeanProof infer_application(LeanKernel *k, LeanTerm g, LeanTerm a) {
    /* Explicit work, receipts and explanations keep
     * the original proof boundaries. Every group uses the same rule. */
    unsigned limit = !k->group_products ? LEAN_ARGUMENTS :
        k->retain_history && !k->trace ? LEAN_SPINE : LEAN_OBSERVED_SPINE;
    return lean_build_application(k, g, a, limit, lean_check, infer_app_fail);
}

static LeanProof infer_projection(LeanKernel *k, LeanTerm g, LeanTerm a, LeanProof p, LeanProof q) {
    LeanTerm obj = third(k, a);
    if (!p || !q) return 0;
    LeanTerm type = result(k, p);
    LeanProof r = 0, prior = 0;
    bool proof = lean_gives_proofs_only(k, first(k, result(k, q)));
    uint32_t dep = UINT32_MAX;
    LeanTerm field = lean_field_type(k, obj, type, first(k, a), index_of(k, second(k, a)),
                                     proof ? &dep : NULL);
    if (!field) return 0;
    if (proof) {
        if (dep != UINT32_MAX) {
            prior = lean_infer(k, g, projection(k, first(k, a), dep, obj));
            if (!prior) return 0;
        }
        r = lean_check(k, g, field, k->prop);
        if (!r) return 0;
    }
    return PROVE(LT_PROJ, g, a, field, p, q, r, prior);
}

const LeanDecl *lean_reference(LeanKernel *k, LeanTerm name) {
    const LeanDecl *d = lean_find(k, name);
    if (!d && lean_quotient_name(k, name)) lean_fail(k, LEAN_REFUSE, "missing Quot declaration");
    if (d && d->hidden) k->hidden = true;
    return d;
}

static LeanProof synthesize(LeanKernel *k, LeanTerm g, LeanTerm a) {
    LeanTag op = tag(k, a);
    switch (op) {
    case L_VAR: return lean_mk_var(k, g, a);
    case L_SORT: return lean_mk_sort(k, g, a);
    case L_CONST: return lean_mk_const(k, g, a);
    case L_APP:
        return infer_application(k, g, a);
    case L_PI: case L_LAM: {
        LeanTerm x = first(k, a);
        LeanProof dom = formation(k, g, x);
        if (!dom) return 0;
        LeanProof body = lean_infer(k, extend(k, g, x), body_of(k, a));
        if (!body) return 0;
        if (op == L_LAM)
            return lean_mk_lam(k, g, a, dom, body);
        body = lean_expose(k, body, L_SORT);
        return body ? lean_mk_pi(k, g, a, dom, body) : 0;
    }
    case L_LET: {
        LeanTerm x = first(k, a), y = second(k, a);
        LeanProof dom = formation(k, g, x);
        if (!dom) return 0;
        LeanProof value = lean_check(k, g, y, x);
        if (!value) return 0;
        LeanProof body = lean_infer(k, define_local(k, g, x, y), body_of(k, a));
        if (!body) return 0;
        return lean_mk_let(k, g, a, dom, value, body);
    }
    case L_PROJ: {
        LeanProof p = lean_expose(k, lean_infer(k, g, third(k, a)), L_NONE);
        return p ? infer_projection(k, g, a, p, formation(k, g, result(k, p))) : 0;
    }
    case L_NAT: case L_STRING: case L_BYTES:
        return lean_mk_literal(k, g, a);
    default: return 0;
    }
}

typedef struct {
    LeanKernel *k;
    LeanTerm g, a;
    LeanProof out;
} InferHop;

static void infer_hop_run(void *ctx) {
    InferHop *h = (InferHop *)ctx;
    h->out = lean_infer(h->k, h->g, h->a);
}

LeanProof lean_infer(LeanKernel *k, LeanTerm g, LeanTerm a) {
    if (!a || !lean_tick(k)) return 0;
    if (lean_stack_low(k)) {
        InferHop hop = {k, g, a, 0};
        return lean_stack_hop(k, infer_hop_run, &hop) ? hop.out : 0;
    }
    LeanTypingLookup lookup = lean_lookup_typing(k, g, a);
    return lookup.answer ? lookup.answer : infer_fresh(k, lookup.context, a, lean_fuse_closed_weaken(k));
}

static LeanProof infer_fresh(LeanKernel *k, LeanTerm g, LeanTerm a, bool fuse) {
    LeanProof p = 0;
    if (g != k->nil && !fuse && lean_is_closed(k, a)) {
        LeanProof root = lean_infer(k, k->nil, a);
        p = root ? lean_mk_weaken(k, g, root, false) : 0;
    } else {
        if (g != k->nil && tag(k, a) != L_VAR) p = lean_reuse_typing(k, g, a);
        if (!p) p = synthesize(k, g, a);
    }
    if (p) lean_remember_typing(k, g, a, p);
    return p;
}

/* For a visible product using exactly the lambda domain, the ordinary
 * abstraction rule can check the body directly in that context. */
static LeanProof check_lambda(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm expected,
                              const LeanFilling *filling, unsigned depth) {
    LeanProof known = lean_memo_get(k, &k->graph.inferred, lean_key(g, a));
    if (known) return result(k, known) == expected ? known : 0;
    if (g != k->nil && tc_locally_closed(k->terms, a) == TC_DECIDED_ADMITTED) return 0;
    if (!lean_tick(k)) return 0;
    LeanTerm dom = domain(k, a);
    LeanProof domain_ok = formation(k, g, dom);
    if (!domain_ok) return 0;
    LeanTerm inner = extend(k, g, dom), body = body_of(k, a);
    if (!inner || !body) return 0;
    LeanProof value = lean_check_domain(k, inner, body, body_of(k, expected),
                                        depth < LEAN_SPINE ? filling : NULL, depth + 1);
    if (!value) return 0;
    LeanProof out = lean_mk_lam_at(k, g, a, domain_ok, value, expected);
    /* A converted body suffices for checking. Only a synthesized
     * body supplies the usual result of inference for this lambda. */
    LeanTerm body_g = (lean_fuse_closed_weaken(k) && lean_is_closed(k, body)) ? k->nil : inner;
    if (out && lean_memo_get(k, &k->graph.inferred, lean_key(body_g, body)) == value) {
        if (!lean_remember_typing(k, g, a, out)) return 0;
    }
    return out;
}

LeanProof lean_encoding_proof(LeanKernel *k, LeanTerm src) {
    LeanTerm from, to;
    return lean_encoding_check(k, src, &from, &to) ? lean_compare(k, k->nil, from, to) : 0;
}

LeanProof lean_computation(LeanKernel *k, LeanJustification step,
                             LeanTerm g, LeanTerm a, LeanProof p, LeanProof q) {
    if (step == LE_FIELD && !q) q = lean_encoding_proof(k, result(k, p));
    return lean_mk_computation(k, step, g, a, p, q);
}

/* The constructor without fields that takes the place of the major
 * premise. Its universes are those of the call, without the motive's. */
LeanTerm lean_sole_constructor(LeanKernel *k, const LeanDecl *rec, LeanTerm levels) {
    const LeanDecl *ctor = lean_find(k, rec->rules[0].constructor);
    if (!ctor) return 0;
    uint32_t size = width(k, levels), count = width(k, ctor->params);
    if (size < count) return 0;
    LeanTerm *ls = count ? malloc(count * sizeof(*ls)) : NULL;
    if (count && !ls) { lean_fail(k, LEAN_RESOURCE, "constructor parameters"); return 0; }
    for (uint32_t j = 0; j < count; ++j) ls[j] = part(k, levels, size - count + j);
    LeanTerm out = constant(k, ctor->name, lean_vector(k, ls, count));
    free(ls);
    return out;
}

/* A closed operand uses its empty-context witness at every demand
 * site, including the test before a suspended reduction. */
static inline uint64_t demand_key(LeanKernel *k, LeanTerm g, LeanTerm t) {
    if (g != k->nil && lean_fuse_closed_weaken(k) && lean_is_closed(k, t)) g = k->nil;
    return lean_key(g, t);
}

typedef struct {
    LeanTerm src[4];
    LeanProof val[4];
    uint8_t next;
} EvRedRecent;

typedef struct {
    LeanKernel *k;
    LeanTerm g;
    EvRedRecent *recent;
} EvRedCtx;

static LeanProof request_head_ctx(EvRedCtx, LeanTerm, bool, LeanTerm *, const LeanEndpoint *);

static LeanProof ev_red_demand_head(EvRedCtx ctx, LeanTerm t, LeanTerm *force) {
    if (!force) return lean_whnf(ctx.k, ctx.g, t);
    if (ctx.recent) {
        for (unsigned i = 0u; i < 4u; ++i)
            if (ctx.recent->src[i] == t) return ctx.recent->val[i];
    }
    LeanProof p = lean_memo_get(ctx.k, &ctx.k->graph.weak, demand_key(ctx.k, ctx.g, t));
    if (!p && !*force) *force = t;
    return p;
}

uint32_t lean_eliminator_arity(const LeanDecl *d) {
    if (!d) return 0;
    if (d->kind == LD_REC) return d->num_params + d->motives + d->minors + d->indices + 1;
    if (d->kind == LD_QUOT && d->ordinal == 2) return 6;
    if (d->kind == LD_QUOT && d->ordinal == 3) return 5;
    return 0;
}

bool lean_saturated(const LeanDecl *d, uint32_t n) {
    return n && n == lean_eliminator_arity(d);
}

/* Every member of a block has the same result universe, including
 * specialized nested containers. The motive level, when present,
 * precedes the levels of the block. */
LeanTerm lean_major_level(LeanKernel *k, const LeanDecl *rec, LeanTerm levels) {
    const LeanDecl *family = rec->kind == LD_REC ? lean_find(k, part(k, rec->members, 0)) : NULL;
    uint32_t n = family ? width(k, family->params) : 0, size = width(k, levels);
    if (!family || size < n) return 0;
    LeanTerm local[8] = {0}, *ls = n <= 8 ? local : malloc(n * sizeof(*ls));
    if (!ls) { lean_fail(k, LEAN_RESOURCE, "universe arguments"); return 0; }
    for (uint32_t j = 0; j < n; ++j) ls[j] = part(k, levels, size - n + j);
    LeanTerm level = lean_instantiate(k, family->level, family->params, lean_vector(k, ls, n));
    if (ls != local) free(ls);
    return level;
}

bool lean_eliminates_proof(LeanKernel *k, const LeanDecl *rec, LeanTerm levels) {
    LeanTerm level = lean_major_level(k, rec, levels);
    return level && lean_level_eq(k, level, k->zero);
}

/* The recursor belongs to its mutual block, but may be for a nested
 * container declared much earlier. The extra universe belongs to the
 * motive, so compare against the block's parameters, not the container's. */
bool lean_record_elimination(LeanKernel *k, const LeanDecl *rec, LeanTerm levels) {
    const LeanDecl *major = lean_find(k, rec->family);
    if (!major || !(major->features & LEAN_ETA)) return false;
    switch (k->version->record_elimination) {
    case LEAN_RECORD_DATA_OR_LARGE:
        if (!lean_eliminates_proof(k, rec, levels)) return true;
        /* In a proof-valued record, the typed projection check and
         * record eta can still supply an explicit constructor. */
        /* fall through */
    case LEAN_RECORD_LARGE: {
        const LeanDecl *first_family = lean_find(k, part(k, rec->members, 0));
        return first_family && width(k, rec->params) > width(k, first_family->params);
    }
    case LEAN_RECORD_DECLARED: return major->features & LEAN_LARGE;
    }
    return false;
}

/* Reduce one redex on the spine and put back every pending argument.
 * Normalizing a partially applied field first would unfold the operation
 * before its actual arguments become visible, for example HPow.hPow. */
static LeanProof under_application(EvRedCtx ctx, LeanTerm a, bool unfold,
                                   LeanTerm *force, uint32_t n, uint32_t arity) {
    LeanKernel *k = ctx.k;
    LeanTerm g = ctx.g;
    if (n <= arity) return 0;
    uint32_t pending = n - arity;
    LeanTerm local[16], *spine = pending <= 16 ? local : malloc(pending * sizeof(*spine));
    if (!spine) { lean_fail(k, LEAN_RESOURCE, "application spine"); return 0; }
    for (uint32_t j = pending; j; --j) {
        spine[j-1] = a;
        a = first(k, a);
    }
    LeanProof p = request_head_ctx(ctx, a, unfold, force, NULL);
    if (result(k, p) == a) p = 0;
    for (uint32_t j = 0; p && j < pending; ++j) {
        LeanTerm x = second(k, spine[j]);
        LeanProof q = lean_refl(k, g, x);
        p = q ? lean_mk_app_eq(k, g, spine[j], app(k, result(k, p), x), p, q) : 0;
    }
    if (spine != local) free(spine);
    return p;
}

/* ---- Evidence-Mode Adapter for lean_red_core.inc ------------------------ */

static inline LeanProof ev_red_observed_nat(EvRedCtx ctx, LeanTerm v) {
    LeanTerm n = lean_observed_number(ctx.k, ctx.g, v);
    return n ? lean_observation(ctx.k, ctx.g, v, n) : 0;
}

static inline LeanTerm ev_red_infer_whnf(EvRedCtx ctx, LeanTerm a) {
    LeanProof typed = lean_expose(ctx.k, lean_infer(ctx.k, ctx.g, a), L_NONE);
    return typed ? result(ctx.k, typed) : 0;
}

static inline LeanProof ev_red_struct_eta(EvRedCtx ctx, LeanTerm major) {
    LeanProof ty = lean_expose(ctx.k, lean_infer(ctx.k, ctx.g, major), L_NONE);
    return ty ? lean_computation(ctx.k, LE_STRUCT, ctx.g, major, ty, 0) : 0;
}

static inline LeanProof ev_red_proj_cong(EvRedCtx ctx, LeanTerm a, LeanProof p) {
    LeanKernel *k = ctx.k;
    LeanTerm out = LEAN_NODE(k, L_PROJ, first(k, a), second(k, a), result(k, p));
    return lean_mk_proj_eq(k, ctx.g, a, out, p);
}

static inline LeanProof ev_red_proj_field(EvRedCtx ctx, LeanTerm a, LeanProof p) {
    LeanKernel *k = ctx.k;
    LeanProof step = lean_computation(k, LE_FIELD, ctx.g, a, p, 0);
    if (step || result(k, p) == third(k, a)) return step;
    return ev_red_proj_cong(ctx, a, p);
}

static inline LeanProof ev_red_whnf_tail_get(EvRedCtx ctx, LeanTerm t) {
    LeanKernel *k = ctx.k;
    LeanProof tail = lean_memo_get(k, &k->graph.weak, lean_key(ctx.g, t));
    if (!tail && ctx.g != k->nil && lean_fuse_closed_weaken(k) && lean_is_closed(k, t))
        tail = lean_memo_get(k, &k->graph.weak, lean_key(k->nil, t));
    return tail;
}

static inline bool ev_red_whnf_cache_put(EvRedCtx ctx, LeanTerm src, LeanProof p) {
    LeanKernel *k = ctx.k;
    if (k->expanding) k->graph.weak_dirty = true;
    return lean_memo_put(k, &k->graph.weak, lean_key(ctx.g, src), p);
}

#define RED_CTX                         EvRedCtx
#define RED_RECENT                      EvRedRecent
#define RED_STEP                        LeanProof
#define RED_FN(name)                    ev_red_##name
#define RED_OK(s)                       ((s) != 0)
#define RED_ALIVE(c)                    ((void)(c), true)
#define RED_TERM(k, s)                  result((k), (s))
#define RED_REFL(c, t)                  lean_refl((c).k, (c).g, (t))
#define RED_TRANS(c, p, q)              lean_trans((c).k, (p), (q))
#define RED_DEMAND_HEAD(c, t, f)        ev_red_demand_head((c), (t), (f))
#define RED_WHNF(c, t)                  lean_whnf((c).k, (c).g, (t))
#define RED_UNFOLD_LITERAL(c, lit)      lean_computation((c).k, LE_LITERAL, (c).g, (lit), 0, 0)
#define RED_OBSERVED_NAT(c, v)          ev_red_observed_nat((c), (v))
#define RED_COMPUTE_NAT(c, a, x, y, n)  ((void)(n), lean_computation((c).k, LE_COMPUTE, (c).g, (a), (x), (y)))
#define RED_OFFSET(c, a, y)             lean_computation((c).k, LE_OFFSET, (c).g, (a), (y), 0)
#define RED_IS_VAR_NODE(c, t)           (tag((c).k, (t)) == L_VAR)
#define RED_PROOF_EQ(c, a, b)           lean_proof_equality((c).k, (c).g, (a), (b))
#define RED_INFER_WHNF(c, a)            ev_red_infer_whnf((c), (a))
#define RED_RECURSOR_APPLY(c, q, d, ls, a, n, p) \
    ((void)(d), (void)(ls), (void)(n), lean_computation((c).k, (q) ? LE_QUOT : LE_IOTA, (c).g, (a), (p), 0))
#define RED_STRUCT_ETA(c, m)            ev_red_struct_eta((c), (m))
#define RED_TRY_FVAR(c, a, out)         ((void)(c), (void)(a), (void)(out), false)
#define RED_LOOKUP_VAR(c, a)            lean_mk_lookup((c).k, (c).g, (a))
#define RED_ZETA(c, a)                  lean_mk_zeta((c).k, (c).g, (a))
#define RED_DELTA(c, a)                 lean_mk_delta((c).k, (c).g, (a))
#define RED_BETA(c, a)                  lean_mk_beta((c).k, (c).g, (a))
#define RED_WHNF_CACHED(c, t)           (lean_memo_get((c).k, &(c).k->graph.weak, demand_key((c).k, (c).g, (t))) != 0)
#define RED_PROJ_DELAYED_OK(c, obj, u)  ((void)(u), !RED_WHNF_CACHED((c), (obj)))
#define RED_DELAYED(c, a, full)         lean_suspended_contraction_mode((c).k, (c).g, (a), (full))
#define RED_PROJ_LITERAL(c, a, p)       lean_computation((c).k, LE_FIELD, (c).g, (a), (p), 0)
#define RED_PROJ_CONG(c, a, p)          ev_red_proj_cong((c), (a), (p))
#define RED_PROJ_FIELD(c, a, p)         ev_red_proj_field((c), (a), (p))
#define RED_UNDER_APP(c, a, u, f, fc, n, ar) \
    ((void)(fc), under_application((c), (a), (u), (f), (n), (ar)))
#define RED_HEAD_STEP_FORCING(c, t, f)  request_head_ctx((c), (t), true, (f), NULL)
#define RED_CLOSED_DEMAND_SHORTCUT(c, n) \
    ((c).g != (c).k->nil && tc_locally_closed((c).k->terms, (n)) == TC_DECIDED_ADMITTED)
#define RED_IS_WHNF_TERMINAL(c, t)      ((void)(c), (void)(t), false)
#define RED_WHNF_TAIL_GET(c, t)         ev_red_whnf_tail_get((c), (t))
#define RED_WHNF_CACHE_PUT(c, s, p)     ev_red_whnf_cache_put((c), (s), (p))

#include "lean_red_core.inc"

LeanProof lean_field_head(LeanKernel *k, LeanTerm g, LeanTerm term, LeanTerm *force) {
    return ev_red_field_head((EvRedCtx){k, g, NULL}, term, force);
}

/* Only reuse a successful transition issued by this proof graph.
 * Re-read the complete question from the checked step. A blocked or
 * exhausted search never grants a negative lookup. A proof replay
 * checks each premise directly and cannot use this table. */
static LeanProof request_head_ctx(EvRedCtx ctx, LeanTerm a, bool unfold,
                                  LeanTerm *force, const LeanEndpoint *view) {
    LeanKernel *k = ctx.k;
    LeanTerm g = ctx.g;
    if (!a || !lean_tick(k)) return 0;
    if (!k->retain_history || !k->group_products || k->graph.replay || k->retain_equations ||
        (force && *force))
        return ev_red_head_step(ctx, a, unfold, force, force != NULL, false, view);
    LeanGraph *graph = &k->graph;
    LeanPositiveHistory *h = graph->history;
    if (!h) return ev_red_head_step(ctx, a, unfold, force, force != NULL, false, view);
    uint32_t key = (a ^ (g * 0x9e3779b9u)) & (LEAN_POSITIVE_SLOTS - 1);
    LeanTransition *slot = h->transitions + key;
    if (slot->stamp == graph->stamp && slot->unfold == unfold && slot->forcing == (force != NULL)) {
        const LeanStep *step = lean_step(k, slot->id);
        if (step && step->context == g && step->a == a &&
            (slot->id > h->before || (h->active && (!slot->hidden || k->hidden))))
            return slot->id;
    }
    bool delayed = h->active && !k->expanding && !k->trace;
    LeanProof p = ev_red_head_step(ctx, a, unfold, force, force != NULL, delayed, view);
    if (p && !k->status && (!force || !*force))
        *slot = (LeanTransition){graph->stamp, p, unfold, force != NULL, k->hidden};
    return p;
}

LeanProof lean_head_step(LeanKernel *k, LeanTerm g, LeanTerm a, bool unfold, LeanTerm *force) {
    return request_head_ctx((EvRedCtx){k, g, NULL}, a, unfold, force, NULL);
}

LeanProof lean_step_endpoint(LeanKernel *k, LeanTerm g, const LeanEndpoint *e, bool unfold) {
    /* Before unfolding only an eliminator can step at a constant
     * head. Charge the ordinary head question in either case. */
    if (!unfold && e->op == L_CONST && lean_compact_search(k) &&
        (!e->decl || (e->decl->kind != LD_REC && e->decl->kind != LD_QUOT))) {
        lean_tick(k);
        return 0;
    }
    return request_head_ctx((EvRedCtx){k, g, NULL}, e->term, unfold, NULL, e);
}

LeanProof lean_whnf(LeanKernel *k, LeanTerm g, LeanTerm a) {
    if (!lean_tick(k)) return 0;
    bool fuse = lean_fuse_closed_weaken(k);
    if (g != k->nil && fuse && lean_is_closed(k, a))
        g = k->nil;
    uint64_t key = lean_key(g, a);
    LeanProof cached = lean_memo_get(k, &k->graph.weak, key);
    if (cached) return cached;
    uint64_t trunc0 = k->attempt_truncations;
    LeanProof proof = 0;
    if (g != k->nil && !fuse && lean_is_closed(k, a)) {
        LeanProof p = lean_whnf(k, k->nil, a);
        if (!p) return 0;
        proof = result(k, p) == a ? lean_refl(k, g, a) : lean_mk_weaken(k, g, p, true);
    } else {
        proof = ev_red_head_closure((EvRedCtx){k, g, NULL}, a);
    }
    if (proof && !k->status && (!k->attempts || k->attempt_truncations == trunc0)) {
        if (k->expanding) k->graph.weak_dirty = true;
        lean_memo_put(k, &k->graph.weak, key, proof);
    }
    return proof;
}



bool lean_data_family(LeanKernel *k, const LeanDecl *family) {
    return family && family->kind == LD_FAMILY && lean_level_positive(k, family->level);
}

/* A call can return one of its arguments, or what a branch returns. */
static bool argument_of(LeanKernel *k, LeanTerm arg, LeanTerm t) {
    bool closed = tc_locally_closed(k->terms, arg) == TC_DECIDED_ADMITTED;
    for (;;) {
        TcLeadingItems fields = tc_leading_items(k->terms, t);
        if (fields.label != k->tags[L_APP]) break;
        LeanTerm x = fields.second;
        while (closed && tag(k, x) == L_LAM) x = body_of(k, x);
        if (x == arg) return true;
        t = fields.first;
    }
    return false;
}

bool lean_preferred(LeanKernel *k, const LeanDecl *f, LeanTerm a, const LeanDecl *h, LeanTerm b) {
    if (!f || f->kind != LD_DEF) return false;
    if (!h || h->kind != LD_DEF || argument_of(k, b, a)) return true;
    if (argument_of(k, a, b)) return false;
    if (!!f->arithmetic != !!h->arithmetic) return !f->arithmetic;
    return f->height >= h->height;
}

/* A primitive equality on variables is already neutral. An opposing
 * Boolean elimination could expose that same equality if a branch
 * were selected. First ask for the discriminant by need, to avoid
 * materializing both sides of a long, open fold. */
bool lean_blocked_case(LeanKernel *k, LeanTerm g, const LeanDecl *f, LeanTerm a,
                         const LeanDecl *h, LeanTerm b) {
    if (!f || f->arithmetic != BEQ || !h || h->kind != LD_REC || h->family != k->boolean ||
        tag(k, a) != L_APP || tag(k, second(k, a)) != L_VAR ||
        lean_lookup(k, g, index_of(k, first(k, second(k, a))), true)) return false;
    uint32_t n;
    lean_spine(k, b, &n);
    if (!lean_saturated(h, n)) return false;
    return !lean_decides_bool(k, g, second(k, b));
}

typedef struct {
    LeanKernel *k;
    LeanTerm g, a, b;
    LeanProof out;
} CompareHop;

static void compare_hop_run(void *ctx) {
    CompareHop *h = (CompareHop *)ctx;
    h->out = lean_compare(h->k, h->g, h->a, h->b);
}

LeanProof lean_compare(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    if (!a || !b || !lean_tick(k)) return 0;
    if (lean_stack_low(k)) {
        CompareHop hop = {k, g, a, b, 0};
        return lean_stack_hop(k, compare_hop_run, &hop) ? hop.out : 0;
    }
    bool fuse = lean_fuse_closed_weaken(k);
    if (g != k->nil && fuse &&
        lean_is_closed(k, a) && lean_is_closed(k, b))
        g = k->nil;
    if (a == b) return lean_refl(k, g, a);
    LeanProof found = lean_triple_get(k, &k->graph.compared, g, a, b);
    if (found) return found;
    if (k->expanding && lean_expanding(k, g, a, b)) return 0;
    if (k->retain_history && !k->trace && !k->expanding) {
        LeanProof reverse = g == k->nil && lean_compact_search(k) ?
            lean_triple_get(k, &k->graph.compared, g, b, a) :
            lean_memo_get(k, &k->graph.reusable, lean_key(b, a));
        const LeanStep *prior = lean_step(k, reverse);
        if (prior && prior->why >= LE_REFL && prior->a == b && prior->b == a) {
            if (prior->context != g) reverse = lean_reuse_conversion(k, g, b, a);
            if (reverse && (found = lean_symm(k, reverse))) {
                lean_triple_put(k, &k->graph.compared, g, a, b, found);
                return found;
            }
        }
    }
    /* A failure holds for the pair, whichever side is named first. */
    if (k->graph.blocked.used && (tc_triple_get(&k->graph.blocked, g, a, b) ||
                                  tc_triple_get(&k->graph.blocked, g, b, a))) return 0;
    uint64_t spent = 0;
    if (k->graph.unfinished.used) {
        uint64_t s1 = tc_triple_get(&k->graph.unfinished, g, a, b);
        uint64_t s2 = tc_triple_get(&k->graph.unfinished, g, b, a);
        spent = s1 > s2 ? s1 : s2;
    }
    /* A bounded attempt already paused on this pair. Only a
     * checked discrepancy can close it without a longer attempt. */
    if (spent && !k->attempts && g == k->nil) {
        LeanTerm gap = lean_factor_conflict(k, a, b);
        if (gap) {
            lean_triple_put_raw(k, &k->graph.blocked, g, a, b, gap);
            return 0;
        }
    }
    uint64_t start = k->work;
    uint64_t trunc0 = k->attempt_truncations;
    if (k->attempts && spent > k->remaining / 2u) {
        lean_give_up(k, LEAN_SPENT, "work");
        return 0;
    }
    if (g != k->nil && lean_can_strengthen(k)) {
        uint64_t decl_work = k->work - k->graph.history->work_before;
        CettaMamStrengthenMode smode = cetta_mam_strengthen_mode(
            (CettaMamStrengthenPolicy){2048, 32768}, decl_work);
        if (smode != CETTA_MAM_STRENGTHEN_SKIP) {
            uint32_t d = lean_unused_prefix_2(k, a, b);
            if (d) {
                LeanTerm g0 = lean_ancestor_ctx(k, g, d);
                if (g0) {
                    LeanTerm a0 = 0, b0 = 0;
                    if (smode == CETTA_MAM_STRENGTHEN_FULL_UNSHIFT) {
                        a0 = lean_unshift(k, a, d);
                        b0 = a0 ? lean_unshift(k, b, d) : 0;
                    } else {
                        bool va = false, vb = false;
                        LeanTerm ha = lean_unshift_hint(k, a, d, &va);
                        LeanTerm hb = ha ? lean_unshift_hint(k, b, d, &vb) : 0;
                        if (hb && (va || lift(k, ha, d) == a) && (vb || lift(k, hb, d) == b)) {
                            a0 = ha;
                            b0 = hb;
                        }
                    }
                    if (b0) {
                        LeanProof eq0 = lean_compare(k, g0, a0, b0);
                        if (eq0) {
                            LeanProof eq = lean_weaken_conv_n(k, g, a, b, eq0, d);
                            if (eq) {
                                lean_triple_put(k, &k->graph.compared, g, a, b, eq);
                                return eq;
                            }
                        } else if (!k->status) {
                            if (!k->attempts || k->attempt_truncations == trunc0)
                                lean_triple_put_raw(k, &k->graph.blocked, g, a, b, LEAN_TUPLE(k, a, b));
                            return 0;
                        } else {
                            return 0;
                        }
                    }
                }
            }
        }
    }
    LeanTerm residual = 0;
    LeanProof eq = 0;
    if (g != k->nil && !fuse && tc_locally_closed(k->terms, a) == TC_DECIDED_ADMITTED &&
        tc_locally_closed(k->terms, b) == TC_DECIDED_ADMITTED) {
        LeanProof root = lean_compare(k, k->nil, a, b);
        eq = root ? lean_mk_weaken(k, g, root, true) : 0;
        if (!root) residual = tc_triple_get(&k->graph.blocked, k->nil, a, b);
    } else {
        eq = g == k->nil ? 0 : lean_reuse_conversion(k, g, a, b);
        if (!eq) {
            eq = lean_conversion(k, g, a, b, &residual);
            if (eq && g != k->nil) lean_memo_put(k, &k->graph.reusable, lean_key(a, b), eq);
        }
    }
    if (!k->status) {
        if (eq) {
            lean_triple_put(k, &k->graph.compared, g, a, b, eq);
        } else if (!k->expanding && (!k->attempts || k->attempt_truncations == trunc0)) {
            if (!residual) residual = LEAN_TUPLE(k, a, b);
            lean_triple_put_raw(k, &k->graph.blocked, g, a, b, residual);
        }
    } else if (k->limit == LEAN_SPENT && k->work - start > spent && k->work - start < UINT32_MAX)
        tc_triple_put(&k->graph.unfinished, g, a, b, (uint32_t)(k->work - start));
    return eq;
}
