/* Search for a proof that two terms are equal. The conversion algorithm
 * lives once in lean_conv_core.inc; this file supplies the De Bruijn L_SCOPE
 * evidence adapter (emitting LeanProof steps checked by lean_evidence.c and
 * exported to MM0) together with proof-irrelevance and byte-array observation
 * image helpers. */
#include "lean_conv_pred.h"
#include "native/mam/cetta_mam_context_strengthen.h"
#include "native/mam/cetta_mam_irrelevant_args.h"

#define PROVE(why,g,a,b,...) lean_issue(k,(LeanStep){why,0,g,a,b,{__VA_ARGS__}})

typedef struct {
    LeanKernel *k;
    LeanTerm g;
} EvConvCtx;

static LeanProof extend_path(LeanKernel *k, LeanProof path, LeanProof step) {
    return path ? lean_trans(k, path, step) : step;
}

static LeanProof meet(LeanKernel *k, LeanProof l, LeanProof eq, LeanProof r) {
    if (!eq) return 0;
    eq = extend_path(k, l, eq);
    return r ? lean_trans(k, eq, lean_symm(k, r)) : eq;
}

/* A repeated neutral application can be much deeper than the source.
 * Peel the common function in a loop and record its argument conversions
 * inside out. This also handles terms exposed one beta step at a time. */
static LeanProof neutral_chain(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    typedef struct { LeanTerm a, b; LeanProof l, r; } Frame;
    Frame *frames = NULL;
    size_t size = 0, capacity = 0;
    LeanTerm fn = first(k, a);
    LeanProof common = lean_refl(k, g, fn);
    while (common && a != b && tag(k, a) == L_APP && tag(k, b) == L_APP &&
           first(k, a) == fn && first(k, b) == fn) {
        LeanTerm x = second(k, a), y = second(k, b);
        LeanProof l = lean_whnf(k, g, x), r = lean_whnf(k, g, y);
        if (!l || !r || !lean_reserve(k, (void **)&frames, &capacity, size + 1, sizeof(Frame))) {
            free(frames);
            return 0;
        }
        LeanTerm u = result(k, l), v = result(k, r);
        bool deeper = u == v || (tag(k, u) == L_APP && tag(k, v) == L_APP &&
                                 first(k, u) == fn && first(k, v) == fn);
        frames[size++] = (Frame){a, b, deeper ? l : 0, deeper ? r : 0};
        a = deeper ? u : x;
        b = deeper ? v : y;
        if (!deeper) break;
    }
    LeanProof p = size ? lean_compare(k, g, a, b) : 0;
    while (p && size) {
        Frame frame = frames[--size];
        if (frame.l) p = lean_trans(k, frame.l, lean_trans(k, p, lean_symm(k, frame.r)));
        if (p) p = lean_mk_app_eq(k, g, frame.a, frame.b, common, p);
    }
    free(frames);
    return p;
}

static bool compared_call(void *view, uint64_t key, CettaMamApplication *app) {
    LeanKernel *k = view;
    TcLeadingItems edge = tc_leading_items(k->terms, (LeanTerm)key);
    *app = (CettaMamApplication){edge.first, edge.second};
    return true;
}

static void compared_edge(void *edges, unsigned i, uint64_t a, uint64_t b, bool different) {
    ((LeanComparedEdge *)edges)[i] = (LeanComparedEdge){(LeanTerm)a, (LeanTerm)b, 0, different};
}

static LeanProof lean_proof_equality_ex(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b,
                                        bool *a_is_proof_out) {
#ifndef LEAN_AUDIT_LCF
    if (lean_place_active(k) && k->verdict_only && k->graph.support_only && !k->trace &&
        !k->retain_equations && !k->checking_equations && !k->expanding && !k->graph.replay) {
        LeanTerm type = lean_place_infer_in_scope(k, g, a);
        if (!type || tag(k, type) == L_SORT) return 0;
        LeanTerm level = 0;
        if (!lean_place_form_in_scope(k, g, type, &level) || !lean_level_eq(k, level, k->zero))
            return 0;
        if (a_is_proof_out) *a_is_proof_out = true;
        LeanTerm btype = lean_place_infer_in_scope(k, g, b);
        if (!btype) return 0;
        if (type != btype && !lean_compare(k, g, type, btype)) return 0;
        return lean_mk_place_irrel(k, g, a, b);
    }
#endif
    LeanProof p = lean_infer(k, g, a);
    if (!p || tag(k, result(k, p)) == L_SORT) return 0;
    LeanTerm type = result(k, p);
    LeanProof prop = lean_expose(k, lean_infer(k, g, type), L_SORT);
    if (!prop || !lean_level_eq(k, first(k, result(k, prop)), k->zero)) return 0;
    if (a_is_proof_out) *a_is_proof_out = true;
    if (result(k, prop) != k->prop)
        prop = lean_cast(k, prop, lean_compare(k, g, result(k, prop), k->prop));
    LeanProof q = lean_infer(k, g, b);
    if (!q || !prop) return 0;
    LeanProof eq = lean_compare(k, g, type, result(k, q));
    return eq ? lean_mk_irrel(k, g, a, b, p, q, eq, prop) : 0;
}

LeanProof lean_proof_equality(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    return lean_proof_equality_ex(k, g, a, b, NULL);
}

static LeanTerm known_type(const LeanKernel *k, LeanTerm g, LeanTerm a) {
    if (!a) return 0;
    LeanProof p = lean_memo_get(k, &k->graph.inferred, lean_key(g, a));
    if (!p && g != k->nil && lean_is_closed(k, a))
        p = lean_memo_get(k, &k->graph.inferred, lean_key(k->nil, a));
    if (p) return result(k, p);
#ifndef LEAN_AUDIT_LCF
    if (k->verdict_only && k->graph.support_only)
        return lean_place_known_type(k, g, a);
#endif
    return 0;
}

static void record_proof_conflict(LeanKernel *k, LeanTerm g, LeanTerm type,
                                  LeanTerm other_term, LeanTerm *conflict) {
    if (!conflict || !type || !k->graph.blocked.used) return;
    LeanTerm other = known_type(k, g, other_term);
    if (!other) return;
    LeanTerm bg = (g != k->nil && lean_is_closed(k, type) && lean_is_closed(k, other)) ? k->nil : g;
    *conflict = tc_triple_get(&k->graph.blocked, bg, type, other);
    if (!*conflict && bg != g) *conflict = tc_triple_get(&k->graph.blocked, g, type, other);
}

/* Has this term been typed by a proposition? Two proofs agree exactly
 * when their propositions do, so nothing is left to learn from the
 * proofs after that comparison. */
static bool ev_is_known_proof(EvConvCtx ctx, LeanTerm a, LeanTerm b, LeanTerm *conflict) {
    LeanKernel *k = ctx.k;
    LeanTerm g = ctx.g, type = known_type(k, g, a), sort = known_type(k, g, type);
    if (sort && tag(k, sort) != L_SORT) sort = result(k, lean_whnf(k, g, sort));
    bool prop = sort && tag(k, sort) == L_SORT && lean_level_eq(k, first(k, sort), k->zero);
    if (!prop && type && !sort && lean_place_active(k))
        prop = lean_head_visibly_prop(k, type);
    if (!prop) return false;
    record_proof_conflict(k, g, type, b, conflict);
    return true;
}

static inline void ev_proof_conflict(EvConvCtx ctx, LeanTerm a, LeanTerm b, LeanTerm *conflict) {
    LeanTerm type = known_type(ctx.k, ctx.g, a);
    record_proof_conflict(ctx.k, ctx.g, type, b, conflict);
}

/* A visible redex can discard what it is applied to. Make the step first,
 * unless the redex has been typed before. */
static bool ev_untyped_redex(EvConvCtx ctx, const LeanEndpoint *e) {
    LeanKernel *k = ctx.k;
    if (e->op != L_LET && (e->op != L_LAM || !e->arity)) return false;
    LeanTerm a = e->term, g = ctx.g;
    if (tc_locally_closed(k->terms, a) == TC_DECIDED_ADMITTED) g = k->nil;
    return !known_type(k, g, a) && !lean_memo_get(k, &k->graph.reusable, a);
}

/* Write a term in the form that a rule gives it: a literal as the
 * constructors it stands for, a function as a lambda over its argument,
 * a record as the constructor at its projections. */
static LeanProof expansion(LeanKernel *k, LeanTerm g, LeanTerm a, LeanJustification step) {
    if (step == LE_LITERAL) return lean_computation(k, LE_LITERAL, g, a, 0, 0);
    LeanProof p = lean_expose(k, lean_infer(k, g, a), step == LE_ETA ? L_PI : L_NONE);
    if (!p) return 0;
    if (step == LE_STRUCT) return lean_computation(k, LE_STRUCT, g, a, p, 0);
    LeanTerm body = app(k, lift(k, a, 1), var(k, 0));
    return PROVE(LE_ETA, g, a, lam(k, domain(k, result(k, p)), body), p);
}

static LeanProof local_value(LeanKernel *k, LeanTerm g, LeanTerm a) {
    return tag(k, a) == L_VAR || tag(k, a) == L_LET ? lean_head_step(k, g, a, false, NULL) : 0;
}

static LeanProof ev_offset(EvConvCtx ctx, LeanTerm a, LeanTerm b) {
    LeanKernel *k = ctx.k;
    if (!lean_is_addition(k, a) || lean_same_offset(k, a, b)) return 0;
    if (lean_arg(k, a, 1) != b && !(lean_is_addition(k, b) && first(k, a) != first(k, b))) {
        const LeanDecl *h = lean_root_decl(k, b);
        if (!h || h->name != k->nat_succ) return 0;
    }
    LeanProof p = lean_whnf(k, ctx.g, second(k, a));
    return p ? lean_computation(k, LE_OFFSET, ctx.g, a, p, 0) : 0;
}

/* Congruence of corresponding projections asks about the very two
 * records we just expanded. Likewise, congruence of two functions
 * applied to a fresh argument asks about the functions one binder down.
 * Keep just that question open, in either order. */
typedef struct LeanExpansion {
    LeanTerm context, left, right;
    struct LeanExpansion *parent;
} LeanExpansion;

bool lean_expanding(LeanKernel *k, LeanTerm g, LeanTerm x, LeanTerm y) {
    for (const LeanExpansion *e = k->expanding; e; e = e->parent) {
        if (tag(k, x) != tag(k, e->left) && tag(k, x) != tag(k, e->right)) continue;
        /* A later field can mention an earlier field under further
         * binders. Only the same pair weakened along this very prefix
         * would ask the parent again. */
        LeanTerm prefix = g;
        uint32_t depth = 0;
        while (prefix != e->context && tag(k, prefix) == L_SCOPE) {
            if (!lean_tick(k)) return true;
            prefix = first(k, prefix);
            ++depth;
        }
        if (prefix != e->context) continue;
        LeanTerm l = depth ? lift(k, e->left, depth) : e->left;
        LeanTerm r = depth ? lift(k, e->right, depth) : e->right;
        if ((x == l && y == r) || (x == r && y == l)) return true;
    }
    return false;
}

/* Eta exposes both projections. The first can change only by its
 * checked encoding equation. The second remains the original proof
 * at the first (left) projection, the domain used by application
 * congruence. A name or the literal's spelling proves no equation. */
static LeanProof text_constructor(LeanKernel *k, LeanTerm src) {
    if (!k->version->has_byte_arrays || tag(k, src) != L_STRING) return 0;
    LeanTerm g = k->nil;
    const LeanDecl *sg = lean_find(k, k->string), *ba = lean_find(k, k->byte_array);
    unsigned need = LEAN_ETA | LEAN_PROJECTIONS;
    if (!sg || sg->kind != LD_FAMILY || sg->params != g || sg->num_params ||
        sg->indices || sg->nested || sg->recursive || width(k, sg->members) != 1 ||
        part(k, sg->members, 0) != k->string || (sg->features & need) != need ||
        !ba || ba->kind != LD_FAMILY || (ba->features & need) != need) return 0;
    LeanTerm pred = lean_suffix(k, k->byte_array, "IsValidUTF8");
    LeanTerm pack = lean_suffix(k, k->string, "ofByteArray");
    const LeanDecl *valid = lean_find(k, pred), *ctor = lean_find(k, pack);
    LeanTerm bytes = mono(k, k->byte_array), text = mono(k, k->string);
    LeanTerm type = pi(k, bytes, pi(k, app(k, mono(k, pred), var(k, 0)), text));
    if (!valid || valid->params != g || valid->type != pi(k, bytes, k->prop) ||
        !ctor || ctor->kind != LD_CTOR || ctor->family != k->string || ctor->num_params ||
        ctor->fields != 2 || ctor->params != g || ctor->type != type) return 0;
    LeanProof eta = expansion(k, g, src, LE_STRUCT);
    if (!eta) return 0;
    LeanTerm head = mono(k, pack), a = projection(k, k->string, 0, src);
    LeanTerm b = projection(k, k->string, 1, src), row = result(k, eta);
    if (row != app(k, app(k, head, a), b) || !lean_has_type(k, g, row, text)) return 0;
    LeanProof field = lean_whnf(k, g, a);
    const LeanStep *read = lean_step(k, field);
    if (!read || read->why != LE_FIELD || !(read->directions & LE_FORWARD)) return 0;
    LeanTerm payload = read->b;
    if (!payload || tag(k, payload) != L_BYTES || !lean_has_type(k, g, payload, bytes)) return 0;
    LeanTerm prefix = app(k, head, payload);
    LeanProof first_arg = lean_mk_app_eq(k, g, first(k, row), prefix, lean_refl(k, g, head), field);
    if (!first_arg) return 0;
    LeanProof both = lean_mk_app_eq(k, g, row, app(k, prefix, b), first_arg, lean_refl(k, g, b));
    return both ? lean_trans(k, eta, both) : 0;
}

/* The requested closed argument can occur under several binders.
 * Rebuild only changed paths, never a body of a declaration. Each
 * entry records a conversion in the actual context, or zero for an
 * unchanged node. The traversal owns the memo for one proof graph. */
typedef struct {
    LeanTerm target;
    LeanProof witness;
    TcTermMemo paths;
} Image;

static bool image_at(LeanKernel *k, Image *r, LeanTerm g, LeanTerm t, unsigned depth, LeanProof *out) {
    *out = 0;
    if (t == r->target) {
        if (!r->witness) r->witness = text_constructor(k, t);
        if (!r->witness) return false;
        *out = g == k->nil ? r->witness : lean_mk_weaken(k, g, r->witness, true);
        return *out != 0;
    }
    LeanTag op = tag(k, t);
    if (op != L_APP && op != L_LAM) return true;
    if (depth >= 128 || r->paths.used >= 1024 || !lean_tick(k)) return false;
    uint64_t key = lean_key(g, t);
    uint32_t got = tc_memo_get(&r->paths, key);
    if (got) {
        *out = got - 1;
        return true;
    }
    LeanTerm f = first(k, t), x = op == L_APP ? second(k, t) : body_of(k, t);
    LeanTerm h = op == L_APP ? g : extend(k, g, f);
    LeanProof p = 0, q = 0;
    if ((op == L_APP && !image_at(k, r, g, f, depth + 1, &p)) ||
        !image_at(k, r, h, x, depth + 1, &q)) return false;
    if (p || q) {
        if (!p) p = lean_refl(k, g, f);
        if (!q) q = lean_refl(k, h, x);
        if (!p || !q) return false;
        LeanTerm u = result(k, p), v = result(k, q);
        *out = op == L_APP ? lean_mk_app_eq(k, g, t, app(k, u, v), p, q)
                           : lean_mk_binder_eq(k, LE_LAM, g, t, lam(k, u, v), p, q);
        if (!*out) return false;
    }
    return tc_memo_put(&r->paths, key, *out + 1);
}

static LeanProof observe_image(LeanKernel *k, LeanTerm call, LeanTerm value, LeanTerm target) {
    uint64_t cap = UINT64_C(6250000);
    uint64_t allowance = k->remaining == UINT64_MAX ? cap : (k->remaining / 8 < cap ? k->remaining / 8 : cap);
    if (allowance < k->attempt || !lean_is_closed(k, call)) return 0;
    LeanAttempt trial = lean_begin_attempt(k, allowance);
    Image r = {.target = target};
    LeanProof p = 0;
    bool ok = image_at(k, &r, k->nil, call, 0, &p);
    free(r.paths.slots);
    LeanTerm image = ok && p ? lean_converted(k, p, k->nil, call) : 0;
    LeanProof q = image ? lean_observation(k, k->nil, image, value) : 0;
    LeanProof out = q ? lean_trans(k, p, q) : 0;
    lean_take_observation_request(k);
    k->observed = 0;
    return lean_end_attempt(k, trial) ? 0 : out;
}

bool lean_observe_image(LeanKernel *k, LeanTerm call, LeanTerm value, LeanTerm target) {
    return observe_image(k, call, value, target) != 0;
}

/* ---- Evidence Adapter for lean_conv_core.inc ---------------------------- */

static inline LeanTerm ev_var_domain(EvConvCtx ctx, LeanTerm raw) {
    LeanKernel *k = ctx.k;
    if (tag(k, raw) != L_VAR) return 0;
    uint32_t i = index_of(k, first(k, raw));
    LeanTerm g = ctx.g;
    while (i && tag(k, g) == L_SCOPE) { g = first(k, g); --i; }
    return (!i && tag(k, g) == L_SCOPE) ? second(k, g) : 0;
}

static inline int ev_single_valued_local(EvConvCtx ctx, LeanTerm head, uint32_t extra) {
    LeanKernel *k = ctx.k;
    if (tag(k, head) != L_VAR) return -1;
    uint32_t i = index_of(k, first(k, head));
    if (i < extra) return 0;
    LeanTerm g = ctx.g;
    for (i -= extra; i && tag(k, g) == L_SCOPE; --i) g = first(k, g);
    return (!i && tag(k, g) == L_SCOPE && third(k, g)) ? 1 : 0;
}

static inline bool ev_is_unit_self(EvConvCtx ctx, LeanTerm a, LeanTerm b, LeanTerm type) {
    LeanKernel *k = ctx.k;
    LeanTerm g = ctx.g, outer = first(k, g);
    return a == var(k, 1) && b == var(k, 0) && tag(k, outer) == L_SCOPE &&
           type == lift(k, second(k, outer), 2) &&
           g == extend_twice(k, first(k, outer), second(k, outer));
}

static inline LeanProof ev_meet_equal(EvConvCtx ctx, LeanProof l, LeanProof r, LeanTerm a) {
    LeanKernel *k = ctx.k;
    LeanTerm g = ctx.g;
    if ((l || r) && lean_compact_search(k) &&
        (!l || lean_step_in_ctx(k, lean_step(k, l), g)) &&
        (!r || lean_step_in_ctx(k, lean_step(k, r), g))) {
        if (!r) return l;
        LeanProof back = lean_symm(k, r);
        return l ? lean_trans(k, l, back) : back;
    }
    return meet(k, l, lean_refl(k, g, a), r);
}

static bool ev_mid_cache(EvConvCtx ctx, LeanProof l, LeanProof r,
                         LeanTerm a, LeanTerm b, LeanProof *res_out, LeanTerm *residual) {
    LeanKernel *k = ctx.k;
    if ((!l && !r) || k->expanding || k->trace) return false;
    LeanTerm g = ctx.g;
    LeanTerm at = g != k->nil && lean_fuse_closed_weaken(k) &&
                  lean_is_closed(k, a) && lean_is_closed(k, b) ? k->nil : g;
    LeanProof met = lean_triple_get(k, &k->graph.compared, at, a, b);
    if (!met) met = lean_symm(k, lean_triple_get(k, &k->graph.compared, at, b, a));
    if (met) { *res_out = meet(k, l, met, r); return true; }
    if (k->graph.blocked.used) {
        LeanTerm no = tc_triple_get(&k->graph.blocked, at, a, b);
        if (!no) no = tc_triple_get(&k->graph.blocked, at, b, a);
        if (no) { if (residual) *residual = no; *res_out = 0; return true; }
    }
    if (at != k->nil && lean_can_strengthen(k)) {
        uint64_t decl_work = k->work - k->graph.history->work_before;
        CettaMamStrengthenMode smode = cetta_mam_strengthen_mode(
            (CettaMamStrengthenPolicy){2048, 32768}, decl_work);
        if (smode != CETTA_MAM_STRENGTHEN_SKIP) {
            uint32_t d = lean_unused_prefix_2(k, a, b);
            if (d) {
                LeanTerm g0 = lean_ancestor_ctx(k, at, d);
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
                            LeanProof eq = lean_weaken_conv_n(k, at, a, b, eq0, d);
                            if (eq) { *res_out = meet(k, l, eq, r); return true; }
                        } else {
                            if (!k->status && residual) *residual = LEAN_TUPLE(k, a, b);
                            *res_out = 0;
                            return true;
                        }
                    }
                }
            }
        }
    }
    return false;
}

static inline LeanProof ev_binder_eq(EvConvCtx ctx, LeanTag op, LeanTerm a, LeanTerm b) {
    LeanKernel *k = ctx.k;
    LeanTerm x = first(k, a), y = first(k, b);
    LeanProof d = lean_compare(k, ctx.g, x, y);
    if (!d) return 0;
    LeanProof body = lean_compare(k, extend(k, ctx.g, x), body_of(k, a), body_of(k, b));
    if (!body) return 0;
    return lean_mk_binder_eq(k, op == L_LAM ? LE_LAM : LE_PI, ctx.g, a, b, d, body);
}

static inline void ev_spine_begin(EvConvCtx ctx, uint32_t m, LeanTerm a, LeanTerm b,
                                  LeanProof *head_res, LeanSpineScope *scope,
                                  bool *grouped, bool *ready) {
    LeanKernel *k = ctx.k;
    *scope = lean_spine_scope(k);
    *grouped = m && m <= LEAN_SPINE && lean_compact_search(k);
    if (a == b) *head_res = *grouped ? 0 : lean_refl(k, ctx.g, a);
    *ready = (*head_res != 0) || (*grouped && a == b);
}

static LeanProof ev_spine_finish(EvConvCtx ctx, LeanSpineScope scope, bool grouped,
                                 uint64_t pmask, LeanTerm a, LeanProof p,
                                 LeanComparedEdge *spine, uint32_t m, bool ready) {
    LeanKernel *k = ctx.k;
    LeanTerm g = ctx.g;
    if (!ready) return 0;
    /* Pass 2: once head and all non-Prop arguments agree, discharge Prop
     * arguments by dependent spine proof irrelevance (with lean_compare
     * fallback if support exceeds 61 bits). */
    if (pmask) {
        for (uint32_t j = m; ready && j; --j) {
            LeanComparedEdge *t = &spine[j - 1];
            if (!t->open) continue;
            LeanTerm lx = second(k, t->left), rx = second(k, t->right);
            LeanProof q = lean_mk_spine_prop_irrel(k, g, lx, rx, a, p, spine, m);
            if (!q && !k->status) q = lean_compare(k, g, lx, rx);
            if (!q) { ready = false; break; }
            t->proof = q;
            t->open = false;
        }
    }
    if (!ready) return 0;
    if (grouped) return lean_mk_spine_eq(k, g, scope, p, spine, m);
    while (p && m) {
        LeanComparedEdge t = spine[--m];
        LeanTerm lx = second(k, t.left), rx = second(k, t.right);
        LeanProof q = t.proof ? t.proof
                              : (lx == rx ? lean_refl(k, g, lx) : lean_compare(k, g, lx, rx));
        p = q ? lean_mk_app_eq(k, g, t.left, t.right, p, q) : 0;
    }
    return p;
}

static inline LeanProof ev_delta_meet(EvConvCtx ctx, LeanTerm a, LeanTerm b) {
    LeanProof l = lean_mk_delta(ctx.k, ctx.g, a);
    LeanProof r = l ? lean_mk_delta(ctx.k, ctx.g, b) : 0;
    return l && r ? lean_trans(ctx.k, l, lean_symm(ctx.k, r)) : 0;
}

static inline LeanProof ev_delta_left(EvConvCtx ctx, LeanTerm a, LeanProof p) {
    LeanProof delta = lean_mk_delta(ctx.k, ctx.g, a);
    return delta ? lean_trans(ctx.k, delta, p) : 0;
}

static inline LeanProof ev_delta_right(EvConvCtx ctx, LeanTerm b, LeanProof p) {
    LeanProof delta = lean_mk_delta(ctx.k, ctx.g, b);
    return delta ? lean_trans(ctx.k, p, lean_symm(ctx.k, delta)) : 0;
}

static LeanProof ev_common_chain(EvConvCtx ctx, LeanTerm a, LeanTerm b, LeanTerm la, LeanTerm rb) {
    LeanKernel *k = ctx.k;
    LeanAttempt att = lean_begin_attempt(k, k->attempt);
    LeanTerm x = la, y = rb;
    LeanTerm xs[32], ys[32];
    unsigned steps = 0;
    bool hit = false;
    while (x && y && steps < 32 && lean_tick(k)) {
        const LeanDecl *next = lean_root_decl(k, x);
        if (!lean_is_def(next) || next != lean_root_decl(k, y)) break;
        xs[steps] = x; ys[steps] = y;
        x = lean_unfold(k, x);
        y = lean_unfold(k, y);
        ++steps;
        if (x && x == y) { hit = true; break; }
    }
    LeanProof out = 0;
    if (hit && !k->status) {
        LeanProof l = lean_mk_delta(k, ctx.g, a);
        LeanProof r = lean_mk_delta(k, ctx.g, b);
        for (unsigned i = 0; l && r && i < steps; ++i) {
            l = extend_path(k, l, lean_mk_delta(k, ctx.g, xs[i]));
            r = extend_path(k, r, lean_mk_delta(k, ctx.g, ys[i]));
        }
        if (l && r && result(k, l) == result(k, r))
            out = lean_trans(k, l, lean_symm(k, r));
    } else if (steps == 32 && x && y && !k->status) {
        LeanProof l = lean_mk_delta(k, ctx.g, a);
        LeanProof r = lean_mk_delta(k, ctx.g, b);
        for (unsigned i = 0; l && r && i < steps; ++i) {
            l = extend_path(k, l, lean_mk_delta(k, ctx.g, xs[i]));
            r = extend_path(k, r, lean_mk_delta(k, ctx.g, ys[i]));
        }
        while (l && r && lean_tick(k)) {
            LeanTerm cx = result(k, l), cy = result(k, r);
            const LeanDecl *next = lean_root_decl(k, cx);
            if (!lean_is_def(next) || next != lean_root_decl(k, cy)) break;
            l = extend_path(k, l, lean_mk_delta(k, ctx.g, cx));
            r = extend_path(k, r, lean_mk_delta(k, ctx.g, cy));
            if (l && r && result(k, l) == result(k, r)) {
                out = lean_trans(k, l, lean_symm(k, r));
                break;
            }
        }
    }
    return lean_end_attempt(k, att) ? 0 : out;
}

static inline LeanProof ev_observe(EvConvCtx ctx, LeanTerm call, LeanTerm val, bool *obs_root) {
    *obs_root = (ctx.g == ctx.k->nil);
    return lean_observation(ctx.k, ctx.g, call, val);
}

static inline LeanProof ev_expand_term(EvConvCtx ctx, LeanTerm a, bool is_lit, bool is_eta) {
    LeanJustification step = is_lit ? LE_LITERAL : (is_eta ? LE_ETA : LE_STRUCT);
    return expansion(ctx.k, ctx.g, a, step);
}

static inline void ev_expand_push(EvConvCtx ctx, LeanExpansion *frame, LeanTerm a, LeanTerm b) {
    *frame = (LeanExpansion){ctx.g, a, b, ctx.k->expanding};
    ctx.k->expanding = frame;
}

static inline void ev_expand_pop(EvConvCtx ctx, LeanExpansion *frame) {
    ctx.k->expanding = frame->parent;
}

static LeanProof ev_unit_check(EvConvCtx ctx, LeanTerm a, LeanTerm b, LeanProof p) {
    LeanKernel *k = ctx.k;
    LeanTerm g = ctx.g, type = result(k, p);
    LeanTerm outer = tc_locally_closed(k->terms, type) == TC_DECIDED_ADMITTED ? k->nil : g;
    LeanProof same = lean_compare(k, extend_twice(k, outer, type), var(k, 1), var(k, 0));
    if (!same) return 0;
    LeanProof q = lean_check(k, g, b, type);
    return q ? PROVE(LE_UNIQUE, g, a, b, p, q, same) : 0;
}

static inline void ev_set_residual(LeanKernel *k, LeanTerm *residual, LeanTerm conflict,
                                   bool moved, LeanTerm a, LeanTerm b) {
    if (!residual) return;
    if (conflict) *residual = conflict;
    else if (!k->status && moved) *residual = LEAN_TUPLE(k, a, b);
}

#define CONV_CTX                      EvConvCtx
#define CONV_RES                      LeanProof
#define CONV_STEP                     LeanProof
#define CONV_EDGE                     LeanComparedEdge
#define CONV_SCOPE                    LeanSpineScope
#define CONV_EXP_FRAME                LeanExpansion
#define CONV_TYPE_RES                 LeanProof
#define CONV_FN(name)                 ev_##name
#define CONV_OK(r)                    ((r) != 0)
#define CONV_FAIL                     0
#define CONV_STEP_OK(s)               ((s) != 0)
#define CONV_STEP_TERM(k, s)          result((k), (s))
#define CONV_TYPE_OK(t)               ((t) != 0)
#define CONV_TYPE_TERM(k, t)          result((k), (t))
#define CONV_ALIVE(ctx)               ((void)(ctx), true)
#define CONV_AT_ROOT(ctx)             ((ctx).g == (ctx).k->nil)
#define CONV_EXPANDING(ctx)           ((ctx).k->expanding != NULL)
#define CONV_USE_PMASK(ctx)           lean_compact_search((ctx).k)
#define CONV_IS_IMMUTABLE_LOCAL(c, h) (tag((c).k, (h)) == L_VAR && \
                                       !lean_lookup((c).k, (c).g, index_of((c).k, first((c).k, (h))), true))
#define CONV_VAR_DOMAIN(c, raw)       ev_var_domain((c), (raw))
#define CONV_UNTYPED_REDEX(c, ep)     ev_untyped_redex((c), (ep))
#define CONV_SINGLE_VALUED_LOCAL(c, h, ex) ev_single_valued_local((c), (h), (ex))
#define CONV_IS_UNIT_SELF(c, a, b, t) ev_is_unit_self((c), (a), (b), (t))
#define CONV_COMPARE(c, a, b)         lean_compare((c).k, (c).g, (a), (b))
#define CONV_RECORD_MISMATCH(c, a, b) lean_compare((c).k, (c).g, (a), (b))
#define CONV_NEED_BLOCKED(c)          ((void)(c), true)
#define CONV_REFL(c, a)               lean_refl((c).k, (c).g, (a))
#define CONV_SYMM(c, r)               lean_symm((c).k, (r))
#define CONV_TRANS_STEP(c, s, r)      lean_trans((c).k, (s), (r))
#define CONV_STEP_TO_RES(c, s)        ((void)(c), (s))
#define CONV_FINISH(c, l, m, r)       meet((c).k, (l), (m), (r))
#define CONV_EXTEND(c, p, s)          extend_path((c).k, (p), (s))
#define CONV_MEET_EQUAL(c, l, r, a)   ev_meet_equal((c), (l), (r), (a))
#define CONV_MID_CACHE(c, l, r, a, b, o, res) ev_mid_cache((c), (l), (r), (a), (b), (o), (res))
#define CONV_SORT_EQ(c, a, b)         lean_mk_sort_eq((c).k, (c).g, (a), (b))
#define CONV_CONST_EQ(c, a, b)        lean_mk_const_eq((c).k, (c).g, (a), (b))
#define CONV_VAR_EQ(c, a, b)          ((a) == (b) ? lean_refl((c).k, (c).g, (a)) : 0)
#define CONV_APP_EQ(c, a, b, f, x)    lean_mk_app_eq((c).k, (c).g, (a), (b), (f), (x))
#define CONV_PROJ_EQ(c, a, b, o)      lean_mk_proj_eq((c).k, (c).g, (a), (b), (o))
#define CONV_BINDER_EQ(c, op, a, b)   ev_binder_eq((c), (op), (a), (b))
#define CONV_NEUTRAL_CHAIN(c, a, b)   neutral_chain((c).k, (c).g, (a), (b))
#define CONV_CALL_READ                compared_call
#define CONV_CALL_SAVE                compared_edge
#define CONV_SPINE_BEGIN(c, m, a, b, hr, sc, gr, rd) \
    ev_spine_begin((c), (m), (a), (b), (hr), (sc), (gr), (rd))
#define CONV_EDGE_SET(edge, q)        ((edge).proof = (q))
#define CONV_SPINE_FINISH(c, sc, gr, pm, a, hr, sp, m, rd) \
    ev_spine_finish((c), (sc), (gr), (pm), (a), (hr), (sp), (m), (rd))
#define CONV_UNFOLD_TERM(c, a)        lean_unfold((c).k, (a))
#define CONV_DELTA_STEP(c, a)         lean_mk_delta((c).k, (c).g, (a))
#define CONV_DELTA_RES(c, a)          lean_mk_delta((c).k, (c).g, (a))
#define CONV_DELTA_MEET(c, a, b)      ev_delta_meet((c), (a), (b))
#define CONV_DELTA_LEFT(c, a, p)      ev_delta_left((c), (a), (p))
#define CONV_DELTA_RIGHT(c, b, p)     ev_delta_right((c), (b), (p))
#define CONV_PROJ_ABBREV_HIT(c, a, b, fa) ((void)(fa), ev_delta_meet((c), (a), (b)))
#define CONV_COMMON_CHAIN(c, a, b, la, rb) ev_common_chain((c), (a), (b), (la), (rb))
#define CONV_LOCAL_VALUE(c, x)        local_value((c).k, (c).g, (x))
#define CONV_STEP_ENDPOINT(c, ep, u)  lean_step_endpoint((c).k, (c).g, (ep), (u))
#define CONV_HEAD_STEP(c, a, u)       lean_head_step((c).k, (c).g, (a), (u), NULL)
#define CONV_WHNF(c, a)               lean_whnf((c).k, (c).g, (a))
#define CONV_OBSERVE(c, cl, v, rt)    ev_observe((c), (cl), (v), (rt))
#define CONV_OBSERVE_IMAGE(c, cl, v, t) observe_image((c).k, (cl), (v), (t))
#define CONV_PROOF_EQ(c, a, b, ap)    lean_proof_equality_ex((c).k, (c).g, (a), (b), (ap))
#define CONV_PROOF_CONFLICT(c, a, b, cf) ev_proof_conflict((c), (a), (b), (cf))
#define CONV_IS_KNOWN_PROOF(c, a, b, cf) ev_is_known_proof((c), (a), (b), (cf))
#define CONV_OFFSET(c, a, b)          ev_offset((c), (a), (b))
#define CONV_BLOCKED_CASE(c, f, a, h, b) lean_blocked_case((c).k, (c).g, (f), (a), (h), (b))
#define CONV_EXPAND_TERM(c, a, lit, eta) ev_expand_term((c), (a), (lit), (eta))
#define CONV_EXPAND_PUSH(c, fr, a, b) ev_expand_push((c), (fr), (a), (b))
#define CONV_EXPAND_POP(c, fr)        ev_expand_pop((c), (fr))
#define CONV_INFER_WHNF(c, a)         lean_expose((c).k, lean_infer((c).k, (c).g, (a)), L_NONE)
#define CONV_UNIT_CHECK(c, a, b, tr)  ev_unit_check((c), (a), (b), (tr))
#define CONV_SET_RESIDUAL(k, res, cf, mv, a, b) \
    ev_set_residual((k), (res), (cf), (mv), (a), (b))

#include "lean_conv_core.inc"

LeanProof lean_conversion(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b, LeanTerm *residual) {
    EvConvCtx ctx = {k, g};
    return ev_search_loop(ctx, a, b, residual);
}
