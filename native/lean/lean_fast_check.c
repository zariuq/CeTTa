/* Split-Slab Locally-Nameless Kernel:
 * fk_infer, fk_check, fk_whnf_core, fk_whnf, fk_def_eq, fk_admit_decl,
 * fk_admit_quot, fk_install_decl + reconstructible FTT/FTC/FTO/FTR trace emission.
 *
 * Invariants:
 * 1. Persistent caches (pers_infer, pers_whnf, pers_defeq, pers_unfold) NEVER store
 *    ephemeral handles (id & FEXPR_EPH_BIT) and ONLY cache closed monomorphic terms.
 * 2. Every persistent cache slot is stamped with k->cache_epoch (incremented on rollback)
 *    and guards hidden dependencies (bit 31) so !k->hidden never reuses hidden steps.
 * 3. Per-declaration caches use monotonic k->next_fvar IDs (never reused after pop),
 *    so sibling binders with distinct types or let-values never collide. */
#include "lean_fast.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Forward helpers from lean_fast_lit.c */
bool  fk_naturals_installed(FastKernel *k);
FExpr fk_literal_type(FastKernel *k, FExpr src);
FExpr fk_literal_payload(FastKernel *k, FExpr src);
bool  fk_encoding_check(FastKernel *k, FExpr src, FExpr *from, FExpr *to);
bool  fk_natural_operation(FastKernel *k, const FastDecl *d, uint32_t n);
bool  fk_is_addition(FastKernel *k, FExpr e);
bool  fk_is_zero_numeral(const FastKernel *k, FExpr e);
bool  fk_power_nonzero(FastKernel *k, FExpr a, FExpr b);
FExpr fk_natural_reduce(FastKernel *k, FExpr src, bool expand);
void  fk_recognize_arithmetic(FastKernel *k, FastDecl *d);
void  fk_recognize_lookup(FastKernel *k, FastDecl *d);

static inline uint32_t mix32_c(uint32_t x) {
    x ^= x >> 16; x *= 0x7feb352du; x ^= x >> 15; x *= 0x846ca68bu; x ^= x >> 16;
    return x ? x : 1u;
}
static inline uint32_t pair_slot(uint32_t a, uint32_t b, uint32_t mask) {
    return mix32_c(a ^ (b * 0x9e3779b1u)) & mask;
}

#define CACHE_HIDDEN_BIT 0x80000000u

/* =========================================================================
 * 1. Spine, Level, Substitution & Family Helpers
 * ========================================================================= */

static inline FExpr e_mono(FastKernel *k, FName nm) { return fk_mk_const(k, nm, NULL, 0, 1); }
static inline FExpr e_const1(FastKernel *k, FName nm, FLevel u) { return fk_mk_const(k, nm, &u, 1, 1); }
static inline FExpr e_app2(FastKernel *k, FExpr f, FExpr a, FExpr b) {
    return fk_mk_app(k, fk_mk_app(k, f, a, 1), b, 1);
}
static inline FExpr e_app3(FastKernel *k, FExpr f, FExpr a, FExpr b, FExpr c) {
    return fk_mk_app(k, e_app2(k, f, a, b), c, 1);
}
static inline FExpr e_arrow_closed(FastKernel *k, FExpr a, FExpr b) {
    /* Both a and b have lbb == 0 (locally-nameless) */
    return fk_mk_pi(k, a, b, 1);
}

static inline FExpr get_spine(const FastKernel *k, FExpr e, uint32_t *argc) {
    uint32_t n = 0;
    while (fk_node(k, e)->tag == FE_APP) { e = fk_node(k, e)->a; ++n; }
    *argc = n;
    return e;
}

static inline void collect_args(const FastKernel *k, FExpr e, FExpr *out, uint32_t n) {
    while (n) {
        const FastExpr *nd = fk_node(k, e);
        out[--n] = nd->b;
        e = nd->a;
    }
}

static inline FExpr get_arg_r(const FastKernel *k, FExpr e, uint32_t from_right) {
    while (from_right--) e = fk_node(k, e)->a;
    return fk_node(k, e)->b;
}

static inline const FastDecl *root_decl(const FastKernel *k, FExpr e) {
    const FastExpr *nd = fk_node(k, e);
    if (nd->tag == FE_CONST) return fk_find_decl(k, nd->a);
    if (nd->tag != FE_APP) return NULL;
    uint32_t n;
    FExpr h = get_spine(k, e, &n);
    nd = fk_node(k, h);
    return nd->tag == FE_CONST ? fk_find_decl(k, nd->a) : NULL;
}

static inline const FastDecl *reference_decl(FastKernel *k, FName nm) {
    const FastDecl *d = fk_find_decl(k, nm);
    if (!d && fk_is_quot_name(k, nm)) fk_fail(k, LEAN_REFUSE, "missing Quot declaration");
    if (d && d->hidden) k->hidden = true;
    return d;
}

static inline uint32_t elim_arity(const FastDecl *d) {
    if (!d) return 0;
    if (d->kind == LD_REC) return d->num_params + d->motives + d->minors + d->indices + 1u;
    if (d->kind == LD_QUOT && d->ordinal == 2) return 6u;
    if (d->kind == LD_QUOT && d->ordinal == 3) return 5u;
    return 0;
}

bool fk_rec_computes(const FastKernel *k, const FastDecl *rec) {
    if (!rec || rec->kind != LD_REC || !rec->rule_count) return false;
    if (!k->version->declares_features) return true;
    const FastDecl *maj = fk_find_decl(k, rec->family);
    return maj && maj->kind == LD_FAMILY && (maj->features & LEAN_LARGE);
}

const FastEquation *fk_find_rec_rule(const FastDecl *rec, FName ctor) {
    for (uint32_t i = 0; i < rec->rule_count; ++i)
        if (rec->rules[i].constructor == ctor) return &rec->rules[i];
    return NULL;
}

bool fk_data_family(FastKernel *k, const FastDecl *fam) {
    return fam && fam->kind == LD_FAMILY && fk_lvl_is_pos(k, fam->level);
}

static bool gives_proofs_only(FastKernel *k, FLevel lvl) {
    return !k->version->declares_features && !fk_lvl_is_nonzero(k, lvl);
}

static bool is_projectable(FastKernel *k, const FastDecl *fam, const FastDecl *ctor,
                           const FLevel *us, uint32_t uc) {
    if (k->version->declares_features) return (fam->features & LEAN_PROJECTIONS) != 0;
    FLevel fl = fk_lvl_subst(k, fam->level, &k->fn_pool[fam->params_off], us, uc);
    if (fk_lvl_is_nonzero(k, fl)) return true;
    for (uint32_t i = 0; i < ctor->fields; ++i) {
        FLevel f = fk_lvl_subst(k, k->fl_pool[ctor->field_lvls_off + i],
                                &k->fn_pool[ctor->params_off], us, uc);
        if (!fk_lvl_eq(k, f, 0)) return false;
    }
    return true;
}

static const FastDecl *single_ctor(FastKernel *k, FExpr type, FName name, bool need_eta,
                                   FLevel *ibuf, const FLevel **out_us, uint32_t *out_uc) {
    uint32_t n;
    FExpr h = get_spine(k, type, &n);
    const FastExpr *nh = fk_node(k, h);
    if (nh->tag != FE_CONST || nh->a != name) return NULL;
    const FastDecl *d = fk_find_decl(k, name);
    if (!d || d->kind != LD_FAMILY || d->ctors_count != 1 || n != d->num_params + d->indices ||
        !(d->features & (need_eta ? LEAN_ETA : LEAN_PROJECTIONS)))
        return NULL;
    const FLevel *us = fk_const_levels(k, nh, ibuf, out_uc);
    *out_us = us;
    const FastDecl *ctor = fk_find_decl(k, k->fn_pool[d->ctors_off]);
    if (!ctor || ctor->kind != LD_CTOR || ctor->family != name ||
        *out_uc != d->params_count || *out_uc != ctor->params_count) return NULL;
    if (need_eta && !is_projectable(k, d, ctor, us, *out_uc)) return NULL;
    return ctor;
}

FExpr fk_constructor_type(FastKernel *k, FExpr type, FName name, uint32_t idx) {
    FLevel ibuf; const FLevel *us = NULL; uint32_t uc = 0;
    const FastDecl *ctor = single_ctor(k, type, name, false, &ibuf, &us, &uc);
    if (!ctor || idx >= ctor->fields) return 0;
    return uc ? fk_inst_levels(k, ctor->type, &k->fn_pool[ctor->params_off], us, uc) : ctor->type;
}

static uint32_t last_mentioned(const FastDecl *ctor, uint32_t i) {
    while (i--) {
        if (i < 64) { if ((ctor->field_uses_mask >> i) & 1u) return i; }
        else if (ctor->field_uses_ext && ctor->field_uses_ext[i]) return i;
    }
    return UINT32_MAX;
}

static FExpr field_type_of(FastKernel *k, FExpr obj, FExpr type, FName name, uint32_t idx, uint32_t *dep) {
    if (dep) *dep = UINT32_MAX;
    FExpr t = fk_constructor_type(k, type, name, idx);
    if (!t) return 0;
    const FastDecl *d = fk_find_decl(k, name);
    const FastDecl *ctor = fk_find_decl(k, k->fn_pool[d->ctors_off]);
    uint32_t params = d->num_params, n = params + idx;
    FExpr local[32], *xs = n <= 32 ? local : malloc((size_t)n * sizeof(FExpr));
    if (!xs) { fk_fail(k, LEAN_RESOURCE, "projections"); return 0; }
    for (uint32_t j = 0; j < params; ++j) xs[j] = get_arg_r(k, type, params - j - 1u + d->indices);
    for (uint32_t j = 0; j < idx; ++j) xs[params + j] = fk_mk_proj(k, name, j, obj, 1);
    for (uint32_t j = 0; j < n && fk_node(k, t)->tag == FE_PI; ++j) t = fk_node(k, t)->b;
    FExpr out = (fk_node(k, t)->tag == FE_PI) ? fk_inst_rev(k, fk_node(k, t)->a, xs, n) : 0;
    if (xs != local) free(xs);
    if (dep) *dep = last_mentioned(ctor, idx);
    return out;
}

static FExpr struct_eta_expr(FastKernel *k, FExpr a, FExpr type) {
    uint32_t n;
    FExpr h = get_spine(k, type, &n);
    const FastExpr *nh = fk_node(k, h);
    if (nh->tag != FE_CONST) return 0;
    FName nm = nh->a;
    FLevel ibuf; const FLevel *us = NULL; uint32_t uc = 0;
    const FastDecl *ctor = single_ctor(k, type, nm, true, &ibuf, &us, &uc);
    if (!ctor) return 0;
    FExpr mk = fk_mk_const(k, ctor->name, us, uc, 1);
    for (uint32_t i = n; i; --i) mk = fk_mk_app(k, mk, get_arg_r(k, type, i - 1u), 1);
    for (uint32_t i = 0; i < ctor->fields; ++i) mk = fk_mk_app(k, mk, fk_mk_proj(k, nm, i, a, 1), 1);
    return mk;
}

FLevel fk_major_level(FastKernel *k, const FastDecl *rec, const FLevel *us, uint32_t uc) {
    if (rec->kind != LD_REC || !rec->members_count) return UINT32_MAX;
    const FastDecl *fam = fk_find_decl(k, k->fn_pool[rec->members_off]);
    if (!fam || uc < fam->params_count) return UINT32_MAX;
    uint32_t n = fam->params_count;
    return n ? fk_lvl_subst(k, fam->level, &k->fn_pool[fam->params_off], us + (uc - n), n) : fam->level;
}

static bool eliminates_proof(FastKernel *k, const FastDecl *rec, const FLevel *us, uint32_t uc) {
    FLevel ml = fk_major_level(k, rec, us, uc);
    return ml != UINT32_MAX && fk_lvl_eq(k, ml, 0);
}

static bool record_elimination(FastKernel *k, const FastDecl *rec, const FLevel *us, uint32_t uc) {
    const FastDecl *maj = fk_find_decl(k, rec->family);
    if (!maj || !(maj->features & LEAN_ETA)) return false;
    switch (k->version->record_elimination) {
    case LEAN_RECORD_DATA_OR_LARGE:
        if (!eliminates_proof(k, rec, us, uc)) return true;
        /* fall through */
    case LEAN_RECORD_LARGE: {
        const FastDecl *f0 = fk_find_decl(k, k->fn_pool[rec->members_off]);
        return f0 && rec->params_count > f0->params_count;
    }
    case LEAN_RECORD_DECLARED:
        return (maj->features & LEAN_LARGE) != 0;
    }
    return false;
}

static FExpr open_lambda_prefix(FastKernel *k, FExpr body, const FExpr *args, uint32_t count) {
    uint32_t take = 0;
    while (take < count && fk_node(k, body)->tag == FE_LAM) {
        body = fk_node(k, body)->b;
        ++take;
    }
    if (take) body = fk_inst_rev(k, body, args, take);
    return fk_apply_spine(k, body, args + take, count - take, 1);
}

static FExpr open_lambda_prefix_lvl(FastKernel *k, FExpr raw, const FName *params_in,
                                    const FLevel *us_in, uint32_t uc,
                                    const FExpr *args, uint32_t argc) {
    uint32_t take = 0;
    while (take < argc && fk_node(k, raw)->tag == FE_LAM) {
        raw = fk_node(k, raw)->b;
        ++take;
    }
    FExpr body = raw;
    if (uc && (fk_node(k, raw)->flags & FE_F_HAS_PARAM)) {
        bool hot = false;
        FExpr probed = fk_inst_levels_probe(k, raw, params_in, us_in, uc, &hot);
        if (probed) {
            body = probed;
        } else {
            FLevel uloc[16];
            FLevel *us = uc <= 16 ? uloc : malloc((size_t)uc * sizeof(FLevel));
            if (uc > 16 && !us) { fk_fail(k, LEAN_RESOURCE, "unfold levels"); return 0; }
            memcpy(us, us_in, (size_t)uc * sizeof(FLevel));
            FName ploc[16];
            FName *ps = uc <= 16 ? ploc : malloc((size_t)uc * sizeof(FName));
            if (uc > 16 && !ps) { if (us != uloc) free(us); fk_fail(k, LEAN_RESOURCE, "unfold params"); return 0; }
            memcpy(ps, params_in, (size_t)uc * sizeof(FName));
            if (!hot && take && fk_node(k, raw)->lbb > 0) {
                FLevelSubst ls = {ps, us, uc};
                body = fk_inst_rev_lvl(k, raw, args, take, &ls);
                if (ps != ploc) free(ps);
                if (us != uloc) free(us);
                return body ? fk_apply_spine(k, body, args + take, argc - take, 1) : 0;
            }
            body = fk_inst_levels(k, raw, ps, us, uc);
            if (ps != ploc) free(ps);
            if (us != uloc) free(us);
        }
    }
    if (take && body) body = fk_inst_rev(k, body, args, take);
    return body ? fk_apply_spine(k, body, args + take, argc - take, 1) : 0;
}

static FExpr unfold_def_app(FastKernel *k, const FastDecl *d, const FLevel *us_in, uint32_t uc,
                            const FExpr *args, uint32_t argc) {
    if (!d || d->kind != LD_DEF || uc != d->params_count) return 0;
    if (argc >= d->lam_arity && d->lam_arity < UINT16_MAX) {
        uint32_t take = d->lam_arity;
        FExpr raw = d->lam_body;
        FExpr body = raw;
        if (uc && (fk_node(k, raw)->flags & FE_F_HAS_PARAM)) {
            bool hot = false;
            FExpr probed = fk_inst_levels_probe(k, raw, &k->fn_pool[d->params_off], us_in, uc, &hot);
            if (probed) {
                body = probed;
            } else {
                FLevel uloc[16];
                FLevel *us = uc <= 16 ? uloc : malloc((size_t)uc * sizeof(FLevel));
                if (uc > 16 && !us) { fk_fail(k, LEAN_RESOURCE, "unfold levels"); return 0; }
                memcpy(us, us_in, (size_t)uc * sizeof(FLevel));
                FName ploc[16];
                FName *ps = uc <= 16 ? ploc : malloc((size_t)uc * sizeof(FName));
                if (uc > 16 && !ps) { if (us != uloc) free(us); fk_fail(k, LEAN_RESOURCE, "unfold params"); return 0; }
                memcpy(ps, &k->fn_pool[d->params_off], (size_t)uc * sizeof(FName));
                if (!hot && take && fk_node(k, raw)->lbb > 0) {
                    FLevelSubst ls = {ps, us, uc};
                    body = fk_inst_rev_lvl(k, raw, args, take, &ls);
                    if (ps != ploc) free(ps);
                    if (us != uloc) free(us);
                    return body ? fk_apply_spine(k, body, args + take, argc - take, 1) : 0;
                }
                body = fk_inst_levels(k, raw, ps, us, uc);
                if (ps != ploc) free(ps);
                if (us != uloc) free(us);
            }
        }
        if (take && body) body = fk_inst_rev(k, body, args, take);
        return body ? fk_apply_spine(k, body, args + take, argc - take, 1) : 0;
    }
    return open_lambda_prefix_lvl(k, d->value, &k->fn_pool[d->params_off], us_in, uc, args, argc);
}

/* Multi-fvar single-pass substitution (for batched FE_LET telescope typing!) */
typedef struct {
    FastKernel     *k;
    const uint32_t *fvs;
    const FExpr    *vals;
    uint32_t        n;
    uint32_t        stamp;
} SubstFvarsCtx;

static FExpr subst_fvars_rec(SubstFvarsCtx *c, FExpr e) {
    FastKernel *k = c->k;
    const FastExpr *nd = fk_node(k, e);
    if (!(nd->flags & FE_F_HAS_FVAR)) return e;
    if (nd->tag == FE_FVAR) {
        uint32_t fv = nd->a;
        for (uint32_t i = 0; i < c->n; ++i)
            if (c->fvs[i] == fv) return c->vals[i];
        return e;
    }
    uint32_t slot = mix32_c(e ^ 0x534656u) & k->walk_memo_mask;
    if (k->walk_memo[slot].stamp == c->stamp && k->walk_memo[slot].key == e) return k->walk_memo[slot].val;
    FastExpr cp = *nd;
    FExpr out = e;
    switch ((FExprTag)cp.tag) {
    case FE_APP: {
        FExpr f = subst_fvars_rec(c, cp.a), a = subst_fvars_rec(c, cp.b);
        if (f != cp.a || a != cp.b) out = fk_mk_app(k, f, a, 1);
        break;
    }
    case FE_LAM: {
        FExpr d = subst_fvars_rec(c, cp.a), b = subst_fvars_rec(c, cp.b);
        if (d != cp.a || b != cp.b) out = fk_mk_lam(k, d, b, 1);
        break;
    }
    case FE_PI: {
        FExpr d = subst_fvars_rec(c, cp.a), b = subst_fvars_rec(c, cp.b);
        if (d != cp.a || b != cp.b) out = fk_mk_pi(k, d, b, 1);
        break;
    }
    case FE_LET: {
        FExpr t = subst_fvars_rec(c, cp.a), v = subst_fvars_rec(c, cp.b), b = subst_fvars_rec(c, cp.extra);
        if (t != cp.a || v != cp.b || b != cp.extra) out = fk_mk_let(k, t, v, b, 1);
        break;
    }
    case FE_PROJ: {
        FExpr o = subst_fvars_rec(c, cp.extra);
        if (o != cp.extra) out = fk_mk_proj(k, cp.a, cp.b, o, 1);
        break;
    }
    default: break;
    }
    k->walk_memo[slot] = (FastCache1){e, out, c->stamp, 0};
    return out;
}

static FExpr subst_fvars(FastKernel *k, FExpr e, const uint32_t *fvs, const FExpr *vals, uint32_t n) {
    if (!e || !n || !(fk_node(k, e)->flags & FE_F_HAS_FVAR)) return e;
    uint32_t stamp = ++k->walk_stamp;
    if (!stamp) { memset(k->walk_memo, 0, ((size_t)k->walk_memo_mask + 1u) * sizeof(FastCache1)); stamp = ++k->walk_stamp; }
    SubstFvarsCtx ctx = {k, fvs, vals, n, stamp};
    return subst_fvars_rec(&ctx, e);
}

/* =========================================================================
 * 2. Attempt Work Budget Helper (matches begin_attempt/end_attempt)
 * ========================================================================= */

typedef struct {
    uint64_t left, start;
    bool     limited;
} FastAttempt;

static FastAttempt begin_attempt(FastKernel *k, uint64_t size) {
    FastAttempt a = {k->remaining, k->work, size < k->remaining};
    if (a.limited) k->remaining = size;
    k->attempts += a.limited;
    return a;
}

static bool end_attempt(FastKernel *k, FastAttempt a) {
    uint64_t spent = k->work - a.start;
    k->remaining = a.left == UINT64_MAX ? UINT64_MAX : (spent < a.left ? a.left - spent : 0);
    k->attempts -= a.limited;
    if (k->status != LEAN_RESOURCE || !k->remaining ||
        !(k->limit == LEAN_TOO_LARGE || (k->limit == LEAN_SPENT && a.limited))) return false;
    k->eph_dedup_limit = (k->eph_dedup_mask + 1u) >> 1;
    k->status = LEAN_ACCEPT;
    k->reason = NULL;
    k->limit = LEAN_NO_LIMIT;
    ++k->attempt_truncations;
    k->observed = 0;
    return true;
}

/* =========================================================================
 * 3. Weak-Head Normal Form: 1-Step fk_head_step + Heap-Iterative fk_whnf
 *    (Exact lean_eval.c head_step + lean_head_closure semantics; zero C-stack
 *    recursion on deep Nat.pred^N / List folds / nested projections!)
 * ========================================================================= */

typedef struct {
    FExpr   need;
    FExpr   fk[2], fv[2];
    uint8_t n;
} FastForceCtx;

static FExpr reveal_theorem(FastKernel *k, FExpr e) {
    if (!k->version->reveals_theorems) return 0;
    uint32_t n;
    FExpr h = get_spine(k, e, &n);
    FastExpr nhv = *fk_node(k, h);
    if (nhv.tag != FE_CONST) return 0;
    const FastDecl *d = fk_find_decl(k, nhv.a);
    FLevel ibuf; uint32_t uc = 0;
    const FLevel *us = fk_const_levels(k, &nhv, &ibuf, &uc);
    if (!d || d->kind != LD_THM || uc != d->params_count) return 0;
    if (!d->value) { fk_fail(k, LEAN_DECLINE, "released theorem body"); return 0; }
    if (!n) return uc ? fk_inst_levels(k, d->value, &k->fn_pool[d->params_off], us, uc) : d->value;
    FExpr local[32] = {0}, *args = n <= 32 ? local : malloc((size_t)n * sizeof(FExpr));
    if (!args) { fk_fail(k, LEAN_RESOURCE, "reveal"); return 0; }
    collect_args(k, e, args, n);
    FExpr out = open_lambda_prefix_lvl(k, d->value, &k->fn_pool[d->params_off], us, uc, args, n);
    if (args != local) free(args);
    return out;
}

static FExpr ctor_form(FastKernel *k, FExpr t) {
    uint8_t tg = fk_node(k, t)->tag;
    return (tg == FE_NAT || tg == FE_STR || tg == FE_BYTES) ? fk_natural_reduce(k, t, true) : t;
}

static FExpr try_iota_step(FastKernel *k, const FastDecl *rec, const FLevel *us, uint32_t uc,
                           const FExpr *args, uint32_t arity, FExpr val) {
    uint32_t fixed = rec->num_params + rec->motives + rec->minors;
    if (arity != fixed + rec->indices + 1u || !fk_rec_computes(k, rec)) return 0;
    FExpr v = ctor_form(k, val);
    if (!v) return 0;
    uint32_t cn;
    FExpr ch = get_spine(k, v, &cn);
    const FastExpr *nch = fk_node(k, ch);
    if (nch->tag != FE_CONST) return 0;
    const FastEquation *eq = fk_find_rec_rule(rec, nch->a);
    if (!eq || cn < eq->fields) return 0;
    uint32_t total = fixed + eq->fields;
    FExpr local[32], *comb = total <= 32 ? local : malloc((size_t)total * sizeof(FExpr));
    if (!comb) { fk_fail(k, LEAN_RESOURCE, "iota"); return 0; }
    memcpy(comb, args, (size_t)fixed * sizeof(FExpr));
    for (uint32_t j = 0; j < eq->fields; ++j)
        comb[fixed + j] = get_arg_r(k, v, eq->fields - 1u - j);
    FExpr out = open_lambda_prefix_lvl(k, eq->value, &k->fn_pool[rec->params_off], us, uc, comb, total);
    if (comb != local) free(comb);
    return out;
}

static bool proof_eq_check(FastKernel *k, FExpr a, FExpr b) {
    FExpr ta = fk_infer(k, a, NULL);
    if (!ta || fk_node(k, ta)->tag == FE_SORT) return false;
    FExpr sa = fk_whnf(k, fk_infer(k, ta, NULL), NULL);
    if (!sa || fk_node(k, sa)->tag != FE_SORT || !fk_lvl_eq(k, fk_node(k, sa)->a, 0)) return false;
    FExpr tb = fk_infer(k, b, NULL);
    return tb && fk_def_eq(k, ta, tb, NULL);
}

static FExpr try_indexed_proof(FastKernel *k, const FastDecl *rec, const FLevel *us, uint32_t uc, FExpr major) {
    if (!rec->indices || rec->rule_count != 1 || !rec->rules[0].fields ||
        rec->rules[0].fields > rec->indices || !fk_rec_computes(k, rec) || !eliminates_proof(k, rec, us, uc))
        return 0;
    const FastDecl *ctor = fk_find_decl(k, rec->rules[0].constructor);
    if (!ctor || ctor->kind != LD_CTOR || ctor->family != rec->family || ctor->fields != rec->rules[0].fields)
        return 0;
    FExpr ty = fk_whnf(k, fk_infer(k, major, NULL), NULL);
    if (!ty) return 0;
    FExpr image = ctor->type;
    while (fk_node(k, image)->tag == FE_PI) image = fk_node(k, image)->b;
    uint32_t n, m;
    FExpr th = get_spine(k, ty, &n), ih = get_spine(k, image, &m);
    const FastExpr *nth = fk_node(k, th), *nih = fk_node(k, ih);
    FLevel ibuf; uint32_t tuc = 0;
    const FLevel *tus = fk_const_levels(k, nth, &ibuf, &tuc);
    if (nth->tag != FE_CONST || nth->a != rec->family || nih->tag != FE_CONST || nih->a != rec->family ||
        m != n || n < rec->indices || n - rec->indices != ctor->num_params || tuc != ctor->params_count)
        return 0;
    uint32_t cnt = ctor->num_params + ctor->fields;
    FExpr local[16] = {0}, *xs = cnt <= 16 ? local : calloc(cnt, sizeof(FExpr));
    if (!xs) { fk_fail(k, LEAN_RESOURCE, "indexed proof"); return 0; }
    FExpr cur_t = ty, cur_i = image;
    for (uint32_t j = 0; j < rec->indices; ++j) {
        FExpr idx_e = fk_node(k, cur_i)->b;
        if (fk_node(k, idx_e)->tag == FE_BVAR && fk_node(k, idx_e)->a < ctor->fields)
            xs[cnt - 1u - fk_node(k, idx_e)->a] = fk_node(k, cur_t)->b;
        cur_t = fk_node(k, cur_t)->a;
        cur_i = fk_node(k, cur_i)->a;
    }
    collect_args(k, cur_t, xs, ctor->num_params);
    FExpr cand = 0;
    bool all = true;
    for (uint32_t j = ctor->num_params; j < cnt; ++j) if (!xs[j]) { all = false; break; }
    if (all) {
        cand = fk_apply_spine(k, fk_mk_const(k, ctor->name, tus, tuc, 1), xs, cnt, 1);
        if (!proof_eq_check(k, major, cand)) cand = 0;
    }
    if (xs != local) free(xs);
    return cand;
}

static inline bool is_trivial_whnf(const FastKernel *k, FExpr t) {
    const FastExpr *nt = fk_node(k, t);
    switch ((FExprTag)nt->tag) {
    case FE_NAT: case FE_STR: case FE_BYTES: case FE_SORT: case FE_PI: case FE_LAM: case FE_BVAR:
        return true;
    case FE_FVAR:
        return nt->a >= k->next_fvar || k->lctx[nt->a].val == 0;
    case FE_CONST: {
        const FastDecl *d = fk_find_decl(k, nt->a);
        return !d || d->kind != LD_DEF;
    }
    default:
        return false;
    }
}

static inline FExpr pers_infer_get(const FastKernel *k, FExpr e) {
    uint32_t h = mix32_c(e);
    FastCache1 c = k->pers_infer[h & k->pers_infer_mask];
    if (c.stamp == k->cache_epoch && c.key == e &&
        (!(c.meta & CACHE_HIDDEN_BIT) || k->hidden) &&
        (c.meta & 0x7fffffffu) <= k->decl_limit)
        return c.val;
    if (k->is_worker && k->w_pers_infer) {
        FastCache1 wc = k->w_pers_infer[h & k->w_pers_infer_mask];
        if (wc.stamp == k->cache_epoch && wc.key == e &&
            (!(wc.meta & CACHE_HIDDEN_BIT) || k->hidden) &&
            (wc.meta & 0x7fffffffu) <= k->decl_limit)
            return wc.val;
    }
    return 0;
}

static inline FExpr whnf_cache_get(FastKernel *k, FExpr e) {
    if (!fexpr_is_eph(e) && fk_is_closed_mono(k, e)) {
        uint32_t h = mix32_c(e);
        FastCache1 c = k->pers_whnf[h & k->pers_whnf_mask];
        if (c.stamp == k->cache_epoch && c.key == e &&
            (!(c.meta & CACHE_HIDDEN_BIT) || k->hidden) &&
            (c.meta & 0x7fffffffu) <= k->decl_limit) {
            ++k->stats.whnf_pers_hits;
            return c.val;
        }
        if (k->is_worker && k->w_pers_whnf) {
            FastCache1 wc = k->w_pers_whnf[h & k->w_pers_whnf_mask];
            if (wc.stamp == k->cache_epoch && wc.key == e &&
                (!(wc.meta & CACHE_HIDDEN_BIT) || k->hidden) &&
                (wc.meta & 0x7fffffffu) <= k->decl_limit) {
                ++k->stats.whnf_pers_hits;
                return wc.val;
            }
        }
    }
    uint32_t ds = mix32_c(e) & k->decl_whnf_mask;
    FastCache1 c0 = k->decl_whnf[ds];
    if (c0.stamp == k->decl_stamp && c0.key == e && (!(c0.meta & CACHE_HIDDEN_BIT) || k->hidden)) {
        ++k->stats.whnf_hits;
        return c0.val;
    }
    FastCache1 c1 = k->decl_whnf[ds ^ 1u];
    if (c1.stamp == k->decl_stamp && c1.key == e && (!(c1.meta & CACHE_HIDDEN_BIT) || k->hidden)) {
        ++k->stats.whnf_hits;
        return c1.val;
    }
    return 0;
}

/* 2-hit promotion gate for pers_infer / pers_whnf / pers_unfold / pers_head:
 * Already-persistent/export values admit on 1st hit (0 pers_exprs allocs!);
 * ephemeral values promote only on 2nd occurrence into the active L3-resident generational pers_exprs! */
static inline FExpr pers_admit_val(FastKernel *k, uint32_t tag, FExpr key, FExpr val) {
    if (k->is_worker) return 0;
    if (!fexpr_is_eph(val)) return val;
    if (k->pers_len >= 12000000u || !k->pers_seen) return 0;
    uint32_t h = mix32_c(key ^ (tag * 0x9e3779b1u));
    uint32_t ss = h & k->pers_seen_mask;
    bool hot = (k->pers_seen[ss] == h);
    k->pers_seen[ss] = h;
    if (!hot) return 0;
    FExpr p = fk_promote_closed(k, val);
    return (p && !fexpr_is_eph(p)) ? p : 0;
}

static inline void pers_infer_put(FastKernel *k, FExpr e, FExpr val) {
    if (k->is_worker) {
        if (!k->w_pers_infer || fexpr_is_eph(val)) return;
        uint32_t pmeta = (k->hidden ? CACHE_HIDDEN_BIT : 0u) | (k->decl_limit & 0x7fffffffu);
        k->w_pers_infer[mix32_c(e) & k->w_pers_infer_mask] = (FastCache1){e, val, k->cache_epoch, pmeta};
        return;
    }
    FExpr pout = pers_admit_val(k, 7u, e, val);
    if (pout) {
        uint32_t pmeta = (k->hidden ? CACHE_HIDDEN_BIT : 0u) | (k->decl_count & 0x7fffffffu);
        k->pers_infer[mix32_c(e) & k->pers_infer_mask] = (FastCache1){e, pout, k->cache_epoch, pmeta};
    }
}

static inline void whnf_cache_put(FastKernel *k, FExpr orig, FExpr val) {
    if (!val || k->status) return;
    uint32_t meta = k->hidden ? CACHE_HIDDEN_BIT : 0u;
    uint32_t ds = mix32_c(orig) & k->decl_whnf_mask;
    if (k->decl_whnf[ds].stamp == k->decl_stamp && k->decl_whnf[ds].key != orig)
        k->decl_whnf[ds ^ 1u] = k->decl_whnf[ds];
    k->decl_whnf[ds] = (FastCache1){orig, val, k->decl_stamp, meta};
    if (!fexpr_is_eph(orig) && fk_is_closed_mono(k, orig) && fk_is_closed_mono(k, val)) {
        if (k->is_worker) {
            if (k->w_pers_whnf && !fexpr_is_eph(val)) {
                uint32_t pmeta = meta | (k->decl_limit & 0x7fffffffu);
                k->w_pers_whnf[mix32_c(orig) & k->w_pers_whnf_mask] = (FastCache1){orig, val, k->cache_epoch, pmeta};
            }
        } else {
            FExpr pval = pers_admit_val(k, 1u, orig, val);
            if (pval) {
                uint32_t pmeta = meta | (k->decl_count & 0x7fffffffu);
                uint32_t ps = mix32_c(orig) & k->pers_whnf_mask;
                k->pers_whnf[ps] = (FastCache1){orig, pval, k->cache_epoch, pmeta};
            }
        }
    }
}

static FExpr demand_head(FastKernel *k, FExpr t, FastForceCtx *fctx) {
    if (!t) return 0;
    if (is_trivial_whnf(k, t)) return t;
    if (!fctx) return fk_whnf(k, t, NULL);
    for (uint8_t i = 0; i < fctx->n; ++i)
        if (fctx->fk[i] == t) return fctx->fv[i];
    FExpr c = whnf_cache_get(k, t);
    if (c) return c;
    if (!fctx->need) fctx->need = t;
    return 0;
}

static FExpr data_head(FastKernel *k, FExpr t, FastForceCtx *fctx) {
    FExpr v = demand_head(k, t, fctx);
    if (!v || k->version->has_byte_arrays || fk_node(k, v)->tag != FE_STR) return v;
    FExpr exp = fk_natural_reduce(k, v, true);
    if (!exp) return 0;
    return fk_whnf(k, exp, NULL);
}

/* Numeric operand demand (matches lean_operand in lean_eval.c):
 * If head is Nat.succ x, use call-by-need fk_observed_number instead of recursing! */
static FExpr operand_head(FastKernel *k, FExpr t, FastForceCtx *fctx) {
    FExpr v = demand_head(k, t, fctx);
    if (!v) return 0;
    const FastExpr *nv = fk_node(k, v);
    if (nv->tag != FE_APP) return v;
    const FastExpr *nh = fk_node(k, nv->a);
    if (nh->tag != FE_CONST || nh->extra != 0 || nh->a != k->n_nat_succ) return v;
    FExpr obs = fk_observed_number(k, v);
    return obs ? obs : v;
}

static FExpr reduce_recursor(FastKernel *k, const FastDecl *d, const FLevel *us_in, uint32_t uc,
                             const FExpr *args, uint32_t arity, FastForceCtx *fctx) {
    bool is_quot = (d->kind == LD_QUOT);
    if (!is_quot && !fk_rec_computes(k, d)) return 0;
    FLevel uloc[16];
    FLevel *us = uc <= 16 ? uloc : malloc((size_t)uc * sizeof(FLevel));
    if (uc > 16 && !us) { fk_fail(k, LEAN_RESOURCE, "rec levels"); return 0; }
    if (uc) memcpy(us, us_in, (size_t)uc * sizeof(FLevel));
    FExpr res = 0;
    FExpr major = args[arity - 1u];
    bool proof_given = !is_quot && !k->version->evaluates_proof_major && eliminates_proof(k, d, us, uc);
    FExpr mv = 0;
    const FastDecl *md = root_decl(k, major);
    if (md && md->kind == LD_CTOR) mv = major;
    else if (!proof_given) {
        if (!is_quot && !k->strat.emit_trace && d->family == k->n_bool && fk_node(k, major)->tag == FE_APP && fk_is_closed(k, major))
            mv = fk_observed_bool(k, major);
        if (!mv && !k->status) mv = data_head(k, major, fctx);
        if (!mv) goto done;
    }
    if (mv) {
        if (is_quot) {
            uint32_t qc;
            FExpr qh = get_spine(k, mv, &qc);
            if (qc == 3 && fk_node(k, qh)->tag == FE_CONST && fk_node(k, qh)->a == k->n_quot[1])
                { res = fk_mk_app(k, args[3], fk_node(k, mv)->b, 1); goto done; }
        } else {
            FExpr r = try_iota_step(k, d, us, uc, args, arity, mv);
            if (r) { res = r; goto done; }
        }
    }
    if (is_quot) {
        if (k->version->reveals_theorems && mv) {
            FExpr cur = mv;
            while (cur) {
                FExpr body = reveal_theorem(k, cur);
                if (!body) break;
                cur = fk_whnf(k, body, NULL);
                if (!cur) break;
                uint32_t qc; FExpr qh = get_spine(k, cur, &qc);
                if (qc == 3 && fk_node(k, qh)->tag == FE_CONST && fk_node(k, qh)->a == k->n_quot[1])
                    { res = fk_mk_app(k, args[3], fk_node(k, cur)->b, 1); goto done; }
            }
        }
        goto done;
    }
    if (d->singleton && d->rule_count == 1 && d->rules[0].fields == 0) {
        const FastDecl *ctor = fk_find_decl(k, d->rules[0].constructor);
        if (ctor && uc >= ctor->params_count) {
            FExpr c = fk_mk_const(k, ctor->name, us + (uc - ctor->params_count), ctor->params_count, 1);
            c = fk_apply_spine(k, c, args, d->num_params, 1);
            if (proof_eq_check(k, major, c)) { res = try_iota_step(k, d, us, uc, args, arity, c); goto done; }
        }
    }
    if (record_elimination(k, d, us, uc)) {
        FExpr mty = fk_whnf(k, fk_infer(k, major, NULL), NULL);
        FExpr eta = mty ? struct_eta_expr(k, major, mty) : 0;
        if (eta) {
            FExpr r = try_iota_step(k, d, us, uc, args, arity, eta);
            if (r) { res = r; goto done; }
        }
    }
    {
        FExpr ip = try_indexed_proof(k, d, us, uc, major);
        if (ip) {
            FExpr r = try_iota_step(k, d, us, uc, args, arity, ip);
            if (r) { res = r; goto done; }
        }
    }
    if (k->version->reveals_theorems) {
        FExpr cur = mv ? mv : fk_whnf(k, major, NULL);
        if (cur && proof_given) {
            FExpr r = try_iota_step(k, d, us, uc, args, arity, cur);
            if (r) { res = r; goto done; }
        }
        while (cur) {
            FExpr body = reveal_theorem(k, cur);
            if (!body) break;
            cur = fk_whnf(k, body, NULL);
            if (!cur) break;
            FExpr r = try_iota_step(k, d, us, uc, args, arity, cur);
            if (r) { res = r; goto done; }
        }
    }
done:
    if (us != uloc) free(us);
    return res;
}

/* =========================================================================
 * Krivine Delayed-Substitution Head Reducer (fk_suspended_head)
 * Collapses multi-step typeclass/beta/zeta/proj/iota/quot chains in registers
 * with ZERO intermediate AST allocations AND delayed universe-level substitution
 * (so thrown-away fields of polymorphic structures NEVER run fk_inst_levels!).
 * ========================================================================= */

typedef struct {
    FDelayedBind env[FKM_SCOPE];
    FDelayedLvl  lenvs[FKM_LSCOPE];
    FDelayedTerm stack[FKM_STACK + 1];
    unsigned     cells, lcells, pending, scope, lscope, steps;
    uint64_t     fields;
    FExpr        code;
    bool         in_lam;
} KState;

static inline void kstate_init(KState *st, FExpr start) {
    st->cells = 0;
    st->lcells = 0;
    st->pending = 0;
    st->scope = 0;
    st->lscope = 0;
    st->steps = 0;
    st->fields = 0;
    st->code = start;
    st->in_lam = false;
}

/* Bind delayed universe levels for `raw` unfolded from `d` instantiated at `nd`'s levels
 * (composed through st->lenvs[st->lscope - 1] if active).
 * - Always checks pers/decl_inst_lvl in O(1) first.
 * - Under pending projections (st->fields != 0) or cold/oversized defs (!hot): delays via lscope
 *   with ZERO AST allocations on discarded struct fields!
 * - On 2nd+ hit of a small non-projected def (!st->fields && hot): promotes once into pers_inst_lvl! */
static inline bool kstate_bind_body(FastKernel *k, KState *st, const FastDecl *d, const FastExpr *nd, FExpr raw) {
    if (d->hidden) k->hidden = true;
    if (!(fk_node(k, raw)->flags & FE_F_HAS_PARAM) || nd->extra == 0u) {
        st->code = raw;
        st->lscope = 0;
        return true;
    }
    FLevel ibuf, uloc[16]; uint32_t uc = 0;
    const FLevel *us_raw = fk_const_levels(k, nd, &ibuf, &uc);
    const FLevel *us = us_raw;
    FLevel *us_alloc = NULL;
    if (st->lscope) {
        FLevel *dst = uc <= 16 ? uloc : (us_alloc = malloc((size_t)uc * sizeof(FLevel)));
        if (!dst) return false;
        const FDelayedLvl *plv = &st->lenvs[st->lscope - 1u];
        const FName *pp = &k->fn_pool[plv->params_off];
        for (uint32_t i = 0; i < uc; ++i)
            dst[i] = fk_lvl_subst(k, us_raw[i], pp, plv->v, plv->n);
        us = dst;
    }
    const FName *dp = &k->fn_pool[d->params_off];
    bool hot = false;
    FExpr probed = fk_inst_levels_probe(k, raw, dp, us, uc, st->fields ? NULL : &hot);
    if (probed) {
        free(us_alloc);
        st->code = probed;
        st->lscope = 0;
        return true;
    }
    if (!hot && uc <= 8u && st->lcells < FKM_LSCOPE) {
        FDelayedLvl *dst = &st->lenvs[st->lcells++];
        dst->params_off = d->params_off;
        dst->n = (uint8_t)uc;
        for (uint32_t i = 0; i < uc; ++i) dst->v[i] = us[i];
        free(us_alloc);
        st->code = raw;
        st->lscope = st->lcells;
        return true;
    }
    FExpr out = fk_inst_levels(k, raw, dp, us, uc);
    free(us_alloc);
    if (!out) return false;
    st->code = out;
    st->lscope = 0;
    return true;
}

/* delta_mode: 0 = non-delta only (beta/zeta/let-fvar/proj-on-ctor/sat-rec/sat-quot),
 *             1 = single non-abbrev def + abbrevs/fields (full==false),
 *             2 = full WHNF def unfolding (full==true).
 * Returns true if stopped cleanly at a head; false on overflow or k->status. */
static __attribute__((noinline)) int kstate_reduce_rec(FastKernel *k, KState *st, const FastDecl *d, FastExpr nd) {
    unsigned base = st->fields ? (64u - (unsigned)__builtin_clzll(st->fields)) : 0u;
    uint32_t fixed = d->num_params + d->motives + d->minors;
    uint32_t arity = fixed + d->indices + 1u;
    if (st->pending >= base + arity && nd.extra == d->params_count) {
        FDelayedTerm maj = st->stack[st->pending - arity];
        FDelayedTerm cargs[FKM_STACK];
        unsigned cn = 0;
        FExpr mc = maj.code;
        uint16_t ms = maj.scope;
        uint16_t mls = maj.lscope;
        for (;;) {
            FastExpr mnd = *fk_node(k, mc);
            if (mnd.tag == FE_APP) {
                if (cn == FKM_STACK) { mc = 0; break; }
                uint16_t als = (mls && (fk_node(k, mnd.b)->flags & FE_F_HAS_PARAM)) ? mls : 0u;
                cargs[cn++] = (FDelayedTerm){mnd.b, ms, als};
                mc = mnd.a;
            } else if (mnd.tag == FE_BVAR) {
                unsigned vi = ms, vx = mnd.a;
                while (vi && vx) { vi = st->env[vi - 1u].outer; --vx; }
                if (!vi) break;
                mc = st->env[vi - 1u].arg.code;
                ms = st->env[vi - 1u].arg.scope;
                mls = st->env[vi - 1u].arg.lscope;
            } else break;
        }
        if (mc && fk_node(k, mc)->tag == FE_NAT && cn == 0) {
            FExpr cf = fk_natural_reduce(k, mc, true);
            if (cf) {
                mc = cf;
                while (fk_node(k, mc)->tag == FE_APP) {
                    if (cn == FKM_STACK) { mc = 0; break; }
                    cargs[cn++] = (FDelayedTerm){fk_node(k, mc)->b, 0, 0};
                    mc = fk_node(k, mc)->a;
                }
            }
        }
        if (mc && fk_node(k, mc)->tag == FE_CONST) {
            const FastEquation *eq = fk_find_rec_rule(d, fk_node(k, mc)->a);
            if (eq && cn >= eq->fields) {
                unsigned new_pending = st->pending - arity + fixed + eq->fields;
                if (new_pending <= FKM_STACK) {
                    uint32_t take = 0, lim = fixed + eq->fields;
                    FExpr body = eq->value;
                    while (take < lim && fk_node(k, body)->tag == FE_LAM) { body = fk_node(k, body)->b; ++take; }
                    if (st->cells + take <= FKM_SCOPE) {
                        if (!kstate_bind_body(k, st, d, &nd, body)) return -1;
                        unsigned dst = st->pending - arity;
                        unsigned fixed_src = st->pending - fixed;
                        unsigned fixed_dst = dst + eq->fields;
                        if (fixed_dst > fixed_src) {
                            for (unsigned jj = fixed; jj--; ) st->stack[fixed_dst + jj] = st->stack[fixed_src + jj];
                        } else if (fixed_dst < fixed_src) {
                            for (unsigned jj = 0; jj < fixed; ++jj) st->stack[fixed_dst + jj] = st->stack[fixed_src + jj];
                        }
                        for (unsigned jj = 0; jj < eq->fields; ++jj) st->stack[dst + jj] = cargs[jj];
                        st->pending = new_pending;
                        st->scope = 0;
                        for (uint32_t jj = 0; jj < take; ++jj) {
                            st->env[st->cells++] = (FDelayedBind){st->stack[--st->pending], (uint16_t)st->scope};
                            st->scope = st->cells;
                        }
                        return 1;
                    }
                }
            }
        }
    }
    return 0;
}

static __attribute__((noinline)) int kstate_reduce_quot(FastKernel *k, KState *st, const FastDecl *d) {
    unsigned base = st->fields ? (64u - (unsigned)__builtin_clzll(st->fields)) : 0u;
    unsigned arity = d->ordinal == 2 ? 6u : 5u;
    if (st->pending >= base + arity) {
        FDelayedTerm maj = st->stack[st->pending - arity];
        FDelayedTerm cargs[4];
        unsigned cn = 0;
        FExpr mc = maj.code;
        uint16_t ms = maj.scope;
        uint16_t mls = maj.lscope;
        for (;;) {
            FastExpr mnd = *fk_node(k, mc);
            if (mnd.tag == FE_APP) {
                if (cn == 4) { mc = 0; break; }
                uint16_t als = (mls && (fk_node(k, mnd.b)->flags & FE_F_HAS_PARAM)) ? mls : 0u;
                cargs[cn++] = (FDelayedTerm){mnd.b, ms, als};
                mc = mnd.a;
            } else if (mnd.tag == FE_BVAR) {
                unsigned vi = ms, vx = mnd.a;
                while (vi && vx) { vi = st->env[vi - 1u].outer; --vx; }
                if (!vi) break;
                mc = st->env[vi - 1u].arg.code;
                ms = st->env[vi - 1u].arg.scope;
                mls = st->env[vi - 1u].arg.lscope;
            } else break;
        }
        if (mc && cn == 3 && fk_node(k, mc)->tag == FE_CONST && fk_node(k, mc)->a == k->n_quot[1]) {
            FDelayedTerm fn = st->stack[st->pending - 4u];
            st->pending -= arity;
            st->stack[st->pending++] = cargs[0];
            st->code = fn.code;
            st->scope = fn.scope;
            st->lscope = fn.lscope;
            return 1;
        }
    }
    return 0;
}

static bool kstate_reduce(FastKernel *k, KState *st, int delta_mode) {
    if (__builtin_expect(k->status != LEAN_ACCEPT, 0)) return false;
    for (unsigned turns = 0; turns < FKM_TURNS; ++turns) {
        FExpr code = st->code;
        const FastExpr *np = fk_node(k, code);
        if (np->tag == FE_APP) {
            st->in_lam = false;
            unsigned pend = st->pending;
            FDelayedTerm *stk = st->stack;
            uint16_t cur_sc = (uint16_t)st->scope;
            uint16_t cur_ls = (uint16_t)st->lscope;
            if (!cur_ls) {
                if (fexpr_is_exp(code)) {
                    const FastExpr *exp = k->exp_exprs;
                    do {
                        if (__builtin_expect(pend == FKM_STACK, 0)) return false;
                        stk[pend++] = (FDelayedTerm){np->b, cur_sc, 0};
                        code = np->a;
                        np = &exp[code];
                    } while (np->tag == FE_APP);
                } else {
                    do {
                        if (__builtin_expect(pend == FKM_STACK, 0)) return false;
                        stk[pend++] = (FDelayedTerm){np->b, cur_sc, 0};
                        code = np->a;
                        np = fk_node(k, code);
                    } while (np->tag == FE_APP);
                }
            } else {
                if (fexpr_is_exp(code)) {
                    const FastExpr *exp = k->exp_exprs;
                    do {
                        if (__builtin_expect(pend == FKM_STACK, 0)) return false;
                        FExpr arg = np->b;
                        uint16_t als = (exp[arg].flags & FE_F_HAS_PARAM) ? cur_ls : 0u;
                        stk[pend++] = (FDelayedTerm){arg, cur_sc, als};
                        code = np->a;
                        np = &exp[code];
                    } while (np->tag == FE_APP);
                } else {
                    do {
                        if (__builtin_expect(pend == FKM_STACK, 0)) return false;
                        FExpr arg = np->b;
                        uint16_t als = (fk_node(k, arg)->flags & FE_F_HAS_PARAM) ? cur_ls : 0u;
                        stk[pend++] = (FDelayedTerm){arg, cur_sc, als};
                        code = np->a;
                        np = fk_node(k, code);
                    } while (np->tag == FE_APP);
                }
                if (!(np->flags & FE_F_HAS_PARAM)) st->lscope = 0;
            }
            st->code = code;
            st->pending = pend;
        }
        FastExpr nd = *np;
        switch ((FExprTag)nd.tag) {
        case FE_APP:
            continue;
        case FE_PROJ:
            st->in_lam = false;
            if (st->pending == FKM_STACK) return false;
            st->fields |= UINT64_C(1) << st->pending;
            st->stack[st->pending++] = (FDelayedTerm){st->code, 0, 0};
            st->code = nd.extra;
            continue;
        case FE_LAM:
            if (!st->pending || ((st->fields >> (st->pending - 1u)) & 1u)) return !k->status;
            if (st->cells == FKM_SCOPE) return st->steps >= 2u && !k->status;
            st->env[st->cells++] = (FDelayedBind){st->stack[--st->pending], (uint16_t)st->scope};
            st->scope = st->cells;
            st->code = nd.b;
            if (st->lscope && !(fk_node(k, nd.b)->flags & FE_F_HAS_PARAM)) st->lscope = 0;
            if (st->in_lam) continue;
            st->in_lam = true;
            break;
        case FE_LET: {
            st->in_lam = false;
            if (st->cells == FKM_SCOPE) return st->steps >= 2u && !k->status;
            uint16_t vls = (st->lscope && (fk_node(k, nd.b)->flags & FE_F_HAS_PARAM)) ? (uint16_t)st->lscope : 0u;
            st->env[st->cells++] = (FDelayedBind){{nd.b, (uint16_t)st->scope, vls}, (uint16_t)st->scope};
            st->scope = st->cells;
            st->code = nd.extra;
            if (st->lscope && !(fk_node(k, nd.extra)->flags & FE_F_HAS_PARAM)) st->lscope = 0;
            break;
        }
        case FE_BVAR: {
            st->in_lam = false;
            unsigned i = st->scope, idx = nd.a;
            while (i && idx) { i = st->env[i - 1u].outer; --idx; }
            if (!i) return !k->status;
            st->code = st->env[i - 1u].arg.code;
            st->scope = st->env[i - 1u].arg.scope;
            st->lscope = st->env[i - 1u].arg.lscope;
            continue;
        }
        case FE_FVAR: {
            st->in_lam = false;
            if (nd.a >= k->next_fvar || !k->lctx[nd.a].val) return !k->status;
            st->code = k->lctx[nd.a].val;
            st->scope = 0;
            st->lscope = 0;
            break;
        }
        case FE_CONST: {
            st->in_lam = false;
            const FastDecl *d = fk_find_decl(k, nd.a);
            if (!d) return !k->status;
            if (d->kind == LD_CTOR && st->fields) {
                unsigned at = 63u - (unsigned)__builtin_clzll(st->fields);
                FastExpr pnd = *fk_node(k, st->stack[at].code);
                if (d->family != pnd.a || (st->pending - 1u - at) != d->num_params + d->fields ||
                    nd.extra != d->params_count || pnd.b >= d->fields) return !k->status;
                const FastDecl *fam = fk_find_decl(k, d->family);
                if (!fam || fam->kind != LD_FAMILY || !(fam->features & LEAN_PROJECTIONS)) return !k->status;
                unsigned index = d->num_params + pnd.b;
                FDelayedTerm sel = st->stack[st->pending - 1u - index];
                st->pending = at;
                st->fields ^= UINT64_C(1) << at;
                st->code = sel.code;
                st->scope = sel.scope;
                st->lscope = sel.lscope;
                break;
            }
            if (d->kind == LD_REC && fk_rec_computes(k, d)) {
                int rr = kstate_reduce_rec(k, st, d, nd);
                if (rr > 0) break;
                if (rr < 0) return false;
                return !k->status;
            }
            if (d->kind == LD_QUOT && (d->ordinal == 2 || d->ordinal == 3)) {
                if (kstate_reduce_quot(k, st, d) > 0) break;
                return !k->status;
            }
            if (delta_mode == 0) return !k->status;
            if (delta_mode == 1 && st->steps && d->height != LEAN_ABBREVIATION) return !k->status;
            if (d->kind != LD_DEF || !d->value || d->arithmetic || d->lookup_ctor || nd.extra != d->params_count)
                return !k->status;
            /* Never silently bypass WHNF caching on a 0-arg closed non-abbrev definition (e.g. tA := perm 300 7)! */
            if (d->height != LEAN_ABBREVIATION &&
                (st->pending == 0 || (st->fields && st->pending == 64u - (unsigned)__builtin_clzll(st->fields)))) {
                if (!st->lscope) {
                    FExpr cached = whnf_cache_get(k, st->code);
                    if (cached && cached != st->code) {
                        st->code = cached;
                        st->scope = 0;
                        st->lscope = 0;
                        break;
                    }
                }
                if (st->steps || st->fields) return !k->status;
            }
            /* Peel leading FE_LAM binders AND bind universe levels lazily (ZERO inst_lvl on dead struct fields!) */
            unsigned base = st->fields ? (64u - (unsigned)__builtin_clzll(st->fields)) : 0u;
            unsigned avail = st->pending - base;
            unsigned take;
            FExpr raw;
            if (avail >= d->lam_arity && d->lam_arity < UINT16_MAX && st->cells + d->lam_arity <= FKM_SCOPE) {
                take = d->lam_arity;
                raw = d->lam_body;
            } else {
                take = 0;
                raw = d->value;
                while (take < avail && st->cells + take < FKM_SCOPE && fk_node(k, raw)->tag == FE_LAM) {
                    raw = fk_node(k, raw)->b;
                    ++take;
                }
            }
            if (!kstate_bind_body(k, st, d, &nd, raw)) return false;
            st->scope = 0;
            for (unsigned jj = 0; jj < take; ++jj) {
                st->env[st->cells++] = (FDelayedBind){st->stack[--st->pending], (uint16_t)st->scope};
                st->scope = st->cells;
            }
            st->in_lam = true;
            break;
        }
        default:
            return !k->status;
        }
        ++st->steps;
        if (!fk_tick(k)) return false;
    }
    return st->steps >= 2u && !k->status;
}

static FExpr kstate_materialize(FastKernel *k, const KState *st) {
    FExpr mat_env[FKM_SCOPE];
    if (st->cells) memset(mat_env, 0, (size_t)st->cells * sizeof(FExpr));
    uint32_t stamp = 0;
    FExpr term = (st->scope || st->lscope)
               ? fk_materialize_delayed_stamped(k, st->env, st->lenvs, mat_env, st->code, st->scope, st->lscope, &stamp)
               : st->code;
    unsigned pending = st->pending;
    while (term && pending) {
        FDelayedTerm item = st->stack[--pending];
        if ((st->fields >> pending) & 1u) {
            FastExpr pnd = *fk_node(k, item.code);
            term = fk_mk_proj(k, pnd.a, pnd.b, term, 1);
        } else {
            FExpr arg = (item.scope || item.lscope)
                      ? fk_materialize_delayed_stamped(k, st->env, st->lenvs, mat_env, item.code, item.scope, item.lscope, &stamp)
                      : item.code;
            if (!arg) return 0;
            term = fk_mk_app(k, term, arg, 1);
        }
    }
    return term;
}

static FExpr unfold_cache_get(FastKernel *k, FExpr e);
static void  unfold_cache_put(FastKernel *k, FExpr e, FExpr out);

static FExpr fk_suspended_head(FastKernel *k, FExpr start, int delta_mode, bool reuse_one_def) {
    KState st;
    kstate_init(&st, start);
    if (!kstate_reduce(k, &st, delta_mode) || k->status) return 0;
    if (st.steps < 2u) {
        if (!reuse_one_def || st.steps != 1u || st.fields != 0u) return 0;
        FExpr cu = unfold_cache_get(k, start);
        if (cu) return cu;
        FExpr term = kstate_materialize(k, &st);
        if (!term || fk_expr_eq(k, term, start)) return 0;
        unfold_cache_put(k, start, term);
        return term;
    }
    FExpr term = kstate_materialize(k, &st);
    return (term && !fk_expr_eq(k, term, start)) ? term : 0;
}

static inline FExpr unfold_cache_get(FastKernel *k, FExpr e) {
    if (!fexpr_is_eph(e) && fk_is_closed_mono(k, e)) {
        uint32_t h = mix32_c(e);
        FastCache1 pc = k->pers_unfold[h & k->pers_unfold_mask];
        if (pc.stamp == k->cache_epoch && pc.key == e &&
            (!(pc.meta & CACHE_HIDDEN_BIT) || k->hidden) &&
            (pc.meta & 0x7fffffffu) <= k->decl_limit)
            return pc.val;
        if (k->is_worker && k->w_pers_unfold) {
            FastCache1 wc = k->w_pers_unfold[h & k->w_pers_unfold_mask];
            if (wc.stamp == k->cache_epoch && wc.key == e &&
                (!(wc.meta & CACHE_HIDDEN_BIT) || k->hidden) &&
                (wc.meta & 0x7fffffffu) <= k->decl_limit)
                return wc.val;
        }
    }
    uint32_t us = mix32_c(e) & k->decl_unfold_mask;
    FastCache1 c0 = k->decl_unfold[us];
    if (c0.stamp == k->decl_stamp && c0.key == e && (!(c0.meta & CACHE_HIDDEN_BIT) || k->hidden))
        return c0.val;
    FastCache1 c1 = k->decl_unfold[us ^ 1u];
    if (c1.stamp == k->decl_stamp && c1.key == e && (!(c1.meta & CACHE_HIDDEN_BIT) || k->hidden))
        return c1.val;
    return 0;
}

static inline void unfold_cache_put(FastKernel *k, FExpr e, FExpr out) {
    if (!out || k->status) return;
    uint32_t meta = k->hidden ? CACHE_HIDDEN_BIT : 0u;
    uint32_t us = mix32_c(e) & k->decl_unfold_mask;
    if (k->decl_unfold[us].stamp == k->decl_stamp && k->decl_unfold[us].key != e)
        k->decl_unfold[us ^ 1u] = k->decl_unfold[us];
    k->decl_unfold[us] = (FastCache1){e, out, k->decl_stamp, meta};
    if (!fexpr_is_eph(e) && fk_is_closed_mono(k, e) && fk_is_closed_mono(k, out)) {
        if (k->is_worker) {
            if (k->w_pers_unfold && !fexpr_is_eph(out)) {
                uint32_t pmeta = meta | (k->decl_limit & 0x7fffffffu);
                k->w_pers_unfold[mix32_c(e) & k->w_pers_unfold_mask] = (FastCache1){e, out, k->cache_epoch, pmeta};
            }
        } else {
            FExpr pout = pers_admit_val(k, 2u, e, out);
            if (pout) {
                uint32_t pmeta = meta | (k->decl_count & 0x7fffffffu);
                uint32_t ps = mix32_c(e) & k->pers_unfold_mask;
                k->pers_unfold[ps] = (FastCache1){e, pout, k->cache_epoch, pmeta};
            }
        }
    }
}

static FExpr head_step_internal(FastKernel *k, FExpr e, bool unfold_defs, FastForceCtx *fctx);

static FExpr head_step_uncached(FastKernel *k, FExpr e, bool unfold_defs, FastForceCtx *fctx) {
    if (!e || !fk_tick(k)) return 0;
    FastExpr nd = *fk_node(k, e);
    bool try_delayed = !k->expanding && !(fctx && fctx->need);
    switch ((FExprTag)nd.tag) {
    case FE_FVAR: {
        uint32_t fv = nd.a;
        return (fv < k->next_fvar && k->lctx[fv].val) ? k->lctx[fv].val : 0;
    }
    case FE_LET: {
        /* Batch consecutive FE_LET chains into ONE fk_inst_rev pass (eliminates O(D*S) blowup!) */
        FExpr cur = e;
        FExpr lvals[32], *vals = lvals;
        uint32_t cap = 32, n = 0;
        while (fk_node(k, cur)->tag == FE_LET) {
            FastExpr lc = *fk_node(k, cur);
            if (n == cap) {
                uint32_t ncap = cap * 2u;
                FExpr *nv = (vals == lvals) ? malloc((size_t)ncap * sizeof(FExpr)) : realloc(vals, (size_t)ncap * sizeof(FExpr));
                if (!nv) { if (vals != lvals) free(vals); fk_fail(k, LEAN_RESOURCE, "let chain"); return 0; }
                if (vals == lvals) memcpy(nv, lvals, (size_t)n * sizeof(FExpr));
                vals = nv; cap = ncap;
            }
            vals[n] = n ? fk_inst_rev(k, lc.b, vals, n) : lc.b;
            ++n;
            cur = lc.extra;
        }
        FExpr out = fk_inst_rev(k, cur, vals, n);
        if (vals != lvals) free(vals);
        return out;
    }
    case FE_CONST: {
        if (!unfold_defs) return 0;
        const FastDecl *d = fk_find_decl(k, nd.a);
        if (!d || d->kind != LD_DEF) return 0;
        FLevel ibuf; uint32_t uc = 0;
        const FLevel *us = fk_const_levels(k, &nd, &ibuf, &uc);
        if (uc != d->params_count) return 0;
        if (d->hidden) k->hidden = true;
        FExpr cu = unfold_cache_get(k, e);
        if (cu) return cu;
        FExpr out = unfold_def_app(k, d, us, uc, NULL, 0);
        unfold_cache_put(k, e, out);
        return out;
    }
    case FE_PROJ: {
        FName sname = nd.a;
        uint32_t fidx = nd.b;
        FExpr obj = nd.extra;
        const FastDecl *fam = fk_find_decl(k, sname);
        if (!fam || fam->kind != LD_FAMILY || !(fam->features & LEAN_PROJECTIONS)) return 0;
        if (try_delayed && unfold_defs && fk_node(k, obj)->tag != FE_CONST && !whnf_cache_get(k, obj)) {
            FExpr susp = fk_suspended_head(k, e, fctx ? 2 : 1, false);
            if (susp || k->status) return susp;
        }
        FExpr ov = data_head(k, obj, fctx);
        if (!ov) return 0;
        if (k->version->reveals_theorems) {
            while (ov) {
                FExpr body = reveal_theorem(k, ov);
                if (!body) break;
                ov = fk_whnf(k, body, NULL);
            }
        }
        if (!ov) return 0;
        if (k->version->has_byte_arrays && (fk_node(k, ov)->tag == FE_STR || fk_node(k, ov)->tag == FE_BYTES)) {
            if (fidx == 0) {
                if (fk_node(k, ov)->tag == FE_STR) {
                    FExpr fr, to;
                    if (sname == k->n_string && fk_encoding_check(k, ov, &fr, &to) &&
                        fk_def_eq(k, fr, to, NULL)) {
                        FExpr pay = fk_literal_payload(k, ov);
                        if (pay) return pay;
                    }
                } else if (sname == k->n_byte_array) {
                    FExpr pay = fk_literal_payload(k, ov);
                    if (pay) return pay;
                }
            }
            return ov != obj ? fk_mk_proj(k, sname, fidx, ov, 1) : 0;
        }
        FExpr cf = ctor_form(k, ov);
        if (cf) {
            uint32_t cn;
            FExpr ch = get_spine(k, cf, &cn);
            const FastExpr *nch = fk_node(k, ch);
            if (nch->tag == FE_CONST) {
                const FastDecl *ctor = fk_find_decl(k, nch->a);
                if (ctor && ctor->kind == LD_CTOR && ctor->family == sname &&
                    nch->extra == ctor->params_count && fidx < ctor->fields &&
                    cn == ctor->num_params + ctor->fields)
                    return get_arg_r(k, cf, ctor->fields - fidx - 1u);
            }
        }
        return ov != obj ? fk_mk_proj(k, sname, fidx, ov, 1) : 0;
    }
    case FE_APP: {
        uint32_t n;
        FExpr h = get_spine(k, e, &n);
        FastExpr nh = *fk_node(k, h);
        if (nh.tag == FE_LAM) {
            if (try_delayed) {
                FExpr susp = fk_suspended_head(k, e, unfold_defs ? (fctx ? 2 : 1) : 0, false);
                if (susp || k->status) return susp;
            }
            FExpr local[32] = {0}, *args = n <= 32 ? local : malloc((size_t)n * sizeof(FExpr));
            if (!args) { fk_fail(k, LEAN_RESOURCE, "beta spine"); return 0; }
            collect_args(k, e, args, n);
            FExpr out = open_lambda_prefix(k, h, args, n);
            if (args != local) free(args);
            return out;
        }
        if (nh.tag == FE_CONST) {
            const FastDecl *d = fk_find_decl(k, nh.a);
            if (!d) return 0;
            if (d->hidden) k->hidden = true;
            uint32_t earity = elim_arity(d);
            if (earity && n >= earity) {
                FExpr local[32] = {0}, *args = n <= 32 ? local : malloc((size_t)n * sizeof(FExpr));
                if (!args) { fk_fail(k, LEAN_RESOURCE, "rec spine"); return 0; }
                collect_args(k, e, args, n);
                FLevel ibuf; uint32_t uc = 0;
                const FLevel *us = fk_const_levels(k, &nh, &ibuf, &uc);
                FExpr r = reduce_recursor(k, d, us, uc, args, earity, fctx);
                FExpr out = r ? fk_apply_spine(k, r, args + earity, n - earity, 1) : 0;
                if (args != local) free(args);
                return out;
            }
            if (!unfold_defs) return 0;
            /* Nat.succ: compact ONLY if arg is ALREADY literal or Nat.zero */
            if (d->name == k->n_nat_succ && d->kind == LD_CTOR && n == 1) {
                const FastExpr *na0 = fk_node(k, nd.b);
                if (na0->tag == FE_NAT || (na0->tag == FE_CONST && na0->extra == 0 && na0->a == k->n_nat_zero))
                    return fk_natural_reduce(k, e, false);
                return 0;
            }
            if (d->kind != LD_DEF) return 0;
            if (try_delayed && !d->arithmetic && !d->lookup_ctor) {
                FExpr susp = fk_suspended_head(k, e, fctx ? 2 : 1, true);
                if (susp || k->status) return susp;
            }
            if (!d->arithmetic && !d->lookup_ctor) {
                FExpr cu = unfold_cache_get(k, e);
                if (cu) return cu;
            }
            /* BEQ neutral last arg guard (exact lean_can_unfold!) */
            if (d->arithmetic == BEQ && n == 2) {
                FExpr yv = demand_head(k, nd.b, fctx);
                if (!yv || fk_node(k, yv)->tag == FE_FVAR) return 0;
            }
            FExpr local[32] = {0}, *args = n <= 32 ? local : malloc((size_t)n * sizeof(FExpr));
            if (!args) { fk_fail(k, LEAN_RESOURCE, "app spine"); return 0; }
            collect_args(k, e, args, n);
            FExpr out = 0;
            /* Numeric call (exact numeric_call in lean_eval.c!) */
            if (fk_natural_operation(k, d, n)) {
                FExpr y = (n == 2) ? operand_head(k, args[1], fctx) : 0;
                if (n == 2 && !y) { if (args != local) free(args); return 0; }
                if (n == 1 || (fk_node(k, y)->tag == FE_NAT && !fk_is_zero_numeral(k, y)) ||
                    (fk_is_zero_numeral(k, y) && (d->name == k->n_byte_get || lean_right_unit_zero(d->arithmetic)))) {
                    FExpr x = operand_head(k, args[0], fctx);
                    if (!x) { if (args != local) free(args); return 0; }
                    FExpr call = (n == 2) ? e_app2(k, h, x, y) : fk_mk_app(k, h, x, 1);
                    FExpr nr = fk_natural_reduce(k, call, false);
                    if (nr || k->status) { if (args != local) free(args); return nr; }
                }
                if (d->arithmetic == ADD) {
                    FExpr yf = ctor_form(k, y);
                    if (yf && fk_is_zero_numeral(k, yf)) {
                        out = args[0];
                        if (args != local) free(args);
                        return out;
                    }
                    if (yf && fk_node(k, yf)->tag == FE_APP &&
                        fk_node(k, fk_node(k, yf)->a)->tag == FE_CONST &&
                        fk_node(k, fk_node(k, yf)->a)->a == k->n_nat_succ) {
                        out = fk_mk_app(k, e_mono(k, k->n_nat_succ),
                                        e_app2(k, h, args[0], fk_node(k, yf)->b), 1);
                        if (args != local) free(args);
                        return out;
                    }
                }
            }
            if (fctx && fctx->need) { if (args != local) free(args); return 0; }
            FLevel ibuf; uint32_t uc = 0;
            const FLevel *us = fk_const_levels(k, &nh, &ibuf, &uc);
            out = unfold_def_app(k, d, us, uc, args, n);
            if (!d->arithmetic && !d->lookup_ctor) unfold_cache_put(k, e, out);
            if (args != local) free(args);
            return out;
        }
        /* Non-const, non-lam head (e.g., FE_LET, FE_FVAR with let-val, FE_PROJ): 1 step on head! */
        if (try_delayed && unfold_defs && fctx && nh.tag != FE_FVAR) {
            FExpr susp = fk_suspended_head(k, e, 2, false);
            if (susp || k->status) return susp;
        }
        FExpr hv = head_step_internal(k, h, unfold_defs, fctx);
        if (!hv || hv == h) return 0;
        FExpr local[32] = {0}, *args = n <= 32 ? local : malloc((size_t)n * sizeof(FExpr));
        if (!args) { fk_fail(k, LEAN_RESOURCE, "under app"); return 0; }
        collect_args(k, e, args, n);
        FExpr out = fk_apply_spine(k, hv, args, n, 1);
        if (args != local) free(args);
        return out;
    }
    default:
        return 0;
    }
}

/* Cached 1-step transition lookup (2-way per-decl + cross-decl closed-mono pers_head!) */
static FExpr head_step_internal(FastKernel *k, FExpr e, bool unfold_defs, FastForceCtx *fctx) {
    if (!e || !fk_tick(k)) return 0;
    if (k->expanding || (fctx && fctx->need))
        return head_step_uncached(k, e, unfold_defs, fctx);
    uint32_t mode = (unfold_defs ? 1u : 0u) | (fctx ? 2u : 0u);
    bool pers_ok = unfold_defs && !fexpr_is_eph(e) && fk_is_closed_mono(k, e);
    uint32_t pslot = 0;
    if (pers_ok) {
        pslot = pair_slot(e, mode, k->pers_head_mask);
        FastCache1 pc = k->pers_head[pslot];
        if (pc.stamp == k->cache_epoch && pc.key == e &&
            (pc.meta & 3u) == mode && (!(pc.meta & CACHE_HIDDEN_BIT) || k->hidden) &&
            ((pc.meta >> 2) & 0x1fffffffu) <= k->decl_limit)
            return pc.val;
    }
    uint32_t hslot = pair_slot(e, mode, k->decl_head_mask);
    FastCache1 hc0 = k->decl_head[hslot];
    if (hc0.stamp == k->decl_stamp && hc0.key == e &&
        (hc0.meta & ~CACHE_HIDDEN_BIT) == mode && (!(hc0.meta & CACHE_HIDDEN_BIT) || k->hidden))
        return hc0.val;
    FastCache1 hc1 = k->decl_head[hslot ^ 1u];
    if (hc1.stamp == k->decl_stamp && hc1.key == e &&
        (hc1.meta & ~CACHE_HIDDEN_BIT) == mode && (!(hc1.meta & CACHE_HIDDEN_BIT) || k->hidden))
        return hc1.val;
    uint32_t eph_before = k->eph_len;
    FExpr out = head_step_uncached(k, e, unfold_defs, fctx);
    if (out && !k->status && (!fctx || !fctx->need)) {
        uint32_t meta = mode | (k->hidden ? CACHE_HIDDEN_BIT : 0u);
        if (k->decl_head[hslot].stamp == k->decl_stamp && k->decl_head[hslot].key != e)
            k->decl_head[hslot ^ 1u] = k->decl_head[hslot];
        k->decl_head[hslot] = (FastCache1){e, out, k->decl_stamp, meta};
        if (pers_ok && fk_is_closed_mono(k, out) && (k->eph_len - eph_before <= 128u)) {
            FExpr pout = pers_admit_val(k, 3u + mode, e, out);
            if (pout && k->decl_count <= 0x1fffffffu) {
                uint32_t pmeta = meta | (k->decl_count << 2);
                k->pers_head[pslot] = (FastCache1){e, pout, k->cache_epoch, pmeta};
            }
        }
    }
    return out;
}

FExpr fk_head_step(FastKernel *k, FExpr e, bool unfold_defs, FExpr *force) {
    (void)force;
    return head_step_internal(k, e, unfold_defs, NULL);
}

FExpr fk_whnf_core(FastKernel *k, FExpr e, bool unfold_defs, FastTraceBuf *tr) {
    (void)tr;
    if (!e || !fk_tick(k)) return 0;
    ++k->stats.whnf_calls;
    if (is_trivial_whnf(k, e)) return e;
    if (!unfold_defs) {
        FExpr cur = e;
        while (!k->status) {
            FExpr nxt = head_step_internal(k, cur, false, NULL);
            if (!nxt || nxt == cur) break;
            cur = nxt;
        }
        return k->status ? 0 : cur;
    }
    FExpr cached = whnf_cache_get(k, e);
    if (cached) return cached;

    /* Heap-iterative closure loop (matches lean_head_closure in lean_eval.c!) */
    typedef struct {
        FExpr   source, term;
        FExpr   fk[2], fv[2];
        uint8_t n;
    } WhnfFrame;

    WhnfFrame goal = {.source = e, .term = e, .n = 0};
    WhnfFrame *parents = NULL;
    size_t depth = 0, cap = 0;
    FExpr result = 0;

    while (!k->status) {
        FastForceCtx fctx = {.need = 0, .fk = {goal.fk[0], goal.fk[1]}, .fv = {goal.fv[0], goal.fv[1]}, .n = goal.n};
        FExpr nxt = head_step_internal(k, goal.term, true, &fctx);
        if (k->status) break;
        if (fctx.need) {
            if (depth == cap) {
                size_t ncap = cap ? cap * 2u : 64u;
                WhnfFrame *np = realloc(parents, ncap * sizeof(WhnfFrame));
                if (!np) { fk_fail(k, LEAN_RESOURCE, "whnf stack"); break; }
                parents = np; cap = ncap;
            }
            parents[depth++] = goal;
            goal = (WhnfFrame){.source = fctx.need, .term = fctx.need, .n = 0};
            continue;
        }
        if (nxt && nxt != goal.term) {
            goal.term = nxt;
            goal.n = 0;
            if (is_trivial_whnf(k, goal.term)) goto finish_goal;
            FExpr tail = whnf_cache_get(k, goal.term);
            if (!tail) continue;
            goal.term = tail;
        }
    finish_goal:
        whnf_cache_put(k, goal.source, goal.term);
        if (!depth) { result = goal.term; break; }
        FExpr c_src = goal.source, c_val = goal.term;
        goal = parents[--depth];
        if (goal.n < 2) {
            goal.fk[goal.n] = c_src;
            goal.fv[goal.n] = c_val;
            ++goal.n;
        } else {
            goal.fk[0] = goal.fk[1]; goal.fv[0] = goal.fv[1];
            goal.fk[1] = c_src;      goal.fv[1] = c_val;
        }
    }
    free(parents);
    return k->status ? 0 : result;
}

FExpr fk_whnf(FastKernel *k, FExpr e, FastTraceBuf *tr) {
    return fk_whnf_core(k, e, true, tr);
}

FExpr fk_unfold_once(FastKernel *k, FExpr e) {
    if (!e) return 0;
    FExpr hit = unfold_cache_get(k, e);
    if (hit) return hit;
    uint32_t n;
    FExpr h = get_spine(k, e, &n);
    FastExpr nh = *fk_node(k, h);
    if (nh.tag != FE_CONST) return 0;
    const FastDecl *d = fk_find_decl(k, nh.a);
    if (!d || d->kind != LD_DEF) return 0;
    FLevel ibuf; uint32_t uc = 0;
    const FLevel *us = fk_const_levels(k, &nh, &ibuf, &uc);
    if (uc != d->params_count) return 0;
    if (d->hidden) k->hidden = true;
    FExpr out = 0;
    if (!n) {
        out = unfold_def_app(k, d, us, uc, NULL, 0);
    } else {
        FExpr local[32] = {0}, *args = n <= 32 ? local : malloc((size_t)n * sizeof(FExpr));
        if (!args) { fk_fail(k, LEAN_RESOURCE, "unfold once"); return 0; }
        collect_args(k, e, args, n);
        out = unfold_def_app(k, d, us, uc, args, n);
        if (args != local) free(args);
    }
    unfold_cache_put(k, e, out);
    return out;
}

/* =========================================================================
 * 4. Type Inference & Checking (Delayed Binder-to-FVar Environment + Shared
 *    Spine Stop + Zero-Allocation Dual-Template Argument & Return-Type Check!)
 *
 * Key invariants:
 * - Closed subterms (lbb == 0) immediately drop env_n -> 0 in ONE instruction
 *   and hit decl_infer / pers_infer with zero context-key overhead!
 * - Interleaved binders (app-lam, let-ladder, beta-ladder, 65536 nested lets)
 *   push FE_FVAR handles onto k->benv in O(1) with ZERO eager body instantiation,
 *   while collision-free env_infer (stamped by monotonic benv_epoch) keeps open
 *   shared DAGs strictly O(|DAG|) instead of O(N^2) or O(2^N)!
 * - Dependent FE_APP arguments pass (dom_tmpl, args + start, pos - start) directly
 *   into check_env_tmpl, lazily materializing only arguments actually referenced
 *   by dependent Pi domains or return templates.
 * ========================================================================= */

static inline bool benv_ensure(FastKernel *k, uint32_t need) {
    if (__builtin_expect(need <= k->benv_cap, 1)) return true;
    uint32_t ncap = k->benv_cap ? k->benv_cap * 2u : 256u;
    while (ncap < need) ncap *= 2u;
    FExpr *nb = realloc(k->benv, (size_t)ncap * sizeof(*nb));
    if (!nb) return fk_fail(k, LEAN_RESOURCE, "binder env");
    k->benv = nb;
    k->benv_cap = ncap;
    return true;
}

static inline bool benv_enter(FastKernel *k, uint32_t env_base, uint32_t env_n,
                              uint32_t *saved_len, uint32_t *cur_base) {
    *saved_len = k->benv_len;
    if (env_n == 0u) {
        *cur_base = k->benv_len;
        return true;
    }
    if (__builtin_expect(env_base + env_n == k->benv_len, 1)) {
        *cur_base = env_base;
        return true;
    }
    if (!benv_ensure(k, k->benv_len + env_n)) return false;
    *cur_base = k->benv_len;
    memcpy(k->benv + k->benv_len, k->benv + env_base, (size_t)env_n * sizeof(FExpr));
    k->benv_len += env_n;
    return true;
}

static inline bool benv_push(FastKernel *k, FExpr fve) {
    if (!benv_ensure(k, k->benv_len + 1u)) return false;
    k->benv[k->benv_len++] = fve;
    return true;
}

static inline uint32_t benv_next_epoch(FastKernel *k) {
    if (__builtin_expect(++k->benv_epoch == 0u, 0)) {
        memset(k->env_infer, 0, ((size_t)k->env_infer_mask + 1u) * sizeof(FastCache1));
        k->benv_epoch = 1u;
    }
    return k->benv_epoch;
}

static inline FExpr benv_mat(FastKernel *k, FExpr e, uint32_t env_base, uint32_t env_n) {
    if (!env_n) return e;
    const FastExpr *nd = fk_node(k, e);
    if (nd->lbb == 0) return e;
    if (nd->tag == FE_BVAR)
        return (nd->a < env_n) ? k->benv[env_base + env_n - 1u - nd->a] : e;
    return fk_inst_rev(k, e, k->benv + env_base, env_n);
}

static inline FExpr inst_rev_fast(FastKernel *k, FExpr e, const FExpr *fes, uint32_t m) {
    if (!m) return e;
    const FastExpr *nd = fk_node(k, e);
    if (nd->lbb == 0) return e;
    if (nd->tag == FE_BVAR)
        return (nd->a < m) ? fes[m - 1u - nd->a] : e;
    return fk_inst_rev(k, e, fes, m);
}

/* L2 working-set eagerness gate: keep canonical locally-nameless sharing across
 * depths while shallow (lctx_depth <= 64) and L2-resident (<= 32K binder-inst
 * eph nodes = 512 KiB); automatically switch to zero-alloc delayed benv once a
 * deep binder ladder threatens super-linear instantiation growth. */
static inline bool benv_should_eager(const FastKernel *k) {
    return k->lctx_depth <= 64u && k->decl_benv_inst_eph < 32768u;
}

static inline FExpr decl_infer_get(FastKernel *k, FExpr e, uint32_t ds) {
    FastCache1 c0 = k->decl_infer[ds];
    if (c0.stamp == k->decl_stamp && c0.key == e && (!(c0.meta & CACHE_HIDDEN_BIT) || k->hidden)) {
        ++k->stats.infer_hits;
        return c0.val;
    }
    FastCache1 c1 = k->decl_infer[ds ^ 1u];
    if (c1.stamp == k->decl_stamp && c1.key == e && (!(c1.meta & CACHE_HIDDEN_BIT) || k->hidden)) {
        ++k->stats.infer_hits;
        return c1.val;
    }
    return 0;
}

static inline void decl_infer_put(FastKernel *k, FExpr e, FExpr val, uint32_t meta, uint32_t ds) {
    if (k->decl_infer[ds].stamp == k->decl_stamp && k->decl_infer[ds].key != e)
        k->decl_infer[ds ^ 1u] = k->decl_infer[ds];
    k->decl_infer[ds] = (FastCache1){e, val, k->decl_stamp, meta};
}

static inline FExpr env_infer_get(FastKernel *k, FExpr e, uint32_t env_ep, uint32_t es) {
    FastCache1 c0 = k->env_infer[es];
    if (c0.stamp == env_ep && c0.key == e && (!(c0.meta & CACHE_HIDDEN_BIT) || k->hidden)) {
        ++k->stats.infer_hits;
        return c0.val;
    }
    FastCache1 c1 = k->env_infer[es ^ 1u];
    if (c1.stamp == env_ep && c1.key == e && (!(c1.meta & CACHE_HIDDEN_BIT) || k->hidden)) {
        ++k->stats.infer_hits;
        return c1.val;
    }
    return 0;
}

static inline void env_infer_put(FastKernel *k, FExpr e, FExpr val, uint32_t meta, uint32_t env_ep, uint32_t es) {
    if (k->env_infer[es].stamp == env_ep && k->env_infer[es].key != e)
        k->env_infer[es ^ 1u] = k->env_infer[es];
    k->env_infer[es] = (FastCache1){e, val, env_ep, meta};
}

static inline bool env_infer_has(const FastKernel *k, FExpr e, uint32_t env_ep) {
    uint32_t es = mix32_c(e ^ (env_ep * 0x9e3779b9u)) & k->env_infer_mask;
    FastCache1 c0 = k->env_infer[es], c1 = k->env_infer[es ^ 1u];
    return (c0.stamp == env_ep && c0.key == e && (!(c0.meta & CACHE_HIDDEN_BIT) || k->hidden)) ||
           (c1.stamp == env_ep && c1.key == e && (!(c1.meta & CACHE_HIDDEN_BIT) || k->hidden));
}

static inline bool infer_cache_has(const FastKernel *k, FExpr e) {
    if (!fexpr_is_eph(e) && fk_is_closed_mono(k, e)) {
        if (pers_infer_get(k, e)) return true;
    }
    uint32_t ds = mix32_c(e) & k->decl_infer_mask;
    FastCache1 c0 = k->decl_infer[ds], c1 = k->decl_infer[ds ^ 1u];
    return (c0.stamp == k->decl_stamp && c0.key == e && (!(c0.meta & CACHE_HIDDEN_BIT) || k->hidden)) ||
           (c1.stamp == k->decl_stamp && c1.key == e && (!(c1.meta & CACHE_HIDDEN_BIT) || k->hidden));
}

static bool check_env_tmpl(FastKernel *k, FExpr e, uint32_t env_base, uint32_t env_n, uint32_t env_ep,
                           FExpr exp_tmpl, const FExpr *exp_args, uint32_t exp_n,
                           const FLevelSubst *exp_ls);

static inline bool check_closed(FastKernel *k, FExpr e, FExpr expected) {
    return check_env_tmpl(k, e, 0u, 0u, 0u, expected, NULL, 0, NULL);
}

static inline bool eq_tmpl_opt(FastKernel *k,
                               FExpr a_t, const FExpr *a_a, uint32_t a_n, const FLevelSubst *a_ls,
                               FExpr b_t, const FExpr *b_a, uint32_t b_n, const FLevelSubst *b_ls) {
    return (a_ls || b_ls)
        ? fk_eq_tmpl_lvl(k, a_t, a_a, a_n, a_ls, b_t, b_a, b_n, b_ls)
        : fk_eq_tmpl_tmpl(k, a_t, a_a, a_n, b_t, b_a, b_n);
}

static inline FExpr inst_tmpl_opt(FastKernel *k, FExpr t, const FExpr *a, uint32_t n, const FLevelSubst *ls) {
    if (ls) return fk_inst_rev_lvl(k, t, a, n, ls);
    return n ? fk_inst_rev(k, t, a, n) : t;
}

static inline bool ensure_mat_range(FastKernel *k, const FExpr *args, FExpr *mat,
                                    uint32_t start, uint32_t count,
                                    uint32_t env_base, uint32_t env_n) {
    for (uint32_t j = 0; j < count; ++j) {
        if (!mat[start + j]) {
            FExpr v = benv_mat(k, args[start + j], env_base, env_n);
            if (!v) return false;
            mat[start + j] = v;
        }
    }
    return true;
}

static FExpr infer_env(FastKernel *k, FExpr e, uint32_t env_base, uint32_t env_n, uint32_t env_ep);

static inline FExpr infer_closed(FastKernel *k, FExpr e) {
    return infer_env(k, e, 0u, 0u, 0u);
}

static __attribute__((noinline)) FExpr infer_closed_const(FastKernel *k, FastExpr nd) {
    const FastDecl *d = reference_decl(k, nd.a);
    FLevel ibuf; uint32_t uc = 0;
    const FLevel *us = fk_const_levels(k, &nd, &ibuf, &uc);
    if (!d || uc != d->params_count) return 0;
    return uc ? fk_inst_levels(k, d->type, &k->fn_pool[d->params_off], us, uc) : d->type;
}

static __attribute__((noinline)) FExpr infer_env_app(FastKernel *k, FExpr e, FastExpr nd,
                                                     uint32_t env_base, uint32_t env_n, uint32_t env_ep) {
    /* Stop spine at shared DAG prefixes or already-cached prefixes! */
    uint32_t n = 1u;
    FExpr h = nd.a;
    while (fk_node(k, h)->tag == FE_APP) {
        const FastExpr *nh = fk_node(k, h);
        bool hit = (env_n && nh->lbb != 0) ? env_infer_has(k, h, env_ep) : infer_cache_has(k, h);
        if ((nh->flags & FE_F_SHARED) || hit)
            break;
        h = nh->a;
        ++n;
    }
    FExpr lraw[32], lmat[32];
    FExpr *args = n <= 32 ? lraw : malloc((size_t)n * sizeof(FExpr));
    FExpr *mat = NULL;
    if (!args) { fk_fail(k, LEAN_RESOURCE, "infer app"); return 0; }
    if (env_n) {
        if (n <= 32u) {
            mat = lmat;
            memset(lmat, 0, (size_t)n * sizeof(FExpr));
        } else {
            mat = calloc((size_t)n, sizeof(FExpr));
            if (!mat) { if (args != lraw) free(args); fk_fail(k, LEAN_RESOURCE, "infer app mat"); return 0; }
        }
    }
    collect_args(k, e, args, n);
    FExpr fty = 0;
    FName ploc[16];
    FLevel uloc[16];
    FLevelSubst poly_ls_val = {NULL, NULL, 0};
    const FLevelSubst *poly_ls = NULL;
    FastExpr nhv = *fk_node(k, h);
    if (nhv.tag == FE_CONST && nhv.extra > 0 && nhv.extra <= 16u) {
        const FastDecl *d = reference_decl(k, nhv.a);
        FLevel ibuf; uint32_t uc = 0;
        const FLevel *us_raw = fk_const_levels(k, &nhv, &ibuf, &uc);
        if (d && uc == d->params_count) {
            memcpy(uloc, us_raw, (size_t)uc * sizeof(FLevel));
            bool hot = false;
            FExpr probed = fk_inst_levels_probe(k, d->type, &k->fn_pool[d->params_off], uloc, uc, &hot);
            if (probed) {
                fty = probed;
            } else if (!hot && fk_node(k, d->type)->tag == FE_PI) {
                memcpy(ploc, &k->fn_pool[d->params_off], (size_t)uc * sizeof(FName));
                poly_ls_val = (FLevelSubst){ploc, uloc, uc};
                poly_ls = &poly_ls_val;
                fty = d->type;
            } else {
                fty = fk_inst_levels(k, d->type, &k->fn_pool[d->params_off], uloc, uc);
            }
        }
    } else {
        fty = infer_env(k, h, env_base, env_n, env_ep);
    }
    uint32_t pos = 0;
    while (fty && pos < n) {
        if (fk_node(k, fty)->tag != FE_PI) {
            if (poly_ls) {
                fty = fk_inst_levels(k, fty, poly_ls->p, poly_ls->v, poly_ls->n);
                poly_ls = NULL;
                if (!fty) break;
            }
            if (fk_node(k, fty)->tag != FE_PI) {
                fty = fk_whnf(k, fty, NULL);
                if (!fty || fk_node(k, fty)->tag != FE_PI) { fty = 0; break; }
            }
        }
        uint32_t start = pos;
        FExpr cur_pi = fty;
        while (pos < n && fk_node(k, cur_pi)->tag == FE_PI) {
            FExpr dom_tmpl = fk_node(k, cur_pi)->a;
            uint32_t dn = (pos > start && fk_node(k, dom_tmpl)->lbb != 0) ? (pos - start) : 0u;
            const FExpr *dom_args = NULL;
            if (dn) {
                if (env_n) {
                    if (!ensure_mat_range(k, args, mat, start, dn, env_base, env_n)) { fty = 0; break; }
                    dom_args = mat + start;
                } else {
                    dom_args = args + start;
                }
            }
            if (!check_env_tmpl(k, args[pos], env_base, env_n, env_ep, dom_tmpl, dom_args, dn, poly_ls)) { fty = 0; break; }
            cur_pi = fk_node(k, cur_pi)->b;
            ++pos;
        }
        if (!fty) break;
        uint32_t rcnt = (fk_node(k, cur_pi)->lbb != 0) ? (pos - start) : 0u;
        const FExpr *rargs = NULL;
        if (rcnt) {
            if (env_n) {
                if (!ensure_mat_range(k, args, mat, start, rcnt, env_base, env_n)) { fty = 0; break; }
                rargs = mat + start;
            } else {
                rargs = args + start;
            }
        }
        fty = inst_tmpl_opt(k, cur_pi, rargs, rcnt, poly_ls);
        poly_ls = NULL;
    }
    if (args != lraw) free(args);
    if (mat && mat != lmat) free(mat);
    return fty;
}

static __attribute__((noinline)) FExpr infer_env_lam(FastKernel *k, FExpr e,
                                                     uint32_t env_base, uint32_t env_n, uint32_t env_ep) {
    uint32_t saved_benv = 0, cur_base = 0;
    if (!benv_enter(k, env_base, env_n, &saved_benv, &cur_base)) return 0;
    uint32_t lfvs[32], *fvs = lfvs;
    FExpr    ldoms[32], *doms = ldoms;
    uint32_t cap = 32, m = 0;
    FExpr cur = e, out = 0;
    bool ok = true;
    while (fk_node(k, cur)->tag == FE_LAM) {
        FastExpr lc = *fk_node(k, cur);
        if (m == cap) {
            uint32_t ncap = cap * 2u;
            uint32_t *nfv = (fvs == lfvs) ? malloc(ncap * sizeof(uint32_t)) : realloc(fvs, ncap * sizeof(uint32_t));
            FExpr *ndm = (doms == ldoms) ? malloc(ncap * sizeof(FExpr)) : realloc(doms, ncap * sizeof(FExpr));
            if (!nfv || !ndm) {
                for (uint32_t i = m; i > 0; --i) fk_pop_local(k, fvs[i - 1u]);
                k->benv_len = saved_benv;
                if (nfv && nfv != lfvs) free(nfv); else if (fvs != lfvs) free(fvs);
                if (ndm && ndm != ldoms) free(ndm); else if (doms != ldoms) free(doms);
                fk_fail(k, LEAN_RESOURCE, "lam telescope");
                return 0;
            }
            if (fvs == lfvs) memcpy(nfv, lfvs, m * sizeof(uint32_t));
            if (doms == ldoms) memcpy(ndm, ldoms, m * sizeof(FExpr));
            fvs = nfv; doms = ndm; cap = ncap;
        }
        uint32_t cur_n = env_n + m;
        FExpr dom = benv_mat(k, lc.a, cur_base, cur_n);
        if (!dom) { ok = false; break; }
        FExpr dty = infer_closed(k, dom);
        if (dty && fk_node(k, dty)->tag != FE_SORT) dty = fk_whnf(k, dty, NULL);
        if (!dty || fk_node(k, dty)->tag != FE_SORT) { ok = false; break; }
        uint32_t fv = fk_push_local(k, dom, 0);
        if (fv == UINT32_MAX) { ok = false; break; }
        FExpr fve = fk_mk_fvar(k, fv);
        if (!fve || !benv_push(k, fve)) { fk_pop_local(k, fv); ok = false; break; }
        if (env_n == 0u) doms[m] = lc.a;
        else doms[m] = (m && (fk_node(k, dom)->flags & FE_F_HAS_FVAR)) ? fk_abstract(k, dom, fvs, m) : dom;
        if (!doms[m]) { fk_pop_local(k, fv); --k->benv_len; ok = false; break; }
        fvs[m] = fv;
        ++m;
        cur = lc.b;
    }
    FExpr bty = 0;
    if (ok) {
        if (env_n == 0u && m > 0u && benv_should_eager(k)) {
            uint32_t e0 = k->eph_len;
            FExpr body = inst_rev_fast(k, cur, k->benv + cur_base, m);
            k->decl_benv_inst_eph += k->eph_len - e0;
            bty = body ? infer_closed(k, body) : 0;
        } else {
            uint32_t next_ep = m ? benv_next_epoch(k) : env_ep;
            bty = infer_env(k, cur, cur_base, env_n + m, next_ep);
        }
    }
    for (uint32_t i = m; i > 0; --i) fk_pop_local(k, fvs[i - 1u]);
    k->benv_len = saved_benv;
    if (ok && bty) {
        FExpr res = fk_abstract(k, bty, fvs, m);
        for (uint32_t i = m; res && i > 0; --i)
            res = fk_mk_pi(k, doms[i - 1u], res, 1);
        out = res;
    }
    if (fvs != lfvs) free(fvs);
    if (doms != ldoms) free(doms);
    return out;
}

static __attribute__((noinline)) FExpr infer_env_pi(FastKernel *k, FExpr e,
                                                    uint32_t env_base, uint32_t env_n, uint32_t env_ep) {
    uint32_t saved_benv = 0, cur_base = 0;
    if (!benv_enter(k, env_base, env_n, &saved_benv, &cur_base)) return 0;
    uint32_t lfvs[32], *fvs = lfvs;
    FLevel   lus[32],  *us  = lus;
    uint32_t cap = 32, m = 0;
    FExpr cur = e, out = 0;
    bool ok = true;
    while (fk_node(k, cur)->tag == FE_PI) {
        FastExpr lc = *fk_node(k, cur);
        if (m == cap) {
            uint32_t ncap = cap * 2u;
            uint32_t *nfv = (fvs == lfvs) ? malloc(ncap * sizeof(uint32_t)) : realloc(fvs, ncap * sizeof(uint32_t));
            FLevel *nu = (us == lus) ? malloc(ncap * sizeof(FLevel)) : realloc(us, ncap * sizeof(FLevel));
            if (!nfv || !nu) {
                for (uint32_t i = m; i > 0; --i) fk_pop_local(k, fvs[i - 1u]);
                k->benv_len = saved_benv;
                if (nfv && nfv != lfvs) free(nfv); else if (fvs != lfvs) free(fvs);
                if (nu && nu != lus) free(nu); else if (us != lus) free(us);
                fk_fail(k, LEAN_RESOURCE, "pi telescope");
                return 0;
            }
            if (fvs == lfvs) memcpy(nfv, lfvs, m * sizeof(uint32_t));
            if (us == lus) memcpy(nu, lus, m * sizeof(FLevel));
            fvs = nfv; us = nu; cap = ncap;
        }
        FExpr dom = benv_mat(k, lc.a, cur_base, env_n + m);
        if (!dom) { ok = false; break; }
        FExpr dty = infer_closed(k, dom);
        if (dty && fk_node(k, dty)->tag != FE_SORT) dty = fk_whnf(k, dty, NULL);
        if (!dty || fk_node(k, dty)->tag != FE_SORT) { ok = false; break; }
        us[m] = fk_node(k, dty)->a;
        uint32_t fv = fk_push_local(k, dom, 0);
        if (fv == UINT32_MAX) { ok = false; break; }
        FExpr fve = fk_mk_fvar(k, fv);
        if (!fve || !benv_push(k, fve)) { fk_pop_local(k, fv); ok = false; break; }
        fvs[m] = fv;
        ++m;
        cur = lc.b;
    }
    FExpr bty = 0;
    if (ok) {
        if (env_n == 0u && m > 0u && benv_should_eager(k)) {
            uint32_t e0 = k->eph_len;
            FExpr body = inst_rev_fast(k, cur, k->benv + cur_base, m);
            k->decl_benv_inst_eph += k->eph_len - e0;
            bty = body ? infer_closed(k, body) : 0;
        } else {
            uint32_t next_ep = m ? benv_next_epoch(k) : env_ep;
            bty = infer_env(k, cur, cur_base, env_n + m, next_ep);
        }
        if (bty && fk_node(k, bty)->tag != FE_SORT) bty = fk_whnf(k, bty, NULL);
    }
    for (uint32_t i = m; i > 0; --i) fk_pop_local(k, fvs[i - 1u]);
    k->benv_len = saved_benv;
    if (ok && bty && fk_node(k, bty)->tag == FE_SORT) {
        if (env_n == 0u && e == k->last_form_expr) {
            uint64_t pmask = 0;
            uint32_t lim = m < 64u ? m : 64u;
            for (uint32_t i = 0; i < lim; ++i)
                if (fk_lvl_eq(k, us[i], 0)) pmask |= UINT64_C(1) << i;
            k->last_form_prop_mask = pmask;
        }
        FLevel v = fk_node(k, bty)->a;
        for (uint32_t i = m; i > 0; --i) v = fk_lvl_product(k, us[i - 1u], v);
        out = fk_mk_sort(k, v, 1);
    }
    if (fvs != lfvs) free(fvs);
    if (us != lus) free(us);
    return out;
}

static __attribute__((noinline)) FExpr infer_env_let(FastKernel *k, FExpr e,
                                                     uint32_t env_base, uint32_t env_n, uint32_t env_ep) {
    uint32_t saved_benv = 0, cur_base = 0;
    if (!benv_enter(k, env_base, env_n, &saved_benv, &cur_base)) return 0;
    uint32_t lfvs[32], *fvs = lfvs;
    FExpr    lvals[32], *vals = lvals;
    uint32_t cap = 32, m = 0;
    FExpr cur = e, out = 0;
    bool ok = true;
    while (fk_node(k, cur)->tag == FE_LET) {
        FastExpr lc = *fk_node(k, cur);
        if (m == cap) {
            uint32_t ncap = cap * 2u;
            uint32_t *nfv = (fvs == lfvs) ? malloc(ncap * sizeof(uint32_t)) : realloc(fvs, ncap * sizeof(uint32_t));
            FExpr *nvl = (vals == lvals) ? malloc(ncap * sizeof(FExpr)) : realloc(vals, ncap * sizeof(FExpr));
            if (!nfv || !nvl) {
                for (uint32_t i = m; i > 0; --i) fk_pop_local(k, fvs[i - 1u]);
                k->benv_len = saved_benv;
                if (nfv && nfv != lfvs) free(nfv); else if (fvs != lfvs) free(fvs);
                if (nvl && nvl != lvals) free(nvl); else if (vals != lvals) free(vals);
                fk_fail(k, LEAN_RESOURCE, "let telescope");
                return 0;
            }
            if (fvs == lfvs) memcpy(nfv, lfvs, m * sizeof(uint32_t));
            if (vals == lvals) memcpy(nvl, lvals, m * sizeof(FExpr));
            fvs = nfv; vals = nvl; cap = ncap;
        }
        uint32_t cur_n = env_n + m;
        FExpr ty = benv_mat(k, lc.a, cur_base, cur_n);
        if (!ty) { ok = false; break; }
        FExpr ty_sort = infer_closed(k, ty);
        if (ty_sort && fk_node(k, ty_sort)->tag != FE_SORT) ty_sort = fk_whnf(k, ty_sort, NULL);
        if (!ty_sort || fk_node(k, ty_sort)->tag != FE_SORT) { ok = false; break; }
        FExpr val = benv_mat(k, lc.b, cur_base, cur_n);
        if (!val || !check_closed(k, val, ty)) { ok = false; break; }
        uint32_t fv = fk_push_local(k, ty, val);
        if (fv == UINT32_MAX) { ok = false; break; }
        FExpr fve = fk_mk_fvar(k, fv);
        if (!fve || !benv_push(k, fve)) { fk_pop_local(k, fv); ok = false; break; }
        fvs[m] = fv;
        vals[m] = m ? subst_fvars(k, val, fvs, vals, m) : val;
        ++m;
        cur = lc.extra;
    }
    FExpr bty = 0;
    if (ok) {
        if (env_n == 0u && m > 0u && benv_should_eager(k)) {
            uint32_t e0 = k->eph_len;
            FExpr body = inst_rev_fast(k, cur, k->benv + cur_base, m);
            k->decl_benv_inst_eph += k->eph_len - e0;
            bty = body ? infer_closed(k, body) : 0;
        } else {
            uint32_t next_ep = m ? benv_next_epoch(k) : env_ep;
            bty = infer_env(k, cur, cur_base, env_n + m, next_ep);
        }
    }
    for (uint32_t i = m; i > 0; --i) fk_pop_local(k, fvs[i - 1u]);
    k->benv_len = saved_benv;
    if (ok && bty) out = subst_fvars(k, bty, fvs, vals, m);
    if (fvs != lfvs) free(fvs);
    if (vals != lvals) free(vals);
    return out;
}

static __attribute__((noinline)) FExpr infer_env_proj(FastKernel *k, FastExpr nd,
                                                      uint32_t env_base, uint32_t env_n, uint32_t env_ep) {
    FExpr obj_ty = infer_env(k, nd.extra, env_base, env_n, env_ep);
    if (!obj_ty) return 0;
    obj_ty = fk_whnf(k, obj_ty, NULL);
    if (!obj_ty) return 0;
    FExpr sort_ty = infer_closed(k, obj_ty);
    if (sort_ty && fk_node(k, sort_ty)->tag != FE_SORT) sort_ty = fk_whnf(k, sort_ty, NULL);
    if (!sort_ty || fk_node(k, sort_ty)->tag != FE_SORT) return 0;
    bool proof = gives_proofs_only(k, fk_node(k, sort_ty)->a);
    FExpr obj_mat = benv_mat(k, nd.extra, env_base, env_n);
    if (!obj_mat) return 0;
    uint32_t dep = UINT32_MAX;
    FExpr fty = field_type_of(k, obj_mat, obj_ty, nd.a, nd.b, proof ? &dep : NULL);
    if (!fty) return 0;
    if (proof) {
        if (dep != UINT32_MAX && !infer_closed(k, fk_mk_proj(k, nd.a, dep, obj_mat, 1)))
            return 0;
        if (!check_closed(k, fty, k->e_prop)) return 0;
    }
    return fty;
}

static FExpr infer_env(FastKernel *k, FExpr e, uint32_t env_base, uint32_t env_n, uint32_t env_ep) {
    if (!e || !fk_tick(k)) return 0;
    ++k->stats.infer_calls;

    FastExpr nd = *fk_node(k, e);
    if (env_n && nd.lbb == 0) env_n = 0u;
    /* Fast path for trivial leaves (2-5 instructions; ZERO stack canary; never pollute infer caches!) */
    switch ((FExprTag)nd.tag) {
    case FE_BVAR: {
        if (nd.a >= env_n) return 0;
        FExpr fve = k->benv[env_base + env_n - 1u - nd.a];
        uint32_t fv = fk_node(k, fve)->a;
        return (fv < k->next_fvar && k->lctx[fv].active) ? k->lctx[fv].type : 0;
    }
    case FE_FVAR:
        return (nd.a < k->next_fvar && k->lctx[nd.a].active) ? k->lctx[nd.a].type : 0;
    case FE_SORT:
        return fk_mk_sort(k, fk_lvl_succ(k, nd.a), 1);
    case FE_NAT: case FE_STR: case FE_BYTES:
        return fk_literal_type(k, e);
    default:
        break;
    }

    bool closed_mono = !env_n && !fexpr_is_eph(e) && fk_is_closed_mono(k, e);
    uint32_t ds = 0u, es = 0u;
    if (!env_n) {
        if (__builtin_expect(k->diag_failed_exp != NULL, 0) &&
            k->lctx_depth == 0u && fexpr_is_exp(e) && e < k->diag_failed_len &&
            (k->diag_failed_exp[e >> 3] & (1u << (e & 7u)))) {
            return 0;
        }
        if (closed_mono) {
            FExpr phit = pers_infer_get(k, e);
            if (phit) {
                ++k->stats.infer_pers_hits;
                return phit;
            }
        }
        ds = mix32_c(e) & k->decl_infer_mask;
        FExpr hit = decl_infer_get(k, e, ds);
        if (hit) return hit;
    } else {
        es = mix32_c(e ^ (env_ep * 0x9e3779b9u)) & k->env_infer_mask;
        FExpr hit = env_infer_get(k, e, env_ep, es);
        if (hit) return hit;
    }

    FExpr out = 0;
    switch ((FExprTag)nd.tag) {
    case FE_CONST: out = infer_closed_const(k, nd); break;
    case FE_APP:   out = infer_env_app(k, e, nd, env_base, env_n, env_ep); break;
    case FE_LAM:   out = infer_env_lam(k, e, env_base, env_n, env_ep); break;
    case FE_PI:    out = infer_env_pi(k, e, env_base, env_n, env_ep); break;
    case FE_LET:   out = infer_env_let(k, e, env_base, env_n, env_ep); break;
    case FE_PROJ:  out = infer_env_proj(k, nd, env_base, env_n, env_ep); break;
    default:       return 0;
    }

    if (out && !k->status) {
        uint32_t meta = k->hidden ? CACHE_HIDDEN_BIT : 0u;
        if (!env_n) {
            decl_infer_put(k, e, out, meta, ds);
            if (closed_mono && ((nd.flags & FE_F_SHARED) || fexpr_is_pers(e)) && fk_is_closed_mono(k, out))
                pers_infer_put(k, e, out);
        } else {
            env_infer_put(k, e, out, meta, env_ep, es);
        }
    } else if (__builtin_expect(k->diag_failed_exp != NULL, 0) &&
               !out && !k->status && !env_n && k->lctx_depth == 0u &&
               fexpr_is_exp(e) && e < k->diag_failed_len) {
        k->diag_failed_exp[e >> 3] |= (uint8_t)(1u << (e & 7u));
    }
    return out;
}

static __attribute__((noinline)) bool check_env_lam(
        FastKernel *k, FExpr e, uint32_t env_base, uint32_t env_n, uint32_t env_ep, uint32_t slot,
        FExpr exp_tmpl, const FExpr *exp_args, uint32_t exp_n, const FLevelSubst *exp_ls) {
    FExpr orig_exp = (exp_n == 0 && !exp_ls) ? exp_tmpl : 0;
    if (fk_node(k, exp_tmpl)->tag != FE_PI) {
        FExpr expected = inst_tmpl_opt(k, exp_tmpl, exp_args, exp_n, exp_ls);
        if (!expected) return false;
        orig_exp = expected;
        FExpr exp_w = fk_whnf(k, expected, NULL);
        if (!exp_w || fk_node(k, exp_w)->tag != FE_PI) {
            FExpr ty = infer_env(k, e, env_base, env_n, env_ep);
            return ty && (fk_expr_eq(k, ty, expected) || fk_def_eq(k, ty, expected, NULL));
        }
        exp_tmpl = exp_w;
        exp_args = NULL;
        exp_n = 0;
        exp_ls = NULL;
    }

    uint32_t saved_benv = 0, cur_base = 0;
    if (!benv_enter(k, env_base, env_n, &saved_benv, &cur_base)) return false;
    uint32_t lfvs[32], *fvs = lfvs;
    FExpr    lcomb[64], *comb = lcomb;
    uint32_t fv_cap = 32, comb_cap = 64, m = 0;
    if (exp_n + 32u > comb_cap) {
        comb_cap = exp_n + 32u;
        comb = malloc((size_t)comb_cap * sizeof(FExpr));
        if (!comb) { k->benv_len = saved_benv; return fk_fail(k, LEAN_RESOURCE, "check lam comb"); }
    }
    if (exp_n) memcpy(comb, exp_args, (size_t)exp_n * sizeof(FExpr));
    FExpr cl = e, cp = exp_tmpl;
    uint32_t pi_off = 0, pi_init = exp_n;
    const FLevelSubst *cur_ls = exp_ls;
    bool ok = true;
    /* Alternating FE_LAM / FE_LET telescope fusion with ZERO eager body instantiation! */
    uint32_t pi_n_cur = pi_init;
    for (;;) {
        uint8_t ctag = fk_node(k, cl)->tag;
        if (ctag == FE_LAM) {
            if (fk_node(k, cp)->tag != FE_PI) {
                FExpr rem = inst_tmpl_opt(k, cp, comb + pi_off, pi_n_cur, cur_ls);
                FExpr rem_w = rem ? fk_whnf(k, rem, NULL) : 0;
                if (!rem_w || fk_node(k, rem_w)->tag != FE_PI) break;
                cp = rem_w;
                pi_off = exp_n + m;
                pi_n_cur = 0;
                cur_ls = NULL;
            }
            FastExpr lnd = *fk_node(k, cl), pnd = *fk_node(k, cp);
            if (m == fv_cap) {
                uint32_t ncap = fv_cap * 2u;
                uint32_t *nfv = (fvs == lfvs) ? malloc(ncap * sizeof(uint32_t)) : realloc(fvs, ncap * sizeof(uint32_t));
                if (!nfv) {
                    for (uint32_t i = m; i > 0; --i) fk_pop_local(k, fvs[i - 1u]);
                    k->benv_len = saved_benv;
                    if (fvs != lfvs) free(fvs);
                    if (comb != lcomb) free(comb);
                    return fk_fail(k, LEAN_RESOURCE, "check lam fvs");
                }
                if (fvs == lfvs) memcpy(nfv, lfvs, m * sizeof(uint32_t));
                fvs = nfv; fv_cap = ncap;
            }
            if (exp_n + m == comb_cap) {
                uint32_t ncap = comb_cap * 2u;
                FExpr *nc = (comb == lcomb) ? malloc(ncap * sizeof(FExpr)) : realloc(comb, ncap * sizeof(FExpr));
                if (!nc) {
                    for (uint32_t i = m; i > 0; --i) fk_pop_local(k, fvs[i - 1u]);
                    k->benv_len = saved_benv;
                    if (fvs != lfvs) free(fvs);
                    if (comb != lcomb) free(comb);
                    return fk_fail(k, LEAN_RESOURCE, "check lam comb");
                }
                if (comb == lcomb) memcpy(nc, lcomb, (size_t)(exp_n + m) * sizeof(FExpr));
                comb = nc; comb_cap = ncap;
            }
            uint32_t cur_n = env_n + m;
            bool dom_same = (env_n == 0u && pi_n_cur == m && pi_off == exp_n && !cur_ls && lnd.a == pnd.a) ||
                            eq_tmpl_opt(k, lnd.a, cur_n ? k->benv + cur_base : NULL, cur_n, NULL,
                                        pnd.a, comb + pi_off, pi_n_cur, cur_ls);
            FExpr dom = benv_mat(k, lnd.a, cur_base, cur_n);
            if (!dom) { ok = false; break; }
            if (!dom_same) {
                FExpr dty = infer_closed(k, dom);
                if (dty && fk_node(k, dty)->tag != FE_SORT) dty = fk_whnf(k, dty, NULL);
                if (!dty || fk_node(k, dty)->tag != FE_SORT) { ok = false; break; }
                FExpr pdom = inst_tmpl_opt(k, pnd.a, comb + pi_off, pi_n_cur, cur_ls);
                if (!pdom || !fk_def_eq(k, dom, pdom, NULL)) { ok = false; break; }
            }
            uint32_t fv = fk_push_local(k, dom, 0);
            if (fv == UINT32_MAX) { ok = false; break; }
            FExpr fve = fk_mk_fvar(k, fv);
            if (!fve || !benv_push(k, fve)) { fk_pop_local(k, fv); ok = false; break; }
            fvs[m] = fv;
            comb[exp_n + m] = fve;
            ++m;
            ++pi_n_cur;
            cl = lnd.b; cp = pnd.b;
        } else if (ctag == FE_LET) {
            if (pi_n_cur > 0 || cur_ls) {
                cp = inst_tmpl_opt(k, cp, comb + pi_off, pi_n_cur, cur_ls);
                if (!cp) { ok = false; break; }
                pi_off = exp_n + m;
                pi_n_cur = 0;
                cur_ls = NULL;
            }
            FastExpr lc = *fk_node(k, cl);
            if (m == fv_cap) {
                uint32_t ncap = fv_cap * 2u;
                uint32_t *nfv = (fvs == lfvs) ? malloc(ncap * sizeof(uint32_t)) : realloc(fvs, ncap * sizeof(uint32_t));
                if (!nfv) {
                    for (uint32_t i = m; i > 0; --i) fk_pop_local(k, fvs[i - 1u]);
                    k->benv_len = saved_benv;
                    if (fvs != lfvs) free(fvs);
                    if (comb != lcomb) free(comb);
                    return fk_fail(k, LEAN_RESOURCE, "check lam let fvs");
                }
                if (fvs == lfvs) memcpy(nfv, lfvs, m * sizeof(uint32_t));
                fvs = nfv; fv_cap = ncap;
            }
            if (exp_n + m == comb_cap) {
                uint32_t ncap = comb_cap * 2u;
                FExpr *nc = (comb == lcomb) ? malloc(ncap * sizeof(FExpr)) : realloc(comb, ncap * sizeof(FExpr));
                if (!nc) {
                    for (uint32_t i = m; i > 0; --i) fk_pop_local(k, fvs[i - 1u]);
                    k->benv_len = saved_benv;
                    if (fvs != lfvs) free(fvs);
                    if (comb != lcomb) free(comb);
                    return fk_fail(k, LEAN_RESOURCE, "check lam let comb");
                }
                if (comb == lcomb) memcpy(nc, lcomb, (size_t)(exp_n + m) * sizeof(FExpr));
                comb = nc; comb_cap = ncap;
            }
            uint32_t cur_n = env_n + m;
            FExpr ty = benv_mat(k, lc.a, cur_base, cur_n);
            if (!ty) { ok = false; break; }
            FExpr ty_sort = infer_closed(k, ty);
            if (ty_sort && fk_node(k, ty_sort)->tag != FE_SORT) ty_sort = fk_whnf(k, ty_sort, NULL);
            if (!ty_sort || fk_node(k, ty_sort)->tag != FE_SORT) { ok = false; break; }
            FExpr val = benv_mat(k, lc.b, cur_base, cur_n);
            if (!val || !check_closed(k, val, ty)) { ok = false; break; }
            uint32_t fv = fk_push_local(k, ty, val);
            if (fv == UINT32_MAX) { ok = false; break; }
            FExpr fve = fk_mk_fvar(k, fv);
            if (!fve || !benv_push(k, fve)) { fk_pop_local(k, fv); ok = false; break; }
            fvs[m] = fv;
            comb[exp_n + m] = fve;
            ++m;
            pi_off = exp_n + m;
            cl = lc.extra;
        } else {
            break;
        }
    }
    if (ok) {
        if (env_n == 0u && m > 0u && benv_should_eager(k)) {
            uint32_t e0 = k->eph_len;
            FExpr body = inst_rev_fast(k, cl, k->benv + cur_base, m);
            k->decl_benv_inst_eph += k->eph_len - e0;
            ok = body && check_env_tmpl(k, body, 0u, 0u, 0u, cp, comb + pi_off, pi_n_cur, cur_ls);
        } else {
            uint32_t next_ep = m ? benv_next_epoch(k) : env_ep;
            ok = check_env_tmpl(k, cl, cur_base, env_n + m, next_ep, cp, comb + pi_off, pi_n_cur, cur_ls);
        }
    }
    for (uint32_t i = m; i > 0; --i) fk_pop_local(k, fvs[i - 1u]);
    k->benv_len = saved_benv;
    if (fvs != lfvs) free(fvs);
    if (comb != lcomb) free(comb);
    if (ok && orig_exp && !k->status) {
        uint32_t meta = k->hidden ? CACHE_HIDDEN_BIT : 0u;
        if (!env_n) {
            if (!(fk_node(k, orig_exp)->flags & FE_F_HAS_FVAR))
                decl_infer_put(k, e, orig_exp, meta, slot);
        } else {
            env_infer_put(k, e, orig_exp, meta, env_ep, slot);
        }
    }
    return ok;
}

static __attribute__((noinline)) bool check_env_let(
        FastKernel *k, FExpr e, uint32_t env_base, uint32_t env_n, uint32_t env_ep, uint32_t slot,
        FExpr exp_tmpl, const FExpr *exp_args, uint32_t exp_n, const FLevelSubst *exp_ls) {
    uint32_t saved_benv = 0, cur_base = 0;
    if (!benv_enter(k, env_base, env_n, &saved_benv, &cur_base)) return false;
    uint32_t lfvs[32], *fvs = lfvs;
    uint32_t cap = 32, m = 0;
    FExpr cur = e;
    bool ok = true;
    while (fk_node(k, cur)->tag == FE_LET) {
        FastExpr lc = *fk_node(k, cur);
        if (m == cap) {
            uint32_t ncap = cap * 2u;
            uint32_t *nfv = (fvs == lfvs) ? malloc(ncap * sizeof(uint32_t)) : realloc(fvs, ncap * sizeof(uint32_t));
            if (!nfv) {
                for (uint32_t i = m; i > 0; --i) fk_pop_local(k, fvs[i - 1u]);
                k->benv_len = saved_benv;
                if (fvs != lfvs) free(fvs);
                return fk_fail(k, LEAN_RESOURCE, "check let");
            }
            if (fvs == lfvs) memcpy(nfv, lfvs, m * sizeof(uint32_t));
            fvs = nfv; cap = ncap;
        }
        uint32_t cur_n = env_n + m;
        FExpr ty = benv_mat(k, lc.a, cur_base, cur_n);
        if (!ty) { ok = false; break; }
        FExpr ty_sort = infer_closed(k, ty);
        if (ty_sort && fk_node(k, ty_sort)->tag != FE_SORT) ty_sort = fk_whnf(k, ty_sort, NULL);
        if (!ty_sort || fk_node(k, ty_sort)->tag != FE_SORT) { ok = false; break; }
        FExpr val = benv_mat(k, lc.b, cur_base, cur_n);
        if (!val || !check_closed(k, val, ty)) { ok = false; break; }
        uint32_t fv = fk_push_local(k, ty, val);
        if (fv == UINT32_MAX) { ok = false; break; }
        FExpr fve = fk_mk_fvar(k, fv);
        if (!fve || !benv_push(k, fve)) { fk_pop_local(k, fv); ok = false; break; }
        fvs[m] = fv;
        ++m;
        cur = lc.extra;
    }
    if (ok) {
        if (env_n == 0u && m > 0u && benv_should_eager(k)) {
            uint32_t e0 = k->eph_len;
            FExpr body = inst_rev_fast(k, cur, k->benv + cur_base, m);
            k->decl_benv_inst_eph += k->eph_len - e0;
            ok = body && check_env_tmpl(k, body, 0u, 0u, 0u, exp_tmpl, exp_args, exp_n, exp_ls);
        } else {
            uint32_t next_ep = m ? benv_next_epoch(k) : env_ep;
            ok = check_env_tmpl(k, cur, cur_base, env_n + m, next_ep, exp_tmpl, exp_args, exp_n, exp_ls);
        }
    }
    for (uint32_t i = m; i > 0; --i) fk_pop_local(k, fvs[i - 1u]);
    k->benv_len = saved_benv;
    if (fvs != lfvs) free(fvs);
    if (ok && exp_n == 0 && !exp_ls && !k->status) {
        uint32_t meta = k->hidden ? CACHE_HIDDEN_BIT : 0u;
        if (!env_n) {
            if (!(fk_node(k, exp_tmpl)->flags & FE_F_HAS_FVAR))
                decl_infer_put(k, e, exp_tmpl, meta, slot);
        } else {
            env_infer_put(k, e, exp_tmpl, meta, env_ep, slot);
        }
    }
    return ok;
}

static __attribute__((noinline)) bool check_env_app(
        FastKernel *k, FExpr e, FastExpr ne, bool closed_mono,
        uint32_t env_base, uint32_t env_n, uint32_t env_ep, uint32_t slot,
        FExpr exp_tmpl, const FExpr *exp_args, uint32_t exp_n, const FLevelSubst *exp_ls) {
    ++k->stats.infer_calls;
    uint32_t n = 1u;
    FExpr h = ne.a;
    while (fk_node(k, h)->tag == FE_APP) {
        const FastExpr *nh = fk_node(k, h);
        bool hit = (env_n && nh->lbb != 0) ? env_infer_has(k, h, env_ep) : infer_cache_has(k, h);
        if ((nh->flags & FE_F_SHARED) || hit)
            break;
        h = nh->a;
        ++n;
    }
    FExpr lraw[32], lmat[32];
    FExpr *args = n <= 32 ? lraw : malloc((size_t)n * sizeof(FExpr));
    FExpr *mat = NULL;
    if (!args) return fk_fail(k, LEAN_RESOURCE, "check app");
    if (env_n) {
        if (n <= 32u) {
            mat = lmat;
            memset(lmat, 0, (size_t)n * sizeof(FExpr));
        } else {
            mat = calloc((size_t)n, sizeof(FExpr));
            if (!mat) { if (args != lraw) free(args); return fk_fail(k, LEAN_RESOURCE, "check app mat"); }
        }
    }
    collect_args(k, e, args, n);
    FExpr fty = 0;
    FName ploc[16];
    FLevel uloc[16];
    FLevelSubst poly_ls_val = {NULL, NULL, 0};
    const FLevelSubst *poly_ls = NULL;
    FastExpr nhv = *fk_node(k, h);
    if (nhv.tag == FE_CONST && nhv.extra > 0 && nhv.extra <= 16u) {
        const FastDecl *d = reference_decl(k, nhv.a);
        FLevel ibuf; uint32_t uc = 0;
        const FLevel *us_raw = fk_const_levels(k, &nhv, &ibuf, &uc);
        if (d && uc == d->params_count) {
            memcpy(uloc, us_raw, (size_t)uc * sizeof(FLevel));
            bool hot = false;
            FExpr probed = fk_inst_levels_probe(k, d->type, &k->fn_pool[d->params_off], uloc, uc, &hot);
            if (probed) {
                fty = probed;
            } else if (!hot && fk_node(k, d->type)->tag == FE_PI) {
                memcpy(ploc, &k->fn_pool[d->params_off], (size_t)uc * sizeof(FName));
                poly_ls_val = (FLevelSubst){ploc, uloc, uc};
                poly_ls = &poly_ls_val;
                fty = d->type;
            } else {
                fty = fk_inst_levels(k, d->type, &k->fn_pool[d->params_off], uloc, uc);
            }
        }
    } else {
        fty = infer_env(k, h, env_base, env_n, env_ep);
    }
    uint32_t pos = 0;
    FExpr final_pi = 0;
    uint32_t final_start = 0, final_cnt = 0;
    const FLevelSubst *final_ls = NULL;
    while (fty && pos < n) {
        if (fk_node(k, fty)->tag != FE_PI) {
            if (poly_ls) {
                fty = fk_inst_levels(k, fty, poly_ls->p, poly_ls->v, poly_ls->n);
                poly_ls = NULL;
                if (!fty) break;
            }
            if (fk_node(k, fty)->tag != FE_PI) {
                fty = fk_whnf(k, fty, NULL);
                if (!fty || fk_node(k, fty)->tag != FE_PI) { fty = 0; break; }
            }
        }
        uint32_t start = pos;
        FExpr cur_pi = fty;
        while (pos < n && fk_node(k, cur_pi)->tag == FE_PI) {
            FExpr dom_tmpl = fk_node(k, cur_pi)->a;
            uint32_t dn = (pos > start && fk_node(k, dom_tmpl)->lbb != 0) ? (pos - start) : 0u;
            const FExpr *dom_args = NULL;
            if (dn) {
                if (env_n) {
                    if (!ensure_mat_range(k, args, mat, start, dn, env_base, env_n)) { fty = 0; break; }
                    dom_args = mat + start;
                } else {
                    dom_args = args + start;
                }
            }
            if (!check_env_tmpl(k, args[pos], env_base, env_n, env_ep, dom_tmpl, dom_args, dn, poly_ls)) { fty = 0; break; }
            cur_pi = fk_node(k, cur_pi)->b;
            ++pos;
        }
        if (!fty) break;
        if (pos == n) {
            final_pi = cur_pi;
            final_start = start;
            final_cnt = (fk_node(k, cur_pi)->lbb != 0) ? (pos - start) : 0u;
            final_ls = poly_ls;
            break;
        }
        uint32_t rcnt = (fk_node(k, cur_pi)->lbb != 0) ? (pos - start) : 0u;
        const FExpr *rargs = NULL;
        if (rcnt) {
            if (env_n) {
                if (!ensure_mat_range(k, args, mat, start, rcnt, env_base, env_n)) { fty = 0; break; }
                rargs = mat + start;
            } else {
                rargs = args + start;
            }
        }
        fty = inst_tmpl_opt(k, cur_pi, rargs, rcnt, poly_ls);
        poly_ls = NULL;
    }
    bool res = false;
    if (!fty && __builtin_expect(k->diag_failed_exp != NULL, 0) &&
        !k->status && !env_n && k->lctx_depth == 0u &&
        fexpr_is_exp(e) && e < k->diag_failed_len) {
        k->diag_failed_exp[e >> 3] |= (uint8_t)(1u << (e & 7u));
    }
    if (fty && final_pi) {
        const FExpr *fargs = NULL;
        bool fargs_ok = true;
        if (final_cnt) {
            if (env_n) {
                fargs_ok = ensure_mat_range(k, args, mat, final_start, final_cnt, env_base, env_n);
                fargs = mat + final_start;
            } else {
                fargs = args + final_start;
            }
        }
        if (fargs_ok && eq_tmpl_opt(k, final_pi, fargs, final_cnt, final_ls,
                                    exp_tmpl, exp_args, exp_n, exp_ls)) {
            res = true;
            if (!k->status) {
                uint32_t meta = k->hidden ? CACHE_HIDDEN_BIT : 0u;
                if (exp_n == 0 && !exp_ls) {
                    if (!env_n) {
                        if ((ne.flags & FE_F_HAS_FVAR) || !(fk_node(k, exp_tmpl)->flags & FE_F_HAS_FVAR))
                            decl_infer_put(k, e, exp_tmpl, meta, slot);
                        if (closed_mono && ((ne.flags & FE_F_SHARED) || fexpr_is_pers(e)) && fk_is_closed_mono(k, exp_tmpl))
                            pers_infer_put(k, e, exp_tmpl);
                    } else {
                        env_infer_put(k, e, exp_tmpl, meta, env_ep, slot);
                    }
                } else if (ne.flags & (FE_F_SHARED | FE_F_DAG)) {
                    FExpr synth = inst_tmpl_opt(k, final_pi, fargs, final_cnt, final_ls);
                    if (synth && !k->status) {
                        if (!env_n) {
                            decl_infer_put(k, e, synth, meta, slot);
                            if (closed_mono && fk_is_closed_mono(k, synth))
                                pers_infer_put(k, e, synth);
                        } else {
                            env_infer_put(k, e, synth, meta, env_ep, slot);
                        }
                    }
                }
            }
        } else if (fargs_ok) {
            FExpr synth = inst_tmpl_opt(k, final_pi, fargs, final_cnt, final_ls);
            if (synth && !k->status) {
                uint32_t meta = k->hidden ? CACHE_HIDDEN_BIT : 0u;
                if (!env_n) {
                    decl_infer_put(k, e, synth, meta, slot);
                    if (closed_mono && ((ne.flags & FE_F_SHARED) || fexpr_is_pers(e)) && fk_is_closed_mono(k, synth))
                        pers_infer_put(k, e, synth);
                } else {
                    env_infer_put(k, e, synth, meta, env_ep, slot);
                }
            }
            FExpr expected = inst_tmpl_opt(k, exp_tmpl, exp_args, exp_n, exp_ls);
            res = synth && expected && (fk_expr_eq(k, synth, expected) || fk_def_eq(k, synth, expected, NULL));
        }
    }
    if (args != lraw) free(args);
    if (mat && mat != lmat) free(mat);
    return res;
}

static bool check_env_tmpl(FastKernel *k, FExpr e, uint32_t env_base, uint32_t env_n, uint32_t env_ep,
                           FExpr exp_tmpl, const FExpr *exp_args, uint32_t exp_n,
                           const FLevelSubst *exp_ls) {
    if (!e || !exp_tmpl || !fk_tick(k)) return false;
    if (exp_ls && (!exp_ls->n || !(fk_node(k, exp_tmpl)->flags & FE_F_HAS_PARAM)))
        exp_ls = NULL;
    if (exp_n) {
        const FastExpr *nt = fk_node(k, exp_tmpl);
        if (nt->lbb == 0) {
            exp_args = NULL; exp_n = 0;
        } else if (nt->tag == FE_BVAR && nt->a < exp_n) {
            exp_tmpl = exp_args[exp_n - 1u - nt->a];
            exp_args = NULL; exp_n = 0; exp_ls = NULL;
        }
    }
    FastExpr ne = *fk_node(k, e);
    if (env_n && ne.lbb == 0) env_n = 0u;

    /* Fast path 1 & 2: Cache probe first (ZERO stack canary on leaves and cache hits!) */
    if (ne.tag == FE_APP || ne.tag == FE_LAM || ne.tag == FE_LET) {
        if (!env_n && __builtin_expect(k->diag_failed_exp != NULL, 0) &&
            k->lctx_depth == 0u && fexpr_is_exp(e) && e < k->diag_failed_len &&
            (k->diag_failed_exp[e >> 3] & (1u << (e & 7u)))) {
            return false;
        }
        bool closed_mono = !env_n && !fexpr_is_eph(e) && fk_is_closed_mono(k, e);
        uint32_t slot = 0u;
        if (!env_n) {
            if (closed_mono) {
                FExpr phit = pers_infer_get(k, e);
                if (phit) {
                    ++k->stats.infer_pers_hits;
                    if (eq_tmpl_opt(k, phit, NULL, 0, NULL, exp_tmpl, exp_args, exp_n, exp_ls)) return true;
                    FExpr ex = inst_tmpl_opt(k, exp_tmpl, exp_args, exp_n, exp_ls);
                    return ex && (fk_expr_eq(k, phit, ex) || fk_def_eq(k, phit, ex, NULL));
                }
            }
            slot = mix32_c(e) & k->decl_infer_mask;
            FExpr hit = decl_infer_get(k, e, slot);
            if (hit) {
                if (eq_tmpl_opt(k, hit, NULL, 0, NULL, exp_tmpl, exp_args, exp_n, exp_ls)) return true;
                FExpr ex = inst_tmpl_opt(k, exp_tmpl, exp_args, exp_n, exp_ls);
                return ex && (fk_expr_eq(k, hit, ex) || fk_def_eq(k, hit, ex, NULL));
            }
        } else {
            slot = mix32_c(e ^ (env_ep * 0x9e3779b9u)) & k->env_infer_mask;
            FExpr hit = env_infer_get(k, e, env_ep, slot);
            if (hit) {
                if (eq_tmpl_opt(k, hit, NULL, 0, NULL, exp_tmpl, exp_args, exp_n, exp_ls)) return true;
                FExpr ex = inst_tmpl_opt(k, exp_tmpl, exp_args, exp_n, exp_ls);
                return ex && (fk_expr_eq(k, hit, ex) || fk_def_eq(k, hit, ex, NULL));
            }
        }
        if (ne.tag == FE_APP)
            return check_env_app(k, e, ne, closed_mono, env_base, env_n, env_ep, slot, exp_tmpl, exp_args, exp_n, exp_ls);
        if (ne.tag == FE_LAM)
            return check_env_lam(k, e, env_base, env_n, env_ep, slot, exp_tmpl, exp_args, exp_n, exp_ls);
        return check_env_let(k, e, env_base, env_n, env_ep, slot, exp_tmpl, exp_args, exp_n, exp_ls);
    }

    FExpr ty = infer_env(k, e, env_base, env_n, env_ep);
    if (!ty) return false;
    if (eq_tmpl_opt(k, ty, NULL, 0, NULL, exp_tmpl, exp_args, exp_n, exp_ls)) return true;
    FExpr expected = inst_tmpl_opt(k, exp_tmpl, exp_args, exp_n, exp_ls);
    return expected && (fk_expr_eq(k, ty, expected) || fk_def_eq(k, ty, expected, NULL));
}

FExpr fk_infer(FastKernel *k, FExpr e, FastTraceBuf *tr) {
    if (!tr) return infer_closed(k, e);
    if (!e || !fk_tick(k)) return 0;
    ++k->stats.infer_calls;
    FastExpr nd = *fk_node(k, e);
    FExpr out = 0;

    switch ((FExprTag)nd.tag) {
    case FE_FVAR: {
        uint32_t fv = nd.a;
        if (fv >= k->next_fvar || !k->lctx[fv].active) return 0;
        fk_trace_u8(tr, FTT_VAR);
        out = k->lctx[fv].type;
        break;
    }
    case FE_SORT:
        fk_trace_u8(tr, FTT_SORT);
        out = fk_mk_sort(k, fk_lvl_succ(k, nd.a), 1);
        break;
    case FE_CONST: {
        const FastDecl *d = reference_decl(k, nd.a);
        FLevel ibuf; uint32_t uc = 0;
        const FLevel *us = fk_const_levels(k, &nd, &ibuf, &uc);
        if (!d || uc != d->params_count) return 0;
        fk_trace_u8(tr, FTT_CONST);
        out = uc ? fk_inst_levels(k, d->type, &k->fn_pool[d->params_off], us, uc) : d->type;
        break;
    }
    case FE_NAT: case FE_STR: case FE_BYTES:
        fk_trace_u8(tr, FTT_LIT);
        out = fk_literal_type(k, e);
        break;
    case FE_APP: {
        uint32_t n;
        FExpr h = get_spine(k, e, &n);
        FExpr local[32] = {0}, *args = n <= 32 ? local : malloc((size_t)n * sizeof(FExpr));
        if (!args) { fk_fail(k, LEAN_RESOURCE, "infer app"); return 0; }
        collect_args(k, e, args, n);
        fk_trace_u8(tr, FTT_APP); fk_trace_uleb(tr, n);
        FExpr fty = fk_infer(k, h, tr);
        uint32_t pos = 0;
        while (fty && pos < n) {
            if (fk_node(k, fty)->tag != FE_PI) {
                fty = fk_whnf(k, fty, NULL);
                if (!fty || fk_node(k, fty)->tag != FE_PI) { fty = 0; break; }
            }
            uint32_t start = pos;
            FExpr cur_pi = fty;
            while (pos < n && fk_node(k, cur_pi)->tag == FE_PI) {
                FExpr dom = fk_node(k, cur_pi)->a;
                if (pos > start) dom = fk_inst_rev(k, dom, args + start, pos - start);
                if (!fk_check(k, args[pos], dom, tr)) { fty = 0; break; }
                cur_pi = fk_node(k, cur_pi)->b;
                ++pos;
            }
            if (!fty) break;
            fty = fk_inst_rev(k, cur_pi, args + start, pos - start);
        }
        if (args != local) free(args);
        out = fty;
        break;
    }
    case FE_LAM: {
        fk_trace_u8(tr, FTT_LAM);
        FExpr dom_ty = fk_infer(k, nd.a, tr);
        if (!dom_ty) return 0;
        if (fk_node(k, dom_ty)->tag != FE_SORT) dom_ty = fk_whnf(k, dom_ty, NULL);
        if (!dom_ty || fk_node(k, dom_ty)->tag != FE_SORT) return 0;
        uint32_t fv = fk_push_local(k, nd.a, 0);
        if (fv == UINT32_MAX) return 0;
        FExpr body = fk_inst1(k, nd.b, fk_mk_fvar(k, fv));
        FExpr bty = fk_infer(k, body, tr);
        fk_pop_local(k, fv);
        if (!bty) return 0;
        out = fk_mk_pi(k, nd.a, fk_abstract(k, bty, &fv, 1), 1);
        break;
    }
    case FE_PI: {
        fk_trace_u8(tr, FTT_PI);
        FExpr dom_ty = fk_infer(k, nd.a, tr);
        if (!dom_ty) return 0;
        if (fk_node(k, dom_ty)->tag != FE_SORT) dom_ty = fk_whnf(k, dom_ty, NULL);
        if (!dom_ty || fk_node(k, dom_ty)->tag != FE_SORT) return 0;
        FLevel u = fk_node(k, dom_ty)->a;
        uint32_t fv = fk_push_local(k, nd.a, 0);
        if (fv == UINT32_MAX) return 0;
        FExpr body = fk_inst1(k, nd.b, fk_mk_fvar(k, fv));
        FExpr bty = fk_infer(k, body, tr);
        if (bty && fk_node(k, bty)->tag != FE_SORT) bty = fk_whnf(k, bty, NULL);
        fk_pop_local(k, fv);
        if (!bty || fk_node(k, bty)->tag != FE_SORT) return 0;
        out = fk_mk_sort(k, fk_lvl_product(k, u, fk_node(k, bty)->a), 1);
        break;
    }
    case FE_LET: {
        fk_trace_u8(tr, FTT_LET);
        FExpr ty_sort = fk_infer(k, nd.a, tr);
        if (!ty_sort) return 0;
        if (fk_node(k, ty_sort)->tag != FE_SORT) ty_sort = fk_whnf(k, ty_sort, NULL);
        if (!ty_sort || fk_node(k, ty_sort)->tag != FE_SORT) return 0;
        if (!fk_check(k, nd.b, nd.a, tr)) return 0;
        uint32_t fv = fk_push_local(k, nd.a, nd.b);
        if (fv == UINT32_MAX) return 0;
        FExpr body = fk_inst1(k, nd.extra, fk_mk_fvar(k, fv));
        FExpr bty = fk_infer(k, body, tr);
        fk_pop_local(k, fv);
        if (!bty) return 0;
        out = subst_fvars(k, bty, &fv, &nd.b, 1u);
        break;
    }
    case FE_PROJ: {
        fk_trace_u8(tr, FTT_PROJ);
        FExpr obj_ty = fk_infer(k, nd.extra, tr);
        if (!obj_ty) return 0;
        obj_ty = fk_whnf(k, obj_ty, NULL);
        if (!obj_ty) return 0;
        FExpr sort_ty = fk_infer(k, obj_ty, NULL);
        if (sort_ty && fk_node(k, sort_ty)->tag != FE_SORT) sort_ty = fk_whnf(k, sort_ty, NULL);
        if (!sort_ty || fk_node(k, sort_ty)->tag != FE_SORT) return 0;
        bool proof = gives_proofs_only(k, fk_node(k, sort_ty)->a);
        uint32_t dep = UINT32_MAX;
        FExpr fty = field_type_of(k, nd.extra, obj_ty, nd.a, nd.b, proof ? &dep : NULL);
        if (!fty) return 0;
        if (proof) {
            if (dep != UINT32_MAX && !fk_infer(k, fk_mk_proj(k, nd.a, dep, nd.extra, 1), NULL))
                return 0;
            if (!fk_check(k, fty, k->e_prop, NULL)) return 0;
        }
        out = fty;
        break;
    }
    default:
        return 0;
    }
    return out;
}

bool fk_check(FastKernel *k, FExpr e, FExpr expected, FastTraceBuf *tr) {
    if (!tr) return check_closed(k, e, expected);
    if (!e || !expected || !fk_tick(k)) return false;
    size_t tr_mark = tr->len;
    fk_trace_u8(tr, FTC_EXACT);
    FExpr ty = fk_infer(k, e, tr);
    if (!ty) return false;
    if (fk_expr_eq(k, ty, expected)) return true;
    tr->data[tr_mark] = FTC_CONV;
    return fk_def_eq(k, ty, expected, tr);
}

bool fk_formation(FastKernel *k, FExpr e, FLevel *out_lvl, FastTraceBuf *tr) {
    if (!fk_closed_check(k, e)) return false;
    k->last_form_expr = e;
    k->last_form_prop_mask = 0;
    FExpr s = fk_infer(k, e, tr);
    if (!s) return false;
    if (fk_node(k, s)->tag != FE_SORT) s = fk_whnf(k, s, NULL);
    if (!s || fk_node(k, s)->tag != FE_SORT) return false;
    if (out_lvl) *out_lvl = fk_node(k, s)->a;
    return k->status == LEAN_ACCEPT;
}

/* Returns sort level of type e, plus syntactic imax level for field_levels */
FLevel fk_level_of(FastKernel *k, FExpr e, FLevel *out_raw_field_lvl) {
    if (out_raw_field_lvl && fk_node(k, e)->tag == FE_PI) {
        FExpr dom = fk_node(k, e)->a, bd = fk_node(k, e)->b;
        FLevel ra = 0, rb = 0;
        FLevel la = fk_level_of(k, dom, &ra);
        if (k->status) return 0;
        uint32_t fv = fk_push_local(k, dom, 0);
        FLevel lb = fk_level_of(k, fk_inst1(k, bd, fk_mk_fvar(k, fv)), &rb);
        fk_pop_local(k, fv);
        if (k->status) return 0;
        *out_raw_field_lvl = fk_lvl_imax(k, ra, rb);
        return fk_lvl_product(k, la, lb);
    }
    FExpr s = fk_infer(k, e, NULL);
    if (s && fk_node(k, s)->tag != FE_SORT) s = fk_whnf(k, s, NULL);
    if (!s || fk_node(k, s)->tag != FE_SORT) { fk_fail(k, LEAN_REFUSE, "expected sort"); return 0; }
    FLevel u = fk_node(k, s)->a;
    if (out_raw_field_lvl) *out_raw_field_lvl = u;
    return u;
}

/* =========================================================================
 * 5. Definitional Equality (fk_def_eq) — Exact lean_search.c direct() Order
 * ========================================================================= */

static bool distinct_data(FastKernel *k, FExpr a, FExpr b) {
    if (fk_expr_eq(k, a, b)) return false;
    const FastDecl *x = root_decl(k, a), *y = root_decl(k, b);
    if (!x || !y || x->kind != LD_CTOR || y->kind != LD_CTOR ||
        x->family != y->family || x->name == y->name) return false;
    return fk_data_family(k, fk_find_decl(k, x->family));
}

static bool has_clash(FastKernel *k, FExpr a, FExpr b) {
    const FastDecl *d = root_decl(k, a);
    if (!d || d->kind != LD_CTOR || root_decl(k, b) != d) return false;
    while (fk_node(k, a)->tag == FE_APP && fk_node(k, b)->tag == FE_APP) {
        if (distinct_data(k, fk_node(k, a)->b, fk_node(k, b)->b)) return true;
        a = fk_node(k, a)->a; b = fk_node(k, b)->a;
    }
    return false;
}

static bool is_expanding(FastKernel *k, FExpr a, FExpr b) {
    for (const FastExpansion *e = k->expanding; e; e = e->parent) {
        if (!fk_tick(k)) return true;
        if ((fk_expr_eq(k, a, e->a) && fk_expr_eq(k, b, e->b)) ||
            (fk_expr_eq(k, a, e->b) && fk_expr_eq(k, b, e->a))) return true;
    }
    return false;
}

static bool is_visible_data_type(FastKernel *k, FExpr type, uint32_t supplied) {
    FExpr end = type;
    uint32_t cnt = 0;
    while (fk_node(k, end)->tag == FE_PI) { end = fk_node(k, end)->b; ++cnt; }
    if (supplied > cnt) return false;
    if (fk_node(k, end)->tag == FE_SORT) return true;
    uint32_t argc;
    FExpr h = get_spine(k, end, &argc);
    const FastExpr *nh = fk_node(k, h);
    if (nh->tag == FE_BVAR) {
        uint32_t slot = nh->a;
        if (slot >= cnt) return false;
        for (uint32_t j = cnt - 1u - slot; j; --j) type = fk_node(k, type)->b;
        type = fk_node(k, type)->a;
    } else if (nh->tag == FE_CONST) {
        const FastDecl *d = fk_find_decl(k, nh->a);
        if (!d) return false;
        if (fk_data_family(k, d)) return true;
        type = d->type;
    } else return false;
    for (uint32_t j = 0; j < argc; ++j) {
        if (fk_node(k, type)->tag != FE_PI) return false;
        type = fk_node(k, type)->b;
    }
    return fk_node(k, type)->tag == FE_SORT && k->levels[fk_node(k, type)->a].tag == FL_SUCC;
}

static FExpr known_type(const FastKernel *k, FExpr e) {
    if (!e) return 0;
    const FastExpr *nd = fk_node(k, e);
    if (nd->tag == FE_FVAR && nd->a < k->next_fvar && k->lctx[nd->a].active)
        return k->lctx[nd->a].type;
    if (!fexpr_is_eph(e) && fk_is_closed_mono(k, e)) {
        FExpr phit = pers_infer_get(k, e);
        if (phit) return phit;
    }
    uint32_t ds = mix32_c(e) & k->decl_infer_mask;
    FastCache1 c0 = k->decl_infer[ds];
    if (c0.stamp == k->decl_stamp && c0.key == e &&
        (c0.meta & ~CACHE_HIDDEN_BIT) == 0u && (!(c0.meta & CACHE_HIDDEN_BIT) || k->hidden))
        return c0.val;
    FastCache1 c1 = k->decl_infer[ds ^ 1u];
    if (c1.stamp == k->decl_stamp && c1.key == e &&
        (c1.meta & ~CACHE_HIDDEN_BIT) == 0u && (!(c1.meta & CACHE_HIDDEN_BIT) || k->hidden))
        return c1.val;
    return 0;
}

static bool is_known_proof(FastKernel *k, FExpr a) {
    FExpr ty = known_type(k, a);
    if (!ty) return false;
    FExpr sort = known_type(k, ty);
    if (sort && fk_node(k, sort)->tag != FE_SORT) sort = fk_whnf(k, sort, NULL);
    return sort && fk_node(k, sort)->tag == FE_SORT && fk_lvl_eq(k, fk_node(k, sort)->a, 0);
}

static inline bool untyped_redex_fast(const FastKernel *k, FExpr a, uint8_t htag, uint32_t arity) {
    if (htag != FE_LET && (htag != FE_LAM || !arity)) return false;
    return known_type(k, a) == 0;
}

static bool proof_candidate_fast(FastKernel *k, uint8_t tg, const FastExpr *nr, uint32_t n, const FastDecl *hd) {
    if (tg == FE_PI || tg == FE_SORT || tg == FE_NAT || tg == FE_STR || tg == FE_BYTES) return false;
    if (hd) return !(hd->visible_data && n <= hd->pi_arity);
    if (nr->tag == FE_FVAR && nr->a < k->next_fvar)
        return !is_visible_data_type(k, k->lctx[nr->a].type, n);
    if (nr->tag == FE_PROJ) {
        const FastDecl *fam = fk_find_decl(k, nr->a);
        if (fam && fam->kind == LD_FAMILY && fam->ctors_count == 1) {
            const FastDecl *ctor = fk_find_decl(k, k->fn_pool[fam->ctors_off]);
            if (ctor && ctor->kind == LD_CTOR && nr->b < ctor->fields) {
                if (!n && k->levels[k->fl_pool[ctor->field_lvls_off + nr->b]].tag == FL_SUCC)
                    return false;
                FExpr t = ctor->type;
                for (uint32_t j = 0; j < ctor->num_params + nr->b; ++j) t = fk_node(k, t)->b;
                if (fk_node(k, t)->tag == FE_PI) return !is_visible_data_type(k, fk_node(k, t)->a, n);
            }
        }
    }
    return true;
}

static bool argument_of(FastKernel *k, FExpr arg, FExpr t) {
    if (fk_node(k, t)->tag != FE_APP) return false;
    bool closed = fk_is_closed(k, arg);
    while (fk_node(k, t)->tag == FE_APP) {
        FExpr x = fk_node(k, t)->b;
        while (closed && fk_node(k, x)->tag == FE_LAM) x = fk_node(k, x)->b;
        if (fk_expr_eq(k, x, arg)) return true;
        t = fk_node(k, t)->a;
    }
    return false;
}

static bool waits_eta(const FastKernel *k, const FastDecl *d, FExpr a) {
    if (!d || (d->kind != LD_CTOR && d->kind != LD_REC)) return false;
    uint32_t n;
    get_spine(k, a, &n);
    const FastDecl *fam = fk_find_decl(k, d->family);
    bool eta = fam && (fam->features & LEAN_ETA);
    if (d->kind == LD_CTOR) return eta && n < d->num_params + d->fields;
    return fk_rec_computes(k, d) && (eta || d->singleton) &&
           n <= d->num_params + d->motives + d->minors + d->indices;
}

static bool single_valued(const FastKernel *k, FExpr ty) {
    while (fk_node(k, ty)->tag == FE_PI) ty = fk_node(k, ty)->b;
    uint32_t n;
    FExpr h = get_spine(k, ty, &n);
    const FastExpr *nh = fk_node(k, h);
    if (nh->tag == FE_BVAR) return false;
    if (nh->tag == FE_FVAR) return nh->a < k->next_fvar && k->lctx[nh->a].val != 0;
    if (nh->tag != FE_CONST) return nh->tag != FE_SORT;
    const FastDecl *d = fk_find_decl(k, nh->a);
    if (!d) return true;
    if (d->kind == LD_FAMILY) return (d->features & LEAN_ETA) != 0;
    return d->kind == LD_DEF || d->kind == LD_REC || (d->kind == LD_QUOT && d->ordinal == 2);
}

static bool selects_case(const FastKernel *k, FExpr a, FExpr b) {
    if (fk_node(k, a)->tag == FE_PROJ || fk_node(k, b)->tag == FE_PROJ) return true;
    if (fk_node(k, a)->tag != FE_APP || fk_node(k, b)->tag != FE_APP) return false;
    uint32_t m, n;
    FExpr ha = get_spine(k, a, &m), hb = get_spine(k, b, &n);
    if (m != n || fk_node(k, ha)->tag != FE_CONST || !fk_expr_eq((FastKernel *)k, ha, hb)) return false;
    const FastDecl *rec = fk_find_decl(k, fk_node(k, ha)->a);
    if (!fk_rec_computes(k, rec) || m != elim_arity(rec)) return false;
    const FastDecl *fam = fk_find_decl(k, rec->family);
    const FastDecl *ca = root_decl(k, fk_node(k, a)->b), *cb = root_decl(k, fk_node(k, b)->b);
    return fam && !fam->recursive && ca && ca->kind == LD_CTOR && cb && cb->kind == LD_CTOR;
}

static bool is_similar(const FastKernel *k, const FastDecl *f, FExpr a, const FastDecl *h, FExpr b) {
    uint8_t ta = fk_node(k, a)->tag, tb = fk_node(k, b)->tag;
    if (ta != tb || ta == FE_PROJ) return false;
    if (ta != FE_APP) return true;
    if (!f || f != h || f->kind == LD_REC || (f->kind == LD_QUOT && f->ordinal >= 2u)) return false;
    uint32_t m, n;
    get_spine(k, a, &m);
    get_spine(k, b, &n);
    return m == n;
}

static bool neutral_chain(FastKernel *k, FExpr a, FExpr b) {
    FExpr fn = fk_node(k, a)->a;
    while (!fk_expr_eq(k, a, b)) {
        FExpr x = fk_node(k, a)->b, y = fk_node(k, b)->b;
        FExpr u = fk_whnf(k, x, NULL), v = fk_whnf(k, y, NULL);
        if (!u || !v) return false;
        if (!fk_expr_eq(k, u, v) &&
            (fk_node(k, u)->tag != FE_APP || fk_node(k, v)->tag != FE_APP ||
             !fk_expr_eq(k, fk_node(k, u)->a, fn) || !fk_expr_eq(k, fk_node(k, v)->a, fn)))
            return fk_def_eq(k, x, y, NULL);
        a = u;
        b = v;
    }
    return true;
}

/* Round-robin argument congruence with growing attempt budget + prop_args ordering! */
static bool def_eq_args(FastKernel *k, const FastDecl *d, FExpr a, FExpr b, uint32_t n) {
    FExpr la[32], lb[32];
    uint8_t lo[32];
    FExpr *aa = n <= 32 ? la : malloc((size_t)n * sizeof(FExpr));
    FExpr *bb = n <= 32 ? lb : malloc((size_t)n * sizeof(FExpr));
    uint8_t *open = n <= 32 ? lo : malloc((size_t)n * sizeof(uint8_t));
    if (!aa || !bb || !open) {
        if (aa != la) free(aa);
        if (bb != lb) free(bb);
        if (open != lo) free(open);
        return fk_fail(k, LEAN_RESOURCE, "args");
    }
    collect_args(k, a, aa, n);
    collect_args(k, b, bb, n);
    bool ok = true;
    uint64_t pmask = d ? d->prop_args : 0u;
    bool skip_props = (pmask != 0 && !k->strat.emit_trace);
    if (d && d->kind == LD_REC && n == elim_arity(d)) {
        uint32_t maj = n - 1u;
        if (!(skip_props && maj < 64u && ((pmask >> maj) & 1u)))
            ok = fk_def_eq(k, aa[maj], bb[maj], NULL);
        if (ok) n -= 1u;
    }
    uint32_t nopen = 0;
    for (uint32_t i = 0; i < n; ++i) {
        if (skip_props && i < 64u && ((pmask >> i) & 1u)) {
            open[i] = 0;
            continue;
        }
        open[i] = !fk_expr_eq(k, aa[i], bb[i]);
        nopen += open[i];
    }
    for (uint64_t size = k->attempt; ok && nopen > 1 && size < k->remaining;
         size = (size <= UINT64_MAX / 4u) ? size * 4u : UINT64_MAX) {
        /* Pass 0: non-Prop args; Pass 1: Prop args (only when emit_trace) */
        for (unsigned pass = 0; ok && pass < 2; ++pass) {
            if (pass == 1 && (!pmask || skip_props)) break;
            for (uint32_t i = 0; ok && i < n; ++i) {
                if (!open[i]) continue;
                bool is_p = (i < 64) && (((pmask >> i) & 1u) != 0);
                if (pmask && !skip_props && (is_p != (pass == 1))) continue;
                FastAttempt att = begin_attempt(k, size);
                bool eq = fk_def_eq(k, aa[i], bb[i], NULL);
                if (end_attempt(k, att)) {
                    if (att.limited) continue;
                    nopen = 1;
                    goto final_pass;
                }
                if (!eq) { ok = false; break; }
                open[i] = 0;
                --nopen;
            }
        }
    }
final_pass:
    for (unsigned pass = 0; ok && pass < 2; ++pass) {
        if (pass == 1 && (!pmask || skip_props)) break;
        for (uint32_t i = 0; ok && i < n; ++i) {
            if (!open[i]) continue;
            bool is_p = (i < 64) && (((pmask >> i) & 1u) != 0);
            if (pmask && !skip_props && (is_p != (pass == 1))) continue;
            ok = fk_def_eq(k, aa[i], bb[i], NULL);
        }
    }
    if (aa != la) free(aa);
    if (bb != lb) free(bb);
    if (open != lo) free(open);
    return ok;
}

static bool def_eq_structural(FastKernel *k, FExpr a, FExpr b) {
    if (fk_expr_eq(k, a, b)) return true;
    FastExpr na = *fk_node(k, a), nb = *fk_node(k, b);
    if (na.tag != nb.tag) return false;
    switch ((FExprTag)na.tag) {
    case FE_SORT:
        return fk_lvl_eq(k, na.a, nb.a);
    case FE_CONST:
        if (na.a != nb.a || na.extra != nb.extra) return false;
        if (na.extra == 0u) return true;
        if (na.extra == 1u) return fk_lvl_eq(k, na.b, nb.b);
        return fk_lvls_eq(k, fk_fl_ptr(k, na.b), fk_fl_ptr(k, nb.b), na.extra);
    case FE_FVAR:
    case FE_BVAR:
        return na.a == nb.a;
    case FE_LAM:
    case FE_PI: {
        /* Batched binder telescope comparison: ONE fk_inst_rev per chain! */
        uint8_t btag = na.tag;
        uint32_t lfvs[32], *fvs = lfvs;
        FExpr    lfes[32] = {0}, *fes = lfes;
        uint32_t cap = 32, m = 0;
        FExpr ca = a, cb = b;
        bool ok = true;
        while (fk_node(k, ca)->tag == btag && fk_node(k, cb)->tag == btag) {
            FastExpr lna = *fk_node(k, ca), lnb = *fk_node(k, cb);
            if (m == cap) {
                uint32_t ncap = cap * 2u;
                uint32_t *nfv = (fvs == lfvs) ? malloc(ncap * sizeof(uint32_t)) : realloc(fvs, ncap * sizeof(uint32_t));
                FExpr *nfe = (fes == lfes) ? malloc(ncap * sizeof(FExpr)) : realloc(fes, ncap * sizeof(FExpr));
                if (!nfv || !nfe) {
                    for (uint32_t i = m; i > 0; --i) fk_pop_local(k, fvs[i - 1u]);
                    if (nfv && nfv != lfvs) free(nfv); else if (fvs != lfvs) free(fvs);
                    if (nfe && nfe != lfes) free(nfe); else if (fes != lfes) free(fes);
                    return fk_fail(k, LEAN_RESOURCE, "binder eq telescope");
                }
                if (fvs == lfvs) memcpy(nfv, lfvs, m * sizeof(uint32_t));
                if (fes == lfes) memcpy(nfe, lfes, m * sizeof(FExpr));
                fvs = nfv; fes = nfe; cap = ncap;
            }
            FExpr da = m ? fk_inst_rev(k, lna.a, fes, m) : lna.a;
            FExpr db = m ? fk_inst_rev(k, lnb.a, fes, m) : lnb.a;
            if (!fk_def_eq(k, da, db, NULL)) { ok = false; break; }
            uint32_t fv = fk_push_local(k, da, 0);
            if (fv == UINT32_MAX) { ok = false; break; }
            fvs[m] = fv;
            fes[m] = fk_mk_fvar(k, fv);
            ++m;
            ca = lna.b; cb = lnb.b;
        }
        if (ok) ok = fk_def_eq(k, m ? fk_inst_rev(k, ca, fes, m) : ca, m ? fk_inst_rev(k, cb, fes, m) : cb, NULL);
        for (uint32_t i = m; i > 0; --i) fk_pop_local(k, fvs[i - 1u]);
        if (fvs != lfvs) free(fvs);
        if (fes != lfes) free(fes);
        return ok;
    }
    case FE_PROJ:
        return na.a == nb.a && na.b == nb.b && fk_def_eq(k, na.extra, nb.extra, NULL);
    case FE_APP: {
        uint32_t ma, mb;
        FExpr ha = get_spine(k, a, &ma), hb = get_spine(k, b, &mb);
        if (fk_expr_eq(k, na.a, nb.a) && fk_node(k, ha)->tag == FE_FVAR &&
            (fk_node(k, ha)->a >= k->next_fvar || k->lctx[fk_node(k, ha)->a].val == 0))
            return neutral_chain(k, a, b);
        if (ma == mb) {
            FastExpr nha = *fk_node(k, ha), nhb = *fk_node(k, hb);
            const FastDecl *da = nha.tag == FE_CONST ? fk_find_decl(k, nha.a) : NULL;
            if (fk_expr_eq(k, ha, hb)) return def_eq_args(k, da, a, b, ma);
            const FastDecl *db = nhb.tag == FE_CONST ? fk_find_decl(k, nhb.a) : NULL;
            if (da && da == db)
                return def_eq_structural(k, ha, hb) && def_eq_args(k, da, a, b, ma);
        }
        return fk_def_eq(k, na.a, nb.a, NULL) && fk_def_eq(k, na.b, nb.b, NULL);
    }
    default:
        return false;
    }
}

/* Lockstep 1-step unfolding of two LD_DEF heads (height-monotonic: never wastefully
 * unfolds a strictly lower-height definition against a higher-height one!)
 * Zero-allocation fast path for projection abbreviations (HAdd.hAdd, OfNat.ofNat,
 * FunLike.coe, Ring.toSemiring, etc.): checks unfolded equality in-place via FE_PROJ/FE_BVAR
 * without allocating two throwaway ASTs before Krivine Step 10! */
static bool try_common_def(FastKernel *k, FExpr a, FExpr b, const FastDecl *fa, const FastDecl *hb,
                           const FastExpr *nha, uint32_t ma, const FastExpr *nhb, uint32_t mb,
                           bool initial, bool *similar) {
    if (!fa || !hb || fa->kind != LD_DEF || hb->kind != LD_DEF) return false;
    if (fa == hb && ma > 0 && ma == mb && ma <= 32u && nha->tag == FE_CONST && nhb->tag == FE_CONST &&
        nha->extra == fa->params_count && nhb->extra == fa->params_count) {
        uint32_t take;
        FExpr raw;
        if (ma >= fa->lam_arity && fa->lam_arity < UINT16_MAX) {
            take = fa->lam_arity;
            raw = fa->lam_body;
        } else {
            take = 0;
            raw = fa->value;
            while (take < ma && fk_node(k, raw)->tag == FE_LAM) {
                raw = fk_node(k, raw)->b;
                ++take;
            }
        }
        const FastExpr *nr = fk_node(k, raw);
        if (nr->tag == FE_PROJ && fk_node(k, nr->extra)->tag == FE_BVAR && fk_node(k, nr->extra)->a < take) {
            if (fa->hidden) k->hidden = true;
            FExpr aa[32], bb[32];
            collect_args(k, a, aa, ma);
            collect_args(k, b, bb, mb);
            uint32_t slot = take - 1u - fk_node(k, nr->extra)->a;
            bool eq = fk_expr_eq(k, aa[slot], bb[slot]);
            for (uint32_t i = take; eq && i < ma; ++i)
                if (!fk_expr_eq(k, aa[i], bb[i])) eq = false;
            if (eq) return true;
            if (take == ma && *similar) *similar = false;
            return false;
        }
        if (take == ma && !unfold_cache_get(k, a) && !unfold_cache_get(k, b)) {
            FExpr aa[32], bb[32];
            collect_args(k, a, aa, ma);
            collect_args(k, b, bb, mb);
            FLevel ia, ib; uint32_t uca = 0, ucb = 0;
            const FLevel *usa = fk_const_levels(k, nha, &ia, &uca);
            const FLevel *usb = fk_const_levels(k, nhb, &ib, &ucb);
            const FName *dp = uca ? &k->fn_pool[fa->params_off] : NULL;
            FLevelSubst lsa = {dp, usa, uca}, lsb = {dp, usb, ucb};
            if (eq_tmpl_opt(k, raw, aa, ma, uca ? &lsa : NULL, raw, bb, mb, ucb ? &lsb : NULL)) {
                if (fa->hidden) k->hidden = true;
                return true;
            }
        }
    }
    if (fa != hb) {
        /* Exact zero-allocation algebraic filter (provably equivalent to stock common(s)!):
         * unfold_def_app never changes a FE_CONST spine head of lam_body when ma >= lam_arity,
         * so skip unfolding whenever neither side can hit the other's head or a common head! */
        FName ha_out = (ma >= fa->lam_arity && fa->lam_arity < UINT16_MAX) ? fa->body_head : 0u;
        FName hb_out = (mb >= hb->lam_arity && hb->lam_arity < UINT16_MAX) ? hb->body_head : 0u;
        bool a_hits_b = (ha_out == 0u || ha_out == hb->name);
        bool b_hits_a = (hb_out == 0u || hb_out == fa->name);
        bool ab_meet  = (ha_out == 0u || hb_out == 0u || ha_out == hb_out);
        if (!a_hits_b && !b_hits_a && !ab_meet) return false;
        FExpr la = 0, rb = 0;
        if (hb->height < fa->height) {
            if (b_hits_a || ab_meet) {
                rb = fk_unfold_once(k, b);
                if (rb && fk_expr_eq(k, rb, a)) return true;
            }
            if (a_hits_b || (ab_meet && rb)) {
                la = fk_unfold_once(k, a);
                if (la && fk_expr_eq(k, la, b)) return true;
            }
        } else {
            if (a_hits_b || ab_meet) {
                la = fk_unfold_once(k, a);
                if (la && fk_expr_eq(k, la, b)) return true;
            }
            if (b_hits_a || (ab_meet && la)) {
                rb = fk_unfold_once(k, b);
                if (rb && fk_expr_eq(k, rb, a)) return true;
            }
        }
        return la && rb && fk_expr_eq(k, la, rb);
    }
    FExpr la = fk_unfold_once(k, a);
    if (la && fk_expr_eq(k, la, b)) return true;
    FExpr rb = fk_unfold_once(k, b);
    if (rb && fk_expr_eq(k, rb, a)) return true;
    if (la && rb && fk_expr_eq(k, la, rb)) return true;
    if (*similar && fa == hb && la && rb && selects_case(k, la, rb)) *similar = false;
    if (initial && *similar && la && rb && fk_node(k, a)->tag == FE_APP) {
        FastAttempt att = begin_attempt(k, k->attempt);
        FExpr x = la, y = rb;
        bool hit = false;
        while (x && y && fk_tick(k)) {
            const FastDecl *nx = root_decl(k, x);
            if (!nx || nx->kind != LD_DEF || nx != root_decl(k, y)) break;
            x = fk_unfold_once(k, x);
            y = fk_unfold_once(k, y);
            if (x && y && fk_expr_eq(k, x, y)) { hit = true; break; }
        }
        if (!end_attempt(k, att) && hit) return true;
    }
    return false;
}

/* Compare projection receivers by unfolding before reducing records (matches selection() in lean_search.c) */
static bool try_selection(FastKernel *k, FExpr a, FExpr b) {
    uint32_t ma, mb;
    FExpr u = get_spine(k, a, &ma), v = get_spine(k, b, &mb);
    FastExpr nu = *fk_node(k, u), nv = *fk_node(k, v);
    if (ma != mb || nu.tag != FE_PROJ || nv.tag != FE_PROJ || nu.a != nv.a || nu.b != nv.b) return false;
    FExpr x = nu.extra, y = nv.extra;
    while (fk_tick(k)) {
        const FastDecl *f = root_decl(k, x), *h = root_decl(k, y);
        bool ok = false;
        if (fk_expr_eq(k, x, y) || (f && f->kind == LD_DEF && fk_node(k, x)->tag == FE_APP && is_similar(k, f, x, h, y))) {
            FastAttempt att = begin_attempt(k, f && f->height == LEAN_ABBREVIATION ? k->attempt / 16u : k->attempt);
            ok = def_eq_structural(k, x, y);
            if (end_attempt(k, att)) ok = false;
        } else if (!f && !h) {
            ok = try_selection(k, x, y);
        }
        if (ok) return ma ? def_eq_args(k, NULL, a, b, ma) : true;
        FExpr a_step = (fk_node(k, x)->tag == FE_FVAR || fk_node(k, x)->tag == FE_LET) ? head_step_internal(k, x, false, NULL) : 0;
        FExpr b_step = (fk_node(k, y)->tag == FE_FVAR || fk_node(k, y)->tag == FE_LET) ? head_step_internal(k, y, false, NULL) : 0;
        if (!a_step && !b_step) {
            bool df = (f && f->kind == LD_DEF), dh = (h && h->kind == LD_DEF);
            if (df && (!dh || f->height >= h->height)) a_step = fk_unfold_once(k, x);
            if (dh && (!df || h->height >= f->height)) b_step = fk_unfold_once(k, y);
        }
        if (!a_step && !b_step) return false;
        if (a_step) x = a_step;
        if (b_step) y = b_step;
    }
    return false;
}

static bool proj_has_visible_ctor(const FastKernel *k, FExpr obj) {
    while (fk_node(k, obj)->tag == FE_PROJ) obj = fk_node(k, obj)->extra;
    const FastDecl *cd = root_decl(k, obj);
    return cd && cd->kind == LD_CTOR;
}

static bool try_same_receiver(FastKernel *k, FExpr a, FExpr b) {
    if (fk_node(k, a)->tag == FE_PROJ) {
        FastAttempt first_try = begin_attempt(k, k->attempt);
        bool first_ok = try_selection(k, a, b);
        if (!end_attempt(k, first_try) && first_ok) return true;
        if (k->status) return false;
        FastExpr na = *fk_node(k, a), nb = *fk_node(k, b);
        if (nb.tag != FE_PROJ || na.a != nb.a || na.b != nb.b ||
            proj_has_visible_ctor(k, na.extra) || proj_has_visible_ctor(k, nb.extra))
            return false;
        FastAttempt att = begin_attempt(k, k->attempt);
        bool ok = fk_def_eq(k, na.extra, nb.extra, NULL);
        return !end_attempt(k, att) && ok;
    }
    if (fk_node(k, a)->tag != FE_APP || fk_node(k, b)->tag != FE_APP) return false;
    FastAttempt att = begin_attempt(k, k->attempt);
    bool ok = try_selection(k, a, b);
    if (!end_attempt(k, att) && ok) return true;
    if (k->status) return false;
    uint32_t ma, mb;
    FExpr u = get_spine(k, a, &ma), v = get_spine(k, b, &mb);
    FastExpr nu = *fk_node(k, u), nv = *fk_node(k, v);
    if (ma != mb || nu.tag != FE_PROJ || nv.tag != FE_PROJ || nu.a != nv.a || nu.b != nv.b ||
        proj_has_visible_ctor(k, nu.extra) || proj_has_visible_ctor(k, nv.extra))
        return false;
    FastAttempt att2 = begin_attempt(k, k->attempt);
    bool ok2 = fk_def_eq(k, nu.extra, nv.extra, NULL) && def_eq_args(k, NULL, a, b, ma);
    return !end_attempt(k, att2) && ok2;
}

static bool try_visible_field(FastKernel *k, FExpr a, FExpr b) {
    if (fk_node(k, a)->tag != FE_PROJ) return false;
    FExpr obj = fk_node(k, a)->extra;
    while (fk_node(k, obj)->tag == FE_PROJ) obj = fk_node(k, obj)->extra;
    const FastDecl *cd = root_decl(k, obj);
    if (!cd || cd->kind != LD_CTOR) return false;
    FExpr val = head_step_internal(k, a, false, NULL);
    if (!val || fk_expr_eq(k, val, a)) return false;
    return fk_expr_eq(k, val, b) || fk_def_eq(k, val, b, NULL);
}

static bool same_offset(FastKernel *k, FExpr a, FExpr b) {
    return fk_node(k, b)->tag == FE_APP &&
           fk_expr_eq(k, fk_node(k, a)->b, fk_node(k, b)->b) &&
           fk_expr_eq(k, fk_node(k, fk_node(k, a)->a)->a, fk_node(k, fk_node(k, b)->a)->a);
}

static FExpr try_offset(FastKernel *k, FExpr a, FExpr b) {
    if (!fk_is_addition(k, a) || same_offset(k, a, b)) return 0;
    if (!fk_expr_eq(k, fk_node(k, fk_node(k, a)->a)->b, b) &&
        !(fk_is_addition(k, b) && !fk_expr_eq(k, fk_node(k, a)->a, fk_node(k, b)->a))) {
        const FastDecl *h = root_decl(k, b);
        if (!h || h->name != k->n_nat_succ) return 0;
    }
    FExpr y = ctor_form(k, fk_whnf(k, fk_node(k, a)->b, NULL));
    if (!y) return 0;
    if (fk_is_zero_numeral(k, y)) return fk_node(k, fk_node(k, a)->a)->b;
    if (fk_node(k, y)->tag == FE_APP && fk_node(k, fk_node(k, y)->a)->tag == FE_CONST &&
        fk_node(k, fk_node(k, y)->a)->a == k->n_nat_succ)
        return fk_mk_app(k, e_mono(k, k->n_nat_succ),
                         fk_mk_app(k, fk_node(k, a)->a, fk_node(k, y)->b, 1), 1);
    return 0;
}

static bool blocked_case(FastKernel *k, const FastDecl *f, FExpr a, const FastDecl *h, FExpr b) {
    if (!f || f->arithmetic != BEQ || !h || h->kind != LD_REC || h->family != k->n_bool ||
        fk_node(k, a)->tag != FE_APP || fk_node(k, fk_node(k, a)->b)->tag != FE_FVAR) return false;
    uint32_t fv = fk_node(k, fk_node(k, a)->b)->a;
    if (fv < k->next_fvar && k->lctx[fv].val) return false;
    uint32_t n;
    get_spine(k, b, &n);
    return n == elim_arity(h) && !fk_decides_bool(k, fk_node(k, b)->b);
}

static bool is_stuck(FastKernel *k, const FastDecl *f, FExpr a, const FastDecl *h, FExpr b, bool similar) {
    if (f && f == h && f->kind == LD_CTOR && has_clash(k, a, b)) return true;
    if (f && f->arithmetic == ADD) {
        if (similar && fk_is_addition(k, a) && same_offset(k, a, b) &&
            fk_node(k, fk_whnf(k, fk_node(k, a)->b, NULL))->tag == FE_NAT) return true;
        if (fk_is_addition(k, a) && fk_node(k, b)->tag == FE_APP && fk_expr_eq(k, fk_node(k, a)->a, fk_node(k, b)->a)) {
            FExpr ya = fk_whnf(k, fk_node(k, a)->b, NULL), yb = fk_whnf(k, fk_node(k, b)->b, NULL);
            if (ya && yb && fk_node(k, ya)->tag == FE_NAT && fk_node(k, yb)->tag == FE_NAT && !fk_expr_eq(k, ya, yb)) {
                if (k->diag_recording && !k->diag_lhs) { k->diag_lhs = ya; k->diag_rhs = yb; }
                return true;
            }
        }
    }
    return ((f && f->arithmetic == BEQ) && blocked_case(k, f, a, h, b)) ||
           ((h && h->arithmetic == BEQ) && blocked_case(k, h, b, f, a));
}

static bool def_eq_by_parts(FastKernel *k, FExpr a, FExpr b, bool is_lam_eta) {
    FExpr ea = 0, eb = 0;
    if (is_lam_eta) {
        FExpr ta = fk_whnf(k, fk_infer(k, a, NULL), NULL);
        FExpr tb = fk_whnf(k, fk_infer(k, b, NULL), NULL);
        if (!ta || !tb || fk_node(k, ta)->tag != FE_PI || fk_node(k, tb)->tag != FE_PI) return false;
        ea = fk_mk_lam(k, fk_node(k, ta)->a, fk_mk_app(k, a, fk_mk_bvar(k, 0, 1), 1), 1);
        eb = fk_mk_lam(k, fk_node(k, tb)->a, fk_mk_app(k, b, fk_mk_bvar(k, 0, 1), 1), 1);
    } else {
        FExpr ta = fk_whnf(k, fk_infer(k, a, NULL), NULL);
        FExpr tb = fk_whnf(k, fk_infer(k, b, NULL), NULL);
        ea = ta ? struct_eta_expr(k, a, ta) : 0;
        eb = tb ? struct_eta_expr(k, b, tb) : 0;
    }
    if (!ea || !eb) return false;
    FastExpansion exp = {a, b, k->expanding};
    k->expanding = &exp;
    bool ok = def_eq_structural(k, ea, eb);
    k->expanding = exp.parent;
    return ok;
}

static bool def_eq_units(FastKernel *k, FExpr a, FExpr b, const FastDecl *fa, const FastDecl *hb) {
    uint8_t ta = fk_node(k, a)->tag, tb = fk_node(k, b)->tag;
    if (ta == FE_PI || ta == FE_SORT || tb == FE_PI || tb == FE_SORT) return false;
    if (!k->version->extended_eta) {
        if ((fa && fa->kind == LD_CTOR && waits_eta(k, fa, a)) ||
            (hb && hb->kind == LD_CTOR && waits_eta(k, hb, b)))
            return def_eq_by_parts(k, a, b, true);
        if ((fa && fa->kind == LD_CTOR) || (hb && hb->kind == LD_CTOR)) return false;
        FExpr tya = fk_whnf(k, fk_infer(k, a, NULL), NULL);
        FExpr ea = tya ? struct_eta_expr(k, a, tya) : 0;
        if (!ea) return false;
        const FastDecl *ct = root_decl(k, ea);
        if (!ct || ct->fields != 0) return false;
        FExpr tyb = fk_whnf(k, fk_infer(k, b, NULL), NULL);
        FExpr eb = tyb ? struct_eta_expr(k, b, tyb) : 0;
        if (!eb || root_decl(k, eb) != ct) return false;
        return fk_def_eq(k, ea, eb, NULL);
    }
    if (waits_eta(k, fa, a) || waits_eta(k, hb, b)) return def_eq_by_parts(k, a, b, true);
    if ((fa && fa->kind == LD_CTOR) || (hb && hb->kind == LD_CTOR)) return false;
    FExpr tya = fk_whnf(k, fk_infer(k, a, NULL), NULL);
    if (!tya || !single_valued(k, tya)) return false;
    if (!fk_check(k, b, tya, NULL)) return false;
    if (ta == FE_FVAR && tb == FE_FVAR && fk_expr_eq(k, k->lctx[fk_node(k, a)->a].type, tya) &&
        fk_expr_eq(k, k->lctx[fk_node(k, b)->a].type, tya))
        return def_eq_by_parts(k, a, b, fk_node(k, tya)->tag == FE_PI);
    uint32_t uslot = mix32_c(tya) & k->decl_unit_mask;
    FastCache1 uc = k->decl_unit[uslot];
    if (uc.stamp == k->decl_stamp && uc.key == tya) {
        if ((uc.val & ~CACHE_HIDDEN_BIT) == 1u && (!(uc.val & CACHE_HIDDEN_BIT) || k->hidden))
            return true;
        if (!k->diag_recording && (uc.val & ~CACHE_HIDDEN_BIT) == 2u)
            return false;
    }
    bool h0 = k->hidden;
    uint32_t fv1 = fk_push_local(k, tya, 0), fv2 = fk_push_local(k, tya, 0);
    bool ok = (fv1 != UINT32_MAX && fv2 != UINT32_MAX) &&
              fk_def_eq(k, fk_mk_fvar(k, fv1), fk_mk_fvar(k, fv2), NULL);
    fk_pop_local(k, fv2);
    fk_pop_local(k, fv1);
    if (!k->status) {
        uint32_t hbit = (!h0 && k->hidden) ? CACHE_HIDDEN_BIT : 0u;
        if (ok) k->decl_unit[uslot] = (FastCache1){tya, 1u | hbit, k->decl_stamp, 0};
        else if (!k->expanding)
            k->decl_unit[uslot] = (FastCache1){tya, 2u | hbit, k->decl_stamp, 0};
    }
    return ok;
}

static bool try_congruent(FastKernel *k, FExpr a, FExpr b, const FastDecl *f, bool similar) {
    if (f && f->kind == LD_CTOR && has_clash(k, a, b)) return false;
    if (!similar || !f || f->kind != LD_DEF) return def_eq_structural(k, a, b);
    FastAttempt att = begin_attempt(k, k->attempt);
    bool ok = def_eq_structural(k, a, b);
    return !end_attempt(k, att) && ok;
}

static bool try_observe_pair(FastKernel *k, FExpr u, FExpr v, const FastDecl *h, bool *conflict) {
    if (fk_node(k, u)->tag != FE_APP) return false;
    uint8_t tv = fk_node(k, v)->tag;
    if (!(tv == FE_NAT || (tv == FE_CONST && h && h->family == k->n_bool))) return false;
    if (fk_power_nonzero(k, u, v)) {
        if (k->diag_recording && !k->diag_lhs) { k->diag_lhs = u; k->diag_rhs = v; }
        *conflict = true;
        return false;
    }
    if (fk_observe(k, u, v)) return true;
    if (!k->status && k->observed && !fk_expr_eq(k, k->observed, v)) {
        if (k->diag_recording && !k->diag_lhs) { k->diag_lhs = k->observed; k->diag_rhs = v; }
        *conflict = true;
    }
    return false;
}

static bool def_eq_core(FastKernel *k, FExpr a, FExpr b) {
    bool initial = true;
    bool unasked = true;

    while (fk_tick(k)) {
        if (!initial) {
            if (fk_expr_eq(k, a, b)) return true;
            FExpr ca = a < b ? a : b, cb = a < b ? b : a;
            uint64_t ab = ((uint64_t)cb << 32) | (uint64_t)ca;
            uint32_t ds = pair_slot(ca, cb, k->decl_defeq_mask);
            uint32_t dst = k->decl_stamp;
            FastCache2 c0 = k->decl_defeq[ds];
            uint64_t c0ab; memcpy(&c0ab, &c0.a, sizeof(c0ab));
            if (c0.stamp == dst && c0ab == ab) {
                if ((c0.result & ~CACHE_HIDDEN_BIT) == 1u && (!(c0.result & CACHE_HIDDEN_BIT) || k->hidden)) {
                    ++k->stats.defeq_hits;
                    return true;
                }
                if ((!k->diag_recording || k->diag_lhs) && (c0.result & ~CACHE_HIDDEN_BIT) == 2u) {
                    ++k->stats.defeq_hits;
                    return false;
                }
            }
            FastCache2 c1 = k->decl_defeq[ds ^ 1u];
            uint64_t c1ab; memcpy(&c1ab, &c1.a, sizeof(c1ab));
            if (c1.stamp == dst && c1ab == ab) {
                if ((c1.result & ~CACHE_HIDDEN_BIT) == 1u && (!(c1.result & CACHE_HIDDEN_BIT) || k->hidden)) {
                    ++k->stats.defeq_hits;
                    return true;
                }
                if ((!k->diag_recording || k->diag_lhs) && (c1.result & ~CACHE_HIDDEN_BIT) == 2u) {
                    ++k->stats.defeq_hits;
                    return false;
                }
            }
        }
        uint8_t ta = fk_node(k, a)->tag, tb = fk_node(k, b)->tag;
        if (ta == tb) {
            if (ta == FE_SORT) {
                if (fk_lvl_eq(k, fk_node(k, a)->a, fk_node(k, b)->a)) return true;
                if (k->diag_recording && !k->diag_lhs) { k->diag_lhs = a; k->diag_rhs = b; }
                return false;
            }
            if (ta == FE_PI) return def_eq_structural(k, a, b);
            if (ta == FE_NAT || ta == FE_STR || ta == FE_BYTES) {
                if (k->diag_recording && !k->diag_lhs) { k->diag_lhs = a; k->diag_rhs = b; }
                return false;
            }
            if (ta == FE_CONST) {
                FastExpr va = *fk_node(k, a), vb = *fk_node(k, b);
                if (va.a == vb.a && va.extra == vb.extra) {
                    if (va.extra == 0u) return true;
                    FLevel ia, ib; uint32_t ca = 0, cb = 0;
                    const FLevel *ua = fk_const_levels(k, &va, &ia, &ca);
                    const FLevel *ub = fk_const_levels(k, &vb, &ib, &cb);
                    if (ca == 1u ? fk_lvl_eq(k, ua[0], ub[0]) : fk_lvls_eq(k, ua, ub, ca))
                        return true;
                }
            }
        }
        uint32_t ma = 0, mb = 0;
        FExpr ha = (ta == FE_APP) ? get_spine(k, a, &ma) : a;
        FExpr hb_raw = (tb == FE_APP) ? get_spine(k, b, &mb) : b;
        FastExpr nha = *fk_node(k, ha), nhb = *fk_node(k, hb_raw);
        const FastDecl *fa = (nha.tag == FE_CONST) ? fk_find_decl(k, nha.a) : NULL;
        const FastDecl *hb = (nhb.tag == FE_CONST) ? fk_find_decl(k, nhb.a) : NULL;
        bool sim = (ta == tb && ta != FE_PROJ) &&
                   (ta != FE_APP || (fa && fa == hb && fa->kind != LD_REC &&
                                     !(fa->kind == LD_QUOT && fa->ordinal >= 2u) && ma == mb));
        bool fa_abbrev = (fa && fa->kind == LD_DEF && fa->height == LEAN_ABBREVIATION);
        bool cong_failed = false;
        bool cong_tried = false;

        /* 0. Reduce untyped beta/zeta redexes immediately (skips all 8 wasted checks!) */
        bool red_a = (ta == FE_LET) || (ta == FE_APP && (nha.tag == FE_LAM || nha.tag == FE_LET));
        bool red_b = (tb == FE_LET) || (tb == FE_APP && (nhb.tag == FE_LAM || nhb.tag == FE_LET));
        if ((red_a || red_b) && !sim) {
            FExpr sa = red_a ? head_step_internal(k, a, false, NULL) : 0;
            FExpr sb = red_b ? head_step_internal(k, b, false, NULL) : 0;
            if (sa || sb) {
                if (sa) a = sa;
                if (sb) b = sb;
                initial = false;
                continue;
            }
        }

        /* 1. Bounded congruence on same non-brief LD_DEF before opening either body */
        if (sim && fa && fa->kind == LD_DEF && !fa_abbrev && ta == FE_APP) {
            cong_tried = true;
            FExpr dl1 = k->diag_lhs, dr1 = k->diag_rhs;
            FastAttempt att = begin_attempt(k, k->attempt);
            bool ok = try_congruent(k, a, b, fa, sim);
            if (!end_attempt(k, att)) {
                if (ok) return true;
                cong_failed = true;
            }
            k->diag_lhs = dl1; k->diag_rhs = dr1;
        }

        /* 2. Lockstep 1-step common definition unfolding (any two LD_DEFs, matching lean_search.c:294!) */
        if (fa && hb && fa->kind == LD_DEF && hb->kind == LD_DEF) {
            FExpr dl2 = k->diag_lhs, dr2 = k->diag_rhs;
            if (try_common_def(k, a, b, fa, hb, &nha, ma, &nhb, mb, initial, &sim)) return true;
            k->diag_lhs = dl2; k->diag_rhs = dr2;
        }

        /* 3. Concrete call-by-need observation (ground Nat/Bool computational reflection!) */
        if (initial) {
            bool conflict = false;
            if (ta == FE_APP && try_observe_pair(k, a, b, hb, &conflict)) return true;
            if (!conflict && tb == FE_APP && try_observe_pair(k, b, a, fa, &conflict)) return true;
            if (conflict) return false;
        }

        /* 4. Proof irrelevance (exact lean_search.c order!) */
        if (unasked && !untyped_redex_fast(k, a, nha.tag, ma) && !untyped_redex_fast(k, b, nhb.tag, mb)) {
            unasked = false;
            if (proof_candidate_fast(k, ta, &nha, ma, fa) && proof_candidate_fast(k, tb, &nhb, mb, hb)) {
                if (sim && !cong_tried) {
                    bool spec_def = (fa && fa->kind == LD_DEF);
                    FExpr dl4 = k->diag_lhs, dr4 = k->diag_rhs;
                    FastAttempt att = begin_attempt(k, k->attempt);
                    bool ok = try_congruent(k, a, b, fa, sim);
                    if (!end_attempt(k, att)) {
                        if (ok) return true;
                        cong_failed = true;
                        if (spec_def) { k->diag_lhs = dl4; k->diag_rhs = dr4; }
                    } else {
                        k->diag_lhs = dl4; k->diag_rhs = dr4;
                    }
                }
                if (proof_eq_check(k, a, b)) return true;
            }
        }
        if (!unasked && is_known_proof(k, a)) {
            if (k->diag_recording && !k->diag_lhs) { k->diag_lhs = a; k->diag_rhs = b; }
            return false;
        }

        /* 5. Same receiver (projections) & visible field of constructor */
        if (nha.tag == FE_PROJ && nhb.tag == FE_PROJ && ma == mb && nha.a == nhb.a && nha.b == nhb.b) {
            FExpr dl5 = k->diag_lhs, dr5 = k->diag_rhs;
            if (try_same_receiver(k, a, b)) return true;
            k->diag_lhs = dl5; k->diag_rhs = dr5;
        }
        if ((ta == FE_PROJ && try_visible_field(k, a, b)) ||
            (tb == FE_PROJ && try_visible_field(k, b, a))) return true;

        /* 6. Similar-head congruence */
        if (sim && !cong_failed) {
            bool spec_def = (fa && fa->kind == LD_DEF);
            FExpr dl6 = k->diag_lhs, dr6 = k->diag_rhs;
            if (try_congruent(k, a, b, fa, sim)) return true;
            if (spec_def) { k->diag_lhs = dl6; k->diag_rhs = dr6; }
        }

        /* 7. Nat.add offset peeling & incompatibility stop */
        FExpr oa = (fa && fa->arithmetic == ADD) ? try_offset(k, a, b) : 0;
        FExpr ob = (hb && hb->arithmetic == ADD) ? try_offset(k, b, a) : 0;
        if (oa || ob) {
            if (oa) a = oa;
            if (ob) b = ob;
            initial = false;
            continue;
        }
        if (is_stuck(k, fa, a, hb, b, sim)) {
            if (k->diag_recording && !k->diag_lhs) { k->diag_lhs = a; k->diag_rhs = b; }
            return false;
        }

        /* 8. String / ByteArray literal unpacking */
        if ((ta == FE_STR || ta == FE_BYTES) && tb != ta) {
            FExpr exp = fk_natural_reduce(k, a, true);
            if (exp && ((ta == FE_BYTES || !fk_expr_eq(k, fk_node(k, exp)->a, fk_node(k, b)->a))
                        ? fk_def_eq(k, exp, b, NULL) : def_eq_structural(k, exp, b))) return true;
        }
        if ((tb == FE_STR || tb == FE_BYTES) && ta != tb) {
            FExpr exp = fk_natural_reduce(k, b, true);
            if (exp && ((tb == FE_BYTES || !fk_expr_eq(k, fk_node(k, exp)->a, fk_node(k, a)->a))
                        ? fk_def_eq(k, a, exp, NULL) : def_eq_structural(k, a, exp))) return true;
        }

        /* 9. ONE non-delta head step on either side (beta, zeta, lookup, proj, saturated rec/quot)
         *    Skip guaranteed-0 heads in O(1) using already-computed spine info! */
        bool nd_a = (ta == FE_LET || ta == FE_PROJ) ||
                    (ta == FE_FVAR && fk_node(k, a)->a < k->next_fvar && k->lctx[fk_node(k, a)->a].val != 0) ||
                    (ta == FE_APP && (nha.tag == FE_LAM || nha.tag == FE_LET || nha.tag == FE_PROJ ||
                                      (nha.tag == FE_FVAR && nha.a < k->next_fvar && k->lctx[nha.a].val != 0) ||
                                      (fa && elim_arity(fa) && ma >= elim_arity(fa))));
        bool nd_b = (tb == FE_LET || tb == FE_PROJ) ||
                    (tb == FE_FVAR && fk_node(k, b)->a < k->next_fvar && k->lctx[fk_node(k, b)->a].val != 0) ||
                    (tb == FE_APP && (nhb.tag == FE_LAM || nhb.tag == FE_LET || nhb.tag == FE_PROJ ||
                                      (nhb.tag == FE_FVAR && nhb.a < k->next_fvar && k->lctx[nhb.a].val != 0) ||
                                      (hb && elim_arity(hb) && mb >= elim_arity(hb))));
        FExpr sa = nd_a ? head_step_internal(k, a, false, NULL) : 0;
        FExpr sb = nd_b ? head_step_internal(k, b, false, NULL) : 0;
        if (sa || sb) {
            if (sa) a = sa;
            if (sb) b = sb;
            initial = false;
            continue;
        }

        /* 10. ONE preferred delta/arithmetic head step (single-pass argument_of + height compare!) */
        bool def_a = (fa && fa->kind == LD_DEF);
        bool def_b = (hb && hb->kind == LD_DEF);
        bool ua = false, ub = false;
        if (def_a && def_b) {
            if (fa->height > hb->height && !fa->arithmetic) {
                if (tb == FE_APP && argument_of(k, a, b)) ub = true; else ua = true;
            } else if (hb->height > fa->height && !hb->arithmetic) {
                if (ta == FE_APP && argument_of(k, b, a)) ua = true; else ub = true;
            } else if (ta == FE_APP && argument_of(k, b, a)) {
                ua = true;
            } else if (tb == FE_APP && argument_of(k, a, b)) {
                ub = true;
            } else if (!!fa->arithmetic != !!hb->arithmetic) {
                ua = !fa->arithmetic;
                ub = !hb->arithmetic;
            } else {
                ua = (fa->height >= hb->height);
                ub = (hb->height >= fa->height);
            }
        } else {
            ua = def_a;
            ub = def_b;
        }
        FExpr pa = ua ? head_step_internal(k, a, true, NULL) : 0;
        FExpr pb = ub ? head_step_internal(k, b, true, NULL) : 0;
        if (pa || pb) {
            if (pa) a = pa;
            if (pb) b = pb;
            initial = false;
            continue;
        }

        /* 11. Dissimilar structural fallback */
        FExpr saved_dl = k->diag_lhs, saved_dr = k->diag_rhs;
        if (!sim && try_congruent(k, a, b, fa, false)) return true;
        k->diag_lhs = saved_dl; k->diag_rhs = saved_dr;

        /* 12. One-sided function & structure eta */
        if (ta != FE_LAM && (tb == FE_LAM || (hb && hb->kind == LD_CTOR))) {
            FExpr tya = fk_whnf(k, fk_infer(k, a, NULL), NULL);
            FExpr ea = 0;
            if (tb == FE_LAM) {
                if (tya && fk_node(k, tya)->tag == FE_PI)
                    ea = fk_mk_lam(k, fk_node(k, tya)->a, fk_mk_app(k, a, fk_mk_bvar(k, 0, 1), 1), 1);
            } else if (tya) {
                ea = struct_eta_expr(k, a, tya);
            }
            if (ea && def_eq_structural(k, ea, b)) return true;
            k->diag_lhs = saved_dl; k->diag_rhs = saved_dr;
        }
        if (tb != FE_LAM && (ta == FE_LAM || (fa && fa->kind == LD_CTOR))) {
            FExpr tyb = fk_whnf(k, fk_infer(k, b, NULL), NULL);
            FExpr eb = 0;
            if (ta == FE_LAM) {
                if (tyb && fk_node(k, tyb)->tag == FE_PI)
                    eb = fk_mk_lam(k, fk_node(k, tyb)->a, fk_mk_app(k, b, fk_mk_bvar(k, 0, 1), 1), 1);
            } else if (tyb) {
                eb = struct_eta_expr(k, b, tyb);
            }
            if (eb && def_eq_structural(k, a, eb)) return true;
            k->diag_lhs = saved_dl; k->diag_rhs = saved_dr;
        }

        /* 13. Unit-like & extended eta */
        if (def_eq_units(k, a, b, fa, hb)) return true;
        k->diag_lhs = saved_dl; k->diag_rhs = saved_dr;

        /* 14. Nat numeral unpacking against Nat.zero/Nat.succ */
        if (ta == FE_NAT && hb && hb->kind == LD_CTOR && hb->family == k->n_nat) {
            FExpr exp = fk_natural_reduce(k, a, true);
            if (exp && def_eq_structural(k, exp, b)) return true;
        }
        if (tb == FE_NAT && fa && fa->kind == LD_CTOR && fa->family == k->n_nat) {
            FExpr exp = fk_natural_reduce(k, b, true);
            if (exp && def_eq_structural(k, a, exp)) return true;
        }
        if (k->diag_recording && !k->diag_lhs) { k->diag_lhs = a; k->diag_rhs = b; }
        return false;
    }
    return false;
}

bool fk_def_eq(FastKernel *k, FExpr a, FExpr b, FastTraceBuf *tr) {
    (void)tr;
    if (!a || !b || !fk_tick(k)) return false;
    ++k->stats.defeq_calls;
    if (fk_expr_eq(k, a, b)) return true;
    if (k->expanding && is_expanding(k, a, b)) return false;

    /* Canonical symmetric lookup in per-decl and persistent caches */
    FExpr ca = a < b ? a : b, cb = a < b ? b : a;
    uint64_t ab = ((uint64_t)cb << 32) | (uint64_t)ca;
    bool closed_mono = !fexpr_is_eph(ca) && !fexpr_is_eph(cb) &&
                       fk_is_closed_mono(k, ca) && fk_is_closed_mono(k, cb);
    if (closed_mono) {
        uint32_t ps = pair_slot(ca, cb, k->pers_defeq_mask);
        FastCache2 c = k->pers_defeq[ps];
        uint64_t cab; memcpy(&cab, &c.a, sizeof(cab));
        if (c.stamp == k->cache_epoch && cab == ab && ((c.result >> 2) & 0x1fffffffu) <= k->decl_limit) {
            if ((c.result & 3u) == 1u && (!(c.result & CACHE_HIDDEN_BIT) || k->hidden)) {
                ++k->stats.defeq_pers_hits;
                return true;
            }
            if ((!k->diag_recording || k->diag_lhs) && (c.result & 3u) == 2u) {
                ++k->stats.defeq_pers_hits;
                return false;
            }
        }
        if (k->is_worker && k->w_pers_defeq) {
            uint32_t wps = pair_slot(ca, cb, k->w_pers_defeq_mask);
            FastCache2 wc = k->w_pers_defeq[wps];
            uint64_t wcab; memcpy(&wcab, &wc.a, sizeof(wcab));
            if (wc.stamp == k->cache_epoch && wcab == ab && ((wc.result >> 2) & 0x1fffffffu) <= k->decl_limit) {
                if ((wc.result & 3u) == 1u && (!(wc.result & CACHE_HIDDEN_BIT) || k->hidden)) {
                    ++k->stats.defeq_pers_hits;
                    return true;
                }
                if ((!k->diag_recording || k->diag_lhs) && (wc.result & 3u) == 2u) {
                    ++k->stats.defeq_pers_hits;
                    return false;
                }
            }
        }
    }
    uint32_t ds = pair_slot(ca, cb, k->decl_defeq_mask);
    {
        uint32_t dst = k->decl_stamp;
        FastCache2 c0 = k->decl_defeq[ds];
        uint64_t c0ab; memcpy(&c0ab, &c0.a, sizeof(c0ab));
        if (c0.stamp == dst && c0ab == ab) {
            if ((c0.result & ~CACHE_HIDDEN_BIT) == 1u && (!(c0.result & CACHE_HIDDEN_BIT) || k->hidden)) {
                ++k->stats.defeq_hits;
                return true;
            }
            if ((!k->diag_recording || k->diag_lhs) && (c0.result & ~CACHE_HIDDEN_BIT) == 2u) {
                ++k->stats.defeq_hits;
                return false;
            }
        }
        FastCache2 c1 = k->decl_defeq[ds ^ 1u];
        uint64_t c1ab; memcpy(&c1ab, &c1.a, sizeof(c1ab));
        if (c1.stamp == dst && c1ab == ab) {
            if ((c1.result & ~CACHE_HIDDEN_BIT) == 1u && (!(c1.result & CACHE_HIDDEN_BIT) || k->hidden)) {
                ++k->stats.defeq_hits;
                return true;
            }
            if ((!k->diag_recording || k->diag_lhs) && (c1.result & ~CACHE_HIDDEN_BIT) == 2u) {
                ++k->stats.defeq_hits;
                return false;
            }
        }
    }

    /* Unfinished work-budget pruning (exact lean_eval.c:827-832 & 854-855; zero L3 miss when unused!) */
    uint64_t spent = 0;
    if (__builtin_expect(k->decl_unfinished_used != 0, 0)) {
        uint32_t uslot = pair_slot(ca, cb, k->decl_unfinished_mask);
        FastCache2 uc = k->decl_unfinished[uslot];
        if (uc.stamp == k->decl_stamp && uc.a == ca && uc.b == cb) spent = uc.result;
        if (k->attempts && spent > k->remaining / 2u) {
            fk_give_up(k, LEAN_SPENT, "work");
            return false;
        }
    }
    uint64_t start_work = k->work;
    uint64_t trunc0 = k->attempt_truncations;

    bool ok = def_eq_core(k, a, b);
    if (!k->status && (ok || (!k->expanding && (!k->attempts || k->attempt_truncations == trunc0)))) {
        uint32_t res = (ok ? 1u : 2u) | (k->hidden ? CACHE_HIDDEN_BIT : 0u);
        if (k->decl_defeq[ds].stamp == k->decl_stamp &&
            (k->decl_defeq[ds].a != ca || k->decl_defeq[ds].b != cb))
            k->decl_defeq[ds ^ 1u] = k->decl_defeq[ds];
        k->decl_defeq[ds] = (FastCache2){ca, cb, k->decl_stamp, res};
        if (closed_mono) {
            if (k->is_worker) {
                if (k->w_pers_defeq && k->decl_limit <= 0x1fffffffu) {
                    uint32_t pres = res | (k->decl_limit << 2);
                    k->w_pers_defeq[pair_slot(ca, cb, k->w_pers_defeq_mask)] =
                        (FastCache2){ca, cb, k->cache_epoch, pres};
                }
            } else if (k->decl_count <= 0x1fffffffu) {
                uint32_t pres = res | (k->decl_count << 2);
                uint32_t ps = pair_slot(ca, cb, k->pers_defeq_mask);
                k->pers_defeq[ps] = (FastCache2){ca, cb, k->cache_epoch, pres};
            }
        }
    } else if (k->limit == LEAN_SPENT) {
        uint64_t delta = k->work - start_work;
        if (delta > spent && delta < UINT32_MAX) {
            uint32_t uslot = pair_slot(ca, cb, k->decl_unfinished_mask);
            k->decl_unfinished[uslot] = (FastCache2){ca, cb, k->decl_stamp, (uint32_t)delta};
            ++k->decl_unfinished_used;
        }
    }
    return ok;
}

/* =========================================================================
 * 6. Declaration Installation, Quotient & Admission (exact lean_admit.c!)
 * ========================================================================= */

static uint64_t compute_prop_args(FastKernel *k, const FastDecl *d) {
    if (d->type && d->type == k->last_form_expr) return k->last_form_prop_mask;
    uint64_t mask = 0;
    FExpr ty = d->type;
    for (uint32_t i = 0; i < 64 && fk_node(k, ty)->tag == FE_PI; ++i) {
        FExpr dom = fk_node(k, ty)->a;
        while (fk_node(k, dom)->tag == FE_PI) dom = fk_node(k, dom)->b;
        uint32_t ac = 0;
        FExpr h = get_spine(k, dom, &ac);
        const FastDecl *dd = fk_node(k, h)->tag == FE_CONST ? fk_find_decl(k, fk_node(k, h)->a) : NULL;
        if (dd && dd->kind == LD_FAMILY && dd->level == 0 && (dd->features & LEAN_IMPREDICATIVE) &&
            ac == dd->num_params + dd->indices)
            mask |= UINT64_C(1) << i;
        ty = fk_node(k, ty)->b;
    }
    return mask;
}

bool fk_install_decl(FastKernel *k, const FastDecl *d) {
    if (k->decl_count == k->decl_cap) {
        uint32_t ncap = k->decl_cap ? k->decl_cap * 2u : 1024u;
        FastDecl *nd = realloc(k->decls, (size_t)ncap * sizeof(*nd));
        if (!nd) return fk_fail(k, LEAN_RESOURCE, "declarations");
        k->decls = nd; k->decl_cap = ncap;
    }
    FastDecl copy = *d;
    copy.hidden = k->hidden || copy.kind == LD_AXIOM || copy.kind == LD_OPAQUE;
    copy.prop_args = compute_prop_args(k, &copy);
    {
        uint32_t cnt = 0;
        FExpr end = copy.type;
        while (end && fk_node(k, end)->tag == FE_PI) { end = fk_node(k, end)->b; ++cnt; }
        copy.pi_arity = cnt;
        copy.visible_data = copy.type ? is_visible_data_type(k, copy.type, 0u) : false;
        uint32_t lcnt = 0;
        FExpr lb = copy.value;
        FName bh = 0;
        if (copy.kind == LD_DEF && lb) {
            while (lcnt < UINT16_MAX && fk_node(k, lb)->tag == FE_LAM) { lb = fk_node(k, lb)->b; ++lcnt; }
            uint32_t bac = 0;
            FExpr bhd = get_spine(k, lb, &bac);
            const FastExpr *nbh = fk_node(k, bhd);
            if (nbh->tag == FE_CONST) bh = nbh->a;
            else if (nbh->tag == FE_PROJ) bh = 0x80000000u | (((nbh->a * 0x9e3779b1u) ^ nbh->b) & 0x3fffffffu);
            else if (nbh->tag != FE_BVAR && nbh->tag != FE_LET) bh = 0xc0000000u | (uint32_t)nbh->tag;
        }
        copy.lam_arity = (uint16_t)lcnt;
        copy.lam_body = lb;
        copy.body_head = bh;
    }
    copy.decl_epoch = k->next_decl_epoch++;
    if (copy.rule_count && copy.rules) {
        FastEquation *nr = malloc((size_t)copy.rule_count * sizeof(*nr));
        if (!nr) return fk_fail(k, LEAN_RESOURCE, "recursor rules");
        memcpy(nr, copy.rules, (size_t)copy.rule_count * sizeof(*nr));
        copy.rules = nr;
    } else copy.rules = NULL;
    copy.field_uses_ext = NULL;
    if (d->field_uses_ext && d->fields > 64) {
        copy.field_uses_ext = malloc(d->fields);
        if (!copy.field_uses_ext) { free(copy.rules); return fk_fail(k, LEAN_RESOURCE, "field uses"); }
        memcpy(copy.field_uses_ext, d->field_uses_ext, d->fields);
    }
    uint32_t id = k->decl_count++;
    k->decls[id] = copy;
    k->name_to_decl[copy.name] = id + 1u;
    ++k->stats.decls_admitted;
    return true;
}

bool fk_is_quot_name(const FastKernel *k, FName name) {
    for (unsigned i = 0; i < 4; ++i)
        if (name == k->n_quot[i]) return true;
    return false;
}

bool fk_equality_installed(FastKernel *k) {
    const FastDecl *eq = fk_find_decl(k, k->n_eq);
    if (!eq || eq->kind != LD_FAMILY || eq->params_count != 1 || eq->ctors_count != 1) return false;
    const FastDecl *ctor = fk_find_decl(k, k->fn_pool[eq->ctors_off]);
    if (!ctor || ctor->kind != LD_CTOR || ctor->family != k->n_eq || ctor->params_count != 1) return false;
    FLevel u = fk_lvl_param(k, k->fn_pool[eq->params_off]);
    FLevel v = fk_lvl_param(k, k->fn_pool[ctor->params_off]);
    /* Eq.{u} : Π (α : Sort u), α -> α -> Prop */
    FExpr eq_t = fk_mk_pi(k, fk_mk_sort(k, u, 1),
        fk_mk_pi(k, fk_mk_bvar(k, 0, 1),
            fk_mk_pi(k, fk_mk_bvar(k, 1, 1), k->e_prop, 1), 1), 1);
    /* Eq.refl.{v} : Π (α : Sort v) (a : α), Eq.{v} α a a */
    FExpr c_t = fk_mk_pi(k, fk_mk_sort(k, v, 1),
        fk_mk_pi(k, fk_mk_bvar(k, 0, 1),
            e_app3(k, e_const1(k, k->n_eq, v), fk_mk_bvar(k, 1, 1), fk_mk_bvar(k, 0, 1), fk_mk_bvar(k, 0, 1)), 1), 1);
    return fk_expr_eq(k, eq->type, eq_t) && fk_expr_eq(k, ctor->type, c_t);
}

static FLevel quot_level(FastKernel *k, FLevel u) {
    return k->version->quotient_is_data ? fk_lvl_max(k, fk_lvl_succ(k, 0), u) : u;
}

static FExpr quot_type(FastKernel *k, unsigned i, FLevel u, FLevel v) {
    /* Build using locally-nameless fvars + fk_abstract (100% readable & exact!) */
    uint32_t fa = fk_push_local(k, fk_mk_sort(k, u, 1), 0); FExpr a = fk_mk_fvar(k, fa);
    FExpr rel_ty = e_arrow_closed(k, a, e_arrow_closed(k, a, k->e_prop));
    uint32_t fr = fk_push_local(k, rel_ty, 0); FExpr r = fk_mk_fvar(k, fr);
    FExpr q = e_app2(k, e_const1(k, k->n_quot[0], u), a, r);
    FExpr rest = 0;
    if (i == 0) {
        rest = fk_mk_sort(k, quot_level(k, u), 1);
    } else if (i == 1) {
        rest = e_arrow_closed(k, a, q);
    } else if (i == 2) {
        uint32_t fb = fk_push_local(k, fk_mk_sort(k, v, 1), 0); FExpr b = fk_mk_fvar(k, fb);
        uint32_t ff = fk_push_local(k, e_arrow_closed(k, a, b), 0); FExpr f = fk_mk_fvar(k, ff);
        uint32_t fx = fk_push_local(k, a, 0); FExpr x = fk_mk_fvar(k, fx);
        uint32_t fy = fk_push_local(k, a, 0); FExpr y = fk_mk_fvar(k, fy);
        FExpr eq = e_app3(k, e_const1(k, k->n_eq, v), b, fk_mk_app(k, f, x, 1), fk_mk_app(k, f, y, 1));
        FExpr resp = fk_mk_pi(k, a, fk_abstract(k, fk_mk_pi(k, a, fk_abstract(k, e_arrow_closed(k, e_app2(k, r, x, y), eq), &fy, 1), 1), &fx, 1), 1);
        FExpr inner = e_arrow_closed(k, resp, e_arrow_closed(k, q, b));
        rest = fk_mk_pi(k, fk_mk_sort(k, v, 1), fk_abstract(k, fk_mk_pi(k, e_arrow_closed(k, a, b), fk_abstract(k, inner, &ff, 1), 1), &fb, 1), 1);
        fk_pop_local(k, fy); fk_pop_local(k, fx); fk_pop_local(k, ff); fk_pop_local(k, fb);
    } else {
        uint32_t fb = fk_push_local(k, e_arrow_closed(k, q, k->e_prop), 0); FExpr b = fk_mk_fvar(k, fb);
        uint32_t fx = fk_push_local(k, a, 0); FExpr x = fk_mk_fvar(k, fx);
        FExpr mk = e_app3(k, e_const1(k, k->n_quot[1], u), a, r, x);
        FExpr base = fk_mk_pi(k, a, fk_abstract(k, fk_mk_app(k, b, mk, 1), &fx, 1), 1);
        uint32_t fy = fk_push_local(k, q, 0); FExpr y = fk_mk_fvar(k, fy);
        FExpr conc = fk_mk_pi(k, q, fk_abstract(k, fk_mk_app(k, b, y, 1), &fy, 1), 1);
        rest = fk_mk_pi(k, e_arrow_closed(k, q, k->e_prop), fk_abstract(k, e_arrow_closed(k, base, conc), &fb, 1), 1);
        fk_pop_local(k, fy); fk_pop_local(k, fx); fk_pop_local(k, fb);
    }
    FExpr out = fk_mk_pi(k, fk_mk_sort(k, u, 1),
        fk_abstract(k, fk_mk_pi(k, rel_ty, fk_abstract(k, rest, &fr, 1), 1), &fa, 1), 1);
    fk_pop_local(k, fr); fk_pop_local(k, fa);
    return out;
}

bool fk_quot_record(FastKernel *k, const FastDecl *d) {
    unsigned i = d->ordinal;
    if (i >= 4 || (k->quot_seen & (1u << i)) || d->name != k->n_quot[i])
        return fk_fail(k, LEAN_REFUSE, "quotient metadata");
    FName un = fk_name_cstr(k, "u"), vn = fk_name_cstr(k, "v");
    uint32_t want_p = (i == 2) ? 2u : 1u;
    if (d->params_count != want_p || k->fn_pool[d->params_off] != un ||
        (want_p == 2 && k->fn_pool[d->params_off + 1] != vn))
        return fk_fail(k, LEAN_REFUSE, "quotient signature");
    FExpr want_ty = quot_type(k, i, fk_lvl_param(k, un), fk_lvl_param(k, vn));
    return (want_ty && fk_expr_eq(k, d->type, want_ty) && !k->status) ||
           fk_fail(k, LEAN_REFUSE, "quotient signature");
}

static FExpr clone_to_exp(FastKernel *k, FExpr e) {
    if (!e || fexpr_is_exp(e)) return e;
    FastExpr c = *fk_node(k, e);
    switch ((FExprTag)c.tag) {
    case FE_BVAR:  return fk_mk_bvar(k, c.a, 0);
    case FE_SORT:  return fk_mk_sort(k, c.a, 0);
    case FE_CONST: {
        FLevel ibuf; uint32_t uc = 0;
        const FLevel *us = fk_const_levels(k, &c, &ibuf, &uc);
        return fk_mk_const(k, c.a, us, uc, 0);
    }
    case FE_APP:   return fk_mk_app(k, clone_to_exp(k, c.a), clone_to_exp(k, c.b), 0);
    case FE_LAM:   return fk_mk_lam(k, clone_to_exp(k, c.a), clone_to_exp(k, c.b), 0);
    case FE_PI:    return fk_mk_pi(k, clone_to_exp(k, c.a), clone_to_exp(k, c.b), 0);
    case FE_LET:   return fk_mk_let(k, clone_to_exp(k, c.a), clone_to_exp(k, c.b), clone_to_exp(k, c.extra), 0);
    case FE_PROJ:  return fk_mk_proj(k, c.a, c.b, clone_to_exp(k, c.extra), 0);
    default: return e;
    }
}

bool fk_admit_quot(FastKernel *k, const FastDecl *d) {
    if (d->ordinal != 0) return fk_fail(k, LEAN_REFUSE, "missing Quot declaration");
    if (!fk_quot_record(k, d)) return false;
    if (!fk_equality_installed(k)) return fk_fail(k, LEAN_REFUSE, "quotient requires Eq");
    FName un = fk_name_cstr(k, "u"), vn = fk_name_cstr(k, "v");
    FName uv[2] = {un, vn};
    uint32_t off1 = fk_push_names(k, &un, 1);
    uint32_t off2 = fk_push_names(k, uv, 2);
    for (unsigned i = 0; i < 4; ++i) {
        FastDecl q = {.kind = LD_QUOT, .name = k->n_quot[i], .ordinal = i,
                      .params_off = i == 2 ? off2 : off1, .params_count = i == 2 ? 2u : 1u};
        fk_begin_decl(k, q.params_off, q.params_count);
        FExpr ty_eph = quot_type(k, i, fk_lvl_param(k, un), fk_lvl_param(k, vn));
        q.type = clone_to_exp(k, ty_eph);
        if (!q.type || !fk_formation(k, q.type, NULL, NULL) || !fk_install_decl(k, &q)) return false;
    }
    k->quot_seen = 1u;
    fk_begin_decl(k, 0, 0);
    return true;
}

static const FastDecl *standard_intro(FastKernel *k, const FastDecl *fam,
                                      uint32_t lvls, uint32_t params, uint32_t fields) {
    if (!fam || fam->kind != LD_FAMILY || fam->params_count != lvls ||
        fam->num_params != params || fam->indices || fam->nested ||
        fam->recursive || fam->reflexive || fam->members_count != 1 ||
        k->fn_pool[fam->members_off] != fam->name || fam->ctors_count != 1 ||
        k->fn_pool[fam->ctors_off] != fk_name_suffix(k, fam->name, "intro")) return NULL;
    const FastDecl *in = fk_find_decl(k, k->fn_pool[fam->ctors_off]);
    return (in && in->kind == LD_CTOR && in->family == fam->name &&
            in->params_count == fam->params_count && !in->ordinal &&
            in->num_params == params && in->fields == fields) ? in : NULL;
}

static bool axiom_allowed(FastKernel *k, const FastDecl *d) {
    if (k->strat.profile == CETTA_LEAN_PROFILE_SEALED) return false;
    if (d->name == k->n_propext) {
        const FastDecl *iff = fk_find_decl(k, k->n_iff);
        const FastDecl *in = standard_intro(k, iff, 0, 2, 2);
        if (!in || !fk_equality_installed(k) || d->params_count != 0) return false;
        FExpr rel_p = e_arrow_closed(k, k->e_prop, e_arrow_closed(k, k->e_prop, k->e_prop));
        if (!fk_expr_eq(k, iff->type, rel_p)) return false;
        uint32_t fa = fk_push_local(k, k->e_prop, 0); FExpr a = fk_mk_fvar(k, fa);
        uint32_t fb = fk_push_local(k, k->e_prop, 0); FExpr b = fk_mk_fvar(k, fb);
        FExpr iff_ab = e_app2(k, e_mono(k, iff->name), a, b);
        FExpr in_t = fk_mk_pi(k, k->e_prop, fk_abstract(k, fk_mk_pi(k, k->e_prop,
            fk_abstract(k, e_arrow_closed(k, e_arrow_closed(k, a, b),
                e_arrow_closed(k, e_arrow_closed(k, b, a), iff_ab)), &fb, 1), 1), &fa, 1), 1);
        FExpr ax_t = fk_mk_pi(k, k->e_prop, fk_abstract(k, fk_mk_pi(k, k->e_prop,
            fk_abstract(k, e_arrow_closed(k, iff_ab,
                e_app3(k, e_const1(k, k->n_eq, fk_lvl_succ(k, 0)), k->e_prop, a, b)), &fb, 1), 1), &fa, 1), 1);
        fk_pop_local(k, fb); fk_pop_local(k, fa);
        return fk_expr_eq(k, in->type, in_t) && fk_expr_eq(k, d->type, ax_t);
    }
    bool choice = (d->name == k->n_classical_choice);
    if (!choice && d->name != k->n_quot_sound)
        return k->strat.profile == CETTA_LEAN_PROFILE_OPEN;
    if (d->params_count != 1) return false;
    FLevel u = fk_lvl_param(k, k->fn_pool[d->params_off]);
    if (choice) {
        const FastDecl *ne = fk_find_decl(k, k->n_nonempty);
        const FastDecl *in = standard_intro(k, ne, 1, 1, 1);
        if (!in) return false;
        FLevel w = fk_lvl_param(k, k->fn_pool[ne->params_off]);
        uint32_t fa = fk_push_local(k, fk_mk_sort(k, w, 1), 0); FExpr a = fk_mk_fvar(k, fa);
        FExpr ne_t = e_arrow_closed(k, fk_mk_sort(k, w, 1), k->e_prop);
        FExpr in_t = fk_mk_pi(k, fk_mk_sort(k, w, 1), fk_abstract(k, e_arrow_closed(k, a,
            fk_mk_app(k, e_const1(k, ne->name, w), a, 1)), &fa, 1), 1);
        fk_pop_local(k, fa);
        if (!fk_expr_eq(k, ne->type, ne_t) || !fk_expr_eq(k, in->type, in_t)) return false;
        uint32_t fa2 = fk_push_local(k, fk_mk_sort(k, u, 1), 0); FExpr a2 = fk_mk_fvar(k, fa2);
        FExpr ax_t = fk_mk_pi(k, fk_mk_sort(k, u, 1), fk_abstract(k, e_arrow_closed(k,
            fk_mk_app(k, e_const1(k, ne->name, u), a2, 1), a2), &fa2, 1), 1);
        fk_pop_local(k, fa2);
        return fk_expr_eq(k, d->type, ax_t);
    }
    if (!k->quot_seen) return false;
    uint32_t fa = fk_push_local(k, fk_mk_sort(k, u, 1), 0); FExpr a = fk_mk_fvar(k, fa);
    FExpr rel = e_arrow_closed(k, a, e_arrow_closed(k, a, k->e_prop));
    uint32_t fr = fk_push_local(k, rel, 0); FExpr r = fk_mk_fvar(k, fr);
    uint32_t fx = fk_push_local(k, a, 0); FExpr x = fk_mk_fvar(k, fx);
    uint32_t fy = fk_push_local(k, a, 0); FExpr y = fk_mk_fvar(k, fy);
    FExpr q = e_app2(k, e_const1(k, k->n_quot[0], u), a, r);
    FExpr mk = e_app2(k, e_const1(k, k->n_quot[1], u), a, r);
    FExpr eq = e_app3(k, e_const1(k, k->n_eq, quot_level(k, u)), q, fk_mk_app(k, mk, x, 1), fk_mk_app(k, mk, y, 1));
    FExpr ax_t = fk_mk_pi(k, fk_mk_sort(k, u, 1), fk_abstract(k,
        fk_mk_pi(k, rel, fk_abstract(k,
            fk_mk_pi(k, a, fk_abstract(k,
                fk_mk_pi(k, a, fk_abstract(k, e_arrow_closed(k, e_app2(k, r, x, y), eq), &fy, 1), 1),
            &fx, 1), 1),
        &fr, 1), 1), &fa, 1), 1);
    fk_pop_local(k, fy); fk_pop_local(k, fx); fk_pop_local(k, fr); fk_pop_local(k, fa);
    return fk_expr_eq(k, d->type, ax_t);
}

/* Fused outer Π/λ telescope admission for theorems and definitions:
 * Opens shared leading binders ONCE, avoiding duplicate domain/return-type instantiation
 * and duplicate local-context setup while preserving exact error & prop_args semantics! */
static bool admit_fused_pi_lam(FastKernel *k, FastDecl *d) {
    if (!fk_closed_check(k, d->type)) return false;
    uint32_t lfvs[32], *fvs = lfvs;
    FExpr    lfes[32] = {0}, *fes = lfes;
    FExpr    lpraw[32], *praw = lpraw;
    FExpr    lpinst[32], *pinst = lpinst;
    FExpr    llraw[32], *lraw = llraw;
    FLevel   lus[32], *us = lus;
    uint32_t cap = 32, m = 0;
    FExpr cp = d->type, cl = d->value;
    bool ok = true;

    while (fk_node(k, cp)->tag == FE_PI && fk_node(k, cl)->tag == FE_LAM) {
        FastExpr pnd = *fk_node(k, cp), lnd = *fk_node(k, cl);
        if (m == cap) {
            uint32_t ncap = cap * 2u;
            uint32_t *nfv = (fvs == lfvs) ? malloc(ncap * sizeof(uint32_t)) : realloc(fvs, ncap * sizeof(uint32_t));
            FExpr *nfe = (fes == lfes) ? malloc(ncap * sizeof(FExpr)) : realloc(fes, ncap * sizeof(FExpr));
            FExpr *npr = (praw == lpraw) ? malloc(ncap * sizeof(FExpr)) : realloc(praw, ncap * sizeof(FExpr));
            FExpr *npi = (pinst == lpinst) ? malloc(ncap * sizeof(FExpr)) : realloc(pinst, ncap * sizeof(FExpr));
            FExpr *nlr = (lraw == llraw) ? malloc(ncap * sizeof(FExpr)) : realloc(lraw, ncap * sizeof(FExpr));
            FLevel *nu = (us == lus) ? malloc(ncap * sizeof(FLevel)) : realloc(us, ncap * sizeof(FLevel));
            if (!nfv || !nfe || !npr || !npi || !nlr || !nu) {
                for (uint32_t i = m; i > 0; --i) fk_pop_local(k, fvs[i - 1u]);
                if (nfv && nfv != lfvs) free(nfv); else if (fvs != lfvs) free(fvs);
                if (nfe && nfe != lfes) free(nfe); else if (fes != lfes) free(fes);
                if (npr && npr != lpraw) free(npr); else if (praw != lpraw) free(praw);
                if (npi && npi != lpinst) free(npi); else if (pinst != lpinst) free(pinst);
                if (nlr && nlr != llraw) free(nlr); else if (lraw != llraw) free(lraw);
                if (nu && nu != lus) free(nu); else if (us != lus) free(us);
                return fk_fail(k, LEAN_RESOURCE, "fused telescope");
            }
            if (fvs == lfvs) memcpy(nfv, lfvs, m * sizeof(uint32_t));
            if (fes == lfes) memcpy(nfe, lfes, m * sizeof(FExpr));
            if (praw == lpraw) memcpy(npr, lpraw, m * sizeof(FExpr));
            if (pinst == lpinst) memcpy(npi, lpinst, m * sizeof(FExpr));
            if (lraw == llraw) memcpy(nlr, llraw, m * sizeof(FExpr));
            if (us == lus) memcpy(nu, lus, m * sizeof(FLevel));
            fvs = nfv; fes = nfe; praw = npr; pinst = npi; lraw = nlr; us = nu; cap = ncap;
        }
        FExpr dom = m ? fk_inst_rev(k, pnd.a, fes, m) : pnd.a;
        if (!dom) { ok = false; break; }
        FExpr dty = infer_closed(k, dom);
        if (dty && fk_node(k, dty)->tag != FE_SORT) dty = fk_whnf(k, dty, NULL);
        if (!dty || fk_node(k, dty)->tag != FE_SORT) { ok = false; break; }
        us[m] = fk_node(k, dty)->a;
        uint32_t fv = fk_push_local(k, dom, 0);
        if (fv == UINT32_MAX) { ok = false; break; }
        fvs[m] = fv;
        fes[m] = fk_mk_fvar(k, fv);
        praw[m] = pnd.a;
        pinst[m] = dom;
        lraw[m] = lnd.a;
        ++m;
        cp = pnd.b;
        cl = lnd.b;
    }

    FExpr rest_ty = 0;
    FExpr bty = 0;
    uint64_t rest_pmask = 0;
    if (ok) {
        rest_ty = fk_inst_rev(k, cp, fes, m);
        if (rest_ty) {
            if (m < 64u && fk_node(k, rest_ty)->tag == FE_PI) {
                k->last_form_expr = rest_ty;
                k->last_form_prop_mask = 0;
            }
            bty = infer_closed(k, rest_ty);
            if (m < 64u && fk_node(k, rest_ty)->tag == FE_PI && k->last_form_expr == rest_ty)
                rest_pmask = k->last_form_prop_mask;
            if (bty && fk_node(k, bty)->tag != FE_SORT) bty = fk_whnf(k, bty, NULL);
        }
    }
    if (!ok || !bty || fk_node(k, bty)->tag != FE_SORT || k->status != LEAN_ACCEPT) {
        for (uint32_t i = m; i > 0; --i) fk_pop_local(k, fvs[i - 1u]);
        if (fvs != lfvs) free(fvs);
        if (fes != lfes) free(fes);
        if (praw != lpraw) free(praw);
        if (pinst != lpinst) free(pinst);
        if (lraw != llraw) free(lraw);
        if (us != lus) free(us);
        return fk_diagnose(k, d->type, 0);
    }

    FLevel lvl = fk_node(k, bty)->a;
    for (uint32_t i = m; i > 0; --i) lvl = fk_lvl_product(k, us[i - 1u], lvl);
    uint64_t pmask = (m < 64u) ? (rest_pmask << m) : 0u;
    uint32_t plim = m < 64u ? m : 64u;
    for (uint32_t i = 0; i < plim; ++i)
        if (fk_lvl_eq(k, us[i], 0)) pmask |= UINT64_C(1) << i;
    k->last_form_expr = d->type;
    k->last_form_prop_mask = pmask;

    if (d->kind == LD_THM && !fk_lvl_eq(k, lvl, 0)) {
        for (uint32_t i = m; i > 0; --i) fk_pop_local(k, fvs[i - 1u]);
        if (fvs != lfvs) free(fvs);
        if (fes != lfes) free(fes);
        if (praw != lpraw) free(praw);
        if (pinst != lpinst) free(pinst);
        if (lraw != llraw) free(lraw);
        if (us != lus) free(us);
        return fk_fail(k, LEAN_REFUSE, "theorem outside Prop");
    }

    bool val_ok = fk_closed_check(k, d->value);
    for (uint32_t i = 0; val_ok && i < m; ++i) {
        if (lraw[i] == praw[i]) continue;
        if (fk_eq_tmpl_tmpl(k, lraw[i], fes, i, praw[i], fes, i)) continue;
        FExpr ldom = i ? fk_inst_rev(k, lraw[i], fes, i) : lraw[i];
        if (!ldom) { val_ok = false; break; }
        FExpr ldty = infer_closed(k, ldom);
        if (ldty && fk_node(k, ldty)->tag != FE_SORT) ldty = fk_whnf(k, ldty, NULL);
        if (!ldty || fk_node(k, ldty)->tag != FE_SORT || !fk_def_eq(k, ldom, pinst[i], NULL)) {
            val_ok = false; break;
        }
    }
    /* Fuse any remaining alternating FE_LAM (via WHNF of rest_ty!) and FE_LET before ONE fk_inst_rev! */
    uint32_t pi_off = m, pi_n_cur = 0;
    while (val_ok) {
        uint8_t ctag = fk_node(k, cl)->tag;
        if (ctag == FE_LAM) {
            if (fk_node(k, rest_ty)->tag != FE_PI) {
                FExpr cur_rt = pi_n_cur ? fk_inst_rev(k, rest_ty, fes + pi_off, pi_n_cur) : rest_ty;
                FExpr rtw = cur_rt ? fk_whnf(k, cur_rt, NULL) : 0;
                if (!rtw || fk_node(k, rtw)->tag != FE_PI) break;
                rest_ty = rtw;
                pi_off = m;
                pi_n_cur = 0;
            }
            FastExpr lnd = *fk_node(k, cl), pnd = *fk_node(k, rest_ty);
            if (m == cap) {
                uint32_t ncap = cap * 2u;
                uint32_t *nfv = (fvs == lfvs) ? malloc(ncap * sizeof(uint32_t)) : realloc(fvs, ncap * sizeof(uint32_t));
                FExpr *nfe = (fes == lfes) ? malloc(ncap * sizeof(FExpr)) : realloc(fes, ncap * sizeof(FExpr));
                if (!nfv || !nfe) {
                    for (uint32_t i = m; i > 0; --i) fk_pop_local(k, fvs[i - 1u]);
                    if (nfv && nfv != lfvs) free(nfv); else if (fvs != lfvs) free(fvs);
                    if (nfe && nfe != lfes) free(nfe); else if (fes != lfes) free(fes);
                    if (praw != lpraw) free(praw);
                    if (pinst != lpinst) free(pinst);
                    if (lraw != llraw) free(lraw);
                    if (us != lus) free(us);
                    return fk_fail(k, LEAN_RESOURCE, "fused lam2 telescope");
                }
                if (fvs == lfvs) memcpy(nfv, lfvs, m * sizeof(uint32_t));
                if (fes == lfes) memcpy(nfe, lfes, m * sizeof(FExpr));
                fvs = nfv; fes = nfe; cap = ncap;
            }
            bool dom_same = fk_eq_tmpl_tmpl(k, lnd.a, fes, m, pnd.a, fes + pi_off, pi_n_cur);
            FExpr dom = inst_rev_fast(k, lnd.a, fes, m);
            if (!dom) { val_ok = false; break; }
            if (!dom_same) {
                FExpr dty = infer_closed(k, dom);
                if (dty && fk_node(k, dty)->tag != FE_SORT) dty = fk_whnf(k, dty, NULL);
                if (!dty || fk_node(k, dty)->tag != FE_SORT) { val_ok = false; break; }
                FExpr pdom = inst_rev_fast(k, pnd.a, fes + pi_off, pi_n_cur);
                if (!pdom || !fk_def_eq(k, dom, pdom, NULL)) { val_ok = false; break; }
            }
            uint32_t fv = fk_push_local(k, dom, 0);
            if (fv == UINT32_MAX) { val_ok = false; break; }
            fvs[m] = fv;
            fes[m] = fk_mk_fvar(k, fv);
            ++m;
            ++pi_n_cur;
            cl = lnd.b;
            rest_ty = pnd.b;
        } else if (ctag == FE_LET) {
            if (pi_n_cur > 0) {
                rest_ty = fk_inst_rev(k, rest_ty, fes + pi_off, pi_n_cur);
                if (!rest_ty) { val_ok = false; break; }
                pi_off = m;
                pi_n_cur = 0;
            }
            FastExpr lc = *fk_node(k, cl);
            if (m == cap) {
                uint32_t ncap = cap * 2u;
                uint32_t *nfv = (fvs == lfvs) ? malloc(ncap * sizeof(uint32_t)) : realloc(fvs, ncap * sizeof(uint32_t));
                FExpr *nfe = (fes == lfes) ? malloc(ncap * sizeof(FExpr)) : realloc(fes, ncap * sizeof(FExpr));
                if (!nfv || !nfe) {
                    for (uint32_t i = m; i > 0; --i) fk_pop_local(k, fvs[i - 1u]);
                    if (nfv && nfv != lfvs) free(nfv); else if (fvs != lfvs) free(fvs);
                    if (nfe && nfe != lfes) free(nfe); else if (fes != lfes) free(fes);
                    if (praw != lpraw) free(praw);
                    if (pinst != lpinst) free(pinst);
                    if (lraw != llraw) free(lraw);
                    if (us != lus) free(us);
                    return fk_fail(k, LEAN_RESOURCE, "fused let telescope");
                }
                if (fvs == lfvs) memcpy(nfv, lfvs, m * sizeof(uint32_t));
                if (fes == lfes) memcpy(nfe, lfes, m * sizeof(FExpr));
                fvs = nfv; fes = nfe; cap = ncap;
            }
            FExpr ty = inst_rev_fast(k, lc.a, fes, m);
            if (!ty) { val_ok = false; break; }
            FExpr ty_sort = infer_closed(k, ty);
            if (ty_sort && fk_node(k, ty_sort)->tag != FE_SORT) ty_sort = fk_whnf(k, ty_sort, NULL);
            if (!ty_sort || fk_node(k, ty_sort)->tag != FE_SORT) { val_ok = false; break; }
            FExpr val = inst_rev_fast(k, lc.b, fes, m);
            if (!val || !check_closed(k, val, ty)) { val_ok = false; break; }
            uint32_t fv = fk_push_local(k, ty, val);
            if (fv == UINT32_MAX) { val_ok = false; break; }
            fvs[m] = fv;
            fes[m] = fk_mk_fvar(k, fv);
            ++m;
            pi_off = m;
            cl = lc.extra;
        } else {
            break;
        }
    }
    if (val_ok) {
        /* Top-level declaration telescope runs ONCE per decl (never recursively),
         * so one DAG-memoized materialization is strictly O(|body|) and keeps
         * env_n == 0 for full decl_infer + defeq sharing across the whole body,
         * while all nested inner binders stay zero-allocation via delayed benv! */
        FExpr body = inst_rev_fast(k, cl, fes, m);
        val_ok = body && check_env_tmpl(k, body, 0u, 0u, 0u, rest_ty, fes + pi_off, pi_n_cur, NULL);
    }
    for (uint32_t i = m; i > 0; --i) fk_pop_local(k, fvs[i - 1u]);
    if (fvs != lfvs) free(fvs);
    if (fes != lfes) free(fes);
    if (praw != lpraw) free(praw);
    if (pinst != lpinst) free(pinst);
    if (lraw != llraw) free(lraw);
    if (us != lus) free(us);
    if (!val_ok) return fk_diagnose(k, d->value, d->type);
    return k->status == LEAN_ACCEPT;
}

bool fk_admit_decl_traced(FastKernel *k, FastDecl *d);

bool fk_axiom_allowed_pub(FastKernel *k, const FastDecl *d) { return axiom_allowed(k, d); }
FExpr fk_field_type_pub(FastKernel *k, FExpr obj, FExpr obj_ty, FName sname, uint32_t idx, uint32_t *dep) {
    return field_type_of(k, obj, obj_ty, sname, idx, dep);
}
FExpr fk_struct_eta_pub(FastKernel *k, FExpr e, FExpr ty) { return struct_eta_expr(k, e, ty); }
bool fk_gives_proofs_only_pub(FastKernel *k, FLevel lvl) { return gives_proofs_only(k, lvl); }
bool fk_eliminates_proof_pub(FastKernel *k, const FastDecl *rec, const FLevel *us, uint32_t uc) {
    return eliminates_proof(k, rec, us, uc);
}
bool fk_record_elimination_pub(FastKernel *k, const FastDecl *rec, const FLevel *us, uint32_t uc) {
    return record_elimination(k, rec, us, uc);
}
FExpr fk_try_iota_step_pub(FastKernel *k, const FastDecl *rec, const FLevel *us, uint32_t uc,
                           const FExpr *args, uint32_t arity, FExpr val) {
    return try_iota_step(k, rec, us, uc, args, arity, val);
}
FExpr fk_reveal_theorem_pub(FastKernel *k, FExpr e) { return reveal_theorem(k, e); }
FExpr fk_subst_fvars_pub(FastKernel *k, FExpr e, const uint32_t *fvs, const FExpr *vals, uint32_t n) {
    return subst_fvars(k, e, fvs, vals, n);
}
FExpr fk_open_lambda_prefix_pub(FastKernel *k, FExpr fn, const FExpr *args, uint32_t n) {
    return open_lambda_prefix(k, fn, args, n);
}
FExpr fk_unfold_def_app_pub(FastKernel *k, const FastDecl *d, const FLevel *us, uint32_t uc,
                            const FExpr *args, uint32_t argc) {
    return unfold_def_app(k, d, us, uc, args, argc);
}

bool fk_admit_decl(FastKernel *k, FastDecl *d) {
    if (__builtin_expect(k->strat.emit_trace, 0))
        return fk_admit_decl_traced(k, d);
    if (fk_find_decl(k, d->name)) return fk_fail(k, LEAN_REFUSE, "duplicate declaration");
    if (fk_is_quot_name(k, d->name)) return fk_fail(k, LEAN_REFUSE, "reserved quotient name");
    fk_begin_decl(k, d->params_off, d->params_count);

    FastTraceBuf *tt = k->strat.emit_trace ? &k->trace_type : NULL;
    FastTraceBuf *tv = k->strat.emit_trace ? &k->trace_val  : NULL;

    if (!k->strat.emit_trace && d->kind != LD_AXIOM &&
        fk_node(k, d->type)->tag == FE_PI && fk_node(k, d->value)->tag == FE_LAM) {
        if (!admit_fused_pi_lam(k, d)) return false;
    } else {
        FLevel lvl = 0;
        if (!fk_formation(k, d->type, &lvl, tt))
            return fk_diagnose(k, d->type, 0);
        if (d->kind == LD_AXIOM && !axiom_allowed(k, d))
            return fk_axiom_denied(k, d->name);
        if (d->kind == LD_THM && !fk_lvl_eq(k, lvl, 0))
            return fk_fail(k, LEAN_REFUSE, "theorem outside Prop");
        if (d->kind != LD_AXIOM) {
            if (!fk_closed_check(k, d->value)) return false;
            if (!fk_check(k, d->value, d->type, tv))
                return fk_diagnose(k, d->value, d->type);
        }
    }
    if (k->strat.emit_trace) {
        k->stats.trace_bytes_total += k->trace_type.len + k->trace_val.len;
        ++k->stats.trace_decls;
        if (k->audit_fn && !k->audit_fn(k->audit_ctx, k->decl_count, d,
                                        k->trace_type.data, k->trace_type.len,
                                        k->trace_val.data, k->trace_val.len))
            return fk_fail(k, LEAN_FAULT, "independent replay audit failed");
    }
    if (!fk_install_decl(k, d)) return false;
    if (d->kind == LD_DEF) {
        FastDecl *inst = &k->decls[k->decl_count - 1u];
        fk_recognize_arithmetic(k, inst);
        fk_recognize_lookup(k, inst);
    }
    fk_begin_decl(k, 0, 0);
    return k->status == LEAN_ACCEPT;
}

bool fk_check_thm_decl(FastKernel *k, const FastDecl *d, uint32_t decl_limit, uint64_t budget) {
    k->decl_limit = decl_limit;
    k->remaining = budget ? budget : UINT64_MAX;
    k->status = LEAN_ACCEPT;
    k->limit = LEAN_NO_LIMIT;
    k->reason = NULL;
    if (k->is_worker) k->nat_ok_epoch = k->str_ok_epoch = k->bytes_ok_epoch = 0u;
    fk_begin_decl(k, d->params_off, d->params_count);

    FastDecl tmp = *d;
    bool ok = true;
    if (fk_node(k, tmp.type)->tag == FE_PI && fk_node(k, tmp.value)->tag == FE_LAM) {
        ok = admit_fused_pi_lam(k, &tmp);
    } else {
        FLevel lvl = 0;
        if (!fk_formation(k, tmp.type, &lvl, NULL))
            ok = fk_diagnose(k, tmp.type, 0);
        else if (tmp.kind == LD_THM && !fk_lvl_eq(k, lvl, 0))
            ok = fk_fail(k, LEAN_REFUSE, "theorem outside Prop");
        else if (!fk_closed_check(k, tmp.value))
            ok = false;
        else if (!fk_check(k, tmp.value, tmp.type, NULL))
            ok = fk_diagnose(k, tmp.value, tmp.type);
    }
    bool accepted = ok && k->status == LEAN_ACCEPT;
    if (accepted) fk_begin_decl(k, 0, 0);
    return accepted;
}
