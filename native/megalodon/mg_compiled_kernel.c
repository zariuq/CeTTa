/*
 * mg_compiled_kernel.c - direct C host around the rulec-compiled MegalodonKernel.module.
 *
 * Included by native/megalodon/mg_kernel_instance.c after the rule runtime, components
 * and generated mgk_module.c, so every runtime/component symbol is instance-prefixed
 * (mgck_*) and only the mg_ck_* API is exported.
 */

#include "mg_compiled_kernel.h"
#include "mg_hash.h"

#include <stdlib.h>
#include <string.h>

/* ── per-theory compiled-kernel state ─────────────────────────────────── */

struct MgCkState {
    RcKhClient client;
    uint64_t theory_identity;
    uint64_t intern_epoch;
    uint32_t memo_epoch;

    /* Incremental indexed theory mirror (thy.idx). */
    bool has_base;
    T *prims_val;
    T *rs_val;
    T *tt_val;
    T *tenv_val;
    T *kt_val;
    T *sp_val;
    T *sk_val;
    T *thy_val;
    uint64_t nseq;
    uint64_t synced_rev;
    uint64_t synced_decl_len;
    uint32_t synced_assoc_len;
    uint32_t synced_withdrawal_len;

    /* Name id -> T* (bit string) and reserved-check tracking. */
    T **name_vals;
    uint8_t *name_reserved_added;
    uint32_t name_cap;

    /* Node caches (cleared whenever store.memo_epoch or intern_epoch changes). */
    RcPtrMap tp_map;
    RcPtrMap tm_map;
    RcPtrMap pf_map;
    RcPtrMap tplist_map;
    RcPtrMap tmlist_map;
    RcPtrMap ctx_map;
    /* Reverse decode caches (T* -> MgTp* or MgTm*; keys are held alive by tp_map/tm_map). */
    RcPtrMap dec_tp_map;
    RcPtrMap dec_tm_map;

    MgCkStats stats;
};

/* ── Megalodon call context for budget and "identity" relation hook ───── */

static MgCheck *g_ck_cur_check = NULL;
static const MgItem *g_ck_cur_item = NULL;
static T *g_ck_cur_name_val = NULL;
static T *g_ck_cur_tp_val = NULL;
static T *g_ck_cur_body_val = NULL;
static bool g_ck_cur_identity_known = false;
static bool g_ck_cur_identity_ok = false;
static bool g_ck_weights_ready = false;
static uint8_t g_ck_weight[RC_NRULES];

static bool ck_interrupt_hook(void) {
    return g_ck_cur_check && g_ck_cur_check->budget &&
           !mg_budget_poll(g_ck_cur_check->budget);
}

static void ck_init_weights(void) {
    if (g_ck_weights_ready)
        return;
    static const uint16_t heads[] = {
        C_pf_ref, C_pf_lazy, C_tm_infer, C_tm_infer_env,
        C_nf_app, C_nf_tapp, C_delta_named, C_delta_tt_named,
        C_tm_norm, C_tm_norm_tt, C_conv_lazy
    };
    rc_kh_init_head_weights(g_ck_weight, heads, sizeof(heads) / sizeof(heads[0]));
    g_ck_weights_ready = true;
}

static bool ck_budget_begin(MgCheck *c) {
    rc_kh_budget_setup(NULL, 0, 0, NULL, NULL);
    if (!c || !c->budget)
        return true;
    if (!mg_budget_poll(c->budget)) {
        mg_fail(c, c->budget->stop, "budget");
        return false;
    }
    if (c->budget->work_limit && c->budget->work_used >= c->budget->work_limit) {
        c->budget->stop = MG_EXHAUSTED;
        mg_fail(c, MG_EXHAUSTED, "budget");
        return false;
    }
    uint64_t lim = c->budget->work_limit;
    uint64_t raw_lim = lim ? (lim > UINT64_MAX / 128u ? UINT64_MAX : lim * 128u) : 0u;
    rc_kh_budget_setup(&c->budget->work_used, lim, raw_lim, g_ck_weight,
                       c->budget->interrupted ? ck_interrupt_hook : NULL);
    return true;
}

static size_t ck_mark_roots(void *state, void (*mark)(T *v)) {
    const MgCkState *ck = (const MgCkState *)state;
    size_t n = 0;
    T *roots[8] = {ck->prims_val, ck->rs_val, ck->tt_val, ck->tenv_val,
                   ck->kt_val, ck->sp_val, ck->sk_val, ck->thy_val};
    for (int i = 0; i < 8; ++i) {
        if (roots[i]) {
            if (mark)
                mark(roots[i]);
            ++n;
        }
    }
    for (uint32_t i = 0; i < ck->name_cap; ++i) {
        if (ck->name_vals[i]) {
            if (mark)
                mark(ck->name_vals[i]);
            ++n;
        }
    }
    n += rc_ptrmap_mark(&ck->tp_map, mark);
    n += rc_ptrmap_mark(&ck->tm_map, mark);
    n += rc_ptrmap_mark(&ck->pf_map, mark);
    n += rc_ptrmap_mark(&ck->tplist_map, mark);
    n += rc_ptrmap_mark(&ck->tmlist_map, mark);
    n += rc_ptrmap_mark(&ck->ctx_map, mark);
    return n;
}

static void ck_clear_node_caches(MgCkState *ck) {
    rc_ptrmap_clear(&ck->tp_map);
    rc_ptrmap_clear(&ck->tm_map);
    rc_ptrmap_clear(&ck->pf_map);
    rc_ptrmap_clear(&ck->tplist_map);
    rc_ptrmap_clear(&ck->tmlist_map);
    rc_ptrmap_clear(&ck->ctx_map);
    rc_ptrmap_clear(&ck->dec_tp_map);
    rc_ptrmap_clear(&ck->dec_tm_map);
}

static void ck_clear_all_caches(MgCkState *ck) {
    ck->has_base = false;
    ck->prims_val = NULL;
    ck->rs_val = NULL;
    ck->tt_val = NULL;
    ck->tenv_val = NULL;
    ck->kt_val = NULL;
    ck->sp_val = NULL;
    ck->sk_val = NULL;
    ck->thy_val = NULL;
    ck->nseq = 0;
    ck->synced_rev = 0;
    ck->synced_decl_len = 0;
    ck->synced_assoc_len = 0;
    ck->synced_withdrawal_len = 0;
    if (ck->name_vals)
        memset(ck->name_vals, 0, ck->name_cap * sizeof(T *));
    if (ck->name_reserved_added)
        memset(ck->name_reserved_added, 0, ck->name_cap * sizeof(uint8_t));
    ck_clear_node_caches(ck);
}

/* ── encoding: MgStore -> compiled module values ──────────────────────── */

static T *enc_name(MgCkState *ck, uint32_t id) {
    if (id >= ck->name_cap) {
        uint32_t ncap = ck->name_cap ? ck->name_cap : 256u;
        while (ncap <= id)
            ncap *= 2u;
        T **nv = mg_sys_realloc(ck->name_vals, ncap * sizeof(T *));
        if (!nv)
            rc_kh_fail("out of memory for name cache");
        memset(nv + ck->name_cap, 0, (ncap - ck->name_cap) * sizeof(T *));
        ck->name_vals = nv;
        uint8_t *nr = mg_sys_realloc(ck->name_reserved_added, ncap * sizeof(uint8_t));
        if (!nr)
            rc_kh_fail("out of memory for reserved cache");
        memset(nr + ck->name_cap, 0, (ncap - ck->name_cap) * sizeof(uint8_t));
        ck->name_reserved_added = nr;
        ck->name_cap = ncap;
    }
    if (ck->name_vals[id])
        return ck->name_vals[id];
    /* Injective LSB-first bit-string encoding of uint32_t id. */
    uint32_t bits[32];
    int nbits = 0;
    uint32_t v = id;
    while (v) {
        bits[nbits++] = v & 1u;
        v >>= 1u;
    }
    T *acc = RC_NUL_intern(C_nm_nil);
    for (int i = nbits - 1; i >= 0; --i)
        acc = RC_MK1_intern(bits[i] ? C_nm_i : C_nm_o, acc);
    ck->name_vals[id] = acc;
    return acc;
}

static uint32_t dec_name(T *v) {
    uint32_t id = 0;
    uint32_t bit = 0;
    while (RC_TAG_intern(v) != C_nm_nil) {
        if (RC_TAG_intern(v) == C_nm_i && bit < 32u)
            id |= (1u << bit);
        ++bit;
        v = RC_KID_intern(v, 0);
    }
    return id;
}

static T *enc_tp(MgCkState *ck, MgTp *a) {
    T *hit = rc_ptrmap_get(&ck->tp_map, a);
    if (hit)
        return hit;
    T *v = NULL;
    switch (a->tag) {
    case MG_TP_VAR:
        v = RC_MK1_intern(C_Tp_var, RC_IMM(a->n));
        break;
    case MG_TP_PROP:
        v = RC_NUL_intern(C_Tp_prop);
        break;
    case MG_TP_BASE:
        v = RC_MK1_intern(C_Tp_base, RC_IMM(a->n));
        break;
    case MG_TP_ARR: {
        T *x = enc_tp(ck, a->a);
        T *y = enc_tp(ck, a->b);
        v = RC_MK2_intern(C_Tp_arr, x, y);
        break;
    }
    case MG_TP_ALL: {
        T *x = enc_tp(ck, a->a);
        v = RC_MK1_intern(C_Tp_all, x);
        break;
    }
    default:
        rc_kh_fail("unknown MgTp tag");
    }
    if (!rc_ptrmap_put(&ck->tp_map, a, v))
        rc_kh_fail("out of memory for tp map");
    (void)rc_ptrmap_put(&ck->dec_tp_map, v, a);
    return v;
}

static T *enc_tm(MgCkState *ck, MgTm *m) {
    T *hit = rc_ptrmap_get(&ck->tm_map, m);
    if (hit)
        return hit;
    T *v = NULL;
    switch (m->tag) {
    case MG_TM_DB:
        v = RC_MK1_intern(C_Tm_db, RC_IMM(m->n));
        break;
    case MG_TM_NAME:
        v = RC_MK1_intern(C_Tm_named, enc_name(ck, m->n));
        break;
    case MG_TM_PRIM:
        v = RC_MK1_intern(C_Tm_prim, RC_IMM(m->n));
        break;
    case MG_TM_AP: {
        T *f = enc_tm(ck, m->f);
        T *x = enc_tm(ck, m->x);
        v = RC_MK2_intern(C_Tm_app, f, x);
        break;
    }
    case MG_TM_LAM: {
        T *a = enc_tp(ck, m->tp);
        T *b = enc_tm(ck, m->f);
        v = RC_MK2_intern(C_Tm_lam, a, b);
        break;
    }
    case MG_TM_IMP: {
        T *p = enc_tm(ck, m->f);
        T *q = enc_tm(ck, m->x);
        v = RC_MK2_intern(C_Tm_imp, p, q);
        break;
    }
    case MG_TM_ALL: {
        T *a = enc_tp(ck, m->tp);
        T *b = enc_tm(ck, m->f);
        v = RC_MK2_intern(C_Tm_all, a, b);
        break;
    }
    case MG_TM_TAP: {
        T *f = enc_tm(ck, m->f);
        T *a = enc_tp(ck, m->tp);
        v = RC_MK2_intern(C_Tm_typeApp, f, a);
        break;
    }
    case MG_TM_TLAM: {
        T *b = enc_tm(ck, m->f);
        v = RC_MK1_intern(C_Tm_typeLam, b);
        break;
    }
    case MG_TM_TALL: {
        T *b = enc_tm(ck, m->f);
        v = RC_MK1_intern(C_Tm_typeAll, b);
        break;
    }
    default:
        rc_kh_fail("unknown MgTm tag");
    }
    if (!rc_ptrmap_put(&ck->tm_map, m, v))
        rc_kh_fail("out of memory for tm map");
    (void)rc_ptrmap_put(&ck->dec_tm_map, v, m);
    return v;
}

/* Returns NULL and sets *had_gpa = true if pf contains an automation placeholder. */
static T *enc_pf(MgCkState *ck, const MgPf *pf, bool *had_gpa) {
    T *hit = rc_ptrmap_get(&ck->pf_map, pf);
    if (hit)
        return hit;
    T *v = NULL;
    switch (pf->tag) {
    case MG_PF_GPA:
        *had_gpa = true;
        return NULL;
    case MG_PF_HYP:
        v = RC_MK1_intern(C_Pf_hyp, RC_IMM(pf->n));
        break;
    case MG_PF_KNOWN:
        v = RC_MK1_intern(C_Pf_known, enc_name(ck, pf->n));
        break;
    case MG_PF_TMAP: {
        T *d = enc_pf(ck, pf->p, had_gpa);
        if (!d) return NULL;
        T *m = enc_tm(ck, pf->t);
        v = RC_MK2_intern(C_Pf_termApp, d, m);
        break;
    }
    case MG_PF_PFAP: {
        T *d = enc_pf(ck, pf->p, had_gpa);
        if (!d) return NULL;
        T *e = enc_pf(ck, pf->q, had_gpa);
        if (!e) return NULL;
        v = RC_MK2_intern(C_Pf_proofApp, d, e);
        break;
    }
    case MG_PF_PLAM: {
        T *p = enc_tm(ck, pf->t);
        T *d = enc_pf(ck, pf->p, had_gpa);
        if (!d) return NULL;
        v = RC_MK2_intern(C_Pf_proofLam, p, d);
        break;
    }
    case MG_PF_TLAM: {
        T *a = enc_tp(ck, pf->tp);
        T *d = enc_pf(ck, pf->p, had_gpa);
        if (!d) return NULL;
        v = RC_MK2_intern(C_Pf_termLam, a, d);
        break;
    }
    case MG_PF_TPAP: {
        T *d = enc_pf(ck, pf->p, had_gpa);
        if (!d) return NULL;
        T *a = enc_tp(ck, pf->tp);
        v = RC_MK2_intern(C_Pf_typeApp, d, a);
        break;
    }
    case MG_PF_TPLAM: {
        T *d = enc_pf(ck, pf->p, had_gpa);
        if (!d) return NULL;
        v = RC_MK1_intern(C_Pf_typeLam, d);
        break;
    }
    default:
        rc_kh_fail("unknown MgPf tag");
    }
    if (!rc_ptrmap_put(&ck->pf_map, pf, v))
        rc_kh_fail("out of memory for pf map");
    return v;
}

static T *enc_tplist(MgCkState *ck, const MgTpList *l) {
    if (!l)
        return RC_NUL_intern(C_tps_nil);
    T *hit = rc_ptrmap_get(&ck->tplist_map, l);
    if (hit)
        return hit;
    T *tail = enc_tplist(ck, l->tail);
    T *head = enc_tp(ck, l->head);
    T *v = RC_MK2_intern(C_tps_cons, head, tail);
    if (!rc_ptrmap_put(&ck->tplist_map, l, v))
        rc_kh_fail("out of memory for tplist map");
    return v;
}

static T *enc_tmlist(MgCkState *ck, const MgTmList *l) {
    if (!l)
        return RC_NUL_intern(C_tms_nil);
    T *hit = rc_ptrmap_get(&ck->tmlist_map, l);
    if (hit)
        return hit;
    T *tail = enc_tmlist(ck, l->tail);
    T *head = enc_tm(ck, l->head);
    T *v = RC_MK2_intern(C_tms_cons, head, tail);
    if (!rc_ptrmap_put(&ck->tmlist_map, l, v))
        rc_kh_fail("out of memory for tmlist map");
    return v;
}

static T *enc_ctx(MgCkState *ck, const MgCtx *ctx) {
    T *hit = rc_ptrmap_get(&ck->ctx_map, ctx);
    if (hit)
        return hit;
    T *ts = enc_tplist(ck, ctx->terms);
    T *hs = enc_tmlist(ck, ctx->hyps);
    T *v = RC_MK3_intern(C_ctx, RC_IMM(ctx->depth), ts, hs);
    if (!rc_ptrmap_put(&ck->ctx_map, ctx, v))
        rc_kh_fail("out of memory for ctx map");
    return v;
}

/* ── decoding: compiled module values -> MgStore ──────────────────────── */

static MgTp *dec_tp(MgCkState *ck, MgStore *s, T *v) {
    MgTp *hit = rc_ptrmap_get(&ck->dec_tp_map, v);
    if (hit)
        return hit;
    MgTp *r = NULL;
    switch (RC_TAG_intern(v)) {
    case C_Tp_var:
        r = mg_tp_var(s, (uint32_t)RC_IMM_VAL(RC_KID_intern(v, 0)));
        break;
    case C_Tp_prop:
        r = mg_tp_prop(s);
        break;
    case C_Tp_base:
        r = mg_tp_base(s, (uint32_t)RC_IMM_VAL(RC_KID_intern(v, 0)));
        break;
    case C_Tp_arr: {
        MgTp *a = dec_tp(ck, s, RC_KID_intern(v, 0));
        MgTp *b = a ? dec_tp(ck, s, RC_KID_intern(v, 1)) : NULL;
        r = b ? mg_tp_arr(s, a, b) : NULL;
        break;
    }
    case C_Tp_all: {
        MgTp *a = dec_tp(ck, s, RC_KID_intern(v, 0));
        r = a ? mg_tp_all(s, a) : NULL;
        break;
    }
    default:
        return NULL;
    }
    if (r && rc_ptrmap_put(&ck->tp_map, r, v))
        (void)rc_ptrmap_put(&ck->dec_tp_map, v, r);
    return r;
}

static MgTm *dec_tm(MgCkState *ck, MgStore *s, T *v) {
    MgTm *hit = rc_ptrmap_get(&ck->dec_tm_map, v);
    if (hit)
        return hit;
    MgTm *r = NULL;
    switch (RC_TAG_intern(v)) {
    case C_Tm_db:
        r = mg_tm_db(s, (uint32_t)RC_IMM_VAL(RC_KID_intern(v, 0)));
        break;
    case C_Tm_named:
        r = mg_tm_name(s, dec_name(RC_KID_intern(v, 0)));
        break;
    case C_Tm_prim:
        r = mg_tm_prim(s, (uint32_t)RC_IMM_VAL(RC_KID_intern(v, 0)));
        break;
    case C_Tm_app: {
        MgTm *f = dec_tm(ck, s, RC_KID_intern(v, 0));
        MgTm *x = f ? dec_tm(ck, s, RC_KID_intern(v, 1)) : NULL;
        r = x ? mg_tm_ap(s, f, x) : NULL;
        break;
    }
    case C_Tm_lam: {
        MgTp *a = dec_tp(ck, s, RC_KID_intern(v, 0));
        MgTm *b = a ? dec_tm(ck, s, RC_KID_intern(v, 1)) : NULL;
        r = b ? mg_tm_lam(s, a, b) : NULL;
        break;
    }
    case C_Tm_imp: {
        MgTm *p = dec_tm(ck, s, RC_KID_intern(v, 0));
        MgTm *q = p ? dec_tm(ck, s, RC_KID_intern(v, 1)) : NULL;
        r = q ? mg_tm_imp(s, p, q) : NULL;
        break;
    }
    case C_Tm_all: {
        MgTp *a = dec_tp(ck, s, RC_KID_intern(v, 0));
        MgTm *b = a ? dec_tm(ck, s, RC_KID_intern(v, 1)) : NULL;
        r = b ? mg_tm_all(s, a, b) : NULL;
        break;
    }
    case C_Tm_typeApp: {
        MgTm *f = dec_tm(ck, s, RC_KID_intern(v, 0));
        MgTp *a = f ? dec_tp(ck, s, RC_KID_intern(v, 1)) : NULL;
        r = a ? mg_tm_tap(s, f, a) : NULL;
        break;
    }
    case C_Tm_typeLam: {
        MgTm *b = dec_tm(ck, s, RC_KID_intern(v, 0));
        r = b ? mg_tm_tlam(s, b) : NULL;
        break;
    }
    case C_Tm_typeAll: {
        MgTm *b = dec_tm(ck, s, RC_KID_intern(v, 0));
        r = b ? mg_tm_tall(s, b) : NULL;
        break;
    }
    default:
        return NULL;
    }
    if (r && rc_ptrmap_put(&ck->tm_map, r, v))
        (void)rc_ptrmap_put(&ck->dec_tm_map, v, r);
    return r;
}

/* ── host relation "identity" for ADMIT-DEF-REALIZE ───────────────────── */

static bool ck_relation_hook(int rel, int n, T *const *args) {
    (void)rel;
    if (n != 3 || !g_ck_cur_check)
        return false;
    if (g_ck_cur_item && args[0] == g_ck_cur_name_val &&
        args[1] == g_ck_cur_tp_val && args[2] == g_ck_cur_body_val &&
        g_ck_cur_identity_known) {
        return g_ck_cur_identity_ok;
    }
    return false;
}

/* ── incremental theory sync ──────────────────────────────────────────── */

static bool ck_is_reserved_name(const MgTheory *t, uint32_t id) {
    const MgName *n = mg_name_get(&t->store, id);
    if (!n)
        return false;
    for (uint32_t i = 0; i < t->reserved_len; ++i) {
        if (strcmp(n->text, t->reserved[i]) == 0)
            return true;
    }
    return false;
}

static T *ck_build_thy_idx(MgCkState *ck) {
    T *kids[6] = {ck->tenv_val, ck->rs_val, RC_IMM(ck->nseq),
                  ck->kt_val, ck->sp_val, ck->sk_val};
    return rc_intern_node(C_thy_idx, 6, kids);
}

static void ck_ensure_reserved_for(MgCkState *ck, const MgTheory *t, uint32_t id) {
    T *nv = enc_name(ck, id);
    if (id < ck->name_cap && !ck->name_reserved_added[id] && ck_is_reserved_name(t, id)) {
        ck->rs_val = RC_MK2_intern(C_names_cons, nv, ck->rs_val);
        ck->name_reserved_added[id] = 1;
        ck->thy_val = ck_build_thy_idx(ck);
    }
}

static void ck_sync(MgCkState *ck, MgEnv env) {
    const MgTheory *t = env.theory;
    uint64_t rev = env.rev;
    uint64_t t0 = rc_kh_now_ns();
    uint64_t cur_epoch = rc_intern_epoch();

    bool full_reset = !ck->has_base ||
                      ck->theory_identity != t->identity ||
                      ck->intern_epoch != cur_epoch ||
                      rev < ck->synced_rev ||
                      t->withdrawal_len != ck->synced_withdrawal_len;

    if (!full_reset && ck->memo_epoch != t->store.memo_epoch) {
        /* mg_store_release freed transient Mg nodes after a mark; clear only
         * Mg-pointer caches while keeping the interned theory tries intact. */
        ck_clear_node_caches(ck);
        ck->memo_epoch = t->store.memo_epoch;
    }

    bool tt_changed = full_reset;
    bool changed = full_reset;

    if (full_reset) {
        ck_clear_all_caches(ck);
        ck->theory_identity = t->identity;
        ck->intern_epoch = cur_epoch;
        ck->memo_epoch = t->store.memo_epoch;

        /* Build Prims list in index order: prims.nth(ps, i) = t->prims[i]. */
        T *ps = RC_NUL_intern(C_prims_nil);
        for (uint32_t i = t->prim_len; i > 0u; --i) {
            MgTp *pt = t->prims[i - 1u];
            T *entry = pt ? RC_MK1_intern(C_prim_some, enc_tp(ck, pt))
                          : RC_NUL_intern(C_prim_none);
            ps = RC_MK2_intern(C_prims_cons, entry, ps);
        }
        ck->prims_val = ps;
        ck->rs_val = RC_NUL_intern(C_names_nil);
        for (uint32_t id = 1u; id < t->store.name_len; ++id) {
            if (ck_is_reserved_name(t, id)) {
                T *nv = enc_name(ck, id);
                ck->rs_val = RC_MK2_intern(C_names_cons, nv, ck->rs_val);
                ck->name_reserved_added[id] = 1;
            }
        }
        ck->tt_val = RC_NUL_intern(C_tt_nil);
        ck->kt_val = RC_NUL_intern(C_kt_nil);
        ck->sp_val = RC_NUL_intern(C_st_nil);
        ck->sk_val = RC_NUL_intern(C_st_nil);
        ck->nseq = 0;
        ck->synced_decl_len = 0;
        ck->synced_assoc_len = 0;
        ck->synced_withdrawal_len = t->withdrawal_len;
        ck->has_base = true;
    }

    /* Incrementally extend SelTries (never charged to theorem budget). */
    for (uint32_t i = ck->synced_assoc_len; i < t->assoc_len; ++i) {
        const MgAssociation *a = &t->assoc[i];
        T *nm = enc_name(ck, a->name);
        if (a->ns == MG_NS_TERM) {
            T *args[3] = {ck->sp_val, nm, RC_MK1_intern(C_se_param, enc_tp(ck, a->type))};
            ck->sp_val = rc_call(C_st_put, args);
        } else {
            T *args[3] = {ck->sk_val, nm, RC_MK1_intern(C_se_known, enc_tm(ck, a->prop))};
            ck->sk_val = rc_call(C_st_put, args);
        }
        changed = true;
    }
    ck->synced_assoc_len = t->assoc_len;

    /* Incrementally extend TermTrie / KnownTrie up to snapshot revision `rev`. */
    uint64_t next_decl = ck->synced_decl_len;
    while (next_decl < t->decl_len) {
        const MgDecl *d = t->decls[next_decl];
        if (d->added_rev > rev)
            break;
        if (mg_env_decl_visible(env, d)) {
            T *nm = enc_name(ck, d->name);
            switch (d->kind) {
            case MG_DECL_PARAMETER: {
                T *args[4] = {ck->tt_val, nm, RC_MK1_intern(C_te_param, enc_tp(ck, d->type)),
                              RC_IMM(d->seq)};
                ck->tt_val = rc_call(C_tt_put, args);
                tt_changed = true;
                break;
            }
            case MG_DECL_DEFINITION: {
                T *args[4] = {ck->tt_val, nm,
                              RC_MK2_intern(C_te_def, enc_tp(ck, d->type), enc_tm(ck, d->def)),
                              RC_IMM(d->seq)};
                ck->tt_val = rc_call(C_tt_put, args);
                tt_changed = true;
                break;
            }
            case MG_DECL_AXIOM:
            case MG_DECL_THEOREM: {
                T *args[3] = {ck->kt_val, nm, RC_MK1_intern(C_ke_known, enc_tm(ck, d->prop))};
                ck->kt_val = rc_call(C_kt_put, args);
                break;
            }
            default:
                rc_kh_fail("unknown MgDecl kind");
            }
            if (d->seq + 1u > ck->nseq)
                ck->nseq = d->seq + 1u;
            changed = true;
        }
        ++next_decl;
    }
    ck->synced_decl_len = next_decl;
    ck->synced_rev = rev;

    if (tt_changed || !ck->tenv_val)
        ck->tenv_val = RC_MK2_intern(C_tenv, ck->prims_val, ck->tt_val);
    if (changed || !ck->thy_val)
        ck->thy_val = ck_build_thy_idx(ck);

    ck->stats.sync_ns += rc_kh_now_ns() - t0;
}

static void ck_init_runtime_locked(void) {
    ck_init_weights();
    RcKhConfig cfg = {.relation_hook = ck_relation_hook, .use_tables = false};
    rc_kh_init_locked(&cfg);
}

static void ck_finish_call_locked(bool failed) {
    g_ck_cur_check = NULL;
    g_ck_cur_item = NULL;
    g_ck_cur_identity_known = false;
    g_ck_cur_identity_ok = false;
    rc_kh_finish_locked(failed);
}

/* ── public lifecycle ─────────────────────────────────────────────────── */

static MgCkState *ck_new_locked(void) {
    MgCkState *ck = mg_sys_alloc(sizeof(*ck));
    if (!ck)
        return NULL;
    memset(ck, 0, sizeof(*ck));
    RcAllocOps ops = {mg_sys_alloc, mg_sys_free};
    rc_ptrmap_init(&ck->tp_map, ops);
    rc_ptrmap_init(&ck->tm_map, ops);
    rc_ptrmap_init(&ck->pf_map, ops);
    rc_ptrmap_init(&ck->tplist_map, ops);
    rc_ptrmap_init(&ck->tmlist_map, ops);
    rc_ptrmap_init(&ck->ctx_map, ops);
    rc_ptrmap_init(&ck->dec_tp_map, ops);
    rc_ptrmap_init(&ck->dec_tm_map, ops);
    ck_init_runtime_locked();
    ck->client.mark_roots = ck_mark_roots;
    ck->client.state = ck;
    rc_kh_register_client_locked(&ck->client);
    return ck;
}

MgCkState *mg_ck_new(void) {
    rc_kh_lock();
    MgCkState *ck = ck_new_locked();
    rc_kh_unlock();
    return ck;
}

MgCkState *mg_ck_for_theory(MgTheory *t) {
    if (!t)
        return NULL;
    rc_kh_lock();
    if (!t->ck)
        t->ck = ck_new_locked();
    MgCkState *ck = t->ck;
    rc_kh_unlock();
    return ck;
}

void mg_ck_free(MgCkState *ck) {
    if (!ck)
        return;
    rc_kh_lock();
    mg_sys_free(ck->name_vals);
    mg_sys_free(ck->name_reserved_added);
    rc_ptrmap_free(&ck->tp_map);
    rc_ptrmap_free(&ck->tm_map);
    rc_ptrmap_free(&ck->pf_map);
    rc_ptrmap_free(&ck->tplist_map);
    rc_ptrmap_free(&ck->tmlist_map);
    rc_ptrmap_free(&ck->ctx_map);
    rc_ptrmap_free(&ck->dec_tp_map);
    rc_ptrmap_free(&ck->dec_tm_map);
    rc_kh_unregister_client_locked(&ck->client);
    rc_kh_unlock();
    mg_sys_free(ck);
}

MgCkStats mg_ck_stats(const MgCkState *ck) {
    return ck ? ck->stats : (MgCkStats){0};
}

void mg_ck_stats_reset(MgCkState *ck) {
    if (ck)
        memset(&ck->stats, 0, sizeof(ck->stats));
}

void mg_ck_set_timing(bool on) {
    rc_kh_set_timing(on);
}

void mg_ck_dump_profile(FILE *out) {
    rc_kh_dump_profile(out);
}

/* ── compiled-kernel judgment entries ─────────────────────────────────── */

static MgStatus ck_fail_status(MgCheck *c) {
    const char *msg = rc_kh_fail_msg() ? rc_kh_fail_msg() : "compiled kernel failure";
    MgStatus st = MG_CAPACITY;
    if (strstr(msg, "budget exhausted") != NULL) {
        st = MG_EXHAUSTED;
        if (c && c->budget && c->budget->stop == MG_OK)
            c->budget->stop = MG_EXHAUSTED;
    } else if (strstr(msg, "budget interrupted") != NULL) {
        st = MG_INTERRUPTED;
        if (c && c->budget && c->budget->stop == MG_OK)
            c->budget->stop = MG_INTERRUPTED;
    } else if (strstr(msg, "memory") != NULL) {
        st = MG_NOMEM;
    }
    mg_fail(c, st, msg);
    return st;
}

static bool ck_name_withdrawn(MgEnv env, uint32_t name, MgNamespace ns) {
    const MgName *n = mg_name_get(&env.theory->store, name);
    if (!n || !n->decl[ns])
        return false;
    return !mg_env_decl_visible(env, n->decl[ns]);
}

MgStatus mg_ck_item_check(MgCkState *ck, MgCheck *c, const MgItem *item) {
    if (!item)
        return MG_MALFORMED;
    /* Protected-fragment / shape check preserves MG_MALFORMED vs MG_REFUSED. */
    switch (item->kind) {
    case MG_ITEM_PARAMETER:
        break;
    case MG_ITEM_DEFINITION:
        if (item->body && !mg_tm_protected(item->body))
            return mg_fail(c, MG_MALFORMED, "definition outside the protected fragment"), MG_MALFORMED;
        if (!item->body)
            return mg_fail(c, MG_MALFORMED, "item outside the protected fragment"), MG_MALFORMED;
        break;
    case MG_ITEM_KNOWN:
    case MG_ITEM_CONJECTURE:
        if (!item->prop || !mg_tm_protected(item->prop))
            return mg_fail(c, MG_MALFORMED, "proposition outside the protected fragment"), MG_MALFORMED;
        break;
    case MG_ITEM_THEOREM:
        if (!item->prop || !item->proof || !mg_tm_protected(item->prop) ||
            !item->proof->payload_protected)
            return mg_fail(c, MG_MALFORMED, "theorem outside the protected fragment"), MG_MALFORMED;
        break;
    default:
        return MG_MALFORMED;
    }

    /* Precompute realization identity before locking g_ck_lock (mg_hash_names_definition
     * calls mg_tm_nf, avoiding any re-entrant lock acquisition). */
    bool id_known = false, id_ok = false;
    if (item->kind == MG_ITEM_DEFINITION && item->name && item->type && item->body &&
        !mg_theory_name_fresh(c->env.theory, item->name, MG_NS_TERM)) {
        const MgName *n = mg_name_get(&c->env.theory->store, item->name);
        const MgDecl *p = n ? n->decl[MG_NS_TERM] : NULL;
        if (p && p->kind == MG_DECL_PARAMETER && !n->realization &&
            mg_env_decl_visible(c->env, p) && p->type == item->type) {
            id_known = true;
            id_ok = mg_hash_names_definition(c, item->name, item->type, item->body);
            if (c->status != MG_OK)
                return c->status;
        }
    }

    rc_kh_lock();
    ck_init_runtime_locked();
    rc_kh_call_begin_locked();
    g_ck_cur_check = c;
    g_ck_cur_item = item;
    g_ck_cur_name_val = NULL;
    g_ck_cur_tp_val = NULL;
    g_ck_cur_body_val = NULL;
    g_ck_cur_identity_known = id_known;
    g_ck_cur_identity_ok = id_ok;

    MgStatus status = MG_OK;
    if (setjmp(rc_kh_jmp) != 0) {
        status = ck_fail_status(c);
        goto done;
    }
    rc_kh_jmp_arm_locked();

    ck_sync(ck, c->env);

    uint64_t te0 = rc_kh_now_ns();
    int j = -1;
    T *args[4] = {0};
    bool had_gpa = false;

    switch (item->kind) {
    case MG_ITEM_PARAMETER:
        if (!item->type || !item->name || ck_name_withdrawn(c->env, item->name, MG_NS_TERM)) {
            status = MG_REFUSED;
            mg_fail(c, MG_REFUSED, "parameter malformed or not fresh");
            goto done;
        }
        ck_ensure_reserved_for(ck, c->env.theory, item->name);
        j = C_thy_admit_param;
        args[0] = ck->thy_val;
        args[1] = enc_name(ck, item->name);
        args[2] = enc_tp(ck, item->type);
        break;
    case MG_ITEM_DEFINITION:
        if (!item->type || !item->body || !item->name || ck_name_withdrawn(c->env, item->name, MG_NS_TERM)) {
            status = MG_REFUSED;
            mg_fail(c, MG_REFUSED, "definition malformed");
            goto done;
        }
        ck_ensure_reserved_for(ck, c->env.theory, item->name);
        j = C_thy_admit_def;
        args[0] = ck->thy_val;
        args[1] = enc_name(ck, item->name);
        args[2] = enc_tp(ck, item->type);
        args[3] = enc_tm(ck, item->body);
        g_ck_cur_name_val = args[1];
        g_ck_cur_tp_val = args[2];
        g_ck_cur_body_val = args[3];
        break;
    case MG_ITEM_KNOWN:
        if (!item->name || ck_name_withdrawn(c->env, item->name, MG_NS_KNOWN)) {
            status = MG_REFUSED;
            mg_fail(c, MG_REFUSED, "name is not fresh");
            goto done;
        }
        ck_ensure_reserved_for(ck, c->env.theory, item->name);
        j = C_thy_admit_axiom;
        args[0] = ck->thy_val;
        args[1] = enc_name(ck, item->name);
        args[2] = enc_tm(ck, item->prop);
        break;
    case MG_ITEM_THEOREM:
        if (!item->name || ck_name_withdrawn(c->env, item->name, MG_NS_KNOWN)) {
            status = MG_REFUSED;
            mg_fail(c, MG_REFUSED, "name is not fresh");
            goto done;
        }
        ck_ensure_reserved_for(ck, c->env.theory, item->name);
        j = C_thy_admit_thm;
        args[0] = ck->thy_val;
        args[1] = enc_name(ck, item->name);
        args[2] = enc_tm(ck, item->prop);
        args[3] = enc_pf(ck, item->proof, &had_gpa);
        if (had_gpa) {
            status = MG_REFUSED;
            mg_fail(c, MG_REFUSED, "automation placeholder is not a proof");
            goto done;
        }
        break;
    case MG_ITEM_CONJECTURE:
        j = C_thy_conjecture;
        args[0] = ck->thy_val;
        args[1] = enc_tm(ck, item->prop);
        break;
    }
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!ck_budget_begin(c)) {
        status = c->status;
        goto done;
    }

    uint64_t r0 = rc_kh_count_total();
    T *res = NULL;
    if (item->kind == MG_ITEM_THEOREM && c->env.theory->reference_conversion) {
        T *fr_args[2] = {ck->thy_val, args[1]};
        T *fr = rc_call(C_thy_fresh_known, fr_args);
        if (fr && RC_TAG_symbolic(fr) == C_bool_t) {
            T *targs[3] = {ck->thy_val, args[2], args[3]};
            res = rc_call(C_thm_check, targs);
        }
    } else {
        res = rc_call(j, args);
    }
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res) {
        status = (c->status != MG_OK) ? c->status : MG_REFUSED;
        if (c->status == MG_OK) {
            const char *why = "refused by compiled kernel module";
            if (item->kind == MG_ITEM_PARAMETER || item->kind == MG_ITEM_DEFINITION) {
                if (!mg_theory_name_fresh(c->env.theory, item->name, MG_NS_TERM))
                    why = "name is not fresh";
            } else if (item->kind == MG_ITEM_KNOWN) {
                if (!mg_theory_name_fresh(c->env.theory, item->name, MG_NS_KNOWN))
                    why = "name is not fresh";
            } else if (item->kind == MG_ITEM_THEOREM) {
                if (!mg_theory_name_fresh(c->env.theory, item->name, MG_NS_KNOWN))
                    why = "name is not fresh";
                else
                    why = "proof does not prove the stated proposition";
            }
            mg_fail(c, MG_REFUSED, why);
        }
    }

done:
    ck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return status;
}

MgStatus mg_ck_check_theorem_proof(MgCkState *ck, MgCheck *c, MgTm *claim, MgPf *proof) {
    if (!claim || !proof)
        return MG_MALFORMED;
    if (!mg_tm_protected(claim) || !proof->payload_protected)
        return mg_fail(c, MG_MALFORMED, "theorem outside the protected fragment"), MG_MALFORMED;

    rc_kh_lock();
    ck_init_runtime_locked();
    rc_kh_call_begin_locked();
    g_ck_cur_check = c;
    g_ck_cur_item = NULL;

    MgStatus status = MG_OK;
    if (setjmp(rc_kh_jmp) != 0) {
        status = ck_fail_status(c);
        goto done;
    }
    rc_kh_jmp_arm_locked();

    ck_sync(ck, c->env);
    uint64_t te0 = rc_kh_now_ns();
    bool had_gpa = false;
    T *args[3];
    args[0] = ck->thy_val;
    args[1] = enc_tm(ck, claim);
    args[2] = enc_pf(ck, proof, &had_gpa);
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (had_gpa) {
        status = MG_REFUSED;
        mg_fail(c, MG_REFUSED, "automation placeholder is not a proof");
        goto done;
    }

    if (!ck_budget_begin(c)) {
        status = c->status;
        goto done;
    }

    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(c->env.theory->reference_conversion ? C_thm_check : C_thm_check_lazy, args);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res) {
        status = (c->status != MG_OK) ? c->status : MG_REFUSED;
        if (c->status == MG_OK)
            mg_fail(c, MG_REFUSED, "proof does not prove the stated proposition");
    }

done:
    ck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return status;
}

MgTp *mg_ck_infer(MgCkState *ck, MgCheck *c, uint32_t depth, MgTpList *terms, MgTm *m) {
    if (!m)
        return NULL;
    rc_kh_lock();
    ck_init_runtime_locked();
    rc_kh_call_begin_locked();
    g_ck_cur_check = c;
    g_ck_cur_item = NULL;

    MgTp *out = NULL;
    if (setjmp(rc_kh_jmp) != 0) {
        ck_fail_status(c);
        goto done;
    }
    rc_kh_jmp_arm_locked();

    ck_sync(ck, c->env);
    uint64_t te0 = rc_kh_now_ns();
    T *args[4] = {ck->tenv_val, RC_IMM(depth), enc_tplist(ck, terms), enc_tm(ck, m)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!ck_budget_begin(c))
        goto done;

    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_tm_infer_env, args);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res) {
        if (c->status == MG_OK) {
            const char *why = "ill-typed term";
            if (m->tag == MG_TM_PRIM &&
                (m->n >= c->env.theory->prim_len || !c->env.theory->prims[m->n]))
                why = "not a primitive of the selected theory";
            mg_fail(c, MG_REFUSED, why);
        }
    } else {
        out = dec_tp(ck, &c->env.theory->store, res);
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
        if (!out && c->status == MG_OK)
            mg_fail(c, MG_NOMEM, "allocation");
    }

done:
    ck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

bool mg_ck_isprop(MgCkState *ck, MgCheck *c, uint32_t depth, MgTpList *terms, MgTm *m) {
    if (!m)
        return false;
    rc_kh_lock();
    ck_init_runtime_locked();
    rc_kh_call_begin_locked();
    g_ck_cur_check = c;
    g_ck_cur_item = NULL;

    bool ok = false;
    if (setjmp(rc_kh_jmp) != 0) {
        ck_fail_status(c);
        goto done;
    }
    rc_kh_jmp_arm_locked();

    ck_sync(ck, c->env);
    uint64_t te0 = rc_kh_now_ns();
    T *args[4] = {ck->tenv_val, RC_IMM(depth), enc_tplist(ck, terms), enc_tm(ck, m)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!ck_budget_begin(c))
        goto done;

    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_tm_isprop_env, args);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    ok = (res != NULL);
    if (!ok && c->status == MG_OK)
        mg_fail(c, MG_REFUSED, "not a proposition");

done:
    ck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return ok;
}

MgStatus mg_ck_conv(MgCkState *ck, MgCheck *c, uint32_t depth, MgTpList *terms,
                    MgTm *a, MgTm *b, bool *equal) {
    *equal = false;
    if (!a || !b)
        return MG_MALFORMED;
    rc_kh_lock();
    ck_init_runtime_locked();
    rc_kh_call_begin_locked();
    g_ck_cur_check = c;
    g_ck_cur_item = NULL;

    MgStatus status = MG_OK;
    if (setjmp(rc_kh_jmp) != 0) {
        status = ck_fail_status(c);
        goto done;
    }
    rc_kh_jmp_arm_locked();

    ck_sync(ck, c->env);
    uint64_t te0 = rc_kh_now_ns();
    T *args[5] = {ck->thy_val, RC_IMM(depth), enc_tplist(ck, terms), enc_tm(ck, a), enc_tm(ck, b)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!ck_budget_begin(c)) {
        status = c->status;
        goto done;
    }

    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_tm_conv, args);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res) {
        status = MG_REFUSED;
        if (c->status == MG_OK)
            mg_fail(c, MG_REFUSED, "conversion refused");
    } else {
        *equal = (RC_TAG_symbolic(res) == C_bool_t);
    }

done:
    ck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return status;
}

MgStatus mg_ck_conv_typed(MgCkState *ck, MgCheck *c, MgTm *a, MgTm *b, bool *equal) {
    *equal = false;
    if (!a || !b)
        return MG_MALFORMED;
    if (c->status != MG_OK)
        return c->status;
    if (a == b) {
        if (c->budget && !mg_budget_charge(c->budget, 1u)) {
            mg_fail(c, c->budget->stop, "budget");
            return c->status;
        }
        *equal = true;
        return MG_OK;
    }
    rc_kh_lock();
    ck_init_runtime_locked();
    rc_kh_call_begin_locked();
    g_ck_cur_check = c;
    g_ck_cur_item = NULL;

    MgStatus status = MG_OK;
    if (setjmp(rc_kh_jmp) != 0) {
        status = ck_fail_status(c);
        goto done;
    }
    rc_kh_jmp_arm_locked();

    ck_sync(ck, c->env);
    uint64_t te0 = rc_kh_now_ns();
    T *ta = enc_tm(ck, a);
    T *tb = enc_tm(ck, b);
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!ck_budget_begin(c)) {
        status = c->status;
        goto done;
    }

    uint64_t r0 = rc_kh_count_total();
    T *res = NULL;
    if (c->env.theory->reference_conversion) {
        T *args[4] = {ck->thy_val, RC_NUL_symbolic(C_bool_t), ta, tb};
        res = rc_call(C_conv_typed, args);
    } else {
        T *args[3] = {ck->tt_val, ta, tb};
        res = rc_call(C_conv_lazy, args);
    }
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res) {
        status = MG_REFUSED;
        if (c->status == MG_OK)
            mg_fail(c, MG_REFUSED, "conversion refused");
    } else {
        *equal = (RC_TAG_symbolic(res) == C_bool_t);
    }

done:
    ck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return status;
}

MgTm *mg_ck_tm_nf(MgCkState *ck, MgCheck *c, MgTm *m) {
    if (!m)
        return NULL;
    rc_kh_lock();
    ck_init_runtime_locked();
    rc_kh_call_begin_locked();
    g_ck_cur_check = c;
    g_ck_cur_item = NULL;

    MgTm *out = NULL;
    if (setjmp(rc_kh_jmp) != 0) {
        ck_fail_status(c);
        goto done;
    }
    rc_kh_jmp_arm_locked();

    uint64_t te0 = rc_kh_now_ns();
    if (ck->intern_epoch != rc_intern_epoch()) {
        ck_sync(ck, c->env);
    } else if (ck->memo_epoch != c->env.theory->store.memo_epoch) {
        ck_clear_node_caches(ck);
        ck->memo_epoch = c->env.theory->store.memo_epoch;
    }
    T *args[1] = {enc_tm(ck, m)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!ck_budget_begin(c))
        goto done;

    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_tm_nf, args);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (res) {
        out = (res == args[0]) ? m : dec_tm(ck, &c->env.theory->store, res);
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
        if (!out && c->status == MG_OK)
            mg_fail(c, MG_NOMEM, "allocation");
    } else if (c->status == MG_OK) {
        mg_fail(c, MG_REFUSED, "tm.nf failed");
    }

done:
    ck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

MgTm *mg_ck_tm_normalize(MgCkState *ck, MgCheck *c, MgTm *m) {
    if (!m)
        return NULL;
    rc_kh_lock();
    ck_init_runtime_locked();
    rc_kh_call_begin_locked();
    g_ck_cur_check = c;
    g_ck_cur_item = NULL;

    MgTm *out = NULL;
    if (setjmp(rc_kh_jmp) != 0) {
        ck_fail_status(c);
        goto done;
    }
    rc_kh_jmp_arm_locked();

    ck_sync(ck, c->env);
    uint64_t te0 = rc_kh_now_ns();
    T *args[2] = {ck->tt_val, enc_tm(ck, m)};
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (!ck_budget_begin(c))
        goto done;

    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(C_tm_norm_tt, args);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (res) {
        out = (res == args[1]) ? m : dec_tm(ck, &c->env.theory->store, res);
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
        if (!out && c->status == MG_OK)
            mg_fail(c, MG_NOMEM, "allocation");
    } else if (c->status == MG_OK) {
        mg_fail(c, MG_REFUSED, "tm.norm refused");
    }

done:
    ck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return out;
}

MgStatus mg_ck_infer_proof(MgCkState *ck, MgCheck *c, MgCtx *ctx, MgPf *proof,
                           bool reference_mode, MgTm **out_prop) {
    *out_prop = NULL;
    if (!ctx || !proof)
        return MG_MALFORMED;
    if (!ctx->safe || !proof->payload_protected)
        return mg_fail(c, MG_MALFORMED, "proof outside the protected fragment"), MG_MALFORMED;

    rc_kh_lock();
    ck_init_runtime_locked();
    rc_kh_call_begin_locked();
    g_ck_cur_check = c;
    g_ck_cur_item = NULL;

    MgStatus status = MG_OK;
    if (setjmp(rc_kh_jmp) != 0) {
        status = ck_fail_status(c);
        goto done;
    }
    rc_kh_jmp_arm_locked();

    ck_sync(ck, c->env);
    uint64_t te0 = rc_kh_now_ns();
    bool had_gpa = false;
    T *args[3];
    args[0] = ck->thy_val;
    args[1] = enc_ctx(ck, ctx);
    args[2] = enc_pf(ck, proof, &had_gpa);
    uint64_t te1 = rc_kh_now_ns();
    ck->stats.encode_ns += te1 - te0;

    if (had_gpa) {
        status = MG_REFUSED;
        mg_fail(c, MG_REFUSED, "automation placeholder is not a proof");
        goto done;
    }

    if (!ck_budget_begin(c)) {
        status = c->status;
        goto done;
    }

    uint64_t r0 = rc_kh_count_total();
    T *res = rc_call(reference_mode ? C_pf_check_ref : C_pf_check_lazy, args);
    uint64_t tm1 = rc_kh_now_ns();
    ck->stats.module_ns += tm1 - te1;
    ck->stats.rule_apps += rc_kh_count_total() - r0;
    ++ck->stats.calls;

    if (!res) {
        status = MG_REFUSED;
        if (c->status == MG_OK)
            mg_fail(c, MG_REFUSED, "proof refused by compiled kernel");
    } else {
        *out_prop = dec_tm(ck, &c->env.theory->store, res);
        ck->stats.decode_ns += rc_kh_now_ns() - tm1;
        if (!*out_prop) {
            status = MG_NOMEM;
            mg_fail(c, MG_NOMEM, "allocation");
        }
    }

done:
    ck_finish_call_locked(rc_kh_fail_msg() != NULL);
    rc_kh_unlock();
    return status;
}
