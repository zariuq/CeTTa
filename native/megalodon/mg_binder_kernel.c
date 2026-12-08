/*
 * mg_binder_kernel.c - In-process C adapter wiring the rulec --tcalc-binder
 * compiled 293-rule binder-native Megalodon kernel (native.tcalc verbatim +
 * tests/megalodon/megalodon_binder_kernel.tcalc) into MgTheory's opt-in
 * MG_KERNEL_TCALC_BINDER mode.
 *
 * Each MgTheory gets its own isolated append-only mgb_Ctx (protected by a
 * per-theory mutex); adding theorems extends the indexed store tables in place
 * with zero recompilation, and parameter realization atomically bumps
 * store_epoch so cached conversion / WHNF results stay sound.
 */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include "mg_binder_kernel.h"
#include "mg_hash.h"
#include "generated/mg_binder_gen.c"

#include <pthread.h>
#include <stdlib.h>
#include <string.h>

/* Host-injected constant tags (strictly disjoint from generated mgb_TAG_*). */
#define MGBK_TAG_OUT   ((uint16_t)1000u)
#define MGBK_TAG_CONST ((uint16_t)1001u)
#define MGBK_TAG_IDX   ((uint16_t)1002u)
#define MGBK_SCRATCH_ID UINT32_C(0x1FFFFF00)

enum { BK_TP = 1, BK_TM = 2, BK_HYP = 3 };

typedef struct {
    bool active;
    TbTerm name;
    TbTerm tp;
    TbTerm body;
} BkIdHook;

struct MgBkState {
    pthread_mutex_t mu;
    mgb_Ctx ctx;
    bool initialized;
    BkIdHook idh;

    uint64_t theory_identity;
    uint64_t synced_rev;
    uint64_t synced_decl_len;
    uint32_t synced_assoc_len;
    uint32_t synced_withdrawal_len;
    uint32_t synced_fill_len;
    uint32_t step;
    uint32_t scratch_seq;

    /* Speculative admission accepted by mg_bk_item_check_deps awaiting commit. */
    bool has_pending;
    uint32_t pending_name;
    MgItemKind pending_kind;
    uint64_t pending_base_rev;
};

static pthread_mutex_t g_bk_init_mu = PTHREAD_MUTEX_INITIALIZER;

static bool bk_host_identity(void *ud, TbTerm n, TbTerm tp, TbTerm body) {
    const BkIdHook *h = (const BkIdHook *)ud;
    return h && h->active && h->name == n && h->tp == tp && h->body == body;
}

/* ── term constructors ────────────────────────────────────────────────── */

static inline TbTerm bk_fv_i(TbStore *S, uint32_t i) {
    return tb_mk1(S, mgb_TAG_fv_1, tb_mk1(S, MGBK_TAG_IDX, tb_int_checked(i)));
}
static inline TbTerm bk_const(TbStore *S, uint32_t id) {
    return tb_mk1(S, MGBK_TAG_CONST, tb_int_checked(id));
}
static inline uint32_t bk_dec_const(const TbStore *S, TbTerm t) {
    if (!TB_IS_NODE(t) || S->nodes[t].tag != MGBK_TAG_CONST) return 0u;
    return TB_INT_VAL(S->nodes[t].k[0]);
}
static inline TbTerm bk_out(TbStore *S, uint32_t kind, uint32_t idx) {
    return tb_mk1(S, mgb_TAG_fv_1, tb_mk2(S, MGBK_TAG_OUT, TB_INT(kind), tb_int_checked(idx)));
}
static inline TbTerm bk_lv(TbStore *S, uint32_t d) {
    return tb_mk1(S, mgb_TAG_fv_1, tb_mk1(S, mgb_TAG_lv_1, tb_int_checked(d)));
}
static inline TbTerm bk_hv(TbStore *S, uint32_t d) {
    return tb_mk1(S, mgb_TAG_hv_1, tb_int_checked(d));
}
static inline TbTerm bk_named(TbStore *S, uint32_t id) {
    return tb_mk_ap1(S, mgb_TAG_AP_Named_1, TB_SYM_VAL(mgb_SYM_STR_Named_16), bk_const(S, id));
}

/* ── 3-sort de Bruijn <-> unified lam / level encoder & decoder ───────── */

typedef struct {
    uint8_t  kind[512];
    TbTerm   open_val[512]; /* TB_NONE => bound by lam (^d); else free context level */
    uint32_t len;
} BkBind;

static inline bool bkb_push_lam(BkBind *b, uint8_t k) {
    if (b->len >= 512u) return false;
    b->kind[b->len] = k;
    b->open_val[b->len] = TB_NONE;
    b->len++;
    return true;
}

static inline bool bkb_push_open(BkBind *b, uint8_t k, TbTerm val) {
    if (b->len >= 512u) return false;
    b->kind[b->len] = k;
    b->open_val[b->len] = val;
    b->len++;
    return true;
}

static inline void bkb_pop(BkBind *b) { b->len--; }

static TbTerm bkb_lookup(TbStore *S, const BkBind *b, uint8_t k, uint32_t idx) {
    uint32_t seen = 0u;
    uint32_t lam_depth = 0u;
    for (uint32_t i = 0u; i < b->len; i++) {
        uint32_t pos = b->len - 1u - i;
        if (b->kind[pos] == k) {
            if (seen == idx) {
                return b->open_val[pos] != TB_NONE ? b->open_val[pos] : TB_BVAR(lam_depth);
            }
            seen++;
        }
        if (b->open_val[pos] == TB_NONE) lam_depth++;
    }
    return bk_out(S, k, idx - seen);
}

static TbTerm bk_enc_tp(TbStore *S, BkBind *b, const MgTp *tp) {
    if (!tp) return TB_NONE;
    switch (tp->tag) {
    case MG_TP_VAR:  return bkb_lookup(S, b, BK_TP, tp->n);
    case MG_TP_PROP: return tb_mk_ap0(S, mgb_TAG_AP_Prop_0, TB_SYM_VAL(mgb_SYM_STR_Prop_22));
    case MG_TP_BASE: return tb_mk_ap1(S, mgb_TAG_AP_Base_1, TB_SYM_VAL(mgb_SYM_STR_Base_23), bk_fv_i(S, tp->n));
    case MG_TP_ARR: {
        TbTerm ea = bk_enc_tp(S, b, tp->a);
        TbTerm eb = bk_enc_tp(S, b, tp->b);
        return (ea && eb) ? tb_mk_ap2(S, mgb_TAG_AP_Arr_2, TB_SYM_VAL(mgb_SYM_STR_Arr_24), ea, eb) : TB_NONE;
    }
    case MG_TP_ALL: {
        if (!bkb_push_lam(b, BK_TP)) return TB_NONE;
        TbTerm body = bk_enc_tp(S, b, tp->a);
        bkb_pop(b);
        return body ? tb_mk_ap1(S, mgb_TAG_AP_Forall_1, TB_SYM_VAL(mgb_SYM_STR_Forall_25), tb_mk_lam(S, body)) : TB_NONE;
    }
    default: return TB_NONE;
    }
}

static TbTerm bk_enc_tm(TbStore *S, BkBind *b, const MgTm *m) {
    if (!m) return TB_NONE;
    switch (m->tag) {
    case MG_TM_DB:   return bkb_lookup(S, b, BK_TM, m->n);
    case MG_TM_NAME: return bk_named(S, m->n);
    case MG_TM_PRIM: return tb_mk_ap1(S, mgb_TAG_AP_Prim_1, TB_SYM_VAL(mgb_SYM_STR_Prim_17), bk_fv_i(S, m->n));
    case MG_TM_AP: {
        TbTerm ef = bk_enc_tm(S, b, m->f), ex = bk_enc_tm(S, b, m->x);
        return (ef && ex) ? tb_mk_ap2(S, mgb_TAG_AP_App_2, TB_SYM_VAL(mgb_SYM_STR_App_5), ef, ex) : TB_NONE;
    }
    case MG_TM_LAM: {
        TbTerm ea = bk_enc_tp(S, b, m->tp);
        if (!ea || !bkb_push_lam(b, BK_TM)) return TB_NONE;
        TbTerm body = bk_enc_tm(S, b, m->f);
        bkb_pop(b);
        return body ? tb_mk_ap2(S, mgb_TAG_AP_Lam_2, TB_SYM_VAL(mgb_SYM_STR_Lam_6), ea, tb_mk_lam(S, body)) : TB_NONE;
    }
    case MG_TM_IMP: {
        TbTerm ep = bk_enc_tm(S, b, m->f), eq = bk_enc_tm(S, b, m->x);
        return (ep && eq) ? tb_mk_ap2(S, mgb_TAG_AP_Imp_2, TB_SYM_VAL(mgb_SYM_STR_Imp_1), ep, eq) : TB_NONE;
    }
    case MG_TM_ALL: {
        TbTerm ea = bk_enc_tp(S, b, m->tp);
        if (!ea || !bkb_push_lam(b, BK_TM)) return TB_NONE;
        TbTerm body = bk_enc_tm(S, b, m->f);
        bkb_pop(b);
        return body ? tb_mk_ap2(S, mgb_TAG_AP_All_2, TB_SYM_VAL(mgb_SYM_STR_All_2), ea, tb_mk_lam(S, body)) : TB_NONE;
    }
    case MG_TM_TAP: {
        TbTerm ef = bk_enc_tm(S, b, m->f), ea = bk_enc_tp(S, b, m->tp);
        return (ef && ea) ? tb_mk_ap2(S, mgb_TAG_AP_TypeApp_2, TB_SYM_VAL(mgb_SYM_STR_TypeApp_8), ef, ea) : TB_NONE;
    }
    case MG_TM_TLAM: {
        if (!bkb_push_lam(b, BK_TP)) return TB_NONE;
        TbTerm body = bk_enc_tm(S, b, m->f);
        bkb_pop(b);
        return body ? tb_mk_ap1(S, mgb_TAG_AP_TypeLam_1, TB_SYM_VAL(mgb_SYM_STR_TypeLam_9), tb_mk_lam(S, body)) : TB_NONE;
    }
    case MG_TM_TALL: {
        if (!bkb_push_lam(b, BK_TP)) return TB_NONE;
        TbTerm body = bk_enc_tm(S, b, m->f);
        bkb_pop(b);
        return body ? tb_mk_ap1(S, mgb_TAG_AP_TypeAll_1, TB_SYM_VAL(mgb_SYM_STR_TypeAll_3), tb_mk_lam(S, body)) : TB_NONE;
    }
    default: return TB_NONE;
    }
}

static TbTerm bk_enc_pf(TbStore *S, BkBind *b, const MgPf *p, bool *had_gpa) {
    if (!p) return TB_NONE;
    switch (p->tag) {
    case MG_PF_GPA:
        if (had_gpa) *had_gpa = true;
        return TB_NONE;
    case MG_PF_HYP:
        return tb_mk2(S, mgb_TAG_pf_2, mgb_SYM_STR_Hyp_29, bkb_lookup(S, b, BK_HYP, p->n));
    case MG_PF_KNOWN:
        return tb_mk2(S, mgb_TAG_pf_2, mgb_SYM_STR_Known_30, bk_const(S, p->n));
    case MG_PF_TMAP: {
        TbTerm ep = bk_enc_pf(S, b, p->p, had_gpa), et = bk_enc_tm(S, b, p->t);
        return (ep && et) ? tb_mk3(S, mgb_TAG_pf_3, mgb_SYM_STR_TermApp_31, ep, et) : TB_NONE;
    }
    case MG_PF_PFAP: {
        TbTerm ep = bk_enc_pf(S, b, p->p, had_gpa), eq = bk_enc_pf(S, b, p->q, had_gpa);
        return (ep && eq) ? tb_mk3(S, mgb_TAG_pf_3, mgb_SYM_STR_ProofApp_32, ep, eq) : TB_NONE;
    }
    case MG_PF_PLAM: {
        TbTerm et = bk_enc_tm(S, b, p->t);
        if (!et || !bkb_push_lam(b, BK_HYP)) return TB_NONE;
        TbTerm body = bk_enc_pf(S, b, p->p, had_gpa);
        bkb_pop(b);
        return body ? tb_mk3(S, mgb_TAG_pf_3, mgb_SYM_STR_ProofLam_28, et, tb_mk_lam(S, body)) : TB_NONE;
    }
    case MG_PF_TLAM: {
        TbTerm ea = bk_enc_tp(S, b, p->tp);
        if (!ea || !bkb_push_lam(b, BK_TM)) return TB_NONE;
        TbTerm body = bk_enc_pf(S, b, p->p, had_gpa);
        bkb_pop(b);
        return body ? tb_mk3(S, mgb_TAG_pf_3, mgb_SYM_STR_TermLam_27, ea, tb_mk_lam(S, body)) : TB_NONE;
    }
    case MG_PF_TPAP: {
        TbTerm ep = bk_enc_pf(S, b, p->p, had_gpa), ea = bk_enc_tp(S, b, p->tp);
        return (ep && ea) ? tb_mk3(S, mgb_TAG_pf_3, mgb_SYM_STR_TypeApp_8, ep, ea) : TB_NONE;
    }
    case MG_PF_TPLAM: {
        if (!bkb_push_lam(b, BK_TP)) return TB_NONE;
        TbTerm body = bk_enc_pf(S, b, p->p, had_gpa);
        bkb_pop(b);
        return body ? tb_mk2(S, mgb_TAG_pf_2, mgb_SYM_STR_TypeLam_9, tb_mk_lam(S, body)) : TB_NONE;
    }
    default: return TB_NONE;
    }
}

/* Build scoped (env d l) + BkBind from (depth, terms, hyps). */
static TbTerm bk_build_env(TbStore *S, BkBind *b, uint32_t depth,
                           const MgTpList *terms, const MgTmList *hyps) {
    b->len = 0u;
    TbTerm l = mgb_SYM_nil_0;
    uint32_t d = 0u;
    /* Push type variables outermost-first (MG_TP_VAR(depth-1) .. MG_TP_VAR(0)). */
    for (uint32_t i = 0u; i < depth; i++) {
        TbTerm lv = bk_lv(S, d++);
        if (!bkb_push_open(b, BK_TP, lv)) return TB_NONE;
        l = tb_mk2(S, mgb_TAG_tbind_2, lv, l);
    }
    /* Collect term types outermost-first (MgTpList is innermost-first). */
    uint32_t nt = mg_tplist_len(terms);
    const MgTp *tps_s[64];
    const MgTp **tps = nt <= 64u ? tps_s : (const MgTp **)malloc(nt * sizeof(*tps));
    if (!tps) return TB_NONE;
    {
        const MgTpList *cur = terms;
        for (uint32_t i = 0u; i < nt; i++) {
            tps[nt - 1u - i] = cur->head;
            cur = cur->tail;
        }
    }
    for (uint32_t i = 0u; i < nt; i++) {
        TbTerm et = bk_enc_tp(S, b, tps[i]);
        TbTerm lv = bk_lv(S, d++);
        if (!et || !bkb_push_open(b, BK_TM, lv)) {
            if (tps != tps_s) free(tps);
            return TB_NONE;
        }
        l = tb_mk3(S, mgb_TAG_mbind_3, lv, et, l);
    }
    if (tps != tps_s) free(tps);

    /* Collect hypotheses outermost-first (MgTmList is innermost-first). */
    uint32_t nh = mg_tmlist_len(hyps);
    const MgTm *hps_s[64];
    const MgTm **hps = nh <= 64u ? hps_s : (const MgTm **)malloc(nh * sizeof(*hps));
    if (!hps) return TB_NONE;
    {
        const MgTmList *cur = hyps;
        for (uint32_t i = 0u; i < nh; i++) {
            hps[nh - 1u - i] = cur->head;
            cur = cur->tail;
        }
    }
    for (uint32_t i = 0u; i < nh; i++) {
        TbTerm ep = bk_enc_tm(S, b, hps[i]);
        TbTerm hv = bk_hv(S, d++);
        if (!ep || !bkb_push_open(b, BK_HYP, hv)) {
            if (hps != hps_s) free(hps);
            return TB_NONE;
        }
        l = tb_mk3(S, mgb_TAG_hbind_3, hv, ep, l);
    }
    if (hps != hps_s) free(hps);
    return tb_mk2(S, mgb_TAG_env_2, tb_int_checked(d), l);
}

static bool bkb_dec_bvar(const BkBind *b, uint32_t target_lam_d, uint8_t want_k, uint32_t *out_idx) {
    uint32_t seen = 0u, lam_d = 0u;
    for (uint32_t i = 0u; i < b->len; i++) {
        uint32_t pos = b->len - 1u - i;
        if (b->open_val[pos] == TB_NONE) {
            if (lam_d == target_lam_d) {
                if (b->kind[pos] != want_k) return false;
                *out_idx = seen;
                return true;
            }
            lam_d++;
        }
        if (b->kind[pos] == want_k) seen++;
    }
    return false;
}

static bool bkb_dec_open(const BkBind *b, TbTerm fv_node, uint8_t want_k, uint32_t *out_idx) {
    uint32_t seen = 0u;
    for (uint32_t i = 0u; i < b->len; i++) {
        uint32_t pos = b->len - 1u - i;
        if (b->kind[pos] == want_k) {
            if (b->open_val[pos] == fv_node) { *out_idx = seen; return true; }
            seen++;
        }
    }
    return false;
}

static MgTp *bk_dec_tp(const TbStore *S, MgStore *ms, BkBind *b, TbTerm t) {
    if (TB_IS_BVAR(t)) {
        uint32_t idx = 0u;
        return bkb_dec_bvar(b, TB_BVAR_VAL(t), BK_TP, &idx) ? mg_tp_var(ms, idx) : NULL;
    }
    if (!TB_IS_NODE(t)) return NULL;
    const TbNode *nd = &S->nodes[t];
    switch (nd->tag) {
    case mgb_TAG_fv_1: {
        uint32_t idx = 0u;
        if (bkb_dec_open(b, t, BK_TP, &idx)) return mg_tp_var(ms, idx);
        return NULL;
    }
    case mgb_TAG_AP_Prop_0:
        return mg_tp_prop(ms);
    case mgb_TAG_AP_Base_1: {
        TbTerm fv = nd->k[0];
        if (!TB_IS_NODE(fv) || S->nodes[fv].tag != mgb_TAG_fv_1) return NULL;
        TbTerm ix = S->nodes[fv].k[0];
        if (!TB_IS_NODE(ix) || S->nodes[ix].tag != MGBK_TAG_IDX) return NULL;
        return mg_tp_base(ms, TB_INT_VAL(S->nodes[ix].k[0]));
    }
    case mgb_TAG_AP_Arr_2: {
        MgTp *a = bk_dec_tp(S, ms, b, nd->k[0]);
        MgTp *r = a ? bk_dec_tp(S, ms, b, nd->k[1]) : NULL;
        return r ? mg_tp_arr(ms, a, r) : NULL;
    }
    case mgb_TAG_AP_Forall_1: {
        TbTerm lm = nd->k[0];
        if (!TB_IS_NODE(lm) || S->nodes[lm].tag != TB_TAG_LAM) return NULL;
        if (!bkb_push_lam(b, BK_TP)) return NULL;
        MgTp *body = bk_dec_tp(S, ms, b, S->nodes[lm].k[0]);
        bkb_pop(b);
        return body ? mg_tp_all(ms, body) : NULL;
    }
    default:
        return NULL;
    }
}

static MgTm *bk_dec_tm(const TbStore *S, MgStore *ms, BkBind *b, TbTerm t) {
    if (TB_IS_BVAR(t)) {
        uint32_t idx = 0u;
        return bkb_dec_bvar(b, TB_BVAR_VAL(t), BK_TM, &idx) ? mg_tm_db(ms, idx) : NULL;
    }
    if (!TB_IS_NODE(t)) return NULL;
    const TbNode *nd = &S->nodes[t];
    switch (nd->tag) {
    case mgb_TAG_fv_1: {
        uint32_t idx = 0u;
        if (bkb_dec_open(b, t, BK_TM, &idx)) return mg_tm_db(ms, idx);
        return NULL;
    }
    case mgb_TAG_AP_Named_1: {
        uint32_t id = bk_dec_const(S, nd->k[0]);
        return id ? mg_tm_name(ms, id) : NULL;
    }
    case mgb_TAG_AP_Prim_1: {
        TbTerm fv = nd->k[0];
        if (!TB_IS_NODE(fv) || S->nodes[fv].tag != mgb_TAG_fv_1) return NULL;
        TbTerm ix = S->nodes[fv].k[0];
        if (!TB_IS_NODE(ix) || S->nodes[ix].tag != MGBK_TAG_IDX) return NULL;
        return mg_tm_prim(ms, TB_INT_VAL(S->nodes[ix].k[0]));
    }
    case mgb_TAG_AP_App_2: {
        MgTm *f = bk_dec_tm(S, ms, b, nd->k[0]);
        MgTm *x = f ? bk_dec_tm(S, ms, b, nd->k[1]) : NULL;
        return x ? mg_tm_ap(ms, f, x) : NULL;
    }
    case mgb_TAG_AP_Imp_2: {
        MgTm *p = bk_dec_tm(S, ms, b, nd->k[0]);
        MgTm *q = p ? bk_dec_tm(S, ms, b, nd->k[1]) : NULL;
        return q ? mg_tm_imp(ms, p, q) : NULL;
    }
    case mgb_TAG_AP_Lam_2:
    case mgb_TAG_AP_All_2: {
        MgTp *tp = bk_dec_tp(S, ms, b, nd->k[0]);
        TbTerm lm = nd->k[1];
        if (!tp || !TB_IS_NODE(lm) || S->nodes[lm].tag != TB_TAG_LAM) return NULL;
        if (!bkb_push_lam(b, BK_TM)) return NULL;
        MgTm *body = bk_dec_tm(S, ms, b, S->nodes[lm].k[0]);
        bkb_pop(b);
        if (!body) return NULL;
        return nd->tag == mgb_TAG_AP_Lam_2 ? mg_tm_lam(ms, tp, body) : mg_tm_all(ms, tp, body);
    }
    case mgb_TAG_AP_TypeApp_2: {
        MgTm *f = bk_dec_tm(S, ms, b, nd->k[0]);
        MgTp *tp = f ? bk_dec_tp(S, ms, b, nd->k[1]) : NULL;
        return tp ? mg_tm_tap(ms, f, tp) : NULL;
    }
    case mgb_TAG_AP_TypeLam_1:
    case mgb_TAG_AP_TypeAll_1: {
        TbTerm lm = nd->k[0];
        if (!TB_IS_NODE(lm) || S->nodes[lm].tag != TB_TAG_LAM) return NULL;
        if (!bkb_push_lam(b, BK_TP)) return NULL;
        MgTm *body = bk_dec_tm(S, ms, b, S->nodes[lm].k[0]);
        bkb_pop(b);
        if (!body) return NULL;
        return nd->tag == mgb_TAG_AP_TypeLam_1 ? mg_tm_tlam(ms, body) : mg_tm_tall(ms, body);
    }
    default:
        return NULL;
    }
}

/* ── dependency list export ───────────────────────────────────────────── */

static int bk_cmp_u32(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

static bool bk_copy_rel_list(const TbStore *S, const TbRelMap *rm, TbTerm key,
                             uint32_t **out_arr, uint32_t *out_cnt) {
    const TbList *l = tb_relmap_get(rm, key);
    uint32_t n = l ? l->len : 0u;
    *out_arr = NULL;
    *out_cnt = 0u;
    if (n == 0u) return true;
    uint32_t *arr = (uint32_t *)mg_sys_alloc(n * sizeof(uint32_t));
    if (!arr) return false;
    uint32_t m = 0u;
    for (uint32_t i = 0u; i < n; i++) {
        uint32_t id = bk_dec_const(S, l->items[i]);
        if (id != 0u) arr[m++] = id;
    }
    if (m > 1u) {
        qsort(arr, m, sizeof(uint32_t), bk_cmp_u32);
        uint32_t u = 1u;
        for (uint32_t i = 1u; i < m; i++)
            if (arr[i] != arr[u - 1u]) arr[u++] = arr[i];
        m = u;
    }
    if (m == 0u) { mg_sys_free(arr); return true; }
    *out_arr = arr;
    *out_cnt = m;
    return true;
}

static bool bk_fill_deps(const mgb_Ctx *ctx, TbTerm key, MgKnownDeps *out_deps) {
    if (!out_deps) return true;
    memset(out_deps, 0, sizeof *out_deps);
    if (!bk_copy_rel_list(&ctx->S, &ctx->rel_known_dep_ax, key, &out_deps->axioms, &out_deps->axiom_count))
        return false;
    if (!bk_copy_rel_list(&ctx->S, &ctx->rel_known_dep_hole, key, &out_deps->holes, &out_deps->hole_count)) {
        mg_known_deps_free(out_deps);
        return false;
    }
    return true;
}

/* ── incremental append-only theory sync ──────────────────────────────── */

static bool bk_is_reserved(const MgTheory *t, uint32_t id) {
    const MgName *nm = mg_name_get(&t->store, id);
    if (!nm) return false;
    for (uint32_t i = 0u; i < t->reserved_len; i++)
        if (strcmp(nm->text, t->reserved[i]) == 0) return true;
    return false;
}

static bool bk_decl_matches_pending(const MgBkState *bk, const MgDecl *d) {
    if (!bk->has_pending || d->name != bk->pending_name) return false;
    switch (bk->pending_kind) {
    case MG_ITEM_PARAMETER:  return d->kind == MG_DECL_PARAMETER;
    case MG_ITEM_DEFINITION: return d->kind == MG_DECL_DEFINITION;
    case MG_ITEM_KNOWN:      return d->kind == MG_DECL_AXIOM;
    case MG_ITEM_HOLE:       return d->kind == MG_DECL_HOLE;
    case MG_ITEM_THEOREM:    return d->kind == MG_DECL_THEOREM;
    default: return false;
    }
}

static void bk_install_dep_lists(mgb_Ctx *ctx, TbTerm cid,
                                 const uint32_t *axs, uint32_t nax,
                                 const uint32_t *hls, uint32_t nhl) {
    TbStore *S = &ctx->S;
    for (uint32_t i = 0u; i < nax; i++)
        tb_relmap_add(&ctx->rel_known_dep_ax, cid, bk_const(S, axs[i]));
    for (uint32_t i = 0u; i < nhl; i++) {
        TbTerm hcid = bk_const(S, hls[i]);
        if (tb_map_get(&ctx->map_known_auth, hcid) == mgb_SYM_thm_37) {
            tb_relmap_union(&ctx->rel_known_dep_ax, cid, hcid);
            tb_relmap_union(&ctx->rel_known_dep_hole, cid, hcid);
        } else {
            tb_relmap_add(&ctx->rel_known_dep_hole, cid, hcid);
        }
    }
}

/* Install an already-admitted MgDecl directly into the append-only store tables. */
static void bk_install_decl(MgBkState *bk, const MgTheory *t, const MgDecl *d, uint64_t rev) {
    mgb_Ctx *ctx = &bk->ctx;
    TbStore *S = &ctx->S;
    BkBind b = {0};
    TbTerm cid = bk_const(S, d->name);
    TbTerm rank = tb_int_checked(bk->step++);
    ctx->state_slot_0 = tb_int_checked(bk->step);

    switch (d->kind) {
    case MG_DECL_PARAMETER: {
        TbTerm et = bk_enc_tp(S, &b, d->type);
        tb_map_put(&ctx->map_term_type, cid, et);
        tb_map_put(&ctx->map_entry, bk_named(S, d->name), mgb_SYM_none_15);
        tb_set_add(&ctx->state_set_1, cid);
        break;
    }
    case MG_DECL_DEFINITION: {
        TbTerm et = bk_enc_tp(S, &b, d->type);
        TbTerm eb = bk_enc_tm(S, &b, d->def);
        TbTerm nm = bk_named(S, d->name);
        if (tb_map_get(&ctx->map_entry, nm) == mgb_SYM_none_15) {
            tb_map_del(&ctx->map_entry, nm);
            if (++S->store_epoch == 0u) S->store_epoch = 1u;
        }
        tb_map_put(&ctx->map_term_type, cid, et);
        tb_map_put(&ctx->map_entry, nm, tb_mk2(S, mgb_TAG_body_2, rank, eb));
        tb_set_add(&ctx->state_set_1, cid);
        break;
    }
    case MG_DECL_AXIOM: {
        TbTerm ep = bk_enc_tm(S, &b, d->prop);
        tb_map_put(&ctx->map_known_prop, cid, ep);
        tb_map_put(&ctx->map_known_auth, cid, mgb_SYM_axiom_35);
        tb_relmap_add(&ctx->rel_known_dep_ax, cid, cid);
        tb_set_add(&ctx->state_set_2, cid);
        break;
    }
    case MG_DECL_HOLE: {
        TbTerm ep = bk_enc_tm(S, &b, d->prop);
        tb_map_put(&ctx->map_known_prop, cid, ep);
        if (d->filled_rev <= rev) {
            tb_map_put(&ctx->map_known_auth, cid, mgb_SYM_thm_37);
            bk_install_dep_lists(ctx, cid, d->fill_axioms, d->fill_axiom_count,
                                 d->fill_holes, d->fill_hole_count);
        } else {
            tb_map_put(&ctx->map_known_auth, cid, mgb_SYM_hole_36);
            tb_relmap_add(&ctx->rel_known_dep_hole, cid, cid);
        }
        tb_set_add(&ctx->state_set_2, cid);
        break;
    }
    case MG_DECL_THEOREM: {
        TbTerm ep = bk_enc_tm(S, &b, d->prop);
        tb_map_put(&ctx->map_known_prop, cid, ep);
        tb_map_put(&ctx->map_known_auth, cid, mgb_SYM_thm_37);
        if (d->filled_rev <= rev) {
            bk_install_dep_lists(ctx, cid, d->fill_axioms, d->fill_axiom_count,
                                 d->fill_holes, d->fill_hole_count);
        } else {
            bk_install_dep_lists(ctx, cid, d->known_axioms, d->known_axiom_count,
                                 d->known_holes, d->known_hole_count);
        }
        tb_set_add(&ctx->state_set_2, cid);
        break;
    }
    default:
        break;
    }
    (void)t;
}

static void bk_reset(MgBkState *bk) {
    if (bk->initialized) mgb_free(&bk->ctx);
    mgb_init(&bk->ctx, 1024u);
    bk->ctx.host_ud = &bk->idh;
    bk->ctx.rel_identity = bk_host_identity;
    bk->initialized = true;
    bk->synced_rev = 0u;
    bk->synced_decl_len = 0u;
    bk->synced_assoc_len = 0u;
    bk->synced_withdrawal_len = 0u;
    bk->synced_fill_len = 0u;
    bk->step = 0u;
    bk->scratch_seq = 0u;
    bk->has_pending = false;
}

static uint32_t bk_count_active_withdrawals(const MgTheory *t, uint64_t rev) {
    uint32_t n = 0u;
    for (uint32_t i = 0u; i < t->withdrawal_len; i++) {
        if (t->withdrawals[i] <= rev) n++;
    }
    return n;
}

static uint32_t bk_count_active_fills(const MgTheory *t, uint64_t rev) {
    uint32_t n = 0u;
    for (uint32_t i = 0u; i < t->fill_len; i++) {
        if (t->fills[i].rev <= rev) n++;
    }
    return n;
}

static void bk_vec_push(TbList *l, TbTerm item) {
    if (l->len == l->cap) {
        uint32_t ncap = l->cap ? l->cap * 2u : 16u;
        TbTerm *ni = (TbTerm *)realloc(l->items, (size_t)ncap * sizeof(TbTerm));
        if (!ni) tb_oom();
        l->items = ni;
        l->cap = ncap;
    }
    l->items[l->len++] = item;
}

/* Transitive fixed-point closure over forward-order filled holes so
 * rel_known_dep_hole holds strictly open holes (auth != thm) and
 * rel_known_dep_ax includes axioms from every reachable filled hole. */
static void bk_close_filled_hole_deps(mgb_Ctx *ctx, const MgTheory *t, uint64_t rev) {
    TbStore *S = &ctx->S;
    for (uint64_t i = 0u; i < t->decl_len; i++) {
        const MgDecl *d = t->decls[i];
        if (d->added_rev > rev) break;
        if (d->removed_rev <= rev) continue;
        if (d->kind != MG_DECL_THEOREM &&
            !(d->kind == MG_DECL_HOLE && d->filled_rev <= rev))
            continue;
        TbTerm cid = bk_const(S, d->name);
        const TbList *cur = tb_relmap_get(&ctx->rel_known_dep_hole, cid);
        if (!cur || cur->len == 0u) continue;
        bool needs = false;
        for (uint32_t j = 0u; j < cur->len; j++) {
            if (tb_map_get(&ctx->map_known_auth, cur->items[j]) == mgb_SYM_thm_37) {
                needs = true;
                break;
            }
        }
        if (!needs) continue;

        TbSet visited = {0};
        TbSet open_seen = {0};
        TbSet ax_seen = {0};
        TbList queue = {0};
        TbList open_holes = {0};
        TbList extra_ax = {0};
        tb_set_add(&visited, cid);
        for (uint32_t j = 0u; j < cur->len; j++)
            bk_vec_push(&queue, cur->items[j]);

        for (uint32_t q = 0u; q < queue.len; q++) {
            TbTerm hcid = queue.items[q];
            if (tb_set_has(&visited, hcid)) continue;
            tb_set_add(&visited, hcid);
            if (tb_map_get(&ctx->map_known_auth, hcid) == mgb_SYM_thm_37) {
                const TbList *hax = tb_relmap_get(&ctx->rel_known_dep_ax, hcid);
                for (uint32_t k = 0u; hax && k < hax->len; k++) {
                    if (!tb_set_has(&ax_seen, hax->items[k])) {
                        tb_set_add(&ax_seen, hax->items[k]);
                        bk_vec_push(&extra_ax, hax->items[k]);
                    }
                }
                const TbList *hhl = tb_relmap_get(&ctx->rel_known_dep_hole, hcid);
                for (uint32_t k = 0u; hhl && k < hhl->len; k++) {
                    if (!tb_set_has(&visited, hhl->items[k]))
                        bk_vec_push(&queue, hhl->items[k]);
                }
            } else if (!tb_set_has(&open_seen, hcid)) {
                tb_set_add(&open_seen, hcid);
                bk_vec_push(&open_holes, hcid);
            }
        }

        TbList *dst_hl = tb_relmap_slot(&ctx->rel_known_dep_hole, cid);
        dst_hl->len = 0u;
        for (uint32_t j = 0u; j < open_holes.len; j++)
            bk_vec_push(dst_hl, open_holes.items[j]);
        for (uint32_t j = 0u; j < extra_ax.len; j++)
            tb_relmap_add(&ctx->rel_known_dep_ax, cid, extra_ax.items[j]);

        tb_set_free(&visited);
        tb_set_free(&open_seen);
        tb_set_free(&ax_seen);
        tb_list_free(&queue);
        tb_list_free(&open_holes);
        tb_list_free(&extra_ax);
    }
}

static void bk_sync(MgBkState *bk, MgEnv env) {
    const MgTheory *t = env.theory;
    uint64_t rev = env.rev;
    uint32_t active_w = bk_count_active_withdrawals(t, rev);
    uint32_t active_f = bk_count_active_fills(t, rev);

    bool full_reset = !bk->initialized ||
                      bk->theory_identity != t->identity ||
                      rev < bk->synced_rev ||
                      active_w != bk->synced_withdrawal_len ||
                      active_f != bk->synced_fill_len;

    if (!full_reset && bk->has_pending) {
        /* If the caller committed the exact pending item checked by mg_bk_item_check_deps,
         * absorb it in O(1) without re-checking; otherwise rebuild cleanly. */
        if (bk->synced_decl_len < t->decl_len &&
            t->decls[bk->synced_decl_len]->added_rev <= rev &&
            t->decls[bk->synced_decl_len]->removed_rev > rev &&
            bk_decl_matches_pending(bk, t->decls[bk->synced_decl_len])) {
            bk->synced_decl_len++;
            bk->has_pending = false;
        } else {
            full_reset = true;
        }
    }

    if (full_reset) {
        bk_reset(bk);
        bk->theory_identity = t->identity;
        BkBind b = {0};
        for (uint32_t i = 0u; i < t->prim_len; i++) {
            if (!t->prims[i]) continue;
            tb_map_put(&bk->ctx.map_prim_type, bk_fv_i(&bk->ctx.S, i),
                       bk_enc_tp(&bk->ctx.S, &b, t->prims[i]));
        }
        for (uint32_t id = 1u; id < t->store.name_len; id++) {
            if (bk_is_reserved(t, id)) {
                TbTerm cid = bk_const(&bk->ctx.S, id);
                tb_set_add(&bk->ctx.state_set_1, cid);
                tb_set_add(&bk->ctx.state_set_2, cid);
            }
        }
        bk->synced_withdrawal_len = active_w;
        bk->synced_fill_len = active_f;
    }

    /* Append new authority associations. */
    BkBind b = {0};
    for (uint32_t i = bk->synced_assoc_len; i < t->assoc_len; i++) {
        const MgAssociation *a = &t->assoc[i];
        TbTerm cid = bk_const(&bk->ctx.S, a->name);
        if (a->ns == MG_NS_TERM)
            tb_map_put(&bk->ctx.map_sel_param, cid, bk_enc_tp(&bk->ctx.S, &b, a->type));
        else
            tb_map_put(&bk->ctx.map_sel_known, cid, bk_enc_tm(&bk->ctx.S, &b, a->prop));
    }
    bk->synced_assoc_len = t->assoc_len;

    /* Append newly visible declarations up to snapshot `rev`. */
    bool saw_filled_hole = false;
    while (bk->synced_decl_len < t->decl_len) {
        const MgDecl *d = t->decls[bk->synced_decl_len];
        if (d->added_rev > rev) break;
        if (d->removed_rev > rev) {
            if (d->kind == MG_DECL_HOLE && d->filled_rev <= rev)
                saw_filled_hole = true;
            bk_install_decl(bk, t, d, rev);
        }
        bk->synced_decl_len++;
    }
    if (saw_filled_hole)
        bk_close_filled_hole_deps(&bk->ctx, t, rev);
    bk->synced_rev = rev;
}

static void bk_ensure_reserved_name(MgBkState *bk, const MgTheory *t, uint32_t id) {
    if (bk_is_reserved(t, id)) {
        TbTerm cid = bk_const(&bk->ctx.S, id);
        tb_set_add(&bk->ctx.state_set_1, cid);
        tb_set_add(&bk->ctx.state_set_2, cid);
    }
}

static void bk_budget_begin(MgBkState *bk, MgCheck *c) {
    bk->ctx.S.exhausted = false;
    bk->ctx.S.work_used = 0u;
    if (c && c->budget && c->budget->work_limit) {
        uint64_t rem = c->budget->work_used < c->budget->work_limit
                           ? c->budget->work_limit - c->budget->work_used
                           : 1u;
        bk->ctx.S.work_limit = rem > (UINT64_MAX / 64u) ? UINT64_MAX : rem * 64u;
    } else {
        bk->ctx.S.work_limit = 0u;
    }
}

static void bk_budget_end(MgBkState *bk, MgCheck *c) {
    if (c && c->budget && bk->ctx.S.work_used) {
        uint64_t charge = (bk->ctx.S.work_used + 63u) / 64u;
        if (charge == 0u) charge = 1u;
        c->budget->work_used += charge;
        if (bk->ctx.S.exhausted || (c->budget->work_limit && c->budget->work_used >= c->budget->work_limit)) {
            c->budget->stop = MG_EXHAUSTED;
            mg_fail(c, MG_EXHAUSTED, "budget");
        }
    }
    bk->ctx.S.work_limit = 0u;
}

static bool bk_name_withdrawn(MgEnv env, uint32_t name, uint8_t ns) {
    const MgTheory *t = env.theory;
    for (uint64_t i = 0u; i < t->decl_len; i++) {
        const MgDecl *d = t->decls[i];
        if (d->added_rev > env.rev) break;
        if (d->ns == ns && d->name == name && d->removed_rev <= env.rev) return true;
    }
    return false;
}

/* ── public API ───────────────────────────────────────────────────────── */

MgBkState *mg_bk_new(void) {
    MgBkState *bk = (MgBkState *)mg_sys_alloc(sizeof *bk);
    if (!bk) return NULL;
    memset(bk, 0, sizeof *bk);
    pthread_mutex_init(&bk->mu, NULL);
    return bk;
}

void mg_bk_free(MgBkState *bk) {
    if (!bk) return;
    if (bk->initialized) mgb_free(&bk->ctx);
    pthread_mutex_destroy(&bk->mu);
    mg_sys_free(bk);
}

MgBkState *mg_bk_for_theory(MgTheory *t) {
    if (!t) return NULL;
    pthread_mutex_lock(&g_bk_init_mu);
    if (!t->bk) t->bk = mg_bk_new();
    MgBkState *bk = t->bk;
    pthread_mutex_unlock(&g_bk_init_mu);
    return bk;
}

MgStatus mg_bk_item_check_deps(MgBkState *bk, MgCheck *c, const MgItem *item,
                               MgKnownDeps *out_deps) {
    if (out_deps) memset(out_deps, 0, sizeof *out_deps);
    if (!bk || !c || !item || !c->env.theory) return MG_MALFORMED;
    if (c->budget && !mg_budget_poll(c->budget))
        return mg_fail(c, c->budget->stop, "budget"), c->budget->stop;

    /* Precompute realization identity before locking bk->mu. */
    bool is_realize = false, id_ok = false;
    if (item->kind == MG_ITEM_DEFINITION && item->name && item->type && item->body &&
        !mg_theory_name_fresh(c->env.theory, item->name, MG_NS_TERM)) {
        const MgName *n = mg_name_get(&c->env.theory->store, item->name);
        const MgDecl *p = n ? n->decl[MG_NS_TERM] : NULL;
        if (p && p->kind == MG_DECL_PARAMETER && !n->realization &&
            mg_env_decl_visible(c->env, p) && p->type == item->type) {
            is_realize = true;
            id_ok = mg_hash_names_definition(c, item->name, item->type, item->body);
            if (c->status != MG_OK) return c->status;
        }
    }

    pthread_mutex_lock(&bk->mu);
    bk_sync(bk, c->env);
    bk_budget_begin(bk, c);

    TbStore *S = &bk->ctx.S;
    BkBind b = {0};
    TbTerm sk = tb_int_checked(bk->step);
    TbTerm sn = tb_int_checked(bk->step + 1u);
    bool ok = false;
    bool had_gpa = false;
    MgStatus st = MG_OK;

    switch (item->kind) {
    case MG_ITEM_PARAMETER:
        if (!item->name || !item->type || bk_name_withdrawn(c->env, item->name, MG_NS_TERM)) {
            st = MG_REFUSED; break;
        }
        bk_ensure_reserved_name(bk, c->env.theory, item->name);
        ok = mgb_act_adm_param(&bk->ctx, sk, sn, bk_const(S, item->name), bk_enc_tp(S, &b, item->type));
        if (ok) { bk->step++; bk->has_pending = true; bk->pending_name = item->name; bk->pending_kind = item->kind; bk->pending_base_rev = c->env.rev; }
        break;

    case MG_ITEM_DEFINITION: {
        if (!item->name || !item->type || !item->body ||
            !mg_tm_protected(item->body) || bk_name_withdrawn(c->env, item->name, MG_NS_TERM)) {
            st = MG_REFUSED; break;
        }
        bk_ensure_reserved_name(bk, c->env.theory, item->name);
        TbTerm cid = bk_const(S, item->name);
        TbTerm et = bk_enc_tp(S, &b, item->type);
        TbTerm eb = bk_enc_tm(S, &b, item->body);
        if (is_realize) {
            bk->idh = (BkIdHook){id_ok, cid, et, eb};
            ok = mgb_act_adm_realize(&bk->ctx, sk, sn, cid, et, eb);
            bk->idh.active = false;
        } else {
            ok = mgb_act_adm_def(&bk->ctx, sk, sn, cid, et, eb);
        }
        if (ok) { bk->step++; bk->has_pending = true; bk->pending_name = item->name; bk->pending_kind = item->kind; bk->pending_base_rev = c->env.rev; }
        break;
    }

    case MG_ITEM_KNOWN:
        if (!item->name || !item->prop || !mg_tm_protected(item->prop) ||
            bk_name_withdrawn(c->env, item->name, MG_NS_KNOWN)) {
            st = MG_REFUSED; break;
        }
        bk_ensure_reserved_name(bk, c->env.theory, item->name);
        ok = mgb_act_adm_axiom(&bk->ctx, sk, sn, bk_const(S, item->name), bk_enc_tm(S, &b, item->prop));
        if (ok) { bk->step++; bk->has_pending = true; bk->pending_name = item->name; bk->pending_kind = item->kind; bk->pending_base_rev = c->env.rev; }
        break;

    case MG_ITEM_HOLE:
        if (!item->name || !item->prop || !mg_tm_protected(item->prop) ||
            bk_name_withdrawn(c->env, item->name, MG_NS_KNOWN)) {
            st = MG_REFUSED; break;
        }
        bk_ensure_reserved_name(bk, c->env.theory, item->name);
        ok = mgb_act_adm_hole(&bk->ctx, sk, sn, bk_const(S, item->name), bk_enc_tm(S, &b, item->prop));
        if (ok) { bk->step++; bk->has_pending = true; bk->pending_name = item->name; bk->pending_kind = item->kind; bk->pending_base_rev = c->env.rev; }
        break;

    case MG_ITEM_THEOREM: {
        if (!item->name || !item->prop || !item->proof ||
            !mg_tm_protected(item->prop) || !item->proof->payload_protected ||
            bk_name_withdrawn(c->env, item->name, MG_NS_KNOWN)) {
            st = MG_MALFORMED; break;
        }
        bk_ensure_reserved_name(bk, c->env.theory, item->name);
        TbTerm cid = bk_const(S, item->name);
        TbTerm ep = bk_enc_tm(S, &b, item->prop);
        TbTerm epf = bk_enc_pf(S, &b, item->proof, &had_gpa);
        if (had_gpa || !ep || !epf) { st = MG_MALFORMED; break; }
        ok = mgb_act_adm_thm(&bk->ctx, sk, sn, cid, ep, epf);
        if (ok) {
            bk->step++;
            bk->has_pending = true;
            bk->pending_name = item->name;
            bk->pending_kind = item->kind;
            bk->pending_base_rev = c->env.rev;
            if (!bk_fill_deps(&bk->ctx, cid, out_deps)) st = MG_NOMEM;
        }
        break;
    }

    case MG_ITEM_FILL_HOLE: {
        if (!item->name || !item->proof || !item->proof->payload_protected) {
            st = MG_MALFORMED; break;
        }
        const MgName *n = mg_name_get(&c->env.theory->store, item->name);
        const MgDecl *h = n ? n->decl[MG_NS_KNOWN] : NULL;
        if (!h || h->kind != MG_DECL_HOLE || h->added_rev > c->env.rev ||
            h->removed_rev <= c->env.rev || h->filled_rev <= c->env.rev) {
            st = MG_REFUSED; break;
        }
        TbTerm ep = bk_enc_tm(S, &b, h->prop);
        TbTerm epf = bk_enc_pf(S, &b, item->proof, &had_gpa);
        if (had_gpa || !ep || !epf) { st = MG_MALFORMED; break; }
        TbTerm env0 = tb_mk2(S, mgb_TAG_env_2, TB_INT(0u), mgb_SYM_nil_0);
        ok = tb_is_closed(S, ep) && tb_is_closed(S, epf) && mgb_fn_ask_pfc(&bk->ctx, env0, ep, epf);
        if (ok) {
            TbTerm tmpk = bk_const(S, MGBK_SCRATCH_ID + (bk->scratch_seq++ & 0xFFu));
            TbList *la = tb_relmap_slot(&bk->ctx.rel_known_dep_ax, tmpk);
            TbList *lh = tb_relmap_slot(&bk->ctx.rel_known_dep_hole, tmpk);
            la->len = 0u; lh->len = 0u;
            mgb_col_pf_collect(&bk->ctx, tmpk, epf);
            TbTerm hcid = bk_const(S, item->name);
            const TbList *hl = tb_relmap_get(&bk->ctx.rel_known_dep_hole, tmpk);
            for (uint32_t i = 0u; hl && i < hl->len; i++) {
                if (hl->items[i] == hcid) { ok = false; break; } /* refuse cyclic hole fill */
            }
            if (ok && !bk_fill_deps(&bk->ctx, tmpk, out_deps)) st = MG_NOMEM;
        }
        break;
    }

    case MG_ITEM_CONJECTURE: {
        if (!item->prop || !mg_tm_protected(item->prop)) { st = MG_MALFORMED; break; }
        TbTerm ep = bk_enc_tm(S, &b, item->prop);
        TbTerm env0 = tb_mk2(S, mgb_TAG_env_2, TB_INT(0u), mgb_SYM_nil_0);
        ok = ep && tb_is_closed(S, ep) && mgb_fn_ask_isprop(&bk->ctx, env0, ep);
        break;
    }

    default:
        st = MG_MALFORMED;
        break;
    }

    bk_budget_end(bk, c);
    bool exh = bk->ctx.S.exhausted;
    pthread_mutex_unlock(&bk->mu);

    if (exh) {
        mg_known_deps_free(out_deps);
        return MG_EXHAUSTED;
    }
    if (st != MG_OK) {
        mg_known_deps_free(out_deps);
        return mg_fail(c, st, "tcalc-binder kernel refused item"), st;
    }
    if (!ok) {
        mg_known_deps_free(out_deps);
        return mg_fail(c, MG_REFUSED, "tcalc-binder kernel refused item"), MG_REFUSED;
    }
    return MG_OK;
}

MgStatus mg_bk_check_theorem_proof_deps(MgBkState *bk, MgCheck *c,
                                        MgTm *claim, MgPf *proof,
                                        MgKnownDeps *out_deps) {
    if (out_deps) memset(out_deps, 0, sizeof *out_deps);
    if (!bk || !c || !claim || !proof || !c->env.theory) return MG_MALFORMED;
    if (!mg_tm_protected(claim) || !proof->payload_protected)
        return mg_fail(c, MG_MALFORMED, "outside protected fragment"), MG_MALFORMED;

    pthread_mutex_lock(&bk->mu);
    bk_sync(bk, c->env);
    bk_budget_begin(bk, c);

    TbStore *S = &bk->ctx.S;
    BkBind b = {0};
    bool had_gpa = false;
    TbTerm ep = bk_enc_tm(S, &b, claim);
    TbTerm epf = bk_enc_pf(S, &b, proof, &had_gpa);
    TbTerm env0 = tb_mk2(S, mgb_TAG_env_2, TB_INT(0u), mgb_SYM_nil_0);
    bool ok = !had_gpa && ep && epf && tb_is_closed(S, ep) && tb_is_closed(S, epf) &&
              mgb_fn_ask_isprop(&bk->ctx, env0, ep) &&
              mgb_fn_ask_pfc(&bk->ctx, env0, ep, epf);
    bool deps_ok = true;
    if (ok && out_deps) {
        TbTerm tmpk = bk_const(S, MGBK_SCRATCH_ID + (bk->scratch_seq++ & 0xFFu));
        tb_relmap_slot(&bk->ctx.rel_known_dep_ax, tmpk)->len = 0u;
        tb_relmap_slot(&bk->ctx.rel_known_dep_hole, tmpk)->len = 0u;
        mgb_col_pf_collect(&bk->ctx, tmpk, epf);
        deps_ok = bk_fill_deps(&bk->ctx, tmpk, out_deps);
    }
    bk_budget_end(bk, c);
    bool exh = bk->ctx.S.exhausted;
    pthread_mutex_unlock(&bk->mu);

    if (exh) { mg_known_deps_free(out_deps); return MG_EXHAUSTED; }
    if (had_gpa) return mg_fail(c, MG_MALFORMED, "gpa unsupported"), MG_MALFORMED;
    if (!ok) return mg_fail(c, MG_REFUSED, "tcalc-binder kernel refused proof"), MG_REFUSED;
    if (!deps_ok) return mg_fail(c, MG_NOMEM, "deps"), MG_NOMEM;
    return MG_OK;
}

MgStatus mg_bk_known_meta(MgBkState *bk, MgCheck *c, uint32_t name,
                          MgKnownAuth *out_auth, MgKnownDeps *out_deps) {
    if (out_deps) memset(out_deps, 0, sizeof *out_deps);
    if (!bk || !c || !c->env.theory || !name) {
        if (c) mg_fail(c, MG_REFUSED, "unknown known");
        return MG_REFUSED;
    }

    pthread_mutex_lock(&bk->mu);
    bk_sync(bk, c->env);
    TbTerm cid = bk_const(&bk->ctx.S, name);
    TbTerm auth = tb_map_get(&bk->ctx.map_known_auth, cid);
    if (auth == TB_NONE) {
        pthread_mutex_unlock(&bk->mu);
        mg_fail(c, MG_REFUSED, "unknown known");
        return MG_REFUSED;
    }
    if (out_auth) {
        if (auth == mgb_SYM_axiom_35) *out_auth = MG_AUTH_AXIOM;
        else if (auth == mgb_SYM_hole_36) *out_auth = MG_AUTH_HOLE;
        else *out_auth = MG_AUTH_THM;
    }
    bool ok = bk_fill_deps(&bk->ctx, cid, out_deps);
    pthread_mutex_unlock(&bk->mu);
    return ok ? MG_OK : MG_NOMEM;
}

MgStatus mg_bk_conv_typed(MgBkState *bk, MgCheck *c, MgTm *a, MgTm *b, bool *equal) {
    if (!bk || !c || !a || !b || !equal) return MG_MALFORMED;
    pthread_mutex_lock(&bk->mu);
    bk_sync(bk, c->env);
    bk_budget_begin(bk, c);
    BkBind bnd = {0};
    TbTerm ea = bk_enc_tm(&bk->ctx.S, &bnd, a);
    TbTerm eb = bk_enc_tm(&bk->ctx.S, &bnd, b);
    TbTerm res = (ea && eb) ? mgb_fn_compare(&bk->ctx, mgb_SYM_STR_Tm_18, ea, eb) : TB_NONE;
    bk_budget_end(bk, c);
    bool exh = bk->ctx.S.exhausted;
    pthread_mutex_unlock(&bk->mu);
    if (exh) return MG_EXHAUSTED;
    if (res == mgb_SYM_yes_21) { *equal = true; return MG_OK; }
    if (res == mgb_SYM_no_19) { *equal = false; return MG_OK; }
    *equal = false;
    return MG_OK;
}

MgTp *mg_bk_infer(MgBkState *bk, MgCheck *c, uint32_t depth, MgTpList *terms, MgTm *m) {
    if (!bk || !c || !m || !c->env.theory) return NULL;
    pthread_mutex_lock(&bk->mu);
    bk_sync(bk, c->env);
    bk_budget_begin(bk, c);
    BkBind bnd = {0};
    TbTerm env = bk_build_env(&bk->ctx.S, &bnd, depth, terms, NULL);
    TbTerm em = env ? bk_enc_tm(&bk->ctx.S, &bnd, m) : TB_NONE;
    TbTerm rt = (em && tb_is_closed(&bk->ctx.S, em)) ? mgb_fn_ask_infer(&bk->ctx, env, em) : TB_NONE;
    MgTp *out = rt ? bk_dec_tp(&bk->ctx.S, &c->env.theory->store, &bnd, rt) : NULL;
    bk_budget_end(bk, c);
    pthread_mutex_unlock(&bk->mu);
    if (!out && c->status == MG_OK) mg_fail(c, MG_REFUSED, "tcalc-binder infer refused");
    return out;
}

bool mg_bk_isprop(MgBkState *bk, MgCheck *c, uint32_t depth, MgTpList *terms, MgTm *m) {
    if (!bk || !c || !m || !c->env.theory) return false;
    pthread_mutex_lock(&bk->mu);
    bk_sync(bk, c->env);
    bk_budget_begin(bk, c);
    BkBind bnd = {0};
    TbTerm env = bk_build_env(&bk->ctx.S, &bnd, depth, terms, NULL);
    TbTerm em = env ? bk_enc_tm(&bk->ctx.S, &bnd, m) : TB_NONE;
    bool ok = em && tb_is_closed(&bk->ctx.S, em) && mgb_fn_ask_isprop(&bk->ctx, env, em);
    bk_budget_end(bk, c);
    pthread_mutex_unlock(&bk->mu);
    if (!ok && c->status == MG_OK) mg_fail(c, MG_REFUSED, "tcalc-binder isprop refused");
    return ok;
}

MgStatus mg_bk_infer_proof(MgBkState *bk, MgCheck *c, MgCtx *ctx, MgPf *proof, MgTm **out_prop) {
    if (!bk || !c || !ctx || !proof || !out_prop || !c->env.theory) return MG_MALFORMED;
    *out_prop = NULL;
    if (!mg_ctx_formed(c, ctx)) return c->status;
    pthread_mutex_lock(&bk->mu);
    bk_sync(bk, c->env);
    bk_budget_begin(bk, c);
    BkBind bnd = {0};
    bool had_gpa = false;
    TbTerm env = bk_build_env(&bk->ctx.S, &bnd, ctx->depth, ctx->terms, ctx->hyps);
    TbTerm epf = env ? bk_enc_pf(&bk->ctx.S, &bnd, proof, &had_gpa) : TB_NONE;
    TbTerm rp = (!had_gpa && epf && tb_is_closed(&bk->ctx.S, epf))
                    ? mgb_fn_ask_pfi(&bk->ctx, env, epf)
                    : TB_NONE;
    MgTm *out = rp ? bk_dec_tm(&bk->ctx.S, &c->env.theory->store, &bnd, rp) : NULL;
    bk_budget_end(bk, c);
    bool exh = bk->ctx.S.exhausted;
    pthread_mutex_unlock(&bk->mu);
    if (exh) return MG_EXHAUSTED;
    if (had_gpa) return mg_fail(c, MG_MALFORMED, "gpa unsupported"), MG_MALFORMED;
    if (!out) return mg_fail(c, MG_REFUSED, "tcalc-binder proof infer refused"), MG_REFUSED;
    *out_prop = out;
    return MG_OK;
}
