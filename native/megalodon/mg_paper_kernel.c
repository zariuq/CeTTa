/*
 * mg_paper_kernel.c - In-process C adapter wiring the rulec --tcalc-paper
 * compiled 66-rule declarative Megalodon kernel
 * (tests/megalodon/megalodon_paper.tcalc, scoped families D/G/H) into
 * MgTheory's opt-in MG_KERNEL_PAPER mode.
 *
 * Each MgTheory gets its own isolated append-only mgp_Ctx (protected by a
 * per-theory mutex); adding theorems extends the indexed store tables in place
 * with zero recompilation, and parameter realization atomically bumps
 * store_epoch so cached conversion / WHNF results stay sound.
 */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include "mg_paper_kernel.h"
#include "mg_comparison_view_v1.h"
#include "mg_hash.h"
#include "generated/mg_paper_gen.c"
#include "native/rule_components/rc_tcalc_strategy_projection.h"

#include <pthread.h>
#include <stdlib.h>
#include <string.h>

/* Host-injected constant tags (strictly disjoint from generated mgp_TAG_*). */
#define MGPK_TAG_OUT   ((uint16_t)1000u)
#define MGPK_TAG_CONST ((uint16_t)1001u)
#define MGPK_TAG_IDX   ((uint16_t)1002u)
#define MGPK_TAG_PROOF_SUPPORT ((uint16_t)1003u)

enum { PK_TP = 1, PK_TM = 2, PK_HYP = 3 };

typedef struct {
    bool active;
    TbTerm name;
    TbTerm tp;
    TbTerm body;
    uint64_t revision;
} PkIdHook;

struct MgPkState {
    pthread_mutex_t mu;
    mgp_Ctx ctx;
    bool initialized;
    PkIdHook idh;

    uint64_t theory_identity;
    uint64_t synced_rev;
    uint64_t synced_decl_len;
    uint32_t synced_assoc_len;
    uint32_t synced_withdrawal_len;
    uint32_t synced_fill_len;
    uint32_t step;
    /* A shadow publication awaiting its authoritative declaration. */
    bool has_pending;
    uint32_t pending_name;
    MgItemKind pending_kind;
    uint64_t pending_base_rev;
};

static pthread_mutex_t g_pk_init_mu = PTHREAD_MUTEX_INITIALIZER;

static bool pk_host_identity(void *ud, TbTerm n, TbTerm tp, TbTerm body) {
    const PkIdHook *h = (const PkIdHook *)ud;
    return h && h->active && h->name == n && h->tp == tp && h->body == body;
}

static bool pk_identity_stamp(void *ud, uint64_t *version) {
    const PkIdHook *h = ud;
    if (!h) return false;
    *version = h->revision;
    return true;
}

static void pk_set_identity(PkIdHook *hook, bool authorized, TbTerm name, TbTerm tp, TbTerm body) {
    hook->active = authorized;
    hook->name = name;
    hook->tp = tp;
    hook->body = body;
    tb_revision_advance(&hook->revision);
}

/* ── term constructors ────────────────────────────────────────────────── */

static inline TbTerm pk_fv_i(TbStore *S, uint32_t i) {
    return tb_mk1(S, mgp_TAG_fv_1, tb_mk1(S, MGPK_TAG_IDX, tb_int_checked(i)));
}
static inline TbTerm pk_const(TbStore *S, uint32_t id) {
    return tb_mk1(S, MGPK_TAG_CONST, tb_int_checked(id));
}
static inline uint32_t pk_dec_const(const TbStore *S, TbTerm t) {
    if (!TB_IS_NODE(t) || S->nodes[t].tag != MGPK_TAG_CONST) return 0u;
    return TB_INT_VAL(S->nodes[t].k[0]);
}
static inline TbTerm pk_out(TbStore *S, uint32_t kind, uint32_t idx) {
    return tb_mk1(S, mgp_TAG_fv_1, tb_mk2(S, MGPK_TAG_OUT, TB_INT(kind), tb_int_checked(idx)));
}
static inline TbTerm pk_lv(TbStore *S, uint32_t d) {
    return tb_mk1(S, mgp_TAG_fv_1, tb_mk1(S, mgp_TAG_lv_1, tb_int_checked(d)));
}
static inline TbTerm pk_named(TbStore *S, uint32_t id) {
    return tb_mk1(S, mgp_TAG_Named_1, pk_const(S, id));
}

/* ── 3-sort de Bruijn <-> unified lam / level encoder & decoder ───────── */

typedef struct {
    uint8_t  kind[512];
    TbTerm   open_val[512]; /* TB_NONE => bound by lam (^d); else free context level */
    uint32_t len;
} PkBind;

static inline bool pkb_push_lam(PkBind *b, uint8_t k) {
    if (b->len >= 512u) return false;
    b->kind[b->len] = k;
    b->open_val[b->len] = TB_NONE;
    b->len++;
    return true;
}

static inline bool pkb_push_open(PkBind *b, uint8_t k, TbTerm val) {
    if (b->len >= 512u) return false;
    b->kind[b->len] = k;
    b->open_val[b->len] = val;
    b->len++;
    return true;
}

static inline void pkb_pop(PkBind *b) { b->len--; }

static TbTerm pkb_lookup(TbStore *S, const PkBind *b, uint8_t k, uint32_t idx) {
    uint32_t seen = 0u;
    uint32_t lam_depth = 0u;
    for (uint32_t i = 0u; i < b->len; i++) {
        uint32_t pos = b->len - 1u - i;
        if (b->kind[pos] == k) {
            if (seen == idx) {
                return b->open_val[pos] != TB_NONE ? b->open_val[pos] : tb_bvar_checked(lam_depth);
            }
            seen++;
        }
        if (b->open_val[pos] == TB_NONE) lam_depth++;
    }
    return pk_out(S, k, idx - seen);
}

static TbTerm pk_enc_tp(TbStore *S, PkBind *b, const MgTp *tp) {
    if (!tp) return TB_NONE;
    switch (tp->tag) {
    case MG_TP_VAR:  return pkb_lookup(S, b, PK_TP, tp->n);
    case MG_TP_PROP: return mgp_SYM_Prop_5;
    case MG_TP_BASE: return tb_mk1(S, mgp_TAG_Base_1, pk_fv_i(S, tp->n));
    case MG_TP_ARR: {
        TbTerm ea = pk_enc_tp(S, b, tp->a);
        TbTerm eb = pk_enc_tp(S, b, tp->b);
        return (ea && eb) ? tb_mk2(S, mgp_TAG_Arr_2, ea, eb) : TB_NONE;
    }
    case MG_TP_ALL: {
        if (!pkb_push_lam(b, PK_TP)) return TB_NONE;
        TbTerm body = pk_enc_tp(S, b, tp->a);
        pkb_pop(b);
        return body ? tb_mk1(S, mgp_TAG_Forall_1, tb_mk_lam(S, body)) : TB_NONE;
    }
    default: return TB_NONE;
    }
}

static TbTerm pk_enc_tm(TbStore *S, PkBind *b, const MgTm *m) {
    if (!m) return TB_NONE;
    switch (m->tag) {
    case MG_TM_DB:   return pkb_lookup(S, b, PK_TM, m->n);
    case MG_TM_NAME: return pk_named(S, m->n);
    case MG_TM_PRIM: return tb_mk1(S, mgp_TAG_Prim_1, pk_fv_i(S, m->n));
    case MG_TM_AP: {
        TbTerm ef = pk_enc_tm(S, b, m->f), ex = pk_enc_tm(S, b, m->x);
        return (ef && ex) ? tb_mk2(S, mgp_TAG_App_2, ef, ex) : TB_NONE;
    }
    case MG_TM_LAM: {
        TbTerm ea = pk_enc_tp(S, b, m->tp);
        if (!ea || !pkb_push_lam(b, PK_TM)) return TB_NONE;
        TbTerm body = pk_enc_tm(S, b, m->f);
        pkb_pop(b);
        return body ? tb_mk2(S, mgp_TAG_Lam_2, ea, tb_mk_lam(S, body)) : TB_NONE;
    }
    case MG_TM_IMP: {
        TbTerm ep = pk_enc_tm(S, b, m->f), eq = pk_enc_tm(S, b, m->x);
        return (ep && eq) ? tb_mk2(S, mgp_TAG_Imp_2, ep, eq) : TB_NONE;
    }
    case MG_TM_ALL: {
        TbTerm ea = pk_enc_tp(S, b, m->tp);
        if (!ea || !pkb_push_lam(b, PK_TM)) return TB_NONE;
        TbTerm body = pk_enc_tm(S, b, m->f);
        pkb_pop(b);
        return body ? tb_mk2(S, mgp_TAG_All_2, ea, tb_mk_lam(S, body)) : TB_NONE;
    }
    case MG_TM_TAP: {
        TbTerm ef = pk_enc_tm(S, b, m->f), ea = pk_enc_tp(S, b, m->tp);
        return (ef && ea) ? tb_mk2(S, mgp_TAG_TypeApp_2, ef, ea) : TB_NONE;
    }
    case MG_TM_TLAM: {
        if (!pkb_push_lam(b, PK_TP)) return TB_NONE;
        TbTerm body = pk_enc_tm(S, b, m->f);
        pkb_pop(b);
        return body ? tb_mk1(S, mgp_TAG_TypeLam_1, tb_mk_lam(S, body)) : TB_NONE;
    }
    case MG_TM_TALL: {
        if (!pkb_push_lam(b, PK_TP)) return TB_NONE;
        TbTerm body = pk_enc_tm(S, b, m->f);
        pkb_pop(b);
        return body ? tb_mk1(S, mgp_TAG_TypeAll_1, tb_mk_lam(S, body)) : TB_NONE;
    }
    default: return TB_NONE;
    }
}

static TbTerm pk_enc_pf(TbStore *S, PkBind *b, const MgPf *p, bool *had_gpa) {
    if (!p) return TB_NONE;
    switch (p->tag) {
    case MG_PF_GPA:
        if (had_gpa) *had_gpa = true;
        return TB_NONE;
    case MG_PF_HYP:
        return tb_mk1(S, mgp_TAG_Hyp_1, pkb_lookup(S, b, PK_HYP, p->n));
    case MG_PF_KNOWN:
        return tb_mk1(S, mgp_TAG_Known_1, pk_const(S, p->n));
    case MG_PF_TMAP: {
        TbTerm ep = pk_enc_pf(S, b, p->p, had_gpa), et = pk_enc_tm(S, b, p->t);
        return (ep && et) ? tb_mk2(S, mgp_TAG_TermApp_2, ep, et) : TB_NONE;
    }
    case MG_PF_PFAP: {
        TbTerm ep = pk_enc_pf(S, b, p->p, had_gpa), eq = pk_enc_pf(S, b, p->q, had_gpa);
        return (ep && eq) ? tb_mk2(S, mgp_TAG_ProofApp_2, ep, eq) : TB_NONE;
    }
    case MG_PF_PLAM: {
        TbTerm et = pk_enc_tm(S, b, p->t);
        if (!et || !pkb_push_lam(b, PK_HYP)) return TB_NONE;
        TbTerm body = pk_enc_pf(S, b, p->p, had_gpa);
        pkb_pop(b);
        return body ? tb_mk2(S, mgp_TAG_ProofLam_2, et, tb_mk_lam(S, body)) : TB_NONE;
    }
    case MG_PF_TLAM: {
        TbTerm ea = pk_enc_tp(S, b, p->tp);
        if (!ea || !pkb_push_lam(b, PK_TM)) return TB_NONE;
        TbTerm body = pk_enc_pf(S, b, p->p, had_gpa);
        pkb_pop(b);
        return body ? tb_mk2(S, mgp_TAG_TermLam_2, ea, tb_mk_lam(S, body)) : TB_NONE;
    }
    case MG_PF_TPAP: {
        TbTerm ep = pk_enc_pf(S, b, p->p, had_gpa), ea = pk_enc_tp(S, b, p->tp);
        return (ep && ea) ? tb_mk2(S, mgp_TAG_PfTypeApp_2, ep, ea) : TB_NONE;
    }
    case MG_PF_TPLAM: {
        if (!pkb_push_lam(b, PK_TP)) return TB_NONE;
        TbTerm body = pk_enc_pf(S, b, p->p, had_gpa);
        pkb_pop(b);
        return body ? tb_mk1(S, mgp_TAG_PfTypeLam_1, tb_mk_lam(S, body)) : TB_NONE;
    }
    default: return TB_NONE;
    }
}

/* Generated family/mode IDs in generated/mg_paper_gen.c (verified at init). */
#define MGPK_FAM_D  0u
#define MGPK_MODE_D 14u /* ask-plain-tp */
#define MGPK_FAM_G  1u
#define MGPK_MODE_G 16u /* ask-has-type */
#define MGPK_FAM_H  2u
#define MGPK_MODE_H 13u /* ask-hyp-prop */

typedef struct {
    TbTerm depth;
    TbTerm context;
} PkEnv;

static TbTerm pk_has_type_first(mgp_Ctx *ctx, TbTerm depth, TbTerm m) {
    TbList ans = mgp_fn_ask_has_type(ctx, depth, m);
    TbTerm rt = ans.len ? ans.items[0] : TB_NONE;
    tb_list_free(&ans);
    return rt;
}

static bool pk_verify_family_ids(mgp_Ctx *ctx) {
    TbTerm saved = ctx->context;
    TbTerm probe_d = pk_lv(&ctx->S, 0u);
    TbTerm probe_g = pk_lv(&ctx->S, 1u);
    TbTerm probe_h = pk_lv(&ctx->S, 2u);
    TbTerm c = TB_NONE;
    bool ok = tb_context_with(&ctx->S, &c, MGPK_FAM_D, MGPK_MODE_D, 1u, &probe_d, TB_MEMO_OK) &&
              tb_context_with(&ctx->S, &c, MGPK_FAM_G, MGPK_MODE_G, 1u, &probe_g, mgp_SYM_Prop_5) &&
              tb_context_with(&ctx->S, &c, MGPK_FAM_H, MGPK_MODE_H, 1u, &probe_h, probe_g);
    ctx->context = c;
    if (ok) {
        TbList ld = mgp_fn_ask_plain_tp(ctx, probe_d);
        ok = (ld.len == 1u && ld.items[0] == TB_MEMO_OK);
        tb_list_free(&ld);
    }
    if (ok) ok = (pk_has_type_first(ctx, TB_INT(3u), probe_g) == mgp_SYM_Prop_5);
    if (ok) {
        TbTerm hyp = tb_mk1(&ctx->S, mgp_TAG_Hyp_1, probe_h);
        ok = (mgp_fn_ask_proves(ctx, TB_INT(3u), hyp) == probe_g);
    }
    ctx->context = saved;
    return ok;
}

/* Build canonical scoped (D, G, H) context + monotonic fresh level + PkBind. */
static bool pk_build_env(TbStore *S, PkBind *b, uint32_t depth,
                         const MgTpList *terms, const MgTmList *hyps, PkEnv *out) {
    b->len = 0u;
    TbTerm context = TB_NONE;
    uint32_t d = 0u;

    for (uint32_t i = 0u; i < depth; i++) {
        TbTerm lv = pk_lv(S, d++);
        if (!pkb_push_open(b, PK_TP, lv)) return false;
        if (!tb_context_with(S, &context, MGPK_FAM_D, MGPK_MODE_D, 1u, &lv, TB_MEMO_OK)) return false;
    }

    uint32_t nt = mg_tplist_len(terms);
    const MgTp *tps_s[64];
    const MgTp **tps = nt <= 64u ? tps_s : (const MgTp **)malloc(nt * sizeof(*tps));
    if (!tps) return false;
    {
        const MgTpList *cur = terms;
        for (uint32_t i = 0u; i < nt; i++) {
            tps[nt - 1u - i] = cur->head;
            cur = cur->tail;
        }
    }
    for (uint32_t i = 0u; i < nt; i++) {
        TbTerm et = pk_enc_tp(S, b, tps[i]);
        TbTerm lv = pk_lv(S, d++);
        if (!et || !pkb_push_open(b, PK_TM, lv) ||
            !tb_context_with(S, &context, MGPK_FAM_G, MGPK_MODE_G, 1u, &lv, et)) {
            if (tps != tps_s) free(tps);
            return false;
        }
    }
    if (tps != tps_s) free(tps);

    uint32_t nh = mg_tmlist_len(hyps);
    const MgTm *hps_s[64];
    const MgTm **hps = nh <= 64u ? hps_s : (const MgTm **)malloc(nh * sizeof(*hps));
    if (!hps) return false;
    {
        const MgTmList *cur = hyps;
        for (uint32_t i = 0u; i < nh; i++) {
            hps[nh - 1u - i] = cur->head;
            cur = cur->tail;
        }
    }
    for (uint32_t i = 0u; i < nh; i++) {
        TbTerm ep = pk_enc_tm(S, b, hps[i]);
        TbTerm hv = pk_lv(S, d++);
        if (!ep || !pkb_push_open(b, PK_HYP, hv) ||
            !tb_context_with(S, &context, MGPK_FAM_H, MGPK_MODE_H, 1u, &hv, ep)) {
            if (hps != hps_s) free(hps);
            return false;
        }
    }
    if (hps != hps_s) free(hps);

    out->depth = tb_int_checked(d);
    out->context = context;
    return true;
}

static bool pkb_dec_bvar(const PkBind *b, uint32_t target_lam_d, uint8_t want_k, uint32_t *out_idx) {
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

static bool pkb_dec_open(const PkBind *b, TbTerm fv_node, uint8_t want_k, uint32_t *out_idx) {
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

static MgTp *pk_dec_tp(const TbStore *S, MgStore *ms, PkBind *b, TbTerm t) {
    if (t == mgp_SYM_Prop_5) return mg_tp_prop(ms);
    if (TB_IS_BVAR(t)) {
        uint32_t idx = 0u;
        return pkb_dec_bvar(b, TB_BVAR_VAL(t), PK_TP, &idx) ? mg_tp_var(ms, idx) : NULL;
    }
    if (!TB_IS_NODE(t)) return NULL;
    const TbNode *nd = &S->nodes[t];
    switch (nd->tag) {
    case mgp_TAG_fv_1: {
        uint32_t idx = 0u;
        return pkb_dec_open(b, t, PK_TP, &idx) ? mg_tp_var(ms, idx) : NULL;
    }
    case mgp_TAG_Base_1: {
        TbTerm fv = nd->k[0];
        if (!TB_IS_NODE(fv) || S->nodes[fv].tag != mgp_TAG_fv_1) return NULL;
        TbTerm ix = S->nodes[fv].k[0];
        if (!TB_IS_NODE(ix) || S->nodes[ix].tag != MGPK_TAG_IDX) return NULL;
        return mg_tp_base(ms, TB_INT_VAL(S->nodes[ix].k[0]));
    }
    case mgp_TAG_Arr_2: {
        MgTp *a = pk_dec_tp(S, ms, b, nd->k[0]);
        MgTp *r = a ? pk_dec_tp(S, ms, b, nd->k[1]) : NULL;
        return r ? mg_tp_arr(ms, a, r) : NULL;
    }
    case mgp_TAG_Forall_1: {
        TbTerm lm = nd->k[0];
        if (!TB_IS_NODE(lm) || S->nodes[lm].tag != TB_TAG_LAM) return NULL;
        if (!pkb_push_lam(b, PK_TP)) return NULL;
        MgTp *body = pk_dec_tp(S, ms, b, S->nodes[lm].k[0]);
        pkb_pop(b);
        return body ? mg_tp_all(ms, body) : NULL;
    }
    default:
        return NULL;
    }
}

static MgTm *pk_dec_tm(const TbStore *S, MgStore *ms, PkBind *b, TbTerm t) {
    if (TB_IS_BVAR(t)) {
        uint32_t idx = 0u;
        return pkb_dec_bvar(b, TB_BVAR_VAL(t), PK_TM, &idx) ? mg_tm_db(ms, idx) : NULL;
    }
    if (!TB_IS_NODE(t)) return NULL;
    const TbNode *nd = &S->nodes[t];
    switch (nd->tag) {
    case mgp_TAG_fv_1: {
        uint32_t idx = 0u;
        return pkb_dec_open(b, t, PK_TM, &idx) ? mg_tm_db(ms, idx) : NULL;
    }
    case mgp_TAG_Named_1: {
        uint32_t id = pk_dec_const(S, nd->k[0]);
        return id ? mg_tm_name(ms, id) : NULL;
    }
    case mgp_TAG_Prim_1: {
        TbTerm fv = nd->k[0];
        if (!TB_IS_NODE(fv) || S->nodes[fv].tag != mgp_TAG_fv_1) return NULL;
        TbTerm ix = S->nodes[fv].k[0];
        if (!TB_IS_NODE(ix) || S->nodes[ix].tag != MGPK_TAG_IDX) return NULL;
        return mg_tm_prim(ms, TB_INT_VAL(S->nodes[ix].k[0]));
    }
    case mgp_TAG_App_2: {
        MgTm *f = pk_dec_tm(S, ms, b, nd->k[0]);
        MgTm *x = f ? pk_dec_tm(S, ms, b, nd->k[1]) : NULL;
        return x ? mg_tm_ap(ms, f, x) : NULL;
    }
    case mgp_TAG_Imp_2: {
        MgTm *p = pk_dec_tm(S, ms, b, nd->k[0]);
        MgTm *q = p ? pk_dec_tm(S, ms, b, nd->k[1]) : NULL;
        return q ? mg_tm_imp(ms, p, q) : NULL;
    }
    case mgp_TAG_Lam_2:
    case mgp_TAG_All_2: {
        MgTp *tp = pk_dec_tp(S, ms, b, nd->k[0]);
        TbTerm lm = nd->k[1];
        if (!tp || !TB_IS_NODE(lm) || S->nodes[lm].tag != TB_TAG_LAM) return NULL;
        if (!pkb_push_lam(b, PK_TM)) return NULL;
        MgTm *body = pk_dec_tm(S, ms, b, S->nodes[lm].k[0]);
        pkb_pop(b);
        if (!body) return NULL;
        return nd->tag == mgp_TAG_Lam_2 ? mg_tm_lam(ms, tp, body) : mg_tm_all(ms, tp, body);
    }
    case mgp_TAG_TypeApp_2: {
        MgTm *f = pk_dec_tm(S, ms, b, nd->k[0]);
        MgTp *tp = f ? pk_dec_tp(S, ms, b, nd->k[1]) : NULL;
        return tp ? mg_tm_tap(ms, f, tp) : NULL;
    }
    case mgp_TAG_TypeLam_1:
    case mgp_TAG_TypeAll_1: {
        TbTerm lm = nd->k[0];
        if (!TB_IS_NODE(lm) || S->nodes[lm].tag != TB_TAG_LAM) return NULL;
        if (!pkb_push_lam(b, PK_TP)) return NULL;
        MgTm *body = pk_dec_tm(S, ms, b, S->nodes[lm].k[0]);
        pkb_pop(b);
        if (!body) return NULL;
        return nd->tag == mgp_TAG_TypeLam_1 ? mg_tm_tlam(ms, body) : mg_tm_tall(ms, body);
    }
    default:
        return NULL;
    }
}

static bool pk_has_tag(const TbStore *s, TbTerm word, uint16_t tag, uint8_t arity) {
    return TB_IS_NODE(word) && word < s->nnodes && s->nodes[word].tag == tag && s->nodes[word].arity == arity;
}

/* Decode declarations oldest first. Each annotation sees exactly its prefix;
 * later term binders shift the hypotheses already in that prefix. */
static MgCtx *pk_review_scope(mgp_Ctx *ctx, MgCheck *c, TbTerm scope, PkBind *binding) {
    const TbStore *s = &ctx->S;
    MgStore *store = &c->env.theory->store;
    TbTerm declarations[sizeof binding->kind];
    size_t count = 0;
    if (scope == TB_STRATEGY_UNAVAILABLE)
        return mg_fail(c, MG_UNFINISHED, "paper receipt scope unavailable"), NULL;
    while (scope) {
        if (count == sizeof declarations / sizeof *declarations)
            return mg_fail(c, MG_CAPACITY, "paper receipt scope depth"), NULL;
        const TbStrategyNode *entry = tb_strategy_get(&ctx->strategy_proofs, scope);
        if (!entry || entry->op != TB_STRATEGY_SCOPE || entry->count != 2 || entry->args[0] >= scope)
            return mg_fail(c, MG_MALFORMED, "invalid paper receipt scope"), NULL;
        declarations[count++] = entry->args[1];
        scope = entry->args[0];
    }
    uint32_t type_depth = 0;
    MgTpList *terms = NULL;
    MgTmList *hyps = NULL;
    while (count) {
        TbTerm atom = declarations[--count];
        if (!pk_has_tag(s, atom, TB_SCOPE_ATOM, 4))
            return mg_fail(c, MG_MALFORMED, "invalid paper scope declaration"), NULL;
        TbTerm family = tb_kid(s, atom, 0), mode = tb_kid(s, atom, 1);
        TbTerm inputs = tb_kid(s, atom, 2), annotation = tb_kid(s, atom, 3);
        if (!pk_has_tag(s, inputs, TB_SCOPE_INPUT, 2) || tb_kid(s, inputs, 1))
            return mg_fail(c, MG_MALFORMED, "invalid paper scope input"), NULL;
        TbTerm variable = tb_kid(s, inputs, 0);
        if (!pk_has_tag(s, variable, mgp_TAG_fv_1, 1) ||
            !pk_has_tag(s, tb_kid(s, variable, 0), mgp_TAG_lv_1, 1))
            return mg_fail(c, MG_MALFORMED, "paper scope requires a local name"), NULL;
        for (uint32_t i = 0; i < binding->len; ++i)
            if (binding->open_val[i] == variable)
                return mg_fail(c, MG_MALFORMED, "repeated paper scope name"), NULL;
        uint8_t kind;
        if (family == TB_INT(MGPK_FAM_D) && mode == TB_INT(MGPK_MODE_D)) {
            if (terms || hyps || annotation != TB_MEMO_OK)
                return mg_fail(c, MG_REFUSED, "invalid type-binder prefix"), NULL;
            ++type_depth;
            kind = PK_TP;
        } else if (family == TB_INT(MGPK_FAM_G) && mode == TB_INT(MGPK_MODE_G)) {
            MgTp *type = pk_dec_tp(s, store, binding, annotation);
            if (!type) return mg_fail(c, MG_UNFINISHED, "could not decode the paper local type"), NULL;
            terms = mg_tplist_cons(store, type, terms);
            if (!terms) return mg_fail(c, MG_NOMEM, "paper scope local types"), NULL;
            if (hyps) {
                hyps = mg_tmlist_shift1(c, hyps);
                if (!hyps) return NULL;
            }
            kind = PK_TM;
        } else if (family == TB_INT(MGPK_FAM_H) && mode == TB_INT(MGPK_MODE_H)) {
            MgTm *prop = pk_dec_tm(s, store, binding, annotation);
            if (!prop) return mg_fail(c, MG_UNFINISHED, "could not decode the paper hypothesis"), NULL;
            hyps = mg_tmlist_cons(store, prop, hyps);
            if (!hyps) return mg_fail(c, MG_NOMEM, "paper scope hypotheses"), NULL;
            kind = PK_HYP;
        } else return mg_fail(c, MG_MALFORMED, "unknown paper scope family"), NULL;
        if (!pkb_push_open(binding, kind, variable))
            return mg_fail(c, MG_CAPACITY, "paper receipt scope depth"), NULL;
    }
    MgCtx *out = mg_ctx(store, type_depth, terms, hyps);
    if (!out) mg_fail(c, MG_NOMEM, "paper receipt context");
    return out;
}

typedef struct {
    mgp_Ctx *image;
    MgCheck *check;
    const TbReadCut *cut;
    uint32_t definitions;
    TbTerm tape;
    MgReceivePositioned receive;
    void *receiver;
    size_t used, charged;
} PkProjection;

static bool pk_charge_projection(PkProjection *p) {
    size_t units = p->used - p->charged;
    p->charged = p->used;
    MgBudget *budget = p->check->budget;
    return mg_budget_charge(budget, units) || mg_fail(p->check, budget->stop, "paper receipt projection budget");
}

static bool pk_review_unfold(void *opaque, const TbStore *s, TbTerm head, TbTerm rank, TbTerm body,
                             uint64_t *name, uint64_t *order) {
    PkProjection *p = opaque;
    MgCheck *c = p->check;
    if (!pk_charge_projection(p)) return false;
    if (p->definitions >= p->cut->sources.count || !p->cut->reads[p->definitions].entry.used)
        return mg_fail(c, MG_MALFORMED, "paper unfolding lacks its captured definition source");
    if (!pk_has_tag(s, head, mgp_TAG_Named_1, 1))
        return mg_fail(c, MG_MALFORMED, "invalid paper unfolding name");
    TbTerm constant = tb_kid(s, head, 0);
    uint32_t code = pk_has_tag(s, constant, MGPK_TAG_CONST, 1) && TB_IS_INT(tb_kid(s, constant, 0))
        ? TB_INT_VAL(tb_kid(s, constant, 0)) : 0;
    TbTerm value = tb_map_get(&p->image->map_entry, head);
    if (!code || !pk_has_tag(s, value, mgp_TAG_body_2, 2) ||
        tb_kid(s, value, 0) != rank || tb_kid(s, value, 1) != body)
        return mg_fail(c, MG_REFUSED, "selected paper unfolding differs from the definition cut");
    const MgDecl *visible = mg_env_lookup(c, code, MG_NS_TERM);
    PkBind closed = {0};
    if (!visible || !visible->def || pk_dec_tm(s, &c->env.theory->store, &closed, body) != visible->def)
        return mg_fail(c, MG_REFUSED, "selected paper unfolding differs from the receiving definition");
    /* Each side checks the ordinal in its own admission log. Paper steps
     * also count conjectures, while the receiving log counts declarations. */
    *name = code;
    *order = visible->seq;
    return true;
}

static bool pk_receive_positioned(void *opaque, CettaRankedConversionStepV1 instruction) {
    PkProjection *p = opaque;
    return pk_charge_projection(p) && p->receive(p->receiver, instruction);
}

static MgStatus pk_project_positioned(void *opaque, MgReceivePositioned receive, void *receiver) {
    PkProjection *p = opaque;
    MgBudget *budget = p->check->budget;
    size_t allowance = SIZE_MAX;
    if (budget && budget->work_limit) {
        uint64_t remaining = budget->work_used < budget->work_limit ? budget->work_limit - budget->work_used : 0;
        if (remaining < allowance) allowance = (size_t)remaining;
    }
    p->receive = receive;
    p->receiver = receiver;
    p->charged = 0;
    CettaRankedStatusV1 status = tb_strategy_project(&p->image->strategy_proofs, &p->image->S,
        p->tape, allowance, pk_review_unfold, pk_receive_positioned, p, &p->used);
    if (!pk_charge_projection(p) || p->check->status != MG_OK) return p->check->status;
    if (status == CETTA_RANKED_EXHAUSTED_V1 && budget) budget->stop = MG_EXHAUSTED;
    return mg_comparison_status(status);
}

static bool pk_review_receipts(MgPkState *pk, MgCheck *c, const TbReadCut *cut, TbTerm claim) {
    mgp_Ctx *ctx = &pk->ctx;
    if (pk->synced_rev != c->env.rev ||
        pk->theory_identity != c->env.theory->identity || cut->generation != ctx->admission_generation)
        return mg_fail(c, MG_CONFLICT, "paper publication changed receiving theory");
    if (!cut->sealed || cut->strategy_receipts == TB_STRATEGY_UNAVAILABLE)
        return mg_fail(c, MG_UNFINISHED, "paper conversion receipt unavailable");
    TbTerm root = cut->strategy_receipts;
    const TbStrategyNode *last = tb_strategy_get(&ctx->strategy_proofs, root);
    while (last && last->op == TB_STRATEGY_SEQUENCE && last->count == 2 && last->args[1] < root) {
        root = last->args[1];
        last = tb_strategy_get(&ctx->strategy_proofs, root);
    }
    if (!last || last->op != TB_STRATEGY_COMPARISON || last->count != 4 || last->args[1] != claim || last->args[2])
        return mg_fail(c, MG_MALFORMED, "paper proof lacks its final theorem conversion");

    PkProjection projection = {.image = ctx, .check = c, .cut = cut};
    while (projection.definitions < cut->sources.count &&
        strcmp(mgp_admission_source(projection.definitions), "entry")) ++projection.definitions;
    MgStore *store = &c->env.theory->store;
    MgStoreMark mark;
    if (!mg_store_mark(store, &mark)) return mg_fail(c, MG_NOMEM, "paper receipt replay checkpoint");
    TbStrategyTask *work = NULL;
    size_t len = 0, cap = 0;
    TbSet seen = {0};
    if (!tb_strategy_push(&work, &len, &cap, (TbStrategyTask){.proof = cut->strategy_receipts}))
        mg_fail(c, MG_NOMEM, "paper receipt traversal");
    while (len && c->status == MG_OK) {
        TbTerm word = work[--len].proof;
        const TbStrategyNode *node = tb_strategy_get(&ctx->strategy_proofs, word);
        if (!node) {
            mg_fail(c, MG_MALFORMED, "invalid paper receipt reference");
            break;
        }
        if (!tb_set_add(&seen, word)) continue;
        if (node->op == TB_STRATEGY_SEQUENCE && node->count == 2) {
            if (!tb_strategy_push(&work, &len, &cap, (TbStrategyTask){.proof = node->args[1]}) ||
                !tb_strategy_push(&work, &len, &cap, (TbStrategyTask){.proof = node->args[0]}))
                mg_fail(c, MG_NOMEM, "paper receipt traversal");
            continue;
        }
        if (node->count != 4 || (node->op != TB_STRATEGY_COMPARISON && node->op != TB_STRATEGY_HEAD_REDUCTION)) {
            mg_fail(c, MG_MALFORMED, "invalid paper receipt judgment");
            break;
        }
        PkBind binding = {0};
        MgCtx *scope = pk_review_scope(ctx, c, node->args[2], &binding);
        MgTm *left = scope ? pk_dec_tm(&ctx->S, store, &binding, node->args[0]) : NULL;
        MgTm *right = left ? pk_dec_tm(&ctx->S, store, &binding, node->args[1]) : NULL;
        if (!right) {
            mg_fail(c, MG_UNFINISHED, "could not decode paper receipt endpoints");
            break;
        }
        projection.tape = node->args[3];
        mg_replay_projected_comparison(c, scope, left, right, node->op == TB_STRATEGY_HEAD_REDUCTION,
                                       pk_project_positioned, &projection);
    }
    tb_set_free(&seen);
    free(work);
    if (store->nodes == mark.nodes) mg_store_keep(store, &mark);
    else if (!mg_store_release(store, &mark)) mg_fail(c, MG_NOMEM, "release paper receipt intermediates");
    return c->status == MG_OK;
}

/* ── dependency list export ───────────────────────────────────────────── */

static int pk_cmp_u32(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

static bool pk_copy_rel_list(const TbStore *S, const TbReadCut *cut, const TbRelMap *rm, TbTerm key,
                             uint32_t **out_arr, uint32_t *out_cnt) {
    const TbList *base = tb_relmap_get(rm, key), *staged = NULL;
    TbTerm inline_support[TB_CUT_INLINE_WRITES];
    const TbTerm *added = inline_support;
    size_t nadded = 0;
    if (cut && cut->writes == cut->inline_writes) {
        for (size_t i = 0; i < cut->nwrites; ++i) {
            TbWrite write = cut->writes[i];
            if (write.kind == TB_WRITE_REL_ADD && write.dst.rel == rm && write.key == key)
                inline_support[nadded++] = write.value;
        }
    } else if (cut) {
        for (size_t i = 0; i < cut->nrelations; ++i)
            if (cut->relations[i].source == rm) {
                staged = tb_relmap_get(&cut->relations[i].added, key);
                break;
            }
        if (staged) { added = staged->items; nadded = staged->len; }
    }
    size_t nbase = base ? base->len : 0, n = nbase + nadded;
    *out_arr = NULL;
    *out_cnt = 0u;
    if (n == 0u) return true;
    if (n < nbase || n > UINT32_MAX || n > SIZE_MAX / sizeof(uint32_t)) return false;
    uint32_t *arr = mg_sys_alloc(n * sizeof *arr);
    if (!arr) return false;
    uint32_t m = 0u;
    for (size_t i = 0; i < n; ++i) {
        uint32_t id = pk_dec_const(S, i < nbase ? base->items[i] : added[i - nbase]);
        if (id != 0u) arr[m++] = id;
    }
    if (m > 1u) {
        qsort(arr, m, sizeof(uint32_t), pk_cmp_u32);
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

static bool pk_fill_deps(const mgp_Ctx *ctx, const TbReadCut *cut, TbTerm key, MgKnownDeps *out_deps) {
    if (!out_deps) return true;
    memset(out_deps, 0, sizeof *out_deps);
    if (!pk_copy_rel_list(&ctx->S, cut, &ctx->rel_known_dep_ax, key, &out_deps->axioms, &out_deps->axiom_count))
        return false;
    if (!pk_copy_rel_list(&ctx->S, cut, &ctx->rel_known_dep_hole, key, &out_deps->holes, &out_deps->hole_count)) {
        mg_known_deps_free(out_deps);
        return false;
    }
    return true;
}

/* ── incremental append-only theory sync ──────────────────────────────── */

static bool pk_is_reserved(const MgTheory *t, uint32_t id) {
    const MgName *nm = mg_name_get(&t->store, id);
    if (!nm) return false;
    for (uint32_t i = 0u; i < t->reserved_len; i++)
        if (strcmp(nm->text, t->reserved[i]) == 0) return true;
    return false;
}

static bool pk_decl_matches_pending(const MgPkState *pk, const MgDecl *d) {
    if (!pk->has_pending || d->name != pk->pending_name) return false;
    switch (pk->pending_kind) {
    case MG_ITEM_PARAMETER:  return d->kind == MG_DECL_PARAMETER;
    case MG_ITEM_DEFINITION: return d->kind == MG_DECL_DEFINITION;
    case MG_ITEM_KNOWN:      return d->kind == MG_DECL_AXIOM;
    case MG_ITEM_HOLE:       return d->kind == MG_DECL_HOLE;
    case MG_ITEM_THEOREM:    return d->kind == MG_DECL_THEOREM;
    default: return false;
    }
}

static void pk_install_dep_lists(mgp_Ctx *ctx, TbTerm cid,
                                 const uint32_t *axs, uint32_t nax,
                                 const uint32_t *hls, uint32_t nhl) {
    TbStore *S = &ctx->S;
    for (uint32_t i = 0u; i < nax; i++)
        tb_relmap_add(&ctx->rel_known_dep_ax, cid, pk_const(S, axs[i]));
    for (uint32_t i = 0u; i < nhl; i++) {
        TbTerm hcid = pk_const(S, hls[i]);
        if (tb_map_get(&ctx->map_known_auth, hcid) == mgp_SYM_thm_8) {
            tb_relmap_union(&ctx->rel_known_dep_ax, cid, hcid);
            tb_relmap_union(&ctx->rel_known_dep_hole, cid, hcid);
        } else {
            tb_relmap_add(&ctx->rel_known_dep_hole, cid, hcid);
        }
    }
}

/* Install an already-admitted MgDecl directly into the append-only store tables. */
static void pk_install_decl(MgPkState *pk, const MgDecl *d, uint64_t rev) {
    mgp_Ctx *ctx = &pk->ctx;
    TbStore *S = &ctx->S;
    PkBind b = {0};
    TbTerm cid = pk_const(S, d->name);
    TbTerm rank = tb_int_checked(pk->step++);
    if (!mgp_admission_set_state(ctx, 0u, tb_int_checked(pk->step))) abort();

    switch (d->kind) {
    case MG_DECL_PARAMETER: {
        TbTerm et = pk_enc_tp(S, &b, d->type);
        tb_map_put(&ctx->map_term_type, cid, et);
        tb_map_put(&ctx->map_entry, pk_named(S, d->name), mgp_SYM_none_1);
        break;
    }
    case MG_DECL_DEFINITION: {
        TbTerm et = pk_enc_tp(S, &b, d->type);
        TbTerm eb = pk_enc_tm(S, &b, d->def);
        TbTerm nm = pk_named(S, d->name);
        if (tb_map_get(&ctx->map_entry, nm) == mgp_SYM_none_1) {
            tb_map_del(&ctx->map_entry, nm);
            if (++S->store_epoch == 0u) S->store_epoch = 1u;
        }
        tb_map_put(&ctx->map_term_type, cid, et);
        tb_map_put(&ctx->map_entry, nm, tb_mk2(S, mgp_TAG_body_2, rank, eb));
        break;
    }
    case MG_DECL_AXIOM: {
        TbTerm ep = pk_enc_tm(S, &b, d->prop);
        tb_map_put(&ctx->map_known_prop, cid, ep);
        tb_map_put(&ctx->map_known_auth, cid, mgp_SYM_axiom_6);
        tb_relmap_add(&ctx->rel_known_dep_ax, cid, cid);
        break;
    }
    case MG_DECL_HOLE: {
        TbTerm ep = pk_enc_tm(S, &b, d->prop);
        tb_map_put(&ctx->map_known_prop, cid, ep);
        if (d->filled_rev <= rev) {
            tb_map_put(&ctx->map_known_auth, cid, mgp_SYM_thm_8);
            pk_install_dep_lists(ctx, cid, d->fill_axioms, d->fill_axiom_count,
                                 d->fill_holes, d->fill_hole_count);
        } else {
            tb_map_put(&ctx->map_known_auth, cid, mgp_SYM_hole_7);
            tb_relmap_add(&ctx->rel_known_dep_hole, cid, cid);
        }
        break;
    }
    case MG_DECL_THEOREM: {
        TbTerm ep = pk_enc_tm(S, &b, d->prop);
        tb_map_put(&ctx->map_known_prop, cid, ep);
        tb_map_put(&ctx->map_known_auth, cid, mgp_SYM_thm_8);
        if (d->filled_rev <= rev) {
            pk_install_dep_lists(ctx, cid, d->fill_axioms, d->fill_axiom_count,
                                 d->fill_holes, d->fill_hole_count);
        } else {
            pk_install_dep_lists(ctx, cid, d->known_axioms, d->known_axiom_count,
                                 d->known_holes, d->known_hole_count);
        }
        break;
    }
    default:
        break;
    }
}

static void pk_reset(MgPkState *pk) {
    if (pk->initialized) mgp_free(&pk->ctx);
    mgp_init(&pk->ctx, 1024u);
    pk->ctx.S.memo_mask = 0x07u;
    if (!mgp_admission_set_state(&pk->ctx, 0u, TB_INT(0u))) abort();
    pk->ctx.host_ud = &pk->idh;
    pk->ctx.rel_identity = pk_host_identity;
    mgp_bind_read_identity(&pk->ctx, pk_identity_stamp);
    if (!pk_verify_family_ids(&pk->ctx)) abort();
    pk->initialized = true;
    pk->synced_rev = 0u;
    pk->synced_decl_len = 0u;
    pk->synced_assoc_len = 0u;
    pk->synced_withdrawal_len = 0u;
    pk->synced_fill_len = 0u;
    pk->step = 0u;
    pk->has_pending = false;
}

static uint32_t pk_count_active_withdrawals(const MgTheory *t, uint64_t rev) {
    uint32_t n = 0u;
    for (uint32_t i = 0u; i < t->withdrawal_len; i++) {
        if (t->withdrawals[i] <= rev) n++;
    }
    return n;
}

static uint32_t pk_count_active_fills(const MgTheory *t, uint64_t rev) {
    uint32_t n = 0u;
    for (uint32_t i = 0u; i < t->fill_len; i++) {
        if (t->fills[i].rev <= rev) n++;
    }
    return n;
}

static void pk_vec_push(TbList *l, TbTerm item) {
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
static void pk_close_filled_hole_deps(mgp_Ctx *ctx, const MgTheory *t, uint64_t rev) {
    TbStore *S = &ctx->S;
    for (uint64_t i = 0u; i < t->decl_len; i++) {
        const MgDecl *d = t->decls[i];
        if (d->added_rev > rev) break;
        if (d->removed_rev <= rev) continue;
        if (d->kind != MG_DECL_THEOREM &&
            !(d->kind == MG_DECL_HOLE && d->filled_rev <= rev))
            continue;
        TbTerm cid = pk_const(S, d->name);
        const TbList *cur = tb_relmap_get(&ctx->rel_known_dep_hole, cid);
        if (!cur || cur->len == 0u) continue;
        bool needs = false;
        for (uint32_t j = 0u; j < cur->len; j++) {
            if (tb_map_get(&ctx->map_known_auth, cur->items[j]) == mgp_SYM_thm_8) {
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
            pk_vec_push(&queue, cur->items[j]);

        for (uint32_t q = 0u; q < queue.len; q++) {
            TbTerm hcid = queue.items[q];
            if (tb_set_has(&visited, hcid)) continue;
            tb_set_add(&visited, hcid);
            if (tb_map_get(&ctx->map_known_auth, hcid) == mgp_SYM_thm_8) {
                const TbList *hax = tb_relmap_get(&ctx->rel_known_dep_ax, hcid);
                for (uint32_t k = 0u; hax && k < hax->len; k++) {
                    if (!tb_set_has(&ax_seen, hax->items[k])) {
                        tb_set_add(&ax_seen, hax->items[k]);
                        pk_vec_push(&extra_ax, hax->items[k]);
                    }
                }
                const TbList *hhl = tb_relmap_get(&ctx->rel_known_dep_hole, hcid);
                for (uint32_t k = 0u; hhl && k < hhl->len; k++) {
                    if (!tb_set_has(&visited, hhl->items[k]))
                        pk_vec_push(&queue, hhl->items[k]);
                }
            } else if (!tb_set_has(&open_seen, hcid)) {
                tb_set_add(&open_seen, hcid);
                pk_vec_push(&open_holes, hcid);
            }
        }

        TbList *dst_hl = tb_relmap_slot(&ctx->rel_known_dep_hole, cid);
        dst_hl->len = 0u;
        for (uint32_t j = 0u; j < open_holes.len; j++)
            pk_vec_push(dst_hl, open_holes.items[j]);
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

static void pk_sync(MgPkState *pk, MgEnv env) {
    const MgTheory *t = env.theory;
    uint64_t rev = env.rev;
    uint32_t active_w = pk_count_active_withdrawals(t, rev);
    uint32_t active_f = pk_count_active_fills(t, rev);

    bool full_reset = !pk->initialized ||
                      pk->theory_identity != t->identity ||
                      rev < pk->synced_rev ||
                      active_w != pk->synced_withdrawal_len ||
                      active_f != pk->synced_fill_len;

    if (!full_reset && pk->has_pending) {
        if (pk->synced_decl_len < t->decl_len &&
            t->decls[pk->synced_decl_len]->added_rev <= rev &&
            t->decls[pk->synced_decl_len]->removed_rev > rev &&
            pk_decl_matches_pending(pk, t->decls[pk->synced_decl_len])) {
            pk->synced_decl_len++;
            pk->has_pending = false;
        } else {
            full_reset = true;
        }
    }

    if (full_reset) {
        pk_reset(pk);
        pk->theory_identity = t->identity;
        PkBind b = {0};
        for (uint32_t i = 0u; i < t->prim_len; i++) {
            if (!t->prims[i]) continue;
            tb_map_put(&pk->ctx.map_prim_type, pk_fv_i(&pk->ctx.S, i),
                       pk_enc_tp(&pk->ctx.S, &b, t->prims[i]));
        }
        pk->synced_withdrawal_len = active_w;
        pk->synced_fill_len = active_f;
    }

    PkBind b = {0};
    for (uint32_t i = pk->synced_assoc_len; i < t->assoc_len; i++) {
        const MgAssociation *a = &t->assoc[i];
        TbTerm cid = pk_const(&pk->ctx.S, a->name);
        if (a->ns == MG_NS_TERM)
            tb_map_put(&pk->ctx.map_sel_param, cid, pk_enc_tp(&pk->ctx.S, &b, a->type));
        else
            tb_map_put(&pk->ctx.map_sel_known, cid, pk_enc_tm(&pk->ctx.S, &b, a->prop));
    }
    pk->synced_assoc_len = t->assoc_len;

    bool saw_filled_hole = false;
    while (pk->synced_decl_len < t->decl_len) {
        const MgDecl *d = t->decls[pk->synced_decl_len];
        if (d->added_rev > rev) break;
        if (d->removed_rev > rev) {
            if (d->kind == MG_DECL_HOLE && d->filled_rev <= rev)
                saw_filled_hole = true;
            pk_install_decl(pk, d, rev);
        }
        pk->synced_decl_len++;
    }
    if (saw_filled_hole)
        pk_close_filled_hole_deps(&pk->ctx, t, rev);
    pk->synced_rev = rev;
}

static void pk_budget_begin(MgPkState *pk, MgCheck *c) {
    pk->ctx.S.exhausted = false;
    pk->ctx.S.work_used = 0u;
    if (c && c->budget) {
        if (!c->budget->work_limit) {
            pk->ctx.S.work_limit = UINT64_MAX;
            return;
        }
        uint64_t rem = c->budget->work_used < c->budget->work_limit
                           ? c->budget->work_limit - c->budget->work_used
                           : 1u;
        pk->ctx.S.work_limit = rem > (UINT64_MAX / 64u) ? UINT64_MAX : rem * 64u;
    } else {
        pk->ctx.S.work_limit = 0u;
    }
}

static void pk_budget_end(MgPkState *pk, MgCheck *c) {
    if (c && c->budget && pk->ctx.S.work_used) {
        uint64_t spent = pk->ctx.S.work_used;
        uint64_t charge = spent / 64u + (spent % 64u != 0u);
        if (!mg_budget_charge(c->budget, charge)) mg_fail(c, c->budget->stop, "paper work budget");
        else if (pk->ctx.S.exhausted) {
            c->budget->stop = MG_EXHAUSTED;
            mg_fail(c, MG_EXHAUSTED, "paper work budget");
        }
    }
    pk->ctx.S.work_limit = 0u;
}

static bool pk_start_review(MgPkState *pk, MgCheck *c, TbReadCut *cut) {
    mgp_Ctx *ctx = &pk->ctx;
    if (ctx->read_cut || ctx->active_map_reads || ctx->context || ctx->calls || ctx->strategy_scope ||
        !tb_read_cut_start(cut, mgp_admission_sources(ctx)))
        return mg_fail(c, MG_UNFINISHED, "paper proof source cut unavailable");
    cut->generation = ctx->admission_generation;
    return true;
}

static bool pk_end_review(MgPkState *pk, MgCheck *c, TbReadCut *cut, bool proved, TbTerm claim) {
    pk_budget_end(pk, c);
    if (c->status == MG_OK && !tb_read_cut_seal(cut))
        mg_fail(c, cut->failure == TB_CALL_RUN_STALE ? MG_CONFLICT : MG_UNFINISHED, "paper proof source cut changed");
    bool ok = c->status == MG_OK && proved && pk_review_receipts(pk, c, cut, claim);
    if (ok && !tb_read_cut_recheck(cut))
        ok = mg_fail(c, cut->failure == TB_CALL_RUN_STALE ? MG_CONFLICT : MG_UNFINISHED, "paper proof source cut changed");
    if (ok && !mg_budget_poll(c->budget)) ok = mg_fail(c, c->budget->stop, "paper proof review budget");
    tb_read_cut_free(cut);
    return ok;
}

static bool pk_check_closed_proof(MgPkState *pk, MgCheck *c, TbTerm prop, TbTerm proof) {
    TbReadCut cut = {.retain_strategy = true};
    if (!pk_start_review(pk, c, &cut)) return false;
    pk->ctx.read_cut = &cut;
    bool proved = tb_is_closed(&pk->ctx.S, prop) && tb_is_closed(&pk->ctx.S, proof) &&
        mgp_fn_ask_is_prop(&pk->ctx, TB_INT(0), prop) && mgp_fn_ask_checks_pf(&pk->ctx, TB_INT(0), proof, prop);
    pk->ctx.read_cut = NULL;
    return pk_end_review(pk, c, &cut, proved, prop);
}

static bool pk_collect_proof_support(MgPkState *pk, MgCheck *c, TbTerm proof, uint32_t filling,
                                     MgKnownDeps *out_deps) {
    mgp_Ctx *ctx = &pk->ctx;
    TbReadCut cut = {0};
    if (!pk_start_review(pk, c, &cut)) return false;
    TbTerm key = tb_mk1(&ctx->S, MGPK_TAG_PROOF_SUPPORT, TB_INT(0));
    pk_budget_begin(pk, c);
    cut.preparing = true;
    ctx->read_cut = &cut;
    mgp_col_pf_collect(ctx, key, proof);
    ctx->read_cut = NULL;
    cut.preparing = false;
    pk_budget_end(pk, c);
    if (c->status == MG_OK && !tb_read_cut_seal(&cut))
        mg_fail(c, cut.failure == TB_CALL_RUN_STALE ? MG_CONFLICT : MG_UNFINISHED, "paper support source cut changed");
    MgKnownDeps deps = {0};
    if (c->status == MG_OK && !pk_fill_deps(ctx, &cut, key, &deps))
        mg_fail(c, MG_NOMEM, "paper proof support");
    tb_read_cut_free(&cut);
    for (uint32_t i = 0; i < deps.hole_count && filling; ++i)
        if (deps.holes[i] == filling) mg_fail(c, MG_REFUSED, "cyclic hole fill");
    if (out_deps && c->status == MG_OK) *out_deps = deps;
    else mg_known_deps_free(&deps);
    return c->status == MG_OK;
}

static bool pk_name_withdrawn(MgEnv env, uint32_t name, uint8_t ns) {
    const MgTheory *t = env.theory;
    for (uint64_t i = 0u; i < t->decl_len; i++) {
        const MgDecl *d = t->decls[i];
        if (d->added_rev > env.rev) break;
        if (d->ns == ns && d->name == name && d->removed_rev <= env.rev) return true;
    }
    return false;
}

/* ── public API ───────────────────────────────────────────────────────── */

MgPkState *mg_pk_new(void) {
    MgPkState *pk = (MgPkState *)mg_sys_alloc(sizeof *pk);
    if (!pk) return NULL;
    memset(pk, 0, sizeof *pk);
    pthread_mutex_init(&pk->mu, NULL);
    return pk;
}

void mg_pk_free(MgPkState *pk) {
    if (!pk) return;
    if (pk->initialized) mgp_free(&pk->ctx);
    pthread_mutex_destroy(&pk->mu);
    mg_sys_free(pk);
}

MgPkState *mg_pk_for_theory(MgTheory *t) {
    if (!t) return NULL;
    pthread_mutex_lock(&g_pk_init_mu);
    if (!t->pk) t->pk = mg_pk_new();
    MgPkState *pk = t->pk;
    pthread_mutex_unlock(&g_pk_init_mu);
    return pk;
}

static MgStatus pk_admission_status(TbAdmissionStatus verdict) {
    switch (verdict) {
    case TB_ADMISSION_ADMITTED: return MG_OK;
    case TB_ADMISSION_REFUSED: return MG_REFUSED;
    case TB_ADMISSION_EXHAUSTED: return MG_EXHAUSTED;
    case TB_ADMISSION_STALE: return MG_CONFLICT;
    case TB_ADMISSION_UNAVAILABLE: return MG_UNFINISHED;
    case TB_ADMISSION_PREPARED: return MG_MALFORMED;
    }
    return MG_MALFORMED;
}

static MgStatus pk_item_deps(MgPkState *pk, MgCheck *c, const MgItem *item,
                             MgKnownDeps *out_deps, bool publish) {
    if (out_deps) memset(out_deps, 0, sizeof *out_deps);
    if (!pk || !c || !item || !c->env.theory) return MG_MALFORMED;
    if (c->status != MG_OK) return c->status;
    if (c->budget && !mg_budget_poll(c->budget))
        return mg_fail(c, c->budget->stop, "budget"), c->budget->stop;

    bool is_realize = false, id_ok = false;
    if (item->kind == MG_ITEM_DEFINITION && item->name && item->type && item->body) {
        const MgDecl *p = mg_env_lookup_quiet(c->env, item->name, MG_NS_TERM);
        if (p && p->kind == MG_DECL_PARAMETER && p->type == item->type) {
            is_realize = true;
            id_ok = mg_hash_names_definition(c, item->name, item->type, item->body);
            if (c->status != MG_OK) return c->status;
        }
    }

    pthread_mutex_lock(&pk->mu);
    pk_sync(pk, c->env);
    pk_budget_begin(pk, c);

    TbStore *S = &pk->ctx.S;
    PkBind b = {0};
    TbTerm sk = tb_int_checked(pk->step);
    TbTerm sn = tb_int_checked(pk->step + 1u);
    TbTerm name = pk_const(S, item->name), claim = TB_NONE;
    bool identity_installed = false, charged = false;
    bool had_gpa = false;
    MgStatus st = MG_OK;
    TbAdmissionStatus prepared = TB_ADMISSION_REFUSED;
    TbReadCut receipt = {.defer_publication = true};

    switch (item->kind) {
    case MG_ITEM_PARAMETER:
        if (!item->name || !item->type || pk_is_reserved(c->env.theory, item->name) ||
            pk_name_withdrawn(c->env, item->name, MG_NS_TERM)) {
            st = MG_REFUSED; break;
        }
        prepared = mgp_act_checked_adm_param(&pk->ctx, &receipt, sk, sn, name, pk_enc_tp(S, &b, item->type));
        break;

    case MG_ITEM_DEFINITION: {
        if (!item->name || !item->type || !item->body ||
            !mg_tm_protected(item->body) || pk_is_reserved(c->env.theory, item->name) ||
            pk_name_withdrawn(c->env, item->name, MG_NS_TERM)) {
            st = MG_REFUSED; break;
        }
        TbTerm et = pk_enc_tp(S, &b, item->type);
        TbTerm eb = pk_enc_tm(S, &b, item->body);
        if (is_realize) {
            pk_set_identity(&pk->idh, id_ok, name, et, eb);
            identity_installed = true;
            prepared = mgp_act_checked_adm_realize(&pk->ctx, &receipt, sk, sn, name, et, eb);
        } else {
            prepared = mgp_act_checked_adm_def(&pk->ctx, &receipt, sk, sn, name, et, eb);
        }
        break;
    }

    case MG_ITEM_KNOWN:
        if (!item->name || !item->prop || !mg_tm_protected(item->prop) ||
            pk_is_reserved(c->env.theory, item->name) ||
            pk_name_withdrawn(c->env, item->name, MG_NS_KNOWN)) {
            st = MG_REFUSED; break;
        }
        prepared = mgp_act_checked_adm_axiom(&pk->ctx, &receipt, sk, sn, name, pk_enc_tm(S, &b, item->prop));
        break;

    case MG_ITEM_HOLE:
        if (!item->name || !item->prop || !mg_tm_protected(item->prop) ||
            pk_is_reserved(c->env.theory, item->name) ||
            pk_name_withdrawn(c->env, item->name, MG_NS_KNOWN)) {
            st = MG_REFUSED; break;
        }
        prepared = mgp_act_checked_adm_hole(&pk->ctx, &receipt, sk, sn, name, pk_enc_tm(S, &b, item->prop));
        break;

    case MG_ITEM_THEOREM: {
        if (!item->name || !item->prop || !item->proof ||
            !mg_tm_protected(item->prop) || !item->proof->payload_protected ||
            pk_name_withdrawn(c->env, item->name, MG_NS_KNOWN)) {
            st = MG_MALFORMED; break;
        }
        if (pk_is_reserved(c->env.theory, item->name)) { st = MG_REFUSED; break; }
        TbTerm ep = pk_enc_tm(S, &b, item->prop);
        TbTerm epf = pk_enc_pf(S, &b, item->proof, &had_gpa);
        if (had_gpa || !ep || !epf) { st = MG_MALFORMED; break; }
        claim = ep;
        receipt.retain_strategy = true;
        prepared = mgp_act_checked_adm_thm(&pk->ctx, &receipt, sk, sn, name, ep, epf);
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
        TbTerm ep = pk_enc_tm(S, &b, h->prop);
        TbTerm epf = pk_enc_pf(S, &b, item->proof, &had_gpa);
        if (had_gpa || !ep || !epf) { st = MG_MALFORMED; break; }
        if (pk_check_closed_proof(pk, c, ep, epf) && pk_collect_proof_support(pk, c, epf, item->name, out_deps))
            prepared = TB_ADMISSION_ADMITTED;
        charged = true;
        break;
    }

    case MG_ITEM_CONJECTURE: {
        if (!item->prop || !mg_tm_protected(item->prop)) { st = MG_MALFORMED; break; }
        TbTerm ep = pk_enc_tm(S, &b, item->prop);
        if (ep && tb_is_closed(S, ep)) prepared = mgp_act_checked_adm_conj(&pk->ctx, &receipt, sk, sn, ep);
        break;
    }

    default:
        st = MG_MALFORMED;
        break;
    }

    if (!charged) pk_budget_end(pk, c);
    pk->ctx.S.work_limit = 0;
    if (c->status != MG_OK) st = c->status;
    if (st == MG_OK && prepared == TB_ADMISSION_PREPARED) {
        if (claim && !pk_review_receipts(pk, c, &receipt, claim)) st = c->status;
        else if (claim && !pk_fill_deps(&pk->ctx, &receipt, name, out_deps)) st = MG_NOMEM;
        else if (!mg_budget_poll(c->budget)) st = c->budget->stop;
        else if (publish) {
            if (c->env.rev != c->env.theory->rev || c->env.theory->closed) st = MG_CONFLICT;
            else if ((st = pk_admission_status(mgp_publish_cut(&pk->ctx, &receipt))) == MG_OK) {
                ++pk->step;
                if (item->kind != MG_ITEM_CONJECTURE) {
                    pk->has_pending = true;
                    pk->pending_name = item->name;
                    pk->pending_kind = item->kind;
                    pk->pending_base_rev = c->env.rev;
                }
            }
        }
    } else if (st == MG_OK) st = pk_admission_status(prepared);
    if (identity_installed) pk_set_identity(&pk->idh, false, TB_NONE, TB_NONE, TB_NONE);
    tb_read_cut_free(&receipt);
    pthread_mutex_unlock(&pk->mu);

    if (st != MG_OK) {
        mg_known_deps_free(out_deps);
        return mg_fail(c, st, "paper kernel refused item"), st;
    }
    return MG_OK;
}

MgStatus mg_pk_item_check_deps(MgPkState *pk, MgCheck *c, const MgItem *item, MgKnownDeps *out_deps) {
    return pk_item_deps(pk, c, item, out_deps, false);
}

MgStatus mg_pk_admit_item_deps(MgCheck *c, const MgItem *item, MgKnownDeps *out_deps) {
    MgPkState *pk = mg_pk_for_theory(c->env.theory);
    if (!pk) return mg_fail(c, MG_NOMEM, "paper kernel state"), c->status;
    return pk_item_deps(pk, c, item, out_deps, true);
}

MgStatus mg_pk_check_theorem_proof_deps(MgPkState *pk, MgCheck *c,
                                        MgTm *claim, MgPf *proof,
                                        MgKnownDeps *out_deps) {
    if (out_deps) memset(out_deps, 0, sizeof *out_deps);
    if (!pk || !c || !claim || !proof || !c->env.theory) return MG_MALFORMED;
    if (!mg_tm_protected(claim) || !proof->payload_protected)
        return mg_fail(c, MG_MALFORMED, "outside protected fragment"), MG_MALFORMED;

    pthread_mutex_lock(&pk->mu);
    pk_sync(pk, c->env);
    pk_budget_begin(pk, c);

    TbStore *S = &pk->ctx.S;
    PkBind b = {0};
    bool had_gpa = false;
    TbTerm ep = pk_enc_tm(S, &b, claim);
    TbTerm epf = pk_enc_pf(S, &b, proof, &had_gpa);
    bool ok = !had_gpa && ep && epf && pk_check_closed_proof(pk, c, ep, epf);
    if (ok && out_deps) ok = pk_collect_proof_support(pk, c, epf, 0, out_deps);
    pk->ctx.S.work_limit = 0;
    pthread_mutex_unlock(&pk->mu);

    if (c->status != MG_OK) { mg_known_deps_free(out_deps); return c->status; }
    if (had_gpa) return mg_fail(c, MG_MALFORMED, "gpa unsupported"), MG_MALFORMED;
    if (!ok) return mg_fail(c, MG_REFUSED, "paper kernel refused proof"), MG_REFUSED;
    return MG_OK;
}

MgStatus mg_pk_known_meta(MgPkState *pk, MgCheck *c, uint32_t name,
                          MgKnownAuth *out_auth, MgKnownDeps *out_deps) {
    if (out_deps) memset(out_deps, 0, sizeof *out_deps);
    if (!pk || !c || !c->env.theory || !name) {
        if (c) mg_fail(c, MG_REFUSED, "unknown known");
        return MG_REFUSED;
    }

    pthread_mutex_lock(&pk->mu);
    pk_sync(pk, c->env);
    TbTerm cid = pk_const(&pk->ctx.S, name);
    TbTerm auth = tb_map_get(&pk->ctx.map_known_auth, cid);
    if (auth == TB_NONE) {
        pthread_mutex_unlock(&pk->mu);
        mg_fail(c, MG_REFUSED, "unknown known");
        return MG_REFUSED;
    }
    if (out_auth) {
        if (auth == mgp_SYM_axiom_6) *out_auth = MG_AUTH_AXIOM;
        else if (auth == mgp_SYM_hole_7) *out_auth = MG_AUTH_HOLE;
        else *out_auth = MG_AUTH_THM;
    }
    bool ok = pk_fill_deps(&pk->ctx, NULL, cid, out_deps);
    pthread_mutex_unlock(&pk->mu);
    return ok ? MG_OK : MG_NOMEM;
}

MgStatus mg_pk_conv_typed(MgPkState *pk, MgCheck *c, MgTm *a, MgTm *b, bool *equal) {
    if (!pk || !c || !a || !b || !equal) return MG_MALFORMED;
    pthread_mutex_lock(&pk->mu);
    pk_sync(pk, c->env);
    pk_budget_begin(pk, c);
    PkBind bnd = {0};
    TbTerm ea = pk_enc_tm(&pk->ctx.S, &bnd, a);
    TbTerm eb = pk_enc_tm(&pk->ctx.S, &bnd, b);
    TbTerm res = (ea && eb) ? mgp_fn_compare(&pk->ctx, ea, eb) : TB_NONE;
    pk_budget_end(pk, c);
    bool exh = pk->ctx.S.exhausted;
    pthread_mutex_unlock(&pk->mu);
    if (exh) return MG_EXHAUSTED;
    if (res == mgp_SYM_yes_2) { *equal = true; return MG_OK; }
    if (res == mgp_SYM_no_3) { *equal = false; return MG_OK; }
    *equal = false;
    return MG_OK;
}

MgStatus mg_pk_review_proposition(MgCheck *c, MgTm *a, MgTm *b, bool *equal) {
    if (!c || !equal || !c->env.theory) return MG_MALFORMED;
    *equal = false;
    if (c->status != MG_OK) return c->status;
    if (!a || !b || a->fv || b->fv || a->ftv || b->ftv)
        return mg_fail(c, MG_MALFORMED, "expected closed paper propositions"), c->status;
    MgPkState *pk = mg_pk_for_theory(c->env.theory);
    if (!pk) return mg_fail(c, MG_NOMEM, "paper kernel state"), c->status;
    pthread_mutex_lock(&pk->mu);
    pk_sync(pk, c->env);
    pk_budget_begin(pk, c);
    TbStore *s = &pk->ctx.S;
    PkBind scope = {0};
    TbTerm left = pk_enc_tm(s, &scope, a), right = pk_enc_tm(s, &scope, b);
    TbReadCut cut = {.retain_strategy = true};
    if (left && right && pk_start_review(pk, c, &cut)) {
        pk->ctx.read_cut = &cut;
        TbTerm verdict = mgp_fn_compare(&pk->ctx, left, right);
        pk->ctx.read_cut = NULL;
        *equal = pk_end_review(pk, c, &cut, verdict == mgp_SYM_yes_2, right);
        if (c->status == MG_OK && verdict != mgp_SYM_yes_2 && verdict != mgp_SYM_no_3)
            mg_fail(c, MG_UNFINISHED, "paper comparison returned no verdict");
    } else {
        pk->ctx.S.work_limit = 0;
        if (c->status == MG_OK) mg_fail(c, MG_UNFINISHED, "could not encode paper propositions");
    }
    pthread_mutex_unlock(&pk->mu);
    return c->status;
}

MgTp *mg_pk_infer(MgPkState *pk, MgCheck *c, uint32_t depth, MgTpList *terms, MgTm *m) {
    if (!pk || !c || !m || !c->env.theory) return NULL;
    pthread_mutex_lock(&pk->mu);
    pk_sync(pk, c->env);
    pk_budget_begin(pk, c);
    PkBind bnd = {0};
    PkEnv env;
    bool eok = pk_build_env(&pk->ctx.S, &bnd, depth, terms, NULL, &env);
    TbTerm em = eok ? pk_enc_tm(&pk->ctx.S, &bnd, m) : TB_NONE;
    TbTerm rt = TB_NONE;
    if (em && tb_is_closed(&pk->ctx.S, em)) {
        TbTerm saved = pk->ctx.context;
        pk->ctx.context = env.context;
        rt = pk_has_type_first(&pk->ctx, env.depth, em);
        pk->ctx.context = saved;
    }
    MgTp *out = rt ? pk_dec_tp(&pk->ctx.S, &c->env.theory->store, &bnd, rt) : NULL;
    pk_budget_end(pk, c);
    pthread_mutex_unlock(&pk->mu);
    if (!out && c->status == MG_OK) mg_fail(c, MG_REFUSED, "paper infer refused");
    return out;
}

bool mg_pk_isprop(MgPkState *pk, MgCheck *c, uint32_t depth, MgTpList *terms, MgTm *m) {
    if (!pk || !c || !m || !c->env.theory) return false;
    pthread_mutex_lock(&pk->mu);
    pk_sync(pk, c->env);
    pk_budget_begin(pk, c);
    PkBind bnd = {0};
    PkEnv env;
    bool eok = pk_build_env(&pk->ctx.S, &bnd, depth, terms, NULL, &env);
    TbTerm em = eok ? pk_enc_tm(&pk->ctx.S, &bnd, m) : TB_NONE;
    bool ok = false;
    if (em && tb_is_closed(&pk->ctx.S, em)) {
        TbTerm saved = pk->ctx.context;
        pk->ctx.context = env.context;
        ok = mgp_fn_ask_is_prop(&pk->ctx, env.depth, em);
        pk->ctx.context = saved;
    }
    pk_budget_end(pk, c);
    pthread_mutex_unlock(&pk->mu);
    if (!ok && c->status == MG_OK) mg_fail(c, MG_REFUSED, "paper isprop refused");
    return ok;
}

MgStatus mg_pk_infer_proof(MgPkState *pk, MgCheck *c, MgCtx *ctx, MgPf *proof, MgTm **out_prop) {
    if (!pk || !c || !ctx || !proof || !out_prop || !c->env.theory) return MG_MALFORMED;
    *out_prop = NULL;
    if (!mg_ctx_formed(c, ctx)) return c->status;
    pthread_mutex_lock(&pk->mu);
    pk_sync(pk, c->env);
    pk_budget_begin(pk, c);
    PkBind bnd = {0};
    PkEnv env;
    bool had_gpa = false;
    bool eok = pk_build_env(&pk->ctx.S, &bnd, ctx->depth, ctx->terms, ctx->hyps, &env);
    TbTerm epf = eok ? pk_enc_pf(&pk->ctx.S, &bnd, proof, &had_gpa) : TB_NONE;
    TbTerm rp = TB_NONE;
    if (!had_gpa && epf && tb_is_closed(&pk->ctx.S, epf)) {
        TbTerm saved = pk->ctx.context;
        pk->ctx.context = env.context;
        rp = mgp_fn_ask_proves(&pk->ctx, env.depth, epf);
        pk->ctx.context = saved;
    }
    MgTm *out = rp ? pk_dec_tm(&pk->ctx.S, &c->env.theory->store, &bnd, rp) : NULL;
    pk_budget_end(pk, c);
    bool exh = pk->ctx.S.exhausted;
    pthread_mutex_unlock(&pk->mu);
    if (exh) return MG_EXHAUSTED;
    if (had_gpa) return mg_fail(c, MG_MALFORMED, "gpa unsupported"), MG_MALFORMED;
    if (!out) return mg_fail(c, MG_REFUSED, "paper proof infer refused"), MG_REFUSED;
    *out_prop = out;
    return MG_OK;
}
