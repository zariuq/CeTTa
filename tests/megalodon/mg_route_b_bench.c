/*
 * mg_route_b_bench.c - Verification and benchmark harness for Route B:
 * the 293-rule binder-native Megalodon kernel (native.tcalc verbatim [69 rules]
 * + tests/megalodon/megalodon_binder_kernel.tcalc [224 rules]) compiled directly
 * to C11 by `rulec --tcalc-binder`.
 *
 * Verifies:
 *   1. 23 Megalodon kernel controls: 1-19, 26-28 (matching mg_binder_bench.c),
 *      plus control 29 (realize-after-compare memo-epoch invalidation check).
 *   2. All 8 real .mg files (53 theorems, 149 decls + 24 assoc) in live session
 *      mode with exact verdict parity AND exact sorted transitive (axioms, holes)
 *      dependency parity against mg_compiled_kernel.
 *   3. Selective memoization ablation across all 6 memo tables (none, individual,
 *      whnf+compare, all 6) with exact hit/miss rates, median over N fresh sessions.
 *   4. Independent checked-binder verification when built with -DRC_CHECK_BINDERS.
 */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include "mg_binder_gen.h"
#include "mg_compiled_kernel.h"
#include "mg_core.h"
#include "mg_elab.h"
#include "mg_library.h"
#include "mg_run.h"

#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static inline uint64_t rb_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

/* ── helper tags for host-injected constants & out-of-scope markers ───── */
#define HOST_TAG_OUT ((uint16_t)1000u)
#define HOST_TAG_C   ((uint16_t)1001u)
#define HOST_TAG_I   ((uint16_t)1002u)

static inline TbTerm mk_fv_i(TbStore *S, uint32_t i) {
    return tb_mk1(S, mgb_TAG_fv_1, tb_mk1(S, HOST_TAG_I, tb_int_checked(i)));
}
static inline TbTerm mk_const_id(TbStore *S, uint32_t id) {
    return tb_mk1(S, HOST_TAG_C, tb_int_checked(id));
}
static inline uint32_t dec_const_id(const TbStore *S, TbTerm t) {
    if (!TB_IS_NODE(t) || S->nodes[t].tag != HOST_TAG_C) return 0u;
    return TB_INT_VAL(S->nodes[t].k[0]);
}
static inline TbTerm mk_out(TbStore *S, uint32_t kind, uint32_t idx) {
    return tb_mk1(S, mgb_TAG_fv_1, tb_mk2(S, HOST_TAG_OUT, TB_INT(kind), tb_int_checked(idx)));
}

static inline TbTerm mk_prop(TbStore *S) {
    return tb_mk_ap0(S, mgb_TAG_AP_Prop_0, TB_SYM_VAL(mgb_SYM_STR_Prop_22));
}
static inline TbTerm mk_base(TbStore *S, uint32_t i) {
    return tb_mk_ap1(S, mgb_TAG_AP_Base_1, TB_SYM_VAL(mgb_SYM_STR_Base_23), mk_fv_i(S, i));
}
static inline TbTerm mk_arr(TbStore *S, TbTerm a, TbTerm b) {
    return tb_mk_ap2(S, mgb_TAG_AP_Arr_2, TB_SYM_VAL(mgb_SYM_STR_Arr_24), a, b);
}
static inline TbTerm mk_forall(TbStore *S, TbTerm lam_body) {
    return tb_mk_ap1(S, mgb_TAG_AP_Forall_1, TB_SYM_VAL(mgb_SYM_STR_Forall_25), tb_mk_lam(S, lam_body));
}
static inline TbTerm mk_named(TbStore *S, TbTerm cid) {
    return tb_mk_ap1(S, mgb_TAG_AP_Named_1, TB_SYM_VAL(mgb_SYM_STR_Named_16), cid);
}
static inline TbTerm mk_prim(TbStore *S, uint32_t i) {
    return tb_mk_ap1(S, mgb_TAG_AP_Prim_1, TB_SYM_VAL(mgb_SYM_STR_Prim_17), mk_fv_i(S, i));
}
static inline TbTerm mk_app(TbStore *S, TbTerm f, TbTerm x) {
    return tb_mk_ap2(S, mgb_TAG_AP_App_2, TB_SYM_VAL(mgb_SYM_STR_App_5), f, x);
}
static inline TbTerm mk_lam(TbStore *S, TbTerm tp, TbTerm body) {
    return tb_mk_ap2(S, mgb_TAG_AP_Lam_2, TB_SYM_VAL(mgb_SYM_STR_Lam_6), tp, tb_mk_lam(S, body));
}
static inline TbTerm mk_imp(TbStore *S, TbTerm p, TbTerm q) {
    return tb_mk_ap2(S, mgb_TAG_AP_Imp_2, TB_SYM_VAL(mgb_SYM_STR_Imp_1), p, q);
}
static inline TbTerm mk_all(TbStore *S, TbTerm tp, TbTerm body) {
    return tb_mk_ap2(S, mgb_TAG_AP_All_2, TB_SYM_VAL(mgb_SYM_STR_All_2), tp, tb_mk_lam(S, body));
}
static inline TbTerm mk_tapp(TbStore *S, TbTerm f, TbTerm tp) {
    return tb_mk_ap2(S, mgb_TAG_AP_TypeApp_2, TB_SYM_VAL(mgb_SYM_STR_TypeApp_8), f, tp);
}
static inline TbTerm mk_tlam(TbStore *S, TbTerm body) {
    return tb_mk_ap1(S, mgb_TAG_AP_TypeLam_1, TB_SYM_VAL(mgb_SYM_STR_TypeLam_9), tb_mk_lam(S, body));
}
static inline TbTerm mk_tall(TbStore *S, TbTerm body) {
    return tb_mk_ap1(S, mgb_TAG_AP_TypeAll_1, TB_SYM_VAL(mgb_SYM_STR_TypeAll_3), tb_mk_lam(S, body));
}
static inline TbTerm mk_pf2(TbStore *S, TbTerm k, TbTerm a) {
    return tb_mk2(S, mgb_TAG_pf_2, k, a);
}
static inline TbTerm mk_pf3(TbStore *S, TbTerm k, TbTerm a, TbTerm b) {
    return tb_mk3(S, mgb_TAG_pf_3, k, a, b);
}

/* ── 3-sort de Bruijn -> unified native lam encoder ───────────────────── */
enum { BK_TP = 1, BK_TM = 2, BK_HYP = 3 };

typedef struct {
    uint8_t kind[512];
    uint32_t len;
} BindStack;

static inline void bs_push(BindStack *bs, uint8_t k) {
    if (bs->len >= 512u) abort();
    bs->kind[bs->len++] = k;
}
static inline void bs_pop(BindStack *bs) { bs->len--; }

static TbTerm bs_lookup(TbStore *S, const BindStack *bs, uint8_t k, uint32_t idx) {
    uint32_t seen = 0u;
    for (uint32_t d = 0u; d < bs->len; d++) {
        if (bs->kind[bs->len - 1u - d] == k) {
            if (seen == idx) return TB_BVAR(d);
            seen++;
        }
    }
    return mk_out(S, k, idx - seen);
}

static TbTerm enc_tp(TbStore *S, BindStack *bs, const MgTp *tp) {
    switch (tp->tag) {
    case MG_TP_VAR:  return bs_lookup(S, bs, BK_TP, tp->n);
    case MG_TP_PROP: return mk_prop(S);
    case MG_TP_BASE: return mk_base(S, tp->n);
    case MG_TP_ARR: {
        TbTerm a = enc_tp(S, bs, tp->a);
        TbTerm b = enc_tp(S, bs, tp->b);
        return mk_arr(S, a, b);
    }
    case MG_TP_ALL: {
        bs_push(bs, BK_TP);
        TbTerm body = enc_tp(S, bs, tp->a);
        bs_pop(bs);
        return mk_forall(S, body);
    }
    default: abort();
    }
}

static TbTerm enc_tm(TbStore *S, BindStack *bs, const MgTm *m) {
    switch (m->tag) {
    case MG_TM_DB:   return bs_lookup(S, bs, BK_TM, m->n);
    case MG_TM_NAME: return mk_named(S, mk_const_id(S, m->n));
    case MG_TM_PRIM: return mk_prim(S, m->n);
    case MG_TM_AP: {
        TbTerm f = enc_tm(S, bs, m->f);
        TbTerm x = enc_tm(S, bs, m->x);
        return mk_app(S, f, x);
    }
    case MG_TM_LAM: {
        TbTerm a = enc_tp(S, bs, m->tp);
        bs_push(bs, BK_TM);
        TbTerm body = enc_tm(S, bs, m->f);
        bs_pop(bs);
        return mk_lam(S, a, body);
    }
    case MG_TM_IMP: {
        TbTerm p = enc_tm(S, bs, m->f);
        TbTerm q = enc_tm(S, bs, m->x);
        return mk_imp(S, p, q);
    }
    case MG_TM_ALL: {
        TbTerm a = enc_tp(S, bs, m->tp);
        bs_push(bs, BK_TM);
        TbTerm body = enc_tm(S, bs, m->f);
        bs_pop(bs);
        return mk_all(S, a, body);
    }
    case MG_TM_TAP: {
        TbTerm f = enc_tm(S, bs, m->f);
        TbTerm a = enc_tp(S, bs, m->tp);
        return mk_tapp(S, f, a);
    }
    case MG_TM_TLAM: {
        bs_push(bs, BK_TP);
        TbTerm body = enc_tm(S, bs, m->f);
        bs_pop(bs);
        return mk_tlam(S, body);
    }
    case MG_TM_TALL: {
        bs_push(bs, BK_TP);
        TbTerm body = enc_tm(S, bs, m->f);
        bs_pop(bs);
        return mk_tall(S, body);
    }
    default: abort();
    }
}

static TbTerm enc_pf(TbStore *S, BindStack *bs, const MgPf *p) {
    switch (p->tag) {
    case MG_PF_HYP:   return mk_pf2(S, mgb_SYM_STR_Hyp_29, bs_lookup(S, bs, BK_HYP, p->n));
    case MG_PF_KNOWN: return mk_pf2(S, mgb_SYM_STR_Known_30, mk_const_id(S, p->n));
    case MG_PF_TMAP: {
        TbTerm pf = enc_pf(S, bs, p->p);
        TbTerm tm = enc_tm(S, bs, p->t);
        return mk_pf3(S, mgb_SYM_STR_TermApp_31, pf, tm);
    }
    case MG_PF_PFAP: {
        TbTerm pf = enc_pf(S, bs, p->p);
        TbTerm qf = enc_pf(S, bs, p->q);
        return mk_pf3(S, mgb_SYM_STR_ProofApp_32, pf, qf);
    }
    case MG_PF_PLAM: {
        TbTerm pr = enc_tm(S, bs, p->t);
        bs_push(bs, BK_HYP);
        TbTerm body = enc_pf(S, bs, p->p);
        bs_pop(bs);
        return mk_pf3(S, mgb_SYM_STR_ProofLam_28, pr, tb_mk_lam(S, body));
    }
    case MG_PF_TLAM: {
        TbTerm tp = enc_tp(S, bs, p->tp);
        bs_push(bs, BK_TM);
        TbTerm body = enc_pf(S, bs, p->p);
        bs_pop(bs);
        return mk_pf3(S, mgb_SYM_STR_TermLam_27, tp, tb_mk_lam(S, body));
    }
    case MG_PF_TPAP: {
        TbTerm pf = enc_pf(S, bs, p->p);
        TbTerm tp = enc_tp(S, bs, p->tp);
        return mk_pf3(S, mgb_SYM_STR_TypeApp_8, pf, tp);
    }
    case MG_PF_TPLAM: {
        bs_push(bs, BK_TP);
        TbTerm body = enc_pf(S, bs, p->p);
        bs_pop(bs);
        return mk_pf2(S, mgb_SYM_STR_TypeLam_9, tb_mk_lam(S, body));
    }
    default: abort();
    }
}

/* ── host identity relation ───────────────────────────────────────────── */
typedef struct {
    bool active;
    TbTerm name, tp, body;
} IdHook;

static bool host_identity(void *ud, TbTerm n, TbTerm tp, TbTerm body) {
    const IdHook *h = (const IdHook *)ud;
    return h && h->active && h->name == n && h->tp == tp && h->body == body;
}

static int cmp_u32(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

static bool rel_matches(const TbStore *S, const TbRelMap *rm, TbTerm key,
                        const uint32_t *exp, uint32_t nexp) {
    const TbList *l = tb_relmap_get(rm, key);
    uint32_t got = l ? l->len : 0u;
    if (got != nexp) return false;
    if (got == 0u) return true;
    uint32_t tmp_s[64];
    uint32_t *tmp = got <= 64u ? tmp_s : malloc(got * sizeof(uint32_t));
    for (uint32_t i = 0; i < got; i++) tmp[i] = dec_const_id(S, l->items[i]);
    if (got > 1u) qsort(tmp, got, sizeof(uint32_t), cmp_u32);
    bool ok = true;
    for (uint32_t i = 0; i < got; i++) if (tmp[i] != exp[i]) { ok = false; break; }
    if (tmp != tmp_s) free(tmp);
    return ok;
}

/* ── 23 Megalodon kernel controls (1-19, 26-28 + 29 epoch invalidation) ─ */

static bool run_controls(uint64_t *out_checked_steps) {
    printf("\n=== Route B (compiled binder kernel%s): 23 Megalodon Kernel Controls ===\n",
#ifdef RC_CHECK_BINDERS
           " + RC_CHECK_BINDERS"
#else
           ""
#endif
    );
    int pass = 0, total = 0;
    uint64_t chk_steps = 0;

#define BEGIN_CASE() \
    mgb_Ctx ctx; mgb_init(&ctx, 512u); \
    IdHook idh = {0}; ctx.host_ud = &idh; ctx.rel_identity = host_identity; \
    TbStore *S = &ctx.S; \
    TbTerm t_prop = mk_prop(S); \
    TbTerm t_set  = mk_base(S, 0); \
    TbTerm t_ss   = mk_arr(S, t_set, t_set); \
    TbTerm t_sss  = mk_arr(S, t_set, t_ss); \
    TbTerm t_poly = mk_forall(S, mk_arr(S, TB_BVAR(0), TB_BVAR(0))); \
    TbTerm t_pred = mk_arr(S, t_ss, t_prop); \
    TbTerm c1 = mk_const_id(S, 1), c2 = mk_const_id(S, 2), c3 = mk_const_id(S, 3); \
    TbTerm nm1 = mk_named(S, c1), nm2 = mk_named(S, c2); \
    TbTerm b0 = TB_BVAR(0), b1 = TB_BVAR(1); \
    TbTerm s0 = TB_INT(0), s1 = TB_INT(1), s2 = TB_INT(2), s3 = TB_INT(3); \
    TbTerm prop_id = mk_all(S, t_prop, mk_imp(S, b0, b0)); \
    TbTerm pf_id   = mk_pf3(S, mgb_SYM_STR_TermLam_27, t_prop, \
                       tb_mk_lam(S, mk_pf3(S, mgb_SYM_STR_ProofLam_28, b0, \
                         tb_mk_lam(S, mk_pf2(S, mgb_SYM_STR_Hyp_29, b0))))); \
    TbTerm prop_pq = mk_all(S, t_prop, mk_all(S, t_prop, mk_imp(S, b1, b0))); \
    TbTerm pf_pq_wrong = mk_pf3(S, mgb_SYM_STR_TermLam_27, t_prop, \
                           tb_mk_lam(S, mk_pf3(S, mgb_SYM_STR_TermLam_27, t_prop, \
                             tb_mk_lam(S, mk_pf3(S, mgb_SYM_STR_ProofLam_28, b1, \
                               tb_mk_lam(S, mk_pf2(S, mgb_SYM_STR_Hyp_29, b0))))))); \
    (void)t_sss; (void)t_poly; (void)t_pred; (void)c2; (void)c3; (void)nm1; (void)nm2; \
    (void)s2; (void)s3; (void)prop_id; (void)pf_id; (void)prop_pq; (void)pf_pq_wrong;

#define END_CASE(label, got_ok, want_ok) \
    total++; \
    if ((bool)(got_ok) == (bool)(want_ok)) { pass++; printf("  PASS  %s\n", (label)); } \
    else { printf("  FAIL  %s (got=%s want=%s)\n", (label), (got_ok) ? "ACCEPT" : "REFUSE", (want_ok) ? "ACCEPT" : "REFUSE"); } \
    chk_steps += ctx.S.checked_binder_steps; \
    mgb_free(&ctx);

    { BEGIN_CASE();
      bool ok = mgb_act_adm_thm(&ctx, s0, s1, c1, prop_pq, pf_pq_wrong);
      END_CASE("1. NEG wrong proof (P -> Q proved by H:P)", ok, false); }

    { BEGIN_CASE();
      TbTerm pf_bad = mk_pf3(S, mgb_SYM_STR_TermLam_27, t_prop,
                        tb_mk_lam(S, mk_pf3(S, mgb_SYM_STR_ProofLam_28, b0,
                          tb_mk_lam(S, mk_pf2(S, mgb_SYM_STR_Hyp_29, mk_out(S, BK_HYP, 0))))));
      bool ok = mgb_act_adm_thm(&ctx, s0, s1, c1, prop_id, pf_bad);
      END_CASE("2. NEG out-of-scope hypothesis index", ok, false); }

    { BEGIN_CASE();
      tb_map_put(&ctx.map_sel_param, c1, t_set);
      bool ok = mgb_act_adm_param(&ctx, s0, s1, c1, t_set) &&
                mgb_act_adm_thm(&ctx, s1, s2, c2, prop_id, pf_id) &&
                mgb_act_adm_thm(&ctx, s2, s3, c3, mk_imp(S, nm1, nm1),
                  mk_pf3(S, mgb_SYM_STR_TermApp_31, mk_pf2(S, mgb_SYM_STR_Known_30, c2), nm1));
      END_CASE("3. NEG ill-typed TermApp (set passed to forall P:prop)", ok, false); }

    { BEGIN_CASE();
      tb_map_put(&ctx.map_sel_param, c1, t_set);
      bool ok = mgb_act_adm_param(&ctx, s0, s1, c1, t_set) &&
                mgb_act_adm_thm(&ctx, s1, s2, c2, nm1, pf_id);
      END_CASE("4. NEG non-proposition claim in adm-thm", ok, false); }

    { BEGIN_CASE();
      tb_map_put(&ctx.map_sel_param, c1, t_set);
      tb_map_put(&ctx.map_sel_known, c2, nm1);
      bool ok = mgb_act_adm_param(&ctx, s0, s1, c1, t_set) &&
                mgb_act_adm_axiom(&ctx, s1, s2, c2, nm1);
      END_CASE("5. NEG non-proposition claim in adm-axiom", ok, false); }

    { BEGIN_CASE();
      tb_map_put(&ctx.map_sel_param, c1, t_set);
      bool ok = mgb_act_adm_param(&ctx, s0, s1, c1, t_set) &&
                mgb_act_adm_def(&ctx, s1, s2, c2, t_set, mk_app(S, mk_lam(S, t_set, b0), nm1));
      END_CASE("6. NEG beta-redex in definition body", ok, false); }

    { BEGIN_CASE();
      tb_map_put(&ctx.map_sel_param, c1, t_ss);
      bool ok = mgb_act_adm_param(&ctx, s0, s1, c1, t_ss) &&
                mgb_act_adm_def(&ctx, s1, s2, c2, t_ss, mk_lam(S, t_set, mk_app(S, nm1, b0)));
      END_CASE("7. NEG eta-redex in definition body (fun x => F x)", ok, false); }

    { BEGIN_CASE();
      tb_map_put(&ctx.map_sel_param, c1, t_sss);
      bool ok = mgb_act_adm_param(&ctx, s0, s1, c1, t_sss) &&
                mgb_act_adm_def(&ctx, s1, s2, c2, t_ss, mk_lam(S, t_set, mk_app(S, mk_app(S, nm1, b0), b0)));
      END_CASE("8. POS non-eta lambda in def body (fun x => G x x)", ok, true); }

    { BEGIN_CASE();
      tb_map_put(&ctx.map_sel_param, c1, t_set);
      bool ok = mgb_act_adm_param(&ctx, s0, s1, c1, t_set) &&
                mgb_act_adm_param(&ctx, s1, s2, c1, t_set);
      END_CASE("9. NEG duplicate term name", ok, false); }

    { BEGIN_CASE();
      bool ok = mgb_act_adm_thm(&ctx, s0, s1, c1, prop_id, pf_id) &&
                mgb_act_adm_thm(&ctx, s1, s2, c1, prop_id, pf_id);
      END_CASE("10. NEG duplicate known name", ok, false); }

    { BEGIN_CASE();
      bool ok = mgb_act_adm_param(&ctx, s0, s1, c1, t_set);
      END_CASE("11. NEG unauthorized parameter (no sel-param)", ok, false); }

    { BEGIN_CASE();
      bool ok = mgb_act_adm_axiom(&ctx, s0, s1, c1, prop_id);
      END_CASE("12. NEG unauthorized axiom (no sel-known)", ok, false); }

    { BEGIN_CASE();
      tb_map_put(&ctx.map_sel_param, c1, t_set);
      idh = (IdHook){true, c1, t_set, nm1};
      bool ok = mgb_act_adm_param(&ctx, s0, s1, c1, t_set) &&
                mgb_act_adm_realize(&ctx, s1, s2, c1, t_set, nm1);
      /* Verify atomic rollback: entry[c1] still none! */
      if (tb_map_get(&ctx.map_entry, nm1) != mgb_SYM_none_15) ok = true;
      END_CASE("13. NEG direct cyclic realization (c1 := c1, atomic)", ok, false); }

    { BEGIN_CASE();
      tb_map_put(&ctx.map_sel_param, c1, t_set);
      idh = (IdHook){true, c1, t_set, nm2};
      bool ok = mgb_act_adm_param(&ctx, s0, s1, c1, t_set) &&
                mgb_act_adm_def(&ctx, s1, s2, c2, t_set, nm1) &&
                mgb_act_adm_realize(&ctx, s2, s3, c1, t_set, nm2);
      if (tb_map_get(&ctx.map_entry, nm1) != mgb_SYM_none_15) ok = true;
      END_CASE("14. NEG indirect cyclic realization (c2:=c1, c1:=c2, atomic)", ok, false); }

    { BEGIN_CASE();
      tb_map_put(&ctx.map_sel_param, c1, t_prop);
      idh = (IdHook){true, c1, t_prop, prop_id};
      bool ok = mgb_act_adm_param(&ctx, s0, s1, c1, t_prop) &&
                mgb_act_adm_realize(&ctx, s1, s2, c1, t_prop, prop_id) &&
                mgb_act_adm_thm(&ctx, s2, s3, c2, nm1, pf_id);
      END_CASE("15. POS acyclic realization + theorem unfolding c1", ok, true); }

    { BEGIN_CASE();
      TbTerm inner = mk_app(S, mk_lam(S, t_prop, nm1), b0);
      TbTerm bad_prop = mk_all(S, t_prop, mk_app(S, mk_tapp(S, inner, t_prop), b0));
      tb_map_put(&ctx.map_sel_param, c1, t_poly);
      tb_map_put(&ctx.map_sel_known, c2, bad_prop);
      bool ok = mgb_act_adm_param(&ctx, s0, s1, c1, t_poly) &&
                mgb_act_adm_axiom(&ctx, s1, s2, c2, bad_prop);
      END_CASE("16. NEG unprotected TypeApp mentioning term var (strip-m)", ok, false); }

    { BEGIN_CASE();
      TbTerm claim17 = mk_all(S, t_prop, mk_tall(S, prop_id));
      TbTerm pf17 = mk_pf3(S, mgb_SYM_STR_TermLam_27, t_prop,
                      tb_mk_lam(S, mk_pf2(S, mgb_SYM_STR_TypeLam_9, tb_mk_lam(S, pf_id))));
      bool ok = mgb_act_adm_thm(&ctx, s0, s1, c1, claim17, pf17);
      END_CASE("17. NEG Pf.typeLam under Pf.termLam (non-pure type ctx)", ok, false); }

    { BEGIN_CASE();
      TbTerm p_body = mk_all(S, t_set,
                        mk_all(S, mk_arr(S, t_set, t_prop),
                          mk_imp(S, mk_app(S, b0, b1), mk_app(S, b0, b1))));
      TbTerm pf_tlam = mk_pf2(S, mgb_SYM_STR_TypeLam_9,
                         tb_mk_lam(S, mk_pf3(S, mgb_SYM_STR_TermLam_27, b0,
                           tb_mk_lam(S, mk_pf3(S, mgb_SYM_STR_TermLam_27, mk_arr(S, b1, t_prop),
                             tb_mk_lam(S, mk_pf3(S, mgb_SYM_STR_ProofLam_28, mk_app(S, b0, b1),
                               tb_mk_lam(S, mk_pf2(S, mgb_SYM_STR_Hyp_29, b0)))))))));
      TbTerm pf_redex = mk_pf3(S, mgb_SYM_STR_TypeApp_8, pf_tlam, t_set);
      bool ok = mgb_act_adm_thm(&ctx, s0, s1, c1, p_body, pf_redex);
      END_CASE("18. POS polymorphic TypeApp (TypeLam ...) proof redex (@text)", ok, true); }

    { BEGIN_CASE();
      TbTerm pf_bad = mk_pf3(S, mgb_SYM_STR_TermLam_27, t_prop,
                        tb_mk_lam(S, mk_pf3(S, mgb_SYM_STR_TermApp_31,
                          mk_pf3(S, mgb_SYM_STR_TermLam_27, t_prop,
                            tb_mk_lam(S, mk_pf3(S, mgb_SYM_STR_TermLam_27, t_prop,
                              tb_mk_lam(S, mk_pf3(S, mgb_SYM_STR_ProofLam_28, b1,
                                tb_mk_lam(S, mk_pf2(S, mgb_SYM_STR_Hyp_29, b0))))))), b0)));
      bool ok = mgb_act_adm_thm(&ctx, s0, s1, c1, prop_pq, pf_bad);
      END_CASE("19. NEG ill-typed TermApp (TermLam ...) proof redex", ok, false); }

    { BEGIN_CASE();
      bool ok = mgb_act_adm_def(&ctx, s0, s1, c1, t_set, b0);
      END_CASE("26. NEG loose de Bruijn index ^0 in top-level def", ok, false); }

    { BEGIN_CASE();
      TbTerm const_k = mk_lam(S, t_set, mk_lam(S, t_set, b1));
      TbTerm redex   = mk_app(S, const_k, b0);
      TbTerm lam_id  = mk_lam(S, t_set, b0);
      TbTerm claim_cap = mk_all(S, t_pred, mk_all(S, t_set,
                           mk_imp(S, mk_app(S, b1, redex), mk_app(S, b1, lam_id))));
      TbTerm pf_cap = mk_pf3(S, mgb_SYM_STR_TermLam_27, t_pred,
                        tb_mk_lam(S, mk_pf3(S, mgb_SYM_STR_TermLam_27, t_set,
                          tb_mk_lam(S, mk_pf3(S, mgb_SYM_STR_ProofLam_28, mk_app(S, b1, redex),
                            tb_mk_lam(S, mk_pf2(S, mgb_SYM_STR_Hyp_29, b0)))))));
      bool ok = mgb_act_adm_thm(&ctx, s0, s1, c1, claim_cap, pf_cap);
      END_CASE("27. NEG capture claimed: (fun x z => x) y = (fun z => z)", ok, false); }

    { BEGIN_CASE();
      TbTerm const_k = mk_lam(S, t_set, mk_lam(S, t_set, b1));
      TbTerm redex   = mk_app(S, const_k, b0);
      TbTerm lam_y   = mk_lam(S, t_set, b1);
      TbTerm claim_ok = mk_all(S, t_pred, mk_all(S, t_set,
                          mk_imp(S, mk_app(S, b1, redex), mk_app(S, b1, lam_y))));
      TbTerm pf_cap = mk_pf3(S, mgb_SYM_STR_TermLam_27, t_pred,
                        tb_mk_lam(S, mk_pf3(S, mgb_SYM_STR_TermLam_27, t_set,
                          tb_mk_lam(S, mk_pf3(S, mgb_SYM_STR_ProofLam_28, mk_app(S, b1, redex),
                            tb_mk_lam(S, mk_pf2(S, mgb_SYM_STR_Hyp_29, b0)))))));
      bool ok = mgb_act_adm_thm(&ctx, s0, s1, c1, claim_ok, pf_cap);
      END_CASE("28. POS capture avoided: (fun x z => x) y = (fun z => y)", ok, true); }

    { BEGIN_CASE();
      /* 29. Populate compare & whnf memo with c1=opaque (no), THEN realize c1:=prop_id,
       * THEN check compare(c1, prop_id)==yes AND theorem c1 by pf_id (tests store_epoch++). */
      tb_map_put(&ctx.map_sel_param, c1, t_prop);
      idh = (IdHook){true, c1, t_prop, prop_id};
      bool ok = mgb_act_adm_param(&ctx, s0, s1, c1, t_prop);
      TbTerm pre = mgb_fn_compare(&ctx, mgb_SYM_STR_Tm_18, nm1, prop_id);
      (void)mgb_fn_wh_ask(&ctx, nm1);
      ok = ok && (pre == mgb_SYM_no_19) &&
           mgb_act_adm_realize(&ctx, s1, s2, c1, t_prop, prop_id) &&
           mgb_fn_compare(&ctx, mgb_SYM_STR_Tm_18, nm1, prop_id) == mgb_SYM_yes_21 &&
           mgb_act_adm_thm(&ctx, s2, s3, c2, nm1, pf_id);
      END_CASE("29. POS realize invalidates cached compare/whnf memos (epoch++)", ok, true); }

    if (out_checked_steps) *out_checked_steps = chk_steps;
    printf("Controls summary: %d/%d PASSED\n", pass, total);
    return pass == total;
}

static const char *DEFAULT_FILES[] = {
    "examples/tcalc_hotg_checked_source.mg",
    "tests/megalodon/verdict/checked-identity.mg",
    "tests/megalodon/verdict/transitive.mg",
    "tests/megalodon/verdict/budget.mg",
    "tests/megalodon/elab/sections_ok.mg",
    "tests/megalodon/elab/binders_ok.mg",
    "tests/megalodon/elab/tac_basic_ok.mg",
    "tests/megalodon/elab/tac_type_megaauto_ok.mg",
};

typedef struct {
    MgLedger *ledger;
    MgElab *elab;
    MgTheory *th;
    const char *path;
} LoadedFile;

typedef struct {
    double enc_ms, live_ms, cold_thm_ms, warm_thm_ms;
    uint32_t nthms, deps_ok, nnodes;
    uint64_t work_used, checked_steps;
    uint64_t mh[6], mm[6];
    bool ok;
} FileRun;

static FileRun check_file_once(const LoadedFile *lf, uint32_t memo_mask, bool verify_deps, bool do_warm) {
    FileRun fr = {0};
    MgTheory *th = lf->th;
    mgb_Ctx ctx;
    mgb_init(&ctx, 1024u);
    ctx.S.memo_mask = memo_mask;
    if (verify_deps) ctx.S.work_limit = UINT64_MAX;
    IdHook idh = {0};
    ctx.host_ud = &idh;
    ctx.rel_identity = host_identity;
    TbStore *S = &ctx.S;
    BindStack bs = {0};

    uint64_t enc_ns = 0, live_ns = 0, cthm_ns = 0, wthm_ns = 0;
    uint64_t e0 = rb_now_ns();
    for (uint32_t i = 0; i < th->prim_len; i++) {
        if (!th->prims[i]) continue;
        tb_map_put(&ctx.map_prim_type, mk_fv_i(S, i), enc_tp(S, &bs, th->prims[i]));
    }
    for (uint32_t id = 1u; id < th->store.name_len; id++) {
        const MgName *nm = mg_name_get(&th->store, id);
        if (!nm) continue;
        for (uint32_t j = 0; j < th->reserved_len; j++) {
            if (strcmp(nm->text, th->reserved[j]) == 0) {
                tb_set_add(&ctx.state_set_1, mk_const_id(S, id));
                tb_set_add(&ctx.state_set_2, mk_const_id(S, id));
                break;
            }
        }
    }
    for (uint32_t i = 0; i < th->assoc_len; i++) {
        const MgAssociation *a = &th->assoc[i];
        TbTerm cid = mk_const_id(S, a->name);
        if (a->ns == MG_NS_TERM)
            tb_map_put(&ctx.map_sel_param, cid, enc_tp(S, &bs, a->type));
        else
            tb_map_put(&ctx.map_sel_known, cid, enc_tm(S, &bs, a->prop));
    }
    enc_ns += rb_now_ns() - e0;

    uint32_t step = 0u;
    bool all_ok = true;
    TbTerm env0 = tb_mk2(S, mgb_TAG_env_2, TB_INT(0u), mgb_SYM_nil_0);

    for (uint64_t i = 0; i < th->decl_len; i++) {
        const MgDecl *d = th->decls[i];
        if (d->removed_rev != UINT64_MAX) continue;
        uint64_t de0 = rb_now_ns();
        TbTerm sk = TB_INT(step), sn = TB_INT(step + 1u);
        TbTerm cid = mk_const_id(S, d->name);
        TbTerm a1 = TB_NONE, a2 = TB_NONE;
        bool is_realize = false;
        switch (d->kind) {
        case MG_DECL_PARAMETER:
            a1 = enc_tp(S, &bs, d->type); break;
        case MG_DECL_DEFINITION:
            a1 = enc_tp(S, &bs, d->type);
            a2 = enc_tm(S, &bs, d->def);
            for (uint64_t k = 0; k < i; k++) {
                if (th->decls[k]->kind == MG_DECL_PARAMETER && th->decls[k]->name == d->name) {
                    is_realize = true;
                    break;
                }
            }
            break;
        case MG_DECL_AXIOM:
        case MG_DECL_HOLE:
            a1 = enc_tm(S, &bs, d->prop); break;
        case MG_DECL_THEOREM:
            if (!d->proof) continue;
            a1 = enc_tm(S, &bs, d->prop);
            a2 = enc_pf(S, &bs, d->proof);
            fr.nthms++;
            break;
        default:
            continue;
        }
        enc_ns += rb_now_ns() - de0;

        idh.active = is_realize;
        if (is_realize) { idh.name = cid; idh.tp = a1; idh.body = a2; }

        uint64_t c0 = rb_now_ns();
        bool ok = false;
        switch (d->kind) {
        case MG_DECL_PARAMETER: ok = mgb_act_adm_param(&ctx, sk, sn, cid, a1); break;
        case MG_DECL_DEFINITION:
            ok = is_realize ? mgb_act_adm_realize(&ctx, sk, sn, cid, a1, a2)
                            : mgb_act_adm_def(&ctx, sk, sn, cid, a1, a2);
            break;
        case MG_DECL_AXIOM:     ok = mgb_act_adm_axiom(&ctx, sk, sn, cid, a1); break;
        case MG_DECL_HOLE:      ok = mgb_act_adm_hole(&ctx, sk, sn, cid, a1); break;
        case MG_DECL_THEOREM:   ok = mgb_act_adm_thm(&ctx, sk, sn, cid, a1, a2); break;
        default: break;
        }
        uint64_t c1 = rb_now_ns();
        idh.active = false;
        live_ns += c1 - c0;
        if (d->kind == MG_DECL_THEOREM) cthm_ns += c1 - c0;
        step++;

        if (!ok) {
            all_ok = false;
            fprintf(stderr, "FAIL [%s]: refused decl %s (kind=%u, step=%u)\n",
                    lf->path, d->source_name ? d->source_name : "?", d->kind, step - 1u);
            break;
        }
        if (d->kind == MG_DECL_THEOREM) {
            if (do_warm) {
                uint64_t w0 = rb_now_ns();
                bool wok = mgb_fn_ask_isprop(&ctx, env0, a1) && mgb_fn_ask_pfc(&ctx, env0, a1, a2);
                wthm_ns += rb_now_ns() - w0;
                if (!wok) all_ok = false;
            }
            if (verify_deps) {
                bool ax_ok = rel_matches(S, &ctx.rel_known_dep_ax, cid, d->known_axioms, d->known_axiom_count);
                bool ho_ok = rel_matches(S, &ctx.rel_known_dep_hole, cid, d->known_holes, d->known_hole_count);
                if (ax_ok && ho_ok) fr.deps_ok++;
                else {
                    all_ok = false;
                    fprintf(stderr, "FAIL [%s]: dep mismatch on thm %s\n",
                            lf->path, d->source_name ? d->source_name : "?");
                }
            } else {
                fr.deps_ok++;
            }
        }
    }

    fr.enc_ms = (double)enc_ns / 1e6;
    fr.live_ms = (double)live_ns / 1e6;
    fr.cold_thm_ms = (double)cthm_ns / 1e6;
    fr.warm_thm_ms = (double)wthm_ns / 1e6;
    fr.nnodes = ctx.S.nnodes;
    fr.work_used = ctx.S.work_used;
    fr.checked_steps = ctx.S.checked_binder_steps;
    fr.mh[0] = ctx.memo_wh_ask.hits;       fr.mm[0] = ctx.memo_wh_ask.misses;
    fr.mh[1] = ctx.memo_compare.hits;      fr.mm[1] = ctx.memo_compare.misses;
    fr.mh[2] = ctx.memo_ask_infer.hits;    fr.mm[2] = ctx.memo_ask_infer.misses;
    fr.mh[3] = ctx.memo_ask_nf.hits;       fr.mm[3] = ctx.memo_ask_nf.misses;
    fr.mh[4] = ctx.memo_ask_tp_plain.hits; fr.mm[4] = ctx.memo_ask_tp_plain.misses;
    fr.mh[5] = ctx.memo_ask_pfi.hits;      fr.mm[5] = ctx.memo_ask_pfi.misses;
    fr.ok = all_ok && fr.deps_ok == fr.nthms;
    mgb_free(&ctx);
    return fr;
}

static int cmp_double(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

int main(int argc, char **argv) {
    int iters = 50;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--iters") == 0 && i + 1 < argc) iters = atoi(argv[++i]);
    }
    if (iters < 1) iters = 1;

    uint64_t ctrl_chk = 0;
    bool all_ok = run_controls(&ctrl_chk);

    const int nfiles = (int)(sizeof(DEFAULT_FILES) / sizeof(DEFAULT_FILES[0]));
    LoadedFile *lfs = calloc((size_t)nfiles, sizeof *lfs);
    for (int i = 0; i < nfiles; i++) {
        lfs[i].path = DEFAULT_FILES[i];
        lfs[i].ledger = mg_ledger_new();
        MgElabOptions opt = {
            .theory = MG_PROFILE_EGAL, .kernel = true, .ledger = lfs[i].ledger,
            .theorem_work = 1000000000ULL, .kernel_mode = MG_KERNEL_COMPILED
        };
        lfs[i].elab = mg_elab_new(&opt);
        MgRunFile rf = {DEFAULT_FILES[i], false};
        char msg[1024], summary[512];
        (void)mg_run_files(lfs[i].elab, &rf, 1, msg, sizeof msg);
        (void)mg_elab_finish(lfs[i].elab, summary, sizeof summary);
        lfs[i].th = mg_elab_theory(lfs[i].elab);
    }

    printf("\n=== Route B: 8 Real .mg Files (Cold Verification, memo=all) ===\n");
    printf("%-34s %4s %4s | %6s | %6s %7s | %8s %8s %8s\n",
           "File", "Decl", "Thms", "Deps", "Nodes", "Calls", "EncMs", "LiveMs", "ColdThm");
    uint32_t tot_thms = 0, tot_deps = 0, tot_nodes = 0;
    uint64_t tot_decls = 0, tot_work = 0, tot_chk = ctrl_chk;
    double tot_enc = 0, tot_live = 0, tot_cthm = 0;
    uint64_t sum_mh[6] = {0}, sum_mm[6] = {0};

    for (int i = 0; i < nfiles; i++) {
        FileRun fr = check_file_once(&lfs[i], 0x3Fu, true, false);
        if (!fr.ok) all_ok = false;
        const char *sn = strrchr(lfs[i].path, '/'); sn = sn ? sn + 1 : lfs[i].path;
        printf("%-34s %4" PRIu64 " %4u | %2u/%-3u | %6u %7" PRIu64 " | %8.4f %8.4f %8.4f\n",
               sn, lfs[i].th->decl_len, fr.nthms, fr.deps_ok, fr.nthms,
               fr.nnodes, fr.work_used, fr.enc_ms, fr.live_ms, fr.cold_thm_ms);
        tot_decls += lfs[i].th->decl_len;
        tot_thms += fr.nthms;
        tot_deps += fr.deps_ok;
        tot_nodes += fr.nnodes;
        tot_work += fr.work_used;
        tot_chk += fr.checked_steps;
        tot_enc += fr.enc_ms;
        tot_live += fr.live_ms;
        tot_cthm += fr.cold_thm_ms;
        for (int k = 0; k < 6; k++) { sum_mh[k] += fr.mh[k]; sum_mm[k] += fr.mm[k]; }
    }
    printf("%-34s %4" PRIu64 " %4u | %2u/%-3u | %6u %7" PRIu64 " | %8.4f %8.4f %8.4f\n",
           "TOTAL (cold, all memos)", tot_decls, tot_thms, tot_deps, tot_thms,
           tot_nodes, tot_work, tot_enc, tot_live, tot_cthm);
    printf("Total TbNode arena footprint across all 8 files: %u nodes * %zu B = %.1f KiB\n",
           tot_nodes, sizeof(TbNode), (double)tot_nodes * (double)sizeof(TbNode) / 1024.0);
#ifdef RC_CHECK_BINDERS
    printf("RC_CHECK_BINDERS: %" PRIu64 " independent naive lift/inst/closed/lam checks PASSED (0 failures)\n", tot_chk);
#else
    (void)tot_chk;
#endif

    static const char *MNAME[6] = {"wh-ask", "compare", "ask-infer", "ask-nf", "ask-tp-plain", "ask-pfi"};
    printf("\nMemo hit rates (cold single pass, all 6 enabled):\n");
    for (int k = 0; k < 6; k++) {
        uint64_t tot = sum_mh[k] + sum_mm[k];
        printf("  %-14s hits=%6" PRIu64 "  misses=%6" PRIu64 "  rate=%5.1f%%\n",
               MNAME[k], sum_mh[k], sum_mm[k], tot ? 100.0 * (double)sum_mh[k] / (double)tot : 0.0);
    }

    /* Selective memoization ablation (median over `iters` fresh sessions). */
    static const struct { const char *name; uint32_t mask; } CFGS[] = {
        {"none (0x00)",       0x00u},
        {"wh-ask only",       mgb_MEMO_wh_ask},
        {"compare only",      mgb_MEMO_compare},
        {"ask-infer only",    mgb_MEMO_ask_infer},
        {"ask-nf only",       mgb_MEMO_ask_nf},
        {"ask-tp-plain only", mgb_MEMO_ask_tp_plain},
        {"ask-pfi only",      mgb_MEMO_ask_pfi},
        {"wh+compare",        mgb_MEMO_wh_ask | mgb_MEMO_compare},
        {"wh+cmp+infer",      mgb_MEMO_wh_ask | mgb_MEMO_compare | mgb_MEMO_ask_infer},
        {"all 6 (0x3F)",      0x3Fu},
    };
    int ncfg = (int)(sizeof(CFGS) / sizeof(CFGS[0]));
    double *se = calloc((size_t)iters, sizeof(double));
    double *sl = calloc((size_t)iters, sizeof(double));
    double *sc = calloc((size_t)iters, sizeof(double));
    double *sw = calloc((size_t)iters, sizeof(double));

    printf("\n=== Selective Memoization Ablation (median of %d fresh sessions, %u thms) ===\n", iters, tot_thms);
    printf("%-18s | %8s | %8s (%7s) | %8s (%7s) | %8s (%7s) | %7s\n",
           "Memo Config", "EncMs", "LiveMs", "ms/thm", "ColdThm", "ms/thm", "WarmThm", "ms/thm", "Calls");
    for (int ci = 0; ci < ncfg; ci++) {
        uint64_t calls = 0;
        for (int r = 0; r < iters; r++) {
            double em = 0, lm = 0, cm = 0, wm = 0;
            uint64_t cw = 0;
            for (int i = 0; i < nfiles; i++) {
                FileRun fr = check_file_once(&lfs[i], CFGS[ci].mask, r == 0, true);
                if (!fr.ok) all_ok = false;
                em += fr.enc_ms; lm += fr.live_ms; cm += fr.cold_thm_ms; wm += fr.warm_thm_ms;
                cw += fr.work_used;
            }
            se[r] = em; sl[r] = lm; sc[r] = cm; sw[r] = wm;
            calls = cw;
        }
        qsort(se, (size_t)iters, sizeof(double), cmp_double);
        qsort(sl, (size_t)iters, sizeof(double), cmp_double);
        qsort(sc, (size_t)iters, sizeof(double), cmp_double);
        qsort(sw, (size_t)iters, sizeof(double), cmp_double);
        int mid = iters / 2;
        printf("%-18s | %8.4f | %8.4f (%7.5f) | %8.4f (%7.5f) | %8.4f (%7.5f) | %7" PRIu64 "\n",
               CFGS[ci].name, se[mid],
               sl[mid], sl[mid] / tot_thms,
               sc[mid], sc[mid] / tot_thms,
               sw[mid], sw[mid] / tot_thms,
               calls);
    }

    /* Fresh mg_ck oracle side-by-side */
    double *so = calloc((size_t)iters, sizeof(double));
    for (int r = 0; r < iters; r++) {
        uint64_t o_ns = 0;
        for (int i = 0; i < nfiles; i++) {
            MgTheory *th = lfs[i].th;
            MgCkState *fresh = mg_ck_new();
            for (uint64_t k = 0; k < th->decl_len; k++) {
                const MgDecl *d = th->decls[k];
                if (d->kind != MG_DECL_THEOREM || !d->proof) continue;
                MgCheck chk = {.env = {.theory = th, .rev = d->added_rev - 1u}};
                MgKnownDeps deps = {0};
                uint64_t c0 = rb_now_ns();
                (void)mg_ck_check_theorem_proof_deps(fresh, &chk, d->prop, d->proof, &deps);
                o_ns += rb_now_ns() - c0;
                mg_known_deps_free(&deps);
            }
            mg_ck_free(fresh);
        }
        so[r] = (double)o_ns / 1e6;
    }
    qsort(so, (size_t)iters, sizeof(double), cmp_double);
    printf("Oracle mg_ck fresh |        - |        - (      -) | %8.4f (%7.5f) |        - (      -) |       -\n",
           so[iters / 2], so[iters / 2] / tot_thms);
    printf("OVERALL: %s\n", all_ok ? "ALL PASSED" : "FAILED");

    free(se); free(sl); free(sc); free(sw); free(so);
    for (int i = 0; i < nfiles; i++) {
        mg_elab_free(lfs[i].elab);
        mg_ledger_free(lfs[i].ledger);
    }
    free(lfs);
    return all_ok ? 0 : 1;
}
