/*
 * mg_route_a_bench.c - Verification and calibration benchmark harness for Route A:
 * tests/tcalc/modules/megalodon_kernel.tcalc (2,433 demand-mode first-order rules)
 * compiled directly to C by `rulec --tcalc --functional`.
 *
 * Supports four calibration variants via compile-time macros:
 *   - ROUTE_A_PLAIN    : no bindings (symbolic moving heap, DAG switches + C-stack calls)
 *   - ROUTE_A_INTERN   : immediate unary Nat + rc_intern + equal/nat blocks (no memos)
 *   - ROUTE_A_MEMO     : same + selective memo tables + ns.union join-unit law
 *   - ROUTE_A_HOSTVIEW : same + zero-copy MgStore host views (mg_host_views.inc)
 *
 * Verifies:
 *   1. All 22 Megalodon kernel controls (1-19 and 26-28; 20-25 are binder-engine controls).
 *   2. All 8 real .mg files (53 theorems, 149 decls + 24 assoc) with exact verdicts and
 *      exact sorted transitive (axioms, holes) dependency parity vs mg_compiled_kernel.
 *   3. Apples-to-apples timing (ms/thm) beside mg_compiled_kernel (0.009 ms/thm target),
 *      separating fresh-session admission, encode/sync, and isolated theorem checking.
 */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include "mg_compiled_kernel.h"
#include "mg_core.h"
#include "mg_elab.h"
#include "mg_hash.h"
#include "mg_library.h"
#include "mg_run.h"

#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifndef ROUTE_A_MODULE_C
#error "define ROUTE_A_MODULE_C"
#endif
#ifndef ROUTE_A_IDS_H
#error "define ROUTE_A_IDS_H"
#endif
#ifndef ROUTE_A_LABEL
#define ROUTE_A_LABEL "route-a"
#endif

#include "native/rule_runtime/rc_rt.c"
#include ROUTE_A_IDS_H
#ifndef ROUTE_A_PLAIN
#include "native/rule_components/rc_bytes.c"
#include "native/rule_components/rc_intern.c"
#include "native/rule_components/rc_memo.c"
#include "native/rule_components/rc_order.c"
#include "native/rule_components/rc_set.c"
#include "native/rule_components/rc_table.c"
#endif
#ifdef ROUTE_A_HOSTVIEW
#include "native/megalodon/mg_host_views.inc"
#endif
#include ROUTE_A_MODULE_C

static inline uint64_t ra_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

/* ── relation hook for "identity" ─────────────────────────────────────── */

static bool g_id_active = false;
static uint32_t g_id_name = 0;
static T *g_id_tp = NULL;
static T *g_id_body = NULL;
static int g_sort_tp = -1, g_sort_tm = -1, g_sort_nm = -1, g_sort_ns = -1, g_sort_deps = -1, g_sort_bool = -1;

static uint32_t dec_name(T *v) {
#ifdef ROUTE_A_HOSTVIEW
    return MGCK_NAME_ID(v);
#else
    T *kids[2];
    int c = rc_view(g_sort_nm, v, kids);
    if (c == C_nm_nil) return 0u;
    uint32_t tail = dec_name(kids[0]);
    return (tail << 1) | (c == C_nm_i ? 1u : 0u);
#endif
}

static bool ra_rel_hook(int rel, int n, T *const *args) {
    (void)rel;
    if (!g_id_active || n != 3) return false;
    return dec_name(args[0]) == g_id_name &&
           rc_value_equal(g_sort_tp, args[1], g_id_tp) &&
           rc_value_equal(g_sort_tm, args[2], g_id_body);
}

/* ── constructors / encoders ──────────────────────────────────────────── */

static inline T *mk0(int c) { return rc_construct(c, NULL); }
static inline T *mk1(int c, T *a) { T *k[1] = {a}; return rc_construct(c, k); }
static inline T *mk2(int c, T *a, T *b) { T *k[2] = {a, b}; return rc_construct(c, k); }
static inline T *mk3(int c, T *a, T *b, T *d) { T *k[3] = {a, b, d}; return rc_construct(c, k); }
static inline T *mk6(int c, T *a, T *b, T *d, T *e, T *f, T *g) {
    T *k[6] = {a, b, d, e, f, g};
    return rc_construct(c, k);
}

static T *enc_nat(uint64_t n) {
#ifndef ROUTE_A_PLAIN
    return RC_IMM(n);
#else
    T *v = mk0(C_nat_z);
    for (uint64_t i = 0; i < n; i++) v = mk1(C_nat_s, v);
    return v;
#endif
}

static T *enc_name(uint32_t id) {
#ifdef ROUTE_A_HOSTVIEW
    return MGCK_NAME_VAL(id);
#else
    if (id == 0u) return mk0(C_nm_nil);
    return mk1((id & 1u) ? C_nm_i : C_nm_o, enc_name(id >> 1));
#endif
}

static T *enc_tp(MgTp *tp) {
#ifdef ROUTE_A_HOSTVIEW
    return RC_HOST_VAL(tp);
#else
    switch (tp->tag) {
    case MG_TP_VAR:  return mk1(C_Tp_var, enc_nat(tp->n));
    case MG_TP_PROP: return mk0(C_Tp_prop);
    case MG_TP_BASE: return mk1(C_Tp_base, enc_nat(tp->n));
    case MG_TP_ARR:  return mk2(C_Tp_arr, enc_tp(tp->a), enc_tp(tp->b));
    case MG_TP_ALL:  return mk1(C_Tp_all, enc_tp(tp->a));
    default: abort();
    }
#endif
}

static T *enc_tm(MgTm *m) {
#ifdef ROUTE_A_HOSTVIEW
    return RC_HOST_VAL(m);
#else
    switch (m->tag) {
    case MG_TM_DB:   return mk1(C_Tm_db, enc_nat(m->n));
    case MG_TM_NAME: return mk1(C_Tm_named, enc_name(m->n));
    case MG_TM_PRIM: return mk1(C_Tm_prim, enc_nat(m->n));
    case MG_TM_AP:   return mk2(C_Tm_app, enc_tm(m->f), enc_tm(m->x));
    case MG_TM_LAM:  return mk2(C_Tm_lam, enc_tp(m->tp), enc_tm(m->f));
    case MG_TM_IMP:  return mk2(C_Tm_imp, enc_tm(m->f), enc_tm(m->x));
    case MG_TM_ALL:  return mk2(C_Tm_all, enc_tp(m->tp), enc_tm(m->f));
    case MG_TM_TAP:  return mk2(C_Tm_typeApp, enc_tm(m->f), enc_tp(m->tp));
    case MG_TM_TLAM: return mk1(C_Tm_typeLam, enc_tm(m->f));
    case MG_TM_TALL: return mk1(C_Tm_typeAll, enc_tm(m->f));
    default: abort();
    }
#endif
}

static T *enc_pf(MgPf *p) {
#ifdef ROUTE_A_HOSTVIEW
    return RC_HOST_VAL(p);
#else
    switch (p->tag) {
    case MG_PF_HYP:   return mk1(C_Pf_hyp, enc_nat(p->n));
    case MG_PF_KNOWN: return mk1(C_Pf_known, enc_name(p->n));
    case MG_PF_TMAP:  return mk2(C_Pf_termApp, enc_pf(p->p), enc_tm(p->t));
    case MG_PF_PFAP:  return mk2(C_Pf_proofApp, enc_pf(p->p), enc_pf(p->q));
    case MG_PF_PLAM:  return mk2(C_Pf_proofLam, enc_tm(p->t), enc_pf(p->p));
    case MG_PF_TLAM:  return mk2(C_Pf_termLam, enc_tp(p->tp), enc_pf(p->p));
    case MG_PF_TPAP:  return mk2(C_Pf_typeApp, enc_pf(p->p), enc_tp(p->tp));
    case MG_PF_TPLAM: return mk1(C_Pf_typeLam, enc_pf(p->p));
    default: abort();
    }
#endif
}

/* ── NameSet decoding ─────────────────────────────────────────────────── */

typedef struct {
    uint32_t *v;
    uint32_t len, cap;
} U32Vec;

static void u32_push(U32Vec *o, uint32_t x) {
    if (o->len == o->cap) {
        o->cap = o->cap ? o->cap * 2u : 16u;
        o->v = realloc(o->v, o->cap * sizeof(uint32_t));
        if (!o->v) abort();
    }
    o->v[o->len++] = x;
}

static int cmp_u32(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

static void dec_ns(T *ns, uint32_t prefix, uint32_t bit, U32Vec *out) {
    T *kids[3];
    int c = rc_view(g_sort_ns, ns, kids);
    if (c == C_ns_nil) return;
    if (c != C_ns_node) abort();
    if (rc_view(g_sort_bool, kids[0], NULL) == C_bool_t)
        u32_push(out, prefix);
    if (bit < 32u) {
        dec_ns(kids[1], prefix, bit + 1u, out);
        dec_ns(kids[2], prefix | (UINT32_C(1) << bit), bit + 1u, out);
    }
}

static bool deps_match(T *deps_val, const uint32_t *exp_ax, uint32_t nax,
                       const uint32_t *exp_h, uint32_t nh) {
    T *kids[2];
    if (rc_view(g_sort_deps, deps_val, kids) != C_deps) return false;
    U32Vec ax = {0}, ho = {0};
    dec_ns(kids[0], 0u, 0u, &ax);
    dec_ns(kids[1], 0u, 0u, &ho);
    if (ax.len > 1u) qsort(ax.v, ax.len, sizeof(uint32_t), cmp_u32);
    if (ho.len > 1u) qsort(ho.v, ho.len, sizeof(uint32_t), cmp_u32);
    bool ok = (ax.len == nax && ho.len == nh);
    for (uint32_t i = 0; ok && i < nax; i++) if (ax.v[i] != exp_ax[i]) ok = false;
    for (uint32_t i = 0; ok && i < nh; i++) if (ho.v[i] != exp_h[i]) ok = false;
    free(ax.v);
    free(ho.v);
    return ok;
}

static T *make_empty_thy(const MgTheory *th) {
    T *ps = mk0(C_prims_nil);
    if (th) {
        for (uint32_t i = th->prim_len; i > 0u; i--) {
            MgTp *pt = th->prims[i - 1u];
            T *pe = pt ? mk1(C_prim_some, enc_tp(pt)) : mk0(C_prim_none);
            ps = mk2(C_prims_cons, pe, ps);
        }
    }
    T *rs = mk0(C_names_nil);
    if (th) {
        for (uint32_t id = 1u; id < th->store.name_len; id++) {
            const MgName *nm = mg_name_get(&th->store, id);
            if (!nm) continue;
            for (uint32_t j = 0; j < th->reserved_len; j++) {
                if (strcmp(nm->text, th->reserved[j]) == 0) {
                    rs = mk2(C_names_cons, enc_name(id), rs);
                    break;
                }
            }
        }
    }
    T *tenv = mk2(C_tenv, ps, mk0(C_tt_nil));
    return mk6(C_thy_idx, tenv, rs, enc_nat(0u), mk0(C_kt_nil), mk0(C_st_nil), mk0(C_st_nil));
}

static T *call2(int j, T *a, T *b) { T *v[2] = {a, b}; return rc_call(j, v); }
static T *call3(int j, T *a, T *b, T *c) { T *v[3] = {a, b, c}; return rc_call(j, v); }
static T *call4(int j, T *a, T *b, T *c, T *d) { T *v[4] = {a, b, c, d}; return rc_call(j, v); }

static void session_begin(MgStore *s) {
#ifdef ROUTE_A_HOSTVIEW
    g_ck_cur_store = s;
#else
    (void)s;
#endif
    static bool rt_inited = false;
    if (!rt_inited) {
        rc_runtime_init(1u << 20);
        rt_inited = true;
    } else {
        rc_runtime_reset();
    }
#ifndef ROUTE_A_PLAIN
    rc_intern_fresh(false);
    rc_intern_begin();
    rc_components_init();
    rc_memo_clear();
#ifdef ROUTE_A_HOSTVIEW
    /* Keep generation strictly disjoint from mg_compiled_kernel's rc_memo_gen
     * because both share MgTm/MgPf inline rc_slots[] headers. */
    if (rc_memo_gen < 0x40000000u) rc_memo_gen = 0x40000000u;
    rc_memo_gen++;
#endif
#endif
    rc_relation_hook = ra_rel_hook;
    g_id_active = false;
}

static void session_end(void) {
#ifndef ROUTE_A_PLAIN
    rc_memo_clear();
#ifdef ROUTE_A_HOSTVIEW
    /* Keep generation strictly disjoint from mg_compiled_kernel's rc_memo_gen
     * because both share MgTm/MgPf inline rc_slots[] headers. */
    if (rc_memo_gen < 0x40000000u) rc_memo_gen = 0x40000000u;
    rc_memo_gen++;
#endif
    rc_intern_free();
#endif
    rc_runtime_reset();
#ifdef ROUTE_A_HOSTVIEW
    g_ck_cur_store = NULL;
#endif
}

/* ── 22 Megalodon kernel controls (1-19 and 26-28) ────────────────────── */

static bool run_controls(void) {
    printf("\n=== Route A (%s): 22 Megalodon Kernel Controls (1-19, 26-28) ===\n", ROUTE_A_LABEL);
    MgStore store;
    mg_store_init(&store);
    session_begin(&store);

    MgTp *t_prop = mg_tp_prop(&store);
    MgTp *t_set  = mg_tp_base(&store, 0);
    MgTp *t_ss   = mg_tp_arr(&store, t_set, t_set);
    MgTp *t_sss  = mg_tp_arr(&store, t_set, t_ss);
    MgTp *t_poly = mg_tp_all(&store, mg_tp_arr(&store, mg_tp_var(&store, 0), mg_tp_var(&store, 0)));
    MgTp *t_pred = mg_tp_arr(&store, t_ss, t_prop);
    MgTm *d0 = mg_tm_db(&store, 0), *d1 = mg_tm_db(&store, 1);
    MgTm *nm1 = mg_tm_name(&store, 1), *nm2 = mg_tm_name(&store, 2);

    MgTm *prop_id = mg_tm_all(&store, t_prop, mg_tm_imp(&store, d0, d0));
    MgPf *pf_id   = mg_pf_tlam(&store, t_prop, mg_pf_plam(&store, d0, mg_pf_hyp(&store, 0)));
    MgTm *prop_pq = mg_tm_all(&store, t_prop, mg_tm_all(&store, t_prop, mg_tm_imp(&store, d1, d0)));
    MgPf *pf_pq_wrong = mg_pf_tlam(&store, t_prop, mg_pf_tlam(&store, t_prop,
                                   mg_pf_plam(&store, d1, mg_pf_hyp(&store, 0))));

    int pass = 0, total = 0;
#define CHECK_CTRL(label, got_ok, want_ok) do { \
    total++; \
    bool _g = (got_ok), _w = (want_ok); \
    if (_g == _w) { pass++; printf("  PASS  %s\n", (label)); } \
    else { printf("  FAIL  %s (got=%s want=%s)\n", (label), _g ? "ACCEPT" : "REFUSE", _w ? "ACCEPT" : "REFUSE"); } \
    g_id_active = false; \
} while (0)

    T *empty = make_empty_thy(NULL);
    T *n1 = enc_name(1), *n2 = enc_name(2), *n3 = enc_name(3);

    /* 1. wrong proof */
    CHECK_CTRL("1. NEG wrong proof (P -> Q proved by H:P)",
               call4(C_thy_admit_thm, empty, n1, enc_tm(prop_pq), enc_pf(pf_pq_wrong)) != NULL, false);
    /* 2. out-of-scope hyp */
    MgPf *pf_badhyp = mg_pf_tlam(&store, t_prop, mg_pf_plam(&store, d0, mg_pf_hyp(&store, 2)));
    CHECK_CTRL("2. NEG out-of-scope hypothesis index",
               call4(C_thy_admit_thm, empty, n1, enc_tm(prop_id), enc_pf(pf_badhyp)) != NULL, false);
    /* 3. ill-typed TermApp */
    {
        T *t = call3(C_thy_select_param, empty, n1, enc_tp(t_set));
        t = call3(C_thy_admit_param, t, n1, enc_tp(t_set));
        t = call4(C_thy_admit_thm, t, n2, enc_tm(prop_id), enc_pf(pf_id));
        MgPf *bad = mg_pf_tmap(&store, mg_pf_known(&store, 2), nm1);
        t = call4(C_thy_admit_thm, t, n3, enc_tm(mg_tm_imp(&store, nm1, nm1)), enc_pf(bad));
        CHECK_CTRL("3. NEG ill-typed TermApp (set passed to forall P:prop)", t != NULL, false);
    }
    /* 4. non-prop claim in adm-thm */
    {
        T *t = call3(C_thy_select_param, empty, n1, enc_tp(t_set));
        t = call3(C_thy_admit_param, t, n1, enc_tp(t_set));
        t = call4(C_thy_admit_thm, t, n2, enc_tm(nm1), enc_pf(pf_id));
        CHECK_CTRL("4. NEG non-proposition claim in adm-thm", t != NULL, false);
    }
    /* 5. non-prop claim in adm-axiom */
    {
        T *t = call3(C_thy_select_param, empty, n1, enc_tp(t_set));
        t = call3(C_thy_select_known, t, n2, enc_tm(nm1));
        t = call3(C_thy_admit_param, t, n1, enc_tp(t_set));
        t = call3(C_thy_admit_axiom, t, n2, enc_tm(nm1));
        CHECK_CTRL("5. NEG non-proposition claim in adm-axiom", t != NULL, false);
    }
    /* 6. beta-redex in def body */
    {
        T *t = call3(C_thy_select_param, empty, n1, enc_tp(t_set));
        t = call3(C_thy_admit_param, t, n1, enc_tp(t_set));
        MgTm *beta = mg_tm_ap(&store, mg_tm_lam(&store, t_set, d0), nm1);
        t = call4(C_thy_admit_def, t, n2, enc_tp(t_set), enc_tm(beta));
        CHECK_CTRL("6. NEG beta-redex in definition body", t != NULL, false);
    }
    /* 7. eta-redex in def body */
    {
        T *t = call3(C_thy_select_param, empty, n1, enc_tp(t_ss));
        t = call3(C_thy_admit_param, t, n1, enc_tp(t_ss));
        MgTm *eta = mg_tm_lam(&store, t_set, mg_tm_ap(&store, nm1, d0));
        t = call4(C_thy_admit_def, t, n2, enc_tp(t_ss), enc_tm(eta));
        CHECK_CTRL("7. NEG eta-redex in definition body (fun x => F x)", t != NULL, false);
    }
    /* 8. POS non-eta lambda in def body */
    {
        T *t = call3(C_thy_select_param, empty, n1, enc_tp(t_sss));
        t = call3(C_thy_admit_param, t, n1, enc_tp(t_sss));
        MgTm *noneta = mg_tm_lam(&store, t_set, mg_tm_ap(&store, mg_tm_ap(&store, nm1, d0), d0));
        t = call4(C_thy_admit_def, t, n2, enc_tp(t_ss), enc_tm(noneta));
        CHECK_CTRL("8. POS non-eta lambda in def body (fun x => G x x)", t != NULL, true);
    }
    /* 9. duplicate term name */
    {
        T *t = call3(C_thy_select_param, empty, n1, enc_tp(t_set));
        t = call3(C_thy_admit_param, t, n1, enc_tp(t_set));
        t = call3(C_thy_admit_param, t, n1, enc_tp(t_set));
        CHECK_CTRL("9. NEG duplicate term name", t != NULL, false);
    }
    /* 10. duplicate known name */
    {
        T *t = call4(C_thy_admit_thm, empty, n1, enc_tm(prop_id), enc_pf(pf_id));
        t = call4(C_thy_admit_thm, t, n1, enc_tm(prop_id), enc_pf(pf_id));
        CHECK_CTRL("10. NEG duplicate known name", t != NULL, false);
    }
    /* 11. unauthorized param */
    CHECK_CTRL("11. NEG unauthorized parameter (no sel-param)",
               call3(C_thy_admit_param, empty, n1, enc_tp(t_set)) != NULL, false);
    /* 12. unauthorized axiom */
    CHECK_CTRL("12. NEG unauthorized axiom (no sel-known)",
               call3(C_thy_admit_axiom, empty, n1, enc_tm(prop_id)) != NULL, false);
    /* 13. direct cyclic realization */
    {
        T *t = call3(C_thy_select_param, empty, n1, enc_tp(t_set));
        t = call3(C_thy_admit_param, t, n1, enc_tp(t_set));
        g_id_active = true; g_id_name = 1; g_id_tp = enc_tp(t_set); g_id_body = enc_tm(nm1);
        t = call4(C_thy_admit_def, t, n1, g_id_tp, g_id_body);
        CHECK_CTRL("13. NEG direct cyclic realization (c1 := c1)", t != NULL, false);
    }
    /* 14. indirect cyclic realization */
    {
        T *t = call3(C_thy_select_param, empty, n1, enc_tp(t_set));
        t = call3(C_thy_admit_param, t, n1, enc_tp(t_set));
        t = call4(C_thy_admit_def, t, n2, enc_tp(t_set), enc_tm(nm1));
        g_id_active = true; g_id_name = 1; g_id_tp = enc_tp(t_set); g_id_body = enc_tm(nm2);
        t = call4(C_thy_admit_def, t, n1, g_id_tp, g_id_body);
        CHECK_CTRL("14. NEG indirect cyclic realization (c2:=c1, c1:=c2)", t != NULL, false);
    }
    /* 15. POS acyclic realization + theorem unfolding c1 */
    {
        T *t = call3(C_thy_select_param, empty, n1, enc_tp(t_prop));
        t = call3(C_thy_admit_param, t, n1, enc_tp(t_prop));
        g_id_active = true; g_id_name = 1; g_id_tp = enc_tp(t_prop); g_id_body = enc_tm(prop_id);
        t = call4(C_thy_admit_def, t, n1, g_id_tp, g_id_body);
        g_id_active = false;
        if (t) t = call4(C_thy_admit_thm, t, n2, enc_tm(nm1), enc_pf(pf_id));
        CHECK_CTRL("15. POS acyclic realization + theorem unfolding c1", t != NULL, true);
    }
    /* 16. unprotected TypeApp */
    {
        MgTm *inner = mg_tm_ap(&store, mg_tm_lam(&store, t_prop, nm1), d0);
        MgTm *bad_prop = mg_tm_all(&store, t_prop, mg_tm_ap(&store, mg_tm_tap(&store, inner, t_prop), d0));
        T *t = call3(C_thy_select_param, empty, n1, enc_tp(t_poly));
        t = call3(C_thy_select_known, t, n2, enc_tm(bad_prop));
        t = call3(C_thy_admit_param, t, n1, enc_tp(t_poly));
        t = call3(C_thy_admit_axiom, t, n2, enc_tm(bad_prop));
        CHECK_CTRL("16. NEG unprotected TypeApp mentioning term var", t != NULL, false);
    }
    /* 17. Pf.typeLam under Pf.termLam */
    {
        MgTm *claim17 = mg_tm_all(&store, t_prop, mg_tm_tall(&store, prop_id));
        MgPf *pf17 = mg_pf_tlam(&store, t_prop, mg_pf_tplam(&store, pf_id));
        CHECK_CTRL("17. NEG Pf.typeLam under Pf.termLam (non-pure type ctx)",
                   call4(C_thy_admit_thm, empty, n1, enc_tm(claim17), enc_pf(pf17)) != NULL, false);
    }
    /* 18. POS polymorphic TypeApp (TypeLam ...) proof redex */
    {
        MgTp *tv0 = mg_tp_var(&store, 0);
        MgTm *p_body = mg_tm_all(&store, t_set, mg_tm_all(&store, mg_tp_arr(&store, t_set, t_prop),
                                 mg_tm_imp(&store, mg_tm_ap(&store, d0, d1), mg_tm_ap(&store, d0, d1))));
        MgPf *pf_tlam = mg_pf_tplam(&store,
                          mg_pf_tlam(&store, tv0,
                            mg_pf_tlam(&store, mg_tp_arr(&store, tv0, t_prop),
                              mg_pf_plam(&store, mg_tm_ap(&store, d0, d1), mg_pf_hyp(&store, 0)))));
        MgPf *pf_redex = mg_pf_tpap(&store, pf_tlam, t_set);
        CHECK_CTRL("18. POS polymorphic TypeApp (TypeLam ...) proof redex",
                   call4(C_thy_admit_thm, empty, n1, enc_tm(p_body), enc_pf(pf_redex)) != NULL, true);
    }
    /* 19. NEG ill-typed TermApp (TermLam ...) proof redex */
    {
        MgPf *pf_bad_redex = mg_pf_tlam(&store, t_prop,
                               mg_pf_tmap(&store,
                                 mg_pf_tlam(&store, t_prop,
                                   mg_pf_tlam(&store, t_prop,
                                     mg_pf_plam(&store, d1, mg_pf_hyp(&store, 0)))),
                                 d0));
        CHECK_CTRL("19. NEG ill-typed TermApp (TermLam ...) proof redex",
                   call4(C_thy_admit_thm, empty, n1, enc_tm(prop_pq), enc_pf(pf_bad_redex)) != NULL, false);
    }
    /* 26. NEG loose de Bruijn index 0 in top-level def */
    CHECK_CTRL("26. NEG loose de Bruijn index 0 in top-level def",
               call4(C_thy_admit_def, empty, n1, enc_tp(t_set), enc_tm(d0)) != NULL, false);
    /* 27-28. Capture-avoiding beta-conversion: (fun x z => x) y */
    {
        MgTm *const_k = mg_tm_lam(&store, t_set, mg_tm_lam(&store, t_set, d1));
        MgTm *redex   = mg_tm_ap(&store, const_k, d0);
        MgTm *lam_id  = mg_tm_lam(&store, t_set, d0);
        MgTm *lam_y   = mg_tm_lam(&store, t_set, d1);
        MgTm *claim_cap = mg_tm_all(&store, t_pred, mg_tm_all(&store, t_set,
                            mg_tm_imp(&store, mg_tm_ap(&store, d1, redex), mg_tm_ap(&store, d1, lam_id))));
        MgTm *claim_ok  = mg_tm_all(&store, t_pred, mg_tm_all(&store, t_set,
                            mg_tm_imp(&store, mg_tm_ap(&store, d1, redex), mg_tm_ap(&store, d1, lam_y))));
        MgPf *pf_cap = mg_pf_tlam(&store, t_pred, mg_pf_tlam(&store, t_set,
                         mg_pf_plam(&store, mg_tm_ap(&store, d1, redex), mg_pf_hyp(&store, 0))));
        CHECK_CTRL("27. NEG capture claimed: (fun x z => x) y = (fun z => z)",
                   call4(C_thy_admit_thm, empty, n1, enc_tm(claim_cap), enc_pf(pf_cap)) != NULL, false);
        CHECK_CTRL("28. POS capture avoided: (fun x z => x) y = (fun z => y)",
                   call4(C_thy_admit_thm, empty, n1, enc_tm(claim_ok), enc_pf(pf_cap)) != NULL, true);
    }

    session_end();
    mg_store_free(&store);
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

static bool check_file_once(const LoadedFile *lf, bool verify_deps,
                            double *out_live_enc_ms, double *out_live_call_ms,
                            double *out_cold_thm_ms, double *out_warm_thm_ms,
                            uint32_t *out_thms, uint32_t *out_deps_ok,
                            bool *out_live_ok) {
    MgTheory *th = lf->th;
    session_begin(&th->store);

    uint64_t enc_ns = 0, call_ns = 0, cold_thm_ns = 0, warm_thm_ns = 0;
    uint32_t nthms = 0, deps_ok = 0;
    bool live_ok = true;

    uint64_t t0 = ra_now_ns();
    T *thy = make_empty_thy(th);
    enc_ns += ra_now_ns() - t0;

    for (uint32_t i = 0; i < th->assoc_len && thy; i++) {
        const MgAssociation *a = &th->assoc[i];
        uint64_t e0 = ra_now_ns();
        T *nm = enc_name(a->name);
        T *val = (a->ns == MG_NS_TERM) ? enc_tp(a->type) : enc_tm(a->prop);
        uint64_t e1 = ra_now_ns();
        enc_ns += e1 - e0;
        uint64_t c0 = ra_now_ns();
        thy = call3(a->ns == MG_NS_TERM ? C_thy_select_param : C_thy_select_known, thy, nm, val);
        call_ns += ra_now_ns() - c0;
    }

    for (uint64_t i = 0; i < th->decl_len && thy; i++) {
        const MgDecl *d = th->decls[i];
        if (d->removed_rev != UINT64_MAX) continue;
        uint64_t e0 = ra_now_ns();
        T *nm = enc_name(d->name);
        T *a1 = NULL, *a2 = NULL;
        int j = -1;
        switch (d->kind) {
        case MG_DECL_PARAMETER:
            a1 = enc_tp(d->type); j = C_thy_admit_param; break;
        case MG_DECL_DEFINITION:
            a1 = enc_tp(d->type); a2 = enc_tm(d->def); j = C_thy_admit_def;
            if (d->source_def || true) {
                /* check if realizing an earlier parameter */
                for (uint64_t k = 0; k < i; k++) {
                    if (th->decls[k]->kind == MG_DECL_PARAMETER && th->decls[k]->name == d->name) {
                        g_id_active = true; g_id_name = d->name; g_id_tp = a1; g_id_body = a2;
                        break;
                    }
                }
            }
            break;
        case MG_DECL_AXIOM:
            a1 = enc_tm(d->prop); j = C_thy_admit_axiom; break;
        case MG_DECL_HOLE:
            a1 = enc_tm(d->prop); j = C_thy_admit_hole; break;
        case MG_DECL_THEOREM:
            if (!d->proof) continue;
            a1 = enc_tm(d->prop); a2 = enc_pf(d->proof); j = C_thy_admit_thm;
            nthms++;
            break;
        default:
            continue;
        }
        uint64_t e1 = ra_now_ns();
        enc_ns += e1 - e0;

        uint64_t c0 = ra_now_ns();
        T *prev_thy = thy;
        if (j == C_thy_admit_param || j == C_thy_admit_axiom || j == C_thy_admit_hole)
            thy = call3(j, thy, nm, a1);
        else
            thy = call4(j, thy, nm, a1, a2);
        uint64_t c1 = ra_now_ns();
        g_id_active = false;
        call_ns += c1 - c0;
        if (d->kind == MG_DECL_THEOREM) cold_thm_ns += c1 - c0;

        if (!thy) {
            live_ok = false;
            fprintf(stderr, "FAIL [%s]: refused decl %s (kind=%u)\n", lf->path,
                    d->source_name ? d->source_name : "?", d->kind);
            break;
        }
        if (d->kind == MG_DECL_THEOREM) {
            uint64_t tc0 = ra_now_ns();
            T *dval = call3(C_thy_check_thm_deps, prev_thy, a1, a2);
            uint64_t tc1 = ra_now_ns();
            warm_thm_ns += tc1 - tc0;
            if (verify_deps && dval &&
                deps_match(dval, d->known_axioms, d->known_axiom_count,
                           d->known_holes, d->known_hole_count)) {
                deps_ok++;
            } else if (!verify_deps && dval) {
                deps_ok++;
            } else {
                live_ok = false;
                fprintf(stderr, "FAIL [%s]: dep mismatch on thm %s\n", lf->path,
                        d->source_name ? d->source_name : "?");
            }
        }
    }

    session_end();
    if (out_live_enc_ms) *out_live_enc_ms = (double)enc_ns / 1e6;
    if (out_live_call_ms) *out_live_call_ms = (double)call_ns / 1e6;
    if (out_cold_thm_ms) *out_cold_thm_ms = (double)cold_thm_ns / 1e6;
    if (out_warm_thm_ms) *out_warm_thm_ms = (double)warm_thm_ns / 1e6;
    if (out_thms) *out_thms = nthms;
    if (out_deps_ok) *out_deps_ok = deps_ok;
    if (out_live_ok) *out_live_ok = live_ok;
    return live_ok && deps_ok == nthms;
}

static int cmp_double(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

int main(int argc, char **argv) {
    int iters = 25;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--iters") == 0 && i + 1 < argc) iters = atoi(argv[++i]);
    }
    if (iters < 1) iters = 1;

    g_sort_tp   = rc_ctor_sort[C_Tp_prop];
    g_sort_tm   = rc_ctor_sort[C_Tm_db];
    g_sort_nm   = rc_ctor_sort[C_nm_nil];
    g_sort_ns   = rc_ctor_sort[C_ns_nil];
    g_sort_deps = rc_ctor_sort[C_deps];
    g_sort_bool = rc_ctor_sort[C_bool_t];

    bool all_ok = run_controls();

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

    printf("\n=== Route A (%s): 8 Real .mg Files (Cold Verification) ===\n", ROUTE_A_LABEL);
    printf("%-34s %4s %4s | %6s | %8s %8s %8s %8s | %8s\n",
           "File", "Decl", "Thms", "Deps", "EncMs", "LiveMs", "ColdThm", "WarmThm", "OracleMs");
    uint32_t tot_thms = 0, tot_deps = 0;
    uint64_t tot_decls = 0;
    double tot_enc = 0, tot_live = 0, tot_cthm = 0, tot_wthm = 0, tot_orc = 0;
    for (int i = 0; i < nfiles; i++) {
        double enc_ms = 0, live_ms = 0, cthm_ms = 0, wthm_ms = 0;
        uint32_t nth = 0, dok = 0;
        bool lok = false;
        if (!check_file_once(&lfs[i], true, &enc_ms, &live_ms, &cthm_ms, &wthm_ms, &nth, &dok, &lok))
            all_ok = false;

        /* Oracle check */
        MgTheory *th = lfs[i].th;
        uint64_t o_ns = 0;
        for (uint64_t k = 0; k < th->decl_len; k++) {
            const MgDecl *d = th->decls[k];
            if (d->kind != MG_DECL_THEOREM || !d->proof) continue;
            MgCheck chk = {.env = {.theory = th, .rev = d->added_rev - 1u}};
            MgKnownDeps deps = {0};
            uint64_t c0 = ra_now_ns();
            MgStatus st = mg_ck_check_theorem_proof_deps(th->ck, &chk, d->prop, d->proof, &deps);
            o_ns += ra_now_ns() - c0;
            mg_known_deps_free(&deps);
            if (st != MG_OK) all_ok = false;
        }
        double orc_ms = (double)o_ns / 1e6;
        const char *sn = strrchr(lfs[i].path, '/'); sn = sn ? sn + 1 : lfs[i].path;
        printf("%-34s %4" PRIu64 " %4u | %2u/%-3u | %8.4f %8.4f %8.4f %8.4f | %8.4f\n",
               sn, th->decl_len, nth, dok, nth, enc_ms, live_ms, cthm_ms, wthm_ms, orc_ms);
        tot_decls += th->decl_len; tot_thms += nth; tot_deps += dok;
        tot_enc += enc_ms; tot_live += live_ms; tot_cthm += cthm_ms; tot_wthm += wthm_ms; tot_orc += orc_ms;
    }
    printf("%-34s %4" PRIu64 " %4u | %2u/%-3u | %8.4f %8.4f %8.4f %8.4f | %8.4f\n",
           "TOTAL (cold)", tot_decls, tot_thms, tot_deps, tot_thms, tot_enc, tot_live, tot_cthm, tot_wthm, tot_orc);

    /* Fresh-session median over `iters` runs (zero cross-run memo warmup!) */
    double *s_enc = calloc((size_t)iters, sizeof(double));
    double *s_live = calloc((size_t)iters, sizeof(double));
    double *s_cthm = calloc((size_t)iters, sizeof(double));
    double *s_wthm = calloc((size_t)iters, sizeof(double));
    double *s_orc = calloc((size_t)iters, sizeof(double));
    for (int r = 0; r < iters; r++) {
        for (int i = 0; i < nfiles; i++) {
            double em = 0, lm = 0, cm = 0, wm = 0;
            check_file_once(&lfs[i], false, &em, &lm, &cm, &wm, NULL, NULL, NULL);
            s_enc[r] += em; s_live[r] += lm; s_cthm[r] += cm; s_wthm[r] += wm;

            /* Fresh oracle MgCkState for apples-to-apples cold-memo comparison */
            MgTheory *th = lfs[i].th;
            MgCkState *fresh = mg_ck_new();
            uint64_t o_ns = 0;
            for (uint64_t k = 0; k < th->decl_len; k++) {
                const MgDecl *d = th->decls[k];
                if (d->kind != MG_DECL_THEOREM || !d->proof) continue;
                MgCheck chk = {.env = {.theory = th, .rev = d->added_rev - 1u}};
                MgKnownDeps deps = {0};
                uint64_t c0 = ra_now_ns();
                (void)mg_ck_check_theorem_proof_deps(fresh, &chk, d->prop, d->proof, &deps);
                o_ns += ra_now_ns() - c0;
                mg_known_deps_free(&deps);
            }
            mg_ck_free(fresh);
            s_orc[r] += (double)o_ns / 1e6;
        }
    }
    qsort(s_enc, (size_t)iters, sizeof(double), cmp_double);
    qsort(s_live, (size_t)iters, sizeof(double), cmp_double);
    qsort(s_cthm, (size_t)iters, sizeof(double), cmp_double);
    qsort(s_wthm, (size_t)iters, sizeof(double), cmp_double);
    qsort(s_orc, (size_t)iters, sizeof(double), cmp_double);
    int mid = iters / 2;
    printf("\nMedian over %d fresh sessions (%u thms):\n", iters, tot_thms);
    printf("  Route A (%-8s) encode:           %7.4f ms total (%7.5f ms/thm)\n", ROUTE_A_LABEL, s_enc[mid], s_enc[mid] / tot_thms);
    printf("  Route A (%-8s) full live admit:  %7.4f ms total (%7.5f ms/thm) [all 149 decls + 24 assoc]\n", ROUTE_A_LABEL, s_live[mid], s_live[mid] / tot_thms);
    printf("  Route A (%-8s) cold admit-thm:   %7.4f ms total (%7.5f ms/thm) [53 thms incl proof+deps]\n", ROUTE_A_LABEL, s_cthm[mid], s_cthm[mid] / tot_thms);
    printf("  Route A (%-8s) warm thm-deps:    %7.4f ms total (%7.5f ms/thm)\n", ROUTE_A_LABEL, s_wthm[mid], s_wthm[mid] / tot_thms);
    printf("  Route A (%-8s) enc+live wall:    %7.4f ms total (%7.5f ms/thm)\n", ROUTE_A_LABEL, s_enc[mid] + s_live[mid], (s_enc[mid] + s_live[mid]) / tot_thms);
    printf("  Oracle  (mg_ck   ) fresh thm-deps:   %7.4f ms total (%7.5f ms/thm)\n", s_orc[mid], s_orc[mid] / tot_thms);
    printf("OVERALL: %s\n", all_ok ? "ALL PASSED" : "FAILED");

    free(s_enc); free(s_live); free(s_cthm); free(s_wthm); free(s_orc);
    for (int i = 0; i < nfiles; i++) {
        mg_elab_free(lfs[i].elab);
        mg_ledger_free(lfs[i].ledger);
    }
    free(lfs);
    return all_ok ? 0 : 1;
}
