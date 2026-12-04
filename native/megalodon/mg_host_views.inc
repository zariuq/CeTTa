/* mg_host_views.inc - zero-copy host views binding MegalodonKernel.module's
 * core syntax sorts (Name, Tp, Tm, Pf, TpList, TmList, Ctx) directly to MgStore's
 * hash-consed native objects.
 *
 * Included by native/rule_module/rc_kernel_instance.inc right before mgk_module.c.
 * Zero native kernel inference/conversion rules are called here: only MgStore's
 * pure structural hash-cons constructors and field reads.
 */
#ifndef MG_HOST_VIEWS_INC
#define MG_HOST_VIEWS_INC

#include "mg_core.h"

static MgStore *g_ck_cur_store = NULL;

static inline MgStore *mgck_store(void) {
    if (__builtin_expect(!g_ck_cur_store, 0))
        rc_refinement_fail("Megalodon host view called without active store");
    return g_ck_cur_store;
}

static inline T *mgck_host_req(void *p) {
    if (__builtin_expect(!p, 0))
        rc_refinement_fail("out of memory in Megalodon store");
    return RC_HOST_VAL(p);
}

/* ── Name: LSB-first canonical bit-string view of uint32_t name id ────── */
#define MGCK_NAME_VAL(id) ((T *)((((uintptr_t)(uint32_t)(id)) << 3) | (uintptr_t)RC_HOST_TAG))
#define MGCK_NAME_ID(x)   ((uint32_t)(((uintptr_t)(x)) >> 3))

static inline uint16_t mgck_name_tag(T *x) {
    uint32_t id = MGCK_NAME_ID(x);
    return id == 0u ? (uint16_t)C_nm_nil : (id & 1u) ? (uint16_t)C_nm_i : (uint16_t)C_nm_o;
}
static inline T *mgck_name_kid(T *x, int i) {
    (void)i;
    return MGCK_NAME_VAL(MGCK_NAME_ID(x) >> 1);
}
static inline T *mgck_name_mk1(uint16_t c, T *a) {
    uint32_t tail = MGCK_NAME_ID(a);
    return MGCK_NAME_VAL((tail << 1) | (c == C_nm_i ? 1u : 0u));
}

#define RC_HOST_VIEW_Name 1
#define RC_TAG_s_Name(x)        mgck_name_tag(x)
#define RC_KID_s_Name(x, i)     mgck_name_kid((x), (i))
#define RC_NUL_s_Name(c)        ((void)(c), MGCK_NAME_VAL(0u))
#define RC_MK1_s_Name(c, a)     mgck_name_mk1((uint16_t)(c), (a))
#define RC_SLOT_s_Name(x, i)    rc_intern_slot((x), (i))
#define RC_LAW_HAS_s_Name(x, b) ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_Name(x, b) ((void)(x), (void)(b))
#define RC_WORTHY_s_Name(x, h)  ((void)(x), (void)(h), false)
#define RC_DIAG_s_Name(x)       ((void)(x), false)
#define RC_EQ_s_Name(a, b)      ((a) == (b))

/* ── Tp: direct view of MgTp* ─────────────────────────────────────────── */
static inline uint16_t mgck_tp_tag(T *x) {
    static const uint16_t tbl[6] = {
        0, C_Tp_var, C_Tp_prop, C_Tp_base, C_Tp_arr, C_Tp_all
    };
    return tbl[((const MgTp *)RC_HOST_PTR(x))->tag];
}
static inline T *mgck_tp_kid(T *x, int i) {
    const MgTp *a = (const MgTp *)RC_HOST_PTR(x);
    switch (a->tag) {
    case MG_TP_VAR:
    case MG_TP_BASE:
        return RC_IMM(a->n);
    case MG_TP_ARR:
        return i == 0 ? RC_HOST_VAL(a->a) : RC_HOST_VAL(a->b);
    case MG_TP_ALL:
        return RC_HOST_VAL(a->a);
    default:
        rc_refinement_fail("bad MgTp kid");
    }
}
static inline T *mgck_tp_nul(uint16_t c) {
    (void)c;
    return mgck_host_req(mg_tp_prop(mgck_store()));
}
static inline T *mgck_tp_mk1(uint16_t c, T *a) {
    MgStore *s = mgck_store();
    switch (c) {
    case C_Tp_var:  return mgck_host_req(mg_tp_var(s, (uint32_t)RC_IMM_VAL(a)));
    case C_Tp_base: return mgck_host_req(mg_tp_base(s, (uint32_t)RC_IMM_VAL(a)));
    case C_Tp_all:  return mgck_host_req(mg_tp_all(s, (MgTp *)RC_HOST_PTR(a)));
    default:        rc_refinement_fail("bad Tp mk1");
    }
}
static inline T *mgck_tp_mk2(uint16_t c, T *a, T *b) {
    (void)c;
    return mgck_host_req(mg_tp_arr(mgck_store(), (MgTp *)RC_HOST_PTR(a), (MgTp *)RC_HOST_PTR(b)));
}

#define RC_HOST_VIEW_Tp 1
#define RC_TAG_s_Tp(x)          mgck_tp_tag(x)
#define RC_KID_s_Tp(x, i)       mgck_tp_kid((x), (i))
#define RC_NUL_s_Tp(c)          mgck_tp_nul((uint16_t)(c))
#define RC_MK1_s_Tp(c, a)       mgck_tp_mk1((uint16_t)(c), (a))
#define RC_MK2_s_Tp(c, a, b)    mgck_tp_mk2((uint16_t)(c), (a), (b))
#define RC_SLOT_s_Tp(x, i)      rc_intern_slot((x), (i))
#define RC_LAW_HAS_s_Tp(x, b)   ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_Tp(x, b)   ((void)(x), (void)(b))
#define RC_WORTHY_s_Tp(x, h)    ((void)(x), (void)(h), false)
#define RC_DIAG_s_Tp(x)         ((void)(x), false)
#define RC_EQ_s_Tp(a, b)        ((a) == (b))

/* ── Tm: direct view of MgTm* with 4 epoch-stamped memo slots ─────────── */
static inline uint16_t mgck_tm_tag(T *x) {
    static const uint16_t tbl[11] = {
        0, C_Tm_db, C_Tm_named, C_Tm_prim, C_Tm_app, C_Tm_lam,
        C_Tm_imp, C_Tm_all, C_Tm_typeApp, C_Tm_typeLam, C_Tm_typeAll
    };
    return tbl[((const MgTm *)RC_HOST_PTR(x))->tag];
}
static inline T *mgck_tm_kid(T *x, int i) {
    const MgTm *m = (const MgTm *)RC_HOST_PTR(x);
    switch (m->tag) {
    case MG_TM_DB:
    case MG_TM_PRIM:
        return RC_IMM(m->n);
    case MG_TM_NAME:
        return MGCK_NAME_VAL(m->n);
    case MG_TM_AP:
    case MG_TM_IMP:
        return i == 0 ? RC_HOST_VAL(m->f) : RC_HOST_VAL(m->x);
    case MG_TM_LAM:
    case MG_TM_ALL:
        return i == 0 ? RC_HOST_VAL(m->tp) : RC_HOST_VAL(m->f);
    case MG_TM_TAP:
        return i == 0 ? RC_HOST_VAL(m->f) : RC_HOST_VAL(m->tp);
    case MG_TM_TLAM:
    case MG_TM_TALL:
        return RC_HOST_VAL(m->f);
    default:
        rc_refinement_fail("bad MgTm kid");
    }
}
static inline T *mgck_tm_mk1(uint16_t c, T *a) {
    MgStore *s = mgck_store();
    switch (c) {
    case C_Tm_db:      return mgck_host_req(mg_tm_db(s, (uint32_t)RC_IMM_VAL(a)));
    case C_Tm_named:   return mgck_host_req(mg_tm_name(s, MGCK_NAME_ID(a)));
    case C_Tm_prim:    return mgck_host_req(mg_tm_prim(s, (uint32_t)RC_IMM_VAL(a)));
    case C_Tm_typeLam: return mgck_host_req(mg_tm_tlam(s, (MgTm *)RC_HOST_PTR(a)));
    case C_Tm_typeAll: return mgck_host_req(mg_tm_tall(s, (MgTm *)RC_HOST_PTR(a)));
    default:           rc_refinement_fail("bad Tm mk1");
    }
}
static inline T *mgck_tm_mk2(uint16_t c, T *a, T *b) {
    MgStore *s = mgck_store();
    switch (c) {
    case C_Tm_app:     return mgck_host_req(mg_tm_ap(s, (MgTm *)RC_HOST_PTR(a), (MgTm *)RC_HOST_PTR(b)));
    case C_Tm_lam:     return mgck_host_req(mg_tm_lam(s, (MgTp *)RC_HOST_PTR(a), (MgTm *)RC_HOST_PTR(b)));
    case C_Tm_imp:     return mgck_host_req(mg_tm_imp(s, (MgTm *)RC_HOST_PTR(a), (MgTm *)RC_HOST_PTR(b)));
    case C_Tm_all:     return mgck_host_req(mg_tm_all(s, (MgTp *)RC_HOST_PTR(a), (MgTm *)RC_HOST_PTR(b)));
    case C_Tm_typeApp: return mgck_host_req(mg_tm_tap(s, (MgTm *)RC_HOST_PTR(a), (MgTp *)RC_HOST_PTR(b)));
    default:           rc_refinement_fail("bad Tm mk2");
    }
}
static inline T **mgck_tm_slot(T *x, int i) {
    MgTm *m = (MgTm *)RC_HOST_PTR(x);
    if (__builtin_expect(m->rc_slot_gen != rc_memo_gen, 0)) {
        m->rc_slots[0] = NULL;
        m->rc_slots[1] = NULL;
        m->rc_slots[2] = NULL;
        m->rc_slots[3] = NULL;
        m->rc_slot_gen = rc_memo_gen;
    }
    return (T **)&m->rc_slots[i];
}

#define RC_HOST_VIEW_Tm 1
#define RC_TAG_s_Tm(x)          mgck_tm_tag(x)
#define RC_KID_s_Tm(x, i)       mgck_tm_kid((x), (i))
#define RC_MK1_s_Tm(c, a)       mgck_tm_mk1((uint16_t)(c), (a))
#define RC_MK2_s_Tm(c, a, b)    mgck_tm_mk2((uint16_t)(c), (a), (b))
#define RC_SLOT_s_Tm(x, i)      mgck_tm_slot((x), (i))
#define RC_LAW_HAS_s_Tm(x, b)   ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_Tm(x, b)   ((void)(x), (void)(b))
#define RC_WORTHY_s_Tm(x, h)    ((void)(x), (void)(h), false)
#define RC_DIAG_s_Tm(x)         ((void)(x), false)
#define RC_EQ_s_Tm(a, b)        ((a) == (b))

/* ── Pf: direct view of MgPf* with 1 epoch-stamped memo slot ──────────── */
static inline uint16_t mgck_pf_tag(T *x) {
    static const uint16_t tbl[10] = {
        0, 0, C_Pf_hyp, C_Pf_known, C_Pf_termApp, C_Pf_proofApp,
        C_Pf_proofLam, C_Pf_termLam, C_Pf_typeApp, C_Pf_typeLam
    };
    return tbl[((const MgPf *)RC_HOST_PTR(x))->tag];
}
static inline T *mgck_pf_kid(T *x, int i) {
    const MgPf *pf = (const MgPf *)RC_HOST_PTR(x);
    switch (pf->tag) {
    case MG_PF_HYP:   return RC_IMM(pf->n);
    case MG_PF_KNOWN: return MGCK_NAME_VAL(pf->n);
    case MG_PF_TMAP:  return i == 0 ? RC_HOST_VAL(pf->p) : RC_HOST_VAL(pf->t);
    case MG_PF_PFAP:  return i == 0 ? RC_HOST_VAL(pf->p) : RC_HOST_VAL(pf->q);
    case MG_PF_PLAM:  return i == 0 ? RC_HOST_VAL(pf->t) : RC_HOST_VAL(pf->p);
    case MG_PF_TLAM:  return i == 0 ? RC_HOST_VAL(pf->tp) : RC_HOST_VAL(pf->p);
    case MG_PF_TPAP:  return i == 0 ? RC_HOST_VAL(pf->p) : RC_HOST_VAL(pf->tp);
    case MG_PF_TPLAM: return RC_HOST_VAL(pf->p);
    default:          rc_refinement_fail("bad MgPf kid");
    }
}
static inline T *mgck_pf_mk1(uint16_t c, T *a) {
    MgStore *s = mgck_store();
    switch (c) {
    case C_Pf_hyp:     return mgck_host_req(mg_pf_hyp(s, (uint32_t)RC_IMM_VAL(a)));
    case C_Pf_known:   return mgck_host_req(mg_pf_known(s, MGCK_NAME_ID(a)));
    case C_Pf_typeLam: return mgck_host_req(mg_pf_tplam(s, (MgPf *)RC_HOST_PTR(a)));
    default:           rc_refinement_fail("bad Pf mk1");
    }
}
static inline T *mgck_pf_mk2(uint16_t c, T *a, T *b) {
    MgStore *s = mgck_store();
    switch (c) {
    case C_Pf_termApp:  return mgck_host_req(mg_pf_tmap(s, (MgPf *)RC_HOST_PTR(a), (MgTm *)RC_HOST_PTR(b)));
    case C_Pf_proofApp: return mgck_host_req(mg_pf_pfap(s, (MgPf *)RC_HOST_PTR(a), (MgPf *)RC_HOST_PTR(b)));
    case C_Pf_proofLam: return mgck_host_req(mg_pf_plam(s, (MgTm *)RC_HOST_PTR(a), (MgPf *)RC_HOST_PTR(b)));
    case C_Pf_termLam:  return mgck_host_req(mg_pf_tlam(s, (MgTp *)RC_HOST_PTR(a), (MgPf *)RC_HOST_PTR(b)));
    case C_Pf_typeApp:  return mgck_host_req(mg_pf_tpap(s, (MgPf *)RC_HOST_PTR(a), (MgTp *)RC_HOST_PTR(b)));
    default:            rc_refinement_fail("bad Pf mk2");
    }
}
static inline T **mgck_pf_slot(T *x, int i) {
    (void)i;
    MgPf *pf = (MgPf *)RC_HOST_PTR(x);
    if (__builtin_expect(pf->rc_slot_gen != rc_memo_gen, 0)) {
        pf->rc_slot = NULL;
        pf->rc_slot_gen = rc_memo_gen;
    }
    return (T **)&pf->rc_slot;
}

#define RC_HOST_VIEW_Pf 1
#define RC_TAG_s_Pf(x)          mgck_pf_tag(x)
#define RC_KID_s_Pf(x, i)       mgck_pf_kid((x), (i))
#define RC_MK1_s_Pf(c, a)       mgck_pf_mk1((uint16_t)(c), (a))
#define RC_MK2_s_Pf(c, a, b)    mgck_pf_mk2((uint16_t)(c), (a), (b))
#define RC_SLOT_s_Pf(x, i)      mgck_pf_slot((x), (i))
#define RC_LAW_HAS_s_Pf(x, b)   ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_Pf(x, b)   ((void)(x), (void)(b))
#define RC_WORTHY_s_Pf(x, h)    ((void)(x), (void)(h), false)
#define RC_DIAG_s_Pf(x)         ((void)(x), false)
#define RC_EQ_s_Pf(a, b)        ((a) == (b))

/* ── TpList: direct view of MgTpList* (NULL = tps.nil) ────────────────── */
static inline uint16_t mgck_tplist_tag(T *x) {
    return RC_HOST_PTR(x) ? (uint16_t)C_tps_cons : (uint16_t)C_tps_nil;
}
static inline T *mgck_tplist_kid(T *x, int i) {
    const MgTpList *l = (const MgTpList *)RC_HOST_PTR(x);
    return i == 0 ? RC_HOST_VAL(l->head) : RC_HOST_VAL(l->tail);
}
static inline T *mgck_tplist_mk2(uint16_t c, T *a, T *b) {
    (void)c;
    return mgck_host_req(mg_tplist_cons(mgck_store(), (MgTp *)RC_HOST_PTR(a), (MgTpList *)RC_HOST_PTR(b)));
}

#define RC_HOST_VIEW_TpList 1
#define RC_TAG_s_TpList(x)          mgck_tplist_tag(x)
#define RC_KID_s_TpList(x, i)       mgck_tplist_kid((x), (i))
#define RC_NUL_s_TpList(c)          ((void)(c), RC_HOST_VAL((void *)0))
#define RC_MK2_s_TpList(c, a, b)    mgck_tplist_mk2((uint16_t)(c), (a), (b))
#define RC_SLOT_s_TpList(x, i)      rc_intern_slot((x), (i))
#define RC_LAW_HAS_s_TpList(x, b)   ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_TpList(x, b)   ((void)(x), (void)(b))
#define RC_WORTHY_s_TpList(x, h)    ((void)(x), (void)(h), false)
#define RC_DIAG_s_TpList(x)         ((void)(x), false)
#define RC_EQ_s_TpList(a, b)        ((a) == (b))

/* ── TmList: direct view of MgTmList* (NULL = tms.nil) ────────────────── */
static inline uint16_t mgck_tmlist_tag(T *x) {
    return RC_HOST_PTR(x) ? (uint16_t)C_tms_cons : (uint16_t)C_tms_nil;
}
static inline T *mgck_tmlist_kid(T *x, int i) {
    const MgTmList *l = (const MgTmList *)RC_HOST_PTR(x);
    return i == 0 ? RC_HOST_VAL(l->head) : RC_HOST_VAL(l->tail);
}
static inline T *mgck_tmlist_mk2(uint16_t c, T *a, T *b) {
    (void)c;
    return mgck_host_req(mg_tmlist_cons(mgck_store(), (MgTm *)RC_HOST_PTR(a), (MgTmList *)RC_HOST_PTR(b)));
}

#define RC_HOST_VIEW_TmList 1
#define RC_TAG_s_TmList(x)          mgck_tmlist_tag(x)
#define RC_KID_s_TmList(x, i)       mgck_tmlist_kid((x), (i))
#define RC_NUL_s_TmList(c)          ((void)(c), RC_HOST_VAL((void *)0))
#define RC_MK2_s_TmList(c, a, b)    mgck_tmlist_mk2((uint16_t)(c), (a), (b))
#define RC_SLOT_s_TmList(x, i)      rc_intern_slot((x), (i))
#define RC_LAW_HAS_s_TmList(x, b)   ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_TmList(x, b)   ((void)(x), (void)(b))
#define RC_WORTHY_s_TmList(x, h)    ((void)(x), (void)(h), false)
#define RC_DIAG_s_TmList(x)         ((void)(x), false)
#define RC_EQ_s_TmList(a, b)        ((a) == (b))

/* ── Ctx: direct view of MgCtx* ───────────────────────────────────────── */
static inline T *mgck_ctx_kid(T *x, int i) {
    const MgCtx *ctx = (const MgCtx *)RC_HOST_PTR(x);
    if (i == 0) return RC_IMM(ctx->depth);
    return i == 1 ? RC_HOST_VAL(ctx->terms) : RC_HOST_VAL(ctx->hyps);
}
static inline T *mgck_ctx_mk3(uint16_t c, T *d, T *ts, T *hs) {
    (void)c;
    return mgck_host_req(mg_ctx(mgck_store(), (uint32_t)RC_IMM_VAL(d),
                                (MgTpList *)RC_HOST_PTR(ts), (MgTmList *)RC_HOST_PTR(hs)));
}

#define RC_HOST_VIEW_Ctx 1
#define RC_TAG_s_Ctx(x)             ((void)(x), (uint16_t)C_ctx)
#define RC_KID_s_Ctx(x, i)          mgck_ctx_kid((x), (i))
#define RC_MK3_s_Ctx(c, a, b, d)    mgck_ctx_mk3((uint16_t)(c), (a), (b), (d))
#define RC_SLOT_s_Ctx(x, i)         rc_intern_slot((x), (i))
#define RC_LAW_HAS_s_Ctx(x, b)      ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_Ctx(x, b)      ((void)(x), (void)(b))
#define RC_WORTHY_s_Ctx(x, h)       ((void)(x), (void)(h), false)
#define RC_DIAG_s_Ctx(x)            ((void)(x), false)
#define RC_EQ_s_Ctx(a, b)           ((a) == (b))

#endif /* MG_HOST_VIEWS_INC */
