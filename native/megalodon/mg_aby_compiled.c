/*
 * mg_aby_compiled.c - C host adapter around the rulec-compiled MegalodonAbySearch.module.
 *
 * Included by native/megalodon/mg_aby_instance.c after the runtime, its components and the
 * generated mgaby_module.c, so that all their symbols are prefixed (mgaby_*) and only
 * mg_aby_compiled_run is exported.
 */

#include "mg_aby_compiled.h"

#include <inttypes.h>
#include <pthread.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* The instance has one heap and one store of interned nodes, so one search runs at a time. A
 * failure of the module or of this adapter returns to the setjmp of the search that runs. */
static pthread_mutex_t aby_lock = PTHREAD_MUTEX_INITIALIZER;
static jmp_buf aby_failure;
static bool aby_guarded = false, aby_started = false;
static bool aby_no_memory = false;   /* why the search that runs failed */

#ifdef RC_COUNT
static uint64_t aby_rule_counts[RC_NRULES], aby_fail_counts[RC_NCTORS];
RC_HEAP_LOCAL uint64_t *rc_rule_count = aby_rule_counts, *rc_fail_count = aby_fail_counts;
#endif

static _Noreturn void aby_fail(const char *what) {
    aby_no_memory = strstr(what, "memory") != NULL;
    if (aby_guarded)
        longjmp(aby_failure, 1);
    abort();
}

static void aby_start(void) {
    if (aby_started)
        return;
    rc_fail_hook = aby_fail;
    rc_foreign_hook = rc_intern_safepoint;
    rc_runtime_init((size_t)256 << 10);
    rc_components_init();
    rc_intern_on_collect(rc_memo_clear);
    aby_started = true;
}

#ifdef RC_CHECK_NATIVE
int rc_check_native = 1, rc_check_depth = 0;
static uint64_t mgaby_rc_checked = 0, mgaby_rc_differed = 0;
static void mgaby_rc_compare(const char *what, T *a, T *b) {
    mgaby_rc_checked++;
    if (!(a == b || (a && b && rc_term_equal(a, b)))) {
        mgaby_rc_differed++;
        fprintf(stderr, "mgaby: RC_CHECK_NATIVE mismatch in %s\n", what);
    }
}
void rc_native_checked(int op, T *n, T *s) { mgaby_rc_compare(rc_native_op_name(op), n, s); }
void rc_law_checked(int law, T *l, T *s) { mgaby_rc_compare(rc_law_name(law), l, s); }
void rc_memo_checked(int memo, T *k, T *s) { mgaby_rc_compare(rc_memo_name(memo), k, s); }
#endif

typedef struct {
    uint32_t *ids;
    uint32_t len, cap;
} AbyIdSet;

static bool idset_has(const AbyIdSet *s, uint32_t id) {
    for (uint32_t i = 0; i < s->len; ++i)
        if (s->ids[i] == id)
            return true;
    return false;
}

static bool idset_add(AbyIdSet *s, uint32_t id) {
    if (idset_has(s, id))
        return true;
    if (s->len == s->cap) {
        uint32_t cap = s->cap ? s->cap * 2u : 32u;
        uint32_t *grown = realloc(s->ids, sizeof(uint32_t) * cap);
        if (!grown)
            return false;
        s->ids = grown;
        s->cap = cap;
    }
    s->ids[s->len++] = id;
    return true;
}

/* ── MgStore <-> rulec MegalodonAbySearch value encoding ──────────────── */

static T *aby_enc_name(uint32_t id) {
    if (id == 0u)
        return RC_NUL_intern(C_nm_nil);
    T *sub = aby_enc_name(id >> 1u);
    return (id & 1u) ? RC_MK1_intern(C_nm_i, sub) : RC_MK1_intern(C_nm_o, sub);
}

static uint32_t aby_dec_name(T *nm) {
    uint32_t id = 0u, shift = 0u;
    while (nm && RC_IS_INODE(nm) && RC_TAG_intern(nm) != C_nm_nil && shift < 32u) {
        if (RC_TAG_intern(nm) == C_nm_i)
            id |= (UINT32_C(1) << shift);
        nm = RC_KID_intern(nm, 0);
        ++shift;
    }
    return id;
}

/* Encode MgTp; when poly_levels > 0, convert front-end type-var levels
 * (0 = outermost) to de Bruijn indices (poly_levels - 1 - i). */
static T *aby_enc_tp(const MgTp *a, uint32_t poly_levels, uint32_t binder_depth) {
    switch ((MgTpTag)a->tag) {
    case MG_TP_VAR: {
        uint32_t idx = a->n;
        if (poly_levels > 0u && idx < poly_levels)
            idx = (poly_levels - 1u - idx) + binder_depth;
        return RC_MK1_intern(C_Tp_var, RC_IMM(idx));
    }
    case MG_TP_PROP:
        return RC_NUL_intern(C_Tp_prop);
    case MG_TP_BASE:
        return RC_MK1_intern(C_Tp_base, RC_IMM(a->n));
    case MG_TP_ARR:
        return RC_MK2_intern(C_Tp_arr,
                             aby_enc_tp(a->a, poly_levels, binder_depth),
                             aby_enc_tp(a->b, poly_levels, binder_depth));
    case MG_TP_ALL:
        return RC_MK1_intern(C_Tp_all, aby_enc_tp(a->a, poly_levels, binder_depth + 1u));
    }
    aby_fail("unknown MgTp tag");
}

static T *aby_enc_tm(const MgTm *m, uint32_t poly_levels, uint32_t binder_depth) {
    switch ((MgTmTag)m->tag) {
    case MG_TM_DB:
        return RC_MK1_intern(C_Tm_db, RC_IMM(m->n));
    case MG_TM_NAME:
        return RC_MK1_intern(C_Tm_named, aby_enc_name(m->n));
    case MG_TM_PRIM:
        return RC_MK1_intern(C_Tm_prim, RC_IMM(m->n));
    case MG_TM_AP:
        return RC_MK2_intern(C_Tm_app,
                             aby_enc_tm(m->f, poly_levels, binder_depth),
                             aby_enc_tm(m->x, poly_levels, binder_depth));
    case MG_TM_LAM:
        return RC_MK2_intern(C_Tm_lam,
                             aby_enc_tp(m->tp, poly_levels, binder_depth),
                             aby_enc_tm(m->f, poly_levels, binder_depth));
    case MG_TM_IMP:
        return RC_MK2_intern(C_Tm_imp,
                             aby_enc_tm(m->f, poly_levels, binder_depth),
                             aby_enc_tm(m->x, poly_levels, binder_depth));
    case MG_TM_ALL:
        return RC_MK2_intern(C_Tm_all,
                             aby_enc_tp(m->tp, poly_levels, binder_depth),
                             aby_enc_tm(m->f, poly_levels, binder_depth));
    case MG_TM_TAP:
        return RC_MK2_intern(C_Tm_typeApp,
                             aby_enc_tm(m->f, poly_levels, binder_depth),
                             aby_enc_tp(m->tp, poly_levels, binder_depth));
    case MG_TM_TLAM:
        return RC_MK1_intern(C_Tm_typeLam, aby_enc_tm(m->f, poly_levels, binder_depth + 1u));
    case MG_TM_TALL:
        return RC_MK1_intern(C_Tm_typeAll, aby_enc_tm(m->f, poly_levels, binder_depth + 1u));
    }
    aby_fail("unknown MgTm tag");
}

static T *aby_enc_pf(const MgPf *d) {
    switch ((MgPfTag)d->tag) {
    case MG_PF_HYP:
        return RC_MK1_intern(C_Pf_hyp, RC_IMM(d->n));
    case MG_PF_KNOWN:
        return RC_MK1_intern(C_Pf_known, aby_enc_name(d->n));
    case MG_PF_TMAP:
        return RC_MK2_intern(C_Pf_termApp, aby_enc_pf(d->p), aby_enc_tm(d->t, 0u, 0u));
    case MG_PF_PFAP:
        return RC_MK2_intern(C_Pf_proofApp, aby_enc_pf(d->p), aby_enc_pf(d->q));
    case MG_PF_PLAM:
        return RC_MK2_intern(C_Pf_proofLam, aby_enc_tm(d->t, 0u, 0u), aby_enc_pf(d->p));
    case MG_PF_TLAM:
        return RC_MK2_intern(C_Pf_termLam, aby_enc_tp(d->tp, 0u, 0u), aby_enc_pf(d->p));
    case MG_PF_TPAP:
        return RC_MK2_intern(C_Pf_typeApp, aby_enc_pf(d->p), aby_enc_tp(d->tp, 0u, 0u));
    case MG_PF_TPLAM:
        return RC_MK1_intern(C_Pf_typeLam, aby_enc_pf(d->p));
    case MG_PF_GPA:
        aby_fail("unsupported GPA leaf in aby proof");
    }
    aby_fail("unknown MgPf tag");
}

static MgTp *aby_dec_tp(MgStore *s, T *x) {
    if (!x || !RC_IS_INODE(x))
        return NULL;
    switch (RC_TAG_intern(x)) {
    case C_Tp_var:
        return mg_tp_var(s, (uint32_t)RC_IMM_VAL(RC_KID_intern(x, 0)));
    case C_Tp_prop:
        return mg_tp_prop(s);
    case C_Tp_base:
        return mg_tp_base(s, (uint32_t)RC_IMM_VAL(RC_KID_intern(x, 0)));
    case C_Tp_arr: {
        MgTp *a = aby_dec_tp(s, RC_KID_intern(x, 0));
        MgTp *b = a ? aby_dec_tp(s, RC_KID_intern(x, 1)) : NULL;
        return b ? mg_tp_arr(s, a, b) : NULL;
    }
    case C_Tp_all: {
        MgTp *a = aby_dec_tp(s, RC_KID_intern(x, 0));
        return a ? mg_tp_all(s, a) : NULL;
    }
    default:
        return NULL;
    }
}

static MgTm *aby_dec_tm(MgStore *s, T *x) {
    if (!x || !RC_IS_INODE(x))
        return NULL;
    switch (RC_TAG_intern(x)) {
    case C_Tm_db:
        return mg_tm_db(s, (uint32_t)RC_IMM_VAL(RC_KID_intern(x, 0)));
    case C_Tm_named:
        return mg_tm_name(s, aby_dec_name(RC_KID_intern(x, 0)));
    case C_Tm_prim:
        return mg_tm_prim(s, (uint32_t)RC_IMM_VAL(RC_KID_intern(x, 0)));
    case C_Tm_app: {
        MgTm *f = aby_dec_tm(s, RC_KID_intern(x, 0));
        MgTm *arg = f ? aby_dec_tm(s, RC_KID_intern(x, 1)) : NULL;
        return arg ? mg_tm_ap(s, f, arg) : NULL;
    }
    case C_Tm_lam: {
        MgTp *tp = aby_dec_tp(s, RC_KID_intern(x, 0));
        MgTm *b = tp ? aby_dec_tm(s, RC_KID_intern(x, 1)) : NULL;
        return b ? mg_tm_lam(s, tp, b) : NULL;
    }
    case C_Tm_imp: {
        MgTm *p = aby_dec_tm(s, RC_KID_intern(x, 0));
        MgTm *q = p ? aby_dec_tm(s, RC_KID_intern(x, 1)) : NULL;
        return q ? mg_tm_imp(s, p, q) : NULL;
    }
    case C_Tm_all: {
        MgTp *tp = aby_dec_tp(s, RC_KID_intern(x, 0));
        MgTm *b = tp ? aby_dec_tm(s, RC_KID_intern(x, 1)) : NULL;
        return b ? mg_tm_all(s, tp, b) : NULL;
    }
    case C_Tm_typeApp: {
        MgTm *f = aby_dec_tm(s, RC_KID_intern(x, 0));
        MgTp *tp = f ? aby_dec_tp(s, RC_KID_intern(x, 1)) : NULL;
        return tp ? mg_tm_tap(s, f, tp) : NULL;
    }
    case C_Tm_typeLam: {
        MgTm *b = aby_dec_tm(s, RC_KID_intern(x, 0));
        return b ? mg_tm_tlam(s, b) : NULL;
    }
    case C_Tm_typeAll: {
        MgTm *b = aby_dec_tm(s, RC_KID_intern(x, 0));
        return b ? mg_tm_tall(s, b) : NULL;
    }
    default:
        return NULL;
    }
}

static MgPf *aby_dec_pf(MgStore *s, T *x) {
    if (!x || !RC_IS_INODE(x))
        return NULL;
    switch (RC_TAG_intern(x)) {
    case C_Pf_hyp:
        return mg_pf_hyp(s, (uint32_t)RC_IMM_VAL(RC_KID_intern(x, 0)));
    case C_Pf_known:
        return mg_pf_known(s, aby_dec_name(RC_KID_intern(x, 0)));
    case C_Pf_termApp: {
        MgPf *d = aby_dec_pf(s, RC_KID_intern(x, 0));
        MgTm *m = d ? aby_dec_tm(s, RC_KID_intern(x, 1)) : NULL;
        return m ? mg_pf_tmap(s, d, m) : NULL;
    }
    case C_Pf_proofApp: {
        MgPf *d = aby_dec_pf(s, RC_KID_intern(x, 0));
        MgPf *q = d ? aby_dec_pf(s, RC_KID_intern(x, 1)) : NULL;
        return q ? mg_pf_pfap(s, d, q) : NULL;
    }
    case C_Pf_proofLam: {
        MgTm *p = aby_dec_tm(s, RC_KID_intern(x, 0));
        MgPf *d = p ? aby_dec_pf(s, RC_KID_intern(x, 1)) : NULL;
        return d ? mg_pf_plam(s, p, d) : NULL;
    }
    case C_Pf_termLam: {
        MgTp *tp = aby_dec_tp(s, RC_KID_intern(x, 0));
        MgPf *d = tp ? aby_dec_pf(s, RC_KID_intern(x, 1)) : NULL;
        return d ? mg_pf_tlam(s, tp, d) : NULL;
    }
    case C_Pf_typeApp: {
        MgPf *d = aby_dec_pf(s, RC_KID_intern(x, 0));
        MgTp *tp = d ? aby_dec_tp(s, RC_KID_intern(x, 1)) : NULL;
        return tp ? mg_pf_tpap(s, d, tp) : NULL;
    }
    case C_Pf_typeLam: {
        MgPf *d = aby_dec_pf(s, RC_KID_intern(x, 0));
        return d ? mg_pf_tplam(s, d) : NULL;
    }
    default:
        return NULL;
    }
}

/* Collect transparent definitions transitively reachable from `m` into `defs`. */
static T *aby_collect_defs(const MgAbyCompiledInput *in, const MgTm *m, AbyIdSet *seen, T *defs) {
    if (!m || !in->delta_lookup)
        return defs;
    switch ((MgTmTag)m->tag) {
    case MG_TM_NAME: {
        if (idset_has(seen, m->n))
            return defs;
        if (!idset_add(seen, m->n))
            aby_fail("out of memory collecting definitions");
        uint32_t levels = 0u;
        const MgTm *body_tm = in->delta_lookup(in->delta_ctx, m->n, &levels);
        if (!body_tm)
            return defs;
        defs = aby_collect_defs(in, body_tm, seen, defs);
        T *body = aby_enc_tm(body_tm, levels, 0u);
        for (uint32_t i = 0; i < levels; ++i)
            body = RC_MK1_intern(C_Tm_typeLam, body);
        T *args[3] = {defs, aby_enc_name(m->n), RC_MK1_intern(C_de_def, body)};
        T *next = rc_call(C_dt_put, args);
        if (!next)
            aby_fail("dt.put failed");
        return next;
    }
    case MG_TM_AP:
    case MG_TM_IMP:
        defs = aby_collect_defs(in, m->f, seen, defs);
        return aby_collect_defs(in, m->x, seen, defs);
    case MG_TM_LAM:
    case MG_TM_ALL:
    case MG_TM_TAP:
    case MG_TM_TLAM:
    case MG_TM_TALL:
        return aby_collect_defs(in, m->f, seen, defs);
    case MG_TM_DB:
    case MG_TM_PRIM:
        return defs;
    }
    return defs;
}

MgPf *mg_aby_compiled_run(const MgAbyCompiledInput *in, MgAbyCompiledResult *out) {
    volatile MgAbyOutcome res_outcome = MG_ABY_ERROR;
    volatile uint64_t res_steps = 0u;
    volatile uint32_t res_depth = 0u;
    AbyIdSet *volatile seen = in && in->store && in->claim ? calloc(1, sizeof(*seen)) : NULL;
    if (!seen) {
        if (out)
            *out = (MgAbyCompiledResult){.outcome = MG_ABY_ERROR, .no_memory = in && in->store && in->claim};
        return NULL;
    }
    MgPf *volatile candidate = NULL;
    const uint64_t store_failures = in->store->resource_failures + in->store->capacity_failures;

    pthread_mutex_lock(&aby_lock);
    aby_no_memory = false;

    if (setjmp(aby_failure) != 0) {
        candidate = NULL;
        res_outcome = MG_ABY_ERROR;
        res_steps = 0u;
        res_depth = 0u;
    } else {
        aby_guarded = true;
        aby_start();
        rc_intern_begin();
        rc_memo_clear();
        rc_runtime_reset();

        T *defs = RC_NUL_intern(C_dt_nil);
        defs = aby_collect_defs(in, in->claim, seen, defs);
        for (uint32_t i = 0; i < in->hyp_count; ++i)
            defs = aby_collect_defs(in, in->hyps[i], seen, defs);
        for (uint32_t i = 0; i < in->hint_count; ++i)
            defs = aby_collect_defs(in, in->hint_props[i], seen, defs);

        /* Build FactList: local hypotheses (Pf.hyp 0 .. hyp_count-1) first, then named hints. */
        T *facts = RC_NUL_intern(C_facts_nil);
        for (uint32_t i = in->hint_count; i-- > 0;) {
            T *hp = aby_enc_tm(in->hint_props[i], 0u, 0u);
            T *hd = aby_enc_pf(in->hint_pfs[i]);
            facts = RC_MK3_intern(C_facts_cons, hp, hd, facts);
        }
        for (uint32_t i = in->hyp_count; i-- > 0;) {
            T *hp = aby_enc_tm(in->hyps[i], 0u, 0u);
            T *hd = RC_MK1_intern(C_Pf_hyp, RC_IMM(i));
            facts = RC_MK3_intern(C_facts_cons, hp, hd, facts);
        }

        T *goal = aby_enc_tm(in->claim, 0u, 0u);
        T *args[5] = {defs, facts, goal, RC_IMM(in->max_steps), RC_IMM(in->max_depth)};
        T *res = rc_call(C_aby_run, args);
        if (!res || !RC_IS_HEAP(res)) {
            res_outcome = MG_ABY_ERROR;
        } else if (res->tag == C_ao_proved) {
            uint64_t rem = RC_IMM_VAL(res->k[1]);
            res_depth = (uint32_t)RC_IMM_VAL(res->k[2]);
            res_steps = rem <= in->max_steps ? (in->max_steps - rem) : in->max_steps;
            candidate = aby_dec_pf(in->store, res->k[0]);
            res_outcome = candidate ? MG_ABY_PROVED : MG_ABY_ERROR;
        } else if (res->tag == C_ao_out_steps) {
            res_steps = in->max_steps;
            res_depth = (uint32_t)RC_IMM_VAL(res->k[1]);
            res_outcome = MG_ABY_EXHAUSTED_STEPS;
        } else if (res->tag == C_ao_out_depth) {
            uint64_t rem = RC_IMM_VAL(res->k[0]);
            res_depth = (uint32_t)RC_IMM_VAL(res->k[1]);
            res_steps = rem <= in->max_steps ? (in->max_steps - rem) : in->max_steps;
            res_outcome = MG_ABY_EXHAUSTED_DEPTH;
        } else {
            res_outcome = MG_ABY_ERROR;
        }
    }

    aby_guarded = false;
    if (aby_started) {
        rc_memo_clear();
        rc_runtime_reset();
        rc_intern_free();
    }
    bool no_memory = aby_no_memory ||
        in->store->resource_failures + in->store->capacity_failures != store_failures;

#ifdef RC_CHECK_NATIVE
    fprintf(stderr, "[mgaby RC_CHECK_NATIVE] checked=%" PRIu64 " differed=%" PRIu64 "\n",
            mgaby_rc_checked, mgaby_rc_differed);
    if (mgaby_rc_differed != 0)
        abort();
#endif
    pthread_mutex_unlock(&aby_lock);

    free(seen->ids);
    free(seen);
    if (out)
        *out = (MgAbyCompiledResult){.outcome = res_outcome, .steps = res_steps, .depth_reached = res_depth,
                                     .no_memory = no_memory && res_outcome == MG_ABY_ERROR};
    return candidate;
}
