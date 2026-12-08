/*
 * mg_tcalc_kernel.c - In-process Transform (tcalc) host for MegalodonKernel.
 *
 * Drop-in implementation of the mg_ck_* API (native/megalodon/mg_compiled_kernel.h)
 * backed directly by the demand-read Transform program
 * tests/tcalc/modules/megalodon_kernel.tcalc executed in-process through
 * native/tcalc/tcalc_core.h (delta set-store saturation).
 *
 * Nothing in this file modifies the default/compiled kernel or calls hand-written
 * Megalodon inference/conversion rules: every kernel judgment is answered by
 * saturating (demand ...) in megalodon_kernel.tcalc.
 *
 * Runtime modes (env MG_TCALC_MODE):
 *   reuse-prog  (default) Parse & plan megalodon_kernel.tcalc once; maintain
 *                         thy.idx incrementally in one TcTerms; append demands
 *                         to the pre-planned TcProgram.
 *   fresh-incr            One TcTerms + incremental thy.idx; fresh TcProgram
 *                         (re-parsed and re-planned) per call.
 *   fresh-full            Fresh TcTerms + fresh TcProgram + full MgTheory
 *                         re-encoding on every call (stateless baseline).
 *
 * Optional env vars:
 *   MG_TCALC_PROGRAM      Path to megalodon_kernel.tcalc.
 *   MG_TCALC_BUDGET       Exploration step/work budget per call (default 200000).
 *   MG_TCALC_TRACE=1      Emit per-call JSON/TSV breakdown to stderr.
 */

#define _POSIX_C_SOURCE 200809L

#include "mg_compiled_kernel.h"
#include "mg_hash.h"
#include "native/tcalc/tcalc_core.h"
#include "native/tcalc/tcalc_syntax.h"

#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef enum {
    TCK_MODE_REUSE_PROG = 0,
    TCK_MODE_FRESH_INCR = 1,
    TCK_MODE_FRESH_FULL = 2,
} TckMode;

/* Cached symbol ids inside a TcTerms table. */
typedef struct {
    TcTerm s_demand, s_value, s_identity;
    TcTerm s_nat_z, s_nat_s;
    TcTerm s_bool_t, s_bool_f, s_yes;
    TcTerm s_nm_nil, s_nm_o, s_nm_i;
    TcTerm s_names_nil, s_names_cons;
    TcTerm s_tp_var, s_tp_prop, s_tp_base, s_tp_arr, s_tp_all;
    TcTerm s_tm_db, s_tm_named, s_tm_prim, s_tm_app, s_tm_lam;
    TcTerm s_tm_imp, s_tm_all, s_tm_tapp, s_tm_tlam, s_tm_tall;
    TcTerm s_pf_hyp, s_pf_known, s_pf_tmap, s_pf_pfap, s_pf_plam;
    TcTerm s_pf_tlam, s_pf_tpap, s_pf_tplam;
    TcTerm s_tps_nil, s_tps_cons, s_tms_nil, s_tms_cons, s_ctx;
    TcTerm s_prim_none, s_prim_some, s_prims_nil, s_prims_cons;
    TcTerm s_te_absent, s_te_param, s_te_def;
    TcTerm s_ke_absent, s_ke_known;
    TcTerm s_se_absent, s_se_param, s_se_known;
    TcTerm s_ka_axiom, s_ka_hole, s_ka_thm;
    TcTerm s_ns_nil, s_ns_node, s_deps;
    TcTerm s_km_absent, s_km_entry;
    TcTerm s_tt_nil, s_tt_node, s_kt_nil, s_kt_node, s_st_nil, s_st_node;
    TcTerm s_tenv, s_thy_idx;
    TcTerm s_whc_lam, s_whc_tlam, s_whc_imp, s_whc_all, s_whc_tall, s_whc_neu;
    /* Judgments */
    TcTerm s_thy_admit_param, s_thy_admit_def, s_thy_admit_axiom;
    TcTerm s_thy_admit_hole, s_thy_fill_hole, s_thy_admit_thm;
    TcTerm s_thy_conjecture, s_thy_fresh_known, s_thy_check_thm_deps;
    TcTerm s_thy_known_meta;
    TcTerm s_thm_check, s_thm_check_lazy;
    TcTerm s_pf_check_ref, s_pf_check_lazy, s_pf_deps;
    TcTerm s_deps_resolve, s_kt_get_meta, s_ns_has;
    TcTerm s_tm_infer_env, s_tm_isprop_env, s_tm_conv;
    TcTerm s_conv_typed, s_conv_lazy, s_tm_nf, s_tm_norm_tt;
    TcTerm s_pf_ref, s_pf_lazy, s_tm_infer, s_nf_app, s_nf_tapp;
    TcTerm s_delta_named, s_delta_tt_named, s_tm_norm;
    TcTerm s_ctx_safe, s_tms_formed_env, s_tm_prot, s_whnf_head;
    TcTerm s_tm_inst, s_tp_plain, s_tms_shift1, s_tm_tinst;
    /* Pre-built nullary expressions */
    TcTerm e_nat_z, e_bool_t, e_bool_f, e_yes;
    TcTerm e_nm_nil, e_names_nil;
    TcTerm e_tp_prop, e_tps_nil, e_tms_nil;
    TcTerm e_prim_none, e_prims_nil;
    TcTerm e_te_absent, e_ke_absent, e_se_absent;
    TcTerm e_ka_axiom, e_ka_hole, e_ka_thm;
    TcTerm e_ns_nil, e_deps_empty;
    TcTerm e_tt_nil, e_kt_nil, e_st_nil;
    /* Nat cache */
    TcTerm *nats;
    uint32_t nat_cap;
} TckSyms;

typedef struct {
    char name[32];
    uint64_t calls;
    uint64_t encode_ns;
    uint64_t parse_ns;
    uint64_t plan_ns;
    uint64_t explore_ns;
    uint64_t decode_ns;
    uint64_t states;
    uint64_t work;
    uint64_t patterns_tried;
    uint64_t atoms_met;
    uint64_t unifications;
    uint64_t matches;
    uint64_t atoms_stored;
    uint64_t indexes;
} TckJudgStat;

#define TCK_MAX_JUDG_STATS 32

typedef struct {
    uint64_t parse_ns;
    uint64_t plan_ns;
    uint64_t sync_ns;
    uint64_t encode_ns;
    uint64_t explore_ns;
    uint64_t decode_ns;
    uint64_t calls;
    uint64_t states;
    uint64_t work;
    uint64_t patterns_tried;
    uint64_t atoms_met;
    uint64_t unifications;
    uint64_t matches;
    uint64_t atoms_stored;
    uint64_t indexes;
    uint64_t parse_count;
    uint64_t plan_count;
    uint32_t njudg;
    TckJudgStat judg[TCK_MAX_JUDG_STATS];
} TckProfile;

struct MgCkState {
    TckMode mode;
    uint64_t budget;
    bool trace;

    /* Loaded program text (immutable, shared across parses). */
    char *prog_path;
    char *prog_text;
    size_t prog_len;

    /* Active term table + optional persistent TcProgram. */
    TcTerms *terms;
    TckSyms syms;
    TcProgram *prog;
    TcInterpretation how;
    bool prog_planned;
    uint64_t prev_weighted_values;

    /* Incremental theory mirror in `terms` (when mode != FRESH_FULL). */
    bool has_base;
    uint64_t theory_identity;
    uint64_t synced_rev;
    uint64_t synced_decl_len;
    uint32_t synced_assoc_len;
    uint32_t synced_withdrawal_len;
    uint32_t synced_fill_len;
    uint64_t nseq;
    TcTerm prims_t, rs_t, tt_t, tenv_t, kt_t, sp_t, sk_t, thy_t;
    uint8_t *name_reserved_added;
    uint32_t name_cap;

    /* Pending Deps term from most recent theorem/fill check. */
    uint32_t pending_deps_name;
    const MgPf *pending_deps_proof;
    TcTerm pending_deps_kt;
    TcTerm pending_deps_val;

    /* Stats */
    MgCkStats stats;
    TckProfile prof;
};

static pthread_mutex_t g_tck_lock = PTHREAD_MUTEX_INITIALIZER;
static bool g_tck_timing = false;
static TckProfile g_tck_last_prof;
static TckMode g_tck_last_mode = TCK_MODE_REUSE_PROG;
static char g_tck_last_path[512] = {0};

static inline uint64_t tck_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

static TcTerm mk_sym(TcTerms *t, const char *s) {
    return tc_symbol(t, s, strlen(s));
}
static TcTerm mk0(TcTerms *t, TcTerm h) {
    return tc_expression(t, &h, 1);
}
static TcTerm mk1(TcTerms *t, TcTerm h, TcTerm a) {
    TcTerm v[2] = {h, a};
    return tc_expression(t, v, 2);
}
static TcTerm mk2(TcTerms *t, TcTerm h, TcTerm a, TcTerm b) {
    TcTerm v[3] = {h, a, b};
    return tc_expression(t, v, 3);
}
static TcTerm mk3(TcTerms *t, TcTerm h, TcTerm a, TcTerm b, TcTerm c) {
    TcTerm v[4] = {h, a, b, c};
    return tc_expression(t, v, 4);
}
static TcTerm mk4(TcTerms *t, TcTerm h, TcTerm a, TcTerm b, TcTerm c, TcTerm d) {
    TcTerm v[5] = {h, a, b, c, d};
    return tc_expression(t, v, 5);
}
static TcTerm mk5(TcTerms *t, TcTerm h, TcTerm a, TcTerm b, TcTerm c, TcTerm d, TcTerm e) {
    TcTerm v[6] = {h, a, b, c, d, e};
    return tc_expression(t, v, 6);
}
static TcTerm mk6(TcTerms *t, TcTerm h, TcTerm a, TcTerm b, TcTerm c, TcTerm d, TcTerm e, TcTerm f) {
    TcTerm v[7] = {h, a, b, c, d, e, f};
    return tc_expression(t, v, 7);
}

static bool tck_syms_init(TcTerms *t, TckSyms *s) {
    memset(s, 0, sizeof(*s));
#define SYM(field, lit) do { s->field = mk_sym(t, lit); if (!s->field) return false; } while (0)
    SYM(s_demand, "demand");
    SYM(s_value, "value");
    SYM(s_identity, "identity");
    SYM(s_nat_z, "nat.z");
    SYM(s_nat_s, "nat.s");
    SYM(s_bool_t, "bool.t");
    SYM(s_bool_f, "bool.f");
    SYM(s_yes, "yes");
    SYM(s_nm_nil, "nm.nil");
    SYM(s_nm_o, "nm.o");
    SYM(s_nm_i, "nm.i");
    SYM(s_names_nil, "names.nil");
    SYM(s_names_cons, "names.cons");
    SYM(s_tp_var, "Tp.var");
    SYM(s_tp_prop, "Tp.prop");
    SYM(s_tp_base, "Tp.base");
    SYM(s_tp_arr, "Tp.arr");
    SYM(s_tp_all, "Tp.all");
    SYM(s_tm_db, "Tm.db");
    SYM(s_tm_named, "Tm.named");
    SYM(s_tm_prim, "Tm.prim");
    SYM(s_tm_app, "Tm.app");
    SYM(s_tm_lam, "Tm.lam");
    SYM(s_tm_imp, "Tm.imp");
    SYM(s_tm_all, "Tm.all");
    SYM(s_tm_tapp, "Tm.typeApp");
    SYM(s_tm_tlam, "Tm.typeLam");
    SYM(s_tm_tall, "Tm.typeAll");
    SYM(s_pf_hyp, "Pf.hyp");
    SYM(s_pf_known, "Pf.known");
    SYM(s_pf_tmap, "Pf.termApp");
    SYM(s_pf_pfap, "Pf.proofApp");
    SYM(s_pf_plam, "Pf.proofLam");
    SYM(s_pf_tlam, "Pf.termLam");
    SYM(s_pf_tpap, "Pf.typeApp");
    SYM(s_pf_tplam, "Pf.typeLam");
    SYM(s_tps_nil, "tps.nil");
    SYM(s_tps_cons, "tps.cons");
    SYM(s_tms_nil, "tms.nil");
    SYM(s_tms_cons, "tms.cons");
    SYM(s_ctx, "ctx");
    SYM(s_prim_none, "prim.none");
    SYM(s_prim_some, "prim.some");
    SYM(s_prims_nil, "prims.nil");
    SYM(s_prims_cons, "prims.cons");
    SYM(s_te_absent, "te.absent");
    SYM(s_te_param, "te.param");
    SYM(s_te_def, "te.def");
    SYM(s_ke_absent, "ke.absent");
    SYM(s_ke_known, "ke.known");
    SYM(s_se_absent, "se.absent");
    SYM(s_se_param, "se.param");
    SYM(s_se_known, "se.known");
    SYM(s_ka_axiom, "ka.axiom");
    SYM(s_ka_hole, "ka.hole");
    SYM(s_ka_thm, "ka.thm");
    SYM(s_ns_nil, "ns.nil");
    SYM(s_ns_node, "ns.node");
    SYM(s_deps, "deps");
    SYM(s_km_absent, "km.absent");
    SYM(s_km_entry, "km.entry");
    SYM(s_tt_nil, "tt.nil");
    SYM(s_tt_node, "tt.node");
    SYM(s_kt_nil, "kt.nil");
    SYM(s_kt_node, "kt.node");
    SYM(s_st_nil, "st.nil");
    SYM(s_st_node, "st.node");
    SYM(s_tenv, "tenv");
    SYM(s_thy_idx, "thy.idx");
    SYM(s_whc_lam, "whc.lam");
    SYM(s_whc_tlam, "whc.tlam");
    SYM(s_whc_imp, "whc.imp");
    SYM(s_whc_all, "whc.all");
    SYM(s_whc_tall, "whc.tall");
    SYM(s_whc_neu, "whc.neu");
    SYM(s_thy_admit_param, "thy.admit-param");
    SYM(s_thy_admit_def, "thy.admit-def");
    SYM(s_thy_admit_axiom, "thy.admit-axiom");
    SYM(s_thy_admit_hole, "thy.admit-hole");
    SYM(s_thy_fill_hole, "thy.fill-hole");
    SYM(s_thy_admit_thm, "thy.admit-thm");
    SYM(s_thy_conjecture, "thy.conjecture");
    SYM(s_thy_fresh_known, "thy.fresh-known");
    SYM(s_thy_check_thm_deps, "thy.check-thm-deps");
    SYM(s_thy_known_meta, "thy.known-meta");
    SYM(s_thm_check, "thm.check");
    SYM(s_thm_check_lazy, "thm.check.lazy");
    SYM(s_pf_check_ref, "pf.check.ref");
    SYM(s_pf_check_lazy, "pf.check.lazy");
    SYM(s_pf_deps, "pf.deps");
    SYM(s_deps_resolve, "deps.resolve");
    SYM(s_kt_get_meta, "kt.get-meta");
    SYM(s_ns_has, "ns.has");
    SYM(s_tm_infer_env, "tm.infer.env");
    SYM(s_tm_isprop_env, "tm.isprop.env");
    SYM(s_tm_conv, "tm.conv");
    SYM(s_conv_typed, "conv.typed");
    SYM(s_conv_lazy, "conv.lazy");
    SYM(s_tm_nf, "tm.nf");
    SYM(s_tm_norm_tt, "tm.norm.tt");
    SYM(s_pf_ref, "pf.ref");
    SYM(s_pf_lazy, "pf.lazy");
    SYM(s_tm_infer, "tm.infer");
    SYM(s_nf_app, "nf.app");
    SYM(s_nf_tapp, "nf.tapp");
    SYM(s_delta_named, "delta.named");
    SYM(s_delta_tt_named, "delta.tt.named");
    SYM(s_tm_norm, "tm.norm");
    SYM(s_ctx_safe, "ctx.safe");
    SYM(s_tms_formed_env, "tms.formed.env");
    SYM(s_tm_prot, "tm.prot");
    SYM(s_whnf_head, "whnf.head");
    SYM(s_tm_inst, "tm.inst");
    SYM(s_tp_plain, "tp.plain");
    SYM(s_tms_shift1, "tms.shift1");
    SYM(s_tm_tinst, "tm.tinst");
#undef SYM

    s->e_nat_z = mk0(t, s->s_nat_z);
    s->e_bool_t = mk0(t, s->s_bool_t);
    s->e_bool_f = mk0(t, s->s_bool_f);
    s->e_yes = mk0(t, s->s_yes);
    s->e_nm_nil = mk0(t, s->s_nm_nil);
    s->e_names_nil = mk0(t, s->s_names_nil);
    s->e_tp_prop = mk0(t, s->s_tp_prop);
    s->e_tps_nil = mk0(t, s->s_tps_nil);
    s->e_tms_nil = mk0(t, s->s_tms_nil);
    s->e_prim_none = mk0(t, s->s_prim_none);
    s->e_prims_nil = mk0(t, s->s_prims_nil);
    s->e_te_absent = mk0(t, s->s_te_absent);
    s->e_ke_absent = mk0(t, s->s_ke_absent);
    s->e_se_absent = mk0(t, s->s_se_absent);
    s->e_ka_axiom = mk0(t, s->s_ka_axiom);
    s->e_ka_hole = mk0(t, s->s_ka_hole);
    s->e_ka_thm = mk0(t, s->s_ka_thm);
    s->e_ns_nil = mk0(t, s->s_ns_nil);
    s->e_deps_empty = mk2(t, s->s_deps, s->e_ns_nil, s->e_ns_nil);
    s->e_tt_nil = mk0(t, s->s_tt_nil);
    s->e_kt_nil = mk0(t, s->s_kt_nil);
    s->e_st_nil = mk0(t, s->s_st_nil);

    return s->e_st_nil != 0;
}

static void tck_syms_free(TckSyms *s) {
    free(s->nats);
    s->nats = NULL;
    s->nat_cap = 0;
}

static TcTerm enc_nat(TcTerms *t, TckSyms *s, uint32_t n) {
    if (n == 0) return s->e_nat_z;
    if (n < s->nat_cap && s->nats[n]) return s->nats[n];
    if (n >= s->nat_cap) {
        uint32_t ncap = s->nat_cap ? s->nat_cap : 64u;
        while (ncap <= n) ncap *= 2u;
        TcTerm *arr = realloc(s->nats, (size_t)ncap * sizeof(*arr));
        if (!arr) return 0;
        memset(arr + s->nat_cap, 0, (size_t)(ncap - s->nat_cap) * sizeof(*arr));
        s->nats = arr;
        s->nat_cap = ncap;
        s->nats[0] = s->e_nat_z;
    }
    uint32_t k = n;
    while (k > 0 && !s->nats[k]) --k;
    TcTerm cur = s->nats[k];
    while (k < n) {
        cur = mk1(t, s->s_nat_s, cur);
        if (!cur) return 0;
        s->nats[++k] = cur;
    }
    return cur;
}

static TcTerm enc_name(TcTerms *t, TckSyms *s, uint32_t id) {
    if (id == 0u) return s->e_nm_nil;
    TcTerm tail = enc_name(t, s, id >> 1);
    if (!tail) return 0;
    return mk1(t, (id & 1u) ? s->s_nm_i : s->s_nm_o, tail);
}

static TcTerm enc_tp(TcTerms *t, TckSyms *s, const MgTp *a) {
    if (!a) return 0;
    switch (a->tag) {
    case MG_TP_VAR:  return mk1(t, s->s_tp_var, enc_nat(t, s, a->n));
    case MG_TP_PROP: return s->e_tp_prop;
    case MG_TP_BASE: return mk1(t, s->s_tp_base, enc_nat(t, s, a->n));
    case MG_TP_ARR:  return mk2(t, s->s_tp_arr, enc_tp(t, s, a->a), enc_tp(t, s, a->b));
    case MG_TP_ALL:  return mk1(t, s->s_tp_all, enc_tp(t, s, a->a));
    default:         return 0;
    }
}

static TcTerm enc_tm(TcTerms *t, TckSyms *s, const MgTm *m) {
    if (!m) return 0;
    switch (m->tag) {
    case MG_TM_DB:   return mk1(t, s->s_tm_db, enc_nat(t, s, m->n));
    case MG_TM_NAME: return mk1(t, s->s_tm_named, enc_name(t, s, m->n));
    case MG_TM_PRIM: return mk1(t, s->s_tm_prim, enc_nat(t, s, m->n));
    case MG_TM_AP:   return mk2(t, s->s_tm_app, enc_tm(t, s, m->f), enc_tm(t, s, m->x));
    case MG_TM_LAM:  return mk2(t, s->s_tm_lam, enc_tp(t, s, m->tp), enc_tm(t, s, m->f));
    case MG_TM_IMP:  return mk2(t, s->s_tm_imp, enc_tm(t, s, m->f), enc_tm(t, s, m->x));
    case MG_TM_ALL:  return mk2(t, s->s_tm_all, enc_tp(t, s, m->tp), enc_tm(t, s, m->f));
    case MG_TM_TAP:  return mk2(t, s->s_tm_tapp, enc_tm(t, s, m->f), enc_tp(t, s, m->tp));
    case MG_TM_TLAM: return mk1(t, s->s_tm_tlam, enc_tm(t, s, m->f));
    case MG_TM_TALL: return mk1(t, s->s_tm_tall, enc_tm(t, s, m->f));
    default:         return 0;
    }
}

static TcTerm enc_pf(TcTerms *t, TckSyms *s, const MgPf *pf, bool *had_gpa) {
    if (!pf) return 0;
    if (pf->has_gpa || pf->tag == MG_PF_GPA) {
        if (had_gpa) *had_gpa = true;
        return 0;
    }
    switch (pf->tag) {
    case MG_PF_HYP:   return mk1(t, s->s_pf_hyp, enc_nat(t, s, pf->n));
    case MG_PF_KNOWN: return mk1(t, s->s_pf_known, enc_name(t, s, pf->n));
    case MG_PF_TMAP:  return mk2(t, s->s_pf_tmap, enc_pf(t, s, pf->p, had_gpa), enc_tm(t, s, pf->t));
    case MG_PF_PFAP:  return mk2(t, s->s_pf_pfap, enc_pf(t, s, pf->p, had_gpa), enc_pf(t, s, pf->q, had_gpa));
    case MG_PF_PLAM:  return mk2(t, s->s_pf_plam, enc_tm(t, s, pf->t), enc_pf(t, s, pf->p, had_gpa));
    case MG_PF_TLAM:  return mk2(t, s->s_pf_tlam, enc_tp(t, s, pf->tp), enc_pf(t, s, pf->p, had_gpa));
    case MG_PF_TPAP:  return mk2(t, s->s_pf_tpap, enc_pf(t, s, pf->p, had_gpa), enc_tp(t, s, pf->tp));
    case MG_PF_TPLAM: return mk1(t, s->s_pf_tplam, enc_pf(t, s, pf->p, had_gpa));
    default:          return 0;
    }
}

static TcTerm enc_tplist(TcTerms *t, TckSyms *s, const MgTpList *l) {
    if (!l) return s->e_tps_nil;
    return mk2(t, s->s_tps_cons, enc_tp(t, s, l->head), enc_tplist(t, s, l->tail));
}

static TcTerm enc_tmlist(TcTerms *t, TckSyms *s, const MgTmList *l) {
    if (!l) return s->e_tms_nil;
    return mk2(t, s->s_tms_cons, enc_tm(t, s, l->head), enc_tmlist(t, s, l->tail));
}

static TcTerm enc_ctx(TcTerms *t, TckSyms *s, const MgCtx *ctx) {
    return mk3(t, s->s_ctx, enc_nat(t, s, ctx->depth),
               enc_tplist(t, s, ctx->terms), enc_tmlist(t, s, ctx->hyps));
}

/* ── Structural trie builders (exact bit-for-bit mirrors of tt.put/kt.put/st.put/ns.single) ── */

static TcTerm trie_ns_insert(TcTerms *t, TckSyms *s, TcTerm ns, uint32_t id) {
    if (ns == s->e_ns_nil) {
        if (id == 0u) return mk3(t, s->s_ns_node, s->e_bool_t, s->e_ns_nil, s->e_ns_nil);
        if (id & 1u) {
            TcTerm r = trie_ns_insert(t, s, s->e_ns_nil, id >> 1);
            return mk3(t, s->s_ns_node, s->e_bool_f, s->e_ns_nil, r);
        } else {
            TcTerm l = trie_ns_insert(t, s, s->e_ns_nil, id >> 1);
            return mk3(t, s->s_ns_node, s->e_bool_f, l, s->e_ns_nil);
        }
    }
    TcTerm b = tc_item(t, ns, 1);
    TcTerm l = tc_item(t, ns, 2);
    TcTerm r = tc_item(t, ns, 3);
    if (id == 0u) return mk3(t, s->s_ns_node, s->e_bool_t, l, r);
    if (id & 1u) return mk3(t, s->s_ns_node, b, l, trie_ns_insert(t, s, r, id >> 1));
    return mk3(t, s->s_ns_node, b, trie_ns_insert(t, s, l, id >> 1), r);
}

static TcTerm enc_nameset(TcTerms *t, TckSyms *s, const uint32_t *ids, uint32_t count) {
    TcTerm acc = s->e_ns_nil;
    for (uint32_t i = 0; i < count; ++i)
        acc = trie_ns_insert(t, s, acc, ids[i]);
    return acc;
}

static TcTerm enc_deps(TcTerms *t, TckSyms *s,
                       const uint32_t *axs, uint32_t naxs,
                       const uint32_t *hs, uint32_t nhs) {
    return mk2(t, s->s_deps, enc_nameset(t, s, axs, naxs), enc_nameset(t, s, hs, nhs));
}

static TcTerm trie_tt_put(TcTerms *t, TckSyms *s, TcTerm tt, uint32_t id, TcTerm entry, TcTerm rank) {
    if (tt == s->e_tt_nil) {
        if (id == 0u) return mk4(t, s->s_tt_node, entry, rank, s->e_tt_nil, s->e_tt_nil);
        if (id & 1u) {
            TcTerm r = trie_tt_put(t, s, s->e_tt_nil, id >> 1, entry, rank);
            return mk4(t, s->s_tt_node, s->e_te_absent, s->e_nat_z, s->e_tt_nil, r);
        } else {
            TcTerm l = trie_tt_put(t, s, s->e_tt_nil, id >> 1, entry, rank);
            return mk4(t, s->s_tt_node, s->e_te_absent, s->e_nat_z, l, s->e_tt_nil);
        }
    }
    TcTerm old_e = tc_item(t, tt, 1);
    TcTerm old_r = tc_item(t, tt, 2);
    TcTerm l = tc_item(t, tt, 3);
    TcTerm r = tc_item(t, tt, 4);
    if (id == 0u) return mk4(t, s->s_tt_node, entry, rank, l, r);
    if (id & 1u) return mk4(t, s->s_tt_node, old_e, old_r, l, trie_tt_put(t, s, r, id >> 1, entry, rank));
    return mk4(t, s->s_tt_node, old_e, old_r, trie_tt_put(t, s, l, id >> 1, entry, rank), r);
}

static TcTerm trie_kt_put(TcTerms *t, TckSyms *s, TcTerm kt, uint32_t id,
                          TcTerm entry, TcTerm auth, TcTerm deps) {
    if (kt == s->e_kt_nil) {
        if (id == 0u) return mk5(t, s->s_kt_node, entry, auth, deps, s->e_kt_nil, s->e_kt_nil);
        if (id & 1u) {
            TcTerm r = trie_kt_put(t, s, s->e_kt_nil, id >> 1, entry, auth, deps);
            return mk5(t, s->s_kt_node, s->e_ke_absent, s->e_ka_thm, s->e_deps_empty, s->e_kt_nil, r);
        } else {
            TcTerm l = trie_kt_put(t, s, s->e_kt_nil, id >> 1, entry, auth, deps);
            return mk5(t, s->s_kt_node, s->e_ke_absent, s->e_ka_thm, s->e_deps_empty, l, s->e_kt_nil);
        }
    }
    TcTerm old_e = tc_item(t, kt, 1);
    TcTerm old_a = tc_item(t, kt, 2);
    TcTerm old_d = tc_item(t, kt, 3);
    TcTerm l = tc_item(t, kt, 4);
    TcTerm r = tc_item(t, kt, 5);
    if (id == 0u) return mk5(t, s->s_kt_node, entry, auth, deps, l, r);
    if (id & 1u) return mk5(t, s->s_kt_node, old_e, old_a, old_d, l, trie_kt_put(t, s, r, id >> 1, entry, auth, deps));
    return mk5(t, s->s_kt_node, old_e, old_a, old_d, trie_kt_put(t, s, l, id >> 1, entry, auth, deps), r);
}

static TcTerm trie_kt_lookup_deps(const TcTerms *t, const TckSyms *s, TcTerm kt, uint32_t id) {
    while (kt && tc_kind(t, kt) == TC_EXPRESSION && tc_length(t, kt) == 6 &&
           tc_item(t, kt, 0) == s->s_kt_node) {
        if (id == 0u) return tc_item(t, kt, 3);
        kt = (id & 1u) ? tc_item(t, kt, 5) : tc_item(t, kt, 4);
        id >>= 1;
    }
    return 0;
}

static TcTerm trie_st_put(TcTerms *t, TckSyms *s, TcTerm st, uint32_t id, TcTerm entry) {
    if (st == s->e_st_nil) {
        if (id == 0u) return mk3(t, s->s_st_node, entry, s->e_st_nil, s->e_st_nil);
        if (id & 1u) {
            TcTerm r = trie_st_put(t, s, s->e_st_nil, id >> 1, entry);
            return mk3(t, s->s_st_node, s->e_se_absent, s->e_st_nil, r);
        } else {
            TcTerm l = trie_st_put(t, s, s->e_st_nil, id >> 1, entry);
            return mk3(t, s->s_st_node, s->e_se_absent, l, s->e_st_nil);
        }
    }
    TcTerm old_e = tc_item(t, st, 1);
    TcTerm l = tc_item(t, st, 2);
    TcTerm r = tc_item(t, st, 3);
    if (id == 0u) return mk3(t, s->s_st_node, entry, l, r);
    if (id & 1u) return mk3(t, s->s_st_node, old_e, l, trie_st_put(t, s, r, id >> 1, entry));
    return mk3(t, s->s_st_node, old_e, trie_st_put(t, s, l, id >> 1, entry), r);
}

/* ── Decoders (TcTerm -> MgStore / MgKnownDeps) ───────────────────────── */

static uint32_t dec_nat(const TcTerms *t, const TckSyms *s, TcTerm v, bool *ok) {
    uint32_t acc = 0;
    while (v && tc_kind(t, v) == TC_EXPRESSION && tc_length(t, v) >= 1) {
        TcTerm h = tc_item(t, v, 0);
        if (h == s->s_nat_z && tc_length(t, v) == 1) { *ok = true; return acc; }
        if (h == s->s_nat_s && tc_length(t, v) == 2) { ++acc; v = tc_item(t, v, 1); continue; }
        break;
    }
    *ok = false;
    return 0;
}

static uint32_t dec_name(const TcTerms *t, const TckSyms *s, TcTerm v, bool *ok) {
    uint32_t acc = 0;
    uint32_t bit = 0;
    while (v && tc_kind(t, v) == TC_EXPRESSION && tc_length(t, v) >= 1) {
        TcTerm h = tc_item(t, v, 0);
        if (h == s->s_nm_nil && tc_length(t, v) == 1) { *ok = true; return acc; }
        if ((h == s->s_nm_o || h == s->s_nm_i) && tc_length(t, v) == 2 && bit < 32u) {
            if (h == s->s_nm_i) acc |= (1u << bit);
            ++bit;
            v = tc_item(t, v, 1);
            continue;
        }
        break;
    }
    *ok = false;
    return 0;
}

static MgTp *dec_tp(const TcTerms *t, const TckSyms *s, MgStore *st, TcTerm v) {
    if (!v || tc_kind(t, v) != TC_EXPRESSION || tc_length(t, v) < 1) return NULL;
    TcTerm h = tc_item(t, v, 0);
    uint32_t len = tc_length(t, v);
    bool ok = false;
    if (h == s->s_tp_prop && len == 1) return mg_tp_prop(st);
    if (h == s->s_tp_var && len == 2) {
        uint32_t n = dec_nat(t, s, tc_item(t, v, 1), &ok);
        return ok ? mg_tp_var(st, n) : NULL;
    }
    if (h == s->s_tp_base && len == 2) {
        uint32_t n = dec_nat(t, s, tc_item(t, v, 1), &ok);
        return ok ? mg_tp_base(st, n) : NULL;
    }
    if (h == s->s_tp_arr && len == 3) {
        MgTp *a = dec_tp(t, s, st, tc_item(t, v, 1));
        MgTp *b = a ? dec_tp(t, s, st, tc_item(t, v, 2)) : NULL;
        return b ? mg_tp_arr(st, a, b) : NULL;
    }
    if (h == s->s_tp_all && len == 2) {
        MgTp *a = dec_tp(t, s, st, tc_item(t, v, 1));
        return a ? mg_tp_all(st, a) : NULL;
    }
    return NULL;
}

static MgTm *dec_tm(const TcTerms *t, const TckSyms *s, MgStore *st, TcTerm v) {
    if (!v || tc_kind(t, v) != TC_EXPRESSION || tc_length(t, v) < 1) return NULL;
    TcTerm h = tc_item(t, v, 0);
    uint32_t len = tc_length(t, v);
    bool ok = false;
    if (h == s->s_tm_db && len == 2) {
        uint32_t n = dec_nat(t, s, tc_item(t, v, 1), &ok);
        return ok ? mg_tm_db(st, n) : NULL;
    }
    if (h == s->s_tm_named && len == 2) {
        uint32_t n = dec_name(t, s, tc_item(t, v, 1), &ok);
        return ok ? mg_tm_name(st, n) : NULL;
    }
    if (h == s->s_tm_prim && len == 2) {
        uint32_t n = dec_nat(t, s, tc_item(t, v, 1), &ok);
        return ok ? mg_tm_prim(st, n) : NULL;
    }
    if (h == s->s_tm_app && len == 3) {
        MgTm *f = dec_tm(t, s, st, tc_item(t, v, 1));
        MgTm *x = f ? dec_tm(t, s, st, tc_item(t, v, 2)) : NULL;
        return x ? mg_tm_ap(st, f, x) : NULL;
    }
    if (h == s->s_tm_lam && len == 3) {
        MgTp *a = dec_tp(t, s, st, tc_item(t, v, 1));
        MgTm *b = a ? dec_tm(t, s, st, tc_item(t, v, 2)) : NULL;
        return b ? mg_tm_lam(st, a, b) : NULL;
    }
    if (h == s->s_tm_imp && len == 3) {
        MgTm *p = dec_tm(t, s, st, tc_item(t, v, 1));
        MgTm *q = p ? dec_tm(t, s, st, tc_item(t, v, 2)) : NULL;
        return q ? mg_tm_imp(st, p, q) : NULL;
    }
    if (h == s->s_tm_all && len == 3) {
        MgTp *a = dec_tp(t, s, st, tc_item(t, v, 1));
        MgTm *b = a ? dec_tm(t, s, st, tc_item(t, v, 2)) : NULL;
        return b ? mg_tm_all(st, a, b) : NULL;
    }
    if (h == s->s_tm_tapp && len == 3) {
        MgTm *f = dec_tm(t, s, st, tc_item(t, v, 1));
        MgTp *a = f ? dec_tp(t, s, st, tc_item(t, v, 2)) : NULL;
        return a ? mg_tm_tap(st, f, a) : NULL;
    }
    if (h == s->s_tm_tlam && len == 2) {
        MgTm *b = dec_tm(t, s, st, tc_item(t, v, 1));
        return b ? mg_tm_tlam(st, b) : NULL;
    }
    if (h == s->s_tm_tall && len == 2) {
        MgTm *b = dec_tm(t, s, st, tc_item(t, v, 1));
        return b ? mg_tm_tall(st, b) : NULL;
    }
    return NULL;
}

typedef struct {
    uint32_t *v;
    uint32_t len, cap;
    bool nomem;
} TckU32Buf;

static int tck_u32_cmp(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a;
    uint32_t y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

static void tck_u32_push(TckU32Buf *buf, uint32_t id) {
    if (buf->nomem) return;
    if (buf->len == buf->cap) {
        uint32_t ncap = buf->cap ? buf->cap * 2u : 8u;
        uint32_t *nv = mg_sys_realloc(buf->v, (size_t)ncap * sizeof(uint32_t));
        if (!nv) { buf->nomem = true; return; }
        buf->v = nv;
        buf->cap = ncap;
    }
    buf->v[buf->len++] = id;
}

static void dec_nameset_walk(const TcTerms *t, const TckSyms *s, TcTerm ns,
                             uint32_t acc, uint32_t bit, TckU32Buf *buf) {
    if (!ns || buf->nomem || ns == s->e_ns_nil) return;
    if (tc_kind(t, ns) != TC_EXPRESSION || tc_length(t, ns) != 4 ||
        tc_item(t, ns, 0) != s->s_ns_node)
        return;
    TcTerm b = tc_item(t, ns, 1);
    TcTerm l = tc_item(t, ns, 2);
    TcTerm r = tc_item(t, ns, 3);
    if (b == s->e_bool_t) tck_u32_push(buf, acc);
    if (bit < 32u) {
        if (l != s->e_ns_nil) dec_nameset_walk(t, s, l, acc, bit + 1u, buf);
        if (r != s->e_ns_nil) dec_nameset_walk(t, s, r, acc | (1u << bit), bit + 1u, buf);
    }
}

static bool dec_nameset(const TcTerms *t, const TckSyms *s, TcTerm ns,
                        uint32_t **out_ids, uint32_t *out_count) {
    *out_ids = NULL;
    *out_count = 0u;
    if (!ns || ns == s->e_ns_nil) return true;
    TckU32Buf buf = {0};
    dec_nameset_walk(t, s, ns, 0u, 0u, &buf);
    if (buf.nomem) { mg_sys_free(buf.v); return false; }
    if (buf.len > 1u) qsort(buf.v, buf.len, sizeof(uint32_t), tck_u32_cmp);
    *out_ids = buf.v;
    *out_count = buf.len;
    return true;
}

static bool dec_deps(const TcTerms *t, const TckSyms *s, TcTerm d, MgKnownDeps *out) {
    memset(out, 0, sizeof(*out));
    if (!d || tc_kind(t, d) != TC_EXPRESSION || tc_length(t, d) != 3 ||
        tc_item(t, d, 0) != s->s_deps)
        return false;
    if (!dec_nameset(t, s, tc_item(t, d, 1), &out->axioms, &out->axiom_count) ||
        !dec_nameset(t, s, tc_item(t, d, 2), &out->holes, &out->hole_count)) {
        mg_known_deps_free(out);
        return false;
    }
    return true;
}

/* ── Program loading ──────────────────────────────────────────────────── */

static char *read_file_all(const char *path, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return NULL; }
    long sz = ftell(f);
    if (sz < 0) { fclose(f); return NULL; }
    rewind(f);
    char *buf = malloc((size_t)sz + 1u);
    if (!buf) { fclose(f); return NULL; }
    size_t got = fread(buf, 1, (size_t)sz, f);
    fclose(f);
    if (got != (size_t)sz) { free(buf); return NULL; }
    buf[got] = '\0';
    *out_len = got;
    return buf;
}

static bool tck_load_program_text(MgCkState *ck) {
    if (ck->prog_text) return true;
    const char *env = getenv("MG_TCALC_PROGRAM");
    const char *candidates[6];
    int nc = 0;
    if (env && *env) candidates[nc++] = env;
    candidates[nc++] = "tests/tcalc/modules/megalodon_kernel.tcalc";
    candidates[nc++] = "../../../tests/tcalc/modules/megalodon_kernel.tcalc";
    candidates[nc++] = "../../tests/tcalc/modules/megalodon_kernel.tcalc";
#ifdef MG_TCALC_DEFAULT_PATH
    candidates[nc++] = MG_TCALC_DEFAULT_PATH;
#endif
    for (int i = 0; i < nc; ++i) {
        size_t len = 0;
        char *txt = read_file_all(candidates[i], &len);
        if (txt) {
            ck->prog_text = txt;
            ck->prog_len = len;
            ck->prog_path = strdup(candidates[i]);
            snprintf(g_tck_last_path, sizeof(g_tck_last_path), "%s", candidates[i]);
            return true;
        }
    }
    return false;
}

static bool tck_parse_program(MgCkState *ck, TcTerms *terms, TcProgram **out_prog,
                              TcInterpretation *out_how, uint64_t *parse_ns, uint64_t *plan_ns) {
    uint64_t t0 = tck_now_ns();
    TcDeclarations decl = {0};
    TcSyntaxError err = {0};
    TcProgram *p = tc_read_program(terms, ck->prog_text, ck->prog_len, &decl, &err);
    uint64_t t1 = tck_now_ns();
    *parse_ns += (t1 - t0);
    ck->prof.parse_ns += (t1 - t0);
    ++ck->prof.parse_count;
    if (!p) {
        free(decl.region);
        fprintf(stderr, "mg_tcalc_kernel: parse failed at %zu:%zu: %s\n",
                err.line, err.column, err.message);
        return false;
    }
    TcInterpretation how = {
        .step = decl.has_step ? decl.step : TC_STEP_EVERY,
        .ask = decl.has_ask ? decl.ask : TC_ASK_AFTER_TELLS,
        .store = decl.has_store ? decl.store : TC_STORE_SET,
        .matches = decl.has_matches ? decl.matches : TC_MATCHES_SYMMETRIC,
        .budget = ck->budget,
        .backend = TC_BACKEND_C,
        .observe = TC_OBSERVE_OUTCOMES,
        .schedule = RUN_SCHEDULE_CANONICAL,
        .shortcuts = TC_SHORTCUTS_TAKEN,
    };
    free(decl.region);

    uint64_t tp0 = tck_now_ns();
    size_t plan_words = 0;
    const uint32_t *plan = tc_program_plans(p, &plan_words);
    uint64_t tp1 = tck_now_ns();
    *plan_ns += (tp1 - tp0);
    ck->prof.plan_ns += (tp1 - tp0);
    ++ck->prof.plan_count;
    if (!plan) {
        tc_program_free(p);
        return false;
    }
    *out_prog = p;
    *out_how = how;
    return true;
}

/* ── Incremental / full theory synchronization ────────────────────────── */

static bool tck_is_reserved_name(const MgTheory *t, uint32_t id) {
    const MgName *n = mg_name_get(&t->store, id);
    if (!n) return false;
    for (uint32_t i = 0; i < t->reserved_len; ++i)
        if (strcmp(n->text, t->reserved[i]) == 0) return true;
    return false;
}

static bool tck_ensure_reserved_cap(MgCkState *ck, uint32_t id) {
    if (id < ck->name_cap) return true;
    uint32_t ncap = ck->name_cap ? ck->name_cap : 256u;
    while (ncap <= id) ncap *= 2u;
    uint8_t *nr = realloc(ck->name_reserved_added, ncap);
    if (!nr) return false;
    memset(nr + ck->name_cap, 0, ncap - ck->name_cap);
    ck->name_reserved_added = nr;
    ck->name_cap = ncap;
    return true;
}

static TcTerm tck_build_thy_idx(TcTerms *terms, TckSyms *s,
                                TcTerm tenv, TcTerm rs, uint64_t nseq,
                                TcTerm kt, TcTerm sp, TcTerm sk) {
    return mk6(terms, s->s_thy_idx, tenv, rs, enc_nat(terms, s, (uint32_t)nseq), kt, sp, sk);
}

static TcTerm tck_encode_full_theory(TcTerms *terms, TckSyms *s, MgEnv env,
                                     TcTerm *out_tt, TcTerm *out_tenv, TcTerm *out_kt,
                                     uint32_t extra_reserved_id) {
    const MgTheory *t = env.theory;
    uint64_t rev = env.rev;

    TcTerm ps = s->e_prims_nil;
    for (uint32_t i = t->prim_len; i > 0u; --i) {
        MgTp *pt = t->prims[i - 1u];
        TcTerm entry = pt ? mk1(terms, s->s_prim_some, enc_tp(terms, s, pt)) : s->e_prim_none;
        ps = mk2(terms, s->s_prims_cons, entry, ps);
    }

    TcTerm rs = s->e_names_nil;
    for (uint32_t id = 1u; id < t->store.name_len; ++id) {
        if (tck_is_reserved_name(t, id))
            rs = mk2(terms, s->s_names_cons, enc_name(terms, s, id), rs);
    }
    if (extra_reserved_id && extra_reserved_id >= t->store.name_len &&
        tck_is_reserved_name(t, extra_reserved_id)) {
        rs = mk2(terms, s->s_names_cons, enc_name(terms, s, extra_reserved_id), rs);
    }

    TcTerm sp = s->e_st_nil;
    TcTerm sk = s->e_st_nil;
    for (uint32_t i = 0; i < t->assoc_len; ++i) {
        const MgAssociation *a = &t->assoc[i];
        if (a->ns == MG_NS_TERM)
            sp = trie_st_put(terms, s, sp, a->name, mk1(terms, s->s_se_param, enc_tp(terms, s, a->type)));
        else
            sk = trie_st_put(terms, s, sk, a->name, mk1(terms, s->s_se_known, enc_tm(terms, s, a->prop)));
    }

    TcTerm tt = s->e_tt_nil;
    TcTerm kt = s->e_kt_nil;
    uint64_t nseq = 0;
    for (uint64_t i = 0; i < t->decl_len; ++i) {
        const MgDecl *d = t->decls[i];
        if (d->added_rev > rev) break;
        if (!mg_env_decl_visible(env, d)) continue;
        switch (d->kind) {
        case MG_DECL_PARAMETER:
            tt = trie_tt_put(terms, s, tt, d->name,
                             mk1(terms, s->s_te_param, enc_tp(terms, s, d->type)),
                             enc_nat(terms, s, (uint32_t)d->seq));
            break;
        case MG_DECL_DEFINITION:
            tt = trie_tt_put(terms, s, tt, d->name,
                             mk2(terms, s->s_te_def, enc_tp(terms, s, d->type), enc_tm(terms, s, d->def)),
                             enc_nat(terms, s, (uint32_t)d->seq));
            break;
        case MG_DECL_AXIOM: {
            TcTerm ax = trie_ns_insert(terms, s, s->e_ns_nil, d->name);
            TcTerm dv = mk2(terms, s->s_deps, ax, s->e_ns_nil);
            kt = trie_kt_put(terms, s, kt, d->name,
                             mk1(terms, s->s_ke_known, enc_tm(terms, s, d->prop)),
                             s->e_ka_axiom, dv);
            break;
        }
        case MG_DECL_HOLE: {
            TcTerm auth, dv;
            if (d->filled_rev <= rev) {
                auth = s->e_ka_thm;
                dv = enc_deps(terms, s, d->fill_axioms, d->fill_axiom_count,
                              d->fill_holes, d->fill_hole_count);
            } else {
                auth = s->e_ka_hole;
                dv = mk2(terms, s->s_deps, s->e_ns_nil,
                         trie_ns_insert(terms, s, s->e_ns_nil, d->name));
            }
            kt = trie_kt_put(terms, s, kt, d->name,
                             mk1(terms, s->s_ke_known, enc_tm(terms, s, d->prop)),
                             auth, dv);
            break;
        }
        case MG_DECL_THEOREM: {
            TcTerm dv = (d->filled_rev <= rev)
                ? enc_deps(terms, s, d->fill_axioms, d->fill_axiom_count,
                           d->fill_holes, d->fill_hole_count)
                : enc_deps(terms, s, d->known_axioms, d->known_axiom_count,
                           d->known_holes, d->known_hole_count);
            kt = trie_kt_put(terms, s, kt, d->name,
                             mk1(terms, s->s_ke_known, enc_tm(terms, s, d->prop)),
                             s->e_ka_thm, dv);
            break;
        }
        default: break;
        }
        if (d->seq + 1u > nseq) nseq = d->seq + 1u;
    }

    for (uint32_t i = 0; i < t->fill_len; ++i) {
        const MgHoleFill *hf = &t->fills[i];
        if (hf->rev > rev) break;
        const MgDecl *d = hf->decl;
        if (!d || !mg_env_decl_visible(env, d)) continue;
        TcTerm dv = enc_deps(terms, s, d->fill_axioms, d->fill_axiom_count,
                             d->fill_holes, d->fill_hole_count);
        kt = trie_kt_put(terms, s, kt, d->name,
                         mk1(terms, s->s_ke_known, enc_tm(terms, s, d->prop)),
                         s->e_ka_thm, dv);
    }

    TcTerm tenv = mk2(terms, s->s_tenv, ps, tt);
    TcTerm thy = tck_build_thy_idx(terms, s, tenv, rs, nseq, kt, sp, sk);
    if (out_tt) *out_tt = tt;
    if (out_tenv) *out_tenv = tenv;
    if (out_kt) *out_kt = kt;
    return thy;
}

static bool tck_sync_incremental(MgCkState *ck, MgEnv env, uint32_t extra_reserved_id) {
    uint64_t t0 = tck_now_ns();
    const MgTheory *t = env.theory;
    uint64_t rev = env.rev;
    TcTerms *terms = ck->terms;
    TckSyms *s = &ck->syms;

    bool full_reset = !ck->has_base ||
                      ck->theory_identity != t->identity ||
                      rev < ck->synced_rev ||
                      t->withdrawal_len != ck->synced_withdrawal_len;

    bool tt_changed = full_reset;
    bool changed = full_reset;

    if (full_reset) {
        ck->theory_identity = t->identity;
        if (ck->name_reserved_added) memset(ck->name_reserved_added, 0, ck->name_cap);

        TcTerm ps = s->e_prims_nil;
        for (uint32_t i = t->prim_len; i > 0u; --i) {
            MgTp *pt = t->prims[i - 1u];
            TcTerm entry = pt ? mk1(terms, s->s_prim_some, enc_tp(terms, s, pt)) : s->e_prim_none;
            ps = mk2(terms, s->s_prims_cons, entry, ps);
        }
        ck->prims_t = ps;
        ck->rs_t = s->e_names_nil;
        for (uint32_t id = 1u; id < t->store.name_len; ++id) {
            if (tck_is_reserved_name(t, id)) {
                if (!tck_ensure_reserved_cap(ck, id)) return false;
                ck->rs_t = mk2(terms, s->s_names_cons, enc_name(terms, s, id), ck->rs_t);
                ck->name_reserved_added[id] = 1;
            }
        }
        ck->tt_t = s->e_tt_nil;
        ck->kt_t = s->e_kt_nil;
        ck->sp_t = s->e_st_nil;
        ck->sk_t = s->e_st_nil;
        ck->nseq = 0;
        ck->synced_decl_len = 0;
        ck->synced_assoc_len = 0;
        ck->synced_withdrawal_len = t->withdrawal_len;
        ck->synced_fill_len = 0;
        ck->has_base = true;
    }

    for (uint32_t i = ck->synced_assoc_len; i < t->assoc_len; ++i) {
        const MgAssociation *a = &t->assoc[i];
        if (a->ns == MG_NS_TERM)
            ck->sp_t = trie_st_put(terms, s, ck->sp_t, a->name,
                                   mk1(terms, s->s_se_param, enc_tp(terms, s, a->type)));
        else
            ck->sk_t = trie_st_put(terms, s, ck->sk_t, a->name,
                                   mk1(terms, s->s_se_known, enc_tm(terms, s, a->prop)));
        changed = true;
    }
    ck->synced_assoc_len = t->assoc_len;

    uint64_t next_decl = ck->synced_decl_len;
    while (next_decl < t->decl_len) {
        const MgDecl *d = t->decls[next_decl];
        if (d->added_rev > rev) break;
        if (mg_env_decl_visible(env, d)) {
            switch (d->kind) {
            case MG_DECL_PARAMETER:
                ck->tt_t = trie_tt_put(terms, s, ck->tt_t, d->name,
                                       mk1(terms, s->s_te_param, enc_tp(terms, s, d->type)),
                                       enc_nat(terms, s, (uint32_t)d->seq));
                tt_changed = true;
                break;
            case MG_DECL_DEFINITION:
                ck->tt_t = trie_tt_put(terms, s, ck->tt_t, d->name,
                                       mk2(terms, s->s_te_def, enc_tp(terms, s, d->type), enc_tm(terms, s, d->def)),
                                       enc_nat(terms, s, (uint32_t)d->seq));
                tt_changed = true;
                break;
            case MG_DECL_AXIOM: {
                TcTerm ax = trie_ns_insert(terms, s, s->e_ns_nil, d->name);
                TcTerm dv = mk2(terms, s->s_deps, ax, s->e_ns_nil);
                ck->kt_t = trie_kt_put(terms, s, ck->kt_t, d->name,
                                       mk1(terms, s->s_ke_known, enc_tm(terms, s, d->prop)),
                                       s->e_ka_axiom, dv);
                break;
            }
            case MG_DECL_HOLE: {
                TcTerm auth, dv;
                if (d->filled_rev <= rev) {
                    auth = s->e_ka_thm;
                    dv = enc_deps(terms, s, d->fill_axioms, d->fill_axiom_count,
                                  d->fill_holes, d->fill_hole_count);
                } else {
                    auth = s->e_ka_hole;
                    dv = mk2(terms, s->s_deps, s->e_ns_nil,
                             trie_ns_insert(terms, s, s->e_ns_nil, d->name));
                }
                ck->kt_t = trie_kt_put(terms, s, ck->kt_t, d->name,
                                       mk1(terms, s->s_ke_known, enc_tm(terms, s, d->prop)),
                                       auth, dv);
                break;
            }
            case MG_DECL_THEOREM: {
                TcTerm dv = 0;
                if (d->filled_rev <= rev) {
                    dv = enc_deps(terms, s, d->fill_axioms, d->fill_axiom_count,
                                  d->fill_holes, d->fill_hole_count);
                } else if (ck->pending_deps_val && ck->pending_deps_name == d->name &&
                           ck->pending_deps_proof == d->proof && ck->pending_deps_kt == ck->kt_t) {
                    dv = ck->pending_deps_val;
                    ck->pending_deps_val = 0;
                } else {
                    dv = enc_deps(terms, s, d->known_axioms, d->known_axiom_count,
                                  d->known_holes, d->known_hole_count);
                }
                ck->kt_t = trie_kt_put(terms, s, ck->kt_t, d->name,
                                       mk1(terms, s->s_ke_known, enc_tm(terms, s, d->prop)),
                                       s->e_ka_thm, dv);
                break;
            }
            default: break;
            }
            if (d->seq + 1u > ck->nseq) ck->nseq = d->seq + 1u;
            changed = true;
        }
        ++next_decl;
    }
    ck->synced_decl_len = next_decl;

    uint32_t next_fill = ck->synced_fill_len;
    while (next_fill < t->fill_len) {
        const MgHoleFill *hf = &t->fills[next_fill];
        if (hf->rev > rev) break;
        const MgDecl *d = hf->decl;
        if (d && mg_env_decl_visible(env, d)) {
            TcTerm dv = 0;
            if (ck->pending_deps_val && ck->pending_deps_name == d->name &&
                ck->pending_deps_proof == d->fill_proof && ck->pending_deps_kt == ck->kt_t) {
                dv = ck->pending_deps_val;
                ck->pending_deps_val = 0;
            } else {
                dv = enc_deps(terms, s, d->fill_axioms, d->fill_axiom_count,
                              d->fill_holes, d->fill_hole_count);
            }
            ck->kt_t = trie_kt_put(terms, s, ck->kt_t, d->name,
                                   mk1(terms, s->s_ke_known, enc_tm(terms, s, d->prop)),
                                   s->e_ka_thm, dv);
            changed = true;
        }
        ++next_fill;
    }
    ck->synced_fill_len = next_fill;
    ck->synced_rev = rev;

    if (extra_reserved_id) {
        if (!tck_ensure_reserved_cap(ck, extra_reserved_id)) return false;
        if (!ck->name_reserved_added[extra_reserved_id] && tck_is_reserved_name(t, extra_reserved_id)) {
            ck->rs_t = mk2(terms, s->s_names_cons, enc_name(terms, s, extra_reserved_id), ck->rs_t);
            ck->name_reserved_added[extra_reserved_id] = 1;
            changed = true;
        }
    }

    if (tt_changed || !ck->tenv_t)
        ck->tenv_t = mk2(terms, s->s_tenv, ck->prims_t, ck->tt_t);
    if (changed || !ck->thy_t)
        ck->thy_t = tck_build_thy_idx(terms, s, ck->tenv_t, ck->rs_t, ck->nseq,
                                      ck->kt_t, ck->sp_t, ck->sk_t);

    uint64_t dt = tck_now_ns() - t0;
    ck->stats.sync_ns += dt;
    ck->prof.sync_ns += dt;
    return ck->thy_t != 0;
}

/* ── Core Transform demand execution ──────────────────────────────────── */

static TckJudgStat *tck_judg_slot(TckProfile *p, const char *name) {
    for (uint32_t i = 0; i < p->njudg; ++i)
        if (strcmp(p->judg[i].name, name) == 0) return &p->judg[i];
    if (p->njudg >= TCK_MAX_JUDG_STATS) return NULL;
    TckJudgStat *js = &p->judg[p->njudg++];
    memset(js, 0, sizeof(*js));
    snprintf(js->name, sizeof(js->name), "%s", name);
    return js;
}

typedef struct {
    TcTerms *terms;
    TckSyms *syms;
    TcProgram *prog;
    TcInterpretation how;
    bool owns_terms;
    bool owns_prog;
    TcTerm thy_t, tt_t, tenv_t, kt_t;
    uint64_t parse_ns, plan_ns, enc_ns;
} TckCallEnv;

static bool tck_call_begin(MgCkState *ck, MgEnv env, uint32_t extra_reserved_id, TckCallEnv *ce) {
    memset(ce, 0, sizeof(*ce));
    if (!tck_load_program_text(ck)) return false;

    if (ck->mode == TCK_MODE_FRESH_FULL) {
        ce->terms = tc_terms_new();
        ce->syms = calloc(1, sizeof(TckSyms));
        if (!ce->terms || !ce->syms || !tck_syms_init(ce->terms, ce->syms)) {
            if (ce->syms) { tck_syms_free(ce->syms); free(ce->syms); }
            if (ce->terms) tc_terms_free(ce->terms);
            return false;
        }
        ce->owns_terms = true;
        if (!tck_parse_program(ck, ce->terms, &ce->prog, &ce->how, &ce->parse_ns, &ce->plan_ns)) {
            tck_syms_free(ce->syms); free(ce->syms);
            tc_terms_free(ce->terms);
            return false;
        }
        ce->owns_prog = true;
        uint64_t ts0 = tck_now_ns();
        ce->thy_t = tck_encode_full_theory(ce->terms, ce->syms, env,
                                           &ce->tt_t, &ce->tenv_t, &ce->kt_t, extra_reserved_id);
        uint64_t ts1 = tck_now_ns();
        ck->stats.sync_ns += (ts1 - ts0);
        ck->prof.sync_ns += (ts1 - ts0);
        return ce->thy_t != 0;
    }

    /* Shared persistent TcTerms (FRESH_INCR or REUSE_PROG). */
    if (!ck->terms) {
        ck->terms = tc_terms_new();
        if (!ck->terms || !tck_syms_init(ck->terms, &ck->syms)) return false;
    }
    ce->terms = ck->terms;
    ce->syms = &ck->syms;

    if (ck->mode == TCK_MODE_REUSE_PROG) {
        if (!ck->prog) {
            if (!tck_parse_program(ck, ck->terms, &ck->prog, &ck->how, &ce->parse_ns, &ce->plan_ns))
                return false;
            ck->prog_planned = true;
        }
        ce->prog = ck->prog;
        ce->how = ck->how;
        ce->owns_prog = false;
    } else {
        if (!tck_parse_program(ck, ck->terms, &ce->prog, &ce->how, &ce->parse_ns, &ce->plan_ns))
            return false;
        ce->owns_prog = true;
    }

    if (!tck_sync_incremental(ck, env, extra_reserved_id)) {
        if (ce->owns_prog) tc_program_free(ce->prog);
        return false;
    }
    ce->thy_t = ck->thy_t;
    ce->tt_t = ck->tt_t;
    ce->tenv_t = ck->tenv_t;
    ce->kt_t = ck->kt_t;
    return true;
}

static void tck_call_end(TckCallEnv *ce) {
    if (ce->owns_prog && ce->prog) tc_program_free(ce->prog);
    if (ce->owns_terms) {
        if (ce->syms) { tck_syms_free(ce->syms); free(ce->syms); }
        if (ce->terms) tc_terms_free(ce->terms);
    }
}

static bool tck_is_weighted_head(const TckSyms *s, TcTerm h) {
    return h == s->s_pf_ref || h == s->s_pf_lazy || h == s->s_tm_infer ||
           h == s->s_tm_infer_env || h == s->s_nf_app || h == s->s_nf_tapp ||
           h == s->s_delta_named || h == s->s_delta_tt_named ||
           h == s->s_tm_norm || h == s->s_tm_norm_tt || h == s->s_conv_lazy;
}

/* Saturate (demand CALL) (with optional extra ground fact, e.g. identity) and return
 * the unique V in (value CALL V), or 0 if no value was derived.
 * Sets *out_finished to tc_outcomes_finished(outcomes). */
static TcTerm tck_eval(MgCkState *ck, TckCallEnv *ce, const char *jname,
                       TcTerm call_term, TcTerm extra_atom,
                       MgCheck *c, bool *out_finished) {
    if (out_finished) *out_finished = true;
    TcTerms *t = ce->terms;
    TckSyms *s = ce->syms;

    if (c && c->budget) {
        if (!mg_budget_poll(c->budget)) {
            mg_fail(c, c->budget->stop, "budget");
            return 0;
        }
        if (c->budget->work_limit && c->budget->work_used >= c->budget->work_limit) {
            c->budget->stop = MG_EXHAUSTED;
            mg_fail(c, MG_EXHAUSTED, "budget");
            return 0;
        }
    }

    if (extra_atom && !tc_program_add_atom(ce->prog, extra_atom)) return 0;
    TcTerm dem = mk1(t, s->s_demand, call_term);
    if (!dem || !tc_program_add_atom(ce->prog, dem)) return 0;

    uint64_t t0 = tck_now_ns();
    TcOutcomes *o = tc_explore(ce->prog, &ce->how);
    uint64_t t1 = tck_now_ns();
    uint64_t dt = t1 - t0;

    ck->stats.module_ns += dt;
    ck->prof.explore_ns += dt;
    ++ck->stats.calls;
    ++ck->prof.calls;

    if (!o) return 0;

    bool fin = tc_outcomes_finished(o);
    if (out_finished) *out_finished = fin;

    uint64_t states = tc_outcomes_states(o);
    uint64_t work = tc_outcomes_work(o);
    uint64_t pat = tc_outcomes_patterns_tried(o);
    uint64_t met = tc_outcomes_atoms_met(o);
    uint64_t unif = tc_outcomes_unifications(o);
    uint64_t matches = tc_outcomes_matches(o);
    uint64_t stored = tc_outcomes_atoms_stored(o);
    uint64_t idxs = tc_outcomes_indexes(o);

    ck->stats.rule_apps += matches;
    ck->prof.states += states;
    ck->prof.work += work;
    ck->prof.patterns_tried += pat;
    ck->prof.atoms_met += met;
    ck->prof.unifications += unif;
    ck->prof.matches += matches;
    ck->prof.atoms_stored += stored;
    ck->prof.indexes += idxs;

    TckJudgStat *js = tck_judg_slot(&ck->prof, jname);
    if (js) {
        ++js->calls;
        js->encode_ns += ce->enc_ns;
        js->parse_ns += ce->parse_ns;
        js->plan_ns += ce->plan_ns;
        js->explore_ns += dt;
        js->states += states;
        js->work += work;
        js->patterns_tried += pat;
        js->atoms_met += met;
        js->unifications += unif;
        js->matches += matches;
        js->atoms_stored += stored;
        js->indexes += idxs;
    }

    if (ck->trace) {
        fprintf(stderr,
                "tcalc-call judg=%s mode=%d finished=%d ms=%.3f parse=%.3f plan=%.3f states=%" PRIu64
                " work=%" PRIu64 " pat=%" PRIu64 " met=%" PRIu64 " unif=%" PRIu64
                " matches=%" PRIu64 " stored=%" PRIu64 " idxs=%" PRIu64 "\n",
                jname, (int)ck->mode, fin ? 1 : 0, (double)dt / 1e6,
                (double)ce->parse_ns / 1e6, (double)ce->plan_ns / 1e6,
                states, work, pat, met, unif, matches, stored, idxs);
    }

    TcTerm val = 0;
    uint64_t weighted_vals = 0;
    if (fin && tc_outcomes_count(o) > 0) {
        size_t natoms = 0;
        const TcTerm *atoms = tc_outcome_atoms(o, 0, &natoms);
        for (size_t i = 0; i < natoms; ++i) {
            TcTerm a = atoms[i];
            if (tc_kind(t, a) == TC_EXPRESSION && tc_length(t, a) == 3 &&
                tc_item(t, a, 0) == s->s_value) {
                TcTerm lhs = tc_item(t, a, 1);
                if (lhs == call_term) val = tc_item(t, a, 2);
                if (tc_kind(t, lhs) == TC_EXPRESSION && tc_length(t, lhs) >= 1 &&
                    tck_is_weighted_head(s, tc_item(t, lhs, 0))) {
                    ++weighted_vals;
                }
            }
        }
    } else if (!fin && c && c->status == MG_OK) {
        if (c->budget && c->budget->stop == MG_OK) c->budget->stop = MG_EXHAUSTED;
        mg_fail(c, MG_EXHAUSTED, "tcalc exploration budget exhausted");
    }

    uint64_t delta_weighted = weighted_vals;
    if (ck->mode == TCK_MODE_REUSE_PROG) {
        delta_weighted = (weighted_vals > ck->prev_weighted_values)
                       ? (weighted_vals - ck->prev_weighted_values) : 0u;
        if (weighted_vals > ck->prev_weighted_values)
            ck->prev_weighted_values = weighted_vals;
    }
    if (c && c->budget && delta_weighted > 0u) {
        if (!mg_budget_charge(c->budget, delta_weighted)) {
            mg_fail(c, c->budget->stop, "budget");
            tc_outcomes_free(o);
            return 0;
        }
    }

    tc_outcomes_free(o);
    g_tck_last_prof = ck->prof;
    g_tck_last_mode = ck->mode;
    return val;
}

static bool tck_name_withdrawn(MgEnv env, uint32_t name, MgNamespace ns) {
    const MgName *n = mg_name_get(&env.theory->store, name);
    if (!n || !n->decl[ns]) return false;
    return !mg_env_decl_visible(env, n->decl[ns]);
}

/* ── Public lifecycle API ─────────────────────────────────────────────── */

static MgCkState *tck_new_locked(void) {
    MgCkState *ck = calloc(1, sizeof(*ck));
    if (!ck) return NULL;
    ck->mode = TCK_MODE_REUSE_PROG;
    const char *m = getenv("MG_TCALC_MODE");
    if (m && strcmp(m, "fresh-full") == 0) ck->mode = TCK_MODE_FRESH_FULL;
    else if (m && strcmp(m, "fresh-incr") == 0) ck->mode = TCK_MODE_FRESH_INCR;
    else if (m && strcmp(m, "reuse-prog") == 0) ck->mode = TCK_MODE_REUSE_PROG;

    ck->budget = 200000u;
    const char *b = getenv("MG_TCALC_BUDGET");
    if (b && *b) {
        unsigned long long v = strtoull(b, NULL, 10);
        if (v > 0) ck->budget = (uint64_t)v;
    }
    const char *tr = getenv("MG_TCALC_TRACE");
    ck->trace = (tr && tr[0] == '1');
    return ck;
}

MgCkState *mg_ck_new(void) {
    pthread_mutex_lock(&g_tck_lock);
    MgCkState *ck = tck_new_locked();
    pthread_mutex_unlock(&g_tck_lock);
    return ck;
}

MgCkState *mg_ck_for_theory(MgTheory *t) {
    if (!t) return NULL;
    pthread_mutex_lock(&g_tck_lock);
    if (!t->ck) t->ck = tck_new_locked();
    MgCkState *ck = t->ck;
    pthread_mutex_unlock(&g_tck_lock);
    return ck;
}

void mg_ck_free(MgCkState *ck) {
    if (!ck) return;
    pthread_mutex_lock(&g_tck_lock);
    g_tck_last_prof = ck->prof;
    g_tck_last_mode = ck->mode;
    if (ck->prog) tc_program_free(ck->prog);
    tck_syms_free(&ck->syms);
    if (ck->terms) tc_terms_free(ck->terms);
    free(ck->name_reserved_added);
    free(ck->prog_text);
    free(ck->prog_path);
    free(ck);
    pthread_mutex_unlock(&g_tck_lock);
}

MgCkStats mg_ck_stats(const MgCkState *ck) {
    return ck ? ck->stats : (MgCkStats){0};
}

void mg_ck_stats_reset(MgCkState *ck) {
    if (!ck) return;
    memset(&ck->stats, 0, sizeof(ck->stats));
    memset(&ck->prof, 0, sizeof(ck->prof));
}

void mg_ck_set_timing(bool on) { g_tck_timing = on; }

void mg_ck_dump_profile(FILE *out) {
    if (!out) out = stderr;
    const TckProfile *p = &g_tck_last_prof;
    const char *mname = g_tck_last_mode == TCK_MODE_FRESH_FULL ? "fresh-full"
                      : g_tck_last_mode == TCK_MODE_FRESH_INCR ? "fresh-incr"
                      : "reuse-prog";
    fprintf(out,
            "tcalc-profile (mode=%s program=%s):\n"
            "  calls=%" PRIu64 " parses=%" PRIu64 " plans=%" PRIu64 "\n"
            "  parse=%.3fms plan=%.3fms sync=%.3fms encode=%.3fms explore=%.3fms decode=%.3fms\n"
            "  states=%" PRIu64 " work=%" PRIu64 " patterns_tried=%" PRIu64 " atoms_met=%" PRIu64
            " unifications=%" PRIu64 " matches=%" PRIu64 " atoms_stored=%" PRIu64 " indexes=%" PRIu64 "\n",
            mname, g_tck_last_path[0] ? g_tck_last_path : "(unset)",
            p->calls, p->parse_count, p->plan_count,
            (double)p->parse_ns / 1e6, (double)p->plan_ns / 1e6,
            (double)p->sync_ns / 1e6, (double)p->encode_ns / 1e6,
            (double)p->explore_ns / 1e6, (double)p->decode_ns / 1e6,
            p->states, p->work, p->patterns_tried, p->atoms_met,
            p->unifications, p->matches, p->atoms_stored, p->indexes);
    for (uint32_t i = 0; i < p->njudg; ++i) {
        const TckJudgStat *js = &p->judg[i];
        fprintf(out,
                "  %-20s calls=%3" PRIu64 " explore=%8.3fms matches=%8" PRIu64
                " unif=%8" PRIu64 " met=%8" PRIu64 " stored=%8" PRIu64 "\n",
                js->name, js->calls, (double)js->explore_ns / 1e6,
                js->matches, js->unifications, js->atoms_met, js->atoms_stored);
    }
}

/* ── Judgment entry points ────────────────────────────────────────────── */

MgStatus mg_ck_item_check_deps(MgCkState *ck, MgCheck *c, const MgItem *item,
                               MgKnownDeps *out_deps) {
    if (out_deps) memset(out_deps, 0, sizeof(*out_deps));
    if (!item) return MG_MALFORMED;

    switch (item->kind) {
    case MG_ITEM_PARAMETER: break;
    case MG_ITEM_DEFINITION:
        if (item->body && !mg_tm_protected(item->body))
            return mg_fail(c, MG_MALFORMED, "definition outside the protected fragment"), MG_MALFORMED;
        if (!item->body)
            return mg_fail(c, MG_MALFORMED, "item outside the protected fragment"), MG_MALFORMED;
        break;
    case MG_ITEM_KNOWN:
    case MG_ITEM_HOLE:
    case MG_ITEM_CONJECTURE:
        if (!item->prop || !mg_tm_protected(item->prop))
            return mg_fail(c, MG_MALFORMED, "proposition outside the protected fragment"), MG_MALFORMED;
        break;
    case MG_ITEM_FILL_HOLE:
        if (!item->proof || !item->proof->payload_protected)
            return mg_fail(c, MG_MALFORMED, "proof outside the protected fragment"), MG_MALFORMED;
        break;
    case MG_ITEM_THEOREM:
        if (!item->prop || !item->proof || !mg_tm_protected(item->prop) ||
            !item->proof->payload_protected)
            return mg_fail(c, MG_MALFORMED, "theorem outside the protected fragment"), MG_MALFORMED;
        break;
    default:
        return MG_MALFORMED;
    }

    /* Precompute realization identity outside lock (calls mg_tm_nf). */
    bool id_known = false, id_ok = false;
    if (item->kind == MG_ITEM_DEFINITION && item->name && item->type && item->body &&
        !mg_theory_name_fresh(c->env.theory, item->name, MG_NS_TERM)) {
        const MgName *n = mg_name_get(&c->env.theory->store, item->name);
        const MgDecl *p = n ? n->decl[MG_NS_TERM] : NULL;
        if (p && p->kind == MG_DECL_PARAMETER && !n->realization &&
            mg_env_decl_visible(c->env, p) && p->type == item->type) {
            id_known = true;
            id_ok = mg_hash_names_definition(c, item->name, item->type, item->body);
            if (c->status != MG_OK) return c->status;
        }
    }

    pthread_mutex_lock(&g_tck_lock);
    MgStatus status = MG_OK;
    TckCallEnv ce = {0};
    uint32_t res_id = (item->kind != MG_ITEM_FILL_HOLE && item->kind != MG_ITEM_CONJECTURE)
                    ? item->name : 0u;
    if (!tck_call_begin(ck, c->env, res_id, &ce)) {
        status = MG_NOMEM;
        mg_fail(c, MG_NOMEM, "tcalc kernel init failed");
        goto done;
    }

    ck->pending_deps_val = 0;
    TcTerms *t = ce.terms;
    TckSyms *s = ce.syms;

    uint64_t te0 = tck_now_ns();
    TcTerm call = 0;
    TcTerm extra_atom = 0;
    const char *jname = "thy.item";
    bool had_gpa = false;

    switch (item->kind) {
    case MG_ITEM_PARAMETER:
        if (!item->type || !item->name || tck_name_withdrawn(c->env, item->name, MG_NS_TERM)) {
            status = MG_REFUSED; mg_fail(c, MG_REFUSED, "parameter malformed or not fresh"); goto done;
        }
        jname = "thy.admit-param";
        call = mk3(t, s->s_thy_admit_param, ce.thy_t, enc_name(t, s, item->name), enc_tp(t, s, item->type));
        break;
    case MG_ITEM_DEFINITION: {
        if (!item->type || !item->body || !item->name || tck_name_withdrawn(c->env, item->name, MG_NS_TERM)) {
            status = MG_REFUSED; mg_fail(c, MG_REFUSED, "definition malformed"); goto done;
        }
        jname = "thy.admit-def";
        TcTerm nm = enc_name(t, s, item->name);
        TcTerm tp = enc_tp(t, s, item->type);
        TcTerm bd = enc_tm(t, s, item->body);
        call = mk4(t, s->s_thy_admit_def, ce.thy_t, nm, tp, bd);
        if (id_known && id_ok)
            extra_atom = mk3(t, s->s_identity, nm, tp, bd);
        break;
    }
    case MG_ITEM_KNOWN:
        if (!item->name || tck_name_withdrawn(c->env, item->name, MG_NS_KNOWN)) {
            status = MG_REFUSED; mg_fail(c, MG_REFUSED, "name is not fresh"); goto done;
        }
        jname = "thy.admit-axiom";
        call = mk3(t, s->s_thy_admit_axiom, ce.thy_t, enc_name(t, s, item->name), enc_tm(t, s, item->prop));
        break;
    case MG_ITEM_HOLE:
        if (!item->name || tck_name_withdrawn(c->env, item->name, MG_NS_KNOWN)) {
            status = MG_REFUSED; mg_fail(c, MG_REFUSED, "name is not fresh"); goto done;
        }
        jname = "thy.admit-hole";
        call = mk3(t, s->s_thy_admit_hole, ce.thy_t, enc_name(t, s, item->name), enc_tm(t, s, item->prop));
        break;
    case MG_ITEM_FILL_HOLE: {
        if (!item->name || tck_name_withdrawn(c->env, item->name, MG_NS_KNOWN)) {
            status = MG_REFUSED; mg_fail(c, MG_REFUSED, "target is not an open hole"); goto done;
        }
        jname = "thy.fill-hole";
        TcTerm pf = enc_pf(t, s, item->proof, &had_gpa);
        if (had_gpa) {
            status = MG_REFUSED; mg_fail(c, MG_REFUSED, "automation placeholder is not a proof"); goto done;
        }
        call = mk3(t, s->s_thy_fill_hole, ce.thy_t, enc_name(t, s, item->name), pf);
        break;
    }
    case MG_ITEM_THEOREM: {
        if (!item->name || tck_name_withdrawn(c->env, item->name, MG_NS_KNOWN)) {
            status = MG_REFUSED; mg_fail(c, MG_REFUSED, "name is not fresh"); goto done;
        }
        jname = "thy.admit-thm";
        TcTerm pf = enc_pf(t, s, item->proof, &had_gpa);
        if (had_gpa) {
            status = MG_REFUSED; mg_fail(c, MG_REFUSED, "automation placeholder is not a proof"); goto done;
        }
        call = mk4(t, s->s_thy_admit_thm, ce.thy_t, enc_name(t, s, item->name),
                   enc_tm(t, s, item->prop), pf);
        break;
    }
    case MG_ITEM_CONJECTURE:
        jname = "thy.conjecture";
        call = mk2(t, s->s_thy_conjecture, ce.thy_t, enc_tm(t, s, item->prop));
        break;
    }
    uint64_t te1 = tck_now_ns();
    ce.enc_ns = te1 - te0;
    ck->stats.encode_ns += ce.enc_ns;
    ck->prof.encode_ns += ce.enc_ns;

    bool finished = true;
    TcTerm res = 0;
    TcTerm deps_t = 0;

    if (item->kind == MG_ITEM_THEOREM && c->env.theory->reference_conversion) {
        TcTerm fr_call = mk2(t, s->s_thy_fresh_known, ce.thy_t, enc_name(t, s, item->name));
        TcTerm fr = tck_eval(ck, &ce, "thy.fresh-known", fr_call, 0, c, &finished);
        if (fr == s->e_bool_t) {
            TcTerm tc = mk3(t, s->s_thm_check, ce.thy_t, enc_tm(t, s, item->prop),
                            enc_pf(t, s, item->proof, &had_gpa));
            res = tck_eval(ck, &ce, "thm.check", tc, 0, c, &finished);
            if (res) {
                TcTerm d1 = tck_eval(ck, &ce, "pf.deps",
                                     mk2(t, s->s_pf_deps, ce.kt_t, enc_pf(t, s, item->proof, &had_gpa)),
                                     0, NULL, &finished);
                if (d1) deps_t = tck_eval(ck, &ce, "deps.resolve",
                                          mk2(t, s->s_deps_resolve, ce.kt_t, d1), 0, NULL, &finished);
            }
        }
    } else if (item->kind == MG_ITEM_FILL_HOLE && c->env.theory->reference_conversion) {
        TcTerm meta = tck_eval(ck, &ce, "kt.get-meta",
                               mk2(t, s->s_kt_get_meta, ce.kt_t, enc_name(t, s, item->name)),
                               0, c, &finished);
        if (meta && tc_length(t, meta) == 4 && tc_item(t, meta, 0) == s->s_km_entry &&
            tc_item(t, meta, 2) == s->e_ka_hole) {
            TcTerm prop_t = tc_item(t, meta, 1);
            TcTerm pf_t = enc_pf(t, s, item->proof, &had_gpa);
            TcTerm ok = tck_eval(ck, &ce, "thm.check", mk3(t, s->s_thm_check, ce.thy_t, prop_t, pf_t),
                                 0, c, &finished);
            if (ok) {
                TcTerm d1 = tck_eval(ck, &ce, "pf.deps", mk2(t, s->s_pf_deps, ce.kt_t, pf_t),
                                     0, NULL, &finished);
                TcTerm d2 = d1 ? tck_eval(ck, &ce, "deps.resolve",
                                          mk2(t, s->s_deps_resolve, ce.kt_t, d1), 0, NULL, &finished)
                               : 0;
                if (d2 && tc_length(t, d2) == 3 && tc_item(t, d2, 0) == s->s_deps) {
                    TcTerm cyc = tck_eval(ck, &ce, "ns.has",
                                          mk2(t, s->s_ns_has, tc_item(t, d2, 2), enc_name(t, s, item->name)),
                                          0, NULL, &finished);
                    if (cyc == s->e_bool_f) { res = ok; deps_t = d2; }
                }
            }
        }
    } else {
        res = tck_eval(ck, &ce, jname, call, extra_atom, c, &finished);
        if (res && (item->kind == MG_ITEM_THEOREM || item->kind == MG_ITEM_FILL_HOLE)) {
            /* res is (thy.idx te rs nseq' kt' sp sk): kt' is item 4. */
            if (tc_kind(t, res) == TC_EXPRESSION && tc_length(t, res) == 7 &&
                tc_item(t, res, 0) == s->s_thy_idx) {
                TcTerm kt2 = tc_item(t, res, 4);
                deps_t = trie_kt_lookup_deps(t, s, kt2, item->name);
            }
        }
    }

    if (!res) {
        status = (c->status != MG_OK) ? c->status : MG_REFUSED;
        if (c->status == MG_OK) {
            const char *why = "refused by tcalc kernel module";
            if (item->kind == MG_ITEM_PARAMETER || item->kind == MG_ITEM_DEFINITION) {
                if (id_known)
                    why = id_ok ? "definition realization refused"
                                : "the parameter's name is not the identity of this body";
                else if (!mg_theory_name_fresh(c->env.theory, item->name, MG_NS_TERM))
                    why = "name is not fresh";
            } else if (item->kind == MG_ITEM_KNOWN || item->kind == MG_ITEM_HOLE) {
                if (!mg_theory_name_fresh(c->env.theory, item->name, MG_NS_KNOWN))
                    why = "name is not fresh";
            } else if (item->kind == MG_ITEM_FILL_HOLE) {
                why = "hole fill refused (not an open hole, invalid proof, or cyclic)";
            } else if (item->kind == MG_ITEM_THEOREM) {
                if (!mg_theory_name_fresh(c->env.theory, item->name, MG_NS_KNOWN))
                    why = "name is not fresh";
                else
                    why = "proof does not prove the stated proposition";
            }
            mg_fail(c, MG_REFUSED, why);
        }
    } else if (deps_t) {
        uint64_t td0 = tck_now_ns();
        if (ck->mode != TCK_MODE_FRESH_FULL) {
            ck->pending_deps_name = item->name;
            ck->pending_deps_proof = item->proof;
            ck->pending_deps_kt = ce.kt_t;
            ck->pending_deps_val = deps_t;
        }
        if (out_deps && !dec_deps(t, s, deps_t, out_deps)) {
            status = MG_NOMEM;
            mg_fail(c, MG_NOMEM, "allocation");
        }
        uint64_t td = tck_now_ns() - td0;
        ck->stats.decode_ns += td;
        ck->prof.decode_ns += td;
    }

done:
    tck_call_end(&ce);
    pthread_mutex_unlock(&g_tck_lock);
    return status;
}

MgStatus mg_ck_item_check(MgCkState *ck, MgCheck *c, const MgItem *item) {
    return mg_ck_item_check_deps(ck, c, item, NULL);
}

MgStatus mg_ck_check_theorem_proof_deps(MgCkState *ck, MgCheck *c, MgTm *claim, MgPf *proof,
                                        MgKnownDeps *out_deps) {
    if (out_deps) memset(out_deps, 0, sizeof(*out_deps));
    if (!claim || !proof) return MG_MALFORMED;
    if (!mg_tm_protected(claim) || !proof->payload_protected)
        return mg_fail(c, MG_MALFORMED, "theorem outside the protected fragment"), MG_MALFORMED;

    pthread_mutex_lock(&g_tck_lock);
    MgStatus status = MG_OK;
    TckCallEnv ce = {0};
    if (!tck_call_begin(ck, c->env, 0u, &ce)) {
        status = MG_NOMEM; mg_fail(c, MG_NOMEM, "tcalc kernel init failed"); goto done;
    }

    TcTerms *t = ce.terms;
    TckSyms *s = ce.syms;
    uint64_t te0 = tck_now_ns();
    bool had_gpa = false;
    TcTerm pt = enc_tm(t, s, claim);
    TcTerm pft = enc_pf(t, s, proof, &had_gpa);
    uint64_t te1 = tck_now_ns();
    ce.enc_ns = te1 - te0;
    ck->stats.encode_ns += ce.enc_ns;
    ck->prof.encode_ns += ce.enc_ns;

    if (had_gpa) {
        status = MG_REFUSED; mg_fail(c, MG_REFUSED, "automation placeholder is not a proof"); goto done;
    }

    bool fin = true;
    TcTerm res = 0, deps_t = 0;
    if (out_deps && !c->env.theory->reference_conversion) {
        deps_t = tck_eval(ck, &ce, "thy.check-thm-deps",
                          mk3(t, s->s_thy_check_thm_deps, ce.thy_t, pt, pft), 0, c, &fin);
        res = deps_t;
    } else {
        const char *jn = c->env.theory->reference_conversion ? "thm.check" : "thm.check.lazy";
        TcTerm jsym = c->env.theory->reference_conversion ? s->s_thm_check : s->s_thm_check_lazy;
        res = tck_eval(ck, &ce, jn, mk3(t, jsym, ce.thy_t, pt, pft), 0, c, &fin);
        if (res && out_deps) {
            TcTerm d1 = tck_eval(ck, &ce, "pf.deps", mk2(t, s->s_pf_deps, ce.kt_t, pft), 0, NULL, &fin);
            if (d1) deps_t = tck_eval(ck, &ce, "deps.resolve", mk2(t, s->s_deps_resolve, ce.kt_t, d1),
                                      0, NULL, &fin);
        }
    }

    if (!res) {
        status = (c->status != MG_OK) ? c->status : MG_REFUSED;
        if (c->status == MG_OK) mg_fail(c, MG_REFUSED, "proof does not prove the stated proposition");
    } else if (out_deps) {
        uint64_t td0 = tck_now_ns();
        if (!deps_t || !dec_deps(t, s, deps_t, out_deps)) {
            status = MG_NOMEM; mg_fail(c, MG_NOMEM, "allocation");
        }
        uint64_t td = tck_now_ns() - td0;
        ck->stats.decode_ns += td;
        ck->prof.decode_ns += td;
    }

done:
    tck_call_end(&ce);
    pthread_mutex_unlock(&g_tck_lock);
    return status;
}

MgStatus mg_ck_check_theorem_proof(MgCkState *ck, MgCheck *c, MgTm *claim, MgPf *proof) {
    return mg_ck_check_theorem_proof_deps(ck, c, claim, proof, NULL);
}

MgStatus mg_ck_known_meta(MgCkState *ck, MgCheck *c, uint32_t name,
                          MgKnownAuth *out_auth, MgKnownDeps *out_deps) {
    if (out_deps) memset(out_deps, 0, sizeof(*out_deps));
    if (!name) return mg_fail(c, MG_REFUSED, "unknown known"), MG_REFUSED;

    pthread_mutex_lock(&g_tck_lock);
    MgStatus status = MG_OK;
    TckCallEnv ce = {0};
    if (!tck_call_begin(ck, c->env, 0u, &ce)) {
        status = MG_NOMEM; mg_fail(c, MG_NOMEM, "tcalc kernel init failed"); goto done;
    }
    if (tck_name_withdrawn(c->env, name, MG_NS_KNOWN)) {
        status = MG_REFUSED; mg_fail(c, MG_REFUSED, "known was withdrawn"); goto done;
    }

    TcTerms *t = ce.terms;
    TckSyms *s = ce.syms;
    uint64_t te0 = tck_now_ns();
    TcTerm call = mk2(t, s->s_thy_known_meta, ce.thy_t, enc_name(t, s, name));
    ce.enc_ns = tck_now_ns() - te0;
    ck->stats.encode_ns += ce.enc_ns;
    ck->prof.encode_ns += ce.enc_ns;

    bool fin = true;
    TcTerm res = tck_eval(ck, &ce, "thy.known-meta", call, 0, c, &fin);
    if (!res || tc_kind(t, res) != TC_EXPRESSION || tc_length(t, res) != 4 ||
        tc_item(t, res, 0) != s->s_km_entry) {
        status = (c->status != MG_OK) ? c->status : MG_REFUSED;
        if (c->status == MG_OK) mg_fail(c, MG_REFUSED, "unknown known");
    } else {
        uint64_t td0 = tck_now_ns();
        if (out_auth) {
            TcTerm au = tc_item(t, res, 2);
            if (au == s->e_ka_axiom) *out_auth = MG_AUTH_AXIOM;
            else if (au == s->e_ka_hole) *out_auth = MG_AUTH_HOLE;
            else *out_auth = MG_AUTH_THM;
        }
        if (out_deps && !dec_deps(t, s, tc_item(t, res, 3), out_deps)) {
            status = MG_NOMEM; mg_fail(c, MG_NOMEM, "allocation");
        }
        uint64_t td = tck_now_ns() - td0;
        ck->stats.decode_ns += td;
        ck->prof.decode_ns += td;
    }

done:
    tck_call_end(&ce);
    pthread_mutex_unlock(&g_tck_lock);
    return status;
}

MgTp *mg_ck_infer(MgCkState *ck, MgCheck *c, uint32_t depth, MgTpList *terms_l, MgTm *m) {
    if (!m) return NULL;
    pthread_mutex_lock(&g_tck_lock);
    MgTp *out = NULL;
    TckCallEnv ce = {0};
    if (!tck_call_begin(ck, c->env, 0u, &ce)) {
        mg_fail(c, MG_NOMEM, "tcalc kernel init failed"); goto done;
    }
    TcTerms *t = ce.terms;
    TckSyms *s = ce.syms;
    uint64_t te0 = tck_now_ns();
    TcTerm call = mk4(t, s->s_tm_infer_env, ce.tenv_t, enc_nat(t, s, depth),
                      enc_tplist(t, s, terms_l), enc_tm(t, s, m));
    ce.enc_ns = tck_now_ns() - te0;
    ck->stats.encode_ns += ce.enc_ns;
    ck->prof.encode_ns += ce.enc_ns;

    bool fin = true;
    TcTerm res = tck_eval(ck, &ce, "tm.infer.env", call, 0, c, &fin);
    if (!res) {
        if (c->status == MG_OK) {
            const char *why = "ill-typed term";
            if (m->tag == MG_TM_PRIM &&
                (m->n >= c->env.theory->prim_len || !c->env.theory->prims[m->n]))
                why = "not a primitive of the selected theory";
            mg_fail(c, MG_REFUSED, why);
        }
    } else {
        uint64_t td0 = tck_now_ns();
        out = dec_tp(t, s, &c->env.theory->store, res);
        uint64_t td = tck_now_ns() - td0;
        ck->stats.decode_ns += td;
        ck->prof.decode_ns += td;
        if (!out && c->status == MG_OK) mg_fail(c, MG_NOMEM, "allocation");
    }

done:
    tck_call_end(&ce);
    pthread_mutex_unlock(&g_tck_lock);
    return out;
}

bool mg_ck_isprop(MgCkState *ck, MgCheck *c, uint32_t depth, MgTpList *terms_l, MgTm *m) {
    if (!m) return false;
    pthread_mutex_lock(&g_tck_lock);
    bool ok = false;
    TckCallEnv ce = {0};
    if (!tck_call_begin(ck, c->env, 0u, &ce)) {
        mg_fail(c, MG_NOMEM, "tcalc kernel init failed"); goto done;
    }
    TcTerms *t = ce.terms;
    TckSyms *s = ce.syms;
    uint64_t te0 = tck_now_ns();
    TcTerm call = mk4(t, s->s_tm_isprop_env, ce.tenv_t, enc_nat(t, s, depth),
                      enc_tplist(t, s, terms_l), enc_tm(t, s, m));
    ce.enc_ns = tck_now_ns() - te0;
    ck->stats.encode_ns += ce.enc_ns;
    ck->prof.encode_ns += ce.enc_ns;

    bool fin = true;
    TcTerm res = tck_eval(ck, &ce, "tm.isprop.env", call, 0, c, &fin);
    ok = (res != 0);
    if (!ok && c->status == MG_OK) mg_fail(c, MG_REFUSED, "not a proposition");

done:
    tck_call_end(&ce);
    pthread_mutex_unlock(&g_tck_lock);
    return ok;
}

MgStatus mg_ck_conv(MgCkState *ck, MgCheck *c, uint32_t depth, MgTpList *terms_l,
                    MgTm *a, MgTm *b, bool *equal) {
    *equal = false;
    if (!a || !b) return MG_MALFORMED;
    pthread_mutex_lock(&g_tck_lock);
    MgStatus status = MG_OK;
    TckCallEnv ce = {0};
    if (!tck_call_begin(ck, c->env, 0u, &ce)) {
        status = MG_NOMEM; mg_fail(c, MG_NOMEM, "tcalc kernel init failed"); goto done;
    }
    TcTerms *t = ce.terms;
    TckSyms *s = ce.syms;
    uint64_t te0 = tck_now_ns();
    TcTerm call = mk5(t, s->s_tm_conv, ce.thy_t, enc_nat(t, s, depth),
                      enc_tplist(t, s, terms_l), enc_tm(t, s, a), enc_tm(t, s, b));
    ce.enc_ns = tck_now_ns() - te0;
    ck->stats.encode_ns += ce.enc_ns;
    ck->prof.encode_ns += ce.enc_ns;

    bool fin = true;
    TcTerm res = tck_eval(ck, &ce, "tm.conv", call, 0, c, &fin);
    if (!res) {
        status = (c->status != MG_OK) ? c->status : MG_REFUSED;
        if (c->status == MG_OK) mg_fail(c, MG_REFUSED, "conversion refused");
    } else {
        *equal = (res == s->e_bool_t);
    }

done:
    tck_call_end(&ce);
    pthread_mutex_unlock(&g_tck_lock);
    return status;
}

MgStatus mg_ck_conv_typed(MgCkState *ck, MgCheck *c, MgTm *a, MgTm *b, bool *equal) {
    *equal = false;
    if (!a || !b) return MG_MALFORMED;
    if (c->status != MG_OK) return c->status;
    if (a == b) {
        if (c->budget && !mg_budget_charge(c->budget, 1u)) {
            mg_fail(c, c->budget->stop, "budget");
            return c->status;
        }
        *equal = true;
        return MG_OK;
    }
    pthread_mutex_lock(&g_tck_lock);
    MgStatus status = MG_OK;
    TckCallEnv ce = {0};
    if (!tck_call_begin(ck, c->env, 0u, &ce)) {
        status = MG_NOMEM; mg_fail(c, MG_NOMEM, "tcalc kernel init failed"); goto done;
    }
    TcTerms *t = ce.terms;
    TckSyms *s = ce.syms;
    uint64_t te0 = tck_now_ns();
    TcTerm ta = enc_tm(t, s, a);
    TcTerm tb = enc_tm(t, s, b);
    TcTerm call = c->env.theory->reference_conversion
        ? mk4(t, s->s_conv_typed, ce.thy_t, s->e_bool_t, ta, tb)
        : mk3(t, s->s_conv_lazy, ce.tt_t, ta, tb);
    const char *jn = c->env.theory->reference_conversion ? "conv.typed" : "conv.lazy";
    ce.enc_ns = tck_now_ns() - te0;
    ck->stats.encode_ns += ce.enc_ns;
    ck->prof.encode_ns += ce.enc_ns;

    bool fin = true;
    TcTerm res = tck_eval(ck, &ce, jn, call, 0, c, &fin);
    if (!res) {
        status = (c->status != MG_OK) ? c->status : MG_REFUSED;
        if (c->status == MG_OK) mg_fail(c, MG_REFUSED, "conversion refused");
    } else {
        *equal = (res == s->e_bool_t);
    }

done:
    tck_call_end(&ce);
    pthread_mutex_unlock(&g_tck_lock);
    return status;
}

MgTm *mg_ck_tm_nf(MgCkState *ck, MgCheck *c, MgTm *m) {
    if (!m) return NULL;
    pthread_mutex_lock(&g_tck_lock);
    MgTm *out = NULL;
    TckCallEnv ce = {0};
    if (!tck_call_begin(ck, c->env, 0u, &ce)) {
        mg_fail(c, MG_NOMEM, "tcalc kernel init failed"); goto done;
    }
    TcTerms *t = ce.terms;
    TckSyms *s = ce.syms;
    uint64_t te0 = tck_now_ns();
    TcTerm tm_t = enc_tm(t, s, m);
    TcTerm call = mk1(t, s->s_tm_nf, tm_t);
    ce.enc_ns = tck_now_ns() - te0;
    ck->stats.encode_ns += ce.enc_ns;
    ck->prof.encode_ns += ce.enc_ns;

    bool fin = true;
    TcTerm res = tck_eval(ck, &ce, "tm.nf", call, 0, c, &fin);
    if (res) {
        uint64_t td0 = tck_now_ns();
        out = (res == tm_t) ? m : dec_tm(t, s, &c->env.theory->store, res);
        uint64_t td = tck_now_ns() - td0;
        ck->stats.decode_ns += td;
        ck->prof.decode_ns += td;
        if (!out && c->status == MG_OK) mg_fail(c, MG_NOMEM, "allocation");
    } else if (c->status == MG_OK) {
        mg_fail(c, MG_REFUSED, "tm.nf failed");
    }

done:
    tck_call_end(&ce);
    pthread_mutex_unlock(&g_tck_lock);
    return out;
}

MgTm *mg_ck_tm_normalize(MgCkState *ck, MgCheck *c, MgTm *m) {
    if (!m) return NULL;
    pthread_mutex_lock(&g_tck_lock);
    MgTm *out = NULL;
    TckCallEnv ce = {0};
    if (!tck_call_begin(ck, c->env, 0u, &ce)) {
        mg_fail(c, MG_NOMEM, "tcalc kernel init failed"); goto done;
    }
    TcTerms *t = ce.terms;
    TckSyms *s = ce.syms;
    uint64_t te0 = tck_now_ns();
    TcTerm tm_t = enc_tm(t, s, m);
    TcTerm call = mk2(t, s->s_tm_norm_tt, ce.tt_t, tm_t);
    ce.enc_ns = tck_now_ns() - te0;
    ck->stats.encode_ns += ce.enc_ns;
    ck->prof.encode_ns += ce.enc_ns;

    bool fin = true;
    TcTerm res = tck_eval(ck, &ce, "tm.norm.tt", call, 0, c, &fin);
    if (res) {
        uint64_t td0 = tck_now_ns();
        out = (res == tm_t) ? m : dec_tm(t, s, &c->env.theory->store, res);
        uint64_t td = tck_now_ns() - td0;
        ck->stats.decode_ns += td;
        ck->prof.decode_ns += td;
        if (!out && c->status == MG_OK) mg_fail(c, MG_NOMEM, "allocation");
    } else if (c->status == MG_OK) {
        mg_fail(c, MG_REFUSED, "tm.norm refused");
    }

done:
    tck_call_end(&ce);
    pthread_mutex_unlock(&g_tck_lock);
    return out;
}

MgStatus mg_ck_infer_proof(MgCkState *ck, MgCheck *c, MgCtx *ctx, MgPf *proof,
                           bool reference_mode, MgTm **out_prop) {
    *out_prop = NULL;
    if (!ctx || !proof) return MG_MALFORMED;
    if (!ctx->safe || !proof->payload_protected)
        return mg_fail(c, MG_MALFORMED, "proof outside the protected fragment"), MG_MALFORMED;

    pthread_mutex_lock(&g_tck_lock);
    MgStatus status = MG_OK;
    TckCallEnv ce = {0};
    if (!tck_call_begin(ck, c->env, 0u, &ce)) {
        status = MG_NOMEM; mg_fail(c, MG_NOMEM, "tcalc kernel init failed"); goto done;
    }
    TcTerms *t = ce.terms;
    TckSyms *s = ce.syms;
    uint64_t te0 = tck_now_ns();
    bool had_gpa = false;
    TcTerm ct = enc_ctx(t, s, ctx);
    TcTerm pft = enc_pf(t, s, proof, &had_gpa);
    ce.enc_ns = tck_now_ns() - te0;
    ck->stats.encode_ns += ce.enc_ns;
    ck->prof.encode_ns += ce.enc_ns;

    if (had_gpa) {
        status = MG_REFUSED; mg_fail(c, MG_REFUSED, "automation placeholder is not a proof"); goto done;
    }

    const char *jn = reference_mode ? "pf.check.ref" : "pf.check.lazy";
    TcTerm jsym = reference_mode ? s->s_pf_check_ref : s->s_pf_check_lazy;
    bool fin = true;
    TcTerm res = tck_eval(ck, &ce, jn, mk3(t, jsym, ce.thy_t, ct, pft), 0, c, &fin);
    if (!res) {
        status = (c->status != MG_OK) ? c->status : MG_REFUSED;
        if (c->status == MG_OK) mg_fail(c, MG_REFUSED, "proof refused by tcalc kernel");
    } else {
        uint64_t td0 = tck_now_ns();
        *out_prop = dec_tm(t, s, &c->env.theory->store, res);
        uint64_t td = tck_now_ns() - td0;
        ck->stats.decode_ns += td;
        ck->prof.decode_ns += td;
        if (!*out_prop) { status = MG_NOMEM; mg_fail(c, MG_NOMEM, "allocation"); }
    }

done:
    tck_call_end(&ce);
    pthread_mutex_unlock(&g_tck_lock);
    return status;
}

MgStatus mg_ck_lcf_step(MgCkState *ck, MgCheck *c, MgWitness *w, MgCtx *ctx,
                        const MgJudgment *premises, uint32_t count, MgJudgment *out) {
    if (!ck || !c || !w || !out || !ctx || !ctx->safe || count > 2 || (count && !premises))
        return MG_MALFORMED;
    for (uint32_t i = 0; i < count; ++i)
        if (!mg_judgment_safe(premises[i])) return MG_MALFORMED;

    pthread_mutex_lock(&g_tck_lock);
    MgStatus status = MG_OK;
    TckCallEnv ce = {0};
    if (!tck_call_begin(ck, c->env, 0u, &ce)) {
        status = MG_NOMEM; goto done;
    }
    TcTerms *t = ce.terms;
    TckSyms *s = ce.syms;
    MgStore *st = &c->env.theory->store;
    bool fin = true;
    TcTerm val = 0;

    if (w->rule == MG_RULE_HYP || w->rule == MG_RULE_KNOWN) {
        TcTerm leaf = (w->rule == MG_RULE_HYP)
            ? mk1(t, s->s_pf_hyp, enc_nat(t, s, w->index))
            : mk1(t, s->s_pf_known, enc_name(t, s, w->name));
        val = tck_eval(ck, &ce, "pf.check.lazy",
                       mk3(t, s->s_pf_check_lazy, ce.thy_t, enc_ctx(t, s, ctx), leaf),
                       0, c, &fin);
    } else {
        TcTerm dt = enc_nat(t, s, ctx->depth);
        TcTerm tst = enc_tplist(t, s, ctx->terms);
        TcTerm hst = enc_tmlist(t, s, ctx->hyps);
        TcTerm cs = tck_eval(ck, &ce, "ctx.safe", mk1(t, s->s_ctx_safe, enc_ctx(t, s, ctx)), 0, c, &fin);
        TcTerm cf = (cs == s->e_bool_t)
            ? tck_eval(ck, &ce, "tms.formed.env", mk4(t, s->s_tms_formed_env, ce.tenv_t, dt, tst, hst), 0, c, &fin)
            : 0;
        if (cf) {
            switch (w->rule) {
            case MG_RULE_TERM_APP: {
                TcTerm arg = enc_tm(t, s, w->arg);
                TcTerm prot = tck_eval(ck, &ce, "tm.prot", mk1(t, s->s_tm_prot, arg), 0, c, &fin);
                TcTerm wh = (prot == s->e_bool_t)
                    ? tck_eval(ck, &ce, "whnf.head", mk2(t, s->s_whnf_head, ce.tt_t, enc_tm(t, s, premises[0].prop)), 0, c, &fin)
                    : 0;
                if (wh && tc_length(t, wh) == 3 && tc_item(t, wh, 0) == s->s_whc_all) {
                    TcTerm dom = tc_item(t, wh, 1), body = tc_item(t, wh, 2);
                    TcTerm inf = tck_eval(ck, &ce, "tm.infer.env", mk4(t, s->s_tm_infer_env, ce.tenv_t, dt, tst, arg), 0, c, &fin);
                    if (inf == dom) {
                        w->type = dec_tp(t, s, st, dom);
                        w->body = dec_tm(t, s, st, body);
                        val = tck_eval(ck, &ce, "tm.inst", mk3(t, s->s_tm_inst, s->e_nat_z, arg, body), 0, c, &fin);
                    }
                }
                break;
            }
            case MG_RULE_PROOF_APP: {
                TcTerm wh = tck_eval(ck, &ce, "whnf.head", mk2(t, s->s_whnf_head, ce.tt_t, enc_tm(t, s, premises[0].prop)), 0, c, &fin);
                if (wh && tc_length(t, wh) == 3 && tc_item(t, wh, 0) == s->s_whc_imp) {
                    TcTerm dom = tc_item(t, wh, 1), rng = tc_item(t, wh, 2);
                    TcTerm cv = tck_eval(ck, &ce, "conv.lazy", mk3(t, s->s_conv_lazy, ce.tt_t, enc_tm(t, s, premises[1].prop), dom), 0, c, &fin);
                    if (cv == s->e_bool_t) {
                        w->domain = dec_tm(t, s, st, dom);
                        val = rng;
                    }
                }
                break;
            }
            case MG_RULE_PROOF_LAM: {
                MgCtx *inner = premises[0].ctx;
                if (inner->hyps && ctx->depth == inner->depth && ctx->terms == inner->terms &&
                    ctx->hyps == inner->hyps->tail) {
                    TcTerm src = enc_tm(t, s, w->source), act = enc_tm(t, s, inner->hyps->head);
                    TcTerm prot = tck_eval(ck, &ce, "tm.prot", mk1(t, s->s_tm_prot, src), 0, c, &fin);
                    TcTerm tp = (prot == s->e_bool_t)
                        ? tck_eval(ck, &ce, "tm.infer.env", mk4(t, s->s_tm_infer_env, ce.tenv_t, dt, tst, src), 0, c, &fin)
                        : 0;
                    if (tp == s->e_tp_prop) {
                        bool eq = (src == act);
                        if (!eq) {
                            TcTerm cv = tck_eval(ck, &ce, "conv.lazy", mk3(t, s->s_conv_lazy, ce.tt_t, src, act), 0, c, &fin);
                            eq = (cv == s->e_bool_t);
                        }
                        if (eq) val = mk2(t, s->s_tm_imp, act, enc_tm(t, s, premises[0].prop));
                    }
                }
                break;
            }
            case MG_RULE_TERM_LAM: {
                TcTerm tp = enc_tp(t, s, w->type);
                TcTerm pl = tck_eval(ck, &ce, "tp.plain", mk2(t, s->s_tp_plain, dt, tp), 0, c, &fin);
                if (pl == s->e_bool_t) {
                    TcTerm sh = tck_eval(ck, &ce, "tms.shift1", mk1(t, s->s_tms_shift1, hst), 0, c, &fin);
                    MgCtx *inner = premises[0].ctx;
                    if (sh && inner->depth == ctx->depth && inner->terms &&
                        inner->terms->head == w->type && inner->terms->tail == ctx->terms &&
                        sh == enc_tmlist(t, s, inner->hyps)) {
                        val = mk2(t, s->s_tm_all, tp, enc_tm(t, s, premises[0].prop));
                    }
                }
                break;
            }
            case MG_RULE_TYPE_APP: {
                TcTerm tp = enc_tp(t, s, w->type);
                TcTerm pl = tck_eval(ck, &ce, "tp.plain", mk2(t, s->s_tp_plain, dt, tp), 0, c, &fin);
                TcTerm wh = (pl == s->e_bool_t)
                    ? tck_eval(ck, &ce, "whnf.head", mk2(t, s->s_whnf_head, ce.tt_t, enc_tm(t, s, premises[0].prop)), 0, c, &fin)
                    : 0;
                if (wh && tc_length(t, wh) == 2 && tc_item(t, wh, 0) == s->s_whc_tall) {
                    TcTerm body = tc_item(t, wh, 1);
                    w->body = dec_tm(t, s, st, body);
                    val = tck_eval(ck, &ce, "tm.tinst", mk3(t, s->s_tm_tinst, s->e_nat_z, tp, body), 0, c, &fin);
                }
                break;
            }
            case MG_RULE_TYPE_LAM:
                if (!ctx->terms && !ctx->hyps && ctx->depth != UINT32_MAX &&
                    premises[0].ctx->depth == ctx->depth + 1u &&
                    !premises[0].ctx->terms && !premises[0].ctx->hyps) {
                    val = mk1(t, s->s_tm_tall, enc_tm(t, s, premises[0].prop));
                }
                break;
            default: break;
            }
        }
    }

    if (val) {
        MgJudgment j = {ctx, dec_tm(t, s, st, val)};
        if (!mg_judgment_safe(j) || !mg_witness_safe(w)) status = MG_REFUSED;
        else *out = j;
    } else {
        status = (c->status == MG_OK) ? MG_REFUSED : c->status;
    }

done:
    tck_call_end(&ce);
    pthread_mutex_unlock(&g_tck_lock);
    if (status != MG_OK && c->status == MG_OK) mg_fail(c, status, "tcalc local proof step");
    return status;
}
