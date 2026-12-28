/*
 * mg_tcalc_bench.c - Head-to-head parity & cost-breakdown harness comparing:
 *   1. The native kernel
 *   2. Option (a) stateless per-call Transform (fresh TcProgram + full theory re-encode)
 *   3. Option (a') incremental-theory per-call Transform (isolated per-theorem explore cost,
 *      with parse/plan, theory-encode, delta_joins, matching+firing, delta_list sort, decode
 *      separated explicitly, plus TC_SHORTCUTS_TAKEN vs TC_SHORTCUTS_NONE)
 *   4. Option (b) single live Transform session extending thy.idx in place inside ONE
 *      tc_explore (delta_run) call via pure read+make chaining rules on top of
 *      tests/tcalc/modules/megalodon_kernel.tcalc.
 *
 * Uses zero edits to existing CeTTa files, zero new Python, zero rulec changes.
 */

#define _POSIX_C_SOURCE 200809L

#include "mg_core.h"
#include "mg_elab.h"
#include "mg_hash.h"
#include "mg_library.h"
#include "mg_run.h"
#include "native/tcalc/tcalc_core.h"
#include "native/tcalc/tcalc_syntax.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static inline uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

static char *read_all(const char *path, size_t *out_len) {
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

/* ── TcTerm constructors & encoders ──────────────────────────────────── */

typedef struct {
    TcTerm s_demand, s_value, s_identity;
    TcTerm s_nat_z, s_nat_s, s_bool_t, s_bool_f, s_yes;
    TcTerm s_nm_nil, s_nm_o, s_nm_i, s_names_nil, s_names_cons;
    TcTerm s_tp_var, s_tp_prop, s_tp_base, s_tp_arr, s_tp_all;
    TcTerm s_tm_db, s_tm_named, s_tm_prim, s_tm_app, s_tm_lam;
    TcTerm s_tm_imp, s_tm_all, s_tm_tapp, s_tm_tlam, s_tm_tall;
    TcTerm s_pf_hyp, s_pf_known, s_pf_tmap, s_pf_pfap, s_pf_plam;
    TcTerm s_pf_tlam, s_pf_tpap, s_pf_tplam;
    TcTerm s_prim_none, s_prim_some, s_prims_nil, s_prims_cons;
    TcTerm s_te_absent, s_te_param, s_te_def;
    TcTerm s_ke_absent, s_ke_known, s_se_absent, s_se_param, s_se_known;
    TcTerm s_ka_axiom, s_ka_hole, s_ka_thm;
    TcTerm s_ns_nil, s_ns_node, s_deps;
    TcTerm s_tt_nil, s_tt_node, s_kt_nil, s_kt_node, s_st_nil, s_st_node;
    TcTerm s_tenv, s_thy_idx;
    TcTerm s_thy_select_param, s_thy_select_known;
    TcTerm s_thy_admit_param, s_thy_admit_def, s_thy_admit_axiom;
    TcTerm s_thy_admit_hole, s_thy_fill_hole, s_thy_admit_thm;
    /* Session chaining symbols */
    TcTerm s_sess_state, s_sess_sel_p, s_sess_sel_k;
    TcTerm s_sess_param, s_sess_def, s_sess_axiom, s_sess_hole, s_sess_fill, s_sess_thm;
    /* Nullary expressions */
    TcTerm e_nat_z, e_bool_t, e_bool_f, e_yes;
    TcTerm e_nm_nil, e_names_nil, e_tp_prop, e_prim_none, e_prims_nil;
    TcTerm e_te_absent, e_ke_absent, e_se_absent;
    TcTerm e_ka_axiom, e_ka_hole, e_ka_thm;
    TcTerm e_ns_nil, e_deps_empty, e_tt_nil, e_kt_nil, e_st_nil;
    TcTerm *nats;
    uint32_t nat_cap;
} Syms;

static TcTerm mk_sym(TcTerms *t, const char *s) { return tc_symbol(t, s, strlen(s)); }
static TcTerm mk0(TcTerms *t, TcTerm h) { return tc_expression(t, &h, 1); }
static TcTerm mk1(TcTerms *t, TcTerm h, TcTerm a) { TcTerm v[2] = {h, a}; return tc_expression(t, v, 2); }
static TcTerm mk2(TcTerms *t, TcTerm h, TcTerm a, TcTerm b) { TcTerm v[3] = {h, a, b}; return tc_expression(t, v, 3); }
static TcTerm mk3(TcTerms *t, TcTerm h, TcTerm a, TcTerm b, TcTerm c) { TcTerm v[4] = {h, a, b, c}; return tc_expression(t, v, 4); }
static TcTerm mk4(TcTerms *t, TcTerm h, TcTerm a, TcTerm b, TcTerm c, TcTerm d) { TcTerm v[5] = {h, a, b, c, d}; return tc_expression(t, v, 5); }
static TcTerm mk5(TcTerms *t, TcTerm h, TcTerm a, TcTerm b, TcTerm c, TcTerm d, TcTerm e) { TcTerm v[6] = {h, a, b, c, d, e}; return tc_expression(t, v, 6); }
static TcTerm mk6(TcTerms *t, TcTerm h, TcTerm a, TcTerm b, TcTerm c, TcTerm d, TcTerm e, TcTerm f) { TcTerm v[7] = {h, a, b, c, d, e, f}; return tc_expression(t, v, 7); }

static void syms_init(TcTerms *t, Syms *s) {
    memset(s, 0, sizeof(*s));
#define S(f, lit) s->f = mk_sym(t, lit)
    S(s_demand, "demand"); S(s_value, "value"); S(s_identity, "identity");
    S(s_nat_z, "nat.z"); S(s_nat_s, "nat.s"); S(s_bool_t, "bool.t"); S(s_bool_f, "bool.f"); S(s_yes, "yes");
    S(s_nm_nil, "nm.nil"); S(s_nm_o, "nm.o"); S(s_nm_i, "nm.i");
    S(s_names_nil, "names.nil"); S(s_names_cons, "names.cons");
    S(s_tp_var, "Tp.var"); S(s_tp_prop, "Tp.prop"); S(s_tp_base, "Tp.base"); S(s_tp_arr, "Tp.arr"); S(s_tp_all, "Tp.all");
    S(s_tm_db, "Tm.db"); S(s_tm_named, "Tm.named"); S(s_tm_prim, "Tm.prim");
    S(s_tm_app, "Tm.app"); S(s_tm_lam, "Tm.lam"); S(s_tm_imp, "Tm.imp"); S(s_tm_all, "Tm.all");
    S(s_tm_tapp, "Tm.typeApp"); S(s_tm_tlam, "Tm.typeLam"); S(s_tm_tall, "Tm.typeAll");
    S(s_pf_hyp, "Pf.hyp"); S(s_pf_known, "Pf.known");
    S(s_pf_tmap, "Pf.termApp"); S(s_pf_pfap, "Pf.proofApp"); S(s_pf_plam, "Pf.proofLam");
    S(s_pf_tlam, "Pf.termLam"); S(s_pf_tpap, "Pf.typeApp"); S(s_pf_tplam, "Pf.typeLam");
    S(s_prim_none, "prim.none"); S(s_prim_some, "prim.some");
    S(s_prims_nil, "prims.nil"); S(s_prims_cons, "prims.cons");
    S(s_te_absent, "te.absent"); S(s_te_param, "te.param"); S(s_te_def, "te.def");
    S(s_ke_absent, "ke.absent"); S(s_ke_known, "ke.known");
    S(s_se_absent, "se.absent"); S(s_se_param, "se.param"); S(s_se_known, "se.known");
    S(s_ka_axiom, "ka.axiom"); S(s_ka_hole, "ka.hole"); S(s_ka_thm, "ka.thm");
    S(s_ns_nil, "ns.nil"); S(s_ns_node, "ns.node"); S(s_deps, "deps");
    S(s_tt_nil, "tt.nil"); S(s_tt_node, "tt.node");
    S(s_kt_nil, "kt.nil"); S(s_kt_node, "kt.node");
    S(s_st_nil, "st.nil"); S(s_st_node, "st.node");
    S(s_tenv, "tenv"); S(s_thy_idx, "thy.idx");
    S(s_thy_select_param, "thy.select-param"); S(s_thy_select_known, "thy.select-known");
    S(s_thy_admit_param, "thy.admit-param"); S(s_thy_admit_def, "thy.admit-def");
    S(s_thy_admit_axiom, "thy.admit-axiom"); S(s_thy_admit_hole, "thy.admit-hole");
    S(s_thy_fill_hole, "thy.fill-hole"); S(s_thy_admit_thm, "thy.admit-thm");
    S(s_sess_state, "sess.state");
    S(s_sess_sel_p, "sess.sel-param"); S(s_sess_sel_k, "sess.sel-known");
    S(s_sess_param, "sess.param"); S(s_sess_def, "sess.def");
    S(s_sess_axiom, "sess.axiom"); S(s_sess_hole, "sess.hole");
    S(s_sess_fill, "sess.fill"); S(s_sess_thm, "sess.thm");
#undef S
    s->e_nat_z = mk0(t, s->s_nat_z); s->e_bool_t = mk0(t, s->s_bool_t); s->e_bool_f = mk0(t, s->s_bool_f);
    s->e_yes = mk0(t, s->s_yes); s->e_nm_nil = mk0(t, s->s_nm_nil); s->e_names_nil = mk0(t, s->s_names_nil);
    s->e_tp_prop = mk0(t, s->s_tp_prop); s->e_prim_none = mk0(t, s->s_prim_none); s->e_prims_nil = mk0(t, s->s_prims_nil);
    s->e_te_absent = mk0(t, s->s_te_absent); s->e_ke_absent = mk0(t, s->s_ke_absent); s->e_se_absent = mk0(t, s->s_se_absent);
    s->e_ka_axiom = mk0(t, s->s_ka_axiom); s->e_ka_hole = mk0(t, s->s_ka_hole); s->e_ka_thm = mk0(t, s->s_ka_thm);
    s->e_ns_nil = mk0(t, s->s_ns_nil); s->e_deps_empty = mk2(t, s->s_deps, s->e_ns_nil, s->e_ns_nil);
    s->e_tt_nil = mk0(t, s->s_tt_nil); s->e_kt_nil = mk0(t, s->s_kt_nil); s->e_st_nil = mk0(t, s->s_st_nil);
}

static void syms_free(Syms *s) { free(s->nats); s->nats = NULL; s->nat_cap = 0; }

static TcTerm enc_nat(TcTerms *t, Syms *s, uint32_t n) {
    if (n == 0) return s->e_nat_z;
    if (n < s->nat_cap && s->nats[n]) return s->nats[n];
    if (n >= s->nat_cap) {
        uint32_t nc = s->nat_cap ? s->nat_cap : 64u;
        while (nc <= n) nc *= 2u;
        s->nats = realloc(s->nats, nc * sizeof(TcTerm));
        memset(s->nats + s->nat_cap, 0, (nc - s->nat_cap) * sizeof(TcTerm));
        s->nat_cap = nc;
        s->nats[0] = s->e_nat_z;
    }
    uint32_t k = n;
    while (k > 0 && !s->nats[k]) --k;
    TcTerm cur = s->nats[k];
    while (k < n) { cur = mk1(t, s->s_nat_s, cur); s->nats[++k] = cur; }
    return cur;
}

static TcTerm enc_name(TcTerms *t, Syms *s, uint32_t id) {
    if (id == 0u) return s->e_nm_nil;
    return mk1(t, (id & 1u) ? s->s_nm_i : s->s_nm_o, enc_name(t, s, id >> 1));
}

static TcTerm enc_tp(TcTerms *t, Syms *s, const MgTp *a) {
    switch (a->tag) {
    case MG_TP_VAR:  return mk1(t, s->s_tp_var, enc_nat(t, s, a->n));
    case MG_TP_PROP: return s->e_tp_prop;
    case MG_TP_BASE: return mk1(t, s->s_tp_base, enc_nat(t, s, a->n));
    case MG_TP_ARR:  return mk2(t, s->s_tp_arr, enc_tp(t, s, a->a), enc_tp(t, s, a->b));
    case MG_TP_ALL:  return mk1(t, s->s_tp_all, enc_tp(t, s, a->a));
    default: return 0;
    }
}

static TcTerm enc_tm(TcTerms *t, Syms *s, const MgTm *m) {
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
    default: return 0;
    }
}

static TcTerm enc_pf(TcTerms *t, Syms *s, const MgPf *pf) {
    switch (pf->tag) {
    case MG_PF_HYP:   return mk1(t, s->s_pf_hyp, enc_nat(t, s, pf->n));
    case MG_PF_KNOWN: return mk1(t, s->s_pf_known, enc_name(t, s, pf->n));
    case MG_PF_TMAP:  return mk2(t, s->s_pf_tmap, enc_pf(t, s, pf->p), enc_tm(t, s, pf->t));
    case MG_PF_PFAP:  return mk2(t, s->s_pf_pfap, enc_pf(t, s, pf->p), enc_pf(t, s, pf->q));
    case MG_PF_PLAM:  return mk2(t, s->s_pf_plam, enc_tm(t, s, pf->t), enc_pf(t, s, pf->p));
    case MG_PF_TLAM:  return mk2(t, s->s_pf_tlam, enc_tp(t, s, pf->tp), enc_pf(t, s, pf->p));
    case MG_PF_TPAP:  return mk2(t, s->s_pf_tpap, enc_pf(t, s, pf->p), enc_tp(t, s, pf->tp));
    case MG_PF_TPLAM: return mk1(t, s->s_pf_tplam, enc_pf(t, s, pf->p));
    default: return 0;
    }
}

static TcTerm trie_ns_insert(TcTerms *t, Syms *s, TcTerm ns, uint32_t id) {
    if (ns == s->e_ns_nil) {
        if (id == 0u) return mk3(t, s->s_ns_node, s->e_bool_t, s->e_ns_nil, s->e_ns_nil);
        if (id & 1u) return mk3(t, s->s_ns_node, s->e_bool_f, s->e_ns_nil, trie_ns_insert(t, s, s->e_ns_nil, id >> 1));
        return mk3(t, s->s_ns_node, s->e_bool_f, trie_ns_insert(t, s, s->e_ns_nil, id >> 1), s->e_ns_nil);
    }
    TcTerm b = tc_item(t, ns, 1), l = tc_item(t, ns, 2), r = tc_item(t, ns, 3);
    if (id == 0u) return mk3(t, s->s_ns_node, s->e_bool_t, l, r);
    if (id & 1u) return mk3(t, s->s_ns_node, b, l, trie_ns_insert(t, s, r, id >> 1));
    return mk3(t, s->s_ns_node, b, trie_ns_insert(t, s, l, id >> 1), r);
}

static TcTerm enc_deps(TcTerms *t, Syms *s, const uint32_t *axs, uint32_t na, const uint32_t *hs, uint32_t nh) {
    TcTerm a = s->e_ns_nil, h = s->e_ns_nil;
    for (uint32_t i = 0; i < na; ++i) a = trie_ns_insert(t, s, a, axs[i]);
    for (uint32_t i = 0; i < nh; ++i) h = trie_ns_insert(t, s, h, hs[i]);
    return mk2(t, s->s_deps, a, h);
}

static TcTerm trie_tt_put(TcTerms *t, Syms *s, TcTerm tt, uint32_t id, TcTerm e, TcTerm rk) {
    if (tt == s->e_tt_nil) {
        if (id == 0u) return mk4(t, s->s_tt_node, e, rk, s->e_tt_nil, s->e_tt_nil);
        if (id & 1u) return mk4(t, s->s_tt_node, s->e_te_absent, s->e_nat_z, s->e_tt_nil, trie_tt_put(t, s, s->e_tt_nil, id >> 1, e, rk));
        return mk4(t, s->s_tt_node, s->e_te_absent, s->e_nat_z, trie_tt_put(t, s, s->e_tt_nil, id >> 1, e, rk), s->e_tt_nil);
    }
    TcTerm oe = tc_item(t, tt, 1), or_ = tc_item(t, tt, 2), l = tc_item(t, tt, 3), r = tc_item(t, tt, 4);
    if (id == 0u) return mk4(t, s->s_tt_node, e, rk, l, r);
    if (id & 1u) return mk4(t, s->s_tt_node, oe, or_, l, trie_tt_put(t, s, r, id >> 1, e, rk));
    return mk4(t, s->s_tt_node, oe, or_, trie_tt_put(t, s, l, id >> 1, e, rk), r);
}

static TcTerm trie_kt_put(TcTerms *t, Syms *s, TcTerm kt, uint32_t id, TcTerm e, TcTerm a, TcTerm d) {
    if (kt == s->e_kt_nil) {
        if (id == 0u) return mk5(t, s->s_kt_node, e, a, d, s->e_kt_nil, s->e_kt_nil);
        if (id & 1u) return mk5(t, s->s_kt_node, s->e_ke_absent, s->e_ka_thm, s->e_deps_empty, s->e_kt_nil, trie_kt_put(t, s, s->e_kt_nil, id >> 1, e, a, d));
        return mk5(t, s->s_kt_node, s->e_ke_absent, s->e_ka_thm, s->e_deps_empty, trie_kt_put(t, s, s->e_kt_nil, id >> 1, e, a, d), s->e_kt_nil);
    }
    TcTerm oe = tc_item(t, kt, 1), oa = tc_item(t, kt, 2), od = tc_item(t, kt, 3), l = tc_item(t, kt, 4), r = tc_item(t, kt, 5);
    if (id == 0u) return mk5(t, s->s_kt_node, e, a, d, l, r);
    if (id & 1u) return mk5(t, s->s_kt_node, oe, oa, od, l, trie_kt_put(t, s, r, id >> 1, e, a, d));
    return mk5(t, s->s_kt_node, oe, oa, od, trie_kt_put(t, s, l, id >> 1, e, a, d), r);
}

static TcTerm trie_st_put(TcTerms *t, Syms *s, TcTerm st, uint32_t id, TcTerm e) {
    if (st == s->e_st_nil) {
        if (id == 0u) return mk3(t, s->s_st_node, e, s->e_st_nil, s->e_st_nil);
        if (id & 1u) return mk3(t, s->s_st_node, s->e_se_absent, s->e_st_nil, trie_st_put(t, s, s->e_st_nil, id >> 1, e));
        return mk3(t, s->s_st_node, s->e_se_absent, trie_st_put(t, s, s->e_st_nil, id >> 1, e), s->e_st_nil);
    }
    TcTerm oe = tc_item(t, st, 1), l = tc_item(t, st, 2), r = tc_item(t, st, 3);
    if (id == 0u) return mk3(t, s->s_st_node, e, l, r);
    if (id & 1u) return mk3(t, s->s_st_node, oe, l, trie_st_put(t, s, r, id >> 1, e));
    return mk3(t, s->s_st_node, oe, trie_st_put(t, s, l, id >> 1, e), r);
}

static TcTerm trie_kt_lookup_deps(const TcTerms *t, const Syms *s, TcTerm kt, uint32_t id) {
    while (kt && tc_kind(t, kt) == TC_EXPRESSION && tc_length(t, kt) == 6 &&
           tc_item(t, kt, 0) == s->s_kt_node) {
        if (id == 0u) return tc_item(t, kt, 3);
        kt = (id & 1u) ? tc_item(t, kt, 5) : tc_item(t, kt, 4);
        id >>= 1;
    }
    return 0;
}

static bool is_reserved(const MgTheory *t, uint32_t id) {
    const MgName *n = mg_name_get(&t->store, id);
    if (!n) return false;
    for (uint32_t i = 0; i < t->reserved_len; ++i)
        if (strcmp(n->text, t->reserved[i]) == 0) return true;
    return false;
}

static TcTerm encode_prims(TcTerms *terms, Syms *s, const MgTheory *th) {
    TcTerm ps = s->e_prims_nil;
    for (uint32_t i = th->prim_len; i > 0u; --i) {
        MgTp *pt = th->prims[i - 1u];
        TcTerm e = pt ? mk1(terms, s->s_prim_some, enc_tp(terms, s, pt)) : s->e_prim_none;
        ps = mk2(terms, s->s_prims_cons, e, ps);
    }
    return ps;
}

static TcTerm encode_reserved(TcTerms *terms, Syms *s, const MgTheory *th) {
    TcTerm rs = s->e_names_nil;
    for (uint32_t id = 1u; id < th->store.name_len; ++id)
        if (is_reserved(th, id)) rs = mk2(terms, s->s_names_cons, enc_name(terms, s, id), rs);
    return rs;
}

static TcTerm encode_theory_prefix(TcTerms *terms, Syms *s, const MgTheory *th, uint64_t decl_limit) {
    TcTerm ps = encode_prims(terms, s, th);
    TcTerm rs = encode_reserved(terms, s, th);
    TcTerm sp = s->e_st_nil, sk = s->e_st_nil;
    for (uint32_t i = 0; i < th->assoc_len; ++i) {
        const MgAssociation *a = &th->assoc[i];
        if (a->ns == MG_NS_TERM) sp = trie_st_put(terms, s, sp, a->name, mk1(terms, s->s_se_param, enc_tp(terms, s, a->type)));
        else sk = trie_st_put(terms, s, sk, a->name, mk1(terms, s->s_se_known, enc_tm(terms, s, a->prop)));
    }
    TcTerm tt = s->e_tt_nil, kt = s->e_kt_nil;
    uint64_t nseq = 0;
    for (uint64_t i = 0; i < decl_limit && i < th->decl_len; ++i) {
        const MgDecl *d = th->decls[i];
        switch (d->kind) {
        case MG_DECL_PARAMETER:
            tt = trie_tt_put(terms, s, tt, d->name, mk1(terms, s->s_te_param, enc_tp(terms, s, d->type)), enc_nat(terms, s, (uint32_t)d->seq));
            break;
        case MG_DECL_DEFINITION:
            tt = trie_tt_put(terms, s, tt, d->name, mk2(terms, s->s_te_def, enc_tp(terms, s, d->type), enc_tm(terms, s, d->def)), enc_nat(terms, s, (uint32_t)d->seq));
            break;
        case MG_DECL_AXIOM: {
            TcTerm dv = mk2(terms, s->s_deps, trie_ns_insert(terms, s, s->e_ns_nil, d->name), s->e_ns_nil);
            kt = trie_kt_put(terms, s, kt, d->name, mk1(terms, s->s_ke_known, enc_tm(terms, s, d->prop)), s->e_ka_axiom, dv);
            break;
        }
        case MG_DECL_HOLE: {
            TcTerm dv = mk2(terms, s->s_deps, s->e_ns_nil, trie_ns_insert(terms, s, s->e_ns_nil, d->name));
            kt = trie_kt_put(terms, s, kt, d->name, mk1(terms, s->s_ke_known, enc_tm(terms, s, d->prop)), s->e_ka_hole, dv);
            break;
        }
        case MG_DECL_THEOREM: {
            TcTerm dv = enc_deps(terms, s, d->known_axioms, d->known_axiom_count, d->known_holes, d->known_hole_count);
            kt = trie_kt_put(terms, s, kt, d->name, mk1(terms, s->s_ke_known, enc_tm(terms, s, d->prop)), s->e_ka_thm, dv);
            break;
        }
        default: break;
        }
        if (d->seq + 1u > nseq) nseq = d->seq + 1u;
    }
    TcTerm tenv = mk2(terms, s->s_tenv, ps, tt);
    return mk6(terms, s->s_thy_idx, tenv, rs, enc_nat(terms, s, (uint32_t)nseq), kt, sp, sk);
}

/* Chaining rules appended on top of megalodon_kernel.tcalc for Option (b):
 * a single live Transform session that extends thy.idx in place through all items
 * of a .mg file in ONE tc_explore (delta_run) saturation. */
static const char SESSION_CHAIN_RULES[] =
    "\n"
    "(transform SESS-SEL-P-ASK (read (sess.state $k $t) (sess.sel-param $k $n $a)) (make (demand (thy.select-param $t $n $a))))\n"
    "(transform SESS-SEL-P-STEP (read (sess.state $k $t) (sess.sel-param $k $n $a) (value (thy.select-param $t $n $a) $t2)) (make (sess.state (nat.s $k) $t2)))\n"
    "(transform SESS-SEL-K-ASK (read (sess.state $k $t) (sess.sel-known $k $n $p)) (make (demand (thy.select-known $t $n $p))))\n"
    "(transform SESS-SEL-K-STEP (read (sess.state $k $t) (sess.sel-known $k $n $p) (value (thy.select-known $t $n $p) $t2)) (make (sess.state (nat.s $k) $t2)))\n"
    "(transform SESS-PARAM-ASK (read (sess.state $k $t) (sess.param $k $n $a)) (make (demand (thy.admit-param $t $n $a))))\n"
    "(transform SESS-PARAM-STEP (read (sess.state $k $t) (sess.param $k $n $a) (value (thy.admit-param $t $n $a) $t2)) (make (sess.state (nat.s $k) $t2)))\n"
    "(transform SESS-DEF-ASK (read (sess.state $k $t) (sess.def $k $n $a $b)) (make (demand (thy.admit-def $t $n $a $b))))\n"
    "(transform SESS-DEF-STEP (read (sess.state $k $t) (sess.def $k $n $a $b) (value (thy.admit-def $t $n $a $b) $t2)) (make (sess.state (nat.s $k) $t2)))\n"
    "(transform SESS-AXIOM-ASK (read (sess.state $k $t) (sess.axiom $k $n $p)) (make (demand (thy.admit-axiom $t $n $p))))\n"
    "(transform SESS-AXIOM-STEP (read (sess.state $k $t) (sess.axiom $k $n $p) (value (thy.admit-axiom $t $n $p) $t2)) (make (sess.state (nat.s $k) $t2)))\n"
    "(transform SESS-HOLE-ASK (read (sess.state $k $t) (sess.hole $k $n $p)) (make (demand (thy.admit-hole $t $n $p))))\n"
    "(transform SESS-HOLE-STEP (read (sess.state $k $t) (sess.hole $k $n $p) (value (thy.admit-hole $t $n $p) $t2)) (make (sess.state (nat.s $k) $t2)))\n"
    "(transform SESS-FILL-ASK (read (sess.state $k $t) (sess.fill $k $n $e)) (make (demand (thy.fill-hole $t $n $e))))\n"
    "(transform SESS-FILL-STEP (read (sess.state $k $t) (sess.fill $k $n $e) (value (thy.fill-hole $t $n $e) $t2)) (make (sess.state (nat.s $k) $t2)))\n"
    "(transform SESS-THM-ASK (read (sess.state $k $t) (sess.thm $k $n $p $e)) (make (demand (thy.admit-thm $t $n $p $e))))\n"
    "(transform SESS-THM-STEP (read (sess.state $k $t) (sess.thm $k $n $p $e) (value (thy.admit-thm $t $n $p $e) $t2)) (make (sess.state (nat.s $k) $t2)))\n";

static TcInterpretation default_how(uint64_t budget, TcShortcuts sc) {
    return (TcInterpretation){
        .step = TC_STEP_EVERY,
        .ask = TC_ASK_AFTER_TELLS,
        .store = TC_STORE_SET,
        .matches = TC_MATCHES_SYMMETRIC,
        .budget = budget,
        .backend = TC_BACKEND_C,
        .observe = TC_OBSERVE_OUTCOMES,
        .schedule = RUN_SCHEDULE_CANONICAL,
        .shortcuts = sc,
    };
}

static uint64_t measure_empty_delta_ns(const char *prog_text, size_t prog_len) {
    TcTerms *terms = tc_terms_new();
    TcDeclarations decl = {0};
    TcSyntaxError err = {0};
    TcProgram *p = tc_read_program(terms, prog_text, prog_len, &decl, &err);
    free(decl.region);
    size_t pw = 0;
    tc_program_plans(p, &pw);
    TcInterpretation how = default_how(200000u, TC_SHORTCUTS_TAKEN);
    /* Warm up once then average 10 runs to isolate exact delta_joins + empty step-0 cost. */
    TcOutcomes *w = tc_explore(p, &how);
    tc_outcomes_free(w);
    uint64_t t0 = now_ns();
    for (int i = 0; i < 10; ++i) {
        TcOutcomes *o = tc_explore(p, &how);
        tc_outcomes_free(o);
    }
    uint64_t dt = (now_ns() - t0) / 10u;
    tc_program_free(p);
    tc_terms_free(terms);
    return dt;
}

static uint64_t measure_canonical_sort_ns(TcTerms *terms, const TcOutcomes *o) {
    if (!o || tc_outcomes_count(o) == 0) return 0;
    size_t n = 0;
    const TcTerm *atoms = tc_outcome_atoms(o, 0, &n);
    if (!n) return 0;
    /* Scramble copy into reverse order to approximate unsorted delta_store arrival order. */
    TcTerm *rev = malloc(n * sizeof(TcTerm));
    for (size_t i = 0; i < n; ++i) rev[i] = atoms[n - 1u - i];
    uint64_t t0 = now_ns();
    size_t out_n = 0;
    TcTerm *sorted = tc_canonical_key(terms, rev, n, TC_STORE_SET, &out_n);
    uint64_t dt = now_ns() - t0;
    free(sorted);
    free(rev);
    return dt;
}

static int by_fill_revision(const void *a, const void *b) {
    const MgDecl *x = *(const MgDecl *const *)a, *y = *(const MgDecl *const *)b;
    return (x->filled_rev > y->filled_rev) - (x->filled_rev < y->filled_rev);
}

/* The declarations whose proof was given later, in the order of the fills. */
static const MgDecl **filled_declarations(const MgTheory *th, uint32_t *count) {
    const MgDecl **filled = malloc((size_t)(th->decl_len + 1u) * sizeof *filled);
    *count = 0;
    if (!filled) abort();
    for (uint64_t i = 0; i < th->decl_len; ++i)
        if (th->decls[i]->filled_rev != UINT64_MAX) filled[(*count)++] = th->decls[i];
    qsort(filled, *count, sizeof *filled, by_fill_revision);
    return filled;
}

static void bench_file(const char *mg_path, const char *prog_text, size_t prog_len, uint64_t empty_delta_ns) {
    printf("\n====================================================================\n");
    printf("BENCHMARK: %s\n", mg_path);
    printf("====================================================================\n");

    /* 1. Elaborate & check with the native kernel. */
    MgLedger *ledger = mg_ledger_new();
    MgElabOptions opt = {.theory = MG_PROFILE_EGAL, .kernel = true, .ledger = ledger,
                         .theorem_work = 1000000000ULL};
    MgElab *e = mg_elab_new(&opt);
    MgRunFile rf = {mg_path, false};
    char msg[1024], summary[512];
    uint64_t tc0 = now_ns();
    MgRunStatus rs = mg_run_files(e, &rf, 1, msg, sizeof msg);
    MgStatus fin = mg_elab_finish(e, summary, sizeof summary);
    uint64_t tc_wall = now_ns() - tc0;
    MgTheory *th = mg_elab_theory(e);

    uint32_t nthms = 0, ndefs = 0, nparams = 0, naxioms = 0, nholes = 0;
    for (uint64_t i = 0; i < th->decl_len; ++i) {
        switch (th->decls[i]->kind) {
        case MG_DECL_PARAMETER: ++nparams; break;
        case MG_DECL_DEFINITION: ++ndefs; break;
        case MG_DECL_AXIOM: ++naxioms; break;
        case MG_DECL_HOLE: ++nholes; break;
        case MG_DECL_THEOREM: ++nthms; break;
        default: break;
        }
    }
    printf("Native baseline: status=%d/%d wall=%.3fms\n", (int)rs, (int)fin, (double)tc_wall / 1e6);
    printf("Decls: total=%" PRIu64 " (params=%u defs=%u axioms=%u holes=%u thms=%u assoc=%u)\n",
           th->decl_len, nparams, ndefs, naxioms, nholes, nthms, th->assoc_len);

    /* Measure the native kernel's time on each MG_DECL_THEOREM. */
    uint64_t native_thm_ns = 0;
    for (uint64_t i = 0; i < th->decl_len; ++i) {
        const MgDecl *d = th->decls[i];
        if (d->kind != MG_DECL_THEOREM || !d->proof) continue;
        MgCheck chk;
        mg_check_init(&chk, (MgEnv){.theory = th, .rev = d->added_rev - 1u}, NULL, NULL);
        MgKnownDeps deps = {0};
        uint64_t t0 = now_ns();
        MgStatus st = mg_check_theorem_proof_deps(&chk, d->prop, d->proof, &deps);
        native_thm_ns += (now_ns() - t0);
        mg_known_deps_free(&deps);
        if (st != MG_OK) fprintf(stderr, "WARN native recheck failed on %s\n", d->source_name ? d->source_name : "?");
    }

    /* 2. Option (a) & (a'): isolated per-theorem Transform thy.admit-thm checks! */
    printf("\n--- Option (a) Per-Theorem Isolated Transform Checks (thy.admit-thm) ---\n");
    printf("%-16s %7s %7s %7s %7s %7s %7s %8s %8s %8s %7s %7s\n",
           "Theorem", "encFull", "encIncr", "explore", "dJoins", "dSort", "runNet",
           "states", "patTried", "unifs", "matches", "stored");

    TcTerms *sh_terms = tc_terms_new();
    Syms sh_s;
    syms_init(sh_terms, &sh_s);
    TcTerm inc_ps = encode_prims(sh_terms, &sh_s, th);
    TcTerm inc_rs = encode_reserved(sh_terms, &sh_s, th);
    TcTerm inc_sp = sh_s.e_st_nil, inc_sk = sh_s.e_st_nil;
    for (uint32_t i = 0; i < th->assoc_len; ++i) {
        const MgAssociation *a = &th->assoc[i];
        if (a->ns == MG_NS_TERM) inc_sp = trie_st_put(sh_terms, &sh_s, inc_sp, a->name, mk1(sh_terms, sh_s.s_se_param, enc_tp(sh_terms, &sh_s, a->type)));
        else inc_sk = trie_st_put(sh_terms, &sh_s, inc_sk, a->name, mk1(sh_terms, sh_s.s_se_known, enc_tm(sh_terms, &sh_s, a->prop)));
    }
    TcTerm inc_tt = sh_s.e_tt_nil, inc_kt = sh_s.e_kt_nil;
    uint64_t inc_nseq = 0;

    uint64_t sum_parse = 0, sum_plan = 0, sum_enc_full = 0, sum_enc_incr = 0;
    uint64_t sum_explore = 0, sum_sort = 0, sum_states = 0, sum_pat = 0, sum_unif = 0, sum_matches = 0, sum_stored = 0;
    uint32_t thm_ok = 0;
    uint64_t first_thm_noscut_ns = 0, first_thm_scut_ns = 0;
    uint64_t first_thm_noscut_unif = 0, first_thm_scut_unif = 0;

    uint32_t fill_count = 0;
    const MgDecl **filled = filled_declarations(th, &fill_count);
    uint32_t next_fill_a = 0;
    for (uint64_t i = 0; i < th->decl_len; ++i) {
        const MgDecl *d = th->decls[i];
        while (next_fill_a < fill_count && filled[next_fill_a]->filled_rev < d->added_rev) {
            const MgDecl *fd = filled[next_fill_a];
            TcTerm fdv = enc_deps(sh_terms, &sh_s, fd->fill_axioms, fd->fill_axiom_count,
                                  fd->fill_holes, fd->fill_hole_count);
            inc_kt = trie_kt_put(sh_terms, &sh_s, inc_kt, fd->name,
                                 mk1(sh_terms, sh_s.s_ke_known, enc_tm(sh_terms, &sh_s, fd->prop)),
                                 sh_s.e_ka_thm, fdv);
            ++inc_nseq;
            ++next_fill_a;
        }

        if (d->kind == MG_DECL_THEOREM && d->proof) {
            /* Measure full theory re-encode into a fresh TcTerms. */
            TcTerms *ft = tc_terms_new();
            Syms fs;
            syms_init(ft, &fs);
            uint64_t tf0 = now_ns();
            TcTerm f_thy = encode_theory_prefix(ft, &fs, th, i);
            TcTerm f_call = mk4(ft, fs.s_thy_admit_thm, f_thy, enc_name(ft, &fs, d->name),
                                enc_tm(ft, &fs, d->prop), enc_pf(ft, &fs, d->proof));
            uint64_t enc_full_ns = now_ns() - tf0;
            (void)f_call;
            syms_free(&fs);
            tc_terms_free(ft);

            /* Measure incremental encode in shared TcTerms. */
            uint64_t ti0 = now_ns();
            TcTerm tenv = mk2(sh_terms, sh_s.s_tenv, inc_ps, inc_tt);
            TcTerm thy = mk6(sh_terms, sh_s.s_thy_idx, tenv, inc_rs, enc_nat(sh_terms, &sh_s, (uint32_t)inc_nseq),
                             inc_kt, inc_sp, inc_sk);
            TcTerm call = mk4(sh_terms, sh_s.s_thy_admit_thm, thy, enc_name(sh_terms, &sh_s, d->name),
                              enc_tm(sh_terms, &sh_s, d->prop), enc_pf(sh_terms, &sh_s, d->proof));
            uint64_t enc_incr_ns = now_ns() - ti0;

            /* Parse & plan into fresh TcProgram over shared TcTerms. */
            uint64_t tp0 = now_ns();
            TcDeclarations decl = {0};
            TcSyntaxError err = {0};
            TcProgram *p = tc_read_program(sh_terms, prog_text, prog_len, &decl, &err);
            uint64_t tp1 = now_ns();
            free(decl.region);
            size_t pw = 0;
            tc_program_plans(p, &pw);
            uint64_t tp2 = now_ns();

            tc_program_add_atom(p, mk1(sh_terms, sh_s.s_demand, call));
            TcInterpretation how = default_how(200000u, TC_SHORTCUTS_TAKEN);

            uint64_t tx0 = now_ns();
            TcOutcomes *o = tc_explore(p, &how);
            uint64_t tx1 = now_ns();

            uint64_t sort_ns = measure_canonical_sort_ns(sh_terms, o);

            /* Verify theorem accepted and deps match the native kernel! */
            TcTerm out_thy = 0;
            if (o && tc_outcomes_finished(o) && tc_outcomes_count(o) > 0) {
                size_t na = 0;
                const TcTerm *atoms = tc_outcome_atoms(o, 0, &na);
                for (size_t k = 0; k < na; ++k) {
                    TcTerm a = atoms[k];
                    if (tc_kind(sh_terms, a) == TC_EXPRESSION && tc_length(sh_terms, a) == 3 &&
                        tc_item(sh_terms, a, 0) == sh_s.s_value && tc_item(sh_terms, a, 1) == call) {
                        out_thy = tc_item(sh_terms, a, 2);
                        break;
                    }
                }
            }
            if (out_thy) {
                TcTerm kt2 = tc_item(sh_terms, out_thy, 4);
                TcTerm got_deps = trie_kt_lookup_deps(sh_terms, &sh_s, kt2, d->name);
                TcTerm exp_deps = enc_deps(sh_terms, &sh_s, d->known_axioms, d->known_axiom_count,
                                           d->known_holes, d->known_hole_count);
                if (got_deps == exp_deps) ++thm_ok;
                else fprintf(stderr, "DEPS MISMATCH on %s!\n", d->source_name ? d->source_name : "?");
            } else {
                fprintf(stderr, "REFUSED on %s!\n", d->source_name ? d->source_name : "?");
            }

            uint64_t ex_ns = tx1 - tx0;
            uint64_t net_ns = (ex_ns > empty_delta_ns + sort_ns) ? (ex_ns - empty_delta_ns - sort_ns) : 0;

            printf("%-16.16s %6.3fm %6.3fm %6.3fm %6.3fm %6.3fm %6.3fm %8" PRIu64 " %8" PRIu64 " %8" PRIu64 " %7" PRIu64 " %7" PRIu64 "\n",
                   d->source_name ? d->source_name : "?",
                   (double)enc_full_ns / 1e6, (double)enc_incr_ns / 1e6,
                   (double)ex_ns / 1e6, (double)empty_delta_ns / 1e6,
                   (double)sort_ns / 1e6, (double)net_ns / 1e6,
                   tc_outcomes_states(o), tc_outcomes_patterns_tried(o),
                   tc_outcomes_unifications(o), tc_outcomes_matches(o),
                   tc_outcomes_atoms_stored(o));

            sum_parse += (tp1 - tp0);
            sum_plan += (tp2 - tp1);
            sum_enc_full += enc_full_ns;
            sum_enc_incr += enc_incr_ns;
            sum_explore += ex_ns;
            sum_sort += sort_ns;
            sum_states += tc_outcomes_states(o);
            sum_pat += tc_outcomes_patterns_tried(o);
            sum_unif += tc_outcomes_unifications(o);
            sum_matches += tc_outcomes_matches(o);
            sum_stored += tc_outcomes_atoms_stored(o);

            /* On first theorem, also compare TC_SHORTCUTS_NONE (no semi-naive delta) */
            if (first_thm_scut_ns == 0) {
                first_thm_scut_ns = ex_ns;
                first_thm_scut_unif = tc_outcomes_unifications(o);
                TcInterpretation how_none = default_how(200000u, TC_SHORTCUTS_NONE);
                uint64_t tn0 = now_ns();
                TcOutcomes *o_none = tc_explore(p, &how_none);
                first_thm_noscut_ns = now_ns() - tn0;
                first_thm_noscut_unif = o_none ? tc_outcomes_unifications(o_none) : 0;
                tc_outcomes_free(o_none);
            }

            tc_outcomes_free(o);
            tc_program_free(p);
        }

        /* Incrementally advance sh_terms theory mirror past decl i. */
        switch (d->kind) {
        case MG_DECL_PARAMETER:
            inc_tt = trie_tt_put(sh_terms, &sh_s, inc_tt, d->name, mk1(sh_terms, sh_s.s_te_param, enc_tp(sh_terms, &sh_s, d->type)), enc_nat(sh_terms, &sh_s, (uint32_t)d->seq));
            break;
        case MG_DECL_DEFINITION:
            inc_tt = trie_tt_put(sh_terms, &sh_s, inc_tt, d->name, mk2(sh_terms, sh_s.s_te_def, enc_tp(sh_terms, &sh_s, d->type), enc_tm(sh_terms, &sh_s, d->def)), enc_nat(sh_terms, &sh_s, (uint32_t)d->seq));
            break;
        case MG_DECL_AXIOM: {
            TcTerm dv = mk2(sh_terms, sh_s.s_deps, trie_ns_insert(sh_terms, &sh_s, sh_s.e_ns_nil, d->name), sh_s.e_ns_nil);
            inc_kt = trie_kt_put(sh_terms, &sh_s, inc_kt, d->name, mk1(sh_terms, sh_s.s_ke_known, enc_tm(sh_terms, &sh_s, d->prop)), sh_s.e_ka_axiom, dv);
            break;
        }
        case MG_DECL_HOLE: {
            TcTerm dv = mk2(sh_terms, sh_s.s_deps, sh_s.e_ns_nil, trie_ns_insert(sh_terms, &sh_s, sh_s.e_ns_nil, d->name));
            inc_kt = trie_kt_put(sh_terms, &sh_s, inc_kt, d->name, mk1(sh_terms, sh_s.s_ke_known, enc_tm(sh_terms, &sh_s, d->prop)), sh_s.e_ka_hole, dv);
            break;
        }
        case MG_DECL_THEOREM: {
            TcTerm dv = enc_deps(sh_terms, &sh_s, d->known_axioms, d->known_axiom_count, d->known_holes, d->known_hole_count);
            inc_kt = trie_kt_put(sh_terms, &sh_s, inc_kt, d->name, mk1(sh_terms, sh_s.s_ke_known, enc_tm(sh_terms, &sh_s, d->prop)), sh_s.e_ka_thm, dv);
            break;
        }
        default: break;
        }
        if (d->seq + 1u > inc_nseq) inc_nseq = d->seq + 1u;
    }

    printf("Option (a) theorem parity: %u/%u exact (deps matched)\n", thm_ok, nthms);
    if (nthms > 0) {
        printf("Option (a) totals (%u thms): parse=%.2fms plan=%.2fms encFull=%.3fms encIncr=%.3fms explore=%.2fms (dJoins=%.2fms dSort=%.2fms net=%.2fms)\n",
               nthms, (double)sum_parse / 1e6, (double)sum_plan / 1e6,
               (double)sum_enc_full / 1e6, (double)sum_enc_incr / 1e6,
               (double)sum_explore / 1e6, (double)(empty_delta_ns * nthms) / 1e6,
               (double)sum_sort / 1e6,
               (double)(sum_explore > empty_delta_ns * nthms + sum_sort ? sum_explore - empty_delta_ns * nthms - sum_sort : 0) / 1e6);
        printf("Per-theorem avg: native=%.4fms | opt(a) stateless=%.2fms | opt(a') pre-planned=%.3fms (encIncr=%.4fms dJoins=%.3fms dSort=%.3fms net=%.3fms)\n",
               (double)native_thm_ns / 1e6 / nthms,
               (double)(sum_parse + sum_plan + sum_enc_full + sum_explore) / 1e6 / nthms,
               (double)(sum_enc_incr + sum_explore) / 1e6 / nthms,
               (double)sum_enc_incr / 1e6 / nthms,
               (double)empty_delta_ns / 1e6,
               (double)sum_sort / 1e6 / nthms,
               (double)(sum_explore > empty_delta_ns * nthms + sum_sort ? sum_explore - empty_delta_ns * nthms - sum_sort : 0) / 1e6 / nthms);
        printf("Semi-naive delta impact (1st thm): shortcuts=taken %.3fms (%" PRIu64 " unifs) vs shortcuts=none %.3fms (%" PRIu64 " unifs) -> %.1fx speedup\n",
               (double)first_thm_scut_ns / 1e6, first_thm_scut_unif,
               (double)first_thm_noscut_ns / 1e6, first_thm_noscut_unif,
               first_thm_scut_ns ? (double)first_thm_noscut_ns / (double)first_thm_scut_ns : 0.0);
    }

    /* 3. Option (b): ONE live Transform session extending thy.idx in place! */
    printf("\n--- Option (b) Single Live Transform Session (All %" PRIu64 " Decls + %u Assoc In Place) ---\n",
           th->decl_len, th->assoc_len);
    size_t chain_len = strlen(SESSION_CHAIN_RULES);
    char *sess_txt = malloc(prog_len + chain_len + 1u);
    memcpy(sess_txt, prog_text, prog_len);
    memcpy(sess_txt + prog_len, SESSION_CHAIN_RULES, chain_len + 1u);

    TcTerms *st = tc_terms_new();
    Syms ss;
    syms_init(st, &ss);

    uint64_t sb0 = now_ns();
    TcDeclarations sdecl = {0};
    TcSyntaxError serr = {0};
    TcProgram *sp = tc_read_program(st, sess_txt, prog_len + chain_len, &sdecl, &serr);
    uint64_t sb1 = now_ns();
    free(sdecl.region);
    free(sess_txt);
    size_t spw = 0;
    tc_program_plans(sp, &spw);
    uint64_t sb2 = now_ns();

    /* Encode empty initial theory + all operations once (no repeated theory encoding!). */
    TcTerm init_ps = encode_prims(st, &ss, th);
    TcTerm init_rs = encode_reserved(st, &ss, th);
    TcTerm init_thy = mk6(st, ss.s_thy_idx, mk2(st, ss.s_tenv, init_ps, ss.e_tt_nil),
                          init_rs, ss.e_nat_z, ss.e_kt_nil, ss.e_st_nil, ss.e_st_nil);
    tc_program_add_atom(sp, mk2(st, ss.s_sess_state, ss.e_nat_z, init_thy));

    uint32_t step = 0;
    for (uint32_t i = 0; i < th->assoc_len; ++i) {
        const MgAssociation *a = &th->assoc[i];
        TcTerm k = enc_nat(st, &ss, step++);
        if (a->ns == MG_NS_TERM)
            tc_program_add_atom(sp, mk3(st, ss.s_sess_sel_p, k, enc_name(st, &ss, a->name), enc_tp(st, &ss, a->type)));
        else
            tc_program_add_atom(sp, mk3(st, ss.s_sess_sel_k, k, enc_name(st, &ss, a->name), enc_tm(st, &ss, a->prop)));
    }
    uint32_t next_fill_b = 0;
    for (uint64_t i = 0; i < th->decl_len; ++i) {
        const MgDecl *d = th->decls[i];
        while (next_fill_b < fill_count && filled[next_fill_b]->filled_rev < d->added_rev) {
            const MgDecl *fd = filled[next_fill_b];
            if (fd->fill_proof) {
                TcTerm fk = enc_nat(st, &ss, step++);
                tc_program_add_atom(sp, mk3(st, ss.s_sess_fill, fk, enc_name(st, &ss, fd->name),
                                            enc_pf(st, &ss, fd->fill_proof)));
            }
            ++next_fill_b;
        }
        TcTerm k = enc_nat(st, &ss, step++);
        TcTerm nm = enc_name(st, &ss, d->name);
        switch (d->kind) {
        case MG_DECL_PARAMETER:
            tc_program_add_atom(sp, mk3(st, ss.s_sess_param, k, nm, enc_tp(st, &ss, d->type)));
            break;
        case MG_DECL_DEFINITION:
            tc_program_add_atom(sp, mk4(st, ss.s_sess_def, k, nm, enc_tp(st, &ss, d->type), enc_tm(st, &ss, d->def)));
            break;
        case MG_DECL_AXIOM:
            tc_program_add_atom(sp, mk3(st, ss.s_sess_axiom, k, nm, enc_tm(st, &ss, d->prop)));
            break;
        case MG_DECL_HOLE:
            tc_program_add_atom(sp, mk3(st, ss.s_sess_hole, k, nm, enc_tm(st, &ss, d->prop)));
            break;
        case MG_DECL_THEOREM:
            tc_program_add_atom(sp, mk4(st, ss.s_sess_thm, k, nm, enc_tm(st, &ss, d->prop), enc_pf(st, &ss, d->proof)));
            break;
        default: break;
        }
    }
    while (next_fill_b < fill_count) {
        const MgDecl *fd = filled[next_fill_b];
        if (fd->fill_proof) {
            TcTerm fk = enc_nat(st, &ss, step++);
            tc_program_add_atom(sp, mk3(st, ss.s_sess_fill, fk, enc_name(st, &ss, fd->name),
                                        enc_pf(st, &ss, fd->fill_proof)));
        }
        ++next_fill_b;
    }
    free(filled);
    uint64_t sb3 = now_ns();

    TcInterpretation show = default_how(500000u, TC_SHORTCUTS_TAKEN);
    TcOutcomes *so = tc_explore(sp, &show);
    uint64_t sb4 = now_ns();
    uint64_t s_sort_ns = measure_canonical_sort_ns(st, so);

    /* Check final state (sess.state STEP FINAL_THY) and verify every theorem's deps! */
    TcTerm final_k = enc_nat(st, &ss, step);
    TcTerm final_thy = 0;
    if (so && tc_outcomes_finished(so) && tc_outcomes_count(so) > 0) {
        size_t na = 0;
        const TcTerm *atoms = tc_outcome_atoms(so, 0, &na);
        for (size_t k = 0; k < na; ++k) {
            TcTerm a = atoms[k];
            if (tc_kind(st, a) == TC_EXPRESSION && tc_length(st, a) == 3 &&
                tc_item(st, a, 0) == ss.s_sess_state && tc_item(st, a, 1) == final_k) {
                final_thy = tc_item(st, a, 2);
                break;
            }
        }
    }
    uint32_t sess_deps_ok = 0;
    if (final_thy) {
        TcTerm final_kt = tc_item(st, final_thy, 4);
        for (uint64_t i = 0; i < th->decl_len; ++i) {
            const MgDecl *d = th->decls[i];
            if (d->kind != MG_DECL_THEOREM) continue;
            TcTerm got = trie_kt_lookup_deps(st, &ss, final_kt, d->name);
            TcTerm exp = enc_deps(st, &ss, d->known_axioms, d->known_axiom_count, d->known_holes, d->known_hole_count);
            if (got == exp) ++sess_deps_ok;
        }
    }
    uint64_t s_ex = sb4 - sb3;
    uint64_t s_net = (s_ex > empty_delta_ns + s_sort_ns) ? (s_ex - empty_delta_ns - s_sort_ns) : 0;

    printf("Option (b) live session: reached_step=%u/%u deps_ok=%u/%u finished=%d\n",
           final_thy ? step : 0u, step, sess_deps_ok, nthms, so ? (int)tc_outcomes_finished(so) : 0);
    printf("Option (b) breakdown: parse=%.3fms plan=%.3fms encodeAll=%.3fms explore=%.3fms (dJoins=%.3fms dSort=%.3fms net=%.3fms)\n",
           (double)(sb1 - sb0) / 1e6, (double)(sb2 - sb1) / 1e6,
           (double)(sb3 - sb2) / 1e6, (double)s_ex / 1e6,
           (double)empty_delta_ns / 1e6, (double)s_sort_ns / 1e6, (double)s_net / 1e6);
    printf("Option (b) counters: states=%" PRIu64 " patTried=%" PRIu64 " atomsMet=%" PRIu64 " unifs=%" PRIu64
           " matches=%" PRIu64 " stored=%" PRIu64 " indexes=%" PRIu64 "\n",
           so ? tc_outcomes_states(so) : 0, so ? tc_outcomes_patterns_tried(so) : 0,
           so ? tc_outcomes_atoms_met(so) : 0, so ? tc_outcomes_unifications(so) : 0,
           so ? tc_outcomes_matches(so) : 0, so ? tc_outcomes_atoms_stored(so) : 0,
           so ? tc_outcomes_indexes(so) : 0);
    if (nthms > 0) {
        printf("Option (b) amortized per theorem (explore only, all %u items incl. defs/axioms): %.3fms/thm (incl. 1x parse+plan: %.3fms/thm)\n",
               step, (double)s_ex / 1e6 / nthms, (double)((sb2 - sb0) + s_ex) / 1e6 / nthms);
    }

    tc_outcomes_free(so);
    tc_program_free(sp);
    syms_free(&ss);
    tc_terms_free(st);
    syms_free(&sh_s);
    tc_terms_free(sh_terms);
    mg_elab_free(e);
    mg_ledger_free(ledger);
}

int main(int argc, char **argv) {
    const char *prog_path = getenv("MG_TCALC_PROGRAM");
    if (!prog_path || !*prog_path) prog_path = "tests/tcalc/modules/megalodon_kernel.tcalc";
    size_t prog_len = 0;
    char *prog_text = read_all(prog_path, &prog_len);
    if (!prog_text) {
        fprintf(stderr, "mg_tcalc_bench: cannot read %s\n", prog_path);
        return 2;
    }

    uint64_t empty_delta_ns = measure_empty_delta_ns(prog_text, prog_len);
    printf("Program: %s (%zu bytes)\n", prog_path, prog_len);
    printf("Baseline empty-state tc_explore (delta_joins + step-0 scan of all rules): %.3f ms\n",
           (double)empty_delta_ns / 1e6);

    if (argc > 1) {
        for (int i = 1; i < argc; ++i)
            bench_file(argv[i], prog_text, prog_len, empty_delta_ns);
    } else {
        bench_file("examples/tcalc_hotg_checked_source.mg", prog_text, prog_len, empty_delta_ns);
        bench_file("tests/megalodon/verdict/checked-identity.mg", prog_text, prog_len, empty_delta_ns);
        bench_file("tests/megalodon/verdict/transitive.mg", prog_text, prog_len, empty_delta_ns);
        bench_file("tests/megalodon/verdict/budget.mg", prog_text, prog_len, empty_delta_ns);
        bench_file("tests/megalodon/elab/tac_basic_ok.mg", prog_text, prog_len, empty_delta_ns);
    }

    free(prog_text);
    return 0;
}
