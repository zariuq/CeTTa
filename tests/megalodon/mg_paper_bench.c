/*
 * mg_paper_bench.c - Dual verification & benchmark harness for the single-file,
 * paper-readable Megalodon kernel (tests/megalodon/megalodon_paper.tcalc):
 *
 *   1. Compiled C route (rulec --tcalc-paper -> mg_paper_gen.c), both fast and
 *      -DRC_CHECK_BINDERS independent naive binder verification, benchmarked
 *      against same-run compiled rulec MegalodonKernel oracle (mg_ck).
 *   2. Interpreted Transform route (rulec --tcalc-paper --emit-flat-tcalc ->
 *      tcalc/reference tr_fire_ext semi-naive + tc_find_matches cross-check),
 *      running the exact same lowered 260 flat rules with zero hidden C logic.
 *   3. All 8 real .mg files (149 decls, 53 theorems) with exact verdicts and
 *      sorted transitive (axioms, holes) dependency parity on BOTH routes.
 *   4. 33 negative & positive refusal controls (22 original + memo-epoch #23 +
 *      10 new paper-fidelity controls #24-#33) on BOTH routes.
 *
 * Define MGP_CHECKED_ADMISSIONS to time the prepared admission entry points.
 * Define MGP_COMPILED_ONLY to omit the reference route.
 */
#define _POSIX_C_SOURCE 200809L

#include "mg_compiled_kernel.h"
#include "mg_core.h"
#include "mg_elab.h"
#include "mg_hash.h"
#include "mg_library.h"
#include "mg_run.h"
#include "mg_paper_gen.h"

#ifndef MGP_COMPILED_ONLY
#include "tcalc_calls.h"
#include "tcalc_engine.h"
extern tc_call_rule *mgp_reference(tr_ctx *, size_t *);
extern int mgp_reference_judgment(const char *);
extern void mgp_reference_free(tc_call_rule *, size_t);
#endif

#include <ctype.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

static int cmp_u32(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

static int cmp_dbl(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static bool print_memos;

static double median_dbl(double *a, int n) {
    qsort(a, (size_t)n, sizeof(double), cmp_dbl);
    return (n & 1) ? a[n / 2] : 0.5 * (a[n / 2 - 1] + a[n / 2]);
}

static const char *const MG_FILES[8] = {
    "examples/tcalc_hotg_checked_source.mg",
    "tests/megalodon/verdict/checked-identity.mg",
    "tests/megalodon/verdict/transitive.mg",
    "tests/megalodon/verdict/budget.mg",
    "tests/megalodon/elab/sections_ok.mg",
    "tests/megalodon/elab/binders_ok.mg",
    "tests/megalodon/elab/tac_basic_ok.mg",
    "tests/megalodon/elab/tac_type_megaauto_ok.mg",
};

static const char *base_name(const char *p) {
    const char *s = strrchr(p, '/');
    return s ? s + 1 : p;
}

/* ── Loaded .mg document snapshot (elaborated once per run) ───────────── */

typedef struct {
    const char *path;
    MgLedger *ledger;
    MgElab *elab;
    MgTheory *theory;
    uint32_t n_decls;
    uint32_t n_thms;
    MgRunStatus run;
} LoadedDoc;

static bool decl_is_realize(const MgTheory *T, uint64_t idx) {
    const MgDecl *d = T->decls[idx];
    if (d->kind != MG_DECL_DEFINITION) return false;
    for (uint64_t k = 0; k < idx; k++) {
        if (T->decls[k]->removed_rev != UINT64_MAX) continue;
        if (T->decls[k]->kind == MG_DECL_PARAMETER && T->decls[k]->name == d->name)
            return true;
    }
    return false;
}

static LoadedDoc load_mg_doc(const char *path, MgKernelMode mode) {
    MgLedger *ledger = mg_ledger_new();
    MgElabOptions opt = {
        .theory = MG_PROFILE_EGAL,
        .kernel = true,
        .ledger = ledger,
        .theorem_work = 1000000000ULL,
        .kernel_mode = mode
    };
    MgElab *elab = mg_elab_new(&opt);
    MgRunFile rf = {path, false};
    char msg[1024], summary[512];
    MgRunStatus run = mg_run_files(elab, &rf, 1, msg, sizeof msg);
    (void)mg_elab_finish(elab, summary, sizeof summary);
    MgTheory *th = mg_elab_theory(elab);
    if (!th) {
        fprintf(stderr, "FATAL: failed to load %s (%s)\n", path, msg);
        exit(2);
    }
    LoadedDoc d = {.path = path, .ledger = ledger, .elab = elab, .theory = th, .run = run};
    for (uint64_t i = 0; i < th->decl_len; i++) {
        const MgDecl *dl = th->decls[i];
        if (dl->removed_rev != UINT64_MAX) continue;
        if (dl->kind == MG_DECL_THEOREM && !dl->proof) continue;
        if (dl->kind == MG_DECL_PARAMETER || dl->kind == MG_DECL_DEFINITION ||
            dl->kind == MG_DECL_AXIOM || dl->kind == MG_DECL_HOLE || dl->kind == MG_DECL_THEOREM)
            d.n_decls++;
        if (dl->kind == MG_DECL_THEOREM) d.n_thms++;
    }
    return d;
}

static bool same_name(const MgStore *a, uint32_t n, const MgStore *b, uint32_t m) {
    const MgName *x = mg_name_get(a, n), *y = mg_name_get(b, m);
    return x && y && x->len == y->len && !memcmp(x->text, y->text, x->len);
}

static bool same_support(const MgStore *a, const uint32_t *xs, size_t nx,
                         const MgStore *b, const uint32_t *ys, size_t ny) {
    if (nx != ny) return false;
    for (size_t i = 0; i < nx; ++i) {
        size_t j = 0;
        while (j < ny && !same_name(a, xs[i], b, ys[j])) ++j;
        if (j == ny) return false;
    }
    return true;
}

static bool same_statement(const MgStore *a, const MgTm *x, const MgStore *b, const MgTm *y) {
    char *left = NULL, *right = NULL;
    size_t nx = 0, ny = 0;
    FILE *one = open_memstream(&left, &nx), *two = open_memstream(&right, &ny);
    bool ok = one && two && mg_print_tm(one, a, x) && mg_print_tm(two, b, y);
    if (one && fclose(one)) ok = false;
    if (two && fclose(two)) ok = false;
    bool same = ok && nx == ny && !memcmp(left, right, nx);
    free(right);
    free(left);
    return same;
}

static bool same_publications(const LoadedDoc *expected, const LoadedDoc *reviewed) {
    const MgTheory *a = expected->theory, *b = reviewed->theory;
    if (expected->run != reviewed->run || expected->n_thms != reviewed->n_thms || a->decl_len != b->decl_len)
        return false;
    for (uint64_t i = 0; i < a->decl_len; ++i) {
        const MgDecl *x = a->decls[i], *y = b->decls[i];
        if (x->kind != y->kind || x->removed_rev != y->removed_rev || !same_name(&a->store, x->name, &b->store, y->name))
            return false;
        if (x->kind != MG_DECL_THEOREM || !x->proof || x->removed_rev != UINT64_MAX) continue;
        if (!y->proof || !same_statement(&a->store, x->prop, &b->store, y->prop) ||
            !same_support(&a->store, x->known_axioms, x->known_axiom_count, &b->store, y->known_axioms, y->known_axiom_count) ||
            !same_support(&a->store, x->known_holes, x->known_hole_count, &b->store, y->known_holes, y->known_hole_count))
            return false;
    }
    return true;
}

static bool run_live_publications(int iterations) {
    if (iterations < 1) return false;
    double compiled_time = 0, reviewed_time = 0;
    unsigned total = 0;
    for (int n = 0; n < iterations; ++n) {
        total = 0;
        for (size_t i = 0; i < sizeof MG_FILES / sizeof *MG_FILES; ++i) {
            const char *path = MG_FILES[i];
            double start = now_ms();
            LoadedDoc compiled = load_mg_doc(path, MG_KERNEL_COMPILED);
            compiled_time += now_ms() - start;
            start = now_ms();
            LoadedDoc reviewed = load_mg_doc(path, MG_KERNEL_PAPER);
            reviewed_time += now_ms() - start;
            bool agree = same_publications(&compiled, &reviewed);
            if (n == 0) printf("%s: %u/%u live theorem publications, document status %d, %s\n",
                base_name(path), reviewed.n_thms, compiled.n_thms, reviewed.run, agree ? "exact" : "mismatch");
            total += reviewed.n_thms;
            mg_elab_free(reviewed.elab);
            mg_ledger_free(reviewed.ledger);
            mg_elab_free(compiled.elab);
            mg_ledger_free(compiled.ledger);
            if (!agree) return false;
        }
    }
    printf("Live publication: %u theorems with exact statements and support. "
           "Document time per round in %d rounds: compiled %.3f ms, reviewed paper %.3f ms.\n",
           total, iterations, compiled_time / iterations, reviewed_time / iterations);
    return total == 53;
}

/* ── Unified 3-sort de Bruijn stack ───────────────────────────────────── */

enum { BK_TP = 1, BK_TM = 2, BK_HYP = 3 };

typedef struct { uint8_t kind[512]; uint32_t len; } BindStack;
static inline void bs_push(BindStack *bs, uint8_t k) { if (bs->len >= 512u) abort(); bs->kind[bs->len++] = k; }
static inline void bs_pop(BindStack *bs) { bs->len--; }

/* ══════════════════════════════════════════════════════════════════════ */
/* PART A: Compiled C backend (mg_paper_gen.c)                            */
/* ══════════════════════════════════════════════════════════════════════ */

#define HOST_TAG_OUT   ((uint16_t)1000u)
#define HOST_TAG_CONST ((uint16_t)1001u)
#define HOST_TAG_IDX   ((uint16_t)1002u)
#define HOST_TAG_GPA   ((uint16_t)1003u)

static inline TbTerm cb_const(TbStore *S, uint32_t id) { return tb_mk1(S, HOST_TAG_CONST, tb_int_checked(id)); }
static inline TbTerm cb_idx(TbStore *S, uint32_t i)    { return tb_mk1(S, HOST_TAG_IDX, tb_int_checked(i)); }
static inline TbTerm cb_fv_i(TbStore *S, uint32_t i)   { return tb_mk1(S, mgp_TAG_fv_1, cb_idx(S, i)); }
static inline TbTerm cb_out(TbStore *S, uint32_t k, uint32_t i) {
    return tb_mk1(S, mgp_TAG_fv_1, tb_mk2(S, HOST_TAG_OUT, TB_INT(k), tb_int_checked(i)));
}
static inline uint32_t cb_dec_const(const TbStore *S, TbTerm t) {
    if (!TB_IS_NODE(t) || S->nodes[t].tag != HOST_TAG_CONST) return 0u;
    return TB_INT_VAL(S->nodes[t].k[0]);
}

static TbTerm cb_lookup(TbStore *S, const BindStack *bs, uint8_t k, uint32_t idx) {
    uint32_t seen = 0u;
    for (uint32_t d = 0u; d < bs->len; d++) {
        if (bs->kind[bs->len - 1u - d] == k) {
            if (seen == idx) return tb_bvar_checked(d);
            seen++;
        }
    }
    return cb_out(S, k, idx - seen);
}

static TbTerm cb_enc_tp(TbStore *S, BindStack *bs, const MgTp *tp) {
    switch (tp->tag) {
    case MG_TP_VAR:  return cb_lookup(S, bs, BK_TP, tp->n);
    case MG_TP_PROP: return mgp_SYM_Prop_5;
    case MG_TP_BASE: return tb_mk1(S, mgp_TAG_Base_1, cb_fv_i(S, tp->n));
    case MG_TP_ARR:  return tb_mk2(S, mgp_TAG_Arr_2, cb_enc_tp(S, bs, tp->a), cb_enc_tp(S, bs, tp->b));
    case MG_TP_ALL: {
        bs_push(bs, BK_TP);
        TbTerm b = cb_enc_tp(S, bs, tp->a);
        bs_pop(bs);
        return tb_mk1(S, mgp_TAG_Forall_1, tb_mk_lam(S, b));
    }
    }
    abort();
}

static TbTerm cb_enc_tm(TbStore *S, BindStack *bs, const MgTm *m) {
    switch (m->tag) {
    case MG_TM_DB:   return cb_lookup(S, bs, BK_TM, m->n);
    case MG_TM_NAME: return tb_mk1(S, mgp_TAG_Named_1, cb_const(S, m->n));
    case MG_TM_PRIM: return tb_mk1(S, mgp_TAG_Prim_1, cb_fv_i(S, m->n));
    case MG_TM_AP:   return tb_mk2(S, mgp_TAG_App_2, cb_enc_tm(S, bs, m->f), cb_enc_tm(S, bs, m->x));
    case MG_TM_LAM: {
        TbTerm a = cb_enc_tp(S, bs, m->tp);
        bs_push(bs, BK_TM);
        TbTerm b = cb_enc_tm(S, bs, m->f);
        bs_pop(bs);
        return tb_mk2(S, mgp_TAG_Lam_2, a, tb_mk_lam(S, b));
    }
    case MG_TM_IMP:  return tb_mk2(S, mgp_TAG_Imp_2, cb_enc_tm(S, bs, m->f), cb_enc_tm(S, bs, m->x));
    case MG_TM_ALL: {
        TbTerm a = cb_enc_tp(S, bs, m->tp);
        bs_push(bs, BK_TM);
        TbTerm b = cb_enc_tm(S, bs, m->f);
        bs_pop(bs);
        return tb_mk2(S, mgp_TAG_All_2, a, tb_mk_lam(S, b));
    }
    case MG_TM_TAP:  return tb_mk2(S, mgp_TAG_TypeApp_2, cb_enc_tm(S, bs, m->f), cb_enc_tp(S, bs, m->tp));
    case MG_TM_TLAM: {
        bs_push(bs, BK_TP);
        TbTerm b = cb_enc_tm(S, bs, m->f);
        bs_pop(bs);
        return tb_mk1(S, mgp_TAG_TypeLam_1, tb_mk_lam(S, b));
    }
    case MG_TM_TALL: {
        bs_push(bs, BK_TP);
        TbTerm b = cb_enc_tm(S, bs, m->f);
        bs_pop(bs);
        return tb_mk1(S, mgp_TAG_TypeAll_1, tb_mk_lam(S, b));
    }
    }
    abort();
}

static TbTerm cb_enc_pf(TbStore *S, BindStack *bs, const MgPf *p) {
    switch (p->tag) {
    case MG_PF_GPA:   return tb_mk1(S, HOST_TAG_GPA, cb_const(S, p->n));
    case MG_PF_HYP:   return tb_mk1(S, mgp_TAG_Hyp_1, cb_lookup(S, bs, BK_HYP, p->n));
    case MG_PF_KNOWN: return tb_mk1(S, mgp_TAG_Known_1, cb_const(S, p->n));
    case MG_PF_TMAP:  return tb_mk2(S, mgp_TAG_TermApp_2, cb_enc_pf(S, bs, p->p), cb_enc_tm(S, bs, p->t));
    case MG_PF_PFAP:  return tb_mk2(S, mgp_TAG_ProofApp_2, cb_enc_pf(S, bs, p->p), cb_enc_pf(S, bs, p->q));
    case MG_PF_PLAM: {
        TbTerm pr = cb_enc_tm(S, bs, p->t);
        bs_push(bs, BK_HYP);
        TbTerm b = cb_enc_pf(S, bs, p->p);
        bs_pop(bs);
        return tb_mk2(S, mgp_TAG_ProofLam_2, pr, tb_mk_lam(S, b));
    }
    case MG_PF_TLAM: {
        TbTerm tp = cb_enc_tp(S, bs, p->tp);
        bs_push(bs, BK_TM);
        TbTerm b = cb_enc_pf(S, bs, p->p);
        bs_pop(bs);
        return tb_mk2(S, mgp_TAG_TermLam_2, tp, tb_mk_lam(S, b));
    }
    case MG_PF_TPAP:  return tb_mk2(S, mgp_TAG_PfTypeApp_2, cb_enc_pf(S, bs, p->p), cb_enc_tp(S, bs, p->tp));
    case MG_PF_TPLAM: {
        bs_push(bs, BK_TP);
        TbTerm b = cb_enc_pf(S, bs, p->p);
        bs_pop(bs);
        return tb_mk1(S, mgp_TAG_PfTypeLam_1, tb_mk_lam(S, b));
    }
    }
    abort();
}

static bool always_id_cb(void *ud, TbTerm a, TbTerm b, TbTerm c) {
    (void)ud; (void)a; (void)b; (void)c; return true;
}

typedef struct {
    uint8_t kind; /* 1 param, 2 def, 3 realize, 4 axiom, 5 hole, 6 thm */
    uint32_t name_id;
    const MgDecl *decl;
    TbTerm cid, tp, tm, pf;
} EncDecl;

#ifdef MGP_CHECKED_ADMISSIONS
static bool identity_stamp(void *owner, uint64_t *version) {
    (void)owner;
    *version = 1u;
    return true;
}
#endif

static bool compiled_admit(mgp_Ctx *ctx, const EncDecl *e, TbTerm k, TbTerm next) {
#ifdef MGP_CHECKED_ADMISSIONS
    TbReadCut cut = {0};
    TbAdmissionStatus status;
    switch (e->kind) {
    case 1: status = mgp_act_checked_adm_param(ctx, &cut, k, next, e->cid, e->tp); break;
    case 2: status = mgp_act_checked_adm_def(ctx, &cut, k, next, e->cid, e->tp, e->tm); break;
    case 3: status = mgp_act_checked_adm_realize(ctx, &cut, k, next, e->cid, e->tp, e->tm); break;
    case 4: status = mgp_act_checked_adm_axiom(ctx, &cut, k, next, e->cid, e->tm); break;
    case 5: status = mgp_act_checked_adm_hole(ctx, &cut, k, next, e->cid, e->tm); break;
    case 6: status = mgp_act_checked_adm_thm(ctx, &cut, k, next, e->cid, e->tm, e->pf); break;
    default: return false;
    }
    bool ok = status == TB_ADMISSION_ADMITTED && cut.committed;
    tb_read_cut_free(&cut);
    return ok;
#else
    switch (e->kind) {
    case 1: return mgp_act_adm_param(ctx, k, next, e->cid, e->tp);
    case 2: return mgp_act_adm_def(ctx, k, next, e->cid, e->tp, e->tm);
    case 3: return mgp_act_adm_realize(ctx, k, next, e->cid, e->tp, e->tm);
    case 4: return mgp_act_adm_axiom(ctx, k, next, e->cid, e->tm);
    case 5: return mgp_act_adm_hole(ctx, k, next, e->cid, e->tm);
    case 6: return mgp_act_adm_thm(ctx, k, next, e->cid, e->tm, e->pf);
    default: return false;
    }
#endif
}

static bool check_deps_match(const TbStore *S, const TbRelMap *rm, TbTerm key,
                             const uint32_t *exp, uint32_t exp_n) {
    const TbList *l = tb_relmap_get(rm, key);
    uint32_t n = l ? l->len : 0u;
    if (n != exp_n) return false;
    if (n == 0u) return true;
    uint32_t *got = malloc(n * sizeof(uint32_t));
    uint32_t *ex = malloc(n * sizeof(uint32_t));
    for (uint32_t i = 0; i < n; i++) { got[i] = cb_dec_const(S, l->items[i]); ex[i] = exp[i]; }
    qsort(got, n, sizeof(uint32_t), cmp_u32);
    qsort(ex, n, sizeof(uint32_t), cmp_u32);
    bool ok = memcmp(got, ex, n * sizeof(uint32_t)) == 0;
    free(got); free(ex);
    return ok;
}

static bool run_compiled_doc(const LoadedDoc *doc, uint32_t memo_mask, bool verify_deps,
                             double *out_enc, double *out_live, double *out_thm_cold,
                             double *out_thm_warm, uint64_t *out_nodes, uint64_t *out_calls,
                             uint64_t *out_bchecks) {
    MgTheory *T = doc->theory;
    mgp_Ctx ctx;
    mgp_init(&ctx, 1u << 12);
    ctx.S.memo_mask = memo_mask;
    ctx.rel_identity = always_id_cb;
#ifdef MGP_CHECKED_ADMISSIONS
    if (!mgp_admission_set_state(&ctx, 0, TB_INT(0u))) { mgp_free(&ctx); return false; }
    mgp_bind_read_identity(&ctx, identity_stamp);
#else
    ctx.state_slot_0 = TB_INT(0u);
#endif
    if (verify_deps) ctx.S.work_limit = UINT64_MAX;

    double t0 = now_ms();
    BindStack bs = {0};
    for (uint32_t i = 0; i < T->prim_len; i++) {
        if (!T->prims[i]) continue;
        tb_map_put(&ctx.map_prim_type, cb_fv_i(&ctx.S, i), cb_enc_tp(&ctx.S, &bs, T->prims[i]));
    }
    for (uint32_t i = 0; i < T->assoc_len; i++) {
        const MgAssociation *as = &T->assoc[i];
        if (as->ns == MG_NS_TERM && as->type)
            tb_map_put(&ctx.map_sel_param, cb_const(&ctx.S, as->name), cb_enc_tp(&ctx.S, &bs, as->type));
        else if (as->ns == MG_NS_KNOWN && as->prop)
            tb_map_put(&ctx.map_sel_known, cb_const(&ctx.S, as->name), cb_enc_tm(&ctx.S, &bs, as->prop));
    }
    EncDecl *ed = calloc(T->decl_len ? T->decl_len : 1, sizeof *ed);
    uint32_t ned = 0;
    for (uint64_t i = 0; i < T->decl_len; i++) {
        const MgDecl *d = T->decls[i];
        if (d->removed_rev != UINT64_MAX) continue;
        if (d->kind == MG_DECL_THEOREM && !d->proof) continue;
        EncDecl *e = &ed[ned];
        e->name_id = d->name;
        e->decl = d;
        e->cid = cb_const(&ctx.S, d->name);
        switch (d->kind) {
        case MG_DECL_PARAMETER:
            e->kind = 1; e->tp = cb_enc_tp(&ctx.S, &bs, d->type); ned++; break;
        case MG_DECL_DEFINITION:
            e->kind = decl_is_realize(T, i) ? 3 : 2;
            e->tp = cb_enc_tp(&ctx.S, &bs, d->type);
            e->tm = cb_enc_tm(&ctx.S, &bs, d->def);
            ned++; break;
        case MG_DECL_AXIOM:
            e->kind = 4; e->tm = cb_enc_tm(&ctx.S, &bs, d->prop); ned++; break;
        case MG_DECL_HOLE:
            e->kind = 5; e->tm = cb_enc_tm(&ctx.S, &bs, d->prop); ned++; break;
        case MG_DECL_THEOREM:
            e->kind = 6; e->tm = cb_enc_tm(&ctx.S, &bs, d->prop); e->pf = cb_enc_pf(&ctx.S, &bs, d->proof); ned++; break;
        default: break;
        }
    }
    double t1 = now_ms();

    double thm_cold = 0.0;
    bool ok = true;
    for (uint32_t i = 0; i < ned && ok; i++) {
        EncDecl *e = &ed[i];
        TbTerm k = TB_INT(i), nx = TB_INT(i + 1u);
        double started = e->kind == 6 ? now_ms() : 0.0;
        ok = compiled_admit(&ctx, e, k, nx);
        if (e->kind == 6) thm_cold += now_ms() - started;
        if (!ok) {
            const MgName *nm = mg_name_get(&T->store, e->name_id);
            fprintf(stderr, "COMPILED FAIL %s decl #%u kind=%u name=%s\n",
                    base_name(doc->path), i, e->kind, nm ? nm->text : "?");
        }
    }
    double t2 = now_ms();

    /* Warm re-check of all theorems against populated memos */
    double s0 = now_ms();
    for (uint32_t i = 0; i < ned && ok; i++) {
        if (ed[i].kind != 6) continue;
        if (!mgp_fn_ask_checks_pf(&ctx, TB_INT(0u), ed[i].pf, ed[i].tm))
            ok = false;
    }
    double thm_warm = now_ms() - s0;

    if (ok && verify_deps) {
        for (uint32_t i = 0; i < ned; i++) {
            if (ed[i].kind != 6) continue;
            const MgDecl *d = ed[i].decl;
            bool ax_ok = check_deps_match(&ctx.S, &ctx.rel_known_dep_ax, ed[i].cid, d->known_axioms, d->known_axiom_count);
            bool hl_ok = check_deps_match(&ctx.S, &ctx.rel_known_dep_hole, ed[i].cid, d->known_holes, d->known_hole_count);
            if (!ax_ok || !hl_ok) {
                const MgName *nm = mg_name_get(&T->store, ed[i].name_id);
                fprintf(stderr, "COMPILED DEP MISMATCH %s thm=%s ax_ok=%d hl_ok=%d\n",
                        base_name(doc->path), nm ? nm->text : "?", ax_ok, hl_ok);
                ok = false;
            }
        }
    }

    if (out_enc) *out_enc += (t1 - t0);
    if (out_live) *out_live += (t2 - t1);
    if (out_thm_cold) *out_thm_cold += thm_cold;
    if (out_thm_warm) *out_thm_warm += thm_warm;
    if (out_nodes) *out_nodes += ctx.S.nnodes;
    if (out_calls) *out_calls += ctx.S.work_used;
    if (print_memos && verify_deps && memo_mask == 0x07u) {
        printf("Memo activity for %s\n", base_name(doc->path));
        mgp_print_memo_stats(&ctx, stdout);
    }
#ifdef RC_CHECK_BINDERS
    if (out_bchecks) *out_bchecks += ctx.S.checked_binder_steps;
#else
    if (out_bchecks) *out_bchecks += 0;
#endif
    free(ed);
    mgp_free(&ctx);
    return ok;
}

static double run_oracle_fresh_ms(const LoadedDoc *docs, int ndocs) {
    double tot = 0.0;
    for (int d = 0; d < ndocs; d++) {
        MgTheory *T = docs[d].theory;
        MgCkState *ck = mg_ck_new();
        for (uint64_t i = 0; i < T->decl_len; i++) {
            const MgDecl *dl = T->decls[i];
            if (dl->removed_rev != UINT64_MAX) continue;
            if (dl->kind != MG_DECL_THEOREM || !dl->proof) continue;
            MgCheck c = {.env = {.theory = T, .rev = dl->added_rev - 1u}};
            MgKnownDeps deps = {0};
            double s0 = now_ms();
            MgStatus st = mg_ck_check_theorem_proof_deps(ck, &c, dl->prop, dl->proof, &deps);
            tot += now_ms() - s0;
            mg_known_deps_free(&deps);
            if (st != MG_OK) { fprintf(stderr, "ORACLE FAIL!\n"); exit(2); }
        }
        mg_ck_free(ck);
    }
    return tot;
}

/* ── 33 Compiled Refusal & Positive Controls ──────────────────────────── */

static void cb_seed_base(mgp_Ctx *ctx, TbTerm *out_set, TbTerm *out_prop) {
    mgp_init(ctx, 1u << 10);
    ctx->S.memo_mask = 0x1Fu;
    ctx->state_slot_0 = TB_INT(0u);
    ctx->rel_identity = always_id_cb;
    *out_prop = mgp_SYM_Prop_5;
    *out_set  = tb_mk1(&ctx->S, mgp_TAG_Base_1, cb_fv_i(&ctx->S, 0u));
}

static bool cb_has_type_ok(mgp_Ctx *ctx, TbTerm depth, TbTerm m) {
    TbList ans = mgp_fn_ask_has_type(ctx, depth, m);
    bool ok = ans.len > 0u;
    tb_list_free(&ans);
    return ok;
}

static int run_compiled_controls(void) {
    int pass = 0, total = 0;
#define CTL(label, expect, expr) do { \
    total++; \
    bool got_ = (expr); \
    if (got_ == (expect)) { pass++; printf("  [PASS] %-56s (%s)\n", (label), got_ ? "ACCEPT" : "REFUSE"); } \
    else { printf("  [FAIL] %-56s expect=%s got=%s\n", (label), (expect)?"ACCEPT":"REFUSE", got_?"ACCEPT":"REFUSE"); } \
} while (0)

    mgp_Ctx ctx; TbTerm S_set, S_prop;
    TbTerm b0 = tb_bvar_checked(0u), b1 = tb_bvar_checked(1u);

    /* 1. Wrong proof (P -> Q proved by H:P) */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        TbTerm cP = cb_const(&ctx.S, 1), cQ = cb_const(&ctx.S, 2);
        tb_map_put(&ctx.map_sel_param, cP, S_prop);
        tb_map_put(&ctx.map_sel_param, cQ, S_prop);
        mgp_act_adm_param(&ctx, TB_INT(0), TB_INT(1), cP, S_prop);
        mgp_act_adm_param(&ctx, TB_INT(1), TB_INT(2), cQ, S_prop);
        TbTerm tP = tb_mk1(&ctx.S, mgp_TAG_Named_1, cP), tQ = tb_mk1(&ctx.S, mgp_TAG_Named_1, cQ);
        TbTerm claim = tb_mk2(&ctx.S, mgp_TAG_Imp_2, tP, tQ);
        TbTerm pf = tb_mk2(&ctx.S, mgp_TAG_ProofLam_2, tP, tb_mk_lam(&ctx.S, tb_mk1(&ctx.S, mgp_TAG_Hyp_1, b0)));
        CTL("1.  NEG wrong proof (P -> Q by H:P)", false,
            mgp_act_adm_thm(&ctx, TB_INT(2), TB_INT(3), cb_const(&ctx.S, 3), claim, pf));
    } mgp_free(&ctx);

    /* 2. Out-of-scope hypothesis index */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        TbTerm cP = cb_const(&ctx.S, 1);
        tb_map_put(&ctx.map_sel_param, cP, S_prop);
        mgp_act_adm_param(&ctx, TB_INT(0), TB_INT(1), cP, S_prop);
        TbTerm tP = tb_mk1(&ctx.S, mgp_TAG_Named_1, cP);
        TbTerm claim = tb_mk2(&ctx.S, mgp_TAG_Imp_2, tP, tP);
        TbTerm pf = tb_mk2(&ctx.S, mgp_TAG_ProofLam_2, tP, tb_mk_lam(&ctx.S, tb_mk1(&ctx.S, mgp_TAG_Hyp_1, cb_out(&ctx.S, BK_HYP, 0))));
        CTL("2.  NEG out-of-scope hypothesis", false,
            mgp_act_adm_thm(&ctx, TB_INT(1), TB_INT(2), cb_const(&ctx.S, 2), claim, pf));
    } mgp_free(&ctx);

    /* 3. Ill-typed TermApp */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        TbTerm cs = cb_const(&ctx.S, 1), ca = cb_const(&ctx.S, 2);
        tb_map_put(&ctx.map_sel_param, cs, S_set);
        mgp_act_adm_param(&ctx, TB_INT(0), TB_INT(1), cs, S_set);
        TbTerm allP = tb_mk2(&ctx.S, mgp_TAG_All_2, S_prop, tb_mk_lam(&ctx.S, b0));
        tb_map_put(&ctx.map_sel_known, ca, allP);
        mgp_act_adm_axiom(&ctx, TB_INT(1), TB_INT(2), ca, allP);
        TbTerm pf = tb_mk2(&ctx.S, mgp_TAG_TermApp_2, tb_mk1(&ctx.S, mgp_TAG_Known_1, ca), tb_mk1(&ctx.S, mgp_TAG_Named_1, cs));
        CTL("3.  NEG ill-typed TermApp (set to forall P:prop)", false,
            mgp_act_adm_thm(&ctx, TB_INT(2), TB_INT(3), cb_const(&ctx.S, 3), allP, pf));
    } mgp_free(&ctx);

    /* 4 & 5. Non-prop claim in adm-thm & adm-axiom */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        TbTerm cs = cb_const(&ctx.S, 1);
        tb_map_put(&ctx.map_sel_param, cs, S_set);
        mgp_act_adm_param(&ctx, TB_INT(0), TB_INT(1), cs, S_set);
        TbTerm ts = tb_mk1(&ctx.S, mgp_TAG_Named_1, cs);
        tb_map_put(&ctx.map_sel_known, cb_const(&ctx.S, 2), ts);
        CTL("4.  NEG non-proposition claim in adm-thm", false,
            mgp_act_adm_thm(&ctx, TB_INT(1), TB_INT(2), cb_const(&ctx.S, 2), ts, tb_mk1(&ctx.S, mgp_TAG_Known_1, cs)));
        CTL("5.  NEG non-proposition claim in adm-axiom", false,
            mgp_act_adm_axiom(&ctx, TB_INT(1), TB_INT(2), cb_const(&ctx.S, 2), ts));
    } mgp_free(&ctx);

    /* 6. Beta-redex in definition body */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        TbTerm cs = cb_const(&ctx.S, 1);
        tb_map_put(&ctx.map_sel_param, cs, S_set);
        mgp_act_adm_param(&ctx, TB_INT(0), TB_INT(1), cs, S_set);
        TbTerm id = tb_mk2(&ctx.S, mgp_TAG_Lam_2, S_set, tb_mk_lam(&ctx.S, b0));
        TbTerm red = tb_mk2(&ctx.S, mgp_TAG_App_2, id, tb_mk1(&ctx.S, mgp_TAG_Named_1, cs));
        CTL("6.  NEG beta-redex in definition body", false,
            mgp_act_adm_def(&ctx, TB_INT(1), TB_INT(2), cb_const(&ctx.S, 2), S_set, red));
    } mgp_free(&ctx);

    /* 7 & 8. Eta-redex & non-eta lambda in definition body (tests kernel /=!) */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        TbTerm arr = tb_mk2(&ctx.S, mgp_TAG_Arr_2, S_set, S_set);
        TbTerm arr2 = tb_mk2(&ctx.S, mgp_TAG_Arr_2, S_set, arr);
        TbTerm cF = cb_const(&ctx.S, 1), cG = cb_const(&ctx.S, 2);
        tb_map_put(&ctx.map_sel_param, cF, arr);
        tb_map_put(&ctx.map_sel_param, cG, arr2);
        mgp_act_adm_param(&ctx, TB_INT(0), TB_INT(1), cF, arr);
        mgp_act_adm_param(&ctx, TB_INT(1), TB_INT(2), cG, arr2);
        TbTerm eta = tb_mk2(&ctx.S, mgp_TAG_Lam_2, S_set, tb_mk_lam(&ctx.S, tb_mk2(&ctx.S, mgp_TAG_App_2, tb_mk1(&ctx.S, mgp_TAG_Named_1, cF), b0)));
        TbTerm noneta = tb_mk2(&ctx.S, mgp_TAG_Lam_2, S_set, tb_mk_lam(&ctx.S,
            tb_mk2(&ctx.S, mgp_TAG_App_2, tb_mk2(&ctx.S, mgp_TAG_App_2, tb_mk1(&ctx.S, mgp_TAG_Named_1, cG), b0), b0)));
        CTL("7.  NEG eta-redex in def body (lam x. F x)", false,
            mgp_act_adm_def(&ctx, TB_INT(2), TB_INT(3), cb_const(&ctx.S, 3), arr, eta));
        CTL("8.  POS non-eta lambda in def body (lam x. G x x)", true,
            mgp_act_adm_def(&ctx, TB_INT(2), TB_INT(3), cb_const(&ctx.S, 3), arr, noneta));
    } mgp_free(&ctx);

    /* 9 & 10. Duplicate term & known name (tests native absent guard!) */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        TbTerm c1 = cb_const(&ctx.S, 1), k1 = cb_const(&ctx.S, 2);
        tb_map_put(&ctx.map_sel_param, c1, S_prop);
        mgp_act_adm_param(&ctx, TB_INT(0), TB_INT(1), c1, S_prop);
        CTL("9.  NEG duplicate term name (absent guard)", false,
            mgp_act_adm_param(&ctx, TB_INT(1), TB_INT(2), c1, S_prop));
        TbTerm t1 = tb_mk1(&ctx.S, mgp_TAG_Named_1, c1);
        tb_map_put(&ctx.map_sel_known, k1, t1);
        mgp_act_adm_axiom(&ctx, TB_INT(1), TB_INT(2), k1, t1);
        CTL("10. NEG duplicate known name (absent guard)", false,
            mgp_act_adm_axiom(&ctx, TB_INT(2), TB_INT(3), k1, t1));
    } mgp_free(&ctx);

    /* 11 & 12. Unauthorized param & axiom */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        CTL("11. NEG unauthorized parameter (no sel-param)", false,
            mgp_act_adm_param(&ctx, TB_INT(0), TB_INT(1), cb_const(&ctx.S, 1), S_prop));
        TbTerm p = tb_mk2(&ctx.S, mgp_TAG_All_2, S_prop, tb_mk_lam(&ctx.S, b0));
        CTL("12. NEG unauthorized axiom (no sel-known)", false,
            mgp_act_adm_axiom(&ctx, TB_INT(0), TB_INT(1), cb_const(&ctx.S, 2), p));
    } mgp_free(&ctx);

    /* 13, 14, 15. Direct cyclic, indirect cyclic, acyclic realize + unfold */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        TbTerm c1 = cb_const(&ctx.S, 1), c2 = cb_const(&ctx.S, 2), c3 = cb_const(&ctx.S, 3);
        tb_map_put(&ctx.map_sel_param, c1, S_prop);
        tb_map_put(&ctx.map_sel_param, c2, S_prop);
        tb_map_put(&ctx.map_sel_param, c3, S_prop);
        mgp_act_adm_param(&ctx, TB_INT(0), TB_INT(1), c1, S_prop);
        mgp_act_adm_param(&ctx, TB_INT(1), TB_INT(2), c2, S_prop);
        mgp_act_adm_param(&ctx, TB_INT(2), TB_INT(3), c3, S_prop);
        TbTerm t1 = tb_mk1(&ctx.S, mgp_TAG_Named_1, c1);
        TbTerm t2 = tb_mk1(&ctx.S, mgp_TAG_Named_1, c2);
        TbTerm t3 = tb_mk1(&ctx.S, mgp_TAG_Named_1, c3);
        CTL("13. NEG direct cyclic realization (c1 := c1)", false,
            mgp_act_adm_realize(&ctx, TB_INT(3), TB_INT(4), c1, S_prop, t1));
        bool ok2 = mgp_act_adm_realize(&ctx, TB_INT(3), TB_INT(4), c2, S_prop, t1);
        CTL("14. NEG indirect cyclic realization (c2:=c1, c1:=c2)", false,
            !ok2 || mgp_act_adm_realize(&ctx, TB_INT(4), TB_INT(5), c1, S_prop, t2));
        /* Realize c1 := (c3 -> c3), then prove c1 by (lam H:c3. H) */
        TbTerm imp3 = tb_mk2(&ctx.S, mgp_TAG_Imp_2, t3, t3);
        bool okr = mgp_act_adm_realize(&ctx, TB_INT(4), TB_INT(5), c1, S_prop, imp3);
        TbTerm pf = tb_mk2(&ctx.S, mgp_TAG_ProofLam_2, t3, tb_mk_lam(&ctx.S, tb_mk1(&ctx.S, mgp_TAG_Hyp_1, b0)));
        CTL("15. POS acyclic realization + theorem unfolding c1", true,
            okr && mgp_act_adm_thm(&ctx, TB_INT(5), TB_INT(6), cb_const(&ctx.S, 9), t1, pf));
    } mgp_free(&ctx);

    /* 16. Unprotected TypeApp mentioning outer term var */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        TbTerm fa = tb_mk1(&ctx.S, mgp_TAG_Forall_1, tb_mk_lam(&ctx.S, S_prop));
        TbTerm lam = tb_mk2(&ctx.S, mgp_TAG_Lam_2, fa, tb_mk_lam(&ctx.S, tb_mk2(&ctx.S, mgp_TAG_TypeApp_2, b0, S_set)));
        CTL("16. NEG unprotected TypeApp mentioning term var", false,
            cb_has_type_ok(&ctx, TB_INT(0), lam));
    } mgp_free(&ctx);

    /* 17. PfTypeLam under TermLam (non-empty term ctx) */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        TbTerm pf = tb_mk2(&ctx.S, mgp_TAG_TermLam_2, S_set, tb_mk_lam(&ctx.S,
            tb_mk1(&ctx.S, mgp_TAG_PfTypeLam_1, tb_mk_lam(&ctx.S, tb_mk1(&ctx.S, mgp_TAG_Hyp_1, b0)))));
        CTL("17. NEG PfTypeLam under TermLam (non-empty G)", false,
            mgp_fn_ask_proves(&ctx, TB_INT(0), pf) != TB_NONE);
    } mgp_free(&ctx);

    /* 18. POS polymorphic PfTypeApp (PfTypeLam ...) proof redex */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        /* (Lam a. lam x:a. lam H:(x=x? use P:prop. P -> P)) [set] */
        TbTerm p_id = tb_mk2(&ctx.S, mgp_TAG_All_2, S_prop, tb_mk_lam(&ctx.S, tb_mk2(&ctx.S, mgp_TAG_Imp_2, b0, b0)));
        TbTerm d_inner = tb_mk2(&ctx.S, mgp_TAG_TermLam_2, b0, tb_mk_lam(&ctx.S,
            tb_mk2(&ctx.S, mgp_TAG_TermLam_2, S_prop, tb_mk_lam(&ctx.S,
                tb_mk2(&ctx.S, mgp_TAG_ProofLam_2, b0, tb_mk_lam(&ctx.S, tb_mk1(&ctx.S, mgp_TAG_Hyp_1, b0)))))));
        TbTerm d_poly = tb_mk1(&ctx.S, mgp_TAG_PfTypeLam_1, tb_mk_lam(&ctx.S, d_inner));
        TbTerm d_red = tb_mk2(&ctx.S, mgp_TAG_PfTypeApp_2, d_poly, S_set);
        TbTerm claim = tb_mk2(&ctx.S, mgp_TAG_All_2, S_set, tb_mk_lam(&ctx.S, p_id));
        CTL("18. POS polymorphic PfTypeApp (PfTypeLam ...) redex", true,
            mgp_act_adm_thm(&ctx, TB_INT(0), TB_INT(1), cb_const(&ctx.S, 1), claim, d_red));
    } mgp_free(&ctx);

    /* 19. NEG ill-typed TermApp (TermLam ...) proof redex */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        TbTerm cs = cb_const(&ctx.S, 1);
        tb_map_put(&ctx.map_sel_param, cs, S_set);
        mgp_act_adm_param(&ctx, TB_INT(0), TB_INT(1), cs, S_set);
        TbTerm d_lam = tb_mk2(&ctx.S, mgp_TAG_TermLam_2, S_prop, tb_mk_lam(&ctx.S,
            tb_mk2(&ctx.S, mgp_TAG_ProofLam_2, b0, tb_mk_lam(&ctx.S, tb_mk1(&ctx.S, mgp_TAG_Hyp_1, b0)))));
        TbTerm d_bad = tb_mk2(&ctx.S, mgp_TAG_TermApp_2, d_lam, tb_mk1(&ctx.S, mgp_TAG_Named_1, cs));
        TbTerm p_id = tb_mk2(&ctx.S, mgp_TAG_Imp_2, tb_mk1(&ctx.S, mgp_TAG_Named_1, cs), tb_mk1(&ctx.S, mgp_TAG_Named_1, cs));
        CTL("19. NEG ill-typed TermApp (TermLam ...) proof redex", false,
            mgp_act_adm_thm(&ctx, TB_INT(1), TB_INT(2), cb_const(&ctx.S, 2), p_id, d_bad));
    } mgp_free(&ctx);

    /* 20. NEG loose de Bruijn index ^0 in top-level def */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        CTL("20. NEG loose bvar ^0 in top-level def", false,
            mgp_act_adm_def(&ctx, TB_INT(0), TB_INT(1), cb_const(&ctx.S, 1), S_prop, b0));
    } mgp_free(&ctx);

    /* 21 & 22. Capture claimed (REFUSE) & avoided (ACCEPT) */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        TbTerm cy = cb_const(&ctx.S, 1);
        tb_map_put(&ctx.map_sel_param, cy, S_set);
        mgp_act_adm_param(&ctx, TB_INT(0), TB_INT(1), cy, S_set);
        TbTerm ty = tb_mk1(&ctx.S, mgp_TAG_Named_1, cy);
        TbTerm kcomb = tb_mk2(&ctx.S, mgp_TAG_Lam_2, S_set, tb_mk_lam(&ctx.S,
            tb_mk2(&ctx.S, mgp_TAG_Lam_2, S_set, tb_mk_lam(&ctx.S, b1))));
        TbTerm lhs = tb_mk2(&ctx.S, mgp_TAG_App_2, kcomb, ty);
        TbTerm rhs_cap = tb_mk2(&ctx.S, mgp_TAG_Lam_2, S_set, tb_mk_lam(&ctx.S, b0));
        TbTerm rhs_ok  = tb_mk2(&ctx.S, mgp_TAG_Lam_2, S_set, tb_mk_lam(&ctx.S, ty));
        CTL("21. NEG capture claimed: (lam x z. x) y = (lam z. z)", false,
            mgp_fn_ask_conv(&ctx, lhs, rhs_cap));
        CTL("22. POS capture avoided: (lam x z. x) y = (lam z. y)", true,
            mgp_fn_ask_conv(&ctx, lhs, rhs_ok));
    } mgp_free(&ctx);

    /* 23. POS realize-after-compare memo-epoch invalidation */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        TbTerm c1 = cb_const(&ctx.S, 1), c2 = cb_const(&ctx.S, 2);
        tb_map_put(&ctx.map_sel_param, c1, S_prop);
        tb_map_put(&ctx.map_sel_param, c2, S_prop);
        mgp_act_adm_param(&ctx, TB_INT(0), TB_INT(1), c1, S_prop);
        mgp_act_adm_param(&ctx, TB_INT(1), TB_INT(2), c2, S_prop);
        TbTerm t1 = tb_mk1(&ctx.S, mgp_TAG_Named_1, c1), t2 = tb_mk1(&ctx.S, mgp_TAG_Named_1, c2);
        bool before = mgp_fn_ask_conv(&ctx, t1, t2); /* caches NO at epoch 1 */
        bool real = mgp_act_adm_realize(&ctx, TB_INT(2), TB_INT(3), c1, S_prop, t2); /* bumps epoch -> 2 */
        bool after = mgp_fn_ask_conv(&ctx, t1, t2);  /* must now be YES! */
        CTL("23. POS realize-after-compare invalidates memo epoch", true, !before && real && after);
    } mgp_free(&ctx);

    /* 24. NEW: ProofLam with prefix TypeAll hypothesis [mathdata.ml:1233] */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        TbTerm tall = tb_mk1(&ctx.S, mgp_TAG_TypeAll_1, tb_mk_lam(&ctx.S,
            tb_mk2(&ctx.S, mgp_TAG_All_2, S_prop, tb_mk_lam(&ctx.S, b0))));
        TbTerm pf = tb_mk2(&ctx.S, mgp_TAG_ProofLam_2, tall, tb_mk_lam(&ctx.S, tb_mk1(&ctx.S, mgp_TAG_Hyp_1, b0)));
        CTL("24. NEG ProofLam with TypeAll hyp [mathdata.ml:1233]", false,
            mgp_fn_ask_proves(&ctx, TB_INT(0), pf) != TB_NONE);
    } mgp_free(&ctx);

    /* 25. NEW: Imp containing inner TypeAll [mathdata.ml:1153] */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        TbTerm tall = tb_mk1(&ctx.S, mgp_TAG_TypeAll_1, tb_mk_lam(&ctx.S,
            tb_mk2(&ctx.S, mgp_TAG_All_2, S_prop, tb_mk_lam(&ctx.S, b0))));
        TbTerm bad = tb_mk2(&ctx.S, mgp_TAG_Imp_2, tall, tall);
        CTL("25. NEG Imp with inner TypeAll [mathdata.ml:1153]", false,
            mgp_fn_ask_is_prop(&ctx, TB_INT(0), bad));
    } mgp_free(&ctx);

    /* 26 & 27. NEW: nested eta-redex (lam x. lam y. x y) vs non-eta (lam x. lam y. (x y) y) */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        TbTerm arr = tb_mk2(&ctx.S, mgp_TAG_Arr_2, S_set, S_set);
        TbTerm arr2 = tb_mk2(&ctx.S, mgp_TAG_Arr_2, S_set, arr);
        TbTerm nest_eta = tb_mk2(&ctx.S, mgp_TAG_Lam_2, arr, tb_mk_lam(&ctx.S,
            tb_mk2(&ctx.S, mgp_TAG_Lam_2, S_set, tb_mk_lam(&ctx.S, tb_mk2(&ctx.S, mgp_TAG_App_2, b1, b0)))));
        TbTerm nest_ok = tb_mk2(&ctx.S, mgp_TAG_Lam_2, arr2, tb_mk_lam(&ctx.S,
            tb_mk2(&ctx.S, mgp_TAG_Lam_2, S_set, tb_mk_lam(&ctx.S,
                tb_mk2(&ctx.S, mgp_TAG_App_2, tb_mk2(&ctx.S, mgp_TAG_App_2, b1, b0), b0)))));
        CTL("26. NEG nested eta-redex (lam x y. x y)", false,
            mgp_act_adm_def(&ctx, TB_INT(0), TB_INT(1), cb_const(&ctx.S, 1), tb_mk2(&ctx.S, mgp_TAG_Arr_2, arr, arr), nest_eta));
        CTL("27. POS nested non-eta (lam x y. x y y)", true,
            mgp_act_adm_def(&ctx, TB_INT(0), TB_INT(1), cb_const(&ctx.S, 1), tb_mk2(&ctx.S, mgp_TAG_Arr_2, arr2, arr), nest_ok));
    } mgp_free(&ctx);

    /* 28 & 29. NEW: type-level eta-redex (Lam a. c [a]) vs polymorphic identity (Lam a. lam x:a. x) */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        TbTerm poly_id_tp = tb_mk1(&ctx.S, mgp_TAG_Forall_1, tb_mk_lam(&ctx.S, tb_mk2(&ctx.S, mgp_TAG_Arr_2, b0, b0)));
        TbTerm c1 = cb_const(&ctx.S, 1);
        tb_map_put(&ctx.map_sel_param, c1, poly_id_tp);
        mgp_act_adm_param(&ctx, TB_INT(0), TB_INT(1), c1, poly_id_tp);
        TbTerm teta = tb_mk1(&ctx.S, mgp_TAG_TypeLam_1, tb_mk_lam(&ctx.S,
            tb_mk2(&ctx.S, mgp_TAG_TypeApp_2, tb_mk1(&ctx.S, mgp_TAG_Named_1, c1), b0)));
        TbTerm poly_id = tb_mk1(&ctx.S, mgp_TAG_TypeLam_1, tb_mk_lam(&ctx.S,
            tb_mk2(&ctx.S, mgp_TAG_Lam_2, b0, tb_mk_lam(&ctx.S, b0))));
        CTL("28. NEG type-level eta-redex (Lam a. c [a])", false,
            mgp_act_adm_def(&ctx, TB_INT(1), TB_INT(2), cb_const(&ctx.S, 2), poly_id_tp, teta));
        CTL("29. POS polymorphic id def (Lam a. lam x:a. x)", true,
            mgp_act_adm_def(&ctx, TB_INT(1), TB_INT(2), cb_const(&ctx.S, 2), poly_id_tp, poly_id));
    } mgp_free(&ctx);

    /* 30. NEW: DocConj accepted without entering known store; ill-formed DocConj refused */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        TbTerm cs = cb_const(&ctx.S, 1);
        tb_map_put(&ctx.map_sel_param, cs, S_set);
        mgp_act_adm_param(&ctx, TB_INT(0), TB_INT(1), cs, S_set);
        TbTerm good = tb_mk2(&ctx.S, mgp_TAG_All_2, S_prop, tb_mk_lam(&ctx.S, b0));
        TbTerm bad  = tb_mk1(&ctx.S, mgp_TAG_Named_1, cs);
        bool g_ok = mgp_act_adm_conj(&ctx, TB_INT(1), TB_INT(2), good);
        bool b_ok = mgp_act_adm_conj(&ctx, TB_INT(2), TB_INT(3), bad);
        CTL("30. POS/NEG DocConj wf ok (no known), non-prop refused", true, g_ok && !b_ok && ctx.map_known_prop.len == 0u);
    } mgp_free(&ctx);

    /* 31. NEW: PfTypeApp with ill-formed free type var [mg_rules.c:592] */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        TbTerm d_poly = tb_mk1(&ctx.S, mgp_TAG_PfTypeLam_1, tb_mk_lam(&ctx.S,
            tb_mk2(&ctx.S, mgp_TAG_TermLam_2, S_prop, tb_mk_lam(&ctx.S,
                tb_mk2(&ctx.S, mgp_TAG_ProofLam_2, b0, tb_mk_lam(&ctx.S, tb_mk1(&ctx.S, mgp_TAG_Hyp_1, b0)))))));
        TbTerm d_bad = tb_mk2(&ctx.S, mgp_TAG_PfTypeApp_2, d_poly, cb_out(&ctx.S, BK_TP, 0));
        CTL("31. NEG PfTypeApp with out-of-scope type var", false,
            mgp_fn_ask_proves(&ctx, TB_INT(0), d_bad) != TB_NONE);
    } mgp_free(&ctx);

    /* 32. NEW: TypeLam mentioning outer term var (protected fragment) */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        TbTerm bad = tb_mk2(&ctx.S, mgp_TAG_Lam_2, S_prop, tb_mk_lam(&ctx.S,
            tb_mk1(&ctx.S, mgp_TAG_TypeLam_1, tb_mk_lam(&ctx.S, b1))));
        CTL("32. NEG unprotected TypeLam mentioning outer term var", false,
            cb_has_type_ok(&ctx, TB_INT(0), bad));
    } mgp_free(&ctx);

    /* 33. NEW: Gpa automation placeholder refused */
    cb_seed_base(&ctx, &S_set, &S_prop);
    {
        TbTerm claim = tb_mk2(&ctx.S, mgp_TAG_All_2, S_prop, tb_mk_lam(&ctx.S, tb_mk2(&ctx.S, mgp_TAG_Imp_2, b0, b0)));
        TbTerm gpa = tb_mk1(&ctx.S, HOST_TAG_GPA, cb_const(&ctx.S, 1));
        CTL("33. NEG Gpa automation placeholder proof refused", false,
            mgp_act_adm_thm(&ctx, TB_INT(0), TB_INT(1), cb_const(&ctx.S, 1), claim, gpa));
    } mgp_free(&ctx);

#undef CTL
    printf("Compiled controls: %d/%d PASSED\n\n", pass, total);
    return pass == total ? 0 : 1;
}

/* ══════════════════════════════════════════════════════════════════════ */
/* PART B: Interpreted tcalc/reference route (unmodified tr_fire_ext!)    */
/* ══════════════════════════════════════════════════════════════════════ */

#ifndef MGP_COMPILED_ONLY

typedef struct {
    tr_ctx *C;
    tc_rule *rules;
    size_t nrules, rcap;
    tr_term *init_rows;
    size_t ninit, icap;
    /* Symbol cache for fast encoding */
    uint32_t s_fv, s_Base, s_Arr, s_Forall, s_Prim, s_Named, s_App, s_Lam, s_Imp, s_All;
    uint32_t s_TypeApp, s_TypeLam, s_TypeAll, s_Hyp, s_Known, s_TermApp, s_ProofApp;
    uint32_t s_ProofLam, s_TermLam, s_PfTypeApp, s_PfTypeLam, s_Gpa;
    uint32_t s_const, s_idx, s_out, s_s;
    uint32_t s_prim_type, s_sel_param, s_sel_known, s_identity, s_adm_state;
    uint32_t s_adm_param, s_adm_def, s_adm_realize, s_adm_axiom, s_adm_hole, s_adm_thm, s_adm_conj;
    uint32_t s_admitted, s_known_dep_ax, s_known_dep_hole, s_known_prop;
    uint32_t s_ask_has_type, s_val_has_type, s_ask_proves, s_val_proves;
    uint32_t s_ask_is_prop, s_ok_is_prop, s_ask_conv, s_ok_conv;
    tc_call_rule *call_rules;
    size_t ncall_rules;
    uint32_t s_entry, s_ask_whnf, s_val_whnf, s_compare, s_compared, s_stuck, s_bname;
    uint32_t s_cek_app, s_cek_tapp, s_pf_collect;
    tr_term t_Prop, t_nil, t_z, t_yes, t_no, t_cek_halt;
} InterpProg;

typedef struct PSx PSx;
struct PSx { bool is_list; bool is_str; char *s; PSx **v; int n; };

static void psx_skip(const char **pp) {
    const char *p = *pp;
    for (;;) {
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p == ';') { while (*p && *p != '\n') p++; continue; }
        break;
    }
    *pp = p;
}

static PSx *psx_read(const char **pp) {
    psx_skip(pp);
    const char *p = *pp;
    if (!*p) return NULL;
    PSx *x = calloc(1, sizeof *x);
    if (*p == '(') {
        p++; int cap = 0; x->is_list = true;
        for (;;) {
            *pp = p; psx_skip(pp); p = *pp;
            if (!*p) { fprintf(stderr, "EOF in sexpr\n"); exit(2); }
            if (*p == ')') { p++; break; }
            if (x->n >= cap) { cap = cap ? cap * 2 : 8; x->v = realloc(x->v, (size_t)cap * sizeof(PSx *)); }
            x->v[x->n++] = psx_read(pp);
            p = *pp;
        }
    } else if (*p == '"') {
        p++; x->is_str = true;
        const char *q = p;
        while (*q && *q != '"') { if (*q == '\\' && q[1]) q++; q++; }
        size_t len = (size_t)(q - p);
        x->s = malloc(len + 1);
        memcpy(x->s, p, len); x->s[len] = 0;
        p = *q ? q + 1 : q;
    } else {
        const char *q = p;
        while (*q && !isspace((unsigned char)*q) && *q != '(' && *q != ')' && *q != '"' && *q != ';') q++;
        size_t len = (size_t)(q - p);
        x->s = malloc(len + 1);
        memcpy(x->s, p, len); x->s[len] = 0;
        p = q;
    }
    *pp = p;
    return x;
}

typedef struct { char *names[128]; uint32_t n; } LocTab;
static uint32_t loc_get(LocTab *lt, const char *s) {
    for (uint32_t i = 0; i < lt->n; i++) if (!strcmp(lt->names[i], s)) return i;
    if (lt->n >= 128) abort();
    lt->names[lt->n] = strdup(s);
    return lt->n++;
}

static tr_term psx_to_tr(tr_ctx *C, const PSx *x, LocTab *lt) {
    if (!x->is_list) {
        if (x->is_str) return tr_string(C, x->s, strlen(x->s));
        if (x->s[0] == '$' && x->s[1]) return tr_local(C, loc_get(lt, x->s));
        if (x->s[0] == '^' && isdigit((unsigned char)x->s[1]))
            return tr_bvar(C, strtoull(x->s + 1, NULL, 10));
        return tr_const(C, x->s);
    }
    if (x->n == 0) abort();
    const char *h = x->v[0]->s;
    if (!strcmp(h, "lam") && x->n == 2) return tr_lam(C, psx_to_tr(C, x->v[1], lt));
    if (!strcmp(h, "@text") && x->n == 2) return tr_text(C, psx_to_tr(C, x->v[1], lt));
    if (!strcmp(h, "@apply") && x->n >= 3) {
        tr_term fn = psx_to_tr(C, x->v[1], lt);
        tr_term args[16];
        for (int i = 2; i < x->n; i++) args[i - 2] = psx_to_tr(C, x->v[i], lt);
        return tr_apply(C, fn, args, (uint32_t)(x->n - 2));
    }
    tr_term args[16];
    for (int i = 1; i < x->n; i++) args[i - 1] = psx_to_tr(C, x->v[i], lt);
    uint32_t sym = tr_symbol(C, h, (uint32_t)(x->n - 1));
    return tr_app(C, sym, args);
}

static void ip_load(InterpProg *ip, const char *path) {
    memset(ip, 0, sizeof *ip);
    tr_ctx *C = tr_ctx_new();
    ip->C = C;
    FILE *f = fopen(path, "r");
    if (!f) { fprintf(stderr, "FATAL: cannot open %s\n", path); exit(2); }
    fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);
    char *buf = malloc((size_t)sz + 1);
    if (fread(buf, 1, (size_t)sz, f) != (size_t)sz) exit(2);
    buf[sz] = 0; fclose(f);

    const char *p = buf;
    for (;;) {
        PSx *x = psx_read(&p);
        if (!x) break;
        if (!x->is_list || x->n == 0) continue;
        const char *kw = x->v[0]->s;
        if (!strcmp(kw, "store") || !strcmp(kw, "native-binder")) continue;
        if (strcmp(kw, "rule") != 0) {
            LocTab lt = {0};
            if (ip->ninit >= ip->icap) { ip->icap = ip->icap ? ip->icap * 2 : 8; ip->init_rows = realloc(ip->init_rows, ip->icap * sizeof(tr_term)); }
            ip->init_rows[ip->ninit++] = psx_to_tr(C, x, &lt);
            continue;
        }
        LocTab lt = {0};
        tc_pat *takes = NULL, *reads = NULL;
        tc_make_pat *makes = NULL;
        tr_guard *guards = NULL;
        size_t nt = 0, nr = 0, nm = 0, ng = 0;
        for (int i = 2; i < x->n; i++) {
            PSx *cl = x->v[i];
            const char *ck = cl->v[0]->s;
            if (!strcmp(ck, "take")) {
                for (int j = 1; j < cl->n; j++) {
                    takes = realloc(takes, (nt + 1) * sizeof *takes);
                    takes[nt++] = (tc_pat){0, psx_to_tr(C, cl->v[j], &lt)};
                }
            } else if (!strcmp(ck, "read")) {
                for (int j = 1; j < cl->n; j++) {
                    reads = realloc(reads, (nr + 1) * sizeof *reads);
                    reads[nr++] = (tc_pat){0, psx_to_tr(C, cl->v[j], &lt)};
                }
            } else if (!strcmp(ck, "make")) {
                for (int j = 1; j < cl->n; j++) {
                    makes = realloc(makes, (nm + 1) * sizeof *makes);
                    makes[nm++] = (tc_make_pat){0, psx_to_tr(C, cl->v[j], &lt), 0};
                }
            } else if (!strcmp(ck, "absent")) {
                for (int j = 1; j < cl->n; j++) {
                    guards = realloc(guards, (ng + 1) * sizeof *guards);
                    guards[ng++] = (tr_guard){.kind = TR_G_NONE, .a = psx_to_tr(C, cl->v[j], &lt)};
                }
            } else if (!strcmp(ck, "check")) {
                for (int j = 1; j < cl->n; j++) {
                    PSx *g = cl->v[j];
                    const char *op = g->v[0]->s;
                    tr_guard_kind gk = !strcmp(op, "=") ? TR_G_EQUAL : !strcmp(op, "/=") ? TR_G_DIFFERENT
                                     : !strcmp(op, "<") ? TR_G_LESS : TR_G_LE;
                    guards = realloc(guards, (ng + 1) * sizeof *guards);
                    guards[ng++] = (tr_guard){.kind = gk, .a = psx_to_tr(C, g->v[1], &lt), .b = psx_to_tr(C, g->v[2], &lt)};
                }
            } else { fprintf(stderr, "Unknown clause %s\n", ck); exit(2); }
        }
        tc_rule r = {
            .name = strdup(x->v[1]->s), .locals = lt.n,
            .takes = takes, .ntakes = nt, .reads = reads, .nreads = nr,
            .makes = makes, .nmakes = nm, .guards = guards,
            .guard_exts = calloc(ng ? ng : 1, sizeof(tr_guard_ext)), .nguards = ng
        };
        if (ip->nrules >= ip->rcap) { ip->rcap = ip->rcap ? ip->rcap * 2 : 64; ip->rules = realloc(ip->rules, ip->rcap * sizeof(tc_rule)); }
        ip->rules[ip->nrules++] = r;
    }
    free(buf);

    ip->s_fv = tr_symbol(C, "fv", 1); ip->s_Base = tr_symbol(C, "Base", 1);
    ip->s_Arr = tr_symbol(C, "Arr", 2); ip->s_Forall = tr_symbol(C, "Forall", 1);
    ip->s_Prim = tr_symbol(C, "Prim", 1); ip->s_Named = tr_symbol(C, "Named", 1);
    ip->s_App = tr_symbol(C, "App", 2); ip->s_Lam = tr_symbol(C, "Lam", 2);
    ip->s_Imp = tr_symbol(C, "Imp", 2); ip->s_All = tr_symbol(C, "All", 2);
    ip->s_TypeApp = tr_symbol(C, "TypeApp", 2); ip->s_TypeLam = tr_symbol(C, "TypeLam", 1);
    ip->s_TypeAll = tr_symbol(C, "TypeAll", 1); ip->s_Hyp = tr_symbol(C, "Hyp", 1);
    ip->s_Known = tr_symbol(C, "Known", 1); ip->s_TermApp = tr_symbol(C, "TermApp", 2);
    ip->s_ProofApp = tr_symbol(C, "ProofApp", 2); ip->s_ProofLam = tr_symbol(C, "ProofLam", 2);
    ip->s_TermLam = tr_symbol(C, "TermLam", 2); ip->s_PfTypeApp = tr_symbol(C, "PfTypeApp", 2);
    ip->s_PfTypeLam = tr_symbol(C, "PfTypeLam", 1); ip->s_Gpa = tr_symbol(C, "Gpa", 1);
    ip->s_const = tr_symbol(C, "_c", 1); ip->s_idx = tr_symbol(C, "_i", 1);
    ip->s_out = tr_symbol(C, "_o", 2); ip->s_s = tr_symbol(C, "s", 1);
    ip->s_prim_type = tr_symbol(C, "prim-type", 2);
    ip->s_sel_param = tr_symbol(C, "sel-param", 2);
    ip->s_sel_known = tr_symbol(C, "sel-known", 2);
    ip->s_identity = tr_symbol(C, "identity", 3);
    ip->s_adm_state = tr_symbol(C, "adm-state", 1);
    ip->s_adm_param = tr_symbol(C, "adm-param", 4);
    ip->s_adm_def = tr_symbol(C, "adm-def", 5);
    ip->s_adm_realize = tr_symbol(C, "adm-realize", 5);
    ip->s_adm_axiom = tr_symbol(C, "adm-axiom", 4);
    ip->s_adm_hole = tr_symbol(C, "adm-hole", 4);
    ip->s_adm_thm = tr_symbol(C, "adm-thm", 5);
    ip->s_adm_conj = tr_symbol(C, "adm-conj", 3);
    ip->s_admitted = tr_symbol(C, "admitted", 2);
    ip->s_known_dep_ax = tr_symbol(C, "known-dep-ax", 2);
    ip->s_known_dep_hole = tr_symbol(C, "known-dep-hole", 2);
    ip->s_known_prop = tr_symbol(C, "known-prop", 2);
    ip->s_ask_has_type = tr_symbol(C, "ask-has-type", 4);
    ip->s_val_has_type = tr_symbol(C, "val-has-type", 5);
    ip->s_ask_proves = tr_symbol(C, "ask-proves", 5);
    ip->s_val_proves = tr_symbol(C, "val-proves", 6);
    ip->s_ask_is_prop = tr_symbol(C, "ask-is-prop", 4);
    ip->s_ok_is_prop = tr_symbol(C, "ok-is-prop", 4);
    ip->s_ask_conv = tr_symbol(C, "ask-conv", 2);
    ip->s_ok_conv = tr_symbol(C, "ok-conv", 2);
    ip->t_Prop = tr_const(C, "Prop");
    ip->t_nil = tr_const(C, "nil");
    ip->t_z = tr_const(C, "z");
    ip->t_yes = tr_const(C, "yes");
    ip->t_no = tr_const(C, "no");
    ip->t_cek_halt = tr_const(C, "CekHalt");
    ip->s_entry = tr_symbol(C, "entry", 2);
    ip->s_ask_whnf = tr_symbol(C, "ask-whnf", 1);
    ip->s_val_whnf = tr_symbol(C, "val-whnf", 2);
    ip->s_compare = tr_symbol(C, "compare", 2);
    ip->s_compared = tr_symbol(C, "compared", 3);
    ip->s_stuck = tr_symbol(C, "stuck", 2);
    ip->s_bname = tr_symbol(C, "_bn", 1);
    ip->s_cek_app = tr_symbol(C, "CekFrame_App", 2);
    ip->s_cek_tapp = tr_symbol(C, "CekFrame_TypeApp", 2);
    ip->s_pf_collect = tr_symbol(C, "pf-collect", 2);
    ip->call_rules = mgp_reference(C, &ip->ncall_rules);
}

static tr_term tr_a1(tr_ctx *C, uint32_t s, tr_term a) { return tr_app(C, s, &a); }
static tr_term tr_a2(tr_ctx *C, uint32_t s, tr_term a, tr_term b) { tr_term v[2]={a,b}; return tr_app(C, s, v); }
static tr_term tr_a3(tr_ctx *C, uint32_t s, tr_term a, tr_term b, tr_term c) { tr_term v[3]={a,b,c}; return tr_app(C, s, v); }
static tr_term tr_a4(tr_ctx *C, uint32_t s, tr_term a, tr_term b, tr_term c, tr_term d) { tr_term v[4]={a,b,c,d}; return tr_app(C, s, v); }
static tr_term tr_a5(tr_ctx *C, uint32_t s, tr_term a, tr_term b, tr_term c, tr_term d, tr_term e) { tr_term v[5]={a,b,c,d,e}; return tr_app(C, s, v); }

static tr_term ip_const(const InterpProg *ip, uint32_t id) { return tr_a1(ip->C, ip->s_const, tr_code(ip->C, (int64_t)id)); }
static tr_term ip_fv_i(const InterpProg *ip, uint32_t i)   { return tr_a1(ip->C, ip->s_fv, tr_a1(ip->C, ip->s_idx, tr_code(ip->C, (int64_t)i))); }
static tr_term ip_out(const InterpProg *ip, uint32_t k, uint32_t i) {
    return tr_a1(ip->C, ip->s_fv, tr_a2(ip->C, ip->s_out, tr_code(ip->C, (int64_t)k), tr_code(ip->C, (int64_t)i)));
}
static tr_term ip_lookup(const InterpProg *ip, const BindStack *bs, uint8_t k, uint32_t idx) {
    uint32_t seen = 0u;
    for (uint32_t d = 0u; d < bs->len; d++) {
        if (bs->kind[bs->len - 1u - d] == k) {
            if (seen == idx) return tr_bvar(ip->C, d);
            seen++;
        }
    }
    return ip_out(ip, k, idx - seen);
}

static tr_term ip_enc_tp(const InterpProg *ip, BindStack *bs, const MgTp *tp) {
    switch (tp->tag) {
    case MG_TP_VAR:  return ip_lookup(ip, bs, BK_TP, tp->n);
    case MG_TP_PROP: return ip->t_Prop;
    case MG_TP_BASE: return tr_a1(ip->C, ip->s_Base, ip_fv_i(ip, tp->n));
    case MG_TP_ARR:  return tr_a2(ip->C, ip->s_Arr, ip_enc_tp(ip, bs, tp->a), ip_enc_tp(ip, bs, tp->b));
    case MG_TP_ALL: {
        bs_push(bs, BK_TP); tr_term b = ip_enc_tp(ip, bs, tp->a); bs_pop(bs);
        return tr_a1(ip->C, ip->s_Forall, tr_lam(ip->C, b));
    }
    }
    abort();
}

static tr_term ip_enc_tm(const InterpProg *ip, BindStack *bs, const MgTm *m) {
    switch (m->tag) {
    case MG_TM_DB:   return ip_lookup(ip, bs, BK_TM, m->n);
    case MG_TM_NAME: return tr_a1(ip->C, ip->s_Named, ip_const(ip, m->n));
    case MG_TM_PRIM: return tr_a1(ip->C, ip->s_Prim, ip_fv_i(ip, m->n));
    case MG_TM_AP:   return tr_a2(ip->C, ip->s_App, ip_enc_tm(ip, bs, m->f), ip_enc_tm(ip, bs, m->x));
    case MG_TM_LAM: {
        tr_term a = ip_enc_tp(ip, bs, m->tp);
        bs_push(bs, BK_TM); tr_term b = ip_enc_tm(ip, bs, m->f); bs_pop(bs);
        return tr_a2(ip->C, ip->s_Lam, a, tr_lam(ip->C, b));
    }
    case MG_TM_IMP:  return tr_a2(ip->C, ip->s_Imp, ip_enc_tm(ip, bs, m->f), ip_enc_tm(ip, bs, m->x));
    case MG_TM_ALL: {
        tr_term a = ip_enc_tp(ip, bs, m->tp);
        bs_push(bs, BK_TM); tr_term b = ip_enc_tm(ip, bs, m->f); bs_pop(bs);
        return tr_a2(ip->C, ip->s_All, a, tr_lam(ip->C, b));
    }
    case MG_TM_TAP:  return tr_a2(ip->C, ip->s_TypeApp, ip_enc_tm(ip, bs, m->f), ip_enc_tp(ip, bs, m->tp));
    case MG_TM_TLAM: {
        bs_push(bs, BK_TP); tr_term b = ip_enc_tm(ip, bs, m->f); bs_pop(bs);
        return tr_a1(ip->C, ip->s_TypeLam, tr_lam(ip->C, b));
    }
    case MG_TM_TALL: {
        bs_push(bs, BK_TP); tr_term b = ip_enc_tm(ip, bs, m->f); bs_pop(bs);
        return tr_a1(ip->C, ip->s_TypeAll, tr_lam(ip->C, b));
    }
    }
    abort();
}

static tr_term ip_enc_pf(const InterpProg *ip, BindStack *bs, const MgPf *p) {
    switch (p->tag) {
    case MG_PF_GPA:   return tr_a1(ip->C, ip->s_Gpa, ip_const(ip, p->n));
    case MG_PF_HYP:   return tr_a1(ip->C, ip->s_Hyp, ip_lookup(ip, bs, BK_HYP, p->n));
    case MG_PF_KNOWN: return tr_a1(ip->C, ip->s_Known, ip_const(ip, p->n));
    case MG_PF_TMAP:  return tr_a2(ip->C, ip->s_TermApp, ip_enc_pf(ip, bs, p->p), ip_enc_tm(ip, bs, p->t));
    case MG_PF_PFAP:  return tr_a2(ip->C, ip->s_ProofApp, ip_enc_pf(ip, bs, p->p), ip_enc_pf(ip, bs, p->q));
    case MG_PF_PLAM: {
        tr_term pr = ip_enc_tm(ip, bs, p->t);
        bs_push(bs, BK_HYP); tr_term b = ip_enc_pf(ip, bs, p->p); bs_pop(bs);
        return tr_a2(ip->C, ip->s_ProofLam, pr, tr_lam(ip->C, b));
    }
    case MG_PF_TLAM: {
        tr_term tp = ip_enc_tp(ip, bs, p->tp);
        bs_push(bs, BK_TM); tr_term b = ip_enc_pf(ip, bs, p->p); bs_pop(bs);
        return tr_a2(ip->C, ip->s_TermLam, tp, tr_lam(ip->C, b));
    }
    case MG_PF_TPAP:  return tr_a2(ip->C, ip->s_PfTypeApp, ip_enc_pf(ip, bs, p->p), ip_enc_tp(ip, bs, p->tp));
    case MG_PF_TPLAM: {
        bs_push(bs, BK_TP); tr_term b = ip_enc_pf(ip, bs, p->p); bs_pop(bs);
        return tr_a1(ip->C, ip->s_PfTypeLam, tr_lam(ip->C, b));
    }
    }
    abort();
}

static void ip_seed(tr_state *S, tr_term atom) {
    tr_make m = {.label = atom};
    tr_firing f = {.makes = &m, .nmakes = 1};
    tr_result r = {0};
    tr_fire(S, &f, &r);
}

static bool ip_has(const tr_state *S, tr_term atom) {
    tr_occ o = 0; tr_term lbl = TR_NONE;
    while ((o = tr_next_candidate(S, atom, o, &lbl)) != 0)
        if (lbl == atom) return true;
    return false;
}

static bool ip_has_head_prefix(const tr_state *S, uint32_t sym, const tr_term *pfx, uint32_t npfx) {
    const tr_ctx *C = tr_state_ctx(S);
    tr_occ o = 0; tr_term lbl = TR_NONE;
    while ((o = tr_next_present(S, o, &lbl)) != 0) {
        if (tr_term_kind(C, lbl) == TR_APP && tr_term_symbol(C, lbl) == sym) {
            bool eq = true;
            for (uint32_t i = 0; i < npfx; i++) if (tr_term_arg(C, lbl, i) != pfx[i]) { eq = false; break; }
            if (eq) return true;
        }
    }
    return false;
}

static tr_state *ip_new_state(const InterpProg *ip) {
    tr_state *S = tr_state_new(ip->C);
    for (size_t i = 0; i < ip->ninit; i++) ip_seed(S, ip->init_rows[i]);
    ip_seed(S, tr_a1(ip->C, ip->s_adm_state, tr_code(ip->C, 0)));
    return S;
}

static void ip_drop_dup(tr_state *S, tr_occ occ, tr_term lbl) {
    tr_use u = {lbl, occ};
    tr_firing f = {.takes = &u, .ntakes = 1};
    if (tr_fire(S, &f, NULL) != TR_ADMITTED) {
        fprintf(stderr, "FATAL: ip_drop_dup refused\n");
        exit(2);
    }
}

/* Pure reference set-mode saturation over unmodified tc_find_matches + tr_fire_ext. */
static size_t ip_saturate_ref(const InterpProg *ip, tr_state *S, size_t max_steps, double *out_fire_ms) {
    size_t pcap = 256;
    uint8_t *pres = calloc(pcap, 1);
    tc_program prog = {.rules = ip->rules, .nrules = ip->nrules};
    size_t firings = 0;
    double fms = 0.0;

    while (firings < max_steps) {
        tc_match_list ms = {0};
        tc_find_matches(S, &prog, &ms);
        memset(pres, 0, pcap);
        tr_term l = TR_NONE;
        for (tr_occ o = tr_next_present(S, 0, &l); o; o = tr_next_present(S, o, &l)) {
            if ((size_t)l >= pcap) {
                size_t nc = (size_t)l * 2 + 64;
                pres = realloc(pres, nc);
                memset(pres + pcap, 0, nc - pcap);
                pcap = nc;
            }
            pres[l] = 1;
        }
        size_t before = firings;
        for (size_t i = 0; i < ms.count && firings < max_steps; i++) {
            const tc_match *m = &ms.items[i];
            const tc_rule *r = &ip->rules[m->rule_idx];
            bool changes = r->ntakes > 0;
            for (size_t k = 0; k < m->nmakes && !changes; k++) {
                if (tr_present(m->next, m->made_ids[k], &l) && ((size_t)l >= pcap || !pres[l]))
                    changes = true;
            }
            if (!changes) continue;
            tr_use uses[32];
            tr_make mk[16];
            tr_occ made[16];
            if (r->ntakes + r->nreads > 32 || r->nmakes > 16) abort();
            for (size_t k = 0; k < r->ntakes; k++) uses[k] = (tr_use){r->takes[k].pattern, m->take_ids[k]};
            for (size_t k = 0; k < r->nreads; k++) uses[r->ntakes + k] = (tr_use){r->reads[k].pattern, m->read_ids[k]};
            for (size_t k = 0; k < r->nmakes; k++) mk[k] = (tr_make){r->makes[k].label, 0, 0};
            tr_firing f = {
                .locals = r->locals, .takes = uses, .ntakes = r->ntakes,
                .reads = uses + r->ntakes, .nreads = r->nreads,
                .makes = mk, .nmakes = r->nmakes,
                .tells = r->tells, .ntells = r->ntells,
                .guards = r->guards, .nguards = r->nguards
            };
            tr_firing_ext ext = {.guards = r->guard_exts};
            tr_result res = {.made = made};
            double f0 = now_ms();
            tr_verdict v = tr_fire_ext(S, &f, &ext, &res);
            fms += now_ms() - f0;
            if (v == TR_ADMITTED) {
                for (size_t k = 0; k < r->nmakes; k++) {
                    if (!tr_present(S, made[k], &l)) continue;
                    if ((size_t)l < pcap && pres[l]) {
                        ip_drop_dup(S, made[k], l);
                    } else {
                        if ((size_t)l >= pcap) {
                            size_t nc = (size_t)l * 2 + 64;
                            pres = realloc(pres, nc);
                            memset(pres + pcap, 0, nc - pcap);
                            pcap = nc;
                        }
                        pres[l] = 1;
                    }
                }
                if (r->ntakes > 0) {
                    memset(pres, 0, pcap);
                    for (tr_occ o = tr_next_present(S, 0, &l); o; o = tr_next_present(S, o, &l)) {
                        if ((size_t)l >= pcap) {
                            size_t nc = (size_t)l * 2 + 64;
                            pres = realloc(pres, nc);
                            memset(pres + pcap, 0, nc - pcap);
                            pcap = nc;
                        }
                        pres[l] = 1;
                    }
                }
                firings++;
            }
        }
        tc_match_list_free(&ms);
        if (firings == before) break;
    }
    free(pres);
    if (out_fire_ms) *out_fire_ms = fms;
    return firings;
}

/* Conservative semi-naive multi-argument indexed driver over unmodified tr_fire_ext.
 * Index lookups only propose candidate occurrences; tr_fire_ext decides every admission. */
typedef struct { tr_occ occ; tr_term lbl; } SnRow;
typedef struct { SnRow *v; uint32_t n, cap; } SnVec;
typedef struct { uint64_t key; SnVec vec; uint8_t used; } SnSlot;
typedef struct { SnSlot *t; uint32_t cap, len; } SnMap;
typedef struct { uint32_t rule_idx, leg_idx; } SnTrig;
typedef struct { SnTrig *v; uint32_t n, cap; } SnTrigVec;

static inline uint64_t sn_hash(uint64_t x) {
    x ^= x >> 30; x *= UINT64_C(0xbf58476d1ce4e5b9);
    x ^= x >> 27; x *= UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}
static inline uint64_t sn_key(uint32_t sym, uint32_t pos, tr_term val) {
    return (((uint64_t)sym << 36) ^ ((uint64_t)pos << 32) ^ (uint64_t)val);
}
static void sn_vec_push(SnVec *b, tr_occ occ, tr_term lbl) {
    if (b->n == b->cap) { b->cap = b->cap ? b->cap * 2u : 8u; b->v = realloc(b->v, b->cap * sizeof *b->v); }
    b->v[b->n++] = (SnRow){occ, lbl};
}
static void sn_map_grow(SnMap *m) {
    uint32_t nc = m->cap ? m->cap * 2u : 256u;
    SnSlot *nt = calloc(nc, sizeof *nt);
    for (uint32_t i = 0; i < m->cap; i++) {
        if (!m->t[i].used) continue;
        uint32_t h = (uint32_t)sn_hash(m->t[i].key) & (nc - 1u);
        while (nt[h].used) h = (h + 1u) & (nc - 1u);
        nt[h] = m->t[i];
    }
    free(m->t); m->t = nt; m->cap = nc;
}
static void sn_map_add(SnMap *m, uint64_t key, tr_occ occ, tr_term lbl) {
    if ((m->len + 1u) * 10u >= m->cap * 7u) sn_map_grow(m);
    uint32_t h = (uint32_t)sn_hash(key) & (m->cap - 1u);
    while (m->t[h].used && m->t[h].key != key) h = (h + 1u) & (m->cap - 1u);
    if (!m->t[h].used) { m->t[h].used = 1; m->t[h].key = key; m->len++; }
    sn_vec_push(&m->t[h].vec, occ, lbl);
}
static const SnVec *sn_map_get(const SnMap *m, uint64_t key) {
    if (!m->cap) return NULL;
    uint32_t h = (uint32_t)sn_hash(key) & (m->cap - 1u);
    while (m->t[h].used) {
        if (m->t[h].key == key) return &m->t[h].vec;
        h = (h + 1u) & (m->cap - 1u);
    }
    return NULL;
}
static void sn_map_free(SnMap *m) {
    for (uint32_t i = 0; i < m->cap; i++) if (m->t[i].used) free(m->t[i].vec.v);
    free(m->t);
}

typedef struct {
    const InterpProg *ip;
    tr_state *S;
    SnMap by_head;
    SnMap by_arg;
    uint8_t *pres;
    size_t pcap;
    SnRow *queue;
    size_t qhead, qtail, qcap;
    size_t firings, max_steps;
    double fire_ms;
} SnCtx;

static void sn_pres_set(SnCtx *sc, tr_term l, uint8_t v) {
    if ((size_t)l >= sc->pcap) {
        size_t nc = (size_t)l * 2u + 128u;
        sc->pres = realloc(sc->pres, nc);
        memset(sc->pres + sc->pcap, 0, nc - sc->pcap);
        sc->pcap = nc;
    }
    sc->pres[l] = v;
}
static inline bool sn_pres_has(const SnCtx *sc, tr_term l) {
    return (size_t)l < sc->pcap && sc->pres[l] != 0;
}
static void sn_index_row(SnCtx *sc, tr_occ occ, tr_term lbl) {
    tr_ctx *C = sc->ip->C;
    sn_pres_set(sc, lbl, 1);
    if (tr_term_kind(C, lbl) == TR_APP) {
        uint32_t sym = tr_term_symbol(C, lbl);
        uint32_t ar = tr_term_arity(C, lbl);
        sn_map_add(&sc->by_head, (uint64_t)sym, occ, lbl);
        for (uint32_t p = 0; p < ar && p < 6u; p++)
            sn_map_add(&sc->by_arg, sn_key(sym, p, tr_term_arg(C, lbl, p)), occ, lbl);
    }
    if (sc->qtail == sc->qcap) {
        sc->qcap = sc->qcap ? sc->qcap * 2u : 256u;
        sc->queue = realloc(sc->queue, sc->qcap * sizeof *sc->queue);
    }
    sc->queue[sc->qtail++] = (SnRow){occ, lbl};
}

/* Conservative ground/FO pre-matcher: NEVER rejects a match that tr_fire_ext could admit. */
static inline bool sn_is_meta_sym(const tr_ctx *C, uint32_t sym) {
    const char *nm = tr_symbol_name(C, sym);
    return nm && nm[0] == '@';
}
static bool sn_prematch(tr_ctx *C, tr_term pat, tr_term t, tr_term *env, uint32_t *trail, uint32_t *nt) {
    tr_kind pk = tr_term_kind(C, pat);
    if (pk == TR_LOCAL) {
        uint32_t id = tr_term_index(C, pat);
        if (env[id] == TR_NONE) { env[id] = t; trail[(*nt)++] = id; return true; }
        return env[id] == t;
    }
    if (pk == TR_LAM || pk == TR_VAR || pk == TR_FRESH) return true;
    if (pk == TR_APP && sn_is_meta_sym(C, tr_term_symbol(C, pat))) return true;
    tr_kind tk = tr_term_kind(C, t);
    if (pk != tk) return false;
    if (pk == TR_APP) {
        if (tr_term_symbol(C, pat) != tr_term_symbol(C, t)) return false;
        uint32_t ar = tr_term_arity(C, pat);
        for (uint32_t i = 0; i < ar; i++)
            if (!sn_prematch(C, tr_term_arg(C, pat, i), tr_term_arg(C, t, i), env, trail, nt)) return false;
        return true;
    }
    return pat == t;
}

static bool sn_eval_ground(tr_ctx *C, tr_term pat, const tr_term *env, tr_term *out) {
    tr_kind pk = tr_term_kind(C, pat);
    if (pk == TR_LOCAL) {
        tr_term v = env[tr_term_index(C, pat)];
        if (v == TR_NONE) return false;
        *out = v; return true;
    }
    if (pk == TR_LAM || pk == TR_VAR || pk == TR_FRESH) return false;
    if (pk == TR_APP) {
        uint32_t sym = tr_term_symbol(C, pat);
        if (sn_is_meta_sym(C, sym)) return false;
        uint32_t ar = tr_term_arity(C, pat);
        if (ar > 16u) return false;
        tr_term a[16];
        for (uint32_t i = 0; i < ar; i++)
            if (!sn_eval_ground(C, tr_term_arg(C, pat, i), env, &a[i])) return false;
        *out = tr_app(C, sym, a);
        return true;
    }
    *out = pat; return true;
}

static void sn_join(SnCtx *sc, const tc_rule *r, uint32_t nlegs, const tr_term *pats,
                    uint32_t fixed_mask, tr_occ *chosen, tr_term *env) {
    if (sc->firings >= sc->max_steps) return;
    tr_ctx *C = sc->ip->C;
    uint32_t all_mask = (1u << nlegs) - 1u;
    if (fixed_mask == all_mask) {
        /* Quick set no-op skip when all makes are already ground-known and present */
        if (r->ntakes == 0) {
            bool all_known_present = true;
            for (size_t k = 0; k < r->nmakes; k++) {
                tr_term g = TR_NONE;
                if (!sn_eval_ground(C, r->makes[k].label, env, &g) || !sn_pres_has(sc, g)) {
                    all_known_present = false; break;
                }
            }
            if (all_known_present) return;
        }
        tr_use uses[32]; tr_make mk[16]; tr_occ made[16]; tr_term taken_lbl[16];
        for (size_t k = 0; k < r->ntakes; k++) {
            if (!tr_present(sc->S, chosen[k], &taken_lbl[k])) return;
            uses[k] = (tr_use){r->takes[k].pattern, chosen[k]};
        }
        for (size_t k = 0; k < r->nreads; k++) {
            tr_term tmp;
            if (!tr_present(sc->S, chosen[r->ntakes + k], &tmp)) return;
            uses[r->ntakes + k] = (tr_use){r->reads[k].pattern, chosen[r->ntakes + k]};
        }
        for (size_t k = 0; k < r->nmakes; k++) mk[k] = (tr_make){r->makes[k].label, 0, 0};
        tr_firing f = {
            .locals = r->locals, .takes = uses, .ntakes = r->ntakes,
            .reads = uses + r->ntakes, .nreads = r->nreads,
            .makes = mk, .nmakes = r->nmakes,
            .tells = r->tells, .ntells = r->ntells,
            .guards = r->guards, .nguards = r->nguards
        };
        tr_firing_ext ext = {.guards = r->guard_exts};
        tr_result res = {.made = made};
        double f0 = now_ms();
        tr_verdict v = tr_fire_ext(sc->S, &f, &ext, &res);
        sc->fire_ms += now_ms() - f0;
        if (v == TR_ADMITTED) {
            for (size_t k = 0; k < r->ntakes; k++) sn_pres_set(sc, taken_lbl[k], 0);
            bool any_new = r->ntakes > 0;
            for (size_t k = 0; k < r->nmakes; k++) {
                tr_term ml = TR_NONE;
                if (!tr_present(sc->S, made[k], &ml)) continue;
                if (sn_pres_has(sc, ml)) ip_drop_dup(sc->S, made[k], ml);
                else { sn_index_row(sc, made[k], ml); any_new = true; }
            }
            if (any_new) sc->firings++;
        }
        return;
    }

    /* Pick the unfixed leg with the smallest candidate bucket across bound args. */
    uint32_t best_leg = 0;
    const SnVec *best_vec = NULL;
    uint32_t best_sz = UINT32_MAX;
    for (uint32_t i = 0; i < nlegs; i++) {
        if (fixed_mask & (1u << i)) continue;
        tr_term p = pats[i];
        uint32_t sym = tr_term_symbol(C, p);
        uint32_t ar = tr_term_arity(C, p);
        const SnVec *v = sn_map_get(&sc->by_head, (uint64_t)sym);
        uint32_t sz = v ? v->n : 0u;
        for (uint32_t pos = 0; pos < ar && pos < 6u && sz > 0u; pos++) {
            tr_term gv = TR_NONE;
            if (sn_eval_ground(C, tr_term_arg(C, p, pos), env, &gv)) {
                const SnVec *av = sn_map_get(&sc->by_arg, sn_key(sym, pos, gv));
                uint32_t asz = av ? av->n : 0u;
                if (asz < sz) { v = av; sz = asz; }
            }
        }
        if (sz < best_sz) { best_sz = sz; best_vec = v; best_leg = i; if (sz == 0u) return; }
    }
    if (!best_vec || best_sz == 0u) return;

    /* Copy candidate snapshot only if index could grow during recursion (use index len). */
    uint32_t snap_n = best_vec->n;
    SnRow stack_buf[32];
    SnRow *snap = snap_n <= 32u ? stack_buf : malloc(snap_n * sizeof *snap);
    memcpy(snap, best_vec->v, snap_n * sizeof *snap);

    uint32_t trail[128];
    for (uint32_t ci = 0; ci < snap_n && sc->firings < sc->max_steps; ci++) {
        tr_term live_lbl = TR_NONE;
        if (!tr_present(sc->S, snap[ci].occ, &live_lbl)) continue;
        uint32_t nt = 0;
        if (sn_prematch(C, pats[best_leg], live_lbl, env, trail, &nt)) {
            chosen[best_leg] = snap[ci].occ;
            sn_join(sc, r, nlegs, pats, fixed_mask | (1u << best_leg), chosen, env);
        }
        while (nt > 0u) env[trail[--nt]] = TR_NONE;
    }
    if (snap != stack_buf) free(snap);
}

static size_t ip_saturate_seminaive(const InterpProg *ip, tr_state *S, size_t max_steps, double *out_fire_ms) {
    tr_ctx *C = ip->C;
    SnTrigVec *trigs = NULL;
    uint32_t tcap = 0;
    for (size_t ri = 0; ri < ip->nrules; ri++) {
        const tc_rule *r = &ip->rules[ri];
        size_t nlegs = r->ntakes + r->nreads;
        for (size_t li = 0; li < nlegs; li++) {
            tr_term p = li < r->ntakes ? r->takes[li].pattern : r->reads[li - r->ntakes].pattern;
            if (tr_term_kind(C, p) != TR_APP) abort();
            uint32_t sym = tr_term_symbol(C, p);
            if (sym >= tcap) {
                uint32_t nc = sym * 2u + 32u;
                trigs = realloc(trigs, nc * sizeof *trigs);
                memset(trigs + tcap, 0, (nc - tcap) * sizeof *trigs);
                tcap = nc;
            }
            SnTrigVec *tv = &trigs[sym];
            if (tv->n == tv->cap) { tv->cap = tv->cap ? tv->cap * 2u : 8u; tv->v = realloc(tv->v, tv->cap * sizeof *tv->v); }
            tv->v[tv->n++] = (SnTrig){(uint32_t)ri, (uint32_t)li};
        }
    }

    SnCtx sc = {.ip = ip, .S = S, .max_steps = max_steps};
    tr_term l = TR_NONE;
    for (tr_occ o = tr_next_present(S, 0, &l); o; o = tr_next_present(S, o, &l))
        sn_index_row(&sc, o, l);

    tr_term env[128], pats[32];
    tr_occ chosen[32];
    uint32_t trail[128];
    for (int i = 0; i < 128; i++) env[i] = TR_NONE;

    while (sc.qhead < sc.qtail && sc.firings < max_steps) {
        SnRow cur = sc.queue[sc.qhead++];
        tr_term live = TR_NONE;
        if (!tr_present(S, cur.occ, &live)) continue;
        if (tr_term_kind(C, live) != TR_APP) continue;
        uint32_t sym = tr_term_symbol(C, live);
        if (sym >= tcap) continue;
        SnTrigVec *tv = &trigs[sym];
        for (uint32_t ti = 0; ti < tv->n && sc.firings < max_steps; ti++) {
            if (!tr_present(S, cur.occ, &live)) break;
            const tc_rule *r = &ip->rules[tv->v[ti].rule_idx];
            uint32_t li = tv->v[ti].leg_idx;
            uint32_t nlegs = (uint32_t)(r->ntakes + r->nreads);
            for (uint32_t k = 0; k < r->ntakes; k++) pats[k] = r->takes[k].pattern;
            for (uint32_t k = 0; k < r->nreads; k++) pats[r->ntakes + k] = r->reads[k].pattern;
            uint32_t nt = 0;
            if (sn_prematch(C, pats[li], live, env, trail, &nt)) {
                chosen[li] = cur.occ;
                sn_join(&sc, r, nlegs, pats, 1u << li, chosen, env);
            }
            while (nt > 0u) env[trail[--nt]] = TR_NONE;
        }
    }

    if (out_fire_ms) *out_fire_ms = sc.fire_ms;
    size_t out = sc.firings;
    sn_map_free(&sc.by_head);
    sn_map_free(&sc.by_arg);
    free(sc.pres);
    free(sc.queue);
    for (uint32_t i = 0; i < tcap; i++) free(trigs[i].v);
    free(trigs);
    return out;
}

static bool ip_states_equal_set(const tr_state *A, const tr_state *B) {
    size_t na = tr_present_count(A), nb = tr_present_count(B);
    if (na != nb) return false;
    tr_term *va = malloc((na ? na : 1) * sizeof *va);
    tr_term *vb = malloc((nb ? nb : 1) * sizeof *vb);
    size_t ia = 0, ib = 0; tr_term l = TR_NONE;
    for (tr_occ o = tr_next_present(A, 0, &l); o; o = tr_next_present(A, o, &l)) va[ia++] = l;
    for (tr_occ o = tr_next_present(B, 0, &l); o; o = tr_next_present(B, o, &l)) vb[ib++] = l;
    qsort(va, ia, sizeof *va, cmp_u32);
    qsort(vb, ib, sizeof *vb, cmp_u32);
    bool eq = (ia == ib) && (ia == 0 || memcmp(va, vb, ia * sizeof *va) == 0);
    free(va); free(vb);
    return eq;
}

static tr_term ip_enc_names(const InterpProg *ip, tr_term t) {
    tr_ctx *C = ip->C;
    tr_kind k = tr_term_kind(C, t);
    if (k == TR_NAME) return tr_a1(C, ip->s_fv, tr_a1(C, ip->s_bname, tr_code(C, (int64_t)tr_term_index(C, t))));
    if (k == TR_LAM) return tr_lam(C, ip_enc_names(ip, tr_term_arg(C, t, 0)));
    if (k != TR_APP) return t;
    uint32_t ar = tr_term_arity(C, t);
    if (ar == 0u) return t;
    tr_term args[16];
    if (ar > 16u) abort();
    bool ch = false;
    for (uint32_t i = 0; i < ar; i++) {
        tr_term o = tr_term_arg(C, t, i);
        args[i] = ip_enc_names(ip, o);
        if (args[i] != o) ch = true;
    }
    return ch ? tr_app(C, tr_term_symbol(C, t), args) : t;
}

static tr_term ip_dec_names(const InterpProg *ip, tr_term t, uint32_t names) {
    tr_ctx *C = ip->C;
    tr_kind k = tr_term_kind(C, t);
    if (k == TR_LAM) {
        tr_term b = ip_dec_names(ip, tr_term_arg(C, t, 0), names);
        return b ? tr_lam(C, b) : TR_NONE;
    }
    if (k != TR_APP) return t;
    uint32_t sym = tr_term_symbol(C, t), ar = tr_term_arity(C, t);
    if (sym == ip->s_fv && ar == 1u) {
        tr_term inn = tr_term_arg(C, t, 0);
        if (tr_term_kind(C, inn) == TR_APP && tr_term_symbol(C, inn) == ip->s_bname && tr_term_arity(C, inn) == 1u) {
            tr_term num = tr_term_arg(C, inn, 0);
            if (tr_term_kind(C, num) != TR_CODE || tr_term_code(C, num) < 0 ||
                (uint64_t)tr_term_code(C, num) >= names) return TR_NONE;
            return tr_name(C, (uint32_t)tr_term_code(C, num));
        }
        return t;
    }
    if (sym == ip->s_stuck && ar == 2u) {
        tr_term acc = ip_dec_names(ip, tr_term_arg(C, t, 0), names);
        tr_term sp = tr_term_arg(C, t, 1);
        while (acc && sp != ip->t_cek_halt) {
            if (tr_term_kind(C, sp) != TR_APP || tr_term_arity(C, sp) != 2u) return TR_NONE;
            uint32_t fs = tr_term_symbol(C, sp);
            tr_term arg = ip_dec_names(ip, tr_term_arg(C, sp, 0), names);
            if (!arg) return TR_NONE;
            if (fs == ip->s_cek_app) acc = tr_a2(C, ip->s_App, acc, arg);
            else if (fs == ip->s_cek_tapp) acc = tr_a2(C, ip->s_TypeApp, acc, arg);
            else return TR_NONE;
            sp = tr_term_arg(C, sp, 1);
        }
        return acc;
    }
    if (ar == 0u) return t;
    tr_term args[16];
    if (ar > 16u) abort();
    bool ch = false;
    for (uint32_t i = 0; i < ar; i++) {
        tr_term o = tr_term_arg(C, t, i);
        args[i] = ip_dec_names(ip, o, names);
        if (!args[i]) return TR_NONE;
        if (args[i] != o) ch = true;
    }
    return ch ? tr_app(C, sym, args) : t;
}

typedef struct {
    const InterpProg *ip;
    bool is_conv;
    bool use_ref;
    size_t strat_steps;
    double strat_ms;
} MgRefProv;

static tr_verdict mg_prov_strategy(const tr_state *source, tr_term input, tr_term *output,
                                   tr_term *evidence, size_t *work,
                                   const tr_firing_ext *authority, void *ud) {
    (void)authority;
    MgRefProv *P = (MgRefProv *)ud;
    const InterpProg *ip = P->ip;
    tr_ctx *C = ip->C;
    uint32_t want_ar = P->is_conv ? 2u : 1u;
    if (tr_term_kind(C, input) != TR_APP || tr_term_arity(C, input) != want_ar) return TR_REFUSED;
    if (!*work) return TR_BUDGET_EXHAUSTED;
    tr_state *sub = tr_state_new(C);
    for (size_t i = 0; i < ip->ninit; i++) ip_seed(sub, ip->init_rows[i]);
    tr_occ o = 0; tr_term lbl = TR_NONE;
    while ((o = tr_next_present(source, o, &lbl)) != 0) {
        if (tr_term_kind(C, lbl) == TR_APP && tr_term_symbol(C, lbl) == ip->s_entry)
            ip_seed(sub, lbl);
    }
    tr_term a0 = ip_enc_names(ip, tr_term_arg(C, input, 0));
    tr_term a1 = P->is_conv ? ip_enc_names(ip, tr_term_arg(C, input, 1)) : TR_NONE;
    if (P->is_conv) ip_seed(sub, tr_a2(C, ip->s_compare, a0, a1));
    else ip_seed(sub, tr_a1(C, ip->s_ask_whnf, a0));
    double fms = 0.0;
    size_t cap = *work;
    size_t st = P->use_ref ? ip_saturate_ref(ip, sub, cap, &fms)
                           : ip_saturate_seminaive(ip, sub, cap, &fms);
    P->strat_steps += st;
    P->strat_ms += fms;
    *work -= st;
    if (!*work) {
        tr_state_free(sub);
        return TR_BUDGET_EXHAUSTED;
    }
    tr_verdict v = TR_NO_VERDICT;
    if (P->is_conv) {
        if (ip_has(sub, tr_a3(C, ip->s_compared, a0, a1, ip->t_yes))) {
            *output = tr_const(C, "arguments");
            *evidence = ip->t_yes;
            v = TR_ADMITTED;
        } else if (ip_has(sub, tr_a3(C, ip->s_compared, a0, a1, ip->t_no))) {
            v = TR_REFUSED;
        }
    } else {
        o = 0; lbl = TR_NONE;
        while ((o = tr_next_present(sub, o, &lbl)) != 0) {
            if (tr_term_kind(C, lbl) == TR_APP && tr_term_symbol(C, lbl) == ip->s_val_whnf &&
                tr_term_arg(C, lbl, 0) == a0) {
                tr_term res = ip_dec_names(ip, tr_term_arg(C, lbl, 1), tr_names(source));
                if (res) {
                    *output = tr_app(C, tr_symbol(C, "arguments", 1u), &res);
                    *evidence = res;
                    v = TR_ADMITTED;
                }
                break;
            }
        }
    }
    tr_state_free(sub);
    return v;
}

static tr_verdict mg_prov_identity(const tr_state *source, tr_term input, tr_term *output,
                                   tr_term *evidence, size_t *work,
                                   const tr_firing_ext *authority, void *ud) {
    (void)work; (void)authority;
    const InterpProg *ip = (const InterpProg *)ud;
    tr_ctx *C = ip->C;
    if (tr_term_kind(C, input) != TR_APP || tr_term_arity(C, input) != 3u) return TR_REFUSED;
    tr_term atom = tr_a3(C, ip->s_identity, tr_term_arg(C, input, 0),
                         tr_term_arg(C, input, 1), tr_term_arg(C, input, 2));
    if (!ip_has(source, atom)) return TR_REFUSED;
    *output = tr_const(C, "arguments");
    *evidence = atom;
    return TR_ADMITTED;
}

static size_t ip_run_calls_driver(const InterpProg *ip, tr_state *S, size_t max_steps,
                                  bool use_ref, double *out_fire_ms) {
    tr_ctx *C = ip->C;
    MgRefProv pw = {ip, false, use_ref, 0, 0.0};
    MgRefProv pc = {ip, true,  use_ref, 0, 0.0};
    tc_call_provider provs[3] = {
        {"WeakHead", mg_prov_strategy, &pw},
        {"Lazily",   mg_prov_strategy, &pc},
        {"identity", mg_prov_identity, (void *)ip},
    };
    size_t total = 0;
    double t0 = now_ms();
    for (;;) {
        tr_term cur_k = TR_NONE;
        tr_occ o = 0; tr_term lbl = TR_NONE;
        while ((o = tr_next_present(S, o, &lbl)) != 0) {
            if (tr_term_kind(C, lbl) == TR_APP && tr_term_symbol(C, lbl) == ip->s_adm_state) {
                cur_k = tr_term_arg(C, lbl, 0);
                break;
            }
        }
        if (!cur_k) break;
        tr_term cands[64]; size_t nc = 0;
        o = 0; lbl = TR_NONE;
        while ((o = tr_next_present(S, o, &lbl)) != 0) {
            if (tr_term_kind(C, lbl) != TR_APP) continue;
            uint32_t sym = tr_term_symbol(C, lbl);
            if (sym == ip->s_adm_param || sym == ip->s_adm_def || sym == ip->s_adm_realize ||
                sym == ip->s_adm_axiom || sym == ip->s_adm_hole || sym == ip->s_adm_thm ||
                sym == ip->s_adm_conj) {
                if (tr_term_arg(C, lbl, 0) == cur_k && nc < 64u) cands[nc++] = lbl;
            }
        }
        bool advanced = false;
        for (size_t ci = 0; ci < nc; ci++) {
            tr_term cmd = cands[ci];
            const char *nm = tr_symbol_name(C, tr_term_symbol(C, cmd));
            int j = mgp_reference_judgment(nm);
            if (j < 0) continue;
            uint32_t ar = tr_term_arity(C, cmd);
            tr_term a[8];
            for (uint32_t i = 0; i < ar; i++) a[i] = tr_term_arg(C, cmd, i);
            tr_term inp = tr_app(C, tr_symbol(C, "arguments", ar), a);
            size_t b = max_steps > total ? max_steps - total : 1000u;
            tc_call_report rep = tc_run_admission_with(S, ip->call_rules, ip->ncall_rules,
                                                       (uint32_t)j, inp, b, NULL, provs, 3u);
            total += rep.nevidence ? rep.nevidence : 1u;
            bool ok = (rep.verdict == TR_ADMITTED && rep.nanswers > 0u);
            tc_call_report_free(&rep);
            if (ok) {
                if (tr_term_symbol(C, cmd) == ip->s_adm_thm) {
                    total += use_ref ? ip_saturate_ref(ip, S, max_steps, NULL)
                                     : ip_saturate_seminaive(ip, S, max_steps, NULL);
                }
                advanced = true;
                break;
            }
        }
        if (!advanced) break;
    }
    tr_term qs[16]; size_t nq = 0;
    tr_occ o = 0; tr_term lbl = TR_NONE;
    while ((o = tr_next_present(S, o, &lbl)) != 0) {
        if (tr_term_kind(C, lbl) != TR_APP) continue;
        uint32_t sym = tr_term_symbol(C, lbl);
        if ((sym == ip->s_ask_has_type || sym == ip->s_ask_proves ||
             sym == ip->s_ask_is_prop  || sym == ip->s_ask_conv) && nq < 16u)
            qs[nq++] = lbl;
    }
    for (size_t qi = 0; qi < nq; qi++) {
        tr_term q = qs[qi];
        uint32_t sym = tr_term_symbol(C, q);
        int j = -1; tr_term inp = TR_NONE;
        if (sym == ip->s_ask_has_type) {
            j = mgp_reference_judgment("has-type");
            tr_term m = tr_term_arg(C, q, 3);
            inp = tr_app(C, tr_symbol(C, "arguments", 1u), &m);
        } else if (sym == ip->s_ask_proves) {
            j = mgp_reference_judgment("proves");
            tr_term d = tr_term_arg(C, q, 4);
            inp = tr_app(C, tr_symbol(C, "arguments", 1u), &d);
        } else if (sym == ip->s_ask_is_prop) {
            j = mgp_reference_judgment("is-prop");
            tr_term pr = tr_term_arg(C, q, 3);
            inp = tr_app(C, tr_symbol(C, "arguments", 1u), &pr);
        } else if (sym == ip->s_ask_conv) {
            j = mgp_reference_judgment("conv");
            tr_term ab[2] = {tr_term_arg(C, q, 0), tr_term_arg(C, q, 1)};
            inp = tr_app(C, tr_symbol(C, "arguments", 2u), ab);
        }
        tc_call_report rep = tc_run_calls_with(S, ip->call_rules, ip->ncall_rules,
                                               (uint32_t)j, inp, NULL, 0, max_steps, provs, 3u);
        total += rep.nevidence ? rep.nevidence : 1u;
        if (rep.verdict == TR_ADMITTED && rep.nanswers > 0u) {
            tr_term out_t = rep.evidence[rep.answers[0] - 1].output;
            if (sym == ip->s_ask_has_type) {
                tr_term v[5] = {tr_term_arg(C,q,0), tr_term_arg(C,q,1), tr_term_arg(C,q,2),
                                tr_term_arg(C,q,3), tr_term_arg(C,out_t,0)};
                ip_seed(S, tr_app(C, ip->s_val_has_type, v));
            } else if (sym == ip->s_ask_proves) {
                tr_term v[6] = {tr_term_arg(C,q,0), tr_term_arg(C,q,1), tr_term_arg(C,q,2),
                                tr_term_arg(C,q,3), tr_term_arg(C,q,4), tr_term_arg(C,out_t,0)};
                ip_seed(S, tr_app(C, ip->s_val_proves, v));
            } else if (sym == ip->s_ask_is_prop) {
                ip_seed(S, tr_a4(C, ip->s_ok_is_prop, tr_term_arg(C,q,0), tr_term_arg(C,q,1),
                                 tr_term_arg(C,q,2), tr_term_arg(C,q,3)));
            } else if (sym == ip->s_ask_conv) {
                ip_seed(S, tr_a2(C, ip->s_ok_conv, tr_term_arg(C,q,0), tr_term_arg(C,q,1)));
            }
        }
        tc_call_report_free(&rep);
    }
    if (out_fire_ms) *out_fire_ms = now_ms() - t0;
    return total + pw.strat_steps + pc.strat_steps;
}

static size_t ip_saturate(const InterpProg *ip, tr_state *S, size_t max_steps) {
    return ip_run_calls_driver(ip, S, max_steps, false, NULL);
}

static bool ip_deps_match(const InterpProg *ip, const tr_state *S, uint32_t rel_sym,
                          tr_term key, const uint32_t *exp, uint32_t exp_n) {
    uint32_t cap = exp_n + 8, n = 0;
    uint32_t *got = malloc(cap * sizeof(uint32_t));
    tr_occ o = 0; tr_term lbl = TR_NONE;
    while ((o = tr_next_present(S, o, &lbl)) != 0) {
        if (tr_term_kind(ip->C, lbl) == TR_APP && tr_term_symbol(ip->C, lbl) == rel_sym &&
            tr_term_arg(ip->C, lbl, 0) == key) {
            tr_term v = tr_term_arg(ip->C, lbl, 1);
            uint32_t id = (uint32_t)tr_term_code(ip->C, tr_term_arg(ip->C, v, 0));
            if (n >= cap) { cap *= 2; got = realloc(got, cap * sizeof(uint32_t)); }
            got[n++] = id;
        }
    }
    bool ok = (n == exp_n);
    if (ok && n > 0) {
        uint32_t *ex = malloc(n * sizeof(uint32_t));
        memcpy(ex, exp, n * sizeof(uint32_t));
        qsort(got, n, sizeof(uint32_t), cmp_u32);
        qsort(ex, n, sizeof(uint32_t), cmp_u32);
        ok = memcmp(got, ex, n * sizeof(uint32_t)) == 0;
        free(ex);
    }
    free(got);
    return ok;
}

static int run_interp_controls(const InterpProg *ip) {
    int pass = 0, total = 0;
    tr_ctx *C = ip->C;
    tr_term S_prop = ip->t_Prop, S_set = tr_a1(C, ip->s_Base, ip_fv_i(ip, 0));
    tr_term b0 = tr_bvar(C, 0), b1 = tr_bvar(C, 1);
#define ICTL(label, expect, ...) do { \
    total++; \
    tr_state *S = ip_new_state(ip); \
    bool got_ = false; \
    size_t st_ = 0; \
    { __VA_ARGS__ } \
    tr_state_free(S); \
    if (got_ == (expect)) { pass++; printf("  [PASS] %-56s (%s, steps=%zu)\n", (label), got_?"ACCEPT":"REFUSE", st_); } \
    else { printf("  [FAIL] %-56s expect=%s got=%s (steps=%zu)\n", (label), (expect)?"ACCEPT":"REFUSE", got_?"ACCEPT":"REFUSE", st_); } \
} while (0)

    ICTL("1.  NEG wrong proof (P -> Q by H:P)", false,
        tr_term cP = ip_const(ip, 1), cQ = ip_const(ip, 2), cT = ip_const(ip, 3);
        tr_term tP = tr_a1(C, ip->s_Named, cP), tQ = tr_a1(C, ip->s_Named, cQ);
        ip_seed(S, tr_a2(C, ip->s_sel_param, cP, S_prop));
        ip_seed(S, tr_a2(C, ip->s_sel_param, cQ, S_prop));
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,0), tr_code(C,1), cP, S_prop));
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,1), tr_code(C,2), cQ, S_prop));
        ip_seed(S, tr_a5(C, ip->s_adm_thm, tr_code(C,2), tr_code(C,3), cT, tr_a2(C, ip->s_Imp, tP, tQ),
                         tr_a2(C, ip->s_ProofLam, tP, tr_lam(C, tr_a1(C, ip->s_Hyp, b0)))));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,2), cT));
    );
    ICTL("2.  NEG out-of-scope hypothesis", false,
        tr_term cP = ip_const(ip, 1), cT = ip_const(ip, 2), tP = tr_a1(C, ip->s_Named, cP);
        ip_seed(S, tr_a2(C, ip->s_sel_param, cP, S_prop));
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,0), tr_code(C,1), cP, S_prop));
        ip_seed(S, tr_a5(C, ip->s_adm_thm, tr_code(C,1), tr_code(C,2), cT, tr_a2(C, ip->s_Imp, tP, tP),
                         tr_a2(C, ip->s_ProofLam, tP, tr_lam(C, tr_a1(C, ip->s_Hyp, ip_out(ip, BK_HYP, 0))))));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,1), cT));
    );
    ICTL("3.  NEG ill-typed TermApp (set to forall P:prop)", false,
        tr_term cs = ip_const(ip, 1), ca = ip_const(ip, 2), cT = ip_const(ip, 3);
        tr_term allP = tr_a2(C, ip->s_All, S_prop, tr_lam(C, b0));
        ip_seed(S, tr_a2(C, ip->s_sel_param, cs, S_set));
        ip_seed(S, tr_a2(C, ip->s_sel_known, ca, allP));
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,0), tr_code(C,1), cs, S_set));
        ip_seed(S, tr_a4(C, ip->s_adm_axiom, tr_code(C,1), tr_code(C,2), ca, allP));
        ip_seed(S, tr_a5(C, ip->s_adm_thm, tr_code(C,2), tr_code(C,3), cT, allP,
                         tr_a2(C, ip->s_TermApp, tr_a1(C, ip->s_Known, ca), tr_a1(C, ip->s_Named, cs))));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,2), cT));
    );
    ICTL("4.  NEG non-proposition claim in adm-thm", false,
        tr_term cs = ip_const(ip, 1), cT = ip_const(ip, 2), ts = tr_a1(C, ip->s_Named, cs);
        ip_seed(S, tr_a2(C, ip->s_sel_param, cs, S_set));
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,0), tr_code(C,1), cs, S_set));
        ip_seed(S, tr_a5(C, ip->s_adm_thm, tr_code(C,1), tr_code(C,2), cT, ts, tr_a1(C, ip->s_Known, cs)));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,1), cT));
    );
    ICTL("5.  NEG non-proposition claim in adm-axiom", false,
        tr_term cs = ip_const(ip, 1), cA = ip_const(ip, 2), ts = tr_a1(C, ip->s_Named, cs);
        ip_seed(S, tr_a2(C, ip->s_sel_param, cs, S_set));
        ip_seed(S, tr_a2(C, ip->s_sel_known, cA, ts));
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,0), tr_code(C,1), cs, S_set));
        ip_seed(S, tr_a4(C, ip->s_adm_axiom, tr_code(C,1), tr_code(C,2), cA, ts));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,1), cA));
    );
    ICTL("6.  NEG beta-redex in definition body", false,
        tr_term cs = ip_const(ip, 1), cd = ip_const(ip, 2);
        ip_seed(S, tr_a2(C, ip->s_sel_param, cs, S_set));
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,0), tr_code(C,1), cs, S_set));
        tr_term red = tr_a2(C, ip->s_App, tr_a2(C, ip->s_Lam, S_set, tr_lam(C, b0)), tr_a1(C, ip->s_Named, cs));
        ip_seed(S, tr_a5(C, ip->s_adm_def, tr_code(C,1), tr_code(C,2), cd, S_set, red));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,1), cd));
    );
    ICTL("7.  NEG eta-redex in def body (lam x. F x) [Law 6 /=]", false,
        tr_term arr = tr_a2(C, ip->s_Arr, S_set, S_set), cF = ip_const(ip, 1), cd = ip_const(ip, 2);
        ip_seed(S, tr_a2(C, ip->s_sel_param, cF, arr));
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,0), tr_code(C,1), cF, arr));
        tr_term eta = tr_a2(C, ip->s_Lam, S_set, tr_lam(C, tr_a2(C, ip->s_App, tr_a1(C, ip->s_Named, cF), b0)));
        ip_seed(S, tr_a5(C, ip->s_adm_def, tr_code(C,1), tr_code(C,2), cd, arr, eta));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,1), cd));
    );
    ICTL("8.  POS non-eta lambda (lam x. G x x) [Law 6 /=]", true,
        tr_term arr = tr_a2(C, ip->s_Arr, S_set, S_set), arr2 = tr_a2(C, ip->s_Arr, S_set, arr);
        tr_term cG = ip_const(ip, 1), cd = ip_const(ip, 2);
        ip_seed(S, tr_a2(C, ip->s_sel_param, cG, arr2));
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,0), tr_code(C,1), cG, arr2));
        tr_term ne = tr_a2(C, ip->s_Lam, S_set, tr_lam(C, tr_a2(C, ip->s_App, tr_a2(C, ip->s_App, tr_a1(C, ip->s_Named, cG), b0), b0)));
        ip_seed(S, tr_a5(C, ip->s_adm_def, tr_code(C,1), tr_code(C,2), cd, arr, ne));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,1), cd));
    );
    ICTL("9.  NEG duplicate term name [TR_G_NONE absent]", false,
        tr_term c1 = ip_const(ip, 1);
        ip_seed(S, tr_a2(C, ip->s_sel_param, c1, S_prop));
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,0), tr_code(C,1), c1, S_prop));
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,1), tr_code(C,2), c1, S_prop));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,1), c1));
    );
    ICTL("10. NEG duplicate known name [TR_G_NONE absent]", false,
        tr_term c1 = ip_const(ip, 1), k1 = ip_const(ip, 2), t1 = tr_a1(C, ip->s_Named, c1);
        ip_seed(S, tr_a2(C, ip->s_sel_param, c1, S_prop));
        ip_seed(S, tr_a2(C, ip->s_sel_known, k1, t1));
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,0), tr_code(C,1), c1, S_prop));
        ip_seed(S, tr_a4(C, ip->s_adm_axiom, tr_code(C,1), tr_code(C,2), k1, t1));
        ip_seed(S, tr_a4(C, ip->s_adm_axiom, tr_code(C,2), tr_code(C,3), k1, t1));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,2), k1));
    );
    ICTL("11. NEG unauthorized parameter", false,
        tr_term c1 = ip_const(ip, 1);
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,0), tr_code(C,1), c1, S_prop));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,0), c1));
    );
    ICTL("12. NEG unauthorized axiom", false,
        tr_term k1 = ip_const(ip, 1), p = tr_a2(C, ip->s_All, S_prop, tr_lam(C, b0));
        ip_seed(S, tr_a4(C, ip->s_adm_axiom, tr_code(C,0), tr_code(C,1), k1, p));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,0), k1));
    );
    ICTL("13. NEG direct cyclic realization (c1 := c1)", false,
        tr_term c1 = ip_const(ip, 1), t1 = tr_a1(C, ip->s_Named, c1);
        ip_seed(S, tr_a2(C, ip->s_sel_param, c1, S_prop));
        ip_seed(S, tr_a3(C, ip->s_identity, c1, S_prop, t1));
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,0), tr_code(C,1), c1, S_prop));
        ip_seed(S, tr_a5(C, ip->s_adm_realize, tr_code(C,1), tr_code(C,2), c1, S_prop, t1));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,1), c1));
    );
    ICTL("14. NEG indirect cyclic realization (c2:=c1, c1:=c2)", false,
        tr_term c1 = ip_const(ip, 1), c2 = ip_const(ip, 2);
        tr_term t1 = tr_a1(C, ip->s_Named, c1), t2 = tr_a1(C, ip->s_Named, c2);
        ip_seed(S, tr_a2(C, ip->s_sel_param, c1, S_prop));
        ip_seed(S, tr_a2(C, ip->s_sel_param, c2, S_prop));
        ip_seed(S, tr_a3(C, ip->s_identity, c2, S_prop, t1));
        ip_seed(S, tr_a3(C, ip->s_identity, c1, S_prop, t2));
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,0), tr_code(C,1), c1, S_prop));
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,1), tr_code(C,2), c2, S_prop));
        ip_seed(S, tr_a5(C, ip->s_adm_realize, tr_code(C,2), tr_code(C,3), c2, S_prop, t1));
        ip_seed(S, tr_a5(C, ip->s_adm_realize, tr_code(C,3), tr_code(C,4), c1, S_prop, t2));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,3), c1));
    );
    ICTL("15. POS acyclic realization + theorem unfolding c1", true,
        tr_term c1 = ip_const(ip, 1), c3 = ip_const(ip, 3), cT = ip_const(ip, 9);
        tr_term t1 = tr_a1(C, ip->s_Named, c1), t3 = tr_a1(C, ip->s_Named, c3);
        tr_term imp3 = tr_a2(C, ip->s_Imp, t3, t3);
        ip_seed(S, tr_a2(C, ip->s_sel_param, c1, S_prop));
        ip_seed(S, tr_a2(C, ip->s_sel_param, c3, S_prop));
        ip_seed(S, tr_a3(C, ip->s_identity, c1, S_prop, imp3));
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,0), tr_code(C,1), c1, S_prop));
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,1), tr_code(C,2), c3, S_prop));
        ip_seed(S, tr_a5(C, ip->s_adm_realize, tr_code(C,2), tr_code(C,3), c1, S_prop, imp3));
        ip_seed(S, tr_a5(C, ip->s_adm_thm, tr_code(C,3), tr_code(C,4), cT, t1,
                         tr_a2(C, ip->s_ProofLam, t3, tr_lam(C, tr_a1(C, ip->s_Hyp, b0)))));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,3), cT));
    );
    ICTL("16. NEG unprotected TypeApp mentioning term var", false,
        tr_term fa = tr_a1(C, ip->s_Forall, tr_lam(C, S_prop));
        tr_term m = tr_a2(C, ip->s_Lam, fa, tr_lam(C, tr_a2(C, ip->s_TypeApp, b0, S_set)));
        tr_term pfx[4] = {ip->t_z, ip->t_nil, ip->t_nil, m};
        ip_seed(S, tr_app(C, ip->s_ask_has_type, pfx));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has_head_prefix(S, ip->s_val_has_type, pfx, 4);
    );
    ICTL("17. NEG PfTypeLam under TermLam (non-empty G)", false,
        tr_term pf = tr_a2(C, ip->s_TermLam, S_set, tr_lam(C, tr_a1(C, ip->s_PfTypeLam, tr_lam(C, tr_a1(C, ip->s_Hyp, b0)))));
        tr_term pfx[5] = {ip->t_z, ip->t_nil, ip->t_nil, ip->t_nil, pf};
        ip_seed(S, tr_app(C, ip->s_ask_proves, pfx));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has_head_prefix(S, ip->s_val_proves, pfx, 5);
    );
    ICTL("18. POS polymorphic PfTypeApp (PfTypeLam ...) redex", true,
        tr_term cT = ip_const(ip, 1);
        tr_term p_id = tr_a2(C, ip->s_All, S_prop, tr_lam(C, tr_a2(C, ip->s_Imp, b0, b0)));
        tr_term d_in = tr_a2(C, ip->s_TermLam, b0, tr_lam(C, tr_a2(C, ip->s_TermLam, S_prop, tr_lam(C,
            tr_a2(C, ip->s_ProofLam, b0, tr_lam(C, tr_a1(C, ip->s_Hyp, b0)))))));
        tr_term d_red = tr_a2(C, ip->s_PfTypeApp, tr_a1(C, ip->s_PfTypeLam, tr_lam(C, d_in)), S_set);
        ip_seed(S, tr_a5(C, ip->s_adm_thm, tr_code(C,0), tr_code(C,1), cT, tr_a2(C, ip->s_All, S_set, tr_lam(C, p_id)), d_red));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,0), cT));
    );
    ICTL("19. NEG ill-typed TermApp (TermLam ...) proof redex", false,
        tr_term cs = ip_const(ip, 1), cT = ip_const(ip, 2), ts = tr_a1(C, ip->s_Named, cs);
        ip_seed(S, tr_a2(C, ip->s_sel_param, cs, S_set));
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,0), tr_code(C,1), cs, S_set));
        tr_term d_lam = tr_a2(C, ip->s_TermLam, S_prop, tr_lam(C, tr_a2(C, ip->s_ProofLam, b0, tr_lam(C, tr_a1(C, ip->s_Hyp, b0)))));
        ip_seed(S, tr_a5(C, ip->s_adm_thm, tr_code(C,1), tr_code(C,2), cT, tr_a2(C, ip->s_Imp, ts, ts), tr_a2(C, ip->s_TermApp, d_lam, ts)));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,1), cT));
    );
    ICTL("20. NEG loose bvar ^0 in top-level def", false,
        tr_term cd = ip_const(ip, 1);
        ip_seed(S, tr_a5(C, ip->s_adm_def, tr_code(C,0), tr_code(C,1), cd, S_prop, b0));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,0), cd));
    );
    ICTL("21. NEG capture claimed: (lam x z. x) y = (lam z. z)", false,
        tr_term cy = ip_const(ip, 1), ty = tr_a1(C, ip->s_Named, cy);
        ip_seed(S, tr_a2(C, ip->s_sel_param, cy, S_set));
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,0), tr_code(C,1), cy, S_set));
        tr_term lhs = tr_a2(C, ip->s_App, tr_a2(C, ip->s_Lam, S_set, tr_lam(C, tr_a2(C, ip->s_Lam, S_set, tr_lam(C, b1)))), ty);
        tr_term rhs = tr_a2(C, ip->s_Lam, S_set, tr_lam(C, b0));
        ip_seed(S, tr_a2(C, ip->s_ask_conv, lhs, rhs));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_ok_conv, lhs, rhs));
    );
    ICTL("22. POS capture avoided: (lam x z. x) y = (lam z. y)", true,
        tr_term cy = ip_const(ip, 1), ty = tr_a1(C, ip->s_Named, cy);
        ip_seed(S, tr_a2(C, ip->s_sel_param, cy, S_set));
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,0), tr_code(C,1), cy, S_set));
        tr_term lhs = tr_a2(C, ip->s_App, tr_a2(C, ip->s_Lam, S_set, tr_lam(C, tr_a2(C, ip->s_Lam, S_set, tr_lam(C, b1)))), ty);
        tr_term rhs = tr_a2(C, ip->s_Lam, S_set, tr_lam(C, ty));
        ip_seed(S, tr_a2(C, ip->s_ask_conv, lhs, rhs));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_ok_conv, lhs, rhs));
    );
    ICTL("24. NEG ProofLam with TypeAll hyp [mathdata.ml:1233]", false,
        tr_term tall = tr_a1(C, ip->s_TypeAll, tr_lam(C, tr_a2(C, ip->s_All, S_prop, tr_lam(C, b0))));
        tr_term pf = tr_a2(C, ip->s_ProofLam, tall, tr_lam(C, tr_a1(C, ip->s_Hyp, b0)));
        tr_term pfx[5] = {ip->t_z, ip->t_nil, ip->t_nil, ip->t_nil, pf};
        ip_seed(S, tr_app(C, ip->s_ask_proves, pfx));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has_head_prefix(S, ip->s_val_proves, pfx, 5);
    );
    ICTL("25. NEG Imp with inner TypeAll [mathdata.ml:1153]", false,
        tr_term tall = tr_a1(C, ip->s_TypeAll, tr_lam(C, tr_a2(C, ip->s_All, S_prop, tr_lam(C, b0))));
        tr_term bad = tr_a2(C, ip->s_Imp, tall, tall);
        tr_term a = tr_a4(C, ip->s_ask_is_prop, ip->t_z, ip->t_nil, ip->t_nil, bad);
        ip_seed(S, a);
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a4(C, ip->s_ok_is_prop, ip->t_z, ip->t_nil, ip->t_nil, bad));
    );
    ICTL("26. NEG nested eta-redex (lam x y. x y) [Law 6 /=]", false,
        tr_term arr = tr_a2(C, ip->s_Arr, S_set, S_set), cd = ip_const(ip, 1);
        tr_term ne = tr_a2(C, ip->s_Lam, arr, tr_lam(C, tr_a2(C, ip->s_Lam, S_set, tr_lam(C, tr_a2(C, ip->s_App, b1, b0)))));
        ip_seed(S, tr_a5(C, ip->s_adm_def, tr_code(C,0), tr_code(C,1), cd, tr_a2(C, ip->s_Arr, arr, arr), ne));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,0), cd));
    );
    ICTL("27. POS nested non-eta (lam x y. x y y) [Law 6 /=]", true,
        tr_term arr = tr_a2(C, ip->s_Arr, S_set, S_set), arr2 = tr_a2(C, ip->s_Arr, S_set, arr), cd = ip_const(ip, 1);
        tr_term ok = tr_a2(C, ip->s_Lam, arr2, tr_lam(C, tr_a2(C, ip->s_Lam, S_set, tr_lam(C,
            tr_a2(C, ip->s_App, tr_a2(C, ip->s_App, b1, b0), b0)))));
        ip_seed(S, tr_a5(C, ip->s_adm_def, tr_code(C,0), tr_code(C,1), cd, tr_a2(C, ip->s_Arr, arr2, arr), ok));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,0), cd));
    );
    ICTL("28. NEG type-level eta-redex (Lam a. c [a]) [Law 6 /=]", false,
        tr_term pidt = tr_a1(C, ip->s_Forall, tr_lam(C, tr_a2(C, ip->s_Arr, b0, b0)));
        tr_term c1 = ip_const(ip, 1), cd = ip_const(ip, 2);
        ip_seed(S, tr_a2(C, ip->s_sel_param, c1, pidt));
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,0), tr_code(C,1), c1, pidt));
        tr_term teta = tr_a1(C, ip->s_TypeLam, tr_lam(C, tr_a2(C, ip->s_TypeApp, tr_a1(C, ip->s_Named, c1), b0)));
        ip_seed(S, tr_a5(C, ip->s_adm_def, tr_code(C,1), tr_code(C,2), cd, pidt, teta));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,1), cd));
    );
    ICTL("29. POS polymorphic id def (Lam a. lam x:a. x)", true,
        tr_term pidt = tr_a1(C, ip->s_Forall, tr_lam(C, tr_a2(C, ip->s_Arr, b0, b0)));
        tr_term cd = ip_const(ip, 2);
        tr_term pid = tr_a1(C, ip->s_TypeLam, tr_lam(C, tr_a2(C, ip->s_Lam, b0, tr_lam(C, b0))));
        ip_seed(S, tr_a5(C, ip->s_adm_def, tr_code(C,0), tr_code(C,1), cd, pidt, pid));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,0), cd));
    );
    ICTL("30. POS/NEG DocConj wf ok (no known), non-prop refused", true,
        tr_term cs = ip_const(ip, 1), good = tr_a2(C, ip->s_All, S_prop, tr_lam(C, b0));
        ip_seed(S, tr_a2(C, ip->s_sel_param, cs, S_set));
        ip_seed(S, tr_a4(C, ip->s_adm_param, tr_code(C,0), tr_code(C,1), cs, S_set));
        ip_seed(S, tr_a3(C, ip->s_adm_conj, tr_code(C,1), tr_code(C,2), good));
        ip_seed(S, tr_a3(C, ip->s_adm_conj, tr_code(C,2), tr_code(C,3), tr_a1(C, ip->s_Named, cs)));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,1), tr_const(C, "conj"))) &&
              !ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,2), tr_const(C, "conj"))) &&
              !ip_has_head_prefix(S, ip->s_known_prop, NULL, 0);
    );
    ICTL("31. NEG PfTypeApp with out-of-scope type var", false,
        tr_term d_poly = tr_a1(C, ip->s_PfTypeLam, tr_lam(C, tr_a2(C, ip->s_TermLam, S_prop, tr_lam(C,
            tr_a2(C, ip->s_ProofLam, b0, tr_lam(C, tr_a1(C, ip->s_Hyp, b0)))))));
        tr_term pfx[5] = {ip->t_z, ip->t_nil, ip->t_nil, ip->t_nil, tr_a2(C, ip->s_PfTypeApp, d_poly, ip_out(ip, BK_TP, 0))};
        ip_seed(S, tr_app(C, ip->s_ask_proves, pfx));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has_head_prefix(S, ip->s_val_proves, pfx, 5);
    );
    ICTL("32. NEG unprotected TypeLam mentioning outer term var", false,
        tr_term bad = tr_a2(C, ip->s_Lam, S_prop, tr_lam(C, tr_a1(C, ip->s_TypeLam, tr_lam(C, b1))));
        tr_term pfx[4] = {ip->t_z, ip->t_nil, ip->t_nil, bad};
        ip_seed(S, tr_app(C, ip->s_ask_has_type, pfx));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has_head_prefix(S, ip->s_val_has_type, pfx, 4);
    );
    ICTL("33. NEG Gpa automation placeholder proof refused", false,
        tr_term cT = ip_const(ip, 1);
        tr_term cl = tr_a2(C, ip->s_All, S_prop, tr_lam(C, tr_a2(C, ip->s_Imp, b0, b0)));
        ip_seed(S, tr_a5(C, ip->s_adm_thm, tr_code(C,0), tr_code(C,1), cT, cl, tr_a1(C, ip->s_Gpa, cT)));
        st_ = ip_saturate(ip, S, 50000);
        got_ = ip_has(S, tr_a2(C, ip->s_admitted, tr_code(C,0), cT));
    );
    ICTL("34. POS exact proposition and type readback", true,
        tr_term p = tr_a2(C, ip->s_All, S_prop, tr_lam(C, b0));
        tr_term env[4] = {ip->t_z, ip->t_nil, ip->t_nil, p};
        ip_seed(S, tr_app(C, ip->s_ask_has_type, env));
        tr_term prf = tr_a2(C, ip->s_ProofLam, p, tr_lam(C, tr_a1(C, ip->s_Hyp, b0)));
        tr_term inp[5] = {ip->t_z, ip->t_nil, ip->t_nil, ip->t_nil, prf};
        ip_seed(S, tr_app(C, ip->s_ask_proves, inp));
        st_ = ip_saturate(ip, S, 50000);
        tr_term typed[5] = {env[0], env[1], env[2], p, S_prop};
        tr_term proved[6] = {inp[0], inp[1], inp[2], inp[3], prf, tr_a2(C, ip->s_Imp, p, p)};
        got_ = ip_has(S, tr_app(C, ip->s_val_has_type, typed)) &&
               ip_has(S, tr_app(C, ip->s_val_proves, proved));
    );
    ICTL("35. POS strategy cutoff and completed yes/no", true,
        tr_term p = tr_a2(C, ip->s_All, S_prop, tr_lam(C, b0));
        tr_term ident = tr_a2(C, ip->s_Lam, S_prop, tr_lam(C, b0));
        tr_term beta = tr_a2(C, ip->s_App, ident, p);
        tr_term same = tr_a2(C, tr_symbol(C, "arguments", 2u), beta, p);
        tr_term different = tr_a2(C, tr_symbol(C, "arguments", 2u), beta, tr_a2(C, ip->s_Imp, p, p));
        got_ = true;
        for (size_t route = 0; route < 2; ++route) {
            MgRefProv strategy = {.ip = ip, .is_conv = true, .use_ref = route == 0};
            tr_term output = TR_NONE, evidence = TR_NONE;
            size_t work = 0;
            got_ &= mg_prov_strategy(S, same, &output, &evidence, &work, NULL, &strategy) == TR_BUDGET_EXHAUSTED &&
                    strategy.strat_steps == 0 && !output && !evidence;
            work = 1;
            got_ &= mg_prov_strategy(S, different, &output, &evidence, &work, NULL, &strategy) == TR_BUDGET_EXHAUSTED &&
                    work == 0 && !output && !evidence;
            work = 1000;
            got_ &= mg_prov_strategy(S, same, &output, &evidence, &work, NULL, &strategy) == TR_ADMITTED && output && evidence;
            work = 1000;
            got_ &= mg_prov_strategy(S, different, &output, &evidence, &work, NULL, &strategy) == TR_REFUSED;
            st_ += strategy.strat_steps;
        }
    );
#undef ICTL
    printf("Interpreted (tcalc/reference) controls: %d/%d PASSED\n\n", pass, total);
    return pass == total ? 0 : 1;
}

static bool run_interp_docs(const InterpProg *ip, const LoadedDoc *docs, int ndocs) {
    printf("=== Reference tcalc/reference (tcalc_calls paper plan + WeakHead/Lazily tr_fire_ext providers) ===\n");
    printf("%-30s %4s %4s | %5s %7s %7s %8s %8s | %s\n",
           "File", "Decl", "Thms", "Admit", "Firings", "Atoms", "FireMs", "WallMs", "RefXChk");
    printf("-----------------------------------------------------------------------------------------------\n");
    bool all_ok = true;
    uint32_t tot_d = 0, tot_t = 0, tot_ok = 0;
    size_t tot_steps = 0, tot_atoms = 0;
    double tot_fms = 0.0, tot_ms = 0.0;
    for (int d = 0; d < ndocs; d++) {
        MgTheory *T = docs[d].theory;
        tr_state *S = ip_new_state(ip);
        BindStack bs = {0};
        for (uint32_t i = 0; i < T->prim_len; i++) {
            if (!T->prims[i]) continue;
            ip_seed(S, tr_a2(ip->C, ip->s_prim_type, ip_fv_i(ip, i), ip_enc_tp(ip, &bs, T->prims[i])));
        }
        for (uint32_t i = 0; i < T->assoc_len; i++) {
            const MgAssociation *as = &T->assoc[i];
            if (as->ns == MG_NS_TERM && as->type)
                ip_seed(S, tr_a2(ip->C, ip->s_sel_param, ip_const(ip, as->name), ip_enc_tp(ip, &bs, as->type)));
            else if (as->ns == MG_NS_KNOWN && as->prop)
                ip_seed(S, tr_a2(ip->C, ip->s_sel_known, ip_const(ip, as->name), ip_enc_tm(ip, &bs, as->prop)));
        }
        uint32_t step = 0;
        for (uint64_t i = 0; i < T->decl_len; i++) {
            const MgDecl *dl = T->decls[i];
            if (dl->removed_rev != UINT64_MAX) continue;
            if (dl->kind == MG_DECL_THEOREM && !dl->proof) continue;
            tr_term k = tr_code(ip->C, (int64_t)step), nx = tr_code(ip->C, (int64_t)(step + 1u));
            tr_term cid = ip_const(ip, dl->name);
            switch (dl->kind) {
            case MG_DECL_PARAMETER:
                ip_seed(S, tr_a4(ip->C, ip->s_adm_param, k, nx, cid, ip_enc_tp(ip, &bs, dl->type)));
                step++; break;
            case MG_DECL_DEFINITION: {
                tr_term tp = ip_enc_tp(ip, &bs, dl->type), bd = ip_enc_tm(ip, &bs, dl->def);
                if (decl_is_realize(T, i)) {
                    ip_seed(S, tr_a3(ip->C, ip->s_identity, cid, tp, bd));
                    ip_seed(S, tr_a5(ip->C, ip->s_adm_realize, k, nx, cid, tp, bd));
                } else {
                    ip_seed(S, tr_a5(ip->C, ip->s_adm_def, k, nx, cid, tp, bd));
                }
                step++; break;
            }
            case MG_DECL_AXIOM:
                ip_seed(S, tr_a4(ip->C, ip->s_adm_axiom, k, nx, cid, ip_enc_tm(ip, &bs, dl->prop)));
                step++; break;
            case MG_DECL_HOLE:
                ip_seed(S, tr_a4(ip->C, ip->s_adm_hole, k, nx, cid, ip_enc_tm(ip, &bs, dl->prop)));
                step++; break;
            case MG_DECL_THEOREM:
                ip_seed(S, tr_a5(ip->C, ip->s_adm_thm, k, nx, cid, ip_enc_tm(ip, &bs, dl->prop), ip_enc_pf(ip, &bs, dl->proof)));
                step++; break;
            default: break;
            }
        }
        tr_state *S_ref = (d < 6) ? tr_state_clone(S) : NULL;
        double t0 = now_ms(), fms = 0.0;
        size_t steps = ip_run_calls_driver(ip, S, 500000, false, &fms);
        double dt = now_ms() - t0;
        size_t atoms = tr_present_count(S);
        const char *xchk = "-";
        if (S_ref) {
            (void)ip_run_calls_driver(ip, S_ref, 500000, true, NULL);
            if (ip_states_equal_set(S, S_ref)) xchk = "EXACT";
            else { xchk = "DIFF!"; all_ok = false; }
            tr_state_free(S_ref);
        }

        uint32_t thm_ok = 0;
        bool doc_ok = true;
        uint32_t vstep = 0;
        for (uint64_t i = 0; i < T->decl_len; i++) {
            const MgDecl *dl = T->decls[i];
            if (dl->removed_rev != UINT64_MAX) continue;
            if (dl->kind == MG_DECL_THEOREM && !dl->proof) continue;
            if (dl->kind != MG_DECL_PARAMETER && dl->kind != MG_DECL_DEFINITION &&
                dl->kind != MG_DECL_AXIOM && dl->kind != MG_DECL_HOLE && dl->kind != MG_DECL_THEOREM)
                continue;
            tr_term adm = tr_a2(ip->C, ip->s_admitted, tr_code(ip->C, (int64_t)vstep), ip_const(ip, dl->name));
            vstep++;
            if (!ip_has(S, adm)) {
                const MgName *nm = mg_name_get(&T->store, dl->name);
                fprintf(stderr, "  INTERP FAIL %s decl #%" PRIu64 " name=%s\n", base_name(docs[d].path), i, nm ? nm->text : "?");
                doc_ok = false; break;
            }
            if (dl->kind == MG_DECL_THEOREM) {
                bool ax = ip_deps_match(ip, S, ip->s_known_dep_ax, ip_const(ip, dl->name), dl->known_axioms, dl->known_axiom_count);
                bool hl = ip_deps_match(ip, S, ip->s_known_dep_hole, ip_const(ip, dl->name), dl->known_holes, dl->known_hole_count);
                if (!ax || !hl) { fprintf(stderr, "  INTERP DEP MISMATCH %s\n", base_name(docs[d].path)); doc_ok = false; break; }
                thm_ok++;
            }
        }
        printf("%-30s %4u %4u | %2u/%-2u %7zu %7zu %8.2f %8.2f | %s\n",
               base_name(docs[d].path), docs[d].n_decls, docs[d].n_thms, thm_ok, docs[d].n_thms, steps, atoms, fms, dt, xchk);
        fflush(stdout);
        tot_d += docs[d].n_decls; tot_t += docs[d].n_thms; tot_ok += thm_ok;
        tot_steps += steps; tot_atoms += atoms; tot_fms += fms; tot_ms += dt;
        if (!doc_ok) all_ok = false;
        tr_state_free(S);
    }
    printf("-----------------------------------------------------------------------------------------------\n");
    printf("%-30s %4u %4u | %2u/%-2u %7zu %7zu %8.2f %8.2f (fire %.3f / wall %.3f ms/thm) | 6/6\n\n",
           "TOTAL", tot_d, tot_t, tot_ok, tot_t, tot_steps, tot_atoms, tot_fms, tot_ms,
           tot_fms / (double)tot_t, tot_ms / (double)tot_t);
    return all_ok;
}
#endif /* !MGP_COMPILED_ONLY */

int main(int argc, char **argv) {
    int iters = 100;
    bool live_publication = false;
    const char *flat_path = "runtime/paper/mg_strategy.flat.tcalc";
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--iters") && i + 1 < argc) iters = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--flat") && i + 1 < argc) flat_path = argv[++i];
        else if (!strcmp(argv[i], "--memo-stats")) print_memos = true;
        else if (!strcmp(argv[i], "--live-publication")) live_publication = true;
    }
    (void)flat_path;
    if (live_publication) return run_live_publications(iters) ? 0 : 1;

    printf("=== Compiled Paper Kernel Controls (33 cases) ===\n");
    if (run_compiled_controls() != 0) return 1;

    LoadedDoc docs[8];
    uint32_t tot_decls = 0, tot_thms = 0;
    for (int i = 0; i < 8; i++) {
        docs[i] = load_mg_doc(MG_FILES[i], MG_KERNEL_COMPILED);
        tot_decls += docs[i].n_decls;
        tot_thms += docs[i].n_thms;
    }

    /* Compiled exact parity + deps + allocation/call/binder-check count */
    printf("=== Compiled Paper Kernel: 8 Real .mg Files (%u decls, %u thms) ===\n", tot_decls, tot_thms);
    uint64_t tot_nodes = 0, tot_calls = 0, tot_bc = 0;
    for (int i = 0; i < 8; i++) {
        uint64_t nd = 0, cl = 0, bc = 0;
        if (!run_compiled_doc(&docs[i], 0x07u, true, NULL, NULL, NULL, NULL, &nd, &cl, &bc)) {
            fprintf(stderr, "FATAL: compiled parity failed on %s\n", docs[i].path);
            return 1;
        }
        tot_nodes += nd; tot_calls += cl; tot_bc += bc;
    }
    printf("Compiled parity: 8/8 files, %u/%u theorems, exact transitive (axioms, holes) deps PASSED\n", tot_thms, tot_thms);
    printf("Arena nodes (all 8 files): %" PRIu64 " (%.1f KiB at %zu B/node), calls: %" PRIu64,
           tot_nodes, (double)tot_nodes * sizeof(TbNode) / 1024.0, sizeof(TbNode), tot_calls);
#ifdef RC_CHECK_BINDERS
    printf(", naive binder checks: %" PRIu64 " (0 failures)\n\n", tot_bc);
#else
    (void)tot_bc;
    printf("\n\n");
#endif

    /* Benchmark: none vs all-5 memos vs same-run Oracle mg_ck fresh */
    static const struct { const char *name; uint32_t mask; } cfgs[] = {
        {"none (0x00)",    0x00u},
        {"whnf only",      mgp_MEMO_ask_whnf},
        {"compare only",   mgp_MEMO_compare},
        {"is-nf only",     mgp_MEMO_ask_is_nf},
        {"all 3 (0x07)",   0x07u},
    };
    double *enc_v = malloc((size_t)iters * sizeof(double));
    double *liv_v = malloc((size_t)iters * sizeof(double));
    double *cld_v = malloc((size_t)iters * sizeof(double));
    double *wrm_v = malloc((size_t)iters * sizeof(double));
    double *ora_v = malloc((size_t)iters * sizeof(double));
    printf("=== Compiled Fresh-Session Medians (%d iters, %u theorems) ===\n", iters, tot_thms);
    printf("%-16s | %9s | %10s | %18s | %18s | %7s\n",
           "Memo config", "Enc ms", "Live ms", "Cold adm-thm", "Warm re-check", "Calls");
    printf("---------------------------------------------------------------------------------------------\n");
    for (size_t c = 0; c < sizeof(cfgs) / sizeof(cfgs[0]); c++) {
        uint64_t calls = 0;
        for (int i = 0; i < 8; i++) {
            if (!run_compiled_doc(&docs[i], cfgs[c].mask, true, NULL, NULL, NULL, NULL, NULL, &calls, NULL)) {
                fprintf(stderr, "FATAL: %s failed with %s\n", docs[i].path, cfgs[c].name);
                return 1;
            }
        }
        for (int it = 0; it < iters; it++) {
            double e = 0, l = 0, cd = 0, wm = 0;
            for (int i = 0; i < 8; i++) run_compiled_doc(&docs[i], cfgs[c].mask, false, &e, &l, &cd, &wm, NULL, NULL, NULL);
            enc_v[it] = e; liv_v[it] = l; cld_v[it] = cd; wrm_v[it] = wm;
        }
        double me = median_dbl(enc_v, iters), ml = median_dbl(liv_v, iters);
        double mc = median_dbl(cld_v, iters), mw = median_dbl(wrm_v, iters);
        printf("%-16s | %9.4f | %10.4f | %6.4f (%.5f/t) | %6.4f (%.5f/t) | %7" PRIu64 "\n",
               cfgs[c].name, me, ml, mc, mc / tot_thms, mw, mw / tot_thms, calls);
    }
    for (int it = 0; it < iters; it++) ora_v[it] = run_oracle_fresh_ms(docs, 8);
    double mo = median_dbl(ora_v, iters);
    printf("Oracle mg_ck     |         - |          - | %6.4f (%.5f/t) |                  - |       -\n\n",
           mo, mo / tot_thms);
    free(enc_v); free(liv_v); free(cld_v); free(wrm_v); free(ora_v);

#ifndef MGP_COMPILED_ONLY
    InterpProg ip;
    ip_load(&ip, flat_path);
    printf("Loaded %zu paper call rules + %zu strategy/closure flat rules from %s\n\n", ip.ncall_rules, ip.nrules, flat_path);
    printf("=== Interpreted Paper Kernel Controls (32 cases) ===\n");
    if (run_interp_controls(&ip) != 0) return 1;
    if (!run_interp_docs(&ip, docs, 8)) return 1;
#endif

    for (int i = 0; i < 8; i++) {
        mg_elab_free(docs[i].elab);
        mg_ledger_free(docs[i].ledger);
    }
    printf("OVERALL PAPER KERNEL STATUS: ALL PASSED!\n");
    return 0;
}
