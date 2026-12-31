/*
 * Native Megalodon kernel: core controls.
 *
 * Each case states its independently expected verdict.  Cases named after
 * Lean controls reproduce those theorems' data (MathdataKernel.lean,
 * NativeAdmission.lean Controls, SourceAdmission.lean Controls,
 * RuleObservation.lean Controls, SourceScopeInvariant.lean).
 */
#include "mg_core.h"
#include "mg_elab.h"
#include "mg_hash.h"
#include "mg_library.h"
#include "mg_profiles.h"
#include "mg_sexpr.h"
#include "mg_source.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int g_pass, g_fail;
#define EXPECT(cond, label) do { \
        if (cond) { ++g_pass; } \
        else { ++g_fail; printf("FAIL %s (%s:%d)\n", label, __FILE__, __LINE__); } \
    } while (0)

static MgTheory *T;
static MgSxArena *A;

static MgSx *sx(const char *text) {
    MgSxReader r;
    mg_sx_reader_init(&r, text, strlen(text));
    MgSx *x = mg_sx_read(&r, A);
    if (!x) {
        printf("parse error in test data: %s\n", text);
        exit(2);
    }
    return x;
}
static MgTm *TM(const char *w) { return mg_sx_wire_tm(&T->store, sx(w)); }
static MgTp *TP(const char *w) { return mg_sx_wire_tp(&T->store, sx(w)); }
static MgPf *PF(const char *w) { return mg_sx_wire_pf(&T->store, sx(w)); }
static uint32_t NM(const char *n) { return mg_name_intern(&T->store, n, strlen(n)); }

static void fresh_theory(MgProfileTag p) {
    if (T)
        mg_theory_release(T);
    MgStatus st;
    T = mg_theory_new(p, "test", &st);
    if (!T) {
        printf("theory creation failed\n");
        exit(2);
    }
}

static MgStatus admit(MgItemKind kind, const char *name, const char *type,
                      const char *body_or_prop, const char *proof) {
    MgItem item = {0};
    item.kind = kind;
    item.name = name ? NM(name) : 0;
    if (type) item.type = TP(type);
    if (kind == MG_ITEM_DEFINITION && body_or_prop) item.body = TM(body_or_prop);
    else if (body_or_prop) item.prop = TM(body_or_prop);
    if (proof) item.proof = PF(proof);
    MgBudget b;
    mg_budget_init(&b, 0);
    return mg_theory_admit(T, &b, &item, 0, NULL);
}

static MgStatus check_proof(const char *proof, const char *claim, uint64_t budget) {
    MgItem item = {0};
    item.kind = MG_ITEM_THEOREM;
    item.name = NM("__probe__");
    item.prop = TM(claim);
    item.proof = PF(proof);
    MgBudget b;
    mg_budget_init(&b, budget);
    MgCheck c;
    mg_check_init(&c, mg_theory_snapshot(T), &b, NULL);
    return mg_item_check(&c, &item);
}

/* ── interning and facts ──────────────────────────────────────────────── */
static void test_interning(void) {
    fresh_theory(MG_PROFILE_CUSTOM);
    MgTm *a = TM("(Tm.app (Tm.named \"p\") (Tm.db 0))");
    MgTm *b = TM("(Tm.app (Tm.named \"p\") (Tm.db 0))");
    EXPECT(a && a == b, "structural interning gives one node");
    EXPECT(a->fv == 1u && mg_tm_free_db(a, 0) && !mg_tm_free_db(a, 1), "free term index facts");
    MgTm *lam = TM("(Tm.lam (Tp.base 0) (Tm.app (Tm.named \"p\") (Tm.db 0)))");
    EXPECT(lam->fv == 0u, "binder closes index 0");
    MgTm *bad = TM("(Tm.lam (Tp.prop) (Tm.typeLam (Tm.db 0)))");
    EXPECT(bad && !mg_tm_protected(bad), "SourceAdmission mixed-binder capture term is not Protected");
    MgTm *ok = TM("(Tm.typeApp (Tm.typeLam (Tm.lam (Tp.var 0) (Tm.db 0))) (Tp.var 0))");
    EXPECT(ok && mg_tm_protected(ok), "expanded_polymorphic_identity_protected");
    EXPECT(!mg_tm_protected(TM("(Tm.typeLam (Tm.db 0))")), "raw_capture_example_excluded");
    MgTp *poly = TP("(Tp.all (Tp.arr (Tp.var 0) (Tp.var 0)))");
    EXPECT(poly && mg_tp_poly_wf(poly, 0) && !mg_tp_plain_wf(poly, 0), "prefix polymorphic type formation");
    EXPECT(!mg_tp_poly_wf(TP("(Tp.arr (Tp.all (Tp.var 0)) (Tp.prop))"), 0), "inner TpAll is not formed");
    EXPECT(!mg_tp_plain_wf(TP("(Tp.var 0)"), 0) && mg_tp_plain_wf(TP("(Tp.var 0)"), 1), "type depth scope");
}

/* ── store marks ─────────────────────────────────────────────────────── */

/* A term not interned before: (f (g_K x_K)) for a fresh K. */
static MgTm *fresh_tm(uint32_t k) {
    char w[256];
    snprintf(w, sizeof w, "(Tm.app (Tm.named \"mark_f\") (Tm.app (Tm.named \"mark_g%u\") (Tm.named \"mark_x%u\")))",
             k, k);
    return TM(w);
}

/* The key and result predate both marks. The check observes logical
 * invalidation without accessing any object released by the test. */
static void test_memo_epoch(void) {
    fresh_theory(MG_PROFILE_CUSTOM);
    MgStore *s = &T->store;
    MgTm *x = mg_tm_db(s, 0), *y = mg_tm_db(s, 1);
    MgStoreMark mark;
    mg_store_memo_put(s, MG_MEMO_MGE_SHIFT, x, NULL, 0, 1, y);
    EXPECT(x && y && mg_store_memo_get(s, MG_MEMO_MGE_SHIFT, x, NULL, 0, 1) == y,
           "shift result found in the same epoch");
    EXPECT(mg_store_mark(s, &mark) && mg_store_release(s, &mark),
           "release in the first epoch");
    EXPECT(!mg_store_memo_get(s, MG_MEMO_MGE_SHIFT, x, NULL, 0, 1),
           "the next epoch misses the old result");

    /* Advance to the last epoch without billions of intermediate releases. */
    s->memo_epoch = UINT32_MAX;
    EXPECT(mg_store_mark(s, &mark) && mg_store_release(s, &mark),
           "release in the last epoch");
    EXPECT(!mg_store_memo_get(s, MG_MEMO_MGE_SHIFT, x, NULL, 0, 1),
           "epoch wrap does not revive an earlier result");
    mg_store_memo_put(s, MG_MEMO_MGE_SHIFT, x, NULL, 0, 1, y);
    EXPECT(mg_store_memo_get(s, MG_MEMO_MGE_SHIFT, x, NULL, 0, 1) == y,
           "the memo can store new results after wrap");
}

static void test_store_marks(void) {
    fresh_theory(MG_PROFILE_CUSTOM);
    MgStore *s = &T->store;
    MgTm *old = TM("(Tm.app (Tm.named \"p\") (Tm.db 0))");
    uint32_t len = s->tms.len;
    size_t bytes = s->bytes;
    uint64_t nodes = s->nodes;

    /* a release gives back the store as it was at the mark */
    MgStoreMark m;
    EXPECT(mg_store_mark(s, &m), "a mark opens");
    MgTm *y = fresh_tm(1);
    EXPECT(y && s->tms.len > len, "a node interned inside a mark");
    mg_store_release(s, &m);
    EXPECT(s->tms.len == len && s->bytes == bytes && s->nodes == nodes && s->marks == 0u,
           "release: tables, memory and counts as at the mark");
    EXPECT(TM("(Tm.app (Tm.named \"p\") (Tm.db 0))") == old, "release: a node from before the mark stays canonical");
    MgTm *y1 = fresh_tm(1), *y2 = fresh_tm(1);
    EXPECT(y1 && y1 == y2, "release: a released structure interns again as one node");

    /* keep: the nodes stay */
    len = s->tms.len;
    EXPECT(mg_store_mark(s, &m), "a mark opens");
    MgTm *k1 = fresh_tm(2);
    mg_store_keep(s, &m);
    EXPECT(s->marks == 0u && fresh_tm(2) == k1 && s->tms.len > len, "keep: the nodes stay canonical");

    /* nesting: an inner keep inside an outer release, and the converse */
    len = s->tms.len;
    MgStoreMark outer, inner;
    mg_store_mark(s, &outer);
    MgTm *a1 = fresh_tm(3);
    mg_store_mark(s, &inner);
    MgTm *b1 = fresh_tm(4);
    mg_store_keep(s, &inner);
    mg_store_release(s, &outer);
    EXPECT(a1 && b1 && s->tms.len == len, "an outer release takes what an inner mark kept");
    mg_store_mark(s, &outer);
    MgTm *a2 = fresh_tm(5);
    uint32_t mid = s->tms.len;
    mg_store_mark(s, &inner);
    fresh_tm(6);
    mg_store_release(s, &inner);
    EXPECT(s->tms.len == mid && fresh_tm(5) == a2, "an inner release leaves the outer mark's nodes");
    mg_store_keep(s, &outer);
    EXPECT(s->marks == 0u && fresh_tm(5) == a2, "the outer keep keeps them");

    /* caches: an old node's normal form, computed inside the mark as a node
     * the release returns, is forgotten, and computed again after */
    MgTm *redex = TM("(Tm.app (Tm.lam (Tp.base 0) (Tm.app (Tm.named \"mark_h\") (Tm.db 0))) (Tm.named \"mark_z\"))");
    EXPECT(redex && !redex->nf, "a redex with no normal form cached");
    MgBudget b;
    mg_budget_init(&b, 0);
    MgCheck c;
    mg_check_init(&c, mg_theory_snapshot(T), &b, NULL);
    mg_store_mark(s, &m);
    MgTm *nf = mg_tm_nf(&c, redex);
    EXPECT(nf && redex->nf == nf, "its normal form cached inside the mark");
    mg_store_release(s, &m);
    EXPECT(!redex->nf, "release: the cache on an old node is as it was at the mark");
    MgTm *nf2 = mg_tm_nf(&c, redex);
    EXPECT(nf2 && nf2 == TM("(Tm.app (Tm.named \"mark_h\") (Tm.named \"mark_z\"))"), "the normal form again, after");
    /* and a cache written inside a mark that is kept stays */
    MgTm *redex2 = TM("(Tm.app (Tm.lam (Tp.base 0) (Tm.db 0)) (Tm.named \"mark_w\"))");
    mg_store_mark(s, &m);
    MgTm *nf3 = mg_tm_nf(&c, redex2);
    mg_store_keep(s, &m);
    EXPECT(nf3 && redex2->nf == nf3, "keep: a cache written inside the mark stays");

    /* small de Bruijn nodes are kept by index: one made inside a mark is
     * forgotten with it */
    uint32_t big = MG_DB_SMALL - 1u;
    EXPECT(!s->db_small[big], "an index no node used");
    mg_store_mark(s, &m);
    MgTm *db = mg_tm_db(s, big);
    EXPECT(db && s->db_small[big] == db, "its node made inside the mark");
    mg_store_release(s, &m);
    EXPECT(!s->db_small[big], "release: the index's node is forgotten");
    EXPECT(mg_tm_db(s, big) == mg_tm_db(s, big), "and made again as one node");

    /* a table that grows inside the mark is refilled with the nodes that
     * stay */
    len = s->tms.len;
    uint32_t cap = s->tms.cap;
    mg_store_mark(s, &m);
    uint32_t made = 0;
    for (uint32_t k = 100; s->tms.cap == cap && k < 200000u; ++k, ++made)
        fresh_tm(k);
    EXPECT(s->tms.cap > cap, "the term table grew inside the mark");
    uint32_t epoch = s->memo_epoch;
    mg_store_release(s, &m);
    EXPECT(s->tms.len == len && s->memo_epoch == epoch + 1u, "release after growth: the nodes from before, a new memo epoch");
    EXPECT(TM("(Tm.app (Tm.named \"p\") (Tm.db 0))") == old && fresh_tm(5) == a2 && fresh_tm(150) == fresh_tm(150),
           "release after growth: old nodes canonical, released ones intern again as one");
    (void)made;

    /* a release that keeps a proof: the proof made since the mark, shared
     * subproofs and all, is made again as the canonical nodes of the same
     * structure; everything else made since the mark goes */
    len = s->tms.len;
    uint32_t pfs = s->pfs.len;
    const char *pw = "(Pf.proofApp (Pf.termApp (Pf.known \"mark_k\") (Tm.app (Tm.named \"mark_kf\") (Tm.named \"mark_kx\")))"
                     " (Pf.termApp (Pf.known \"mark_k\") (Tm.app (Tm.named \"mark_kf\") (Tm.named \"mark_kx\"))))";
    MgSx *px = sx(pw);
    mg_store_mark(s, &m);
    MgPf *proof = mg_sx_wire_pf(s, px);
    for (uint32_t k = 0; k < 50u; ++k)
        fresh_tm(500000u + k);
    EXPECT(proof && proof->p && proof->q && proof->p->p == proof->q->p, "a proof with a shared subproof, made inside a mark");
    EXPECT(mg_store_release_keeping(s, &m, &proof) && s->marks == 0u, "the release keeping it happens");
    EXPECT(proof && mg_sx_wire_pf(s, px) == proof, "the proof kept is the canonical node of its structure");
    EXPECT(proof && proof->tag == MG_PF_PFAP && proof->p == proof->q, "its sharing kept");
    if (s->tms.len != len + 3u || s->pfs.len != pfs + 3u)
        printf("  terms +%u proofs +%u\n", s->tms.len - len, s->pfs.len - pfs);
    /* three terms (two names, one application), three proofs (the known,
     * the shared application, the outer application) */
    EXPECT(s->tms.len == len + 3u && s->pfs.len == pfs + 3u, "nothing else made inside the mark stays");
    MgTm *kept = TM("(Tm.app (Tm.named \"mark_kf\") (Tm.named \"mark_kx\"))");
    EXPECT(kept && proof && proof->p->t == kept, "its terms canonical too");
    /* a proof made only of nodes from before the mark stays as it is */
    MgPf *before = mg_sx_wire_pf(s, px);
    mg_store_mark(s, &m);
    fresh_tm(600000u);
    MgPf *same = before;
    mg_store_release_keeping(s, &m, &same);
    EXPECT(same == before && s->tms.len == len + 3u, "a proof from before the mark is untouched");

#ifdef MG_TEST_HOOKS
    /* allocation failing anywhere in a marked run: whatever it releases or
     * keeps, the store stays canonical */
    bool canonical = true;
    MgSx *oldx = sx("(Tm.app (Tm.named \"p\") (Tm.db 0))");
    for (uint64_t k = 0; k < 400u; ++k) {
        /* the data parsed first: only the store runs out of memory */
        MgSx *xs[64];
        for (uint32_t i = 0; i < 64u; ++i) {
            char w[256];
            snprintf(w, sizeof w, "(Tm.app (Tm.named \"mark_f\") (Tm.app (Tm.named \"mark_g%u\") (Tm.db %u)))",
                     (uint32_t)k, i);
            xs[i] = sx(w);
        }
        mg_test_fail_allocation_after(k);
        MgStoreMark f;
        bool open = mg_store_mark(s, &f);
        for (uint32_t i = 0; i < 64u; ++i)
            mg_sx_wire_tm(s, xs[i]);
        MgPf *kp = mg_sx_wire_pf(s, px);
        if (open && (k & 1u))
            mg_store_release_keeping(s, &f, &kp);
        else if (open)
            mg_store_release(s, &f);
        mg_test_fail_allocation_after(UINT64_MAX);
        canonical = canonical && (!kp || !(k & 1u) || mg_sx_wire_pf(s, px) == kp);
        canonical = canonical && s->marks == 0u && mg_sx_wire_tm(s, oldx) == old &&
                    mg_sx_wire_tm(s, xs[0]) == mg_sx_wire_tm(s, xs[0]) &&
                    mg_sx_wire_tm(s, xs[63]) == mg_sx_wire_tm(s, xs[63]);
    }
    EXPECT(canonical, "allocation failing inside marks leaves the store canonical");
#endif
}

/* ── MathdataKernel.lean calibration ──────────────────────────────────── */
static void parameter(const char *name, const char *type) {
    mg_theory_associate_parameter(T, NM(name), TP(type));
    EXPECT(admit(MG_ITEM_PARAMETER, name, type, NULL, NULL) == MG_OK, name);
}

static void test_mathdata_examples(void) {
    fresh_theory(MG_PROFILE_CUSTOM);
    parameter("p", "(Tp.arr (Tp.base 0) (Tp.prop))");
    const char *dom = "(Tm.all (Tp.base 0) (Tm.app (Tm.named \"p\") (Tm.db 0)))";
    char goal[512], proof[512], wrong[512];
    snprintf(goal, sizeof goal, "(Tm.imp %s %s)", dom, dom);
    snprintf(proof, sizeof proof,
             "(Pf.proofLam %s (Pf.termLam (Tp.base 0) (Pf.termApp (Pf.hyp 0) (Tm.db 0))))", dom);
    EXPECT(check_proof(proof, goal, 0) == MG_OK, "forallIdentityProof accepted");
    snprintf(wrong, sizeof wrong,
             "(Pf.proofLam %s (Pf.termApp (Pf.hyp 0) (Tm.named \"p\")))", dom);
    EXPECT(check_proof(wrong, goal, 0) == MG_REFUSED, "wrongTermApplication refused");

    fresh_theory(MG_PROFILE_CUSTOM);
    parameter("q", "(Tp.prop)");
    EXPECT(check_proof("(Pf.typeLam (Pf.proofLam (Tm.named \"q\") (Pf.hyp 0)))",
                       "(Tm.typeAll (Tm.imp (Tm.named \"q\") (Tm.named \"q\")))", 0) == MG_OK,
           "polymorphicIdentityProof accepted at empty contexts");
    {
        /* Same proof inside a nonempty term context is refused (PTpLam). */
        MgBudget b; mg_budget_init(&b, 0);
        MgCheck c; mg_check_init(&c, mg_theory_snapshot(T), &b, NULL);
        MgTpList *terms = mg_tplist_cons(&T->store, mg_tp_prop(&T->store), NULL);
        MgCtx *ctx = mg_ctx(&T->store, 0, terms, NULL);
        MgJudgment j;
        MgStatus st = mg_infer_proof(&c, ctx,
            PF("(Pf.typeLam (Pf.proofLam (Tm.named \"q\") (Pf.hyp 0)))"), &j);
        EXPECT(st == MG_REFUSED, "polymorphic proof refused in a nonempty term context");
    }

    /* polymorphic_known_reuse_accepted / polymorphic_unknown_reuse_rejected */
    fresh_theory(MG_PROFILE_CUSTOM);
    const char *body = "(Tm.all (Tp.arr (Tp.var 0) (Tp.prop)) (Tm.imp "
        "(Tm.all (Tp.var 0) (Tm.app (Tm.db 1) (Tm.db 0))) "
        "(Tm.all (Tp.var 0) (Tm.app (Tm.db 1) (Tm.db 0)))))";
    char pgoal[1024];
    snprintf(pgoal, sizeof pgoal, "(Tm.typeAll %s)", body);
    mg_theory_associate_known(T, NM("reuse"), TM(pgoal));
    EXPECT(admit(MG_ITEM_KNOWN, "reuse", NULL, pgoal, NULL) == MG_OK, "admit polymorphic known");
    EXPECT(check_proof("(Pf.typeLam (Pf.termLam (Tp.arr (Tp.var 0) (Tp.prop)) "
                       "(Pf.termApp (Pf.typeApp (Pf.known \"reuse\") (Tp.var 0)) (Tm.db 0))))",
                       pgoal, 0) == MG_OK, "polymorphic_known_reuse_accepted");
    EXPECT(check_proof("(Pf.typeLam (Pf.termLam (Tp.arr (Tp.var 0) (Tp.prop)) "
                       "(Pf.termApp (Pf.typeApp (Pf.known \"nope\") (Tp.var 0)) (Tm.db 0))))",
                       pgoal, 0) == MG_REFUSED, "polymorphic_unknown_reuse_rejected");

    /* definition_conversion_accepted / opaque_identity_rejected */
    fresh_theory(MG_PROFILE_CUSTOM);
    EXPECT(admit(MG_ITEM_DEFINITION, "idp", "(Tp.arr (Tp.prop) (Tp.prop))",
                 "(Tm.lam (Tp.prop) (Tm.db 0))", NULL) == MG_OK, "admit idp");
    parameter("p", "(Tp.prop)");
    const char *dgoal = "(Tm.imp (Tm.app (Tm.named \"idp\") (Tm.named \"p\")) (Tm.named \"p\"))";
    const char *dproof = "(Pf.proofLam (Tm.app (Tm.named \"idp\") (Tm.named \"p\")) (Pf.hyp 0))";
    EXPECT(check_proof(dproof, dgoal, 0) == MG_OK, "definition_conversion_accepted");
    fresh_theory(MG_PROFILE_CUSTOM);
    parameter("idp", "(Tp.arr (Tp.prop) (Tp.prop))");
    parameter("p", "(Tp.prop)");
    EXPECT(check_proof(dproof, dgoal, 0) == MG_REFUSED, "opaque_identity_rejected");

    /* Ordinary and type-level beta (Tm.normalize examples). */
    fresh_theory(MG_PROFILE_CUSTOM);
    MgBudget b; mg_budget_init(&b, 0);
    MgCheck c; mg_check_init(&c, mg_theory_snapshot(T), &b, NULL);
    EXPECT(mg_tm_nf(&c, TM("(Tm.app (Tm.lam (Tp.base 0) (Tm.db 0)) (Tm.named \"x\"))")) == TM("(Tm.named \"x\")"),
           "term beta");
    EXPECT(mg_tm_nf(&c, TM("(Tm.typeApp (Tm.typeLam (Tm.all (Tp.var 0) (Tm.db 0))) (Tp.base 0))")) ==
               TM("(Tm.all (Tp.base 0) (Tm.db 0))"), "type beta");
    EXPECT(mg_tm_nf(&c, TM("(Tm.lam (Tp.base 0) (Tm.app (Tm.named \"f\") (Tm.db 0)))")) == TM("(Tm.named \"f\")"),
           "term eta");
    EXPECT(mg_tm_nf(&c, TM("(Tm.lam (Tp.base 0) (Tm.app (Tm.db 0) (Tm.db 0)))")) ==
               TM("(Tm.lam (Tp.base 0) (Tm.app (Tm.db 0) (Tm.db 0)))"), "no eta when the variable occurs");
    EXPECT(mg_tm_nf(&c, TM("(Tm.typeLam (Tm.typeApp (Tm.named \"g\") (Tp.var 0)))")) == TM("(Tm.named \"g\")"),
           "type eta");
    EXPECT(mg_tm_nf(&c, TM("(Tm.typeLam (Tm.typeApp (Tm.typeApp (Tm.named \"g\") (Tp.var 0)) (Tp.var 0)))")) ==
               TM("(Tm.typeLam (Tm.typeApp (Tm.typeApp (Tm.named \"g\") (Tp.var 0)) (Tp.var 0)))"),
           "no type eta when the variable occurs");
    /* Open type arguments in an enclosing type scope: two parameters
     * instantiated in order (OpenTypeParameters). */
    MgTm *pair = TM("(Tm.typeApp (Tm.typeApp (Tm.typeLam (Tm.typeLam "
                    "(Tm.lam (Tp.var 1) (Tm.lam (Tp.var 0) (Tm.db 1))))) (Tp.var 0)) (Tp.base 0))");
    EXPECT(mg_tm_nf(&c, pair) == TM("(Tm.lam (Tp.var 0) (Tm.lam (Tp.base 0) (Tm.db 1)))"),
           "open type argument order and shifting");
    EXPECT(mg_infer(&c, 1, NULL, pair) == TP("(Tp.arr (Tp.var 0) (Tp.arr (Tp.base 0) (Tp.var 0)))"),
           "open type argument typing");
    EXPECT(mg_infer(&c, 0, NULL, pair) == NULL, "open type argument outside its scope refused");
}

/* ── the eight rules, LCF route ───────────────────────────────────────── */
static MgCtx *ctx_of(uint32_t depth, const char *const *types, uint32_t nt,
                     const char *const *hyps, uint32_t nh) {
    MgTpList *tl = NULL;
    for (uint32_t i = nt; i > 0; --i)
        tl = mg_tplist_cons(&T->store, TP(types[i - 1u]), tl);
    MgTmList *hl = NULL;
    for (uint32_t i = nh; i > 0; --i)
        hl = mg_tmlist_cons(&T->store, TM(hyps[i - 1u]), hl);
    return mg_ctx(&T->store, depth, tl, hl);
}

static MgStatus step(MgWitness *w, MgCtx *ctx, MgJudgment *p, uint32_t n, MgJudgment *out,
                     uint64_t budget) {
    MgBudget b; mg_budget_init(&b, budget);
    MgCheck c; mg_check_init(&c, mg_theory_snapshot(T), &b, NULL);
    return mg_step(&c, w, ctx, p, n, out);
}

static void test_rules(void) {
    fresh_theory(MG_PROFILE_CUSTOM);
    parameter("P", "(Tp.prop)");
    parameter("Q", "(Tp.prop)");
    parameter("R", "(Tp.arr (Tp.base 0) (Tp.prop))");
    parameter("a", "(Tp.base 0)");
    mg_theory_associate_known(T, NM("ax"), TM("(Tm.imp (Tm.named \"P\") (Tm.named \"Q\"))"));
    EXPECT(admit(MG_ITEM_KNOWN, "ax", NULL, "(Tm.imp (Tm.named \"P\") (Tm.named \"Q\"))", NULL) == MG_OK,
           "admit selected axiom");
    MgWitness w;
    MgJudgment j, j2, out;

    /* hyp */
    const char *hp[] = {"(Tm.named \"P\")"};
    MgCtx *cp = ctx_of(0, NULL, 0, hp, 1);
    w = (MgWitness){.rule = MG_RULE_HYP, .index = 0};
    EXPECT(step(&w, cp, NULL, 0, &out, 0) == MG_OK && out.prop == TM("(Tm.named \"P\")"), "hyp accepts");
    w.index = 1;
    EXPECT(step(&w, cp, NULL, 0, &out, 0) == MG_REFUSED, "hyp out of range refused");

    /* known */
    w = (MgWitness){.rule = MG_RULE_KNOWN, .name = NM("ax")};
    EXPECT(step(&w, cp, NULL, 0, &j, 0) == MG_OK &&
           j.prop == TM("(Tm.imp (Tm.named \"P\") (Tm.named \"Q\"))") && j.ctx == cp, "known in an open context");
    w.name = NM("missing");
    EXPECT(step(&w, cp, NULL, 0, &out, 0) == MG_REFUSED, "absent known refused");

    /* proofApp: ax : P -> Q, hyp : P  ==> Q ; repeated premise occurrences */
    w = (MgWitness){.rule = MG_RULE_KNOWN, .name = NM("ax")};
    step(&w, cp, NULL, 0, &j, 0);
    w = (MgWitness){.rule = MG_RULE_HYP, .index = 0};
    step(&w, cp, NULL, 0, &j2, 0);
    MgJudgment prem[2] = {j, j2};
    w = (MgWitness){.rule = MG_RULE_PROOF_APP};
    EXPECT(step(&w, NULL, prem, 2, &out, 0) == MG_OK && out.prop == TM("(Tm.named \"Q\")"), "proofApp accepts");
    MgJudgment swapped[2] = {j2, j};
    w = (MgWitness){.rule = MG_RULE_PROOF_APP};
    EXPECT(step(&w, NULL, swapped, 2, &out, 0) == MG_REFUSED, "proofApp with swapped premises refused");
    MgCtx *cq = ctx_of(0, NULL, 0, (const char *[]){"(Tm.named \"Q\")"}, 1);
    w = (MgWitness){.rule = MG_RULE_HYP, .index = 0};
    MgJudgment jq;
    step(&w, cq, NULL, 0, &jq, 0);
    MgJudgment mixed[2] = {j, jq};
    w = (MgWitness){.rule = MG_RULE_PROOF_APP};
    EXPECT(step(&w, NULL, mixed, 2, &out, 0) == MG_REFUSED, "proofApp across different contexts refused");
    /* (P -> P) applied to two occurrences of the same premise judgment */
    MgCtx *cpp = ctx_of(0, NULL, 0, (const char *[]){"(Tm.imp (Tm.named \"P\") (Tm.named \"P\"))",
                                                    "(Tm.named \"P\")"}, 2);
    MgJudgment f1, a1;
    w = (MgWitness){.rule = MG_RULE_HYP, .index = 0};
    step(&w, cpp, NULL, 0, &f1, 0);
    w = (MgWitness){.rule = MG_RULE_HYP, .index = 1};
    step(&w, cpp, NULL, 0, &a1, 0);
    MgJudgment fa[2] = {f1, a1};
    w = (MgWitness){.rule = MG_RULE_PROOF_APP};
    EXPECT(step(&w, NULL, fa, 2, &out, 0) == MG_OK && out.prop == TM("(Tm.named \"P\")"),
           "proofApp with an implication from P to P");

    /* termApp */
    const char *hall[] = {"(Tm.all (Tp.base 0) (Tm.app (Tm.named \"R\") (Tm.db 0)))"};
    MgCtx *ca = ctx_of(0, NULL, 0, hall, 1);
    w = (MgWitness){.rule = MG_RULE_HYP, .index = 0};
    step(&w, ca, NULL, 0, &j, 0);
    w = (MgWitness){.rule = MG_RULE_TERM_APP, .arg = TM("(Tm.named \"a\")")};
    EXPECT(step(&w, NULL, &j, 1, &out, 0) == MG_OK &&
           out.prop == TM("(Tm.app (Tm.named \"R\") (Tm.named \"a\"))"), "termApp accepts");
    w = (MgWitness){.rule = MG_RULE_TERM_APP, .arg = TM("(Tm.named \"P\")")};
    EXPECT(step(&w, NULL, &j, 1, &out, 0) == MG_REFUSED, "termApp argument of the wrong type refused");
    w = (MgWitness){.rule = MG_RULE_TERM_APP,
                    .arg = TM("(Tm.app (Tm.lam (Tp.prop) (Tm.typeLam (Tm.db 0))) (Tm.named \"P\"))")};
    EXPECT(step(&w, NULL, &j, 1, &out, 0) == MG_MALFORMED, "hidden mixed-binder operand refused");

    /* termLam: generalize over a variable; eigenvariable condition */
    const char *ty[] = {"(Tp.base 0)"};
    const char *hdep[] = {"(Tm.app (Tm.named \"R\") (Tm.db 0))"};
    MgCtx *cv = ctx_of(0, ty, 1, hdep, 1);
    w = (MgWitness){.rule = MG_RULE_HYP, .index = 0};
    step(&w, cv, NULL, 0, &j, 0);
    w = (MgWitness){.rule = MG_RULE_TERM_LAM, .type = TP("(Tp.base 0)")};
    EXPECT(step(&w, NULL, &j, 1, &out, 0) == MG_REFUSED,
           "termLam refused when a hypothesis mentions the variable");
    const char *hfree[] = {"(Tm.named \"P\")"};
    MgCtx *cv2 = ctx_of(0, ty, 1, hfree, 1);
    w = (MgWitness){.rule = MG_RULE_HYP, .index = 0};
    step(&w, cv2, NULL, 0, &j, 0);
    w = (MgWitness){.rule = MG_RULE_TERM_LAM, .type = TP("(Tp.base 0)")};
    EXPECT(step(&w, NULL, &j, 1, &out, 0) == MG_OK && out.prop == TM("(Tm.all (Tp.base 0) (Tm.named \"P\"))") &&
           out.ctx == ctx_of(0, NULL, 0, hfree, 1), "termLam accepts and unshifts the context");
    w = (MgWitness){.rule = MG_RULE_TERM_LAM, .type = TP("(Tp.prop)")};
    EXPECT(step(&w, NULL, &j, 1, &out, 0) == MG_REFUSED, "termLam with the wrong binder type refused");

    /* proofLam */
    MgCtx *cpl = ctx_of(0, NULL, 0, (const char *[]){"(Tm.named \"P\")"}, 1);
    w = (MgWitness){.rule = MG_RULE_HYP, .index = 0};
    step(&w, cpl, NULL, 0, &j, 0);
    w = (MgWitness){.rule = MG_RULE_PROOF_LAM, .source = TM("(Tm.named \"P\")")};
    EXPECT(step(&w, NULL, &j, 1, &out, 0) == MG_OK && out.ctx == T->store.ctx_empty &&
           out.prop == TM("(Tm.imp (Tm.named \"P\") (Tm.named \"P\"))"), "proofLam accepts");
    w = (MgWitness){.rule = MG_RULE_PROOF_LAM, .source = TM("(Tm.named \"Q\")")};
    EXPECT(step(&w, NULL, &j, 1, &out, 0) == MG_REFUSED, "proofLam with another source refused");
    w = (MgWitness){.rule = MG_RULE_PROOF_LAM, .source = TM("(Tm.named \"a\")")};
    EXPECT(step(&w, NULL, &j, 1, &out, 0) == MG_REFUSED, "proofLam with a non-proposition refused");

    /* typeApp / typeLam */
    MgCtx *c1 = mg_ctx(&T->store, 1, NULL, NULL);
    MgCtx *c1h = ctx_of(1, NULL, 0, (const char *[]){"(Tm.named \"P\")"}, 1);
    w = (MgWitness){.rule = MG_RULE_HYP, .index = 0};
    step(&w, c1h, NULL, 0, &j, 0);
    w = (MgWitness){.rule = MG_RULE_PROOF_LAM, .source = TM("(Tm.named \"P\")")};
    step(&w, NULL, &j, 1, &j2, 0);
    EXPECT(j2.ctx == c1, "proofLam discharges into a type context");
    w = (MgWitness){.rule = MG_RULE_TYPE_LAM};
    EXPECT(step(&w, NULL, &j2, 1, &out, 0) == MG_OK && out.ctx == T->store.ctx_empty &&
           out.prop == TM("(Tm.typeAll (Tm.imp (Tm.named \"P\") (Tm.named \"P\")))"), "typeLam accepts");
    MgJudgment poly = out;
    w = (MgWitness){.rule = MG_RULE_TYPE_LAM};
    EXPECT(step(&w, NULL, &j, 1, &out, 0) == MG_REFUSED, "typeLam with a hypothesis refused");
    w = (MgWitness){.rule = MG_RULE_TYPE_APP, .type = TP("(Tp.base 0)")};
    EXPECT(step(&w, NULL, &poly, 1, &out, 0) == MG_OK &&
           out.prop == TM("(Tm.imp (Tm.named \"P\") (Tm.named \"P\"))"), "typeApp accepts");
    w = (MgWitness){.rule = MG_RULE_TYPE_APP, .type = TP("(Tp.base 0)")};
    EXPECT(step(&w, NULL, &j, 1, &out, 0) == MG_REFUSED, "typeApp on a monomorphic premise refused");
}

/* ── admission controls ───────────────────────────────────────────────── */
static void test_admission(void) {
    fresh_theory(MG_PROFILE_MIZAR);
    mg_theory_associate_parameter(T, NM("p"), TP("(Tp.prop)"));
    mg_theory_associate_known(T, NM("axiom"), TM("(Tm.named \"p\")"));
    EXPECT(admit(MG_ITEM_PARAMETER, "unknown", "(Tp.prop)", NULL, NULL) == MG_REFUSED,
           "parameter_without_import_authority_refused");
    EXPECT(admit(MG_ITEM_PARAMETER, "p", "(Tp.prop)", NULL, NULL) == MG_OK, "imported_parameter_accepted");
    EXPECT(admit(MG_ITEM_KNOWN, "forged", NULL, "(Tm.named \"p\")", NULL) == MG_REFUSED,
           "axiom_text_does_not_grant_authority");
    EXPECT(admit(MG_ITEM_CONJECTURE, NULL, NULL, "(Tm.named \"p\")", NULL) == MG_OK &&
           T->rev == 1u, "conjecture_does_not_add_knowledge");
    EXPECT(admit(MG_ITEM_DEFINITION, "p", "(Tp.prop)", "(Tm.named \"p\")", NULL) == MG_REFUSED,
           "shadowing_definition_refused");
    EXPECT(admit(MG_ITEM_DEFINITION, "q", "(Tp.prop)", "(Tm.named \"q\")", NULL) == MG_REFUSED,
           "self_definition_refused");
    EXPECT(admit(MG_ITEM_DEFINITION, "q", "(Tp.prop)", "(Tm.named \"p\")", NULL) == MG_OK,
           "older_alias_accepted");
    EXPECT(admit(MG_ITEM_KNOWN, "axiom", NULL, "(Tm.named \"p\")", NULL) == MG_OK, "selected_known_accepted");
    EXPECT(admit(MG_ITEM_KNOWN, "axiom", NULL, "(Tm.named \"p\")", NULL) == MG_REFUSED, "known names are fresh");

    fresh_theory(MG_PROFILE_MIZAR);
    EXPECT(admit(MG_ITEM_DEFINITION, "id", "(Tp.all (Tp.arr (Tp.var 0) (Tp.var 0)))",
                 "(Tm.typeLam (Tm.lam (Tp.var 0) (Tm.db 0)))", NULL) == MG_OK,
           "polymorphic_identity_admitted");
    EXPECT(admit(MG_ITEM_DEFINITION, "capture", "(Tp.arr (Tp.prop) (Tp.all (Tp.prop)))",
                 "(Tm.lam (Tp.prop) (Tm.typeLam (Tm.db 0)))", NULL) == MG_MALFORMED,
           "mixed_binder_capture_definition_refused");
    EXPECT(admit(MG_ITEM_DEFINITION, "unknown", "(Tp.prop)", "(Tm.prim 99)", NULL) == MG_REFUSED,
           "primitive_inventory_still_selected");
    EXPECT(admit(MG_ITEM_DEFINITION, "redex", "(Tp.arr (Tp.base 0) (Tp.base 0))",
                 "(Tm.app (Tm.lam (Tp.arr (Tp.base 0) (Tp.base 0)) (Tm.db 0)) (Tm.lam (Tp.base 0) (Tm.db 0)))",
                 NULL) == MG_REFUSED, "non-normal definition refused (tm_norm_p)");
    EXPECT(admit(MG_ITEM_DEFINITION, "inmem", "(Tp.arr (Tp.base 0) (Tp.arr (Tp.base 0) (Tp.prop)))",
                 "(Tm.prim 1)", NULL) == MG_OK, "Mizar primitive In is selected");
    EXPECT(admit(MG_ITEM_DEFINITION, "power", "(Tp.arr (Tp.base 0) (Tp.base 0))",
                 "(Tm.prim 4)", NULL) == MG_REFUSED, "Mizar has no Power primitive");
    fresh_theory(MG_PROFILE_EGAL);
    EXPECT(admit(MG_ITEM_DEFINITION, "power", "(Tp.arr (Tp.base 0) (Tp.base 0))",
                 "(Tm.prim 4)", NULL) == MG_OK, "Egal Power primitive is selected");
    EXPECT(admit(MG_ITEM_DEFINITION, "univ", "(Tp.arr (Tp.base 0) (Tp.base 0))",
                 "(Tm.prim 6)", NULL) == MG_OK, "Egal UnivOf primitive is selected");
    EXPECT(admit(MG_ITEM_DEFINITION, "eps", "(Tp.base 0)", "(Tm.prim 0)", NULL) == MG_REFUSED,
           "Prim 0 is not a selected primitive");
    fresh_theory(MG_PROFILE_SETMM);
    EXPECT(T->prim_len == 1291u && T->prims[0] == TP("(Tp.arr (Tp.prop) (Tp.prop))"), "SetMM inventory wn");
    mg_theory_associate_parameter(T, NM("wi"), TP("(Tp.prop)"));
    EXPECT(admit(MG_ITEM_PARAMETER, "wi", "(Tp.prop)", NULL, NULL) == MG_REFUSED, "SetMM reserves wi");
    fresh_theory(MG_PROFILE_HOAS);
    EXPECT(T->prim_len == 0u, "HOAS selects no primitive through primname");
}

/* ── what may be stated, defined and proved ───────────────────────────── */

#define SET "(Tp.base 0)"
#define PROP "(Tp.prop)"
#define TO(a, b) "(Tp.arr " a " " b ")"
#define ANY_TYPE(a) "(Tp.all " a ")"
#define TYPE "(Tp.var 0)"
#define N(x) "(Tm.named \"" x "\")"
#define V(k) "(Tm.db " #k ")"
#define AP(f, x) "(Tm.app " f " " x ")"
#define LAM(a, m) "(Tm.lam " a " " m ")"
#define IMP(p, q) "(Tm.imp " p " " q ")"
#define ALL(a, p) "(Tm.all " a " " p ")"
#define AT(m, a) "(Tm.typeApp " m " " a ")"
#define TYPE_LAM(m) "(Tm.typeLam " m ")"
#define TYPE_ALL(p) "(Tm.typeAll " p ")"
#define HYP(k) "(Pf.hyp " #k ")"
#define KNOWN(x) "(Pf.known \"" x "\")"
#define ASSUME(p, d) "(Pf.proofLam " p " " d ")"
#define LET(a, d) "(Pf.termLam " a " " d ")"
#define USE(d, e) "(Pf.proofApp " d " " e ")"
#define TAKE(d, m) "(Pf.termApp " d " " m ")"

/* A proof without a claim. */
static MgStatus infer_status(const char *proof) {
    MgBudget b;
    mg_budget_init(&b, 0);
    MgCheck lazy, reference;
    mg_check_init(&lazy, mg_theory_snapshot(T), &b, NULL);
    mg_check_init(&reference, mg_theory_snapshot(T), &b, NULL);
    MgTm *prop = NULL;
    MgJudgment judgment;
    MgStatus st = mg_infer_proof_lazy(&lazy, T->store.ctx_empty, PF(proof), &prop);
    EXPECT(mg_infer_proof(&reference, T->store.ctx_empty, PF(proof), &judgment) == st,
           "both algorithms decide a proof without a claim alike");
    return st;
}

static void test_formation(void) {
    fresh_theory(MG_PROFILE_CUSTOM);
    parameter("s", SET);
    parameter("P", PROP);
    parameter("F", TO(SET, SET));
    parameter("G", TO(SET, TO(SET, SET)));
    EXPECT(admit(MG_ITEM_PARAMETER, "P", PROP, NULL, NULL) == MG_REFUSED, "a parameter's name is taken");

    /* Not statements, whoever states them. A proof fits the normal form of
     * the second and the third. */
#define FALSE_FOR_ALL_TYPES TYPE_ALL(ALL(PROP, V(0)))
    static const struct { const char *prop, *proof, *label; } no_statement[] = {
        {N("s"), KNOWN("s"), "a set is not a statement"},
        {AP(LAM(PROP, IMP(N("P"), N("P"))), N("s")), ASSUME(N("P"), HYP(0)),
         "a statement with an ill-typed redex is refused"},
        {IMP(FALSE_FOR_ALL_TYPES, FALSE_FOR_ALL_TYPES), ASSUME(FALSE_FOR_ALL_TYPES, HYP(0)),
         "type quantifiers stand only in front of a statement"},
        {V(0), HYP(0), "a statement has no loose variable"},
    };
    for (size_t i = 0; i < sizeof no_statement / sizeof *no_statement; ++i) {
        const char *prop = no_statement[i].prop, *label = no_statement[i].label;
        EXPECT(mg_theory_associate_known(T, NM(label), TM(prop)) == MG_OK, "select the axiom");
        EXPECT(admit(MG_ITEM_KNOWN, label, NULL, prop, NULL) == MG_REFUSED, label);
        EXPECT(admit(MG_ITEM_HOLE, label, NULL, prop, NULL) == MG_REFUSED, label);
        EXPECT(admit(MG_ITEM_CONJECTURE, NULL, NULL, prop, NULL) == MG_REFUSED, label);
        EXPECT(admit(MG_ITEM_THEOREM, label, NULL, prop, no_statement[i].proof) == MG_REFUSED, label);
    }

    EXPECT(admit(MG_ITEM_DEFINITION, "id", ANY_TYPE(TO(TYPE, TYPE)), TYPE_LAM(LAM(TYPE, V(0))), NULL) == MG_OK,
           "the polymorphic identity");
    static const struct { const char *type, *body; MgStatus status; const char *label; } definitions[] = {
        {TO(SET, SET), LAM(SET, AP(N("F"), V(0))), MG_REFUSED, "x. F x is not normal"},
        {TO(SET, SET), LAM(SET, AP(AP(N("G"), V(0)), V(0))), MG_OK, "x. G x x is normal"},
        {TO(TO(SET, SET), TO(SET, SET)), LAM(TO(SET, SET), LAM(SET, AP(V(1), V(0)))), MG_REFUSED,
         "f x. f x is not normal"},
        {TO(TO(SET, TO(SET, SET)), TO(SET, SET)), LAM(TO(SET, TO(SET, SET)), LAM(SET, AP(AP(V(1), V(0)), V(0)))),
         MG_OK, "g x. g x x is normal"},
        {ANY_TYPE(TO(TYPE, TYPE)), TYPE_LAM(AT(N("id"), TYPE)), MG_REFUSED, "a. id [a] is not normal"},
        {SET, AP(LAM(SET, V(0)), N("s")), MG_REFUSED, "(x. x) s is not normal"},
        {PROP, V(0), MG_REFUSED, "a definition has no loose variable"},
    };
    for (size_t i = 0; i < sizeof definitions / sizeof *definitions; ++i)
        EXPECT(admit(MG_ITEM_DEFINITION, definitions[i].label, definitions[i].type, definitions[i].body, NULL) ==
               definitions[i].status, definitions[i].label);
    MgBudget b;
    mg_budget_init(&b, 0);
    MgCheck c;
    mg_check_init(&c, mg_theory_snapshot(T), &b, NULL);
    EXPECT(!mg_infer(&c, 0, NULL, TM(LAM(ANY_TYPE(PROP), AT(V(0), SET)))) && c.status == MG_REFUSED,
           "a bound variable has no polymorphic type");

    /* A proof may contain redexes. Their parts are checked all the same. */
#define IMPLIES_ITSELF LET(PROP, ASSUME(V(0), HYP(0)))
    EXPECT(check_proof("(Pf.typeApp (Pf.typeLam " LET(TYPE, IMPLIES_ITSELF) ") " SET ")",
                       ALL(SET, ALL(PROP, IMP(V(0), V(0)))), 0) == MG_OK, "a proof for all types, taken at one");
    EXPECT(infer_status(TAKE(IMPLIES_ITSELF, N("P"))) == MG_OK, "a proof for all propositions, taken at one");
    EXPECT(infer_status(TAKE(IMPLIES_ITSELF, N("s"))) == MG_REFUSED, "a set in the place of a proposition");
    EXPECT(infer_status(ASSUME(FALSE_FOR_ALL_TYPES, HYP(0))) == MG_REFUSED,
           "a hypothesis does not begin with a type quantifier");
}

/* An axiom proves the statements that it converts to, whatever binders are
 * around the difference, and no others. */
static void test_claims_up_to_conversion(void) {
    fresh_theory(MG_PROFILE_CUSTOM);
    parameter("P", PROP);
    parameter("Q", PROP);
    parameter("g", TO(PROP, PROP));
    parameter("two", TO(PROP, TO(PROP, PROP)));
    parameter("holds", TO(TO(PROP, PROP), PROP));
    EXPECT(admit(MG_ITEM_DEFINITION, "P-always", TO(PROP, TO(PROP, PROP)), LAM(PROP, LAM(PROP, N("P"))), NULL) == MG_OK,
           "a function that drops both arguments");
    EXPECT(admit(MG_ITEM_DEFINITION, "self", TO(PROP, PROP), LAM(PROP, IMP(V(0), V(0))), NULL) == MG_OK,
           "a function to implications");
#define SAME(p) AP(LAM(PROP, V(0)), p)
    static const struct { const char *axiom, *claim; MgStatus status; const char *label; } claims[] = {
        {ALL(PROP, V(0)), ALL(PROP, SAME(V(0))), MG_OK, "a redex below a term binder"},
        {ALL(PROP, V(0)), ALL(PROP, SAME(N("P"))), MG_REFUSED, "another redex below a term binder"},
        {TYPE_ALL(N("P")), TYPE_ALL(AT(TYPE_LAM(N("P")), TYPE)), MG_OK, "a redex below a type binder"},
        {TYPE_ALL(N("P")), TYPE_ALL(AT(TYPE_LAM(N("Q")), TYPE)), MG_REFUSED, "another redex below a type binder"},
        {AP(AP(N("P-always"), SAME(N("P"))), N("P")), AP(AP(N("P-always"), N("P")), N("Q")), MG_OK,
         "arguments that differ and are dropped"},
        {AP(AP(N("two"), SAME(N("P"))), N("P")), AP(AP(N("two"), N("P")), N("Q")), MG_REFUSED,
         "arguments that differ"},
        {AP(N("holds"), LAM(PROP, AP(N("g"), V(0)))), AP(N("holds"), N("g")), MG_OK, "an argument up to eta"},
        {AP(N("holds"), LAM(PROP, AP(AP(N("two"), V(0)), V(0)))), AP(N("holds"), N("g")), MG_REFUSED,
         "another function as the argument"},
    };
    for (size_t i = 0; i < sizeof claims / sizeof *claims; ++i) {
        char axiom[64], proof[96];
        snprintf(axiom, sizeof axiom, "axiom %zu", i);
        snprintf(proof, sizeof proof, "(Pf.known \"%s\")", axiom);
        mg_theory_associate_known(T, NM(axiom), TM(claims[i].axiom));
        EXPECT(admit(MG_ITEM_KNOWN, axiom, NULL, claims[i].axiom, NULL) == MG_OK, "admit the axiom");
        EXPECT(check_proof(proof, claims[i].claim, 0) == claims[i].status, claims[i].label);
    }

    /* A defined head is unfolded to find the premise of an implication, in a
     * closed proof and below binders. */
    static const char *const axioms[][2] = {
        {"p", N("P")}, {"q", N("Q")}, {"self p", AP(N("self"), N("P"))}, {"self all", ALL(PROP, AP(N("self"), V(0)))},
        {"p redex", SAME(N("P"))},
    };
    for (size_t i = 0; i < sizeof axioms / sizeof *axioms; ++i) {
        mg_theory_associate_known(T, NM(axioms[i][0]), TM(axioms[i][1]));
        EXPECT(admit(MG_ITEM_KNOWN, axioms[i][0], NULL, axioms[i][1], NULL) == MG_OK, axioms[i][0]);
    }
    EXPECT(check_proof(USE(KNOWN("self p"), KNOWN("p")), N("P"), 0) == MG_OK, "the premise of a defined implication");
    EXPECT(check_proof(USE(KNOWN("self p"), KNOWN("q")), N("P"), 0) == MG_REFUSED,
           "another premise of a defined implication");
    EXPECT(check_proof(LET(PROP, ASSUME(SAME(V(0)), USE(TAKE(KNOWN("self all"), V(0)), HYP(0)))),
                       ALL(PROP, IMP(SAME(V(0)), V(0))), 0) == MG_OK, "a defined implication below binders");
    /* One comparison, needed below binders of two types. */
#define FROM_IMPLICATION(a) LET(a, ASSUME(IMP(N("P"), N("P")), USE(HYP(0), KNOWN("p redex"))))
#define IMPLICATION_GIVES(a) ALL(a, IMP(IMP(N("P"), N("P")), N("P")))
    EXPECT(check_proof(FROM_IMPLICATION(PROP), IMPLICATION_GIVES(PROP), 0) == MG_OK &&
           check_proof(FROM_IMPLICATION(TO(PROP, PROP)), IMPLICATION_GIVES(TO(PROP, PROP)), 0) == MG_OK,
           "one comparison in two contexts");
}

/* ── budgets: exhaustion is not refusal; retrying succeeds ────────────── */
static void test_budget(void) {
    fresh_theory(MG_PROFILE_CUSTOM);
    parameter("p", "(Tp.prop)");
    EXPECT(admit(MG_ITEM_DEFINITION, "alias", "(Tp.prop)", "(Tm.named \"p\")", NULL) == MG_OK, "alias");
    mg_theory_associate_known(T, NM("proof"), TM("(Tm.named \"alias\")"));
    EXPECT(admit(MG_ITEM_KNOWN, "proof", NULL, "(Tm.named \"alias\")", NULL) == MG_OK, "known alias");
    MgCtx *e = T->store.ctx_empty;
    MgWitness w = {.rule = MG_RULE_KNOWN, .name = NM("proof")};
    MgJudgment claim = {e, TM("(Tm.named \"p\")")}, prem[2];
    uint32_t n;
    MgBudget b; mg_budget_init(&b, 1);
    MgCheck c; mg_check_init(&c, mg_theory_snapshot(T), &b, NULL);
    EXPECT(mg_requirements(&c, &w, claim, prem, &n) == MG_EXHAUSTED,
           "insufficient_conversion_fuel_is_exhaustion");
    mg_budget_init(&b, 0);
    mg_check_init(&c, mg_theory_snapshot(T), &b, NULL);
    EXPECT(mg_requirements(&c, &w, claim, prem, &n) == MG_OK && n == 0u,
           "retry_preserves_request_and_accepts");
    MgJudgment other = {e, TM("(Tm.prim 0)")};
    mg_check_init(&c, mg_theory_snapshot(T), &b, NULL);
    EXPECT(mg_requirements(&c, &w, other, prem, &n) == MG_REFUSED, "changing_claim_is_refusal");
    w.name = NM("missing");
    mg_check_init(&c, mg_theory_snapshot(T), &b, NULL);
    EXPECT(mg_requirements(&c, &w, claim, prem, &n) == MG_REFUSED, "missing_known_is_refusal");
    /* An Omega-like hypothesis: normalization diverges; a budget stops it
     * as exhaustion, never as refusal. */
    const char *om = "(Tm.app (Tm.lam (Tp.prop) (Tm.app (Tm.db 0) (Tm.db 0))) "
                     "(Tm.lam (Tp.prop) (Tm.app (Tm.db 0) (Tm.db 0))))";
    char hyp[512];
    snprintf(hyp, sizeof hyp, "(Tm.all (Tp.prop) %s)", om);
    MgCtx *ch = ctx_of(0, NULL, 0, (const char *[]){hyp}, 1);
    MgWitness wh = {.rule = MG_RULE_HYP, .index = 0};
    MgJudgment jh, out;
    step(&wh, ch, NULL, 0, &jh, 0);
    MgWitness wa = {.rule = MG_RULE_TERM_APP, .arg = TM("(Tm.named \"p\")")};
    EXPECT(step(&wa, NULL, &jh, 1, &out, 5000) == MG_EXHAUSTED, "diverging normalization exhausts");
}

/* ── theorems, reuse, polymorphic schema, withdrawal, footprints ──────── */
static void test_theorems(void) {
    fresh_theory(MG_PROFILE_EGAL);
    /* The polymorphic predicate-identity schema and a base-type instance. */
    const char *schema = "(Tm.typeAll (Tm.all (Tp.arr (Tp.var 0) (Tp.prop)) (Tm.imp "
        "(Tm.all (Tp.var 0) (Tm.app (Tm.db 1) (Tm.db 0))) "
        "(Tm.all (Tp.var 0) (Tm.app (Tm.db 1) (Tm.db 0))))))";
    const char *proof = "(Pf.typeLam (Pf.termLam (Tp.arr (Tp.var 0) (Tp.prop)) "
        "(Pf.proofLam (Tm.all (Tp.var 0) (Tm.app (Tm.db 0) (Tm.db 0))) (Pf.hyp 0))))";
    EXPECT(admit(MG_ITEM_THEOREM, "pred_id", NULL, schema, proof) == MG_REFUSED,
           "schema with a mis-scoped hypothesis refused");
    const char *proof_ok = "(Pf.typeLam (Pf.termLam (Tp.arr (Tp.var 0) (Tp.prop)) "
        "(Pf.proofLam (Tm.all (Tp.var 0) (Tm.app (Tm.db 1) (Tm.db 0))) (Pf.hyp 0))))";
    EXPECT(admit(MG_ITEM_THEOREM, "pred_id", NULL, schema, proof_ok) == MG_OK,
           "polymorphic predicate-identity schema published");
    const char *inst = "(Tm.all (Tp.arr (Tp.base 0) (Tp.prop)) (Tm.imp "
        "(Tm.all (Tp.base 0) (Tm.app (Tm.db 1) (Tm.db 0))) "
        "(Tm.all (Tp.base 0) (Tm.app (Tm.db 1) (Tm.db 0)))))";
    EXPECT(admit(MG_ITEM_THEOREM, "pred_id_set", NULL, inst,
                 "(Pf.typeApp (Pf.known \"pred_id\") (Tp.base 0))") == MG_OK,
           "base-type instance published from the schema");
    EXPECT(admit(MG_ITEM_THEOREM, "pred_id_prop", NULL, inst,
                 "(Pf.typeApp (Pf.known \"pred_id\") (Tp.prop))") == MG_REFUSED,
           "instance at another type does not prove the base-type statement");
    EXPECT(admit(MG_ITEM_THEOREM, "gpa", NULL, inst, "(Pf.gpa \"auto\")") == MG_REFUSED,
           "automation placeholder refused");

    /* Withdrawal cascades to dependents; unrelated declarations stay. */
    fresh_theory(MG_PROFILE_EGAL);
    parameter("A", "(Tp.prop)");
    parameter("B", "(Tp.prop)");
    mg_theory_associate_known(T, NM("hA"), TM("(Tm.named \"A\")"));
    EXPECT(admit(MG_ITEM_KNOWN, "hA", NULL, "(Tm.named \"A\")", NULL) == MG_OK, "assume A");
    EXPECT(admit(MG_ITEM_THEOREM, "useA", NULL, "(Tm.imp (Tm.named \"B\") (Tm.named \"A\"))",
                 "(Pf.proofLam (Tm.named \"B\") (Pf.known \"hA\"))") == MG_OK, "derive B -> A from hA");
    EXPECT(admit(MG_ITEM_THEOREM, "idB", NULL, "(Tm.imp (Tm.named \"B\") (Tm.named \"B\"))",
                 "(Pf.proofLam (Tm.named \"B\") (Pf.hyp 0))") == MG_OK, "unrelated theorem");
    MgEnv before = mg_theory_snapshot(T);
    MgFootprint f; mg_footprint_init(&f);
    mg_footprint_add(&f, NM("useA"), MG_NS_KNOWN);
    MgFootprint g; mg_footprint_init(&g);
    mg_footprint_add(&g, NM("idB"), MG_NS_KNOWN);
    parameter("C", "(Tp.prop)");
    EXPECT(mg_footprint_revalidate(&f, before, mg_theory_snapshot(T)),
           "unrelated extension preserves a footprint");
    EXPECT(mg_theory_withdraw(T, NM("hA"), MG_NS_KNOWN) == MG_OK, "withdraw hA");
    MgEnv after = mg_theory_snapshot(T);
    EXPECT(!mg_env_lookup_quiet(after, NM("useA"), MG_NS_KNOWN), "dependent theorem withdrawn with its axiom");
    EXPECT(mg_env_lookup_quiet(after, NM("idB"), MG_NS_KNOWN) != NULL, "independent theorem stays");
    EXPECT(mg_env_lookup_quiet(before, NM("useA"), MG_NS_KNOWN) != NULL, "old snapshot still sees it");
    EXPECT(!mg_footprint_revalidate(&f, before, after), "withdrawn dependency fails revalidation");
    EXPECT(mg_footprint_revalidate(&g, before, after), "unaffected footprint revalidates");
    EXPECT(admit(MG_ITEM_KNOWN, "hA", NULL, "(Tm.named \"A\")", NULL) == MG_REFUSED,
           "a withdrawn name is never reused");
    mg_footprint_free(&f);
    mg_footprint_free(&g);
    /* Formerly absent, newly present: a footprint with an absent name. */
    MgFootprint h; mg_footprint_init(&h);
    mg_footprint_add(&h, NM("later"), MG_NS_TERM);
    MgEnv absent = mg_theory_snapshot(T);
    parameter("later", "(Tp.prop)");
    EXPECT(!mg_footprint_revalidate(&h, absent, mg_theory_snapshot(T)),
           "a newly present formerly absent name invalidates");
    mg_footprint_free(&h);
}

/* ── content identities: upstream test vectors ────────────────────────── */

/* The HF/Egal logical definitions and their identities as hard-coded by
 * upstream megalodon (src/megalodon.ml th0skip, src/syntax.ml pfghfprim);
 * the bodies are the -sexprinfo export of the Egal preamble. */
#define H_FALSE "5bf697cb0d1cdefbe881504469f6c48cc388994115b82514dfc4fb5e67ac1a87"
#define H_AND "87fba1d2da67f06ec37e7ab47c3ef935ef8137209b42e40205afb5afd835b738"
static void test_identities(void) {
    fresh_theory(MG_PROFILE_EGAL);
    uint8_t d[32];
    MgHash h;
    char hex[65];
    mg_sha256("abc", 3, d);
    memcpy(h.b, d, 32);
    mg_hash_hex(&h, hex);
    EXPECT(strcmp(hex, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") == 0,
           "SHA-256 known answer (abc)");
    mg_sha256("", 0, d);
    memcpy(h.b, d, 32);
    mg_hash_hex(&h, hex);
    EXPECT(strcmp(hex, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855") == 0,
           "SHA-256 known answer (empty)");
    /* two blocks and a partial third, through the processor's extensions
     * where it has them */
    mg_sha256("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq", 56, d);
    memcpy(h.b, d, 32);
    mg_hash_hex(&h, hex);
    EXPECT(strcmp(hex, "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1") == 0,
           "SHA-256 known answer (two blocks)");
    EXPECT(mg_sha256_selftest(), "SHA-256 extensions equal the portable compression");
    static const struct { const char *name, *hash, *body; } vectors[] = {
        {"True", "5867641425602c707eaecd5be95229f6fd709c9b58d50af108dfe27cb49ac069",
         "(Tm.all (Tp.prop) (Tm.imp (Tm.db 0) (Tm.db 0)))"},
        {"False", H_FALSE, "(Tm.all (Tp.prop) (Tm.db 0))"},
        {"not", "058f630dd89cad5a22daa56e097e3bdf85ce16ebd3dbf7994e404e2a98800f7f",
         "(Tm.lam (Tp.prop) (Tm.imp (Tm.db 0) (Tm.named \"" H_FALSE "\")))"},
        {"and", H_AND,
         "(Tm.lam (Tp.prop) (Tm.lam (Tp.prop) (Tm.all (Tp.prop) (Tm.imp (Tm.imp (Tm.db 2) "
         "(Tm.imp (Tm.db 1) (Tm.db 0))) (Tm.db 0)))))"},
        {"or", "cfe97741543f37f0262568fe55abbab5772999079ff734a49f37ed123e4363d7",
         "(Tm.lam (Tp.prop) (Tm.lam (Tp.prop) (Tm.all (Tp.prop) (Tm.imp (Tm.imp (Tm.db 2) (Tm.db 0)) "
         "(Tm.imp (Tm.imp (Tm.db 1) (Tm.db 0)) (Tm.db 0))))))"},
        {"iff", "9c60bab687728bc4482e12da2b08b8dbc10f5d71f5cab91acec3c00a79b335a3",
         "(Tm.lam (Tp.prop) (Tm.lam (Tp.prop) (Tm.app (Tm.app (Tm.named \"" H_AND "\") "
         "(Tm.imp (Tm.db 1) (Tm.db 0))) (Tm.imp (Tm.db 0) (Tm.db 1)))))"},
    };
    for (size_t i = 0; i < sizeof vectors / sizeof vectors[0]; ++i) {
        MgBudget b;
        mg_budget_init(&b, 0);
        MgCheck c;
        mg_check_init(&c, mg_theory_snapshot(T), &b, NULL);
        MgHash id;
        bool ok = mg_hash_identity(&c, TM(vectors[i].body), 0, true, &id) == MG_OK;
        if (ok)
            mg_hash_hex(&id, hex);
        EXPECT(ok && strcmp(hex, vectors[i].hash) == 0, vectors[i].name);
    }
    /* a one-bit change of the body changes the identity */
    MgBudget b;
    mg_budget_init(&b, 0);
    MgCheck c;
    mg_check_init(&c, mg_theory_snapshot(T), &b, NULL);
    MgHash id;
    EXPECT(mg_hash_identity(&c, TM("(Tm.all (Tp.prop) (Tm.imp (Tm.db 0) (Tm.db 1)))"), 0, true, &id) != MG_OK ||
           (mg_hash_hex(&id, hex), strcmp(hex, vectors[0].hash) != 0), "a different body, a different identity");

    /* A parameter named by a content identity is realized by the body that
     * identity names; its own name has that identity too, and as a body it
     * would unfold to the parameter again. */
    fresh_theory(MG_PROFILE_EGAL);
    mg_theory_associate_parameter(T, NM(H_FALSE), TP("(Tp.prop)"));
    EXPECT(admit(MG_ITEM_PARAMETER, H_FALSE, "(Tp.prop)", NULL, NULL) == MG_OK,
           "content-named parameter admitted");
    EXPECT(admit(MG_ITEM_DEFINITION, H_FALSE, "(Tp.prop)", "(Tm.named \"" H_FALSE "\")", NULL) ==
               MG_REFUSED,
           "a parameter is not realized by its own name");
    EXPECT(admit(MG_ITEM_DEFINITION, H_FALSE, "(Tp.prop)", "(Tm.all (Tp.prop) (Tm.db 0))", NULL) ==
               MG_OK,
           "a parameter is realized by the body its name identifies");
    MgCheck after;
    mg_check_init(&after, mg_theory_snapshot(T), &b, NULL);
    EXPECT(mg_env_lookup(&after, NM(H_FALSE), MG_NS_TERM) &&
               mg_env_lookup(&after, NM(H_FALSE), MG_NS_TERM)->def ==
                   TM("(Tm.all (Tp.prop) (Tm.db 0))"),
           "the realization unfolds to its body");
}

/* ── cyclic-realization refusal & acyclic-realization acceptance ───────── */

static void test_realization_acyclicity(void) {
    static const char *const H_D1 =
        "0000000000000000000000000000000000000000000000000000000000000001";
    static const char *const H_D2 =
        "0000000000000000000000000000000000000000000000000000000000000002";
    static const char *const H_D3 =
        "0000000000000000000000000000000000000000000000000000000000000003";
    static const char *const H_X_CYC2 =
        "6b62c2316e10a70f36f85da71991015046f37e7702ecfdef3a5b166bbd659fab";
    static const char *const H_Y =
        "0000000000000000000000000000000000000000000000000000000000000010";
    static const char *const H_D_ACYC =
        "0000000000000000000000000000000000000000000000000000000000000011";
    static const char *const FALSE_TM = "(Tm.all (Tp.prop) (Tm.db 0))";

    /* Precompute content identities for the longer cycle and acyclic controls. */
    char h_x_cyc4[65], h_x_acyc[65];
    char body_cyc2[256], body_cyc4[256], body_acyc[256];
    snprintf(body_cyc2, sizeof body_cyc2, "(Tm.imp (Tm.named \"%s\") %s)", H_D1, FALSE_TM);
    snprintf(body_cyc4, sizeof body_cyc4, "(Tm.imp (Tm.named \"%s\") %s)", H_D3, FALSE_TM);
    snprintf(body_acyc, sizeof body_acyc, "(Tm.imp (Tm.named \"%s\") %s)", H_Y, FALSE_TM);
    {
        fresh_theory(MG_PROFILE_EGAL);
        MgBudget b;
        mg_budget_init(&b, 0);
        MgCheck c;
        mg_check_init(&c, mg_theory_snapshot(T), &b, NULL);
        MgHash h2, h4, ha;
        char hex2[65];
        EXPECT(mg_hash_identity(&c, TM(body_cyc2), 0, true, &h2) == MG_OK &&
                   (mg_hash_hex(&h2, hex2), strcmp(hex2, H_X_CYC2) == 0),
               "two-definition cycle content hash matches fixture");
        EXPECT(mg_hash_identity(&c, TM(body_cyc4), 0, true, &h4) == MG_OK,
               "longer-cycle content hash computed");
        mg_hash_hex(&h4, h_x_cyc4);
        EXPECT(mg_hash_identity(&c, TM(body_acyc), 0, true, &ha) == MG_OK,
               "acyclic-realization content hash computed");
        mg_hash_hex(&ha, h_x_acyc);
    }

    char curry_pf[512];
    snprintf(curry_pf, sizeof curry_pf,
             "(Pf.proofApp (Pf.proofLam (Tm.named \"%s\") (Pf.proofApp (Pf.hyp 0) (Pf.hyp 0))) "
             "(Pf.proofLam (Tm.named \"%s\") (Pf.proofApp (Pf.hyp 0) (Pf.hyp 0))))",
             H_X_CYC2, H_D1);

    char cycle_lib[2048];
    snprintf(cycle_lib, sizeof cycle_lib,
             "(Megalodon.library (format 1) (profile \"Egal\") (label \"native\"))\n"
             "(Megalodon.parameter \"%s\" (Tp.prop))\n"
             "(Megalodon.definition \"%s\" (Tp.prop) (Tm.named \"%s\"))\n"
             "(Megalodon.definition \"%s\" (Tp.prop) %s)\n"
             "(Megalodon.theorem \"everything\" %s (tree %s))\n",
             H_X_CYC2, H_D1, H_X_CYC2, H_X_CYC2, body_cyc2, FALSE_TM, curry_pf);

    /* Control 1: two-definition realization cycle refused. */
    fresh_theory(MG_PROFILE_EGAL);
    mg_theory_associate_parameter(T, NM(H_X_CYC2), TP("(Tp.prop)"));
    EXPECT(admit(MG_ITEM_PARAMETER, H_X_CYC2, "(Tp.prop)", NULL, NULL) == MG_OK,
           "cyc2: param X admitted");
    char ref_x2[128];
    snprintf(ref_x2, sizeof ref_x2, "(Tm.named \"%s\")", H_X_CYC2);
    EXPECT(admit(MG_ITEM_DEFINITION, H_D1, "(Tp.prop)", ref_x2, NULL) == MG_OK,
           "cyc2: def D := X admitted");
    EXPECT(admit(MG_ITEM_DEFINITION, H_X_CYC2, "(Tp.prop)", body_cyc2, NULL) == MG_REFUSED,
           "cyc2: cyclic realization X := (D -> False) refused");
    EXPECT(admit(MG_ITEM_THEOREM, "everything", NULL, FALSE_TM, curry_pf) == MG_REFUSED,
           "cyc2: Curry proof of False refused");

    /* Control 2: longer realization cycle (D1->X, D2->D1, D3->D2, X->D3->False) refused. */
    fresh_theory(MG_PROFILE_EGAL);
    mg_theory_associate_parameter(T, NM(h_x_cyc4), TP("(Tp.prop)"));
    EXPECT(admit(MG_ITEM_PARAMETER, h_x_cyc4, "(Tp.prop)", NULL, NULL) == MG_OK,
           "cyc4: param X admitted");
    char ref_x4[128], ref_d1[128], ref_d2[128];
    snprintf(ref_x4, sizeof ref_x4, "(Tm.named \"%s\")", h_x_cyc4);
    snprintf(ref_d1, sizeof ref_d1, "(Tm.named \"%s\")", H_D1);
    snprintf(ref_d2, sizeof ref_d2, "(Tm.named \"%s\")", H_D2);
    EXPECT(admit(MG_ITEM_DEFINITION, H_D1, "(Tp.prop)", ref_x4, NULL) == MG_OK,
           "cyc4: def D1 := X admitted");
    EXPECT(admit(MG_ITEM_DEFINITION, H_D2, "(Tp.prop)", ref_d1, NULL) == MG_OK,
           "cyc4: def D2 := D1 admitted");
    EXPECT(admit(MG_ITEM_DEFINITION, H_D3, "(Tp.prop)", ref_d2, NULL) == MG_OK,
           "cyc4: def D3 := D2 admitted");
    EXPECT(admit(MG_ITEM_DEFINITION, h_x_cyc4, "(Tp.prop)", body_cyc4, NULL) == MG_REFUSED,
           "cyc4: 4-definition cyclic realization X := (D3 -> False) refused");

    /* Control 3: saved-theory route (mg_library_load) refused. */
    fresh_theory(MG_PROFILE_EGAL);
    MgImportPolicy pol = {0};
    MgBudget b;
    mg_budget_init(&b, 0);
    MgImportReport rep;
    MgStatus lst = mg_library_load(T, cycle_lib, strlen(cycle_lib),
                                   "cycle.mglib", &pol, &b, &rep);
    EXPECT(lst == MG_REFUSED && rep.stopped && rep.theorems == 0u,
           "saved-theory cyclic realization refused");
    EXPECT(mg_env_lookup_quiet(mg_theory_snapshot(T), NM("everything"), MG_NS_KNOWN) == NULL,
           "saved-theory False theorem not admitted");

    /* Control 4: legitimate acyclic realization of a parameter already mentioned
     * by an earlier definition accepted, and conversion works in both lazy and
     * reference modes. */
    fresh_theory(MG_PROFILE_EGAL);
    mg_theory_associate_parameter(T, NM(H_Y), TP("(Tp.prop)"));
    mg_theory_associate_parameter(T, NM(h_x_acyc), TP("(Tp.prop)"));
    EXPECT(admit(MG_ITEM_PARAMETER, H_Y, "(Tp.prop)", NULL, NULL) == MG_OK,
           "acyc: param Y admitted");
    EXPECT(admit(MG_ITEM_PARAMETER, h_x_acyc, "(Tp.prop)", NULL, NULL) == MG_OK,
           "acyc: param X admitted");
    char ref_xa[128], claim_lr[512], claim_rl[512], pf_lr[256], pf_rl[512];
    snprintf(ref_xa, sizeof ref_xa, "(Tm.named \"%s\")", h_x_acyc);
    EXPECT(admit(MG_ITEM_DEFINITION, H_D_ACYC, "(Tp.prop)", ref_xa, NULL) == MG_OK,
           "acyc: earlier def D := X admitted");
    snprintf(claim_lr, sizeof claim_lr, "(Tm.imp (Tm.named \"%s\") %s)", H_D_ACYC, body_acyc);
    snprintf(claim_rl, sizeof claim_rl, "(Tm.imp %s (Tm.named \"%s\"))", body_acyc, H_D_ACYC);
    snprintf(pf_lr, sizeof pf_lr, "(Pf.proofLam (Tm.named \"%s\") (Pf.hyp 0))", H_D_ACYC);
    snprintf(pf_rl, sizeof pf_rl, "(Pf.proofLam %s (Pf.hyp 0))", body_acyc);
    EXPECT(admit(MG_ITEM_THEOREM, "D_to_body", NULL, claim_lr, pf_lr) == MG_REFUSED,
           "acyc: before the realization, D is not (Y -> False)");
    EXPECT(admit(MG_ITEM_DEFINITION, h_x_acyc, "(Tp.prop)", body_acyc, NULL) == MG_OK,
           "acyc: acyclic realization X := (Y -> False) accepted");
    EXPECT(admit(MG_ITEM_THEOREM, "D_to_body", NULL, claim_lr, pf_lr) == MG_OK,
           "acyc: D -> (Y -> False) checked lazily");
    EXPECT(admit(MG_ITEM_THEOREM, "body_to_D", NULL, claim_rl, pf_rl) == MG_OK,
           "acyc: (Y -> False) -> D checked lazily");
    T->reference_conversion = true;
    EXPECT(admit(MG_ITEM_THEOREM, "D_to_body_ref", NULL, claim_lr, pf_lr) == MG_OK,
           "acyc: D -> (Y -> False) checked in reference mode");
}

/* ── hole-hypothesis semantics, fill-hole upgrade, cyclic-fill refusal ─── */

static bool elab_string_doc(MgElab *e, const char *doc) {
    mg_elab_begin_file(e, false);
    MgSource *src = mg_source_new(doc, strlen(doc));
    if (!src)
        return false;
    const MgSourceItem *it = NULL;
    int r;
    bool ok = true;
    while ((r = mg_source_next(src, &it)) == 1) {
        if (mg_elab_item(e, it) != 0) {
            ok = false;
            break;
        }
    }
    if (r < 0)
        ok = false;
    mg_source_free(src);
    return ok;
}

/* Write FORMAT for each number from 0 below COUNT. */
static size_t write_each(char *at, size_t room, const char *format, int count) {
    size_t n = 0;
    for (int i = 0; i < count; ++i)
        n += (size_t)snprintf(at + n, room - n, format, i);
    return n;
}

/* The work of filling a hole below a chain of theorems, each citing the one before.
 * The number of premises P tells their statements apart. */
static uint64_t work_of_fill(int dependents) {
    static char doc[32768];
    char sum[256];
    size_t n = 0;
    for (int i = 0; i <= dependents; ++i) {
        n += (size_t)snprintf(doc + n, sizeof doc - n, "Theorem T%d : forall P:prop, ", i);
        n += write_each(doc + n, sizeof doc - n, "P -> ", i + 1);
        n += (size_t)snprintf(doc + n, sizeof doc - n, "P.\nlet P. assume");
        n += write_each(doc + n, sizeof doc - n, " H%d", i + 1);
        n += i ? (size_t)snprintf(doc + n, sizeof doc - n, ". exact T%d P", i - 1)
               : (size_t)snprintf(doc + n, sizeof doc - n, ". admit");
        n += write_each(doc + n, sizeof doc - n, " H%d", i);
        n += (size_t)snprintf(doc + n, sizeof doc - n, ".\nQed.\n");
    }
    MgLedger *ledger = mg_ledger_new();
    MgElabOptions opt = {.theory = MG_PROFILE_EGAL, .kernel = true, .ledger = ledger};
    MgElab *e = mg_elab_new(&opt);
    MgBudget b;
    mg_budget_init(&b, 0);
    bool chain = e && elab_string_doc(e, doc) && mg_elab_finish(e, sum, sizeof sum) == MG_OK &&
                 mg_ledger_len(ledger) == (uint32_t)dependents + 1u;
    EXPECT(chain, "a chain of theorems above a hole");
    if (chain) {
        MgTheory *t = mg_elab_theory(e);
        MgPf *proof = mg_pf_tlam(&t->store, mg_tp_prop(&t->store),
                                 mg_pf_plam(&t->store, mg_tm_db(&t->store, 0u), mg_pf_hyp(&t->store, 0u)));
        EXPECT(mg_ledger_fill_hole(t, ledger, &b, "T0.hole.0", proof) == MG_OK, "fill the hole of the chain");
        MgLedgerEntry last;
        mg_ledger_get(ledger, (uint32_t)dependents, &last);
        EXPECT(last.verdict == MG_VERDICT_CHECKED, "the fill reaches the last theorem of the chain");
    }
    mg_elab_free(e);
    mg_ledger_free(ledger);
    return b.work_used;
}

static void test_holes(void) {
    /* Part 1: hole admission, refusal of a planted error, transitive
     * dependencies, and refusal of a cyclic fill. */
    fresh_theory(MG_PROFILE_CUSTOM);

    mg_theory_associate_parameter(T, NM("A"), TP("(Tp.prop)"));
    mg_theory_associate_parameter(T, NM("B"), TP("(Tp.prop)"));
    mg_theory_associate_parameter(T, NM("C"), TP("(Tp.prop)"));
    mg_theory_associate_parameter(T, NM("x"), TP("(Tp.base 0)"));
    EXPECT(admit(MG_ITEM_PARAMETER, "A", "(Tp.prop)", NULL, NULL) == MG_OK, "hole param A");
    EXPECT(admit(MG_ITEM_PARAMETER, "B", "(Tp.prop)", NULL, NULL) == MG_OK, "hole param B");
    EXPECT(admit(MG_ITEM_PARAMETER, "C", "(Tp.prop)", NULL, NULL) == MG_OK, "hole param C");
    EXPECT(admit(MG_ITEM_PARAMETER, "x", "(Tp.base 0)", NULL, NULL) == MG_OK, "hole param x");

    /* Control 1: thy.admit-hole type-checks the closed statement. */
    EXPECT(admit(MG_ITEM_HOLE, "H_bad_open", NULL, "(Tm.db 0)", NULL) == MG_REFUSED,
           "hole with free db refused");
    EXPECT(admit(MG_ITEM_HOLE, "H_bad_type", NULL, "(Tm.named \"x\")", NULL) == MG_REFUSED,
           "hole with non-prop statement refused");
    EXPECT(admit(MG_ITEM_HOLE, "H_bad_prot", NULL, "(Tm.typeLam (Tm.db 0))", NULL) == MG_MALFORMED,
           "unprotected hole refused as malformed");
    EXPECT(admit(MG_ITEM_HOLE, "H_ab", NULL, "(Tm.imp (Tm.named \"A\") (Tm.named \"B\"))", NULL) == MG_OK,
           "well-typed closed hole admitted");
    EXPECT(admit(MG_ITEM_HOLE, "H_ab", NULL, "(Tm.imp (Tm.named \"A\") (Tm.named \"B\"))", NULL) == MG_REFUSED,
           "duplicate hole name refused");

    /* Control 2 (KEY CONTROL): planted error outside a hole in a proof containing a hole. */
    const char *goal_abc = "(Tm.imp (Tm.named \"A\") (Tm.imp (Tm.imp (Tm.named \"B\") (Tm.named \"C\")) (Tm.named \"C\")))";
    const char *good_with_hole =
        "(Pf.proofLam (Tm.named \"A\") "
        "  (Pf.proofLam (Tm.imp (Tm.named \"B\") (Tm.named \"C\")) "
        "    (Pf.proofApp (Pf.hyp 0) (Pf.proofApp (Pf.known \"H_ab\") (Pf.hyp 1)))))";
    const char *bad_outside_hole_1 =
        "(Pf.proofLam (Tm.named \"A\") "
        "  (Pf.proofLam (Tm.imp (Tm.named \"B\") (Tm.named \"C\")) "
        "    (Pf.proofApp (Pf.proofLam (Tm.named \"B\") (Pf.hyp 2)) "
        "                 (Pf.proofApp (Pf.known \"H_ab\") (Pf.hyp 1)))))";
    const char *bad_outside_hole_2 =
        "(Pf.proofLam (Tm.named \"A\") "
        "  (Pf.proofLam (Tm.imp (Tm.named \"B\") (Tm.named \"C\")) "
        "    (Pf.proofApp (Pf.hyp 0) (Pf.proofApp (Pf.known \"H_ab\") (Pf.hyp 0)))))";
    EXPECT(admit(MG_ITEM_THEOREM, "T_bad1", NULL, goal_abc, bad_outside_hole_1) == MG_REFUSED,
           "planted error outside hole (wrong return hyp) refused");
    EXPECT(admit(MG_ITEM_THEOREM, "T_bad2", NULL, goal_abc, bad_outside_hole_2) == MG_REFUSED,
           "planted error outside hole (wrong arg to hole) refused");
    EXPECT(admit(MG_ITEM_THEOREM, "T_good", NULL, goal_abc, good_with_hole) == MG_OK,
           "valid proof relative to hole accepted");

    /* Control 3: transitive hole deps + direct, indirect, and mutual cyclic fill refusal. */
    EXPECT(admit(MG_ITEM_HOLE, "H0", NULL, "(Tm.named \"A\")", NULL) == MG_OK, "admit H0 : A");
    EXPECT(admit(MG_ITEM_THEOREM, "T1", NULL, "(Tm.named \"A\")", "(Pf.known \"H0\")") == MG_OK,
           "T1 relative to H0");
    EXPECT(admit(MG_ITEM_THEOREM, "T2", NULL, "(Tm.named \"A\")",
                 "(Pf.proofApp (Pf.proofLam (Tm.named \"A\") (Pf.known \"T1\")) (Pf.known \"T1\"))") == MG_OK,
           "T2 relative to T1");

    MgKnownAuth auth = MG_AUTH_AXIOM;
    MgKnownDeps deps = {0};
    EXPECT(mg_theory_known_meta(T, NM("T2"), &auth, &deps) == MG_OK &&
           auth == MG_AUTH_THM && deps.hole_count == 1u && deps.holes[0] == NM("H0"),
           "T2 transitively reports open hole H0");
    mg_known_deps_free(&deps);

    mg_theory_associate_known(T, NM("ax_a"), TM("(Tm.named \"A\")"));
    EXPECT(admit(MG_ITEM_KNOWN, "ax_a", NULL, "(Tm.named \"A\")", NULL) == MG_OK, "assume A");
    EXPECT(admit(MG_ITEM_THEOREM, "B_from_both", NULL, "(Tm.named \"B\")",
                 "(Pf.proofApp (Pf.known \"H_ab\") (Pf.known \"ax_a\"))") == MG_OK &&
           mg_theory_known_meta(T, NM("B_from_both"), &auth, &deps) == MG_OK &&
           deps.axiom_count == 1u && deps.axioms[0] == NM("ax_a") &&
           deps.hole_count == 1u && deps.holes[0] == NM("H_ab"),
           "a theorem rests on exactly the axiom and the hole it uses");
    mg_known_deps_free(&deps);

    MgBudget b;
    mg_budget_init(&b, 0);
    EXPECT(mg_theory_fill_hole(T, &b, NM("H0"), PF("(Pf.known \"H0\")"), 0u, NULL) == MG_REFUSED,
           "direct cyclic fill H0 := H0 refused");
    EXPECT(mg_theory_fill_hole(T, &b, NM("H0"), PF("(Pf.known \"T1\")"), 0u, NULL) == MG_REFUSED,
           "indirect cyclic fill H0 := T1 refused");
    EXPECT(mg_theory_fill_hole(T, &b, NM("H0"), PF("(Pf.known \"T2\")"), 0u, NULL) == MG_REFUSED,
           "indirect 2-hop cyclic fill H0 := T2 refused");
    EXPECT(mg_theory_fill_hole(T, &b, NM("T1"), PF("(Pf.known \"H0\")"), 0u, NULL) == MG_REFUSED,
           "filling a non-hole theorem refused");

    /* Mutual 2-hole cycle: H1 := H2 succeeds (acyclic), then H2 := H1 refused (cyclic),
     * then H2 := id succeeds and discharges BOTH H1 and H2 without rechecking. */
    EXPECT(admit(MG_ITEM_HOLE, "H1", NULL, "(Tm.imp (Tm.named \"B\") (Tm.named \"B\"))", NULL) == MG_OK,
           "admit H1 : B -> B");
    EXPECT(admit(MG_ITEM_HOLE, "H2", NULL, "(Tm.imp (Tm.named \"B\") (Tm.named \"B\"))", NULL) == MG_OK,
           "admit H2 : B -> B");
    EXPECT(mg_theory_fill_hole(T, &b, NM("H1"), PF("(Pf.known \"H2\")"), 0u, NULL) == MG_OK,
           "acyclic fill H1 := H2 accepted");
    EXPECT(mg_theory_fill_hole(T, &b, NM("H2"), PF("(Pf.known \"H1\")"), 0u, NULL) == MG_REFUSED,
           "mutual cyclic fill H2 := H1 refused");
    EXPECT(mg_theory_fill_hole(T, &b, NM("H2"), PF("(Pf.proofLam (Tm.named \"B\") (Pf.hyp 0))"), 0u, NULL) == MG_OK,
           "hole-free fill H2 := id accepted");
    EXPECT(mg_theory_fill_hole(T, &b, NM("H2"), PF("(Pf.proofLam (Tm.named \"B\") (Pf.hyp 0))"), 0u, NULL) == MG_REFUSED,
           "refilling already-filled hole refused");
    EXPECT(mg_theory_known_meta(T, NM("H1"), &auth, &deps) == MG_OK &&
           auth == MG_AUTH_THM && deps.hole_count == 0u,
           "H1 transitively upgraded to 0 open holes when H2 filled");
    mg_known_deps_free(&deps);

    /* Control 4: TYPE-APP / LAZY-TYPE-APP enforces tp.plain (refuses polymorphic
     * Tp.all and out-of-scope Tp.var in typeApp), and polymorphic holes work with
     * polymorphic fills (Pf.typeLam). */
    const char *poly_stmt = "(Tm.typeAll (Tm.all (Tp.var 0) (Tm.imp (Tm.named \"A\") (Tm.named \"A\"))))";
    EXPECT(admit(MG_ITEM_HOLE, "H_poly", NULL, poly_stmt, NULL) == MG_OK,
           "admit polymorphic hole H_poly");
    const char *bad_tapp_var = "(Pf.typeApp (Pf.known \"H_poly\") (Tp.var 0))";
    const char *bad_tapp_all = "(Pf.typeApp (Pf.known \"H_poly\") (Tp.all (Tp.var 0)))";
    EXPECT(admit(MG_ITEM_THEOREM, "T_bad_tapp_var", NULL,
                 "(Tm.all (Tp.prop) (Tm.imp (Tm.named \"A\") (Tm.named \"A\")))",
                 bad_tapp_var) == MG_REFUSED,
           "TYPE-APP refuses out-of-scope Tp.var 0 at depth 0");
    EXPECT(admit(MG_ITEM_THEOREM, "T_bad_tapp_all", NULL,
                 "(Tm.all (Tp.prop) (Tm.imp (Tm.named \"A\") (Tm.named \"A\")))",
                 bad_tapp_all) == MG_REFUSED,
           "TYPE-APP refuses non-plain Tp.all argument");
    EXPECT(admit(MG_ITEM_THEOREM, "T_use_poly", NULL,
                 "(Tm.all (Tp.prop) (Tm.imp (Tm.named \"A\") (Tm.named \"A\")))",
                 "(Pf.typeApp (Pf.known \"H_poly\") (Tp.prop))") == MG_OK,
           "TYPE-APP accepts plain Tp.prop argument on polymorphic hole");
    EXPECT(mg_theory_fill_hole(T, &b, NM("H_poly"),
                               PF("(Pf.typeLam (Pf.termLam (Tp.var 0) (Pf.proofLam (Tm.named \"A\") (Pf.hyp 0))))"),
                               0u, NULL) == MG_OK,
           "polymorphic hole H_poly filled with Pf.typeLam proof");
    EXPECT(mg_theory_known_meta(T, NM("T_use_poly"), &auth, &deps) == MG_OK &&
           auth == MG_AUTH_THM && deps.hole_count == 0u,
           "T_use_poly transitively upgraded to 0 open holes when polymorphic H_poly filled");
    mg_known_deps_free(&deps);

    /* Part 2: a document with a hole, and the verdicts of all its theorems
     * after mg_ledger_fill_hole. */
    MgLedger *ledger = mg_ledger_new();
    MgElabOptions opt = {.theory = MG_PROFILE_EGAL, .kernel = true, .ledger = ledger};
    MgElab *e = mg_elab_new(&opt);
    const char *doc =
        "Theorem T1 : forall P:prop, P -> P.\n"
        "let P. assume HP. admit.\n"
        "Qed.\n"
        "Theorem T2 : forall P Q:prop, P -> Q -> P.\n"
        "let P Q. assume HP HQ. exact T1 P HP.\n"
        "Qed.\n"
        "Theorem T3 : forall P Q R:prop, P -> Q -> R -> P.\n"
        "let P Q R. assume HP HQ HR. exact T2 P Q HP HQ.\n"
        "Qed.\n";
    EXPECT(e && elab_string_doc(e, doc), "elaborate 3-theorem hole chain");
    char sum[256];
    EXPECT(mg_elab_finish(e, sum, sizeof sum) == MG_OK && mg_ledger_complete(ledger),
           "finish 3-theorem hole chain");
    EXPECT(mg_ledger_len(ledger) == 3u, "3 theorems in ledger");
    const RcHoleLedger *hl = mg_ledger_holes(ledger);
    EXPECT(rc_hole_ledger_len(hl) == 1u && rc_hole_ledger_open_count(hl) == 1u,
           "1 open hole recorded");
    MgLedgerEntry e1, e2, e3;
    mg_ledger_get(ledger, 0u, &e1);
    mg_ledger_get(ledger, 1u, &e2);
    mg_ledger_get(ledger, 2u, &e3);
    EXPECT(e1.verdict == MG_VERDICT_ADMITTED && e1.hole_count == 1u, "T1 ADMITTED with 1 hole");
    EXPECT(e2.verdict == MG_VERDICT_DEPENDENT && e2.hole_count == 1u, "T2 DEPENDENT with 1 hole");
    EXPECT(e3.verdict == MG_VERDICT_DEPENDENT && e3.hole_count == 1u, "T3 DEPENDENT with 1 hole");
    RcHoleView hv;
    EXPECT(rc_hole_ledger_get(hl, e3.holes[0], &hv) && strcmp(hv.name, "T1.hole.0") == 0,
           "T3 lists T1.hole.0");

    MgTheory *et = mg_elab_theory(e);
    /* Indirect cyclic fill via T1 (exact same statement as T1.hole.0, transitively depends on T1.hole.0). */
    MgPf *cyc_pf = mg_pf_known(&et->store, e1.id);
    EXPECT(mg_ledger_fill_hole(et, ledger, &b, "T1.hole.0", cyc_pf) == MG_REFUSED,
           "mg_ledger_fill_hole refuses indirect cyclic fill via T1");

    /* Fill T1.hole.0 with (fun P:prop => fun HP:P => HP). */
    MgPf *fill_pf = mg_pf_tlam(&et->store, mg_tp_prop(&et->store),
                               mg_pf_plam(&et->store, mg_tm_db(&et->store, 0u),
                                          mg_pf_hyp(&et->store, 0u)));
    EXPECT(mg_ledger_fill_hole(et, ledger, &b, "T1.hole.0", fill_pf) == MG_OK,
           "mg_ledger_fill_hole fills T1.hole.0");
    uint64_t work = work_of_fill(2);
    EXPECT(work > 0u && work_of_fill(40) == work,
           "no theorem above the hole is checked again");
    EXPECT(rc_hole_ledger_open_count(hl) == 0u && rc_hole_ledger_filled_count(hl) == 1u,
           "0 open holes, 1 filled hole");

    mg_ledger_get(ledger, 0u, &e1);
    mg_ledger_get(ledger, 1u, &e2);
    mg_ledger_get(ledger, 2u, &e3);
    EXPECT(e1.verdict == MG_VERDICT_CHECKED && e1.hole_count == 0u, "T1 upgraded to CHECKED");
    EXPECT(e2.verdict == MG_VERDICT_CHECKED && e2.hole_count == 0u, "T2 upgraded to CHECKED");
    EXPECT(e3.verdict == MG_VERDICT_CHECKED && e3.hole_count == 0u, "T3 upgraded to CHECKED");

    EXPECT(mg_theory_known_meta(et, e3.id, &auth, &deps) == MG_OK &&
           auth == MG_AUTH_THM && deps.hole_count == 0u,
           "the theory says that T3 rests on no hole");
    mg_known_deps_free(&deps);

    /* Control 5: Document-level planted error outside an admit is REFUSED. */
    MgLedger *ledger_bad = mg_ledger_new();
    MgElabOptions opt_bad = {.theory = MG_PROFILE_EGAL, .kernel = true, .ledger = ledger_bad};
    MgElab *e_bad = mg_elab_new(&opt_bad);
    const char *bad_doc =
        "Theorem BadOutsideAdmit : forall P Q:prop, P -> (P -> Q) -> Q.\n"
        "let P Q. assume HP HPQ.\n"
        "claim L : Q.\n"
        "- admit.\n"
        "- exact HP.\n"
        "Qed.\n";
    EXPECT(e_bad && !elab_string_doc(e_bad, bad_doc),
           "document with admit in subgoal 1 and wrong proof in subgoal 2 is refused");
    mg_elab_free(e_bad);
    mg_ledger_free(ledger_bad);

    mg_elab_free(e);
    mg_ledger_free(ledger);
}

static void test_aby_policy_and_gslt(void) {
    /* 1. Engine mode selector rejects plain "native" (oracle is test-only). */
    MgAbyMode m = MG_ABY_NATIVE_ORACLE;
    EXPECT(!mg_aby_mode_parse_value("native", &m), "aby mode rejects plain 'native'");
    EXPECT(!mg_aby_mode_parse_value("compiled", &m), "aby mode rejects 'compiled'");
    EXPECT(mg_aby_mode_parse_value("gslt", &m) && m == MG_ABY_GSLT, "aby mode accepts 'gslt'");
    EXPECT(mg_aby_mode_parse_value("diff", &m) && m == MG_ABY_DIFF, "aby mode accepts 'diff'");
    EXPECT(mg_aby_mode_parse_value("native-oracle", &m) && m == MG_ABY_NATIVE_ORACLE,
           "aby mode accepts 'native-oracle'");

    /* 2. The two search engines beside each other (--aby=diff) prove and_comm,
     *    record aby-exhausted-depth on peirce, and record aby-exhausted-steps
     *    when the step budget is 5. */
    {
        MgLedger *l = mg_ledger_new();
        MgElabOptions opt = {
            .theory = MG_PROFILE_EGAL, .kernel = true, .ledger = l,
            .prove_aby = true, .aby_mode = MG_ABY_DIFF
        };
        MgElab *e = mg_elab_new(&opt);
        const char *doc =
            "Definition and : prop -> prop -> prop := fun A B:prop => forall p:prop, (A -> B -> p) -> p.\n"
            "Infix /\\ 780 left := and.\n"
            "Theorem and_comm : forall A B:prop, A /\\ B -> B /\\ A.\n"
            "aby.\n"
            "Qed.\n"
            "Theorem peirce : forall A B:prop, ((A -> B) -> A) -> A.\n"
            "aby.\n"
            "Qed.\n";
        EXPECT(e && elab_string_doc(e, doc), "aby=diff elaborates and_comm + peirce");
        char sum[256];
        EXPECT(mg_elab_finish(e, sum, sizeof sum) == MG_OK && mg_ledger_complete(l),
               "aby=diff finishes cleanly");
        MgLedgerEntry e0, e1;
        mg_ledger_get(l, 0u, &e0);
        mg_ledger_get(l, 1u, &e1);
        EXPECT(e0.verdict == MG_VERDICT_CHECKED && e0.hole_count == 0u,
               "and_comm verified with 0 holes by compiled GSLT aby");
        EXPECT(e1.verdict == MG_VERDICT_ABY && e1.hole_count == 1u,
               "peirce receives MG_VERDICT_ABY with 1 hole");
        RcHoleView hv;
        EXPECT(rc_hole_ledger_get(mg_ledger_holes(l), e1.holes[0], &hv) &&
               strcmp(hv.kind, "aby-exhausted-depth") == 0,
               "peirce hole kind is 'aby-exhausted-depth'");
        mg_elab_free(e);
        mg_ledger_free(l);
    }

    /* 3. Deterministic step exhaustion (--aby-steps 5) -> aby-exhausted-steps. */
    {
        MgLedger *l = mg_ledger_new();
        MgElabOptions opt = {
            .theory = MG_PROFILE_EGAL, .kernel = true, .ledger = l,
            .prove_aby = true, .aby_mode = MG_ABY_DIFF, .aby_max_steps = 5u
        };
        MgElab *e = mg_elab_new(&opt);
        const char *doc =
            "Definition and : prop -> prop -> prop := fun A B:prop => forall p:prop, (A -> B -> p) -> p.\n"
            "Infix /\\ 780 left := and.\n"
            "Theorem and_comm : forall A B:prop, A /\\ B -> B /\\ A.\n"
            "aby.\n"
            "Qed.\n";
        EXPECT(e && elab_string_doc(e, doc), "aby-steps=5 elaborates and_comm as hole");
        char sum[256];
        EXPECT(mg_elab_finish(e, sum, sizeof sum) == MG_OK, "aby-steps=5 finishes");
        MgLedgerEntry e0;
        mg_ledger_get(l, 0u, &e0);
        RcHoleView hv;
        EXPECT(e0.verdict == MG_VERDICT_ABY && e0.hole_count == 1u &&
               rc_hole_ledger_get(mg_ledger_holes(l), e0.holes[0], &hv) &&
               strcmp(hv.kind, "aby-exhausted-steps") == 0,
               "step-budget cutoff records kind 'aby-exhausted-steps'");
        mg_elab_free(e);
        mg_ledger_free(l);
    }

    /* 4. Strict refusal flags (--strict-aby and --forbid-holes) refuse immediately
     *    without admitting any hole. */
    {
        MgLedger *l = mg_ledger_new();
        MgElabOptions opt = {
            .theory = MG_PROFILE_EGAL, .kernel = true, .ledger = l,
            .prove_aby = true, .aby_mode = MG_ABY_GSLT, .strict_aby = true
        };
        MgElab *e = mg_elab_new(&opt);
        const char *doc =
            "Theorem peirce : forall A B:prop, ((A -> B) -> A) -> A.\n"
            "aby.\n"
            "Qed.\n";
        EXPECT(e && !elab_string_doc(e, doc), "strict_aby refuses unproved peirce");
        EXPECT(rc_hole_ledger_len(mg_ledger_holes(l)) == 0u,
               "strict_aby admits 0 holes on refusal");
        mg_elab_free(e);
        mg_ledger_free(l);
    }
    {
        MgLedger *l = mg_ledger_new();
        MgElabOptions opt = {
            .theory = MG_PROFILE_EGAL, .kernel = true, .ledger = l,
            .forbid_holes = true
        };
        MgElab *e = mg_elab_new(&opt);
        const char *doc =
            "Theorem T : forall P:prop, P -> P.\n"
            "admit.\n"
            "Qed.\n";
        EXPECT(e && !elab_string_doc(e, doc), "forbid_holes refuses admit");
        EXPECT(rc_hole_ledger_len(mg_ledger_holes(l)) == 0u,
               "forbid_holes admits 0 holes on refusal");
        mg_elab_free(e);
        mg_ledger_free(l);
    }

    /* 5. Discharging an aby-exhausted-steps hole via mg_ledger_fill_hole upgrades
     *    dependent theorem with exactly 1 kernel call (0 rechecks) and refuses cycles. */
    {
        MgLedger *l = mg_ledger_new();
        MgElabOptions opt = {
            .theory = MG_PROFILE_EGAL, .kernel = true, .ledger = l,
            .prove_aby = true, .aby_mode = MG_ABY_GSLT, .aby_max_steps = 1u
        };
        MgElab *e = mg_elab_new(&opt);
        const char *doc =
            "Theorem A1 : forall P:prop, P -> P.\n"
            "aby.\n"
            "Qed.\n"
            "Theorem A2 : forall P Q:prop, P -> Q -> P.\n"
            "let P Q. assume HP HQ. exact A1 P HP.\n"
            "Qed.\n";
        EXPECT(e && elab_string_doc(e, doc), "elaborate aby-exhausted-steps chain");
        char sum[256];
        EXPECT(mg_elab_finish(e, sum, sizeof sum) == MG_OK && mg_ledger_complete(l),
               "finish aby chain");
        MgLedgerEntry a1, a2;
        mg_ledger_get(l, 0u, &a1);
        mg_ledger_get(l, 1u, &a2);
        RcHoleView hv;
        EXPECT(a1.verdict == MG_VERDICT_ABY && a2.verdict == MG_VERDICT_DEPENDENT &&
               rc_hole_ledger_get(mg_ledger_holes(l), a1.holes[0], &hv) &&
               strcmp(hv.kind, "aby-exhausted-steps") == 0,
               "A1 has aby-exhausted-steps hole and A2 is dependent");
        MgTheory *et = mg_elab_theory(e);
        MgBudget b = {0};
        MgPf *cyc = mg_pf_known(&et->store, a1.id);
        EXPECT(mg_ledger_fill_hole(et, l, &b, "A1.hole.0", cyc) == MG_REFUSED,
               "mg_ledger_fill_hole refuses cyclic fill of aby hole");
        MgPf *fill = mg_pf_tlam(&et->store, mg_tp_prop(&et->store),
                                mg_pf_plam(&et->store, mg_tm_db(&et->store, 0u),
                                           mg_pf_hyp(&et->store, 0u)));
        EXPECT(mg_ledger_fill_hole(et, l, &b, "A1.hole.0", fill) == MG_OK,
               "mg_ledger_fill_hole fills aby-exhausted-steps hole");
        mg_ledger_get(l, 0u, &a1);
        mg_ledger_get(l, 1u, &a2);
        EXPECT(a1.verdict == MG_VERDICT_CHECKED && a2.verdict == MG_VERDICT_CHECKED &&
               rc_hole_ledger_open_count(mg_ledger_holes(l)) == 0u,
               "A1 and A2 upgraded to CHECKED with 0 open holes");
        mg_elab_free(e);
        mg_ledger_free(l);
    }
}

int main(void) {
    A = mg_sx_arena_new();
    test_identities();
    test_realization_acyclicity();
    test_interning();
    test_store_marks();
    test_memo_epoch();
    test_mathdata_examples();
    test_rules();
    test_admission();
    test_formation();
    test_claims_up_to_conversion();
    test_budget();
    test_theorems();
    test_holes();
    test_aby_policy_and_gslt();
    mg_theory_release(T);
    mg_sx_arena_free(A);
    printf("(MgCoreSummary %d %d)\n", g_pass, g_fail);
    return g_fail ? 1 : 0;
}
