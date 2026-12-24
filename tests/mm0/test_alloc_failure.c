/* Allocation-failure injection for the native MM0 core.
 *
 * Linked with -Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc, so that any
 * one allocation made by the core can be made to fail.  For each n, the
 * n-th allocation of an operation fails; the operation must then report
 * NOMEM (or succeed, when the failure was absorbed), leave the theory as it
 * was, and leak nothing (the sanitized build runs under LeakSanitizer).
 *
 * Operations: loading an MMB file with its specification (all or nothing);
 * proofs given as data on the semantic route (a theorem application with
 * ordered premises, a conversion by unfolding, a theorem with holes, many such
 * theorems one after another); filling a hole, and asking what a theorem rests on.
 *
 *   test_alloc_failure HOL.MMB HOL.MM0 [PEANO.MMB PEANO.MM0 STRIDE] */
#include "mm0.h"
#include "mm0_internal.h"
#include "mm0_semantic.h"
#include "mmb_file.h"
#include "native/rule_module/rc_hole_ledger.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void *__real_malloc(size_t n);
void *__real_calloc(size_t count, size_t n);
void *__real_realloc(void *p, size_t n);

static unsigned long long g_count, g_fail_at;   /* g_fail_at 0: never fail */
static bool g_failed;

static bool fail_now(void) {
    if (++g_count != g_fail_at) return false;
    g_failed = true;
    return true;
}
void *__wrap_malloc(size_t n) { return fail_now() ? NULL : __real_malloc(n); }
void *__wrap_calloc(size_t count, size_t n) { return fail_now() ? NULL : __real_calloc(count, n); }
void *__wrap_realloc(void *p, size_t n) { return fail_now() ? NULL : __real_realloc(p, n); }

static void arm(unsigned long long n) { g_count = 0; g_fail_at = n; g_failed = false; }
static void disarm(void) { g_fail_at = 0; }

static int checks, failures;
#define CHECK(cond, ...) do { \
    ++checks; \
    if (!(cond)) { ++failures; fprintf(stderr, "FAIL %s:%d: ", __FILE__, __LINE__); \
        fprintf(stderr, __VA_ARGS__); fputc('\n', stderr); } } while (0)

static unsigned char *slurp(const char *path, size_t *len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    unsigned char *buf = malloc((size_t)n + 1);
    if (buf && fread(buf, 1, (size_t)n, f) != (size_t)n) { free(buf); buf = NULL; }
    fclose(f);
    if (buf) { buf[n] = 0; *len = (size_t)n; }
    return buf;
}

typedef struct {
    unsigned char *mmb, *spec;
    size_t mmb_len, spec_len;
    FILE *binary, *source;
    bool incomplete;            /* its proofs have holes */
} Files;

/* A theory that may hold the files; NULL when memory runs out. */
static Mm0Theory *theory_for(const Files *f) {
    Mm0Theory *th = mm0_theory_new();
    if (th && f->incomplete && mm0_theory_permit_holes(th) != MM0_OK) {
        mm0_theory_free(th);
        return NULL;
    }
    return th;
}

static Mm0Status load(const Files *f, Mm0Theory *th) {
    Mm0Options options;
    mm0_options_init(&options);
    Mm0Error error;
    if (f->binary) {
        rewind(f->binary);
        rewind(f->source);
        return mm0_load_mmb_with((Mm0Verification){0}, th, (Mm0Source){.stream=f->binary},
                                 (Mm0Source){.stream=f->source}, &options, &error);
    }
    return mm0_load_mmb(th, f->mmb, f->mmb_len, (const char *)f->spec, f->spec_len, &options, &error);
}

/* What an operation can change. */
typedef struct {
    size_t sorts, terms, theorems;
    uint32_t holes, open;
    Mm0ThmVerdict last;         /* of the last theorem */
} State;

static State state_of(Mm0Theory *th) {
    const RcHoleLedger *ledger = mm0_theory_holes(th);
    return (State){th->nsorts, th->nterms, th->nthms, rc_hole_ledger_len(ledger), rc_hole_ledger_open_count(ledger),
                   mm0_theorem_verdict(th, (uint32_t)th->nthms - 1)};
}
static bool same(State a, State b) {
    return a.sorts == b.sorts && a.terms == b.terms && a.theorems == b.theorems && a.holes == b.holes &&
        a.open == b.open && a.last == b.last;
}

/* ---- loading: all or nothing ---------------------------------------------- */

static void load_failures(const char *label, const Files *f, unsigned long long stride) {
    Mm0Theory *th = theory_for(f);
    const State empty = state_of(th);
    arm(0);
    Mm0Status st = load(f, th);
    unsigned long long total = g_count;
    const State full = state_of(th);
    mm0_theory_free(th);
    CHECK(st == MM0_OK, "%s loads without injected failures", label);
    unsigned long long tried = 0, absorbed = 0;
    for (unsigned long long n = 1; n <= total + 1; n += (n == total + 1 ? 1 : stride)) {
        ++tried;
        arm(n);
        th = theory_for(f);
        if (!th) { disarm(); CHECK(g_failed, "%s: theory allocation fails only when told", label); continue; }
        st = load(f, th);
        disarm();
        const State now = state_of(th);
        if (!g_failed) {
            CHECK(st == MM0_OK && same(now, full), "%s: allocation %llu past the end", label, n);
        } else if (st == MM0_OK) {
            ++absorbed;
            CHECK(same(now, full), "%s: allocation %llu absorbed with a complete theory", label, n);
        } else {
            CHECK(st == MM0_NOMEM, "%s: allocation %llu fails with NOMEM, not %s", label, n, mm0_status_name(st));
            CHECK(same(now, empty), "%s: allocation %llu leaves the theory empty", label, n);
            /* the same theory still loads afterwards */
            CHECK(load(f, th) == MM0_OK, "%s: a theory loads after the failure at %llu", label, n);
        }
        mm0_theory_free(th);
    }
    printf("%s: %llu allocations, %llu failure points tried, %llu absorbed\n", label, total, tried, absorbed);
}

/* ---- the semantic route: nothing changes on failure ----------------------- */

static uint32_t sort_named(Mm0Theory *th, const char *name) {
    uint32_t s = UINT32_MAX;
    mm0_names_get(&th->sort_names, name, strlen(name), &s);
    return s;
}
static uint32_t term_named(Mm0Theory *th, const char *name) {
    uint32_t t = UINT32_MAX;
    mm0_names_get(&th->term_names, name, strlen(name), &t);
    return t;
}
static uint32_t thm_named(Mm0Theory *th, const char *name) {
    uint32_t t = UINT32_MAX;
    mm0_names_get(&th->thm_names, name, strlen(name), &t);
    return t;
}

static Mm0Node *app2(Mm0Decl *d, uint32_t t, Mm0Node *a, Mm0Node *b) {
    Mm0Node *args[] = {a, b};
    return a && b ? mm0_decl_app(d, t, args, 2) : NULL;
}

/* target (P Q: wff): $ P /\ Q -> Q /\ P $ from anr, anl and ian */
static Mm0Status prove_swap(Mm0Theory *th) {
    Mm0Decl *d = mm0_decl_new(th, NULL);
    if (!d) return MM0_NOMEM;
    uint32_t wff = sort_named(th, "wff"), an = term_named(th, "an"), im = term_named(th, "im");
    mm0_decl_binder(d, "P", wff, false, NULL, 0);
    mm0_decl_binder(d, "Q", wff, false, NULL, 0);
    Mm0Node *P = mm0_decl_var(d, 0), *Q = mm0_decl_var(d, 1);
    Mm0Node *pq = app2(d, an, P, Q), *qp = app2(d, an, Q, P);
    Mm0Node *concl = app2(d, im, pq, qp);
    if (concl) mm0_decl_concl(d, concl);
    uint32_t r1 = 0, r2 = 0, r3 = 0;
    Mm0Node *a_pq[] = {P, Q}, *a_ian[] = {pq, Q, P};
    if (pq) {
        mm0_row_thm(d, thm_named(th, "anr"), a_pq, 2, NULL, 0, NULL, &r1);
        mm0_row_thm(d, thm_named(th, "anl"), a_pq, 2, NULL, 0, NULL, &r2);
        uint32_t parents[] = {r1, r2};
        mm0_row_thm(d, thm_named(th, "ian"), a_ian, 3, parents, 2, NULL, &r3);
    }
    mm0_decl_finish_theorem(d, "target", r3, NULL);
    Mm0Status st = mm0_decl_error(d)->status;
    mm0_decl_free(d);
    return st;
}

/* target (G: wff) (a b: term): $ G -> thm (bi a b) $ > $ G -> thm (eqc bool a b) $
 * by unfolding bi under thm and im */
static Mm0Status prove_bi_eq(Mm0Theory *th) {
    Mm0Decl *d = mm0_decl_new(th, NULL);
    if (!d) return MM0_NOMEM;
    uint32_t wff = sort_named(th, "wff"), term = sort_named(th, "term");
    uint32_t im = term_named(th, "im"), thm = term_named(th, "thm"), bi = term_named(th, "bi");
    uint32_t eqc = term_named(th, "eqc"), boolean = term_named(th, "bool");
    mm0_decl_binder(d, "G", wff, false, NULL, 0);
    mm0_decl_binder(d, "a", term, false, NULL, 0);
    mm0_decl_binder(d, "b", term, false, NULL, 0);
    Mm0Node *G = mm0_decl_var(d, 0), *a = mm0_decl_var(d, 1), *b = mm0_decl_var(d, 2);
    Mm0Node *bab = app2(d, bi, a, b);
    Mm0Node *tbi = bab ? mm0_decl_app(d, thm, &bab, 1) : NULL;
    Mm0Node *bool_node = mm0_decl_app(d, boolean, NULL, 0);
    Mm0Node *eq_args[] = {bool_node, a, b};
    Mm0Node *eq = bool_node ? mm0_decl_app(d, eqc, eq_args, 3) : NULL;
    Mm0Node *teq = eq ? mm0_decl_app(d, thm, &eq, 1) : NULL;
    Mm0Node *hyp = app2(d, im, G, tbi), *concl = app2(d, im, G, teq);
    if (hyp) mm0_decl_hyp(d, hyp);
    if (concl) mm0_decl_concl(d, concl);
    Mm0Conv unf, in_thm, refl_g, whole;
    Mm0Node *ab[] = {a, b};
    uint32_t r1 = 0, r2 = 0;
    if (mm0_conv_unfold(d, bi, ab, 2, NULL, 0, &unf) && mm0_conv_cong(d, thm, &unf, 1, &in_thm) &&
        mm0_conv_refl(d, G, &refl_g)) {
        Mm0Conv parts[2] = {refl_g, in_thm};
        if (mm0_conv_cong(d, im, parts, 2, &whole)) {
            mm0_row_hyp(d, 0, NULL, &r1);
            mm0_row_conv(d, &whole, r1, NULL, &r2);
        }
    }
    mm0_decl_finish_theorem(d, "target", r2, NULL);
    Mm0Status st = mm0_decl_error(d)->status;
    mm0_decl_free(d);
    return st;
}

/* A file with one theorem that leaves two claims and a conversion open:
 *   gap {x: set} (a: wff x) (b: wff): $ a $ > $ same b $
 * by the cut with !y b for a new variable y. */
enum { SET, WFF };                  /* sorts */
enum { ALL, IMP, SAME };            /* terms */
enum { ANY, CUT, GAP };             /* theorems */
static const char incomplete_spec[] =
    "sort set; provable sort wff;"
    "term all {x: set} (a: wff x): wff; term imp (a b: wff): wff; def same (a: wff): wff = $ imp a a $;"
    "axiom any (a: wff): $ a $; axiom cut (a b: wff): $ a $ > $ imp a b $ > $ b $;"
    "theorem gap {x: set} (a: wff x) (b: wff): $ a $ > $ same b $;";
static Buf incomplete_file(void) {
    File f = {0};
    add_sort(&f, 0);
    add_sort(&f, MM0_SORT_PROVABLE);
    add_term(&f, WFF, TYPES(bound(SET, 0), over(WFF, 1), over(WFF, 0)));
    add_term(&f, WFF, TYPES(over(WFF, 0), over(WFF, 0), over(WFF, 0)));
    add_def(&f, WFF, TYPES(over(WFF, 0), over(WFF, 0)), CMDS(U_TERM, IMP, U_REF, 0, U_REF, 0),
            CMDS(REF, 0, REF, 0, TERM, IMP));
    add_thm(&f, MMB_STMT_AXIOM, TYPES(over(WFF, 0)), CMDS(U_REF, 0), CMDS(REF, 0));
    add_thm(&f, MMB_STMT_AXIOM, TYPES(over(WFF, 0), over(WFF, 0)),
            CMDS(U_REF, 1, U_HYP, U_TERM, IMP, U_REF, 0, U_REF, 1, U_HYP, U_REF, 0),
            CMDS(REF, 0, HYP, REF, 0, REF, 1, TERM, IMP, HYP, REF, 1));
    /* heap: x, a, b, |- a, y (4), !y b (5), b -> b (6) */
    add_thm(&f, MMB_STMT_THM, TYPES(bound(SET, 0), over(WFF, 1), over(WFF, 0)),
            CMDS(U_TERM, SAME, U_REF, 2, U_HYP, U_REF, 1),
            CMDS(REF, 1, HYP, REF, 2, TERM, SAME, DUMMY, SET, REF, 2, SAVED_TERM, ALL, SORRY,
                 REF, 5, REF, 2, REF, 2, SAVED_TERM, IMP, TERM, IMP, SORRY, REF, 5, REF, 6, REF, 6, THM, CUT,
                 CONV, SORRY));
    return finish(&f);
}

/* The variables of the theorem `gap`, its hypothesis, and !y b for the dummy y. */
static Mm0Node *gap_context(Mm0Decl *d, bool dummy, bool hypothesis) {
    const uint32_t x = 0;
    mm0_decl_binder(d, "x", SET, true, NULL, 0);
    mm0_decl_binder(d, "a", WFF, false, &x, 1);
    mm0_decl_binder(d, "b", WFF, false, NULL, 0);
    if (dummy) mm0_decl_dummy(d, "y", SET);
    else mm0_decl_binder(d, "y", SET, true, NULL, 0);
    Mm0Node *a = mm0_decl_var(d, 1);
    if (hypothesis && a) mm0_decl_hyp(d, a);
    return app2(d, ALL, mm0_decl_var(d, 3), mm0_decl_var(d, 2));
}
static Mm0Status end_with(Mm0Decl *d) {
    Mm0Status st = mm0_decl_error(d)->status;
    mm0_decl_free(d);
    return st;
}
/* the same theorem without the conversion, given as data with two open rows */
static Mm0Status leave_holes_as(Mm0Theory *th, const char *name) {
    Mm0Decl *d = mm0_decl_new(th, NULL);
    if (!d) return MM0_NOMEM;
    Mm0Node *all = gap_context(d, true, true), *b = mm0_decl_var(d, 2), *imp = app2(d, IMP, all, b);
    if (b) mm0_decl_concl(d, b);
    uint32_t premises[2] = {0}, root = 0;
    if (imp) {
        Mm0Node *args[] = {all, b};
        mm0_row_hole(d, all, &premises[0]);
        mm0_row_hole(d, imp, &premises[1]);
        mm0_row_thm(d, CUT, args, 2, premises, 2, NULL, &root);
    }
    mm0_decl_finish_theorem(d, name, root, NULL);
    return end_with(d);
}
static Mm0Status leave_holes(Mm0Theory *th) { return leave_holes_as(th, "target"); }
static Mm0Status fill_claim(Mm0Theory *th) {
    Mm0Decl *d = mm0_decl_new(th, NULL);
    if (!d) return MM0_NOMEM;
    Mm0Node *all = gap_context(d, false, true);
    if (all) mm0_decl_concl(d, all);
    uint32_t root = 0;
    mm0_row_thm(d, ANY, &all, 1, NULL, 0, NULL, &root);
    mm0_decl_fill_hole(d, 0, root);
    return end_with(d);
}
static Mm0Status fill_conversion(Mm0Theory *th) {
    Mm0Decl *d = mm0_decl_new(th, NULL);
    if (!d) return MM0_NOMEM;
    gap_context(d, false, false);
    Mm0Node *b = mm0_decl_var(d, 2);
    Mm0Conv unfold = {0};
    mm0_conv_unfold(d, SAME, &b, 1, NULL, 0, &unfold);
    mm0_decl_fill_conversion(d, 2, &unfold);
    return end_with(d);
}
static Mm0Status ask(Mm0Theory *th) {
    Mm0Basis basis;
    Mm0Status st = mm0_theorem_basis(th, GAP, &basis);
    CHECK(st == MM0_OK ? basis.naxioms == 1 && basis.axioms[0] == CUT && basis.nholes == 3
                       : !basis.naxioms && !basis.nholes, "a basis is whole or empty");
    mm0_basis_free(&basis);
    return st;
}

/* An operation on a theory that has the files. */
static void operation_failures(const char *label, const Files *f, Mm0Status (*operation)(Mm0Theory *)) {
    Mm0Theory *th = theory_for(f);
    CHECK(th && load(f, th) == MM0_OK, "%s: the files load", label);
    const State before = state_of(th);
    arm(0);
    Mm0Status st = operation(th);
    unsigned long long total = g_count;
    const State after = state_of(th);
    CHECK(st == MM0_OK, "%s succeeds without injected failures (%s)", label, mm0_status_name(st));
    mm0_theory_free(th);
    unsigned long long absorbed = 0;
    for (unsigned long long n = 1; n <= total + 1; ++n) {
        th = theory_for(f);
        load(f, th);
        arm(n);
        st = operation(th);
        disarm();
        const State now = state_of(th);
        if (!g_failed) {
            CHECK(st == MM0_OK && same(now, after), "%s: allocation %llu past the end", label, n);
        } else if (st == MM0_OK) {
            ++absorbed;
            CHECK(same(now, after), "%s: allocation %llu absorbed", label, n);
        } else {
            CHECK(st == MM0_NOMEM, "%s: allocation %llu fails with NOMEM, not %s", label, n, mm0_status_name(st));
            CHECK(same(now, before), "%s: allocation %llu changes nothing", label, n);
            CHECK(operation(th) == MM0_OK && same(state_of(th), after),
                  "%s: the operation succeeds after the failure at %llu", label, n);
        }
        mm0_theory_free(th);
    }
    printf("%s: %llu allocations, %llu failure points tried, %llu absorbed\n", label, total, total + 1, absorbed);
}

/* The theorem `gap` and so many others have their holes, each found under its name. */
static bool all_entered(Mm0Theory *th, size_t others) {
    const RcHoleLedger *ledger = mm0_theory_holes(th);
    const uint32_t holes = rc_hole_ledger_len(ledger);
    bool ok = th->nthms == GAP + 1 + others && holes == 3 + 2 * others && rc_hole_ledger_open_count(ledger) == holes;
    for (uint32_t i = 0; ok && i < holes; ++i) {
        RcHoleView hole;
        uint32_t at = UINT32_MAX;
        ok = rc_hole_ledger_get(ledger, i, &hole) && rc_hole_ledger_find_by_name(ledger, hole.name, &at) && at == i &&
            hole.owner_id == (i < 3 ? GAP : GAP + 1 + (i - 3) / 2) && thm_named(th, hole.owner) == hole.owner_id;
    }
    return ok;
}

/* Every table grows during a long history. A theorem that fails enters neither
 * its name nor a hole, and those before it keep theirs. */
static void history_failures(const Files *f) {
    enum { THEOREMS = 40 };
    unsigned long long total = 0;
    for (unsigned long long n = 0; n <= total; ++n) {
        Mm0Theory *th = theory_for(f);
        CHECK(th && load(f, th) == MM0_OK, "a history: the file loads");
        arm(n);
        bool failed = false;
        for (size_t done = 0; done < THEOREMS;) {
            char name[32];
            snprintf(name, sizeof name, "later%lu", (unsigned long)done);
            Mm0Status st = leave_holes_as(th, name);
            if (st == MM0_OK) { ++done; continue; }
            CHECK(st == MM0_NOMEM && g_failed && !failed, "a history: allocation %llu gives %s", n, mm0_status_name(st));
            CHECK(all_entered(th, done), "a history: allocation %llu leaves the %lu theorems before it", n, (unsigned long)done);
            if (failed) break;
            failed = true;
        }
        if (!n) total = g_count;
        disarm();
        CHECK(all_entered(th, THEOREMS), "a history is whole after a failure at %llu", n);
        mm0_theory_free(th);
    }
    printf("a history of %d theorems with holes: %llu allocations\n", (int)THEOREMS, total);
}

int main(int argc, char **argv) {
    if (argc != 3 && argc != 6) {
        fprintf(stderr, "usage: test_alloc_failure HOL.MMB HOL.MM0 [PEANO.MMB PEANO.MM0 STRIDE]\n");
        return 2;
    }
    Files hol = {0}, peano = {0};
    hol.mmb = slurp(argv[1], &hol.mmb_len);
    hol.spec = slurp(argv[2], &hol.spec_len);
    if (!hol.mmb || !hol.spec) { fprintf(stderr, "cannot read the hol files\n"); return 2; }
    load_failures("hol load", &hol, 1);
    Files streams = {.binary=fopen(argv[1], "rb"), .source=fopen(argv[2], "rb")};
    if (!streams.binary || !streams.source) return 2;
    load_failures("hol stream", &streams, 1);
    fclose(streams.binary);
    fclose(streams.source);
    operation_failures("semantic swap", &hol, prove_swap);
    operation_failures("semantic bi_eq", &hol, prove_bi_eq);
    Buf file = incomplete_file();
    Files incomplete = {.mmb = file.data, .mmb_len = file.len, .incomplete = true,
                        .spec = (unsigned char *)incomplete_spec, .spec_len = strlen(incomplete_spec)};
    load_failures("load with holes", &incomplete, 1);
    operation_failures("theorem with holes", &incomplete, leave_holes);
    history_failures(&incomplete);
    operation_failures("filling a claim", &incomplete, fill_claim);
    operation_failures("filling a conversion", &incomplete, fill_conversion);
    operation_failures("basis of a theorem", &incomplete, ask);
    free(file.data);
    if (argc == 6) {
        peano.mmb = slurp(argv[3], &peano.mmb_len);
        peano.spec = slurp(argv[4], &peano.spec_len);
        if (!peano.mmb || !peano.spec) { fprintf(stderr, "cannot read the peano files\n"); return 2; }
        load_failures("peano load", &peano, strtoull(argv[5], NULL, 10));
    }
    free(hol.mmb); free(hol.spec); free(peano.mmb); free(peano.spec);
    printf("Mm0AllocFailureSummary %d %d\n", checks, failures);
    return failures != 0;
}
