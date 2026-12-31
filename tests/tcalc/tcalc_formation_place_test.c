/* Verify and benchmark TcBinderPlace-backed formation checking across:
 *   1. Dependent TC_BINDER_APPLY Pi-spines (avoids O(K^2) Pi-tail substitution)
 *   2. Medium-arity (2..7) and wide dependent constructor telescopes
 *   3. Deep open TC_BINDER_INDEX weakening under nested dependent lambdas
 *   4. Mixed Pi/Arrow spines and @apply-computed dependent sorts
 *   5. Negative controls for mismatched arguments, results, indices, and sorts.
 *
 * Usage:
 *   tcalc_formation_place_test            run all correctness controls
 *   tcalc_formation_place_test --bench N  run size-N scaling workload */
#include "tcalc_derivation.h"
#include "tcalc_formation.h"
#include "tcalc_syntax.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static TcTerm sym(TcTerms *t, const char *s) {
    TcTerm id = tc_symbol(t, s, strlen(s));
    assert(id);
    return id;
}

static TcTerm str(TcTerms *t, const char *s) {
    TcTerm id = tc_string(t, s, strlen(s));
    assert(id);
    return id;
}

static TcTerm expr(TcTerms *t, const TcTerm *items, uint32_t n) {
    TcTerm id = tc_expression(t, items, n);
    assert(id);
    return id;
}

static TcTerm app1(TcTerms *t, TcTerm h, TcTerm a) {
    TcTerm items[2] = {h, a};
    return expr(t, items, 2);
}

static TcTerm app2(TcTerms *t, TcTerm h, TcTerm a, TcTerm b) {
    TcTerm items[3] = {h, a, b};
    return expr(t, items, 3);
}

static TcTerm b_index(TcTerms *t, uint32_t i) {
    TcTerm n = tc_integer(t, (int64_t)i);
    TcTerm id = tc_binding_form(t, TC_BINDER_INDEX, &n, 1);
    assert(id);
    return id;
}

static TcTerm b_lam(TcTerms *t, TcTerm body) {
    TcTerm id = tc_binding_form(t, TC_BINDER_LAMBDA, &body, 1);
    assert(id);
    return id;
}

static TcTerm b_pi(TcTerms *t, TcTerm dom, TcTerm body) {
    return app2(t, sym(t, "Pi"), dom, b_lam(t, body));
}

static TcTerm b_arrow(TcTerms *t, TcTerm dom, TcTerm rng) {
    return app2(t, sym(t, "Arrow"), dom, rng);
}

static TcTerm b_apply(TcTerms *t, const TcTerm *items, uint32_t n) {
    TcTerm id = tc_binding_form(t, TC_BINDER_APPLY, items, n);
    assert(id);
    return id;
}

static TcTerm chain_f(TcTerms *t, TcTerm f, TcTerm x, uint32_t depth) {
    TcTerm cur = x;
    for (uint32_t i = 0; i < depth; ++i) cur = app1(t, f, cur);
    return cur;
}

static TcTerm make_nat(TcTerms *t, TcTerm zero, TcTerm suc, uint32_t n) {
    TcTerm cur = zero;
    for (uint32_t i = 0; i < n; ++i) cur = app1(t, suc, cur);
    return cur;
}

/* Build a Pi-spine:
 *   Pi "T" (x. Pi (P (f^d x)) (h0. ... Pi (P (f^{d+k-1} x)) (h_{k-1}. P (f^{d+k} x)))) */
static TcTerm build_dep_pi_spine(TcTerms *t, uint32_t k, uint32_t depth) {
    TcTerm ty_t = str(t, "T");
    TcTerm sym_f = sym(t, "F");
    TcTerm sym_p = sym(t, "P");
    TcTerm cur = app1(t, sym_p, chain_f(t, sym_f, b_index(t, k), depth + k));
    for (uint32_t j = k; j-- > 0;) {
        TcTerm dom = app1(t, sym_p, chain_f(t, sym_f, b_index(t, j), depth + j));
        cur = b_pi(t, dom, cur);
    }
    return b_pi(t, ty_t, cur);
}

/* Build a telescope for constructor Mk5 (5 fields, below the legacy >= 8 cutoff):
 *   Pi "T" (x. Pi (P (f^d x)) (h0. Pi (P (f^{d+1} x)) (h1.
 *     Pi (P (f^{d+2} x)) (h2. Pi (P (f^{d+3} x)) (h3. result (P (f^{d+4} x))))))) */
static TcTerm build_program_and_run(uint32_t size, uint32_t depth, bool controls) {
    TcTerms *t = tc_terms_new();
    assert(t);
    /* Build declarations dynamically so Mk5 has deep dependent fields. */
    char *buf = NULL;
    size_t buf_len = 0;
    FILE *mem = open_memstream(&buf, &buf_len);
    assert(mem);
    fputs("(native-binder lam)\n"
          "(telescope Z (result \"T\"))\n"
          "(telescope S (Pi \"T\" (n. (result \"T\"))))\n"
          "(telescope F (Pi \"T\" (n. (result \"T\"))))\n"
          "(telescope P (Pi \"T\" (n. (result \"Sort\"))))\n"
          "(telescope MkP (Pi \"T\" (n. (result (P n)))))\n"
          "(telescope B0 (result \"B\"))\n"
          "(result-sort \"T\" \"Sort\")\n"
          "(result-sort \"B\" \"Sort\")\n"
          "(result-sort Arrow \"Sort\")\n"
          "(congruence Arrow 0 \"Sort\")\n"
          "(congruence Arrow 1 \"Sort\")\n", mem);
    /* 5-field dependent constructor Mk5 with depth-deep domains. */
    fputs("(telescope Mk5 (Pi \"T\" (x. ", mem);
    for (uint32_t j = 0; j < 4; ++j) {
        fprintf(mem, "(Pi (P ");
        for (uint32_t r = 0; r < depth + j; ++r) fputs("(F ", mem);
        fputs("x", mem);
        for (uint32_t r = 0; r < depth + j; ++r) fputs(")", mem);
        fprintf(mem, ") (h%u. ", j);
    }
    fputs("(result (P ", mem);
    for (uint32_t r = 0; r < depth + 4; ++r) fputs("(F ", mem);
    fputs("x", mem);
    for (uint32_t r = 0; r < depth + 4; ++r) fputs(")", mem);
    fputs("))", mem);
    for (uint32_t j = 0; j < 4; ++j) fputs("))", mem);
    fputs(")))\n", mem);
    /* Computed-sort constructor At: Pi (Arrow "T" "Sort") (Q. Pi "T" (n. Pi (@apply Q n) (q. result (@apply Q n)))). */
    fputs("(telescope At (Pi (Arrow \"T\" \"Sort\") (Q. (Pi \"T\" (n. (Pi (@apply Q n) (q. (result (@apply Q n)))))))))\n", mem);
    fclose(mem);

    TcDeclarations read = {0};
    TcSyntaxError err = {0};
    TcProgram *program = tc_read_program(t, buf, buf_len, &read, &err);
    free(buf);
    if (!program) {
        fprintf(stderr, "FAIL: parse %zu:%zu: %s\n", err.line, err.column, err.message);
        exit(1);
    }
    ProgramView view = tc_program_view(program);
    TcTerm zero = sym(t, "Z"), suc = sym(t, "S"), sym_f = sym(t, "F");
    TcTerm sym_p = sym(t, "P"), mkp = sym(t, "MkP"), mk5 = sym(t, "Mk5");
    TcTerm ty_t = str(t, "T"), ty_b = str(t, "B");
    TcTerm b0 = sym(t, "B0");

    uint32_t k = size < 4 ? 4 : size;
    TcTerm op_sort = build_dep_pi_spine(t, k, depth);
    /* Open name representing the dependent operator `fn : op_sort`. */
    TcTerm n0 = tc_integer(t, 0);
    TcTerm fn_name = tc_binding_form(t, TC_BINDER_NAME, &n0, 1);
    TcSortEntry scope_entry[1] = {{fn_name, op_sort}};
    TcOpenScope scope = {scope_entry, 1};

    uint64_t work = UINT64_C(1) << 36;
    TcTerm *spine = malloc((size_t)(k + 2) * sizeof *spine);
    assert(spine);

    /* 1. Dependent TC_BINDER_APPLY Pi-spine + open TC_BINDER_INDEX weakening + Mk5. */
    for (uint32_t i = 0; i < size; ++i) {
        TcTerm a = make_nat(t, zero, suc, i);
        /* Build lambda: (x : T). (u0 : B)...(u3 : B). (w0 : P(F^d x))...(w_{k-1} : P(F^{d+k-1} x)).
         *   (@apply fn x w0 ... w_{k-1})
         * Checked against Pi T (Arrow B ... Pi (P(F^d x)) ... (P(F^{d+k} x))). */
        uint32_t pad = 4;
        /* Inside body: indices 0..k-1 are w_{k-1}..w_0, index k+pad is x. */
        spine[0] = fn_name;
        spine[1] = b_index(t, k + pad);
        for (uint32_t j = 0; j < k; ++j) spine[2 + j] = b_index(t, k - 1u - j);
        TcTerm body = b_apply(t, spine, k + 2u);
        /* Wrap in k lambdas (w_j), pad lambdas (u_r), and outer lambda (x),
         * then check the body under concrete a as well. */
        TcTerm lam_term = body;
        for (uint32_t j = 0; j < k + pad + 1u; ++j) lam_term = b_lam(t, lam_term);
        TcTerm expected_pi = app1(t, sym_p, chain_f(t, sym_f, b_index(t, k + pad), depth + k));
        for (uint32_t j = k; j-- > 0;) {
            TcTerm dom = app1(t, sym_p, chain_f(t, sym_f, b_index(t, pad + j), depth + j));
            expected_pi = b_pi(t, dom, expected_pi);
        }
        for (uint32_t r = 0; r < pad; ++r) expected_pi = b_pi(t, ty_b, expected_pi);
        expected_pi = b_pi(t, ty_t, expected_pi);

        /* Pass distinct concrete `a` via direct spine (@apply fn a (MkP ...) ...). */
        spine[0] = fn_name;
        spine[1] = a;
        for (uint32_t j = 0; j < k; ++j)
            spine[2 + j] = app1(t, mkp, chain_f(t, sym_f, a, depth + j));
        TcTerm direct_call = b_apply(t, spine, k + 2u);
        TcTerm direct_sort = app1(t, sym_p, chain_f(t, sym_f, a, depth + k));
        assert(tc_formed_in(t, &view, direct_call, direct_sort, scope, &work) == TC_DECIDED_ADMITTED);

        /* Check nested lambda + open index weakening (disable row cache via declarations = 0 for i > 0). */
        ProgramView fresh_view = view;
        fresh_view.declarations = 0;
        assert(tc_formed_in(t, &fresh_view, lam_term, expected_pi, scope, &work) == TC_DECIDED_ADMITTED);

        /* Check 5-field dependent constructor Mk5 at distinct `a`. */
        TcTerm mk5_items[6];
        mk5_items[0] = mk5;
        mk5_items[1] = a;
        for (uint32_t j = 0; j < 4; ++j)
            mk5_items[2 + j] = app1(t, mkp, chain_f(t, sym_f, a, depth + j));
        TcTerm mk5_term = expr(t, mk5_items, 6);
        TcTerm mk5_sort = app1(t, sym_p, chain_f(t, sym_f, a, depth + 4));
        assert(tc_formed_in(t, &view, mk5_term, mk5_sort, scope, &work) == TC_DECIDED_ADMITTED);
    }

    if (controls) {
        /* Control 1: mixed Pi + Arrow + Pi dependent spine in TC_BINDER_APPLY. */
        TcTerm mixed_sort = b_pi(t, ty_t,
            b_arrow(t, ty_b,
                b_pi(t, app1(t, sym_p, chain_f(t, sym_f, b_index(t, 0), 3)),
                     app1(t, sym_p, chain_f(t, sym_f, b_index(t, 1), 4)))));
        TcTerm n1 = tc_integer(t, 1);
        TcTerm mix_name = tc_binding_form(t, TC_BINDER_NAME, &n1, 1);
        TcSortEntry mix_entries[2] = {{fn_name, op_sort}, {mix_name, mixed_sort}};
        TcOpenScope mix_scope = {mix_entries, 2};
        TcTerm a0 = make_nat(t, zero, suc, 1);
        TcTerm a1 = make_nat(t, zero, suc, 2);
        TcTerm good_mix[4] = {mix_name, a0, b0, app1(t, mkp, chain_f(t, sym_f, a0, 3))};
        TcTerm good_mix_sort = app1(t, sym_p, chain_f(t, sym_f, a0, 4));
        assert(tc_formed_in(t, &view, b_apply(t, good_mix, 4), good_mix_sort, mix_scope, &work) == TC_DECIDED_ADMITTED);

        /* Control 2 (negative): mixed spine wrong dependent argument. */
        TcTerm bad_mix_arg[4] = {mix_name, a0, b0, app1(t, mkp, chain_f(t, sym_f, a1, 3))};
        assert(tc_formed_in(t, &view, b_apply(t, bad_mix_arg, 4), good_mix_sort, mix_scope, &work) == TC_DECIDED_DECLINED);

        /* Control 3 (negative): mixed spine wrong result sort. */
        TcTerm bad_mix_sort = app1(t, sym_p, chain_f(t, sym_f, a1, 4));
        assert(tc_formed_in(t, &view, b_apply(t, good_mix, 4), bad_mix_sort, mix_scope, &work) == TC_DECIDED_DECLINED);

        /* Control 4 (negative): dependent Pi spine wrong last argument. */
        spine[0] = fn_name;
        spine[1] = a0;
        for (uint32_t j = 0; j < k; ++j)
            spine[2 + j] = app1(t, mkp, chain_f(t, sym_f, j + 1 == k ? a1 : a0, depth + j));
        assert(tc_formed_in(t, &view, b_apply(t, spine, k + 2u),
                            app1(t, sym_p, chain_f(t, sym_f, a0, depth + k)), scope, &work) == TC_DECIDED_DECLINED);

        /* Control 5 (negative): open TC_BINDER_INDEX with off-by-one binder rank. */
        TcTerm bad_idx_lam = b_lam(t, b_lam(t, b_lam(t, b_index(t, 1))));
        TcTerm idx_pi = b_pi(t, ty_t, b_pi(t, app1(t, sym_p, b_index(t, 0)),
                             b_pi(t, ty_b, app1(t, sym_p, chain_f(t, sym_f, b_index(t, 2), 1)))));
        assert(tc_formed_in(t, &view, bad_idx_lam, idx_pi, scope, &work) == TC_DECIDED_DECLINED);

        /* Control 6 (negative): 5-field constructor Mk5 wrong field & wrong result. */
        TcTerm bad_mk5[6] = {
            mk5, a0,
            app1(t, mkp, chain_f(t, sym_f, a0, depth + 0)),
            app1(t, mkp, chain_f(t, sym_f, a0, depth + 1)),
            app1(t, mkp, chain_f(t, sym_f, a1, depth + 2)),
            app1(t, mkp, chain_f(t, sym_f, a0, depth + 3)),
        };
        assert(tc_formed_in(t, &view, expr(t, bad_mk5, 6),
                            app1(t, sym_p, chain_f(t, sym_f, a0, depth + 4)), scope, &work) == TC_DECIDED_DECLINED);

        /* Control 7: @apply-computed dependent sort (constructor At + computed Pi range). */
        TcTerm fam = b_lam(t, app1(t, sym_p, chain_f(t, sym_f, b_index(t, 0), 2)));
        TcTerm at_items[4] = {sym(t, "At"), fam, a0, app1(t, mkp, chain_f(t, sym_f, a0, 2))};
        assert(tc_formed_in(t, &view, expr(t, at_items, 4),
                            app1(t, sym_p, chain_f(t, sym_f, a0, 2)), scope, &work) == TC_DECIDED_ADMITTED);
        TcTerm bad_at[4] = {sym(t, "At"), fam, a0, app1(t, mkp, chain_f(t, sym_f, a1, 2))};
        assert(tc_formed_in(t, &view, expr(t, bad_at, 4),
                            app1(t, sym_p, chain_f(t, sym_f, a0, 2)), scope, &work) == TC_DECIDED_DECLINED);

        /* Control 8: TC_BINDER_APPLY whose Pi body computes a sort via @apply. */
        TcTerm comp_pi_sort = b_pi(t, b_arrow(t, ty_t, str(t, "Sort")),
            b_pi(t, ty_t,
                b_pi(t, b_apply(t, (TcTerm[]){b_index(t, 1), b_index(t, 0)}, 2),
                     b_apply(t, (TcTerm[]){b_index(t, 2), b_index(t, 1)}, 2))));
        TcTerm n2 = tc_integer(t, 2);
        TcTerm comp_name = tc_binding_form(t, TC_BINDER_NAME, &n2, 1);
        TcSortEntry comp_entries[1] = {{comp_name, comp_pi_sort}};
        TcOpenScope comp_scope = {comp_entries, 1};
        TcTerm comp_call[4] = {comp_name, fam, a0, app1(t, mkp, chain_f(t, sym_f, a0, 2))};
        assert(tc_formed_in(t, &view, b_apply(t, comp_call, 4),
                            app1(t, sym_p, chain_f(t, sym_f, a0, 2)), comp_scope, &work) == TC_DECIDED_ADMITTED);
        TcTerm bad_comp_call[4] = {comp_name, fam, a0, app1(t, mkp, chain_f(t, sym_f, a1, 2))};
        assert(tc_formed_in(t, &view, b_apply(t, bad_comp_call, 4),
                            app1(t, sym_p, chain_f(t, sym_f, a0, 2)), comp_scope, &work) == TC_DECIDED_DECLINED);

        /* Control 9: wide (> 64) dependent Pi-spine exercises the >64 fallback cleanly. */
        enum { WIDE_K = 70 };
        TcTerm wide_sort = build_dep_pi_spine(t, WIDE_K, 4);
        TcTerm n3 = tc_integer(t, 3);
        TcTerm wide_name = tc_binding_form(t, TC_BINDER_NAME, &n3, 1);
        TcSortEntry wide_entries[1] = {{wide_name, wide_sort}};
        TcOpenScope wide_scope = {wide_entries, 1};
        TcTerm wide_spine[WIDE_K + 2];
        wide_spine[0] = wide_name;
        wide_spine[1] = a0;
        for (uint32_t j = 0; j < WIDE_K; ++j)
            wide_spine[2 + j] = app1(t, mkp, chain_f(t, sym_f, a0, 4 + j));
        assert(tc_formed_in(t, &view, b_apply(t, wide_spine, WIDE_K + 2),
                            app1(t, sym_p, chain_f(t, sym_f, a0, 4 + WIDE_K)), wide_scope, &work) == TC_DECIDED_ADMITTED);
        wide_spine[2 + WIDE_K - 1] = app1(t, mkp, chain_f(t, sym_f, a1, 4 + WIDE_K - 1));
        assert(tc_formed_in(t, &view, b_apply(t, wide_spine, WIDE_K + 2),
                            app1(t, sym_p, chain_f(t, sym_f, a0, 4 + WIDE_K)), wide_scope, &work) == TC_DECIDED_DECLINED);

        /* Control 10: closed reducible argument under a call-free dependent domain/codomain.
         * (a) Used sort slot: fn_red : Pi(x : Sort, Pi(y : x, x)) with x := ((lam z. T) a0)
         *     and subsequent bound index y := #0. Must reduce x immediately with exact budget.
         * (b) Used term slot: fn_tred : Pi(x : T, Pi(y : P x, P x)) with x := ((lam z. a0) a0)
         *     and subsequent bound index y := #0 under lam (y : P a0).
         * (c) Irrelevant slot: fn_irr : Pi(u : T, Pi(v : T, T)) with u := ((lam z. z) a0)
         *     keeps the delayed path without over-restricting unused slots. */
        TcTerm red_t = b_apply(t, (TcTerm[]){b_lam(t, ty_t), a0}, 2);
        TcTerm red_deep = ty_t;
        for (uint32_t d = 0; d < 12; ++d)
            red_deep = b_apply(t, (TcTerm[]){b_lam(t, red_deep), a0}, 2);
        TcTerm red_pi = b_pi(t, str(t, "Sort"), b_pi(t, b_index(t, 0), b_index(t, 1)));
        TcTerm n4 = tc_integer(t, 4);
        TcTerm red_name = tc_binding_form(t, TC_BINDER_NAME, &n4, 1);
        TcSortEntry red_entries[1] = {{red_name, red_pi}};
        TcOpenScope red_scope = {red_entries, 1};
        TcTerm red_body = b_lam(t, b_apply(t, (TcTerm[]){red_name, red_t, b_index(t, 0)}, 3));
        work = 1000000;
        assert(tc_formed_in(t, &view, red_body, b_pi(t, ty_t, ty_t), red_scope, &work) == TC_DECIDED_ADMITTED);
        work = 1000000;
        assert(tc_formed_in(t, &view, red_body, b_pi(t, ty_b, ty_t), red_scope, &work) == TC_DECIDED_DECLINED);
        /* Tight budget must interrupt reduction of red_deep instead of bypassing tc_computed_sort. */
        TcTerm red_deep_body = b_lam(t, b_apply(t, (TcTerm[]){red_name, red_deep, b_index(t, 0)}, 3));
        uint64_t tight = 8;
        assert(tc_formed_in(t, &view, red_deep_body, b_pi(t, ty_t, ty_t), red_scope, &tight) == TC_DECIDED_INTERRUPTED);
        work = 1000000;
        assert(tc_formed_in(t, &view, red_deep_body, b_pi(t, ty_t, ty_t), red_scope, &work) == TC_DECIDED_ADMITTED);
        /* Used term-valued reducible argument under a call-free dependent domain (P #0). */
        TcTerm red_a0 = b_apply(t, (TcTerm[]){b_lam(t, b_index(t, 0)), a0}, 2);
        TcTerm tred_pi = b_pi(t, ty_t, b_pi(t, app1(t, sym_p, b_index(t, 0)), app1(t, sym_p, b_index(t, 1))));
        TcTerm n6 = tc_integer(t, 6);
        TcTerm tred_name = tc_binding_form(t, TC_BINDER_NAME, &n6, 1);
        TcSortEntry tred_entries[1] = {{tred_name, tred_pi}};
        TcOpenScope tred_scope = {tred_entries, 1};
        TcTerm tred_body = b_lam(t, b_apply(t, (TcTerm[]){tred_name, red_a0, b_index(t, 0)}, 3));
        work = 1000000;
        assert(tc_formed_in(t, &view, tred_body, b_pi(t, app1(t, sym_p, a0), app1(t, sym_p, a0)),
                            tred_scope, &work) == TC_DECIDED_ADMITTED);
        work = 1000000;
        assert(tc_formed_in(t, &view, tred_body, b_pi(t, app1(t, sym_p, a1), app1(t, sym_p, a0)),
                            tred_scope, &work) == TC_DECIDED_DECLINED);
        /* Unused/irrelevant slot with closed reducible argument stays admitted cleanly. */
        TcTerm irr_pi = b_pi(t, ty_t, b_pi(t, ty_t, ty_t));
        TcTerm n5 = tc_integer(t, 5);
        TcTerm irr_name = tc_binding_form(t, TC_BINDER_NAME, &n5, 1);
        TcSortEntry irr_entries[1] = {{irr_name, irr_pi}};
        TcOpenScope irr_scope = {irr_entries, 1};
        TcTerm irr_body = b_lam(t, b_apply(t, (TcTerm[]){irr_name, red_a0, b_index(t, 0)}, 3));
        work = 1000000;
        assert(tc_formed_in(t, &view, irr_body, b_pi(t, ty_t, ty_t), irr_scope, &work) == TC_DECIDED_ADMITTED);
        work = 1000000;
        assert(tc_formed_in(t, &view, irr_body, b_pi(t, ty_b, ty_t), irr_scope, &work) == TC_DECIDED_DECLINED);
    }

    free(spine);
    tc_judgments_free(read.judgments);
    tc_program_free(program);
    tc_terms_free(t);
    return 1;
}

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--bench") == 0) {
        uint32_t n = (uint32_t)strtoul(argv[2], NULL, 10);
        build_program_and_run(n, 24, false);
        printf("PASS: tcalc formation place bench N=%u\n", n);
        return 0;
    }
    build_program_and_run(8, 12, true);
    build_program_and_run(16, 16, false);
    puts("PASS: tcalc formation place controls (Pi-spine, telescopes, open index weakening, computed sorts)");
    return 0;
}
