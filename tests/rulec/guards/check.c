/* Adversarial and scaling controls for rulec DAG-decided, trial-complement,
 * and finite-set collapsed TEST_DIFFERENT guards. */
#include "rc_rt.h"
#include "rc_atoms.h"
#include "guards_ids.h"
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int failures = 0;

typedef struct { RcK k; T *vals[16]; int n; } Collect;
static void collect_fn(const RcK *at, T *v) {
    Collect *c = (Collect *)(void *)at;
    if (c->n < 16) c->vals[c->n++] = v;
}

static void expect_nd(const char *label, T *a0, int want_n, T *const *want) {
    T *args[1] = {a0};
    Collect col = {{collect_fn}, {0}, 0};
    rc_solve(C_nd_guard, args, &col.k);
    if (col.n != want_n) {
        fprintf(stderr, "FAIL %s: expected %d answers, got %d\n", label, want_n, col.n);
        failures++;
        return;
    }
    for (int i = 0; i < want_n; i++) {
        if (!rc_atoms_equal(col.vals[i], want[i])) {
            fprintf(stderr, "FAIL %s: answer %d mismatch\n", label, i);
            failures++;
            return;
        }
    }
}

static void expect_eq(const char *label, T *got, T *want) {
    if (!want) {
        if (got != NULL) {
            fprintf(stderr, "FAIL %s: expected NULL (refusal), got non-NULL\n", label);
            failures++;
        }
        return;
    }
    if (!got || !rc_atoms_equal(got, want)) {
        fprintf(stderr, "FAIL %s: unexpected result (got=%p)\n", label, (void *)got);
        failures++;
    }
}

static T *call1(int j, T *a0) {
    T *args[1] = {a0};
    return rc_call(j, args);
}

static T *call2(int j, T *a0, T *a1) {
    T *args[2] = {a0, a1};
    return rc_call(j, args);
}

static T *mk_cp(int64_t v) {
    return rc_mk1(C__cp_1_, rc_atoms_int(C_other_integer, v));
}

static T *mk_alt(int64_t v) {
    return rc_mk1(C__alt_1_, rc_atoms_int(C_other_integer, v));
}

static T *mk_cons(T *h, T *t) {
    return rc_mk2(C__cons_2_, h, t);
}

int main(int argc, char **argv) {
    rc_runtime_init(0);
    rc_atoms_source_ctors(C__cons_2_, C__cp_1_, C_nil);

    if (argc == 3 && strcmp(argv[1], "--bench") == 0) {
        long iters = atol(argv[2]);
        T *probe = mk_cp(42);
        T *probe_k = RC_NUL_symbolic(C_k4);
        long hits = 0;
        for (long i = 0; i < iters; i++) {
            T *r = call1(C_bench_guard, (i & 1) ? probe : probe_k);
            if (r) hits++;
        }
        printf("bench iters=%ld hits=%ld\n", iters, hits);
        return hits == iters ? 0 : 1;
    }

    T *ok = RC_NUL_symbolic(C_ok);
    T *hit_ab = RC_NUL_symbolic(C_hit_ab);
    T *hit_a = RC_NUL_symbolic(C_hit_a);
    T *hit_empty = RC_NUL_symbolic(C_hit_empty);
    T *t_match = RC_NUL_symbolic(C_match);
    T *t_nomatch = RC_NUL_symbolic(C_nomatch);
    T *t_nil = RC_NUL_symbolic(C_nil);

    /* 1. DAG-decided deep ground pattern (dag_kw): exact, near-miss, alt tag, cursors. */
    T *ab = mk_cons(mk_cp(97), mk_cons(mk_cp(98), t_nil));
    T *ac = mk_cons(mk_cp(97), mk_cons(mk_cp(99), t_nil));
    T *a_only = mk_cons(mk_cp(97), t_nil);
    expect_eq("dag_kw exact ab", call1(C_dag_kw, ab), hit_ab);
    expect_eq("dag_kw exact (cp 97)", call1(C_dag_kw, mk_cp(97)), hit_a);
    expect_eq("dag_kw near-miss ac", call1(C_dag_kw, ac), ok);
    expect_eq("dag_kw prefix a_only", call1(C_dag_kw, a_only), ok);
    expect_eq("dag_kw different tag (alt 97)", call1(C_dag_kw, mk_alt(97)), ok);
    expect_eq("dag_kw bare 97", call1(C_dag_kw, rc_atoms_int(C_other_integer, 97)), ok);

    static const uint8_t src_ab[] = "ab";
    rc_atoms_set_source(src_ab, 2);
    expect_eq("dag_kw cursor ab", call1(C_dag_kw, rc_atoms_cursor(0)), hit_ab);
    static const uint8_t src_ac[] = "ac";
    rc_atoms_set_source(src_ac, 2);
    expect_eq("dag_kw cursor ac", call1(C_dag_kw, rc_atoms_cursor(0)), ok);

    /* 2. Undecided unary-imm finite set: signs, 0, holes, duplicates, high scalars, alt tag, big int, cursor. */
    int64_t blocked_cp[] = {-5, -1, 0, 2, 95, 97, 99, 128512, 1114111};
    for (size_t i = 0; i < sizeof blocked_cp / sizeof *blocked_cp; i++)
        expect_eq("fs_unary blocked", call1(C_fs_unary, mk_cp(blocked_cp[i])), NULL);
    int64_t allowed_cp[] = {-6, -4, -2, 1, 3, 94, 96, 98, 100, 128511, 128513, 1114110, (INT64_C(1) << 62) + 5};
    for (size_t i = 0; i < sizeof allowed_cp / sizeof *allowed_cp; i++)
        expect_eq("fs_unary allowed", call1(C_fs_unary, mk_cp(allowed_cp[i])), ok);
    /* Same numeric payload with a different constructor tag must NOT be rejected. */
    expect_eq("fs_unary alt(97) allowed", call1(C_fs_unary, mk_alt(97)), ok);
    expect_eq("fs_unary alt(0) allowed", call1(C_fs_unary, mk_alt(0)), ok);
    expect_eq("fs_unary alt(-5) allowed", call1(C_fs_unary, mk_alt(-5)), ok);
    expect_eq("fs_unary bare 97 allowed", call1(C_fs_unary, rc_atoms_int(C_other_integer, 97)), ok);
    expect_eq("fs_unary cursor allowed", call1(C_fs_unary, rc_atoms_cursor(0)), ok);

    /* 3. Two distinct unary tags sharing payloads in the same guard run. */
    expect_eq("fs_two_tags cp(97) blocked", call1(C_fs_two_tags, mk_cp(97)), NULL);
    expect_eq("fs_two_tags cp(98) blocked", call1(C_fs_two_tags, mk_cp(98)), NULL);
    expect_eq("fs_two_tags cp(99) allowed", call1(C_fs_two_tags, mk_cp(99)), ok);
    expect_eq("fs_two_tags alt(97) blocked", call1(C_fs_two_tags, mk_alt(97)), NULL);
    expect_eq("fs_two_tags alt(98) allowed", call1(C_fs_two_tags, mk_alt(98)), ok);
    expect_eq("fs_two_tags alt(99) blocked", call1(C_fs_two_tags, mk_alt(99)), NULL);

    /* 4. Bare immediate finite set: both signs, 0, holes, high outlier, non-immediate. */
    int64_t blocked_bare[] = {-10, -2, 0, 1, 3, 1000000};
    for (size_t i = 0; i < sizeof blocked_bare / sizeof *blocked_bare; i++)
        expect_eq("fs_bare blocked", call1(C_fs_bare, rc_atoms_int(C_other_integer, blocked_bare[i])), NULL);
    int64_t allowed_bare[] = {-11, -3, -1, 2, 4, 999999, 1000001, (INT64_C(1) << 62) + 7};
    for (size_t i = 0; i < sizeof allowed_bare / sizeof *allowed_bare; i++)
        expect_eq("fs_bare allowed", call1(C_fs_bare, rc_atoms_int(C_other_integer, allowed_bare[i])), ok);
    expect_eq("fs_bare cp(0) allowed", call1(C_fs_bare, mk_cp(0)), ok);

    /* 5. Nullary constructor finite set (with duplicate k1). */
    expect_eq("fs_nullary k0 blocked", call1(C_fs_nullary, RC_NUL_symbolic(C_k0)), NULL);
    expect_eq("fs_nullary k1 blocked", call1(C_fs_nullary, RC_NUL_symbolic(C_k1)), NULL);
    expect_eq("fs_nullary k2 blocked", call1(C_fs_nullary, RC_NUL_symbolic(C_k2)), NULL);
    expect_eq("fs_nullary k3 blocked", call1(C_fs_nullary, RC_NUL_symbolic(C_k3)), NULL);
    expect_eq("fs_nullary k4 allowed", call1(C_fs_nullary, RC_NUL_symbolic(C_k4)), ok);
    expect_eq("fs_nullary cp(0) allowed", call1(C_fs_nullary, mk_cp(0)), ok);

    /* 6. Singleton guard unchanged. */
    expect_eq("fs_single cp(97) blocked", call1(C_fs_single, mk_cp(97)), NULL);
    expect_eq("fs_single cp(98) allowed", call1(C_fs_single, mk_cp(98)), ok);
    expect_eq("fs_single alt(97) allowed", call1(C_fs_single, mk_alt(97)), ok);

    /* 7. Intervening binding between two guard runs (step maps cp(98)->k0, so guard1 must block cp(98) before step). */
    expect_eq("fs_intervening cp(97) blocked", call1(C_fs_intervening, mk_cp(97)), NULL);
    expect_eq("fs_intervening cp(98) blocked", call1(C_fs_intervening, mk_cp(98)), NULL);
    expect_eq("fs_intervening cp(99) blocked", call1(C_fs_intervening, mk_cp(99)), NULL);
    expect_eq("fs_intervening cp(100) blocked", call1(C_fs_intervening, mk_cp(100)), NULL);
    expect_eq("fs_intervening cp(95) returns cp(95)", call1(C_fs_intervening, mk_cp(95)), mk_cp(95));

    /* 8. Trial-leaf complementary guard (equal, unequal, and IEEE NaN). */
    expect_eq("trial_eq same cp(97)", call2(C_trial_eq, mk_cp(97), mk_cp(97)), t_match);
    expect_eq("trial_eq diff cp(97) cp(98)", call2(C_trial_eq, mk_cp(97), mk_cp(98)), t_nomatch);
    expect_eq("trial_eq diff tag cp(97) alt(97)", call2(C_trial_eq, mk_cp(97), mk_alt(97)), t_nomatch);
    T *nan_v = rc_atoms_float(C_other_integer, NAN);
    expect_eq("trial_eq NaN same ptr", call2(C_trial_eq, nan_v, nan_v), t_nomatch);
    expect_eq("trial_eq NaN two ptrs", call2(C_trial_eq, nan_v, rc_atoms_float(C_other_integer, NAN)), t_nomatch);
    T *flt1 = rc_atoms_float(C_other_integer, 1.5);
    expect_eq("trial_eq float 1.5 equal", call2(C_trial_eq, flt1, rc_atoms_float(C_other_integer, 1.5)), t_match);

    /* 9. Sequence/empty-expression aliasing negative control: 0-length RC_FLAG_SEQ_SLICE
     * has tag=other_expression, n=3, yet equals () under rc_atoms_equal. Must NOT be falsely
     * admitted by seq_empty.miss! */
    expect_eq("seq_empty empty expr", call1(C_seq_empty, RC_NUL_symbolic(C_other_expression)), hit_empty);
    T *flat1 = rc_mk1(C_other_expression, rc_atoms_int(C_other_integer, 1));
    T *empty_slice = rc_mk3(C_other_expression, flat1, RC_ATOMS_IMM(0), RC_ATOMS_IMM(0));
    empty_slice->flags |= RC_FLAG_SEQ_SLICE;
    expect_eq("seq_empty 0-len slice refused by miss", call1(C_seq_empty, empty_slice), NULL);
    expect_eq("seq_empty non-empty flat allowed", call1(C_seq_empty, flat1), ok);

    /* 10. Mixed unary + nullary bench_guard sanity. */
    expect_eq("bench_guard blocked cp(100)", call1(C_bench_guard, mk_cp(100)), NULL);
    expect_eq("bench_guard blocked k2", call1(C_bench_guard, RC_NUL_symbolic(C_k2)), NULL);
    expect_eq("bench_guard allowed cp(42)", call1(C_bench_guard, mk_cp(42)), ok);
    expect_eq("bench_guard allowed k4", call1(C_bench_guard, RC_NUL_symbolic(C_k4)), ok);

    /* 11. Nondet separated continuations, exact multiplicity and answer order. */
    T *pa = RC_NUL_symbolic(C_pair_a);
    T *pb = RC_NUL_symbolic(C_pair_b);
    T *want_aab[3] = {pa, pa, pb};
    T *want_aa[2] = {pa, pa};
    T *want_b[1] = {pb};
    expect_nd("nd_guard cp(42) -> [pair_a, pair_a, pair_b]", mk_cp(42), 3, want_aab);
    expect_nd("nd_guard cp(97) blocked before nd_dup -> [pair_b]", mk_cp(97), 1, want_b);
    expect_nd("nd_guard cp(99) blocked in continuation -> [pair_b]", mk_cp(99), 1, want_b);
    expect_nd("nd_guard alt(97) allowed in both -> [pair_a, pair_a, pair_b]", mk_alt(97), 3, want_aab);
    expect_nd("nd_guard k0 blocked in rule b -> [pair_a, pair_a]", RC_NUL_symbolic(C_k0), 2, want_aa);
    expect_nd("nd_guard k4 allowed in both -> [pair_a, pair_a, pair_b]", RC_NUL_symbolic(C_k4), 3, want_aab);

    if (failures) {
        fprintf(stderr, "FAIL: %d failure(s)\n", failures);
        return 1;
    }
    puts("PASS: all rulec finite-set, DAG-decided, trial-complement and seq-aliasing guard controls");
    return 0;
}
