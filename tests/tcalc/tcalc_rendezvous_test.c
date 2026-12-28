/* tcalc_rendezvous_test.c - differential correctness, fallback, and scaling
 * benchmark suite for native/tcalc/tcalc_rendezvous.{h,c}. */
#define _POSIX_C_SOURCE 200809L

#include "tcalc_core.h"
#include "tcalc_records.h"
#include "tcalc_rendezvous.h"
#include "tcalc_syntax.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int g_passed = 0;
static int g_failed = 0;

static void check(bool ok, const char *what) {
    if (ok) {
        ++g_passed;
    } else {
        fprintf(stderr, "FAIL: %s\n", what);
        ++g_failed;
    }
}

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

static TcInterpretation make_interp(TcObserve obs, uint64_t budget) {
    return (TcInterpretation){
        .step = TC_STEP_ONE,
        .ask = TC_ASK_AFTER_TELLS,
        .store = TC_STORE_MULTISET,
        .matches = TC_MATCHES_SYMMETRIC,
        .budget = budget,
        .backend = TC_BACKEND_C,
        .observe = obs,
        .schedule = RUN_SCHEDULE_CANONICAL,
        .shortcuts = TC_SHORTCUTS_TAKEN,
    };
}

static TcProgram *parse_or_fail(TcTerms *terms, const char *src, const char *label) {
    TcDeclarations decl = {0};
    TcSyntaxError err = {0};
    TcProgram *p = tc_read_program(terms, src, strlen(src), &decl, &err);
    free(decl.region);
    if (decl.judgments) tc_judgments_free(decl.judgments);
    if (!p) {
        fprintf(stderr, "PARSE FAIL (%s) at %zu:%zu: %s\n",
                label, err.line, err.column, err.message);
        ++g_failed;
    }
    return p;
}

static void sort_term_buf(const TcTerms *t, TcTerm *a, size_t n) {
    if (n <= 1u) return;
    if (n <= 16u) {
        for (size_t i = 1u; i < n; ++i) {
            TcTerm v = a[i];
            size_t j = i;
            while (j > 0u && tc_term_order(t, a[j - 1u], v) > 0) {
                a[j] = a[j - 1u];
                --j;
            }
            a[j] = v;
        }
        return;
    }
    TcTerm *tmp = malloc(n * sizeof(*tmp));
    if (!tmp) return;
    for (size_t w = 1u; w < n; w *= 2u) {
        for (size_t lo = 0u; lo < n; lo += 2u * w) {
            size_t mid = lo + w < n ? lo + w : n;
            size_t hi = lo + 2u * w < n ? lo + 2u * w : n;
            size_t i = lo, j = mid, k = lo;
            while (i < mid && j < hi)
                tmp[k++] = tc_term_order(t, a[i], a[j]) <= 0 ? a[i++] : a[j++];
            while (i < mid) tmp[k++] = a[i++];
            while (j < hi) tmp[k++] = a[j++];
        }
        memcpy(a, tmp, n * sizeof(*a));
    }
    free(tmp);
}

static bool multisets_equal(const TcTerms *t, const TcTerm *a, size_t na,
                            const TcTerm *b, size_t nb) {
    if (na != nb) return false;
    if (na == 0u) return true;
    TcTerm *sa = malloc(na * sizeof(*sa));
    TcTerm *sb = malloc(nb * sizeof(*sb));
    if (!sa || !sb) { free(sa); free(sb); return false; }
    memcpy(sa, a, na * sizeof(*sa));
    memcpy(sb, b, nb * sizeof(*sb));
    sort_term_buf(t, sa, na);
    sort_term_buf(t, sb, nb);
    bool eq = memcmp(sa, sb, na * sizeof(*sa)) == 0;
    free(sa);
    free(sb);
    return eq;
}

static void print_multiset(const TcTerms *t, const char *tag, const TcTerm *a, size_t n) {
    fprintf(stderr, "  %s (%zu):", tag, n);
    for (size_t i = 0u; i < n && i < 12u; ++i) {
        fprintf(stderr, " ");
        tc_print(t, a[i], stderr);
    }
    if (n > 12u) fprintf(stderr, " ...");
    fprintf(stderr, "\n");
}

/* Runs a confluent program under tc_explore (observe=final), fast rendezvous,
 * and canonical_min rendezvous, verifying exact multiset parity on all 3. */
static void verify_confluent_parity(const char *label, const char *src) {
    TcTerms *terms = tc_terms_new();
    TcProgram *prog = parse_or_fail(terms, src, label);
    if (!prog) { tc_terms_free(terms); return; }

    ProgramView view = tc_program_view(prog);
    TcInterpretation how = make_interp(TC_OBSERVE_FINAL, 100000u);

    check(tc_rendezvous_program_eligible(terms, &view, &how, true, SPACE_OBSERVER_TIMED), label);
    check(tc_rendezvous_program_eligible(terms, &view, &how, false, SPACE_OBSERVER_BAG), label);

    TcOutcomes *ref = tc_explore(prog, &how);
    check(ref != NULL && tc_outcomes_finished(ref) && tc_outcomes_count(ref) == 1u, label);
    size_t ref_n = 0u;
    const TcTerm *ref_atoms = (ref && tc_outcomes_count(ref) == 1u)
        ? tc_outcome_atoms(ref, 0u, &ref_n) : NULL;

    size_t init_n = 0u;
    const TcTerm *init_atoms = tc_program_atoms(prog, &init_n);

    for (int mode = 0; mode < 2; ++mode) {
        bool canon = (mode == 1);
        TcRendezvousIndex *idx = tc_rendezvous_new(terms, &view);
        check(idx != NULL, label);
        if (!idx) continue;

        TcRendezvousStatus ast = tc_rendezvous_add_atoms(idx, init_atoms, init_n);
        check(ast == TC_REND_OK, label);

        uint64_t budget = 100000u;
        bool quiescent = false, fallback = false;
        TcRendezvousStatus rst = tc_rendezvous_run_to_quiescence(
            idx, canon, &budget, &quiescent, &fallback);
        check(rst == TC_REND_OK && quiescent && !fallback, label);

        size_t got_n = 0u;
        TcTerm *got = tc_rendezvous_snapshot_atoms(idx, &got_n);
        bool eq = ref_atoms != NULL && got != NULL && multisets_equal(terms, got, got_n, ref_atoms, ref_n);
        if (!eq) {
            fprintf(stderr, "MISMATCH (%s, canonical_min=%d):\n", label, mode);
            if (ref_atoms) print_multiset(terms, "expected", ref_atoms, ref_n);
            if (got) print_multiset(terms, "got", got, got_n);
        }
        check(eq, label);
        free(got);
        tc_rendezvous_free(idx);
    }

    tc_outcomes_free(ref);
    tc_program_free(prog);
    tc_terms_free(terms);
}


/* Verifies exact step-by-step trace parity between canonical_min rendezvous
 * and tc_explore(observe=run, schedule=canonical). */
static void verify_canonical_trace_parity(const char *label, const char *src) {
    TcTerms *terms = tc_terms_new();
    TcProgram *prog = parse_or_fail(terms, src, label);
    if (!prog) { tc_terms_free(terms); return; }

    ProgramView view = tc_program_view(prog);
    TcInterpretation how = make_interp(TC_OBSERVE_RUN, 100000u);
    TcOutcomes *ref = tc_explore(prog, &how);
    check(ref != NULL && tc_outcomes_finished(ref) && tc_outcomes_count(ref) >= 1u, label);

    TcRendezvousIndex *idx = tc_rendezvous_new(terms, &view);
    size_t init_n = 0u;
    const TcTerm *init_atoms = tc_program_atoms(prog, &init_n);
    check(idx && tc_rendezvous_add_atoms(idx, init_atoms, init_n) == TC_REND_OK, label);

    size_t step_count = ref ? tc_outcomes_count(ref) : 0u;
    uint64_t budget = 100000u;
    for (size_t s = 0u; s < step_count; ++s) {
        size_t ref_n = 0u;
        const TcTerm *ref_atoms = tc_outcome_atoms(ref, s, &ref_n);
        size_t got_n = 0u;
        TcTerm *got = tc_rendezvous_snapshot_atoms(idx, &got_n);
        bool eq = got != NULL && multisets_equal(terms, got, got_n, ref_atoms, ref_n);
        if (!eq) {
            fprintf(stderr, "TRACE MISMATCH (%s, step %zu/%zu):\n", label, s, step_count);
            print_multiset(terms, "expected", ref_atoms, ref_n);
            if (got) print_multiset(terms, "got", got, got_n);
        }
        check(eq, label);
        free(got);

        if (s + 1u < step_count) {
            bool fired = false;
            TcRendezvousStatus st = tc_rendezvous_fire_one(idx, true, &budget, &fired);
            check(st == TC_REND_OK && fired, label);
        }
    }
    bool fired_after = true;
    check(tc_rendezvous_fire_one(idx, true, &budget, &fired_after) == TC_REND_OK && !fired_after, label);

    tc_rendezvous_free(idx);
    tc_outcomes_free(ref);
    tc_program_free(prog);
    tc_terms_free(terms);
}


/* ======================================================================
 * Test Group 1: Rho.module reflective-await programs
 * ====================================================================== */

static void test_group_rho_reflective_await(void) {
    const char *hdr =
        "(step one) (space multiset)\n"
        "(normal-cancel (NQuote (PDrop $x)) $x)\n"
        "(normal-carrier PPar bag flatten (unit (PZero)) open)\n";

    /* 1a. Basic comm with 0 fixed transforms */
    {
        char buf[1024];
        snprintf(buf, sizeof(buf), "%s"
            "(await (x0. (clauses (take (POutput (NQuote (PZero)) x0)) (make x0))))\n"
            "(POutput (NQuote (PZero)) (POutput (NQuote (PZero)) (PZero)))\n", hdr);
        verify_confluent_parity("rho_basic_comm", buf);
        verify_canonical_trace_parity("rho_basic_comm_trace", buf);
    }

    /* 1b. Strict-core static PDrop(NQuote(...)) stays inert (one-directional) */
    {
        char buf[1024];
        snprintf(buf, sizeof(buf), "%s"
            "(await (x0. (clauses (take (POutput (NQuote (PZero)) x0)) (make x0))))\n"
            "(POutput (NQuote (PZero)) (PDrop (NQuote (POutput (NQuote (PZero)) (PZero)))))\n", hdr);
        verify_confluent_parity("rho_static_drop_inert", buf);
    }

    /* 1c. Nested dynamic channel comm + quoted receiver activated on drop */
    {
        char buf[2048];
        snprintf(buf, sizeof(buf), "%s"
            "(POutput (NQuote (PZero)) "
            "  (await (x0. (clauses (take (POutput (NQuote (POutput (NQuote (PZero)) (PZero))) x0)) (make x0)))))\n"
            "(await (x0. (clauses (take (POutput (NQuote (PZero)) x0)) (make x0))))\n"
            "(POutput (NQuote (POutput (NQuote (PZero)) (PZero))) (POutput (NQuote (PZero)) (PZero)))\n", hdr);
        verify_confluent_parity("rho_nested_dynamic_comm", buf);
        verify_canonical_trace_parity("rho_nested_dynamic_comm_trace", buf);
    }

    /* 1d. Dynamic QuoteDrop cancellation + open-carrier PPar flattening & PZero stripping */
    {
        char buf[2048];
        snprintf(buf, sizeof(buf), "%s"
            "(await (x0. (clauses (take (POutput (NQuote (PZero)) x0)) "
            "  (make (PPar (POutput (NQuote x0) (PZero)) (PZero) (Tag x0))))))\n"
            "(await (y0. (clauses (take (POutput (NQuote (PZero)) y0)) (make (Received y0)))))\n"
            "(POutput (NQuote (PZero)) (PDrop (NQuote (PZero))))\n", hdr);
        verify_canonical_trace_parity("rho_cancel_and_open_carrier", buf);
    }

    /* 1e. Persistent `whenever` server draining 5 sends */
    {
        char buf[2048];
        snprintf(buf, sizeof(buf), "%s"
            "(whenever (x0. (clauses (take (POutput (NQuote (PZero)) x0)) (make (Served x0)))))\n"
            "(POutput (NQuote (PZero)) (M 1))\n"
            "(POutput (NQuote (PZero)) (M 2))\n"
            "(POutput (NQuote (PZero)) (M 3))\n"
            "(POutput (NQuote (PZero)) (M 4))\n"
            "(POutput (NQuote (PZero)) (M 5))\n", hdr);
        verify_confluent_parity("rho_whenever_server_5", buf);
        verify_canonical_trace_parity("rho_whenever_server_5_trace", buf);
    }

    /* 1f. 2-way nondeterministic race: verify exact canonical_min vs tc_explore
     * AND verify fast mode hits one of the 2 valid outcomes! */
    {
        char buf[2048];
        snprintf(buf, sizeof(buf), "%s"
            "(await (x0. (clauses (take (POutput (NQuote (PZero)) x0)) (make x0))))\n"
            "(POutput (NQuote (PZero)) (PZero))\n"
            "(POutput (NQuote (PZero)) (POutput (NQuote (PZero)) (PZero)))\n", hdr);

        verify_canonical_trace_parity("rho_race_2way_canonical", buf);

        TcTerms *terms = tc_terms_new();
        TcProgram *prog = parse_or_fail(terms, buf, "rho_race_2way_outcomes");
        ProgramView view = tc_program_view(prog);
        TcInterpretation all_how = make_interp(TC_OBSERVE_OUTCOMES, 100000u);
        TcOutcomes *all = tc_explore(prog, &all_how);
        check(all && tc_outcomes_finished(all) && tc_outcomes_count(all) == 2u, "rho_race_2way_has_2_outcomes");

        TcRendezvousIndex *idx = tc_rendezvous_new(terms, &view);
        size_t init_n = 0u;
        const TcTerm *init_atoms = tc_program_atoms(prog, &init_n);
        check(tc_rendezvous_add_atoms(idx, init_atoms, init_n) == TC_REND_OK, "rho_race_add");
        uint64_t budget = 10000u;
        bool q = false, fb = false;
        check(tc_rendezvous_run_to_quiescence(idx, false, &budget, &q, &fb) == TC_REND_OK && q && !fb,
              "rho_race_fast_quiescent");
        size_t gn = 0u;
        TcTerm *got = tc_rendezvous_snapshot_atoms(idx, &gn);
        bool matches_one = false;
        for (size_t oi = 0u; all && oi < tc_outcomes_count(all); ++oi) {
            size_t on = 0u;
            const TcTerm *oa = tc_outcome_atoms(all, oi, &on);
            if (multisets_equal(terms, got, gn, oa, on)) matches_one = true;
        }
        check(matches_one, "rho_race_fast_matches_valid_outcome");
        free(got);
        tc_rendezvous_free(idx);
        tc_outcomes_free(all);
        tc_program_free(prog);
        tc_terms_free(terms);
    }

    /* 1g. Multi-waiter + multi-message race on same key + independent channel:
     * exercises exact S-dependent prefix-tie edge cases in canonical_min! */
    {
        char buf[2048];
        snprintf(buf, sizeof(buf), "%s"
            "(await (x0. (clauses (take (POutput (NQuote (PZero)) x0)) (make (A x0)))))\n"
            "(await (x0. (clauses (take (POutput (NQuote (PZero)) x0)) (make))))\n"
            "(POutput (NQuote (PZero)) (V 1))\n"
            "(POutput (NQuote (PZero)) (V 2))\n"
            "(POutput (NQuote (PZero)) (V 3))\n"
            "(await (x0. (clauses (take (POutput (NQuote (C2)) x0)) (make (B x0)))))\n"
            "(POutput (NQuote (C2)) (V 9))\n", hdr);
        verify_canonical_trace_parity("rho_multi_waiter_race_trace", buf);
    }
}

/* ======================================================================
 * Test Group 2: Non-Rho DirectChan, Multi-Key, Multi-Payload, 0-Key, etc.
 * ====================================================================== */

static void test_group_generic_languages(void) {
    /* 2a. Non-Rho DirectChan (0 fixed transforms, direct payload) */
    verify_confluent_parity("direct_chan",
        "(step one) (space multiset)\n"
        "(normal-carrier Bag bag flatten (unit (Empty)) open)\n"
        "(Emit (C1) (V1))\n"
        "(await (x0. (clauses (take (Emit (C1) x0)) (make (Done x0)))))\n");

    /* 2b. Multi-key (Recv k1 k2 x0) with non-matching distractor */
    verify_confluent_parity("multi_key_recv",
        "(step one) (space multiset)\n"
        "(Recv k1 k2 payload_ok)\n"
        "(Recv k1 k3 payload_miss)\n"
        "(await (x0. (clauses (take (Recv k1 k2 x0)) (make (Got x0)))))\n");

    /* 2c. Multi-payload (Msg k x0 x1) including permuted binder positions */
    verify_confluent_parity("multi_payload_permuted",
        "(step one) (space multiset)\n"
        "(Msg ch alpha beta)\n"
        "(await (x0. (x1. (clauses (take (Msg ch x1 x0)) (make (Swapped x0 x1))))))\n");

    /* 2d. 0-key (Wait x0) */
    verify_confluent_parity("zero_key_wait",
        "(step one) (space multiset)\n"
        "(Wait hello)\n"
        "(await (x0. (clauses (take (Wait x0)) (make (Woke x0)))))\n");

    /* 2e. 0-payload (Ping k) */
    verify_confluent_parity("zero_payload_ping",
        "(step one) (space multiset)\n"
        "(Ping ch1)\n"
        "(await (take (Ping ch1)) (make (Pong ch1)))\n");

    /* 2f. Multiple schemas on same (head, arity): mask=0x1, mask=0x2, mask=0x0 */
    verify_canonical_trace_parity("multi_schema_same_rel",
        "(step one) (space multiset)\n"
        "(Pair a b)\n"
        "(Pair c b)\n"
        "(Pair a d)\n"
        "(Pair e f)\n"
        "(await (x0. (clauses (take (Pair a x0)) (make (ByLeft x0)))))\n"
        "(await (x0. (clauses (take (Pair x0 b)) (make (ByRight x0)))))\n"
        "(await (x0. (x1. (clauses (take (Pair x0 x1)) (make (Wild x0 x1))))))\n");

    /* 2g. Action memoization cache hits + budget exhaustion & resume */
    {
        TcTerms *terms = tc_terms_new();
        const char *src =
            "(step one) (space multiset)\n"
            "(await (x0. (clauses (take (Send ch x0)) (make (Got x0)))))\n"
            "(Send ch 1) (Send ch 2) (Send ch 3)\n";
        TcProgram *prog = parse_or_fail(terms, src, "memo_and_budget");
        ProgramView view = tc_program_view(prog);
        TcRendezvousIndex *idx = tc_rendezvous_new(terms, &view);
        size_t init_n = 0u;
        const TcTerm *init = tc_program_atoms(prog, &init_n);

        /* Add the same await atom 50 times in separate calls -> 1 miss, >= 49 hits */
        TcTerm await_atom = init[0];
        for (int i = 0; i < 50; ++i) {
            check(tc_rendezvous_add_atom(idx, await_atom, 1u) == TC_REND_OK, "memo_add");
        }
        check(tc_rendezvous_action_cache_misses(idx) == 1u, "memo_1_miss");
        check(tc_rendezvous_action_cache_hits(idx) >= 49u, "memo_49_hits");

        /* Add 3 messages and run with budget=2 -> stops with TC_REND_BUDGET */
        for (size_t i = 1u; i < init_n; ++i) {
            check(tc_rendezvous_add_atom(idx, init[i], 1u) == TC_REND_OK, "budget_add_msg");
        }
        uint64_t b = 2u;
        bool q = false, fb = false;
        check(tc_rendezvous_run_to_quiescence(idx, false, &b, &q, &fb) == TC_REND_BUDGET &&
              !q && !fb && b == 0u && tc_rendezvous_steps_fired(idx) == 2u, "budget_stops_at_2");

        /* Resume with budget=10 -> finishes remaining 1 step cleanly */
        b = 10u;
        check(tc_rendezvous_run_to_quiescence(idx, false, &b, &q, &fb) == TC_REND_OK &&
              q && !fb && tc_rendezvous_steps_fired(idx) == 3u, "budget_resume_quiescent");

        tc_rendezvous_free(idx);
        tc_program_free(prog);
        tc_terms_free(terms);
    }

    /* 2h. SpaceObserverKind lattice & MAM eligibility gates */
    {
        TcTerms *terms = tc_terms_new();
        TcProgram *prog = parse_or_fail(terms, "(step one) (space multiset) (Send c 1)\n", "elig");
        ProgramView view = tc_program_view(prog);
        TcInterpretation how = make_interp(TC_OBSERVE_FINAL, 1000u);

        for (unsigned k = 0u; k < SPACE_OBSERVER_COUNT_KINDS; ++k) {
            check(tc_rendezvous_program_eligible(terms, &view, &how, true, (SpaceObserverKind)k),
                  "eligible_canon_all_observers");
        }
        check(!tc_rendezvous_program_eligible(terms, &view, &how, true, (SpaceObserverKind)99u),
              "reject_invalid_observer");
        check(space_observer_from_fuel(SPACE_OBSERVER_FIRST, 10) == SPACE_OBSERVER_TIMED,
              "observer_from_fuel_finite");
        check(space_observer_from_fuel(SPACE_OBSERVER_FIRST, -1) == SPACE_OBSERVER_FIRST,
              "observer_from_fuel_unbounded");

        TcInterpretation bad = how;
        bad.store = TC_STORE_SET;
        check(!tc_rendezvous_program_eligible(terms, &view, &bad, true, SPACE_OBSERVER_FIRST), "reject_set_store");
        bad = how;
        bad.step = TC_STEP_EVERY;
        check(!tc_rendezvous_program_eligible(terms, &view, &bad, true, SPACE_OBSERVER_FIRST), "reject_step_every");
        bad = how;
        bad.backend = TC_BACKEND_X86_FLAT;
        check(!tc_rendezvous_program_eligible(terms, &view, &bad, true, SPACE_OBSERVER_FIRST), "reject_x86_flat");

        tc_program_free(prog);
        tc_terms_free(terms);
    }
}

/* ======================================================================
 * Test Group 3: Negative / Fallback Tests
 * ====================================================================== */

static void test_group_negative_fallback(void) {
    /* 3a. Guarded await (check / absent / count / read / tell) */
    const char *guarded_cases[] = {
        "(step one) (space multiset) (Send k 3) (await (take (Send k $x)) (check (< $x 5)) (make (Ok $x)))\n",
        "(step one) (space multiset) (Send k 3) (await (take (Send k $x)) (absent (Block k)) (make (Ok $x)))\n",
        "(step one) (space multiset) (Send k 3) (await (take (Send k $x)) (count 0 (Block k)) (make (Ok $x)))\n",
        "(step one) (space multiset) (Send k 3) (Tag k) (await (take (Send k $x)) (read (Tag k)) (make (Ok $x)))\n",
        "(step one) (space multiset) (Send k 3) (await (take (Send k $x)) (tell (= $x 3)) (make (Ok $x)))\n",
    };
    for (size_t ci = 0u; ci < sizeof(guarded_cases) / sizeof(guarded_cases[0]); ++ci) {
        TcTerms *terms = tc_terms_new();
        TcProgram *prog = parse_or_fail(terms, guarded_cases[ci], "guarded_fallback");
        ProgramView view = tc_program_view(prog);
        TcRendezvousIndex *idx = tc_rendezvous_new(terms, &view);
        size_t init_n = 0u;
        const TcTerm *init = tc_program_atoms(prog, &init_n);
        TcRendezvousStatus st = tc_rendezvous_add_atoms(idx, init, init_n);
        check(st == TC_REND_FALLBACK, "guarded_await_returns_fallback");
        tc_rendezvous_free(idx);
        tc_program_free(prog);
        tc_terms_free(terms);
    }

    /* 3b. Reflective rewrite atom (~> ...) and (x. (~> ...)) */
    const char *rw_cases[] = {
        "(step one) (space multiset) (~> (a) (b)) (a)\n",
        "(step one) (space multiset) (x. (~> (a x) (b x))) (a 7)\n",
    };
    for (size_t ci = 0u; ci < 2u; ++ci) {
        TcTerms *terms = tc_terms_new();
        TcProgram *prog = parse_or_fail(terms, rw_cases[ci], "rewrite_fallback");
        ProgramView view = tc_program_view(prog);
        TcRendezvousIndex *idx = tc_rendezvous_new(terms, &view);
        size_t init_n = 0u;
        const TcTerm *init = tc_program_atoms(prog, &init_n);
        check(tc_rendezvous_add_atoms(idx, init, init_n) == TC_REND_FALLBACK, "rewrite_atom_fallback");
        tc_rendezvous_free(idx);
        tc_program_free(prog);
        tc_terms_free(terms);
    }

    /* 3c. Overlapping fixed transform on Send -> head_blocked + classify declined + fallback */
    {
        const char *src =
            "(step one) (space multiset)\n"
            "(transform intercept (take (Send $c $v)) (make (Stolen $v)))\n"
            "(await (x0. (clauses (take (Send ch x0)) (make (Got x0)))))\n"
            "(Send ch 42)\n";
        TcTerms *terms = tc_terms_new();
        TcProgram *prog = parse_or_fail(terms, src, "overlap_fixed");
        ProgramView view = tc_program_view(prog);
        TcInterpretation how = make_interp(TC_OBSERVE_FINAL, 1000u);
        TcTerm send_sym = tc_symbol(terms, "Send", 4u);
        TcTerm other_sym = tc_symbol(terms, "Other", 5u);

        check(tc_rendezvous_program_eligible(terms, &view, &how, true, SPACE_OBSERVER_TIMED),
              "overlap_program_still_eligible_per_head");
        check(tc_rendezvous_head_blocked(terms, &view, send_sym), "overlap_send_head_blocked");
        check(!tc_rendezvous_head_blocked(terms, &view, other_sym), "overlap_other_head_not_blocked");

        TcRendezvousIndex *idx = tc_rendezvous_new(terms, &view);
        size_t init_n = 0u;
        const TcTerm *init = tc_program_atoms(prog, &init_n);
        const TcKeyedAction *act = NULL;
        check(tc_rendezvous_classify_action(idx, init[0], &act) == TC_REND_DECLINED && act == NULL,
              "overlap_await_classify_declined");
        check(tc_rendezvous_add_atoms(idx, init, init_n) == TC_REND_FALLBACK,
              "overlap_add_returns_fallback");
        tc_rendezvous_free(idx);
        tc_program_free(prog);
        tc_terms_free(terms);
    }

    /* 3d. Non-linear pattern (take (Msg k x x)), compound pattern, multi-take */
    const char *bad_pats[] = {
        "(step one) (space multiset) (Msg k 1 1) (await (take (Msg k $x $x)) (make (Same $x)))\n",
        "(step one) (space multiset) (Send k (Box 1)) (await (take (Send k (Box $x))) (make (Unbox $x)))\n",
        "(step one) (space multiset) (A 1) (B 2) (await (take (A $x) (B $y)) (make (C $x $y)))\n",
    };
    for (size_t ci = 0u; ci < 3u; ++ci) {
        TcTerms *terms = tc_terms_new();
        TcProgram *prog = parse_or_fail(terms, bad_pats[ci], "bad_pat_fallback");
        ProgramView view = tc_program_view(prog);
        TcRendezvousIndex *idx = tc_rendezvous_new(terms, &view);
        size_t init_n = 0u;
        const TcTerm *init = tc_program_atoms(prog, &init_n);
        check(tc_rendezvous_add_atoms(idx, init, init_n) == TC_REND_FALLBACK, "bad_pattern_fallback");
        tc_rendezvous_free(idx);
        tc_program_free(prog);
        tc_terms_free(terms);
    }

    /* 3e. Dynamically spawned non-admitted actor -> mid-run fallback */
    {
        const char *src =
            "(step one) (space multiset)\n"
            "(Go 1) (Check 1 3)\n"
            "(await (take (Go $x)) (make (await (take (Check $x $y)) (check (< $y 5)) (make (Ok $y)))))\n";
        TcTerms *terms = tc_terms_new();
        TcProgram *prog = parse_or_fail(terms, src, "dynamic_spawn_fallback");
        ProgramView view = tc_program_view(prog);
        TcRendezvousIndex *idx = tc_rendezvous_new(terms, &view);
        size_t init_n = 0u;
        const TcTerm *init = tc_program_atoms(prog, &init_n);
        check(tc_rendezvous_add_atoms(idx, init, init_n) == TC_REND_OK, "dyn_fallback_init_ok");
        uint64_t budget = 1000u;
        bool q = false, fb = false;
        TcRendezvousStatus st = tc_rendezvous_run_to_quiescence(idx, false, &budget, &q, &fb);
        check(st == TC_REND_FALLBACK && !q && fb, "dyn_fallback_mid_run_detected");
        /* State remained untouched at pre-step (3 initial atoms) */
        check(tc_rendezvous_total_atoms(idx) == 3u, "dyn_fallback_state_intact");
        tc_rendezvous_free(idx);
        tc_program_free(prog);
        tc_terms_free(terms);
    }

    /* 3f. Fixed rule with open variable head or matching await -> eligible == false */
    {
        const char *inelig[] = {
            "(step one) (space multiset) (transform open (take ($h $x)) (make (Done $x)))\n",
            "(step one) (space multiset) (transform cancel (take (await $body)) (make (No)))\n",
            "(step one) (space multiset) (transform cancel2 (take (whenever $body)) (make (No)))\n",
            "(step one) (space multiset) (context box 0) (rewrite r (a) ~> (b)) (box (a))\n",
        };
        for (size_t ci = 0u; ci < 4u; ++ci) {
            TcTerms *terms = tc_terms_new();
            TcProgram *prog = parse_or_fail(terms, inelig[ci], "ineligible");
            ProgramView view = tc_program_view(prog);
            TcInterpretation how = make_interp(TC_OBSERVE_FINAL, 1000u);
            check(!tc_rendezvous_program_eligible(terms, &view, &how, true, SPACE_OBSERVER_TIMED),
                  "ineligible_program_rejected");
            tc_program_free(prog);
            tc_terms_free(terms);
        }
    }

    /* 3g. Dedicated TC_BINDER_QUOTE / TC_BINDER_DROP binding marks & open `@rest` clause markers -> fallback */
    {
        const char *quote_cases[] = {
            "(step one) (space multiset) (@ (Send k 1))\n",
            "(step one) (space multiset) (Send k (@ (Box 1)))\n",
            "(step one) (space multiset) (await (take (Send k $x)) (make (@ $x))) (Send k 1)\n",
            "(step one) (space multiset) (await (take (Send k $x)) (make (* $x))) (Send k (@ 1))\n",
            "(step one) (space multiset) (await (take (Send k $x)) (@rest cs)) (Send k 1)\n",
            "(step one) (space multiset) (Send k (@rest cs))\n",
        };
        for (size_t ci = 0u; ci < sizeof(quote_cases) / sizeof(quote_cases[0]); ++ci) {
            TcTerms *terms = tc_terms_new();
            TcProgram *prog = parse_or_fail(terms, quote_cases[ci], "quote_or_rest_fallback");
            ProgramView view = tc_program_view(prog);
            TcRendezvousIndex *idx = tc_rendezvous_new(terms, &view);
            size_t init_n = 0u;
            const TcTerm *init = tc_program_atoms(prog, &init_n);
            check(tc_rendezvous_add_atoms(idx, init, init_n) == TC_REND_FALLBACK,
                  "quote_activate_or_rest_returns_fallback");
            tc_rendezvous_free(idx);
            tc_program_free(prog);
            tc_terms_free(terms);
        }

        /* Open clause pattern sets t->clause_patterns -> program ineligible */
        {
            TcTerms *ct = tc_terms_new();
            TcProgram *cp = parse_or_fail(
                ct,
                "(step one) (space multiset)\n"
                "(transform open_cl (take (clauses (take (Send $c $x)) (@rest $cs))) (make (Got $c)))\n",
                "clause_patterns_elig");
            ProgramView cv = tc_program_view(cp);
            TcInterpretation chow = make_interp(TC_OBSERVE_FINAL, 1000u);
            check(!tc_rendezvous_program_eligible(ct, &cv, &chow, true, SPACE_OBSERVER_TIMED),
                  "clause_patterns_rejected_eligible");
            tc_program_free(cp);
            tc_terms_free(ct);
        }

        /* Programmatic unrecognized TC_BINDING mark (-99) must also cleanly fall back */
        TcTerms *terms = tc_terms_new();
        TcProgram *prog = parse_or_fail(terms, "(step one) (space multiset)\n", "unknown_mark");
        ProgramView view = tc_program_view(prog);
        TcRendezvousIndex *idx = tc_rendezvous_new(terms, &view);
        TcTerm unk_mark = tc_binding(terms, -99);
        TcTerm arg = tc_symbol(terms, "x", 1u);
        TcTerm expr = tc_expression(terms, (TcTerm[]){unk_mark, arg}, 2u);
        check(tc_rendezvous_add_atom(idx, expr, 1u) == TC_REND_FALLBACK,
              "unrecognized_binding_mark_fallback");
        tc_rendezvous_free(idx);
        tc_program_free(prog);
        tc_terms_free(terms);
    }
}

/* ======================================================================
 * Test Group 4: Arrival-Order Invariance
 * ====================================================================== */

static void test_group_arrival_order(void) {
    const char *src =
        "(step one) (space multiset)\n"
        "(normal-cancel (NQuote (PDrop $x)) $x)\n"
        "(normal-carrier PPar bag flatten (unit (PZero)) open)\n"
        "(await (x0. (clauses (take (POutput (NQuote (C1)) x0)) (make (Done1 x0)))))\n"
        "(POutput (NQuote (C1)) (V1))\n"
        "(await (x0. (clauses (take (Recv k1 k2 x0)) (make (Done2 x0)))))\n"
        "(Recv k1 k2 (V2))\n"
        "(await (x0. (clauses (take (Wild x0)) (make (Done3 x0)))))\n"
        "(Wild (V3))\n"
        "(whenever (x0. (clauses (take (Srv ch x0)) (make (Done4 x0)))))\n"
        "(Srv ch (V4a)) (Srv ch (V4b))\n";

    TcTerms *terms = tc_terms_new();
    TcProgram *prog = parse_or_fail(terms, src, "arrival_order");
    ProgramView view = tc_program_view(prog);
    TcInterpretation how = make_interp(TC_OBSERVE_FINAL, 100000u);
    TcOutcomes *ref = tc_explore(prog, &how);
    size_t ref_n = 0u;
    const TcTerm *ref_atoms = tc_outcome_atoms(ref, 0u, &ref_n);

    size_t init_n = 0u;
    const TcTerm *init = tc_program_atoms(prog, &init_n);

    /* Order 0: forward (waiters before messages); Order 1: reverse (messages before waiters) */
    for (int rev = 0; rev < 2; ++rev) {
        TcRendezvousIndex *idx = tc_rendezvous_new(terms, &view);
        if (!rev) {
            for (size_t i = 0u; i < init_n; ++i)
                check(tc_rendezvous_add_atom(idx, init[i], 1u) == TC_REND_OK, "arrival_fwd_add");
        } else {
            for (size_t i = init_n; i-- > 0u;)
                check(tc_rendezvous_add_atom(idx, init[i], 1u) == TC_REND_OK, "arrival_rev_add");
        }
        uint64_t b = 100000u;
        bool q = false, fb = false;
        check(tc_rendezvous_run_to_quiescence(idx, false, &b, &q, &fb) == TC_REND_OK && q && !fb,
              "arrival_quiescent");
        size_t gn = 0u;
        TcTerm *got = tc_rendezvous_snapshot_atoms(idx, &gn);
        check(multisets_equal(terms, got, gn, ref_atoms, ref_n), "arrival_order_invariant");
        free(got);
        tc_rendezvous_free(idx);
    }

    tc_outcomes_free(ref);
    tc_program_free(prog);
    tc_terms_free(terms);
}

/* ======================================================================
 * Test Group 5: Audit Regression Tests (top_note_add, 260-case fuzzer,
 * eligibility, @apply single-charge + fallback atomicity, overflow, cleanups)
 * ====================================================================== */

static void test_top_note_add_exploit(void) {
    /* Exact 9-line exploit: Step 1 fires (A 1) -> (A 0) + (x 1), incrementing
     * the 3rd max atom (x 1) while top_atom = [(z 1), (y 1), (x 1)].  Step 2
     * compares (z 1) -> (B 1) vs (z 1) -> empty; corrupted top_atom drops (x 1)
     * and (y 1), flipping delta_has_base_gt and picking the wrong branch. */
    const char *exploit_1 =
        "(step one) (space multiset)\n"
        "(A 1)\n"
        "(B 1)\n"
        "(x 1)\n"
        "(y 1)\n"
        "(z 1)\n"
        "(await (v. (clauses (take (A v)) (make (A 0) (x v)))))\n"
        "(await (v. (clauses (take (z v)) (make (B v)))))\n"
        "(await (v. (clauses (take (z v)) (make))))\n";
    verify_canonical_trace_parity("top_note_add_exploit_idx2", exploit_1);

    /* Variant incrementing index 1 (y 1) in top_atom = [(z 1), (y 1), (x 1)]. */
    const char *exploit_2 =
        "(step one) (space multiset)\n"
        "(A 1)\n"
        "(B 1)\n"
        "(x 1)\n"
        "(y 1)\n"
        "(z 1)\n"
        "(await (v. (clauses (take (A v)) (make (A 0) (y v)))))\n"
        "(await (v. (clauses (take (y v)) (make (B v)))))\n"
        "(await (v. (clauses (take (y v)) (make))))\n";
    verify_canonical_trace_parity("top_note_add_exploit_idx1", exploit_2);
}

static uint64_t fuzz_next(uint64_t *state) {
    uint64_t x = (*state += UINT64_C(0x9e3779b97f4a7c15));
    x = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}

static void fuzz_emit_make_body(char *out, size_t out_sz, uint64_t *rng,
                                bool use_norms, int stage) {
    uint64_t r = fuzz_next(rng) % 7u;
    int val = (int)(fuzz_next(rng) % 4u);
    static const char *const big_heads[3] = {"x", "y", "z"};
    const char *bh = big_heads[fuzz_next(rng) % 3u];
    const char *bh2 = big_heads[fuzz_next(rng) % 3u];

    if (r == 0u) {
        /* Empty make: stresses prefix-tie comparison in delta_cmp_state. */
        snprintf(out, out_sz, "(make)");
    } else if (r == 1u) {
        /* Large-atom duplicate production: stresses top_note_add! */
        snprintf(out, out_sz, "(make (%s %d))", bh, val);
    } else if (r == 2u) {
        /* Small + large atom pair: stresses top_note_add + lex-min selection. */
        snprintf(out, out_sz, "(make (A %d) (%s 1))", val, bh);
    } else if (r == 3u && use_norms) {
        /* Open-carrier PPar with PZero unit and multiple elements. */
        snprintf(out, out_sz, "(make (PPar (Out %d v0) (PZero) (%s %d)))", val, bh, val);
    } else if (r == 4u && stage == 0) {
        /* Forward message to stage 1 channel to create multi-step cascades. */
        int ch = (int)(fuzz_next(rng) % 2u);
        if (use_norms) {
            snprintf(out, out_sz, "(make (S1 (NQuote (C %d)) v0) (%s 1))", ch, bh);
        } else {
            snprintf(out, out_sz, "(make (S1 c%d v0) (%s 1))", ch, bh);
        }
    } else if (r == 5u) {
        /* Two duplicate max atoms produced at once. */
        snprintf(out, out_sz, "(make (%s 1) (%s 1) (Res v0))", bh, bh2);
    } else {
        /* Ordinary payload-carrying result. */
        snprintf(out, out_sz, "(make (Out %d v0))", val);
    }
}

static void test_canonical_min_differential_fuzzer(void) {
    uint64_t rng = UINT64_C(0xC0FFEE20261112);
    const int total_cases = 260;
    int divergences = 0;
    uint64_t total_steps = 0u;

    for (int ci = 0; ci < total_cases; ++ci) {
        bool use_norms = (ci & 1) != 0;
        char src[4096];
        size_t pos = 0u;
        pos += (size_t)snprintf(src + pos, sizeof(src) - pos,
                                "(step one) (space multiset)\n");
        if (use_norms) {
            pos += (size_t)snprintf(src + pos, sizeof(src) - pos,
                "(normal-cancel (NQuote (PDrop $x)) $x)\n"
                "(normal-carrier PPar bag flatten (unit (PZero)) open)\n");
        }

        /* Seed 1..4 large background atoms (with duplicates) to exercise top-3. */
        int n_bg = 1 + (int)(fuzz_next(&rng) % 4u);
        static const char *const bg_heads[3] = {"x", "y", "z"};
        for (int i = 0; i < n_bg; ++i) {
            const char *h = bg_heads[fuzz_next(&rng) % 3u];
            int v = (int)(fuzz_next(&rng) % 3u);
            pos += (size_t)snprintf(src + pos, sizeof(src) - pos, "(%s %d)\n", h, v);
        }

        /* Emit 2..4 stage-0 actors (mix of await and whenever, 1-key and 0-key). */
        int n_act0 = 2 + (int)(fuzz_next(&rng) % 3u);
        for (int i = 0; i < n_act0; ++i) {
            bool persistent = (fuzz_next(&rng) % 3u) == 0u;
            bool zero_key = (fuzz_next(&rng) % 4u) == 0u;
            int ch = (int)(fuzz_next(&rng) % 2u);
            char mk[256];
            fuzz_emit_make_body(mk, sizeof(mk), &rng, use_norms, 0);
            const char *kw = persistent ? "whenever" : "await";
            if (zero_key) {
                pos += (size_t)snprintf(src + pos, sizeof(src) - pos,
                    "(%s (v0. (clauses (take (W v0)) %s)))\n", kw, mk);
            } else if (use_norms) {
                pos += (size_t)snprintf(src + pos, sizeof(src) - pos,
                    "(%s (v0. (clauses (take (S0 (NQuote (C %d)) v0)) %s)))\n", kw, ch, mk);
            } else {
                pos += (size_t)snprintf(src + pos, sizeof(src) - pos,
                    "(%s (v0. (clauses (take (S0 c%d v0)) %s)))\n", kw, ch, mk);
            }
        }

        /* Emit 1..2 stage-1 actors (consume S1 and produce only terminal atoms). */
        int n_act1 = 1 + (int)(fuzz_next(&rng) % 2u);
        for (int i = 0; i < n_act1; ++i) {
            bool persistent = (fuzz_next(&rng) % 2u) == 0u;
            int ch = (int)(fuzz_next(&rng) % 2u);
            char mk[256];
            fuzz_emit_make_body(mk, sizeof(mk), &rng, use_norms, 1);
            const char *kw = persistent ? "whenever" : "await";
            if (use_norms) {
                pos += (size_t)snprintf(src + pos, sizeof(src) - pos,
                    "(%s (v0. (clauses (take (S1 (NQuote (C %d)) v0)) %s)))\n", kw, ch, mk);
            } else {
                pos += (size_t)snprintf(src + pos, sizeof(src) - pos,
                    "(%s (v0. (clauses (take (S1 c%d v0)) %s)))\n", kw, ch, mk);
            }
        }

        /* Occasionally add a consumer of (z v0) to stress removing top_atom[0]. */
        if ((fuzz_next(&rng) % 2u) == 0u) {
            char mk[256];
            fuzz_emit_make_body(mk, sizeof(mk), &rng, use_norms, 1);
            pos += (size_t)snprintf(src + pos, sizeof(src) - pos,
                "(await (v0. (clauses (take (z v0)) %s)))\n", mk);
        }

        /* Emit 2..5 initial messages across S0, W, and S1. */
        int n_msgs = 2 + (int)(fuzz_next(&rng) % 4u);
        for (int i = 0; i < n_msgs; ++i) {
            uint64_t kind = fuzz_next(&rng) % 4u;
            int ch = (int)(fuzz_next(&rng) % 2u);
            int val = (int)(fuzz_next(&rng) % 4u);
            if (kind == 0u) {
                pos += (size_t)snprintf(src + pos, sizeof(src) - pos, "(W %d)\n", val);
            } else if (kind == 1u) {
                if (use_norms) {
                    pos += (size_t)snprintf(src + pos, sizeof(src) - pos,
                        "(S1 (NQuote (C %d)) (V %d))\n", ch, val);
                } else {
                    pos += (size_t)snprintf(src + pos, sizeof(src) - pos,
                        "(S1 c%d (V %d))\n", ch, val);
                }
            } else {
                if (use_norms) {
                    pos += (size_t)snprintf(src + pos, sizeof(src) - pos,
                        "(S0 (NQuote (PDrop (NQuote (C %d)))) (V %d))\n", ch, val);
                } else {
                    pos += (size_t)snprintf(src + pos, sizeof(src) - pos,
                        "(S0 c%d (V %d))\n", ch, val);
                }
            }
        }

        TcTerms *terms = tc_terms_new();
        TcProgram *prog = parse_or_fail(terms, src, "fuzzer_case");
        if (!prog) {
            ++divergences;
            tc_terms_free(terms);
            continue;
        }
        ProgramView view = tc_program_view(prog);
        TcInterpretation how = make_interp(TC_OBSERVE_RUN, 5000u);
        TcOutcomes *ref = tc_explore(prog, &how);

        TcRendezvousIndex *idx = tc_rendezvous_new(terms, &view);
        size_t init_n = 0u;
        const TcTerm *init_atoms = tc_program_atoms(prog, &init_n);
        bool ok = ref && tc_outcomes_finished(ref) && idx &&
                  tc_rendezvous_add_atoms(idx, init_atoms, init_n) == TC_REND_OK;

        size_t step_count = ref ? tc_outcomes_count(ref) : 0u;
        uint64_t budget = 5000u;
        for (size_t s = 0u; ok && s < step_count; ++s) {
            size_t ref_n = 0u;
            const TcTerm *ref_atoms = tc_outcome_atoms(ref, s, &ref_n);
            size_t got_n = 0u;
            TcTerm *got = tc_rendezvous_snapshot_atoms(idx, &got_n);
            if (!got || !multisets_equal(terms, got, got_n, ref_atoms, ref_n)) {
                fprintf(stderr, "FUZZER DIVERGENCE case=%d step=%zu/%zu:\n%s",
                        ci, s, step_count, src);
                print_multiset(terms, "expected", ref_atoms, ref_n);
                if (got) print_multiset(terms, "got", got, got_n);
                ok = false;
            }
            free(got);
            if (ok && s + 1u < step_count) {
                bool fired = false;
                if (tc_rendezvous_fire_one(idx, true, &budget, &fired) != TC_REND_OK || !fired)
                    ok = false;
                ++total_steps;
            }
        }
        if (ok) {
            bool fired_after = true;
            if (tc_rendezvous_fire_one(idx, true, &budget, &fired_after) != TC_REND_OK ||
                fired_after) {
                ok = false;
            }
        }
        if (!ok) ++divergences;

        tc_rendezvous_free(idx);
        tc_outcomes_free(ref);
        tc_program_free(prog);
        tc_terms_free(terms);
    }

    printf("  fuzzer: %d/%d cases, %llu steps verified, %d divergences\n",
           total_cases - divergences, total_cases,
           (unsigned long long)total_steps, divergences);
    check(divergences == 0, "fuzzer_260_cases_zero_divergences");
}

static void test_high1_eligibility_rejections(void) {
    /* Base valid program */
    {
        TcTerms *terms = tc_terms_new();
        TcProgram *prog = parse_or_fail(terms, "(step one) (space multiset) (Send c 1)\n", "high1_base");
        ProgramView view = tc_program_view(prog);

        /* 1. Reject TC_OBSERVE_OUTCOMES for both canonical_min=true and false */
        TcInterpretation how_out = make_interp(TC_OBSERVE_OUTCOMES, 1000u);
        check(!tc_rendezvous_program_eligible(terms, &view, &how_out, true, SPACE_OBSERVER_TIMED),
              "high1_reject_observe_outcomes_canon");
        check(!tc_rendezvous_program_eligible(terms, &view, &how_out, false, SPACE_OBSERVER_BAG),
              "high1_reject_observe_outcomes_fast");

        /* 2. TC_OBSERVE_RUN requires canonical_min=true */
        TcInterpretation how_run = make_interp(TC_OBSERVE_RUN, 1000u);
        check(tc_rendezvous_program_eligible(terms, &view, &how_run, true, SPACE_OBSERVER_TIMED),
              "high1_accept_observe_run_canon");
        check(!tc_rendezvous_program_eligible(terms, &view, &how_run, false, SPACE_OBSERVER_BAG),
              "high1_reject_observe_run_fast");

        /* 3. Reject RUN_SCHEDULE_ROTATING for both canonical_min=true and false */
        TcInterpretation how_rot = make_interp(TC_OBSERVE_FINAL, 1000u);
        how_rot.schedule = RUN_SCHEDULE_ROTATING;
        check(!tc_rendezvous_program_eligible(terms, &view, &how_rot, true, SPACE_OBSERVER_TIMED),
              "high1_reject_rotating_canon");
        check(!tc_rendezvous_program_eligible(terms, &view, &how_rot, false, SPACE_OBSERVER_BAG),
              "high1_reject_rotating_fast");

        /* 4. canonical_min=false rejects TIMED, ORDERED, FIRST; accepts BAG, COUNT, PRESENCE, ABSENCE */
        TcInterpretation how_fin = make_interp(TC_OBSERVE_FINAL, 1000u);
        check(!tc_rendezvous_program_eligible(terms, &view, &how_fin, false, SPACE_OBSERVER_TIMED),
              "high1_fast_reject_timed");
        check(!tc_rendezvous_program_eligible(terms, &view, &how_fin, false, SPACE_OBSERVER_ORDERED),
              "high1_fast_reject_ordered");
        check(!tc_rendezvous_program_eligible(terms, &view, &how_fin, false, SPACE_OBSERVER_FIRST),
              "high1_fast_reject_first");
        check(tc_rendezvous_program_eligible(terms, &view, &how_fin, false, SPACE_OBSERVER_BAG),
              "high1_fast_accept_bag");
        check(tc_rendezvous_program_eligible(terms, &view, &how_fin, false, SPACE_OBSERVER_COUNT),
              "high1_fast_accept_count");
        check(tc_rendezvous_program_eligible(terms, &view, &how_fin, false, SPACE_OBSERVER_PRESENCE),
              "high1_fast_accept_presence");
        check(tc_rendezvous_program_eligible(terms, &view, &how_fin, false, SPACE_OBSERVER_ABSENCE),
              "high1_fast_accept_absence");

        /* 5. Reject v->object_signature != 0 */
        TcTerm sig_sym = tc_symbol(terms, "ObjSig", 6u);
        check(tc_program_declare_objects(prog, sig_sym), "high1_declare_objects");
        ProgramView sig_view = tc_program_view(prog);
        check(sig_view.object_signature != 0u, "high1_object_sig_nonzero");
        check(!tc_rendezvous_program_eligible(terms, &sig_view, &how_fin, true, SPACE_OBSERVER_TIMED),
              "high1_reject_object_signature_canon");
        check(!tc_rendezvous_program_eligible(terms, &sig_view, &how_fin, false, SPACE_OBSERVER_BAG),
              "high1_reject_object_signature_fast");

        tc_program_free(prog);
        tc_terms_free(terms);
    }

    /* 6. Reject open normal-carrier ... set under TC_STORE_MULTISET */
    {
        TcTerms *terms = tc_terms_new();
        TcProgram *prog = parse_or_fail(
            terms,
            "(step one) (space set)\n"
            "(normal-carrier SPar set flatten (unit (SZero)) open)\n"
            "(Send c 1)\n",
            "high1_open_set_carrier");
        ProgramView view = tc_program_view(prog);
        TcInterpretation how = make_interp(TC_OBSERVE_FINAL, 1000u); /* store == TC_STORE_MULTISET */
        check(tc_program_check_normals(prog, TC_STORE_MULTISET, NULL, 0u) == TC_DECIDED_DECLINED,
              "high1_core_rejects_open_set_under_multiset");
        check(!tc_rendezvous_program_eligible(terms, &view, &how, true, SPACE_OBSERVER_TIMED),
              "high1_reject_open_set_under_multiset");
        check(tc_rendezvous_new(terms, &view) == NULL,
              "high1_new_rejects_open_set_under_multiset");
        tc_program_free(prog);
        tc_terms_free(terms);
    }

    /* 7. Reject fixed rule hitting a cancelled outer head (matching tc_program_check_normals) */
    {
        TcTerms *terms = tc_terms_new();
        TcProgram *prog = tc_program_new(terms);
        TcTerm nquote = tc_symbol(terms, "NQuote", 6u);
        TcTerm pdrop = tc_symbol(terms, "PDrop", 5u);
        TcTerm wrap = tc_symbol(terms, "Wrap", 4u);
        TcTerm out = tc_symbol(terms, "Out", 3u);
        TcTerm l0 = tc_local(terms, 0u);
        check(tc_program_add_norm_cancel(prog, (TcNormCancel){.outer = nquote, .inner = pdrop})
              == TC_DECIDED_ADMITTED, "high1_add_norm_cancel");
        TcTerm nq_l0 = tc_expression(terms, (TcTerm[]){nquote, l0}, 2u);
        TcTerm take_pat = tc_expression(terms, (TcTerm[]){wrap, nq_l0}, 2u);
        TcTerm make_pat = tc_expression(terms, (TcTerm[]){out, l0}, 2u);
        TcRule rule = {
            .name = "hit_cancel_outer",
            .take = &take_pat, .takes = 1u,
            .make = &make_pat, .makes = 1u,
            .locals = 1u,
        };
        check(tc_program_add_rule(prog, &rule), "high1_add_rule_cancel_outer");
        ProgramView view = tc_program_view(prog);
        TcInterpretation how = make_interp(TC_OBSERVE_FINAL, 1000u);
        check(tc_program_check_normals(prog, TC_STORE_MULTISET, NULL, 0u) == TC_DECIDED_DECLINED,
              "high1_core_rejects_rule_cancel_outer");
        check(!tc_rendezvous_program_eligible(terms, &view, &how, true, SPACE_OBSERVER_TIMED),
              "high1_reject_rule_hitting_cancel_outer");
        check(tc_rendezvous_new(terms, &view) == NULL,
              "high1_new_rejects_rule_hitting_cancel_outer");
        tc_program_free(prog);
        tc_terms_free(terms);
    }

    /* 8. Reject two open carriers (do NOT silently overwrite open_idx) */
    {
        TcTerms *terms = tc_terms_new();
        TcProgram *prog = tc_program_new(terms);
        ProgramView view = tc_program_view(prog);
        TcTerm h1 = tc_symbol(terms, "ParA", 4u);
        TcTerm h2 = tc_symbol(terms, "ParB", 4u);
        TcNormCarrier two_open[2] = {
            {.head = h1, .unit = 0u, .kind = TC_BAG, .flatten = true, .open = true},
            {.head = h2, .unit = 0u, .kind = TC_BAG, .flatten = true, .open = true},
        };
        view.norm_carrier = two_open;
        view.norm_carriers = 2u;
        TcInterpretation how = make_interp(TC_OBSERVE_FINAL, 1000u);
        check(!tc_rendezvous_program_eligible(terms, &view, &how, true, SPACE_OBSERVER_TIMED),
              "high1_reject_two_open_carriers");
        check(tc_rendezvous_new(terms, &view) == NULL,
              "high1_new_rejects_two_open_carriers");
        tc_program_free(prog);
        tc_terms_free(terms);
    }
}

static void test_high2_apply_budget_and_fallback(void) {
    /* 1. Single-charge @apply with 2 messages & budget = 3 matching tc_explore */
    {
        const char *src =
            "(step one) (space multiset)\n"
            "(await (f. (clauses (take (Apply f)) (make (Res (@apply f 7))))))\n"
            "(Apply (x. x))\n"
            "(Apply (x. (Wrap x)))\n";
        TcTerms *terms = tc_terms_new();
        TcProgram *prog = parse_or_fail(terms, src, "high2_apply_single_charge");
        ProgramView view = tc_program_view(prog);
        TcInterpretation how_ref = make_interp(TC_OBSERVE_RUN, 100u);
        TcOutcomes *ref = tc_explore(prog, &how_ref);
        check(ref && tc_outcomes_finished(ref) && tc_outcomes_count(ref) == 2u,
              "high2_apply_ref_2_states");
        size_t ref_n = 0u;
        const TcTerm *ref_final = (ref && tc_outcomes_count(ref) == 2u)
            ? tc_outcome_atoms(ref, 1u, &ref_n) : NULL;

        size_t init_n = 0u;
        const TcTerm *init_atoms = tc_program_atoms(prog, &init_n);

        /* With budget = 3 under canonical_min: 1 beta-contraction + 1 step = 2 spent -> budget = 1 */
        {
            TcRendezvousIndex *idx = tc_rendezvous_new(terms, &view);
            check(idx && tc_rendezvous_add_atoms(idx, init_atoms, init_n) == TC_REND_OK,
                  "high2_apply_add_b3");
            uint64_t budget = 3u;
            bool q = false, fb = false;
            TcRendezvousStatus st = tc_rendezvous_run_to_quiescence(idx, true, &budget, &q, &fb);
            check(st == TC_REND_OK && q && !fb, "high2_apply_b3_succeeds");
            check(tc_rendezvous_steps_fired(idx) == 1u, "high2_apply_b3_1_step");
            check(budget == 1u, "high2_apply_b3_single_charged_budget_1");
            size_t gn = 0u;
            TcTerm *got = tc_rendezvous_snapshot_atoms(idx, &gn);
            check(ref_final && got && multisets_equal(terms, got, gn, ref_final, ref_n),
                  "high2_apply_b3_parity");
            free(got);
            tc_rendezvous_free(idx);
        }

        /* Exact budget boundary: budget = 2 -> succeeds with budget == 0; budget = 1 -> TC_REND_BUDGET & untouched */
        {
            TcRendezvousIndex *idx = tc_rendezvous_new(terms, &view);
            check(idx && tc_rendezvous_add_atoms(idx, init_atoms, init_n) == TC_REND_OK,
                  "high2_apply_add_b2");
            uint64_t budget = 2u;
            bool q = false, fb = false;
            check(tc_rendezvous_run_to_quiescence(idx, true, &budget, &q, &fb) == TC_REND_OK &&
                  q && !fb && budget == 0u && tc_rendezvous_steps_fired(idx) == 1u,
                  "high2_apply_b2_exact");
            tc_rendezvous_free(idx);
        }
        {
            TcRendezvousIndex *idx = tc_rendezvous_new(terms, &view);
            check(idx && tc_rendezvous_add_atoms(idx, init_atoms, init_n) == TC_REND_OK,
                  "high2_apply_add_b1");
            uint64_t budget = 1u;
            bool fired = true;
            check(tc_rendezvous_fire_one(idx, true, &budget, &fired) == TC_REND_BUDGET &&
                  !fired && budget == 1u && tc_rendezvous_steps_fired(idx) == 0u &&
                  tc_rendezvous_total_atoms(idx) == init_n,
                  "high2_apply_b1_untouched");
            tc_rendezvous_free(idx);
        }

        tc_outcomes_free(ref);
        tc_program_free(prog);
        tc_terms_free(terms);
    }

    /* 2. Mid-run TC_REND_FALLBACK after @apply leaves budget == 10 AND multiset untouched */
    {
        const char *src =
            "(step one) (space multiset)\n"
            "(await (f. (clauses (take (Apply f)) (make (@apply f 7)))))\n"
            "(Apply (x. (await (take (Check x $y)) (check (< $y 5)) (make (Ok $y)))))\n";
        TcTerms *terms = tc_terms_new();
        TcProgram *prog = parse_or_fail(terms, src, "high2_fallback_budget");
        ProgramView view = tc_program_view(prog);
        size_t init_n = 0u;
        const TcTerm *init_atoms = tc_program_atoms(prog, &init_n);

        for (int canon = 0; canon < 2; ++canon) {
            TcRendezvousIndex *idx = tc_rendezvous_new(terms, &view);
            check(idx && tc_rendezvous_add_atoms(idx, init_atoms, init_n) == TC_REND_OK,
                  "high2_fb_add");
            size_t before_n = 0u;
            TcTerm *before = tc_rendezvous_snapshot_atoms(idx, &before_n);

            uint64_t budget = 10u;
            bool fired = true;
            TcRendezvousStatus st = tc_rendezvous_fire_one(idx, canon != 0, &budget, &fired);
            check(st == TC_REND_FALLBACK && !fired, "high2_fb_returns_fallback");
            check(budget == 10u, "high2_fb_budget_stays_10");
            check(tc_rendezvous_steps_fired(idx) == 0u, "high2_fb_zero_steps");

            size_t after_n = 0u;
            TcTerm *after = tc_rendezvous_snapshot_atoms(idx, &after_n);
            check(before && after && multisets_equal(terms, before, before_n, after, after_n),
                  "high2_fb_multiset_untouched");
            free(before);
            free(after);
            tc_rendezvous_free(idx);
        }

        tc_program_free(prog);
        tc_terms_free(terms);
    }
}

static void test_medium1_copies_overflow(void) {
    TcTerms *terms = tc_terms_new();
    TcProgram *prog = parse_or_fail(
        terms,
        "(step one) (space multiset)\n"
        "(normal-carrier PPar bag flatten (unit (PZero)) open)\n",
        "medium1_overflow");
    ProgramView view = tc_program_view(prog);
    TcRendezvousIndex *idx = tc_rendezvous_new(terms, &view);
    check(idx != NULL, "medium1_new");

    TcTerm sym_a = tc_symbol(terms, "A", 1u);
    TcTerm one = tc_integer(terms, 1);
    TcTerm atom_a = tc_expression(terms, (TcTerm[]){sym_a, one}, 2u);

    /* Add UINT32_MAX copies -> OK */
    check(tc_rendezvous_add_atom(idx, atom_a, UINT32_MAX) == TC_REND_OK,
          "medium1_add_uint32_max");
    check(tc_rendezvous_total_atoms(idx) == (uint64_t)UINT32_MAX,
          "medium1_total_is_uint32_max");

    /* Adding 1 more must fail cleanly with TC_REND_OOM without wrapping or desync */
    check(tc_rendezvous_add_atom(idx, atom_a, 1u) == TC_REND_OOM,
          "medium1_reject_uint32_max_plus_1");
    check(tc_rendezvous_total_atoms(idx) == (uint64_t)UINT32_MAX,
          "medium1_total_unchanged_after_overflow");

    /* Removing UINT32_MAX copies works cleanly and leaves empty multiset */
    check(tc_rendezvous_remove_atom(idx, atom_a, UINT32_MAX) == TC_REND_OK,
          "medium1_remove_uint32_max");
    check(tc_rendezvous_total_atoms(idx) == 0u, "medium1_empty_after_remove");

    /* Multi-element open carrier overflow: (PPar (A 1) (A 1)) x (UINT32_MAX/2 + 1) -> TC_REND_OOM, 0 atoms */
    TcTerm ppar = tc_symbol(terms, "PPar", 4u);
    TcTerm dup_par = tc_expression(terms, (TcTerm[]){ppar, atom_a, atom_a}, 3u);
    check(tc_rendezvous_add_atom(idx, dup_par, (UINT32_MAX / 2u) + 1u) == TC_REND_OOM,
          "medium1_reject_ppar_dup_overflow");
    check(tc_rendezvous_total_atoms(idx) == 0u,
          "medium1_ppar_overflow_leaves_empty");

    tc_rendezvous_free(idx);
    tc_program_free(prog);
    tc_terms_free(terms);
}

static void test_low1_cleanups(void) {
    /* 1. tc_rendezvous_classify_action normalizes unnormalized code before inspecting/caching */
    {
        const char *src =
            "(step one) (space multiset)\n"
            "(normal-cancel (NQuote (PDrop $x)) $x)\n"
            "(normal-carrier PPar bag flatten (unit (PZero)) open)\n"
            "(await (x0. (clauses (take (POutput (NQuote (PZero)) x0)) (make x0))))\n"
            "(await (x0. (clauses (take (POutput (NQuote (PDrop (NQuote (PZero)))) x0)) (make x0))))\n"
            "(NQuote (PDrop (await (x0. (clauses (take (POutput (NQuote (PZero)) x0)) (make x0))))))\n";
        TcTerms *terms = tc_terms_new();
        TcProgram *prog = parse_or_fail(terms, src, "low1_classify_norm");
        ProgramView view = tc_program_view(prog);
        TcRendezvousIndex *idx = tc_rendezvous_new(terms, &view);
        size_t init_n = 0u;
        const TcTerm *init = tc_program_atoms(prog, &init_n);
        check(init_n == 3u, "low1_3_atoms");

        const TcKeyedAction *a0 = NULL, *a1 = NULL, *a2 = NULL;
        check(tc_rendezvous_classify_action(idx, init[0], &a0) == TC_REND_OK && a0 != NULL,
              "low1_classify_norm_0");
        check(tc_rendezvous_classify_action(idx, init[1], &a1) == TC_REND_OK && a1 == a0,
              "low1_classify_norm_1_hits_same_action");
        check(tc_rendezvous_classify_action(idx, init[2], &a2) == TC_REND_OK && a2 == a0,
              "low1_classify_norm_2_outer_cancel_hits_same_action");
        check(tc_rendezvous_action_cache_misses(idx) == 1u &&
              tc_rendezvous_action_cache_hits(idx) >= 2u,
              "low1_classify_cache_shared");

        tc_rendezvous_free(idx);
        tc_program_free(prog);
        tc_terms_free(terms);
    }

    /* 2. tc_rendezvous_remove_atom unpacks open carriers symmetrically & transactionally */
    {
        const char *src =
            "(step one) (space multiset)\n"
            "(normal-carrier PPar bag flatten (unit (PZero)) open)\n"
            "(A 1) (B 2) (PZero) (PPar (A 1) (A 1) (B 2) (PZero))\n";
        TcTerms *terms = tc_terms_new();
        TcProgram *prog = parse_or_fail(terms, src, "low1_remove_open");
        ProgramView view = tc_program_view(prog);
        TcRendezvousIndex *idx = tc_rendezvous_new(terms, &view);
        size_t init_n = 0u;
        const TcTerm *init = tc_program_atoms(prog, &init_n);
        check(init_n == 4u, "low1_remove_4_atoms");
        TcTerm atom_a = init[0], atom_b = init[1], pzero = init[2], ppar_ab = init[3];

        check(tc_rendezvous_add_atom(idx, atom_a, 2u) == TC_REND_OK, "low1_add_a2");
        check(tc_rendezvous_add_atom(idx, atom_b, 1u) == TC_REND_OK, "low1_add_b1");
        check(tc_rendezvous_total_atoms(idx) == 3u, "low1_total_3");

        /* Transactional failure: needs 4x (A 1) and 2x (B 2) -> declined, state untouched */
        check(tc_rendezvous_remove_atom(idx, ppar_ab, 2u) == TC_REND_DECLINED,
              "low1_remove_ppar_insufficient_declined");
        check(tc_rendezvous_total_atoms(idx) == 3u, "low1_remove_failed_leaves_total_3");

        /* Removing open unit (PZero) is a valid no-op */
        check(tc_rendezvous_remove_atom(idx, pzero, 1u) == TC_REND_OK, "low1_remove_pzero_ok");
        check(tc_rendezvous_total_atoms(idx) == 3u, "low1_remove_pzero_total_3");

        /* Removing 1x (PPar (A 1) (A 1) (B 2) (PZero)) removes all 3 atoms cleanly */
        check(tc_rendezvous_remove_atom(idx, ppar_ab, 1u) == TC_REND_OK, "low1_remove_ppar_ok");
        check(tc_rendezvous_total_atoms(idx) == 0u, "low1_remove_ppar_leaves_empty");

        tc_rendezvous_free(idx);
        tc_program_free(prog);
        tc_terms_free(terms);
    }
}

/* ======================================================================
 * Scaling Benchmarks (N = 64, 256, 1024)
 * ====================================================================== */

typedef struct StrBuf {
    char *data;
    size_t len;
    size_t cap;
} StrBuf;

static void sb_append(StrBuf *sb, const char *s) {
    size_t n = strlen(s);
    if (sb->len + n + 1u > sb->cap) {
        size_t nc = sb->cap ? sb->cap * 2u : 4096u;
        while (nc < sb->len + n + 1u) nc *= 2u;
        sb->data = realloc(sb->data, nc);
        sb->cap = nc;
    }
    memcpy(sb->data + sb->len, s, n + 1u);
    sb->len += n;
}

static char *gen_fanout_program(int n) {
    StrBuf sb = {0};
    sb_append(&sb,
        "(step one) (space multiset)\n"
        "(normal-cancel (NQuote (PDrop $x)) $x)\n"
        "(normal-carrier PPar bag flatten (unit (PZero)) open)\n");
    char line[256];
    for (int i = 0; i < n; ++i) {
        snprintf(line, sizeof(line),
            "(await (x0. (clauses (take (POutput (NQuote (Ch %d)) x0)) (make (Done %d x0)))))\n"
            "(POutput (NQuote (Ch %d)) (Val %d))\n", i, i, i, i);
        sb_append(&sb, line);
    }
    return sb.data;
}

static char *gen_relay_chain_program(int n) {
    StrBuf sb = {0};
    sb_append(&sb,
        "(step one) (space multiset)\n"
        "(normal-cancel (NQuote (PDrop $x)) $x)\n"
        "(normal-carrier PPar bag flatten (unit (PZero)) open)\n"
        "(POutput (NQuote (Ch 0)) (Seed))\n");
    char line[256];
    for (int i = 0; i < n - 1; ++i) {
        snprintf(line, sizeof(line),
            "(await (x0. (clauses (take (POutput (NQuote (Ch %d)) x0)) "
            "(make (POutput (NQuote (Ch %d)) x0)))))\n", i, i + 1);
        sb_append(&sb, line);
    }
    snprintf(line, sizeof(line),
        "(await (x0. (clauses (take (POutput (NQuote (Ch %d)) x0)) (make (Final x0)))))\n", n - 1);
    sb_append(&sb, line);
    return sb.data;
}

static char *gen_dynamic_relay_program(int n) {
    StrBuf sb = {0};
    sb_append(&sb,
        "(step one) (space multiset)\n"
        "(normal-cancel (NQuote (PDrop $x)) $x)\n"
        "(normal-carrier PPar bag flatten (unit (PZero)) open)\n"
        "(Trigger 0 (Seed))\n");
    char line[320];
    for (int i = 0; i < n; ++i) {
        if (i + 1 < n) {
            snprintf(line, sizeof(line),
                "(await (x0. (clauses (take (Trigger %d x0)) "
                "(make (await (v0. (clauses (take (POutput (NQuote (Ch %d)) v0)) "
                "(make (Trigger %d v0))))) (POutput (NQuote (Ch %d)) x0)))))\n",
                i, i, i + 1, i);
        } else {
            snprintf(line, sizeof(line),
                "(await (x0. (clauses (take (Trigger %d x0)) "
                "(make (await (v0. (clauses (take (POutput (NQuote (Ch %d)) v0)) "
                "(make (Final v0))))) (POutput (NQuote (Ch %d)) x0)))))\n",
                i, i, i);
        }
        sb_append(&sb, line);
    }
    return sb.data;
}

typedef struct BenchResult {
    double base_ms;
    double fast_ms;
    double canon_ms;
    double speedup_fast;
    double speedup_canon;
    bool parity_ok;
} BenchResult;

static char *format_multiset(const TcTerms *t, const TcTerm *a, size_t n) {
    TcTerm *sorted = NULL;
    if (n > 0u) {
        sorted = malloc(n * sizeof(*sorted));
        if (!sorted) return NULL;
        memcpy(sorted, a, n * sizeof(*sorted));
        sort_term_buf(t, sorted, n);
    }
    char *buf = NULL;
    size_t sz = 0u;
    FILE *fp = open_memstream(&buf, &sz);
    if (!fp) { free(sorted); return NULL; }
    for (size_t i = 0u; i < n; ++i) {
        if (i > 0u) fputc(' ', fp);
        tc_print(t, sorted[i], fp);
    }
    fclose(fp);
    free(sorted);
    return buf;
}

static BenchResult run_benchmark(const char *kind, int n, char *(*gen)(int), bool check_speedup_gate) {
    BenchResult res = {0};
    char *src = gen(n);

    /* Independent fresh TcTerms for each runner so term interning is 100% cold. */
    TcTerms *t_base = tc_terms_new();
    TcProgram *p_base = parse_or_fail(t_base, src, kind);
    TcInterpretation how = make_interp(TC_OBSERVE_FINAL, 10000000u);

    double t0 = now_ms();
    TcOutcomes *o_base = tc_explore(p_base, &how);
    double t1 = now_ms();
    res.base_ms = t1 - t0;

    size_t ref_n = 0u;
    const TcTerm *ref_atoms = (o_base && tc_outcomes_count(o_base) == 1u)
        ? tc_outcome_atoms(o_base, 0u, &ref_n) : NULL;
    char *ref_str = ref_atoms ? format_multiset(t_base, ref_atoms, ref_n) : NULL;

    /* Fast mode (canonical_min = false) on cold TcTerms */
    TcTerms *t_fast = tc_terms_new();
    TcProgram *p_fast = parse_or_fail(t_fast, src, kind);
    ProgramView v_fast = tc_program_view(p_fast);
    size_t n_fast_in = 0u;
    const TcTerm *in_fast = tc_program_atoms(p_fast, &n_fast_in);

    double f0 = now_ms();
    TcRendezvousIndex *idx_fast = tc_rendezvous_new(t_fast, &v_fast);
    TcRendezvousStatus sf = tc_rendezvous_add_atoms(idx_fast, in_fast, n_fast_in);
    uint64_t bf = 10000000u;
    bool qf = false, fbf = false;
    if (sf == TC_REND_OK)
        sf = tc_rendezvous_run_to_quiescence(idx_fast, false, &bf, &qf, &fbf);
    size_t fn = 0u;
    TcTerm *fast_atoms = tc_rendezvous_snapshot_atoms(idx_fast, &fn);
    double f1 = now_ms();
    res.fast_ms = f1 - f0;
    char *fast_str = fast_atoms ? format_multiset(t_fast, fast_atoms, fn) : NULL;

    /* Canonical-min mode (canonical_min = true) on cold TcTerms */
    TcTerms *t_canon = tc_terms_new();
    TcProgram *p_canon = parse_or_fail(t_canon, src, kind);
    ProgramView v_canon = tc_program_view(p_canon);
    size_t n_canon_in = 0u;
    const TcTerm *in_canon = tc_program_atoms(p_canon, &n_canon_in);

    double c0 = now_ms();
    TcRendezvousIndex *idx_canon = tc_rendezvous_new(t_canon, &v_canon);
    TcRendezvousStatus sc = tc_rendezvous_add_atoms(idx_canon, in_canon, n_canon_in);
    uint64_t bc = 10000000u;
    bool qc = false, fbc = false;
    if (sc == TC_REND_OK)
        sc = tc_rendezvous_run_to_quiescence(idx_canon, true, &bc, &qc, &fbc);
    size_t cn = 0u;
    TcTerm *canon_atoms = tc_rendezvous_snapshot_atoms(idx_canon, &cn);
    double c1 = now_ms();
    res.canon_ms = c1 - c0;
    char *canon_str = canon_atoms ? format_multiset(t_canon, canon_atoms, cn) : NULL;

    res.parity_ok =
        (o_base && tc_outcomes_finished(o_base) && ref_str != NULL) &&
        (sf == TC_REND_OK && qf && !fbf && fast_str != NULL &&
         fn == ref_n && strcmp(fast_str, ref_str) == 0) &&
        (sc == TC_REND_OK && qc && !fbc && canon_str != NULL &&
         cn == ref_n && strcmp(canon_str, ref_str) == 0);

    res.speedup_fast = res.fast_ms > 0.0001 ? res.base_ms / res.fast_ms : 0.0;
    res.speedup_canon = res.canon_ms > 0.0001 ? res.base_ms / res.canon_ms : 0.0;

    printf("  %-14s N=%4d | tc_explore=%9.2f ms | fast=%7.3f ms (%7.1fx) | canon=%7.3f ms (%7.1fx) | parity=%s\n",
           kind, n, res.base_ms, res.fast_ms, res.speedup_fast,
           res.canon_ms, res.speedup_canon, res.parity_ok ? "OK" : "FAIL");
    fflush(stdout);

    check(res.parity_ok, kind);
    if (check_speedup_gate) {
        check(res.speedup_fast >= 10.0, "scaling_speedup_ge_10x_at_1024");
    }

    free(ref_str);
    free(fast_str);
    free(canon_str);
    free(fast_atoms);
    free(canon_atoms);
    tc_rendezvous_free(idx_fast);
    tc_rendezvous_free(idx_canon);
    tc_program_free(p_fast);
    tc_terms_free(t_fast);
    tc_program_free(p_canon);
    tc_terms_free(t_canon);
    tc_outcomes_free(o_base);
    tc_program_free(p_base);
    tc_terms_free(t_base);
    free(src);
    return res;
}

int main(int argc, char **argv) {
    bool run_bench = true;
    bool fast_bench = false;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--no-bench") == 0) run_bench = false;
        if (strcmp(argv[i], "--fast-bench") == 0) fast_bench = true;
    }

    test_group_rho_reflective_await();
    test_group_generic_languages();
    test_group_negative_fallback();
    test_group_arrival_order();
    test_top_note_add_exploit();
    test_canonical_min_differential_fuzzer();
    test_high1_eligibility_rejections();
    test_high2_apply_budget_and_fallback();
    test_medium1_copies_overflow();
    test_low1_cleanups();

    if (run_bench) {
        printf("\n=== Scaling Benchmark (tc_rendezvous vs tc_explore observe=final) ===\n");
        const int sizes[] = {64, 256, 1024};
        size_t n_sizes = fast_bench ? 2u : 3u;
        for (size_t i = 0u; i < n_sizes; ++i) {
            int n = sizes[i];
            run_benchmark("relay_chain", n, gen_relay_chain_program, n == 1024);
        }
        for (size_t i = 0u; i < n_sizes; ++i) {
            int n = sizes[i];
            run_benchmark("dynamic_relay", n, gen_dynamic_relay_program, n == 1024);
        }
        for (size_t i = 0u; i < n_sizes; ++i) {
            int n = sizes[i];
            run_benchmark("fanout", n, gen_fanout_program, n == 1024);
        }
    }

    printf("\nSUMMARY: passed=%d failed=%d\n", g_passed, g_failed);
    return g_failed ? 1 : 0;
}
