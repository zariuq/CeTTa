/* tcalc_successors_test.c - tc_successors, one step of a discipline from a
 * given state: the states reached, a quiescent state, a set store's firing
 * that changes nothing, an ambiguous state under unique, identical atoms that
 * reach one state, and a term that cannot be an atom.  Then tc_quiescent, and
 * tc_canonical_key: one key for one state written two ways, two keys for
 * states that differ only in how their atoms share an unknown. */
#include "tcalc_core.h"
#include "tcalc_records.h"
#include "tcalc_scoped.h"
#include "tcalc_solver.h"
#include "tcalc_syntax.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int failures;

static void check(bool ok, const char *what) {
    if (!ok) { printf("FAIL: tc_successors: %s\n", what); failures++; }
}

/* The program's successors from its own initial atoms under `how`. */
static TcOutcomes *step_of(const char *text, TcInterpretation how, TcTerms **terms,
                           TcProgram **program, TcTerm *atoms, size_t *n, size_t cap) {
    TcDeclarations d;
    TcSyntaxError e;
    *terms = tc_terms_new();
    *program = tc_read_program(*terms, text, strlen(text), &d, &e);
    free(d.region);
    if (!*program) { printf("FAIL: tc_successors: reading %s\n", text); failures++; return NULL; }
    /* the initial atoms, read back as atoms of a state */
    TcInterpretation run = how;
    run.observe = TC_OBSERVE_RUN;
    run.budget = 1;
    TcOutcomes *first = tc_explore(*program, &run);
    size_t count = 0;
    const TcTerm *r = first && tc_outcomes_count(first) ? tc_outcome_atoms(first, 0, &count) : NULL;
    *n = count < cap ? count : cap;
    if (r) memcpy(atoms, r, *n * sizeof *atoms);
    tc_outcomes_free(first);
    return tc_successors(*program, &how, atoms, *n);
}

static TcInterpretation interpretation(TcStep step, TcStore store) {
    return (TcInterpretation){.step = step, .ask = TC_ASK_AFTER_TELLS, .store = store,
                              .matches = TC_MATCHES_SYMMETRIC, .budget = 1000,
                              .backend = TC_BACKEND_C, .observe = TC_OBSERVE_OUTCOMES};
}

/* Unknowns shared across packed rows and external argument vectors
 * have one numbering. A local is still not an unknown of the state. */
static void check_shared_names(TcTerms *t, TcTerm p, TcTerm q, TcTerm before) {
    TcTerm zero = tc_unknown(t, 0), other = tc_unknown(t, 9);
    TcTerm p0 = tc_expression(t, (TcTerm[]){p, zero}, 2);
    TcTerm px = tc_expression(t, (TcTerm[]){p, other}, 2);
    TcTerm q0 = tc_expression(t, (TcTerm[]){q, p0, zero}, 3);
    TcTerm qx = tc_expression(t, (TcTerm[]){q, px, other}, 3);
    TcTerm qy = tc_expression(t, (TcTerm[]){q, px, zero}, 3);
    TcTerm large = tc_expression(t, (TcTerm[]){p, q, p0, q0}, 4);
    TcTerm old = tc_expression(t, (TcTerm[]){p, q, px, qx}, 4);
    size_t n = 0, m = 0;
    TcTerm *a = tc_canonical_key(t, (TcTerm[]){qx, before, px, old, px}, 5, TC_STORE_SET, &n);
    TcTerm *b = tc_canonical_key(t, (TcTerm[]){p0, large, before, q0}, 4, TC_STORE_SET, &m);
    check(a && b && n == 4 && m == n && !memcmp(a, b, n * sizeof *a), "same sharing after renaming");
    free(a);
    free(b);
    a = tc_canonical_key(t, (TcTerm[]){px, qy}, 2, TC_STORE_MULTISET, &n);
    b = tc_canonical_key(t, (TcTerm[]){p0, q0}, 2, TC_STORE_MULTISET, &m);
    check(a && b && n == 2 && m == n && memcmp(a, b, n * sizeof *a), "different sharing");
    free(a);
    free(b);
    TcTerm local = tc_local(t, 2);
    TcTerm open = tc_expression(t, (TcTerm[]){p, local}, 2);
    a = tc_canonical_key(t, &open, 1, TC_STORE_MULTISET, &n);
    check(!a, "nested local is no state");
    free(a);
}

/* Symbol order is independent of expression allocation order. Test each
 * direction of borrowing, including two overlapping program lifetimes. */
static void check_keys(bool compact, bool packed) {
    TcTerms *terms = tc_terms_new_compact(compact);
    check(terms != NULL, "term table");
    if (!terms) return;
    TcProgram *one = tc_program_new(terms), *two = tc_program_new(terms);
    check(one && two && !tc_terms_enable_inline_small(terms), "programs retain their layout");
    tc_program_free(two);
    check(!tc_terms_enable_inline_small(terms), "first program is still reading");
    tc_program_free(one);
    tr_ctx *reader = tr_ctx_on_heads(terms);
    check(reader && !tc_terms_enable_inline_small(terms), "solver retains its layout");
    tr_ctx_free(reader);
    if (packed) {
        check(tc_terms_enable_inline_small(terms), "empty released table accepts packed children");
        check(!tc_program_new(terms) && !tr_ctx_on_fields(terms) && !tr_ctx_on_heads(terms),
              "offset readers require external children");
    }
    TcTerm p = tc_symbol(terms, "p", 1), q = tc_symbol(terms, "q", 1);
    TcTerm second = tc_expression(terms, (TcTerm[]){q, p}, 2);
    TcTerm first = tc_expression(terms, (TcTerm[]){p, q}, 2);
    size_t n = 0;
    TcTerm *key = tc_canonical_key(terms, (TcTerm[]){second, first}, 2, TC_STORE_MULTISET, &n);
    check(key && n == 2 && key[0] == first && key[1] == second, "canonical key uses the symbolic head");
    free(key);
    if (packed) {
        uint64_t fuel = 100;
        uint32_t total = 0;
        TcTerm output = 0;
        check(tc_scoped_request(terms, TC_SCOPED_NORMALIZE, first, 0, 0, &output, &total, &fuel) ==
              TC_SCOPED_UNDECIDED && !terms->failed, "no verdict from an unavailable solver layout");
    }
    const size_t nodes = terms->nodes, items = terms->items;
    TcTerms *overlay = tc_terms_new_overlay(terms);
    check(overlay != NULL, "overlay");
    if (overlay) {
        check(!tc_program_new(overlay) && !tr_ctx_on_fields(overlay) && !tr_ctx_on_heads(overlay),
              "programs and solvers require one node array");
        check_shared_names(overlay, p, q, first);
        check(terms->nodes == nodes && terms->items == items, "overlay leaves base untouched");
        tc_terms_free(overlay);
    }
    check_shared_names(terms, p, q, first);
    tc_terms_free(terms);
}

/* A complete trace and the optional edits between its states. A
 * budget can end before any change, and two copies prevent batching. */
static void check_run_changes(bool copies) {
    const char *text = copies
        ? "(transform serve (take (p $x)) (make (q $x)) (make (q $x))) (p a) (p a)"
        : "(transform serve (take (p $x)) (make (q $x)) (make (q $x))) (p a) (p b)";
    TcDeclarations d;
    TcSyntaxError error;
    TcTerms *terms = tc_terms_new();
    TcProgram *program = tc_read_program(terms, text, strlen(text), &d, &error);
    free(d.region);
    check(program != NULL, "read the run");
    for (uint64_t budget = 1; program && budget <= 4; ++budget) {
        TcInterpretation how = interpretation(TC_STEP_ONE, TC_STORE_MULTISET);
        how.observe = TC_OBSERVE_RUN;
        how.budget = budget;
        how.schedule = RUN_SCHEDULE_CANONICAL;
        how.shortcuts = TC_SHORTCUTS_TAKEN;
        TcOutcomes *actual = tc_explore(program, &how);
        how.shortcuts = TC_SHORTCUTS_NONE;
        TcOutcomes *full = tc_explore(program, &how);
        check(actual && full && tc_outcomes_complete_memory(actual) &&
              tc_outcomes_complete_memory(full), "run using complete storage");
        if (actual && full) {
            size_t states = tc_outcomes_count(actual), changes = 0;
            const TcRunEdit *edit = tc_outcome_edits(actual, &changes);
            check(states == tc_outcomes_count(full) && states == (budget < 3 ? budget : 3) &&
                  tc_outcomes_finished(actual) == tc_outcomes_finished(full) &&
                  tc_outcomes_work(actual) == tc_outcomes_work(full), "same stopping point");
            if (copies || budget == 1) {
                check(!edit && !changes, "no edits without a scheduled transition");
                if (budget == 1)
                    check(tc_outcomes_matches(actual) == tc_outcomes_matches(full) &&
                          tc_outcomes_atoms_met(actual) == tc_outcomes_atoms_met(full),
                          "a declined wave keeps its selections");
            } else {
                check(edit && changes == 2 * (states - 1), "one edit per distinct key");
                for (size_t j = 0; j < changes; ++j) {
                    check(edit[j].outcome == j/2 + 1, "edit order");
                    int counts[2] = {0, 0};
                    for (size_t side = 0; side < 2; ++side) {
                        size_t n;
                        const TcTerm *at = tc_outcome_atoms(full, j/2 + side, &n);
                        for (size_t k = 0; k < n; ++k)
                            if (at[k] == edit[j].atom) ++counts[side];
                    }
                    check(counts[1] - counts[0] == edit[j].amount, "signed multiplicity");
                }
            }
            for (size_t i = 0; i < states && i < tc_outcomes_count(full); ++i) {
                size_t n, m;
                const TcTerm *a = tc_outcome_atoms(actual, i, &n);
                const TcTerm *b = tc_outcome_atoms(full, i, &m);
                check(n == m && !memcmp(a, b, n*sizeof(*a)), "identical physical outcome order");
            }
        }
        tc_outcomes_free(actual);
        tc_outcomes_free(full);
    }
    tc_program_free(program);
    tc_terms_free(terms);
}

/* Compare every successor, including order and duplicates, at both
 * sides of the accounting cut. The reference builds all partial bags. */
static void joint_choices(const char *text, TcStep step, uint64_t full_charge,
                          size_t alternatives) {
    TcDeclarations d;
    TcSyntaxError error;
    TcTerms *terms = tc_terms_new();
    TcProgram *program = tc_read_program(terms, text, strlen(text), &d, &error);
    free(d.region);
    check(program != NULL, "read the joint choice");
    if (!program) { tc_terms_free(terms); return; }
    size_t n;
    const TcTerm *input = tc_program_atoms(program, &n);
    for (uint64_t budget = 1; budget <= full_charge + 1; ++budget) {
        TcInterpretation how = interpretation(step, TC_STORE_MULTISET);
        how.budget = budget;
        how.shortcuts = TC_SHORTCUTS_NONE;
        TcOutcomes *baseline = tc_successors(program, &how, input, n);
        how.shortcuts = TC_SHORTCUTS_TAKEN;
        TcOutcomes *actual = tc_successors(program, &how, input, n);
        if (!actual || !baseline) {
            check(false, "joint expansion");
        } else {
            bool complete = budget >= full_charge;
            check(tc_outcomes_complete_memory(actual) && tc_outcomes_complete_memory(baseline),
                  "joint expansion uses complete storage");
            check(tc_outcomes_finished(baseline) == complete &&
                  tc_outcomes_finished(actual) == complete, "joint cutoff");
            check(tc_outcomes_work(actual) == (complete ? full_charge : budget) &&
                  tc_outcomes_work(actual) == tc_outcomes_work(baseline), "joint charge");
            check(tc_outcomes_count(actual) == (complete ? alternatives : 0) &&
                  tc_outcomes_count(baseline) == tc_outcomes_count(actual), "all maximal choices");
            for (size_t i = 0; i < tc_outcomes_count(actual) && i < tc_outcomes_count(baseline); ++i) {
                size_t a, b;
                const TcTerm *l = tc_outcome_atoms(actual, i, &a);
                const TcTerm *r = tc_outcome_atoms(baseline, i, &b);
                check(a == b && (!a || !memcmp(l, r, a * sizeof(*l))), "same joint updates in order");
            }
        }
        tc_outcomes_free(actual);
        tc_outcomes_free(baseline);
    }
    tc_program_free(program);
    tc_terms_free(terms);
}

static void joint_budget(void) {
    const char *compete =
        "(transform r (read (value $x)) (make (read $x))) "
        "(transform s (read (value $x)) (make (see $x))) "
        "(transform t (take (value $x)) (make (took $x))) (value k)";
    joint_choices(compete, TC_STEP_MAXIMAL, 5, 2);
    joint_choices(compete, TC_STEP_EVERY, 1, 0);
    const char *two = "(transform pass (take (m $x)) (make (n $x))) (m k) (m k)";
    joint_choices(two, TC_STEP_MAXIMAL, 4, 1);
    joint_choices(two, TC_STEP_EVERY, 1, 1);
    joint_choices("(transform conflict (take (x)) (make (a))) "
                  "(transform other (take (x)) (make (b))) "
                  "(transform skip (take (y))) (x) (y)", TC_STEP_MAXIMAL, 6, 2);
    joint_choices("(transform two (take (p $x) (p $x)) (make (x $x))) "
                  "(p a) (p a) (p a)", TC_STEP_MAXIMAL, 4, 1);
    joint_choices("(transform mutual (take (p $x)) (read (p $x)) (make (m $x))) "
                  "(p a) (p a)", TC_STEP_MAXIMAL, 3, 1);
    joint_choices("(transform item (take (p $x)) (make (q $x))) (p a) (p b) (p c)",
                  TC_STEP_MAXIMAL, 8, 1);
    joint_choices("(transform unused (take (m $x)) (make (q $x))) (p a)",
                  TC_STEP_MAXIMAL, 1, 0);
    joint_choices("(transform emit (make (q))) (transform drop (take (p))) (p)",
                  TC_STEP_MAXIMAL, 4, 1);
}

/* Full-width accounting. A result at 2^k units includes the initial
 * state expansion. Larger compatible sets cannot fit at any limit. */
static void joint_width(void) {
    char text[8192];
    for (size_t n = 62; n <= 66; ++n) {
        size_t used = (size_t)snprintf(text, sizeof text,
            "(transform forward (take (m $x)) (make (next $x))) ");
        for (size_t i = 0; i < n; ++i)
            used += (size_t)snprintf(text + used, sizeof text - used, "(m v%zu) ", i);
        TcInterpretation how = interpretation(TC_STEP_MAXIMAL, TC_STORE_MULTISET);
        how.budget = UINT64_MAX;
        how.shortcuts = TC_SHORTCUTS_TAKEN;
        TcTerms *terms;
        TcProgram *program;
        TcTerm atoms[66];
        size_t count = 0;
        TcOutcomes *answer = step_of(text, how, &terms, &program, atoms, &count, 66);
        check(answer && count == n && tc_outcomes_complete_memory(answer), "large joint selection");
        if (answer) {
            check(tc_outcomes_finished(answer) == (n < 64) &&
                  tc_outcomes_count(answer) == (n < 64 ? 1u : 0u) &&
                  tc_outcomes_work(answer) == (n < 64 ? UINT64_C(1) << n : UINT64_MAX),
                  "a cut before maximality yields no subset");
        }
        tc_outcomes_free(answer);
        tc_program_free(program);
        tc_terms_free(terms);
    }
}

/* Dynamic plans survive cuts between taking the first occurrence and
 * deciding the second. The supplied state differs from the program's
 * initial state. No later expansion of a successor belongs to this step. */
static void probe_join(void) {
    const char *rules = "(unrelated) (transform later (take (P 1 1)) (make (lost)))";
    const char *facts = "(whenever (x. (y. (clauses (take (L x) (R y)) "
                        "(check (< (+ x y) 4)) (make (P x y)))))) (L 1) (L 2) (R 1) (R 2)";
    TcTerms *terms = tc_terms_new();
    TcDeclarations d;
    TcSyntaxError error;
    TcProgram *program = tc_read_program(terms, rules, strlen(rules), &d, &error);
    free(d.region);
    TcProgram *state = tc_read_program(terms, facts, strlen(facts), &d, &error);
    free(d.region);
    check(program && state, "separate state and program");
    if (program && state) {
        size_t n;
        const TcTerm *input = tc_program_atoms(state, &n);
        TcInterpretation how = interpretation(TC_STEP_ONE, TC_STORE_MULTISET);
        const uint64_t budgets[] = {0, 1, 1000};
        for (size_t pass = 0; pass < sizeof budgets / sizeof *budgets; ++pass) {
            how.budget = budgets[pass];
            TcOutcomes *whole = tc_successors(program, &how, input, n);
            TcExploration *s = tc_exploration_open(program, &how, true, state);
            check(s && whole, "open a step at the supplied state");
            if (s && whole) {
                size_t visits = 0;
                uint64_t previous = 0;
                do {
                    ++visits;
                    bool more = tc_exploration_visit(s);
                    const TcOutcomes *v = tc_exploration_view(s);
                    uint64_t met = tc_outcomes_atoms_met(v);
                    check(met >= previous && met - previous <= 1, "one candidate per probe");
                    previous = met;
                    if (!more) break;
                    check(!tc_outcomes_finished(v), "no premature completion");
                } while (visits < 200);
                const TcOutcomes *v = tc_exploration_view(s);
                check(pass ? visits > 4 && visits < 200 : visits == 1, "progress inside the join");
                check(tc_outcomes_work(v) == (pass ? 1u : 0u), "one charge for an expansion");
                check(tc_outcomes_finished(v) == tc_outcomes_finished(whole) &&
                      tc_outcomes_work(v) == tc_outcomes_work(whole), "same guest charge");
                size_t count = tc_outcomes_count(v);
                check(count == (pass ? 3u : 0u) && count == tc_outcomes_count(whole),
                      "three ordered pairs only with enough guest budget");
                check(tc_outcomes_finished(v) == (pass != 0), "guest cutoff differs from a host pause");
                for (size_t i = 0; i < count && i < tc_outcomes_count(whole); ++i) {
                    size_t m, k;
                    const TcTerm *a = tc_outcome_atoms(v, i, &m);
                    const TcTerm *b = tc_outcome_atoms(whole, i, &k);
                    check(m == k && !memcmp(a, b, m * sizeof *a), "same immediate successor");
                }
            }
            if (s) { tc_exploration_release(s); free(s); }
            tc_outcomes_free(whole);
        }
    }
    tc_program_free(state);
    tc_program_free(program);
    tc_terms_free(terms);
}

/* A step that can pause and one taken at once agree on which successors are the
 * same. A name that only this step has issued tells nobody anything: with one
 * issued and forgotten, or none, one state is left. It is different when the
 * supplied state holds a collection, whose order can show names; the program's
 * own atoms say nothing about that. */
static void one_identity(void) {
    const char *forget = "(transform forget (take (go)) (fresh $x) (make (k))) (transform skip (take (go)) (make (k)))";
    const struct { const char *state; size_t successors; } cases[] = {{"(go)", 1}, {"(go) (held (bag 1 2))", 2}};
    for (size_t c = 0; c < sizeof cases / sizeof cases[0]; ++c) {
        TcTerms *terms = tc_terms_new();
        TcDeclarations d;
        TcSyntaxError error;
        TcProgram *program = tc_read_program(terms, forget, strlen(forget), &d, &error);
        free(d.region);
        TcProgram *state = tc_read_program(terms, cases[c].state, strlen(cases[c].state), &d, &error);
        free(d.region);
        check(program && state, "a program and a state of its own");
        if (program && state) {
            TcInterpretation how = interpretation(TC_STEP_ONE, TC_STORE_MULTISET);
            size_t n;
            const TcTerm *atoms = tc_program_atoms(state, &n);
            TcOutcomes *whole = tc_successors(program, &how, atoms, n);
            TcExploration *s = tc_exploration_open(program, &how, true, state);
            while (s && tc_exploration_visit(s)) {}
            size_t paused = s ? tc_outcomes_count(tc_exploration_view(s)) : 0, at_once = whole ? tc_outcomes_count(whole) : 0;
            if (paused != cases[c].successors || at_once != cases[c].successors)
                printf("  from %s: %zu successors with pauses, %zu at once, %zu expected\n", cases[c].state, paused, at_once, cases[c].successors);
            check(paused == cases[c].successors && at_once == cases[c].successors, "one identity of states in both ways to take a step");
            if (s) { tc_exploration_release(s); free(s); }
            tc_outcomes_free(whole);
        }
        tc_program_free(state);
        tc_program_free(program);
        tc_terms_free(terms);
    }
}

int main(void) {
    one_identity();
    probe_join();
    joint_budget();
    joint_width();
    check_run_changes(true);
    check_run_changes(false);
    check_keys(false, false);
    check_keys(false, true);
    check_keys(true, false);
    check_keys(true, true);
    TcTerms *terms;
    TcProgram *program;
    TcTerm atoms[16];
    size_t n;

    const char *race = "(token) (transform a (take (token)) (make (got a))) (transform b (take (token)) (make (got b)))";
    TcOutcomes *o = step_of(race, interpretation(TC_STEP_ONE, TC_STORE_MULTISET), &terms, &program, atoms, &n, 16);
    check(o && tc_outcomes_finished(o) && tc_outcomes_count(o) == 2, "a race has two successors");
    if (o && tc_outcomes_count(o) == 2) {   /* each successor is quiescent */
        size_t m;
        const TcTerm *next = tc_outcome_atoms(o, 0, &m);
        TcInterpretation one = interpretation(TC_STEP_ONE, TC_STORE_MULTISET);
        TcOutcomes *after = tc_successors(program, &one, next, m);
        check(after && tc_outcomes_finished(after) && tc_outcomes_count(after) == 0,
              "a quiescent state has no successor");
        tc_outcomes_free(after);
    }
    tc_outcomes_free(o);
    TcInterpretation unique = interpretation(TC_STEP_UNIQUE, TC_STORE_MULTISET);
    o = tc_successors(program, &unique, atoms, n);
    check(o && tc_outcomes_count(o) == 0 && tc_outcomes_ambiguous(o) == 1,
          "under unique the race is ambiguous");
    tc_outcomes_free(o);
    TcInterpretation one = interpretation(TC_STEP_ONE, TC_STORE_MULTISET);
    check(tc_quiescent(program, &one, atoms, n) == 0, "the race's state is not quiescent");
    check(tc_quiescent(program, &unique, atoms, n) == 1, "an ambiguous state of unique has no step");
    TcTerm got[2] = {tc_symbol(terms, "got", 3), tc_symbol(terms, "a", 1)};
    TcTerm done = tc_expression(terms, got, 2);
    check(tc_quiescent(program, &one, &done, 1) == 1, "a state with no token is quiescent");
    TcTerm stray = tc_local(terms, 0);
    check(tc_quiescent(program, &one, &stray, 1) == -1, "a term with a local is no state");
    tc_program_free(program);
    tc_terms_free(terms);

    /* canonical keys: (p ?1) (q ?1) and (q ?0) (p ?0) are one state;
     * (p ?0) (q ?1) is another, its atoms sharing no unknown */
    terms = tc_terms_new();
    TcTerm p = tc_symbol(terms, "p", 1), q = tc_symbol(terms, "q", 1);
    TcTerm u0 = tc_unknown(terms, 0), u1 = tc_unknown(terms, 1);
    TcTerm p1[2] = {p, u1}, q1[2] = {q, u1}, p0[2] = {p, u0}, q0[2] = {q, u0};
    TcTerm first[2] = {tc_expression(terms, p1, 2), tc_expression(terms, q1, 2)};
    TcTerm second[2] = {tc_expression(terms, q0, 2), tc_expression(terms, p0, 2)};
    TcTerm apart[2] = {tc_expression(terms, p0, 2), tc_expression(terms, q1, 2)};
    size_t ka, kb, kc;
    TcTerm *a = tc_canonical_key(terms, first, 2, TC_STORE_MULTISET, &ka);
    TcTerm *b = tc_canonical_key(terms, second, 2, TC_STORE_MULTISET, &kb);
    TcTerm *c = tc_canonical_key(terms, apart, 2, TC_STORE_MULTISET, &kc);
    check(a && b && ka == 2 && kb == 2 && memcmp(a, b, 2 * sizeof *a) == 0,
          "one state written two ways has one key");
    check(a && c && kc == 2 && memcmp(a, c, 2 * sizeof *a) != 0,
          "atoms that share an unknown are not atoms that do not");
    free(a); free(b); free(c);
    TcTerm twice[2] = {first[0], first[0]};
    size_t ks, km;
    TcTerm *s = tc_canonical_key(terms, twice, 2, TC_STORE_SET, &ks);
    TcTerm *m = tc_canonical_key(terms, twice, 2, TC_STORE_MULTISET, &km);
    check(s && m && ks == 1 && km == 2, "a set store keeps one of equal atoms, a multiset both");
    free(s); free(m);
    tc_terms_free(terms);

    const char *again = "(p) (transform copy (read (p)) (make (p)))";
    o = step_of(again, interpretation(TC_STEP_ONE, TC_STORE_SET), &terms, &program, atoms, &n, 16);
    check(o && tc_outcomes_count(o) == 0, "a set store's firing that changes nothing is no step");
    tc_outcomes_free(o);
    TcInterpretation multiset = interpretation(TC_STEP_ONE, TC_STORE_MULTISET);
    o = tc_successors(program, &multiset, atoms, n);
    check(o && tc_outcomes_count(o) == 1, "under a multiset store the same firing is a step");
    tc_outcomes_free(o);
    TcTerm local = tc_local(terms, 0);
    check(tc_successors(program, &multiset, &local, 1) == NULL, "a term with a local is refused");
    tc_program_free(program);
    tc_terms_free(terms);

    const char *counter = "(at loop) (c) (c) (c) (transform decrement (take (at loop) (c)) (make (at add)))";
    o = step_of(counter, interpretation(TC_STEP_ONE, TC_STORE_MULTISET), &terms, &program, atoms, &n, 16);
    check(o && tc_outcomes_count(o) == 1, "three identical atoms: three matches, one successor");
    tc_outcomes_free(o);
    tc_program_free(program);
    tc_terms_free(terms);

    /* The question supplies atoms which were unknown when the program
     * was built. A second question must neither inherit nor lose them. */
    terms = tc_terms_new();
    TcSyntaxError error;
    TcDeclarations declarations;
    const char *prefix = "(transform start (read (seed)) (make (water)))";
    program = tc_read_program(terms, prefix, strlen(prefix), &declarations, &error);
    free(declarations.region);
    TcInterpretation every = interpretation(TC_STEP_EVERY, TC_STORE_SET);
    check(program && tc_explore_by_delta(program, &every), "a fixed growing set can run by delta");
    const char *later = "(await (take (water)) (make (tea))) (water)";
    TcProgram *supplied = tc_read_program(terms, later, strlen(later), &declarations, &error);
    free(declarations.region);
    const TcTerm *fresh = tc_program_atoms(supplied, &n);
    check(program && tc_explore_by_delta(program, &every), "a different space sharing the term table cannot change the plan");
    check(supplied && !tc_explore_by_delta(supplied, &every), "a late take invalidates the static delta choice");
    for (int attempt = 0; attempt < 2; ++attempt) {
        o = tc_successors(program, &one, fresh, n);
        size_t size = 0;
        const TcTerm *end = o && tc_outcomes_count(o) == 1 ? tc_outcome_atoms(o, 0, &size) : NULL;
        TcTerm tea = tc_symbol(terms, "tea", 3);
        check(end && size == 1 && end[0] == tc_expression(terms, &tea, 1),
              "the supplied transform acts in its own question");
        tc_outcomes_free(o);
        check(tc_program_rules(program) == 1, "the fixed program has not grown");
        check(tc_quiescent(program, &one, fresh + 1, n - 1) == 1, "a later question cannot see a removed transform");
    }
    tc_program_free(supplied);
    tc_program_free(program);
    tc_terms_free(terms);

    if (!failures)
        printf("PASS: tc_successors (one step from a given state): 9; tc_quiescent: 6; "
               "tc_canonical_key: sharing, multiplicity and order across layouts; delta eligibility: 3; fixed program: 2\n");
    return failures ? 1 : 0;
}
