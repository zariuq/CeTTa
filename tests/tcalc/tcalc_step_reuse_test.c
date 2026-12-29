/* Sharing the theory must give exactly the same observations as independent
 * reads, including binder spellings, ambiguous answers and exhausted fuel. */
#define _POSIX_C_SOURCE 200809L
#include "native/tcalc/tcalc_cli.h"
#include "native/tcalc/tcalc_collection.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned reads, projections;
TcTerm __real_tc_rigid_head(const TcTerms *, const ProgramView *, TcTerm);
TcTerm __wrap_tc_rigid_head(const TcTerms *terms, const ProgramView *program, TcTerm term) {
    ++projections;
    return __real_tc_rigid_head(terms, program, term);
}

TcProgram *__real_tc_read_program(TcTerms *, const char *, size_t, TcDeclarations *, TcSyntaxError *);
TcProgram *__wrap_tc_read_program(TcTerms *t, const char *s, size_t n, TcDeclarations *d, TcSyntaxError *e) {
    ++reads;
    return __real_tc_read_program(t, s, n, d, e);
}

static void check(TcalcStepProgram **slot, const char *program, const char *profile, const char *state,
                  const char *expect, unsigned expected_reads, bool explore) {
    char *cold = NULL, *warm = NULL;
    size_t n = 0, m = 0;
    FILE *a = open_memstream(&cold, &n), *b = open_memstream(&warm, &m);
    assert(a && b);
    int status;
    if (explore) {
        char input[8192];
        int length = snprintf(input, sizeof input, "%s\n%s\n", program, state);
        assert(length > 0 && (size_t)length < sizeof input);
        status = tcalc_run_text(input, (size_t)length, "tcalc", profile, a, a);
    } else status = tcalc_step_text(program, strlen(program), state, strlen(state), profile, a, a);
    reads = projections = 0;
    int actual = (explore ? tcalc_outcomes_with : tcalc_step_reuse)(
        slot, program, strlen(program), state, strlen(state), profile, b, b);
    assert(!fclose(a) && !fclose(b));
    if (actual != status || n != m || memcmp(cold, warm, n) || !strstr(cold, expect) || reads != expected_reads) {
        fprintf(stderr, "%s on %s (%u reads, expected %u)\nfresh: %s\nagain: %s\n",
                profile, state, reads, expected_reads, cold, warm);
        abort();
    }
    free(cold);
    free(warm);
}

static void compare(TcalcStepProgram **slot, const char *program, const char *profile, const char *state,
                    const char *expect, unsigned expected_reads) {
    check(slot, program, profile, state, expect, expected_reads, false);
}

int main(void) {
    const char *apply = "(step one) (rewrite use (call (x. (@apply $k x)) $r) ~> (@apply $k $r))"
                        "(rewrite save (save $k) ~> (saved $k))";
    const char *choice = "(step one) (rewrite a in ~> left) (rewrite b in ~> right)";
    TcalcStepProgram *slot = NULL;
    compare(&slot, apply, "", "(call (r. (got r)) yes)", "(got yes)", 2);
    assert(slot);
    for (unsigned i = 0; i < 32; ++i) {
        char state[128], expected[64];
        snprintf(expected, sizeof expected, "(k%u. (next k%u))", i, i);
        snprintf(state, sizeof state, "(save %s)", expected);
        compare(&slot, apply, "", state, expected, 1);
        compare(&slot, apply, "", "(call (r. (pair r r)) no)", "(pair no no)", 1);
        compare(&slot, apply, "", "(other x)", "(successors 0)", 1);
    }
    compare(&slot, apply, "budget=1", "(save A)", "(finished false)", 2);
    compare(&slot, apply, "budget=1", "(save B)", "(finished false)", 1);
    compare(&slot, choice, "", "in", "(successors 2)", 2);
    compare(&slot, choice, "", "(step one)", "a state is atoms alone", 1);
    compare(&slot, choice, "", "in", "(successors 2)", 2);
    compare(&slot, "(step one) (rewrite a in ~> LEFT) (rewrite b in ~> right)", "", "in", "LEFT", 2);
    /* A negative premise takes a separate proof search. Warming the
     * type checks once changed "unfinished" to a definite successor. */
    const char *guard =
        "(step one) (object-signature)"
        "(result-sort \"A\" \"N\") (result-sort \"B\" \"N\")"
        "(result-sort \"S\" \"N\") (congruence \"S\" 0 \"N\")"
        "(result-sort \"Ask\" \"N\") (congruence \"Ask\" 0 \"N\")"
        "(mode missing (in $v) (out) (sorts \"N\"))"
        "(mode known (in $v) (out) (sorts \"N\"))"
        "(infer Miss (($x \"N\")) (absent (known $x)) --- (missing $x))"
        "(infer Known (($x \"N\")) --- (known (\"S\" $x)))"
        "(rewrite \"go\" (at \"N\" (\"Ask\" $x) ~> (\"B\") (when (relation \"missing\" (sorts \"N\") $x))))"
        "(rewrite \"win\" (at \"N\" (\"Ask\" (\"S\" $x)) ~> (\"A\")))";
    for (unsigned fuel = 1; fuel <= 224; ++fuel) {
        char profile[32];
        snprintf(profile, sizeof profile, "budget=%u", fuel);
        compare(&slot, guard, profile, "(\"Ask\" (\"B\"))", "(stepped", 2);
        compare(&slot, guard, profile, "(\"Ask\" (\"B\"))", "(stepped", 1);
        compare(&slot, guard, profile, "(\"Ask\" (\"S\" (\"A\")))", "(stepped", 1);
    }
    const char *resume = "(step one) (ready) (transform call (take (ready) (request $x)) (make (reply (r. (got r)) $x)))"
                         "(transform apply (take (reply $k $x)) (make (@apply $k $x)))";
    check(&slot, resume, "", "(request yes)", "(outcome (got yes))", 2, true);
    check(&slot, resume, "", "(request no)", "(outcome (got no))", 1, true);
    check(&slot, resume, "budget=1", "(request yes)", "(finished false)", 2, true);
    check(&slot, resume, "budget=1", "(request no)", "(finished false)", 1, true);
    /* The cache key includes the observation. A state may contain
     * multiple alpha-equal terms with distinct displayed binders. */
    check(&slot, resume, "first=got", "(request left)", "(selected (got left))", 2, true);
    check(&slot, resume, "first=got", "(request right)", "(selected (got right))", 1, true);
    compare(&slot, resume, "first=got", "(request right)", "terminal state", 1);
    check(&slot, resume, "", "(keep (a. a)) (keep (b. b))", "(b. b)", 2, true);
    check(&slot, resume, "", "(keep (c. c)) (keep (d. d))", "(c. c)", 1, true);
    check(NULL, resume, "", "(request cold)", "(outcome (got cold))", 2, true);

    /* Two words of fixed rules. A repeat skips the rule projections.
     * The next query can hit a different word or install a receiver of
     * its own. Neither the old candidates nor the receiver may follow. */
    char rules[7168] = "(step one) (native-binder lam)";
    size_t used = strlen(rules);
    for (unsigned i = 0; i < 65; ++i) {
        int n = snprintf(rules + used, sizeof rules - used,
            "(transform r%u (take (request (p%u) (x. (@apply $f x)))) (make (result (@apply $f v%u))))",
            i, i, i);
        assert(n > 0 && (size_t)n < sizeof rules - used);
        used += (size_t)n;
    }
    const char *request = "(request (p0) (v. (box v)))";
    check(&slot, rules, "", request, "(outcome (result (box v0)))", 2, true);
    unsigned first = projections;
    check(&slot, rules, "", request, "(outcome (result (box v0)))", 1, true);
    assert(projections < first);
    check(&slot, rules, "", "(request (p64) (v. (other v)))", "(outcome (result (other v64)))", 1, true);
    check(&slot, rules, "", "(await (take (tick)) (make (tock))) (tick)", "(outcome (tock))", 1, true);
    check(&slot, rules, "", "(tick)", "(outcome (tick))", 1, true);
    tcalc_step_free(slot);
    puts("PASS: prepared contextual steps read only each new state and agree byte for byte with fresh calls");
}
