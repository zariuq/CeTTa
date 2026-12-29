/* One elaboration per source, with and without the optional planner.
 * Inject refusals at the boundary between the planner and the ordinary
 * runner. The planner cannot commit partial work to that runner. */
#define _POSIX_C_SOURCE 200809L
#include "evidence.h"
#include "tcalc_cli.h"
#include "tcalc_pool.h"
#include <stdlib.h>
#include <string.h>

#define CHECK(test) do { if (!(test)) { fprintf(stderr, "check failed at %d: %s\n", __LINE__, #test); exit(1); } } while (0)

static const char jobs[] =
    "(step one)(transform eval (take (job $n $k)) (make (reply (@apply $k unit))))"
    "(job a (u. (z. (send u z)))) (job b (u. (w. (get u w))))";
static const char contextual[] =
    "(result-sort \"T\" \"Sort\")(telescope \"a\" (result \"T\"))"
    "(telescope \"b\" (result \"T\"))(rewrite \"go\" (at \"T\" (\"a\") ~> (\"b\")))"
    "(object-signature)(\"a\")";

static size_t reads, attempts, releases, fallbacks;
static TcProgram *original;
static size_t borrowed_size;
static uint64_t proposed_work;
static uint64_t fallback_cost;
static enum { REFUSE, INCOMPLETE, SHORT, OVER, MISSING, VALID } proposal;

TcProgram *__real_tc_read_program(TcTerms *, const char *, size_t, TcDeclarations *, TcSyntaxError *);
TcProgram *__wrap_tc_read_program(TcTerms *terms, const char *text, size_t length,
                                 TcDeclarations *declarations, TcSyntaxError *error) {
    ++reads;
    original = __real_tc_read_program(terms, text, length, declarations, error);
    borrowed_size = tc_terms_size(terms);
    return original;
}

static bool propose(TcProgram *program, const TcInterpretation *how, uint32_t workers,
                    TcalcPlan *plan, FILE *err) {
    CHECK(program == original && tc_terms_size(tc_program_terms(program)) == borrowed_size);
    CHECK(how->observe == TC_OBSERVE_OUTCOMES && how->step == TC_STEP_ONE && workers == 2);
    ++attempts;
    const TcalcPlanner *real = cetta_oslf_transform_planner();
    CHECK(real->try_run(program, how, workers, plan, err));
    proposed_work = tcalc_work_spent(plan->report.charges);
    CHECK(proposed_work && proposed_work == plan->report.work && plan->report.charges.planning);
    CHECK(plan->owner && plan->report.terms && plan->report.terms != tc_program_terms(program));
    CHECK(tc_terms_size(tc_program_terms(program)) == borrowed_size);
    switch (proposal) {
    case REFUSE: return false;
    case INCOMPLETE: plan->report.finished = false; break;
    case SHORT: plan->report.memory_ok = false; break;
    case OVER: plan->report.work = how->budget + 1; break;
    case MISSING: plan->report.atom_count = NULL; break;
    case VALID: break;
    }
    return true;
}

static void discard(TcalcPlan *plan) {
    CHECK(plan->owner);
    ++releases;
    cetta_oslf_transform_planner()->release(plan);
    CHECK(!plan->owner && !plan->report.terms);
}

static bool fallback(void *env, TcProgram *program, const TcInterpretation *how) {
    (void)env;
    ++fallbacks;
    CHECK(releases == attempts && program == original && how->budget == 300 - proposed_work);
    CHECK(tc_terms_size(tc_program_terms(program)) == borrowed_size);
    return fallback_cost != 0;
}

/* A host store can discover after a probe that it cannot represent a
 * product. Its receipt must be added to the earlier rejected proposal. */
static bool decline_store(void *env, TcProgram *program, const TcInterpretation *how,
                          TcalcReport *report, bool *declined) {
    (void)env;
    CHECK(program == original && how->budget == 300 - proposed_work);
    CHECK(fallback_cost <= how->budget);
    report->work = fallback_cost;
    *declined = true;
    return false;
}

static char *run(const char *text, const char *profile, bool automatic,
                 const TcalcRunOptions *options, FILE *err) {
    size_t bytes;
    char *result = NULL;
    FILE *out = open_memstream(&result, &bytes);
    CHECK(out);
    reads = attempts = releases = fallbacks = 0;
    proposed_work = 0;
    int status = automatic
        ? cetta_oslf_transform_auto(text, strlen(text), profile, 1, out, err)
        : tcalc_run_text_options(text, strlen(text), "tcalc", profile, options, out, err);
    CHECK(!status && !fclose(out) && bytes && reads == 1);
    return result;
}

static void boundaries(FILE *err) {
    const char *profile = "budget=300";
    const TcalcExplorer ordinary = {.runs = fallback, .explore = decline_store};
    const TcalcPlanner planner = {.try_run = propose, .release = discard};
    TcalcWork paid;
    TcalcRunOptions options = {.workers = 2, .fallback = &ordinary, .receipt = &paid};
    char *base = run(jobs, profile, false, NULL, err);
    CHECK(strstr(base, "(states 4)") && strstr(base, "(z. (send unit z))"));
    char *missing = run(jobs, profile, false, &options, err);
    CHECK(fallbacks == 1 && !strcmp(missing, base));
    uint64_t ordinary_work = paid.ordinary;
    CHECK(ordinary_work && tcalc_work_spent(paid) == ordinary_work && !paid.discarded && !paid.planning);
    free(missing);
    const TcalcPlanner incomplete = {.try_run = propose};
    options.planner = &incomplete;
    missing = run(jobs, profile, false, &options, err);
    CHECK(!attempts && fallbacks == 1 && !strcmp(missing, base));
    free(missing);

    options.planner = &planner;
    for (proposal = REFUSE; proposal <= VALID; ++proposal) {
        char *result = run(jobs, profile, false, &options, err);
        CHECK(attempts == 1 && releases == 1);
        CHECK(paid.planning && tcalc_work_spent(paid) == proposed_work + paid.ordinary);
        if (proposal == VALID) CHECK(!fallbacks && !paid.discarded && !paid.ordinary &&
            strstr(result, "(states 3)") && strstr(result, "(z. (send unit z))") &&
            strstr(result, "(w. (get unit w))"));
        else {
            const char *work = strstr(base, "(work ");
            CHECK(fallbacks == 1 && paid.discarded == proposed_work && paid.ordinary == ordinary_work);
            CHECK(work && !strncmp(base, result, (size_t)(work - base)) && strstr(result, "(finished true)"));
        }
        free(result);
    }
    proposal = INCOMPLETE;
    fallback_cost = 7;
    char *retried = run(jobs, profile, false, &options, err);
    CHECK(paid.discarded == proposed_work + fallback_cost &&
          paid.ordinary == ordinary_work + fallback_cost && fallbacks == 1);
    CHECK(!strncmp(retried, base, (size_t)(strstr(base, "(work ") - base)) &&
          strstr(retried, "(finished true)"));
    free(retried);
    fallback_cost = 300 - proposed_work;
    retried = run(jobs, profile, false, &options, err);
    CHECK(tcalc_work_spent(paid) == 300 && paid.discarded == 300 &&
          !strstr(retried, "(outcome ") && strstr(retried, "(work 300) (finished false)"));
    free(retried);
    fallback_cost = 0;
    free(base);
    options.fallback = NULL;
    const char *names[] = {"observe=run", "step=all", "step=round", "internal=equational", "oslf=reference", NULL};
    for (size_t i = 0; i < sizeof(names)/sizeof(*names); ++i) {
        const char *text = names[i] ? jobs : contextual;
        char *normal = run(text, names[i], false, NULL, err);
        char *actual = run(text, names[i], false, &options, err);
        CHECK(!attempts && !releases && !strcmp(actual, normal));
        free(normal);
        free(actual);
    }

    char *serial = run(jobs, profile, true, NULL, err);
    CHECK(strstr(serial, "(states 3)") && strstr(serial, "(w. (get unit w))"));
    free(serial);
    char *partial = run(jobs, "budget=1", true, NULL, err);
    char *normal = run(jobs, "budget=1", false, NULL, err);
    CHECK(strstr(partial, "(work 1) (finished false)") && !strstr(partial, "(outcome ") &&
          strstr(normal, "(finished false)"));
    free(partial);
    free(normal);
}

/* A frontend with an existing TcProgram does not need the text runner.
 * Reuse it for different observations and after a speculative timeout. */
static void typed(FILE *err) {
    TcTerms *terms = tc_terms_new();
    CHECK(terms);
    TcSyntaxError error;
    TcDeclarations declarations;
    reads = 0;
    TcProgram *p = tc_read_program(terms, jobs, strlen(jobs), &declarations, &error);
    CHECK(p && reads == 1);
    size_t count;
    const TcTerm *seed = tc_program_atoms(p, &count);
    size_t extent = tc_terms_extent(terms);
    const TcalcPlanner *planner = cetta_oslf_transform_planner();
    TcInterpretation how = {.budget = 300};
    for (size_t i = 0; i < 9; ++i) {
        TcalcPlan plan = {0};
        how.observe = i == 0 ? TC_OBSERVE_RUN : TC_OBSERVE_OUTCOMES;
        how.step = i == 1 ? TC_STEP_MAXIMAL : TC_STEP_ONE;
        how.shortcuts = i == 2 ? TC_SHORTCUTS_NONE : TC_SHORTCUTS_TAKEN;
        /* This prefix finishes in six work units. Stop just before and
         * exactly at its last step to check both accounting paths. */
        how.budget = i == 3 ? 1 : i == 5 ? 5 : i == 7 ? 6 : i == 8 ? UINT64_MAX : 300;
        uint32_t workers = i == 4 ? 0 : i == 6 ? 2 : 1;
        CHECK(planner->try_run(p, &how, workers, &plan, err) == (i >= 6));
        CHECK(plan.report.charges.planning <= cetta_oslf_transform_planning_limit(how.budget));
        if (i == 3) CHECK(plan.report.charges.planning && !plan.report.work &&
                          !plan.report.charges.discarded && !plan.report.outcomes);
        if (i == 5) CHECK(plan.report.work == how.budget && plan.report.charges.discarded == how.budget &&
                          plan.report.charges.prefix == how.budget && !plan.report.outcomes);
        if (i == 7) CHECK(plan.report.work == how.budget && !plan.report.charges.discarded);
        if (i >= 6) CHECK(plan.report.finished && plan.report.terms != terms &&
                           plan.report.outcomes == 1 && plan.report.atom_count[0] == 2);
        planner->release(&plan);
        size_t after;
        CHECK(reads == 1 && tc_program_atoms(p, &after) == seed && after == count);
        CHECK(tc_terms_size(terms) == borrowed_size && tc_terms_extent(terms) == extent);
    }
    free(declarations.region);
    tc_judgments_free(declarations.judgments);
    tc_program_free(p);
    tc_terms_free(terms);
}

int main(void) {
    CHECK(cetta_oslf_transform_planning_limit(0) == 0);
    uint64_t factor = cetta_oslf_transform_planning_limit(1);
    CHECK(factor == 96);
    uint64_t edge = UINT64_MAX / factor;
    CHECK(cetta_oslf_transform_planning_limit(edge) == edge * factor);
    CHECK(cetta_oslf_transform_planning_limit(edge + 1) == UINT64_MAX);
    CHECK(cetta_oslf_transform_planning_limit(UINT64_MAX) == UINT64_MAX);
    FILE *err = tmpfile();
    CHECK(err);
    CHECK(cetta_oslf_transform_auto(jobs, strlen(jobs), NULL, 0, stdout, err) == 2);
    boundaries(err);
    typed(err);
    CHECK(!fclose(err));
    puts("Single elaboration, typed scheduling, unchanged inputs and ordinary fallback passed.");
    return 0;
}
