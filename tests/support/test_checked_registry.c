/* The checked-execution switch (src/checked.h): the registry's entries as the runtime reads them,
 * the settings it accepts and refuses, sampling, verdict counts and the report.
 *
 *   test_checked_registry                 the switch, from a start with every entry as built
 *   test_checked_registry started-checked the start applied CETTA_CHECK=checked
 *   test_checked_registry report FILE     counts, written to FILE by CETTA_CHECK_REPORT
 *
 * Built with CETTA_CHECKED_EXECUTION_OFF, the first form checks the switch compiled out: the
 * entries and refusals as above, every entry as built, and a setting that would make one active
 * refused. */
#define _POSIX_C_SOURCE 200809L
#include "checked.h"

#include <stdlib.h>
#include <string.h>

static int failures;

#define CHECK(cond, what)                                                          \
    do {                                                                           \
        if (!(cond)) {                                                             \
            fprintf(stderr, "FAIL: %s (%s:%d)\n", what, __FILE__, __LINE__);       \
            failures++;                                                            \
        }                                                                          \
    } while (0)

static const char *const as_built =
    "transform.tcalc=fast,tcalc.shortcuts=fast,kernel.mm0=reference,kernel.hol=reference,kernel.mg=reference,kernel.lean=fast";

/* Applies SPEC with its refusal captured; the refusal text is returned in `why`. */
static bool apply(const char *spec, char *why, size_t why_size) {
    FILE *err = tmpfile();
    if (!err) return false;
    bool ok = cetta_check_configure(spec, "--check", err);
    rewind(err);
    size_t n = fread(why, 1, why_size - 1u, err);
    why[n] = '\0';
    fclose(err);
    return ok;
}

static bool all_as_built(void) {
    for (unsigned r = 0u; r < CETTA_CHECK_ROUTE_COUNT; r++)
        if (cetta_check_state[r] != 0u || CETTA_CHECK_ACTIVE((CettaCheckRoute)r)) return false;
    return true;
}

#ifndef CETTA_CHECKED_EXECUTION_OFF
static void reset(void) {
    char why[512];
    CHECK(apply(as_built, why, sizeof why) && all_as_built(), "every entry set to its default runs as built");
}
#endif

static void test_rows(void) {
    static const char *const spellings[CETTA_CHECK_ROUTE_COUNT] = {
        [CETTA_CHECK_TRANSFORM_TCALC] = "transform.tcalc", [CETTA_CHECK_TCALC_SHORTCUTS] = "tcalc.shortcuts",
        [CETTA_CHECK_KERNEL_MM0] = "kernel.mm0", [CETTA_CHECK_KERNEL_HOL] = "kernel.hol",
        [CETTA_CHECK_KERNEL_MG] = "kernel.mg", [CETTA_CHECK_KERNEL_LEAN] = "kernel.lean"};
    for (unsigned r = 0u; r < CETTA_CHECK_ROUTE_COUNT; r++) {
        const char *s = cetta_check_route_spelling((CettaCheckRoute)r);
        CHECK(s && strcmp(s, spellings[r]) == 0, "each entry has its spelling at its id");
    }
    CHECK(cetta_check_route_spelling(CETTA_CHECK_ROUTE_COUNT) == NULL, "no entry past the count");
    CHECK(all_as_built(), "unset, every entry runs as built");
    CHECK(cetta_check_mode(CETTA_CHECK_TRANSFORM_TCALC) == CETTA_CHECK_MODE_FAST, "transform.tcalc: fast by default");
    CHECK(cetta_check_mode(CETTA_CHECK_TCALC_SHORTCUTS) == CETTA_CHECK_MODE_FAST, "tcalc.shortcuts: fast by default");
    CHECK(cetta_check_mode(CETTA_CHECK_KERNEL_MM0) == CETTA_CHECK_MODE_REFERENCE, "kernel.mm0: reference by default");
    CHECK(cetta_check_mode(CETTA_CHECK_KERNEL_HOL) == CETTA_CHECK_MODE_REFERENCE, "kernel.hol: reference by default");
    CHECK(cetta_check_mode(CETTA_CHECK_KERNEL_MG) == CETTA_CHECK_MODE_REFERENCE, "kernel.mg: reference by default");
    for (unsigned r = 0u; r < CETTA_CHECK_ROUTE_COUNT; r++)
        CHECK(cetta_check_period((CettaCheckRoute)r) == 0u && !cetta_check_sample((CettaCheckRoute)r),
              "as built, nothing is compared");
}

#ifndef CETTA_CHECKED_EXECUTION_OFF
static void test_settings(void) {
    char why[512];
    CettaProofEngine engine;
    for (unsigned i = 0; i < CETTA_ENGINE_COUNT; ++i)
        CHECK(cetta_proof_engine_parse(cetta_proof_engine_name((CettaProofEngine)i), &engine) &&
              (unsigned)engine == i, "each engine has one name");
    CHECK(!cetta_proof_engine_parse("rulec", &engine), "only registered engines");
    CettaProofEngines pair;
    CHECK(!cetta_check_requested(CETTA_CHECK_KERNEL_LEAN), "no initial selection");
    CHECK(!apply("kernel.lean=fast,nosuch=checked", why, sizeof why)
          && !cetta_check_requested(CETTA_CHECK_KERNEL_LEAN), "a failed edit leaves no selection");
    CHECK(apply("kernel.lean=fast,kernel.hol=reference", why, sizeof why)
          && cetta_check_requested(CETTA_CHECK_KERNEL_LEAN) && cetta_check_requested(CETTA_CHECK_KERNEL_HOL)
          && !CETTA_CHECK_ACTIVE(CETTA_CHECK_KERNEL_LEAN) && !CETTA_CHECK_ACTIVE(CETTA_CHECK_KERNEL_HOL),
          "explicit defaults remain observable without charging for checks");
    CHECK(!cetta_proof_select(CETTA_CHECK_KERNEL_LEAN, CETTA_ENGINE_METTA, &pair, NULL) &&
          !cetta_proof_select(CETTA_CHECK_KERNEL_HOL, CETTA_ENGINE_DERIVED, &pair, NULL),
          "an explicit mode cannot override a named engine");
    CHECK(apply("kernel.lean=reference", why, sizeof why) &&
          !cetta_proof_select(CETTA_CHECK_KERNEL_LEAN, CETTA_ENGINE_NATIVE, &pair, NULL) &&
          cetta_proof_select(CETTA_CHECK_KERNEL_LEAN, CETTA_ENGINE_AUTO, &pair, NULL) &&
          pair.primary == CETTA_ENGINE_METTA && !pair.compare, "Lean's reference is authored in MeTTa");
    CHECK(apply("kernel.lean=checked:metta+native,kernel.hol=checked:native+derived", why, sizeof why),
          "two independent comparisons");
    CHECK(cetta_proof_select(CETTA_CHECK_KERNEL_LEAN, CETTA_ENGINE_AUTO, &pair, NULL) &&
          pair.primary == CETTA_ENGINE_METTA && pair.compare == CETTA_ENGINE_NATIVE, "answer order");
    CHECK(!cetta_proof_select(CETTA_CHECK_KERNEL_LEAN, CETTA_ENGINE_NATIVE, &pair, NULL),
          "explicit engine cannot contradict the pair");
    CHECK(!apply("kernel.hol=reference,kernel.lean=checked:metta+", why, sizeof why) &&
          cetta_check_engines(CETTA_CHECK_KERNEL_HOL).compare == CETTA_ENGINE_DERIVED, "atomic comparison edits");
    CHECK(apply("checked", why, sizeof why) && !cetta_check_engines(CETTA_CHECK_KERNEL_HOL).compare,
          "later settings also override named comparisons");
    reset();
    /* A bare mode sets every entry that admits it. */
    CHECK(apply("checked", why, sizeof why), "checked is accepted");
    for (unsigned r = 0u; r < CETTA_CHECK_ROUTE_COUNT; r++) {
        CHECK(cetta_check_mode((CettaCheckRoute)r) == CETTA_CHECK_MODE_CHECKED, "checked sets every entry");
        CHECK(CETTA_CHECK_ACTIVE((CettaCheckRoute)r), "a checked entry is active");
        CHECK(cetta_check_period((CettaCheckRoute)r) == 1u && cetta_check_sample((CettaCheckRoute)r),
              "checked compares every observation");
    }
    reset();
    /* reference: the entries that admit it, and no other. */
    CHECK(apply("reference", why, sizeof why), "reference is accepted");
    CHECK(cetta_check_mode(CETTA_CHECK_TRANSFORM_TCALC) == CETTA_CHECK_MODE_FAST &&
              !CETTA_CHECK_ACTIVE(CETTA_CHECK_TRANSFORM_TCALC),
          "transform.tcalc, which does not admit reference, is left as built");
    CHECK(cetta_check_mode(CETTA_CHECK_TCALC_SHORTCUTS) == CETTA_CHECK_MODE_REFERENCE &&
              CETTA_CHECK_ACTIVE(CETTA_CHECK_TCALC_SHORTCUTS),
          "tcalc.shortcuts runs its reference");
    CHECK(cetta_check_mode(CETTA_CHECK_KERNEL_MM0) == CETTA_CHECK_MODE_REFERENCE &&
              !CETTA_CHECK_ACTIVE(CETTA_CHECK_KERNEL_MM0),
          "a kernel's reference is its default: as built, not active");
    reset();
    /* A single entry. */
    CHECK(apply("kernel.hol=fast", why, sizeof why), "kernel.hol=fast is accepted");
    CHECK(cetta_check_mode(CETTA_CHECK_KERNEL_HOL) == CETTA_CHECK_MODE_FAST &&
              CETTA_CHECK_ACTIVE(CETTA_CHECK_KERNEL_HOL),
          "kernel.hol runs fast");
    CHECK(!CETTA_CHECK_ACTIVE(CETTA_CHECK_KERNEL_MM0) && !CETTA_CHECK_ACTIVE(CETTA_CHECK_KERNEL_MG) &&
              !CETTA_CHECK_ACTIVE(CETTA_CHECK_TRANSFORM_TCALC) && !CETTA_CHECK_ACTIVE(CETTA_CHECK_TCALC_SHORTCUTS),
          "the other entries stay as built");
    reset();
    /* Left to right: a later setting overrides an earlier one. */
    CHECK(apply("checked,kernel.mm0=fast,transform.tcalc=fast", why, sizeof why), "an override is accepted");
    CHECK(cetta_check_mode(CETTA_CHECK_KERNEL_MM0) == CETTA_CHECK_MODE_FAST, "kernel.mm0 is overridden to fast");
    CHECK(cetta_check_mode(CETTA_CHECK_TRANSFORM_TCALC) == CETTA_CHECK_MODE_FAST &&
              !CETTA_CHECK_ACTIVE(CETTA_CHECK_TRANSFORM_TCALC),
          "transform.tcalc is back to its default");
    CHECK(cetta_check_mode(CETTA_CHECK_KERNEL_HOL) == CETTA_CHECK_MODE_CHECKED, "kernel.hol stays checked");
    CHECK(apply("kernel.mm0=checked", why, sizeof why) &&
              cetta_check_mode(CETTA_CHECK_KERNEL_MM0) == CETTA_CHECK_MODE_CHECKED &&
              cetta_check_mode(CETTA_CHECK_KERNEL_HOL) == CETTA_CHECK_MODE_CHECKED,
          "a second application builds on the first");
    reset();
    CHECK(apply("", why, sizeof why) && all_as_built(), "an empty specification changes nothing");
}

static void test_sampling(void) {
    char why[512];
    CHECK(apply("checked,tcalc.shortcuts=sampled:3", why, sizeof why), "sampled:3 is accepted");
    CHECK(cetta_check_mode(CETTA_CHECK_TCALC_SHORTCUTS) == CETTA_CHECK_MODE_SAMPLED &&
              cetta_check_period(CETTA_CHECK_TCALC_SHORTCUTS) == 3u,
          "tcalc.shortcuts samples one in 3");
    unsigned compared = 0u, first = 0u;
    for (unsigned i = 0u; i < 10u; i++)
        if (cetta_check_sample(CETTA_CHECK_TCALC_SHORTCUTS)) {
            compared++;
            if (i == 0u) first = 1u;
        }
    CHECK(compared == 4u && first == 1u, "sampled:3 compares observations 0, 3, 6 and 9 of ten");
    CHECK(apply("sampled:1", why, sizeof why) && cetta_check_period(CETTA_CHECK_TCALC_SHORTCUTS) == 1u,
          "sampled:1 is accepted");
    CHECK(CETTA_CHECK_ACTIVE(CETTA_CHECK_TCALC_SHORTCUTS), "sampled:1 is active");
    unsigned every = 0u;
    for (unsigned i = 0u; i < 5u; i++) every += cetta_check_sample(CETTA_CHECK_TCALC_SHORTCUTS);
    CHECK(every == 5u, "sampled:1 compares every observation");
    CHECK(cetta_check_mode(CETTA_CHECK_KERNEL_HOL) == CETTA_CHECK_MODE_CHECKED,
          "a bare sampled leaves the entries that do not admit it");
    CHECK(apply("tcalc.shortcuts=sampled:4294967295", why, sizeof why) &&
              cetta_check_period(CETTA_CHECK_TCALC_SHORTCUTS) == 4294967295u,
          "the largest count is accepted");
    reset();
}
#endif

static void refused(const char *spec, const char *reason, const char *what) {
    char why[512];
    uint8_t before[CETTA_CHECK_ROUTE_COUNT];
    memcpy(before, cetta_check_state, sizeof before);
    CHECK(!apply(spec, why, sizeof why), what);
    CHECK(strstr(why, reason) != NULL, what);
    CHECK(memcmp(before, cetta_check_state, sizeof before) == 0, "a refused specification changes nothing");
    if (!strstr(why, reason)) fprintf(stderr, "  refusal of '%s' was: %s", spec, why);
}

static void test_refusals(void) {
    refused("kernel.unknown=checked",
            "--check: unknown entry 'kernel.unknown' (entries: transform.tcalc, tcalc.shortcuts, kernel.mm0, "
            "kernel.hol, kernel.mg, kernel.lean)",
            "an unknown entry is refused with the entries there are");
    refused("diff", "--check: unknown mode 'diff' (modes: fast, reference, checked, sampled:N)",
            "an unknown mode is refused with the modes there are");
    refused("kernel.hol=native-oracle", "unknown mode 'native-oracle'", "a retired spelling is an unknown mode");
    refused("transform.tcalc=reference",
            "--check: entry transform.tcalc does not admit mode reference (it admits fast, checked)",
            "a mode the entry does not admit is refused with the modes it admits");
    refused("kernel.mm0=sampled:8", "entry kernel.mm0 does not admit mode sampled", "sampling a kernel is refused");
    refused("sampled", "sampled takes a count", "sampled without a count is refused");
    refused("tcalc.shortcuts=sampled:0", "sampled takes a count", "sampled:0 is refused");
    refused("tcalc.shortcuts=sampled:x1", "sampled takes a count", "a count that is not a number is refused");
    refused("tcalc.shortcuts=sampled:4294967296", "sampled takes a count", "a count past 32 bits is refused");
    refused("checked:2", "mode checked takes no count", "a count after another mode is refused");
    refused("kernel.lean=checked:native+native", "distinct engines", "a route cannot check itself");
    refused("kernel.mg=checked:auto+metta", "distinct engines", "auto cannot witness a comparison");
    refused("kernel.mm0=checked:metta+derived+", "distinct engines", "exactly two engines");
    refused("kernel.hol=checked:native+missing", "distinct engines", "unknown engine");
    refused("transform.tcalc=checked:metta+native", "takes no count", "only proof kernels have engines");
    refused("checked,,fast", "empty setting", "an empty setting is refused");
    refused("checked,", "empty setting", "a trailing comma is refused");
    refused("checked,kernel.mm0=nonsense", "unknown mode 'nonsense'", "a refused setting refuses the whole");
    refused("=checked", "unknown entry ''", "an empty entry is refused");
}

#ifdef CETTA_CHECKED_EXECUTION_OFF
/* Compiled out, every entry runs as built: a setting that would make an entry active is refused,
 * and one that leaves every entry as built is accepted. */
static void test_off(void) {
    char why[512];
    refused("checked",
            "--check: checked execution is compiled out of this build (CETTA_CHECKED_EXECUTION_OFF): "
            "transform.tcalc runs as built",
            "compiled out, checked is refused, naming the first entry it would set");
    refused("kernel.hol=fast", "kernel.hol runs as built", "compiled out, a kernel's fast route is refused");
    refused("tcalc.shortcuts=sampled:4", "tcalc.shortcuts runs as built", "compiled out, sampling is refused");
    CHECK(apply(as_built, why, sizeof why) && all_as_built(), "compiled out, every entry set to its default is accepted");
    CHECK(apply("reference,transform.tcalc=fast,tcalc.shortcuts=fast", why, sizeof why) && all_as_built(),
          "compiled out, settings that end as built are accepted");
}
#else
static void test_counts(const char *path) {
    char why[512];
    CHECK(setenv("CETTA_CHECK_REPORT", path, 1) == 0, "CETTA_CHECK_REPORT is set");
    CHECK(apply("kernel.hol=checked,tcalc.shortcuts=sampled:64", why, sizeof why), "two entries are active");
    cetta_check_agree(CETTA_CHECK_KERNEL_HOL, CETTA_CHECK_POINT_KERNEL_HOL_OPERATION);
    cetta_check_agree(CETTA_CHECK_KERNEL_HOL, CETTA_CHECK_POINT_KERNEL_HOL_OPERATION);
    cetta_check_uncovered(CETTA_CHECK_KERNEL_HOL, CETTA_CHECK_POINT_KERNEL_HOL_OPERATION, CETTA_CHECK_CAUSE_RESOURCE);
    cetta_check_count(CETTA_CHECK_TCALC_SHORTCUTS, CETTA_CHECK_POINT_TCALC_SHORTCUTS_SUCCESSOR,
                      CETTA_CHECK_VERDICT_AGREE, CETTA_CHECK_CAUSE_COUNT, 40u);
    cetta_check_count(CETTA_CHECK_TCALC_SHORTCUTS, CETTA_CHECK_POINT_TCALC_SHORTCUTS_SUCCESSOR,
                      CETTA_CHECK_VERDICT_DISAGREE, CETTA_CHECK_CAUSE_COUNT, 2u);
    /* Inactive entries keep no counts. */
    cetta_check_agree(CETTA_CHECK_KERNEL_MM0, CETTA_CHECK_POINT_KERNEL_MM0_LOAD);
    cetta_check_report();
    cetta_check_report(); /* once per process */
    FILE *in = fopen(path, "r");
    CHECK(in != NULL, "the report is written");
    if (!in) return;
    char text[4096];
    size_t n = fread(text, 1, sizeof text - 1u, in);
    text[n] = '\0';
    fclose(in);
    static const char expected[] =
        "(check-run (tcalc.shortcuts sampled:64) (kernel.hol checked))\n"
        "(check tcalc.shortcuts successor agree 40)\n"
        "(check tcalc.shortcuts successor disagree 2)\n"
        "(check tcalc.shortcuts successor not-covered resource 0)\n"
        "(check tcalc.shortcuts state agree 0)\n"
        "(check tcalc.shortcuts state disagree 0)\n"
        "(check tcalc.shortcuts state not-covered resource 0)\n"
        "(check tcalc.shortcuts delta-step agree 0)\n"
        "(check tcalc.shortcuts delta-step disagree 0)\n"
        "(check tcalc.shortcuts delta-step not-covered resource 0)\n"
        "(check kernel.hol operation agree 2)\n"
        "(check kernel.hol operation disagree 0)\n"
        "(check kernel.hol operation not-covered resource 1)\n"
        "(check kernel.hol operation not-covered fault-injection 0)\n"
        "(check kernel.hol environment agree 0)\n"
        "(check kernel.hol environment disagree 0)\n"
        "(check kernel.hol environment not-covered resource 0)\n"
        "(check kernel.hol environment not-covered fault-injection 0)\n";
    CHECK(strcmp(text, expected) == 0, "the report holds the counts of the active entries, once");
    if (strcmp(text, expected) != 0) fprintf(stderr, "  report was:\n%s", text);
}
#endif

int main(int argc, char **argv) {
#ifdef CETTA_CHECKED_EXECUTION_OFF
    (void)argv;
    if (argc != 1) {
        fprintf(stderr, "FAIL: compiled out, the switch is tested from a start with every entry as built\n");
        return 2;
    }
    test_rows();
    test_refusals();
    test_off();
    CHECK(all_as_built(), "the tests leave every entry as built");
#else
    if (argc == 2 && strcmp(argv[1], "started-checked") == 0) {
        for (unsigned r = 0u; r < CETTA_CHECK_ROUTE_COUNT; r++)
            CHECK(cetta_check_mode((CettaCheckRoute)r) == CETTA_CHECK_MODE_CHECKED,
                  "CETTA_CHECK=checked set every entry before main");
    } else if (argc == 3 && strcmp(argv[1], "report") == 0) {
        test_counts(argv[2]);
    } else {
        test_rows();
        test_settings();
        test_sampling();
        test_refusals();
        CHECK(all_as_built(), "the tests leave every entry as built");
    }
#endif
    if (failures) return 1;
#ifdef CETTA_CHECKED_EXECUTION_OFF
    printf("PASS: checked-execution registry compiled out\n");
#else
    printf("PASS: checked-execution registry%s%s\n", argc > 1 ? " " : "", argc > 1 ? argv[1] : "");
#endif
    return 0;
}
