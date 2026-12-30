/* Refuse each allocation belonging to order analysis and replay in turn.
 * Keep the reader, explorer and output sinks independent of that fault.
 * Both complete and truncated certificates exercise the cleanup paths. */
#define _POSIX_C_SOURCE 200809L
#include <stdbool.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "tcalc_core.h"

#define CHECK(test) do { if (!(test)) { fprintf(stderr, "check failed at %d: %s\n", __LINE__, #test); exit(1); } } while (0)

static atomic_size_t attempts;
static size_t fail_at;
static bool refuse(void) { return atomic_fetch_add(&attempts,1) + 1 == fail_at; }
static void *trial_calloc(size_t count, size_t width) { return refuse() ? NULL : calloc(count, width); }
static void *trial_malloc(size_t width) { return refuse() ? NULL : malloc(width); }
static void *trial_realloc(void *old, size_t size) { return refuse() ? NULL : realloc(old, size); }
static FILE *trial_stream(char **text, size_t *bytes) { return refuse() ? NULL : open_memstream(text, bytes); }

/* Count real complete-program traversals independently of the planning
 * ledger. A negative result means the matcher visited every declaration.
 * The ordinary explorer is linked separately and is outside this count. */
static _Thread_local uint64_t scanned_rules;
static bool matching_scan(const TcProgram *program) {
    bool general = tc_program_needs_general_matching(program);
    if (!general) scanned_rules += tc_program_rules(program);
    return general;
}

#define tc_program_needs_general_matching matching_scan
#define calloc trial_calloc
#define malloc trial_malloc
#define realloc trial_realloc
#define open_memstream trial_stream
#include "../../native/oslf/evidence.c"
#undef calloc
#undef malloc
#undef realloc
#undef open_memstream
#undef tc_program_needs_general_matching

static char *run_trial(const char *text, const char *proof, size_t bytes, size_t fail,
                       uint32_t workers, bool automatic, FILE *err) {
    char *result = NULL;
    size_t length = 0;
    FILE *sink = open_memstream(&result, &length);
    CHECK(sink);
    attempts = 0;
    fail_at = fail;
    int status = automatic
        ? cetta_oslf_transform_auto(text, strlen(text), NULL, workers, sink, err)
        : cetta_oslf_transform_run_threads(text, strlen(text), proof, bytes, workers, sink, err);
    fail_at = 0;
    CHECK(!status && length && !fclose(sink));
    CHECK(attempts >= fail);
    return result;
}

/* A rejected attempt can increase the charge of a successful fallback.
 * The interpretation, states, labels, outcomes and flags must agree. */
static bool same_results(const char *trial, const char *reference) {
    const char *a = strstr(trial, "(work "), *b = strstr(reference, "(work ");
    uint64_t actual, expected;
    return a && b && a-trial == b-reference && !memcmp(trial,reference,(size_t)(a-trial)) &&
           sscanf(a, "(work %" SCNu64 ")", &actual) == 1 &&
           sscanf(b, "(work %" SCNu64 ")", &expected) == 1 && actual >= expected &&
           !strcmp(strchr(a, ')'), strchr(b, ')'));
}

static size_t one_at_a_time(const char *text, const char *proof, size_t bytes,
                            const char *ordinary, const char *serial, bool truncated, FILE *err) {
    uint32_t workers = serial ? 2 : 1;
    bool automatic = !proof;
    char *full = run_trial(text, proof, bytes, 0, workers, automatic, err);
    size_t allocations = attempts;
    if (truncated) CHECK(!strcmp(full, ordinary));
    for (size_t i = 1; i <= allocations; ++i) {
        char *trial = run_trial(text, proof, bytes, i, workers, automatic, err);
        if (truncated ? strcmp(trial, ordinary) != 0 :
            (!same_results(trial, ordinary) && !same_results(trial, full) &&
             (!serial || !same_results(trial, serial)))) {
            fprintf(stderr, "refusal %zu in a %u-worker run\n%s\n%s\n%s\n", i, workers, text, full, trial);
            exit(1);
        }
        free(trial);
    }
    free(full);
    return allocations;
}

static char *image_for(const char *text, size_t *size, FILE *err) {
    char *image = NULL;
    FILE *out = open_memstream(&image, size);
    CHECK(out && !cetta_oslf_transform_image(text, strlen(text), out, err));
    CHECK(*size > 2 && !fclose(out));
    CHECK(image[*size - 1] == '\n' && image[*size - 2] == '}');
    return image;
}

static size_t exercise(const char *text, FILE *err) {
    size_t bytes = 0;
    char *proof = image_for(text, &bytes, err);
    char *ordinary = run_trial(text, NULL, 0, 0, 1, false, err);
    char *serial = run_trial(text, proof, bytes, 0, 1, false, err);
    size_t checked = one_at_a_time(text, proof, bytes, ordinary, NULL, false, err);
    checked += one_at_a_time(text, proof, bytes - 2, ordinary, NULL, true, err);
    checked += one_at_a_time(text, proof, bytes, ordinary, serial, false, err);
    checked += one_at_a_time(text, proof, bytes - 2, ordinary, serial, true, err);
    checked += one_at_a_time(text, NULL, 0, ordinary, NULL, false, err);
    checked += one_at_a_time(text, NULL, 0, ordinary, serial, false, err);
    free(serial);
    free(proof);
    free(ordinary);
    return checked;
}

static void short_outputs(FILE *err) {
    CettaOslf *language = cetta_oslf_open("tests/oslf/Registers.module", err);
    const size_t rounds = 2;
    CHECK(language);
    const char *input = "(step one)(transform tick (take (queued $x)) (make (done $x))) (queued a)";
    size_t len = strlen(input), bytes = 0;
    char *proof = image_for(input, &bytes, err);
    for (int buffered = 0; buffered <= 1; ++buffered) for (int trial = 0; trial < 8; ++trial) {
        char storage[23];
        FILE *out = fmemopen(storage, sizeof(storage), "w");
        CHECK(out);
        if (!buffered) CHECK(!setvbuf(out, NULL, _IONBF, 0));
        int status;
        switch (trial) {
        case 0: status = cetta_oslf_transform_image(input, len, out, err); break;
        case 1: status = cetta_oslf_transform_run(input, len, NULL, 0, out, err); break;
        case 2: status = cetta_oslf_transform_run(input, len, proof, bytes, out, err); break;
        case 3: status = cetta_oslf_transform_run(input, len, proof, bytes - 2, out, err); break;
        case 4: status = !cetta_oslf_image(language, out); break;
        case 5: status = !cetta_oslf_predicates(language, out); break;
        case 6: status = !cetta_oslf_query(language, "(law Duties owners 1)", "",
                                            &rounds, 1, 100000, NULL, out, err); break;
        default: status = cetta_oslf_transform_auto(input, len, NULL, 1, out, err); break;
        }
        CHECK(status == 1 && ferror(out));
        fclose(out);
    }
    free(proof);
    cetta_oslf_close(language);
}

/* The compiler passes choices in memory. A changed rank, changed key
 * column or the whole racing key must fail even without the JSON reader. */
static int mutate(void *unused, const TcProgram *program, const TcTerms *terms,
                  const TcInterpretation *how, bool all_steps, bool query) {
    (void)unused;
    System s = inspect(program, terms, how, all_steps, query);
    Partition p = {0};
    Order o = {0};
    Schedule plan = {0};
    CHECK(discover_keys(&s, &p) && p.groups == 4 && p.width);
    System selected = selected_system(&s, &p, NULL);
    CHECK(complete_order(&selected, &o) && s.view.rules == 1);
    CHECK(replay_keys(&s, &p, o.drivers, &plan));
    CHECK(plan.chosen_keys == 3 && plan.total_keys == 4);
    schedule_free(&plan);
    CHECK(!replay_drivers(&s, o.drivers, &plan));
    schedule_free(&plan);
    Driver forged[] = {{.take = SIZE_MAX, .level = 1}, {.level = 2}, {.level = 1, .field = 1}};
    for (size_t i = 0; i < sizeof(forged)/sizeof(*forged); ++i) {
        CHECK(!replay_keys(&s, &p, forged + i, &plan));
        schedule_free(&plan);
    }
    for (size_t i = 0; i < p.groups; ++i) p.chosen[i] = !p.chosen[i];
    CHECK(!replay_keys(&s, &p, o.drivers, &plan));
    schedule_free(&plan);
    for (size_t i = 0; i < p.groups; ++i) p.chosen[i] = !p.chosen[i];
    p.columns[0].field = UINT32_MAX;
    CHECK(!replay_keys(&s, &p, o.drivers, &plan));
    schedule_free(&plan);
    order_free(&o);
    partition_free(&p);
    return 0;
}

static bool includes_rule(RuleIds rows, uint32_t rule) {
    bool found = false;
    for (size_t j = 0; j < rows.count; ++j) {
        CHECK(!j || rule_id(rows, j-1) < rule_id(rows, j));
        if (rule_id(rows, j) == rule) found = true;
    }
    return found;
}

/* Interrupt every inspection boundary, including the second pass over
 * the same choices. An incomplete index must never turn a failed check
 * into a certificate. No worker or explorer is needed for this test. */
static int planning_cuts(void *total, const TcProgram *program, const TcTerms *terms,
                         const TcInterpretation *how, bool all_steps, bool query) {
    System s = inspect(program, terms, how, all_steps, query);
    uint64_t paid = 0;
    /* A large automatic allowance exercises the same discovery strategy
     * as the bounded attempts, including early competition refusals. */
    Planning baseline = {.spent=&paid, .limit=UINT64_MAX};
    s.planning = &baseline;
    Schedule plan = {0};
    bool admitted = automatic_order(&s, &plan);
    uint64_t cost = paid;
    CHECK(cost && !baseline.stopped);
    schedule_free(&plan);
    for (uint64_t cap = 1; cap <= cost; ++cap) {
        paid = 0;
        Planning meter = {.spent=&paid, .limit=cap};
        s.planning = &meter;
        bool ok = automatic_order(&s, &plan);
        if (ok != (cap == cost && admitted))
            fprintf(stderr, "rules=%zu seeds=%zu limit=%" PRIu64 " spent=%" PRIu64
                            " required=%" PRIu64 " admitted=%d stopped=%d\n",
                    s.view.rules, s.count, cap, paid, cost, admitted, meter.stopped);
        CHECK(ok == (cap == cost && admitted));
        CHECK(meter.stopped == (cap < cost) && paid && paid <= cap);
        if (meter.stopped) {
            CHECK(!plan.prefix && !plan.slots && !plan.columns && !plan.initial && !plan.active);
            uint64_t before = paid;
            CHECK(!inspection(&s) && paid == before);
        }
        schedule_free(&plan);
    }
    *(uint64_t *)total += cost;
    return 0;
}

/* Compare every obligation with the original full pass. Include
 * equivalent declarations, mixed literal and variable fields, scoped
 * products, shared reads and tests with a supplied head. */
static int inspect_index(void *unused, const TcProgram *program, const TcTerms *terms,
                         const TcInterpretation *how, bool all_steps, bool query) {
    (void)unused;
    System s = inspect(program, terms, how, all_steps, query);
    Order o = {0};
    CHECK(!order_prepare(&s, &o) && o.dependencies && o.nactive == s.view.rules);
    RuleIds all = active_rules(&o);
    bool narrowed = false;
    for (uint32_t i = 0; i < s.view.rules; ++i) {
        const TcStoredRule *writer = s.view.rule + i;
        RuleIds readers = dep_readers(o.dependencies, all, &s, writer);
        narrowed |= readers.count < all.count;
        for (uint32_t j = 0; j < s.view.rules; ++j) {
            const TcStoredRule *reader = s.view.rule + j;
            if (changes(&s, writer, reader) || obstruction(&s, writer, reader))
                CHECK(includes_rule(readers, j));
        }
        RuleIds sources = dep_sources(o.dependencies, all, &s, writer);
        for (uint32_t j = 0; j < s.view.rules; ++j) {
            const TcStoredRule *other = s.view.rule + j;
            if (enables(&s, other, writer) || (how->store == TC_STORE_SET &&
                (enables(&s, writer, other) ||
                 overlaps(&s, makes(&s, writer), writer->makes, makes(&s, other), other->makes))))
                CHECK(includes_rule(sources, j));
        }
    }
    CHECK(narrowed);
    bool valid = discover_order(&o);
    bool single = o.unique_firing;
    Driver *indexed = o.drivers;
    o.drivers = calloc(s.view.rules, sizeof(*o.drivers));
    CHECK(o.drivers);
    dependencies_free(o.dependencies);
    o.dependencies = NULL;
    CHECK(discover_order(&o) == valid && o.unique_firing == single);
    for (size_t i = 0; i < s.view.rules; ++i) {
        Driver a = o.drivers[i], b = indexed[i];
        CHECK(a.take == b.take && a.level == b.level && a.field == b.field);
    }
    free(indexed);
    order_free(&o);
    return 0;
}

/* Deliberately skip the proposal checker and offer the store a column.
 * The actual state must still withdraw a false singleton assumption.
 * Compare the whole selected path, including every untouched occurrence. */
static void check_path(const char *source, uint32_t field, bool used, bool wake) {
    TcTerms *t = tc_terms_new();
    TcSyntaxError error;
    TcDeclarations declarations;
    TcProgram *p = tc_read_program(t, source, strlen(source), &declarations, &error);
    CHECK(p);
    TcInterpretation how = {.observe=TC_OBSERVE_RUN, .step=TC_STEP_ONE, .budget=10000,
                            .schedule=RUN_SCHEDULE_CANONICAL, .shortcuts=TC_SHORTCUTS_TAKEN};
    if (declarations.has_store) how.store = declarations.store;
    TcOutcomes *reference = tc_explore(p, &how);
    CHECK(finished(reference));
    Key key = {tc_symbol(t, "slot", 4), 3u, field};
    uint64_t execution = 0, states = 0;
    TcalcWork charges = {0};
    TcOutcomes *fast = checked_prefix(p, &how, NULL, &execution, &states, &key, 1, &charges, NULL);
    CHECK(finished(fast) && tc_outcomes_count(reference) == tc_outcomes_count(fast));
    CHECK(execution == tc_outcomes_work(fast) && states == tc_outcomes_states(fast));
    CHECK(!t->slot_keys && !t->slot_columns && !t->reconsider && (charges.indexed != 0) == used);
    if (wake) {
        CHECK(charges.skipped && states > 2);
        TcInterpretation changed = how;
        System s = inspect(p, t, &changed, false, false);
        CHECK(ground_effects(&s));
        changed.step = TC_STEP_UNIQUE;
        CHECK(!wake_after(&s));
        changed = how;
        changed.internal = TC_INTERNAL_EQUATIONAL;
        CHECK(!wake_after(&s));
        changed = how;
        changed.presentations = key.head;
        CHECK(!wake_after(&s));
        changed = how;
        s.all_steps = true;
        CHECK(!wake_after(&s));
        s.all_steps = false;
        s.view.equations = true;
        CHECK(!wake_after(&s));
        s.view.equations = false;
        s.view.declarations = 1u;
        CHECK(!wake_after(&s));
    }
    if (used || wake) {
        /* Withdraw even the direct directory hint under a new equality.
         * The selected policy below has no matching local presentation. */
        TcInterpretation changed = how;
        changed.internal = TC_INTERNAL_EQUATIONAL;
        TcalcWork paid = {0};
        uint64_t count = 0, visited = 0;
        TcOutcomes *again = checked_prefix(p, &changed, NULL, &count, &visited, &key, 1, &paid, NULL);
        CHECK(finished(again) && !paid.indexed && !paid.skipped);
        tc_outcomes_free(again);
    }
    for (size_t i = 0; i < tc_outcomes_count(fast); ++i) {
        size_t a, b;
        const TcTerm *x = tc_outcome_atoms(reference, i, &a), *y = tc_outcome_atoms(fast, i, &b);
        CHECK(a == b && (!a || !memcmp(x, y, a * sizeof(*x))));
    }
    tc_outcomes_free(fast);
    tc_outcomes_free(reference);
    free(declarations.region);
    tc_judgments_free(declarations.judgments);
    tc_program_free(p);
    tc_terms_free(t);
}

static void check_slots(const char *atoms, uint32_t field, bool used) {
    char source[2048];
    int n = snprintf(source, sizeof(source), "(step one)"
        "(transform fire (take (job $i) (slot $i $v)) (make (result $i $v))) %s", atoms);
    CHECK(n > 0 && (size_t)n < sizeof(source));
    check_path(source, field, used, false);
}

/* A stopped race makes the planner examine each complete key, but
 * exposes just one state to the reference explorer. Inactive declarations
 * have already been checked before any key projection is proposed. */
static void check_projection_scans(FILE *err) {
    enum { idle = 640, keys = 128 };
    size_t length;
    char *source = NULL;
    FILE *text = open_memstream(&source, &length);
    CHECK(text);
    fputs("(step one)(budget 750)(stop)"
          "(transform race (take (job $k $x) (slot $k)) (absent (stop)) (make (done $k $x)))", text);
    for (unsigned i = 0; i < keys; ++i)
        fprintf(text, "(job k%u a)(job k%u b)(slot k%u)", i, i, i);
    for (unsigned i = 0; i < idle; ++i)
        fprintf(text, "(transform skip%u (take (idle%u $x)) (make (reply%u $x)))", i, i, i);
    CHECK(!fclose(text) && length);
    char *reference = run_trial(source, NULL, 0, 0, 1, false, err);
    for (uint32_t workers = 1; workers <= 4; workers *= 2) {
        scanned_rules = 0;
        char *answer = run_trial(source, NULL, 0, 0, workers, true, err);
        CHECK(!strcmp(reference, answer));
        if (scanned_rules != idle+1)
            fprintf(stderr, "%u keys, %u idle rules, %" PRIu64 " full-program row visits\n",
                    keys, idle, scanned_rules);
        CHECK(scanned_rules == idle+1);
        free(answer);
    }
    free(reference);
    free(source);
}

static int check_projection_flags(void *unused, const TcProgram *program, const TcTerms *terms,
                                  const TcInterpretation *how, bool all_steps, bool query) {
    (void)unused;
    System s = inspect(program, terms, how, all_steps, query);
    CHECK(s.view.rules == 1 && s.view.rule[0].argument_sorts);
    const char *why = space_step_obstruction(&s);
    CHECK(why && !strcmp(why, "requires ordinary space matching"));
    s.projected = true;
    TcStoredRule row = s.view.rule[0];
    s.view.rule = &row;
    CHECK(!ground_effects(&s));
    row.argument_sorts = 0;
    CHECK(ground_effects(&s));
    row.selects = true;
    CHECK(!ground_effects(&s));
    row.selects = false;
    row.assembles = true;
    CHECK(!ground_effects(&s));
    return 0;
}

int main(void) {
    FILE *err = tmpfile();
    CHECK(err);
    check_projection_scans(err);
    const char ports[] = "(step one)(job)(transform consume (take (job)) (ports (0) (in) (out)))";
    CHECK(!tcalc_inspect_text(ports, strlen(ports), check_projection_flags, NULL, err));
    puts("A 128-key projection scanned 641 source rules once and retained all three local checks.");
    uint64_t cuts = 0, used = UINT64_MAX - 2;
    Planning edge = {.spent=&used, .limit=UINT64_MAX};
    CHECK(charge_planning(&edge, 2) && used == UINT64_MAX);
    CHECK(!charge_planning(&edge, 1) && edge.stopped && used == UINT64_MAX);
    edge = (Planning){.spent=&used};
    CHECK(charge_planning(&edge, UINT64_MAX) && used == UINT64_MAX);
    check_slots("(job a) (job b) (slot a x) (slot b y)", 1, true);
    check_slots("(job a) (slot a x) (slot a y)", 1, false);
    check_slots("(job a) (slot a x) (slot a x)", 1, false);
    check_slots("(job a) (slot a x) (slot a y)", 0, false);
    check_slots("(job a) (slot a x) (slot a y)", UINT32_MAX, false);
    check_slots("(job a) (slot a (z. (send z))) (slot b (v. (return v)))", 1, true);
    check_slots("(job a) (slot a x) (slot (z. z) y)", 1, false);
    check_slots("(job c) (slot a x) (slot b y)", 1, true);
    check_path("(step one)(job a)(slot a yes)"
               "(transform check (take (job $i)) (absent (slot $i no)) (make ok))", 1, true, false);
    check_path("(step one)(job a)(slot a yes)"
               "(transform check (take (job $i)) (absent (slot $i yes)) (make no))", 1, true, false);
    check_path("(step one)(job b)(slot a yes)"
               "(transform check (take (job $i)) (count 0 (slot $i yes)) (make ok))", 1, true, false);
    check_path("(step one)(job a)(slot a yes)"
               "(transform check (take (job $i)) (count 1 (v. (slot $i v))) (make ok))", 1, true, false);
    check_path("(step one)(job a)(slot a yes)"
               "(transform check (take (job $i)) (count 1 (v. (slot $i v))) (make ok))", 2, false, false);
    check_path("(step one)(job a)(slot a yes)(slot a no)"
               "(transform check (take (job $i)) (count 2 (v. (slot $i v))) (make ok))", 1, false, false);
    check_path("(step one)(job a)(slot a yes)(slot a yes)"
               "(transform check (take (job $i)) (count 2 (v. (slot $i v))) (make ok))", 1, false, false);
    check_slots("(job a) (job b) (slot a x) (slot b y)"
                "(transform rotate (take (slot b y)) (make (slot a z)))", 1, true);
    /* A negative read can become true on a deletion, and an exact
     * count can become true in either direction. A set's old no-op
     * becomes an enabled update when its product disappears. */
    check_path("(step one)(signal)(job)"
               "(transform release (take (signal)))"
               "(transform ok (take (job)) (absent (signal)) (make (ok)))"
               "(transform idle (take (idle)))", 0, false, true);
    check_path("(step one)(signal)(job)"
               "(transform emit (take (signal)) (make (flag)))"
               "(transform ok (take (job)) (count 1 (flag)) (make (ok)))"
               "(transform idle (take (idle)))", 0, false, true);
    check_path("(step one)(signal)(flag)(flag)(job)"
               "(transform release (take (signal) (flag)))"
               "(transform ok (take (job)) (count 1 (flag)) (make (ok)))"
               "(transform idle (take (idle)))", 0, false, true);
    check_path("(step one)(signal)(vote yes a)(vote yes b)(job yes)"
               "(transform release (take (signal) (vote yes a)))"
               "(transform ok (take (job $s)) (count 1 (v. (vote $s v))) (make (ok)))"
               "(transform idle (take (idle)))", 0, false, true);
    check_path("(step one)(signal)(job yes)"
               "(transform emit (take (signal)) (make (vote yes a)))"
               "(transform ok (take (job $s)) (count 1 (v. (vote $s v))) (make (ok)))"
               "(transform idle (take (idle)))", 0, false, true);
    check_path("(step one)(space set)(signal)(a)(x)"
               "(transform release (take (signal) (x)))"
               "(transform update (take (a)) (make (a) (x)))"
               "(transform idle (take (idle)))", 0, false, true);
    const char *samples[] = {
        "examples/oslf/channels.tcalc", "examples/oslf/counters.tcalc",
        "examples/oslf/dispatch.tcalc", "examples/oslf/parallel.tcalc"
    };
    CeArena arena = {0};
    CeError diagnostic = {0};
    size_t total = 0;
    const char chain[] =
        "(step one)(lane east 0)"
        "(transform r8 (take (lane $k 8)) (make (lane $k 9)))"
        "(transform r7 (take (lane $k 7)) (make (lane $k 8)))"
        "(transform r6 (take (lane $k 6)) (make (lane $k 7)))"
        "(transform r5 (take (lane $k 5)) (make (lane $k 6)))"
        "(transform r4 (take (lane $k 4)) (make (lane $k 5)))"
        "(transform r3 (take (lane $k 3)) (make (lane $k 4)))"
        "(transform r2 (take (lane $k 2)) (make (lane $k 3)))"
        "(transform r1 (take (lane $k 1)) (absent (stop $k)) (make (lane $k 2)))"
        "(transform r0 (take (lane $k 0)) (make (lane $k 1)))";
    CHECK(!tcalc_inspect_text(chain, strlen(chain), inspect_index, NULL, err));
    CHECK(!tcalc_inspect_text(chain, strlen(chain), planning_cuts, &cuts, err));
    total += exercise(chain, err);
    const char mixed[] =
        "(transform copy (take (lane $a 0)) (make (lane $a 1)))"
        "(transform issue (take (seed $f)) (make (lane west (@apply $f 2))))"
        "(transform inspect (take (scan $h)) (count 1 (v. ($h v))) (make checked))"
        "(transform guard (take (job $a)) (read (lane $a 1)) (make (stop $a)))"
        "(transform broadcast (take (ticket $i)) (make (lane east $i)))"
        "(seed (p. p)) (scan row) (job east) (ticket 2)";
    for (int set = 0; set <= 1; ++set) {
        char input[2048];
        int n = snprintf(input, sizeof(input), "%s%s%s", set ? "(space set)" : "", chain, mixed);
        CHECK(n > 0 && (size_t)n < sizeof(input));
        CHECK(!tcalc_inspect_text(input, (size_t)n, inspect_index, NULL, err));
        CHECK(!tcalc_inspect_text(input, (size_t)n, planning_cuts, &cuts, err));
    }
    for (size_t i = 0; i < sizeof(samples)/sizeof(*samples); ++i) {
        CeText input;
        CHECK(ce_read_file(&arena, samples[i], &input, &diagnostic));
        CHECK(!tcalc_inspect_text((const char *)input.data, input.len, planning_cuts, &cuts, err));
        if (!i) CHECK(!tcalc_inspect_text((const char *)input.data, strlen((const char *)input.data),
                                         mutate, NULL, err));
        total += exercise((const char *)input.data, err);
    }
    total += exercise("(step one)(space set)(transform run (take (job $id $k)) (make (reply (@apply $k unit))))"
                      "(job a (ignored. (guestA. (pack guestA))))(job b (ignored. (guestB. (pack guestB))))", err);
    total += exercise("(step one)(transform idle (take (lock)) (make (permit)))"
                      "(transform go (take (item $x)) (make (done $x)))"
                      "(transform hidden (take (item $x)) (read (permit)) (make (lost $x))) (item a)(item b)", err);
    total += exercise("(step one)(transform unused (take (stale $i)) (make (cell $i idle)))"
                      "(transform serve (take (job $i $v) (cell $i $k)) (make (reply $i (@apply $k $v))))"
                      "(job east alpha)(job west beta)(job north gamma)(cell north (n. (reply n)))"
                      "(cell east (x. (inner. (pair x inner)))) (cell west (v. (box v))) (cell west (w. (other w)))", err);
    ce_arena_free(&arena);
    printf("No partial plan survived %" PRIu64 " discovery and replay budget checks.\n", cuts);
    short_outputs(err);
    CHECK(!fclose(err));
    printf("Order discovery and replay preserved outcomes at %zu allocation refusals. "
           "All 16 short output streams were detected.\n", total);
    return 0;
}
