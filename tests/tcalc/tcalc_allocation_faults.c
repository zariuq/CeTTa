#define _POSIX_C_SOURCE 200809L
#include "tcalc_core.h"
#include "tcalc_syntax.h"

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void *__real_malloc(size_t);
void *__real_calloc(size_t, size_t);
void *__real_realloc(void *, size_t);

static size_t allocation_calls;
static size_t fail_at;
static unsigned phase;
static unsigned failed_phase;
static bool failure_hit;

static bool refuse(size_t bytes) {
    if (!bytes) return false;
    allocation_calls++;
    if (allocation_calls != fail_at) return false;
    failure_hit = true;
    failed_phase = phase;
    return true;
}

void *__wrap_malloc(size_t bytes) {
    return refuse(bytes) ? NULL : __real_malloc(bytes);
}

void *__wrap_calloc(size_t count, size_t bytes) {
    return refuse(count && bytes ? 1 : 0) ? NULL : __real_calloc(count, bytes);
}

void *__wrap_realloc(void *old, size_t bytes) {
    return refuse(bytes) ? NULL : __real_realloc(old, bytes);
}

static uint64_t mix(uint64_t hash, uint64_t value) {
    return (hash ^ value) * UINT64_C(0x100000001b3);
}

static uint64_t outcome_digest(const TcOutcomes *outcomes) {
    uint64_t hash = UINT64_C(0xcbf29ce484222325);
    size_t count = tc_outcomes_count(outcomes);
    hash = mix(hash, count);
    for (size_t i = 0; i < count; ++i) {
        size_t atoms = 0;
        const TcTerm *atom = tc_outcome_atoms(outcomes, i, &atoms);
        hash = mix(hash, atoms);
        for (size_t j = 0; j < atoms; ++j) hash = mix(hash, atom[j]);
    }
    size_t ambiguous = tc_outcomes_ambiguous(outcomes);
    hash = mix(hash, ambiguous);
    for (size_t i = 0; i < ambiguous; ++i) {
        size_t atoms = 0, matches = 0;
        const TcTerm *atom = tc_ambiguous_atoms(outcomes, i, &atoms, &matches);
        hash = mix(mix(hash, atoms), matches);
        for (size_t j = 0; j < atoms; ++j) hash = mix(hash, atom[j]);
    }
    hash = mix(hash, tc_outcomes_finished(outcomes));
    hash = mix(hash, tc_outcomes_states(outcomes));
    hash = mix(hash, tc_outcomes_cyclic(outcomes));
    hash = mix(hash, tc_outcomes_decider_failed(outcomes));
    hash = mix(hash, tc_outcomes_shortcuts_disagreed(outcomes));
    return hash;
}

/* The outcomes a run lists, a line for each. The buffer is the C library's own
 * and takes no part in the count of requests. */
static char *listing(const TcTerms *terms, const TcOutcomes *outcomes) {
    char *text = NULL;
    size_t length = 0;
    FILE *out = open_memstream(&text, &length);
    assert(out);
    for (size_t i = 0; outcomes && i < tc_outcomes_count(outcomes); ++i) {
        size_t atoms = 0;
        const TcTerm *atom = tc_outcome_atoms(outcomes, i, &atoms);
        for (size_t j = 0; j < atoms; ++j) {
            fputc(' ', out);
            tc_print(terms, atom[j], out);
        }
        fputc('\n', out);
    }
    fclose(out);
    return text;
}

/* Whether each line of `some` is a line of `all`. */
static bool lines_within(const char *some, const char *all) {
    for (size_t length; *some; some += length) {
        length = strcspn(some, "\n") + 1;
        const char *line = all;
        while (*line && strncmp(line, some, length)) line += strcspn(line, "\n") + 1;
        if (!*line) return false;
    }
    return true;
}

static bool exercise(TcStep step, TcStore store, const char *program_text, size_t failure, size_t *calls,
                     uint64_t *digest, char **listed) {
    *listed = NULL;
    allocation_calls = 0;
    fail_at = failure;
    phase = failed_phase = 0;
    failure_hit = false;

    tc_terms_free(NULL);
    tc_program_free(NULL);
    tc_outcomes_free(NULL);

    phase = 1;
    TcTerms *terms = tc_terms_new();
    if (!terms) {
        assert(failure_hit && failed_phase == 1);
        *calls = allocation_calls;
        *digest = 0;
        return false;
    }

    phase = 2;
    TcDeclarations declarations = {0};
    TcSyntaxError error = {0};
    TcProgram *program = tc_read_program(terms, program_text,
        strlen(program_text), &declarations, &error);
    free(declarations.region);
    if (!program) {
        assert(failure == SIZE_MAX || failure_hit);
        tc_program_free(program);
        tc_terms_free(terms);
        *calls = allocation_calls;
        *digest = 0;
        return false;
    }
    phase = 3;
    TcInterpretation how = {
        .step = step,
        .ask = TC_ASK_AFTER_TELLS,
        .store = store,
        .matches = TC_MATCHES_SYMMETRIC,
        .budget = 1000,
        .backend = TC_BACKEND_C,
        .observe = TC_OBSERVE_OUTCOMES,
        .shortcuts = TC_SHORTCUTS_NONE,
    };
    TcOutcomes *outcomes = tc_explore(program, &how);
    bool complete = outcomes && tc_outcomes_complete_memory(outcomes);
    *digest = complete ? outcome_digest(outcomes) : 0;
    assert(complete || !outcomes || !tc_outcomes_finished(outcomes));
    *listed = listing(terms, outcomes);
    tc_outcomes_free(outcomes);
    tc_program_free(program);
    tc_terms_free(terms);
    *calls = allocation_calls;
    return complete;
}

/* The atoms p0, p1, ... are in no rule. They move the points at which the
 * table of terms grows through a run, also into the decision of a match. A
 * state that memory cut short is no outcome. */
static size_t check_failures(TcStep step, TcStore store, const char *rules) {
    size_t failures = 0;
    for (unsigned spare = 0; spare < 16; ++spare) {
        char text[1024];
        int length = snprintf(text, sizeof text, "%s", rules);
        for (unsigned i = 0; i < spare; ++i)
            length += snprintf(text + length, sizeof text - (size_t)length, " p%u", i);
        assert(length > 0 && (size_t)length < sizeof text);
        size_t baseline = 0;
        uint64_t expected = 0;
        char *all = NULL;
        assert(exercise(step, store, text, SIZE_MAX, &baseline, &expected, &all));
        assert(expected != 0 && baseline > 0);
        for (size_t failure = 1; failure <= baseline; ++failure) {
            size_t calls = 0;
            uint64_t observed = 0;
            char *listed = NULL;
            bool complete = exercise(step, store, text, failure, &calls, &observed, &listed);
            assert(failure_hit && calls >= failure);
            if (complete) assert(observed == expected);
            if (listed) assert(lines_within(listed, all));
            free(listed);
        }
        free(all);
        failures += baseline;
    }
    return failures;
}

int main(void) {
    size_t failures = check_failures(TC_STEP_ONE, TC_STORE_MULTISET,
        "(token 1) (token 2) "
        "(rule move-one (take (token 1)) (make (got 1))) "
        "(rule move-two (take (token 2)) (make (got 2)))");
    failures += check_failures(TC_STEP_ONE, TC_STORE_MULTISET,
        "$r (rule start (take (job $j)) (make (started $j)))");
    failures += check_failures(TC_STEP_ONE, TC_STORE_MULTISET,
        "(a) (rule go (take (a)) (make (b))) (rule back (take (b)) (make (a)))");
    failures += check_failures(TC_STEP_EVERY, TC_STORE_SET,
        "(at a) (edge a b) (edge b c) (edge c d) "
        "(rule walk (read (at $x)) (read (edge $x $y)) (make (at $y)))");
    failures += check_failures(TC_STEP_BAG, TC_STORE_MULTISET,
        "(x $u) (a) (b) "
        "(rule left (take (a)) (read (x $v)) (tell (= $v (pair a $y))) (make (did a))) "
        "(rule right (take (b)) (read (x $v)) (tell (= $v (pair $x b))) (make (did b)))");
    printf("PASS: %zu allocation failures preserve incomplete-memory reporting, real outcomes and nullable destruction\n",
           failures);
    return 0;
}
