#define _POSIX_C_SOURCE 200809L
#include "tcalc_core.h"
#include "tcalc_binder.h"
#include "tcalc_records.h"
#include "tcalc_memory.h"
#include "tcalc_syntax.h"
#include "tcalc_collection.h"
#include "tcalc_formation.h"
#include "refused_requests.h"

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

#define REQUESTS_OF_A_PAGE 1000u

static size_t allocation_calls;
static size_t fail_at;
static bool fails_from_then_on;
static unsigned phase;
static unsigned failed_phase;
static bool failure_hit;

static bool refuse(size_t bytes) {
    if (!bytes) return false;
    allocation_calls++;
    if (allocation_calls != fail_at && !(fails_from_then_on && failure_hit)) return false;
    failure_hit = true;
    failed_phase = phase;
    return true;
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

/* Whether each line of `some` is a line of `all`, or says that a listing is not complete. */
static bool lines_within(const char *some, const char *all) {
    for (size_t length; *some; some += length) {
        length = strcspn(some, "\n") + 1;
        const char *line = all, *unfinished = strstr(some, " incomplete (rank ");
        while (*line && strncmp(line, some, length)) line += strcspn(line, "\n") + 1;
        if (!*line && (strncmp(some, "(proofs ", 8) || !unfinished || unfinished > some + length)) return false;
    }
    return true;
}

static bool exercise(TcStep step, TcStore store, const char *program_text, size_t failure, size_t *calls,
                     uint64_t *digest, char **listed) {
    *listed = NULL;
    tc_memory_reserve(); /* one for all runs of a process: without this only the first run would ask for it */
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
        assert(!error.line); /* the text is right, so none of its places is to blame */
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
    /* The test owns its stream. Do not inject a failure into
     * its allocation while inspecting a run of the core. */
    size_t requests = allocation_calls;
    fail_at = SIZE_MAX;
    *listed = listing(terms, outcomes);
    allocation_calls = requests;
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

/* Answers to questions about terms, one after the other in one program. A refused request is
 * reported or changes no answer. A table that got no memory for a term makes no more terms.
 * Otherwise the refusal leaves nothing behind that could mislead: asked again, each question has
 * the answer, and takes no more work than where no request was refused. */
enum { QUESTIONS = 11 };
typedef struct { TcDecision status; uint64_t work; char *value; } Reply;

static void ask_all(TcTerms *terms, const TcProgram *program, Reply *reply) {
    size_t count;
    const TcTerm *question = tc_program_atoms(program, &count);
    ProgramView view = tc_program_view(program);
    for (size_t i = 0; i < QUESTIONS; ++i) {
        uint64_t remaining = 10000;
        TcTerm term = tc_item(terms, question[i], 1), value = 0;
        reply[i].status = tc_length(terms, question[i]) == 3 ?
            tc_formed_at(terms, &view, term, tc_item(terms, question[i], 2), &remaining) :
            tc_normalize_value(terms, term, false, &view, &value, &remaining);
        reply[i].work = 10000 - remaining;
        size_t length;
        /* Allocation injection targets the question. On libc builds
         * the observation stream can use the same allocator. */
        size_t target = fail_at, requests = allocation_calls;
        fail_at = SIZE_MAX;
        FILE *out = open_memstream(&reply[i].value, &length);
        assert(out);
        if (value) tc_print(terms, value, out);
        assert(!fclose(out));
        allocation_calls = requests;
        fail_at = target;
    }
}

static bool same_answer(Reply a, Reply b) { return a.status == b.status && !strcmp(a.value, b.value); }

static void free_replies(Reply *reply) {
    for (size_t i = 0; i < QUESTIONS; ++i) free(reply[i].value);
}

static size_t check_questions(void) {
    size_t failures = 0, recovered = 0;
    /* The atoms after the questions move the numbers of the terms that answering makes. */
    for (unsigned spare = 0; spare < 256; spare += 5) {
        char text[8192];
        int length = snprintf(text, sizeof text,
            "(native-binder lam)\n"
            "(collection \"Bag\" bag (rest (HashBag \"S\")) (sort \"S\") flatten (unit (\"Nil\")))\n"
            "(result-sort \"Bag\" \"S\") (congruence \"Bag\" each \"S\") (result-sort \"Nil\" \"S\")\n"
            "(result-sort \"A\" \"S\") (result-sort \"B\" \"S\") (result-sort \"T\" \"T\")\n"
            "(result-sort \"Up\" \"S\") (congruence \"Up\" 0 \"S\")\n"
            "(result-sort \"Lam\" \"S\") (congruence \"Lam\" 0 (Arrow \"S\" \"S\") (body \"S\"))\n"
            "(result-sort \"Pair\" \"S\") (congruence \"Pair\" each \"S\")\n"
            "(equation \"Cancel\" (\"Up\" (\"Up\" $x)) = $x) (object-signature (String \"S\"))\n"
            "(normal (\"Pair\" (\"Bag\" \"p\" \"q\") (\"Up\" \"r\")))\n"
            "(normal (\"Pair\" (\"Up\" \"r\") (\"Pair\" (\"Bag\" \"p\" \"q\") (\"Up\" \"r\"))))\n"
            "(normal (\"Pair\" (\"A\") (\"A\")))\n"
            "(normal (\"Up\" (\"Bag\" (\"B\") (\"Up\" (\"Bag\" (\"B\") (\"A\"))))))\n"
            "(normal (\"Up\" (\"Bag\" (\"Up\" (\"Bag\" (\"A\") (\"B\"))) (\"Bag\" (\"Nil\") (\"B\")))))\n"
            "(normal (\"Lam\" (x. (\"Up\" (\"Up\" (\"Bag\" x (\"Bag\" (\"B\") (\"A\"))))))))\n"
            "(sort (\"Up\" (\"Bag\" (\"B\") (\"Up\" (\"Bag\" (\"B\") (\"A\"))))) \"S\")\n"
            "(sort (\"Lam\" (x. (\"Up\" (\"Bag\" x (\"A\"))))) \"S\")\n"
            "(sort (\"Up\" (\"T\")) \"S\")\n"
            "(sort (@apply (x. (\"Up\" x)) (\"Bag\" (\"B\") (\"A\"))) \"S\")\n"
            "(sort (\"Up\" (\"Up\" (\"Bag\" (\"B\") (\"A\")))) \"S\")\n");
        for (unsigned i = 0; i < spare; ++i)
            length += snprintf(text + length, sizeof text - (size_t)length, " p%u", i);
        assert(length > 0 && (size_t)length < sizeof text);
        Reply expected[QUESTIONS];
        size_t baseline = 0;
        for (size_t failure = 0; failure <= baseline; ++failure) {
            TcTerms *terms = tc_terms_new();
            TcDeclarations declarations;
            TcSyntaxError error = {0};
            fail_at = SIZE_MAX;
            TcProgram *program = tc_read_program(terms, text, strlen(text), &declarations, &error);
            assert(program);
            free(declarations.region);
            Reply first[QUESTIONS], again[QUESTIONS];
            allocation_calls = 0;
            failure_hit = false;
            fail_at = failure ? failure : SIZE_MAX;
            ask_all(terms, program, first);
            fail_at = SIZE_MAX;
            if (!failure) {
                baseline = allocation_calls;
                memcpy(expected, first, sizeof first);
            } else assert(failure_hit);
            ask_all(terms, program, again);
            bool all = true;
            for (size_t i = 0; i < QUESTIONS; ++i) {
                assert(first[i].status == TC_DECIDED_NO_MEMORY || same_answer(first[i], expected[i]));
                if (again[i].status == TC_DECIDED_NO_MEMORY) all = false;
                else assert(same_answer(again[i], expected[i]) && again[i].work <= expected[i].work);
            }
            recovered += all;
            if (failure) free_replies(first);
            free_replies(again);
            tc_program_free(program);
            tc_terms_free(terms);
        }
        /* The fourth and the fifth are equal under the laws. All have the sort but the one with "T". */
        assert(!strcmp(expected[3].value, expected[4].value) && strcmp(expected[3].value, expected[5].value));
        for (size_t i = 0; i < QUESTIONS; ++i)
            assert(expected[i].status == (i == 8 ? TC_DECIDED_DECLINED : TC_DECIDED_ADMITTED));
        free_replies(expected);
        failures += baseline;
    }
    assert(2 * recovered > failures);
    return failures;
}

/* The answers to the questions of a page, with one request refused, and the exit status. */
static int answer(const char *page, size_t failure, FILE *out, FILE *err) {
    allocation_calls = 0;
    fail_at = failure;
    failure_hit = false;
    TcDeclarations declarations = {0};
    TcSyntaxError error = {0};
    TcTerms *terms = tc_terms_new();
    TcProgram *program = terms ? tc_read_program(terms, page, strlen(page), &declarations, &error) : NULL;
    int status = EXIT_FAILURE;
    if (program) {
        TcInterpretation how = {
            .ask = TC_ASK_AFTER_TELLS,
            .store = declarations.has_store ? declarations.store : TC_STORE_MULTISET,
            .matches = TC_MATCHES_SYMMETRIC,
            .budget = declarations.has_budget ? declarations.budget : 100000,
            .again = declarations.again,
        };
        status = declarations.judgments ? tc_judgments_run(declarations.judgments, program, &how, out, err) : 0;
    } else if (error.line) fprintf(err, "%zu:%zu: %s\n", error.line, error.column, error.message);
    else fputs("error: out of memory\n", err);
    free(declarations.region);
    tc_judgments_free(declarations.judgments);
    tc_program_free(program);
    tc_terms_free(terms);
    return status;
}

/* What a run with a refused request writes, and its exit status. A search that cannot go on ends its process, so the
 * run has one of its own. */
static char *answer_apart(const char *page, size_t failure, int *status) {
    int ends[2];
    fflush(NULL);
    assert(!pipe(ends));
    pid_t child = fork();
    assert(child >= 0);
    if (!child) {
        close(ends[0]);
        dup2(ends[1], STDERR_FILENO);
        tc_out_of_memory_status(EXIT_FAILURE);
        FILE *out = fdopen(ends[1], "w");
        assert(out && !setvbuf(out, NULL, _IOLBF, BUFSIZ));
        *status = answer(page, failure, out, stderr);
        fclose(out);
        _exit(*status);
    }
    close(ends[1]);
    char *text = NULL, part[4096];
    size_t length = 0;
    FILE *all = open_memstream(&text, &length);
    assert(all);
    for (ssize_t got; (got = read(ends[0], part, sizeof part)) > 0;) fwrite(part, 1, (size_t)got, all);
    fclose(all);
    close(ends[0]);
    int ended;
    assert(waitpid(child, &ended, 0) == child);
    assert(WIFEXITED(ended));
    *status = WEXITSTATUS(ended);
    return text;
}

static const char *line_after(const char *line) {
    line += strcspn(line, "\n");
    return line + (*line == '\n');
}

/* A verdict on a proof says how much work it took, and that is more where a table that saves work had no room. */
static char *without_work(char *text) {
    for (char *line = text; *line; line = (char *)line_after(line)) {
        char *work = strncmp(line, "(proof ", 7) ? NULL : strstr(line, " (work ");
        if (work && work < line_after(line)) memmove(work, strchr(work, ')') + 1, strlen(strchr(work, ')')));
    }
    return text;
}

/* The line that ends the first question in the text, or the end of the text. */
static const char *verdict_line(const char *text) {
    while (*text && strncmp(text, "(queried ", 9) && strncmp(text, "(fired ", 7) && strncmp(text, "(judgment-proof ", 16) &&
           strncmp(text, "(proof ", 7))
        text = line_after(text);
    return text;
}

/* What follows a verdict and the line behind it that names a limit. */
static const char *behind_verdict(const char *verdict) {
    const char *rest = line_after(verdict);
    return strncmp(rest, "(limit ", 7) ? rest : line_after(rest);
}

/* Whether a question that has ended early says so, or has an answer and lists only some of the others. */
static bool ended_early(const char *text, const char *verdict, const char *expected, const char *undisturbed) {
    const char *unknown = " incomplete)\n", *answered = " answered)\n", *cut = "(proof unfinished)\n";
    if (!strncmp(verdict, cut, strlen(cut))) return text == verdict && !strncmp(undisturbed, cut, strlen("(proof "));
    const char *end = line_after(verdict), *other_end = line_after(undisturbed);
    size_t length = (size_t)(end - verdict);
    if (length < strlen(unknown)) return false;
    if (!strncmp(end - strlen(unknown), unknown, strlen(unknown)))
        return !strncmp(end, "(limit memory)\n", 15) && !strncmp(verdict, undisturbed, length - strlen(unknown) + 1);
    if (strncmp(end - strlen(answered), answered, strlen(answered)) || strncmp(verdict, undisturbed, length)) return false;
    char *some = strndup(text, (size_t)(end - text)), *all = strndup(expected, (size_t)(other_end - expected));
    assert(some && all);
    bool within = lines_within(some, all);
    free(some);
    free(all);
    return within;
}

/* Whether a run answers as the undisturbed one, but for questions that memory has ended early, `most` of them. What a
 * page publishes for its later questions is missing then, so only a page that publishes nothing goes on as before. The
 * text can `stop` in the middle of a question. */
static bool unfinished(const char *text, const char *expected, bool publishes, size_t most, bool stops) {
    size_t early = 0;
    while (*text && *expected) {
        const char *verdict = verdict_line(text), *undisturbed = verdict_line(expected);
        if (!*verdict || !*undisturbed) break;
        const char *rest = behind_verdict(verdict), *others = behind_verdict(undisturbed);
        bool limited = !strncmp(line_after(verdict), "(limit memory)\n", 15);
        if (limited || rest - text != others - expected || strncmp(text, expected, (size_t)(rest - text))) {
            if (++early > most || !ended_early(text, verdict, expected, undisturbed)) return false;
            if (publishes) return true;
        }
        text = rest;
        expected = others;
    }
    return stops ? lines_within(text, expected) : early && !strcmp(text, expected);
}

/* Whether a run has stopped at a lemma or a parameter that memory left open. The questions can need it, so none is asked. */
static bool stopped_at_lemma(const char *text, const char *expected) {
    const char *unknown = " incomplete)\n(limit memory)\n";
    size_t length = strlen(text), before = length > strlen(unknown) ? length - strlen(unknown) : 0;
    const char *line = text + before;
    while (line > text && line[-1] != '\n') --line;
    return !strcmp(text + before, unknown) && (!strncmp(line, "(lemma ", 7) || !strncmp(line, "(parameter ", 11)) &&
           !strncmp(text, expected, before);
}

/* A question that memory cut short has no verdict, or those answers that it had. The first request that is refused in a
 * search is met from its reserve: the question ends early, and the others are answered. Elsewhere the run can end with
 * the message that memory ran out, and each line before it is one of the undisturbed run. Where nothing is there from
 * one request on, each later question ends early as well, or the run ends. No table that lacks a term for want of memory
 * may refuse anything. This is tried for the last ones of the requests, `most` of them. */
static size_t check_answers(const char *title, const char *page, size_t most, size_t *faults) {
    char *expected = NULL;
    size_t length = 0;
    FILE *out = open_memstream(&expected, &length);
    assert(out);
    int status = answer(page, SIZE_MAX, out, out);
    fclose(out);
    without_work(expected);
    size_t requests = status || !length ? 0 : allocation_calls, tried = 0;
    size_t before = most < requests ? requests - most : 0, apart = 1 + (requests - before) / REQUESTS_OF_A_PAGE;
    for (size_t at = 2 * before; at < 2 * requests; at += apart) {
        size_t failure = at / 2 + 1;
        fails_from_then_on = at / apart % 2;
        ++tried;
        int ended;
        char *text = without_work(answer_apart(page, failure, &ended));
        char *report = strstr(text, "out of memory\n");
        bool told = report && !report[strlen("out of memory\n")];
        if (told) {
            while (report > text && report[-1] != '\n') --report;
            *report = 0;
        }
        bool right = !strcmp(text, expected) || stopped_at_lemma(text, expected) ||
                     ((!ended || told) && unfinished(text, expected, strstr(page, "(fire ") != NULL,
                                                     fails_from_then_on ? SIZE_MAX : !ended, ended));
        if (!right && ++*faults <= 10)
            printf("FAIL: %s, request %zu of %zu refused%s:\n%s", title, failure, requests,
                   fails_from_then_on ? " and all behind it" : "", text);
        free(text);
    }
    fails_from_then_on = false;
    free(expected);
    return tried;
}

static char *read_page(const char *path) {
    char *page = NULL, part[4096];
    size_t length = 0;
    FILE *in = fopen(path, "r"), *all = open_memstream(&page, &length);
    assert(in && all);
    for (size_t got; (got = fread(part, 1, sizeof part, in));) fwrite(part, 1, got, all);
    fclose(in);
    fclose(all);
    return page;
}

/* A number is one term, whatever its digits are, until somebody asks for them. The names behind the question are in no
 * inference. They move the point at which the table of terms has to grow through the writing of the answer, which are
 * the last requests of the run. */
static size_t check_long_answer(size_t *faults) {
    enum { NAMES = 1024, APART = 16, LAST = 16, DIGITS = 32 };
    size_t tried = 0;
    for (unsigned names = 0; names < NAMES; names += APART) {
        char *page = NULL;
        size_t length = 0;
        FILE *all = open_memstream(&page, &length);
        assert(all);
        fputs("(binary-digits (\"Zero\") \"Even\" \"Odd\") (mode product (in $a $b) (out $c))\n"
              "(infer same (product $a $b $c) --- (product $a $b $c)) (compute (product $a $b) (product $a $b))\n"
              "(query product", all);
        for (unsigned factor = 0; factor < 2; ++factor) {
            fputc(' ', all);
            for (unsigned i = 0; i < DIGITS; ++i) fputs(i % (3 + factor) ? "(\"Odd\" " : "(\"Even\" ", all);
            fputs("(\"Zero\")", all);
            for (unsigned i = 0; i < DIGITS; ++i) fputc(')', all);
        }
        fputs(")\n", all);
        for (unsigned i = 0; i < names; ++i) fprintf(all, "p%u\n", i);
        fclose(all);
        tried += check_answers("a long number", page, LAST, faults);
        free(page);
    }
    return tried;
}

/* Pages with questions. */
static int check_pages(char **paths) {
    size_t runs = 0, pages = 0, faults = 0;
    for (; *paths; ++paths) {
        char *page = read_page(*paths);
        size_t tried = check_answers(*paths, page, SIZE_MAX, &faults);
        runs += tried;
        pages += tried != 0;
        free(page);
    }
    runs += check_long_answer(&faults);
    printf("%s: %zu refused requests in the questions of %zu pages, %zu wrong answers\n", faults ? "FAIL" : "PASS",
           runs, pages, faults);
    return faults != 0;
}

/* Fill the real node array before inserting an inline triple. The
 * first request can fail and a later resize can move the array.
 * If all requests fail, neither the weak link nor the index changes. */
static void inline_growth(bool compact, bool indexed, bool persistent) {
    fail_at = SIZE_MAX;
    assert(tc_memory_reserve());
    TcTerms *terms = tc_terms_new_compact(compact);
    assert(terms && tc_terms_enable_inline_small(terms));
    TcTerm label = tc_symbol(terms, "pair", 4), slot = tc_integer(terms, 31);
    TcTerm x = tc_binding_form(terms, TC_BINDER_INDEX, &slot, 1);
    assert(x > label && x > slot);
    TcTerm previous = indexed ? tc_expression(terms, (TcTerm[]){label, x, slot}, 3) : 0;
    assert(!indexed || previous);
    size_t room = terms->node_cap - terms->nodes;
    for (size_t j = 0; j < room; ++j) assert(tc_integer(terms, (int64_t)j + 100));
    assert(terms->nodes == terms->node_cap);
    size_t nodes = terms->nodes, count = terms->live, entries = terms->indexed;
    int64_t anchor = terms->node[x].value;
    assert(tc_expression_parent(anchor) == previous && !tc_expression_has_slot(anchor));

    allocation_calls = 0;
    failure_hit = false;
    fail_at = 1;
    fails_from_then_on = persistent;
    TcTerm triple[] = {label, slot, x};
    TcTerm made = tc_expression(terms, triple, 3);
    fails_from_then_on = false;
    fail_at = SIZE_MAX;
    assert(failure_hit && allocation_calls > 1);
    if (persistent) {
        assert(!made && terms->failed);
        assert(terms->nodes == nodes && terms->live == count && terms->indexed == entries);
        assert(terms->node[x].value == anchor);
    } else {
        assert(made && !terms->failed && tc_expression(terms, triple, 3) == made);
        for (uint32_t j = 0; j < 3; ++j) assert(tc_item(terms, made, j) == triple[j]);
        assert(terms->live == count + 1 && terms->indexed == entries + (size_t)indexed);
        assert(tc_expression_parent(terms->node[x].value) == (indexed ? previous : made));
        assert(tc_expression_has_slot(terms->node[x].value) == indexed);
        assert(terms->node[made].loose == 32 && terms->node[made].hash == UINT32_C(1) << 31);
    }
    tc_terms_free(terms);
}

int main(int count, char **arguments) {
    if (count > 1) return check_pages(arguments + 1);
    for (unsigned i = 0; i < 8; ++i) inline_growth(i & 1, i & 2, i & 4);
    puts("PASS: direct and indexed inline triples survive a failed resize or report persistent failure");
    size_t failures = check_questions() + check_failures(TC_STEP_ONE, TC_STORE_MULTISET,
        "(token 1) (token 2) "
        "(transform move-one (take (token 1)) (make (got 1))) "
        "(transform move-two (take (token 2)) (make (got 2)))");
    failures += check_failures(TC_STEP_ONE, TC_STORE_MULTISET,
        "$r (transform start (take (job $j)) (make (started $j)))");
    /* When the optional name index cannot be made, the ordinary
     * spelling walk must find the same binder through reallocation. */
    failures += check_failures(TC_STEP_ONE, TC_STORE_MULTISET,
        "(first. (a. (b. (c. (d. (e. (f. (g. (h. (i. (j. (k. (l. (m. (n. (o. (p. "
        "(pair first p)))))))))))))))))) (pair first p)");
    failures += check_failures(TC_STEP_ONE, TC_STORE_MULTISET,
        "(a) (transform go (take (a)) (make (b))) (transform back (take (b)) (make (a)))");
    failures += check_failures(TC_STEP_EVERY, TC_STORE_SET,
        "(at a) (edge a b) (edge b c) (edge c d) "
        "(transform walk (read (at $x)) (read (edge $x $y)) (make (at $y)))");
    failures += check_failures(TC_STEP_BAG, TC_STORE_MULTISET,
        "(x $u) (a) (b) "
        "(transform left (take (a)) (read (x $v)) (tell (= $v (pair a $y))) (make (did a))) "
        "(transform right (take (b)) (read (x $v)) (tell (= $v (pair $x b))) (make (did b)))");
    failures += check_failures(TC_STEP_ONE, TC_STORE_MULTISET,
        "(halt (n (s (s z)))) (halt (m z)) (n z) (transform up (take (n $k)) (make (n (s $k))))");
    printf("PASS: %zu allocation failures preserve incomplete-memory reporting, real outcomes and nullable destruction\n",
           failures);
    return 0;
}
