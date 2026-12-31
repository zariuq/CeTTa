#define _POSIX_C_SOURCE 200809L
#include "cetta_embed.h"
#ifdef NDEBUG
#undef NDEBUG
#endif
#include <assert.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void formatted(cetta_atom_t *atom, const char *expected) {
    size_t required = 0;
    assert(cetta_embed_atom_format(atom, NULL, 0, &required) == CETTA_OK);
    char *text = malloc(required);
    assert(text);
    assert(cetta_embed_atom_format(atom, text, required, &required) == CETTA_OK);
    if (strcmp(text, expected)) fprintf(stderr, "expected %s, got %s\n", expected, text);
    assert(!strcmp(text, expected));
    free(text);
}

static cetta_result_t *run(cetta_engine_t *engine, const char *source) {
    cetta_result_t *result = NULL;
    cetta_status_t status = cetta_embed_run(engine, source, strlen(source), NULL, &result);
    if (status) fprintf(stderr, "run failed: %s\n", cetta_embed_status_name(status));
    assert(status == CETTA_OK);
    return result;
}

typedef struct { const char *language, *value; } EngineJob;
static void *independent(void *opaque) {
    const EngineJob *job = opaque;
    const char *value = job->value;
    cetta_engine_t *engine = NULL;
    cetta_engine_config_t config = {sizeof(config), CETTA_EMBED_ABI_VERSION, job->language, NULL, NULL};
    assert(cetta_embed_engine_new(&config, &engine) == CETTA_OK);
    char source[128];
    snprintf(source, sizeof(source), "(= (mine) %s) !(mine)", value);
    cetta_result_t *result = run(engine, source);
    assert(cetta_embed_result_count(result) == 1);
    cetta_atom_t *answer = NULL;
    assert(cetta_embed_result_get(result, 0, &answer) == CETTA_OK);
    cetta_embed_result_release(result);
    result = run(engine, "(atom 1 first) (atom 2 second) !(match &self (atom $i $v) ($i $v))");
    assert(cetta_embed_result_count(result) == 2);
    cetta_embed_result_release(result);
    for (unsigned i = 0; i < 20; ++i) {
        result = run(engine, "!(mine)");
        cetta_atom_t *current = NULL;
        assert(cetta_embed_result_get(result, 0, &current) == CETTA_OK);
        formatted(current, value);
        cetta_embed_atom_release(current);
        cetta_embed_result_release(result);
    }
    result = run(engine, "!(new-space)");
    cetta_atom_t *space = NULL;
    assert(cetta_embed_result_get(result, 0, &space) == CETTA_OK);
    cetta_embed_result_release(result);
    cetta_embed_engine_close(engine);
    cetta_atom_t *refused = NULL;
    assert(cetta_embed_atom_integer(engine, 1, &refused) == CETTA_ENGINE_CLOSED);
    cetta_embed_engine_release(engine);
    formatted(answer, value);
    cetta_embed_atom_release(answer);
    return space;
}

static void concurrent_engines(void) {
    pthread_t threads[4];
    EngineJob jobs[] = {{"petta", "engine-one"}, {"he", "engine-two"},
                        {"petta", "engine-three"}, {"he", "engine-four"}};
    for (unsigned i = 0; i < 4; ++i)
        assert(!pthread_create(&threads[i], NULL, independent, &jobs[i]));
    void *retained[4];
    for (unsigned i = 0; i < 4; ++i)
        assert(!pthread_join(threads[i], &retained[i]));
    for (unsigned i = 0; i < 4; ++i) {
        cetta_atom_t *space = retained[i];
        size_t length;
        assert(cetta_embed_atom_kind(space) == CETTA_ATOM_RESOURCE);
        assert(cetta_embed_atom_format(space, NULL, 0, &length) == CETTA_OK);
        assert(length > 0);
        cetta_embed_atom_release(space);
    }
}

static void he_profile_default(void) {
    const char *profiles[] = {NULL, "he"};
    for (size_t i = 0; i < sizeof(profiles) / sizeof(*profiles); ++i) {
        cetta_engine_config_t config = {
            sizeof(config), CETTA_EMBED_ABI_VERSION, "he", profiles[i], NULL};
        cetta_engine_t *engine = NULL;
        assert(cetta_embed_engine_new(&config, &engine) == CETTA_OK);
        cetta_result_t *result = run(engine,
            "(: Vec (-> Number Type)) (= (next $n) (+ 1 $n)) "
            "(: two (Vec (next 1))) (: want (-> (Vec 2) Symbol)) "
            "(= (want $x) accepted) !(want two)");
        assert(cetta_embed_result_count(result) == 1);
        cetta_atom_t *answer = NULL;
        assert(cetta_embed_result_get(result, 0, &answer) == CETTA_OK);
        formatted(answer, "accepted");
        cetta_embed_atom_release(answer);
        cetta_embed_result_release(result);
        cetta_embed_engine_close(engine);
        cetta_embed_engine_release(engine);
    }
}

static void ready_calls(void) {
    const char *languages[] = {"petta", "he", "relay"};
    for (unsigned language = 0; language < sizeof(languages) / sizeof(*languages); ++language) {
        cetta_engine_config_t config = {
            sizeof(config), CETTA_EMBED_ABI_VERSION, languages[language], NULL, NULL};
        cetta_engine_t *engine = NULL;
        assert(cetta_embed_engine_new(&config, &engine) == CETTA_OK);
        cetta_result_t *result = run(engine,
            "(= (identity $x) $x) (= (code) 9)");
        cetta_embed_result_release(result);
        cetta_atom_t *datum = NULL, *identity = NULL, *unknown = NULL;
        assert(cetta_embed_parse(engine, "(code)", 6, &datum) == CETTA_OK);
        assert(cetta_embed_atom_symbol(engine, "identity", &identity) == CETTA_OK);
        assert(cetta_embed_atom_symbol(engine, "unknown", &unknown) == CETTA_OK);
        for (int metered = 0; metered < 2; ++metered) {
            cetta_eval_options_t options = {sizeof(options), metered ? 100 : -1};
            assert(cetta_embed_call(engine, identity, &datum, 1, &options, &result) == CETTA_OK);
            cetta_atom_t *answer = NULL;
            assert(cetta_embed_result_count(result) == 1);
            assert(cetta_embed_result_get(result, 0, &answer) == CETTA_OK);
            formatted(answer, "(code)");
            cetta_embed_atom_release(answer);
            cetta_embed_result_release(result);
            assert(cetta_embed_call(engine, unknown, &datum, 1, &options, &result) == CETTA_OK);
            assert(cetta_embed_result_get(result, 0, &answer) == CETTA_OK);
            formatted(answer, "(unknown (code))");
            cetta_embed_atom_release(answer);
            cetta_embed_result_release(result);
            if (!language) {
                cetta_atom_t *divide = NULL, *operands[2] = {NULL, NULL};
                assert(cetta_embed_atom_symbol(engine, "/", &divide) == CETTA_OK);
                assert(cetta_embed_atom_integer(engine, 1, &operands[0]) == CETTA_OK);
                assert(cetta_embed_atom_integer(engine, 0, &operands[1]) == CETTA_OK);
                cetta_status_t raised = cetta_embed_call(
                    engine, divide, operands, 2, &options, &result);
                assert(raised == CETTA_LANGUAGE_RAISED);
                assert(cetta_embed_result_count(result) == 1);
                cetta_embed_result_release(result);
                cetta_embed_atom_release(divide);
                cetta_embed_atom_release(operands[0]);
                cetta_embed_atom_release(operands[1]);
            }
        }
        result = run(engine, "!(identity (code))");
        cetta_atom_t *answer = NULL;
        assert(cetta_embed_result_get(result, 0, &answer) == CETTA_OK);
        formatted(answer, "9");
        cetta_embed_atom_release(answer);
        cetta_embed_result_release(result);
        cetta_embed_atom_release(identity);
        cetta_embed_atom_release(unknown);
        cetta_embed_atom_release(datum);
        cetta_embed_engine_release(engine);
    }
}

static void document_contracts(void) {
    cetta_engine_t *engine = NULL;
    assert(cetta_embed_engine_new(NULL, &engine) == CETTA_OK);
    /* A document must preserve the same PeTTa symbols as the single-term
     * reader and native libraries. Dots and colons can name different data. */
    cetta_result_t *symbols = run(engine,
        "(= (project a.b) dotted) (= (project a:b) qualified) "
        "!(project a.b) !(project a:b) ! a.b");
    assert(cetta_embed_result_count(symbols) == 3);
    const char *names[] = {"dotted", "qualified", "a.b"};
    for (size_t i = 0; i < 3; ++i) {
        cetta_atom_t *item = NULL;
        assert(cetta_embed_result_get(symbols, i, &item) == CETTA_OK);
        formatted(item, names[i]);
        cetta_embed_atom_release(item);
    }
    cetta_embed_result_release(symbols);
    cetta_result_t *result = run(engine, "!(Error data reason) ! 42 !(superpose ())");
    assert(cetta_embed_result_count(result) == 2);
    assert(cetta_embed_result_group_count(result) == 3);
    assert(cetta_embed_result_group_size(result, 2) == 0);
    cetta_embed_result_release(result);
    const char *source = "! 42 !(/ 1 0) !(add-atom &self after-error)";
    assert(cetta_embed_run(engine, source, strlen(source), NULL, &result) == CETTA_LANGUAGE_RAISED);
    assert(cetta_embed_result_group_count(result) == 2);
    cetta_atom_t *answer = NULL;
    assert(cetta_embed_result_get(result, 0, &answer) == CETTA_OK);
    formatted(answer, "42");
    cetta_embed_atom_release(answer);
    cetta_embed_result_release(result);
    result = run(engine, "!(match &self after-error yes)");
    assert(cetta_embed_result_count(result) == 0);
    cetta_embed_result_release(result);
    source = "!(+ 1 2)";
    cetta_eval_options_t options = {sizeof(options), 0};
    assert(cetta_embed_run(engine, source, strlen(source), &options, &result) == CETTA_FUEL_EXHAUSTED);
    cetta_embed_result_release(result);
    source = "(= (+ $x $y) rejected)";
    assert(cetta_embed_run(engine, source, strlen(source), NULL, &result) == CETTA_LANGUAGE_RAISED);
    assert(cetta_embed_result_count(result) == 1);
    cetta_embed_result_release(result);
    source = "!(add-atom &self parsed) (";
    assert(cetta_embed_run(engine, source, strlen(source), NULL, &result) == CETTA_PARSE_ERROR);
    cetta_embed_result_release(result);
    result = run(engine, "!(match &self parsed yes)");
    assert(cetta_embed_result_count(result) == 0);
    cetta_embed_result_release(result);
    cetta_embed_engine_release(engine);
}

static cetta_answer_t conditional_row(const cetta_result_t *result, size_t i) {
    cetta_atom_t *value = (cetta_atom_t *)(uintptr_t)1;
    assert(cetta_embed_result_get(result, i, &value) == CETTA_OPEN_ANSWER && !value);
    cetta_answer_t parts = {.size = sizeof(parts)};
    assert(cetta_embed_result_parts(result, i, &parts) == CETTA_OK);
    assert(parts.conditional && parts.value && parts.delayed && parts.bindings);
    return parts;
}

static void release_answer(cetta_answer_t parts) {
    cetta_embed_atom_release(parts.value);
    cetta_embed_atom_release(parts.delayed);
    cetta_embed_atom_release(parts.bindings);
}

static void conditional_results(void) {
    cetta_engine_t *engine = NULL;
    assert(cetta_embed_engine_new(NULL, &engine) == CETTA_OK);
    cetta_result_t *result = run(engine, "! 7 !(superpose ((#< $x 4) true (#< $x 1))) ! 9");
    assert(cetta_embed_result_group_count(result) == 3 && cetta_embed_result_count(result) == 5);
    cetta_answer_t a = conditional_row(result, 1);
    cetta_answer_t b = conditional_row(result, 3);
    cetta_answer_t plain = {.size = sizeof(plain)};
    assert(cetta_embed_result_parts(result, 2, &plain) == CETTA_OK && !plain.conditional);
    assert(!plain.delayed);
    formatted(plain.value, "true");
    release_answer(plain);
    assert(cetta_embed_result_parts(result, 5, &plain) == CETTA_INVALID_ARGUMENT);
    assert(!plain.value && !plain.delayed && !plain.bindings);
    assert(cetta_embed_result_parts(result, 1, &(cetta_answer_t){0}) == CETTA_INVALID_ARGUMENT);
    int equal = 1;
    assert(cetta_embed_atom_equal(a.delayed, b.delayed, &equal) == CETTA_OK && !equal);
    cetta_embed_result_release(result);
    release_answer(b);

    const char *text = "(#+ $x 3)";
    cetta_atom_t *source = NULL;
    assert(cetta_embed_parse(engine, text, strlen(text), &source) == CETTA_OK);
    cetta_query_t *query = NULL;
    assert(cetta_embed_query_open(engine, source, NULL, &query) == CETTA_OK);
    cetta_embed_atom_release(source);
    cetta_query_step_t info = {.size = sizeof(info)};
    assert(cetta_embed_query_step(query, UINT64_MAX, &info, &result) == CETTA_OK);
    assert(info.state == CETTA_QUERY_STATE_ANSWER && info.conditional);
    cetta_answer_t expression = conditional_row(result, 0);
    cetta_embed_result_release(result);
    cetta_embed_query_release(query);
    cetta_embed_engine_close(engine);
    cetta_embed_engine_release(engine);
    formatted(a.value, "true");
    assert(cetta_embed_atom_equal(expression.delayed, info.delayed, &equal) == CETTA_OK && equal);
    cetta_atom_t *roots = NULL, *variable = NULL;
    assert(cetta_embed_atom_child(expression.delayed, 0, &roots) == CETTA_OK);
    assert(cetta_embed_atom_arity(roots) == 2);
    assert(cetta_embed_atom_child(roots, 0, &variable) == CETTA_OK);
    assert(cetta_embed_atom_equal(expression.value, variable, &equal) == CETTA_OK && equal);
    /* The projected result comes first even if the solver prints X + 3 = R.
     * The other root is the actual input in the retained substitution. */
    cetta_atom_t *input = NULL, *pairs = NULL, *pair = NULL, *bound = NULL;
    assert(cetta_embed_atom_child(roots, 1, &input) == CETTA_OK);
    assert(cetta_embed_atom_kind(input) == CETTA_ATOM_VARIABLE);
    assert(cetta_embed_atom_kind(variable) == CETTA_ATOM_VARIABLE);
    assert(cetta_embed_atom_equal(variable, input, &equal) == CETTA_OK && !equal);
    assert(cetta_embed_atom_child(expression.bindings, 1, &pairs) == CETTA_OK);
    assert(cetta_embed_atom_arity(pairs) == 1);
    assert(cetta_embed_atom_child(pairs, 0, &pair) == CETTA_OK);
    assert(cetta_embed_atom_child(pair, 1, &bound) == CETTA_OK);
    assert(cetta_embed_atom_equal(input, bound, &equal) == CETTA_OK && equal);
    cetta_embed_atom_release(bound);
    cetta_embed_atom_release(pair);
    cetta_embed_atom_release(pairs);
    cetta_embed_atom_release(input);
    cetta_embed_atom_release(variable);
    cetta_embed_atom_release(roots);
    cetta_embed_atom_release(info.delayed);
    cetta_embed_atom_release(info.bindings);
    release_answer(expression);
    release_answer(a);
}

static void public_queries(const cetta_engine_config_t *config) {
    cetta_engine_t *engine = NULL;
    assert(cetta_embed_engine_new(config, &engine) == CETTA_OK);
    cetta_atom_t *source = NULL;
    const char *text = config ? "(amb 1 (amb 2 2))" : "(superpose (1 2 2))";
    assert(cetta_embed_parse(engine, text, strlen(text), &source) == CETTA_OK);
    cetta_query_t *query = NULL;
    assert(cetta_embed_query_open(engine, source, NULL, &query) == CETTA_OK);
    cetta_embed_atom_release(source);
    unsigned count = 0;
    cetta_atom_t *retained = NULL;
    const int64_t expected[] = {1, 2, 2};
    for (unsigned visits = 0; visits < 1000; ++visits) {
        cetta_query_step_t info = {.size = sizeof(info)};
        cetta_result_t *result = NULL;
        assert(cetta_embed_query_step(query, visits ? 1 : 0, &info, &result) == CETTA_OK);
        assert(info.physical_steps <= (visits ? 1u : 0u));
        if (info.state == CETTA_QUERY_STATE_ANSWER) {
            cetta_atom_t *answer = NULL;
            int64_t value;
            assert(count < 3 && cetta_embed_result_get(result, 0, &answer) == CETTA_OK);
            assert(cetta_embed_atom_get_integer(answer, &value) == CETTA_OK);
            assert(value == expected[count++]);
            cetta_embed_atom_release(retained);
            retained = answer;
        }
        cetta_embed_atom_release(info.bindings);
        cetta_embed_atom_release(info.delayed);
        cetta_embed_result_release(result);
        if (info.state == CETTA_QUERY_STATE_COMPLETE) break;
    }
    assert(count == 3);
    cetta_embed_query_close(query);
    cetta_query_step_t info = {.size = sizeof(info)};
    cetta_result_t *result = NULL;
    assert(cetta_embed_query_step(query, 1, &info, &result) == CETTA_QUERY_CLOSED);
    assert(!result);
    cetta_embed_query_release(query);
    cetta_embed_engine_close(engine);
    cetta_embed_engine_release(engine);
    formatted(retained, "2");
    cetta_embed_atom_release(retained);
}

static void relay_delivery(void) {
    cetta_engine_config_t config = {sizeof(config), CETTA_EMBED_ABI_VERSION, "relay", NULL, NULL};
    cetta_engine_t *engine = NULL;
    assert(cetta_embed_engine_new(&config, &engine) == CETTA_OK);
    cetta_result_t *a = run(engine, "(= (apply $f $x) ($f $x)) !(apply (fn x (+ x 2)) 40) "
        "!(bind! &worker (search (amb a b))) !(take &worker 1)");
    assert(cetta_embed_result_count(a) == 3);
    cetta_atom_t *value = NULL;
    assert(cetta_embed_result_get(a, 0, &value) == CETTA_OK);
    formatted(value, "42");
    cetta_embed_atom_release(value);
    assert(cetta_embed_result_get(a, 2, &value) == CETTA_OK);
    formatted(value, "(Page (a) more)");
    cetta_embed_atom_release(value);
    cetta_embed_result_release(a);
    cetta_result_t *b = run(engine, "!(take &worker 1)");
    assert(cetta_embed_result_count(b) == 1);
    assert(cetta_embed_result_get(b, 0, &value) == CETTA_OK);
    cetta_embed_result_release(b);
    cetta_embed_engine_release(engine);
    formatted(value, "(Page (b) complete)");
    cetta_embed_atom_release(value);
}

/* A receiver borrows the active thread. Its return belongs to the caller
 * even after another call and the closure of both sessions. */
static void received_judgment(const char *language) {
    cetta_engine_config_t config = {sizeof(config), CETTA_EMBED_ABI_VERSION, language, "extended", NULL};
    cetta_engine_t *engine = NULL;
    assert(cetta_embed_engine_new(&config, &engine) == CETTA_OK);
    cetta_result_t *result = run(engine,
        "!(import! &self (library article)) "
        "!(article:derive Dependent zero 3 5000)");
    size_t count = cetta_embed_result_count(result);
    cetta_atom_t *answer = NULL;
    assert(count && cetta_embed_result_get(result, count - 1, &answer) == CETTA_OK);
    cetta_embed_result_release(result);
    result = run(engine, "!(import! &self (library receiver)) "
        "!(receiver:ask (petta combinatorics) pairs (1 1 4)) "
        "!(receiver:ask (he division) divmod (-23 5))");
    count = cetta_embed_result_count(result);
    cetta_atom_t *pairs = NULL, *division = NULL;
    assert(count >= 2 && cetta_embed_result_get(result, count - 2, &pairs) == CETTA_OK);
    assert(cetta_embed_result_get(result, count - 1, &division) == CETTA_OK);
    cetta_embed_result_release(result);
    result = run(engine, "!(article:certify Dependent (has zero Bool) 5000) !(+ 40 2)");
    assert(cetta_embed_result_count(result) == 2);
    cetta_atom_t *number = NULL;
    assert(cetta_embed_result_get(result, 1, &number) == CETTA_OK);
    cetta_embed_result_release(result);
    cetta_embed_engine_close(engine);
    cetta_embed_engine_release(engine);
    formatted(answer, "(Certified DependentProofs (has (proof:AtHome (proof:Initial Here)) zero Nat))");
    formatted(pairs, "((1 1) (1 4) (1 4))");
    formatted(division, "(DivMod -5 2)");
    cetta_embed_atom_release(pairs);
    cetta_embed_atom_release(division);
    formatted(number, "42");
    cetta_embed_atom_release(answer);
    cetta_embed_atom_release(number);
}

static void he_profile_delivery(void) {
    const char *profiles[] = {NULL, "he", "he-dtt", "extended", "he-compat"};
    const char *quotients[] = {"2", "2", "2", "2.5", "2"};
    for (size_t i = 0; i < sizeof(profiles) / sizeof(*profiles); ++i) {
        cetta_engine_config_t config = {sizeof(config), CETTA_EMBED_ABI_VERSION,
                                        "he", profiles[i], NULL};
        cetta_engine_t *engine = NULL;
        assert(cetta_embed_engine_new(&config, &engine) == CETTA_OK);
        cetta_result_t *result = run(engine, "!(/ 5 2)");
        cetta_atom_t *answer = NULL;
        assert(cetta_embed_result_count(result) == 1);
        assert(cetta_embed_result_get(result, 0, &answer) == CETTA_OK);
        formatted(answer, quotients[i]);
        cetta_embed_atom_release(answer);
        cetta_embed_result_release(result);
        if (profiles[i] && !strcmp(profiles[i], "he-dtt")) {
            result = run(engine, "(: Held (-> Atom Type)) "
                                 "(: mk (-> (: $n Atom) (Held $n))) "
                                 "!(get-type (mk (+ 1 1)))");
            assert(cetta_embed_result_count(result) == 1);
            assert(cetta_embed_result_get(result, 0, &answer) == CETTA_OK);
            formatted(answer, "(Held (+ 1 1))");
            cetta_embed_atom_release(answer);
            cetta_embed_result_release(result);
        }
        cetta_embed_engine_release(engine);
    }
}

static void public_spaces(const cetta_engine_config_t *config) {
    cetta_engine_t *engine = NULL, *foreign = NULL;
    assert(cetta_embed_engine_new(config, &engine) == CETTA_OK);
    assert(cetta_embed_engine_new(NULL, &foreign) == CETTA_OK);
    cetta_result_t *definitions = run(engine, "(= (atom $x) (add-atom &self executed))");
    cetta_embed_result_release(definitions);
    cetta_space_t *space = NULL, *alias = NULL;
    assert(cetta_embed_space_new(engine, &space) == CETTA_OK);
    cetta_atom_t *fact = NULL, *pattern = NULL, *space_atom = NULL;
    const char *source = "(atom 42)";
    assert(cetta_embed_parse(engine, source, strlen(source), &fact) == CETTA_OK);
    assert(cetta_embed_space_add_atom(space, fact) == CETTA_OK);
    assert(cetta_embed_space_add_atom(space, fact) == CETTA_OK);
    uint64_t count = 0;
    assert(cetta_embed_space_count(space, &count) == CETTA_OK && count == 2);
    assert(cetta_embed_space_atom(space, &space_atom) == CETTA_OK);
    assert(cetta_embed_space_from_atom(foreign, space_atom, &alias) == CETTA_FOREIGN_ENGINE);
    assert(!alias);
    assert(cetta_embed_space_from_atom(engine, space_atom, &alias) == CETTA_OK);
    assert(cetta_embed_parse(engine, "(atom $x)", strlen("(atom $x)"), &pattern) == CETTA_OK);
    cetta_query_t *query = NULL;
    assert(cetta_embed_space_match(space, pattern, NULL, NULL, &query) == CETTA_OK);
    cetta_embed_space_release(space);
    cetta_atom_t *answer = NULL, *bindings = NULL;
    unsigned answers = 0;
    for (unsigned visits = 0; visits < 1000; ++visits) {
        cetta_query_step_t step = {.size = sizeof(step)};
        cetta_result_t *result = NULL;
        assert(cetta_embed_query_step(query, 1, &step, &result) == CETTA_OK);
        if (step.state == CETTA_QUERY_STATE_ANSWER) {
            cetta_embed_atom_release(answer);
            cetta_embed_atom_release(bindings);
            assert(cetta_embed_result_get(result, 0, &answer) == CETTA_OK);
            bindings = step.bindings;
            step.bindings = NULL;
            cetta_atom_t *assignments = NULL;
            assert(cetta_embed_atom_child(bindings, 1, &assignments) == CETTA_OK);
            assert(cetta_embed_atom_arity(assignments) == 1);
            cetta_embed_atom_release(assignments);
            answers++;
        }
        cetta_embed_atom_release(step.bindings);
        cetta_embed_atom_release(step.delayed);
        cetta_embed_result_release(result);
        if (step.state == CETTA_QUERY_STATE_COMPLETE) break;
    }
    assert(answers == 2 && bindings);
    cetta_embed_query_release(query);
    cetta_atom_t *template_value = NULL;
    assert(cetta_embed_atom_symbol(engine, "hit", &template_value) == CETTA_OK);
    assert(cetta_embed_space_match(alias, pattern, template_value, NULL, &query) == CETTA_OK);
    bool saw_export = false;
    for (unsigned visits = 0; visits < 1000; ++visits) {
        cetta_query_step_t step = {.size = sizeof(step)};
        cetta_result_t *result = NULL;
        assert(cetta_embed_query_step(query, 1, &step, &result) == CETTA_OK);
        if (step.state == CETTA_QUERY_STATE_ANSWER) {
            cetta_atom_t *assignments = NULL;
            assert(cetta_embed_atom_child(step.bindings, 1, &assignments) == CETTA_OK);
            assert(cetta_embed_atom_arity(assignments) == 1);
            cetta_embed_atom_release(assignments);
            saw_export = true;
        }
        cetta_embed_atom_release(step.bindings);
        cetta_embed_atom_release(step.delayed);
        cetta_embed_result_release(result);
        if (step.state == CETTA_QUERY_STATE_COMPLETE) break;
    }
    assert(saw_export);
    cetta_embed_query_release(query);
    cetta_embed_atom_release(template_value);
    cetta_result_t *observed_effects = run(engine, "!(match &self executed yes)");
    assert(cetta_embed_result_count(observed_effects) == 0);
    cetta_embed_result_release(observed_effects);
    int removed = 0;
    assert(cetta_embed_space_remove_atom(alias, fact, &removed) == CETTA_OK && removed);
    if (config) {
        assert(cetta_embed_space_count(alias, &count) == CETTA_OK && count == 1);
        assert(cetta_embed_space_remove_atom(alias, fact, &removed) == CETTA_OK && removed);
    }
    assert(cetta_embed_space_count(alias, &count) == CETTA_OK && count == 0);
    assert(cetta_embed_space_remove_atom(alias, fact, &removed) == CETTA_OK && !removed);
    cetta_embed_space_release(alias);
    cetta_embed_atom_release(space_atom);
    cetta_embed_atom_release(pattern);
    cetta_embed_atom_release(fact);
    cetta_embed_engine_close(engine);
    cetta_embed_engine_release(engine);
    cetta_embed_engine_release(foreign);
    formatted(answer, "(atom 42)");
    cetta_embed_atom_release(answer);
    cetta_embed_atom_release(bindings);
}

static void only(cetta_result_t *result, const char *expected) {
    cetta_atom_t *answer = NULL;
    assert(cetta_embed_result_count(result) == 1);
    assert(cetta_embed_result_get(result, 0, &answer) == CETTA_OK);
    formatted(answer, expected);
    cetta_embed_atom_release(answer);
    cetta_embed_result_release(result);
}

/* A rule left by one call has its turn at the end of the call that brings what it
 * waits for.  Its error is reported there, after that call's own answers. */
static void waiting_rules(const char *language, bool raises) {
    cetta_engine_config_t config = {sizeof(config), CETTA_EMBED_ABI_VERSION, language, "extended", NULL};
    cetta_engine_t *engine = NULL;
    assert(cetta_embed_engine_new(&config, &engine) == CETTA_OK);
    cetta_embed_result_release(run(engine, "!(import! &self waiting) "
        "!(whenever (transform &self (take (order $n)) (served $n) &self))"));
    cetta_embed_result_release(run(engine, "!(add-atom &self (order 1)) !(add-atom &self (order 2))"));
    only(run(engine, "!(collapse (match &self (served $n) $n))"), "(1 2)");
    cetta_embed_result_release(run(engine,
        "!(await (transform &self (take (share $n)) (/ 1 $n)))"));
    const char *share = "!(add-atom &self (share 0))";
    cetta_result_t *result = NULL;
    assert(cetta_embed_run(engine, share, strlen(share), NULL, &result) ==
           (raises ? CETTA_LANGUAGE_RAISED : CETTA_OK));
    assert(cetta_embed_result_group_count(result) == 2);
    cetta_embed_result_release(result);
    only(run(engine, "!(collapse (match &self (share $n) $n))"), "()");
    /* The standing rule still waits when the engine goes. */
    only(run(engine, "!(match (waiting &self) (whenever $rule) standing)"), "standing");
    cetta_embed_engine_release(engine);
}

int main(void) {
    conditional_results();
    /* Exercise first-use initialization concurrently, before a warm engine. */
    concurrent_engines();
    he_profile_default();
    relay_delivery();
    received_judgment("he");
    received_judgment("petta");
    he_profile_delivery();
    waiting_rules("petta", true);
    waiting_rules("he", false);
    ready_calls();
    document_contracts();
    public_queries(NULL);
    public_spaces(NULL);
    const cetta_engine_config_t relay = {sizeof(relay), CETTA_EMBED_ABI_VERSION, "relay", NULL, NULL};
    public_queries(&relay);
    public_spaces(&relay);
    assert(cetta_embed_abi_version() == CETTA_EMBED_ABI_VERSION);
    cetta_engine_t *engine = NULL, *other = NULL;
    assert(cetta_embed_engine_new(NULL, &engine) == CETTA_OK);
    assert(cetta_embed_engine_new(NULL, &other) == CETTA_OK);
    cetta_atom_t *code = NULL;
    const char *source = "(+ 2 3)";
    assert(cetta_embed_parse(engine, source, strlen(source), &code) == CETTA_OK);
    cetta_result_t *result = NULL;
    assert(cetta_embed_eval(other, code, NULL, &result) == CETTA_FOREIGN_ENGINE);
    assert(cetta_embed_eval(engine, code, NULL, &result) == CETTA_OK);
    assert(cetta_embed_result_count(result) == 1);
    cetta_atom_t *answer = NULL;
    assert(cetta_embed_result_get(result, 0, &answer) == CETTA_OK);
    formatted(answer, "5");
    cetta_embed_atom_release(answer);
    cetta_embed_atom_release(code);
    cetta_embed_result_release(result);
    result = run(engine, "(= (pick) a) (= (pick) a) !(pick) !(unknown)");
    assert(cetta_embed_result_group_count(result) == 2);
    assert(cetta_embed_result_group_size(result, 0) == 2);
    assert(cetta_embed_result_group_size(result, 1) == 1);
    assert(cetta_embed_result_get(result, 2, &answer) == CETTA_OK);
    cetta_embed_result_release(result);
    cetta_embed_engine_close(engine);
    cetta_embed_engine_release(engine);
    formatted(answer, "(unknown)");
    cetta_embed_atom_release(answer);
    cetta_embed_engine_release(other);
    puts("embedding: owned answers, grouping, foreign-engine refusal and concurrent engines pass");
    return 0;
}
