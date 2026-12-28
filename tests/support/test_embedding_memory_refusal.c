#include "cetta_embed.h"
#include <assert.h>
#include <errno.h>
#include <stdbool.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static atomic_bool watching;
static atomic_bool refused;
static bool persistent;
static atomic_size_t calls;
static size_t failure = SIZE_MAX;
void *__real_malloc(size_t);
void *__real_calloc(size_t, size_t);
void *__real_realloc(void *, size_t);
static bool refuse(void) {
    if (!watching) return false;
    size_t index = calls++;
    if (persistent ? index >= failure : index == failure) {
        refused = true;
        errno = ENOMEM;
        return true;
    }
    return false;
}
void *__wrap_malloc(size_t size) { return refuse() ? NULL : __real_malloc(size); }
void *__wrap_calloc(size_t count, size_t size) { return refuse() ? NULL : __real_calloc(count, size); }
void *__wrap_realloc(void *pointer, size_t size) { return refuse() ? NULL : __real_realloc(pointer, size); }

static cetta_status_t run(cetta_engine_t *engine, const char *text, cetta_result_t **result) {
    return cetta_embed_run(engine, text, strlen(text), NULL, result);
}
typedef struct { cetta_engine_t *engine; unsigned opened, closed, pulls; } CallbackContext;
static cetta_status_t callback_open(void *pointer, cetta_engine_t *engine,
        cetta_atom_t *const *arguments, size_t arity, void **cursor) {
    (void)arguments; (void)arity;
    CallbackContext *context = pointer;
    context->engine = engine; context->opened++; context->pulls = 0u;
    *cursor = context;
    return CETTA_OK;
}
static cetta_status_t callback_next(void *pointer, cetta_callback_state_t *state, cetta_atom_t **output) {
    CallbackContext *context = pointer;
    if (context->pulls++) { *state = CETTA_CALLBACK_COMPLETE; return CETTA_OK; }
    *state = CETTA_CALLBACK_VALUE;
    return cetta_embed_atom_integer(context->engine, 42, output);
}
static void callback_close(void *pointer, cetta_callback_close_mode_t mode) {
    (void)mode;
    ((CallbackContext *)pointer)->closed++;
}
static void answer_42(cetta_engine_t *engine) {
    cetta_result_t *result = NULL;
    assert(run(engine, "!(+ 20 22)", &result) == CETTA_OK);
    cetta_atom_t *answer = NULL;
    int64_t value = 0;
    assert(cetta_embed_result_get(result, 0u, &answer) == CETTA_OK);
    assert(cetta_embed_atom_get_integer(answer, &value) == CETTA_OK && value == 42);
    cetta_embed_atom_release(answer); cetta_embed_result_release(result);
}
/* Check the answer bag, including multiplicity. Scheduling can change
 * the order. The observer's own handle allocations are outside the run. */
static void check_parallel(cetta_result_t *result) {
    assert(cetta_embed_result_count(result) == 3u);
    unsigned threes = 0u, sevens = 0u;
    for (size_t i = 0; i < 3u; ++i) {
        cetta_atom_t *answer = NULL;
        int64_t value = 0;
        assert(cetta_embed_result_get(result, i, &answer) == CETTA_OK);
        assert(cetta_embed_atom_get_integer(answer, &value) == CETTA_OK);
        threes += value == 3;
        sevens += value == 7;
        cetta_embed_atom_release(answer);
    }
    assert(threes == 2u && sevens == 1u);
}

/* Exercise proof production, replay and rollback with both a stored
 * equation and local assumptions. The chosen proof forest can vary. */
static const char equality_query[] =
    "!(__cetta_lib_smt_eq_batch &self ((Assume t a b) (Explain (f a) (f b)) "
    "(Check (f a) (f b) (EqProof ((refl f) (hyp t a b) (cong (0 1))) 2)) "
    "Push (Assume u b d) (Core a d) Pop (Explain a d) (Explain (g 3) (g 4))))";

static void check_equality(cetta_result_t *result) {
    cetta_atom_t *answer = NULL, *items = NULL;
    assert(cetta_embed_result_count(result) == 1u);
    assert(cetta_embed_result_get(result, 0, &answer) == CETTA_OK);
    assert(cetta_embed_atom_child(answer, 1, &items) == CETTA_OK);
    const char *names[] = {"EqProof", "EqVerified", "EqProof", "NoEquality", "EqProof"};
    size_t count = sizeof(names) / sizeof(*names);
    assert(cetta_embed_atom_arity(items) == count);
    for (size_t i = 0; i < count; ++i) {
        cetta_atom_t *item = NULL, *head = NULL;
        assert(cetta_embed_atom_child(items, i, &item) == CETTA_OK);
        if (!strcmp(names[i], "EqProof"))
            assert(cetta_embed_atom_child(item, 0, &head) == CETTA_OK);
        char text[32];
        size_t used = 0;
        assert(cetta_embed_atom_format(head ? head : item, text, sizeof(text), &used) == CETTA_OK);
        assert(!strcmp(text, names[i]));
        cetta_embed_atom_release(head);
        cetta_embed_atom_release(item);
    }
    cetta_embed_atom_release(items);
    cetta_embed_atom_release(answer);
}
static void check_stored(cetta_space_t *space, cetta_atom_t *pattern) {
    cetta_query_t *query = NULL;
    assert(cetta_embed_space_match(space, pattern, NULL, NULL, &query) == CETTA_OK);
    cetta_query_step_t step = {.size = sizeof(step)};
    cetta_result_t *result = NULL;
    assert(cetta_embed_query_step(query, 4096u, &step, &result) == CETTA_OK);
    assert(step.state == CETTA_QUERY_STATE_ANSWER && cetta_embed_result_count(result) == 1u);
    cetta_atom_t *value = NULL;
    int equal = 0;
    assert(cetta_embed_result_get(result, 0u, &value) == CETTA_OK);
    assert(cetta_embed_atom_equal(pattern, value, &equal) == CETTA_OK && equal);
    cetta_embed_atom_release(value); cetta_embed_atom_release(step.bindings);
    cetta_embed_atom_release(step.delayed); cetta_embed_result_release(result);
    cetta_embed_query_release(query);
}
static cetta_status_t collect_matches(cetta_space_t *space, cetta_atom_t *pattern, size_t *answers) {
    cetta_query_t *query = NULL;
    *answers = 0u;
    cetta_status_t status = cetta_embed_space_match(space, pattern, NULL, NULL, &query);
    while (status == CETTA_OK) {
        cetta_query_step_t step = {.size = sizeof(step)};
        cetta_result_t *batch = NULL;
        status = cetta_embed_query_step(query, 4096u, &step, &batch);
        *answers += cetta_embed_result_count(batch);
        cetta_embed_result_release(batch);
        cetta_embed_atom_release(step.bindings); cetta_embed_atom_release(step.delayed);
        if (status != CETTA_OK || step.state == CETTA_QUERY_STATE_COMPLETE ||
            step.state == CETTA_QUERY_STATE_STOPPED) break;
    }
    cetta_embed_query_release(query);
    return status;
}
int main(int argc, char **argv) {
    assert(argc == 5);
    const char *language = argv[1], *action = argv[2];
    failure = (size_t)strtoull(argv[3], NULL, 10);
    persistent = !strcmp(argv[4], "persistent");
    bool parallel = !strcmp(action, "parallel");
    bool equality = !strcmp(action, "equality");
    bool guarded = !strcmp(action, "conditional");
    bool stream = !strcmp(action, "conditional-query");
    bool parts = !strcmp(action, "answer-parts");
    cetta_engine_config_t config = {sizeof(config), CETTA_EMBED_ABI_VERSION,
                                    language, parallel || equality ? "extended" : NULL, NULL};
    cetta_engine_t *engine = NULL;
    assert(cetta_embed_engine_new_limited(&config, 128u * 1024u * 1024u, &engine) == CETTA_OK);
    if (equality) {
        cetta_result_t *loaded = NULL;
        assert(run(engine, "!(import! &self smt) (=e> (g 3) (g 4))", &loaded) == CETTA_OK);
        cetta_embed_result_release(loaded);
    }
    cetta_atom_t *source = NULL, *kept = NULL;
    assert(cetta_embed_parse(engine, "(+ 20 22)", 9u, &source) == CETTA_OK);
    assert(cetta_embed_atom_integer(engine, 19, &kept) == CETTA_OK);
    cetta_space_t *space = NULL;
    assert(cetta_embed_engine_space(engine, &space) == CETTA_OK);
    cetta_atom_t *pattern = NULL;
    if (!strcmp(action, "match")) {
        for (unsigned i = 0u; i < 18u; i++) {
            char text[64];
            int n = snprintf(text, sizeof(text), "(atom %u %u)", i, i + 100u);
            cetta_atom_t *fact = NULL;
            assert(cetta_embed_parse(engine, text, (size_t)n, &fact) == CETTA_OK);
            assert(cetta_embed_space_add_atom(space, fact) == CETTA_OK);
            cetta_embed_atom_release(fact);
        }
        const char *match = "(atom $x $y)";
        assert(cetta_embed_parse(engine, match, strlen(match), &pattern) == CETTA_OK);
    }
    uint64_t before = 0u;
    assert(cetta_embed_space_count(space, &before) == CETTA_OK);
    CallbackContext context = {0};
    cetta_callback_descriptor_t descriptor = {.size = sizeof(descriptor), .arity = 0u,
        .kind = CETTA_CALLBACK_SINGLE, .context = &context,
        .open = callback_open, .next = callback_next, .close = callback_close};
    cetta_atom_t *callback = NULL;
    if (!strcmp(action, "callback"))
        assert(cetta_embed_callback_new(engine, &descriptor, &callback) == CETTA_OK);
    cetta_result_t *result = NULL;
    cetta_atom_t *parsed = NULL;
    const char *test = "(#< $x 4)";
    if (stream) assert(cetta_embed_parse(engine, test, strlen(test), &parsed) == CETTA_OK);
    if (parts) assert(run(engine, "!(#< $x 4)", &result) == CETTA_OK);
    cetta_query_t *query = NULL;
    cetta_buffer_t *buffer = NULL;
    cetta_status_t status = CETTA_INVALID_ARGUMENT;
    cetta_atom_t *children[] = {source, kept, kept};
    watching = true;
    if (!strcmp(action, "parse")) {
        const char *text = "(atom (a b c) (d e f) $x $x)";
        status = cetta_embed_parse(engine, text, strlen(text), &parsed);
    } else if (!strcmp(action, "eval")) status = cetta_embed_eval(engine, source, NULL, &result);
    else if (!strcmp(action, "run")) status = run(engine, "!(+ 1 2) !(add-atom &self (retained 7)) !(+ 20 22)", &result);
    else if (!strcmp(action, "hyperpose")) status = run(engine, "!(hyperpose ((+ 1 2) (+ 3 4)))", &result);
    else if (parallel) status = run(engine, "!(hyperpose ((+ 1 2) (+ 3 4) (+ 1 2)))", &result);
    else if (equality) status = run(engine, equality_query, &result);
    else if (!strcmp(action, "space")) status = cetta_embed_space_add_atom(space, source);
    else if (!strcmp(action, "integer")) status = cetta_embed_atom_integer(engine, 123, &parsed);
    else if (!strcmp(action, "bigint")) status = cetta_embed_atom_integer_decimal(engine,
        "123456789012345678901234567890123456789012345678901234567890", &parsed);
    else if (!strcmp(action, "rational")) status = cetta_embed_atom_rational_decimal(engine, "12345678901234567890/7", &parsed);
    else if (!strcmp(action, "string")) status = cetta_embed_atom_string_n(engine, "a\0bcde", 6u, &parsed);
    else if (!strcmp(action, "large-string")) {
        static char bytes[8192];
        status = cetta_embed_atom_string_n(engine, bytes, sizeof(bytes), &parsed);
    }
    else if (!strcmp(action, "callback")) status = cetta_embed_call(engine, callback, NULL, 0u, NULL, &result);
    else if (!strcmp(action, "register")) status = cetta_embed_register_callback(engine, "host:refusal", &descriptor, &parsed);
    else if (!strcmp(action, "expression")) {
        status = cetta_embed_atom_expression(engine, children, 3u, &parsed);
    } else if (!strcmp(action, "format")) {
        char text[64]; size_t required = 0u;
        status = cetta_embed_atom_format(source, text, sizeof(text), &required);
        if (status == CETTA_OK) assert(required > 1u && required < sizeof(text));
    }
    else if (!strcmp(action, "buffer")) {
        int64_t data[] = {1, 2, 3, 4}; size_t shape[] = {4u};
        cetta_buffer_descriptor_t spec = {.size = sizeof(spec), .dtype = "i64",
            .allocation = data, .allocation_bytes = sizeof(data), .rank = 1u, .shape = shape};
        status = cetta_embed_buffer_copy(&spec, &buffer);
        if (status == CETTA_OK) status = cetta_embed_atom_buffer(engine, buffer, &parsed);
    }
    else if (guarded) status = run(engine, "!(#< $x 4)", &result);
    else if (parts) {
        cetta_answer_t answer = {.size = sizeof(answer)};
        status = cetta_embed_result_parts(result, 0, &answer);
        if (status == CETTA_OK)
            assert(answer.conditional && answer.value && answer.bindings && answer.delayed);
        else
            assert(!answer.value && !answer.bindings && !answer.delayed);
        cetta_embed_atom_release(answer.value);
        cetta_embed_atom_release(answer.bindings);
        cetta_embed_atom_release(answer.delayed);
    }
    else if (!strcmp(action, "query") || stream) {
        status = cetta_embed_query_open(engine, stream ? parsed : source, NULL, &query);
        if (status == CETTA_OK) {
            cetta_query_step_t step = {.size = sizeof(step)};
            status = cetta_embed_query_step(query, 4096u, &step, &result);
            if (stream && status == CETTA_OK)
                assert(step.state == CETTA_QUERY_STATE_ANSWER && step.conditional &&
                       step.delayed && step.bindings);
            cetta_embed_atom_release(step.bindings); cetta_embed_atom_release(step.delayed);
        }
    } else if (!strcmp(action, "match")) {
        size_t answers = 0u;
        status = collect_matches(space, pattern, &answers);
        if (status == CETTA_OK) assert(answers == 18u);
    }
    assert(status == CETTA_OK || (refused && (status == CETTA_OUT_OF_MEMORY || status == CETTA_ENGINE_CLOSED)));
    if (guarded || stream || parts) {
        size_t rows = cetta_embed_result_count(result);
        if (status == CETTA_OK) assert(rows == 1u);
        watching = false;
        for (size_t i = 0; i < rows; ++i) {
            cetta_atom_t *plain = NULL;
            cetta_status_t got = cetta_embed_result_get(result, i, &plain);
            if (got == CETTA_OK && plain && status == CETTA_OUT_OF_MEMORY) {
                /* An interrupted directive may retain its capacity
                 * diagnostic. It can never publish a bare success. */
                char text[512] = {0};
                size_t size;
                assert(cetta_embed_atom_format(plain, text, sizeof(text), &size) == CETTA_OK);
                if (strncmp(text, "(Error ", 7)) fprintf(stderr, "%s bare answer %s\n", action, text);
                assert(!strncmp(text, "(Error ", 7));
                cetta_embed_atom_release(plain);
            } else assert(got == CETTA_OPEN_ANSWER && !plain);
        }
        watching = true;
    }
    if ((parallel || equality) && status == CETTA_OK) {
        watching = false;
        if (parallel) check_parallel(result);
        else check_equality(result);
        watching = true;
    }
    if (!strcmp(action, "expression") && status == CETTA_OK) {
        watching = false;
        assert(cetta_embed_atom_arity(parsed) == 3u);
        for (size_t i = 0; i < 3u; ++i) {
            cetta_atom_t *child = NULL;
            int equal = 0;
            assert(cetta_embed_atom_child(parsed, i, &child) == CETTA_OK);
            assert(cetta_embed_atom_equal(child, children[i], &equal) == CETTA_OK && equal);
            cetta_embed_atom_release(child);
        }
        watching = true;
    }
    cetta_embed_query_release(query);
    cetta_embed_result_release(result); cetta_embed_atom_release(parsed);
    cetta_embed_buffer_release(buffer);
    assert(context.opened == context.closed);
    watching = false;
    bool failed = refused;
    int64_t value;
    assert(cetta_embed_atom_get_integer(kept, &value) == CETTA_OK && value == 19);
    result = NULL;
    cetta_status_t reused = cetta_embed_eval(engine, source, NULL, &result);
    assert(reused == CETTA_OK || reused == CETTA_ENGINE_CLOSED);
    if (reused == CETTA_OK) {
        if (!strcmp(action, "match")) {
            size_t answers;
            assert(collect_matches(space, pattern, &answers) == CETTA_OK && answers == 18u);
        }
        cetta_atom_t *answer = NULL;
        assert(cetta_embed_result_get(result, 0u, &answer) == CETTA_OK);
        assert(cetta_embed_atom_get_integer(answer, &value) == CETTA_OK && value == 42);
        cetta_embed_atom_release(answer);
    }
    cetta_embed_result_release(result);
    if (parallel && reused == CETTA_OK) {
        result = NULL;
        assert(run(engine, "!(hyperpose ((+ 1 2) (+ 3 4) (+ 1 2)))", &result) == CETTA_OK);
        check_parallel(result);
        cetta_embed_result_release(result);
    }
    if (equality && reused == CETTA_OK) {
        result = NULL;
        assert(run(engine, equality_query, &result) == CETTA_OK);
        check_equality(result);
        cetta_embed_result_release(result);
    }
    if (reused == CETTA_OK) {
        uint64_t after = 0u;
        assert(cetta_embed_space_count(space, &after) == CETTA_OK);
        if (!strcmp(action, "space") || !strcmp(action, "run") || !strcmp(action, "register")) {
            assert(after == before || after == before + 1u);
            if (after > before) {
                if (!strcmp(action, "space")) check_stored(space, source);
                else if (!strcmp(action, "run")) {
                    cetta_atom_t *fact = NULL;
                    assert(cetta_embed_parse(engine, "(retained 7)", 12u, &fact) == CETTA_OK);
                    check_stored(space, fact); cetta_embed_atom_release(fact);
                } else {
                    result = NULL;
                    assert(run(engine, "!(host:refusal)", &result) == CETTA_OK);
                    cetta_atom_t *answer = NULL;
                    assert(cetta_embed_result_get(result, 0u, &answer) == CETTA_OK);
                    assert(cetta_embed_atom_get_integer(answer, &value) == CETTA_OK && value == 42);
                    cetta_embed_atom_release(answer); cetta_embed_result_release(result);
                    assert(context.opened == context.closed);
                }
            }
        }
    }
    /* A fresh engine and retained pre-failure data remain independent. */
    cetta_engine_t *other = NULL;
    assert(cetta_embed_engine_new(&config, &other) == CETTA_OK);
    answer_42(other);
    cetta_embed_engine_close(other); cetta_embed_engine_release(other);
    cetta_embed_space_release(space); cetta_embed_atom_release(source);
    cetta_embed_atom_release(pattern);
    cetta_embed_atom_release(callback);
    watching = persistent && failed;
    cetta_embed_engine_close(engine);
    assert(cetta_embed_atom_get_integer(kept, &value) == CETTA_OK && value == 19);
    cetta_embed_atom_release(kept); cetta_embed_engine_release(engine);
    watching = false;
    printf("{\"calls\":%zu,\"status\":%d,\"failed\":%s,\"reused_status\":%d}\n",
        (size_t)calls, (int)status, failed ? "true" : "false", (int)reused);
    return 0;
}
