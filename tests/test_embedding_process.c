/* A program in an engine may not change what the whole process shares, unless the host
 * of the engine allows it: the directory, the environment, signals and the descriptors. */
#define _POSIX_C_SOURCE 200809L
#include "cetta_embed.h"
#ifdef NDEBUG
#undef NDEBUG
#endif
#include <assert.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

/* The text of the answers of a Prolog goal: what it gives, or its formal error. */
static void ask(cetta_engine_t *engine, const char *goal, const char *shown, char *text, size_t room) {
    char source[1024];
    snprintf(source, sizeof(source),
             "(let $db (prolog:open swi) (prolog:query $db (quote (catch (, %s (= $r %s)) "
             "(error $r $c) true)) (quote $r)))", goal, shown);
    cetta_atom_t *atom = NULL, *answer = NULL;
    cetta_result_t *result = NULL;
    assert(cetta_embed_parse(engine, source, strlen(source), &atom) == CETTA_OK);
    assert(cetta_embed_eval(engine, atom, NULL, &result) == CETTA_OK);
    assert(cetta_embed_result_count(result) == 1u);
    assert(cetta_embed_result_get(result, 0u, &answer) == CETTA_OK);
    size_t required;
    assert(cetta_embed_atom_format(answer, text, room, &required) == CETTA_OK);
    cetta_embed_atom_release(answer);
    cetta_embed_result_release(result);
    cetta_embed_atom_release(atom);
}
static void expect(cetta_engine_t *engine, const char *goal, const char *shown, const char *want) {
    char text[1024], only[1024];
    ask(engine, goal, shown, text, sizeof(text));
    snprintf(only, sizeof(only), "(%s)", want);
    if (strcmp(text, only)) {
        fprintf(stderr, "%s gives %s, not %s\n", goal, text, want);
        exit(1);
    }
}
static void directory(char *here, size_t room) {
    assert(getcwd(here, room));
}

int main(void) {
    char before[4096], now[4096];
    directory(before, sizeof(before));
    unsetenv("CETTA_PROCESS_TEST");
    cetta_engine_config_t config = {sizeof(config), CETTA_EMBED_ABI_VERSION, "he", "extended", NULL};
    cetta_engine_t *engine = NULL;
    cetta_result_t *result = NULL;
    assert(cetta_embed_engine_new(&config, &engine) == CETTA_OK);
    const char *import = "!(import! &self lib_prolog)";
    assert(cetta_embed_run(engine, import, strlen(import), NULL, &result) == CETTA_OK);
    cetta_embed_result_release(result);

    expect(engine, "(chdir /)", "done", "(permission_error chdir directory /)");
    expect(engine, "(setenv CETTA_PROCESS_TEST 1)", "done",
           "(permission_error setenv variable CETTA_PROCESS_TEST)");
    expect(engine, "(on_signal usr1 $o ignore)", "$o", "(permission_error on_signal signal usr1)");
    expect(engine, "(set_system_IO user_input user_error user_error)", "done",
           "(permission_error set_system_IO stream user_input)");
    /* What only looks at them is no change. */
    expect(engine, "(on_signal usr1 $o $o)", "$o", "default");
    directory(now, sizeof(now));
    assert(!strcmp(before, now) && !getenv("CETTA_PROCESS_TEST"));

    assert(cetta_embed_engine_allow_process_changes(engine, 1) == CETTA_OK);
    expect(engine, "(chdir /)", "done", "done");
    directory(now, sizeof(now));
    assert(!strcmp(now, "/"));
    assert(!chdir(before));
    expect(engine, "(setenv CETTA_PROCESS_TEST 1)", "done", "done");
    assert(getenv("CETTA_PROCESS_TEST"));
    /* A signal is the host's again when the session that wanted it has ended. */
    expect(engine, "(on_signal usr1 $o ignore)", "$o", "default");

    assert(cetta_embed_engine_allow_process_changes(engine, 0) == CETTA_OK);
    expect(engine, "(unsetenv CETTA_PROCESS_TEST)", "done",
           "(permission_error unsetenv variable CETTA_PROCESS_TEST)");
    assert(getenv("CETTA_PROCESS_TEST"));
    assert(cetta_embed_engine_allow_process_changes(NULL, 1) == CETTA_INVALID_ARGUMENT);
    cetta_embed_engine_release(engine);
    puts("PASS: an engine changes its host's process only when it may");
    return 0;
}
