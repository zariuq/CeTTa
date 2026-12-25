/* Commands on a CeTTa space that refuses a change.
 *
 * A command takes atoms from the space and puts others there, one after the
 * other. When the space refuses one of these changes, the run ends with the
 * error that memory ran out. It has said what the commands before this one
 * say, and nothing of this one.
 *
 * The program runs once for each change that it makes, and that change is
 * refused. Link with --wrap=space_add_atom_ids_batch and
 * --wrap=space_remove_atom_id. A run whose answers cannot be written, since
 * the disk is full, ends with an error as well. */
#define _POSIX_C_SOURCE 200809L
#include "native/tcalc/tcalc_space.h"
#include "src/space.h"

#include <assert.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static const char declarations[] =
    "(fact a) (fact b) (fact a) (note c) (fact (pair a b))\n"
    "(mode facts (in) (out $x))\n"
    "(mode notes (in) (out $x))\n"
    "(infer facts (read (fact $x)) --- (facts $x))\n"
    "(infer notes (read (note $x)) --- (notes $x))\n"
    "(admit adds (read (add $x)) --- (fact $x))\n"
    "(admit drops (read (drop $x)) (take (fact $x)) --- (note $x))\n"
    "(admit turns (read (turn $x $y)) (take (fact $x)) (take (note $y)) --- (fact $y) (note $x))\n"
    "(admit joins (read (join $x $y)) (take (fact $x)) (take (fact $y)) --- (fact (pair $x $y)))\n"
    "(query facts)\n";
static const char *const commands[] = {
    "(fire add d)", "(fire drop b)", "(fire turn a c)", "(fire add b)", "(fire join a b)",
    "(fire join (pair a b) d)", "(fire turn c a)", "(fire add b)", "(fire drop b)"};
enum { COMMANDS = sizeof commands / sizeof *commands };

static size_t changes, refused;

bool __real_space_add_atom_ids_batch(Space *space, const AtomId *ids, CettaCount count);
bool __wrap_space_add_atom_ids_batch(Space *space, const AtomId *ids, CettaCount count) {
    return ++changes != refused && __real_space_add_atom_ids_batch(space, ids, count);
}

bool __real_space_remove_atom_id(Space *space, AtomId id);
bool __wrap_space_remove_atom_id(Space *space, AtomId id) {
    return ++changes != refused && __real_space_remove_atom_id(space, id);
}

static char *text_of(FILE *file) {
    assert(!fseek(file, 0, SEEK_END));
    long length = ftell(file);
    assert(length >= 0);
    rewind(file);
    char *text = malloc((size_t)length + 1);
    assert(text && fread(text, 1, (size_t)length, file) == (size_t)length);
    text[length] = 0;
    fclose(file);
    return text;
}

/* What the program with the first COUNT commands says when the space refuses
 * this change, none for 0, with the exit status and the text of its error.
 * With FULL its answers go to this file. */
static char *run(size_t count, size_t refuse, const char *full, int *status, char **error) {
    const char *base = getenv("TMPDIR");
    char path[1024];
    int n = snprintf(path, sizeof path, "%s/cetta-space-commands-XXXXXX", base && *base ? base : "/tmp");
    assert(n > 0 && (size_t)n < sizeof path);
    int file = mkstemp(path);
    assert(file >= 0);
    FILE *program = fdopen(file, "w");
    assert(program);
    fputs(declarations, program);
    for (size_t i = 0; i < count; ++i) fprintf(program, "%s\n(query facts)\n(query notes)\n", commands[i]);
    fclose(program);
    FILE *said[2] = {full ? fopen(full, "w") : tmpfile(), tmpfile()};
    int kept[2] = {dup(STDOUT_FILENO), dup(STDERR_FILENO)};
    fflush(stdout);
    for (int i = 0; i < 2; ++i)
        assert(said[i] && kept[i] >= 0 && dup2(fileno(said[i]), i ? STDERR_FILENO : STDOUT_FILENO) >= 0);
    changes = 0;
    refused = refuse;
    *status = cetta_tcalc_space_run_file(path, NULL, NULL, NULL, SPACE_ENGINE_NATIVE);
    fflush(stdout);
    clearerr(stdout);
    for (int i = 0; i < 2; ++i) {
        assert(dup2(kept[i], i ? STDERR_FILENO : STDOUT_FILENO) >= 0);
        close(kept[i]);
    }
    unlink(path);
    *error = text_of(said[1]);
    if (!full) return text_of(said[0]);
    fclose(said[0]);
    return NULL;
}

int main(void) {
    char *text[COMMANDS + 1], *error;
    size_t made[COMMANDS + 1], runs = 0;
    int status;
    for (size_t i = 0; i <= COMMANDS; ++i) {
        text[i] = run(i, 0, NULL, &status, &error);
        made[i] = changes;
        assert(!status && !*error && made[i] > (i ? made[i - 1] : 0) && (!i || strlen(text[i]) > strlen(text[i - 1])));
        free(error);
    }
    for (size_t at = 1, i = 0; at <= made[COMMANDS]; ++at, ++runs) {
        if (at > made[i]) ++i;
        const char *expected = at <= made[0] ? "" : text[i - 1];
        char *said = run(COMMANDS, at, NULL, &status, &error);
        if (strcmp(said, expected) || status != 1 || strcmp(error, "error: out of memory\n") || changes != at) {
            fprintf(stderr, "FAIL: change %zu refused, then %zu more; status %d\n%s%s--- expected\n%s", at, changes - at,
                    status, said, error, expected);
            return 1;
        }
        free(said);
        free(error);
    }
    for (size_t i = 0; i <= COMMANDS; ++i) free(text[i]);
    if (!access("/dev/full", W_OK)) {
        run(COMMANDS, 0, "/dev/full", &status, &error);
        assert(status == 1 && !strcmp(error, "error: cannot write the answers\n"));
        free(error);
    }
    printf("PASS: a run ends where its space refuses a change (%zu runs)\n", runs);
    return 0;
}
