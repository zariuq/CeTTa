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
 * the disk is full, ends with an error as well.
 *
 * Where the machine refuses memory, each command says what it always says, or
 * that memory ran out, and then it has changed nothing. Or the run ends there
 * with an error. The program for this adds long numbers in binary digits. The
 * table of terms keeps a computed one as one entry, but its atom in the space
 * is a list for each digit. The table needs room for these when it is made. */
#define _POSIX_C_SOURCE 200809L
#include "native/tcalc/tcalc_space.h"
#include "src/space.h"
#include "refused_requests.h"

#include <assert.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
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

static size_t changes, refused_change;

bool __real_space_add_atom_ids_batch(Space *space, const AtomId *ids, CettaCount count);
bool __wrap_space_add_atom_ids_batch(Space *space, const AtomId *ids, CettaCount count) {
    return ++changes != refused_change && __real_space_add_atom_ids_batch(space, ids, count);
}

bool __real_space_remove_atom_id(Space *space, AtomId id);
bool __wrap_space_remove_atom_id(Space *space, AtomId id) {
    return ++changes != refused_change && __real_space_remove_atom_id(space, id);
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

/* A new file for a program. */
static FILE *new_program(char *path, size_t room) {
    const char *base = getenv("TMPDIR");
    int n = snprintf(path, room, "%s/cetta-space-commands-XXXXXX", base && *base ? base : "/tmp");
    assert(n > 0 && (size_t)n < room);
    int file = mkstemp(path);
    assert(file >= 0);
    FILE *program = fdopen(file, "w");
    assert(program);
    return program;
}

/* What the program with the first COUNT commands says when the space refuses
 * this change, none for 0, with the exit status and the text of its error.
 * With FULL its answers go to this file. */
static char *run(size_t count, size_t change, const char *full, int *status, char **error) {
    char path[1024];
    FILE *program = new_program(path, sizeof path);
    fputs(declarations, program);
    for (size_t i = 0; i < count; ++i) fprintf(program, "%s\n(query facts)\n(query notes)\n", commands[i]);
    fclose(program);
    FILE *said[2] = {full ? fopen(full, "w") : tmpfile(), tmpfile()};
    int kept[2] = {dup(STDOUT_FILENO), dup(STDERR_FILENO)};
    fflush(stdout);
    for (int i = 0; i < 2; ++i)
        assert(said[i] && kept[i] >= 0 && dup2(fileno(said[i]), i ? STDERR_FILENO : STDOUT_FILENO) >= 0);
    changes = 0;
    refused_change = change;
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

static const char addition[] =
    "(binary-digits (\"Zero\") \"Even\" \"Odd\")\n"
    "(mode next (in $a) (out $b))\n"
    "(infer next-zero --- (next (\"Zero\") (\"Odd\" (\"Zero\"))))\n"
    "(infer next-even --- (next (\"Even\" $a) (\"Odd\" $a)))\n"
    "(infer next-odd (next $a $b) --- (next (\"Odd\" $a) (\"Even\" $b)))\n"
    "(mode sum (in $a $b) (out $c))\n"
    "(infer from-zero --- (sum (\"Zero\") $b $b))\n"
    "(infer even-zero --- (sum (\"Even\" $a) (\"Zero\") (\"Even\" $a)))\n"
    "(infer odd-zero --- (sum (\"Odd\" $a) (\"Zero\") (\"Odd\" $a)))\n"
    "(infer even-even (sum $a $b $c) --- (sum (\"Even\" $a) (\"Even\" $b) (\"Even\" $c)))\n"
    "(infer even-odd (sum $a $b $c) --- (sum (\"Even\" $a) (\"Odd\" $b) (\"Odd\" $c)))\n"
    "(infer odd-even (sum $a $b $c) --- (sum (\"Odd\" $a) (\"Even\" $b) (\"Odd\" $c)))\n"
    "(infer odd-odd (sum $a $b $c) (next $c $d) --- (sum (\"Odd\" $a) (\"Odd\" $b) (\"Even\" $d)))\n"
    "(compute (sum $a $b) (sum $a $b))\n"
    "(count (\"Zero\"))\n"
    "(mode counts (in) (out $x))\n"
    "(infer counts (read (count $x)) --- (counts $x))\n"
    "(admit adds (read (add $n)) (take (count $m)) (sum $m $n $k) --- (count $k))\n";
enum { DIGITS = 600, ADDITIONS = 3 };

/* Requests for memory count from the moment when the program has been read and its first atom goes to the space. */
static size_t requests, refused_at, refused_count;
static bool refuse(size_t bytes) {
    return bytes && refused_at && changes && ++requests >= refused_at && requests - refused_at < refused_count;
}

/* The program that adds a long number again and again, and asks for the sum. */
static void write_additions(FILE *program) {
    fprintf(program, "%s(query counts)\n", addition);
    for (int i = 0; i < ADDITIONS; ++i) {
        fputs("(fire add ", program);
        for (int j = 0; j < DIGITS; ++j) fputs(j % 3 ? "(\"Odd\" " : "(\"Even\" ", program);
        fputs("(\"Odd\" (\"Zero\"))", program);
        for (int j = 0; j < DIGITS; ++j) fputc(')', program);
        fputs(")\n(query counts)\n", program);
    }
    fclose(program);
}

/* How a run ends: it has done all, it has said an error, or its process has ended itself. */
enum { DONE, FAILED, ENDED };
static void end(int signal) { (void)signal; _exit(ENDED); }

/* What the program says in a process of its own, if COUNT requests for memory get nothing from this one on. REQUESTS_MADE
 * is how many there were. */
static char *run_without(const char *path, size_t at, size_t count, int *status, char **error, size_t *requests_made) {
    FILE *said[2] = {tmpfile(), tmpfile()};
    int number[2];
    assert(said[0] && said[1] && !pipe(number));
    fflush(NULL);
    pid_t child = fork();
    assert(child >= 0);
    if (!child) {
        signal(SIGABRT, end);
        for (int i = 0; i < 2; ++i) assert(dup2(fileno(said[i]), i ? STDERR_FILENO : STDOUT_FILENO) >= 0);
        changes = requests = 0;
        refused_change = 0;
        refused_count = count;
        refused_at = at;
        int failed = cetta_tcalc_space_run_file(path, NULL, NULL, NULL, SPACE_ENGINE_NATIVE);
        fflush(stdout);
        assert(write(number[1], &requests, sizeof requests) == sizeof requests);
        _exit(failed ? FAILED : DONE);
    }
    close(number[1]);
    if (read(number[0], requests_made, sizeof requests) != sizeof requests) *requests_made = 0;
    close(number[0]);
    assert(waitpid(child, status, 0) == child);
    *status = WIFEXITED(*status) ? WEXITSTATUS(*status) : -1;
    *error = text_of(said[1]);
    return text_of(said[0]);
}

/* What a query says after each number of additions, and what the next addition says then. */
typedef struct { const char *text; size_t length; } Said;
static Said right[2][ADDITIONS + 1];

static bool begins_with(const char *text, Said said) { return !strncmp(text, said.text, said.length); }

/* Whether the commands have said this. Each says what is right after the additions that are done, or that memory ran out.
 * If the run ended before its last command, the text can end in the middle. */
static bool said_by_commands(const char *text, int status) {
    static const char *const limit[2] = {"(queried counts incomplete)\n(limit memory)\n", "(fired add incomplete)\n(limit memory)\n"};
    int added = 0;
    for (int i = 0; i <= 2 * ADDITIONS; ++i) {
        Said all = right[i % 2][added], none = {limit[i % 2], strlen(limit[i % 2])};
        if (begins_with(text, all)) { text += all.length; added += i % 2; }
        else if (begins_with(text, none)) text += none.length;
        else return status != DONE && (!strncmp(all.text, text, strlen(text)) || !strncmp(none.text, text, strlen(text)));
    }
    return !*text;
}

static void check_memory(void) {
    char path[1024], *error;
    int status;
    write_additions(new_program(path, sizeof path));
    size_t all, made, runs = 0, ends[3] = {0};
    char *text = run_without(path, SIZE_MAX, 0, &status, &error, &all);
    assert(status == DONE && !*error);
    free(error);
    const char *next = text;
    for (int i = 0; i <= 2 * ADDITIONS; ++i) {
        const char *last = i % 2 ? "(fired add published)\n" : "(queried counts answered)\n", *behind = strstr(next, last);
        assert(behind);
        behind += strlen(last);
        right[i % 2][i / 2] = (Said){next, (size_t)(behind - next)};
        next = behind;
    }
    assert(!*next);
    for (size_t at = 1; at <= all; ++at)
        for (size_t w = 0; w < 3; ++w, ++runs) {
            size_t count = (const size_t[]){1, 2, SIZE_MAX}[w];
            char *said = run_without(path, at, count, &status, &error, &made);
            if (status < 0 || !said_by_commands(said, status) || (status == DONE ? *error : !strstr(error, "memory"))) {
                fprintf(stderr, "FAIL: requests %zu of %zu and %zu more refused; status %d\n%s%s", at, all, count - 1, status, said, error);
                exit(1);
            }
            ++ends[status];
            free(said);
            free(error);
        }
    unlink(path);
    free(text);
    printf("PASS: commands on a space without memory (%zu runs: %zu to the end, %zu with an error, %zu ended the process)\n",
           runs, ends[DONE], ends[FAILED], ends[ENDED]);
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
    check_memory();
    return 0;
}
