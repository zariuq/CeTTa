/* What a MeTTa program gives the calculus as atoms goes there as a text, and the answers come back as one. A long text
 * grows while it is written. If the machine has no memory for that, then memory ran out: a text that lacks a part would
 * be another program, another question or another proof, or a shorter list of answers.
 *
 * Each long request for memory is refused once here, whoever makes it, the C library as well: alone, with some of the next
 * long ones, and with all of them. Every time the answer is the right one, or it says that memory ran out. Then the session
 * is as it was before, and the same operation has its right answer as soon as there is memory. */
#define _POSIX_C_SOURCE 200809L
#include "native/tcalc/tcalc_cetta_module.h"
#include "src/atom.h"
#include "src/call_outcome.h"
#include "src/parser.h"
#include "src/symbol.h"
#include "refused_requests.h"

#include <assert.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

/* A long request is one for more bytes than LONG. Each text here has more. */
enum { LONG = 1 << 13, PARTS = 700, STEPS = 150, MOST = 1 << 22 };

static size_t requests, refused_at = SIZE_MAX, refused_count;
static bool refuse(size_t bytes) {
    return bytes > LONG && ++requests >= refused_at && requests - refused_at < refused_count;
}

static Arena arena;
static Atom *session;
static char text[1 << 18];
static size_t length;

#define ADD(...) \
    (length += (size_t)snprintf(text + length, sizeof text - length, __VA_ARGS__), assert(length < sizeof text))

/* The atom that has been added up. */
static Atom *atom(void) {
    size_t position = 0;
    Atom *made = parse_sexpr(&arena, text, &position);
    assert(made && position == length);
    length = 0;
    return made;
}

static Atom *atom_of(const char *whole) {
    ADD("%s", whole);
    return atom();
}

static void add_row(void) {
    ADD("(row");
    for (unsigned i = 0; i < PARTS; ++i) ADD(" item-number-%06u", i);
    ADD(")");
}

static Atom *row(const char *before, const char *behind) {
    ADD("%s", before);
    add_row();
    ADD("%s", behind);
    return atom();
}

static void add_links(void) {
    for (unsigned i = 0; i < PARTS; ++i) ADD(" (link place-%06u place-%06u)", i, i + 1);
}

/* A way leads link by link from the first place to the last one, so none of them can be left out. */
static Atom *program(void) {
    ADD("((budget 100000) (mode next (in $a) (out $b)) (mode reach (in $a) (out $b)) (mode same (in $a) (out $b))"
        " (infer 0-next (read (link $x $y)) --- (next $x $y)) (infer 1-here --- (reach $x $x))"
        " (infer 2-further (next $x $y) (reach $y $z) --- (reach $x $z)) (infer 3-same --- (same $x $x))"
        " (admit adds (read (add $x)) --- (added $x))");
    add_links();
    ADD(")");
    return atom();
}

static Atom *way(unsigned steps) {
    ADD("(reach place-%06u place-%06u)", 0, steps);
    return atom();
}

static Atom *proof(void) {
    ADD("(derivation (inference (sequent 1 (arguments place-%06u) (arguments place-%06u) (context)) 1)", STEPS, STEPS);
    for (unsigned i = STEPS, line = 1; i--; line += 2)
        ADD(" (inference (sequent 0 (arguments place-%06u) (arguments place-%06u) (context)) 0)"
            " (inference (sequent 1 (arguments place-%06u) (arguments place-%06u) (context)) 2 (parents %u %u))",
            i, i + 1, i, STEPS, line + 1, line);
    ADD(")");
    return atom();
}

/* An operation of the module. The session stands where an argument is NULL. */
typedef struct { const char *name; uint32_t count; Atom *args[4]; } Operation;

static Atom *call(Operation op) {
    char name[64];
    snprintf(name, sizeof name, "__cetta_lib_tcalc_%s", op.name);
    for (uint32_t i = 0; i < op.count; ++i) if (!op.args[i]) op.args[i] = session;
    CettaCallOutcome outcome;
    bool known = cetta_tcalc_module_call(NULL, NULL, &arena, atom_symbol(&arena, name), op.args, op.count, &outcome);
    assert(known && cetta_call_outcome_shape_valid(outcome) && outcome.term);
    return outcome.term;
}

static void end(int signal) { (void)signal; _exit(EXIT_FAILURE); }

/* What the processes say, line by line: the answer to an operation, and what the second one says then. If the answer is
 * an error, the same operation is asked again behind that, now with memory for everything, and then the second one. */
enum { ANSWER, THEN, AGAIN, THEN_AGAIN, LINES };
typedef struct { char *line[LINES]; size_t requests; bool ended; } Run;

static bool failed(const char *answer) { return !strncmp(answer, "(Error ", 7); }

/* Each run has a process of its own, since its end is one way to say that memory ran out. */
static Run run(Operation op, Operation then, size_t at, size_t count) {
    int ends[2];
    fflush(NULL);
    assert(!pipe(ends));
    pid_t child = fork();
    assert(child >= 0);
    if (!child) {
        signal(SIGABRT, end);
        close(ends[0]);
        dup2(ends[1], STDERR_FILENO);
        FILE *out = fdopen(ends[1], "w");
        assert(out);
        requests = 0;
        refused_at = at;
        refused_count = count;
        Atom *answer = call(op);
        refused_at = SIZE_MAX;
        size_t made = requests;
        for (int time = 0; time < 2; ++time) {
            bool opened = !strcmp(op.name, "open") && !atom_is_error(answer);
            if (opened) session = answer;
            atom_print(answer, out);
            fputc('\n', out);
            atom_print(call(then), out);
            fputc('\n', out);
            if (!atom_is_error(answer)) break;
            if (!time) answer = call(op);
        }
        fprintf(out, "%zu", made);
        fclose(out);
        _exit(0);
    }
    close(ends[1]);
    char *text = malloc(MOST);
    assert(text);
    size_t so_far = 0;
    for (ssize_t some; (some = read(ends[0], text + so_far, MOST - 1 - so_far)) > 0;) so_far += (size_t)some;
    assert(so_far < MOST - 1);
    text[so_far] = 0;
    close(ends[0]);
    int status;
    assert(waitpid(child, &status, 0) == child);
    Run got = {.ended = status != 0};
    char *next = text;
    for (size_t i = 0; i < LINES; ++i) {
        char *behind = strchr(next, '\n');
        got.line[i] = next;
        if (!behind) break;
        *behind = 0;
        next = behind + 1;
    }
    got.requests = strtoul(next, NULL, 10);
    return got;
}

static bool of_memory(const char *answer) { return failed(answer) && strstr(answer, "memory"); }

/* Whether all is as it was before the operation, and it has its right answer the second time. A session whose terms have
 * no room any more says that to everything for which it needs one. */
static bool ran_out(const Run *got, const Run *right, const char *before) {
    if (got->ended) return strstr(got->line[ANSWER], "out of memory") != NULL;
    if (!of_memory(got->line[ANSWER])) return false;
    bool as_before = before && !strcmp(got->line[THEN], before);
    if (of_memory(got->line[AGAIN]))
        return of_memory(got->line[THEN_AGAIN]) || (as_before && !strcmp(got->line[THEN_AGAIN], before));
    return (!before || as_before) && !strcmp(got->line[AGAIN], right->line[ANSWER]) &&
           !strcmp(got->line[THEN_AGAIN], right->line[THEN]);
}

int main(void) {
    static SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    arena_init(&arena);
    Atom *none = atom_string(&arena, ""), *whole = program(), *t = atom_of("t"), *label = row("", "");
    ADD("((step one)");
    add_links();
    add_row();
    ADD(" (transform turn (take (link place-000000 $x)) (make (turned $x))))");
    Atom *race = atom();
    Operation open = {"open", 2, {whole, none}}, facts = {"facts", 1, {NULL}}, asks = {"ask", 3, {NULL, t, way(PARTS)}},
              line = {"line", 2, {NULL, label}};
    session = call(open);
    struct { Operation first, then; } operations[] = {
        {open, asks},
        {{"ask", 3, {NULL, t, row("(same ", ")")}}, facts},
        {{"ask", 3, {NULL, t, atom_of("(reach place-000000)")}}, facts},
        {{"prove", 3, {NULL, way(STEPS), proof()}}, facts},
        {{"given", 3, {NULL, label, row("(same ", " end)")}}, line},
        {{"command", 2, {NULL, row("(fire add ", ")")}}, facts},
        {{"fire", 3, {NULL, t, row("(add ", ")")}}, facts},
        {facts, facts},
        {{"outcomes", 2, {race, none}}, facts},
    };
    size_t runs = 0, all = 0, wrong = 0;
    for (size_t i = 0; i < sizeof operations / sizeof *operations; ++i) {
        Operation first = operations[i].first, then = operations[i].then;
        bool opens = !strcmp(first.name, "open");
        Run right = run(first, then, SIZE_MAX, 0), before = run(then, then, SIZE_MAX, 0);
        assert(!right.ended && !before.ended && !failed(right.line[ANSWER]) && !failed(before.line[ANSWER]));
        for (size_t at = 1; at <= right.requests; ++at)
            for (size_t w = 0; w < 4; ++w, ++runs) {
                Run got = run(first, then, at, (const size_t[]){1, 2, 5, SIZE_MAX}[w]);
                bool same = !got.ended && !strcmp(got.line[ANSWER], right.line[ANSWER]) &&
                            !strcmp(got.line[THEN], right.line[THEN]);
                all += same;
                if (!same && !ran_out(&got, &right, opens ? NULL : before.line[ANSWER]) && ++wrong <= 5) {
                    printf("FAIL: %s, long request %zu of %zu refused:\n", first.name, at, right.requests);
                    for (size_t j = 0; j < LINES && got.line[j]; ++j) {
                        size_t length = strlen(got.line[j]);
                        printf("  %.60s .. %s\n", got.line[j], got.line[j] + (length > 100 ? length - 100 : 0));
                    }
                }
                free(got.line[ANSWER]);
            }
        free(right.line[ANSWER]);
        free(before.line[ANSWER]);
    }
    printf("%s: long texts between MeTTa and the calculus, %zu runs with refused requests, %zu with the right answer, "
           "%zu wrong\n", wrong ? "FAIL" : "PASS", runs, all, wrong);
    return wrong != 0;
}
