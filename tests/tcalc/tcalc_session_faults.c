/* A session whose memory runs out at one request, for each request that it makes. Up to there it answers as the
 * undisturbed one. The operation in which it happens has its answer, too, or it says that memory ran out and has then
 * added nothing: what comes after it is answered as if nobody had asked for this operation. Where the terms of the
 * session have no room any more, every further operation says so, and where a step needs more than the reserve, the
 * process ends with the message. */
#include "tcalc_cli.h"
#include "tcalc_memory.h"

#include <assert.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

void *__real_malloc(size_t);
void *__real_calloc(size_t, size_t);
void *__real_realloc(void *, size_t);

static size_t requests, refused_at = SIZE_MAX;

static bool refuse(void) { return ++requests == refused_at; }
void *__wrap_malloc(size_t bytes) { return refuse() ? NULL : __real_malloc(bytes); }
void *__wrap_calloc(size_t count, size_t bytes) { return refuse() ? NULL : __real_calloc(count, bytes); }
void *__wrap_realloc(void *old, size_t bytes) { return refuse() ? NULL : __real_realloc(old, bytes); }

static const char PROGRAM[] =
    "(budget 100000) (step one) (native-binder lam)\n"
    "(result-sort \"P\" \"Sort\") (result-sort \"T\" \"Sort\")\n"
    "(result-sort \"a\" \"P\") (result-sort \"b\" \"P\")\n"
    "(telescope \"s\" (Pi (\"P\") (x. (result (\"P\")))))\n"
    "(telescope \"p\" (Pi (\"P\") (x. (result (\"T\")))))\n"
    "(telescope \"q\" (Pi (\"P\") (x. (result (\"T\")))))\n"
    "(telescope \"all\" (Pi (Arrow (\"P\") (\"T\")) (f. (result (\"T\")))))\n"
    "(mode ok (in 0) (out) (sorts \"T\")) (family ok ok)\n"
    "(mode next (in 0) (out 1) (sorts \"P\" \"P\")) (family next next)\n"
    "(mode known (in 0) (out) (sorts \"P\"))\n"
    "(infer 0-q (($x (\"P\"))) (ok (\"p\" $x)) --- (ok (\"q\" $x)))\n"
    "(infer 1-all (($f (Arrow (\"P\") (\"T\")))) (fresh ($x (\"P\")) (ok (@apply $f $x))) --- (ok (\"all\" $f)))\n"
    "(infer 2-next --- (next (\"a\") (\"b\")))\n"
    "(infer 3-next (($x (\"P\")) ($y (\"P\"))) (next $x $y) --- (next (\"s\" $x) (\"s\" $y)))\n"
    "(infer 4-known (($x (\"P\")) ($y (\"P\"))) (read (said $x $y)) --- (known $x))\n"
    "(admit say (read (say $x)) (next $x $y) (ok (\"q\" $y)) --- (said $x $y))\n";
static const char *const OPERATIONS[] = {
    "(given every-p (sequent (context (binding @0 (\"P\"))) (ok (\"p\" @0))))",
    "(lemma every-q (derivation (inference (sequent 0 (arguments (\"p\" @0)) (context (binding @0 (\"P\")))) (line every-p @0)) (inference (sequent 0 (arguments (\"q\" @0)) (context (binding @0 (\"P\")))) 0 (parents 1))))",
    "(terms t 1 (construct \"P\") (construct \"a\") (construct \"s\" 2) (construct \"q\" 3) (name 5 1) (construct \"q\" 5) (lam 1 (construct \"q\" (bound 0 1))) (abstract 2 4) (at 8 3))",
    "(proof (ok (of t 4)) (derivation (inference (sequent 0 (arguments (of t 4)) (context)) (line every-q (of t 3)))))",
    "(ask t (next (of t 3)))",
    "(ask t (sequent (context (binding @0 (\"P\")) (given (next @0 (\"a\")))) (next (\"s\" (\"s\" @0)))))",
    "(terms t 15 (construct \"all\" 7))",
    "(lemma all-q (derivation (terms t) (contexts (context 0 (binding 5 1))) (inference (sequent 0 (arguments 6) 1) (line every-q 5)) (inference (sequent 0 (arguments 15) 0) 1 (fresh 5 1) (parents 1))))",
    "(extend (telescope \"c\" (Pi (\"P\") (x. (result (\"P\"))))) ((sequent (context (binding @0 (\"P\"))) (next (\"c\" @0) @0)) (next (\"c\" (\"b\")) (\"s\" (\"b\")))))",
    "(ask t (next (\"c\" (\"b\"))))",
    "(ask-command t (say (\"a\")))",
    "(query (known (\"a\")))",
    "(ask u (known (\"a\")))",
    "(release t 2 3)",
    "(ask t (next (\"s\" (\"a\"))))",
    "(line every-q)",
    "(line (said \"c\" 1))",
    "(fire say (\"s\" (\"a\")))",
    "(derive (known (\"s\" (\"a\"))))",
    "(given every-p (ok (\"p\" (\"a\"))))",
    "(extend (telescope \"c\" (Pi (\"P\") (x. (result (\"P\"))))) ())",
    "(lemma wrong (derivation (inference (sequent 0 (arguments (\"q\" (\"a\"))) (context)) 0)))",
    "(terms u 1 (construct \"b\") (construct \"s\" 1))",
    "(release u 1 2)",
    "(ask u (next (\"s\" (\"s\" (\"a\")))))",
};
enum { COUNT = sizeof OPERATIONS / sizeof *OPERATIONS, NOTHING_LEFT = 3 };

/* The answers to all operations but one, each with the place where the request was refused, or COUNT, and a zero byte. */
static void session(size_t left_out, FILE *out) {
    int status;
    size_t place = COUNT;
    TcalcSession *made = tcalc_session_open(PROGRAM, strlen(PROGRAM), NULL, out, out, &status);
    if (!made) return;
    if (requests >= refused_at) place = 0;
    for (size_t i = 0; i < COUNT; ++i) {
        if (i != left_out) tcalc_session_command(made, OPERATIONS[i], strlen(OPERATIONS[i]), out, out);
        if (place == COUNT && requests >= refused_at) place = i;
        fprintf(out, "%c%c", (char)('A' + place), 0);
        fflush(out);
    }
    tcalc_session_close(made);
}

typedef struct {
    char *text;
    const char *answer[COUNT];
    size_t count, place, requests;
    int status;
} Run;

/* Each run has a process of its own, since memory that is needed for a step ends it. */
static Run run(size_t left_out, size_t refused) {
    int ends[2];
    fflush(NULL);
    assert(!pipe(ends));
    pid_t child = fork();
    assert(child >= 0);
    if (!child) {
        close(ends[0]);
        dup2(ends[1], STDERR_FILENO);
        tc_out_of_memory_status(NOTHING_LEFT);
        FILE *out = fdopen(ends[1], "w");
        assert(out && !setvbuf(out, NULL, _IOLBF, BUFSIZ));
        requests = 0;
        refused_at = refused;
        session(left_out, out);
        refused_at = SIZE_MAX;
        fprintf(out, "%zu", requests);
        fclose(out);
        _exit(0);
    }
    close(ends[1]);
    Run got = {.place = COUNT};
    size_t length = 0;
    char part[4096];
    FILE *all = open_memstream(&got.text, &length);
    assert(all);
    for (ssize_t some; (some = read(ends[0], part, sizeof part)) > 0;) fwrite(part, 1, (size_t)some, all);
    fclose(all);
    close(ends[0]);
    assert(waitpid(child, &got.status, 0) == child);
    char *at = got.text;
    for (char *end; (end = memchr(at, 0, length - (size_t)(at - got.text))); at = end + 1) {
        assert(got.count < COUNT && end > at);
        got.answer[got.count++] = at;
        got.place = (size_t)(end[-1] - 'A');
        end[-1] = 0;
    }
    got.requests = strtoull(at, NULL, 10);
    return got;
}

static bool same(const Run *one, const Run *other, size_t from, size_t to) {
    for (size_t i = from; i < to; ++i) if (strcmp(one->answer[i], other->answer[i])) return false;
    return true;
}

/* What a run has come to. */
typedef enum { ANSWERED, GOES_ON, SESSION_ENDS, PROCESS_ENDS, WRONG, OUTCOMES } Outcome;

static bool says_so(const Run *got, size_t from) {
    for (size_t i = from; i < COUNT; ++i) if (!strstr(got->answer[i], "error: out of memory\n")) return false;
    return true;
}

static Outcome outcome(const Run *got, const Run *whole, const Run *without) {
    if (!WIFEXITED(got->status)) return WRONG;
    if (got->count < COUNT) {   /* the end of the process, or no session */
        const char *last = got->count ? got->answer[got->count - 1] : NULL, *rest = last ? last + strlen(last) + 2 : got->text;
        return strstr(rest, "error: out of memory\n") && same(got, whole, 0, got->count) ? PROCESS_ENDS : WRONG;
    }
    if (WEXITSTATUS(got->status)) return WRONG;
    if (same(got, whole, 0, COUNT)) return ANSWERED;
    size_t place = got->place;
    if (place == COUNT || !same(got, whole, 0, place) || !strstr(got->answer[place], "memory")) return WRONG;
    return same(got, &without[place], place + 1, COUNT) ? GOES_ON : says_so(got, place) ? SESSION_ENDS : WRONG;
}

int main(void) {
    Run whole = run(COUNT, SIZE_MAX), without[COUNT];
    assert(whole.count == COUNT && !whole.status && whole.requests);
    for (size_t i = 0; i < COUNT; ++i) without[i] = run(i, SIZE_MAX);
    size_t count[OUTCOMES] = {0};
    for (size_t refused = 1; refused <= whole.requests; ++refused) {
        Run got = run(COUNT, refused);
        Outcome came = outcome(&got, &whole, without);
        if (came == WRONG && count[WRONG] < 10) {
            printf("FAIL: request %zu of %zu refused, in operation %zu, status %x, %zu answers\n", refused, whole.requests,
                   got.place, (unsigned)got.status, got.count);
            if (!got.count) printf("  %s\n", got.text);
            for (size_t i = 0, shown = 0; i < got.count && shown < 3; ++i)
                if (strcmp(got.answer[i], whole.answer[i]) && ++shown)
                    printf("  %zu: %s     not %s", i, got.answer[i], whole.answer[i]);
        }
        ++count[came];
        free(got.text);
    }
    printf("%s: a session of %d operations with one of its %zu requests for memory refused: %zu times all is answered, "
           "%zu times one operation says it and the others are answered, %zu times the session ends, %zu times the process, "
           "%zu wrong\n", count[WRONG] ? "FAIL" : "PASS", COUNT, whole.requests, count[ANSWERED], count[GOES_ON],
           count[SESSION_ENDS], count[PROCESS_ENDS], count[WRONG]);
    for (size_t i = 0; i < COUNT; ++i) free(without[i].text);
    free(whole.text);
    return count[WRONG] != 0;
}
