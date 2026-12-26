/* A session whose memory runs out at one request, for each request that it makes, and at some requests behind each
 * other, from each one on. An operation in which it happens has its answer, too, or it says that memory ran out and
 * has then added nothing: all others are answered as if nobody had asked for this one. If it is asked again at once,
 * now with memory, it is answered as in a session that never lacked any, and so are all others: what a session makes
 * ready when it is needed is never left half made. Where the terms of the session have no room any more, every further
 * operation says so, and where a step needs more than the reserve, the process ends with the message. The session drops
 * the terms that it does not need any more before each operation, and while a question is open: all of them, or it has a
 * little room for them. In the last example it keeps them, and with them what it has found for its questions. */
#include "tcalc_cli.h"
#include "tcalc_memory.h"
#include "refused_requests.h"

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

static size_t requests, refused_at = SIZE_MAX, refused_count = 1;

static bool refuse(size_t bytes) { return bytes && ++requests >= refused_at && requests - refused_at < refused_count; }

/* A lemma of the program itself, terms and tables of them, lines, and derivations that cite them. */
static const char LINES[] =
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
    "(lemma further (context (binding @0 (\"P\")) (given (next @0 (\"a\")))) (derivation (assumption"
    " (sequent 1 (arguments @0) (arguments (\"a\")) (context (binding @0 (\"P\")) (given (next @0 (\"a\"))))) 2)"
    " (inference (sequent 1 (arguments (\"s\" @0)) (arguments (\"s\" (\"a\")))"
    " (context (binding @0 (\"P\")) (given (next @0 (\"a\"))))) 3 (parents 1))))\n"
    "(mode calls (in 0) (out) (sorts \"P\"))\n"   /* the equation goes to the queue, so each premise is asked by a call of its own */
    "(infer 5-calls (($x (\"P\")) ($y (\"P\")) ($z (\"P\"))) (= $y $z) (= $y $x) (= $z $x) (calls $y) --- (calls $x))\n"
    "(infer 6-calls --- (calls (\"a\")))\n"
    "(infer 7-calls (($x (\"P\")) ($y (\"P\"))) (next (\"s\" (\"s\" $x)) $y) (calls $x) --- (calls (\"s\" $x)))\n"
    "(admit say (read (say $x)) (next $x $y) (ok (\"q\" $y)) --- (said $x $y))\n";
static const char *const ON_LINES[] = {
    "(ask first (next (\"a\")))",
    "(release first 1)",
    "(refusals why (ok (\"all\" (x. (\"q\" x)))))",
    "(given every-p (sequent (context (binding @0 (\"P\"))) (ok (\"p\" @0))))",
    "(lemma every-q (derivation (inference (sequent 0 (arguments (\"p\" @0)) (context (binding @0 (\"P\")))) (line every-p @0)) (inference (sequent 0 (arguments (\"q\" @0)) (context (binding @0 (\"P\")))) 0 (parents 1))))",
    "(terms t 1 (construct \"P\") (construct \"a\") (construct \"s\" 2) (construct \"q\" 3) (name 5 1) (construct \"q\" 5) (lam 1 (construct \"q\" (bound 0 1))) (abstract 2 4) (at 8 3))",
    "(proof (ok (of t 4)) (derivation (inference (sequent 0 (arguments (of t 4)) (context)) (line every-q (of t 3)))))",
    "(ask t (next (of t 3)))",
    "(ask t (sequent (context (binding @0 (\"P\")) (given (next @0 (\"a\")))) (next (\"s\" (\"s\" @0)))))",
    "(terms t 15 (construct \"all\" 7))",
    "(lemma all-q (derivation (terms t) (contexts (context 0 (binding 5 1))) (inference (sequent 0 (arguments 6) 1) (line every-q 5)) (inference (sequent 0 (arguments 15) 0) 1 (fresh 5 1) (parents 1))))",
    "(given for-all (sequent (context (binding @0 (Arrow (\"P\") (\"T\"))) (given (sequent (context (binding @1 (\"P\"))) (ok (@apply @0 @1))))) (ok (\"all\" @0))))",
    "(lemma all-p (derivation (inference (sequent 0 (arguments (\"p\" @0)) (context (binding @0 (\"P\")))) (line every-p @0)) (inference (sequent 0 (arguments (\"all\" (x. (\"p\" x)))) (context)) (line for-all (x. (\"p\" x))) (fresh 0 1) (parents 1))))",
    "(lemma at-b (derivation (contexts (context 0 (binding @0 (Arrow (\"P\") (\"T\"))) (given (next (\"a\") (\"b\"))) (given (sequent (context (binding @1 (\"P\")) (given (next (\"a\") @1))) (ok (@apply @0 @1)))))) (assumption (sequent 1 (arguments (\"a\")) (arguments (\"b\")) 1) 2) (inference (sequent 0 (arguments (@apply @0 (\"b\"))) 1) (hypothesis 3 (\"b\")) (parents 1))))",
    "(proof (ok (\"q\" (\"b\"))) (derivation (inference (sequent 1 (arguments (\"a\")) (arguments (\"b\")) (context)) 2) (inference (sequent 0 (arguments (\"p\" @0)) (context (binding @0 (\"P\")))) (line every-p @0)) (inference (sequent 0 (arguments (\"q\" @0)) (context (binding @0 (\"P\")))) 0 (parents 2)) (inference (sequent 0 (arguments (\"q\" (\"b\"))) (context)) (line at-b (x. (\"q\" x))) (fresh 0 1) (parents 1 3))))",
    "(line at-b)",
    "(extend (telescope \"c\" (Pi (\"P\") (x. (result (\"P\"))))) ((sequent (context (binding @0 (\"P\"))) (next (\"c\" @0) @0)) (next (\"c\" (\"b\")) (\"s\" (\"b\")))))",
    "(ask t (next (\"c\" (\"b\"))))",
    "(ask-command t (say (\"a\")))",
    "(query (known (\"a\")))",
    "(ask-command t (say (\"s\" (\"s\" (\"s\" (\"s\" (\"s\" (\"s\" (\"s\" (\"s\" (\"s\" (\"s\" (\"s\" (\"s\" (\"c\" (\"s\" (\"a\")))))))))))))))))",
    "(query (known (\"s\" (\"s\" (\"s\" (\"s\" (\"s\" (\"s\" (\"s\" (\"s\" (\"s\" (\"s\" (\"s\" (\"s\" (\"c\" (\"s\" (\"a\")))))))))))))))))",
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
    "(ask u (calls (\"s\" (\"s\" (\"s\" (\"s\" (\"a\")))))))",
    "(refusals why (calls (\"s\" (\"s\" (\"s\" (\"s\" (\"b\")))))))",
};

/* What questions make ready: numbers in digits, a judgment that is computed, collections, absences, several inferences for
 * one judgment, and the atoms of a store that changes. */
static const char NUMBERS[] =
    "(budget 100000) (step one) (native-binder lam) (binary-digits (\"Zero\") \"Even\" \"Odd\") (object-signature)\n"
    "(telescope \"Zero\" (result \"Digits\"))\n"
    "(telescope \"Even\" (Pi \"Digits\" (n. (result \"Digits\"))))\n"
    "(telescope \"Odd\" (Pi \"Digits\" (n. (result \"Digits\"))))\n"
    "(result-sort both Bag) (collection both bag (rest (HashBag \"Digits\")) (sort Bag))\n"
    "(mode next (in 0) (out 1) (sorts \"Digits\" \"Digits\"))\n"
    "(infer next-zero --- (next (\"Zero\") (\"Odd\" (\"Zero\"))))\n"
    "(infer next-even --- (next (\"Even\" $n) (\"Odd\" $n)))\n"
    "(infer next-odd (next $n $m) --- (next (\"Odd\" $n) (\"Even\" $m)))\n"
    "(mode sum (in 0 1) (out 2) (sorts \"Digits\" \"Digits\" \"Digits\"))\n"
    "(infer zero-and --- (sum (\"Zero\") $b $b))\n"
    "(infer even-and-zero --- (sum (\"Even\" $a) (\"Zero\") (\"Even\" $a)))\n"
    "(infer odd-and-zero --- (sum (\"Odd\" $a) (\"Zero\") (\"Odd\" $a)))\n"
    "(infer even-even (sum $a $b $c) --- (sum (\"Even\" $a) (\"Even\" $b) (\"Even\" $c)))\n"
    "(infer even-odd (sum $a $b $c) --- (sum (\"Even\" $a) (\"Odd\" $b) (\"Odd\" $c)))\n"
    "(infer odd-even (sum $a $b $c) --- (sum (\"Odd\" $a) (\"Even\" $b) (\"Odd\" $c)))\n"
    "(infer odd-odd (sum $a $b $c) (next $c $d) --- (sum (\"Odd\" $a) (\"Odd\" $b) (\"Even\" $d)))\n"
    "(compute (next $a) (next $a))\n"
    "(mode same (in 0 1) (out) (sorts \"Digits\" \"Digits\"))\n"
    "(infer same --- (same $n $n))\n"
    "(mode other (in 0 1) (out) (sorts \"Digits\" \"Digits\"))\n"
    "(infer other (absent (same $n $m)) --- (other $n $m))\n"
    "(mode full (in 0) (out) (sorts Bag))\n"
    "(infer two --- (full (both (\"Zero\") (\"Odd\" (\"Zero\")))))\n"
    "(infer three (($x \"Digits\")) (other $x (\"Zero\")) --- (full (both $x $x (\"Zero\"))))\n"
    "(mode held (in 0) (out 1) (sorts \"Digits\" \"Digits\"))\n"
    "(infer held (($x \"Digits\") ($y \"Digits\")) (read (pair $x $y)) --- (held $x $y))\n"
    "(admit put (read (put $x)) (absent (held $x $_)) (sum $x $x $y) --- (pair $x $y))\n"
    "(pair (\"Zero\") (\"Zero\")) (pair (\"Zero\") (\"Odd\" (\"Zero\")))\n";
#define THREE "(\"Odd\" (\"Odd\" (\"Zero\")))"
#define SIX "(\"Even\" " THREE ")"
static const char *const ON_NUMBERS[] = {
    "(query next " THREE ")",
    "(query sum " SIX " " THREE ")",
    "(ask n (sum " THREE " " SIX "))",
    "(ask n (other " SIX " " THREE "))",
    "(query (other " SIX " " SIX "))",
    "(ask n (sequent (context (binding @0 \"Digits\")) (sum (\"Even\" @0) (\"Odd\" (\"Zero\")))))",
    "(ask n (sequent (context (binding @0 \"Digits\")) (next (\"Even\" @0))))",
    "(query (full (both (\"Odd\" (\"Zero\")) (\"Zero\"))))",
    "(query (full (both " SIX " (\"Zero\") " SIX ")))",
    "(query (full (both (\"Zero\") (\"Zero\"))))",
    "(query held (\"Zero\"))",
    "(query held " THREE ")",
    "(ask-command n (put " THREE "))",
    "(query held " THREE ")",
    "(ask-command n (put " THREE "))",
    "(derive (held " THREE " " SIX "))",
    "(derive (sum " THREE " " THREE " " SIX "))",
    "(derive (full (both (\"Odd\" (\"Zero\")) (\"Zero\"))) (proofs 3))",
    "(ask n (held " THREE "))",
    "(ask n (sum " THREE " " SIX "))",
};

/* Questions that are asked again when a line, an atom or a constructor has come for them. */
static const char QUESTIONS[] =
    "(budget 100000) (step one)\n"
    "(result-sort \"P\" \"Sort\") (result-sort \"a\" \"P\") (result-sort \"b\" \"P\")\n"
    "(telescope \"s\" (Pi (\"P\") (x. (result (\"P\")))))\n"
    "(mode next (in 0) (out 1) (sorts \"P\" \"P\")) (family next next)\n"
    "(mode far (in 0) (out) (sorts \"P\"))\n"
    "(mode held (in 0) (out 1) (sorts \"P\" \"P\"))\n"
    "(infer 0-next --- (next (\"a\") (\"b\")))\n"
    "(infer 1-next (($x (\"P\")) ($y (\"P\"))) (next $x $y) --- (next (\"s\" $x) (\"s\" $y)))\n"
    "(infer 2-far (($x (\"P\")) ($y (\"P\")) ($z (\"P\"))) (next $x $y) (next $y $z) --- (far $x))\n"
    "(infer 3-held (($x (\"P\")) ($y (\"P\"))) (read (pair $x $y)) --- (held $x $y))\n"
    "(admit put (read (put $x)) (next $x $y) --- (pair $x $y))\n"
    "(pair (\"b\") (\"c\"))\n";
static const char *const ON_QUESTIONS[] = {
    "(ask t (far (\"s\" (\"a\"))))",
    "(ask t (sequent (context (binding @0 (\"P\")) (given (next @0 (\"b\")))) (far (\"s\" (\"s\" @0)))))",
    "(given b-next (next (\"b\") (\"a\")))",
    "(ask t (far (\"s\" (\"a\"))))",
    "(ask t (sequent (context (binding @0 (\"P\")) (given (next @0 (\"b\")))) (far (\"s\" (\"s\" @0)))))",
    "(ask t (held (\"s\" (\"b\"))))",
    "(ask-command t (put (\"s\" (\"b\"))))",
    "(ask t (held (\"s\" (\"b\"))))",
    "(ask t (held (\"b\")))",
    "(extend (telescope \"c\" (result (\"P\"))) ())",
    "(ask t (held (\"b\")))",
};

/* A question that is answered in the plain order, after several tries with more and more units, and questions that a circle
 * holds together. */
static const char ORDERS[] =
    "(budget 100000) (step one) (native-binder lam)\n"
    "(mode up (in $x) (first)) (mode down (in $x) (first))\n"
    "(infer up (up (\"s\" $x)) --- (up $x))\n"
    "(infer down (down $x) --- (down (\"s\" $x)))\n"
    "(infer down-end --- (down (\"z\")))\n"
    "(mode spread (in $x) (first (spread-up 1)))\n"
    "(infer spread-up (up (\"a\" $x)) --- (spread $x))\n"
    "(infer spread-on (spread (\"t\" $x)) --- (spread $x))\n"
    "(mode goal (in $x) (first (goal-down 1)))\n"
    "(infer goal-down (down $x) --- (goal $x))\n"
    "(infer goal-spread (spread $x) --- (goal $x))\n"
    "(mode first (in $x)) (mode second (in $x)) (mode third (in $x))\n"
    "(infer first-by-second (second $x) --- (first $x))\n"
    "(infer first-by-third (third $x) --- (first $x))\n"
    "(infer first-yes --- (first (\"yes\")))\n"
    "(infer second-by-first (first $x) --- (second $x))\n"
    "(infer third-by-second (second $x) --- (third $x))\n";
#define SIX_MORE(end) "(\"s\" (\"s\" (\"s\" (\"s\" (\"s\" (\"s\" " end "))))))"
static const char *const ON_ORDERS[] = {
    "(ask t (goal " SIX_MORE(SIX_MORE("(\"z\")")) "))",
    "(ask t (third (\"yes\")))",
    "(ask t (goal " SIX_MORE(SIX_MORE(SIX_MORE("(\"z\")"))) "))",
    "(ask t (first (\"no\")))",
    "(ask t (second (\"no\")))",
};

/* With the second room of the first two a question remembers a sample of what it drops. */
typedef struct { const char *program, *const *operations; size_t count; const char *rooms[2]; } Example;
static const Example EXAMPLES[] = {{LINES, ON_LINES, sizeof ON_LINES / sizeof *ON_LINES, {"0", "200"}},
                                   {NUMBERS, ON_NUMBERS, sizeof ON_NUMBERS / sizeof *ON_NUMBERS, {"0", "200"}},
                                   {ORDERS, ON_ORDERS, sizeof ON_ORDERS / sizeof *ON_ORDERS, {"0", "200"}},
                                   {QUESTIONS, ON_QUESTIONS, sizeof ON_QUESTIONS / sizeof *ON_QUESTIONS, {"100000000", "20000"}}};
static const Example *example;
enum { MOST = 64, FEW = 5, NOTHING_LEFT = 3 };

/* A set of operations, the first one in the lowest bit. */
typedef uint64_t Operations;
_Static_assert(sizeof ON_LINES / sizeof *ON_LINES < MOST && sizeof ON_NUMBERS / sizeof *ON_NUMBERS < MOST,
               "a set has a bit for each operation");
static Operations at(size_t i) { return (Operations)1 << i; }

/* What an operation says, in memory that is there from the beginning. */
static char said[1 << 16], buffer[2][BUFSIZ];
static FILE *says;

static bool lacks_memory(const char *answer) { return strstr(answer, "memory") != NULL; }

static void perform(TcalcSession *made, const char *operation) {
    rewind(says);
    tcalc_session_command(made, operation, strlen(operation), says, says);
    fflush(says);
    long length = ftell(says);
    assert(length >= 0 && (size_t)length < sizeof said - 1);
    said[length] = 0;
}

/* The answers to all operations but these, each with a sign whether a request was refused in it, and a zero byte. With
 * `again` an operation that says that memory ran out is asked a second time, and has only this answer. */
static void session(Operations left_out, bool again, FILE *out) {
    int status;
    TcalcSession *made = tcalc_session_open(example->program, strlen(example->program), NULL, out, out, &status);
    if (!made) return;
    for (size_t i = 0; i < example->count; ++i) {
        size_t before = i ? requests : 0;   /* the first one takes those for the opening upon itself */
        said[0] = 0;
        if (!(left_out & at(i))) perform(made, example->operations[i]);
        bool refused = requests >= refused_at && before + 1 < refused_at + refused_count;
        if (again && lacks_memory(said)) {
            refused_at = SIZE_MAX;
            perform(made, example->operations[i]);
        }
        fprintf(out, "%s%c%c", said, refused ? '!' : '.', 0);
        fflush(out);
    }
    tcalc_session_close(made);
}

typedef struct {
    char *text;
    const char *answer[MOST];
    Operations disturbed;   /* those in which a request was refused */
    size_t count, requests;
    int status;
} Run;

/* Each run has a process of its own, since memory that is needed for a step ends it. */
static Run run(Operations left_out, size_t refused, size_t count, bool again) {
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
        says = fmemopen(said, sizeof said, "w");
        assert(out && !setvbuf(out, buffer[0], _IOLBF, BUFSIZ) && says && !setvbuf(says, buffer[1], _IOFBF, BUFSIZ));
        requests = 0;
        refused_at = refused;
        refused_count = count;
        session(left_out, again, out);
        refused_at = SIZE_MAX;
        fprintf(out, "%zu", requests);
        fclose(out);
        _exit(0);
    }
    close(ends[1]);
    Run got = {0};
    size_t length = 0;
    char part[4096];
    FILE *all = open_memstream(&got.text, &length);
    assert(all);
    for (ssize_t some; (some = read(ends[0], part, sizeof part)) > 0;) fwrite(part, 1, (size_t)some, all);
    fclose(all);
    close(ends[0]);
    assert(waitpid(child, &got.status, 0) == child);
    char *next = got.text;
    for (char *end; (end = memchr(next, 0, length - (size_t)(next - got.text))); next = end + 1) {
        assert(got.count < example->count && end > next);
        if (end[-1] == '!') got.disturbed |= at(got.count);
        got.answer[got.count++] = next;
        end[-1] = 0;
    }
    got.requests = strtoull(next, NULL, 10);
    return got;
}

/* The undisturbed session without these operations. */
static const Run *without(Operations left_out) {
    static struct Known { const Example *example; Operations left_out; Run run; struct Known *next; } *known;
    for (struct Known *k = known; k; k = k->next) if (k->example == example && k->left_out == left_out) return &k->run;
    struct Known *k = malloc(sizeof *k);
    assert(k);
    *k = (struct Known){example, left_out, run(left_out, SIZE_MAX, 1, false), known};
    assert(!k->run.status && k->run.count == example->count);
    known = k;
    return &k->run;
}

/* What a run has come to. */
typedef enum { ANSWERED, GOES_ON, SESSION_ENDS, PROCESS_ENDS, WRONG, OUTCOMES } Outcome;

static Operations out_of_memory(const Run *got) {
    Operations say = 0;
    for (size_t i = 0; i < got->count; ++i) if (lacks_memory(got->answer[i])) say |= at(i);
    return say;
}

static Outcome outcome(const Run *got, bool again) {
    Operations say = out_of_memory(got), behind = again ? say : say & ~got->disturbed;
    if (!WIFEXITED(got->status)) return WRONG;
    const Run *others = without(again ? 0 : say);
    for (size_t i = 0; i < got->count; ++i)
        if (!(say & at(i)) && strcmp(got->answer[i], others->answer[i])) return WRONG;
    /* an operation without a refused request says so only where the session has come to its end */
    for (size_t i = 0; behind && i < got->count; ++i)
        if (at(i) > (behind & -behind) && !(say & at(i))) return WRONG;
    if (got->count == example->count)
        return WEXITSTATUS(got->status) ? WRONG : !say ? ANSWERED : behind ? SESSION_ENDS : GOES_ON;
    const char *last = got->count ? got->answer[got->count - 1] : NULL;
    const char *rest = last ? last + strlen(last) + 2 : got->text;   /* the end of the process, or no session */
    return strstr(rest, "error: out of memory\n") ? PROCESS_ENDS : WRONG;
}

static void show(const Run *got, const Run *right, const char *how) {
    printf("FAIL: %s, status %x, %zu answers\n", how, (unsigned)got->status, got->count);
    if (!got->count) printf("  %s\n", got->text);
    for (size_t i = 0, shown = 0; i < got->count && shown < 3; ++i)
        if (strcmp(got->answer[i], right->answer[i]) && ++shown)
            printf("  %zu: %s     not %s", i, got->answer[i], right->answer[i]);
}

/* In a session with a room of so many bytes. */
static bool refuse_each(const char *room, size_t refused) {
    setenv("CETTA_TCALC_SESSION_ROOM", room, 1);
    Run whole = run(0, SIZE_MAX, 1, false);
    size_t count[OUTCOMES] = {0}, requested = whole.requests;
    assert(requested && outcome(&whole, false) == ANSWERED);
    free(whole.text);
    for (size_t first = 1; first <= requested; ++first) {
        char how[128];
        snprintf(how, sizeof how, "%zu requests refused from request %zu of %zu on", refused, first, requested);
        Run got = run(0, first, refused, false);
        Outcome came = outcome(&got, false);
        if (came == WRONG && count[WRONG] < 10) show(&got, without(out_of_memory(&got)), how);
        if (came == GOES_ON) {   /* then there is memory for it the second time */
            Run again = run(0, first, refused, true);
            Operations say = out_of_memory(&got);
            bool at_the_end = say + (say & -say) == at(example->count);   /* nothing behind it shows that it goes on */
            Outcome then = outcome(&again, true);
            if (then == SESSION_ENDS && at_the_end) came = SESSION_ENDS;
            else if (then != ANSWERED) {
                if (count[WRONG] < 10) show(&again, without(0), strcat(how, ", and asked again"));
                came = WRONG;
            }
            free(again.text);
        }
        ++count[came];
        free(got.text);
    }
    printf("%s: a session of %zu operations and a room of %s bytes with %zu of its %zu requests for memory refused: %zu times all is answered, "
           "%zu times some operations say it and are answered when they are asked again, %zu times the session ends, "
           "%zu times the process, %zu wrong\n", count[WRONG] ? "FAIL" : "PASS", example->count, room, refused, requested,
           count[ANSWERED], count[GOES_ON], count[SESSION_ENDS], count[PROCESS_ENDS], count[WRONG]);
    return !count[WRONG];
}

int main(void) {
    bool right = true;
    for (example = EXAMPLES; example < EXAMPLES + sizeof EXAMPLES / sizeof *EXAMPLES; ++example)
        for (size_t i = 0; i < 2; ++i)
            right &= refuse_each(example->rooms[i], 1) & refuse_each(example->rooms[i], FEW);
    return !right;
}
