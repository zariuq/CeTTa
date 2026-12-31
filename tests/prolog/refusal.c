/* Runs each case of a program once for every request for memory, which is
 * then refused. The goal succeeds or raises resource_error(memory), and the
 * session then answers the same goal. Everything else is reported with a
 * backtrace. The program and the libraries are loaded once; each run has a
 * process of its own, which begins with this session. If there is a clause for them, the goal before(NAME) prepares the
 * session of case(NAME), and after(NAME) looks at what the two queries have
 * left behind. A request can also be refused between two queries, which loses
 * no value of a global variable.
 *
 *     refusal PROGRAM.pl LIBRARIES [GOAL...] */
#define _GNU_SOURCE
#include "native/prolog/internal.h"
#include "native/prolog/atoms.h"
#include "term_domain.h"
#include <execinfo.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static size_t refuse_growth_at, refuse_malloc_at;
static const char *libraries;
static bool growth(void) { return refuse_growth_at && !--refuse_growth_at; }
static bool allocation(void) { return refuse_malloc_at && !--refuse_malloc_at; }
void *__real_malloc(size_t);
void *__wrap_malloc(size_t n) { return allocation() ? NULL : __real_malloc(n); }
void *__real_calloc(size_t, size_t);
void *__wrap_calloc(size_t n, size_t m) { return allocation() ? NULL : __real_calloc(n, m); }
void *__real_realloc(void *, size_t);
void *__wrap_realloc(void *x, size_t n) {
    return growth() || allocation() ? NULL : __real_realloc(x, n);
}
bool __real_arena_try_reserve(Arena *, size_t);
bool __wrap_arena_try_reserve(Arena *a, size_t n) {
    return growth() ? false : __real_arena_try_reserve(a, n);
}
static void died(int sig, siginfo_t *i, void *u) {
    (void)u;
    void *at[48];
    char line[64];
    int n = snprintf(line, sizeof line, "signal %d at %p\n", sig, i->si_addr);
    if (write(2, line, n)) {}
    backtrace_symbols_fd(at, backtrace(at, 48), 2);
    _exit(90);
}
static char *slurp(const char *file) {
    FILE *f = fopen(file, "r");
    if (!f) { perror(file); exit(2); }
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    rewind(f);
    char *s = malloc(n + 1);
    s[fread(s, 1, n, f)] = 0;
    fclose(f);
    return s;
}
static bool pair(const Atom *x, const char *name) {
    return x->kind == ATOM_EXPR && x->expr.len == 2 && atom_is_symbol(x->expr.elems[0], name);
}
/* Whether the session ran out of memory. A ball that the program has thrown
 * again and nothing caught comes wrapped. */
static bool out_of_memory(PlSession *p) {
    Arena a;
    arena_init_detached(&a);
    Atom *whole = cetta_prolog_exception_atom(p, &a), *x = whole;
    if (x && x->kind == ATOM_EXPR && x->expr.len == 3 && pair(x->expr.elems[2], "uncaught"))
        x = x->expr.elems[2]->expr.elems[1];
    bool ok = x && x->kind == ATOM_EXPR && x->expr.len == 3 && pair(x->expr.elems[1], "resource_error") &&
              atom_is_symbol(x->expr.elems[1]->expr.elems[1], "memory");
    if (!ok && whole) { atom_print(whole, stderr); fputc('\n', stderr); }
    arena_free(&a);
    return ok;
}
/* Asks WHEN(NAME) for case(NAME). A goal from the command line is asked for nothing. */
static bool asked(PlSession *p, const char *when, const char *goal) {
    char text[256];
    size_t n = strncmp(goal, "case(", 5) ? 0 : strcspn(goal + 5, ")");
    if (!n) return true;
    snprintf(text, sizeof text, "asked(%s(%.*s)).", when, (int)n, goal + 5);
    bool ok = !cetta_prolog_query(p, text) && cetta_prolog_next(p, -1) == PL_ANSWER;
    cetta_prolog_close(p);
    return ok;
}
/* The session with the libraries and the program, from which every run begins. */
static PlSession *loaded(const char *text) {
    static CettaTermDomainScope scope;
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    if (!d || !cetta_term_domain_enter(d, &scope)) return NULL;
    PlSession *p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
    return p && !pl_swi_libraries(p, libraries) && !cetta_prolog_load(p, NULL, text) ? p : NULL;
}
/* 0: nothing was left to refuse, 1: answered, 2: refused with the right error, others are faults.
 * As in SWI-Prolog the loader reports an error in a sentence and reads on. The goal then lacks what
 * the sentence says, and may fail or miss a procedure. */
static int once(PlSession *p, const char *goal, bool grow, size_t n) {
    if (!asked(p, "before", goal) || cetta_prolog_query(p, goal)) return 81;
    p->load_status = 0;
    if (grow) refuse_growth_at = n; else refuse_malloc_at = n;
    PlStatus s = cetta_prolog_next(p, -1);
    bool fired = grow ? !refuse_growth_at : !refuse_malloc_at;
    if (fired) refuse_growth_at = refuse_malloc_at = 0;
    bool reported = fired && p->load_status == 2;
    int r = s == PL_ANSWER ? fired : reported || (s == PL_EXCEPTION && fired && out_of_memory(p)) ? 2 : s == PL_DONE ? 82 : 83;
    cetta_prolog_close(p);
    fired = grow ? !refuse_growth_at : !refuse_malloc_at;
    refuse_growth_at = refuse_malloc_at = 0;
    if (r < 80) {
        if (!r) r = fired;
        if (!asked(p, "after", goal)) r = 85;
        else if (cetta_prolog_query(p, goal) || cetta_prolog_next(p, -1) != PL_ANSWER) r = 84, out_of_memory(p);
        cetta_prolog_close(p);
        if (r < 80 && !asked(p, "after", goal)) r = 86;
        cetta_prolog_free(p);
    }
    return r;
}
/* In a process of its own, which gets SECONDS, or as long as it takes. */
static int apart(PlSession *p, const char *goal, bool grow, size_t n, unsigned seconds) {
    fflush(NULL);
    pid_t c = fork();
    if (!c) {
        struct sigaction a = {.sa_sigaction = died, .sa_flags = SA_SIGINFO | SA_ONSTACK};
        sigaction(SIGSEGV, &a, NULL), sigaction(SIGABRT, &a, NULL), sigaction(SIGBUS, &a, NULL);
        alarm(seconds);
        int r = once(p, goal, grow, n);
        fflush(NULL);
        _exit(r);
    }
    int w;
    waitpid(c, &w, 0);
    return WIFEXITED(w) ? WEXITSTATUS(w) : 100 + WTERMSIG(w);
}
int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "refusal PROGRAM.pl LIBRARIES [GOAL...]\n"); return 2; }
    char *text = slurp(argv[1]), *goals[256];
    libraries = argv[2];
    int count = 0;
    for (int i = 3; i < argc && count < 256; i++) goals[count++] = argv[i];
    for (char *at = text; argc == 3 && count < 256 && (at = strstr(at, "\ncase(")); at++) {
        size_t n = strcspn(at + 1, ")") + 1;
        goals[count] = calloc(n + 2, 1);
        memcpy(goals[count], at + 1, n);
        goals[count++][n] = '.';
    }
    /* The program's own directive would end the session. */
    char *start = strstr(text, "\n:- initialization");
    if (start) *start = 0;
    stack_t st = {.ss_sp = malloc(1 << 17), .ss_size = 1 << 17};
    sigaltstack(&st, NULL);
    int faults = 0;
    size_t total = 0;
    PlSession *session = loaded(text);
    if (!session) { fprintf(stderr, "%s cannot be loaded\n", argv[1]); return 2; }
    /* With REFUSE_ONE=n only that request is refused, in this process, for a debugger. */
    if (getenv("REFUSE_ONE")) {
        int r = once(session, goals[0], getenv("REFUSE_GROWTH") != NULL, strtoul(getenv("REFUSE_ONE"), NULL, 10));
        fflush(NULL);
        printf("result %d\n", r);
        return 0;
    }
    void *warm[4];
    backtrace(warm, 4);
    for (int g = 0; g < count; g++) {
        /* A run that takes far longer than this one hangs. */
        time_t began = time(NULL);
        int whole = apart(session, goals[g], false, SIZE_MAX, 0);
        unsigned seconds = 4 + 20 * (unsigned)(time(NULL) - began);
        if (whole) {
            printf("FAULT %d  %s  without a refusal\n", whole, goals[g]);
            faults++;
            continue;
        }
        for (int grow = 0; grow < 2; grow++) {
            size_t runs = 0, bad = 0;
            for (size_t n = 1;; n += 1 + n / 400) {
                int r = apart(session, goals[g], grow, n, seconds);
                runs++;
                if (r > 2) {
                    bad++;
                    if (bad <= 6) printf("FAULT %d  %s  %s %zu\n", r, goals[g], grow ? "growth" : "malloc", n);
                }
                if (!r || r == 81 || bad > 8) break;
            }
            total += runs, faults += bad != 0;
        }
    }
    if (!faults) printf("PASS: %d goals answer after each of %zu refused requests for memory\n", count, total);
    return faults != 0;
}
