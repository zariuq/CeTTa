/* A check that runs out of memory or of threads says so and gives no verdict.
 *
 * Linked with -Wl,--wrap=... so that any one request for memory or for a
 * thread can be made to fail.  A child process checks a fixture of
 * tests/megalodon/verdict while its N-th request fails, alone or with every
 * later one, for N = 1, 1 + STRIDE and so on until a check makes fewer
 * requests.  Each of these checks ends with the fixture's own report and
 * status, or with the status of exhausted resources (mg_cli.c), which says
 * nothing of the document.
 *
 *   test_mg_exhaustion STRIDE NAME...    in the fixtures' directory */
#include <pthread.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

int cetta_mg_run_files(int argc, char **argv);

enum { EXHAUSTED = 4, MAX_ARGS = 32 };

void *__real_malloc(size_t n);
void *__real_calloc(size_t count, size_t n);
void *__real_realloc(void *p, size_t n);
void *__real_aligned_alloc(size_t alignment, size_t n);
int __real_pthread_create(pthread_t *t, const pthread_attr_t *a, void *(*run)(void *), void *p);

/* The requests of one kind.  A child counts its own; the parent reads whether one was refused. */
typedef struct { unsigned long made, refuse_at; bool refuse_later, refused; } Requests;
static struct { pthread_mutex_t lock; Requests memory, threads; } *shared;

static bool refuse(Requests *r) {
    if (!shared) return false;
    pthread_mutex_lock(&shared->lock);
    ++r->made;
    bool no = r->refuse_at && (r->made == r->refuse_at || (r->refuse_later && r->made > r->refuse_at));
    r->refused = r->refused || no;
    pthread_mutex_unlock(&shared->lock);
    return no;
}
#define MEMORY (shared ? &shared->memory : NULL)
void *__wrap_malloc(size_t n) { return refuse(MEMORY) ? NULL : __real_malloc(n); }
void *__wrap_calloc(size_t count, size_t n) { return refuse(MEMORY) ? NULL : __real_calloc(count, n); }
void *__wrap_realloc(void *p, size_t n) { return refuse(MEMORY) ? NULL : __real_realloc(p, n); }
void *__wrap_aligned_alloc(size_t alignment, size_t n) {
    return refuse(MEMORY) ? NULL : __real_aligned_alloc(alignment, n);
}
int __wrap_pthread_create(pthread_t *t, const pthread_attr_t *a, void *(*run)(void *), void *p) {
    return refuse(shared ? &shared->threads : NULL) ? 11 /* EAGAIN */ : __real_pthread_create(t, a, run, p);
}

static _Noreturn void stop(const char *what, const char *of) {
    fprintf(stderr, "test_mg_exhaustion: %s %s\n", what, of);
    exit(2);
}

/* The text of a stream, or of FILE.SUFFIX ("" when there is no such file). */
static char *text_of(FILE *f) {
    char *text = NULL;
    size_t cap = 0, n = 0;
    do {
        text = __real_realloc(text, cap = 2 * cap + 4096);
        if (!text) stop("no memory for", "a text");
        n += fread(text + n, 1, cap - n - 1, f);
    } while (n == cap - 1);
    text[n] = '\0';
    return text;
}
static char *part(const char *name, const char *suffix) {
    char path[512];
    snprintf(path, sizeof path, "%s.%s", name, suffix);
    FILE *f = fopen(path, "r");
    if (!f) {
        if (strcmp(suffix, "args")) stop("cannot read", path);
        return __real_calloc(1, 1);
    }
    char *text = text_of(f);
    fclose(f);
    return text;
}

typedef struct { int argc; char **argv; const char *report; int status; FILE *out, *err; } Fixture;

/* The fixture checked by a child; its exit status, or -1 when a signal ended it. */
static int check(const Fixture *f) {
    FILE *streams[] = {f->out, f->err};
    for (int i = 0; i < 2; i++) {
        rewind(streams[i]);
        if (ftruncate(fileno(streams[i]), 0)) stop("cannot empty", "an output");
    }
    pid_t pid = fork();
    if (pid < 0) stop("cannot make", "a child");
    if (!pid) {
        if (dup2(fileno(f->out), STDOUT_FILENO) < 0 || dup2(fileno(f->err), STDERR_FILENO) < 0) _exit(70);
        exit(cetta_mg_run_files(f->argc, f->argv));
    }
    int state;
    if (waitpid(pid, &state, 0) != pid) stop("lost", "a child");
    return WIFEXITED(state) ? WEXITSTATUS(state) : -1;
}

/* Whether the check ended rightly; else its output is shown. */
static bool right(const Fixture *f, const char *name, int status, const char *how, unsigned long n) {
    rewind(f->out);
    rewind(f->err);
    char *out = text_of(f->out), *err = text_of(f->err);
    bool ok = status == EXHAUSTED ? how != NULL : status == f->status && !strcmp(out, f->report);
    ok = ok && !strstr(err, "Sanitizer") && !strstr(err, "runtime error");
    if (!ok)
        fprintf(stderr, "FAIL %s, %s %lu refused: status %d\n%s%s", name, how ? how : "nothing", n, status, out, err);
    free(out);
    free(err);
    return ok;
}

int main(int argc, char **argv) {
    if (argc < 3) stop("usage:", "test_mg_exhaustion STRIDE NAME...");
    unsigned long stride = strtoul(argv[1], NULL, 10);
    if (!stride) stop("no stride:", argv[1]);
    shared = mmap(NULL, sizeof *shared, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    if (shared == MAP_FAILED) stop("cannot share", "the counts");
    int failures = 0;
    for (int i = 2; i < argc; i++) {
        char document[512], *args[MAX_ARGS + 2], *given = part(argv[i], "args"), *status = part(argv[i], "status");
        char *report = part(argv[i], "out");
        Fixture f = {.argv = args, .report = report, .status = atoi(status), .out = tmpfile(), .err = tmpfile()};
        if (!f.out || !f.err) stop("cannot make", "an output");
        for (char *a = strtok(given, " \n"); a; a = strtok(NULL, " \n")) {
            if (f.argc == MAX_ARGS) stop("too many options for", argv[i]);
            args[f.argc++] = a;
        }
        snprintf(document, sizeof document, "%s.mg", argv[i]);
        args[f.argc++] = document;
        args[f.argc] = NULL;

        unsigned long tried = 0, exhausted = 0, most[2] = {0, 0};
        const struct { const char *how; Requests *kind; unsigned long stride; } ways[] = {
            {"request for memory", &shared->memory, stride}, {"request for a thread", &shared->threads, 1}};
        for (int w = 0; w < 2; w++)
            for (int later = 0; later < 2; later++)
                for (unsigned long n = 0;; n = n ? n + ways[w].stride : 1) {
                    memset(shared, 0, sizeof *shared);
                    pthread_mutexattr_t across;
                    pthread_mutexattr_init(&across);
                    pthread_mutexattr_setpshared(&across, PTHREAD_PROCESS_SHARED);
                    pthread_mutex_init(&shared->lock, &across);
                    ways[w].kind->refuse_at = n;
                    ways[w].kind->refuse_later = later;
                    int ended = check(&f);
                    bool refused = ways[w].kind->refused;
                    failures += !right(&f, argv[i], ended, refused ? ways[w].how : NULL, n);
                    if (!n)
                        most[w] = ways[w].kind->made;
                    else if (!refused)
                        break;
                    ++tried;
                    exhausted += ended == EXHAUSTED;
                }
        printf("%s: %lu requests for memory and %lu for a thread; %lu checks, %lu without a verdict\n", argv[i], most[0],
               most[1], tried, exhausted);
        fflush(stdout);
        fclose(f.out);
        fclose(f.err);
        free(given);
        free(status);
        free(report);
    }
    printf("(MegalodonExhaustion %d failed)\n", failures);
    return failures != 0;
}
