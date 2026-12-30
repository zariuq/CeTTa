/* What a program asks of the host: hashes, processes, regular expressions, random
 * numbers, and how much time and memory it has used. */
#define _GNU_SOURCE
#include "streams.h"
#include "atoms.h"
#include "petta_runtime.h"
#include "native_sha256.h"
#include "utf8.h"
#include "src/library.h"
#include "library_fs.h"
#include "proc_child.h"
#include "gc_budget.h"
#include <errno.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#if defined(__linux__)
#include <dlfcn.h>
#include <pthread.h>
#endif

#if defined(__has_include)
#if __has_include(<pcre2.h>) && !defined(__EMSCRIPTEN__)
#define PCRE2_CODE_UNIT_WIDTH 8
#include <dlfcn.h>
#include <pcre2.h>
#include <pthread.h>
#endif
#endif

/* The same SHA-256 provider is available in every CeTTa build.
 * The other digest sizes can use the host's OpenSSL 3 provider. */
#if defined(__linux__)
typedef struct ossl_lib_ctx_st DigestContext;
static int (*digest)(DigestContext *, const char *, const char *, const void *,
                     size_t, unsigned char *, size_t *);
static void load_digests(void) {
    void *lib = dlopen("libcrypto.so.3", RTLD_NOW | RTLD_LOCAL);
    if (lib) {
        digest = dlsym(lib, "EVP_Q_digest");
        if (!digest)
            dlclose(lib);
    }
}
#endif
/* The size of the hash, or 0 if this build cannot compute it. */
static size_t hash_bytes(Name method, const uint8_t *bytes, size_t len, uint8_t hash[64]) {
    size_t n = 0;
    if (!strcmp(method, "sha256")) {
        CettaNativeSha256 state;
        cetta_native_sha256_init(&state);
        cetta_native_sha256_update(&state, bytes, len);
        cetta_native_sha256_finish(&state, hash);
        return 32;
    }
#if defined(__linux__)
    static pthread_once_t once = PTHREAD_ONCE_INIT;
    pthread_once(&once, load_digests);
    if (digest && !digest(NULL, method, NULL, bytes, len, hash, &n))
        n = 0;
#endif
    return n;
}
/* '$sha_hash'(+Text, -Hash, +Options): the hash is a list of bytes. */
static bool sha_hash(Pl *p, const PlCall *call) {
    static const char *const methods[] = {"sha1", "sha224", "sha256", "sha384", "sha512"};
    enum { METHODS = sizeof(methods) / sizeof(*methods) };
    unsigned method = 0;
    bool of_octets = false;
    PlListWalk walk = pl_walk_list(call->args[2]);
    Atom *option;
    Name name;
    for (Atom *v; (v = pl_next_option(p, &walk, &option, &name));) {
        bool algorithm = !strcmp(name, "algorithm");
        if (!algorithm && strcmp(name, "encoding"))
            continue;
        if (v->kind != ATOM_SYMBOL)
            return pl_atom_type(p, "atom", v);
        if (algorithm) {
            for (method = 0; method < METHODS && !pl_has(v, methods[method], 0);)
                ++method;
            if (method == METHODS)
                return pl_atom_domain(p, name, v);
        } else {
            of_octets = pl_has(v, "octet", 0);
            if (!of_octets && !pl_has(v, "utf8", 0))
                return pl_atom_domain(p, name, v);
        }
    }
    CettaText text;
    if (p->error || !pl_argument_text(p, call->args[0], PL_TEXT_LIST, "string", &text))
        return false;
    const uint8_t *bytes = text.len ? (const uint8_t *)text.bytes : (const uint8_t *)"";
    size_t len = text.len;
    if (of_octets && !pl_text_octets(p, text, &bytes, &len))
        return false;
    uint8_t hash[64];
    size_t n = hash_bytes(methods[method], bytes, len, hash);
    if (!n)
        return pl_atom_existence(p, "digest", pl_symbol_atom(p, methods[method]));
    Atom *items[sizeof(hash)];
    for (size_t i = 0; i < n; ++i)
        items[i] = pl_integer_atom(p, hash[i]);
    return meet(p, call->args[1], pl_atom_list(p, items, n, NULL));
}

/* The processes that the session has started. Only these can be waited for: another
 * part of the program that contains the session can have children of its own.
 * Starting a process is an effect. It goes on after a failure of what comes
 * next and after the end of the session. */
typedef struct PlProcess {
    PlOpaque is;
    pid_t pid;
    bool ignored; /* the program does not know its number */
    uint64_t pipe_id; /* a stream owns the wait until its close */
    struct PlProcess *next;
} PlProcess;

/* The suspended wait holds this particular launch. After one waiter
 * consumes its result an old request cannot collect a reused pid. */
static size_t child_display(const void *x, char *out, size_t cap) {
    return (size_t)snprintf(out, cap, "<process>(%" PRIu64 ")", ((const PlOpaque *)x)->id);
}
static Atom *child_inspect(const void *x, Arena *a) {
    (void)x;
    return atom_symbol(a, "PrologProcess");
}
static size_t child_bytes(const void *x) {
    (void)x;
    return sizeof(PlProcess);
}
static const CettaStructuralClass process_type = {
    "PrologProcess", pl_opaque_retain, pl_opaque_release, pl_opaque_equal, pl_opaque_order,
    pl_opaque_hash, child_display, child_inspect, child_bytes
};
static void forget(PlProcess **link) {
    PlProcess *child = *link;
    *link = child->next;
    pl_opaque_release(child);
}
/* Of those that have ended, the system still remembers how. */
static void release_ended(Pl *p, bool every) {
    for (PlProcess **link = &p->processes; *link;) {
        bool orphan = (*link)->ignored && !(*link)->pipe_id &&
                      atomic_load_explicit(&(*link)->is.holds, memory_order_acquire) == 1;
        bool ended = (every || orphan) && waitpid((*link)->pid, NULL, WNOHANG);
        if (ended || every)
            forget(link);
        else
            link = &(*link)->next;
    }
}
void pl_host_free(Pl *p) {
    pl_free_temporary(p);
    release_ended(p, true);
    pl_free_host_locale(p);
}
static double seconds(clockid_t clock) {
    struct timespec t;
    return clock_gettime(clock, &t) ? 0.0 : (double)t.tv_sec + (double)t.tv_nsec / 1e9;
}
/* Wait for a child, but no longer than LIMIT seconds. The result is its number, 0
 * if it still runs, or -1 with errno, which is EINTR when a signal that P wants to
 * know of comes first. */
static pid_t await(Pl *p, pid_t pid, double limit, int *status) {
    double end = pl_seconds() + limit;
    for (double pause = 1e-4;; pause = pause < 1e-2 ? 2 * pause : pause) {
        double left = end - pl_seconds();
        bool interruptible = p && (p->heeded || pl_wake_deadline(p) || p->run.worker || p->workers);
        pid_t got = waitpid(pid, status, isinf(limit) && !interruptible ? 0 : WNOHANG);
        if (got > 0 || (got < 0 && errno != EINTR) || (!got && left <= 0))
            return got;
        if (!got && p && pl_work_sleep(p, fmin(end, pl_seconds() + 0.01))) {
            errno = EINTR;
            return -1;
        }
        if (!got && pl_wait(p, NULL, 0, fmin(left, pause)) < 0) {
            errno = EINTR;
            return -1;
        }
    }
}
/* How a process has ended. */
static Atom *outcome(Pl *p, int status) {
    return WIFEXITED(status) ? pl_term(p, "exit", pl_integer_atom(p, WEXITSTATUS(status)))
                             : pl_term(p, "killed", pl_integer_atom(p, WTERMSIG(status)));
}
static bool process_number(Pl *p, Atom *x, int64_t *pid) {
    return pl_int_argument(p, x, pid) && (*pid > 0 || pl_atom_domain(p, "not_less_than_one", x));
}
/* Only the wait may be retried. Launch, the process identity and the
 * absolute deadline survive a handoff, collection or interruption. */
static bool request_result(Pl *p, const PlCall *call, PlProcess *child, Atom *out, double limit) {
    const Goal *g = call->goal;
    Goal *wait = pl_goal(p, WAIT_PROCESS, p->run.asked ? p->run.asked : g->next, g->handler, g->cut);
    wait->work.result = out;
    wait->work.remaining = pl_require_atom(atom_structural(&p->run.scan->terms, child));
    wait->work.deadline = pl_seconds() + limit;
    p->run.asked = wait;
    return true;
}
bool pl_process_step(Pl *p, Goal *g) {
    PlProcess *child = g->work.remaining->ground.ptr;
    PlProcess **link = &p->processes;
    while (*link && *link != child)
        link = &(*link)->next;
    p->context = !g->work.result ? "close" : child->ignored ? "$process_create" : "$process_wait";
    p->context_arity = g->work.result ? 3 : 1;
    int status = 0;
    double left = fmax(0, g->work.deadline - pl_seconds());
    errno = ECHILD;
    pid_t got = *link ? await(p, child->pid, left, &status) : -1;
    if (got < 0 && errno == EINTR) {
        p->run.todo = g;
        return true;
    }
    if (got < 0)
        return pl_because(p, strerror(errno));
    if (!got)
        return meet(p, g->work.result, pl_symbol_atom(p, "timeout"));
    bool implicit = child->ignored;
    forget(link);
    if (!g->work.result)
        return true;
    if (!implicit)
        return meet(p, g->work.result, outcome(p, status));
    return !status || pl_error(p, "process_error", pl_symbol_spelling(p, atom_symbol_register_id(g->work.result)),
                               pl_fault_culprit(p, outcome(p, status)));
}

/* '$process_wait'(+Pid, -Status, +Options): the status is timeout for a process
 * that still runs after so many seconds. */
static bool process_wait(Pl *p, const PlCall *call) {
    int64_t pid;
    double limit = INFINITY;
    bool release;
    if (!process_number(p, call->args[0], &pid))
        return false;
    PlListWalk walk = pl_walk_list(call->args[2]);
    Atom *option;
    Name name;
    for (Atom *v; (v = pl_next_option(p, &walk, &option, &name));) {
        if (!strcmp(name, "timeout")) {
            limit = INFINITY;
            if (!pl_has(v, "infinite", 0) && !pl_float_argument(p, v, name, &limit))
                return false;
        } else if (strcmp(name, "release"))
            return pl_atom_domain(p, "process_wait_option", option);
        else if (!pl_switch(p, v, &release))
            return false;
    }
    if (p->error)
        return false;
    PlProcess **link = &p->processes;
    while (*link && ((*link)->ignored || (*link)->pid != pid))
        link = &(*link)->next;
    return *link ? request_result(p, call, *link, call->args[1], limit)
                 : pl_because(p, strerror(ECHILD));
}

static bool signal_number(Pl *p, Atom *x, int *number) {
    const Atom *v = pl_value(p, x);
    *number = pl_signal_number(v);
    return *number || (v->kind == ATOM_SYMBOL || pl_is_int64(v) ? pl_atom_domain(p, "signal", x)
                                                                : pl_atom_type(p, "signal", x));
}
/* The argument of halt/1. In SWI-Prolog the name of a signal stands for the status
 * of a process that this signal has ended. */
bool pl_exit_status(Pl *p, Atom *x, int64_t *status) {
    const Atom *v = pl_value(p, x);
    if (!pl_swi(p) || v->kind != ATOM_SYMBOL)
        return pl_int_argument(p, x, status);
    int number = SIGABRT;
    if (!pl_has(v, "abort", 0) && !signal_number(p, x, &number))
        return false;
    *status = 128 + number;
    return true;
}
/* '$process_kill'(+Pid, +Signal), and the same for a whole group. There are numbers
 * that kill(2) takes for every process of the user, so no group has them. */
static bool process_kill(Pl *p, const PlCall *call) {
    int64_t pid;
    int number = 0;
    bool group = call->signature->variant;
    if (!process_number(p, call->args[0], &pid) || !signal_number(p, call->args[1], &number))
        return false;
    if (group && pid == 1)
        errno = EPERM;
    else if (!kill((pid_t)(group ? -pid : pid), number))
        return true;
    int why = errno;
    if (why == EPERM)
        pl_atom_permission(p, "kill", "process", call->args[0]);
    else
        pl_atom_existence(p, "process", call->args[0]);
    return pl_because(p, strerror(why));
}
/* '$is_process'(+Pid) */
static bool is_process(Pl *p, const PlCall *call) {
    const Atom *v = pl_value(p, call->args[0]);
    return pl_is_int64(v) && v->ground.ival > 0 && v->ground.ival <= INT_MAX &&
           (!kill((pid_t)v->ground.ival, 0) || errno == EPERM);
}
static bool process_id(Pl *p, const PlCall *call) {
    return meet(p, call->args[0], pl_integer_atom(p, getpid()));
}

/* The arguments of a program and the variables of its environment are gathered
 * in WORDS, each with a zero at its end. */
static bool put_word(Pl *p, PlText *words, Atom *x) {
    Atom *v = pl_value(p, x);
    CettaText text;
    if (pl_has(v, "file", 1))
        x = pl_part(p, v, 0);
    if (!pl_argument_text(p, x, PL_TEXT_NUMBER, "string", &text))
        return false;
    if (text.len && memchr(text.bytes, 0, text.len))
        return pl_atom_domain(p, "text_non_zero_code", x);
    pl_put(words, text.bytes, text.len);
    return true;
}
/* A list stands for its parts together. */
static bool put_argument(Pl *p, PlText *words, Atom *x) {
    PlListWalk walk = pl_walk_list(x);
    PlListPart part;
    Atom *item;
    while ((part = pl_next_item(p, &walk, &item)) == PL_ITEM)
        if (!put_word(p, words, item))
            return false;
    if (!walk.count && part != PL_LIST_END) {
        if (!put_word(p, words, x))
            return false;
    } else if (part != PL_LIST_END)
        return part == PL_LIST_OPEN ? pl_instantiation(p) : pl_atom_type(p, "list", x);
    pl_put(words, "", 1);
    return true;
}
static bool put_variable(Pl *p, PlText *words, Atom *x) {
    Atom *v = pl_value(p, x);
    if (!pl_has(v, "=", 2))
        return pl_atom_type(p, "environment_variable", x);
    if (!put_word(p, words, pl_part(p, v, 0)))
        return false;
    pl_put(words, "=", 1);
    return put_argument(p, words, pl_part(p, v, 1));
}
static bool put_all(Pl *p, PlText *words, Atom *list, bool (*put)(Pl *, PlText *, Atom *),
                    size_t *n) {
    PlListWalk walk = pl_walk_list(list);
    PlListPart part;
    Atom *item;
    while ((part = pl_next_item(p, &walk, &item)) == PL_ITEM)
        if (!put(p, words, item))
            return false;
    *n = walk.count;
    return part == PL_LIST_END ||
           (part == PL_LIST_OPEN ? pl_instantiation(p) : pl_atom_type(p, "list", list));
}

/* How a program is to be started. */
typedef struct {
    Atom *pid;       /* is to be the number of the process. NULL: wait for its end */
    Name place;      /* the directory in which it runs */
    FILE *io[3];     /* its standard streams, NULL for none */
    Atom *variables; /* these, and those of the session if it INHERITS them */
    bool inherits;
    bool detached; /* it leaves our group of processes and our terminal */
    int64_t priority;
} Start;
enum { SAME_PRIORITY = 255 };

static bool standard_stream(Pl *p, Atom *spec, bool input, FILE *usual, FILE **file) {
    unsigned arity;
    *file = pl_has(spec, "std", 0) ? usual : NULL;
    if (*file || pl_has(spec, "null", 0))
        return true;
    if (!pl_called(p, spec, &arity))
        return pl_atom_type(p, "process_stream", spec);
    if (!pl_has(spec, "stream", 1))
        return pl_atom_domain(p, "process_stream", spec);
    Atom *x = pl_part(p, spec, 0);
    Stream *s = pl_select_stream(p, x, input, -1);
    if (!s)
        return false;
    *file = s->file;
    return pl_descriptor(s) >= 0 || pl_atom_domain(p, "file_stream", x);
}
static bool read_start(Pl *p, Atom *options, Start *s) {
    enum { STREAMS = 3, PROCESS = STREAMS, DIRECTORY, ONLY, ADDED, PRIORITY, DETACHED, WINDOW, KNOWN };
    static const char *const names[KNOWN] = {
        "stdin", "stdout", "stderr", [PROCESS] = "process", [DIRECTORY] = "cwd", [ONLY] = "env",
        [ADDED] = "environment", [PRIORITY] = "priority", [DETACHED] = "detached",
        [WINDOW] = "window"};
    FILE *usual[STREAMS] = {p->user[PL_USER_INPUT]->file, p->user[PL_USER_OUTPUT]->file, p->err};
    memcpy(s->io, usual, sizeof(usual));
    PlListWalk walk = pl_walk_list(options);
    Atom *option;
    Name name;
    for (Atom *v; (v = pl_next_option(p, &walk, &option, &name));) {
        bool ok = true, shown;
        unsigned k = 0;
        while (k < KNOWN && strcmp(name, names[k]))
            ++k;
        /* Only a switch is on when its name stands alone. */
        if (k < DETACHED && pl_value(p, option)->kind == ATOM_SYMBOL)
            return pl_atom_type(p, "option", option);
        switch (k) {
        case PROCESS: s->pid = v; break;
        case DIRECTORY: ok = (s->place = pl_system_text(p, v, PL_TEXT_LIST, "string")); break;
        case ONLY:
        case ADDED:
            s->variables = v;
            s->inherits = k == ADDED;
            break;
        case PRIORITY:
            ok = pl_int_argument(p, v, &s->priority) &&
                 ((s->priority >= -20 && s->priority < 20) || s->priority == SAME_PRIORITY ||
                  pl_atom_domain(p, "priority_option", v));
            break;
        case DETACHED: ok = pl_switch(p, v, &s->detached); break;
        case WINDOW: ok = pl_switch(p, v, &shown); break;
        case KNOWN: ok = pl_atom_domain(p, "process_option", option); break;
        default: ok = standard_stream(p, v, !k, usual[k], &s->io[k]);
        }
        if (!ok)
            return false;
    }
    return !p->error;
}
/* The next N words, with room for MORE of them. */
static char **take_words(Pl *p, char **words, size_t n, size_t more) {
    char **list = pl_raw(&p->scratch, (n + more + 1) * sizeof(*list));
    for (size_t i = 0; i < n; ++i) {
        list[i] = *words;
        *words += strlen(*words) + 1;
    }
    list[n] = NULL;
    return list;
}
extern char **environ;
/* The variables that an option names, and then the inherited ones that it does
 * not name. */
static char **environment(Pl *p, char *words, size_t n) {
    size_t more = 0, k = n;
    while (environ && environ[more])
        ++more;
    char **list = take_words(p, &words, n, more);
    for (size_t i = 0; i < more; ++i) {
        size_t name = strcspn(environ[i], "=") + 1, j = 0;
        while (j < n && strncmp(environ[i], list[j], name))
            ++j;
        if (j == n)
            list[k++] = environ[i];
    }
    list[k] = NULL;
    return list;
}
/* Complete all fallible setup before publishing a process or stream.
 * The launch report belongs only to the parent and the child setup. */
static bool launch(Pl *p, Atom *source, Name program, char **args, char **variables,
                   Start s, Stream *channel) {
    release_ended(p, false);
    int fd[3];
    for (int i = 0; i < 3; ++i) {
        if (channel && i == (int)channel->reads) {
            fd[i] = -1;
            continue;
        }
        if (i && s.io[i] && fflush(s.io[i]))
            return pl_because(p, strerror(errno));
        fd[i] = s.io[i] ? fileno(s.io[i]) : -1;
    }
    if (p->last_process == UINT64_MAX)
        pl_exhausted();
    PlProcess *child = malloc(sizeof(*child));
    if (!child)
        pl_exhausted();
    int data[2], other = -1;
    if (channel) {
        if (pipe2(data, O_CLOEXEC)) {
            free(child);
            return pl_error(p, "resource_error", "open_streams", NULL);
        }
        other = fd[channel->reads] = data[channel->reads];
        int parent = data[!channel->reads];
        channel->file = fdopen(parent, channel->reads ? "rb" : "wb");
        if (!channel->file) {
            close(other);
            close(parent);
            free(child);
            pl_exhausted();
        }
    }
    int report[2], sink = fd[1] < 0 || fd[2] < 0 ? open("/dev/null", O_WRONLY | O_CLOEXEC) : 0;
    if (sink < 0 || pipe2(report, O_CLOEXEC)) {
        int why = errno;
        if (channel) {
            close(other);
            fclose(channel->file);
        }
        if (sink > 0)
            close(sink);
        free(child);
        return pl_because(p, strerror(why));
    }
    pid_t pid = cetta_proc_spawn_child(program, args, variables, s.place, fd[0], fd[1] < 0 ? sink : fd[1],
                                 fd[2] < 0 ? sink : fd[2], report[1],
                                 s.detached ? CETTA_PROC_NEW_SESSION : CETTA_PROC_SAME_GROUP);
    int why = errno, stop[2] = {0};
    close(report[1]);
    if (channel)
        close(other);
    if (sink > 0)
        close(sink);
    if (pid > 0 && s.priority != SAME_PRIORITY)
        setpriority(PRIO_PROCESS, (id_t)pid, (int)s.priority);
    ssize_t n;
    do
        n = read(report[0], stop, sizeof(stop));
    while (n < 0 && errno == EINTR);
    close(report[0]);
    if (pid < 0) {
        if (channel)
            fclose(channel->file);
        free(child);
        pl_error(p, "resource_error", "processes", NULL);
        return pl_because(p, strerror(why));
    }
    *child = (PlProcess){.is = {.type = &process_type, .space = pl_space_identity(p),
                                .id = ++p->last_process},
                         .pid = pid, .ignored = !s.pid, .next = p->processes};
    atomic_init(&child->is.holds, 1);
    p->processes = child;
    int status = 0;
    if (n) {
        /* The program did not start. */
        await(NULL, pid, INFINITY, &status);
        forget(&p->processes);
        if (channel)
            fclose(channel->file);
        if (stop[0] == CETTA_PROC_CHILD_EXEC && stop[1] == ENOENT)
            pl_atom_existence(p, "source_sink", source);
        else if (stop[0] == CETTA_PROC_CHILD_EXEC && stop[1] == EACCES)
            pl_atom_permission(p, "execute", "source_sink", source);
        return pl_because(p, strerror(stop[1]));
    }
    if (channel)
        child->pipe_id = p->stream_id + 1;
    return true;
}

bool pl_command_pipe(Pl *p, Name command, Atom *source, Stream *channel) {
    Start s = {.place = ".", .priority = SAME_PRIORITY,
               .io = {p->user[PL_USER_INPUT]->file, p->user[PL_USER_OUTPUT]->file, p->err}};
    char *args[] = {"sh", "-c", (char *)command, NULL};
    return launch(p, source, "/bin/sh", args, environ, s, channel);
}

/* A command's exit code is not an output error. A waiter may suspend
 * after its descriptor has been closed, including on each end of a pair. */
void pl_pipe_closed(Pl *p, const PlCall *call, uint64_t id) {
    for (PlProcess *child = p->processes; child; child = child->next)
        if (child->pipe_id == id) {
            child->pipe_id = 0;
            if (call)
                request_result(p, call, child, NULL, INFINITY);
            break;
        }
}

static bool start_process(Pl *p, const PlCall *call, PlText *words) {
    Name program = pl_system_text(p, call->args[0], 0, "string");
    Start s = {.place = ".", .inherits = true, .priority = SAME_PRIORITY};
    size_t n_args = 0, n_variables = 0;
    if (!program || !read_start(p, call->args[2], &s))
        return false;
    pl_put(words, program, strlen(program) + 1);
    if (!put_all(p, words, call->args[1], put_argument, &n_args) ||
        (s.variables && !put_all(p, words, s.variables, put_variable, &n_variables)))
        return false;
    char *word = words->bytes, **args = take_words(p, &word, n_args + 1, 0);
    char **variables = !s.variables ? environ
                       : s.inherits ? environment(p, word, n_variables)
                                    : take_words(p, &word, n_variables, 0);
    if (!launch(p, call->args[0], program, args, variables, s, NULL))
        return false;
    PlProcess *child = p->processes;
    if (s.pid)
        return meet(p, s.pid, pl_integer_atom(p, child->pid));
    if (s.detached)
        return true;
    return request_result(p, call, child, pl_symbol_atom(p, program), INFINITY);
}
/* '$process_create'(+Program, +Arguments, +Options): the program is the path of a
 * file. Unless an option asks for the number of the process it has to end well. */
static bool process_create(Pl *p, const PlCall *call) {
    PlText words = {0};
    bool ok = start_process(p, call, &words);
    pl_drop(words.bytes);
    return ok;
}

/* PCRE2 is optional. Only a request for regular expressions loads it.
 * No compiled pattern or caller-owned buffer survives a call. */
static bool no_regex(Pl *p) {
    return pl_error(p, "existence_error", "library", atom(p, "pcre"));
}
#ifdef PCRE2_CODE_UNIT_WIDTH
static struct {
    __typeof__(pcre2_compile) *compile;
    __typeof__(pcre2_substitute) *substitute;
    __typeof__(pcre2_code_free) *release;
    __typeof__(pcre2_get_error_message) *message;
} regex;
static void load_regex(void) {
    void *lib = dlopen("libpcre2-8.so.0", RTLD_NOW | RTLD_LOCAL);
    if (!lib)
        return;
    regex.compile = dlsym(lib, "pcre2_compile_8");
    regex.substitute = dlsym(lib, "pcre2_substitute_8");
    regex.release = dlsym(lib, "pcre2_code_free_8");
    regex.message = dlsym(lib, "pcre2_get_error_message_8");
    if (!regex.compile || !regex.substitute || !regex.release || !regex.message) {
        dlclose(lib);
        regex.compile = NULL;
    }
}
bool pl_has_regex(void) {
    static pthread_once_t once = PTHREAD_ONCE_INIT;
    pthread_once(&once, load_regex);
    return regex.compile != NULL;
}
/* The letters after the slash of a pattern. */
static bool regex_flags(Pl *p, Atom *x, uint32_t *flags, uint32_t *mode) {
    Name letters = pl_system_text(p, x, 0, "atom");
    for (int c; letters && *letters;)
        switch (c = pl_code(&letters)) {
        case 'i': *flags |= PCRE2_CASELESS; break;
        case 'm': *flags |= PCRE2_MULTILINE; break;
        case 's': *flags |= PCRE2_DOTALL; break;
        case 'x': *flags |= PCRE2_EXTENDED; break;
        case 'g': *mode |= PCRE2_SUBSTITUTE_GLOBAL; break;
        default: return pl_atom_existence(p, "re_flag", pl_character_atom(p, (uint32_t)c));
        }
    return letters;
}
/* '$re_replace'(+Pattern, +With, +Text, -Result) */
static bool re_replace(Pl *p, const PlCall *call) {
    Atom *pattern = call->args[0], *v = pl_value(p, pattern);
    uint32_t flags = PCRE2_UTF, mode = PCRE2_SUBSTITUTE_OVERFLOW_LENGTH;
    if (!pl_has_regex())
        return no_regex(p);
    if (pl_has(v, "/", 2)) {
        if (!regex_flags(p, pl_part(p, v, 1), &flags, &mode))
            return false;
        pattern = pl_part(p, v, 0);
    }
    CettaText source, with, text;
    if (!pl_argument_text(p, pattern, PL_TEXT_LIST, "text", &source) ||
        !pl_argument_text(p, call->args[1], PL_TEXT_LIST | PL_TEXT_NUMBER, "string", &with) ||
        !pl_argument_text(p, call->args[2], 0, "string", &text))
        return false;
    int err;
    size_t at, n = text.len + 1;
    uint8_t *bytes = pl_raw(&p->scratch, n);
    PCRE2_SPTR subject = (PCRE2_SPTR)(text.len ? text.bytes : "");
    pcre2_code *code = regex.compile((PCRE2_SPTR)(source.len ? source.bytes : ""), source.len, flags,
                                     &err, &at, NULL);
    if (!code) {
        uint8_t words[256] = {0};
        regex.message(err, words, sizeof(words));
        return pl_error(p, "syntax_error", intern(p, (const char *)words), NULL);
    }
    for (int pass = 0; pass < 2; ++pass) {
        err = regex.substitute(code, subject, text.len, 0, mode, NULL, NULL,
                               (PCRE2_SPTR)(with.len ? with.bytes : ""), with.len, bytes, &n);
        if (err != PCRE2_ERROR_NOMEMORY)
            break;
        if (!arena_try_reserve(&p->scratch, n)) {
            regex.release(code);
            pl_exhausted();
        }
        bytes = pl_raw(&p->scratch, n);
    }
    regex.release(code);
    if (err == PCRE2_ERROR_NOMEMORY)
        pl_exhausted();
    if (err < 0)
        return pl_atom_domain(p, "regex_replacement", call->args[1]);
    return meet(p, call->args[3], pl_text_atom(p, true, (const char *)bytes, n));
}
#else
bool pl_has_regex(void) {
    return false;
}
static bool re_replace(Pl *p, const PlCall *call) {
    (void)call;
    return no_regex(p);
}
#endif

/* The generator belongs to the enclosing MeTTa session, if there is one. */
static struct CettaPettaRuntimeState *generator(Pl *p) {
    CettaLibraryContext *ctx = eval_current_library_context();
    if (ctx && ctx->petta_runtime)
        return ctx->petta_runtime;
    if (!p->random_state && !(p->random_state = cetta_petta_runtime_state_new()))
        pl_exhausted();
    return p->random_state;
}
int64_t pl_random_between(Pl *p, int64_t lo, int64_t hi) {
    int64_t result;
    if (!cetta_random_between(generator(p), lo, hi, &result))
        abort();
    return result;
}
/* The state of the generator is an integer. A new one comes from the clock. */
static bool random_state(Pl *p, const PlCall *call) {
    uint64_t state = 0;
    return cetta_random_state(generator(p), &state) &&
           meet(p, call->args[0], pl_integer_atom(p, (int64_t)state));
}
static bool set_random_state(Pl *p, const PlCall *call) {
    const Atom *v = pl_value(p, call->args[0]);
    if (!pl_is_int64(v))
        return pl_atom_type(p, "integer", call->args[0]);
    return cetta_random_restart(generator(p), (uint64_t)v->ground.ival);
}
static bool new_random_state(Pl *p, const PlCall *call) {
    (void)call;
    struct timespec now;
    clock_gettime(CLOCK_REALTIME, &now);
    uint64_t state = (uint64_t)now.tv_sec * UINT64_C(1000000007) ^ (uint64_t)now.tv_nsec << 20 ^
                     (uint64_t)getpid();
    return cetta_random_restart(generator(p), state);
}

double pl_thread_cputime(void) {
    return seconds(CLOCK_THREAD_CPUTIME_ID);
}
/* An atom sweep updates the session's view of live names. The backing
 * symbol table retains their identities for other clients. */
enum { NONE, THREADS, THREADS_MADE, MOST_THREADS, ENGINES, ENGINES_MADE, ERRORS, WARNINGS,
       INFERENCES, OWN_INFERENCES, ATOMS, ATOM_SPACE, SWEEPS, NAMES_FREED, FUNCTORS, FUNCTOR_SPACE,
       MODULES, PREDICATES, CLAUSES, CODES, HEAP, CLAUSE_SWEEPS, CLAUSES_FREED, INDEXES, INDEXES_DROPPED,
       OWN_TABLES, SHARED_TABLES,
       TERMS, TERMS_USED, GOALS, GOALS_USED, TRAIL, TRAIL_USED, STACKS, STACK_BOUND, C_STACK,
       MORE_TERMS, MORE_GOALS, MORE_BINDINGS };
static const struct {
    const char *key;
    int what;
} counts[] = {{"inferences", INFERENCES}, {"self_inferences", OWN_INFERENCES},
              {"errors", ERRORS}, {"warnings", WARNINGS},
              {"atom_space", ATOM_SPACE}, {"functors", FUNCTORS}, {"functor_space", FUNCTOR_SPACE},
              {"codes", CODES}, {"heapused", HEAP}, {"cgc", CLAUSE_SWEEPS}, {"cgc_gained", CLAUSES_FREED},
              {"indexes_created", INDEXES}, {"indexes_destroyed", INDEXES_DROPPED},
              {"table_space_used", OWN_TABLES}, {"shared_table_space_used", SHARED_TABLES},
              {"threads_created", THREADS_MADE}, {"threads_peak", MOST_THREADS},
              {"engines_created", ENGINES_MADE},
              {"atoms", ATOMS}, {"modules", MODULES}, {"predicates", PREDICATES},
              {"clauses", CLAUSES}, {"global", TERMS}, {"globalused", TERMS_USED}, {"local", GOALS},
              {"localused", GOALS_USED}, {"trail", TRAIL}, {"trailused", TRAIL_USED},
              {"stack", STACKS}, {"stack_limit", STACK_BOUND}, {"c_stack", C_STACK}, {"threads", THREADS},
              {"engines", ENGINES}, {"agc", SWEEPS}, {"agc_gained", NAMES_FREED},
              {"global_shifts", MORE_TERMS}, {"local_shifts", MORE_GOALS},
              {"trail_shifts", MORE_BINDINGS}};
/* By how many blocks an area is larger than at first. */
static uint64_t expansions(const Arena *area) {
    uint64_t blocks = (uint64_t)area->block_count + area->spare_block_count;
    return blocks ? blocks - 1 : 0;
}
/* Attribute each byte to its own area. The bindings builder also owns
 * lookup vectors and frame directories. Only its undo records are trail. */
static size_t area_size(const Arena *area, bool reserved) {
    if (!area)
        return 0;
    return (reserved ? area->reserved_bytes : area->live_bytes) + area->external_bytes;
}
static size_t local_cells(const Scan *s) {
    return s->continuation_bytes + s->slot_bytes;
}
static size_t trail_size(PlRunStorage area, bool reserved) {
    const PlControl *run = area.run;
    const BindingsBuilder *bb = &run->scan->search.bindings;
    size_t n = reserved ? bindings_builder_records_capacity_bytes(bb)
                        : bindings_builder_records_bytes(bb);
    n += (reserved ? run->trail_cap : run->trailed) * sizeof(*run->trail);
    if (run->undo_log)
        n += area_size(&run->undo_log->store, reserved);
    if (area.globals)
        n += (reserved ? area.globals->room : area.globals->assignments) * sizeof(*area.globals->history);
    return n;
}
/* How far an area has grown. The blocks of terms and goals are added one by one, and the stack of
 * alternatives and the tables of the bindings double in size. */
static uint64_t level(PlRunStorage area, int what) {
    const PlControl *run = area.run;
    if (what == MORE_TERMS)
        return expansions(&run->scan->terms);
    uint64_t n = what == MORE_GOALS ? expansions(area.heap) : 0;
    size_t size = what == MORE_GOALS ? run->capacity
                                     : bindings_builder_owned_vector_bytes(&run->scan->search.bindings);
    for (size_t least = what == MORE_GOALS ? 16 : 4096; size > least; size /= 2)
        ++n;
    return n;
}
/* An area that a collection has made smaller grows again, and all its growths count. Only up to
 * about two megabytes, that is so many blocks or doublings, it counts as if it had kept its size,
 * as the stacks of SWI-Prolog do. */
static uint64_t growths(PlRunStorage area, int what) {
    const PlGrowth *g = &area.run->growth[what - MORE_TERMS];
    uint64_t now = level(area, what);
    return g->events + (now > g->level ? now - g->level : 0);
}
void pl_note_growth(Pl *p) {
    static const uint64_t small[] = {32, 32, 9};
    PlRunStorage area = {.run = &p->run, .heap = p->heap};
    for (int what = MORE_TERMS; what <= MORE_BINDINGS; what++) {
        PlGrowth *g = &p->run.growth[what - MORE_TERMS];
        uint64_t now = level(area, what), most = small[what - MORE_TERMS];
        uint64_t kept = g->level < most ? g->level : most;
        *g = (PlGrowth){now > kept ? now : kept, growths(area, what)};
    }
}
static uint64_t number_of(Pl *p, const PlTask *task, int what) {
    uint64_t n = 0;
    struct rlimit limit;
    PlRunStorage area = pl_task_storage(p, task);
    const PlControl *run = area.run;
    if ((!run || !run->scan) && ((what >= TERMS && what <= TRAIL_USED) || what >= MORE_TERMS))
        return 0;
    switch (what) {
    case THREADS: return 1 + p->workers;
    case THREADS_MADE: return 1 + p->statistics.threads;
    case MOST_THREADS: return 1 + p->statistics.most_threads;
    case ENGINES_MADE: return p->statistics.engines;
    case ENGINES:
        for (const PlTask *t = p->tasks; t; t = t->next)
            n += !t->thread && pl_task_live(t);
        return n;
    case ERRORS: return p->statistics.errors;
    case WARNINGS: return p->statistics.warnings;
    case INFERENCES:
        return number_of(p, task, OWN_INFERENCES) + (task ? task->joined_steps : p->statistics.joined_steps);
    case OWN_INFERENCES:
        if (task || p->run.self)
            return run ? run->steps - run->others : 0;
        /* Every query counts its own steps. */
        n = p->run.steps - p->run.others;
        if (n < p->statistics.last_steps)
            p->statistics.steps += p->statistics.last_steps;
        p->statistics.last_steps = n;
        return p->statistics.steps + n;
    case ATOMS: return pl_names_in_view(p);
    case ATOM_SPACE: {
        SymbolId end = atomic_load_explicit(&p->symbols->entry_len, memory_order_acquire);
        for (SymbolId i = 1; i < end; ++i)
            n += sizeof(SymbolEntry) + symbol_len(p->symbols, i) + 1;
        return n;
    }
    case SWEEPS: return p->names.sweeps;
    case NAMES_FREED: return p->statistics.names_freed;
    case FUNCTORS: return pl_functor_count(p);
    case FUNCTOR_SPACE: return 2 * sizeof(uint64_t) * pl_functor_count(p);
    case CODES: return number_of(p, task, HEAP) / sizeof(void *);
    case HEAP:
        return arena_accounted_live_bytes(&p->db) + arena_accounted_live_bytes(&p->clauses->arena);
    case CLAUSE_SWEEPS: return p->statistics.clause_sweeps;
    case CLAUSES_FREED: return p->statistics.clauses_freed;
    case INDEXES: return pl_clause_indexes(p) + p->statistics.indexes_dropped;
    case INDEXES_DROPPED: return p->statistics.indexes_dropped;
    case OWN_TABLES:
    case SHARED_TABLES: return pl_table_space(p, what == SHARED_TABLES);
    case MODULES: return pl_module_count(p);
    case PREDICATES:
    case CLAUSES:
        for (const Pred *pred = p->predicates.first; pred; pred = pred->later)
            if (!pred->imported)
                n += what == CLAUSES ? pred->all.count : pred->defined;
        return n;
    case TERMS:
    case TERMS_USED:
        return area_size(&run->scan->terms, what == TERMS) +
               area_size(run->scan->survivor, what == TERMS) +
               area_size(run->scan->kept, what == TERMS) - local_cells(run->scan);
    case GOALS:
    case GOALS_USED:
        return area_size(area.heap, what == GOALS) + local_cells(run->scan) +
               (what == GOALS ? run->capacity : run->depth) * sizeof(Choice);
    case TRAIL:
    case TRAIL_USED: return trail_size(area, what == TRAIL);
    case STACKS: return task || p->run.self ? pl_task_bytes(p, task) : pl_stack_bytes(p);
    case STACK_BOUND: return area.limit;
    case MORE_TERMS:
    case MORE_GOALS:
    case MORE_BINDINGS: return growths(area, what);
    case C_STACK:
        return getrlimit(RLIMIT_STACK, &limit) || limit.rlim_cur > INT64_MAX ? 0 : limit.rlim_cur;
    default: return 0;
    }
}
/* Public SWI parameters are in cells. A fresh worker has its own
 * settings. The default allocator already reserves space for unwind;
 * an explicitly increased spare is withheld from the ordinary grant. */
static const PlStackParameters initial_stack[PL_STACK_AREAS] = {
    [PL_STACK_LOCAL] = {.spare = 1553, .min_free = 1041},
    [PL_STACK_GLOBAL] = {.spare = 512, .min_free = 256, .low = 32768, .factor = 3},
    [PL_STACK_TRAIL] = {.spare = 256, .min_free = 256, .low = 32768, .factor = 3}
};
static const unsigned stack_use[PL_STACK_AREAS] = {GOALS_USED, TERMS_USED, TRAIL_USED};
static const unsigned stack_space[PL_STACK_AREAS] = {GOALS, TERMS, TRAIL};

static size_t cell_bytes(size_t cells) {
    return cetta_gc_budget_product(cells, sizeof(uintptr_t));
}
static size_t used_cells(size_t bytes) {
    return bytes / sizeof(uintptr_t) + (bytes % sizeof(uintptr_t) != 0);
}
size_t pl_stack_grant(const Pl *p, size_t requested) {
    size_t extra = 0;
    for (unsigned i = 0; i < PL_STACK_AREAS; ++i) {
        size_t spare = p->stacks.settings[i].spare;
        if ((p->stacks.active & (1u << i)) && spare > initial_stack[i].spare)
            extra = cetta_gc_budget_add(extra, spare - initial_stack[i].spare);
    }
    /* A setting cannot consume the workspace needed to change it back. */
    size_t minimum = 1u << 14, reserve = cell_bytes(extra);
    if (requested <= minimum)
        return requested;
    return requested - minimum > reserve ? requested - reserve : minimum;
}

void pl_note_stack_use(Pl *p) {
    for (unsigned i = 0; i < PL_STACK_AREAS; ++i)
        if (p->stacks.active & (1u << i))
            p->stacks.retained[i] = used_cells(number_of(p, p->run.self, stack_use[i]));
}
bool pl_stack_pressure(Pl *p) {
    for (unsigned i = 0; i < PL_STACK_AREAS; ++i) {
        if (!(p->stacks.active & (1u << i)))
            continue;
        const PlStackParameters *s = &p->stacks.settings[i];
        size_t used = used_cells(number_of(p, p->run.self, stack_use[i]));
        size_t capacity = number_of(p, p->run.self, stack_space[i]) / sizeof(uintptr_t);
        size_t minimum = cetta_gc_budget_add(s->min_free, s->spare);
        if (used > p->stacks.retained[i] &&
            cetta_gc_stack_pressure(used, capacity, p->stacks.retained[i],
                                    minimum, s->low, s->factor))
            return true;
    }
    return false;
}

/* The public relation supplies the order of its keys. Read the active
 * execution on each retry. Validate a write before changing any area. */
static bool stack_parameter(Pl *p, const PlCall *call) {
    Atom *area = pl_value(p, call->args[0]), *key = pl_value(p, call->args[1]);
    unsigned i;
    if (pl_has(area, "local", 0))
        i = PL_STACK_LOCAL;
    else if (pl_has(area, "global", 0))
        i = PL_STACK_GLOBAL;
    else if (pl_has(area, "trail", 0))
        i = PL_STACK_TRAIL;
    else
        return pl_atom_existence(p, "stack", area);
    unsigned bit = 1u << i;
    PlStackParameters s = p->stacks.active & bit ? p->stacks.settings[i] : initial_stack[i];
    bool limit = pl_has(key, "limit", 0), factor = pl_has(key, "factor", 0);
    size_t *field = pl_has(key, "spare", 0) ? &s.spare :
                    pl_has(key, "min_free", 0) ? &s.min_free :
                    pl_has(key, "low", 0) ? &s.low : NULL;
    if (!field && !limit && !factor)
        return pl_atom_domain(p, "stack_parameter", key);
    if (!call->signature->variant)
        return meet(p, call->args[2], factor ? pl_integer_atom(p, s.factor)
                                              : pl_size_atom(p, limit ? p->requested_stack : *field));
    if (limit) {
        size_t value;
        if (!pl_size_argument(p, call->args[2], &value))
            return false;
        if (value < (1u << 14))
            return pl_atom_permission(p, "limit", "stacks", call->args[2]);
        pl_set_stack_limit(p, value);
    } else {
        if (factor) {
            int64_t value;
            if (!pl_int_argument(p, call->args[2], &value))
                return false;
            s.factor = (int)value;
        } else if (!pl_size_argument(p, call->args[2], field))
            return false;
        const PlStackParameters *d = &initial_stack[i];
        if (s.spare == d->spare && s.min_free == d->min_free &&
            s.low == d->low && s.factor == d->factor)
            p->stacks.active &= ~bit;
        else
            p->stacks.active |= bit;
        p->stacks.settings[i] = s;
        pl_set_stack_limit(p, p->requested_stack);
    }
    return pl_ask_collection(p);
}

/* Those with a time in seconds. */
static double task_cpu(const Pl *p, const PlTask *task) {
    if (!task)
        return p->run.self ? p->statistics.coordinator_cpu : pl_thread_cputime();
    return task->cpu + (task == p->run.self && task->entered
                        ? pl_thread_cputime() - task->entered : 0);
}
static bool time_of(const Pl *p, const PlTask *task, Name key, double *time) {
    *time = 0;
    /* What a thread did counts for the one that joins it. */
    if (!strcmp(key, "cputime"))
        *time = task_cpu(p, task) + (task ? task->joined_cpu : p->statistics.joined_cpu);
    else if (!strcmp(key, "self_cputime"))
        *time = task_cpu(p, task);
    else if (!strcmp(key, "thread_cputime"))
        *time = p->statistics.finished_cpu;
    else if (!strcmp(key, "agc_time"))
        *time = p->statistics.sweeping;
    else if (!strcmp(key, "cgc_time"))
        *time = p->statistics.clearing;
    else if (!strcmp(key, "process_cputime"))
        *time = seconds(CLOCK_PROCESS_CPUTIME_ID);
    else if (!strcmp(key, "epoch") || !strcmp(key, "process_epoch"))
        *time = task && !strcmp(key, "epoch") ? task->started : p->statistics.started;
    else
        return !strcmp(key, "shift_time");
    return true;
}
/* Those with a list: mostly a time and how much of it has passed since the previous
 * reading. The time of runtime leaves out collections. */
static unsigned list_of(Pl *p, PlTask *task, Name key, int64_t items[4]) {
    double now;
    struct rusage used;
    int64_t *last;
    if (!strcmp(key, "runtime")) {
        items[0] = (int64_t)((task_cpu(p, task) -
                        (task ? task->collecting : p->statistics.collecting)) * 1000);
        last = task ? &task->last_runtime : &p->statistics.last_runtime;
    } else if (!strcmp(key, "system_time") && !getrusage(RUSAGE_SELF, &used)) {
        items[0] = (int64_t)used.ru_stime.tv_sec * 1000 + used.ru_stime.tv_usec / 1000;
        last = &p->statistics.last_system;
    } else if (!strcmp(key, "real_time") && cetta_wall_time(&now)) {
        items[0] = (int64_t)now;
        last = &p->statistics.last_real;
    } else if (!strcmp(key, "walltime") && cetta_wall_time(&now)) {
        items[0] = (int64_t)((now - (task ? task->started : p->statistics.started)) * 1000);
        last = task ? &task->last_wall : &p->statistics.last_wall;
    } else if (!strcmp(key, "stacks")) {
        items[0] = (int64_t)number_of(p, task, TERMS_USED);
        items[1] = (int64_t)number_of(p, task, GOALS_USED);
        return 2;
    } else if (!strcmp(key, "global_stack") || !strcmp(key, "local_stack") ||
               !strcmp(key, "trail")) {
        int area = *key == 'g' ? TERMS : *key == 'l' ? GOALS : TRAIL;
        int used = *key == 'g' ? TERMS_USED : *key == 'l' ? GOALS_USED : TRAIL_USED;
        items[0] = (int64_t)number_of(p, task, used);
        items[1] = (int64_t)number_of(p, task, area) - items[0];
        return 2;
    } else if (!strcmp(key, "garbage_collection")) {
        items[0] = (int64_t)(task ? task->collections : p->statistics.collections);
        items[1] = (int64_t)(task ? task->freed : p->statistics.freed);
        items[2] = (int64_t)((task ? task->collecting : p->statistics.collecting) * 1000);
        items[3] = (int64_t)(task ? task->left : p->statistics.left);
        return 4;
    } else if (!strcmp(key, "atom_garbage_collection")) {
        /* The text of a name stays, so no bytes are gained. */
        items[0] = (int64_t)p->names.sweeps;
        items[1] = 0;
        items[2] = (int64_t)(p->statistics.sweeping * 1000);
        return 3;
    } else if (!strcmp(key, "clause_garbage_collection")) {
        items[0] = (int64_t)p->statistics.clause_sweeps;
        items[1] = (int64_t)p->statistics.clauses_freed;
        items[2] = (int64_t)(p->statistics.clearing * 1000);
        return 3;
    } else if (!strcmp(key, "program")) {
        items[0] = (int64_t)number_of(p, task, HEAP);
        items[1] = 0;
        return 2;
    } else if (!strcmp(key, "memory") || !strcmp(key, "core")) {
        struct rlimit limit;
        items[0] = getrusage(RUSAGE_SELF, &used) ? 0 : used.ru_idrss;
        items[1] = getrlimit(RLIMIT_DATA, &limit) ? 0
                   : limit.rlim_cur == RLIM_INFINITY || limit.rlim_cur > INT64_MAX ? -1
                                                                                   : (int64_t)limit.rlim_cur;
        return 2;
    } else if (!strcmp(key, "stack_shifts")) {
        items[0] = (int64_t)number_of(p, task, MORE_TERMS);
        items[1] = (int64_t)number_of(p, task, MORE_GOALS);
        items[2] = 0;
        return 3;
    } else
        return 0;
    items[1] = items[0] - *last;
    *last = items[0];
    return 2;
}
/* As in SWI-Prolog, only a key with a list accepts one, and a shorter one takes the
 * first items. */
bool pl_task_statistics(Pl *p, PlTask *task, const PlCall *call) {
    const Atom *v = pl_value(p, call->args[0]);
    PlListWalk walk = pl_walk_list(call->args[1]);
    Atom *item;
    PlListPart part = pl_next_item(p, &walk, &item);
    if (v->kind != ATOM_SYMBOL && !cetta_term_is_nil(v, p->run.scan->constructors))
        return pl_atom_type(p, "atom", call->args[0]);
    Name key = v->kind == ATOM_SYMBOL ? pl_symbol_spelling(p, atom_symbol_current_id(v)) : "[]";
    if (part != PL_ITEM && part != PL_LIST_END) {
        double time;
        if (time_of(p, task, key, &time))
            return meet(p, call->args[1], pl_float_atom(p, time));
        for (size_t i = 0; i < sizeof(counts) / sizeof(*counts); ++i)
            if (!strcmp(key, counts[i].key))
                return meet(p, call->args[1],
                            pl_integer_atom(p, (int64_t)number_of(p, task, counts[i].what)));
    }
    int64_t numbers[4];
    unsigned n = list_of(p, task, key, numbers), i = 0;
    if (!n)
        return pl_atom_domain(p, "statistics_key", call->args[0]);
    for (; part == PL_ITEM && i < n; part = pl_next_item(p, &walk, &item))
        if (!meet(p, item, pl_integer_atom(p, numbers[i++])))
            return false;
    if (part != PL_LIST_OPEN)
        return part == PL_LIST_END;
    Atom *items[4];
    for (unsigned j = i; j < n; ++j)
        items[j] = pl_integer_atom(p, numbers[j]);
    return meet(p, walk.rest, pl_atom_list(p, items + i, n - i, NULL));
}

static bool statistics(Pl *p, const PlCall *call) {
    return pl_task_statistics(p, p->run.self, call);
}

/* Normalisation is an optional text operation. The reader and the
 * predicates of library(unicode) use the same provider. Character
 * classes for the grammar always come from CeTTa's Unicode tables. */
#if defined(__has_include)
#if __has_include(<utf8proc.h>) && defined(__linux__)
#include <utf8proc.h>
#endif
#endif
static bool no_unicode(Pl *p) {
    return pl_error(p, "existence_error", "library", atom(p, "unicode"));
}
#ifdef UTF8PROC_VERSION_MAJOR
static struct {
    __typeof__(&utf8proc_decompose) decompose;
    __typeof__(&utf8proc_reencode) encode;
    __typeof__(&utf8proc_unicode_version) version;
} unicode_api;
static void find_unicode(void) {
    void *lib = dlopen("libutf8proc.so.3", RTLD_NOW | RTLD_LOCAL);
    if (!lib)
        lib = dlopen("libutf8proc.so.2", RTLD_NOW | RTLD_LOCAL);
    if (lib) {
        unicode_api.decompose = dlsym(lib, "utf8proc_decompose");
        unicode_api.encode = dlsym(lib, "utf8proc_reencode");
        unicode_api.version = dlsym(lib, "utf8proc_unicode_version");
    }
}
bool pl_has_unicode(void) {
    static pthread_once_t once = PTHREAD_ONCE_INIT;
    pthread_once(&once, find_unicode);
    return unicode_api.decompose && unicode_api.encode && unicode_api.version;
}
/* Allocate in the caller's region. A failed symbol allocation cannot
 * leave a normalised buffer outside the query's lifetime. */
static const char *map_text(Pl *p, const void *input, size_t *len, int flags, Atom *options) {
    if (*len > PTRDIFF_MAX)
        pl_exhausted();
    const uint8_t *bytes = *len ? input : (const void *)"";
    ptrdiff_t n = unicode_api.decompose(bytes, *len, NULL, 0, flags);
    if (n >= 0) {
        if ((size_t)n > (SIZE_MAX / sizeof(int32_t)) - 1)
            pl_exhausted();
        int32_t *buffer = pl_raw(&p->scratch, ((size_t)n + 1) * sizeof(*buffer));
        n = unicode_api.decompose(bytes, *len, buffer, n, flags);
        if (n >= 0)
            n = unicode_api.encode(buffer, n, flags);
        if (n >= 0) {
            uint8_t *out = (uint8_t *)buffer;
            *len = (size_t)n;
            if ((flags & UTF8PROC_CHARBOUND) && memchr(out, 255, *len)) {
                /* The library uses a raw FF byte as a separator. In a
                 * Prolog atom it denotes the character U+00FF. */
                if (*len > SIZE_MAX / 2)
                    pl_exhausted();
                uint8_t *text = pl_raw(&p->scratch, 2 * *len);
                size_t used = 0;
                for (size_t i = 0; i < *len; ++i) {
                    if (out[i] == 255) {
                        text[used++] = 0xc3;
                        text[used++] = 0xbf;
                    } else
                        text[used++] = out[i];
                }
                out = text;
                *len = used;
            }
            return (const char *)out;
        }
    }
    if (n == UTF8PROC_ERROR_NOMEM || n == UTF8PROC_ERROR_OVERFLOW)
        pl_exhausted();
    if (n == UTF8PROC_ERROR_INVALIDOPTS && options)
        pl_atom_domain(p, "unicode_map_options", options);
    else
        pl_error(p, "representation_error", "encoding", NULL);
    return NULL;
}
static bool unicode_map(Pl *p, const PlCall *call) {
    static const struct { Name name; int mask; } modes[] = {
        {"stable", UTF8PROC_STABLE}, {"compat", UTF8PROC_COMPAT},
        {"compose", UTF8PROC_COMPOSE}, {"decompose", UTF8PROC_DECOMPOSE},
        {"ignore", UTF8PROC_IGNORE}, {"rejectna", UTF8PROC_REJECTNA},
        {"nlf2ls", UTF8PROC_NLF2LS}, {"nlf2ps", UTF8PROC_NLF2PS}, {"nlf2lf", UTF8PROC_NLF2LF},
        {"stripcc", UTF8PROC_STRIPCC}, {"casefold", UTF8PROC_CASEFOLD},
        {"charbound", UTF8PROC_CHARBOUND}, {"lump", UTF8PROC_LUMP}, {"stripmark", UTF8PROC_STRIPMARK}
    };
    if (!pl_has_unicode())
        return no_unicode(p);
    CettaText input;
    if (!pl_argument_text(p, call->args[0], PL_TEXT_LIST, "string", &input))
        return false;
    int flags = 0;
    PlListWalk walk = pl_walk_list(call->args[2]);
    Atom *option;
    Name name;
    for (Atom *v; (v = pl_next_option(p, &walk, &option, &name));) {
        size_t i = 0;
        while (i < sizeof(modes) / sizeof(*modes) && strcmp(name, modes[i].name))
            ++i;
        if (i == sizeof(modes) / sizeof(*modes))
            return pl_atom_domain(p, "unicode_mapping", option);
        bool on;
        if (!pl_switch(p, v, &on))
            return false;
        flags = on ? flags | modes[i].mask : flags & ~modes[i].mask;
    }
    if (p->error)
        return false;
    size_t n = input.len;
    const char *out = map_text(p, input.bytes, &n, flags, call->args[2]);
    return out && meet(p, call->args[1], pl_text_atom(p, false, out, n));
}
Name pl_nfc(Pl *p, Name word) {
    if (!pl_has_unicode()) {
        no_unicode(p);
        return NULL;
    }
    ArenaMark mark = arena_mark(&p->scratch);
    size_t n = strlen(word);
    const char *out = map_text(p, word, &n, UTF8PROC_STABLE | UTF8PROC_COMPOSE, NULL);
    Name value = out ? intern(p, out) : NULL;
    arena_reset(&p->scratch, mark);
    return value;
}
static bool unicode_service(Pl *p, const PlCall *call) {
    if (!pl_has_unicode())
        return no_unicode(p);
    if (call->signature->arity)
        return meet(p, call->args[0], pl_symbol_atom(p, unicode_api.version()));
    p->normalizer_module = intern(p, "unicode");
    if (!p->loading_normalizer)
        pl_normalizer_installed(p);
    return true;
}
#else
bool pl_has_unicode(void) {
    return false;
}
static bool unicode_service(Pl *p, const PlCall *call) {
    (void)call;
    return no_unicode(p);
}
#define unicode_map unicode_service
Name pl_nfc(Pl *p, Name word) {
    (void)word;
    no_unicode(p);
    return NULL;
}
#endif

typedef struct {
    Pl *p;
    Atom *goal;
} UnicodeRequest;

static bool load_unicode(void *context) {
    UnicodeRequest *r = context;
    if (!cetta_prolog_query_atoms(r->p, r->goal, r->goal))
        return false;
    PlStatus status;
    do
        status = cetta_prolog_next(r->p, 1024);
    while (status == PL_PENDING);
    cetta_prolog_close(r->p);
    return status == PL_ANSWER;
}
/* The policy is set before scanning. Loading its provider must neither
 * borrow the reader's variables nor use the caller's choice points. */
bool pl_unicode_policy(Pl *p, Name mode) {
    if (!mode || *mode != 'n' || p->normalizer_module)
        return true;
    Atom *file = pl_term(p, "library", pl_symbol_atom(p, "unicode"));
    if (!p->loading_normalizer) {
        /* Its own store knows nothing of the parts of a term in this one. */
        UnicodeRequest request = {p, pl_ordered_image(p, pl_term(p, "use_module", file))};
        p->loading_normalizer = true;
        bool ok = pl_nested_query(p, load_unicode, &request);
        p->loading_normalizer = false;
        if (ok && p->normalizer_module) {
            pl_normalizer_installed(p);
            return true;
        }
    }
    return pl_atom_existence(p, "source_sink", file);
}

const PlSignature pl_host_operations[] = {
    {"$unicode_register", 0, PL_COMMAND, .holds = unicode_service},
    {"$unicode_version", 1, PL_COMMAND, .holds = unicode_service},
    {"$unicode_map", 3, PL_COMMAND, .holds = unicode_map},
    {"statistics", 2, PL_COMMAND, .holds = statistics},
    {"$stack_parameter", 3, PL_COMMAND, .holds = stack_parameter},
    {"$set_stack_parameter", 3, PL_PAUSES, .holds = stack_parameter, .variant = 1},
    {"$sha_hash", 3, PL_COMMAND, .holds = sha_hash},
    {"$process_create", 3, PL_PAUSES, .holds = process_create},
    {"$process_wait", 3, PL_PAUSES, .holds = process_wait},
    {"$process_kill", 2, PL_COMMAND, .holds = process_kill},
    {"$process_group_kill", 2, PL_COMMAND, .holds = process_kill, .variant = 1},
    {"$is_process", 1, PL_COMMAND, .holds = is_process},
    {"$process_id", 1, PL_COMMAND, .holds = process_id},
    {"$re_replace", 4, PL_COMMAND, .holds = re_replace},
    {"$random_state", 1, PL_COMMAND, .holds = random_state},
    {"$set_random_state", 1, PL_COMMAND, .holds = set_random_state},
    {"$new_random_state", 0, PL_COMMAND, .holds = new_random_state},
    {0}};
