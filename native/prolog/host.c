/* Native host operations shared by Prolog source and the PeTTa provider. */
#define _GNU_SOURCE
#include "internal.h"
#include "petta_runtime.h"
#include "petta_priority_heap.h"
#include <time.h>
#include <errno.h>
#include "utf8.h"
#include "native_sha256.h"
#include "text_source.h"
#include "src/library.h"
#include "library_fs.h"
#include "proc_child.h"
#include <sys/wait.h>
#include <sys/stat.h>
#include <unistd.h>

#if defined(__linux__)
#include <pthread.h>
#include <dlfcn.h>
#endif

#if defined(__has_include)
#if __has_include(<pcre2.h>) && !defined(__EMSCRIPTEN__)
#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>
#include <pthread.h>
#include <dlfcn.h>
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
static bool sha_hash(Pl *p, Term *call) {
    Term *method = arg(call, 0), *encoding = arg(call, 1), *data = arg(call, 2);
    if (pl_tag(method) == VARIABLE || pl_tag(encoding) == VARIABLE || pl_tag(data) == VARIABLE)
        return pl_instantiation(p);
    bool octets = has(encoding, "octet", 0);
    if (!octets && !has(encoding, "utf8", 0))
        return pl_domain(p, "encoding", encoding);
    if (!has(method, "sha1", 0) && !has(method, "sha224", 0) && !has(method, "sha256", 0) &&
        !has(method, "sha384", 0) && !has(method, "sha512", 0))
        return pl_domain(p, "algorithm", method);
    Name text = NULL;
    size_t size;
    if (is_atom(data) || pl_tag(data) == PL_TEXT_STRING) {
        text = pl_as_text(p, data);
        size = strlen(text);
    } else if (pl_is_cell(p, data) || pl_is_nil(p, data)) {
        if (!pl_items(p, data, false, NULL, &size))
            return false;
    } else
        return pl_type(p, "string", data);

    ArenaMark mark = arena_mark(&p->scratch);
    if (size > SIZE_MAX / 4)
        pl_exhausted();
    uint8_t *bytes = pl_raw(&p->scratch, size ? 4 * size : 1);
    size_t len = 0;
    bool codes = !text && size && !is_atom(arg(data, 0));
    while (text ? *text != 0 : pl_is_cell(p, data)) {
        int c;
        if (text)
            c = pl_code(&text);
        else {
            c = pl_character(p, arg(data, 0), codes);
            data = arg(data, 1);
        }
        if (c < 0 || (octets && c > 255)) {
            arena_reset(&p->scratch, mark);
            return p->error ? false : pl_error(p, "representation_error", "encoding", NULL);
        }
        if (octets)
            bytes[len++] = (uint8_t)c;
        else
            len += cetta_utf8_encode(c, bytes + len);
    }
    uint8_t hash[64];
    size_t n = 0;
    if (has(method, "sha256", 0)) {
        CettaNativeSha256 state;
        cetta_native_sha256_init(&state);
        cetta_native_sha256_update(&state, bytes, len);
        cetta_native_sha256_finish(&state, hash);
        n = 32;
    } else {
#if defined(__linux__)
        static pthread_once_t once = PTHREAD_ONCE_INIT;
        pthread_once(&once, load_digests);
        if (digest && !digest(NULL, pl_name(method), NULL, bytes, len, hash, &n))
            n = 0;
#endif
    }
    arena_reset(&p->scratch, mark);
    if (!n)
        return pl_error(p, "existence_error", "digest", method);
    Term *result = nil(p);
    while (n)
        result = cons(p, integer(p, hash[--n]), result);
    return unify(p, arg(call, 3), result);
}

/* A pid is an observation, not permission to wait for an arbitrary host
 * child. The session owns each child until process_wait or shutdown.
 * Starting a process is an effect and survives a logical retry. */
typedef struct PlProcess {
    pid_t pid;
    struct PlProcess *next;
} PlProcess;

static int finish_process(PlProcess **link, bool cancel) {
    PlProcess *child = *link;
    *link = child->next;
    pid_t pid = child->pid;
    free(child);
    int status;
    pid_t got;
    do got = waitpid(pid, &status, cancel ? WNOHANG : 0); while (got < 0 && errno == EINTR);
    if (!got) {
        kill(pid, SIGKILL);
        do got = waitpid(pid, &status, 0); while (got < 0 && errno == EINTR);
    }
    return got == pid ? status : -1;
}

static Term *process_status(Pl *p, int status) {
    if (status < 0)
        return NULL;
    if (WIFEXITED(status))
        return unary(p, "exit", integer(p, WEXITSTATUS(status)));
    if (WIFSIGNALED(status))
        return unary(p, "killed", integer(p, WTERMSIG(status)));
    return NULL;
}

static bool wait_process(Pl *p, Term *id, Term *out) {
    if (pl_tag(id) != INTEGER)
        return pl_type(p, "integer", id);
    if (pl_i64(id) < 1)
        return pl_domain(p, "not_less_than_one", id);
    PlProcess **link = &p->processes;
    while (*link && (*link)->pid != pl_i64(id))
        link = &(*link)->next;
    Term *status = *link ? process_status(p, finish_process(link, false)) : NULL;
    return status ? unify(p, out, status) : pl_error(p, "system_error", NULL, NULL);
}

static Name process_word(Pl *p, Term *term) {
    Name text = has(term, "file", 1) ? pl_as_text(p, arg(term, 0)) : pl_atomic_text(p, term);
    if (text && strstr(text, "\xc0\x80")) {
        pl_domain(p, "zero_free_text", term);
        return NULL;
    }
    return text;
}

static bool process_list(Pl *p, Term *list, size_t *n) {
    Term *tail = pl_list_tail(list, n, true);
    if (!tail)
        return pl_type(p, "list", list);
    return pl_is_nil(p, tail) || pl_instantiation(p);
}

static Name process_argument(Pl *p, Term *item) {
    if (!has(item, "[|]", 2) && !pl_is_nil(p, item))
        return process_word(p, item);
    size_t n;
    if (!process_list(p, item, &n))
        return NULL;
    Name *parts = pl_raw(p->heap, n * sizeof(*parts));
    size_t size = 1;
    for (size_t i = 0; i < n; ++i, item = arg(item, 1)) {
        if (!(parts[i] = process_word(p, arg(item, 0))))
            return NULL;
        if (strlen(parts[i]) > SIZE_MAX - size)
            pl_exhausted();
        size += strlen(parts[i]);
    }
    char *result = pl_raw(p->heap, size), *end = result;
    for (size_t i = 0; i < n; ++i)
        end = stpcpy(end, parts[i]);
    *end = 0;
    return result;
}

extern char **environ;
static bool create_process(Pl *p, Term *spec, Term *args, Term *opts) {
    bool search = has(spec, "path", 1);
    Name name = process_word(p, search ? arg(spec, 0) : spec);
    if (!name)
        return false;
    char resolved[PATH_MAX];
    if (search) {
        if (!cetta_proc_find_program(name, resolved, sizeof resolved))
            return pl_error(p, "existence_error", "source_sink", spec);
        name = resolved;
    }
    size_t argc;
    if (!process_list(p, args, &argc) || !process_list(p, opts, NULL))
        return false;
    if (argc > SIZE_MAX / sizeof(char *) - 2)
        pl_exhausted();
    char **argv = pl_raw(p->heap, (argc + 2) * sizeof(*argv));
    argv[0] = (char *)name;
    for (size_t i = 1; i <= argc; i++, args = arg(args, 1))
        if (!(argv[i] = (char *)process_argument(p, arg(args, 0))))
            return false;
    argv[argc + 1] = NULL;
    Name cwd = ".";
    Term *id = NULL;
    FILE *io[3] = {p->user_in->file, p->user_out->file, p->err};
    for (; !pl_is_nil(p, opts); opts = arg(opts, 1)) {
        Term *opt = arg(opts, 0);
        if (pl_tag(opt) == VARIABLE)
            return pl_instantiation(p);
        if (has(opt, "process", 1)) {
            id = arg(opt, 0);
        } else if (has(opt, "cwd", 1)) {
            if (!(cwd = process_word(p, arg(opt, 0))))
                return false;
        } else {
            int k = has(opt, "stdin", 1) ? 0 : has(opt, "stdout", 1) ? 1 :
                    has(opt, "stderr", 1) ? 2 : -1;
            if (k < 0)
                return pl_domain(p, "process_option", opt);
            Term *v = arg(opt, 0);
            if (has(v, "null", 0))
                io[k] = NULL;
            else if (has(v, "stream", 1)) {
                Stream *s = pl_select_stream(p, arg(v, 0), k == 0, -1);
                if (!s)
                    return false;
                io[k] = s->file;
            } else if (!has(v, "std", 0))
                return pl_domain(p, "process_option", opt);
        }
    }
    int fd[3];
    for (int i = 0; i < 3; i++) {
        fd[i] = io[i] ? fileno(io[i]) : -1;
        if (io[i] && (fd[i] < 0 || (i && fflush(io[i]))))
            return pl_error(p, "system_error", NULL, NULL);
    }
    PlProcess *child = malloc(sizeof(*child));
    if (!child)
        pl_exhausted();
    int report[2];
    int sink = !io[1] || !io[2] ? open("/dev/null", O_WRONLY | O_CLOEXEC) : -1;
    if (((!io[1] || !io[2]) && sink < 0) || pipe2(report, O_CLOEXEC)) {
        if (sink >= 0)
            close(sink);
        free(child);
        return pl_error(p, "system_error", NULL, NULL);
    }
    pid_t pid = cetta_proc_start(name, argv, environ, cwd, fd[0],
                                 io[1] ? fd[1] : sink, io[2] ? fd[2] : sink, report[1]);
    close(report[1]);
    if (sink >= 0)
        close(sink);
    int error[2] = {0};
    ssize_t n;
    do n = read(report[0], error, sizeof error); while (n < 0 && errno == EINTR);
    close(report[0]);
    if (pid < 0) {
        free(child);
        return pl_error(p, "resource_error", "processes", NULL);
    }
    *child = (PlProcess){pid, p->processes};
    p->processes = child;
    if (n != 0) {
        finish_process(&p->processes, true);
        if (error[0] == CETTA_PROC_CHILD_EXEC && error[1] == ENOENT)
            return pl_error(p, "existence_error", "source_sink", spec);
        return pl_error(p, "system_error", NULL, NULL);
    }
    if (id) {
        if (unify(p, id, integer(p, pid)))
            return true;
        finish_process(&p->processes, true);
        return false;
    }
    int status = finish_process(&p->processes, false);
    if (!status)
        return true;
    Term *out = process_status(p, status);
    return out ? pl_error(p, "process_error", name, out) : pl_error(p, "system_error", NULL, NULL);
}

void pl_host_free(Pl *p) {
    pl_free_temporary(p);
    while (p->processes)
        finish_process(&p->processes, true);
    pl_free_host_locale(p);
}
/* Copy an owned UTF-8 buffer to a CeTTa string. Release the buffer
 * before unification, which may rewind the execution heap. */
static bool bind_bytes(Pl *p, Term *out, uint8_t *bytes, size_t n) {
    for (size_t i = 0; i < n;) {
        uint32_t scalar, width;
        if (!cetta_utf8_decode_one(bytes, n, i, &scalar, &width)) {
            free(bytes);
            return pl_error(p, "representation_error", "character", NULL);
        }
        i += width;
    }
    if (n > CETTA_STRING_BYTES_MAX || !arena_try_reserve(p->heap, n + sizeof(Atom) + 32)) {
        free(bytes);
        pl_exhausted();
    }
    Atom *value = atom_string_n(p->heap, (const char *)bytes, n);
    free(bytes);
    if (!value)
        pl_exhausted();
    return unify(p, out, pl_owned_leaf(p, value));
}
/* PCRE2 is optional. Only a request for regular expressions loads it.
 * No compiled pattern or caller-owned buffer survives a call. */
#ifdef PCRE2_CODE_UNIT_WIDTH
static struct {
    __typeof__(pcre2_compile) *compile;
    __typeof__(pcre2_substitute) *substitute;
    __typeof__(pcre2_code_free) *release;
} regex;
static void load_regex(void) {
    void *lib = dlopen("libpcre2-8.so.0", RTLD_NOW | RTLD_LOCAL);
    if (!lib)
        return;
    regex.compile = dlsym(lib, "pcre2_compile_8");
    regex.substitute = dlsym(lib, "pcre2_substitute_8");
    regex.release = dlsym(lib, "pcre2_code_free_8");
    if (!regex.compile || !regex.substitute || !regex.release) {
        dlclose(lib);
        regex.compile = NULL;
    }
}
static bool host_regex(void) {
    static pthread_once_t once = PTHREAD_ONCE_INIT;
    pthread_once(&once, load_regex);
    return regex.compile != NULL;
}
static bool replace(Pl *p, Term *t) {
    Term *pattern = arg(t, 0);
    uint32_t flags = PCRE2_UTF, mode = PCRE2_SUBSTITUTE_OVERFLOW_LENGTH;
    if (has(pattern, "/", 2)) {
        Term *opts = arg(pattern, 1);
        Name s = pl_as_text(p, opts);
        if (!s)
            return false;
        for (; *s; s++)
            switch (*s) {
            case 'i': flags |= PCRE2_CASELESS; break;
            case 'm': flags |= PCRE2_MULTILINE; break;
            case 's': flags |= PCRE2_DOTALL; break;
            case 'x': flags |= PCRE2_EXTENDED; break;
            case 'g': mode |= PCRE2_SUBSTITUTE_GLOBAL; break;
            default: return pl_domain(p, "regex_options", opts);
            }
        pattern = arg(pattern, 0);
    }
    Name values[3];
    size_t lengths[3];
    for (unsigned i = 0; i < 3; i++) {
        Term *value = i ? arg(t, i) : pattern;
        Name s = pl_as_text(p, value);
        if (!s)
            return false;
        if (strchr(s, 0xc0)) {
            Atom *string = pl_leaf_atom(pl_string_text(p, s));
            values[i] = string->ground.sval;
            lengths[i] = atom_string_len(string);
        } else {
            values[i] = s;
            lengths[i] = strlen(s);
        }
    }
    int err;
    size_t pos;
    pcre2_code *code = regex.compile((PCRE2_SPTR)values[0], lengths[0], flags, &err, &pos, NULL);
    if (!code)
        return pl_domain(p, "regex", pattern);
    size_t n = lengths[2] + 1;
    uint8_t *bytes = NULL;
    for (int pass = 0; pass < 2; pass++) {
        if (n > CETTA_STRING_BYTES_MAX + 1u || !(bytes = malloc(n))) {
            regex.release(code);
            pl_exhausted();
        }
        err = regex.substitute(code, (PCRE2_SPTR)values[2], lengths[2], 0, mode, NULL, NULL,
                               (PCRE2_SPTR)values[1], lengths[1], bytes, &n);
        if (err != PCRE2_ERROR_NOMEMORY)
            break;
        free(bytes);
        bytes = NULL;
    }
    regex.release(code);
    if (err < 0) {
        free(bytes);
        if (err == PCRE2_ERROR_NOMEMORY)
            pl_exhausted();
        return pl_domain(p, "regex_replacement", arg(t, 1));
    }
    return bind_bytes(p, arg(t, 3), bytes, n);
}
#else
static bool host_regex(void) {
    return false;
}
#endif

static double seconds(clockid_t clock) {
    struct timespec t;
    return clock_gettime(clock, &t) ? 0.0 : (double)t.tv_sec + (double)t.tv_nsec / 1e9;
}
double pl_thread_cputime(void) {
    return seconds(CLOCK_THREAD_CPUTIME_ID);
}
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
/* The state as an integer without a sign. */
static bool random_state(Pl *p, Term *call) {
    uint64_t state = 0;
    if (has(call, "new_random_state", 0)) {
        struct timespec now;
        clock_gettime(CLOCK_REALTIME, &now);
        state = (uint64_t)now.tv_sec * UINT64_C(1000000007) ^ (uint64_t)now.tv_nsec << 20 ^ (uint64_t)getpid();
        return cetta_random_restart(generator(p), state);
    }
    Term *value = arg(call, 0);
    if (has(call, "random_state", 1))
        return cetta_random_state(generator(p), &state) &&
               unify(p, value, integer(p, (int64_t)state));
    return cetta_random_restart(generator(p), (uint64_t)pl_i64(value));
}
/* SWI-Prolog's statistics/2 for the keys this engine measures. CPU time is
 * the calling thread's, and runtime leaves out collections. A pair adds the
 * change since the previous reading of the same key. As in SWI, only a key
 * with a pair accepts a list; a shorter list takes the pair's first items. */
static bool statistics(Pl *p, Term *key, Term *value) {
    if (pl_tag(key) == VARIABLE)
        return pl_instantiation(p);
    if (!is_atom(key) && !pl_is_nil(p, key))
        return pl_type(p, "atom", key);
    Name name = pl_name(key);
    bool list = pl_is_cell(p, value) || pl_is_nil(p, value);
    double cpu = pl_thread_cputime(), wall;
    int64_t total, change;
    if (!list && !strcmp(name, "cputime"))
        return unify(p, value, real(p, cpu));
    if (!list && !strcmp(name, "process_cputime"))
        return unify(p, value, real(p, seconds(CLOCK_PROCESS_CPUTIME_ID)));
    if (!list && !strcmp(name, "errors"))
        return unify(p, value, integer(p, (int64_t)p->statistics.errors));
    if (!list && !strcmp(name, "warnings"))
        return unify(p, value, integer(p, (int64_t)p->statistics.warnings));
    if (!list && !strcmp(name, "inferences")) {
        /* Every query counts its own steps. */
        if (p->run.steps < p->statistics.last_steps)
            p->statistics.steps += p->statistics.last_steps;
        p->statistics.last_steps = p->run.steps;
        return unify(p, value, integer(p, (int64_t)(p->statistics.steps + p->run.steps)));
    }
    if (!strcmp(name, "runtime")) {
        total = (int64_t)((cpu - p->statistics.collecting) * 1000.0);
        change = total - p->statistics.last_runtime;
        p->statistics.last_runtime = total;
    } else if (strcmp(name, "real_time") && strcmp(name, "walltime")) {
        /* SWI-Prolog names the predicate itself, unqualified, in this error. */
        if (!p->error)
            p->error = binary(p, "error", binary(p, "domain_error", atom(p, "statistics_key"), key),
                              binary(p, "context", pl_indicator(p, "statistics", 2), variable(p)));
        return false;
    } else if (!cetta_wall_time(&wall))
        return pl_error(p, "system_error", NULL, NULL);
    else if (*name == 'r') {
        total = (int64_t)wall;
        change = total - p->statistics.last_real;
        p->statistics.last_real = total;
    } else {
        total = (int64_t)((wall - p->statistics.started) * 1000.0);
        change = (int64_t)((wall - p->statistics.last_wall) * 1000.0);
        p->statistics.last_wall = wall;
    }
    Term *pair[] = {integer(p, total), integer(p, change)};
    unsigned i = 0;
    for (; i < 2 && pl_is_cell(p, value); value = arg(value, 1))
        if (!unify(p, arg(value, 0), pair[i++]))
            return false;
    return pl_tag(value) == VARIABLE ? unify(p, value, pl_list(p, pair + i, 2 - i)) : pl_is_nil(p, value);
}

static const struct {
    const char *name;
    unsigned arity;
} heap_predicates[] = {{"empty_heap", 1},
                       {"add_to_heap", 4},
                       {"get_from_heap", 4},
                       {"min_of_heap", 3},
                       {"heap_size", 2}};
bool pl_heap_op(const char *name, unsigned *arity) {
    for (size_t i = 0; i < sizeof(heap_predicates) / sizeof(heap_predicates[0]); i++)
        if (!strcmp(name, heap_predicates[i].name)) {
            *arity = heap_predicates[i].arity;
            return true;
        }
    return false;
}

static PlRelationResult heap_call(Arena *a, Atom **terms, unsigned n) {
    PettaPriorityHeapAnswer answer;
    switch (petta_priority_heap_relation(a, atom_expr(a, terms, n - 1), &answer)) {
    case PETTA_PRIORITY_HEAP_NO_ANSWER: return PL_RELATION_FAIL;
    case PETTA_PRIORITY_HEAP_DECLINED: return PL_RELATION_TYPE;
    case PETTA_PRIORITY_HEAP_CAPACITY: return PL_RELATION_MEMORY;
    case PETTA_PRIORITY_HEAP_ANSWER: break;
    }
    if (answer.key) {
        terms[2] = answer.key;
        terms[3] = answer.value;
    }
    terms[n - 1] = answer.result;
    return PL_RELATION_OK;
}
unsigned pl_host_arity(Name name, unsigned libraries) {
    static const struct {
        Name name;
        unsigned arity, library;
    } predicates[] = {{"get_time", 1, 0},
                      {"stamp_date_time", 3, 0},
                      {"format_time", 3, 0},
                      {"process_id", 1, PL_PROCESS},
                      {"process_create", 3, PL_PROCESS},
                      {"process_wait", 2, PL_PROCESS},
                      {"random_between", 3, PL_RANDOM},
                      {"atom_to_term", 3, 0},
                      {"string_length", 2, 0},
                      {"$text", 4, 0},
                      {"sub_string", 5, 0},
                      {"split_string", 4, 0},
                      {"atomic_list_concat", 3, 0},
                      {"string", 1, 0},
                      {"is_list", 1, 0},
                      {"=@=", 2, 0},
                      {"\\=@=", 2, 0},
                      {"cyclic_term", 1, 0}};
    for (size_t i = 0; i < sizeof(predicates) / sizeof(*predicates); i++)
        if (!strcmp(name, predicates[i].name) &&
            (!predicates[i].library || (libraries & predicates[i].library)))
            return predicates[i].arity;
    return !strcmp(name, "re_replace") && host_regex() ? 4 : 0;
}
bool pl_host_builtin(Pl *p, Term *call, unsigned libraries, bool *found) {
    bool done = pl_locale_service(p, call, found);
    if (*found)
        return done;
    *found = true;
    if (has(call, "sha_hash", 4))
        return sha_hash(p, call);
    unsigned arity;
    if ((libraries & PL_HEAPS) && pl_heap_op(pl_name(call), &arity) && arity == pl_arity(call)) {
        switch (pl_petta_relation(p, p->heap, call, heap_call)) {
        case PL_RELATION_MEMORY: pl_exhausted();
        case PL_RELATION_FAIL: return false;
        case PL_RELATION_TYPE: return pl_type(p, "heap", arg(call, 0));
        case PL_RELATION_OK: return true;
        }
    }
    if ((libraries & PL_PROCESS) && has(call, "process_create", 3))
        return create_process(p, arg(call, 0), arg(call, 1), arg(call, 2));
    if ((libraries & PL_PROCESS) && has(call, "process_wait", 2))
        return wait_process(p, arg(call, 0), arg(call, 1));
    if ((libraries & PL_PROCESS) && has(call, "process_id", 1))
        return unify(p, arg(call, 0), integer(p, getpid()));
    if (libraries & PL_FILESEX) {
        done = pl_path_service(p, call, found);
        if (*found)
            return done;
        *found = true;
    }
    if (has(call, "random_state", 1) || has(call, "set_random_state", 1) ||
        has(call, "new_random_state", 0))
        return random_state(p, call);
    if ((libraries & PL_RANDOM) && (has(call, "random_between", 3) || has(call, "random", 1))) {
        if (pl_arity(call) == 1)
            return unify(p, arg(call, 0),
                         real(p, (double)pl_random_between(p, 1, INT64_C(9007199254740991)) * 0x1p-53));
        Term *lo = arg(call, 0), *hi = arg(call, 1);
        if (pl_tag(lo) != INTEGER || pl_tag(hi) != INTEGER)
            return pl_type(p, "integer", pl_tag(lo) != INTEGER ? lo : hi);
        return pl_i64(lo) <= pl_i64(hi) &&
               unify(p, arg(call, 2), integer(p, pl_random_between(p, pl_i64(lo), pl_i64(hi))));
    }
#ifdef PCRE2_CODE_UNIT_WIDTH
    if (has(call, "re_replace", 4) && host_regex())
        return replace(p, call);
#endif
    if (has(call, "statistics", 2))
        return statistics(p, arg(call, 0), arg(call, 1));
    return pl_time_service(p, call, found);
}
