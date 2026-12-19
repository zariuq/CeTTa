/* Native host operations shared by Prolog source and the PeTTa provider. */
#define _GNU_SOURCE
#include "internal.h"
#include "petta_runtime.h"
#include <time.h>
#include <errno.h>
#include "utf8.h"
#include "text_source.h"
#include "src/library.h"
#include "library_fs.h"
#include <sys/stat.h>
#include <unistd.h>
#include <locale.h>

#if defined(__has_include)
#if __has_include(<pcre2.h>) && !defined(__EMSCRIPTEN__)
#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>
#include <pthread.h>
#include <dlfcn.h>
#endif
#endif

static bool number(Pl *p, Term *x, double *out) {
    if (pl_tag(x) == INTEGER)
        *out = (double)pl_i64(x);
    else if (pl_tag(x) == REAL)
        *out = pl_f64(x);
    else
        return pl_type(p, "number", x);
    return true;
}
static bool calendar(Pl *p, Term *x, Term *zone, double *instant, struct tm *tm) {
    if (!number(p, x, instant))
        return false;
    bool local = !zone || has(zone, "local", 0);
    int64_t west = 0;
    if (!local && !has(zone, "UTC", 0)) {
        if (pl_tag(zone) == VARIABLE)
            return pl_instantiation(p);
        if (pl_tag(zone) != INTEGER || pl_i64(zone) < -86400 || pl_i64(zone) > 86400)
            return pl_domain(p, "timezone", zone);
        west = pl_i64(zone);
    }
    double seconds = floor(*instant) - west;
    if (!isfinite(seconds) || seconds < -0x1p63 || seconds >= 0x1p63)
        return pl_domain(p, "time_stamp", x);
    time_t t = (int64_t)seconds;
    if ((double)t != seconds || !(local ? localtime_r(&t, tm) : gmtime_r(&t, tm)))
        return pl_domain(p, "time_stamp", x);
    if (!local) {
        tm->tm_gmtoff = -west;
        tm->tm_zone = west ? "-" : "UTC";
    }
    return true;
}

static bool stamp(Pl *p, Term *t) {
    double instant;
    struct tm tm;
    Term *zone = arg(t, 2);
    if (!calendar(p, arg(t, 0), zone, &instant, &tm))
        return false;
    bool local = has(zone, "local", 0);
    Term *fields[] = {integer(p, (int64_t)tm.tm_year + 1900),
                      integer(p, tm.tm_mon + 1),
                      integer(p, tm.tm_mday),
                      integer(p, tm.tm_hour),
                      integer(p, tm.tm_min),
                      real(p, tm.tm_sec + (instant - floor(instant))),
                      integer(p, -tm.tm_gmtoff),
                      atom(p, pl_tag(zone) == INTEGER || !tm.tm_zone ? "-" : tm.tm_zone),
                      atom(p, local ? (tm.tm_isdst > 0 ? "true" : "false") : "-")};
    Term *d = functor(p, "date", 9);
    pl_fill(d, 0, fields, 9);
    return unify(p, arg(t, 1), d);
}

/* Civil dates carry seconds west of UTC. Compute the weekday and day
 * of year in UTC so that the process timezone cannot change them. */
static bool civil(Pl *p, Term *d, double *instant, struct tm *tm) {
    if (!has(d, "date", 9) && !has(d, "date", 3))
        return calendar(p, d, NULL, instant, tm);
    int field[7] = {0};
    bool full = pl_arity(d) == 9;
    for (unsigned i = 0; i < (full ? 7u : 3u); i++) {
        if (i == 5)
            continue;
        Term *f = arg(d, i);
        if (pl_tag(f) != INTEGER)
            return pl_type(p, "integer", f);
        if (pl_i64(f) < INT_MIN + 1900 || pl_i64(f) > INT_MAX)
            return pl_domain(p, "date", d);
        field[i] = (int)pl_i64(f);
    }
    double seconds = 0;
    if (full && !number(p, arg(d, 5), &seconds))
        return false;
    if (!(seconds >= 0 && seconds < 61) || field[6] < -86400 || field[6] > 86400)
        return pl_domain(p, "date", d);
    *tm = (struct tm){.tm_year = field[0] - 1900,
                      .tm_mon = field[1] - 1,
                      .tm_mday = field[2],
                      .tm_hour = field[3],
                      .tm_min = field[4],
                      .tm_sec = (int)seconds};
    time_t wall = timegm(tm);
    if (tm->tm_year != field[0] - 1900 || tm->tm_mon != field[1] - 1 || tm->tm_mday != field[2] ||
        tm->tm_hour != field[3] || tm->tm_min != field[4] || tm->tm_sec != (int)seconds)
        return pl_domain(p, "date", d);
    *instant = (double)wall + (seconds - floor(seconds)) + field[6];
    tm->tm_gmtoff = -field[6];
    tm->tm_zone = full && is_atom(arg(d, 7)) ? pl_name(arg(d, 7)) : "UTC";
    return true;
}

/* Names of days, months and day periods follow the LC_TIME locale of
 * the environment, as in SWI-Prolog. Only this thread uses it, and only
 * while formatting. Without such a locale the names are those of C. */
static locale_t time_locale(Pl *p) {
    if (!p->time_locale_made) {
        p->time_locale = newlocale(LC_TIME_MASK, "", (locale_t)0);
        p->time_locale_made = true;
    }
    return (locale_t)p->time_locale;
}
void pl_host_free(Pl *p) {
    if (p->time_locale)
        freelocale((locale_t)p->time_locale);
    p->time_locale = NULL;
    p->time_locale_made = false;
}
static bool format(Pl *p, Term *call) {
    Term *out = arg(call, 0);
    bool string = has(out, "string", 1);
    if (!string && !has(out, "atom", 1))
        return pl_domain(p, "output", out);
    Name fmt = pl_as_text(p, arg(call, 1));
    struct tm tm;
    double stamp;
    if (!fmt || !civil(p, arg(call, 2), &stamp, &tm))
        return false;
    char buffer[4096];
    locale_t names = time_locale(p);
    locale_t previous = names ? uselocale(names) : (locale_t)0;
    bool written = cetta_format_civil_time(fmt, stamp, &tm, buffer, sizeof(buffer));
    if (names)
        uselocale(previous);
    if (!written)
        return pl_domain(p, "time_format", arg(call, 1));
    return unify(p, arg(out, 0), string ? pl_string_text(p, buffer) : atom(p, buffer));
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
static bool read_file(Pl *p, Term *call) {
    Term *file = arg(call, 0), *options = arg(call, 2);
    Name name = pl_as_text(p, file);
    if (!name)
        return false;
    if (!pl_is_nil(p, options))
        return pl_tag(options) == VARIABLE ? pl_instantiation(p)
                                           : pl_domain(p, "read_option", options);
    if (strstr(name, "\xc0\x80"))
        return pl_domain(p, "source_sink", file);
    uint8_t *bytes;
    size_t n;
    int err;
    switch (cetta_text_read_file(name, &bytes, &n, &err)) {
    case CETTA_TEXT_READ_OK: return bind_bytes(p, arg(call, 1), bytes, n);
    case CETTA_TEXT_READ_IO:
        return err == EACCES ? pl_permission(p, "open", "source_sink", file)
                             : pl_error(p, "existence_error", "source_sink", file);
    default: pl_exhausted();
    }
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

unsigned pl_host_arity(Name name, unsigned libraries) {
    static const struct {
        Name name;
        unsigned arity, library;
    } predicates[] = {{"get_time", 1, 0},
                      {"stamp_date_time", 3, 0},
                      {"format_time", 3, 0},
                      {"read_file_to_string", 3, 0},
                      {"process_id", 1, PL_PROCESS},
                      {"make_directory_path", 1, PL_FILESEX},
                      {"random_between", 3, PL_RANDOM},
                      {"atom_to_term", 3, 0},
                      {"string_length", 2, 0},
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
    *found = true;
    if ((libraries & PL_PROCESS) && has(call, "process_id", 1))
        return unify(p, arg(call, 0), integer(p, getpid()));
    if ((libraries & PL_FILESEX) && has(call, "make_directory_path", 1)) {
        Term *file = arg(call, 0);
        Name name = pl_as_text(p, file);
        if (!name)
            return false;
        if (strstr(name, "\xc0\x80"))
            return pl_domain(p, "source_sink", file);
        struct stat st;
        return (cetta_fs_make_directories(name, 0777) && !stat(name, &st) && S_ISDIR(st.st_mode)) ||
               pl_permission(p, "create", "directory", file);
    }
    if ((libraries & PL_RANDOM) && (has(call, "random_between", 3) || has(call, "random", 1))) {
        CettaLibraryContext *ctx = eval_current_library_context();
        struct CettaPettaRuntimeState *state = ctx ? ctx->petta_runtime : NULL;
        if (!state) {
            if (!p->random_state && !(p->random_state = cetta_petta_runtime_state_new()))
                pl_exhausted();
            state = p->random_state;
        }
        int64_t result;
        if (pl_arity(call) == 1)
            return cetta_random_between(state, 1, INT64_C(9007199254740991), &result) &&
                   unify(p, arg(call, 0), real(p, (double)result * 0x1p-53));
        Term *lo = arg(call, 0), *hi = arg(call, 1);
        if (pl_tag(lo) != INTEGER || pl_tag(hi) != INTEGER)
            return pl_type(p, "integer", pl_tag(lo) != INTEGER ? lo : hi);
        return cetta_random_between(state, pl_i64(lo), pl_i64(hi), &result) &&
               unify(p, arg(call, 2), integer(p, result));
    }
    if (has(call, "read_file_to_string", 3))
        return read_file(p, call);
#ifdef PCRE2_CODE_UNIT_WIDTH
    if (has(call, "re_replace", 4) && host_regex())
        return replace(p, call);
#endif
    if (has(call, "get_time", 1)) {
        double instant;
        return cetta_wall_time(&instant) ? unify(p, arg(call, 0), real(p, instant))
                                         : pl_error(p, "system_error", NULL, NULL);
    }
    if (has(call, "statistics", 2))
        return statistics(p, arg(call, 0), arg(call, 1));
    if (has(call, "stamp_date_time", 3))
        return stamp(p, call);
    if (has(call, "format_time", 3))
        return format(p, call);
    *found = false;
    return false;
}
