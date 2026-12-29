/* Compare native CeTTa observations with the module-driven guest. No
 * translation of source terms is performed here. Both inputs are the
 * same unmodified files. Only the outer answer bags are unordered.
 *
 * cc -std=c11 -O2 -Wall -Wextra -Werror tests/tcalc/guest_suite.c -o runtime/guest-suite
 * runtime/guest-suite ./cetta --verify
 * --verify runs the mutation and binding checks before both comparisons.
 * The comparisons exit nonzero until every document is complete. */
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <fcntl.h>
#include <glob.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

typedef enum { COMPLETE, PARTIAL, INCORRECT, UNSUPPORTED, UNVERIFIED, STATES } Status;
static const char *names[] = {"Complete", "Partial", "Incorrect", "Unsupported", "Unverified"};
typedef struct {
    const char *path;
    char *result;
    bool covered, incomplete, duplicate, exits, native_ok;
} Specimen;
typedef struct { char **rows; size_t size; } Bag;

static void fail(const char *msg) { perror(msg); exit(2); }

static bool run(char *const args[], const char *log) {
    pid_t pid = fork();
    if (pid < 0) fail("fork");
    if (!pid) {
        int fd = open(log, O_WRONLY | O_APPEND | O_CREAT, 0600);
        if (fd < 0 || dup2(fd, STDOUT_FILENO) < 0 || dup2(fd, STDERR_FILENO) < 0) _exit(126);
        close(fd);
        execv(args[0], args);
        _exit(127);
    }
    int status;
    while (waitpid(pid, &status, 0) < 0) if (errno != EINTR) fail("waitpid");
    return WIFEXITED(status) && WEXITSTATUS(status) == 0;
}

/* A silent exit, a partial run and successful process startup alone are
 * insufficient. Each MeTTa check must actually report its observations. */
static bool control(char *const args[], const char *log, unsigned required) {
    bool ok = run(args, log);
    FILE *f = fopen(log, "r");
    if (!f) fail(log);
    char *line = NULL;
    size_t cap = 0;
    unsigned passed = 0;
    while (getline(&line, &cap, f) >= 0) {
        if (!strncmp(line, "(PASS ", 6)) ++passed;
        if (!strncmp(line, "(FAIL ", 6)) ok = false;
        fputs(line, stderr);
    }
    if (ferror(f)) ok = false;
    free(line);
    fclose(f);
    unlink(log);
    if (!ok || passed != required)
        fprintf(stderr, "%s emitted %u/%u passes, process and checks %s\n",
                args[4], passed, required, ok ? "ok" : "failed");
    return ok && passed == required;
}

static bool controls(char *binary) {
    char dir[] = "runtime/guest-controls-XXXXXX";
    if (!mkdtemp(dir)) fail("mkdtemp");
    char log[128], image[128];
    snprintf(log, sizeof(log), "%s/log", dir);
    snprintf(image, sizeof(image), "%s/methods.img", dir);
    struct { char *file; unsigned count; } checks[] = {
        {"tests/tcalc/guest_binding_identity.metta", 6},
        {"tests/tcalc/guest_subgraphs.metta", 1},
        {"tests/tcalc/guest_demand.metta", 16},
        {"tests/tcalc/guest_revision.metta", 22}
    };
    bool ok = true;
    for (size_t i = 0; ok && i < sizeof(checks)/sizeof(*checks); ++i) {
        char *args[] = {binary, "--lang", "petta", "--no-results", checks[i].file, NULL};
        ok = control(args, log, checks[i].count);
    }
    char *variants[] = {"original", "sum", "reverse", "omitted"};
    for (size_t i = 0; ok && i < sizeof(variants)/sizeof(*variants); ++i) {
        for (int he = 0; ok && he <= 1; ++he) {
            char *args[] = {binary, "--lang", "petta", "--no-results",
                            "tests/tcalc/guest_operations.metta", he ? "HE" : "PeTTa",
                            variants[i], he ? image : NULL, NULL};
            ok = control(args, log, 1);
            if (ok && he) {
                char *typed[] = {binary, "--lang", "he", "--no-results",
                                 "tests/tcalc/guest_operations_he.metta", variants[i], image, NULL};
                ok = access(image, R_OK) == 0 && control(typed, log, 12);
            }
            if (he) unlink(image);
        }
    }
    rmdir(dir);
    return ok;
}

/* cetta-structural-v1 encodes a value as a prefix sequence of flat
 * records. Symbol and string bytes are hex. Keep the records themselves
 * as the equality key, including all numeric and constructor tags. */
static bool take(const char **at, const char *str) {
    size_t n = strlen(str);
    if (strncmp(*at, str, n)) return false;
    *at += n;
    return true;
}

static long arity(const char **at) {
    if (!take(at, "[\"expression\",")) return -1;
    char *end;
    long n = strtol(*at, &end, 10);
    if (end == *at || *end != ']' || n < 0) return -1;
    *at = end + 1;
    return n;
}

static char *term(const char **at) {
    const char *start = *at;
    size_t slots = 1;
    while (slots) {
        if (start != *at && !take(at, ",")) return NULL;
        if (**at != '[') return NULL;
        if (!strncmp(*at, "[\"expression\",", 14)) {
            long n = arity(at);
            if (n < 0 || (size_t)n > (size_t)-1 - slots) return NULL;
            slots += (size_t)n;
        } else {
            const char *end = strchr(*at, ']');
            if (!end) return NULL;
            *at = end + 1;
        }
        slots--;
    }
    char *s = strndup(start, (size_t)(*at - start));
    if (!s) fail("term");
    return s;
}

static void append(Bag *bag, char *s) {
    bag->rows = realloc(bag->rows, (bag->size + 1) * sizeof(*bag->rows));
    if (!bag->rows) fail("bag");
    bag->rows[bag->size++] = s;
}

static void clear(Bag *bag) {
    for (size_t i = 0; i < bag->size; ++i) free(bag->rows[i]);
    free(bag->rows);
    *bag = (Bag){0};
}

static int order(const void *a, const void *b) {
    return strcmp(*(const char *const *)a, *(const char *const *)b);
}

static bool same(Bag *a, Bag *b) {
    if (a->size != b->size) return false;
    if (!a->size) return true;
    qsort(a->rows, a->size, sizeof(char *), order);
    qsort(b->rows, b->size, sizeof(char *), order);
    for (size_t i = 0; i < a->size; ++i)
        if (strcmp(a->rows[i], b->rows[i])) return false;
    return true;
}

/* The observation writer numbers variables over a whole process input.
 * The reference opens one document, the guest opens a batch. Use one
 * bijection per document, including variables shared across answers and
 * queries. A later query can disambiguate an earlier unordered answer. */
#define VAR_TAG "[\"variable\","
typedef struct { unsigned long left, right; } Renaming;
typedef struct { Renaming *pairs; size_t len, cap; } Names;
typedef struct { Bag left, right; size_t number; } OpenQuery;

static bool relate(Names *names, unsigned long a, unsigned long b) {
    for (size_t i = 0; i < names->len; ++i) {
        Renaming pair = names->pairs[i];
        if (pair.left == a || pair.right == b)
            return pair.left == a && pair.right == b;
    }
    if (names->len == names->cap) {
        names->cap = names->cap ? names->cap * 2 : 8;
        names->pairs = realloc(names->pairs, names->cap * sizeof(*names->pairs));
        if (!names->pairs) fail("variable table");
    }
    names->pairs[names->len++] = (Renaming){a, b};
    return true;
}

static bool rename_term(Names *names, const char *a, const char *b) {
    for (;;) {
        const char *x = strstr(a, VAR_TAG), *y = strstr(b, VAR_TAG);
        if (!x || !y) return !x && !y && !strcmp(a,b);
        if (x-a != y-b || memcmp(a,b,(size_t)(x-a))) return false;
        x += sizeof(VAR_TAG)-1;
        y += sizeof(VAR_TAG)-1;
        char *end_x, *end_y;
        unsigned long l = strtoul(x, &end_x, 10), r = strtoul(y, &end_y, 10);
        if (x == end_x || y == end_y || *end_x != ']' || *end_y != ']' ||
            !relate(names, l, r)) return false;
        a = end_x+1;
        b = end_y+1;
    }
}

static void split_open(Bag *all, Bag *open) {
    size_t kept = 0;
    for (size_t i = 0; i < all->size; ++i) {
        if (strstr(all->rows[i], VAR_TAG)) append(open, all->rows[i]);
        else all->rows[kept++] = all->rows[i];
    }
    all->size = kept;
}

static bool pair_open(Names *names, OpenQuery *q, size_t count, size_t i, size_t *furthest) {
    if (!count) return true;
    if (q->number > *furthest) *furthest = q->number;
    if (q->left.size != q->right.size) return false;
    if (i == q->left.size) return pair_open(names, q+1, count-1, 0, furthest);
    for (size_t j = i; j < q->right.size; ++j) {
        char **r = q->right.rows;
        size_t mark = names->len;
        if (rename_term(names, q->left.rows[i], r[j])) {
            char *chosen = r[j];
            r[j] = r[i]; r[i] = chosen;
            bool ok = pair_open(names, q, count, i+1, furthest);
            r[i] = r[j]; r[j] = chosen;
            if (ok) return true;
        }
        names->len = mark;
    }
    return false;
}

static bool variable_controls(void) {
    char *a[] = {VAR_TAG "0]", VAR_TAG "1]"};
    char *b[] = {VAR_TAG "7]", VAR_TAG "10]"};
    char *left[] = {"[\"expression\",2]," VAR_TAG "0]," VAR_TAG "0]"};
    char *right[] = {"[\"expression\",2]," VAR_TAG "10]," VAR_TAG "10]"};
    OpenQuery q[] = {{{a,2},{b,2},1}, {{left,1},{right,1},2}};
    Names names = {0};
    size_t index = 0;
    /* Query two requires swapping the matching of query one. */
    bool ok = pair_open(&names, q, 2, 0, &index);
    names.len = 0;
    right[0] = "[\"expression\",2]," VAR_TAG "10]," VAR_TAG "7]";
    ok = ok && !pair_open(&names, q, 2, 0, &index);
    right[0] = "[\"expression\",2]," VAR_TAG "8]," VAR_TAG "8]";
    ok = ok && !pair_open(&names, q, 2, 0, &index);
    b[0] = b[1];
    ok = ok && !pair_open(&names, q, 1, 0, &index);
    free(names.pairs);
    return ok;
}

/* Preserve the native type tags when comparing or explaining differences.
 * The display decodes names, including the distinction between the PeTTa
 * symbol true and the HE boolean true. */
static void show_bag(const Bag *bag) {
    fprintf(stderr, "[%zu]", bag->size);
    for (size_t i = 0; i < bag->size; ++i) {
        const char *p = bag->rows[i];
        fputs(i ? " |" : "", stderr);
        while (*p) {
            fputc(' ', stderr);
            const char *end = strchr(p, ']');
            if (!end) break;
            if (take(&p, "[\"symbol\",\"")) {
                while (p + 1 < end && *p != '"') {
                    unsigned byte;
                    if (sscanf(p, "%2x", &byte) != 1) break;
                    if (byte >= 32 && byte < 127) fputc((int)byte, stderr);
                    else fprintf(stderr, "\\x%02x", byte);
                    p += 2;
                }
            } else if (take(&p, "[\"expression\",")) {
                fprintf(stderr, "/%.*s", (int)(end-p), p);
            } else {
                fwrite(p, 1, (size_t)(end-p)+1, stderr);
            }
            p = end+1;
            if (*p == ',') ++p;
        }
    }
}

static void difference(const Specimen *s, size_t number, const Bag *expected, const Bag *actual) {
    if (!getenv("CETTA_GUEST_DETAILS")) return;
    fprintf(stderr, "%s\t%zu\t", s->path, number);
    show_bag(expected);
    fputc('\t', stderr);
    if (actual) show_bag(actual);
    else fputs("missing query", stderr);
    fputc('\n', stderr);
}

static bool final_ok(const char *line) {
    return strstr(line, "\"event\":\"final\"") && strstr(line, "\"queries_unsettled\":0,") &&
           strstr(line, "\"framing_ok\":true") && strstr(line, "\"dialect_exit\":0,");
}

static void documents(FILE *f, Specimen *s, size_t count) {
    char *line = NULL;
    size_t cap = 0;
    bool finished = false, header = false;
    while (getline(&line, &cap, f) >= 0) {
        if (strstr(line, "\"values\":\"cetta-structural-v1\"")) header = true;
        if (final_ok(line)) finished = true;
        const char *p = strstr(line, "\"value\":[");
        if (!p || !strstr(line, "\"event\":\"answer\"")) continue;
        if (!take(&p, "\"value\":[[\"expression\",4],[\"symbol\",\"646f63756d656e74\"],[\"string\",\"")) continue;
        char path[1024];
        size_t k = 0;
        while (*p && *p != '"' && k < sizeof(path)-1) {
            unsigned byte;
            if (sscanf(p, "%2x", &byte) != 1 || !byte || !p[1]) break;
            path[k++] = (char)byte;
            p += 2;
        }
        path[k] = '\0';
        if (!take(&p, "\"],")) continue;
        bool covered = take(&p, "[\"integer\",\"1\"],");
        if (!covered && !take(&p, "[\"integer\",\"0\"],")) continue;
        for (size_t i = 0; i < count; ++i) if (!strcmp(path, s[i].path)) {
            if (s[i].result) { s[i].duplicate = true; break; }
            s[i].covered = covered;
            s[i].incomplete = !strstr(p, "\"complete\":true");
            s[i].result = strdup(p);
            if (!s[i].result) fail("result");
            break;
        }
    }
    if (!finished || !header)
        for (size_t i = 0; i < count; ++i) s[i].incomplete = true;
    free(line);
}

static Status compare(FILE *f, const Specimen *s, size_t *bad_query) {
    const char *p = s->result;
    if (!p || s->duplicate || s->incomplete || arity(&p) != 1 || !take(&p, ",")) return UNVERIFIED;
    /* A pending computation cannot establish agreement on the bag. */
    if (strstr(p, "\"4d696c50656e64696e675631\"") ||
        strstr(p, "\"4775657374496e636f6d706c657465\"")) return UNVERIFIED;
    if (strstr(p, "\"4775657374556e626f756e64\"")) return UNSUPPORTED;
    long nq = arity(&p);
    if (nq < 0) return UNVERIFIED;
    char *line = NULL;
    size_t cap = 0;
    Bag actual = {0}, expected = {0};
    OpenQuery *queries = NULL;
    size_t nopen = 0;
    bool effects = false, finished = false, header = false, open = false, complete = true, parsed = true;
    long q = 0;
    while (getline(&line, &cap, f) >= 0) {
        if (strstr(line, "\"values\":\"cetta-structural-v1\"")) header = true;
        if (final_ok(line)) finished = true;
        if (strstr(line, "\"event\":\"effect\"")) effects = true;
        if (strstr(line, "\"event\":\"begin\"")) {
            if (open) parsed = false;
            open = true;
            q++;
        } else if (strstr(line, "\"event\":\"answer\"")) {
            const char *v = strstr(line, "\"value\":[");
            if (!open || !v || !take(&v, "\"value\":[")) { parsed = false; break; }
            if (!strstr(line, "\"complete\":true")) complete = false;
            char *value = term(&v);
            if (!value || *v != ']') { free(value); parsed = false; break; }
            append(&expected, value);
        } else if (strstr(line, "\"event\":\"end\"")) {
            if (!open || !strstr(line, "\"stop\":0,")) { parsed = false; break; }
            open = false;
            if (q <= nq) {
                if (!take(&p, ",")) { parsed = false; break; }
                long n = arity(&p);
                if (n < 0) { parsed = false; break; }
                for (long j = 0; j < n; ++j) {
                    char *value = take(&p, ",") ? term(&p) : NULL;
                    if (!value) { parsed = false; break; }
                    append(&actual, value);
                }
            }
            OpenQuery vars = {.number = (size_t)q};
            split_open(&expected, &vars.left);
            split_open(&actual, &vars.right);
            if (vars.left.size || vars.right.size) {
                queries = realloc(queries, (nopen+1) * sizeof(*queries));
                if (!queries) fail("open queries");
                queries[nopen++] = vars;
            }
            if (q > nq || !same(&expected, &actual)) {
                if (!*bad_query) *bad_query = (size_t)q;
                difference(s, (size_t)q, &expected, q > nq ? NULL : &actual);
            }
            clear(&expected); clear(&actual);
        }
    }
    free(line);
    clear(&expected); clear(&actual);
    Names names = {0};
    size_t conflict = 0;
    if (!pair_open(&names, queries, nopen, 0, &conflict)) {
        if (!*bad_query || conflict < *bad_query) *bad_query = conflict;
        for (size_t i = 0; i < nopen; ++i)
            if (queries[i].number == conflict)
                difference(s, conflict, &queries[i].left, &queries[i].right);
    }
    free(names.pairs);
    for (size_t i = 0; i < nopen; ++i) {
        clear(&queries[i].left);
        clear(&queries[i].right);
    }
    free(queries);
    if (!parsed || !header || !complete || !finished || open || q == 0) return UNVERIFIED;
    if (q != nq || *bad_query) return INCORRECT;
    if (!take(&p, "],\"complete\":true")) return UNVERIFIED;
    return (effects || !s->covered) ? PARTIAL : COMPLETE;
}

static int compare_suite(char *binary, char *dialect) {
    bool he = !strcmp(dialect, "HE");
    const char *petta_dirs[] = {"petta", "beyond", "beyond/open", "open/petta"};
    const char *he_dirs[] = {"he", "beyond/he", "beyond/he/open", "open/he"};
    glob_t files = {0};
    size_t core = 0;
    for (int i = 0; i < 4; ++i) {
        char pattern[128];
        snprintf(pattern, sizeof(pattern), "tests/definitions/%s/*.metta", he ? he_dirs[i] : petta_dirs[i]);
        if (glob(pattern, i ? GLOB_APPEND : 0, NULL, &files)) fail(pattern);
        if (i == 0) core = files.gl_pathc;
    }
    char dir[] = "runtime/guest-suite-XXXXXX";
    if (!mkdtemp(dir)) fail("mkdtemp");
    char log[128], ref[128], obs[128], image[128];
    snprintf(log, sizeof(log), "%s/log", dir);
    snprintf(ref, sizeof(ref), "%s/native", dir);
    snprintf(obs, sizeof(obs), "%s/guest", dir);
    snprintf(image, sizeof(image), "%s/methods.img", dir);
    size_t n = files.gl_pathc;
    Specimen *s = calloc(n, sizeof(*s));
    char **args = calloc(n + 9, sizeof(*args));
    if (!s || !args) fail("suite");
    /* Select the target under test. Each reader needs its checked image
     * before it can consume a document. The C harness never translates a
     * guest term or selects the operation to execute for a method. */
    char *guest[] = {binary, "--lang", he ? "he" : "petta", "--no-results", "--run-observation",
                     obs, he ? "tests/tcalc/guest_suite_he.metta" : "tests/tcalc/guest_suite.metta",
                     he ? image : dialect};
    memcpy(args, guest, sizeof(guest));
    fprintf(stderr, "Comparing %zu %s documents\n", n, dialect);
    bool prepared = true;
    if (he) {
        char *compile[] = {binary, "--lang", "petta", "--no-results",
            "tests/tcalc/guest_compile_he.metta", "langdef/definitions/ho/HE.module", image, NULL};
        prepared = run(compile, log) && access(image, R_OK) == 0;
        if (!prepared) fprintf(stderr, "Could not prepare typed image\n");
    }
    /* A guest process exit ends its query. Give it its own process so
     * that a deliberate failing assertion cannot discard every answer. */
    for (size_t i = 0; i < n; ++i) {
        s[i].path = files.gl_pathv[i];
        snprintf(ref, sizeof(ref), "%s/native-%zu", dir, i);
        char *native[] = {binary, "--lang", he ? "he" : "petta", "--no-results",
                          "--run-observation", ref, files.gl_pathv[i], NULL};
        s[i].native_ok = run(native, log);
        FILE *f = fopen(ref, "r");
        if (f) {
            char *line = NULL;
            size_t cap = 0;
            while (getline(&line, &cap, f) >= 0)
                if (strstr(line, "\"process_exit\":{")) s[i].exits = true;
            free(line);
            fclose(f);
        }
    }
    /* Each corpus has an independent session. Named heads from the
     * primary corpus must not affect demand in the extension corpus. */
    for (int group = 0; group < 2; ++group) {
        size_t begin = group ? core : 0, end = group ? n : core;
        size_t next = 8;
        for (size_t i = begin; i < end; ++i)
            if (!s[i].exits) args[next++] = files.gl_pathv[i];
        args[next] = NULL;
        if (!prepared || next == 8) continue;
        if (run(args, log)) {
            FILE *report = fopen(obs, "r");
            if (report) { documents(report, s+begin, end-begin); fclose(report); }
        } else fprintf(stderr, "Guest group %d did not finish normally\n", group);
    }
    int counts[STATES] = {0};
    for (size_t i = 0; i < n; ++i) {
        snprintf(ref, sizeof(ref), "%s/native-%zu", dir, i);
        Status status = UNVERIFIED;
        FILE *f;
        size_t query = 0;
        if (s[i].exits && prepared) {
            args[8] = files.gl_pathv[i];
            args[9] = NULL;
            run(args, log);
            status = UNSUPPORTED;
        } else if (s[i].native_ok && (f = fopen(ref, "r"))) {
            status = compare(f, &s[i], &query);
            fclose(f);
        }
        unlink(ref);
        counts[status]++;
        printf("%s\t%s\t%zu\n", names[status], s[i].path, query);
        free(s[i].result);
    }
    printf("%s %zu", dialect, n);
    for (int i = 0; i < STATES; ++i) printf(" %s=%d", names[i], counts[i]);
    puts("");
    free(args); free(s); globfree(&files);
    if (he) unlink(image);
    unlink(obs); unlink(log); rmdir(dir);
    return counts[COMPLETE] == (int)n ? 0 : 1;
}

int main(int argc, char **argv) {
    if (!variable_controls()) {
        fputs("Guest observation sharing controls failed\n", stderr);
        return 2;
    }
    if (argc == 3 && (!strcmp(argv[2], "--controls") || !strcmp(argv[2], "--verify"))) {
        if (!controls(argv[1])) return 2;
        if (!strcmp(argv[2], "--controls")) return 0;
        argc = 2;
    }
    if (argc == 2) {
        int first = compare_suite(argv[1], "PeTTa");
        return compare_suite(argv[1], "HE") | first;
    }
    if (argc == 3 && (!strcmp(argv[2], "PeTTa") || !strcmp(argv[2], "HE")))
        return compare_suite(argv[1], argv[2]);
    fprintf(stderr, "usage: %s CETTA [PeTTa|HE|--controls|--verify]\n", argv[0]);
    return 2;
}
