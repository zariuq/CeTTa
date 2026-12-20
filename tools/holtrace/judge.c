#include "hol_internal.h"
#include "hol_replay.h"
#include <stdio.h>
#include <inttypes.h>
#include <time.h>
#include <sys/resource.h>

#define OK(test, why)                                                                                \
    do {                                                                                             \
        if (!(test)) {                                                                               \
            fprintf(stderr, "NO %s\n", why);                                                         \
            return false;                                                                            \
        }                                                                                            \
    } while (0)

static bool named(HolKernel *k, HolDecl *decl, const char *s) {
    HolNameRec *n = k->names + decl->name;
    return n->len == strlen(s) && !memcmp(n->bytes, s, n->len);
}
static HolDecl *constant(HolKernel *k, HolDecl *env, const char *name, int kind) {
    for (HolDecl *d = env; d; d = d->parent)
        if (d->kind == kind && named(k, d, name))
            return d;
    return NULL;
}
static bool signature(HolKernel *k, HolRef env, const char *symbol, const char *type) {
    HolRef actual;
    if (hol_get_const_type(k, env, symbol, &actual) != HOL_OK)
        return false;
    size_t n = 0;
    if (hol_print(k, actual, NULL, 0, &n) != HOL_OK || n != strlen(type))
        return false;
    char *buf = malloc(n + 1);
    if (!buf)
        return false;
    bool same = hol_print(k, actual, buf, n + 1, &n) == HOL_OK && !memcmp(buf, type, n);
    free(buf);
    return same;
}
static bool term_matches(HolKernel *k, HolRef env, HolRef actual, const char *wanted) {
    HolRef expected;
    bool same = false;
    OK(hol_parse_term(k, env, wanted, strlen(wanted), &expected) == HOL_OK,
       "ill-typed or missing task term");
    return hol_aconv(k, actual, expected, &same) == HOL_OK && same;
}

struct TaskRow {
    char *f[8];
    int count;
};
struct Task {
    struct TaskRow rows[128];
    int count;
};
static bool natural(const char *s, uint32_t *value) {
    if (!*s)
        return false;
    *value = 0;
    for (; *s; s++) {
        if (*s < '0' || *s > '9')
            return false;
        uint32_t next = (uint32_t)(*s - '0');
        if (*value > (UINT32_MAX - next) / 10)
            return false;
        *value = *value * 10 + next;
    }
    return true;
}

/* The trusted vocabulary must be unambiguous. Each row is a nonempty,
 * tab-delimited list of printable fields. Names are literal strings. */
static bool read_task(const char *file, struct Task *task) {
    FILE *f = fopen(file, "r");
    OK(f, "no task");
    char *line = NULL;
    size_t cap = 0;
    ssize_t n;
    bool ok = false;
    while ((n = getline(&line, &cap, f)) >= 0) {
        if (!n || task->count >= 128 || line[n - 1] != '\n')
            goto finish;
        line[--n] = 0;
        struct TaskRow *r = &task->rows[task->count++];
        char *field = line;
        for (ssize_t i = 0; i <= n; ++i) {
            if (i == n || line[i] == '\t') {
                if (r->count == 8 || field == line + i)
                    goto finish;
                line[i] = 0;
                char *value = strdup(field);
                if (!value)
                    goto finish;
                r->f[r->count++] = value;
                field = line + i + 1;
            } else if (line[i] < ' ' || line[i] > '~')
                goto finish;
        }
        if (r->count < 3)
            goto finish;
        if (!strcmp(r->f[0], "TYPE") || !strcmp(r->f[0], "BASIC")) {
            uint32_t arity;
            if (!natural(r->f[2], &arity))
                goto finish;
        }
        for (int i = 0; i < task->count - 1; ++i) {
            struct TaskRow *prior = &task->rows[i];
            if (!strcmp(prior->f[0], r->f[0]) && !strcmp(prior->f[1], r->f[1]))
                goto finish;
        }
    }
    ok = task->count > 0 && !ferror(f);
finish:
    if (!ok)
        fprintf(stderr, "NO malformed task row %d\n", task->count);
    free(line);
    fclose(f);
    return ok;
}
static void free_task(struct Task *t) {
    for (int i = 0; i < t->count; ++i)
        for (int j = 0; j < t->rows[i].count; ++j)
            free(t->rows[i].f[j]);
}
static bool axioms(HolKernel *k, HolRef env, HolRef answer, const struct Task *task) {
    size_t n = 0, used = 0;
    HolRef actual[128], needed[128];
    int expected = 0;
    for (int i = 0; i < task->count; ++i)
        if (!strcmp(task->rows[i].f[0], "AX"))
            ++expected;
    OK(hol_env_axioms(k, env, actual, 128, &n) == HOL_OK && n == (size_t)expected,
       "unexpected axiom count");
    OK(hol_thm_axioms(k, answer, needed, 128, &used) == HOL_OK && used <= n,
       "axiom dependency count");
    for (int pass = 0; pass < 2; ++pass) {
        bool seen[128] = {false};
        for (size_t j = 0; j < (pass ? used : n); ++j) {
            HolRef axiom = pass ? needed[j] : actual[j], statement;
            size_t assumptions;
            OK(hol_thm_nhyps(k, axiom, &assumptions) == HOL_OK && !assumptions, "axiom hypotheses");
            OK(hol_thm_concl(k, axiom, &statement) == HOL_OK, "missing axiom conclusion");
            bool found = false;
            for (int i = 0; i < task->count; ++i) {
                const struct TaskRow *row = task->rows + i;
                if (strcmp(row->f[0], "AX") || row->count != 3 || seen[i])
                    continue;
                if (term_matches(k, env, statement, row->f[2])) {
                    seen[i] = found = true;
                    break;
                }
            }
            OK(found, "unexpected axiom statement");
        }
    }
    bool std = false;
    OK(hol_thm_standard(k, answer, &std) == HOL_OK && std, "nonstandard dependencies");
    printf("axioms=%zu used=%zu ", n, used);
    return true;
}
static bool check_task(HolKernel *k, HolReplay *replay, const struct Task *t) {
    HolRef env, answer, statement;
    uint64_t ordinal;
    OK(hol_replay_env(replay, &env) == HOL_OK, "no environment");
    HolDecl *root = hk_ref_get(k, env, HOL_KIND_ENV, NULL);
    OK(root, "environment lookup");
    OK(hol_replay_next(replay, &answer, &ordinal) == HOL_OK && !ordinal, "no first answer");
    HolRef excess;
    OK(hol_replay_next(replay, &excess, &ordinal) == HOL_STALE, "extra answer");
    OK(hol_thm_concl(k, answer, &statement) == HOL_OK, "conclusion");
    bool valid = false;
    OK(hol_env_admits(k, env, answer, &valid) == HOL_OK && valid, "answer in other environment");
    size_t n;
    OK(hol_thm_nhyps(k, answer, &n) == HOL_OK && n == 0, "extra hypothesis");
    int goals = 0, defs = 0, types = 0;
    for (int i = 0; i < t->count; ++i) {
        const struct TaskRow *row = t->rows + i;
        char *const *f = row->f;
        const char *name = f[1];
        if (!strcmp(f[0], "GOAL")) {
            OK(row->count == 3 && !goals, "task goals");
            ++goals;
            size_t found = 0;
            for (size_t j = 0; j < hol_replay_nlabels(replay); ++j) {
                const char *s;
                size_t len;
                OK(hol_replay_label(replay, j, NULL, &s, &len), "label lookup");
                if (len != strlen(name) || memcmp(s, name, len))
                    continue;
                HolRef labelled;
                bool same = false;
                OK(hol_replay_label_thm(replay, j, &labelled) == HOL_OK, "label lost");
                OK(hol_thm_same_payload(k, answer, labelled, &same) == HOL_OK && same,
                   "label and answer disagree");
                ++found;
            }
            OK(found == 1, "missing or duplicate target label");
            OK(term_matches(k, env, statement, f[2]), "different final statement");
            OK(hol_frees(k, statement, NULL, 0, &n) == HOL_OK && !n, "free term variable in goal");
            OK(hol_type_vars_in_term(k, statement, NULL, 0, &n) == HOL_OK && !n,
               "free type variable in goal");
        } else if (!strcmp(f[0], "DEF")) {
            HolDecl *d = constant(k, root, name, HOL_DECL_DEF);
            OK(row->count == 4 && d && d->body && d->authority == HOL_AUTH_DEFINED,
               "missing definition");
            OK(signature(k, env, name, f[2]), "wrong defined type");
            HolRef body = hk_ref_new(k, HOL_KIND_TERM, d->body, 0);
            OK(body && term_matches(k, env, body, f[3]), "wrong definition");
            ++defs;
        } else if (!strcmp(f[0], "TYPE")) {
            HolDecl *d = constant(k, root, name, HOL_DECL_TYDEF);
            OK(row->count == 8 && d && d->body && d->witness && d->authority == HOL_AUTH_DEFINED,
               "missing type definition");
            OK(d->arity == strtoul(f[2], NULL, 10), "wrong type arity");
            HolDecl *a = constant(k, root, f[3], HOL_DECL_TYDEF_ABS);
            HolDecl *r = constant(k, root, f[4], HOL_DECL_TYDEF_REP);
            OK(a && r && a->parent == d && r->parent == a, "wrong type operators");
            OK(signature(k, env, f[3], f[5]) && signature(k, env, f[4], f[6]),
               "wrong type operator signature");
            HolRef body = hk_ref_new(k, HOL_KIND_TERM, d->body, 0);
            OK(body && term_matches(k, env, body, f[7]), "wrong representation predicate");
            ++types;
        } else if (!strcmp(f[0], "CONST")) {
            HolDecl *d = constant(k, root, name, HOL_DECL_CONST);
            OK(row->count == 3 && d && signature(k, env, name, f[2]), "wrong primitive constant");
        } else if (!strcmp(f[0], "BASIC")) {
            HolDecl *d = constant(k, root, name, HOL_DECL_TYPE);
            OK(row->count == 3 && d && d->arity == strtoul(f[2], NULL, 10), "wrong primitive type");
        } else
            OK(!strcmp(f[0], "AX") && row->count == 3, "task syntax");
    }
    OK(goals == 1, "missing target statement");
    OK(axioms(k, env, answer, t), "axiom policy");
    printf("definitions=%d types=%d task=accepted\n", defs, types);
    return true;
}

static double now(clockid_t timer) {
    struct timespec t;
    clock_gettime(timer, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}
int main(int argc, char **argv) {
    if (argc != 6) {
        fprintf(stderr, "judge expected-task stream policy chunkSize stepBudget\n");
        return 2;
    }
    struct Task task = {0};
    if (!read_task(argv[1], &task)) {
        free_task(&task);
        return 2;
    }
    HolAxiomPolicy policy;
    if (!strcmp(argv[3], "sealed"))
        policy = HOL_AXIOMS_SEALED;
    else if (!strcmp(argv[3], "standard"))
        policy = HOL_AXIOMS_STANDARD;
    else if (!strcmp(argv[3], "open"))
        policy = HOL_AXIOMS_OPEN;
    else
        return 2;
    FILE *f = fopen(argv[2], "rb");
    if (!f)
        return 2;
    uint32_t chunk, budget;
    if (!natural(argv[4], &chunk) || !natural(argv[5], &budget) || !chunk || chunk > (1u << 24))
        return 2;
    uint8_t *buf = malloc(chunk);
    if (!buf)
        return 2;
    double start = now(CLOCK_PROCESS_CPUTIME_ID), wall = now(CLOCK_MONOTONIC);
    HolKernel *k = hk_kernel_new_mode(NULL, RC_KERNEL_NATIVE_ORACLE);
    if (!k || k->kernel_mode != RC_KERNEL_NATIVE_ORACLE)
        return 2;
    HolReplay *r = hol_replay_new(k, NULL, policy);
    if (!r)
        return 2;
    HolReplayState st = HOL_REPLAY_NEED_INPUT;
    uint64_t progress = 10000000;
    while (st == HOL_REPLAY_RUNNING || st == HOL_REPLAY_NEED_INPUT) {
        if (st == HOL_REPLAY_NEED_INPUT) {
            size_t n = fread(buf, 1, chunk, f);
            if (ferror(f))
                return 2;
            st = hol_replay_feed(r, buf, n, feof(f) != 0);
        }
        if (st == HOL_REPLAY_RUNNING || st == HOL_REPLAY_NEED_INPUT)
            st = hol_replay_resume(r, budget);
        HolReplayInfo state;
        hol_replay_info(r, &state);
        if (state.records >= progress) {
            fprintf(stderr, "replayed records=%" PRIu64 " expectations=%" PRIu64 " seconds=%.3f\n",
                    state.records, state.expectations_checked, now(CLOCK_MONOTONIC) - wall);
            progress += 10000000;
        }
    }
    HolReplayInfo info;
    hol_replay_info(r, &info);
    printf("native=1 state=%d reason=%d records=%" PRIu64 " expectations=%" PRIu64 " emitted=%" PRIu64
           " cpu=%.6f wall=%.6f ",
           st, hol_replay_reason(r), info.records, info.expectations_checked, info.emitted,
           now(CLOCK_PROCESS_CPUTIME_ID) - start, now(CLOCK_MONOTONIC) - wall);
    HolStats stats;
    hol_stats(k, &stats);
    printf("allocations=%" PRIu64 " intern_hits=%" PRIu64 " intern_misses=%" PRIu64
           " collections=%" PRIu64 " ",
           stats.allocations, stats.intern_hits, stats.intern_misses, stats.gc_runs);
    int status = 0;
    if (st != HOL_REPLAY_ACCEPTED) {
        puts("replay=failed");
        status = 3;
    } else {
        printf("replay=accepted ");
        hol_gc(k);
        if (!check_task(k, r, &task)) {
            puts("task=failed");
            status = 4;
        }
    }
    if (status == 3)
        fprintf(stderr, "replay failure: %s\n", hol_reason_name(hol_replay_reason(r)));
    printf("with_task_cpu=%.6f with_task_wall=%.6f\n", now(CLOCK_PROCESS_CPUTIME_ID) - start,
           now(CLOCK_MONOTONIC) - wall);
    hol_replay_free(r);
    hol_kernel_free(k);
    free(buf);
    fclose(f);
    free_task(&task);
    return status;
}
