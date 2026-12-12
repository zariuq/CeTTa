/* tcalc_measure.c - what a tcalc program costs: the counts of its
 * exploration, its wall time and its peak memory, for the performance gate
 * of a change to the core.
 *
 *   tcalc_measure [--runs N] [--growth] [FILE ...]
 *
 * Each FILE is read as `cetta --lang tcalc FILE` reads it: in the notation
 * its suffix names, under the program's declarations and otherwise the
 * defaults of tcalc_cli.c, and under every step in turn when it names no
 * step.  The shortcuts are chosen for the files as the CLI chooses them, by
 * the tcalc.shortcuts entry of CETTA_CHECK (src/checked.h).
 * --growth adds the programs of the growth gates (tcalc_growth_test.c) at
 * the two sizes each gate compares, with their degraded variants, under the
 * interpretations the gates give them.
 *
 * Each interpretation of a program is one line of tab-separated values,
 * after a line naming the columns: the program and its interpretation; every
 * count of the exploration (tcalc_core.h) and its flags, and whether they
 * were the same in every run; then the cost of one run over N runs (5
 * unless given): the median, least and most wall time, the median time of
 * the exploration alone, and the median, least and most peak resident set.
 * A run is a child process of its own, which reads the program, explores it
 * and frees everything, so its peak resident set is its own and the process
 * measuring never holds the core's memory.  The counts do not depend on time
 * or load; the costs do.  The exit status is 1 when a program was refused or
 * a run failed, 2 when the command line was. */
#include "tcalc_core.h"
#include "tcalc_notation.h"
#include "tcalc_syntax.h"
#include "../../src/runner.h"   /* the schedule's names, as tcalc_cli.c has them */
#include "../../src/checked.h"  /* the shortcuts' mode, as tcalc_cli.c chooses it */

#include <errno.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

/* The programs of the growth gates are those of tcalc_growth_test.c,
 * included whole so that they stay its own; its main, renamed, is not
 * called here. */
#define main tcalc_growth_gates
#include "tcalc_growth_test.c"
#undef main

/* As tcalc_cli.c has them (TCALC_VERSION, TCALC_DEFAULT_BUDGET); a run of
 * this driver and the CLI's (explored ...) lines must agree on every file. */
#define CLI_VERSION "0.1"
#define CLI_BUDGET UINT64_C(100000)

typedef struct {
    char name[160];
    char *text;
    size_t length;
    TcNotation notation;
    bool given;            /* the interpretation is given (a growth program) */
    TcInterpretation how;  /* when given */
} Program;

enum {
    C_OUTCOMES, C_AMBIGUOUS, C_STATES, C_WORK, C_UNIFICATIONS, C_ATOMS_MET, C_MATCHES,
    C_ATOMS_STORED, C_PATTERNS_TRIED, C_IDENTITY_WORK, C_INDEXES,
    C_FINISHED, C_CYCLIC, C_COMPLETE_MEMORY, C_DECIDER_FAILED, C_SHORTCUTS_DISAGREED,
    COUNTS
};
#define FIRST_FLAG C_FINISHED

static const char *const count_name[COUNTS] = {
    "outcomes", "ambiguous", "states", "work", "unifications", "atoms_met", "matches",
    "atoms_stored", "patterns_tried", "identity_work", "indexes",
    "finished", "cyclic", "complete_memory", "decider_failed", "shortcuts_disagreed",
};

/* What a child process reports of one run. */
typedef struct {
    int status;              /* 0; 1 memory ran out; 2 the program was refused */
    bool has_step;           /* a probe: the program names its step ... */
    int step;                /* ... this one */
    uint64_t count[COUNTS];
    uint64_t wall_ns, explore_ns;
    long rss_kb;
    char interpretation[512];
    char message[256];
} Sample;

static TcShortcuts file_shortcuts = TC_SHORTCUTS_TAKEN;
static uint32_t file_shortcut_period;

static uint64_t now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static void append(char *out, size_t size, size_t *at, const char *format, ...) {
    if (*at >= size) return;
    va_list args;
    va_start(args, format);
    int w = vsnprintf(out + *at, size - *at, format, args);
    va_end(args);
    if (w > 0) *at += (size_t)w;
}

/* The program, read into TERMS as tcalc_cli.c reads it. */
static TcProgram *read_program(const Program *p, TcTerms *terms, TcDeclarations *d, Sample *s) {
    TcSyntaxError e;
    memset(&e, 0, sizeof e);
    TcProgram *program = NULL;
    if (p->notation == TC_NOTATION_TCALC) {
        program = tc_read_program(terms, p->text, p->length, d, &e);
    } else {
        TcCanonical c;
        if (tc_notation_translate(p->notation, p->text, p->length, &c, &e)) {
            program = tc_read_program(terms, c.text, c.length, d, &e);
            tc_canonical_free(&c);
        }
    }
    if (!program) {
        s->status = e.line ? 2 : 1;
        if (e.line) snprintf(s->message, sizeof s->message, "%zu:%zu: %s", e.line, e.column, e.message);
        else snprintf(s->message, sizeof s->message, "out of memory");
    }
    return program;
}

/* The interpretation of a run under STEP: the program's declarations, then
 * the CLI's defaults (tcalc_cli.c, run_open, with no profile). */
static bool settle(const Program *p, const TcDeclarations *d, int step, TcInterpretation *how, Sample *s) {
    if (p->given) {
        *how = p->how;
        return true;
    }
    if (d->has_version && strcmp(d->version, CLI_VERSION) != 0) {
        s->status = 2;
        snprintf(s->message, sizeof s->message, "the program is written for tcalc@%s", d->version);
        return false;
    }
    *how = (TcInterpretation){
        .step = (TcStep)step,
        .ask = d->has_ask ? d->ask : TC_ASK_AFTER_TELLS,
        .store = d->has_store ? d->store : TC_STORE_MULTISET,
        .matches = d->has_matches ? d->matches : TC_MATCHES_SYMMETRIC,
        .backend = d->has_backend ? d->backend : TC_BACKEND_C,
        .observe = d->has_observe ? d->observe : TC_OBSERVE_OUTCOMES,
        .schedule = d->has_schedule ? d->schedule : RUN_SCHEDULE_CANONICAL,
        .budget = d->has_budget ? d->budget : CLI_BUDGET,
        .region = d->region, .regions = d->regions,
        .shortcuts = file_shortcuts, .shortcut_period = file_shortcut_period,
    };
    if (how->backend != TC_BACKEND_C) {
        s->status = 2;
        snprintf(s->message, sizeof s->message, "backend %s: this driver links no flat decider",
                 tc_backend_name(how->backend));
        return false;
    }
    return true;
}

/* The interpretation as one word: a profile, with the shortcuts beside it. */
static void describe(const TcProgram *program, const TcInterpretation *how, char *out, size_t size) {
    static const char *const shortcut_name[] = {"taken", "none", "checked", "sampled"};
    size_t at = 0;
    append(out, size, &at, "step=%s;ask=%s;store=%s", tc_step_name(how->step), tc_ask_name(how->ask),
           tc_store_name(how->store));
    if (how->step == TC_STEP_EVERY || how->step == TC_STEP_UNIQUE) {
        append(out, size, &at, ";region=");
        if (!how->regions) append(out, size, &at, "all");
        for (uint32_t i = 0; i < how->regions; i++)
            append(out, size, &at, "%s%s", i ? "+" : "", tc_program_rule_name(program, how->region[i]));
    }
    append(out, size, &at, ";matches=%s;observe=%s", tc_matches_name(how->matches),
           tc_observe_name(how->observe));
    if (how->observe == TC_OBSERVE_RUN) append(out, size, &at, ";schedule=%s", run_schedule_name(how->schedule));
    append(out, size, &at, ";budget=%" PRIu64 ";backend=%s;shortcuts=%s", how->budget,
           tc_backend_name(how->backend), shortcut_name[how->shortcuts]);
    if (how->shortcuts == TC_SHORTCUTS_SAMPLED) append(out, size, &at, ":%" PRIu32, how->shortcut_period);
}

static bool write_all(int fd, const void *bytes, size_t n) {
    const char *at = bytes;
    while (n > 0) {
        ssize_t w = write(fd, at, n);
        if (w < 0 && errno == EINTR) continue;
        if (w <= 0) return false;
        at += w;
        n -= (size_t)w;
    }
    return true;
}

static bool read_all(int fd, void *bytes, size_t n) {
    char *at = bytes;
    while (n > 0) {
        ssize_t r = read(fd, at, n);
        if (r < 0 && errno == EINTR) continue;
        if (r <= 0) return false;
        at += r;
        n -= (size_t)r;
    }
    return true;
}

/* One run, in a child process: reads the program, explores it under STEP
 * (a probe only says which step the program names) and frees everything. */
static void child(const Program *p, int step, bool probe, int fd) {
    Sample s;
    memset(&s, 0, sizeof s);
    uint64_t start = now_ns();
    TcTerms *terms = tc_terms_new();
    TcDeclarations d;
    memset(&d, 0, sizeof d);
    TcProgram *program = NULL;
    if (!terms) {
        s.status = 1;
        snprintf(s.message, sizeof s.message, "out of memory");
    } else {
        program = read_program(p, terms, &d, &s);
    }
    if (program && probe) {
        s.has_step = p->given || d.has_step;
        s.step = p->given ? (int)p->how.step : d.has_step ? (int)d.step : 0;
    } else if (program) {
        TcInterpretation how;
        if (settle(p, &d, step, &how, &s)) {
            describe(program, &how, s.interpretation, sizeof s.interpretation);
            uint64_t explore = now_ns();
            TcOutcomes *o = tc_explore(program, &how);
            s.explore_ns = now_ns() - explore;
            if (!o) {
                s.status = 1;
                snprintf(s.message, sizeof s.message, "out of memory");
            } else {
                s.count[C_OUTCOMES] = tc_outcomes_count(o);
                s.count[C_AMBIGUOUS] = tc_outcomes_ambiguous(o);
                s.count[C_STATES] = tc_outcomes_states(o);
                s.count[C_WORK] = tc_outcomes_work(o);
                s.count[C_UNIFICATIONS] = tc_outcomes_unifications(o);
                s.count[C_ATOMS_MET] = tc_outcomes_atoms_met(o);
                s.count[C_MATCHES] = tc_outcomes_matches(o);
                s.count[C_ATOMS_STORED] = tc_outcomes_atoms_stored(o);
                s.count[C_PATTERNS_TRIED] = tc_outcomes_patterns_tried(o);
                s.count[C_IDENTITY_WORK] = tc_outcomes_identity_work(o);
                s.count[C_INDEXES] = tc_outcomes_indexes(o);
                s.count[C_FINISHED] = tc_outcomes_finished(o);
                s.count[C_CYCLIC] = tc_outcomes_cyclic(o);
                s.count[C_COMPLETE_MEMORY] = tc_outcomes_complete_memory(o);
                s.count[C_DECIDER_FAILED] = tc_outcomes_decider_failed(o);
                s.count[C_SHORTCUTS_DISAGREED] = tc_outcomes_shortcuts_disagreed(o);
                tc_outcomes_free(o);
            }
        }
    }
    tc_program_free(program);
    free(d.region);
    tc_terms_free(terms);
    s.wall_ns = now_ns() - start;
    struct rusage usage;
    if (getrusage(RUSAGE_SELF, &usage) == 0) s.rss_kb = usage.ru_maxrss;
    _exit(write_all(fd, &s, sizeof s) ? 0 : 3);
}

/* One run of P, its report in *S.  False when the run itself failed (it
 * crashed, or reported nothing), which is written to stderr. */
static bool sample(const Program *p, int step, bool probe, Sample *s) {
    int fds[2];
    if (pipe(fds) != 0) {
        perror("tcalc_measure: pipe");
        return false;
    }
    fflush(stdout);
    fflush(stderr);
    pid_t pid = fork();
    if (pid < 0) {
        perror("tcalc_measure: fork");
        close(fds[0]);
        close(fds[1]);
        return false;
    }
    if (pid == 0) {
        close(fds[0]);
        child(p, step, probe, fds[1]);
    }
    close(fds[1]);
    bool reported = read_all(fds[0], s, sizeof *s);
    close(fds[0]);
    int status = 0;
    while (waitpid(pid, &status, 0) < 0)
        if (errno != EINTR) {
            perror("tcalc_measure: waitpid");
            return false;
        }
    if (WIFSIGNALED(status)) {
        fprintf(stderr, "tcalc_measure: %s: a run ended by signal %d\n", p->name, WTERMSIG(status));
        return false;
    }
    if (!reported || !WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        fprintf(stderr, "tcalc_measure: %s: a run reported nothing\n", p->name);
        return false;
    }
    return true;
}

static int u64_order(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

/* The median of V (sorted here): the middle value, or the mean of the two. */
static double median(uint64_t *v, unsigned n) {
    qsort(v, n, sizeof *v, u64_order);
    return n % 2 ? (double)v[n / 2] : ((double)v[n / 2 - 1] + (double)v[n / 2]) / 2.0;
}

/* RUNS runs of P under STEP, and its line.  0, or 1 when a run failed. */
static int measure(const Program *p, int step, unsigned runs) {
    Sample *s = calloc(runs, sizeof *s);
    uint64_t *wall = calloc(runs, sizeof *wall), *explore = calloc(runs, sizeof *explore),
             *rss = calloc(runs, sizeof *rss);
    int failed = !s || !wall || !explore || !rss;
    if (failed) fprintf(stderr, "tcalc_measure: out of memory\n");
    for (unsigned i = 0; !failed && i < runs; i++) {
        if (!sample(p, step, false, &s[i])) failed = 1;
        else if (s[i].status) {
            fprintf(stderr, "tcalc_measure: %s: %s\n", p->name, s[i].message);
            failed = 1;
        }
    }
    if (!failed) {
        bool stable = true;
        for (unsigned i = 0; i < runs; i++) {
            if (memcmp(s[i].count, s[0].count, sizeof s[0].count) != 0 ||
                strcmp(s[i].interpretation, s[0].interpretation) != 0)
                stable = false;
            wall[i] = s[i].wall_ns;
            explore[i] = s[i].explore_ns;
            rss[i] = s[i].rss_kb > 0 ? (uint64_t)s[i].rss_kb : 0;
        }
        double wall_median = median(wall, runs), explore_median = median(explore, runs),
               rss_median = median(rss, runs);
        printf("%s\t%s", p->name, s[0].interpretation);
        for (int c = 0; c < COUNTS; c++) {
            if (c >= FIRST_FLAG) printf("\t%s", s[0].count[c] ? "true" : "false");
            else printf("\t%" PRIu64, s[0].count[c]);
        }
        printf("\t%s\t%u\t%.3f\t%.3f\t%.3f\t%.3f\t%.0f\t%" PRIu64 "\t%" PRIu64 "\n", stable ? "true" : "false",
               runs, wall_median / 1e6, (double)wall[0] / 1e6, (double)wall[runs - 1] / 1e6,
               explore_median / 1e6, rss_median, rss[0], rss[runs - 1]);
        if (!stable) fprintf(stderr, "tcalc_measure: %s: the counts differ between runs\n", p->name);
    }
    free(s);
    free(wall);
    free(explore);
    free(rss);
    return failed;
}

/* A file's program, measured under its step, or under every step in turn
 * when it names none, as the CLI runs it. */
static int measure_file(const char *path, unsigned runs) {
    FILE *f = fopen(path, "rb");
    if (!f) {
        fprintf(stderr, "tcalc_measure: cannot open %s\n", path);
        return 1;
    }
    Program p;
    memset(&p, 0, sizeof p);
    size_t cap = 0;
    bool ok = true;
    for (;;) {
        if (p.length == cap) {
            cap = cap ? cap * 2 : 65536;
            char *grown = realloc(p.text, cap);
            if (!grown) { ok = false; break; }
            p.text = grown;
        }
        size_t got = fread(p.text + p.length, 1, cap - p.length, f);
        p.length += got;
        if (got == 0) break;
    }
    ok = ok && !ferror(f);
    fclose(f);
    if (!ok) {
        fprintf(stderr, "tcalc_measure: cannot read %s\n", path);
        free(p.text);
        return 1;
    }
    const char *base = strrchr(path, '/');
    base = base ? base + 1 : path;
    const char *dot = strrchr(base, '.');
    size_t stem = dot && dot != base ? (size_t)(dot - base) : strlen(base);
    snprintf(p.name, sizeof p.name, "%.*s", (int)stem, base);
    p.notation = tc_notation_of_path(path);
    Sample probe;
    int failed = 0;
    if (!sample(&p, 0, true, &probe)) failed = 1;
    else if (probe.status) {
        fprintf(stderr, "tcalc_measure: %s: %s\n", path, probe.message);
        failed = 1;
    } else {
        int first = probe.has_step ? probe.step : 0;
        int last = probe.has_step ? probe.step : TC_STEP_COUNT - 1;
        for (int step = first; step <= last; step++) failed |= measure(&p, step, runs);
    }
    free(p.text);
    return failed;
}

/* The growth gates' programs at the sizes each gate compares (as in
 * tcalc_growth_test.c's main), and the degraded variants of the gates that
 * have them. */
typedef struct {
    const char *gate;
    void (*make)(Text *, long);
    long n[2];
    long *knob;   /* the gate's other size, set before the program is made */
    long k[2];
    TcStep step;
    TcStore store;
    TcShortcuts shortcuts;
    bool degradable;
} Growth;

static const Growth growth_programs[] = {
    {"chain", chain, {400, 800}, NULL, {0, 0}, TC_STEP_EVERY, TC_STORE_SET, TC_SHORTCUTS_TAKEN, false},
    {"closure", closure, {60, 120}, NULL, {0, 0}, TC_STEP_EVERY, TC_STORE_SET, TC_SHORTCUTS_TAKEN, false},
    {"demand", demand, {300, 600}, NULL, {0, 0}, TC_STEP_EVERY, TC_STORE_SET, TC_SHORTCUTS_TAKEN, false},
    {"joins", joins, {200, 200}, &joins_k, {50, 100}, TC_STEP_EVERY, TC_STORE_SET, TC_SHORTCUTS_TAKEN, false},
    {"keyed", keyed, {200, 400}, NULL, {0, 0}, TC_STEP_EVERY, TC_STORE_SET, TC_SHORTCUTS_TAKEN, true},
    {"guard", guard, {200, 400}, NULL, {0, 0}, TC_STEP_EVERY, TC_STORE_SET, TC_SHORTCUTS_TAKEN, true},
    {"indexes", indexes, {50, 50}, &index_k, {3, 6}, TC_STEP_EVERY, TC_STORE_SET, TC_SHORTCUTS_TAKEN, true},
    {"step-one", step_one, {400, 800}, NULL, {0, 0}, TC_STEP_ONE, TC_STORE_MULTISET, TC_SHORTCUTS_TAKEN, true},
    {"takes", takes, {300, 600}, NULL, {0, 0}, TC_STEP_ONE, TC_STORE_MULTISET, TC_SHORTCUTS_TAKEN, true},
    {"bag", bag, {300, 600}, NULL, {0, 0}, TC_STEP_ONE, TC_STORE_MULTISET, TC_SHORTCUTS_TAKEN, true},
    {"dedup", dedup, {300, 600}, &dedup_k, {6, 6}, TC_STEP_ONE, TC_STORE_MULTISET, TC_SHORTCUTS_NONE, true},
};

static int measure_growth(unsigned runs) {
    int failed = 0;
    for (size_t g = 0; g < sizeof growth_programs / sizeof growth_programs[0]; g++) {
        const Growth *gp = &growth_programs[g];
        for (int variant = 0; variant < (gp->degradable ? 2 : 1); variant++)
            for (int size = 0; size < 2; size++) {
                Program p;
                memset(&p, 0, sizeof p);
                size_t at = 0;
                append(p.name, sizeof p.name, &at, "growth/%s%s/n=%ld", gp->gate, variant ? "/degraded" : "",
                       gp->n[size]);
                if (gp->knob) append(p.name, sizeof p.name, &at, "/k=%ld", gp->k[size]);
                degraded = variant == 1;
                if (gp->knob) *gp->knob = gp->k[size];
                Text t = {0};
                gp->make(&t, gp->n[size]);
                degraded = false;
                p.text = t.text;
                p.length = t.len;
                p.notation = TC_NOTATION_TCALC;
                p.given = true;
                /* tcalc_growth_test.c, run() */
                p.how = (TcInterpretation){.step = gp->step, .ask = TC_ASK_AFTER_TELLS, .store = gp->store,
                                           .matches = TC_MATCHES_SYMMETRIC, .budget = UINT64_MAX,
                                           .backend = TC_BACKEND_C, .observe = TC_OBSERVE_OUTCOMES,
                                           .shortcuts = gp->shortcuts};
                failed |= measure(&p, (int)gp->step, runs);
                free(t.text);
            }
    }
    return failed;
}

static int usage(void) {
    fprintf(stderr, "usage: tcalc_measure [--runs N] [--growth] [FILE ...]\n");
    return 2;
}

int main(int argc, char **argv) {
    unsigned runs = 5;
    bool growth = false;
    int i = 1;
    for (; i < argc && strncmp(argv[i], "--", 2) == 0; i++) {
        if (strcmp(argv[i], "--growth") == 0) growth = true;
        else if (strcmp(argv[i], "--runs") == 0 && i + 1 < argc) {
            char *stop;
            unsigned long n = strtoul(argv[++i], &stop, 10);
            if (*stop || n == 0 || n > 1000) return usage();
            runs = (unsigned)n;
        } else if (strcmp(argv[i], "--") == 0) {
            i++;
            break;
        } else {
            return usage();
        }
    }
    if (i == argc && !growth) return usage();
    /* the shortcuts as tcalc_cli.c chooses them (shortcuts_chosen); CETTA_CHECK
     * itself was applied, or refused with status 2, at start-up */
    if (CETTA_CHECK_ACTIVE(CETTA_CHECK_TCALC_SHORTCUTS)) {
        switch (cetta_check_mode(CETTA_CHECK_TCALC_SHORTCUTS)) {
        case CETTA_CHECK_MODE_REFERENCE: file_shortcuts = TC_SHORTCUTS_NONE; break;
        case CETTA_CHECK_MODE_CHECKED: file_shortcuts = TC_SHORTCUTS_CHECKED; break;
        case CETTA_CHECK_MODE_SAMPLED:
            file_shortcuts = TC_SHORTCUTS_SAMPLED;
            file_shortcut_period = cetta_check_period(CETTA_CHECK_TCALC_SHORTCUTS);
            break;
        default: break;
        }
    }
    printf("program\tinterpretation");
    for (int c = 0; c < COUNTS; c++) printf("\t%s", count_name[c]);
    printf("\tcounts_stable\truns\twall_ms_median\twall_ms_min\twall_ms_max\texplore_ms_median"
           "\trss_kb_median\trss_kb_min\trss_kb_max\n");
    int failed = 0;
    for (; i < argc; i++) failed |= measure_file(argv[i], runs);
    if (growth) failed |= measure_growth(runs);
    return failed ? 1 : 0;
}
