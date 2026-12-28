/*
 * Threaded rho runs (src/rhocalc_core.c): memory held by task regions, in
 * the manner of region-based memory management (Tofte and Talpin), so a
 * run holds what its live tasks need; continuations placed by their
 * parties, so positions and names do not depend on scheduling; and names
 * drawn from shares in the style of interval tree clocks (Almeida, Baquero
 * and Fonte 2008), so no name is drawn twice.
 *
 *   Memory.  The duplicator loop x!(D(x)) | D(x) run for 10^3 to 10^6 COMMs
 *   on 1, 2 and 4 workers ends with its two processes and what their
 *   regions hold, the same bytes whatever the number of COMMs, with no more
 *   regions made, no more scratch, and a heap and a peak RSS that a run of
 *   10^6 COMMs leaves where one of 10^5 left them.  A
 *   burst of 4000 live tasks before the loop makes a region for each, and
 *   once the live tasks fall the run gives them back.
 *   Placement.  A spawn's components draw from the balanced pieces of the
 *   spawner's supply and a COMM's continuation from the join of its
 *   parties'; on two loops side by side, on one channel and on two, and on
 *   two relays whose every task draws a name, the sorted positions and
 *   names are the same on every run and any number of workers.  Placing
 *   continuations by the party that found the match
 *   instead (a test hook) changes them.  A spawn of 640 components lies
 *   within 11 halvings, and 320 COMMs among them on one channel join their
 *   parties' pieces in the word: no block is made.
 *   Names.  Every task of the duplicator loop drawing a name for 10^6 COMMs
 *   draws in the root block, no name twice, and the supply that ran the
 *   loop gets its place back at the latest clock.
 */
#define CETTA_TEST_HOOKS 1
#define _POSIX_C_SOURCE 200809L

#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#if defined(__GLIBC__)
#include <malloc.h>
#endif

#include "atom.h"
#include "fair_work_pool.h"
#include "parallel_executor.h"
#include "rhocalc_core.h"
#include "rhocalc_syntax.h"
#include "sharded_rendezvous.h"
#include "symbol.h"

/* A sanitizer keeps memory of its own: AddressSanitizer quarantines what is
   freed, and ThreadSanitizer shadows what is touched and keeps state for
   each thread, and the allocator is the sanitizer's.  Under one the heap and
   the peak RSS measure the sanitizer, not the run, so they are checked in
   builds without one; the census checks hold in every build. */
#if defined(__SANITIZE_ADDRESS__) || defined(__SANITIZE_THREAD__)
#define MEMORY_MEASURES_THE_RUN 0
#elif defined(__has_feature)
#if __has_feature(address_sanitizer) || __has_feature(thread_sanitizer)
#define MEMORY_MEASURES_THE_RUN 0
#endif
#endif
#ifndef MEMORY_MEASURES_THE_RUN
#define MEMORY_MEASURES_THE_RUN 1
#endif

static int g_failures;

#define CHECK(condition, ...)                                         \
    do {                                                              \
        if (!(condition)) {                                           \
            g_failures++;                                             \
            fprintf(stderr, "FAIL: " __VA_ARGS__);                    \
            fputc('\n', stderr);                                      \
        }                                                             \
    } while (0)

static Arena g_arena;

static Atom *parse_as(const char *text, RhocalcSemanticProfileId profile) {
    Atom **atoms = NULL;
    int n = rhocalc_parse_text(text, profile,
                               CETTA_SYNTAX_MRHO, &g_arena, &atoms);
    Atom *atom = n == 1 ? atoms[0] : NULL;
    free(atoms);
    if (!atom)
        fprintf(stderr, "FAIL: could not parse %s: %s\n", text,
                rhocalc_last_parse_error() ? rhocalc_last_parse_error() : "");
    return atom;
}

static Atom *parse(const char *text) {
    return parse_as(text, RHOCALC_SEMANTIC_PROFILE_STRICT_CORE);
}

static bool run_profile(Atom *proc, RhocalcSemanticProfileId semantic_profile,
                        const RhocalcEvalContext *eval_context,
                        uint32_t threads, uint32_t limit,
                        RhoReductionResult *out) {
    RhoRuntimeProfile profile = {
        .scheduler_policy = RUN_SCHEDULE_CANONICAL,
        .reduction_limit = limit,
        .thread_count = threads,
        .threaded = true,
    };
    *out = (RhoReductionResult){0};
    bool ok = rhocalc_reduce_to_quiescence(
        &g_arena, proc, semantic_profile, &profile, eval_context, out);
    if (!ok)
        fprintf(stderr, "run failed: %s\n",
                rhocalc_last_validation_error() ? rhocalc_last_validation_error() : "");
    return ok;
}

static bool run(Atom *proc, uint32_t threads, uint32_t limit,
                RhoReductionResult *out) {
    return run_profile(proc, RHOCALC_SEMANTIC_PROFILE_STRICT_CORE, NULL,
                       threads, limit, out);
}

/* D(x) = for (y <- x) (*y | x!(*y)) on X, and the loop x!(D(x)) | D(x). */
static char *loop_on(const char *x) {
    char dup[512], *loop = malloc(1200);
    snprintf(dup, sizeof(dup),
             "(rho:recv %s $y (rho:par (rho:drop $y) (rho:send %s (rho:drop $y))))",
             x, x);
    snprintf(loop, 1200, "(rho:par %s (rho:send %s %s))", dup, x, dup);
    return loop;
}

/* ── What a run leaves ───────────────────────────────────────────────── */

/* An entry: "live", a position (a numeral) and "next" a spelling, or
   "name" and a spelling. */
#define ENTRY_MAX (CETTA_GENERATED_NAME_NUMERAL_MAX + CETTA_GENERATED_NAME_SPELLING_MAX + 16u)

typedef struct {
    char text[ENTRY_MAX];
} Entry;

typedef struct {
    Entry *items;
    size_t len, cap;
    pthread_mutex_t mutex;
    /* Draws into names, with an index. */
    CettaGeneratedName *names;
    _Atomic size_t names_len;
    size_t names_cap;
    _Atomic size_t blocked;   /* drawn names beyond the root block */
    size_t live_blocked;      /* live tasks beyond the root block */
    unsigned live_deepest;    /* the deepest live task's interval */
} Observed;

static void observed_add(Observed *o, const char *text) {
    pthread_mutex_lock(&o->mutex);
    if (o->len == o->cap) {
        o->cap = o->cap ? 2u * o->cap : 64u;
        o->items = realloc(o->items, o->cap * sizeof(*o->items));
    }
    snprintf(o->items[o->len++].text, sizeof(o->items[0].text), "%s", text);
    pthread_mutex_unlock(&o->mutex);
}

static void spell_name(CettaGeneratedName name, char *out) {
    if (!cetta_generated_name_spell(CETTA_NAME_KIND_SPACE, name, out,
                                    CETTA_GENERATED_NAME_SPELLING_MAX))
        strcpy(out, "<unspelled>");
}

/* A position: the share of a supply, behind its block's key. */
static void spell_position(const CettaNameSupply *supply, char *out) {
    size_t length = 0u;
    if (supply->block) {
        length = (size_t)sprintf(out, "%016llx%016llx.",
                                 (unsigned long long)supply->block->key_hi,
                                 (unsigned long long)supply->block->key_lo);
    }
    size_t share = cetta_name_share_spell(supply->share, out + length);
    if (share == 0u)
        strcpy(out + length, "<none>");
    else
        out[length + share] = '\0';
}

static void on_drawn(void *context, CettaGeneratedName name) {
    Observed *o = context;
    if (cetta_generated_name_block(name))
        atomic_fetch_add_explicit(&o->blocked, 1u, memory_order_relaxed);
    if (o->names) {
        size_t at = atomic_fetch_add_explicit(&o->names_len, 1u,
                                              memory_order_relaxed);
        if (at < o->names_cap)
            o->names[at] = name;
    } else {
        char text[CETTA_GENERATED_NAME_SPELLING_MAX];
        spell_name(name, text);
        char entry[ENTRY_MAX];
        snprintf(entry, sizeof(entry), "name %s", text);
        observed_add(o, entry);
    }
}

static void on_live(void *context, const CettaNameSupply *supply, Atom *proc) {
    (void)proc;
    Observed *o = context;
    if (supply->block)
        o->live_blocked++;
    else if (!(supply->share & CETTA_NAME_SHARE_CODED) && supply->share &&
             63u - (unsigned)__builtin_clzll(supply->share) > o->live_deepest)
        o->live_deepest = 63u - (unsigned)__builtin_clzll(supply->share);
    char position[CETTA_GENERATED_NAME_NUMERAL_MAX], next[CETTA_GENERATED_NAME_SPELLING_MAX];
    spell_position(supply, position);
    /* The name of the task's place and clock: its next counted name. */
    CettaGeneratedName name = {supply->share,
                               supply->drawn[CETTA_NAME_KIND_SPACE] + 1u,
                               (uintptr_t)supply->block | CETTA_NAME_FORM_COUNTED};
    spell_name(name, next);
    char entry[ENTRY_MAX];
    snprintf(entry, sizeof(entry), "live %s next %s", position, next);
    observed_add(o, entry);
}

static int compare_entries(const void *left, const void *right) {
    return strcmp(((const Entry *)left)->text, ((const Entry *)right)->text);
}

/* The sorted multiset of what a run leaves, as one text. */
static char *outcome_of(Observed *o) {
    qsort(o->items, o->len, sizeof(*o->items), compare_entries);
    size_t size = 1u;
    for (size_t i = 0u; i < o->len; i++)
        size += strlen(o->items[i].text) + 1u;
    char *text = malloc(size), *at = text;
    for (size_t i = 0u; i < o->len; i++)
        at += sprintf(at, "%s\n", o->items[i].text);
    *at = '\0';
    return text;
}

static void observed_reset(Observed *o) {
    o->len = 0u;
    o->live_blocked = 0u;
    o->live_deepest = 0u;
    atomic_store(&o->names_len, 0u);
    atomic_store(&o->blocked, 0u);
}

/* One run of PROC watched, from a root supply of its own, as a run of the
   program has: its outcome as text, NULL when it failed. */
static char *watched_run(Atom *proc, uint32_t threads, uint32_t limit,
                         bool finder_placement, bool draws, Observed *o) {
    observed_reset(o);
    CettaNameSupply root;
    cetta_name_supply_init_root(&root);
    CettaNameSupply *previous = cetta_name_supply_install(&root);
    RhocalcThreadedTestHooks hooks = {
        .finder_placement = finder_placement,
        .draw_each_task = draws,
        .drawn = on_drawn,
        .live = on_live,
        .context = o,
    };
    rhocalc_threaded_test_hooks_set(&hooks);
    RhoReductionResult result;
    bool ok = run(proc, threads, limit, &result);
    rhocalc_threaded_test_hooks_set(NULL);
    cetta_name_supply_install(previous);
    cetta_name_supply_dispose(&root);
    return ok ? outcome_of(o) : NULL;
}

static size_t heap_in_use(void) {
#if defined(__GLIBC__)
    return mallinfo2().uordblks;
#else
    return 0u;
#endif
}

static long peak_rss_kib(void) {
    struct rusage usage;
    return getrusage(RUSAGE_SELF, &usage) == 0 ? usage.ru_maxrss : 0;
}

/* ── Memory ──────────────────────────────────────────────────────────── */

static void test_memory(Atom *loop) {
    static const uint32_t workers[3] = {1u, 2u, 4u};
    static const uint32_t limits[4] = {1000u, 10000u, 100000u, 1000000u};
    RhocalcThreadedCensus census[3][4];
    long rss_small = 0, rss_large = 0;
    size_t heap_small = 0u, heap_large = 0u;
    for (unsigned w = 0u; w < 3u; w++) {
        for (unsigned l = 0u; l < 4u; l++) {
            /* The heap and the peak RSS before and after the last run, 10^5
               and then 10^6 COMMs on 4 workers: the same threads, their
               allocator caches warm, so the difference is what the COMMs
               add.  (A persistent worker's cache keeps some chunks it
               freed, which the heap counts as in use.) */
            if (l == 3u && w == 2u) {
                rss_small = peak_rss_kib();
                heap_small = heap_in_use();
            }
            RhoReductionResult result;
            bool ok = run(loop, workers[w], limits[l], &result);
            rhocalc_threaded_last_census(&census[w][l]);
            CHECK(ok && result.status == RHOCALC_REDUCTION_LIMIT_EXHAUSTED &&
                      result.reductions_taken == limits[l],
                  "the loop runs %u COMMs on %u workers", limits[l], workers[w]);
        }
    }
    rss_large = peak_rss_kib();
    heap_large = heap_in_use();
    bool live_ok = true, bytes_ok = true, regions_ok = true, scratch_ok = true;
    for (unsigned w = 0u; w < 3u; w++)
        for (unsigned l = 0u; l < 4u; l++) {
            const RhocalcThreadedCensus *c = &census[w][l];
            live_ok = live_ok && c->live_tasks == 2u;
            bytes_ok = bytes_ok && c->live_task_bytes == census[0][0].live_task_bytes;
            /* Regions are made for the tasks live at once (three, between
               a COMM and its spawn) and the regions kept at hand (16 by
               each worker, and a stock's worth in the run's pool), never
               per COMM. */
            uint64_t need = 3u + 16u * (workers[w] + 1u);
            regions_ok = regions_ok &&
                         c->regions_made - c->regions_given_back <= need &&
                         c->regions_made <= 2u * need;
            scratch_ok = scratch_ok && c->scratch_reserved == census[w][0].scratch_reserved;
        }
    CHECK(live_ok, "every run ends with the loop's two processes");
    CHECK(bytes_ok, "their regions hold %llu bytes after every run, whatever "
                    "the COMMs and workers", (unsigned long long)census[0][0].live_task_bytes);
    CHECK(regions_ok, "no run makes or holds more regions than its live "
                      "tasks and stocks need (%llu at 10^3, %llu at 10^6 on "
                      "4 workers)",
          (unsigned long long)census[2][0].regions_made,
          (unsigned long long)census[2][3].regions_made);
    CHECK(scratch_ok, "the workers' scratch does not grow with the COMMs");
#if !MEMORY_MEASURES_THE_RUN
    printf("NOTE: heap and peak RSS are not the loop's own under a sanitizer "
           "(%zu -> %zu bytes, %ld -> %ld KiB)\n",
           heap_small, heap_large, rss_small, rss_large);
#else
    CHECK(heap_large <= heap_small + 64u * 1024u,
          "a run of 10^6 COMMs leaves the heap where 10^5 left it (%zu -> "
          "%zu bytes)", heap_small, heap_large);
    CHECK(rss_large <= rss_small + 4096,
          "a run of 10^6 COMMs leaves the peak RSS where 10^5 left it "
          "(%ld -> %ld KiB)", rss_small, rss_large);
#endif
    CHECK(cetta_name_supply_live_blocks() == 0u,
          "the loop's supplies never leave the root block");
    printf("PASS: the duplicator loop on 1, 2 and 4 workers, 10^3 to 10^6 "
           "COMMs: it ends with 2 tasks holding %llu bytes in their regions "
           "(%llu reserved), %llu-%llu regions made, %llu scratch bytes on 4 "
           "workers; from 10^5 to 10^6 COMMs on 4 workers heap %zu -> %zu "
           "bytes, peak RSS %ld -> %ld KiB\n",
           (unsigned long long)census[0][0].live_task_bytes,
           (unsigned long long)census[0][0].live_task_reserved,
           (unsigned long long)census[0][0].regions_made,
           (unsigned long long)census[2][3].regions_made,
           (unsigned long long)census[2][3].scratch_reserved,
           heap_small, heap_large, rss_small, rss_large);
}

/* A burst of 2000 sends and 2000 receives on one channel beside the loop:
   4000 tasks live at once, each in a region of its own, then two.  The run
   ends holding only what the loop's live tasks, the workers' stocks and a
   pool that can refill them need: the burst's regions were given back once
   no task needed them. */
static void test_memory_peak_falls(void) {
    static const uint32_t workers[3] = {1u, 2u, 4u};
    enum { BURST = 2000 };
    const char *dup =
        "(rho:recv (rho:quote rho:nil) $y (rho:par (rho:drop $y) "
        "(rho:send (rho:quote rho:nil) (rho:drop $y))))";
    size_t cap = 64u + BURST * 48u + 3u * strlen(dup);
    char *text = malloc(cap);
    size_t len = (size_t)snprintf(text, cap, "(rho:par");
    for (unsigned i = 0u; i < BURST; i++)
        len += (size_t)snprintf(text + len, cap - len,
                                " (rho:send $b rho:nil) (rho:recv $b $x rho:nil)");
    snprintf(text + len, cap - len, " %s (rho:send (rho:quote rho:nil) %s))",
             dup, dup);
    Atom *proc = parse(text);
    free(text);
    if (!proc)
        return;
    bool ok = true, made_ok = true, held_ok = true;
    RhocalcThreadedCensus census[3];
    for (unsigned w = 0u; w < 3u; w++) {
        RhoReductionResult result;
        ok = ok && run(proc, workers[w], 100000u, &result) &&
             result.reductions_taken == 100000u;
        rhocalc_threaded_last_census(&census[w]);
        const RhocalcThreadedCensus *c = &census[w];
        made_ok = made_ok && c->regions_made >= 2u * BURST && c->live_tasks == 2u;
        held_ok = held_ok && c->regions_made - c->regions_given_back <=
                                 3u + 16u * (2u * workers[w] + 1u);
    }
    CHECK(ok, "the burst and the loop run 10^5 COMMs on 1, 2 and 4 workers");
    CHECK(made_ok, "the burst's 4000 tasks, live at once, each get a region "
                   "(%llu made on 4 workers)",
          (unsigned long long)census[2].regions_made);
    CHECK(held_ok, "the run ends holding what the loop's live tasks and the "
                   "stocks need, the burst's regions given back (%llu of %llu "
                   "on 4 workers)",
          (unsigned long long)census[2].regions_given_back,
          (unsigned long long)census[2].regions_made);
    printf("PASS: a burst of %u live tasks before the loop: %llu-%llu regions "
           "made, all but %llu-%llu given back once the live tasks fell\n",
           2u * BURST, (unsigned long long)census[0].regions_made,
           (unsigned long long)census[2].regions_made,
           (unsigned long long)(census[0].regions_made - census[0].regions_given_back),
           (unsigned long long)(census[2].regions_made - census[2].regions_given_back));
}

/* ── Placement ───────────────────────────────────────────────────────── */

/* Spawn pieces and the join of a COMM's parties, by hand: the first task
   takes the right half of the caller's supply (word 3). */
static void test_placement_by_hand(Observed *o) {
    Atom *three = parse("(rho:par (rho:drop $u) (rho:drop $v) (rho:drop $w))");
    char *outcome = three ? watched_run(three, 2u, 1000u, false, false, o) : NULL;
    /* The balanced pieces of 3: the first two share the left half, the
       third takes the right half. */
    CHECK(outcome && strstr(outcome, "live 2022100 ") &&
              strstr(outcome, "live 2022010 ") &&
              strstr(outcome, "live 20201 "),
          "a spawn's three components draw from the balanced pieces of its "
          "supply: %s", outcome ? outcome : "(failed)");
    free(outcome);
    Atom *comm = parse("(rho:par (rho:send $x rho:nil) (rho:recv $x $y (rho:drop $z)))");
    char *joined = comm ? watched_run(comm, 2u, 1000u, false, false, o) : NULL;
    CHECK(joined && strcmp(joined, "live 201 next &space(201.1)\n") == 0,
          "a COMM's continuation draws from the join of its parties' "
          "supplies, the share they were split from: %s",
          joined ? joined : "(failed)");
    free(joined);
    bool found_other = false;
    for (unsigned i = 0u; comm && i < 8u; i++) {
        char *by_finder = watched_run(comm, 2u, 1000u, true, false, o);
        found_other = found_other ||
                      (by_finder && strcmp(by_finder, "live 201 next &space(201.1)\n") != 0);
        free(by_finder);
    }
    CHECK(found_other, "placed by the finder, the continuation draws "
                       "elsewhere (the negative control)");
}

typedef struct {
    const char *label;
    Atom *proc;
    uint32_t limit;
    bool draws;
} PlacementCase;

/* Runs of a program on 1, 2 and 4 workers, RUNS times each: canonical
   placement leaves one outcome; placement by the finder leaves another,
   and usually several. */
static void test_placement_case(const PlacementCase *c, Observed *o) {
    enum { RUNS = 12 };
    static const uint32_t workers[3] = {1u, 2u, 4u};
    char *canonical = NULL;
    bool same = true;
    size_t runs = 0u;
    for (unsigned w = 0u; w < 3u; w++)
        for (unsigned r = 0u; r < RUNS; r++) {
            char *outcome = watched_run(c->proc, workers[w], c->limit, false,
                                        c->draws, o);
            runs++;
            if (!outcome) { same = false; continue; }
            if (!canonical) canonical = outcome;
            else { same = same && strcmp(canonical, outcome) == 0; free(outcome); }
        }
    size_t lines = 0u;
    for (const char *p = canonical; p && *p; p++) lines += *p == '\n';
    CHECK(same && canonical, "%s: %zu runs on 1, 2 and 4 workers leave the "
                             "same sorted positions and names", c->label, runs);
    /* The negative control. */
    char *first_finder = NULL;
    bool differs_from_canonical = false, finder_varies = false;
    for (unsigned w = 0u; w < 3u; w++)
        for (unsigned r = 0u; r < RUNS; r++) {
            char *outcome = watched_run(c->proc, workers[w], c->limit, true,
                                        c->draws, o);
            if (!outcome) continue;
            differs_from_canonical = differs_from_canonical ||
                                     (canonical && strcmp(canonical, outcome) != 0);
            if (!first_finder) first_finder = outcome;
            else { finder_varies = finder_varies || strcmp(first_finder, outcome) != 0; free(outcome); }
        }
    CHECK(differs_from_canonical, "%s: placed by the finder, positions and "
                                  "names differ (the negative control)", c->label);
    printf("PASS: %s: %zu runs, one outcome of %zu entries; placed by the "
           "finder the outcome differs%s\n",
           c->label, runs, lines,
           finder_varies ? " and changes from run to run" : "");
    free(first_finder);
    free(canonical);
}

/* Two relays of LENGTH COMMs side by side, on channels a0.. and b0..: each
   channel has one send and one receive, so every run has the same COMMs. */
static char *two_relays(unsigned length) {
    size_t size = 256u + 2u * length * 96u;
    char *text = malloc(size), *at = text;
    at += sprintf(at, "(rho:par");
    for (unsigned chain = 0u; chain < 2u; chain++) {
        char p = chain ? 'b' : 'a';
        at += sprintf(at, " (rho:send $%c0 rho:nil)", p);
        for (unsigned i = 0u; i < length; i++)
            at += sprintf(at, " (rho:recv $%c%u $x (rho:send $%c%u (rho:drop $x)))",
                          p, i, p, i + 1u);
    }
    sprintf(at, ")");
    return text;
}

/* A spawn as wide as hot_channel's, of stuck processes: every piece within
   the first task's half and 10 halvings, in the root block; and 320
   sends meeting 320 receives on one channel
   among 640 components: every continuation draws from the union of two
   pieces, which fits the word, so no block is made. */
static void test_wide_spawn(Observed *o) {
    enum { WIDE = 640u };
    char *text = malloc(64u * WIDE + 64u), *at = text;
    at += sprintf(at, "(rho:par");
    for (unsigned i = 0u; i < WIDE; i++)
        at += sprintf(at, " (rho:drop $v%u)", i);
    sprintf(at, ")");
    Atom *wide = parse(text);
    char *outcome = wide ? watched_run(wide, 4u, 1000u, false, false, o) : NULL;
    size_t lines = 0u;
    for (const char *p = outcome; p && *p; p++) lines += *p == '\n';
    CHECK(outcome && lines == WIDE && o->live_blocked == 0u &&
              o->live_deepest <= 11u && cetta_name_supply_live_blocks() == 0u,
          "a spawn of 640 lies in the root block within 11 halvings (%zu "
          "tasks, %zu beyond the root block, the deepest %u)",
          lines, o->live_blocked, o->live_deepest);
    unsigned deepest = o->live_deepest;
    free(outcome);
    at = text;
    at += sprintf(at, "(rho:par");
    for (unsigned i = 0u; i < WIDE / 2u; i++)
        at += sprintf(at, " (rho:recv $hot $x (rho:send $out%u (rho:drop $x)))"
                          " (rho:send $hot (rho:send $p%u rho:nil))", i, i);
    sprintf(at, ")");
    Atom *hot = parse(text);
    bool same = true;
    size_t comm_lines = 0u, blocked = 0u;
    for (unsigned w = 1u; hot && w <= 4u; w *= 2u) {
        char *comms = watched_run(hot, w, 1000000u, false, false, o);
        size_t n = 0u;
        for (const char *p = comms; p && *p; p++) n += *p == '\n';
        same = same && comms && n == WIDE / 2u;
        comm_lines = n;
        blocked += o->live_blocked;
        free(comms);
    }
    CHECK(same && blocked == 0u && cetta_name_supply_live_blocks() == 0u,
          "320 COMMs among a spawn of 640 join their parties' pieces in the "
          "word: %zu continuations, %zu beyond the root block", comm_lines,
          blocked);
    printf("PASS: a spawn of 640 components lies in the root block within %u "
           "halvings, and its 320 COMMs on one channel make no block\n",
           deepest);
    free(text);
}

static void test_placement(Observed *o) {
    test_placement_by_hand(o);
    test_wide_spawn(o);
    char *one = loop_on("(rho:quote rho:nil)");
    char *both = malloc(2600);
    snprintf(both, 2600, "(rho:par %s %s)", one, one);
    char *a = loop_on("$a"), *b = loop_on("$b");
    char *apart = malloc(2600);
    snprintf(apart, 2600, "(rho:par %s %s)", a, b);
    char *relays = two_relays(40u);
    PlacementCase cases[] = {
        {"two loops on one channel", parse(both), 2000u, false},
        {"two loops on two channels", parse(apart), 2000u, false},
        {"two relays of 40 COMMs, every task drawing a name", parse(relays),
         1000000u, true},
    };
    for (unsigned i = 0u; i < sizeof(cases) / sizeof(cases[0]); i++)
        if (cases[i].proc)
            test_placement_case(&cases[i], o);
    free(one); free(both); free(a); free(b); free(apart); free(relays);
}

/* ── Names ───────────────────────────────────────────────────────────── */

static int compare_names(const void *left, const void *right) {
    const CettaGeneratedName *a = left, *b = right;
    if (a->tag != b->tag) return a->tag < b->tag ? -1 : 1;
    if (a->hi != b->hi) return a->hi < b->hi ? -1 : 1;
    if (a->lo != b->lo) return a->lo < b->lo ? -1 : 1;
    return 0;
}

static void test_names(Atom *loop, Observed *o) {
    enum { COMMS = 1000000u };
    o->names_cap = 3u * COMMS + 8u;
    o->names = malloc(o->names_cap * sizeof(*o->names));
    CettaNameSupply *root = cetta_name_supply_current();
    uint64_t before = root->drawn[CETTA_NAME_KIND_SPACE];
    observed_reset(o);
    RhocalcThreadedTestHooks hooks = {
        .draw_each_task = true, .drawn = on_drawn, .live = on_live, .context = o,
    };
    rhocalc_threaded_test_hooks_set(&hooks);
    RhoReductionResult result;
    char *outcome = run(loop, 4u, COMMS, &result) ? outcome_of(o) : NULL;
    rhocalc_threaded_test_hooks_set(NULL);
    size_t count = atomic_load(&o->names_len);
    CHECK(outcome && count >= 3u * COMMS && count <= o->names_cap,
          "every task of the loop draws a name (%zu)", count);
    CHECK(atomic_load(&o->blocked) == 0u && cetta_name_supply_live_blocks() == 0u,
          "every name of 10^6 COMMs is in the root block: no block was made");
    qsort(o->names, count, sizeof(*o->names), compare_names);
    size_t repeats = 0u;
    for (size_t i = 1u; i < count; i++)
        repeats += compare_names(&o->names[i - 1u], &o->names[i]) == 0;
    CHECK(repeats == 0u, "no name of the loop repeats (%zu of %zu)", repeats, count);
    CHECK(root->share == CETTA_NAME_SHARE_WHOLE && root->block == NULL &&
              root->drawn[CETTA_NAME_KIND_SPACE] > before,
          "the supply that ran the loop has its place back, at a later clock");
    CettaGeneratedName after = cetta_name_fresh(CETTA_NAME_KIND_SPACE);
    bool fresh = bsearch(&after, o->names, count, sizeof(*o->names),
                         compare_names) == NULL;
    CHECK(fresh, "and its next name is none of the loop's");
    printf("PASS: names on the duplicator loop: %zu names of 10^6 COMMs on 4 "
           "workers, all in the root block, none twice; the caller's supply "
           "goes on at clock %llu\n",
           count, (unsigned long long)root->drawn[CETTA_NAME_KIND_SPACE]);
    free(outcome);
    free(o->names);
    o->names = NULL;
    o->names_cap = 0u;
}

typedef struct {
    Atom *loop, *funded, *receipt;
} Nested;

static bool nested_reduce(CettaParallelWorker *worker, void *task, void *user) {
    (void)user;
    Nested *input = task;
    Arena *arena = cetta_parallel_worker_arena(worker);
    RhoRuntimeProfile profile = {
        .scheduler_policy = RUN_SCHEDULE_CANONICAL, .reduction_limit = 5,
        .threaded = true, .thread_count = 4};
    RhoReductionResult out;
    if (!rhocalc_reduce_to_quiescence(arena, input->loop,
            RHOCALC_SEMANTIC_PROFILE_STRICT_CORE, &profile, NULL, &out) ||
        out.status != RHOCALC_REDUCTION_LIMIT_EXHAUSTED ||
        out.reductions_taken != 5 || !out.residual)
        return false;
    Atom *receipt = rhocalc_cost_causal_trace_parallel_expr(arena, input->funded, 4);
    return receipt && atom_eq(receipt, input->receipt);
}

/* The looping process stays pending at its bound. The funded process
   has one possible COMM, with the same causal receipt inside a worker. */
static void test_nested(Atom *loop) {
    Atom *funded = parse_as(
        "(rho:cost:par (rho:cost:signed (rho:recv pay $m (rho:cost:signed rho:nil cont)) alice)"
        " (rho:cost:signed (rho:send pay (rho:cost:signed rho:nil payload)) bob)"
        " (rho:cost:purse pay (rho:cost:stack-cons alice rho:cost:stack-empty))"
        " (rho:cost:purse pay (rho:cost:stack-cons bob rho:cost:stack-empty)))",
        RHOCALC_SEMANTIC_PROFILE_COST);
    Atom *receipt = funded ? rhocalc_cost_causal_trace_expr(&g_arena, funded) : NULL;
    Nested input = {loop, funded, receipt};
    CettaParallelExecutor executor;
    CettaParallelExecutorConfig config = {.thread_count = 1, .task_fn = nested_reduce};
    bool ready = receipt && cetta_parallel_executor_init(&executor, &config);
    CHECK(ready && cetta_parallel_executor_push(&executor, &input) &&
          cetta_parallel_executor_run(&executor), "nested reduction or funded receipt failed");
    if (ready) cetta_parallel_executor_free(&executor);
}

/* ── Direct deterministic CettaFairWorkPool & CettaShardedRendezvous tests ─ */

typedef struct {
    int kind;   /* 0 = drain-and-starve, 1 = hold-lease, 2 = spend, 3 = refund */
    int id;
} PoolUnitTask;

typedef struct {
    CettaFairWorkPool *pool;
    pthread_mutex_t sync_mutex;
    pthread_cond_t sync_cond;
    bool w1_leased;
    bool w0_starved;
    PoolUnitTask starved[8];
    uint32_t starved_head;
    uint32_t starved_tail;
    uint32_t revive_calls;
    uint32_t items_revived;
    bool fail_revival;
    bool worker_ok[3];
    bool worker_checks_ok[3];
    uint32_t drained_count;
    _Atomic uint32_t completed_revived;
} PoolRevivalTestCtx;

typedef struct {
    PoolRevivalTestCtx *ctx;
    uint32_t worker_index;
} PoolWorkerArg;

static bool pool_test_revive(CettaFairWorkPool *pool,
                             uint32_t worker_index,
                             uint32_t budget_remaining,
                             bool *out_revived,
                             bool *out_more_remaining,
                             void *user) {
    PoolRevivalTestCtx *ctx = (PoolRevivalTestCtx *)user;
    ctx->revive_calls++;
    if (ctx->fail_revival) {
        *out_revived = false;
        *out_more_remaining = true;
        return false;
    }
    uint32_t revived = 0u;
    while (ctx->starved_head < ctx->starved_tail &&
           revived < budget_remaining) {
        PoolUnitTask *task = &ctx->starved[ctx->starved_head++];
        if (!cetta_fair_work_queue_push(&pool->workers[worker_index].queue,
                                        task)) {
            ctx->starved_head--;
            *out_revived = revived > 0u;
            *out_more_remaining = true;
            return false;
        }
        revived++;
        ctx->items_revived++;
    }
    *out_revived = revived > 0u;
    *out_more_remaining = ctx->starved_head < ctx->starved_tail;
    return true;
}

static void *pool_revival_worker(void *raw) {
    PoolWorkerArg *arg = (PoolWorkerArg *)raw;
    PoolRevivalTestCtx *ctx = arg->ctx;
    uint32_t idx = arg->worker_index;
    bool checks_ok = true;

    if (!cetta_fair_work_pool_worker_enter(ctx->pool)) {
        ctx->worker_ok[idx] = !cetta_fair_work_pool_failed(ctx->pool);
        ctx->worker_checks_ok[idx] = true;
        return NULL;
    }

    for (;;) {
        bool next_ok = true;
        PoolUnitTask *task = (PoolUnitTask *)cetta_fair_work_pool_next_or_wait(
            ctx->pool, idx, pool_test_revive, ctx, &next_ok);
        if (!task) {
            ctx->worker_ok[idx] = next_ok;
            break;
        }
        if (task->kind == 1) {
            /* Lease 4 credits (`15 -> 11`), hold 3 unused credits until peer
               drains global budget to 0 and starves, then return to
               `next_or_wait` so flush refunds the 3 unused credits. */
            if (!cetta_fair_work_pool_try_spend_budget(ctx->pool, idx))
                checks_ok = false;
            pthread_mutex_lock(&ctx->sync_mutex);
            ctx->w1_leased = true;
            pthread_cond_broadcast(&ctx->sync_cond);
            while (!ctx->w0_starved)
                pthread_cond_wait(&ctx->sync_cond, &ctx->sync_mutex);
            pthread_mutex_unlock(&ctx->sync_mutex);
        } else if (task->kind == 0) {
            /* Wait until peer holds its 3-credit lease (`budget == 11`), then
               drain all 11 remaining credits (`budget -> 0`), hit starvation
               (`try_spend_budget == false`), and signal peer. */
            pthread_mutex_lock(&ctx->sync_mutex);
            while (!ctx->w1_leased)
                pthread_cond_wait(&ctx->sync_cond, &ctx->sync_mutex);
            pthread_mutex_unlock(&ctx->sync_mutex);

            uint32_t drained = 0u;
            while (cetta_fair_work_pool_try_spend_budget(ctx->pool, idx))
                drained++;
            if (drained != 11u) checks_ok = false;
            pthread_mutex_lock(&ctx->sync_mutex);
            ctx->drained_count = drained;
            ctx->w0_starved = true;
            pthread_cond_broadcast(&ctx->sync_cond);
            pthread_mutex_unlock(&ctx->sync_mutex);
        } else if (task->kind == 2) {
            if (!cetta_fair_work_pool_try_spend_budget(ctx->pool, idx))
                checks_ok = false;
            atomic_fetch_add_explicit(&ctx->completed_revived, 1u,
                                      memory_order_relaxed);
        } else if (task->kind == 3) {
            /* Simulates a COMM that spends a credit and refunds it (e.g. zero
               continuations), returning credits to global budget on idle
               WITHOUT triggering a new budget==0 failure. */
            if (cetta_fair_work_pool_try_spend_budget(ctx->pool, idx))
                cetta_fair_work_pool_refund_budget(ctx->pool, idx);
            else
                checks_ok = false;
            atomic_fetch_add_explicit(&ctx->completed_revived, 1u,
                                      memory_order_relaxed);
        } else if (task->kind == 4) {
            /* External pool failure trigger. */
            cetta_fair_work_pool_fail(ctx->pool);
        }
    }
    ctx->worker_checks_ok[idx] = checks_ok;
    cetta_fair_work_pool_flush_budget(ctx->pool, idx);
    return NULL;
}

static bool uptr_key_eq(const void *stored_key, const void *lookup_key,
                        void *ctx) {
    (void)ctx;
    return stored_key == lookup_key;
}

/* Deterministic direct unit test for CettaFairWorkPool & CettaShardedRendezvous:
 * 1. Multi-round budget-starvation revival (`*out_more_remaining == true`
 *    keeps `budget_starved` set across rounds when Round 1 revives 3 of 5
 *    starved items and refunds 2 credits without failing `try_spend_budget`,
 *    so Round 2 MUST fire and revive the remaining 2 items).
 * 2. Uniform `*out_ok == false` across all workers on revival OOM (`return
 *    false`) and `cetta_fair_work_pool_fail`.
 * 3. `NULL` task rejection and heap (`calloc`) embeddability of
 *    `CettaFairWorkPool`.
 * 4. `CettaShardedRendezvous`: read-only `lookup_locked`, `copy_fn == NULL`
 *    (no arena init), doubly-linked O(1) `queue_remove` + `count` + `is_empty`,
 *    and bounds-checked `lock_shards` / `unlock_shards`. */
static void test_fair_work_pool_multi_round_revival(void) {
    /* 1. Multi-round revival on a calloc-allocated CettaFairWorkPool.
     *    worker_count = 2, lease_chunk = 4 (reserve = 8), budget = 15:
     *    - Worker 1 leases 4 (`15 -> 11`), holds 3 unused credits.
     *    - Worker 0 leases 4 (`11 -> 7`) + spends 3 local + 7 global -> 0,
     *      fails `try_spend_budget` (`budget_starved = true`).
     *    - 5 starved items sit in bucket: [spend, refund, refund, spend, spend].
     *    - Worker 1 flushes 3 credits -> Round 1 revives 3 items (`more_remaining
     *      = true`). Those 3 run: 1 spends, 2 refund -> `budget == 2`, NO new
     *      starvation failure occurs!
     *    - Because `budget_starved` stayed `true`, Round 2 revives the final
     *      2 items (`more_remaining = false`), draining `budget` to 0 and
     *      reaching total_steps == 15 (1 + 11 + 1 + 2). */
    CettaFairWorkPool *pool = calloc(1u, sizeof(*pool));
    CHECK(pool != NULL, "calloc CettaFairWorkPool succeeds");
    if (!pool) return;
    CHECK(cetta_fair_work_pool_init(pool, 2u, 15u, 4u),
          "fair work pool init succeeds");

    /* NULL task rejection checks. */
    CHECK(!cetta_fair_work_queue_push(&pool->workers[0].queue, NULL),
          "queue_push rejects NULL task");
    CHECK(!cetta_fair_work_pool_seed(pool, NULL),
          "pool_seed rejects NULL task");
    CHECK(!cetta_fair_work_pool_enqueue(pool, 0u, NULL),
          "pool_enqueue rejects NULL task");

    PoolRevivalTestCtx ctx = {
        .pool = pool,
        .starved = {
            {.kind = 2, .id = 0}, /* Round 1: spend  (net -1) */
            {.kind = 3, .id = 1}, /* Round 1: refund (net  0) */
            {.kind = 3, .id = 2}, /* Round 1: refund (net  0) */
            {.kind = 2, .id = 3}, /* Round 2: spend  (net -1) */
            {.kind = 2, .id = 4}, /* Round 2: spend  (net -1) */
        },
        .starved_head = 0u,
        .starved_tail = 5u,
    };
    pthread_mutex_init(&ctx.sync_mutex, NULL);
    pthread_cond_init(&ctx.sync_cond, NULL);

    PoolUnitTask init_w0 = {.kind = 0, .id = 100};
    PoolUnitTask init_w1 = {.kind = 1, .id = 101};
    CHECK(cetta_fair_work_queue_push(&pool->workers[0].queue, &init_w0),
          "push initial drainer task");
    CHECK(cetta_fair_work_queue_push(&pool->workers[1].queue, &init_w1),
          "push initial lease-holder task");

    pthread_t threads[2];
    PoolWorkerArg args[2] = {{&ctx, 0u}, {&ctx, 1u}};
    CHECK(pthread_create(&threads[0], NULL, pool_revival_worker, &args[0]) == 0,
          "spawn worker 0");
    CHECK(pthread_create(&threads[1], NULL, pool_revival_worker, &args[1]) == 0,
          "spawn worker 1");
    pthread_join(threads[0], NULL);
    pthread_join(threads[1], NULL);

    uint32_t total_steps = cetta_fair_work_pool_total_steps(pool);
    CHECK(ctx.worker_checks_ok[0] && ctx.worker_checks_ok[1] &&
              ctx.drained_count == 11u,
          "worker step assertions succeeded (drained=%u)", ctx.drained_count);
    CHECK(ctx.revive_calls == 2u,
          "multi-round revival fired 2 rounds (got %u)", ctx.revive_calls);
    CHECK(ctx.items_revived == 5u && ctx.starved_head == ctx.starved_tail,
          "multi-round revival drained all 5 starved items (got %u)",
          ctx.items_revived);
    CHECK(atomic_load(&ctx.completed_revived) == 5u,
          "all 5 revived tasks executed (got %u)",
          atomic_load(&ctx.completed_revived));
    CHECK(total_steps == 15u,
          "exact step budget conservation across multi-round revival (%u == 15)",
          total_steps);
    CHECK(ctx.worker_ok[0] && ctx.worker_ok[1] &&
              !cetta_fair_work_pool_failed(pool),
          "both workers observe clean quiescence");

    pthread_cond_destroy(&ctx.sync_cond);
    pthread_mutex_destroy(&ctx.sync_mutex);
    cetta_fair_work_pool_free(pool, NULL, NULL);
    free(pool);

    /* 2. Uniform `*out_ok == false` across all workers on revival OOM. */
    CettaFairWorkPool oom_pool;
    CHECK(cetta_fair_work_pool_init(&oom_pool, 3u, 15u, 4u),
          "init OOM revival pool");
    PoolRevivalTestCtx oom_ctx = {
        .pool = &oom_pool,
        .starved = {{.kind = 2, .id = 0}},
        .starved_head = 0u,
        .starved_tail = 1u,
        .fail_revival = true,
        .worker_ok = {true, true, true},
    };
    pthread_mutex_init(&oom_ctx.sync_mutex, NULL);
    pthread_cond_init(&oom_ctx.sync_cond, NULL);

    /* With 3 workers, lease_chunk=4 -> reserve=12, budget=15:
       W1 leases 4 (`15 -> 11 <= 12`, holds 3 unused);
       W0 takes 11 single credits (`11 -> 0`) and starves;
       W2 parks idle in `next_or_wait` waiting on condvar;
       W1 flushes 3 -> `revive_fn` returns `false` -> ALL 3 workers must
       exit with `worker_ok == false`. */
    PoolUnitTask oom_w0 = {.kind = 0, .id = 200};
    PoolUnitTask oom_w1 = {.kind = 1, .id = 201};
    CHECK(cetta_fair_work_queue_push(&oom_pool.workers[0].queue, &oom_w0),
          "push OOM drainer");
    CHECK(cetta_fair_work_queue_push(&oom_pool.workers[1].queue, &oom_w1),
          "push OOM lease holder");

    pthread_t oom_threads[3];
    PoolWorkerArg oom_args[3] = {
        {&oom_ctx, 0u}, {&oom_ctx, 1u}, {&oom_ctx, 2u},
    };
    for (uint32_t i = 0u; i < 3u; i++) {
        CHECK(pthread_create(&oom_threads[i], NULL, pool_revival_worker,
                             &oom_args[i]) == 0,
              "spawn OOM worker %u", i);
    }
    for (uint32_t i = 0u; i < 3u; i++)
        pthread_join(oom_threads[i], NULL);

    CHECK(oom_ctx.worker_checks_ok[0] && oom_ctx.worker_checks_ok[1] &&
              oom_ctx.worker_checks_ok[2] && oom_ctx.drained_count == 11u,
          "OOM test worker step assertions succeeded");
    CHECK(oom_ctx.revive_calls == 1u,
          "OOM revival called once (got %u)", oom_ctx.revive_calls);
    CHECK(!oom_ctx.worker_ok[0] && !oom_ctx.worker_ok[1] &&
              !oom_ctx.worker_ok[2] && cetta_fair_work_pool_failed(&oom_pool),
          "all 3 workers uniformly observe *out_ok == false on revival OOM");
    pthread_cond_destroy(&oom_ctx.sync_cond);
    pthread_mutex_destroy(&oom_ctx.sync_mutex);
    cetta_fair_work_pool_free(&oom_pool, NULL, NULL);

    /* 2b. Uniform `*out_ok == false` across all workers on pool_fail(). */
    CettaFairWorkPool fail_pool;
    CHECK(cetta_fair_work_pool_init(&fail_pool, 2u, 10u, 4u),
          "init external fail pool");
    PoolRevivalTestCtx fail_ctx = {
        .pool = &fail_pool,
        .worker_ok = {true, true, true},
    };
    pthread_mutex_init(&fail_ctx.sync_mutex, NULL);
    pthread_cond_init(&fail_ctx.sync_cond, NULL);
    PoolUnitTask fail_task = {.kind = 4, .id = 300};
    CHECK(cetta_fair_work_pool_seed(&fail_pool, &fail_task),
          "seed external fail task");
    pthread_t fail_threads[2];
    PoolWorkerArg fail_args[2] = {{&fail_ctx, 0u}, {&fail_ctx, 1u}};
    CHECK(pthread_create(&fail_threads[0], NULL, pool_revival_worker,
                         &fail_args[0]) == 0 &&
              pthread_create(&fail_threads[1], NULL, pool_revival_worker,
                             &fail_args[1]) == 0,
          "spawn external fail workers");
    pthread_join(fail_threads[0], NULL);
    pthread_join(fail_threads[1], NULL);
    CHECK(!fail_ctx.worker_ok[0] && !fail_ctx.worker_ok[1] &&
              cetta_fair_work_pool_failed(&fail_pool),
          "both workers uniformly observe *out_ok == false on pool_fail");
    pthread_cond_destroy(&fail_ctx.sync_cond);
    pthread_mutex_destroy(&fail_ctx.sync_mutex);
    cetta_fair_work_pool_free(&fail_pool, NULL, NULL);

    /* 3. CettaShardedRendezvous Client #2 readiness checks. */
    CettaShardedRendezvous table;
    CHECK(cetta_sharded_rendezvous_init(&table, 8u),
          "sharded rendezvous init with 8 shards");

    /* Out-of-bounds lock rejection + canonical deduplicated multi-shard lock. */
    uint32_t bad_shards[2] = {1u, 8u};
    uint32_t locked = 99u;
    CHECK(!cetta_sharded_rendezvous_lock_shards(&table, bad_shards, 2u, &locked) &&
              locked == 0u,
          "lock_shards rejects out-of-bounds shard index without locking");

    uint32_t multi_shards[5] = {5u, 1u, 5u, 3u, 1u};
    CHECK(cetta_sharded_rendezvous_lock_shards(&table, multi_shards, 5u,
                                               &locked) &&
              locked == 3u && multi_shards[0] == 1u &&
              multi_shards[1] == 3u && multi_shards[2] == 5u,
          "lock_shards sorts and deduplicates valid shard indices");

    /* Read-only lookup_locked misses without allocating slots or arena. */
    CettaShardedRendezvousShard *sh = &table.shards[1];
    void *direct_key = (void *)(uintptr_t)0x1234u;
    CHECK(cetta_sharded_rendezvous_lookup_locked(sh, direct_key, 42u,
                                                 uptr_key_eq, NULL) == NULL &&
              sh->cap == 0u && !sh->arena_ready,
          "lookup_locked misses without allocating slots or arena");

    /* copy_fn == NULL inserts bucket without initializing shard->arena. */
    CettaRendezvousBucket *b = cetta_sharded_rendezvous_get_or_create_locked(
        sh, direct_key, 42u, uptr_key_eq, NULL, NULL);
    CHECK(b != NULL && b->key == direct_key && !sh->arena_ready &&
              cetta_sharded_rendezvous_lookup_locked(sh, direct_key, 42u,
                                                     uptr_key_eq, NULL) == b,
          "get_or_create_locked with copy_fn == NULL skips arena init");

    /* Doubly-linked intrusive queue: append, O(1) remove (middle/head/tail/
       unlinked/sole), pop, is_empty, count. */
    CettaRendezvousNode nodes[4] = {{0}, {0}, {0}, {0}};
    for (unsigned i = 0u; i < 4u; i++)
        cetta_rendezvous_queue_append(&b->side_a, &nodes[i]);
    CHECK(!cetta_rendezvous_queue_is_empty(&b->side_a) &&
              cetta_rendezvous_queue_count(&b->side_a) == 4u,
          "queue count is 4 after 4 appends");
    CHECK(cetta_rendezvous_queue_remove(&b->side_a, &nodes[1]) &&
              cetta_rendezvous_queue_count(&b->side_a) == 3u,
          "O(1) remove middle node");
    CHECK(!cetta_rendezvous_queue_remove(&b->side_a, &nodes[1]) &&
              cetta_rendezvous_queue_count(&b->side_a) == 3u,
          "removing already-unlinked node returns false without corruption");
    CHECK(cetta_rendezvous_queue_remove(&b->side_a, &nodes[0]) &&
              b->side_a.head == &nodes[2] &&
              cetta_rendezvous_queue_count(&b->side_a) == 2u,
          "O(1) remove head node");
    CHECK(cetta_rendezvous_queue_remove(&b->side_a, &nodes[3]) &&
              b->side_a.tail == &nodes[2] &&
              cetta_rendezvous_queue_count(&b->side_a) == 1u,
          "O(1) remove tail node");
    CHECK(cetta_rendezvous_queue_pop(&b->side_a) == &nodes[2] &&
              cetta_rendezvous_queue_is_empty(&b->side_a) &&
              cetta_rendezvous_queue_count(&b->side_a) == 0u,
          "pop final remaining node empties queue");
    cetta_rendezvous_queue_append(&b->side_a, &nodes[0]);
    CHECK(cetta_rendezvous_queue_remove(&b->side_a, &nodes[0]) &&
              cetta_rendezvous_queue_is_empty(&b->side_a) &&
              b->side_a.head == NULL && b->side_a.tail == NULL &&
              cetta_rendezvous_queue_count(&b->side_a) == 0u,
          "O(1) remove sole node leaves empty queue");

    cetta_sharded_rendezvous_unlock_shards(&table, multi_shards, locked);
    cetta_sharded_rendezvous_free(&table);

    printf("PASS: fair_work_pool multi-round revival, uniform OOM failure, "
           "NULL rejection, and sharded_rendezvous O(1) remove/lookup/bounds\n");
}

/* Budget-lease starvation revival on finite Rho programs (NO infinite loops):
 *
 * Exact lease arithmetic (`lease_chunk = 64`, `reserve = threads * 64`):
 * - `t = 2` (`reserve = 128`):
 *   - Linear finite workload: 150-step relay on `$r0..$r150` + 35 linear pairs
 *     on `$c` = 185 total COMMs.
 *     At `limit = 193`: W0 leases 64 (`193 -> 129 > 128`), W1 leases 64
 *     (`129 -> 65 <= 128`), then single-credit takes drain `65 -> 0`. Whenever
 *     either worker holds `u >= 9` unused local credits while its peer drains
 *     global `budget` to `0`, enabled pairs on `$c` starve until idle refund
 *     triggers revival.  At `limit = 190`: W0 leases 64 (`190 -> 126 <= 128`),
 *     leaving 126 global credits; if W0 holds `u >= 6` unused credits, global
 *     `budget` reaches `0` before all 185 COMMs finish!
 *     Because there is NO infinite loop, reaching `QUIESCENT` with
 *     `reductions_taken == 185` proves EVERY linear pair was revived and
 *     consumed; running the same program at `limit = 150` verifies exact
 *     `LIMIT_EXHAUSTED` at `150`.
 *   - Persistent-recv finite workload (rhometta): 140-step relay + 1 persistent
 *     recv on `$p` + 30 sends on `$p` = 170 total COMMs.
 *     At `limit = 175` (`> reserve = 128`): W0 leases 64 (`175 -> 111`), so
 *     any worker holding `u >= 6` unused credits drains global `budget` to `0`
 *     before all 170 COMMs complete; reaching `QUIESCENT` with `170` COMMs
 *     proves all 30 persistent-recv sends were revived.
 * - `t = 4` (`reserve = 256`):
 *   - Linear finite workload (230-step relay + 35 linear pairs = 265 COMMs)
 *     at `limit = 270` (`270 -> 206` after 1 lease of 64) and `limit = 385`
 *     (`385 -> 321 -> 257 -> 193` after 3 leases of 64), plus `limit = 200`
 *     (`LIMIT_EXHAUSTED`).
 *   - Persistent-recv finite workload (230-step relay + 1 persistent recv on
 *     `$p` + 30 sends on `$p` = 260 COMMs) at `limit = 265` (`265 -> 201`
 *     after 1 lease of 64) and `limit = 200` (`LIMIT_EXHAUSTED`). */
static Atom *build_finite_linear_starvation_proc(unsigned relay_steps,
                                                 unsigned linear_pairs) {
    size_t cap = (size_t)relay_steps * 96u + (size_t)linear_pairs * 64u + 128u;
    char *text = malloc(cap);
    if (!text) return NULL;
    size_t len = (size_t)snprintf(text, cap, "(rho:par (rho:send $r0 rho:nil)");
    for (unsigned i = 0u; i < relay_steps; i++) {
        len += (size_t)snprintf(
            text + len, cap - len,
            " (rho:recv $r%u $x (rho:send $r%u (rho:drop $x)))", i, i + 1u);
    }
    for (unsigned i = 0u; i < linear_pairs; i++) {
        len += (size_t)snprintf(
            text + len, cap - len,
            " (rho:send $c rho:nil) (rho:recv $c $x rho:nil)");
    }
    snprintf(text + len, cap - len, ")");
    Atom *proc = parse(text);
    free(text);
    return proc;
}

static Atom *build_finite_persistent_starvation_proc(unsigned relay_steps,
                                                     unsigned persistent_sends) {
    size_t cap = (size_t)relay_steps * 96u +
                 (size_t)persistent_sends * 32u + 160u;
    char *text = malloc(cap);
    if (!text) return NULL;
    size_t len = (size_t)snprintf(
        text, cap,
        "(rho:par (rho:send $r0 rho:nil) (rho:recv-persistent $p $x rho:nil)");
    for (unsigned i = 0u; i < relay_steps; i++) {
        len += (size_t)snprintf(
            text + len, cap - len,
            " (rho:recv $r%u $x (rho:send $r%u (rho:drop $x)))", i, i + 1u);
    }
    for (unsigned i = 0u; i < persistent_sends; i++) {
        len += (size_t)snprintf(text + len, cap - len,
                                " (rho:send $p rho:nil)");
    }
    snprintf(text + len, cap - len, ")");
    Atom *proc = parse_as(text, RHOCALC_SEMANTIC_PROFILE_RHOMETTA);
    free(text);
    return proc;
}

static void test_budget_starvation_revival(void) {
    enum { LINEAR_PAIRS = 35u, PERSISTENT_SENDS = 30u, REPEATS = 16u };

    Atom *linear_t2 = build_finite_linear_starvation_proc(150u, LINEAR_PAIRS);
    Atom *linear_t4 = build_finite_linear_starvation_proc(230u, LINEAR_PAIRS);
    Atom *persistent_t2 =
        build_finite_persistent_starvation_proc(140u, PERSISTENT_SENDS);
    Atom *persistent_t4 =
        build_finite_persistent_starvation_proc(230u, PERSISTENT_SENDS);

    RhocalcEvalContext rhometta_ctx = {.persistent_arena = &g_arena};
    bool linear_t2_ok = linear_t2 != NULL;
    bool linear_t4_ok = linear_t4 != NULL;
    bool persistent_t2_ok = persistent_t2 != NULL;
    bool persistent_t4_ok = persistent_t4 != NULL;

    /* t = 2 linear finite (185 COMMs): QUIESCENT at 190 and 193, LIMIT_EXHAUSTED at 150. */
    static const uint32_t t2_linear_quiescent_limits[2] = {190u, 193u};
    for (unsigned li = 0u; li < 2u; li++) {
        for (unsigned r = 0u; linear_t2_ok && r < REPEATS; r++) {
            RhoReductionResult result;
            bool ok = run(linear_t2, 2u, t2_linear_quiescent_limits[li], &result);
            if (!ok || result.reductions_taken != 150u + LINEAR_PAIRS ||
                result.status != RHOCALC_REDUCTION_QUIESCENT) {
                linear_t2_ok = false;
            }
        }
    }
    for (unsigned r = 0u; linear_t2_ok && r < REPEATS; r++) {
        RhoReductionResult result;
        bool ok = run(linear_t2, 2u, 150u, &result);
        if (!ok || result.reductions_taken != 150u ||
            result.status != RHOCALC_REDUCTION_LIMIT_EXHAUSTED) {
            linear_t2_ok = false;
        }
    }

    /* t = 4 linear finite (265 COMMs): QUIESCENT at 270 and 385, LIMIT_EXHAUSTED at 200. */
    static const uint32_t t4_linear_quiescent_limits[2] = {270u, 385u};
    for (unsigned li = 0u; li < 2u; li++) {
        for (unsigned r = 0u; linear_t4_ok && r < REPEATS; r++) {
            RhoReductionResult result;
            bool ok = run(linear_t4, 4u, t4_linear_quiescent_limits[li], &result);
            if (!ok || result.reductions_taken != 230u + LINEAR_PAIRS ||
                result.status != RHOCALC_REDUCTION_QUIESCENT) {
                linear_t4_ok = false;
            }
        }
    }
    for (unsigned r = 0u; linear_t4_ok && r < REPEATS; r++) {
        RhoReductionResult result;
        bool ok = run(linear_t4, 4u, 200u, &result);
        if (!ok || result.reductions_taken != 200u ||
            result.status != RHOCALC_REDUCTION_LIMIT_EXHAUSTED) {
            linear_t4_ok = false;
        }
    }

    /* t = 2 persistent finite (170 COMMs): QUIESCENT at 175, LIMIT_EXHAUSTED at 150. */
    for (unsigned r = 0u; persistent_t2_ok && r < REPEATS; r++) {
        RhoReductionResult result;
        bool ok = run_profile(persistent_t2, RHOCALC_SEMANTIC_PROFILE_RHOMETTA,
                              &rhometta_ctx, 2u, 175u, &result);
        if (!ok || result.reductions_taken != 140u + PERSISTENT_SENDS ||
            result.status != RHOCALC_REDUCTION_QUIESCENT) {
            persistent_t2_ok = false;
        }
    }
    for (unsigned r = 0u; persistent_t2_ok && r < REPEATS; r++) {
        RhoReductionResult result;
        bool ok = run_profile(persistent_t2, RHOCALC_SEMANTIC_PROFILE_RHOMETTA,
                              &rhometta_ctx, 2u, 150u, &result);
        if (!ok || result.reductions_taken != 150u ||
            result.status != RHOCALC_REDUCTION_LIMIT_EXHAUSTED) {
            persistent_t2_ok = false;
        }
    }

    /* t = 4 persistent finite (260 COMMs): QUIESCENT at 265, LIMIT_EXHAUSTED at 200. */
    for (unsigned r = 0u; persistent_t4_ok && r < REPEATS; r++) {
        RhoReductionResult result;
        bool ok = run_profile(persistent_t4, RHOCALC_SEMANTIC_PROFILE_RHOMETTA,
                              &rhometta_ctx, 4u, 265u, &result);
        if (!ok || result.reductions_taken != 230u + PERSISTENT_SENDS ||
            result.status != RHOCALC_REDUCTION_QUIESCENT) {
            persistent_t4_ok = false;
        }
    }
    for (unsigned r = 0u; persistent_t4_ok && r < REPEATS; r++) {
        RhoReductionResult result;
        bool ok = run_profile(persistent_t4, RHOCALC_SEMANTIC_PROFILE_RHOMETTA,
                              &rhometta_ctx, 4u, 200u, &result);
        if (!ok || result.reductions_taken != 200u ||
            result.status != RHOCALC_REDUCTION_LIMIT_EXHAUSTED) {
            persistent_t4_ok = false;
        }
    }

    CHECK(linear_t2_ok,
          "finite linear starvation revival reaches exact 185-COMM quiescence "
          "(and 150-COMM bound) on 2 workers");
    CHECK(linear_t4_ok,
          "finite linear starvation revival reaches exact 265-COMM quiescence "
          "(and 200-COMM bound) on 4 workers");
    CHECK(persistent_t2_ok,
          "finite persistent-recv starvation revival reaches exact 170-COMM "
          "quiescence (and 150-COMM bound) on 2 workers");
    CHECK(persistent_t4_ok,
          "finite persistent-recv starvation revival reaches exact 260-COMM "
          "quiescence (and 200-COMM bound) on 4 workers");
    printf("PASS: finite budget starvation revival reaches exact quiescence "
           "and exact step bounds across linear pairs and persistent receives "
           "on 2 and 4 workers\n");
}

int main(void) {
    SymbolTable symbols;
    VarInternTable vars;
    HashConsTable hashcons;
    char error[200];
    if (!cetta_name_supply_configure(NULL, NULL, error, sizeof(error))) {
        fprintf(stderr, "FAIL: the environment's name mode reads: %s\n", error);
        return 1;
    }
    arena_init(&g_arena);
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    var_intern_init(&vars);
    hashcons_init(&hashcons);
    g_symbols = &symbols;
    g_var_intern = &vars;
    g_hashcons = &hashcons;
    arena_set_hashcons(&g_arena, &hashcons);

    Observed observed = {0};
    pthread_mutex_init(&observed.mutex, NULL);
    char *loop_text = loop_on("(rho:quote rho:nil)");
    Atom *loop = parse(loop_text);
    if (loop) {
        test_nested(loop);
        test_fair_work_pool_multi_round_revival();
        test_budget_starvation_revival();
        test_memory(loop);
        test_memory_peak_falls();
        test_placement(&observed);
        test_names(loop, &observed);
    }
    free(loop_text);
    free(observed.items);
    pthread_mutex_destroy(&observed.mutex);
    if (g_failures) {
        fprintf(stderr, "FAIL: %d threaded rho checks\n", g_failures);
        return 1;
    }
    printf("PASS: threaded rho runs hold what their live tasks need, place "
           "tasks by their parties, and draw exact names\n");
    return 0;
}
