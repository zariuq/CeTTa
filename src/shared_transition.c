#define _GNU_SOURCE
#include "shared_transition.h"

#include <errno.h>
#include <limits.h>
#include <poll.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if defined(__linux__)
#include <linux/futex.h>
#include <sys/syscall.h>
#include <unistd.h>
#else
#include <sched.h>
#endif

/* Checked builds stop at the first acquisition outside the lock order, even
 * one that would not have waited. */
#ifdef CETTA_GUARD_CHECKS
#include <execinfo.h>
#endif
#if !defined(NDEBUG)
#define CETTA_GUARD_CHECKED 1
#else
#define CETTA_GUARD_CHECKED 0
#endif

/* Guard word: a writer holds it, a writer waits (new readers stand back so
 * writers are not starved), some thread sleeps on the word, and the count
 * of readers holding it. */
#define GUARD_WRITER 0x80000000u
#define GUARD_PENDING 0x40000000u
#define GUARD_SLEEPERS 0x20000000u
#define GUARD_READERS 0x1fffffffu

/* Leaf word: free, held, held with sleepers. */

_Thread_local unsigned cetta_shared_transition_scope_depth;
/* Key 1 is the world channel's; spaces and other channels follow it. */
CettaGuard cetta_world_guard = {.word = 0u, .key = 1u};
static _Atomic uint64_t g_guard_next_key = 2u;
static _Atomic unsigned g_scope_threads;

typedef struct {
    CettaGuard *guard;
    uint64_t key;
    CettaGuardMode mode;
} HeldGuard;

/* What the thread's step has changed so far (cetta_step_note_change). */
typedef struct {
    void *subject;
    uint32_t held;      /* the place of its guard among those held, which
                         * lasts as long as the change waits */
} StepChange;

enum { HELD_BY_NONE = UINT32_MAX };

static _Thread_local StepChange *g_changes;
static _Thread_local size_t g_changes_len, g_changes_cap;
static _Thread_local uint32_t g_changes_inner; /* the greatest of their places */
static _Thread_local CettaStepSettle g_changes_settle;

/* Ordinary guard sets fit in the worker itself. Spill storage belongs to
 * the outermost episode and cannot follow a pooled thread into another. */
enum { INLINE_GUARDS = 16 };
static _Thread_local HeldGuard g_inline_guards[INLINE_GUARDS];
static _Thread_local HeldGuard *g_held;
static _Thread_local uint32_t g_held_len, g_held_cap;
static _Thread_local unsigned g_leaf_ranks;
static _Thread_local CettaGuardStats g_stats;
/* How often the calling thread has entered the world channel. */
static _Thread_local uint32_t g_world_depth;

static void guard_fatal(const char *what, uint64_t key, uint64_t held_key) {
    fprintf(stderr,
            "fatal: CeTTa guard order violated: %s (key %llu, held %llu)\n",
            what, (unsigned long long)key, (unsigned long long)held_key);
    abort();
}

#ifdef CETTA_GUARD_CHECKS
static uint64_t held_max_key(uint32_t from, uint32_t to);

/* A place is named once, by the calls that led to it, as addresses in the
 * program (addr2line -fie). */
static void guard_report(const char *what, uint64_t key, uint64_t held_key) {
    extern const char __executable_start[];
    static _Atomic uint64_t seen[1024];
    void *frames[24];
    int count = backtrace(frames, 24);
    uint64_t hash = UINT64_C(1469598103934665603);
    for (int i = 1; i < count && i < 9; i++)
        hash = (hash ^ (uint64_t)(uintptr_t)frames[i]) * UINT64_C(1099511628211);
    hash |= 1u;
    for (size_t i = 0u; i < 1024u; i++) {
        uint64_t was = 0u;
        _Atomic uint64_t *slot = &seen[(hash + i) % 1024u];
        if (atomic_compare_exchange_strong(slot, &was, hash)) break;
        if (was == hash) return;
        if (i == 1023u) return;
    }
    char line[1024];
    int length = snprintf(line, sizeof(line), "guard-check %s key=%llu held=%llu",
                          what, (unsigned long long)key,
                          (unsigned long long)held_key);
    for (int i = 1; i < count && length < (int)sizeof(line) - 24; i++)
        length += snprintf(line + length, sizeof(line) - (size_t)length, " 0x%llx",
                           (unsigned long long)((const char *)frames[i] -
                                                __executable_start));
    line[length++] = '\n';
    (void)!write(STDERR_FILENO, line, (size_t)length);
}

enum { GUARD_USED_BY_SEVERAL = 1u, GUARD_CHANGED = 2u };

void cetta_guard_expect(const CettaGuard *guard, CettaGuardMode mode) {
    if (!CETTA_COORDINATION_ACTIVE()) return;
    CettaGuard *g = (CettaGuard *)guard;
    const void *me = &g_held_len, *user = NULL;
    uint32_t used = mode == CETTA_GUARD_WRITE ? GUARD_CHANGED : 0u;
    if (!atomic_compare_exchange_strong(&g->user, &user, me) && user != me)
        used |= GUARD_USED_BY_SEVERAL;
    used |= atomic_fetch_or(&g->used, used);
    if (!(used & GUARD_USED_BY_SEVERAL) || cetta_guard_held(guard, mode)) return;
    guard_report(mode == CETTA_GUARD_WRITE ? "unguarded-change"
                 : used & GUARD_CHANGED ? "unguarded-read-of-changing"
                                        : "unguarded-read",
                 cetta_guard_key(g), held_max_key(0u, g_held_len));
}

void cetta_guard_note(const char *what) {
    static _Atomic int noted = -1;
    int on = atomic_load_explicit(&noted, memory_order_relaxed);
    if (on < 0) {
        on = getenv("CETTA_GUARD_NOTES") != NULL;
        atomic_store_explicit(&noted, on, memory_order_relaxed);
    }
    if (on)
        guard_report(what, 0u, held_max_key(0u, g_held_len));
}

void cetta_guard_stretch(void) {
    static _Atomic long stretch = -1;
    long us = atomic_load_explicit(&stretch, memory_order_relaxed);
    if (us < 0) {
        const char *named = getenv("CETTA_GUARD_STRETCH");
        us = named ? strtol(named, NULL, 10) : 0;
        us = us < 0 ? 0 : us > 999999 ? 999999 : us;
        atomic_store_explicit(&stretch, us, memory_order_relaxed);
    }
    if (us > 0 && CETTA_COORDINATION_ACTIVE())
        nanosleep(&(struct timespec){.tv_nsec = us * 1000L}, NULL);
}
#endif

static uint64_t guard_now_ns(void) {
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    return (uint64_t)now.tv_sec * UINT64_C(1000000000) + (uint64_t)now.tv_nsec;
}

static void word_wait(_Atomic uint32_t *word, uint32_t expected) {
#if defined(__linux__)
    (void)syscall(SYS_futex, (uint32_t *)word, FUTEX_WAIT_PRIVATE, expected,
                  NULL, NULL, 0);
#else
    (void)word;
    (void)expected;
    sched_yield();
#endif
}

/* The same, for TIMEOUT milliseconds at most when it is not negative. */
static void word_wait_for(_Atomic uint32_t *word, uint32_t expected,
                          int timeout) {
    struct timespec span = {timeout / 1000, (long)(timeout % 1000) * 1000000L};
#if defined(__linux__)
    (void)syscall(SYS_futex, (uint32_t *)word, FUTEX_WAIT_PRIVATE, expected,
                  timeout < 0 ? NULL : &span, NULL, 0);
#else
    const struct timespec nap = {0, 1000000L};
    if (atomic_load_explicit(word, memory_order_acquire) == expected)
        nanosleep(timeout < 0 || timeout > 1 ? &nap : &span, NULL);
#endif
}

static void word_wake_all(_Atomic uint32_t *word) {
#if defined(__linux__)
    (void)syscall(SYS_futex, (uint32_t *)word, FUTEX_WAKE_PRIVATE, INT_MAX,
                  NULL, NULL, 0);
#else
    (void)word;
#endif
}

static void word_wake_one(_Atomic uint32_t *word) {
#if defined(__linux__)
    (void)syscall(SYS_futex, (uint32_t *)word, FUTEX_WAKE_PRIVATE, 1,
                  NULL, NULL, 0);
#else
    (void)word;
#endif
}

/* ── Scopes ─────────────────────────────────────────────────────────────── */

static pthread_once_t g_stats_report_once = PTHREAD_ONCE_INIT;
static bool g_stats_report;

static void stats_report_read(void) {
    const char *value = getenv("CETTA_GUARD_STATS");
    g_stats_report = value && *value && strcmp(value, "0") != 0;
}

void cetta_shared_transition_scope_enter(void) {
    if (cetta_shared_transition_scope_depth == (unsigned)-1)
        abort();
    if (cetta_shared_transition_scope_depth++ == 0u) {
        g_held = g_inline_guards;
        g_held_cap = INLINE_GUARDS;
        memset(&g_stats, 0, sizeof(g_stats));
        atomic_fetch_add_explicit(&g_scope_threads, 1u, memory_order_acq_rel);
    }
}

void cetta_shared_transition_scope_leave(void) {
    if (cetta_shared_transition_scope_depth == 0u || g_held_len != 0u ||
        g_leaf_ranks != 0u || g_world_depth != 0u) {
        abort();
    }
    if (--cetta_shared_transition_scope_depth != 0u)
        return;
    atomic_fetch_sub_explicit(&g_scope_threads, 1u, memory_order_acq_rel);
    pthread_once(&g_stats_report_once, stats_report_read);
    if (g_held != g_inline_guards) free(g_held);
    g_held = NULL;
    g_held_cap = 0u;
    free(g_changes);
    g_changes = NULL;
    g_changes_len = g_changes_cap = 0u;
}

static _Thread_local CettaGuardStats g_stats_suspended;

unsigned cetta_shared_transition_scope_suspend(void) {
    unsigned depth = cetta_shared_transition_scope_depth;
    if (depth != 0u) {
        g_stats_suspended = g_stats;
        cetta_shared_transition_scope_depth = 1u;
        cetta_shared_transition_scope_leave();
    }
    return depth;
}

void cetta_shared_transition_scope_resume(unsigned depth) {
    if (depth != 0u) {
        cetta_shared_transition_scope_enter();
        cetta_shared_transition_scope_depth = depth;
        g_stats = g_stats_suspended;
    }
}

bool cetta_shared_transition_scope_active(void) {
    return cetta_shared_transition_scope_depth != 0u;
}

bool cetta_shared_transition_any_scope_active(void) {
    return atomic_load_explicit(&g_scope_threads, memory_order_acquire) != 0u;
}

CettaGuardStats cetta_guard_stats_current_thread(void) {
    return g_stats;
}

void cetta_guard_stats_report(const CettaGuardStats *before) {
    pthread_once(&g_stats_report_once, stats_report_read);
    if (!g_stats_report || !before)
        return;
    fprintf(stderr,
            "guard-stats reads=%llu writes=%llu contended=%llu wait_ns=%llu "
            "reacquired=%llu leaf=%llu leaf_contended=%llu leaf_wait_ns=%llu "
            "world=%llu world_contended=%llu world_wait_ns=%llu\n",
            (unsigned long long)(g_stats.read_acquisitions - before->read_acquisitions),
            (unsigned long long)(g_stats.write_acquisitions - before->write_acquisitions),
            (unsigned long long)(g_stats.contended - before->contended),
            (unsigned long long)(g_stats.wait_ns - before->wait_ns),
            (unsigned long long)(g_stats.reacquired - before->reacquired),
            (unsigned long long)(g_stats.leaf_acquisitions - before->leaf_acquisitions),
            (unsigned long long)(g_stats.leaf_contended - before->leaf_contended),
            (unsigned long long)(g_stats.leaf_wait_ns - before->leaf_wait_ns),
            (unsigned long long)(g_stats.world_acquisitions - before->world_acquisitions),
            (unsigned long long)(g_stats.world_contended - before->world_contended),
            (unsigned long long)(g_stats.world_wait_ns - before->world_wait_ns));
}

/* ── Guard words ────────────────────────────────────────────────────────── */

void cetta_guard_init(CettaGuard *guard) {
    atomic_store_explicit(&guard->word, 0u, memory_order_relaxed);
    atomic_store_explicit(
        &guard->key,
        atomic_fetch_add_explicit(&g_guard_next_key, 1u, memory_order_relaxed),
        memory_order_relaxed);
#ifdef CETTA_GUARD_CHECKS
    /* What is there before the branches start may be used by all. */
    atomic_init(&guard->user, NULL);
    atomic_init(&guard->used,
                CETTA_COORDINATION_ACTIVE() ? 0u : (uint32_t)GUARD_USED_BY_SEVERAL);
#endif
}

uint64_t cetta_guard_key(CettaGuard *guard) {
    uint64_t key = atomic_load_explicit(&guard->key, memory_order_relaxed);
    if (key != 0u)
        return key;
    uint64_t fresh =
        atomic_fetch_add_explicit(&g_guard_next_key, 1u, memory_order_relaxed);
    if (atomic_compare_exchange_strong_explicit(
            &guard->key, &key, fresh, memory_order_relaxed,
            memory_order_relaxed))
        return fresh;
    return key;
}

static bool word_try_read(_Atomic uint32_t *lock) {
    uint32_t word = atomic_load_explicit(lock, memory_order_relaxed);
    while (!(word & (GUARD_WRITER | GUARD_PENDING))) {
        if ((word & GUARD_READERS) == GUARD_READERS)
            abort();
        if (atomic_compare_exchange_weak_explicit(
                lock, &word, word + 1u, memory_order_acquire,
                memory_order_relaxed))
            return true;
    }
    return false;
}

static bool word_try_write(_Atomic uint32_t *lock) {
    uint32_t word = atomic_load_explicit(lock, memory_order_relaxed);
    while (!(word & (GUARD_WRITER | GUARD_READERS))) {
        if (atomic_compare_exchange_weak_explicit(
                lock, &word, GUARD_WRITER | (word & GUARD_SLEEPERS),
                memory_order_acquire, memory_order_relaxed))
            return true;
    }
    return false;
}

/* What a word keeps is mostly short, and a thread that sleeps is woken late: whoever
 * finds one held looks a while whether it is free again, unless others sleep already. */
static inline bool word_look_again(uint32_t word, unsigned *looks) {
    if ((word & GUARD_SLEEPERS) || ++*looks > 100u)
        return false;
#if defined(__x86_64__) || defined(__i386__)
    __builtin_ia32_pause();
#elif defined(__aarch64__)
    __asm__ volatile("isb");
#endif
    return true;
}

static void word_lock_read_slow(_Atomic uint32_t *lock, uint64_t *contended,
                                uint64_t *wait_ns) {
    uint64_t start = guard_now_ns();
    unsigned looks = 0u;
    for (;;) {
        uint32_t word = atomic_load_explicit(lock, memory_order_relaxed);
        if (!(word & (GUARD_WRITER | GUARD_PENDING))) {
            if (atomic_compare_exchange_weak_explicit(
                    lock, &word, word + 1u, memory_order_acquire,
                    memory_order_relaxed))
                break;
            continue;
        }
        if (word_look_again(word, &looks))
            continue;
        if (!(word & GUARD_SLEEPERS) &&
            !atomic_compare_exchange_weak_explicit(
                lock, &word, word | GUARD_SLEEPERS,
                memory_order_relaxed, memory_order_relaxed))
            continue;
        word_wait(lock, word | GUARD_SLEEPERS);
    }
    (*contended)++;
    *wait_ns += guard_now_ns() - start;
}

static void word_lock_write_slow(_Atomic uint32_t *lock, uint64_t *contended,
                                 uint64_t *wait_ns) {
    uint64_t start = guard_now_ns();
    unsigned looks = 0u;
    for (;;) {
        uint32_t word = atomic_load_explicit(lock, memory_order_relaxed);
        if (!(word & (GUARD_WRITER | GUARD_READERS))) {
            if (atomic_compare_exchange_weak_explicit(
                    lock, &word, GUARD_WRITER | (word & GUARD_SLEEPERS),
                    memory_order_acquire, memory_order_relaxed))
                break;
            continue;
        }
        if (word_look_again(word, &looks))
            continue;
        uint32_t marked = word | GUARD_PENDING | GUARD_SLEEPERS;
        if (marked != word &&
            !atomic_compare_exchange_weak_explicit(
                lock, &word, marked, memory_order_relaxed,
                memory_order_relaxed))
            continue;
        word_wait(lock, marked);
    }
    (*contended)++;
    *wait_ns += guard_now_ns() - start;
}

static void word_unlock(_Atomic uint32_t *lock, CettaGuardMode mode) {
    if (mode == CETTA_GUARD_WRITE) {
        uint32_t word = atomic_exchange_explicit(lock, 0u,
                                                 memory_order_release);
        if (!(word & GUARD_WRITER))
            abort();
        if (word & GUARD_SLEEPERS)
            word_wake_all(lock);
        return;
    }
    uint32_t word = atomic_fetch_sub_explicit(lock, 1u, memory_order_release);
    if ((word & GUARD_READERS) == 0u)
        abort();
    if ((word & GUARD_READERS) == 1u && (word & GUARD_SLEEPERS)) {
        uint32_t cleared = atomic_fetch_and_explicit(
            lock, ~GUARD_SLEEPERS, memory_order_relaxed);
        if (cleared & GUARD_SLEEPERS)
            word_wake_all(lock);
    }
}

/* A word only ever held exclusively: a leaf lock's, and the world's.  Its
 * release wakes one waiter, who takes it; the others sleep on. */
enum { MUTEX_FREE = 0u, MUTEX_HELD = 1u, MUTEX_CONTENDED = 2u };

static bool mutex_try_lock(_Atomic uint32_t *lock) {
    uint32_t word = MUTEX_FREE;
    return atomic_compare_exchange_strong_explicit(
        lock, &word, MUTEX_HELD, memory_order_acquire, memory_order_relaxed);
}

static void mutex_lock(_Atomic uint32_t *lock, uint64_t *contended,
                       uint64_t *wait_ns) {
    if (mutex_try_lock(lock))
        return;
    uint64_t start = guard_now_ns();
    while (atomic_exchange_explicit(lock, MUTEX_CONTENDED,
                                    memory_order_acquire) != MUTEX_FREE)
        word_wait(lock, MUTEX_CONTENDED);
    (*contended)++;
    *wait_ns += guard_now_ns() - start;
}

static void mutex_unlock(_Atomic uint32_t *lock) {
    uint32_t word = atomic_exchange_explicit(lock, MUTEX_FREE,
                                             memory_order_release);
    if (word == MUTEX_FREE)
        abort();
    if (word == MUTEX_CONTENDED)
        word_wake_one(lock);
}

static void guard_lock(CettaGuard *guard, CettaGuardMode mode) {
    if (guard == &cetta_world_guard) {
        g_stats.world_acquisitions++;
        mutex_lock(&guard->word, &g_stats.world_contended,
                   &g_stats.world_wait_ns);
        return;
    }
    if (mode == CETTA_GUARD_WRITE) {
        g_stats.write_acquisitions++;
        if (!word_try_write(&guard->word))
            word_lock_write_slow(&guard->word, &g_stats.contended,
                                 &g_stats.wait_ns);
    } else {
        g_stats.read_acquisitions++;
        if (!word_try_read(&guard->word))
            word_lock_read_slow(&guard->word, &g_stats.contended,
                                &g_stats.wait_ns);
    }
}

static bool guard_try_lock(CettaGuard *guard, CettaGuardMode mode) {
    if (guard == &cetta_world_guard) {
        bool entered = mutex_try_lock(&guard->word);
        g_stats.world_acquisitions += entered;
        return entered;
    }
    bool taken = mode == CETTA_GUARD_WRITE ? word_try_write(&guard->word)
                                           : word_try_read(&guard->word);
    if (taken) {
        if (mode == CETTA_GUARD_WRITE)
            g_stats.write_acquisitions++;
        else
            g_stats.read_acquisitions++;
    }
    return taken;
}

static void guard_unlock(CettaGuard *guard, CettaGuardMode mode) {
    if (guard == &cetta_world_guard)
        mutex_unlock(&guard->word);
    else
        word_unlock(&guard->word, mode);
}

/* ── The held stack ─────────────────────────────────────────────────────── */

/* Reserve the entire increment before locking or releasing any member.
 * Pushing a held guard must not itself allocate. */
static void held_reserve(size_t additional) {
    if (additional <= g_held_cap - g_held_len) return;
    if (additional > UINT32_MAX - g_held_len)
        guard_fatal("too many held guards", additional, g_held_len);
    uint32_t required = g_held_len + (uint32_t)additional;
    uint32_t cap = g_held_cap <= UINT32_MAX / 2u ? 2u * g_held_cap : required;
    if (cap < required) cap = required;
    size_t bytes;
    if (__builtin_mul_overflow(sizeof(*g_held), cap, &bytes))
        guard_fatal("guard storage overflow", cap, g_held_len);
    bool local = g_held == g_inline_guards;
    HeldGuard *grown = realloc(local ? NULL : g_held, bytes);
    if (!grown) {
        fputs("fatal: CeTTa guard stack exhausted\n", stderr);
        abort();
    }
    if (local) memcpy(grown, g_inline_guards, g_held_len * sizeof(*grown));
    g_held = grown;
    g_held_cap = cap;
}

static void held_push(CettaGuard *guard, uint64_t key, CettaGuardMode mode) {
    g_held[g_held_len++] = (HeldGuard){.guard = guard, .key = key, .mode = mode};
}

static const HeldGuard *held_find(const CettaGuard *guard) {
    for (uint32_t i = 0u; i < g_held_len; i++)
        if (g_held[i].guard == guard)
            return &g_held[i];
    return NULL;
}

static uint64_t held_max_key(uint32_t from, uint32_t to) {
    uint64_t max = 0u;
    for (uint32_t i = from; i < to; i++)
        if (g_held[i].key > max)
            max = g_held[i].key;
    return max;
}

bool cetta_guard_held(const CettaGuard *guard, CettaGuardMode mode) {
    if (cetta_guard_alone(guard))
        return true;
    const HeldGuard *held = held_find(guard);
    return held && held->mode >= mode;
}

bool cetta_guard_resource_held(void) {
    return g_held_len != 0u || g_leaf_ranks != 0u;
}

bool cetta_guard_admits(const CettaGuard *guard, CettaGuardMode mode) {
    if (cetta_guard_alone(guard))
        return true;
    const HeldGuard *held = held_find(guard);
    return held ? held->mode >= mode
                : cetta_guard_key((CettaGuard *)guard) >
                  held_max_key(0u, g_held_len);
}

bool cetta_guard_held_around(const CettaGuardSection *section,
                             const CettaGuard *guard) {
    if (cetta_guard_alone(guard))
        return true;
    const HeldGuard *held = held_find(guard);
    return held && (uint32_t)(held - g_held) < section->base;
}

bool cetta_world_held(void) {
    return g_world_depth != 0u;
}

bool cetta_guard_written_elsewhere(const CettaGuard *guard) {
    return (atomic_load_explicit(&guard->word, memory_order_acquire) &
            GUARD_WRITER) && !held_find(guard);
}

bool cetta_guard_any_space_held(void) {
    return g_held_len != 0u;
}

bool cetta_guard_any_held(void) {
    return g_held_len != 0u || g_leaf_ranks != 0u || g_world_depth != 0u;
}

bool cetta_guard_section_alone(const CettaGuardSection *section) {
    return (g_held_len == 0u || (section->spaces && section->base == 0u)) &&
        g_leaf_ranks == 0u && g_world_depth == (section->world ? 1u : 0u);
}

/* ── The end of a step ──────────────────────────────────────────────────── */

/* Settle what changed under the guards taken at BASE or later, and under
 * none; a change under an earlier guard belongs to an enclosing step. */
static void step_settle(uint32_t base) {
    void *local[8];
    void **ending = g_changes_len <= 8u
        ? local : malloc(g_changes_len * sizeof(*ending));
    if (!ending) {
        fputs("fatal: CeTTa step exhausted memory\n", stderr);
        abort();
    }
    size_t count = 0u, kept = 0u;
    uint32_t inner = 0u;
    for (size_t i = 0u; i < g_changes_len; i++) {
        if (g_changes[i].held >= base) {
            ending[count++] = g_changes[i].subject;
            continue;
        }
        if (g_changes[i].held > inner)
            inner = g_changes[i].held;
        g_changes[kept++] = g_changes[i];
    }
    g_changes_len = kept;
    g_changes_inner = inner;
    if (count)
        g_changes_settle(ending, count);
    if (ending != local)
        free(ending);
}

void cetta_step_note_change(const CettaGuard *guard, void *subject,
                            CettaStepSettle settle) {
    for (size_t i = 0u; i < g_changes_len; i++)
        if (g_changes[i].subject == subject)
            return;
    if (g_changes_len == g_changes_cap) {
        size_t cap = g_changes_cap ? g_changes_cap * 2u : 8u;
        StepChange *grown = realloc(g_changes, cap * sizeof(*grown));
        if (!grown) {
            fputs("fatal: CeTTa step exhausted memory\n", stderr);
            abort();
        }
        g_changes = grown;
        g_changes_cap = cap;
    }
    const HeldGuard *held = cetta_guard_alone(guard) ? NULL : held_find(guard);
    uint32_t place = held ? (uint32_t)(held - g_held) : HELD_BY_NONE;
    if (!g_changes_len || place > g_changes_inner)
        g_changes_inner = place;
    g_changes[g_changes_len++] = (StepChange){.subject = subject, .held = place};
    g_changes_settle = settle;
    if (!g_held_len && !g_world_depth)
        step_settle(0u);
}

void cetta_step_forget_change(const void *subject) {
    size_t kept = 0u;
    for (size_t i = 0u; i < g_changes_len; i++)
        if (g_changes[i].subject != subject)
            g_changes[kept++] = g_changes[i];
    g_changes_len = kept;
}

void cetta_guard_section_begin(CettaGuardSection *section) {
    section->base = g_held_len;
    section->world = false;
    section->spaces = false;
    section->held = true;
}

void cetta_guard_section_end(CettaGuardSection *section) {
    if (!section->held)
        return;
    if (__builtin_expect(g_changes_len != 0u, 0) && g_changes_inner >= section->base)
        step_settle(section->base);
    section->held = false;
    if (section->world) {
        section->world = false;
        if (g_world_depth == 0u)
            guard_fatal("world channel released more often than taken", 1u, 0u);
        if (--g_world_depth == 0u)
            guard_unlock(&cetta_world_guard, CETTA_GUARD_WRITE);
    }
    if (!section->spaces)
        return;
    section->spaces = false;
    if (g_held_len < section->base)
        guard_fatal("sections released out of nesting order", 0u, 0u);
    while (g_held_len > section->base) {
        HeldGuard top = g_held[--g_held_len];
        guard_unlock(top.guard, top.mode);
    }
}

typedef struct {
    CettaGuard *guard;
    uint64_t key;
    CettaGuardMode mode;
} PendingGuard;

static int pending_compare(const void *left, const void *right) {
    const PendingGuard *a = left, *b = right;
    return a->key < b->key ? -1 : a->key > b->key ? 1 : 0;
}

/* Sort by key and merge repeated guards into their strongest mode. */
static size_t pending_normalize(PendingGuard *items, size_t count) {
    qsort(items, count, sizeof(*items), pending_compare);
    size_t out = 0u;
    for (size_t i = 0u; i < count; i++) {
        if (out && items[out - 1u].guard == items[i].guard) {
            if (items[i].mode > items[out - 1u].mode)
                items[out - 1u].mode = items[i].mode;
            continue;
        }
        items[out++] = items[i];
    }
    return out;
}

CettaGuardAcquire cetta_guard_section_acquire(
    CettaGuardSection *section, const CettaGuardRequest *requests,
    size_t count) {
    if (!section->held)
        cetta_guard_section_begin(section);
    PendingGuard local[INLINE_GUARDS];
    PendingGuard *needed = count <= INLINE_GUARDS ? local : malloc(count * sizeof(*needed));
    if (!needed) {
        fputs("fatal: CeTTa guard request exhausted memory\n", stderr);
        abort();
    }
    size_t need = 0u;
    bool own_upgrade = false;
    for (size_t i = 0u; i < count; i++) {
        CettaGuard *guard = requests[i].guard;
        if (!guard || cetta_guard_alone(guard))
            continue;
        const HeldGuard *held = held_find(guard);
        if (held && held->mode >= requests[i].mode)
            continue;
        if (held) {
            /* A read already held is strengthened only by the section that
             * took it, by taking its set again. */
            if ((uint32_t)(held - g_held) < section->base)
                guard_fatal("write requested under an enclosing read",
                            held->key, held->key);
            own_upgrade = true;
        }
        needed[need++] = (PendingGuard){
            .guard = guard, .key = cetta_guard_key(guard),
            .mode = requests[i].mode};
    }
    if (need == 0u) {
        if (needed != local)
            free(needed);
        return CETTA_GUARD_ACQUIRED;
    }
    /* A guard already held may be re-entered under a leaf lock; a new one
     * may not be taken there. */
    if (g_leaf_ranks != 0u)
        guard_fatal("space guard taken under a leaf lock", needed[0].key,
                    (uint64_t)g_leaf_ranks);
    need = pending_normalize(needed, need);
    held_reserve(need);
    uint64_t outer_max = held_max_key(0u, section->base);
    uint64_t own_max = held_max_key(section->base, g_held_len);
    uint64_t least = needed[0].key;
    CettaGuardAcquire result = CETTA_GUARD_ACQUIRED;

    if (least <= outer_max) {
        /* Below a guard an enclosing section holds: never wait for it. */
#if CETTA_GUARD_CHECKED
        guard_fatal("nested acquisition below an enclosing section's guard",
                    least, outer_max);
#else
#ifdef CETTA_GUARD_CHECKS
        guard_report("nested-below-held", least, outer_max);
#endif
        for (size_t i = 0u; i < need; i++) {
            if (!guard_try_lock(needed[i].guard, needed[i].mode))
                guard_fatal("nested acquisition below an enclosing section's "
                            "guard would wait", needed[i].key, outer_max);
            held_push(needed[i].guard, needed[i].key, needed[i].mode);
            section->spaces = true;
        }
        if (needed != local)
            free(needed);
        return CETTA_GUARD_ACQUIRED;
#endif
    }
    if (least <= own_max || own_upgrade) {
        /* A guard discovered below one this section holds: let the
         * section's own guards go and take the whole set in order. */
        size_t own = g_held_len - section->base;
        PendingGuard merged[INLINE_GUARDS];
        PendingGuard *all = own + need <= INLINE_GUARDS
            ? merged : malloc((own + need) * sizeof(*all));
        if (!all) {
            fputs("fatal: CeTTa guard request exhausted memory\n", stderr);
            abort();
        }
        size_t total = 0u;
        for (uint32_t i = section->base; i < g_held_len; i++)
            all[total++] = (PendingGuard){
                .guard = g_held[i].guard, .key = g_held[i].key,
                .mode = g_held[i].mode};
        for (size_t i = 0u; i < need; i++)
            all[total++] = needed[i];
        if (g_changes_len)
            step_settle(section->base);
        while (g_held_len > section->base) {
            HeldGuard top = g_held[--g_held_len];
            guard_unlock(top.guard, top.mode);
        }
        total = pending_normalize(all, total);
        for (size_t i = 0u; i < total; i++) {
            guard_lock(all[i].guard, all[i].mode);
            held_push(all[i].guard, all[i].key, all[i].mode);
            section->spaces = true;
        }
        if (all != merged) free(all);
        g_stats.reacquired++;
        result = CETTA_GUARD_REACQUIRED;
    } else {
        for (size_t i = 0u; i < need; i++) {
            guard_lock(needed[i].guard, needed[i].mode);
            held_push(needed[i].guard, needed[i].key, needed[i].mode);
            section->spaces = true;
        }
    }
    if (needed != local)
        free(needed);
    return result;
}

bool cetta_guard_section_try(CettaGuardSection *section,
                             const CettaGuardRequest *requests, size_t count) {
    if (!section->held)
        cetta_guard_section_begin(section);
    uint32_t before = g_held_len;
    held_reserve(count);
    for (size_t i = 0u; i < count; i++) {
        CettaGuard *guard = requests[i].guard;
        const HeldGuard *held = guard ? held_find(guard) : NULL;
        if (!guard || cetta_guard_alone(guard) ||
            (held && held->mode >= requests[i].mode))
            continue;
        if (held || !guard_try_lock(guard, requests[i].mode)) {
            while (g_held_len > before) {
                HeldGuard top = g_held[--g_held_len];
                guard_unlock(top.guard, top.mode);
            }
            return false;
        }
        held_push(guard, cetta_guard_key(guard), requests[i].mode);
        section->spaces = true;
    }
    return true;
}

/* ── Leaf locks ─────────────────────────────────────────────────────────── */

void cetta_leaf_section_enter(CettaLeafSection *section, CettaLeafLock *lock,
                              CettaLeafRank rank) {
    section->held = false;
    if (!lock)
        return;
    unsigned bit = 1u << (unsigned)rank;
    if (g_leaf_ranks & ~(bit - 1u))
        guard_fatal("leaf lock taken at or below a held leaf rank",
                    (uint64_t)rank, (uint64_t)g_leaf_ranks);
    g_stats.leaf_acquisitions++;
    mutex_lock(&lock->word, &g_stats.leaf_contended, &g_stats.leaf_wait_ns);
    g_leaf_ranks |= bit;
    section->lock = lock;
    section->rank = (uint8_t)rank;
    section->held = true;
}

void cetta_leaf_section_leave(CettaLeafSection *section) {
    if (!section->held)
        return;
    section->held = false;
    g_leaf_ranks &= ~(1u << section->rank);
    mutex_unlock(&section->lock->word);
}

static _Thread_local CettaOutsideOperation *g_operation;

#ifdef CETTA_GUARD_CHECKS
static bool outside_turn_held(void) {
    for (const CettaOutsideOperation *op = g_operation; op; op = op->enclosing)
        if (op->turn_count && !op->waiting)
            return true;
    return false;
}
#endif

void cetta_world_section_enter(CettaGuardSection *section) {
    if (!section->held)
        cetta_guard_section_begin(section);
    if (section->world)
        return;
    if (g_world_depth == 0u) {
#ifdef CETTA_GUARD_CHECKS
        if (outside_turn_held())
            guard_fatal("world channel taken under an operation's turn", 1u, 0u);
#endif
        /* The world channel precedes every space guard. */
        if (g_held_len != 0u || g_leaf_ranks != 0u) {
#if CETTA_GUARD_CHECKED
            guard_fatal("world channel taken under a space guard or leaf lock",
                        1u, held_max_key(0u, g_held_len));
#else
#ifdef CETTA_GUARD_CHECKS
            guard_report("world-below-held", 1u, held_max_key(0u, g_held_len));
#endif
            if (!guard_try_lock(&cetta_world_guard, CETTA_GUARD_WRITE))
                guard_fatal("world channel under a space guard would wait",
                            1u, held_max_key(0u, g_held_len));
#endif
        } else {
            guard_lock(&cetta_world_guard, CETTA_GUARD_WRITE);
        }
    }
    g_world_depth++;
    section->world = true;
}

/* Space and leaf sections retain pointers into the structures they protect.
 * Only the world channel can be parked across a source wait. */
unsigned cetta_shared_transition_park(void) {
    if (g_held_len || g_leaf_ranks)
        guard_fatal("source wait inside a resource section", 1u, g_held_len);
    unsigned depth = g_world_depth;
    if (depth) {
        g_world_depth = 0u;
        guard_unlock(&cetta_world_guard, CETTA_GUARD_WRITE);
    }
    return depth;
}

void cetta_shared_transition_resume(unsigned depth) {
    if (cetta_guard_any_held())
        guard_fatal("source resumed inside a resource section", 1u, g_held_len);
    if (depth) {
        guard_lock(&cetta_world_guard, CETTA_GUARD_WRITE);
        g_world_depth = depth;
    }
}

bool cetta_world_pause(void) {
    if (g_world_depth != 1u || g_held_len || g_leaf_ranks)
        return false;
    if (g_changes_len)
        step_settle(0u);
    (void)cetta_shared_transition_park();
    return true;
}

/* ── Operations outside the program ─────────────────────────────────────── */

/* The calling thread, as the holder of a turn. */
static const void *turn_self(void) {
    return &g_operation;
}

static bool turn_mine(const CettaTurn *turn) {
    return atomic_load_explicit(&turn->holder, memory_order_relaxed) ==
           turn_self();
}

static void turn_lock(CettaTurn *turn) {
    mutex_lock(&turn->word, &g_stats.leaf_contended, &g_stats.leaf_wait_ns);
    atomic_store_explicit(&turn->holder, turn_self(), memory_order_relaxed);
}

static void turn_unlock(CettaTurn *turn) {
    atomic_store_explicit(&turn->holder, NULL, memory_order_relaxed);
    mutex_unlock(&turn->word);
}

static void operation_turns_give(CettaOutsideOperation *operation) {
    for (uint32_t i = operation->turn_count; i--;)
        turn_unlock(operation->turns[i]);
    operation->waiting = true;
}

/* All of them, in one order for every operation. */
static void operation_turns_take(CettaOutsideOperation *operation) {
    for (uint32_t i = 0u; i < operation->turn_count; i++)
        turn_lock(operation->turns[i]);
    operation->waiting = false;
}

void cetta_outside_operation_enter(CettaOutsideOperation *operation) {
    *operation = (CettaOutsideOperation){.enclosing = g_operation, .open = true};
    operation->turns = operation->first_turns;
    operation->turn_capacity =
        sizeof(operation->first_turns) / sizeof(operation->first_turns[0]);
    g_operation = operation;
}

void cetta_outside_operation_leave(CettaOutsideOperation *operation) {
    operation->open = false;
    g_operation = operation->enclosing;
    for (uint32_t i = operation->turn_count; i--;)
        turn_unlock(operation->turns[i]);
    if (operation->turns != operation->first_turns)
        free(operation->turns);
    for (CettaOutsideHold *hold = operation->holds, *next; hold; hold = next) {
        next = hold->next;
        hold->release(hold);
    }
}

bool cetta_outside_operation_active(void) {
    return g_operation != NULL;
}

void cetta_outside_operation_hold(CettaOutsideHold *hold) {
    hold->next = g_operation->holds;
    g_operation->holds = hold;
}

CettaOutsideHold *cetta_outside_operation_holds(void) {
    return g_operation ? g_operation->holds : NULL;
}

_Thread_local CettaMaker *cetta_maker;

void cetta_maker_renew(CettaMaker *maker) {
    static _Atomic uint64_t last;
    maker->number = atomic_fetch_add_explicit(&last, 1u, memory_order_relaxed) + 1u;
}

/* The place of TURN among those that OPERATION has: there is room for it. */
static uint32_t operation_turn_place(CettaOutsideOperation *operation, const CettaTurn *turn) {
    if (operation->turn_count == operation->turn_capacity) {
        uint32_t capacity = operation->turn_capacity * 2u;
        bool first = operation->turns == operation->first_turns;
        CettaTurn **grown = realloc(first ? NULL : operation->turns,
                                    capacity * sizeof(*grown));
        if (!grown) {
            fputs("fatal: CeTTa operation turns exhausted\n", stderr);
            abort();
        }
        if (first)
            memcpy(grown, operation->first_turns, sizeof(operation->first_turns));
        operation->turns = grown;
        operation->turn_capacity = capacity;
    }
    uint32_t at = operation->turn_count;
    while (at && (uintptr_t)operation->turns[at - 1u] > (uintptr_t)turn)
        at--;
    return at;
}

static void operation_turn_add(CettaOutsideOperation *operation, CettaTurn *turn) {
    const uint32_t at = operation_turn_place(operation, turn);
    memmove(operation->turns + at + 1u, operation->turns + at,
            (operation->turn_count - at) * sizeof(*operation->turns));
    operation->turns[at] = turn;
    operation->turn_count++;
}

bool cetta_turn_try(CettaTurn *turn) {
    if (!g_operation || turn_mine(turn))
        return true;
    if (!mutex_try_lock(&turn->word))
        return false;
    atomic_store_explicit(&turn->holder, turn_self(), memory_order_relaxed);
    operation_turn_add(g_operation, turn);
    return true;
}

void cetta_turn_take(CettaTurn *turn) {
    CettaOutsideOperation *operation = g_operation;
    if (!operation || turn_mine(turn))
        return;
    if (g_held_len != 0u || g_leaf_ranks != 0u)
        guard_fatal("an operation's turn taken under a space guard or leaf lock",
                    held_max_key(0u, g_held_len), (uint64_t)g_leaf_ranks);
    if (cetta_turn_try(turn))
        return;
    if (operation->turn_count)
        operation_turns_give(operation);
    operation_turn_add(operation, turn);
    operation_turns_take(operation);
}

_Thread_local CettaRest *cetta_rest;

static CettaOutsideOperation *outside_turns_give(void) {
    if (!g_operation || !g_operation->turn_count || g_operation->waiting)
        return NULL;
    operation_turns_give(g_operation);
    return g_operation;
}

CettaOutsideWait cetta_outside_wait_begin(void) {
    CettaOutsideWait wait = {.operation = outside_turns_give()};
    CettaRest *rest = cetta_rest;
    if (rest && rest->leave(rest)) {
        wait.rest = rest;
        cetta_rest = NULL;
    }
    return wait;
}

void cetta_outside_wait_end(CettaOutsideWait *wait) {
    if (wait->rest) {
        cetta_rest = wait->rest;
        wait->rest->come_back(wait->rest);
    }
    if (wait->operation)
        operation_turns_take(wait->operation);
    *wait = (CettaOutsideWait){0};
}

int cetta_outside_poll(struct pollfd *fds, size_t count, int timeout) {
    CettaOutsideWait wait = {0};
    if (timeout)
        wait = cetta_outside_wait_begin();
    int ready = poll(fds, (nfds_t)count, timeout);
    int error = errno;
    cetta_outside_wait_end(&wait);
    errno = error;
    return ready;
}

void cetta_outside_sleep(_Atomic uint32_t *word, uint32_t value, int timeout) {
    CettaOutsideOperation *operation = outside_turns_give();
    word_wait_for(word, value, timeout);
    if (operation)
        operation_turns_take(operation);
}

void cetta_outside_rest(_Atomic uint32_t *word, uint32_t value) {
    word_wait(word, value);
}

void cetta_outside_rest_for(_Atomic uint32_t *word, uint32_t value, int timeout) {
    word_wait_for(word, value, timeout);
}

void cetta_outside_wake(_Atomic uint32_t *word) {
    word_wake_all(word);
}

void cetta_outside_ring(_Atomic uint32_t *word) {
    atomic_fetch_add_explicit(word, 1u, memory_order_release);
    word_wake_all(word);
}

/* ── Reader-writer leaf locks ───────────────────────────────────────────── */

/* The reader-writer leaf a thread holds at each rank, and how often it has
 * entered it: a structure's own operations call one another. */
typedef struct {
    CettaLeafRwLock *lock;
    CettaGuardMode mode;
    uint32_t depth;
} HeldLeafRw;

static _Thread_local HeldLeafRw g_leaf_rw[8];

void cetta_leaf_rw_section_enter(CettaLeafRwSection *section,
                                 CettaLeafRwLock *lock, CettaGuardMode mode,
                                 CettaLeafRank rank) {
    section->held = false;
    if (!lock)
        return;
    HeldLeafRw *held = &g_leaf_rw[rank];
    if (held->lock == lock) {
        if (mode > held->mode)
            guard_fatal("leaf write requested under its own read",
                        (uint64_t)rank, (uint64_t)held->mode);
        held->depth++;
        section->lock = lock;
        section->rank = (uint8_t)rank;
        section->held = true;
        return;
    }
    unsigned bit = 1u << (unsigned)rank;
    if (g_leaf_ranks & ~(bit - 1u))
        guard_fatal("leaf lock taken at or below a held leaf rank",
                    (uint64_t)rank, (uint64_t)g_leaf_ranks);
    g_stats.leaf_acquisitions++;
    if (mode == CETTA_GUARD_WRITE) {
        if (!word_try_write(&lock->word))
            word_lock_write_slow(&lock->word, &g_stats.leaf_contended,
                                 &g_stats.leaf_wait_ns);
    } else if (!word_try_read(&lock->word)) {
        word_lock_read_slow(&lock->word, &g_stats.leaf_contended,
                            &g_stats.leaf_wait_ns);
    }
    g_leaf_ranks |= bit;
    *held = (HeldLeafRw){.lock = lock, .mode = mode, .depth = 1u};
    section->lock = lock;
    section->rank = (uint8_t)rank;
    section->held = true;
}

void cetta_leaf_rw_section_leave(CettaLeafRwSection *section) {
    if (!section->held)
        return;
    section->held = false;
    HeldLeafRw *held = &g_leaf_rw[section->rank];
    if (held->lock != section->lock || held->depth == 0u)
        guard_fatal("leaf lock released out of order", section->rank, 0u);
    if (--held->depth != 0u)
        return;
    CettaGuardMode mode = held->mode;
    held->lock = NULL;
    g_leaf_ranks &= ~(1u << section->rank);
    word_unlock(&section->lock->word, mode);
}

bool cetta_leaf_rw_held(const CettaLeafRwLock *lock, CettaGuardMode mode) {
    for (unsigned rank = 0u; rank < 8u; rank++)
        if (g_leaf_rw[rank].lock == lock && g_leaf_rw[rank].mode >= mode)
            return true;
    return false;
}
