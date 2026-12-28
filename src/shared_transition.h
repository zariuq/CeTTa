#ifndef CETTA_SHARED_TRANSITION_H
#define CETTA_SHARED_TRANSITION_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/*
 * Coordination of concurrent evaluator branches.
 *
 * Branches (hyperpose, the parallel executor) run as threads of one process
 * inside a concurrent scope.  A step that reads spaces R and writes spaces W
 * needs one consistent cut over R and exclusive access to W, and nothing
 * about any other space: steps over disjoint spaces commute
 * (GSLT/Contracts/CoordinationFreedom.lean).  Each space therefore owns a
 * guard, and a physical section takes the guards of exactly the spaces it
 * touches:
 *
 *   - a reader-writer guard per space (CettaGuard).  Readers of one space
 *     share it; a writer excludes them.  A section over several spaces takes
 *     every guard it needs before it reads anything, so it observes them at
 *     one instant: pairwise cuts do not suffice once three spaces are read
 *     (MarkedReadCuts).
 *   - leaf locks (CettaLeafLock) for process-global structures that are
 *     monotone or keyed caches: interning, decode caches, program caches.
 *     Presence-only updates need no semantic coordination (CALM); a leaf lock
 *     only makes one physical update indivisible.
 *
 * Lock order, checked on every acquisition inside a concurrent scope:
 *   1. space guards, in ascending key order (keys are unique and never
 *      reused; a space takes its key when initialized);
 *   2. leaf locks, in ascending rank, one per rank at a time; while any leaf
 *      lock is held no space guard may be taken, and a leaf holder never
 *      calls out, evaluates, or enters a foreign runtime;
 *   3. the embedded Prolog engine and every other foreign lock are entered
 *      only while this thread holds no space guard and no leaf lock
 *      (cetta_guard_resource_held is false).  What Prolog calls back may
 *      need the world channel, so entering the engine takes it first: an
 *      import or a transaction, which holds it already, may call Prolog.
 *
 * A section whose guard set is found by reading (a space handle read out of
 * a space, an overlay base, module dependencies) takes the guards it knows
 * in key order, reads, then takes the guards it discovered.  When a
 * discovered key lies below one the section already holds, the section
 * releases its own guards and takes the whole set again in order; its
 * caller then revalidates what it read with the spaces' version counters
 * before using it (CETTA_GUARD_REACQUIRED).  A nested section never takes a
 * guard below one an enclosing section holds: checked builds stop at the
 * first such acquisition, and other builds stop instead of waiting when the
 * guard is not free at once.
 *
 * Outside a concurrent scope every guard and leaf lock is inert: one
 * thread-local load and a branch, never a call.
 */

/* ── Concurrent scopes ──────────────────────────────────────────────────── */

void cetta_shared_transition_scope_enter(void);
void cetta_shared_transition_scope_leave(void);
/* For a thread that knows all others of its scope at rest: it is outside the scope
 * from suspend, which gives its depth, to resume. */
unsigned cetta_shared_transition_scope_suspend(void);
void cetta_shared_transition_scope_resume(unsigned depth);
bool cetta_shared_transition_scope_active(void);
/* Whether any thread of the process is inside a concurrent scope.  Storage
 * that readers of other threads may hold (a grown table's old copy) is kept
 * until this is false. */
bool cetta_shared_transition_any_scope_active(void);

/* The calling thread's depth of concurrent-evaluation scopes.  The scoped
 * guards read it inline, so outside a scope a guard is one thread-local
 * load and a branch. */
extern _Thread_local unsigned cetta_shared_transition_scope_depth;

/* Whether this thread may share runtime objects with another, read inline by
 * every guard and leaf lock.  A build with CETTA_COORDINATION_OFF compiles
 * every bracket out: it measures what the brackets cost a single thread. */
#ifdef CETTA_COORDINATION_OFF
#define CETTA_COORDINATION_ACTIVE() 0
#else
#define CETTA_COORDINATION_ACTIVE()                                       \
    __builtin_expect(cetta_shared_transition_scope_depth != 0u, 0)
#endif

/* ── Channel guards ─────────────────────────────────────────────────────── */

typedef enum {
    CETTA_GUARD_READ = 1u,
    CETTA_GUARD_WRITE = 2u,
} CettaGuardMode;

/* A reader-writer guard over one channel's state.  All-zero is a valid
 * free guard; its key is assigned on first use when not set at
 * initialization.  A copy of a free guard is a free guard. */
typedef struct CettaGuard {
    _Atomic uint32_t word;
    _Atomic uint64_t key;
#ifdef CETTA_GUARD_CHECKS
    /* Who used what the guard protects first, and whether others did. */
    _Atomic(const void *) user;
    _Atomic uint32_t used;
#endif
} CettaGuard;

typedef struct {
    CettaGuard *guard;
    CettaGuardMode mode;
} CettaGuardRequest;

/* The guards one bracket took, released together at its end.  Sections
 * nest; the thread's held stack is popped back to `base` on leave. */
typedef struct {
    uint32_t base;
    bool held;
    /* The section holds the world channel, which is counted per thread
     * rather than stacked: a transaction holds it from begin to commit
     * across sections that open and close in between. */
    bool world;
    /* The section pushed space guards onto the thread's held stack. */
    bool spaces;
} CettaGuardSection;

typedef enum {
    /* Every requested guard is held; nothing this section held was let go. */
    CETTA_GUARD_ACQUIRED = 0,
    /* The section let its own guards go to take a lower key in order: what
     * it read before must be revalidated against version counters. */
    CETTA_GUARD_REACQUIRED = 1,
} CettaGuardAcquire;

/* A fresh key for a guard that orders it after every guard keyed before. */
void cetta_guard_init(CettaGuard *guard);
uint64_t cetta_guard_key(CettaGuard *guard);

/* What GUARD protects is the calling thread's alone, and no other thread can
 * reach it: it counts as held for writing, and no section takes it. */
#define CETTA_GUARD_KEY_ALONE UINT64_MAX
static inline void cetta_guard_set_alone(CettaGuard *guard) {
    atomic_store_explicit(&guard->key, CETTA_GUARD_KEY_ALONE,
                          memory_order_relaxed);
}
static inline bool cetta_guard_alone(const CettaGuard *guard) {
    return __builtin_expect(
        atomic_load_explicit(&guard->key, memory_order_relaxed) ==
            CETTA_GUARD_KEY_ALONE, 0);
}

/* A read or a change of what GUARD protects.  In a checked build
 * (CETTA_GUARD_CHECKS) one made without the guard, of something several
 * branches use, is named on standard error with its call stack; no two of
 * them have to meet for that. */
#ifdef CETTA_GUARD_CHECKS
void cetta_guard_expect(const CettaGuard *guard, CettaGuardMode mode);
/* The middle of a change.  A checked build stays here for the microseconds
 * CETTA_GUARD_STRETCH names, so a branch that reads part of the change
 * holding nothing meets it often instead of almost never. */
void cetta_guard_stretch(void);
/* Names WHAT once with its call stack where CETTA_GUARD_NOTES is set. */
void cetta_guard_note(const char *what);
#else
static inline void cetta_guard_expect(const CettaGuard *guard, CettaGuardMode mode) {
    (void)guard;
    (void)mode;
}
static inline void cetta_guard_stretch(void) {}
static inline void cetta_guard_note(const char *what) { (void)what; }
#endif

/* Begin a section on the calling thread (inside a concurrent scope). */
void cetta_guard_section_begin(CettaGuardSection *section);
/* Take every requested guard not already held by this thread in a mode at
 * least as strong.  Requests may repeat a guard; the strongest mode wins. */
CettaGuardAcquire cetta_guard_section_acquire(
    CettaGuardSection *section, const CettaGuardRequest *requests,
    size_t count);
/* Take every requested guard now, or none of them: it never waits, so it may
 * be asked under a leaf lock and beside any guard already held.  Refused, the
 * caller does without what they protect. */
bool cetta_guard_section_try(CettaGuardSection *section,
                             const CettaGuardRequest *requests, size_t count);
void cetta_guard_section_end(CettaGuardSection *section);

/* Whether the calling thread holds `guard` in `mode` or stronger. */
bool cetta_guard_held(const CettaGuard *guard, CettaGuardMode mode);
/* Whether a nested section may take GUARD in MODE now: the thread holds it at
 * least as strongly, or holds none that comes after it. */
bool cetta_guard_admits(const CettaGuard *guard, CettaGuardMode mode);
/* Whether a section around this one holds the guard. */
bool cetta_guard_held_around(const CettaGuardSection *section,
                             const CettaGuard *guard);
/* Whether another thread holds the guard for writing at this moment. */
bool cetta_guard_written_elsewhere(const CettaGuard *guard);
/* Whether the calling thread holds the world channel. */
bool cetta_world_held(void);
/* Whether the calling thread holds a space guard or a leaf lock: no foreign
 * runtime may be entered then. */
bool cetta_guard_resource_held(void);
/* Whether it holds any guard at all, the world channel included. */
bool cetta_guard_any_held(void);
/* Whether it holds nothing but what SECTION took. */
bool cetta_guard_section_alone(const CettaGuardSection *section);
/* Whether the calling thread holds a space. */
bool cetta_guard_any_space_held(void);

static inline void cetta_guard_section_close(CettaGuardSection *section) {
    if (__builtin_expect(section->held, 0))
        cetta_guard_section_end(section);
}

/* The end of a step.  What the engine derives from the subjects of its guards
 * and offers to readers that take none of them is brought up to date by the
 * step that changed them: SETTLE runs once for all of them, before the first
 * of their guards is let go.  So such a reader sees the program as finished
 * steps left it, never half a step, and never waits for one. */
typedef void (*CettaStepSettle)(void *const *subjects, size_t count);
void cetta_step_note_change(const CettaGuard *guard, void *subject,
                            CettaStepSettle settle);
/* SUBJECT ends; nothing derived from it is offered any more. */
void cetta_step_forget_change(const void *subject);

/* The world channel: effects on nothing a space holds (the module registry,
 * files and processes, foreign runtimes, state cells) and the isolation of
 * a transaction's whole run.  Its key precedes every space's, so a section
 * takes it before any space guard.  It serializes world operations among
 * themselves and never a space section. */
extern CettaGuard cetta_world_guard;
void cetta_world_section_enter(CettaGuardSection *section);

static inline void cetta_world_section_open(CettaGuardSection *section) {
    if (CETTA_COORDINATION_ACTIVE())
        cetta_world_section_enter(section);
}

#define CETTA_SCOPED_WORLD(name)                                          \
    __attribute__((cleanup(cetta_guard_section_close)))                   \
    CettaGuardSection name = {0};                                         \
    cetta_world_section_open(&(name))

/* The shared transition used by a host operation is a world section. A
 * waiting owner may park that channel, retaining all values it will need.
 * Recheck read tokens after reacquiring, before consuming a reply. */
typedef CettaGuardSection CettaSharedTransitionGuard;

static inline bool cetta_shared_transition_guard_held_by_current_thread(void) {
    return cetta_guard_any_held();
}

static inline void cetta_shared_transition_guard_enter(CettaSharedTransitionGuard *guard) {
    if (guard) {
        *guard = (CettaGuardSection){0};
        cetta_world_section_open(guard);
    }
}

static inline void cetta_shared_transition_guard_leave(CettaSharedTransitionGuard *guard) {
    if (guard) cetta_guard_section_close(guard);
}

#define CETTA_SCOPED_SHARED_TRANSITION(name) CETTA_SCOPED_WORLD(name)

unsigned cetta_shared_transition_park(void);
void cetta_shared_transition_resume(unsigned depth);
/* The calling thread lets go of the world within the section that holds it, if it holds that
 * once and nothing else: others find whole what it has changed by then.  True: it takes it
 * again with cetta_shared_transition_resume(1u) before the section ends. */
bool cetta_world_pause(void);

/* ── Operations outside the program ─────────────────────────────────────── */

/* An operation on what lies outside the program (a file, a process, a socket,
 * a timer, standard input) is no step of the program and takes none of its
 * guards.  A thing it works on that keeps state between operations, an open
 * file or a table of requests, serves one of them at a time: the operation
 * takes the thing's turn and gives it back when it ends.  While it waits it
 * gives its turns away, so that other branches go on, one of them perhaps
 * doing what it waits for.  It has them again before it goes on, and reads
 * again what it had read of the things. */
typedef struct {
    _Atomic uint32_t word;
    _Atomic(const void *) holder;    /* the thread whose operation has it */
} CettaTurn;

/* What an operation keeps until it ends, whoever else is done with it. */
typedef struct CettaOutsideHold CettaOutsideHold;
struct CettaOutsideHold {
    CettaOutsideHold *next;
    void (*release)(CettaOutsideHold *hold);
};

typedef struct CettaOutsideOperation CettaOutsideOperation;
struct CettaOutsideOperation {
    CettaOutsideOperation *enclosing;
    CettaOutsideHold *holds;
    CettaTurn **turns;
    CettaTurn *first_turns[2];
    uint32_t turn_count, turn_capacity;
    bool open, waiting;
};

void cetta_outside_operation_enter(CettaOutsideOperation *operation);
void cetta_outside_operation_leave(CettaOutsideOperation *operation);

static inline void cetta_outside_operation_open(CettaOutsideOperation *operation) {
    if (CETTA_COORDINATION_ACTIVE())
        cetta_outside_operation_enter(operation);
}

static inline void cetta_outside_operation_close(CettaOutsideOperation *operation) {
    if (__builtin_expect(operation->open, 0))
        cetta_outside_operation_leave(operation);
}

#define CETTA_SCOPED_OUTSIDE_OPERATION(name)                              \
    __attribute__((cleanup(cetta_outside_operation_close)))               \
    CettaOutsideOperation name = {0};                                     \
    cetta_outside_operation_open(&(name))

/* Whether the calling thread is inside such an operation; false where no
 * other branch can act, and then nothing below does anything. */
bool cetta_outside_operation_active(void);
/* HOLD is released when the operation ends, after its turns. */
void cetta_outside_operation_hold(CettaOutsideHold *hold);
CettaOutsideHold *cetta_outside_operation_holds(void);
/* The calling thread's operation has the turn of THING until it ends.  To
 * wait for a second one it gives away those it has, so the state of every
 * thing is read once all turns are taken. */
void cetta_turn_take(CettaTurn *turn);
/* The same where it is free now, also for one who holds spaces.  False: it is not. */
bool cetta_turn_try(CettaTurn *turn);

/* A thread that reads what others change for a long time, as one that has a rule's
 * turn (eval_turns.inc), can let go of it now and then: between the steps of its
 * machine, once it is ASKED or has made as many as OFTEN says; at the polls of a
 * compiled program, once it is asked; and while it waits for something outside. */
typedef struct CettaRest {
    const _Atomic uint32_t *asked;
    uint32_t often;                             /* a power of two */
    void (*rest)(struct CettaRest *rest);
    bool (*leave)(struct CettaRest *rest);      /* false where it cannot now */
    void (*come_back)(struct CettaRest *rest);
} CettaRest;
extern _Thread_local CettaRest *cetta_rest;

typedef struct {
    CettaOutsideOperation *operation;
    CettaRest *rest;
} CettaOutsideWait;

CettaOutsideWait cetta_outside_wait_begin(void);
void cetta_outside_wait_end(CettaOutsideWait *wait);

/* poll(2), waiting as above. */
struct pollfd;
int cetta_outside_poll(struct pollfd *fds, size_t count, int timeout);
/* Sleep until WORD is no longer VALUE and its bell rang, a signal came, or
 * TIMEOUT milliseconds passed.  The turns are given away as above. */
void cetta_outside_sleep(_Atomic uint32_t *word, uint32_t value, int timeout);
/* The same for a wait that another operation soon ends without needing any of
 * this one's turns, which it keeps. */
void cetta_outside_rest(_Atomic uint32_t *word, uint32_t value);
void cetta_outside_rest_for(_Atomic uint32_t *word, uint32_t value, int timeout);
/* Wake whoever sleeps on WORD, which has changed; or change it first. */
void cetta_outside_wake(_Atomic uint32_t *word);
void cetta_outside_ring(_Atomic uint32_t *word);

/* ── Things that a step makes ───────────────────────────────────────────── */

/* An open file or a sealed key that a step has made is its own: no one else
 * has it before the step is decided.  What it makes carries its number. */
typedef struct {
    uint64_t number;                 /* never used twice */
    size_t made;
} CettaMaker;

extern _Thread_local CettaMaker *cetta_maker;    /* NULL outside a step */
void cetta_maker_renew(CettaMaker *maker);

static inline uint64_t cetta_made(void) {
    if (__builtin_expect(!cetta_maker, 1))
        return 0u;
    cetta_maker->made++;
    return cetta_maker->number;
}

/* ── Leaf locks ─────────────────────────────────────────────────────────── */

/* Ranks order leaf locks among themselves: a thread takes a leaf only above
 * every rank it already holds. */
typedef enum {
    CETTA_LEAF_RANK_CACHE = 1u,     /* caches keyed by a space or program */
    /* a space's derived state, built by a reader under its read guard */
    CETTA_LEAF_RANK_SPACE_MAINTENANCE = 2u,
    CETTA_LEAF_RANK_REGISTRY = 3u,  /* process registries of live objects */
    CETTA_LEAF_RANK_UNIVERSE = 4u,  /* a term universe's insertions */
    CETTA_LEAF_RANK_WATCH = 5u,     /* what looks ask (space_look.h) */
    CETTA_LEAF_RANK_CLAIM = 6u,     /* the line of claims (space_look.h) */
    CETTA_LEAF_RANK_LINE = 7u,      /* the rules that are ready (waiting_rules.h) */
} CettaLeafRank;

/* All-zero is a free leaf lock. */
typedef struct {
    _Atomic uint32_t word;
} CettaLeafLock;

typedef struct {
    CettaLeafLock *lock;
    uint8_t rank;
    bool held;
} CettaLeafSection;

void cetta_leaf_section_enter(CettaLeafSection *section, CettaLeafLock *lock,
                              CettaLeafRank rank);
void cetta_leaf_section_leave(CettaLeafSection *section);

static inline void cetta_leaf_section_open(CettaLeafSection *section,
                                           CettaLeafLock *lock,
                                           CettaLeafRank rank) {
    section->held = false;
    if (CETTA_COORDINATION_ACTIVE())
        cetta_leaf_section_enter(section, lock, rank);
}

static inline void cetta_leaf_section_close(CettaLeafSection *section) {
    if (__builtin_expect(section->held, 0))
        cetta_leaf_section_leave(section);
}

/* Bracket one physical update of a process-global structure.  Release is
 * part of every normal C exit path through the cleanup attribute. */
#define CETTA_SCOPED_LEAF(name, lock, rank)                              \
    __attribute__((cleanup(cetta_leaf_section_close)))                    \
    CettaLeafSection name;                                                \
    cetta_leaf_section_open(&(name), (lock), (rank))

/* A reader-writer leaf lock for a structure whose own operations call one
 * another: the holder re-enters it at no cost, never more strongly than it
 * first took it.  All-zero is free. */
typedef struct {
    _Atomic uint32_t word;
} CettaLeafRwLock;

typedef struct {
    CettaLeafRwLock *lock;
    uint8_t rank;
    bool held;
} CettaLeafRwSection;

void cetta_leaf_rw_section_enter(CettaLeafRwSection *section,
                                 CettaLeafRwLock *lock, CettaGuardMode mode,
                                 CettaLeafRank rank);
void cetta_leaf_rw_section_leave(CettaLeafRwSection *section);
bool cetta_leaf_rw_held(const CettaLeafRwLock *lock, CettaGuardMode mode);

static inline void cetta_leaf_rw_section_open(CettaLeafRwSection *section,
                                              CettaLeafRwLock *lock,
                                              CettaGuardMode mode,
                                              CettaLeafRank rank) {
    section->held = false;
    if (CETTA_COORDINATION_ACTIVE())
        cetta_leaf_rw_section_enter(section, lock, mode, rank);
}

static inline void cetta_leaf_rw_section_close(CettaLeafRwSection *section) {
    if (__builtin_expect(section->held, 0))
        cetta_leaf_rw_section_leave(section);
}

#define CETTA_SCOPED_LEAF_RW(name, lock, mode, rank)                      \
    __attribute__((cleanup(cetta_leaf_rw_section_close)))                 \
    CettaLeafRwSection name;                                              \
    cetta_leaf_rw_section_open(&(name), (lock), (mode), (rank))

/* ── Coordination counters ──────────────────────────────────────────────── */

/* What the calling thread's acquisitions cost since it entered its
 * outermost concurrent scope.  Counted, not timed, except the waits. */
typedef struct {
    uint64_t read_acquisitions;
    uint64_t write_acquisitions;
    uint64_t contended;          /* guard acquisitions that waited */
    uint64_t wait_ns;            /* time spent waiting for guards */
    uint64_t reacquired;         /* sections that took their set again */
    uint64_t leaf_acquisitions;
    uint64_t leaf_contended;
    uint64_t leaf_wait_ns;
    /* The world channel's, counted apart from the spaces'. */
    uint64_t world_acquisitions;
    uint64_t world_contended;
    uint64_t world_wait_ns;
} CettaGuardStats;

CettaGuardStats cetta_guard_stats_current_thread(void);
/* With CETTA_GUARD_STATS set, one line on stderr: what the calling thread's
 * acquisitions cost since `before` was read (one branch's run). */
void cetta_guard_stats_report(const CettaGuardStats *before);

#endif
