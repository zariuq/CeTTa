#ifndef CETTA_FAIR_WORK_POOL_H
#define CETTA_FAIR_WORK_POOL_H

#include <limits.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/*
 * Language-agnostic fair FIFO work-stealing pool with Dekker quiescence and
 * exact batched step-budget leases.
 *
 * Each worker owns a single-producer multi-consumer (SPMC) growable FIFO ring
 * buffer: the owner pushes at `bottom` and pops FIFO from `top`, while peers
 * steal from `top`.  Retired ring arrays are chained via `prev` and freed on
 * teardown so concurrent stealers never dereference freed storage.
 *
 * Quiescence uses a Dekker handshake between `bottom` (seq_cst store on push)
 * and `sleeping_hint` (seq_cst store on sleep entry, seq_cst load after push).
 * Workers register on entry under `idle_mutex` (`entered_workers`), so global
 * quiescence holds whenever `sleeping_workers == entered_workers` and all
 * `worker_count` queues are empty — even if only a strict subset of worker
 * threads started.
 *
 * Step budgets use batched local leases (`lease_chunk`) while global `budget`
 * exceeds `worker_count * lease_chunk`, dropping to single-credit grants near
 * exhaustion.  When all entered workers go idle and refund unused local leases
 * while `budget_starved` is set and `budget > 0`, a client revival callback
 * re-enqueues up to `budget` starved items and reports whether any enabled
 * items remain so `budget_starved` is cleared only when no starvation remains.
 */

#define CETTA_FAIR_WORK_QUEUE_INITIAL_CAP 256u
#define CETTA_FAIR_WORK_POOL_DEFAULT_LEASE_CHUNK 64u

typedef struct CettaFairWorkQueueArray CettaFairWorkQueueArray;
struct CettaFairWorkQueueArray {
    size_t cap;
    CettaFairWorkQueueArray *prev;
    _Atomic(void *) buf[];
};

typedef struct {
    _Atomic int64_t top;
    _Atomic int64_t bottom;
    _Atomic(CettaFairWorkQueueArray *) array;
} CettaFairWorkQueue;

typedef void (*CettaFairWorkDiscardFn)(void *task, void *user);

static inline bool cetta_fair_work_queue_init(CettaFairWorkQueue *q) {
    size_t bytes = sizeof(CettaFairWorkQueueArray) +
                   CETTA_FAIR_WORK_QUEUE_INITIAL_CAP * sizeof(_Atomic(void *));
    CettaFairWorkQueueArray *a = malloc(bytes);
    if (!a) return false;
    a->cap = CETTA_FAIR_WORK_QUEUE_INITIAL_CAP;
    a->prev = NULL;
    for (size_t i = 0u; i < CETTA_FAIR_WORK_QUEUE_INITIAL_CAP; i++)
        atomic_init(&a->buf[i], NULL);
    atomic_init(&q->top, 0);
    atomic_init(&q->bottom, 0);
    atomic_init(&q->array, a);
    return true;
}

static inline CettaFairWorkQueueArray *cetta_fair_work_queue_grow(
    CettaFairWorkQueue *q, CettaFairWorkQueueArray *old,
    int64_t b, int64_t t) {
    if (old->cap > (SIZE_MAX - sizeof(CettaFairWorkQueueArray)) /
                       (2u * sizeof(_Atomic(void *))) ||
        old->cap > (size_t)INT64_MAX / 2u) {
        return NULL;
    }
    size_t new_cap = old->cap * 2u;
    size_t bytes = sizeof(CettaFairWorkQueueArray) +
                   new_cap * sizeof(_Atomic(void *));
    CettaFairWorkQueueArray *next = malloc(bytes);
    if (!next) return NULL;
    next->cap = new_cap;
    next->prev = old;
    for (size_t i = 0u; i < new_cap; i++)
        atomic_init(&next->buf[i], NULL);
    for (int64_t i = t; i < b; i++) {
        void *task = atomic_load_explicit(
            &old->buf[(size_t)i & (old->cap - 1u)], memory_order_relaxed);
        atomic_store_explicit(&next->buf[(size_t)i & (new_cap - 1u)], task,
                              memory_order_relaxed);
    }
    atomic_store_explicit(&q->array, next, memory_order_release);
    return next;
}

static inline bool cetta_fair_work_queue_push(CettaFairWorkQueue *q,
                                              void *task) {
    if (!task) return false;
    int64_t b = atomic_load_explicit(&q->bottom, memory_order_relaxed);
    if (b == INT64_MAX) return false;
    int64_t t = atomic_load_explicit(&q->top, memory_order_acquire);
    CettaFairWorkQueueArray *a =
        atomic_load_explicit(&q->array, memory_order_relaxed);
    if (b - t >= (int64_t)a->cap) {
        a = cetta_fair_work_queue_grow(q, a, b, t);
        if (!a) return false;
    }
    atomic_store_explicit(&a->buf[(size_t)b & (a->cap - 1u)], task,
                          memory_order_relaxed);
    atomic_store_explicit(&q->bottom, b + 1, memory_order_seq_cst);
    return true;
}

static inline void *cetta_fair_work_queue_pop_fifo(CettaFairWorkQueue *q) {
    int64_t b = atomic_load_explicit(&q->bottom, memory_order_relaxed);
    int64_t t = atomic_load_explicit(&q->top, memory_order_acquire);
    CettaFairWorkQueueArray *a =
        atomic_load_explicit(&q->array, memory_order_relaxed);
    while (t < b) {
        void *task = atomic_load_explicit(
            &a->buf[(size_t)t & (a->cap - 1u)], memory_order_relaxed);
        if (atomic_compare_exchange_weak_explicit(
                &q->top, &t, t + 1,
                memory_order_seq_cst, memory_order_acquire)) {
            return task;
        }
    }
    return NULL;
}

static inline void *cetta_fair_work_queue_steal(CettaFairWorkQueue *q,
                                                bool *aborted) {
    int64_t t = atomic_load_explicit(&q->top, memory_order_seq_cst);
    int64_t b = atomic_load_explicit(&q->bottom, memory_order_seq_cst);
    if (t < b) {
        CettaFairWorkQueueArray *a =
            atomic_load_explicit(&q->array, memory_order_acquire);
        void *task = atomic_load_explicit(
            &a->buf[(size_t)t & (a->cap - 1u)], memory_order_relaxed);
        if (!atomic_compare_exchange_strong_explicit(
                &q->top, &t, t + 1,
                memory_order_seq_cst, memory_order_relaxed)) {
            *aborted = true;
            return NULL;
        }
        return task;
    }
    return NULL;
}

static inline bool cetta_fair_work_queue_nonempty(CettaFairWorkQueue *q) {
    int64_t t = atomic_load_explicit(&q->top, memory_order_seq_cst);
    int64_t b = atomic_load_explicit(&q->bottom, memory_order_seq_cst);
    return t < b;
}

static inline void cetta_fair_work_queue_free(
    CettaFairWorkQueue *q, CettaFairWorkDiscardFn discard_fn, void *user) {
    CettaFairWorkQueueArray *a =
        atomic_load_explicit(&q->array, memory_order_relaxed);
    if (a && discard_fn) {
        int64_t t = atomic_load_explicit(&q->top, memory_order_relaxed);
        int64_t b = atomic_load_explicit(&q->bottom, memory_order_relaxed);
        for (int64_t i = t; i < b; i++) {
            void *task = atomic_load_explicit(
                &a->buf[(size_t)i & (a->cap - 1u)], memory_order_relaxed);
            if (task) discard_fn(task, user);
        }
    }
    while (a) {
        CettaFairWorkQueueArray *prev = a->prev;
        free(a);
        a = prev;
    }
    atomic_store_explicit(&q->array, NULL, memory_order_relaxed);
}

typedef struct __attribute__((aligned(64))) {
    CettaFairWorkQueue queue;
    uint32_t budget_local __attribute__((aligned(64)));
    uint32_t steps_taken;
    uint32_t steal_cursor;
    void *client_state;
} CettaFairWorkWorker;

_Static_assert(sizeof(CettaFairWorkWorker) % 64u == 0u,
               "CettaFairWorkWorker must be a multiple of cache line size");

typedef struct CettaFairWorkPool CettaFairWorkPool;

/*
 * Invoked under `pool->idle_mutex` when all entered workers are idle, all
 * `worker_count` queues are empty, `budget_starved` is true, and
 * `budget_remaining > 0`.  The callback may push up to `budget_remaining`
 * revived tasks onto `pool->workers[worker_index].queue`.
 *
 * Returns `true` on success (setting `*out_revived` and `*out_more_remaining`),
 * or `false` on fatal error (such as allocation failure), which terminates the
 * pool with failure.
 */
typedef bool (*CettaFairWorkReviveFn)(CettaFairWorkPool *pool,
                                      uint32_t worker_index,
                                      uint32_t budget_remaining,
                                      bool *out_revived,
                                      bool *out_more_remaining,
                                      void *user);

struct CettaFairWorkPool {
    CettaFairWorkWorker *workers;
    uint32_t worker_count;
    uint32_t seed_cursor;
    uint32_t lease_chunk;
    uint8_t pad_budget[64];
    _Atomic uint32_t budget;
    _Atomic bool budget_starved;
    uint8_t pad_idle[64];
    pthread_mutex_t idle_mutex;
    pthread_cond_t idle_cond;
    uint32_t entered_workers;
    uint32_t sleeping_workers;
    bool work_done;
    uint8_t pad_hint[64];
    _Atomic uint32_t sleeping_hint;
    _Atomic bool work_done_flag;
    _Atomic bool failed;
};

_Static_assert(_Alignof(CettaFairWorkPool) <= _Alignof(max_align_t),
               "CettaFairWorkPool must not require over-aligned allocation");

static inline bool cetta_fair_work_pool_init(CettaFairWorkPool *pool,
                                             uint32_t worker_count,
                                             uint32_t budget,
                                             uint32_t lease_chunk) {
    memset(pool, 0, sizeof(*pool));
    if (worker_count == 0u ||
        (size_t)worker_count > SIZE_MAX / sizeof(CettaFairWorkWorker)) {
        return false;
    }
    size_t bytes = sizeof(CettaFairWorkWorker) * (size_t)worker_count;
    void *mem = aligned_alloc(64u, bytes);
    if (!mem) return false;
    memset(mem, 0, bytes);
    pool->workers = (CettaFairWorkWorker *)mem;
    pool->worker_count = worker_count;
    pool->seed_cursor = 0u;
    pool->lease_chunk = lease_chunk > 0u
        ? lease_chunk : CETTA_FAIR_WORK_POOL_DEFAULT_LEASE_CHUNK;

    for (uint32_t i = 0u; i < worker_count; i++) {
        if (!cetta_fair_work_queue_init(&pool->workers[i].queue)) {
            for (uint32_t j = 0u; j < i; j++)
                cetta_fair_work_queue_free(&pool->workers[j].queue, NULL, NULL);
            free(pool->workers);
            pool->workers = NULL;
            pool->worker_count = 0u;
            return false;
        }
        pool->workers[i].steal_cursor = (i + 1u) % worker_count;
    }

    atomic_init(&pool->budget, budget);
    atomic_init(&pool->budget_starved, false);
    pthread_mutex_init(&pool->idle_mutex, NULL);
    pthread_cond_init(&pool->idle_cond, NULL);
    pool->entered_workers = 0u;
    pool->sleeping_workers = 0u;
    pool->work_done = false;
    atomic_init(&pool->sleeping_hint, 0u);
    atomic_init(&pool->work_done_flag, false);
    atomic_init(&pool->failed, false);
    return true;
}

static inline void cetta_fair_work_pool_free(CettaFairWorkPool *pool,
                                             CettaFairWorkDiscardFn discard_fn,
                                             void *user) {
    if (pool->workers) {
        for (uint32_t i = 0u; i < pool->worker_count; i++) {
            cetta_fair_work_queue_free(&pool->workers[i].queue,
                                       discard_fn, user);
        }
        free(pool->workers);
        pool->workers = NULL;
    }
    if (pool->worker_count > 0u) {
        pthread_cond_destroy(&pool->idle_cond);
        pthread_mutex_destroy(&pool->idle_mutex);
        pool->worker_count = 0u;
    }
}

/*
 * Register an active worker before entering the work loop.  Returns `false`
 * if the pool has already reached quiescence or failed, in which case the
 * caller should exit immediately without touching pool queues.
 *
 * Exit contract: once this returns `true`, the worker is counted in
 * `entered_workers` and must participate in `cetta_fair_work_pool_next_or_wait`
 * until `next_or_wait` returns `NULL`, OR call `cetta_fair_work_pool_fail`
 * before exiting early; exiting silently without failing would leave
 * `sleeping_workers < entered_workers` and prevent quiescence detection.
 */
static inline bool cetta_fair_work_pool_worker_enter(CettaFairWorkPool *pool) {
    pthread_mutex_lock(&pool->idle_mutex);
    if (pool->work_done) {
        pthread_mutex_unlock(&pool->idle_mutex);
        return false;
    }
    pool->entered_workers++;
    pthread_mutex_unlock(&pool->idle_mutex);
    return true;
}

static inline bool cetta_fair_work_pool_is_done(const CettaFairWorkPool *pool) {
    return atomic_load_explicit(&pool->work_done_flag, memory_order_acquire);
}

static inline bool cetta_fair_work_pool_is_done_relaxed(
    const CettaFairWorkPool *pool) {
    return atomic_load_explicit(&pool->work_done_flag, memory_order_relaxed);
}

static inline bool cetta_fair_work_pool_failed(const CettaFairWorkPool *pool) {
    return atomic_load_explicit(&pool->failed, memory_order_acquire);
}

static inline void cetta_fair_work_pool_fail(CettaFairWorkPool *pool) {
    pthread_mutex_lock(&pool->idle_mutex);
    atomic_store_explicit(&pool->failed, true, memory_order_release);
    pool->work_done = true;
    atomic_store_explicit(&pool->work_done_flag, true, memory_order_release);
    pthread_cond_broadcast(&pool->idle_cond);
    pthread_mutex_unlock(&pool->idle_mutex);
}

/* Coordinator-side round-robin seed before any worker enters the pool. */
static inline bool cetta_fair_work_pool_seed(CettaFairWorkPool *pool,
                                             void *task) {
    uint32_t idx = pool->seed_cursor++ % pool->worker_count;
    return cetta_fair_work_queue_push(&pool->workers[idx].queue, task);
}

/* Worker-side push with Dekker-ordered wakeup check. */
static inline bool cetta_fair_work_pool_enqueue(CettaFairWorkPool *pool,
                                                uint32_t worker_index,
                                                void *task) {
    if (!cetta_fair_work_queue_push(&pool->workers[worker_index].queue, task))
        return false;
    if (__builtin_expect(
            atomic_load_explicit(&pool->sleeping_hint,
                                 memory_order_seq_cst) > 0u, 0)) {
        pthread_mutex_lock(&pool->idle_mutex);
        if (pool->sleeping_workers > 0u)
            pthread_cond_signal(&pool->idle_cond);
        pthread_mutex_unlock(&pool->idle_mutex);
    }
    return true;
}

static inline bool cetta_fair_work_pool_try_spend_budget(
    CettaFairWorkPool *pool, uint32_t worker_index) {
    CettaFairWorkWorker *w = &pool->workers[worker_index];
    if (__builtin_expect(w->budget_local > 0u, 1)) {
        w->budget_local--;
        w->steps_taken++;
        return true;
    }
    uint64_t reserve =
        (uint64_t)pool->worker_count * (uint64_t)pool->lease_chunk;
    uint32_t old = atomic_load_explicit(&pool->budget, memory_order_relaxed);
    while (old != 0u) {
        uint32_t take = (uint64_t)old > reserve ? pool->lease_chunk : 1u;
        if (atomic_compare_exchange_weak_explicit(
                &pool->budget, &old, old - take,
                memory_order_acq_rel, memory_order_relaxed)) {
            w->budget_local = take - 1u;
            w->steps_taken++;
            return true;
        }
    }
    atomic_store_explicit(&pool->budget_starved, true, memory_order_release);
    return false;
}

static inline void cetta_fair_work_pool_refund_budget(CettaFairWorkPool *pool,
                                                      uint32_t worker_index) {
    CettaFairWorkWorker *w = &pool->workers[worker_index];
    w->budget_local++;
    w->steps_taken--;
}

static inline void cetta_fair_work_pool_flush_budget(CettaFairWorkPool *pool,
                                                     uint32_t worker_index) {
    CettaFairWorkWorker *w = &pool->workers[worker_index];
    if (w->budget_local > 0u) {
        atomic_fetch_add_explicit(&pool->budget, w->budget_local,
                                  memory_order_acq_rel);
        w->budget_local = 0u;
    }
}

/*
 * Obtain the next ready task for `worker_index`, stealing across all
 * `worker_count` queues when locally empty, or parking under `idle_mutex`
 * until work arrives, revival runs, or global quiescence / failure terminates
 * the pool.
 *
 * Returns a non-NULL task while active, or NULL when finished (`*out_ok` is
 * `true` on clean quiescence and `false` uniformly across every worker if the
 * pool failed via `cetta_fair_work_pool_fail` or a `revive_fn` error).
 */
static inline void *cetta_fair_work_pool_next_or_wait(
    CettaFairWorkPool *pool, uint32_t worker_index,
    CettaFairWorkReviveFn revive_fn, void *user, bool *out_ok) {
    CettaFairWorkWorker *w = &pool->workers[worker_index];
    uint32_t nworkers = pool->worker_count;
    if (out_ok) *out_ok = true;

    for (;;) {
        if (cetta_fair_work_pool_is_done(pool)) {
            if (out_ok) *out_ok = !cetta_fair_work_pool_failed(pool);
            return NULL;
        }

        void *task = cetta_fair_work_queue_pop_fifo(&w->queue);
        if (task) return task;

        if (nworkers > 1u) {
            for (uint32_t attempt = 0u; attempt < 2u && !task; attempt++) {
                bool any_abort = false;
                for (uint32_t k = 0u; k < nworkers; k++) {
                    uint32_t victim = (w->steal_cursor + k) % nworkers;
                    if (victim == worker_index) continue;
                    bool aborted = false;
                    task = cetta_fair_work_queue_steal(
                        &pool->workers[victim].queue, &aborted);
                    if (task) {
                        w->steal_cursor = victim;
                        return task;
                    }
                    any_abort = any_abort || aborted;
                }
                if (!any_abort) break;
            }
        }

        cetta_fair_work_pool_flush_budget(pool, worker_index);

        pthread_mutex_lock(&pool->idle_mutex);
        if (pool->work_done) {
            bool failed =
                atomic_load_explicit(&pool->failed, memory_order_acquire);
            pthread_mutex_unlock(&pool->idle_mutex);
            if (out_ok) *out_ok = !failed;
            return NULL;
        }
        pool->sleeping_workers++;
        atomic_store_explicit(&pool->sleeping_hint, pool->sleeping_workers,
                              memory_order_seq_cst);

        bool found_work = false;
        for (uint32_t i = 0u; i < nworkers; i++) {
            if (cetta_fair_work_queue_nonempty(&pool->workers[i].queue)) {
                found_work = true;
                break;
            }
        }
        if (found_work) {
            pool->sleeping_workers--;
            atomic_store_explicit(&pool->sleeping_hint, pool->sleeping_workers,
                                  memory_order_seq_cst);
            pthread_mutex_unlock(&pool->idle_mutex);
            continue;
        }

        if (pool->sleeping_workers == pool->entered_workers) {
            uint32_t remaining = atomic_load_explicit(&pool->budget,
                                                      memory_order_acquire);
            if (revive_fn &&
                atomic_load_explicit(&pool->budget_starved,
                                     memory_order_acquire) &&
                remaining > 0u) {
                bool revived = false;
                bool more_remaining = false;
                bool revive_ok = revive_fn(pool, worker_index, remaining,
                                           &revived, &more_remaining, user);
                if (!revive_ok) {
                    atomic_store_explicit(&pool->failed, true,
                                          memory_order_release);
                    pool->work_done = true;
                    atomic_store_explicit(&pool->work_done_flag, true,
                                          memory_order_release);
                    pthread_cond_broadcast(&pool->idle_cond);
                    pthread_mutex_unlock(&pool->idle_mutex);
                    if (out_ok) *out_ok = false;
                    return NULL;
                }
                atomic_store_explicit(&pool->budget_starved, more_remaining,
                                      memory_order_release);
                if (revived) {
                    pool->sleeping_workers--;
                    atomic_store_explicit(&pool->sleeping_hint,
                                          pool->sleeping_workers,
                                          memory_order_seq_cst);
                    pthread_cond_broadcast(&pool->idle_cond);
                    pthread_mutex_unlock(&pool->idle_mutex);
                    continue;
                }
            }
            bool failed =
                atomic_load_explicit(&pool->failed, memory_order_acquire);
            pool->work_done = true;
            atomic_store_explicit(&pool->work_done_flag, true,
                                  memory_order_release);
            pthread_cond_broadcast(&pool->idle_cond);
            pthread_mutex_unlock(&pool->idle_mutex);
            if (out_ok) *out_ok = !failed;
            return NULL;
        }

        pthread_cond_wait(&pool->idle_cond, &pool->idle_mutex);
        pool->sleeping_workers--;
        atomic_store_explicit(&pool->sleeping_hint, pool->sleeping_workers,
                              memory_order_seq_cst);
        bool done = pool->work_done;
        bool failed = done &&
            atomic_load_explicit(&pool->failed, memory_order_acquire);
        pthread_mutex_unlock(&pool->idle_mutex);
        if (done) {
            if (out_ok) *out_ok = !failed;
            return NULL;
        }
    }
}

static inline uint32_t cetta_fair_work_pool_total_steps(
    const CettaFairWorkPool *pool) {
    uint32_t total = 0u;
    for (uint32_t i = 0u; i < pool->worker_count; i++)
        total += pool->workers[i].steps_taken;
    return total;
}

#endif /* CETTA_FAIR_WORK_POOL_H */
