/* cetta_mam_parallel_prefix.h - reusable read-only-prefix parallel wave pool.
 *
 * Executes waves of N independent checking/analysis jobs over frozen read-only
 * prefix slabs using persistent POSIX worker threads + the calling thread:
 *   - Worker threads stay parked across waves (one thread spawn per session).
 *   - Each worker runs worker_init() on its own OS thread so per-thread stack
 *     boundaries and scratch arenas bind accurately to the worker thread.
 *   - Dynamic monotonic work stealing via atomic next_job balances heavy vs
 *     light jobs while guaranteeing exact earliest-index failure determinism:
 *     when any job F fails, workers stop claiming indices >= F and finish all
 *     in-flight jobs < F, returning min { k < N | job(k) == false } or SIZE_MAX.
 */
#ifndef CETTA_MAM_PARALLEL_PREFIX_H
#define CETTA_MAM_PARALLEL_PREFIX_H

#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

typedef bool (*CettaMamWorkerInitFn)(uint32_t worker_id, void *shared_ctx, void **out_worker_ctx);
typedef void (*CettaMamWorkerFiniFn)(uint32_t worker_id, void *shared_ctx, void *worker_ctx);
typedef bool (*CettaMamWaveJobFn)(void *worker_ctx, void *wave_ctx, size_t job_idx);

typedef struct CettaMamParallelPool CettaMamParallelPool;

typedef struct {
    CettaMamParallelPool *pool;
    uint32_t              worker_id;
    pthread_t             thread;
    void                 *worker_ctx;
    bool                  init_ok;
    bool                  started;
} CettaMamParallelWorker;

struct CettaMamParallelPool {
    uint32_t               num_threads;  /* total workers including caller (worker 0) */
    void                  *shared_ctx;
    CettaMamWorkerInitFn   worker_init;
    CettaMamWorkerFiniFn   worker_fini;
    CettaMamParallelWorker *workers;     /* [0 .. num_threads-1]; [0] is caller */

    pthread_mutex_t        mu;
    pthread_cond_t         cv_start;
    pthread_cond_t         cv_done;
    bool                   shutdown;
    uint64_t               wave_gen;
    uint32_t               active_bg;
    uint32_t               ready_bg;

    /* Current wave state (immutable during wave execution) */
    size_t                 wave_count;
    void                  *wave_ctx;
    CettaMamWaveJobFn      wave_fn;
    _Atomic size_t         next_job;
    _Atomic size_t         first_fail;
};

static inline void cetta_mam_parallel_run_loop(CettaMamParallelPool *p, void *wctx) {
    size_t n = p->wave_count;
    CettaMamWaveJobFn fn = p->wave_fn;
    void *wave_ctx = p->wave_ctx;
    for (;;) {
        size_t stop = atomic_load_explicit(&p->first_fail, memory_order_acquire);
        size_t idx = atomic_fetch_add_explicit(&p->next_job, 1u, memory_order_relaxed);
        if (idx >= n || idx >= stop) break;
        if (!fn(wctx, wave_ctx, idx)) {
            size_t cur = atomic_load_explicit(&p->first_fail, memory_order_relaxed);
            while (idx < cur &&
                   !atomic_compare_exchange_weak_explicit(
                       &p->first_fail, &cur, idx,
                       memory_order_release, memory_order_relaxed)) {
            }
            break;
        }
    }
}

static inline void *cetta_mam_parallel_worker_main(void *arg) {
    CettaMamParallelWorker *w = (CettaMamParallelWorker *)arg;
    CettaMamParallelPool *p = w->pool;

    bool ok = true;
    if (p->worker_init) ok = p->worker_init(w->worker_id, p->shared_ctx, &w->worker_ctx);
    w->init_ok = ok;

    pthread_mutex_lock(&p->mu);
    ++p->ready_bg;
    pthread_cond_broadcast(&p->cv_done);
    uint64_t seen_gen = p->wave_gen;
    while (!p->shutdown) {
        while (!p->shutdown && p->wave_gen == seen_gen)
            pthread_cond_wait(&p->cv_start, &p->mu);
        if (p->shutdown) break;
        seen_gen = p->wave_gen;
        pthread_mutex_unlock(&p->mu);

        if (w->init_ok) cetta_mam_parallel_run_loop(p, w->worker_ctx);

        pthread_mutex_lock(&p->mu);
        if (--p->active_bg == 0u) pthread_cond_signal(&p->cv_done);
    }
    pthread_mutex_unlock(&p->mu);

    if (p->worker_fini && w->worker_ctx) {
        p->worker_fini(w->worker_id, p->shared_ctx, w->worker_ctx);
        w->worker_ctx = NULL;
    }
    return NULL;
}

static inline CettaMamParallelPool *cetta_mam_parallel_pool_create(
        uint32_t num_threads, size_t worker_stack_bytes, void *shared_ctx,
        CettaMamWorkerInitFn worker_init, CettaMamWorkerFiniFn worker_fini) {
    if (num_threads < 2u) return NULL;
    CettaMamParallelPool *p = (CettaMamParallelPool *)calloc(1u, sizeof(*p));
    if (!p) return NULL;
    p->workers = (CettaMamParallelWorker *)calloc(num_threads, sizeof(*p->workers));
    if (!p->workers) { free(p); return NULL; }
    p->num_threads = num_threads;
    p->shared_ctx = shared_ctx;
    p->worker_init = worker_init;
    p->worker_fini = worker_fini;
    pthread_mutex_init(&p->mu, NULL);
    pthread_cond_init(&p->cv_start, NULL);
    pthread_cond_init(&p->cv_done, NULL);

    /* Initialize worker 0 (calling thread) */
    p->workers[0].pool = p;
    p->workers[0].worker_id = 0u;
    p->workers[0].init_ok = worker_init ? worker_init(0u, shared_ctx, &p->workers[0].worker_ctx) : true;
    if (!p->workers[0].init_ok) goto fail;

    pthread_attr_t attr;
    bool have_attr = (pthread_attr_init(&attr) == 0);
    if (have_attr && worker_stack_bytes > 0u)
        (void)pthread_attr_setstacksize(&attr, worker_stack_bytes);

    uint32_t spawned = 0u;
    for (uint32_t i = 1u; i < num_threads; ++i) {
        p->workers[i].pool = p;
        p->workers[i].worker_id = i;
        if (pthread_create(&p->workers[i].thread, have_attr ? &attr : NULL,
                           cetta_mam_parallel_worker_main, &p->workers[i]) != 0) {
            break;
        }
        p->workers[i].started = true;
        ++spawned;
    }
    if (have_attr) pthread_attr_destroy(&attr);

    if (spawned == 0u) goto fail;
    p->num_threads = spawned + 1u;

    /* Wait until all spawned background workers finish worker_init */
    pthread_mutex_lock(&p->mu);
    while (p->ready_bg < spawned) pthread_cond_wait(&p->cv_done, &p->mu);
    pthread_mutex_unlock(&p->mu);

    bool all_ok = true;
    for (uint32_t i = 1u; i <= spawned; ++i)
        if (!p->workers[i].init_ok) all_ok = false;
    if (!all_ok) goto fail;
    return p;

fail:
    pthread_mutex_lock(&p->mu);
    p->shutdown = true;
    pthread_cond_broadcast(&p->cv_start);
    pthread_mutex_unlock(&p->mu);
    for (uint32_t i = 1u; i < num_threads; ++i) {
        if (p->workers[i].started) pthread_join(p->workers[i].thread, NULL);
    }
    if (p->worker_fini && p->workers[0].worker_ctx)
        p->worker_fini(0u, p->shared_ctx, p->workers[0].worker_ctx);
    pthread_cond_destroy(&p->cv_done);
    pthread_cond_destroy(&p->cv_start);
    pthread_mutex_destroy(&p->mu);
    free(p->workers);
    free(p);
    return NULL;
}

static inline void cetta_mam_parallel_pool_destroy(CettaMamParallelPool *p) {
    if (!p) return;
    pthread_mutex_lock(&p->mu);
    p->shutdown = true;
    pthread_cond_broadcast(&p->cv_start);
    pthread_mutex_unlock(&p->mu);
    for (uint32_t i = 1u; i < p->num_threads; ++i) {
        if (p->workers[i].started) pthread_join(p->workers[i].thread, NULL);
    }
    if (p->worker_fini && p->workers[0].worker_ctx) {
        p->worker_fini(0u, p->shared_ctx, p->workers[0].worker_ctx);
        p->workers[0].worker_ctx = NULL;
    }
    pthread_cond_destroy(&p->cv_done);
    pthread_cond_destroy(&p->cv_start);
    pthread_mutex_destroy(&p->mu);
    free(p->workers);
    free(p);
}

static inline uint32_t cetta_mam_parallel_pool_size(const CettaMamParallelPool *p) {
    return p ? p->num_threads : 1u;
}

static inline void *cetta_mam_parallel_pool_worker_ctx(const CettaMamParallelPool *p, uint32_t id) {
    return (p && id < p->num_threads) ? p->workers[id].worker_ctx : NULL;
}

static inline const _Atomic size_t *cetta_mam_parallel_pool_fail_ptr(const CettaMamParallelPool *p) {
    return p ? &p->first_fail : NULL;
}

/* Executes jobs 0 .. count-1 across the pool and returns SIZE_MAX if all jobs
 * succeeded, or the exact smallest job index that returned false. */
static inline size_t cetta_mam_parallel_wave_run(
        CettaMamParallelPool *p, size_t count, void *wave_ctx, CettaMamWaveJobFn job_fn) {
    if (!p || count == 0u) return SIZE_MAX;
    p->wave_count = count;
    p->wave_ctx = wave_ctx;
    p->wave_fn = job_fn;
    atomic_store_explicit(&p->next_job, 0u, memory_order_relaxed);
    atomic_store_explicit(&p->first_fail, SIZE_MAX, memory_order_relaxed);

    pthread_mutex_lock(&p->mu);
    p->active_bg = p->num_threads - 1u;
    ++p->wave_gen;
    pthread_cond_broadcast(&p->cv_start);
    pthread_mutex_unlock(&p->mu);

    cetta_mam_parallel_run_loop(p, p->workers[0].worker_ctx);

    pthread_mutex_lock(&p->mu);
    while (p->active_bg > 0u) pthread_cond_wait(&p->cv_done, &p->mu);
    pthread_mutex_unlock(&p->mu);

    return atomic_load_explicit(&p->first_fail, memory_order_acquire);
}

#endif /* CETTA_MAM_PARALLEL_PREFIX_H */
