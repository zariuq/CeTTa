/*
 * parallel_executor.c — the shared worker-pool substrate for threaded
 * reduction.  One episode owns its ready queue, task payloads, scratch
 * arenas, cancellation state, and completion receipt.  Operating-system
 * workers may persist across completed episodes; their entry and leave hooks
 * still bracket every episode independently.  An episode has a place for each
 * of its workers, which whoever is free takes when it is called, or a new thread
 * where nobody is; a place that nobody has taken when the work is done is taken
 * back, so nobody waits for a thread that has yet to wake.  Any number of
 * episodes share these threads. A worker may add tasks to its group, or
 * run a bounded nested race on separate threads.
 *
 * Workers may push follow-up tasks while running, and an episode queue closes
 * itself when it is empty with no task in flight.  The first failure is
 * recorded and wakes every episode worker.  run() waits for all participating
 * workers before the coordinator reads any task result.  Both rho executors
 * and Hyperpose are clients.
 */

#include "parallel_executor.h"
#include "stats.h"
#include "native_memory.h"

#include <pthread.h>
#include <assert.h>
#include <limits.h>
#include <stdarg.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define PARALLEL_WORKER_ARENA_RESERVE (4u * ARENA_BLOCK_SIZE)
#define PERSISTENT_WORKER_STACK_BYTES (16u * 1024u * 1024u)

typedef struct { CettaRuntimeStatsOwner *previous; } ParallelStatsScope;
static void parallel_stats_restore(ParallelStatsScope *scope) {
    cetta_runtime_stats_owner_exchange(scope->previous);
}

typedef struct {
    pthread_mutex_t mutex;
    pthread_cond_t condition;
    pthread_t *threads;
    uint32_t thread_count;
    uint32_t thread_capacity;
    /* The episodes whose places its threads may take, the places that wait for
       one, and the threads that have none, who are never fewer. */
    CettaParallelExecutor *episodes;
    uint32_t wanted;
    uint32_t free;
    bool stopping;
} CettaPersistentWorkerPool;

static CettaPersistentWorkerPool g_persistent_worker_pool = {
    .mutex = PTHREAD_MUTEX_INITIALIZER,
    .condition = PTHREAD_COND_INITIALIZER,
};
static pthread_once_t g_persistent_worker_pool_atexit_once =
    PTHREAD_ONCE_INIT;
/* The worker this thread is in the middle of an episode. */
static _Thread_local CettaParallelWorker *g_parallel_worker;
/* The workers of races made inside workers. */
#define PARALLEL_NESTED_WORKER_LIMIT 256u
static _Atomic uint32_t g_parallel_nested_workers;
static pthread_mutex_t g_parallel_lifecycle_mutex = PTHREAD_MUTEX_INITIALIZER;
static uint64_t g_parallel_live_episodes;
static bool g_parallel_admission_closed;
static bool g_parallel_joining;
static bool g_parallel_joined;

static bool parallel_episode_enter(void) {
    pthread_mutex_lock(&g_parallel_lifecycle_mutex);
    bool admitted = !g_parallel_admission_closed &&
                    g_parallel_live_episodes != UINT64_MAX;
    if (admitted) g_parallel_live_episodes++;
    pthread_mutex_unlock(&g_parallel_lifecycle_mutex);
    return admitted;
}

static void parallel_episode_leave(void) {
    pthread_mutex_lock(&g_parallel_lifecycle_mutex);
    assert(g_parallel_live_episodes > 0u);
    g_parallel_live_episodes--;
    pthread_mutex_unlock(&g_parallel_lifecycle_mutex);
}

static void parallel_ready_queue_init(CettaParallelReadyQueue *queue) {
    pthread_mutex_init(&queue->mutex, NULL);
    pthread_cond_init(&queue->cond, NULL);
    queue->head = NULL;
    queue->tail = NULL;
    queue->spare = NULL;
    queue->queued = 0;
    queue->active = 0;
    queue->away = 0;
    queue->idle = 0;
    queue->workers = 0;
    queue->stopped = false;
    queue->cancelled = false;
}

static void parallel_ready_queue_free(CettaParallelReadyQueue *queue,
                                      void (*discard)(void *, void *),
                                      void *user) {
    CettaParallelTaskNode *node = queue->head;
    while (node) {
        CettaParallelTaskNode *next = node->next;
        /* A task that never ran ends here, and so does its supply. */
        if (discard)
            discard(node->task, user);
        cetta_name_supply_dispose(&node->names);
        free(node);
        node = next;
    }
    for (node = queue->spare; node;) {
        CettaParallelTaskNode *next = node->next;
        free(node);
        node = next;
    }
    pthread_cond_destroy(&queue->cond);
    pthread_mutex_destroy(&queue->mutex);
    queue->head = NULL;
    queue->tail = NULL;
    queue->spare = NULL;
}

static bool persistent_worker_pool_call(CettaParallelExecutor *executor);

/* A task waits that one more worker could do now, who is then to be called (the
   queue's lock is held). */
static bool parallel_ready_queue_calls(CettaParallelExecutor *executor) {
    CettaParallelReadyQueue *queue = &executor->queue;
    if (!queue->workers || queue->stopped || queue->queued <= queue->idle ||
        queue->workers - queue->away >= executor->thread_count ||
        queue->workers >= executor->worker_count)
        return false;
    queue->workers++;
    return true;
}

static void parallel_executor_call_worker(CettaParallelExecutor *executor) {
    if (persistent_worker_pool_call(executor))
        return;
    /* No thread is to be had: those who are there do the work. */
    pthread_mutex_lock(&executor->queue.mutex);
    executor->queue.workers--;
    pthread_mutex_unlock(&executor->queue.mutex);
}

/* Queue TASK, FIRST or last, with a supply: NAMES, which the queue takes over,
   or, when NAMES is NULL, the next push of the calling thread's supply, made
   here under the lock so that it goes straight into the node and the thread
   pushes nothing when the queue refuses the task. */
static inline __attribute__((always_inline)) bool parallel_ready_queue_push(
    CettaParallelExecutor *executor, void *task, const CettaNameSupply *names,
    bool first) {
    CettaParallelReadyQueue *queue = &executor->queue;
    pthread_mutex_lock(&queue->mutex);
    if (queue->stopped) {
        pthread_mutex_unlock(&queue->mutex);
        return false;
    }
    CettaParallelTaskNode *node = queue->spare;
    if (node) {
        queue->spare = node->next;
    } else {
        node = cetta_malloc(sizeof(CettaParallelTaskNode));
        if (!node) {
            pthread_mutex_unlock(&queue->mutex);
            return false;
        }
    }
    node->task = task;
    if (names)
        node->names = *names;
    else
        cetta_name_supply_push_into(cetta_name_supply_current(), &node->names);
    node->next = first ? queue->head : NULL;
    if (first || !queue->tail) {
        queue->head = node;
    } else {
        queue->tail->next = node;
    }
    if (!node->next)
        queue->tail = node;
    queue->queued++;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PARALLEL_QUEUE_PUSH);
    cetta_runtime_stats_update_max(
        CETTA_RUNTIME_COUNTER_PARALLEL_QUEUE_DEPTH_PEAK, queue->queued);
    bool calls = parallel_ready_queue_calls(executor);
    pthread_cond_signal(&queue->cond);
    pthread_mutex_unlock(&queue->mutex);
    if (calls)
        parallel_executor_call_worker(executor);
    return true;
}

static void parallel_ready_queue_cancel(CettaParallelReadyQueue *queue) {
    pthread_mutex_lock(&queue->mutex);
    queue->cancelled = true;
    queue->stopped = true;
    pthread_cond_broadcast(&queue->cond);
    pthread_mutex_unlock(&queue->mutex);
}

/* The host is asked again in a moment whether to go on. */
static struct timespec parallel_in_a_moment(void) {
    struct timespec then;
    timespec_get(&then, TIME_UTC);
    then.tv_nsec += 20000000L;
    if (then.tv_nsec >= 1000000000L) { then.tv_nsec -= 1000000000L; then.tv_sec++; }
    return then;
}

/* Whether a task waits that somebody may begin: others do, or as many as work at
   once are at work already. */
static bool parallel_ready_queue_gives(const CettaParallelExecutor *executor) {
    const CettaParallelReadyQueue *queue = &executor->queue;
    return queue->head && queue->active - queue->away < executor->thread_count;
}

/* Nobody else asks the host whether to go on where the thread that would is a
   worker. */
static bool parallel_worker_asks(const CettaParallelWorker *worker) {
    const CettaParallelExecutorConfig *config = &worker->executor->config;
    return config->caller_works && worker->index == 0u && config->interrupt;
}

/* The next task for WORKER, once there is one; NULL when the work is done. */
static void *parallel_ready_queue_pop(CettaParallelWorker *worker,
                                      CettaNameSupply *names) {
    CettaParallelExecutor *executor = worker->executor;
    CettaParallelReadyQueue *queue = &executor->queue;
    CettaParallelTaskNode *node;
    void *task;

    pthread_mutex_lock(&queue->mutex);
    while (!queue->stopped && !parallel_ready_queue_gives(executor)) {
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PARALLEL_QUEUE_WAIT);
        queue->idle++;
        cetta_parallel_worker_wait(worker, &queue->cond, &queue->mutex);
        queue->idle--;
    }
    if (queue->stopped) {
        pthread_mutex_unlock(&queue->mutex);
        return NULL;
    }
    node = queue->head;
    queue->head = node->next;
    if (!queue->head) queue->tail = NULL;
    if (queue->queued > 0) queue->queued--;
    queue->active++;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PARALLEL_QUEUE_POP);
    cetta_runtime_stats_update_max(
        CETTA_RUNTIME_COUNTER_PARALLEL_QUEUE_ACTIVE_PEAK, queue->active);
    task = node->task;
    *names = node->names;
    node->next = queue->spare;
    queue->spare = node;
    pthread_mutex_unlock(&queue->mutex);
    return task;
}

void cetta_parallel_worker_wait(CettaParallelWorker *worker,
                                pthread_cond_t *condition, pthread_mutex_t *mutex) {
    if (!parallel_worker_asks(worker)) {
        pthread_cond_wait(condition, mutex);
        return;
    }
    CettaParallelExecutor *executor = worker->executor;
    if (pthread_cond_timedwait(condition, mutex, &worker->asks) == 0)
        return;
    /* Host callbacks run without executor locks. */
    pthread_mutex_unlock(mutex);
    if (executor->config.interrupt(executor->config.user))
        parallel_ready_queue_cancel(&executor->queue);
    worker->asks = parallel_in_a_moment();
    pthread_mutex_lock(mutex);
}

uint32_t cetta_parallel_worker_hands_free(CettaParallelWorker *worker) {
    CettaParallelExecutor *executor = worker->executor;
    CettaParallelReadyQueue *queue = &executor->queue;
    pthread_mutex_lock(&queue->mutex);
    uint32_t work = queue->active - queue->away;
    bool stopped = queue->stopped;
    pthread_mutex_unlock(&queue->mutex);
    return stopped || work >= executor->thread_count ? 0u
        : executor->thread_count - work;
}

void cetta_parallel_worker_away(CettaParallelWorker *worker) {
    CettaParallelExecutor *executor = worker->executor;
    CettaParallelReadyQueue *queue = &executor->queue;
    pthread_mutex_lock(&queue->mutex);
    queue->away++;
    bool calls = parallel_ready_queue_calls(executor);
    if (queue->head)
        pthread_cond_signal(&queue->cond);
    pthread_mutex_unlock(&queue->mutex);
    if (calls)
        parallel_executor_call_worker(executor);
}

void cetta_parallel_worker_back(CettaParallelWorker *worker) {
    CettaParallelReadyQueue *queue = &worker->executor->queue;
    pthread_mutex_lock(&queue->mutex);
    assert(queue->away > 0u);
    queue->away--;
    pthread_mutex_unlock(&queue->mutex);
}

static void parallel_ready_queue_task_done(CettaParallelReadyQueue *queue) {
    pthread_mutex_lock(&queue->mutex);
    if (queue->active > 0) queue->active--;
    if (!queue->head && queue->active == 0) {
        queue->stopped = true;
        pthread_cond_broadcast(&queue->cond);
    }
    pthread_mutex_unlock(&queue->mutex);
}

static bool parallel_ready_queue_stopped(CettaParallelReadyQueue *queue) {
    pthread_mutex_lock(&queue->mutex);
    bool stopped = queue->stopped;
    pthread_mutex_unlock(&queue->mutex);
    return stopped;
}

static void parallel_ready_queue_fail(CettaParallelReadyQueue *queue) {
    pthread_mutex_lock(&queue->mutex);
    queue->stopped = true;
    pthread_cond_broadcast(&queue->cond);
    pthread_mutex_unlock(&queue->mutex);
}

static void parallel_ready_queue_close_if_idle(
        CettaParallelReadyQueue *queue) {
    pthread_mutex_lock(&queue->mutex);
    if (!queue->head && queue->active == 0u) {
        queue->stopped = true;
        pthread_cond_broadcast(&queue->cond);
    }
    pthread_mutex_unlock(&queue->mutex);
}

/* The coordinator is the thread that makes the executor.  Its supply's
   place -- its block, its share and its pushes -- is kept, and the clocks of
   the supplies that end on its thread go to the executor, until the
   executor is freed. */
static void parallel_executor_coordinator_hold(CettaParallelExecutor *executor) {
    CettaNameSupply *coordinator = cetta_name_supply_current();
    executor->coordinator = coordinator;
    executor->coordinator_place = cetta_name_supply_copy(coordinator);
    executor->coordinator_ending_clocks =
        cetta_name_supply_ending_clocks_install(executor->ending_clocks);
    executor->coordinator_held = true;
}

/* Every task's supply has ended: the coordinator's pushes handed on parts
   of its share, and the parts are all back, so it has its place again (the
   join of the pieces of a share is the share), at the latest clocks any of
   its tasks reached, so that nothing drawn meanwhile is drawn again. */
static void parallel_executor_coordinator_give_back(
    CettaParallelExecutor *executor) {
    if (!executor->coordinator_held)
        return;
    if (executor->workers)
        for (uint32_t i = 0; i < executor->come; i++)
            for (unsigned kind = 0u; kind < CETTA_NAME_KIND_COUNT; kind++)
                if (executor->workers[i]->ending_clocks[kind] >
                    executor->ending_clocks[kind])
                    executor->ending_clocks[kind] =
                        executor->workers[i]->ending_clocks[kind];
    CettaNameSupply *coordinator = executor->coordinator;
    const CettaNameSupply *place = &executor->coordinator_place;
    CettaNameBlock *left = coordinator->block;
    if (place->block == &cetta_name_block_unplaced) {
        cetta_name_supply_init_unplaced(coordinator);
    } else {
        coordinator->block = place->block;
        coordinator->share = place->share;
        coordinator->pushed = place->pushed;
        coordinator->pushes = place->pushes;
        /* A coordinator that spawned drew nothing from its share since,
           and goes on from the clocks it spawned at. */
        if (executor->coordinator_spawned)
            for (unsigned kind = 0u; kind < CETTA_NAME_KIND_COUNT; kind++)
                coordinator->drawn[kind] = executor->spawned_clocks[kind];
        for (unsigned kind = 0u; kind < CETTA_NAME_KIND_COUNT; kind++)
            if (executor->ending_clocks[kind] > coordinator->drawn[kind])
                coordinator->drawn[kind] = executor->ending_clocks[kind];
    }
    if (left)
        cetta_name_block_release(left);
    cetta_name_supply_ending_clocks_install(executor->coordinator_ending_clocks);
    executor->coordinator_held = false;
}

static bool parallel_nested_workers_take(uint32_t count) {
    uint32_t held = atomic_load_explicit(&g_parallel_nested_workers,
                                         memory_order_relaxed);
    do {
        if (count > PARALLEL_NESTED_WORKER_LIMIT - held)
            return false;
    } while (!atomic_compare_exchange_weak_explicit(
        &g_parallel_nested_workers, &held, held + count,
        memory_order_relaxed, memory_order_relaxed));
    return true;
}

bool cetta_parallel_race_admitted(uint32_t thread_count) {
    return !cetta_parallel_worker_active() ||
        thread_count <= PARALLEL_NESTED_WORKER_LIMIT -
            atomic_load_explicit(&g_parallel_nested_workers,
                                 memory_order_relaxed);
}

static bool parallel_worker_arena_init(CettaParallelWorker *worker) {
    arena_init(&worker->arena);
    worker->has_arena = true;
    arena_reserve(&worker->arena, PARALLEL_WORKER_ARENA_RESERVE);
    if (cetta_native_memory_failed && cetta_native_memory_failed())
        return false;
    arena_set_hashcons(&worker->arena, NULL);
    arena_set_runtime_kind(&worker->arena, CETTA_ARENA_RUNTIME_KIND_SCRATCH);
    return true;
}

/* EXECUTOR has places for COUNT workers. */
static bool parallel_executor_places(CettaParallelExecutor *executor, uint32_t count) {
    for (; executor->places < count; executor->places++) {
        CettaParallelWorker *worker = calloc(1, sizeof(*worker));
        if (!worker)
            return false;
        worker->executor = executor;
        worker->index = executor->places;
        executor->workers[executor->places] = worker;
    }
    return true;
}

bool cetta_parallel_executor_init(CettaParallelExecutor *executor,
                                  const CettaParallelExecutorConfig *config) {
    if (!executor || !config || !config->task_fn || !config->thread_count)
        return false;
    /* A worker owns one running task. It may push further tasks onto
       its queue, but cannot turn that grant into another set of workers.
       A race is the exception: run in turn, a first task that never
       returns would hide the answer of a later one. */
    bool nested = cetta_parallel_worker_active();
    if (nested && !(config->race &&
                    parallel_nested_workers_take(config->thread_count))) {
        if (config->prefer_persistent_workers)
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_PARALLEL_PERSISTENT_NESTED_DECLINE);
        return false;
    }
    memset(executor, 0, sizeof(*executor));
    executor->nested = nested;
    parallel_executor_coordinator_hold(executor);
    executor->memory = cetta_native_memory_current ? cetta_native_memory_current() : NULL;
    executor->names = cetta_name_context_current();
    executor->reader = parser_settings_current();
    executor->stats = cetta_runtime_stats_owner_current();
    executor->config = *config;
    /* Nested races always use a one-shot group, even when the caller
       ordinarily participates in the persistent team. */
    if (nested)
        executor->config.caller_works = false;
    executor->thread_count = config->thread_count;
    executor->worker_count =
        executor->config.caller_works && config->worker_limit > config->thread_count
            ? config->worker_limit : config->thread_count;
    parallel_ready_queue_init(&executor->queue);
    pthread_mutex_init(&executor->error_mutex, NULL);
    pthread_mutex_init(&executor->completion_mutex, NULL);
    pthread_cond_init(&executor->completion_cond, NULL);
    executor->workers = calloc(executor->worker_count, sizeof(*executor->workers));
    bool ready = executor->workers &&
        parallel_executor_places(executor, executor->config.caller_works
            ? 1u : executor->thread_count);
    if (!executor->config.caller_works) {
        /* All are to come. */
        executor->threads =
            cetta_malloc(sizeof(pthread_t) * executor->thread_count);
        ready = ready && executor->threads;
        for (uint32_t i = 0; ready && i < executor->thread_count; i++)
            ready = parallel_worker_arena_init(executor->workers[i]);
    }
    if (!ready)
        cetta_parallel_executor_free(executor);
    return ready;
}

/* The next of EXECUTOR's workers takes its place. */
static CettaParallelWorker *parallel_executor_place(CettaParallelExecutor *executor) {
    return executor->workers[executor->come++];
}

void cetta_parallel_executor_free(CettaParallelExecutor *executor) {
    if (!executor) return;
    if (executor->joining) {
        cetta_parallel_executor_cancel(executor);
        (void)cetta_parallel_executor_join(executor);
    }
    __attribute__((cleanup(parallel_stats_restore))) ParallelStatsScope stats = {
        cetta_runtime_stats_owner_exchange(executor->stats)};
    parallel_ready_queue_free(&executor->queue, executor->config.task_discard,
                              executor->config.user);
    parallel_executor_coordinator_give_back(executor);
    for (uint32_t i = 0; i < executor->places; i++) {
        if (executor->workers[i]->has_arena)
            arena_free(&executor->workers[i]->arena);
        free(executor->workers[i]);
    }
    free(executor->workers);
    free(executor->threads);
    if (executor->nested) {
        atomic_fetch_sub_explicit(&g_parallel_nested_workers,
                                  executor->config.thread_count,
                                  memory_order_relaxed);
        executor->nested = false;
    }
    pthread_cond_destroy(&executor->completion_cond);
    pthread_mutex_destroy(&executor->completion_mutex);
    pthread_mutex_destroy(&executor->error_mutex);
    executor->workers = NULL;
    executor->threads = NULL;
    executor->thread_count = executor->worker_count = 0;
    executor->places = executor->come = 0;
    executor->completed_workers = 0;
    executor->run_started = false;
}

bool cetta_parallel_executor_push(CettaParallelExecutor *executor, void *task) {
    if (!executor || !task) return false;
    /* The pusher owns its supply: the queue's lock only orders the node. */
    return parallel_ready_queue_push(executor, task, NULL, false);
}

bool cetta_parallel_executor_push_first(CettaParallelExecutor *executor, void *task) {
    CettaNameSupply none;
    cetta_name_supply_init_unplaced(&none);
    if (executor && task && parallel_ready_queue_push(executor, task, &none, true))
        return true;
    cetta_name_supply_dispose(&none);
    return false;
}

bool cetta_parallel_executor_push_supply(CettaParallelExecutor *executor,
                                         void *task, CettaNameSupply *names) {
    if (executor && task &&
        parallel_ready_queue_push(executor, task, names, false))
        return true;
    cetta_name_supply_dispose(names);
    return false;
}

void cetta_parallel_executor_spawn_begin(CettaParallelExecutor *executor,
                                         CettaParallelSpawn *spawn,
                                         uint32_t count) {
    CettaNameSupply *coordinator = executor->coordinator;
    cetta_name_supply_pieces_begin(&spawn->pieces, coordinator, count);
    spawn->left = count;
    /* The share is the pieces' now: the coordinator holds none until the
       executor gives its place back. */
    if (!executor->coordinator_spawned) {
        for (unsigned kind = 0u; kind < CETTA_NAME_KIND_COUNT; kind++)
            executor->spawned_clocks[kind] = coordinator->drawn[kind];
        executor->coordinator_spawned = true;
    }
    CettaNameBlock *block = coordinator->block;
    cetta_name_supply_init_unplaced(coordinator);
    if (block)
        cetta_name_block_release(block);
}

bool cetta_parallel_executor_spawn_push(CettaParallelExecutor *executor,
                                        CettaParallelSpawn *spawn, void *task) {
    if (spawn->left == 0u)
        return false;
    spawn->left--;
    CettaNameSupply piece = cetta_name_supply_pieces_next(&spawn->pieces);
    return cetta_parallel_executor_push_supply(executor, task, &piece);
}

void cetta_parallel_executor_spawn_end(CettaParallelSpawn *spawn) {
    cetta_name_supply_pieces_end(&spawn->pieces);
    spawn->left = 0u;
}

void cetta_parallel_executor_cancel(CettaParallelExecutor *executor) {
    if (!executor) return;
    parallel_ready_queue_cancel(&executor->queue);
}

void cetta_parallel_executor_fail(CettaParallelExecutor *executor,
                                  const char *fmt, ...) {
    va_list ap;
    if (!executor) return;
    pthread_mutex_lock(&executor->error_mutex);
    if (!executor->error[0]) {
        va_start(ap, fmt);
        vsnprintf(executor->error, sizeof(executor->error), fmt, ap);
        va_end(ap);
    }
    pthread_mutex_unlock(&executor->error_mutex);
    parallel_ready_queue_fail(&executor->queue);
}

const char *cetta_parallel_executor_error(const CettaParallelExecutor *executor) {
    if (!executor || !executor->error[0]) return NULL;
    return executor->error;
}

bool cetta_parallel_executor_failed(const CettaParallelExecutor *executor) {
    if (!executor) return true;
    return executor->error[0] != '\0';
}

static void parallel_worker_run_episode(CettaParallelWorker *worker) {
    CettaParallelExecutor *executor = worker->executor;
    CettaNativeMemoryScope memory = {0};
    if (cetta_native_memory_enter) cetta_native_memory_enter(&memory, executor->memory);
    CettaNameContext previous_names = cetta_name_context_current();
    cetta_name_context_install(&executor->names);
    ParserSettings previous_reader = parser_settings_current();
    parser_settings_install(&executor->reader);
    CettaRuntimeStatsOwner *previous_stats = cetta_runtime_stats_owner_exchange(executor->stats);

    CettaParallelWorker *previous_worker = g_parallel_worker;
    g_parallel_worker = worker;
    /* Each name a task draws comes from the supply of the task.  Between
       tasks the worker has a supply of its own, outside the split tree, in
       which nothing is drawn.  The clocks of the supplies that end here are
       the worker's, handed to the coordinator when the executor ends. */
    CettaNameSupply between_tasks;
    cetta_name_supply_init_unplaced(&between_tasks);
    CettaNameSupply *previous_supply =
        cetta_name_supply_install(&between_tasks);
    uint64_t *previous_clocks =
        cetta_name_supply_ending_clocks_install(worker->ending_clocks);
    if (executor->config.worker_enter) {
        executor->config.worker_enter(worker, executor->config.user);
    }
    for (;;) {
        CettaNameSupply task_names = {0};
        void *task = parallel_ready_queue_pop(worker, &task_names);
        bool ok;
        if (!task) break;
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PARALLEL_WORKER_TASK);
        cetta_name_supply_install(&task_names);
        ok = executor->config.task_fn(worker, task, executor->config.user);
        cetta_name_supply_install(&between_tasks);
        cetta_name_supply_dispose(&task_names);
        if (!ok) {
            const char *message = executor->config.worker_failure_message
                ? executor->config.worker_failure_message
                : "parallel worker failed";
            cetta_parallel_executor_fail(executor, "%s", message);
        }
        parallel_ready_queue_task_done(&executor->queue);
    }
    if (executor->config.worker_leave) {
        executor->config.worker_leave(worker, executor->config.user);
    }
    cetta_name_supply_install(previous_supply);
    cetta_name_supply_dispose(&between_tasks);
    cetta_name_supply_ending_clocks_install(previous_clocks);
    g_parallel_worker = previous_worker;
    cetta_runtime_stats_owner_exchange(previous_stats);
    parser_settings_install(&previous_reader);
    cetta_name_context_install(&previous_names);
    if (cetta_native_memory_leave) cetta_native_memory_leave(&memory);
}

/* A worker of EXECUTOR has left, and touches nothing of it any more. */
static void parallel_worker_left(CettaParallelExecutor *executor) {
    pthread_mutex_lock(&executor->completion_mutex);
    executor->completed_workers++;
    pthread_cond_broadcast(&executor->completion_cond);
    pthread_mutex_unlock(&executor->completion_mutex);
}

/* The work is done: nobody comes any more.  How many have come. */
static uint32_t persistent_worker_pool_take_back(CettaParallelExecutor *executor) {
    CettaPersistentWorkerPool *pool = &g_persistent_worker_pool;
    pthread_mutex_lock(&pool->mutex);
    CettaParallelExecutor **link = &pool->episodes;
    while (*link != executor)
        link = &(*link)->next;
    *link = executor->next;
    executor->pooled = false;
    uint32_t come = executor->come;
    pool->wanted -= executor->called - come;
    executor->called = come;
    pthread_mutex_unlock(&pool->mutex);
    return come;
}

/* COUNT workers have left, or, of those the pool was asked for, all who came
   until the work was done. */
static void parallel_wait_for_workers(CettaParallelExecutor *executor,
                                      uint32_t count, bool pooled) {
    pthread_mutex_lock(&executor->completion_mutex);
    for (;;) {
        if (pooled && parallel_ready_queue_stopped(&executor->queue)) {
            count = persistent_worker_pool_take_back(executor);
            pooled = false;
        }
        if (!pooled && executor->completed_workers >= count)
            break;
        if (!executor->config.interrupt) {
            pthread_cond_wait(&executor->completion_cond, &executor->completion_mutex);
            continue;
        }
        struct timespec asks = parallel_in_a_moment();
        pthread_cond_timedwait(&executor->completion_cond, &executor->completion_mutex,
                               &asks);
        /* Host callbacks run without executor locks. */
        pthread_mutex_unlock(&executor->completion_mutex);
        if (executor->config.interrupt(executor->config.user))
            cetta_parallel_executor_cancel(executor);
        pthread_mutex_lock(&executor->completion_mutex);
    }
    pthread_mutex_unlock(&executor->completion_mutex);
}

static void *parallel_one_shot_worker_main(void *arg) {
    CettaParallelWorker *worker = arg;
    parallel_worker_run_episode(worker);
    parallel_worker_left(worker->executor);
    return NULL;
}

static void persistent_worker_pool_shutdown(void);

static void persistent_worker_pool_register_shutdown(void) {
    (void)atexit(persistent_worker_pool_shutdown);
}

/* A place that waits for a thread; NULL while none does (the pool's lock is
   held). */
static CettaParallelWorker *persistent_worker_pool_place(
        CettaPersistentWorkerPool *pool) {
    if (!pool->wanted)
        return NULL;
    CettaParallelExecutor *executor = pool->episodes;
    while (executor->come == executor->called)
        executor = executor->next;
    pool->wanted--;
    pool->free--;
    return parallel_executor_place(executor);
}

static void *persistent_worker_pool_main(void *unused) {
    CettaPersistentWorkerPool *pool = &g_persistent_worker_pool;
    (void)unused;

    for (;;) {
        CettaParallelWorker *place = NULL;
        pthread_mutex_lock(&pool->mutex);
        while (!pool->stopping && !(place = persistent_worker_pool_place(pool)))
            pthread_cond_wait(&pool->condition, &pool->mutex);
        pthread_mutex_unlock(&pool->mutex);
        if (!place)
            break;
        CettaParallelExecutor *executor = place->executor;
        parallel_worker_run_episode(place);
        /* Free before anyone who waits for the end can call again. */
        pthread_mutex_lock(&pool->mutex);
        pool->free++;
        pthread_mutex_unlock(&pool->mutex);
        parallel_worker_left(executor);
    }
    return NULL;
}

/* One thread more, which has no place yet (the pool's lock is held). */
static bool persistent_worker_pool_grow(CettaPersistentWorkerPool *pool) {
    if (pool->thread_count == pool->thread_capacity) {
        uint32_t capacity = pool->thread_capacity ? 2u * pool->thread_capacity : 4u;
        pthread_t *threads = capacity > pool->thread_capacity
            ? cetta_realloc(pool->threads, sizeof(*threads) * (size_t)capacity)
            : NULL;
        if (!threads)
            return false;
        pool->threads = threads;
        pool->thread_capacity = capacity;
    }
    pthread_attr_t attr;
    if (pthread_attr_init(&attr) != 0)
        return false;
    bool made =
        pthread_attr_setstacksize(&attr, (size_t)PERSISTENT_WORKER_STACK_BYTES) == 0 &&
        pthread_create(&pool->threads[pool->thread_count], &attr,
                       persistent_worker_pool_main, NULL) == 0;
    pthread_attr_destroy(&attr);
    if (!made)
        return false;
    pool->thread_count++;
    pool->free++;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PARALLEL_PERSISTENT_THREAD_START);
    return true;
}

/* Call COUNT more workers to EXECUTOR (the pool's lock is held): all, or none
   where there are not threads enough or the work is done. */
static bool persistent_worker_pool_ask(CettaPersistentWorkerPool *pool,
                                       CettaParallelExecutor *executor,
                                       uint32_t count) {
    if (!executor->pooled || pool->stopping ||
        !parallel_executor_places(executor, executor->called + count))
        return false;
    while (pool->free - pool->wanted < count)
        if (!persistent_worker_pool_grow(pool))
            return false;
    executor->called += count;
    pool->wanted += count;
    for (uint32_t i = 0u; i < count; i++)
        pthread_cond_signal(&pool->condition);
    return true;
}

static bool persistent_worker_pool_call(CettaParallelExecutor *executor) {
    CettaPersistentWorkerPool *pool = &g_persistent_worker_pool;
    pthread_mutex_lock(&pool->mutex);
    bool comes = persistent_worker_pool_ask(pool, executor, 1u);
    pthread_mutex_unlock(&pool->mutex);
    return comes;
}

/* Run EXECUTOR on the pool's threads; false where they are not to be had, which a
   thread that works itself does not need. */
static bool persistent_worker_pool_run(CettaParallelExecutor *executor) {
    CettaPersistentWorkerPool *pool = &g_persistent_worker_pool;
    CettaParallelReadyQueue *queue = &executor->queue;
    CettaParallelWorker *caller = NULL;
    uint32_t count = executor->thread_count;

    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PARALLEL_PERSISTENT_EPISODE_ATTEMPT);
    pthread_once(&g_persistent_worker_pool_atexit_once,
                 persistent_worker_pool_register_shutdown);
    pthread_mutex_lock(&pool->mutex);
    executor->next = pool->episodes;
    pool->episodes = executor;
    executor->pooled = true;
    if (executor->config.caller_works) {
        executor->called = 1u;
        caller = parallel_executor_place(executor);
        /* The others come as there is work for them. */
        pthread_mutex_lock(&queue->mutex);
        if (queue->queued < count)
            count = queue->queued ? queue->queued : 1u;
        queue->workers = count--;
        pthread_mutex_unlock(&queue->mutex);
    }
    uint32_t threads = pool->thread_count;
    bool come = persistent_worker_pool_ask(pool, executor, count);
    bool reused = threads == pool->thread_count;
    pthread_mutex_unlock(&pool->mutex);
    if (!come && !caller) {
        (void)persistent_worker_pool_take_back(executor);
        return false;
    }
    if (!come) {
        pthread_mutex_lock(&queue->mutex);
        queue->workers -= count;
        pthread_mutex_unlock(&queue->mutex);
    }

    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PARALLEL_PERSISTENT_EPISODE_COMMIT);
    if (reused) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PARALLEL_PERSISTENT_EPISODE_REUSE);
    }
    if (caller) {
        parallel_worker_run_episode(caller);
        parallel_worker_left(executor);
    }
    parallel_wait_for_workers(executor, 0u, true);
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PARALLEL_PERSISTENT_EPISODE_COMPLETE);
    return true;
}

static bool persistent_worker_pool_join(void) {
    CettaPersistentWorkerPool *pool = &g_persistent_worker_pool;

    /* system:exit may run inside a participating worker.  Process-exit
     * cleanup must not wait for that worker's coordinator (or try to join
     * the calling worker).  An idle pool is joined normally; an active
     * episode is reclaimed by process termination. */
    pthread_mutex_lock(&pool->mutex);
    bool idle = !pool->episodes;
    if (idle) {
        pool->stopping = true;
        pthread_cond_broadcast(&pool->condition);
    }
    pthread_mutex_unlock(&pool->mutex);
    if (!idle)
        return false;
    /* Those that cannot be joined stay at the front, for another try. */
    for (uint32_t i = pool->thread_count; i-- > 0u;)
        if (pthread_join(pool->threads[i], NULL) == 0)
            pool->threads[i] = pool->threads[--pool->thread_count];
    if (pool->thread_count)
        return false;
    free(pool->threads);
    pool->threads = NULL;
    pool->thread_capacity = 0u;
    pool->free = 0u;
    return true;
}

bool cetta_parallel_executor_shutdown_if(CettaParallelShutdownGate gate,
                                         void *context) {
    pthread_mutex_lock(&g_parallel_lifecycle_mutex);
    if (g_parallel_live_episodes || g_parallel_joining) {
        pthread_mutex_unlock(&g_parallel_lifecycle_mutex);
        return false;
    }
    if (gate && !gate(context)) {
        pthread_mutex_unlock(&g_parallel_lifecycle_mutex);
        return false;
    }
    if (g_parallel_joined) {
        pthread_mutex_unlock(&g_parallel_lifecycle_mutex);
        return true;
    }
    /* Closing and the live-episode test share the admission lock. Release
     * it before joining: thread-exit callbacks may ask for admission, which
     * must refuse rather than wait on the thread being joined. */
    g_parallel_admission_closed = true;
    g_parallel_joining = true;
    pthread_mutex_unlock(&g_parallel_lifecycle_mutex);
    bool joined = persistent_worker_pool_join();
    pthread_mutex_lock(&g_parallel_lifecycle_mutex);
    g_parallel_joining = false;
    g_parallel_joined = joined;
    pthread_mutex_unlock(&g_parallel_lifecycle_mutex);
    return joined;
}

bool cetta_parallel_executor_shutdown(void) {
    return cetta_parallel_executor_shutdown_if(NULL, NULL);
}

static void persistent_worker_pool_shutdown(void) {
    (void)cetta_parallel_executor_shutdown();
}

/* An asynchronous task can be waiting for its coordinator to publish
 * work. On partial launch failure the coordinator cannot yet do that.
 * Keep the new workers behind the admission decision until all exist. */
static void *parallel_admitted_worker_main(void *arg) {
    CettaParallelWorker *worker = arg;
    CettaParallelExecutor *executor = worker->executor;
    pthread_mutex_lock(&executor->completion_mutex);
    bool admitted = executor->joining;
    pthread_mutex_unlock(&executor->completion_mutex);
    return admitted ? parallel_one_shot_worker_main(worker) : NULL;
}

static bool parallel_join_one_shot(CettaParallelExecutor *executor, bool admitted) {
    const uint32_t started = executor->come;
    bool ok = true;
    if (admitted)
        parallel_wait_for_workers(executor, started, false);
    for (uint32_t i = 0; i < started; i++) {
        if (pthread_join(executor->threads[i], NULL) != 0) {
            cetta_parallel_executor_fail(executor,
                                         "could not join parallel worker thread");
            ok = false;
        }
    }
    return ok && !cetta_parallel_executor_failed(executor);
}

static bool parallel_launch(CettaParallelExecutor *executor, bool asynchronous) {
    bool ok = true;
    pthread_attr_t attr;
    pthread_attr_t *attrp = NULL;
    bool attr_initialized = false;

    if (executor->config.stack_size_bytes > 0) {
        size_t stack_size = executor->config.stack_size_bytes;
#ifdef PTHREAD_STACK_MIN
        if (stack_size < (size_t)PTHREAD_STACK_MIN)
            stack_size = (size_t)PTHREAD_STACK_MIN;
#endif
        if (pthread_attr_init(&attr) != 0) {
            cetta_parallel_executor_fail(
                executor, "could not configure parallel worker stack");
            ok = false;
        } else {
            attr_initialized = true;
        }
        if (ok && pthread_attr_setstacksize(&attr, stack_size) != 0) {
            cetta_parallel_executor_fail(
                executor, "could not configure parallel worker stack");
            ok = false;
        }
        if (ok) {
            attrp = &attr;
        }
    }
    if (asynchronous)
        pthread_mutex_lock(&executor->completion_mutex);
    for (uint32_t i = 0u; ok && i < executor->thread_count; i++) {
        if (pthread_create(&executor->threads[i], attrp,
                           asynchronous ? parallel_admitted_worker_main
                                        : parallel_one_shot_worker_main,
                           parallel_executor_place(executor)) != 0) {
            executor->come--;
            /* Only a synchronous group may drain the queue short-handed. */
            if (!asynchronous && executor->come > 0u)
                break;
            cetta_parallel_executor_fail(executor,
                                         "could not start parallel worker thread");
            ok = false;
            break;
        }
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PARALLEL_ONE_SHOT_THREAD_START);
    }

    if (attr_initialized)
        pthread_attr_destroy(&attr);
    if (asynchronous) {
        executor->joining = ok;
        pthread_mutex_unlock(&executor->completion_mutex);
        if (ok)
            return true;
    }
    return parallel_join_one_shot(executor, !asynchronous) && ok;
}

bool cetta_parallel_executor_start(CettaParallelExecutor *executor) {
    if (!executor || !executor->threads || executor->run_started ||
        cetta_parallel_worker_active() || !parallel_episode_enter())
        return false;
    __attribute__((cleanup(parallel_stats_restore))) ParallelStatsScope stats = {
        cetta_runtime_stats_owner_exchange(executor->stats)};
    executor->run_started = true;
    parallel_ready_queue_close_if_idle(&executor->queue);
    if (parallel_launch(executor, true))
        return true;  /* join releases this episode after all workers leave. */
    parallel_episode_leave();
    return false;
}

bool cetta_parallel_executor_join(CettaParallelExecutor *executor) {
    if (!executor || !executor->joining || cetta_parallel_worker_active())
        return false;
    __attribute__((cleanup(parallel_stats_restore))) ParallelStatsScope stats = {
        cetta_runtime_stats_owner_exchange(executor->stats)};
    bool ok = parallel_join_one_shot(executor, true);
    executor->joining = false;
    parallel_episode_leave();
    return ok;
}

bool cetta_parallel_executor_run(CettaParallelExecutor *executor) {
    if (!executor || !executor->workers || executor->run_started ||
        (cetta_parallel_worker_active() && !executor->nested)) {
        return false;
    }
    if (!parallel_episode_enter()) return false;
    __attribute__((cleanup(parallel_stats_restore))) ParallelStatsScope stats = {
        cetta_runtime_stats_owner_exchange(executor->stats)};
    executor->run_started = true;
    parallel_ready_queue_close_if_idle(&executor->queue);

    const CettaParallelExecutorConfig *config = &executor->config;
    bool done = false;
    if ((config->caller_works || config->prefer_persistent_workers) && !executor->nested) {
        done = (config->caller_works || config->stack_size_bytes <=
                   (size_t)PERSISTENT_WORKER_STACK_BYTES) &&
            persistent_worker_pool_run(executor);
        if (!done)
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_PARALLEL_PERSISTENT_CAPACITY_DECLINE);
    }
    bool ok = done ? !cetta_parallel_executor_failed(executor)
                   : parallel_launch(executor, false);
    parallel_episode_leave();
    return ok;
}

Arena *cetta_parallel_worker_arena(CettaParallelWorker *worker) {
    if (!worker)
        return NULL;
    if (!worker->has_arena)
        (void)parallel_worker_arena_init(worker);
    return &worker->arena;
}

uint32_t cetta_parallel_worker_index(const CettaParallelWorker *worker) {
    return worker ? worker->index : 0u;
}

bool cetta_parallel_worker_active(void) {
    return g_parallel_worker != NULL;
}

CettaParallelWorker *cetta_parallel_worker_current(void) {
    return g_parallel_worker;
}

CettaParallelExecutor *cetta_parallel_worker_executor(
    const CettaParallelWorker *worker) {
    return worker ? worker->executor : NULL;
}
