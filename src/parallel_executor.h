#ifndef CETTA_PARALLEL_EXECUTOR_H
#define CETTA_PARALLEL_EXECUTOR_H

#include <stdbool.h>
#include <stdint.h>
#include <pthread.h>
#include <time.h>

#include "atom.h"
#include "parser.h"

typedef struct CettaParallelTaskNode CettaParallelTaskNode;
struct CettaParallelTaskNode {
    void *task;
    /* The task's name supply: the pusher's next push when it was pushed,
       or the supply the pusher placed it at, so its names depend on the
       tasks and the program, never on which worker runs it
       (name_supply.h).  The node holds its block until a worker takes
       it. */
    CettaNameSupply names;
    CettaParallelTaskNode *next;
};

typedef struct {
    pthread_mutex_t mutex;
    pthread_cond_t cond;
    CettaParallelTaskNode *head;
    CettaParallelTaskNode *tail;
    /* Nodes taken off the queue, kept for the next pushes under the queue's
       lock and freed with the queue, so a task costs no allocation once
       the queue has been as long, and every node is freed by the thread
       that frees the queue. */
    CettaParallelTaskNode *spare;
    uint32_t queued;
    uint32_t active;    /* tasks in hand */
    uint32_t away;      /* of those who have one, how many wait for something
                           outside the work */
    uint32_t idle;      /* workers that wait here for a task */
    uint32_t workers;   /* how many have been called, where a task calls one */
    /* The queue takes and gives no more tasks: it was closed once idle,
       cancelled, or failed. */
    bool stopped;
    /* Closing an idle queue and cancelling it have distinct receipts. */
    bool cancelled;
} CettaParallelReadyQueue;

#include "runtime_names.h"
#include "stats.h"

typedef struct CettaParallelWorker CettaParallelWorker;
typedef struct CettaParallelExecutor CettaParallelExecutor;

typedef bool (*CettaParallelTaskFn)(CettaParallelWorker *worker, void *task,
                                    void *user);
typedef void (*CettaParallelWorkerHookFn)(CettaParallelWorker *worker,
                                          void *user);

typedef struct {
    uint32_t thread_count;       /* how many work at once */
    size_t stack_size_bytes;
    bool prefer_persistent_workers;
    /* The first task that succeeds ends the run.  A task that never returns
       must not keep the others waiting, so a race may have workers of its
       own even inside a worker (cetta_parallel_race_admitted). */
    bool race;
    /* The thread that runs the executor is its first worker, and a further one,
       always a persistent one, comes when a task finds none free; where no
       thread is to be had, the first does all the work.  Otherwise all are
       called at once, and that thread waits for them. */
    bool caller_works;
    /* With caller_works: how many workers there may be in all, for one that
       waits for something outside the work lets another work meanwhile
       (cetta_parallel_worker_away); 0 is as many as work at once. */
    uint32_t worker_limit;
    void *user;
    CettaParallelTaskFn task_fn;
    CettaParallelWorkerHookFn worker_enter;
    CettaParallelWorkerHookFn worker_leave;
    bool (*interrupt)(void *user);
    /* Called, when the executor is freed, for each task still queued, which
       will never run (a run that failed or was cancelled); optional. */
    void (*task_discard)(void *task, void *user);
    const char *worker_failure_message;
} CettaParallelExecutorConfig;

struct CettaParallelWorker {
    CettaParallelExecutor *executor;
    Arena arena;
    bool has_arena;
    uint32_t index;
    /* When the thread that runs the executor asks the host next. */
    struct timespec asks;
    /* The latest clocks of the supplies that ended on this worker. */
    uint64_t ending_clocks[CETTA_NAME_KIND_COUNT];
};

struct CettaParallelExecutor {
    struct CettaNativeMemory *memory;
    CettaNameContext names;
    /* How the thread that made the executor reads text. */
    ParserSettings reader;
    /* The name supply of the thread that made the executor, its place then
       (its block, held, its share and its pushes), and the latest clocks of
       the supplies that ended on that thread since.  Its pushes, or its
       spawn, hand on parts of it; when the executor is freed every task's
       supply has ended, so the place comes back whole and the clocks go on
       from the latest any task reached: the pieces of a share joined again
       are that share. */
    CettaNameSupply *coordinator;
    CettaNameSupply coordinator_place;
    uint64_t ending_clocks[CETTA_NAME_KIND_COUNT];
    uint64_t *coordinator_ending_clocks;
    bool coordinator_held;
    /* Whether the coordinator spawned its tasks (cetta_parallel_executor_
       spawn_begin), handing its share over to them, and its clocks then. */
    bool coordinator_spawned;
    uint64_t spawned_clocks[CETTA_NAME_KIND_COUNT];
    CettaRuntimeStatsOwner *stats;
    CettaParallelExecutorConfig config;
    CettaParallelReadyQueue queue;
    pthread_mutex_t error_mutex;
    pthread_mutex_t completion_mutex;
    pthread_cond_t completion_cond;
    char error[256];
    pthread_t *threads;
    /* The places of its workers, each made when its worker is called. */
    CettaParallelWorker **workers;
    uint32_t places;
    uint32_t thread_count, worker_count;
    /* The next executor whose workers the pool's threads may be, and whether they
       may be this one's.  Of its workers, how many are called and how many have
       come (all under the pool's lock), and how many of those have left. */
    CettaParallelExecutor *next;
    bool pooled;
    uint32_t called;
    uint32_t come;
    uint32_t completed_workers;
    bool run_started;
    /* A race made inside a worker: its workers count against the bound on
       such workers until the executor is freed. */
    bool nested;
    /* Published under completion_mutex on successful async admission.
       Cleared by the coordinator after all the threads have joined. */
    bool joining;
};

/* Make an executor on the calling thread, its coordinator, whose name
   supply it forks for the tasks the thread pushes.  Executors one thread
   makes are freed in the reverse order. Only coordinators outside a
   worker episode may initialize or run executors, and a worker a race.
   Any other work a worker enqueues on its current executor, or evaluates
   as a nested operation locally.
   Refused initialization acquires no resources and needs no free. */
bool cetta_parallel_executor_init(CettaParallelExecutor *executor,
                                  const CettaParallelExecutorConfig *config);
/* Whether a race of THREAD_COUNT workers may be made on this thread now:
   outside a worker always; inside one while the workers of all such races
   in the process stay within a fixed bound.  A caller asks before it copies
   what the tasks need; making the executor decides. */
bool cetta_parallel_race_admitted(uint32_t thread_count);

/* Free an executor on the thread that made it: queued tasks that never ran
   are discarded, and the coordinator's supply gets its place back, at the
   latest clocks its tasks reached. */
void cetta_parallel_executor_free(CettaParallelExecutor *executor);
/* Queue TASK as the next push of the calling thread's name supply: the
   task draws from the part of the thread's pool its push count gives
   (name_supply.h), and the thread draws from the half of its share it
   kept. */
bool cetta_parallel_executor_push(CettaParallelExecutor *executor, void *task);
/* Queue TASK before all that wait: it helps with something that has begun, and
   draws no names. */
bool cetta_parallel_executor_push_first(CettaParallelExecutor *executor, void *task);
/* Queue TASK to draw from *NAMES, which the queue takes over, ending it
   when it refuses the task: for a client that places its tasks itself (the
   rho executor places a spawned component and a COMM's continuation by the
   supplies of the tasks they come from). */
bool cetta_parallel_executor_push_supply(CettaParallelExecutor *executor,
                                         void *task, CettaNameSupply *names);
/* A spawn of a known number of tasks from the coordinator's supply. */
typedef struct {
    CettaNameSupplyPieces pieces;
    uint32_t left;   /* the pieces not yet taken */
} CettaParallelSpawn;
/* Begin a spawn of COUNT tasks from the coordinator's supply, on the thread
   that made the executor: task i draws from its balanced piece of the
   coordinator's share (name_supply.h) at its clocks, within
   ceil(log2 COUNT) halvings of it.  The coordinator hands its share over
   to the pieces and draws nothing from it until the executor is freed (a
   name drawn meanwhile is one of a fresh block), when the pieces join back
   into the whole share at the latest clocks its tasks reached. */
void cetta_parallel_executor_spawn_begin(CettaParallelExecutor *executor,
                                         CettaParallelSpawn *spawn,
                                         uint32_t count);
/* Queue TASK to draw from SPAWN's next piece; false, ending the piece,
   when the queue refuses it. */
bool cetta_parallel_executor_spawn_push(CettaParallelExecutor *executor,
                                        CettaParallelSpawn *spawn, void *task);
/* End the pieces of SPAWN that no task took. */
void cetta_parallel_executor_spawn_end(CettaParallelSpawn *spawn);
bool cetta_parallel_executor_run(CettaParallelExecutor *executor);
/* A coordinator can keep doing independent work while its queued
 * tasks run. start uses a one-shot group outside a worker episode and
 * requires caller_works to be false. All workers are admitted
 * before any task starts. On refusal none runs. A successful start
 * must be paired with join on the coordinator before reading results.
 * Task payloads and shared state require their own synchronization. */
bool cetta_parallel_executor_start(CettaParallelExecutor *executor);
bool cetta_parallel_executor_join(CettaParallelExecutor *executor);
void cetta_parallel_executor_cancel(CettaParallelExecutor *executor);
void cetta_parallel_executor_fail(CettaParallelExecutor *executor,
                                  const char *fmt, ...);
const char *cetta_parallel_executor_error(const CettaParallelExecutor *executor);
bool cetta_parallel_executor_failed(const CettaParallelExecutor *executor);

/* Final process-level shutdown. A busy refusal leaves admission unchanged.
 * Success closes admission and joins all idle persistent workers, including
 * their thread-local destructors. One-shot and nested episodes count as live
 * until their workers have joined. Repeated successful shutdown is harmless;
 * no new episode is admitted afterward. The caller still owns its contexts. */
bool cetta_parallel_executor_shutdown(void);
/* As above, with an additional final-admission gate. The gate runs only once
 * no episode is live, under the admission mutex, before worker admission is
 * closed. It must not call the executor or run finalizers: it may atomically
 * seal another owner's admission, or refuse without changing that owner.
 * Joining and thread-exit callbacks run after this mutex is released. A join
 * failure retains Closing; another call retries the remaining joins. */
typedef bool (*CettaParallelShutdownGate)(void *context);
bool cetta_parallel_executor_shutdown_if(CettaParallelShutdownGate gate,
                                         void *context);

Arena *cetta_parallel_worker_arena(CettaParallelWorker *worker);
uint32_t cetta_parallel_worker_index(const CettaParallelWorker *worker);
/* Whether the calling thread is running a parallel worker's episode, and the
   worker it is. */
bool cetta_parallel_worker_active(void);
CettaParallelWorker *cetta_parallel_worker_current(void);
/* How many more could work beside WORKER now. */
uint32_t cetta_parallel_worker_hands_free(CettaParallelWorker *worker);
/* WORKER, in the middle of its task, waits for something outside the work, or for
   others who work, and another works in its place; from BACK on it goes on with
   its task at once, so that there may be one more at work than there should be
   until one of them has done its task.  Between the two it holds nothing that
   another may wait for. */
void cetta_parallel_worker_away(CettaParallelWorker *worker);
void cetta_parallel_worker_back(CettaParallelWorker *worker);
/* WORKER, away, waits until it may have been told of CONDITION: it asks again
   itself.  MUTEX is held, and let go while it waits. */
void cetta_parallel_worker_wait(CettaParallelWorker *worker,
                                pthread_cond_t *condition, pthread_mutex_t *mutex);
CettaParallelExecutor *cetta_parallel_worker_executor(
    const CettaParallelWorker *worker);

#endif /* CETTA_PARALLEL_EXECUTOR_H */
