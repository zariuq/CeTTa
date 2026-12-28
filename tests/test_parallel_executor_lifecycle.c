#define _POSIX_C_SOURCE 200809L

#include <assert.h>
#include <errno.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#include "name_supply.h"
#include "parallel_executor.h"
#include "stats.h"

typedef struct {
    pthread_mutex_t mutex;
    pthread_cond_t condition;
    bool started;
    bool release;
    bool block;
} EpisodeGate;

typedef struct {
    EpisodeGate gate;
    atomic_uint entered;
    atomic_uint executed;
    atomic_uint left;
} Episode;

typedef struct {
    CettaParallelExecutor *executor;
    bool ok;
} RunRequest;

static pthread_key_t worker_lifetime;
static atomic_uint live_thread_states;
static unsigned shutdown_gate_calls;

static bool refuse_shutdown(void *context) {
    assert(context == &shutdown_gate_calls);
    shutdown_gate_calls++;
    return false;
}

static void worker_lifetime_end(void *value) {
    assert(value == &live_thread_states);
    atomic_fetch_sub_explicit(&live_thread_states, 1u, memory_order_relaxed);
}

static void episode_init(Episode *episode, bool block) {
    pthread_mutex_init(&episode->gate.mutex, NULL);
    pthread_cond_init(&episode->gate.condition, NULL);
    episode->gate.started = false;
    episode->gate.release = false;
    episode->gate.block = block;
    atomic_init(&episode->entered, 0u);
    atomic_init(&episode->executed, 0u);
    atomic_init(&episode->left, 0u);
}

static void episode_free(Episode *episode) {
    pthread_cond_destroy(&episode->gate.condition);
    pthread_mutex_destroy(&episode->gate.mutex);
}

static void episode_worker_enter(CettaParallelWorker *worker, void *user) {
    Episode *episode = user;
    (void)worker;
    if (!pthread_getspecific(worker_lifetime)) {
        assert(pthread_setspecific(worker_lifetime, &live_thread_states) == 0);
        atomic_fetch_add_explicit(&live_thread_states, 1u, memory_order_relaxed);
    }
    atomic_fetch_add_explicit(&episode->entered, 1u,
                              memory_order_relaxed);
}

static void episode_worker_leave(CettaParallelWorker *worker, void *user) {
    Episode *episode = user;
    (void)worker;
    atomic_fetch_add_explicit(&episode->left, 1u,
                              memory_order_relaxed);
}

static bool episode_task(CettaParallelWorker *worker, void *task,
                         void *user) {
    Episode *episode = user;
    (void)worker;
    assert(task == episode);
    assert(!cetta_parallel_executor_shutdown());
    atomic_fetch_add_explicit(&episode->executed, 1u,
                              memory_order_relaxed);

    pthread_mutex_lock(&episode->gate.mutex);
    episode->gate.started = true;
    pthread_cond_broadcast(&episode->gate.condition);
    while (episode->gate.block && !episode->gate.release) {
        pthread_cond_wait(&episode->gate.condition,
                          &episode->gate.mutex);
    }
    pthread_mutex_unlock(&episode->gate.mutex);
    return true;
}

static CettaParallelExecutorConfig episode_config(Episode *episode,
                                                   uint32_t thread_count) {
    return (CettaParallelExecutorConfig){
        .thread_count = thread_count,
        .prefer_persistent_workers = true,
        .user = episode,
        .task_fn = episode_task,
        .worker_enter = episode_worker_enter,
        .worker_leave = episode_worker_leave,
        .worker_failure_message = "lifecycle task failed",
    };
}

/* The calling thread works too, and the others come when a task finds nobody
   free. */
typedef struct {
    CettaParallelExecutor executor;
    pthread_mutex_t mutex;
    pthread_cond_t condition;
    pthread_t caller;
    unsigned entered, left, ran, ran_by_caller, met;
    unsigned depth;      /* tasks that push the next ones, */
    unsigned meets;      /* and then as many that wait for one another */
} CallerEpisode;

static void caller_worker_enter(CettaParallelWorker *worker, void *user) {
    CallerEpisode *episode = user;
    pthread_mutex_lock(&episode->mutex);
    episode->entered++;
    assert((cetta_parallel_worker_index(worker) == 0u) ==
           !!pthread_equal(pthread_self(), episode->caller));
    pthread_mutex_unlock(&episode->mutex);
}

static void caller_worker_leave(CettaParallelWorker *worker, void *user) {
    (void)worker;
    CallerEpisode *episode = user;
    pthread_mutex_lock(&episode->mutex);
    episode->left++;
    pthread_mutex_unlock(&episode->mutex);
}

static bool caller_task(CettaParallelWorker *worker, void *task, void *user) {
    CallerEpisode *episode = user;
    assert(cetta_parallel_worker_active());
    pthread_mutex_lock(&episode->mutex);
    episode->ran++;
    if (cetta_parallel_worker_index(worker) == 0u)
        episode->ran_by_caller++;
    unsigned pushes = 0u;
    bool meets = task == &episode->met;
    if (!meets && episode->depth > 0u) {
        episode->depth--;
        pushes = 1u;
    } else if (!meets) {
        pushes = episode->meets;
        task = &episode->met;
    }
    pthread_mutex_unlock(&episode->mutex);
    for (unsigned i = 0u; i < pushes; i++)
        assert(cetta_parallel_executor_push(&episode->executor, task));
    if (!meets)
        return true;
    pthread_mutex_lock(&episode->mutex);
    if (++episode->met == episode->meets)
        pthread_cond_broadcast(&episode->condition);
    while (episode->met < episode->meets)
        pthread_cond_wait(&episode->condition, &episode->mutex);
    pthread_mutex_unlock(&episode->mutex);
    return true;
}

static void test_caller_works(uint32_t threads, unsigned depth, unsigned meets) {
    CallerEpisode episode = {.depth = depth, .meets = meets,
                             .caller = pthread_self()};
    pthread_mutex_init(&episode.mutex, NULL);
    pthread_cond_init(&episode.condition, NULL);
    CettaParallelExecutorConfig config = {
        .thread_count = threads, .caller_works = true,
        .user = &episode, .task_fn = caller_task,
        .worker_enter = caller_worker_enter, .worker_leave = caller_worker_leave,
    };
    assert(cetta_parallel_executor_init(&episode.executor, &config));
    assert(cetta_parallel_executor_push(&episode.executor, &episode.depth));
    assert(cetta_parallel_executor_run(&episode.executor));
    cetta_parallel_executor_free(&episode.executor);
    assert(!cetta_parallel_worker_active());
    assert(episode.ran == depth + 1u + meets && episode.met == meets);
    assert(episode.entered == episode.left && episode.entered >= 1u &&
           episode.entered <= threads);
    /* One task needs nobody else.  Tasks that wait for one another need as many
       workers as they are. */
    if (depth + meets == 0u)
        assert(episode.entered == 1u && episode.ran_by_caller == 1u);
    assert(episode.entered >= meets);
    pthread_cond_destroy(&episode.condition);
    pthread_mutex_destroy(&episode.mutex);
}

/* Several threads run their episodes on the same pool at once, each with a
   supply of names of its own, as an embedding engine has. */
static void *run_beside_others(void *unused) {
    (void)unused;
    CettaNameSupply names;
    cetta_name_supply_init_root(&names);
    CettaNameSupply *previous = cetta_name_supply_install(&names);
    for (unsigned i = 0u; i < 40u; i++)
        test_caller_works(4u, i % 7u, 4u);
    cetta_name_supply_install(previous);
    cetta_name_supply_dispose(&names);
    return NULL;
}

static void test_episodes_beside_one_another(void) {
    pthread_t threads[3];
    for (unsigned i = 0u; i < 3u; i++)
        assert(pthread_create(&threads[i], NULL, run_beside_others, NULL) == 0);
    for (unsigned i = 0u; i < 3u; i++)
        assert(pthread_join(threads[i], NULL) == 0);
    puts("PASS: episodes of several threads share the pool");
}

/* Workers that wait for something else, and those who work meanwhile. */
typedef struct {
    CettaParallelExecutor executor;
    pthread_mutex_t mutex;
    pthread_cond_t condition;
    uint32_t threads;
    unsigned meets;      /* so many wait for one another, away */
    unsigned entered, met, ran, begun, most;
    unsigned order[4];
    unsigned asked;
    bool told, interrupted;
} AwayEpisode;

static void away_worker_enter(CettaParallelWorker *worker, void *user) {
    AwayEpisode *episode = user;
    assert(cetta_parallel_worker_current() == worker);
    pthread_mutex_lock(&episode->mutex);
    episode->entered++;
    pthread_mutex_unlock(&episode->mutex);
}

static void away_run(AwayEpisode *episode, CettaParallelTaskFn task,
                     bool (*interrupt)(void *), uint32_t threads, uint32_t limit,
                     unsigned tasks, unsigned meets) {
    *episode = (AwayEpisode){.threads = threads, .meets = meets};
    pthread_mutex_init(&episode->mutex, NULL);
    pthread_cond_init(&episode->condition, NULL);
    CettaParallelExecutorConfig config = {
        .thread_count = threads, .worker_limit = limit, .caller_works = true,
        .user = episode, .task_fn = task, .interrupt = interrupt,
        .worker_enter = away_worker_enter,
    };
    assert(cetta_parallel_executor_init(&episode->executor, &config));
    for (unsigned i = 0u; i < tasks; i++)
        assert(cetta_parallel_executor_push(&episode->executor, episode));
    assert(cetta_parallel_executor_run(&episode->executor));
    assert(episode->interrupted == episode->executor.queue.cancelled);
    cetta_parallel_executor_free(&episode->executor);
    assert(episode->entered >= 1u && episode->entered <= (limit ? limit : threads));
    pthread_cond_destroy(&episode->condition);
    pthread_mutex_destroy(&episode->mutex);
}

/* More tasks wait for one another than may work at once. */
static bool meet_away(CettaParallelWorker *worker, void *task, void *user) {
    AwayEpisode *episode = user;
    (void)task;
    pthread_mutex_lock(&episode->mutex);
    episode->ran++;
    if (++episode->begun > episode->most)
        episode->most = episode->begun;
    pthread_mutex_unlock(&episode->mutex);
    /* As many as may work do so by now, where there is work. */
    struct timespec pause = {.tv_nsec = 200000L};
    (void)nanosleep(&pause, NULL);
    pthread_mutex_lock(&episode->mutex);
    episode->begun--;
    pthread_mutex_unlock(&episode->mutex);
    cetta_parallel_worker_away(worker);
    pthread_mutex_lock(&episode->mutex);
    if (++episode->met == episode->meets)
        pthread_cond_broadcast(&episode->condition);
    while (episode->met < episode->meets)
        cetta_parallel_worker_wait(worker, &episode->condition, &episode->mutex);
    pthread_mutex_unlock(&episode->mutex);
    cetta_parallel_worker_back(worker);
    return true;
}

/* One that waits for the task it has pushed, before or after it steps aside. */
static bool wait_for_pushed(CettaParallelWorker *worker, void *task, void *user) {
    AwayEpisode *episode = user;
    pthread_mutex_lock(&episode->mutex);
    unsigned ran = episode->ran++;
    pthread_mutex_unlock(&episode->mutex);
    if (task == &episode->told) {
        pthread_mutex_lock(&episode->mutex);
        episode->told = true;
        pthread_cond_broadcast(&episode->condition);
        pthread_mutex_unlock(&episode->mutex);
        return true;
    }
    if (episode->meets)
        assert(cetta_parallel_executor_push(&episode->executor, &episode->told));
    cetta_parallel_worker_away(worker);
    if (!episode->meets)
        assert(cetta_parallel_executor_push(&episode->executor, &episode->told));
    assert(ran == 0u);
    pthread_mutex_lock(&episode->mutex);
    while (!episode->told)
        cetta_parallel_worker_wait(worker, &episode->condition, &episode->mutex);
    pthread_mutex_unlock(&episode->mutex);
    cetta_parallel_worker_back(worker);
    return true;
}

/* What helps with something begun comes first, and draws no names. */
static bool run_in_order(CettaParallelWorker *worker, void *task, void *user) {
    AwayEpisode *episode = user;
    assert(cetta_parallel_worker_hands_free(worker) == 0u);
    if (task == episode) {
        unsigned *order = episode->order;
        assert(cetta_parallel_executor_push(&episode->executor, &order[1]));
        assert(cetta_parallel_executor_push(&episode->executor, &order[2]));
        assert(cetta_parallel_executor_push_first(&episode->executor, &order[3]));
        return true;
    }
    *(unsigned *)task = ++episode->ran;
    bool placed = cetta_name_supply_current()->block != &cetta_name_block_unplaced;
    assert(placed == (task != &episode->order[3]));
    return true;
}

static bool count_hands(CettaParallelWorker *worker, void *task, void *user) {
    AwayEpisode *episode = user;
    (void)task;
    pthread_mutex_lock(&episode->mutex);
    if (++episode->met == episode->meets)
        pthread_cond_broadcast(&episode->condition);
    while (episode->met < episode->meets)
        pthread_cond_wait(&episode->condition, &episode->mutex);
    /* All are at work here until each has counted. */
    uint32_t others = episode->threads - episode->meets;
    assert(cetta_parallel_worker_hands_free(worker) == others);
    cetta_parallel_worker_away(worker);
    assert(cetta_parallel_worker_hands_free(worker) == others + 1u);
    cetta_parallel_worker_back(worker);
    if (++episode->ran == episode->meets)
        pthread_cond_broadcast(&episode->condition);
    while (episode->ran < episode->meets)
        pthread_cond_wait(&episode->condition, &episode->mutex);
    pthread_mutex_unlock(&episode->mutex);
    return true;
}

/* The host is asked while the thread it called waits. */
static bool host_stops(void *user) {
    AwayEpisode *episode = user;
    pthread_mutex_lock(&episode->mutex);
    bool stops = ++episode->asked == 3u;
    episode->interrupted |= stops;
    pthread_mutex_unlock(&episode->mutex);
    return stops;
}

static bool wait_for_host(CettaParallelWorker *worker, void *task, void *user) {
    AwayEpisode *episode = user;
    (void)task;
    cetta_parallel_worker_away(worker);
    pthread_mutex_lock(&episode->mutex);
    while (!episode->interrupted)
        cetta_parallel_worker_wait(worker, &episode->condition, &episode->mutex);
    pthread_mutex_unlock(&episode->mutex);
    cetta_parallel_worker_back(worker);
    return true;
}

static void test_waiting_workers_step_aside(void) {
    AwayEpisode episode;
    for (unsigned i = 0u; i < 20u; i++) {
        away_run(&episode, meet_away, NULL, 2u, 9u, 9u, 9u);
        assert(episode.ran == 9u && episode.entered == 9u && episode.most <= 2u);
        away_run(&episode, meet_away, NULL, 1u, 5u, 5u, 5u);
        assert(episode.ran == 5u && episode.entered == 5u && episode.most == 1u);
        away_run(&episode, wait_for_pushed, NULL, 1u, 2u, 1u, i % 2u);
        assert(episode.ran == 2u && episode.entered == 2u);
        away_run(&episode, count_hands, NULL, 5u, 0u, 3u, 3u);
        assert(episode.ran == 3u);
    }
    away_run(&episode, run_in_order, NULL, 1u, 0u, 1u, 0u);
    assert(episode.order[3] == 1u && episode.order[1] == 2u && episode.order[2] == 3u);
    away_run(&episode, wait_for_host, host_stops, 2u, 0u, 1u, 0u);
    assert(episode.interrupted && episode.asked >= 3u);
    puts("PASS: a worker that waits lets another work, and what has begun goes first");
}

/* A borrowed worker cannot start another group, even if a coordinator
   prepared it. Refusal leaves the queued work available to its owner. */
static bool try_nested(CettaParallelWorker *worker, void *task, void *user) {
    (void)worker;
    CettaParallelExecutor nested;
    CettaParallelExecutorConfig config = episode_config(user, 2u);
    assert(!cetta_parallel_executor_init(&nested, &config));
    config.prefer_persistent_workers = false;
    assert(!cetta_parallel_executor_init(&nested, &config));
    assert(!cetta_parallel_executor_start(task));
    assert(!cetta_parallel_executor_run(task));
    return true;
}

static void *run_request_main(void *opaque) {
    RunRequest *request = opaque;
    request->ok = cetta_parallel_executor_run(request->executor);
    return NULL;
}

static bool episode_wait_started(Episode *episode, long seconds) {
    struct timespec deadline;
    int wait_result = 0;

    assert(clock_gettime(CLOCK_REALTIME, &deadline) == 0);
    deadline.tv_sec += seconds;
    pthread_mutex_lock(&episode->gate.mutex);
    while (!episode->gate.started && wait_result == 0) {
        wait_result = pthread_cond_timedwait(&episode->gate.condition,
                                             &episode->gate.mutex,
                                             &deadline);
    }
    bool started = episode->gate.started;
    pthread_mutex_unlock(&episode->gate.mutex);
    assert(wait_result == 0 || wait_result == ETIMEDOUT);
    return started;
}

static void episode_release(Episode *episode) {
    pthread_mutex_lock(&episode->gate.mutex);
    episode->gate.release = true;
    pthread_cond_broadcast(&episode->gate.condition);
    pthread_mutex_unlock(&episode->gate.mutex);
}

static void assert_episode_completed(const Episode *episode,
                                     unsigned expected_tasks) {
    unsigned entered = atomic_load_explicit(
        &episode->entered, memory_order_relaxed);
    unsigned executed = atomic_load_explicit(
        &episode->executed, memory_order_relaxed);
    unsigned left = atomic_load_explicit(
        &episode->left, memory_order_relaxed);
    assert(executed == expected_tasks);
    /* Worker admission is a realization choice, but every admitted worker
       must leave before the episode completes. */
    assert(entered == left);
}

static bool worker_exit_task(CettaParallelWorker *worker, void *task,
                             void *user) {
    (void)worker;
    (void)task;
    (void)user;
    exit(17);
}

static int run_worker_exit_child(void) {
    CettaParallelExecutor executor;
    CettaParallelExecutorConfig config = {
        .thread_count = 1u,
        .prefer_persistent_workers = true,
        .task_fn = worker_exit_task,
        .worker_failure_message = "worker exit task returned",
    };

    assert(cetta_parallel_executor_init(&executor, &config));
    assert(cetta_parallel_executor_push(&executor, &executor));
    (void)cetta_parallel_executor_run(&executor);
    return 99;
}

static void assert_worker_exit_does_not_deadlock(const char *self) {
    pid_t child = fork();
    int status = 0;

    assert(child >= 0);
    if (child == 0) {
        execl(self, self, "--worker-exit", (char *)NULL);
        _exit(127);
    }

    for (unsigned attempt = 0u; attempt < 500u; attempt++) {
        pid_t waited = waitpid(child, &status, WNOHANG);
        assert(waited >= 0);
        if (waited == child) {
            assert(WIFEXITED(status));
            assert(WEXITSTATUS(status) == 17);
            return;
        }
        struct timespec pause = {.tv_nsec = 10000000L};
        (void)nanosleep(&pause, NULL);
    }

    (void)kill(child, SIGKILL);
    (void)waitpid(child, &status, 0);
    assert(false && "worker-triggered process exit deadlocked");
}

typedef struct {
    Atom *root;
    Atom *child;
    Atom *leaf;
    uint32_t expected, expected_child, expected_leaf;
} SharedHash;

static void assert_hash_unpublished(const SharedHash *hash) {
    assert(hash->root->hash_cache == 0u);
    assert(hash->child->hash_cache == 0u);
    assert(hash->leaf->hash_cache == 0u);
}

/* Workers publish the hash of a term they share, each in one atomic store of
 * the one value it can have: a reader sees none or that value. */
static void assert_hash_published_right(const SharedHash *hash) {
    Atom *const terms[] = {hash->root, hash->child, hash->leaf};
    const uint32_t expected[] = {hash->expected, hash->expected_child,
                                 hash->expected_leaf};
    for (unsigned i = 0u; i < 3u; i++) {
        uint32_t cached = __atomic_load_n(&terms[i]->hash_cache, __ATOMIC_RELAXED);
        assert(cached == 0u || cached == expected[i]);
    }
}

static void hash_worker_hook(CettaParallelWorker *worker, void *user) {
    (void)worker;
    SharedHash *hash = user;
    assert(cetta_parallel_worker_active());
    assert(atom_hash(hash->root) == hash->expected);
    assert(atom_hash(hash->child) == hash->expected_child);
    assert(atom_hash(hash->leaf) == hash->expected_leaf);
    assert_hash_published_right(hash);
}

static bool hash_worker_task(CettaParallelWorker *worker, void *task,
                              void *user) {
    assert(task == user);
    hash_worker_hook(worker, user);
    return true;
}

static void test_shared_hash_cache(void) {
    for (unsigned persistent = 0u; persistent < 2u; persistent++) {
        Arena arena;
        arena_init(&arena);
        SharedHash hash = {0};
        hash.leaf = atom_int(&arena, 173);
        hash.child = atom_expr(&arena, &hash.leaf, 1u);
        hash.root = atom_expr2(&arena, hash.child, hash.leaf);
        assert_hash_unpublished(&hash);
        /* The expected values come from terms of their own. */
        Atom *leaf = atom_int(&arena, 173);
        Atom *child = atom_expr(&arena, &leaf, 1u);
        hash.expected_leaf = atom_hash(leaf);
        hash.expected_child = atom_hash(child);
        hash.expected = atom_hash(atom_expr2(&arena, child, leaf));
        assert_hash_unpublished(&hash);

        CettaParallelExecutor executor;
        CettaParallelExecutorConfig config = {
            .thread_count = 3u,
            .prefer_persistent_workers = persistent != 0u,
            .user = &hash,
            .task_fn = hash_worker_task,
            .worker_enter = hash_worker_hook,
            .worker_leave = hash_worker_hook,
        };
        assert(cetta_parallel_executor_init(&executor, &config));
        for (unsigned task = 0u; task < 32u; task++)
            assert(cetta_parallel_executor_push(&executor, &hash));
        assert(cetta_parallel_executor_run(&executor));
        cetta_parallel_executor_free(&executor);
        assert(atom_hash(hash.root) == hash.expected);
        assert(hash.root->hash_cache == hash.expected);
        assert(hash.child->hash_cache == hash.expected_child);
        assert(hash.leaf->hash_cache == hash.expected_leaf);
        arena_free(&arena);
    }
    puts("PASS: workers that hash one shared term publish its one hash");
}

static void *compare_owned_state_cells(void *unused) {
    (void)unused;
    Arena arena;
    arena_init_detached(&arena);
    StateCell left = {.value = atom_int(&arena, 7)};
    StateCell right = {.value = atom_int(&arena, 7)};
    Atom *a = atom_state(&arena, &left);
    Atom *b = atom_state(&arena, &right);
    assert(atom_eq(a, b));
    right.value = atom_int(&arena, 8);
    assert(!atom_eq(a, b));
    right.value = left.value;
    assert(atom_eq(a, b));
    arena_free(&arena);
    return NULL;
}

static void test_state_comparison_thread_retirement(void) {
    for (unsigned i = 0u; i < 3u; i++) {
        pthread_t thread;
        assert(pthread_create(&thread, NULL,
                              compare_owned_state_cells, NULL) == 0);
        assert(pthread_join(thread, NULL) == 0);
    }
    puts("PASS: state comparisons reuse scratch and release it at thread retirement");
}

typedef struct {
    CettaNameContext names;
    unsigned mode, calls;
} NameEpisode;

static bool name_episode_task(CettaParallelWorker *worker,void *task,void *raw) {
    NameEpisode *episode=raw;assert(task==episode);
    CettaNameContext current=cetta_name_context_current();
    assert(current.symbols==episode->names.symbols &&
           current.variables==episode->names.variables &&
           !memcmp(&current.builtins,&episode->names.builtins,sizeof(current.builtins)));
    episode->calls++;
    if(episode->mode==2u)cetta_parallel_executor_cancel(worker->executor);
    return episode->mode!=1u;
}

static void test_name_domains_across_episodes(void) {
    CettaNameContext original=cetta_name_context_current();
    CettaNameDomain domains[2];
    cetta_name_domain_init(&domains[0]);cetta_name_domain_init(&domains[1]);
    for(unsigned i=0u;i<6u;i++) {
        NameEpisode episode={.names=cetta_name_domain_context(&domains[i%2u]),.mode=i%3u};
        cetta_name_context_install(&episode.names);
        CettaParallelExecutor executor;
        CettaParallelExecutorConfig config={.thread_count=1u,
            .prefer_persistent_workers=true,.user=&episode,.task_fn=name_episode_task};
        assert(cetta_parallel_executor_init(&executor,&config));
        /* The submitted episode carries its domain after the caller restores
         * a different one. Success, task failure and cancellation all join. */
        cetta_name_context_install(&original);
        assert(cetta_parallel_executor_push(&executor,&episode));
        bool okay=cetta_parallel_executor_run(&executor);
        assert(episode.calls==1u);
        /* Cancellation ends work without reporting a failed task. */
        assert(okay==(episode.mode!=1u));
        assert(cetta_parallel_executor_failed(&executor)==(episode.mode==1u));
        if(episode.mode==2u)assert(executor.queue.cancelled);
        cetta_parallel_executor_free(&executor);
        CettaNameContext after=cetta_name_context_current();
        assert(after.symbols==original.symbols && after.variables==original.variables &&
               !memcmp(&after.builtins,&original.builtins,sizeof(original.builtins)));
    }
    cetta_name_domain_free(&domains[1]);cetta_name_domain_free(&domains[0]);
    puts("PASS: reused worker episodes carry their own name domain after success, failure and cancellation");
}

int main(int argc, char **argv) {
    CettaParallelExecutor empty_executor;
    CettaParallelExecutor first_executor;
    CettaParallelExecutor second_executor;
    CettaParallelExecutor growth_executor;
    CettaParallelExecutor shrink_executor;
    Episode empty_episode;
    Episode first_episode;
    Episode second_episode;
    Episode growth_episode;
    Episode shrink_episode;
    CettaParallelExecutorConfig config;
    RunRequest first_request = {0};
    RunRequest second_request = {0};
    pthread_t first_thread;
    pthread_t second_thread;

    if (argc == 2 && strcmp(argv[1], "--worker-exit") == 0)
        return run_worker_exit_child();
    atomic_init(&live_thread_states, 0u);
    assert(pthread_key_create(&worker_lifetime, worker_lifetime_end) == 0);
    assert_worker_exit_does_not_deadlock(argv[0]);
    test_shared_hash_cache();
    test_state_comparison_thread_retirement();
    test_name_domains_across_episodes();
    test_caller_works(1u, 40u, 0u);
    test_caller_works(4u, 0u, 0u);
    test_caller_works(4u, 200u, 4u);
    test_caller_works(6u, 3u, 5u);
    test_episodes_beside_one_another();
    test_waiting_workers_step_aside();

    cetta_runtime_stats_reset();
    cetta_runtime_stats_enable();

    Episode deferred;
    episode_init(&deferred, false);
    CettaParallelExecutor waiting, owner;
    config = episode_config(&deferred, 2u);
    assert(cetta_parallel_executor_init(&waiting, &config));
    assert(cetta_parallel_executor_push(&waiting, &deferred));
    config = (CettaParallelExecutorConfig){
        .thread_count = 1u, .user = &deferred, .task_fn = try_nested};
    assert(cetta_parallel_executor_init(&owner, &config));
    assert(cetta_parallel_executor_push(&owner, &waiting));
    assert(cetta_parallel_executor_run(&owner));
    cetta_parallel_executor_free(&owner);
    assert(cetta_parallel_executor_run(&waiting));
    assert_episode_completed(&deferred, 1u);
    cetta_parallel_executor_free(&waiting);
    episode_free(&deferred);

    episode_init(&empty_episode, false);
    config = episode_config(&empty_episode, 1u);
    assert(cetta_parallel_executor_init(&empty_executor, &config));
    assert(cetta_parallel_executor_run(&empty_executor));
    assert(!cetta_parallel_executor_run(&empty_executor));
    assert_episode_completed(&empty_episode, 0u);
    cetta_parallel_executor_free(&empty_executor);
    episode_free(&empty_episode);

    /* The worker needs the caller's reply before it can finish. */
    Episode concurrent;
    CettaParallelExecutor async;
    episode_init(&concurrent, true);
    config = episode_config(&concurrent, 2u);
    assert(cetta_parallel_executor_init(&async, &config));
    assert(!cetta_parallel_executor_join(&async));
    assert(cetta_parallel_executor_push(&async, &concurrent));
    assert(cetta_parallel_executor_start(&async));
    assert(episode_wait_started(&concurrent, 5));
    assert(!cetta_parallel_executor_start(&async));
    assert(!cetta_parallel_executor_run(&async));
    assert(cetta_parallel_executor_push(&async, &concurrent));
    episode_release(&concurrent);
    assert(cetta_parallel_executor_join(&async));
    assert(!cetta_parallel_executor_join(&async));
    assert_episode_completed(&concurrent, 2u);
    cetta_parallel_executor_free(&async);
    episode_free(&concurrent);

    episode_init(&first_episode, true);
    config = episode_config(&first_episode, 1u);
    assert(cetta_parallel_executor_init(&first_executor, &config));
    assert(cetta_parallel_executor_push(&first_executor, &first_episode));
    first_request.executor = &first_executor;
    assert(pthread_create(&first_thread, NULL, run_request_main,
                          &first_request) == 0);
    assert(episode_wait_started(&first_episode, 5));
    assert(!cetta_parallel_executor_shutdown());
    assert(!cetta_parallel_executor_shutdown_if(refuse_shutdown,
                                                &shutdown_gate_calls));
    assert(shutdown_gate_calls == 0u);

    episode_init(&second_episode, true);
    config = episode_config(&second_episode, 1u);
    assert(cetta_parallel_executor_init(&second_executor, &config));
    assert(cetta_parallel_executor_push(&second_executor, &second_episode));
    second_request.executor = &second_executor;
    assert(pthread_create(&second_thread, NULL, run_request_main,
                          &second_request) == 0);
    assert(episode_wait_started(&second_episode, 5));
    /* The pool has a thread for each of the two.  Refusal neither closes their
     * admission nor retires either context. */
    assert(!cetta_parallel_executor_shutdown());
    cetta_parallel_executor_cancel(&second_executor);
    episode_release(&second_episode);
    episode_release(&first_episode);
    assert(pthread_join(first_thread, NULL) == 0);
    assert(pthread_join(second_thread, NULL) == 0);
    assert(first_request.ok);
    assert(second_request.ok);
    assert_episode_completed(&first_episode, 1u);
    assert_episode_completed(&second_episode, 1u);
    assert(!cetta_parallel_executor_shutdown_if(refuse_shutdown,
                                                &shutdown_gate_calls));
    assert(shutdown_gate_calls == 1u);

    episode_init(&growth_episode, false);
    config = episode_config(&growth_episode, 3u);
    assert(cetta_parallel_executor_init(&growth_executor, &config));
    for (uint32_t i = 0u; i < 3u; i++)
        assert(cetta_parallel_executor_push(&growth_executor,
                                            &growth_episode));
    assert(cetta_parallel_executor_run(&growth_executor));
    assert_episode_completed(&growth_episode, 3u);

    episode_init(&shrink_episode, false);
    config = episode_config(&shrink_episode, 2u);
    assert(cetta_parallel_executor_init(&shrink_executor, &config));
    for (uint32_t i = 0u; i < 2u; i++)
        assert(cetta_parallel_executor_push(&shrink_executor,
                                            &shrink_episode));
    assert(cetta_parallel_executor_run(&shrink_executor));
    assert_episode_completed(&shrink_episode, 2u);

#if CETTA_BUILD_WITH_RUNTIME_STATS
    {
        CettaRuntimeStats stats;
        cetta_runtime_stats_snapshot(&stats);
        uint64_t attempts = stats.counters[
            CETTA_RUNTIME_COUNTER_PARALLEL_PERSISTENT_EPISODE_ATTEMPT];
        uint64_t commits = stats.counters[
            CETTA_RUNTIME_COUNTER_PARALLEL_PERSISTENT_EPISODE_COMMIT];
        uint64_t completes = stats.counters[
            CETTA_RUNTIME_COUNTER_PARALLEL_PERSISTENT_EPISODE_COMPLETE];
        uint64_t reuses = stats.counters[
            CETTA_RUNTIME_COUNTER_PARALLEL_PERSISTENT_EPISODE_REUSE];
        assert(attempts >= commits);
        assert(commits == completes);
        assert(reuses <= commits);
    }
#endif

    cetta_parallel_executor_free(&first_executor);
    cetta_parallel_executor_free(&second_executor);
    cetta_parallel_executor_free(&growth_executor);
    cetta_parallel_executor_free(&shrink_executor);
    episode_free(&first_episode);
    episode_free(&second_episode);
    episode_free(&growth_episode);
    episode_free(&shrink_episode);
    cetta_runtime_stats_disable();
    assert(atomic_load_explicit(&live_thread_states, memory_order_relaxed) > 0u);
    assert(cetta_parallel_executor_shutdown());
    assert(atomic_load_explicit(&live_thread_states, memory_order_relaxed) == 0u);
    assert(cetta_parallel_executor_shutdown());
    Episode refused;
    CettaParallelExecutor refused_executor;
    episode_init(&refused, false);
    config = episode_config(&refused, 1u);
    assert(cetta_parallel_executor_init(&refused_executor, &config));
    assert(cetta_parallel_executor_push(&refused_executor, &refused));
    assert(!cetta_parallel_executor_run(&refused_executor));
    assert(!refused_executor.run_started);
    assert_episode_completed(&refused, 0u);
    cetta_parallel_executor_free(&refused_executor);
    episode_free(&refused);
    assert(pthread_key_delete(worker_lifetime) == 0);
    puts("PASS: final shutdown refuses live and cancelled work, joins thread state,"
         " and seals admission once");
    puts("PASS: parallel executor preserves completion, lifecycle balance,"
         " and worker-exit liveness");
    return 0;
}
