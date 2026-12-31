#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#include "deep_call.h"
#include "thread_signals.h"

#include <errno.h>
#include <pthread.h>
#include <stdlib.h>
#include <sys/resource.h>
#include <time.h>

/*
 * A small pool of big-stack workers.  A caller takes an idle worker (or
 * starts one), hands it one call and waits; finished workers return to the
 * idle list, at most WORKER_IDLE_MAX of them.  Calls from several
 * evaluator threads run on distinct workers.
 */

/* A stack of the first size that the address space has room for. */
static const size_t STACK_BYTES[] = {
    (size_t)1u << 30, (size_t)256u << 20, (size_t)64u << 20,
    (size_t)16u << 20, (size_t)4u << 20};
static const size_t CHAIN_STACK_BYTES[] = {
    (size_t)64u << 20, (size_t)16u << 20, (size_t)4u << 20};
#define WORKER_IDLE_MAX 4u

typedef struct Worker Worker;
struct Worker {
    pthread_t thread;
    pthread_mutex_t lock;
    pthread_cond_t wake;
    pthread_cond_t done;
    CettaDeepCall *job;
    bool finished;
    bool stop;
    bool chained;
    size_t stack_bytes;
    Worker *next_idle;
};

static pthread_mutex_t g_pool_lock = PTHREAD_MUTEX_INITIALIZER;
static Worker *g_idle;
static unsigned g_idle_count;
static Worker *g_chain_idle;
static unsigned g_chain_idle_count;
static _Thread_local size_t t_stack_bytes;

static void *worker_main(void *arg) {
    Worker *w = arg;
    t_stack_bytes = w->stack_bytes;
    pthread_mutex_lock(&w->lock);
    for (;;) {
        while (!w->job && !w->stop)
            pthread_cond_wait(&w->wake, &w->lock);
        if (!w->job)
            break;
        CettaDeepCall *job = w->job;
        pthread_mutex_unlock(&w->lock);
        job->run(job);
        pthread_mutex_lock(&w->lock);
        w->job = NULL;
        w->finished = true;
        pthread_cond_signal(&w->done);
    }
    pthread_mutex_unlock(&w->lock);
    return NULL;
}

static void worker_destroy(Worker *w) {
    pthread_cond_destroy(&w->done);
    pthread_cond_destroy(&w->wake);
    pthread_mutex_destroy(&w->lock);
    free(w);
}

static Worker *worker_start(bool chained) {
    Worker *w = calloc(1u, sizeof(*w));
    if (!w)
        return NULL;
    w->chained = chained;
    if (pthread_mutex_init(&w->lock, NULL) != 0) {
        free(w);
        return NULL;
    }
    if (pthread_cond_init(&w->wake, NULL) != 0) {
        pthread_mutex_destroy(&w->lock);
        free(w);
        return NULL;
    }
    if (pthread_cond_init(&w->done, NULL) != 0) {
        pthread_cond_destroy(&w->wake);
        pthread_mutex_destroy(&w->lock);
        free(w);
        return NULL;
    }
    const size_t *sizes = chained ? CHAIN_STACK_BYTES : STACK_BYTES;
    size_t count = chained ? (sizeof CHAIN_STACK_BYTES / sizeof CHAIN_STACK_BYTES[0])
                           : (sizeof STACK_BYTES / sizeof STACK_BYTES[0]);
    bool started = false;
    for (size_t i = 0; !started && i < count; ++i) {
        pthread_attr_t attr;
        if (pthread_attr_init(&attr) != 0)
            break;
        w->stack_bytes = sizes[i];
        if (pthread_attr_setstacksize(&attr, sizes[i]) == 0 &&
            cetta_thread_create(&w->thread, &attr, worker_main, w) == 0)
            started = true;
        pthread_attr_destroy(&attr);
    }
    if (!started) {
        worker_destroy(w);
        return NULL;
    }
    return w;
}

static void worker_stop(Worker *w) {
    pthread_mutex_lock(&w->lock);
    w->stop = true;
    pthread_cond_signal(&w->wake);
    pthread_mutex_unlock(&w->lock);
    pthread_join(w->thread, NULL);
    worker_destroy(w);
}

static Worker *worker_take(bool chained) {
    pthread_mutex_lock(&g_pool_lock);
    Worker **head = chained ? &g_chain_idle : &g_idle;
    unsigned *cnt = chained ? &g_chain_idle_count : &g_idle_count;
    Worker *w = *head;
    if (w) {
        *head = w->next_idle;
        --(*cnt);
        w->next_idle = NULL;
    }
    pthread_mutex_unlock(&g_pool_lock);
    return w ? w : worker_start(chained);
}

static void worker_return(Worker *w) {
    pthread_mutex_lock(&g_pool_lock);
    Worker **head = w->chained ? &g_chain_idle : &g_idle;
    unsigned *cnt = w->chained ? &g_chain_idle_count : &g_idle_count;
    if (*cnt < WORKER_IDLE_MAX) {
        w->next_idle = *head;
        *head = w;
        ++(*cnt);
        w = NULL;
    }
    pthread_mutex_unlock(&g_pool_lock);
    if (w)
        worker_stop(w);
}

static bool deep_call_run(CettaDeepCall *call, bool (*poll)(void *), void *poll_ctx, bool chained) {
    atomic_init(&call->interrupt, false);
    Worker *w = worker_take(chained);
    if (!w)
        return false;
    pthread_mutex_lock(&w->lock);
    w->finished = false;
    w->job = call;
    pthread_cond_signal(&w->wake);
    while (!w->finished) {
        if (!poll || atomic_load(&call->interrupt)) {
            pthread_cond_wait(&w->done, &w->lock);
            continue;
        }
        struct timespec deadline;
        clock_gettime(CLOCK_REALTIME, &deadline);
        deadline.tv_nsec += 1000000L;
        if (deadline.tv_nsec >= 1000000000L) {
            deadline.tv_nsec -= 1000000000L;
            deadline.tv_sec += 1;
        }
        pthread_cond_timedwait(&w->done, &w->lock, &deadline);
        if (w->finished)
            break;
        pthread_mutex_unlock(&w->lock);
        bool stop = poll(poll_ctx);
        pthread_mutex_lock(&w->lock);
        if (stop)
            atomic_store(&call->interrupt, true);
    }
    pthread_mutex_unlock(&w->lock);
    worker_return(w);
    return true;
}

bool cetta_deep_call_ex(CettaDeepCall *call, bool (*poll)(void *), void *poll_ctx) {
    return deep_call_run(call, poll, poll_ctx, false);
}

bool cetta_deep_call_chain_ex(CettaDeepCall *call, bool (*poll)(void *), void *poll_ctx) {
    return deep_call_run(call, poll, poll_ctx, true);
}

struct SimplePoll {
    bool (*fn)(void);
};

static bool simple_poll_cb(void *ctx) {
    return ((struct SimplePoll *)ctx)->fn();
}

bool cetta_deep_call(CettaDeepCall *call, bool (*poll)(void)) {
    if (!poll)
        return deep_call_run(call, NULL, NULL, false);
    struct SimplePoll sp = {poll};
    return deep_call_run(call, simple_poll_cb, &sp, false);
}

bool cetta_deep_call_interrupted(void *call) {
    return call && atomic_load(&((CettaDeepCall *)call)->interrupt);
}

size_t cetta_deep_call_stack(void) { return t_stack_bytes; }

static _Thread_local bool t_program;
void cetta_program_thread_enter(void) { t_program = true; }
bool cetta_program_thread(void) { return t_program; }

int cetta_deep_thread_create(pthread_t *thread, unsigned share,
                             void *(*body)(void *), void *arg) {
    const size_t least = STACK_BYTES[3];
    size_t bytes = STACK_BYTES[0];
    struct rlimit space;
    if (share && getrlimit(RLIMIT_AS, &space) == 0 && space.rlim_cur != RLIM_INFINITY &&
        space.rlim_cur / share < bytes)
        bytes = (size_t)(space.rlim_cur / share) & ~(size_t)0xffff;
    for (;; bytes /= 4u) {
        if (bytes < least)
            bytes = least;
        pthread_attr_t attr;
        int error = pthread_attr_init(&attr);
        if (error)
            return error;
        error = pthread_attr_setstacksize(&attr, bytes);
        if (!error)
            error = cetta_thread_create(thread, &attr, body, arg);
        pthread_attr_destroy(&attr);
        if (!error || bytes == least)
            return error;
    }
}

void cetta_deep_call_shutdown(void) {
    pthread_mutex_lock(&g_pool_lock);
    Worker *w = g_idle;
    g_idle = NULL;
    g_idle_count = 0;
    Worker *cw = g_chain_idle;
    g_chain_idle = NULL;
    g_chain_idle_count = 0;
    pthread_mutex_unlock(&g_pool_lock);
    while (w) {
        Worker *next = w->next_idle;
        worker_stop(w);
        w = next;
    }
    while (cw) {
        Worker *next = cw->next_idle;
        worker_stop(cw);
        cw = next;
    }
}
