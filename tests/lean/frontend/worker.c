/* Use the linked reader with an empty array of blocks. First deny worker
 * creation. Then let a worker start only after the caller has polled. */
#include "examples/frontend.h"
#include <assert.h>
#include <errno.h>
#include <pthread.h>
#include <semaphore.h>
#include <stdio.h>
#include <string.h>

void lean_initialize_runtime_module(void);
typedef void *(*Start)(void *);
int __real_pthread_create(pthread_t *, const pthread_attr_t *, Start, void *);
int __real_pthread_cond_timedwait(pthread_cond_t *, pthread_mutex_t *, const struct timespec *);

static bool deny = true;
static unsigned denied, polls, waits;
static pthread_t caller;
static Start worker;
static sem_t polled;

static void *after_poll(void *arg) {
    struct timespec limit;
    assert(!clock_gettime(CLOCK_REALTIME, &limit));
    limit.tv_sec += 20;
    assert(!sem_timedwait(&polled, &limit));
    return worker(arg);
}
int __wrap_pthread_create(pthread_t *id, const pthread_attr_t *attr, Start start, void *arg) {
    if (deny) { ++denied; return EAGAIN; }
    if (worker) return __real_pthread_create(id, attr, start, arg);
    worker = start;
    int rc = __real_pthread_create(id, attr, after_poll, arg);
    if (rc) worker = NULL;
    return rc;
}
int __wrap_pthread_cond_timedwait(pthread_cond_t *cond, pthread_mutex_t *mutex, const struct timespec *limit) {
    if (pthread_equal(pthread_self(), caller)) ++waits;
    return __real_pthread_cond_timedwait(cond, mutex, limit);
}
static bool check(b_lean_obj_arg token) {
    assert(cetta_gate_reading() && pthread_equal(pthread_self(), caller));
    assert(!strcmp(lean_string_cstr(token), "live"));
    if (!polls++ && !deny) assert(!sem_post(&polled));
    return false;
}
static bool stop(void) { return cetta_gate_poll(check); }

static void read_empty(bool enabled) {
    assert(cetta_gate_try());
    cetta_gate_install(enabled ? lean_mk_string("live") : lean_box(0));
    lean_object *blocks = lean_mk_empty_array_with_capacity(lean_box(0));
    size_t accepted = 1, recalled = 1;
    bool decided = true;
    const char *why = cetta_lean_judge(false, blocks, stop, &accepted, &recalled, &decided);
    if (why) fprintf(stderr, "%s\n", why);
    assert(!why && !accepted && !recalled && !decided);
    assert(!cetta_gate_reading() && cetta_gate_owned());
    lean_dec(blocks);
    cetta_lean_forget(false);
    lean_dec(cetta_gate_take());
}

int main(void) {
    lean_initialize_runtime_module();
    caller = pthread_self();
    read_empty(true);
    assert(denied && !waits);
    polls = 0;
    assert(!sem_init(&polled, 0, 0));
    deny = false;
    read_empty(true);
    assert(waits && polls);
    assert(!sem_destroy(&polled));
    polls = waits = 0;
    read_empty(false);
    assert(!waits && !polls);
    puts("Inline, polled and uninterrupted reads passed");
    return 0;
}
