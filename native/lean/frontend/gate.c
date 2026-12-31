/* Serialize questions. The gate owns one share from successful entry until
 * leave. A missing cancellation token is Lean's immediate value for none. */
#include "examples/frontend.h"
#include <errno.h>
#include <pthread.h>
#include <stdlib.h>
#include <time.h>

static pthread_mutex_t gate = PTHREAD_MUTEX_INITIALIZER;
/* Only the gate's owner may inspect the cancellation token. A deep worker
 * gets the interrupt flag of its own call. */
static _Thread_local lean_object *held;
static _Thread_local bool owns;
static _Thread_local bool reading;

bool cetta_gate_owned(void) { return owns; }
bool cetta_gate_reading(void) { return owns && reading; }

void cetta_gate_lock(void) {
    if (owns || pthread_mutex_lock(&gate)) abort();
    owns = true;
}

bool cetta_gate_try(void) {
    if (owns) abort();
    struct timespec until;
    if (clock_gettime(CLOCK_REALTIME, &until)) abort();
    if ((until.tv_nsec += 5000000) >= 1000000000) {
        until.tv_nsec -= 1000000000;
        ++until.tv_sec;
    }
    int status = pthread_mutex_timedlock(&gate, &until);
    if (status == ETIMEDOUT) return false;
    if (status) abort();
    owns = true;
    return true;
}

void cetta_gate_install(lean_obj_arg token) {
    if (!owns || held || !token) abort();
    held = token;
}

bool cetta_gate_begin(void) {
    if (!owns || !held || reading) abort();
    reading = true;
    return !lean_is_scalar(held);
}

void cetta_gate_finish(void) {
    if (!owns || !reading) abort();
    reading = false;
}

bool cetta_gate_poll(CettaPoll poll) {
    if (!owns || !reading || !held || lean_is_scalar(held)) abort();
    return poll(held);
}

lean_obj_res cetta_gate_take(void) {
    if (!owns || reading) abort();
    lean_object *token = held;
    if (!token) abort();
    held = NULL;
    owns = false;
    if (pthread_mutex_unlock(&gate)) abort();
    return token;
}
