#ifndef CETTA_THREAD_SIGNALS_H
#define CETTA_THREAD_SIGNALS_H

#include <pthread.h>
#include <signal.h>

/* Signals are for the thread that the program runs on.  Its handlers note them, and
 * what it waits for in the system then gives up.  The system hands a signal to any
 * thread that lets it through, so every other one has them blocked.  A fault of the
 * thread itself is no such signal. */
static inline int cetta_thread_blocks_signals(sigset_t *before) {
    static const int own[] = {SIGSEGV, SIGBUS, SIGFPE, SIGILL, SIGTRAP, SIGABRT, SIGSYS};
    sigset_t others;
    sigfillset(&others);
    for (unsigned i = 0u; i < sizeof(own) / sizeof(*own); i++)
        sigdelset(&others, own[i]);
    return pthread_sigmask(SIG_BLOCK, &others, before);
}

/* pthread_create for every thread but the program's. */
static inline int cetta_thread_create(pthread_t *thread, const pthread_attr_t *attributes,
                                      void *(*body)(void *), void *argument) {
    sigset_t before;
    int error = cetta_thread_blocks_signals(&before);
    if (error)
        return error;
    error = pthread_create(thread, attributes, body, argument);
    (void)pthread_sigmask(SIG_SETMASK, &before, NULL);
    return error;
}

#endif
