#ifndef CETTA_DEEP_CALL_H
#define CETTA_DEEP_CALL_H

/*
 * Deep work on a thread with a large stack.
 *
 * A proof kernel recurses on the structure of terms and proofs, and a
 * document can nest them far deeper than the stack of an ordinary thread
 * reaches.  A worker's stack is reserved virtual memory: only the pages a
 * computation touches are committed.
 *
 * Interruption.  The evaluator's cancellation state belongs to the calling
 * thread.  While the worker runs, the caller keeps polling it and forwards
 * a request to `call->interrupt`, which the work reads with
 * cetta_deep_call_interrupted; the caller then waits for the work to stop at
 * its next poll.  A caller never abandons a running call.
 */

#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>

typedef struct CettaDeepCall CettaDeepCall;
struct CettaDeepCall {
    void (*run)(CettaDeepCall *call);
    void *context;
    atomic_bool interrupt;
};

/* Run call->run(call) on a worker and wait for it.  `poll` (may be NULL) is
 * called by the waiting thread about every millisecond; when it returns
 * true the interrupt is forwarded.  False when no worker could be started:
 * then the call did not run, and the caller answers with an error of the
 * machine's resources, never with a refusal of its input. */
bool cetta_deep_call(CettaDeepCall *call, bool (*poll)(void));

/* Same as cetta_deep_call, passing `poll_ctx` to `poll`. */
bool cetta_deep_call_ex(CettaDeepCall *call, bool (*poll)(void *), void *poll_ctx);

/* Continue an already deep computation on a fresh chained stack piece.
 * Uses moderate piece sizes so deep chains reserve address space gradually
 * instead of grabbing 1 GiB per hop. */
bool cetta_deep_call_chain_ex(CettaDeepCall *call, bool (*poll)(void *), void *poll_ctx);

/* Did the caller forward an interrupt?  A hook over a CettaDeepCall. */
bool cetta_deep_call_interrupted(void *call);

/* The size in bytes of the stack this thread runs its calls on, or 0 when
 * the thread is not a worker. */
size_t cetta_deep_call_stack(void);

/* Start BODY(ARG) on a thread with a deep stack: 1 GiB of address space, or
 * the SHARE-th part of what the process may map where that is less, and
 * smaller ones where there is no room.  Terms are read by calls that nest as
 * deep as the terms do.  No signal comes to it (thread_signals.h).  The result is
 * that of pthread_create. */
int cetta_deep_thread_create(pthread_t *thread, unsigned share,
                             void *(*body)(void *), void *arg);

/* The program runs on this thread from now on: when it ends the process does.
 * And whether that is so. */
void cetta_program_thread_enter(void);
bool cetta_program_thread(void);

/* Stop idle workers (process teardown, leak checks). */
void cetta_deep_call_shutdown(void);

#endif /* CETTA_DEEP_CALL_H */
