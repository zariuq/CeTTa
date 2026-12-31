#ifndef CETTA_LIBRARY_WORK_H
#define CETTA_LIBRARY_WORK_H
#include "call_outcome.h"
#include "delay_service.h"
#include "space.h"
struct CettaLibraryContext;
struct Space;
#define CETTA_NATIVE_IMPORT_WORK (UINT64_C(1) << 42)
bool cetta_work_module_call(struct CettaLibraryContext *, struct Space *, Arena *,
    Atom *, Atom **, uint32_t, CettaCallOutcome *);
/* An initially empty wait slot acquires the delay only for a current
 * epoch. The scheduling client supplies the same protected read as for
 * a regular observation and releases the delay after rescheduling.
 * If an additional condition can invalidate the question without
 * changing the Space, retain it too and recheck it at each visit. */
Atom *cetta_work_observe_source(Arena *, SpaceReadToken, Atom *expected, Atom *owner,
                                Atom *guard, CettaDelayService **wait);
typedef bool (*CettaWorkGuardCurrent)(void *context, Atom *owner, Atom *guard);
bool cetta_work_source_changed(const CettaDelayService *, CettaWorkGuardCurrent, void *context);
/* Pin an explicit input to the enclosing PeTTa transaction until publication. */
bool eval_transaction_require_source(Space *view, SpaceReadToken *base) __attribute__((weak));

typedef struct CettaWorkCommitEpoch CettaWorkCommitEpoch;
typedef enum {
    CETTA_WORK_COMMIT_EPOCH_REGISTERED,
    CETTA_WORK_COMMIT_EPOCH_SCOPE,
    CETTA_WORK_COMMIT_EPOCH_CAPACITY,
} CettaWorkCommitEpochRequest;

/* The publishing transaction owns a reference until it publishes or rolls back. */
CettaWorkCommitEpochRequest eval_transaction_commit_epoch(
    Space *view, CettaWorkCommitEpoch *receipt) __attribute__((weak));
void cetta_work_commit_epoch_retain(CettaWorkCommitEpoch *receipt);
void cetta_work_commit_epoch_release(CettaWorkCommitEpoch *receipt);
void cetta_work_commit_epoch_publish(CettaWorkCommitEpoch *receipt, SpaceReadToken after);
void cetta_work_commit_epoch_abandon(CettaWorkCommitEpoch *receipt);
#endif
