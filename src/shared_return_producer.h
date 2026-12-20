#ifndef CETTA_SHARED_RETURN_PRODUCER_H
#define CETTA_SHARED_RETURN_PRODUCER_H

#include "occurrence_log.h"
#include "owned_execution.h"

/* One explicitly selected, qualified computation, with independent delivery
 * to an initial consumer cohort and immutable reader checkpoints. This does not identify separate calls or choose
 * their alternatives. Calls and callbacks are serialized; callbacks may read
 * diagnostics but must not mutate the producer or its log. */
typedef struct CettaSharedReturnProducer CettaSharedReturnProducer;
typedef struct CettaSharedReturnCheckpoint CettaSharedReturnCheckpoint;
void cetta_shared_return_producer_storage(const CettaSharedReturnProducer *,
    CettaStorageCensus *,CettaStorageVisitor computation_storage,CettaStorageVisitor row_storage);
void cetta_shared_return_checkpoint_storage(const CettaSharedReturnCheckpoint *,
    CettaStorageCensus *,CettaStorageVisitor computation_storage,CettaStorageVisitor row_storage);
typedef struct CettaOwnedReturnImagePolicy CettaOwnedReturnImagePolicy;

typedef struct {
    const CettaOwnedReturn *returned;
    void *owner;
    void (*release)(void *owner);
} CettaSharedReturnEntry;

/* Capture the complete return, including provenance, environment, constraints,
 * delayed work and resources it can reach, independently of the computation.
 * True transfers one ownership share to out; false retains all attempted
 * allocations in the callback. Neither result advances the computation. */
typedef bool (*CettaSharedReturnCapture)(
    void *context, const CettaOwnedReturn *borrowed, CettaSharedReturnEntry *out);
/* The host checks captured dependencies and authority at resumption and
 * buffered delivery. Refusal keeps the complete execution and unread entries.
 * A successful check does not grant context transport or shared-choice laws. */
typedef bool (*CettaSharedReturnCompatible)(void *context);

/* Buffered publication is validated at entry. The callback's successful
 * acceptance precedes acknowledgment under that entrance context. Any
 * external context change is checked at the next delivery/resumption; this
 * interface provides neither post-publication validation nor rollback of a
 * caller's accepted answer. A fixed-context microstep requires a publication
 * callback that preserves that context throughout acceptance. */

/* Capture with the common owned logical-image adapter. Context points to an
 * optional CettaOwnedReturnImagePolicy. Publication may retain the returned
 * image through owned_return_image.h before acknowledging its occurrence.
 * Compatibility and permission to share this computation remain host checks. */
bool cetta_shared_return_capture_image(
    void *context, const CettaOwnedReturn *borrowed, CettaSharedReturnEntry *out);

typedef enum {
    CETTA_SHARED_RETURN_PAUSED,
    CETTA_SHARED_RETURN_BACKPRESSURE,
    CETTA_SHARED_RETURN_CAPACITY,
    CETTA_SHARED_RETURN_CAPTURE_REFUSED,
    CETTA_SHARED_RETURN_CONTEXT_REFUSED,
    CETTA_SHARED_RETURN_COMPLETE,
    CETTA_SHARED_RETURN_HANDOFF,
    CETTA_SHARED_RETURN_INTERRUPTED,
    CETTA_SHARED_RETURN_NO_CONSUMERS,
    CETTA_SHARED_RETURN_DETACHED,
    CETTA_SHARED_RETURN_INVALID,
    CETTA_SHARED_RETURN_APPENDED,
} CettaSharedReturnStep;

/* Admit one already-earned return from a resident computation to the same
 * occurrence log used by an owned producer. This does not step, move, cancel
 * or complete that computation. APPENDED alone permits its publication cursor
 * to advance. Every refusal leaves the borrowed return with its caller; retry
 * must present that return, not rerun the source. Capture protects the complete
 * graph, and compatibility is checked both before and after capture.
 *
 * The caller owns the log, cohort and actual source completion. Empty or full
 * storage is never evidence of exhaustion. A completed or full log refuses
 * before capture, so it does not allocate another retained image. */
CettaSharedReturnStep cetta_shared_return_capture_append(
    CettaOccurrenceLog *log, const CettaOwnedReturn *returned,
    CettaSharedReturnCapture capture, CettaSharedReturnCompatible compatible,
    void *context);

typedef enum {
    CETTA_SHARED_DELIVERY_ANSWER,
    CETTA_SHARED_DELIVERY_PAUSED,
    CETTA_SHARED_DELIVERY_COMPLETED,
    CETTA_SHARED_DELIVERY_CANCELLED,
    CETTA_SHARED_DELIVERY_INVALID,
    CETTA_SHARED_DELIVERY_PUBLICATION_REFUSED,
    CETTA_SHARED_DELIVERY_CONTEXT_REFUSED,
} CettaSharedDeliveryKind;

typedef struct {
    CettaSharedDeliveryKind kind;
    uint64_t position;
    const CettaOwnedReturn *returned;
} CettaSharedDelivery;

/* Success moves execution, including any pending return, into the producer
 * and clears the source handle. Failure leaves it unchanged. The callback
 * context and the execution's source authority must outlive the producer.
 * The native adapter must have qualified relocation of this driver. */
CettaSharedReturnProducer *cetta_shared_return_producer_new(
    CettaOwnedExecution *execution, size_t consumers, size_t entry_limit,
    CettaSharedReturnCapture capture, CettaSharedReturnCompatible compatible,
    void *context);

/* The enclosing graph copier supplies the actual execution/world transport.
 * Register the producer and checkpoint images before copying any return or
 * execution payload, so cycles through immutable reader contexts can refer
 * to these unpublished images. Mapping callbacks preserve aliases through
 * that copier's common session. They do not grant invocation authority.
 *
 * A checkpoint mapping retains the image for its actual receiving owner;
 * the temporary construction share is released after success or refusal.
 * All mapped checkpoints must have receiving owners before publication.
 * A row/execution callback transfers one complete image owner on success;
 * refusal leaves its attempted allocations with that callback. The execution
 * image preserves the paid continuation, pending return, accepted count and
 * stop state, and must not replay source work. capture/compatible and
 * image_context belong to the copied world and remain live with its owner.
 * An aliased source computation is refused without cancelling it; its
 * ownership remains with the supplier, as for an unqualified image.
 *
 * Calls are serialized. The caller keeps the source quiescent throughout,
 * supplies complete external-resource lifetimes, and discards the enclosing
 * failed copy session on refusal. Partially registered images never become
 * callable; retained checkpoint placeholders remain invalid until released.
 * This transport has its own unbounded allocation/traversal cost. */
typedef struct {
    void *context;
    bool (*producer)(void *context, const CettaSharedReturnProducer *source,
        CettaSharedReturnProducer *image);
    bool (*checkpoint)(void *context, const CettaSharedReturnCheckpoint *source,
        CettaSharedReturnCheckpoint *image);
    bool (*execution)(void *context, const CettaOwnedExecution *source,
        CettaOwnedExecution *image);
    CettaOccurrenceCopyRow row;
    CettaSharedReturnCapture capture;
    CettaSharedReturnCompatible compatible;
    void *image_context;
} CettaSharedReturnCopy;
/* Two-phase form for copying a mutually referring producer cohort. PREPARE
 * allocates and registers the unpublished producer and checkpoint shells but
 * copies no rows and executes no computation callback. After every producer
 * in the enclosing graph has been prepared, FINISH copies buffered rows and
 * the paid execution. It consumes the plan on success or refusal. FREE
 * cancels an unfinished plan. This is the cycle-safe primitive; the one-shot
 * wrapper below is equivalent to PREPARE followed immediately by FINISH. */
typedef struct CettaSharedReturnCopyPlan CettaSharedReturnCopyPlan;
CettaSharedReturnCopyPlan *cetta_shared_return_producer_copy_prepare(
    CettaSharedReturnProducer *source,const CettaSharedReturnCopy *copy);
CettaSharedReturnProducer *cetta_shared_return_producer_copy_finish(
    CettaSharedReturnCopyPlan *plan);
void cetta_shared_return_producer_copy_plan_free(
    CettaSharedReturnCopyPlan *plan);
CettaSharedReturnProducer *cetta_shared_return_producer_copy(
    CettaSharedReturnProducer *source, const CettaSharedReturnCopy *copy);
/* Release the caller's producer share. Reader checkpoints retain the same
 * execution and buffered rows independently; the last share cancels/retires
 * the execution. The callback context and services outlive all those shares. */
void cetta_shared_return_producer_free(CettaSharedReturnProducer *producer);

/* Allowance counts admitted return occurrences, not semantic transitions,
 * internal work or callback latency. A full log prevents producer advancement.
 * Capture/allocation refusal retains its pending borrowed return for retry.
 * HANDOFF and INTERRUPTED retain the residual, and never close the answer log.
 * Only an authoritative complete frontier marks the log complete. */
CettaSharedReturnStep cetta_shared_return_producer_advance(
    CettaSharedReturnProducer *producer, uint64_t allowance);

/* A peek borrows a return until its occurrence is trimmed or the producer is
 * freed. Publication must independently protect the complete return graph;
 * only a successful publication advances that consumer's position. */
typedef bool (*CettaSharedReturnPublish)(
    void *context, uint64_t position, const CettaOwnedReturn *returned);
CettaSharedDelivery cetta_shared_return_producer_peek(
    const CettaSharedReturnProducer *producer, size_t consumer);
CettaSharedDelivery cetta_shared_return_producer_take(
    CettaSharedReturnProducer *producer, size_t consumer,
    CettaSharedReturnPublish publish, void *context);
bool cetta_shared_return_producer_cancel(
    CettaSharedReturnProducer *producer, size_t consumer);
size_t cetta_shared_return_producer_trim(CettaSharedReturnProducer *producer);

/* Move the complete execution, including its pending return and stop reason,
 * back to the host for continuation/handoff. Outstanding reader checkpoints
 * refuse detachment: their shared unfinished execution cannot be removed.
 * Destination must be initialized
 * and empty. Buffered returns retain their own owners and remain deliverable.
 * Detachment is not exhaustion and does not close the log. */
bool cetta_shared_return_producer_detach_execution(
    CettaSharedReturnProducer *producer, CettaOwnedExecution *destination);
const CettaOwnedExecution *cetta_shared_return_producer_execution(
    const CettaSharedReturnProducer *producer);
const CettaOccurrenceLog *cetta_shared_return_producer_log(
    const CettaSharedReturnProducer *producer);
/* Read-only admission for an already complete, attached producer with no
 * pending return or retirement. Checks the exact supplied adapter identities
 * and callback context, complete log, and live checkpoint roster/pin.
 * Neither callback is invoked; mutable authority remains a separate check. */
bool cetta_shared_return_producer_is_complete_for(
    const CettaSharedReturnProducer *producer, CettaSharedReturnCapture capture,
    CettaSharedReturnCompatible compatible, const void *context);
/* Inspect every retained physical row in increasing occurrence order without
 * stepping, delivering, trimming, or transferring its ownership. A false
 * predicate stops inspection and changes no producer state. Callers serialize
 * this walk and keep every owner live; callbacks cannot mutate the producer. */
typedef bool (*CettaSharedReturnRowPredicate)(void *context, uint64_t position,
    const CettaOccurrenceEntry *row);
bool cetta_shared_return_producer_rows_satisfy(
    const CettaSharedReturnProducer *producer,
    CettaSharedReturnRowPredicate predicate, void *context);

/* Freeze an active consumer's position without advancing it. The checkpoint
 * retains the actual producer, including unfinished computation. Copies of
 * this immutable checkpoint may read the same physical occurrence in separate
 * branches. An accepted delivery returns a new checkpoint at the next position;
 * the input remains unchanged. The host qualifies each branch's inputs,
 * resources and authority before accepting the return.
 *
 * Live checkpoints pin the prefix from their oldest position. Releasing the
 * oldest checkpoint advances that retention frontier. That retained storage is
 * subject to the producer's explicit row limit and can cause backpressure.
 * A checkpoint does not copy a residual or create another source execution.
 * All operations, including retain/release, are serialized with the producer. */
CettaSharedReturnCheckpoint *cetta_shared_return_checkpoint_new(
    CettaSharedReturnProducer *producer, size_t consumer);
/* An owner-scoped bookmark pins the same prefix without retaining its
 * producer. This permits a resident producer's own continuation to contain
 * reader positions without an ownership cycle. Its enclosing owner keeps
 * the producer alive and serializes every operation/callback. Retaining the
 * bookmark alone never supplies that owner. Producer retirement invalidates
 * surviving scoped bookmarks before releasing any execution or rows; their
 * operations then refuse, while release and scalar position remain safe.
 * Accepted take preserves this scoped ownership in its next bookmark. */
CettaSharedReturnCheckpoint *cetta_shared_return_checkpoint_new_scoped(
    CettaSharedReturnProducer *producer, size_t consumer);
bool cetta_shared_return_checkpoint_retain(CettaSharedReturnCheckpoint *checkpoint);
void cetta_shared_return_checkpoint_release(CettaSharedReturnCheckpoint *checkpoint);
bool cetta_shared_return_checkpoint_position(
    const CettaSharedReturnCheckpoint *checkpoint, uint64_t *out_position);
/* Exact membership in a live producer's validated checkpoint roster. The
 * candidate address is compared, never dereferenced. Callers need a held
 * checkpoint to rely on its identity; an unheld stale address cannot certify
 * an incarnation after allocator reuse. No callback or consumer is advanced. */
bool cetta_shared_return_checkpoint_belongs_to(
    const CettaSharedReturnCheckpoint *checkpoint,
    const CettaSharedReturnProducer *producer);
CettaSharedDelivery cetta_shared_return_checkpoint_peek(
    const CettaSharedReturnCheckpoint *checkpoint);
/* Trim rows preceding every live checkpoint/consumer before advancing. Prefix
 * release callbacks and the oldest-checkpoint scan have their own service
 * costs; allowance still counts accepted producer returns. Zero is inert. */
CettaSharedReturnStep cetta_shared_return_checkpoint_advance(
    CettaSharedReturnCheckpoint *checkpoint, uint64_t allowance);

/* The callback can retain next in its independently owned return graph before
 * accepting. Refusal leaves the input position and out_next unchanged. On
 * success out_next receives one share; it must be an initialized empty slot.
 * The callback obeys the same fixed-context publication contract as take and
 * cannot advance the producer, log or input checkpoint. It may replace its
 * owning context: this call holds the borrowed input through publication. */
typedef bool (*CettaSharedCheckpointPublish)(void *context, uint64_t position,
    const CettaOwnedReturn *returned, CettaSharedReturnCheckpoint *next);
CettaSharedDelivery cetta_shared_return_checkpoint_take(
    const CettaSharedReturnCheckpoint *checkpoint,
    CettaSharedCheckpointPublish publish, void *context,
    CettaSharedReturnCheckpoint **out_next);

#endif
