#ifndef CETTA_EVAL_H
#define CETTA_EVAL_H

#include "answer_bank.h"
#include "call_outcome.h"
#include "atom.h"
#include "eval_completion.h"
#include "native_handle.h"
#include "read_log.h"
#include "outside_record.h"
#include "search_machine.h"
#include "space.h"
#include "term_canon.h"
#include "variant_instance.h"
typedef struct CettaLibraryContext CettaLibraryContext;
/* Cooperatively poll the active execution's interruption at a blocking
 * native boundary. A true result must release owned host work and unwind. */
bool eval_native_interrupted(void);
/* Some cancellation sources have no descriptor that a native wait can watch. */
bool eval_native_needs_poll(void);
/* No part of the value is a call where it is asked: evaluating it in `space`,
 * or any part of it, runs nothing. Variables are not looked into. */
bool eval_value_is_inert(Space *space, const Atom *value);
/* Stop a synchronous native call with its incomplete cause in the current
 * borrowed episode. No episode pointer, retry licence or ownership escapes;
 * an adapter retaining the outcome must also retain its completion owner. */
void eval_native_interrupt(CettaEvalCompletion completion);
typedef struct CettaEvalCancellationPair {
    _Atomic bool *owner;
    _Atomic bool *query;
    const struct CettaEvalCancellationPair *parent;
} CettaEvalCancellationPair;
typedef struct {
    _Atomic bool *token;
    bool observed;
    const CettaEvalCancellationPair *previous_pair;
    CettaEvalCancellationPair pair;
} CettaEvalCancellationScope;
void eval_cancellation_enter(CettaEvalCancellationScope *, _Atomic bool *);
/* Compose a retained query's cancellation with its active engine owner.
 * A nested independent engine still establishes its own root scope. */
void eval_cancellation_enter_query(CettaEvalCancellationScope *, _Atomic bool *);
void eval_cancellation_leave(CettaEvalCancellationScope *);
/* Whether anything around SCOPE asks the evaluation to stop. */
bool eval_cancellation_requested_around(const CettaEvalCancellationScope *scope);
/* Opaque revision of a live owned retained computation; NULL if not owned. */
Atom *eval_current_work_epoch(Arena *arena, Atom *handle);
/* Diagnostic hit counter / reset for the thread-local head-scoped counted-match
 * region cache (`try_count_generic_match_collapse`). */
uint64_t eval_count_region_cache_hits(void);
void eval_count_region_cache_reset(void);
struct CettaPettaTokenSpaceClauseRegistry;

/*
 * The body of a canonical one-place PeTTa callable with its parameter
 * replaced by `parameter`.  Binding `parameter` to an argument and evaluating
 * the body applies the callable to that argument, which stays a value;
 * relational control remains with the caller.  NULL means the atom is not a
 * one-place callable or its ABT substitution could not be constructed.
 */
Atom *cetta_petta_open_callable(
    Arena *arena, Atom *callable, Atom *parameter);
/* Open a consecutive callable prefix to free parameter variables, in
 * outer-to-inner order. Argument values remain in the caller's bindings. */
Atom *cetta_petta_open_callable_parameters(
    Arena *arena, Atom *callable, Atom *const *parameters, CettaExprLen count);

/* Recover lexical captures from an unplanned equation before matching.
 * The whole source distinguishes a private variable from a shared cell. */
Atom *cetta_petta_scope_equation(Space *space, Arena *arena, Atom *equation);
/* TEXT, which is about to run, with its lambdas closed: what one of them takes from around it
 * is a value in it.  Where TEXT is WRITTEN in a program, as the code of a transform is, a
 * variable that only a lambda names is the lambda's own.  A text that the program holds and
 * runs by eval keeps its cells: all calls of the lambda share them.  NULL where memory ran
 * out. */
Atom *cetta_petta_scope_text(Space *space, Arena *arena, Atom *text, bool written);

struct CettaPettaTokenSpaceClauseRegistry *
cetta_petta_token_space_clause_registry_new(void);
void cetta_petta_token_space_clause_registry_free(
    struct CettaPettaTokenSpaceClauseRegistry *registry);

/* ── Outcome: the unified result type for all evaluator functions ───────── */
/* Every evaluator function returns a set of outcomes (atom + bindings).
   This replaces the former split between ResultSet and ResultBindSet.
   "Plain" evaluation is just projection: outcome.atom. */

typedef enum {
    CETTA_OUTCOME_INLINE = 0,
    CETTA_OUTCOME_ANSWER_REF = 1,
} CettaOutcomeKind;

typedef struct {
    const AnswerBank *bank;
    AnswerRef ref;
    CettaVarMap goal_instantiation;
} OutcomeAnswerRef;

typedef struct Outcome {
    CettaOutcomeKind kind : 8;
    /* The producer's return demand, independent of Atom spelling. A failed
     * interpretation returns EXPRESSION; an earned value stays completed. */
    CettaCallResultForm result_form : 8;
    /* In an observed evaluation, what the answer rests on (read_log.h). */
    CettaReadPath reads;
    Atom *atom;
    Atom *materialized_atom;
    Bindings env;
    VariantInstance variant;
    OutcomeAnswerRef answer_ref;
    /* A conditional answer's delayed goals (CETTA_CALL_SUSPENDED); NULL for
     * an answer that holds outright. */
    Atom *delayed;
} Outcome;

typedef struct OutcomeSet {
    Outcome *items;
    CettaCount len, cap;
    Arena *payload_owner;
    Outcome inline_items[1];
} OutcomeSet;

void outcome_set_init(OutcomeSet *os);
void outcome_set_init_with_owner(OutcomeSet *os, Arena *owner);
void outcome_set_set_owner(OutcomeSet *os, Arena *owner);
void outcome_set_add(OutcomeSet *os, Atom *atom, const Bindings *env);
/* The newest answer holds only while `delayed` holds (CETTA_CALL_SUSPENDED). */
void outcome_set_delay_last(OutcomeSet *os, Atom *delayed);
/* True only after both the value and its active context are retained. */
bool outcome_set_add_move(OutcomeSet *os, Atom *atom, Bindings *env);
void outcome_set_free(OutcomeSet *os);
/* Owned arrays, bindings, variants and payload arenas of a quiescent bag.
 * The enclosing OutcomeSet header belongs to its caller. */
void outcome_set_storage_census(const OutcomeSet *os, CettaStorageCensus *census);
/* Copy a quiescent inline occurrence bag for an owned continuation. One
 * enclosing Atom session preserves sharing between every visible, cached,
 * delayed, logical, variant and Prime occurrence payload. Materialization
 * state, order, multiplicity and set capacity are retained without evaluation.
 * A non-NULL payload owner must map to arena in that session. An absent owner
 * remains absent. AnswerBank references refuse until their owner is transported.
 * destination must be initialized; refusal leaves it and source unchanged.
 * Discard the unpublished session/arenas after refusal. External resources and
 * identity-mapped regions retain their separate caller lifetime contracts. */
bool outcome_set_copy_to_arena(const OutcomeSet *source, OutcomeSet *destination,
    Arena *arena, AtomDeepCopySession *atoms);
/* Same physical occurrence copy, within a still-retained source episode.
 * Reader handles remain qualified by that episode instead of being erased or
 * treated as independently checkpointed resources. */
bool outcome_set_copy_to_episode(const OutcomeSet *source,OutcomeSet *destination,
    Arena *arena,AtomDeepCopySession *atoms);

/* An owned copy of a quiescent Prime search checkpoint. NEW accepts an owning
 * prime-search residual from the current library context and reserves its
 * existing lease until PREPARE or FREE. A busy or unsupported input is never
 * consumed. Source and consulted external Space/program/registry resources
 * remain alive under the same stable, exclusive episode. The preparation is
 * enrolled in the context's existing cleanup registry: context teardown
 * retires its image before dependencies and invalidates the caller-owned
 * shell. The caller must still FREE that shell. Explicit close and context
 * teardown are detected, but must not race these calls.
 *
 * Add every ARENA_PAIR_AT entry (ARENA_PAIR_COUNT entries) to the enclosing
 * injective Atom session before PREPARE, together with each separately
 * prepared recording-group pair and every admitted borrowed external region.
 * Alternatively, select prime_need_recording_copy_forget on that session
 * before PREPARE: bounded recording carriers and the image's recording policy
 * are erased instead of copied. Other observers and the source stay owned by
 * their existing holders. Paid cost accounts and operational state remain.
 * ARENA_PAIR returns the first, control-storage pair. PREPARE copies the
 * complete supported frame/frontier/world/licence packet through that session;
 * it does not run an evaluator transition. Refusal releases the reservation
 * and leaves the original usable. Discard the unpublished session on refusal.
 * On success, release the session before retiring its source pointer keys.
 *
 * PUBLISH gives the image a fresh owning residual handle. Handle-capacity
 * refusal keeps the prepared image for retry, even after source retirement.
 * Publication does not validate source revisions: ordinary resume performs
 * its existing checks and retains an invalidated packet. It does not certify
 * an executable result or replay. Captured logical IDs and paid work stay
 * exact; future fresh IDs still come from the ambient allocator. Copy expense
 * is separate from the copied evaluator account.
 *
 * This profile declines nested/registered children, worker/resource/foreign
 * owners and compiled cache owners. Preserving a recording requires its
 * separately prepared capability in the same session. An owned top episode additionally
 * requires its actual storage holder, initialized private request/region
 * arenas, inactive region stack and no external answer observer. With the Prime stack
 * disabled, NEW returns UNSUPPORTED without consuming its input. Ordinary
 * execution remains available. No new language form is introduced. */
typedef struct CettaPrimeCheckpointCopy CettaPrimeCheckpointCopy;
CettaPrimeCheckpointCopy *cetta_prime_checkpoint_copy_new(
    CettaLibraryContext *context, Atom *residual, CettaContinuationStatus *status);
/* The reserved variant keeps the source lease after successful PREPARE.
 * After releasing the Atom copy session, REPLACE transfers the image into
 * that source's existing native-handle owner under a sole exclusive use.
 * All owning handle aliases keep their identity and resolve the image; the
 * old payload retires without running it. Other acquired uses refuse and
 * retain the staged image for retry. Source close invalidates replacement.
 * FREE abandons the image and releases the reservation. This variant cannot
 * PUBLISH a second producer. External borrowed users remain excluded under
 * the existing stable episode contract. It has the same admission limits as
 * the copier above; this is not concurrent shared-producer migration. */
CettaPrimeCheckpointCopy *cetta_prime_checkpoint_copy_new_reserved(
    CettaLibraryContext *context, Atom *residual, CettaContinuationStatus *status);
bool cetta_prime_checkpoint_copy_arena_pair(
    const CettaPrimeCheckpointCopy *copy, AtomDeepCopyArenaPair *pair);
size_t cetta_prime_checkpoint_copy_arena_pair_count(const CettaPrimeCheckpointCopy *copy);
bool cetta_prime_checkpoint_copy_arena_pair_at(const CettaPrimeCheckpointCopy *copy,
    size_t index, AtomDeepCopyArenaPair *pair);
CettaContinuationStatus cetta_prime_checkpoint_copy_prepare(
    CettaPrimeCheckpointCopy *copy, AtomDeepCopySession *atoms);
CettaContinuationStatus cetta_prime_checkpoint_copy_publish(
    CettaPrimeCheckpointCopy *copy, Arena *arena, Atom **residual);
CettaContinuationStatus cetta_prime_checkpoint_copy_replace(
    CettaPrimeCheckpointCopy *copy, CettaNativeHandleUse *source_use);
const char *cetta_prime_checkpoint_copy_refusal(const CettaPrimeCheckpointCopy *copy);
void cetta_prime_checkpoint_copy_free(CettaPrimeCheckpointCopy *copy);
/* Stage an independent outcome vector through one graph relocation session.
 * The caller owns both vectors until it commits or abandons the staged copy. */
bool outcome_set_relocate_clone(OutcomeSet *dst, const OutcomeSet *src,
                               Arena *owner, AtomDeepCopySession *session);

/* A retained execution of the existing HE canonical frames. Input syntax,
 * complete bindings and captured Need/branch/weight/history carriers are
 * promoted into its storage; source spaces, registry, library
 * context, namespace overrides, cancellation flags, observer hooks and their
 * contexts, and identity-bearing foreign resources are borrowed and must
 * remain live until destruction. This requirement is a
 * caller contract, not an ownership check supplied by this interface.
 *
 * Operations belong to the creating thread. Native callbacks are atomic at
 * this boundary. Advancing may commit their effects; inspection cannot.
 * Source queries retain their existing current-revision semantics.
 *
 * Construction and activation require an ordinary HE caller outside an
 * active transactional payload, including its redirect setup and promotion.
 * On a temporary caller conflict, begin returns NULL, advance returns BUSY,
 * and destroy returns false. They leave the caller's transaction and the
 * retained execution unchanged; the execution can resume after payload
 * cleanup. No cross-region publication permission is supplied here. */
typedef struct CettaHeExecution CettaHeExecution;
typedef enum {
    CETTA_HE_ENTRY_BIND = 0,
    CETTA_HE_ENTRY_EVALUATE,
    CETTA_HE_ENTRY_CALL,
} CettaHeEntry;
typedef enum {
    CETTA_HE_ADVANCED = 0,
    CETTA_HE_CLOSED,
    CETTA_HE_INTERRUPTED,
    CETTA_HE_BUSY,
} CettaHeAdvance;
typedef struct {
    /* Borrowed, exact ordered occurrences; valid until advance or destroy. */
    const OutcomeSet *outcomes;
    size_t frames;
    unsigned top_phase;
    uint64_t advances;
    uint64_t collections;
    CettaEvalCompletion completion;
    bool closed;
    bool interrupted;
} CettaHeExecutionView;

CettaHeExecution *eval_he_owned_begin(Space *space, Registry *registry,
    CettaHeEntry entry, Atom *atom, Atom *type, int fuel,
    const Bindings *bindings, bool preserve_bindings, bool typed);
CettaHeAdvance eval_he_owned_advance(CettaHeExecution *execution);
/* Stop pending work; already committed effects are retained. */
bool eval_he_owned_cancel(CettaHeExecution *execution);
/* Inert inspection neither evaluates nor consumes an occurrence. */
bool eval_he_owned_inspect(const CettaHeExecution *execution,
                          CettaHeExecutionView *view);
/* False for an active owner, another thread, or a payload conflict; no
 * resource is released. */
bool eval_he_owned_destroy(CettaHeExecution *execution);

/* ── ResultSet: public API for top-level results (atoms only) ──────────── */
/* This is the user-facing result type. Internally, the evaluator works
   with OutcomeSet; ResultSet is produced by dropping bindings at the end. */

typedef struct ResultSet {
    Atom **items;
    CettaCount len, cap;
    Atom *inline_items[1];
} ResultSet;

void result_set_init(ResultSet *rs);
void result_set_add(ResultSet *rs, Atom *atom);
void result_set_free(ResultSet *rs);

/* Conditions belong to occurrences. Equal displayed values may have
 * different proofs. Only open occurrences need an entry, and the
 * destination arena owns the entry and both terms. */
typedef struct CettaEvalCondition {
    struct CettaEvalCondition *next;
    CettaCount position;
    Atom *bindings;
    Atom *delayed;
} CettaEvalCondition;

/* Evaluation coverage is separate from the occurrence frontier.  Existing
   callers that only need HE-compatible answers continue to use metta_eval;
   callers making universal or no-more-occurrences claims use EvalOutcome. */
typedef struct EvalOutcome {
    /* Ordered occurrence bag.  Prime retains both ordinary values and
       Error-headed fault occurrences here; compatibility projections may be
       applied only after this exact carrier has been produced. */
    ResultSet results;
    CettaEvalCompletion completion;
    bool budget_limited;
    uint64_t budget_initial;
    uint64_t budget_remaining;
    uint64_t steps_spent;
    uint64_t effect_denials;
    /* PeTTa: whether the evaluator knows which of the directive's Error
       answers were raised and not caught, and whether any was. */
    bool petta_raise_known;
    bool petta_raised_error;
    /* Input: the fuel bounds the depth of each evaluation path, as the
       evaluation without an outcome does, rather than the total number of
       steps; exhausting it on any path still marks the outcome incomplete. */
    bool depth_fuel;
    /* Input: the caller turns an incomplete outcome into its own explicit
       answer, so the incompleteness is not also reported to the enclosing
       evaluation. */
    bool completion_consumed;
    /* Owns retained top-level results or an Observation; released by free. */
    struct CettaPrimeObservationReturn *prime_observation;
    /* A failed Relay type check was reported as a root answer. */
    bool relay_contract_error;
    /* A host can need the map from its own scoped variables to the
     * variables in a suspended proof, even for a ground projection. */
    bool keep_answer_bindings;
    /* tmetta: an arena-owned handle to the incomplete evaluation, if retained. */
    Atom *frontier;
    CettaEvalCondition *conditions;
} EvalOutcome;

typedef enum {
    CETTA_EVAL_ZERO_COMPLETE = 0,
    CETTA_EVAL_NONZERO,
    CETTA_EVAL_ZERO_PENDING,
} CettaEvalZeroStatus;

typedef void (*CettaPrimeNeedAnswerObserver)(
    Atom *answer, const PrimeNeedReceipt *receipt, void *context);
struct PettaPlanNode;


typedef struct CettaPrimeObservationReturn CettaPrimeObservationReturn;
typedef struct {
    CettaContinuationStatus status;
    bool started, initialized, unpublished, normalized, committed;
    CettaCount pending;
    Atom *holder, *projected;
    /* An owned region may retain an irrecoverable conversion/protocol
     * refusal. CAPACITY alone does not distinguish it from an append retry.
     * These fields describe the held top operation, not nested borrowed
     * controllers, and grant neither execution nor lifetime authority. */
    const char *return_refusal;
    bool producer_complete, return_materialized;
    size_t accepted_rows, copied_rows;
    uint64_t remaining_allowance;
    /* Explicitly sliced ordinary return transport. Traversal decisions are
     * separate from controller work and from prices of native copy services. */
    bool copy_pending;
    uint64_t copy_traversal_steps;
    bool preparation_pending;
    uint64_t preparation_steps;
} CettaPrimeObservationState;

/* Optional finite return-service slices, independent of source-controller
 * credit and accepted-return count. Unlimited phases have their limit flag
 * clear. Preparation counts a raw-row conversion, retained Need-reifier
 * transitions and immutable-graph node/edge inspections. Scoped substitution,
 * AnswerRef merge, lookup, constructors, allocation and cleanup have separate
 * primitive prices. */
typedef struct {
    uint64_t preparation, transport;
    bool limit_preparation, limit_transport;
} CettaPrimeReturnSlice;
typedef struct {
    uint64_t preparation, transport;
} CettaPrimeReturnWork;
/* The state is a borrowed view. The outcome and its result arena, library,
 * registry and source Space must remain live through retry or disposal.
 * A pending row is retried without invoking its producer again. */
bool eval_outcome_observation_state(const struct EvalOutcome *outcome,
                                  CettaPrimeObservationState *state);
CettaContinuationStatus eval_outcome_resume_observation(
    struct EvalOutcome *outcome, uint64_t allowance);
/* Opt-in ordinary owned-root transport. Controller allowance adds to its
 * existing retained work bank; unused earlier credit is still available.
 * copy_allowance independently bounds graph traversal
 * decisions for this invocation. A copy pause retains the exact pending
 * answer and returns DEFERRED. A fully copied answer may retry a refused
 * result slot with zero copy allowance. Scalar/memo/allocator/validation and
 * cleanup services have separate costs; this is not a whole-slot time bound.
 * Select an owned root with zero initial allowance to slice its first return.
 * copy_used, when supplied, reports this call's exact traversal debit even
 * when completion releases the observation. Other observation profiles refuse
 * without changing their residual or spending copy allowance. */
CettaContinuationStatus eval_outcome_resume_observation_with_transport(
    struct EvalOutcome *outcome, uint64_t allowance, uint64_t copy_allowance,
    uint64_t *copy_used);
/* NULL selects unlimited return preparation/transport. A zero preparation
 * slice retains an unprepared row; a zero transport slice may still publish
 * an already copied row. No partial term is delivered. Work, if requested,
 * reports this call's actual phase debits even when completion retires its
 * owner. Neither phase allowance is a whole-slot instruction/time bound. */
CettaContinuationStatus eval_outcome_resume_observation_slice(
    struct EvalOutcome *outcome, uint64_t allowance,
    const CettaPrimeReturnSlice *slice, CettaPrimeReturnWork *work);

typedef enum {
    CETTA_PRIME_OWNED_REGION_READ_ONLY_SNAPSHOT_V1 = 1
} CettaPrimeOwnedRegionProfile;
/* Explicit private snapshot semantics for retained native select/once,
 * cost:run and raw native weight forms. A raw weight entry acquires its
 * source with zero initial producer work; resume grants advance that call.
 * Grant exhaustion returns DEFERRED without constructing an Observation.
 * A closed call returns its separate occurrences (including zero results);
 * a genuinely open source cut returns one Observation with its complete
 * residual. Closed return rows preserve their environment until projection.
 * Finite demand keeps the complete residual; cost observation is optional
 * for select/once. Ordinary evaluation is unchanged.
 * As with the ordinary Atom API, the term retains the binding identities
 * chosen when it was formed. Authored text is elaborated at reader ingress;
 * capture does not select a scope policy or re-elaborate existing terms.
 * Source roots/services remain held and quiescent through capture and the
 * synchronous original-registry enrollment/acquisition. The result arena
 * must be detached from hashcons/older generations and stays externally
 * owned through retry/disposal. Owned execution selects its own term
 * universe and detached allocation, restoring caller selections on exit.
 * After admission the
 * caller may detach and retire its context; the original residual remains
 * revoked after close. Unsupported admission performs no producer work or
 * handle issuance, so the caller may choose ordinary execution instead.
 * Inspection counts graph reads/probes and preparation-service invocations;
 * byte_limit bounds acceptance of the complete preparation census, not RSS
 * or an allocator ceiling. Existing fatal allocator paths remain fatal. */
CettaContinuationStatus eval_prime_owned_region_outcome(
    Space *source, Arena *output, Arena *persistent, Registry *registry,
    Atom *expression, CettaPrimeOwnedRegionProfile profile,
    size_t inspection_limit, size_t byte_limit, EvalOutcome *outcome);
/* The complete outcome and receiving arena remain held and quiescent.
 * Counts the actual return/operation/region graph; finish the census's
 * queued visitors before reading completeness or bytes. The caller pays
 * census probes in its enclosing inspection account. Borrowed observations
 * explicitly refuse rather than implying ownership of their services. */
void eval_prime_owned_region_storage_census(const EvalOutcome *outcome,
    CettaStorageCensus *census);

void eval_outcome_init(EvalOutcome *outcome);
/* Explicit experiment boundary. Ordinary evaluation does not install it. */
/* The guards of every space an operation's arguments name, taken together
 * (nothing for an operation that takes them itself). */
void cetta_eval_operand_spaces_hold(CettaGuardSection *section, Atom *head,
                                    Atom **args, uint32_t nargs);
bool cetta_eval_outcome_kernel_call(struct CettaLibraryContext *context, Space *space,
    Arena *arena, Atom *head, Atom **arguments, uint32_t count, CettaCallOutcome *out);

/* A call to the world outside the program.  Where the caller is in a step that
 * may turn out not to have happened, the call is made once, however often the
 * step runs, and its reply is kept (outside_record.h). */
typedef struct CettaOutsideCall {
    struct CettaOutsideCall *around;
    void *step;             /* NULL: nothing is kept of the call */
    Arena *arena;
    Atom *head, **args, *told;
    uint32_t nargs;
    CettaOutsideKind kind;
    Atom *call;             /* ends in TOLD, unless that is NULL */
    size_t question, made;
    bool acts, waits, moves, spaces, ran_code;
    bool polls;             /* it takes what has come, if anything has: only then it acts */
    /* What the step's news is kept from while it acts. */
    _Atomic bool *asked, *news;
} CettaOutsideCall;
/* Before HEAD is called with ARGS, with nothing held.  False: it is not to be
 * called, and *OUT is its reply.  Otherwise _end follows the call, with its
 * reply or with NULL where HEAD turned out to be no operation.  TOLD is NULL for an
 * operation; a relation of another system is told more than ARGS. */
bool cetta_eval_outside_call_begin(CettaOutsideCall *call, Arena *arena,
    Atom *head, Atom **args, uint32_t nargs, Atom *told, CettaCallOutcome *out)
    __attribute__((weak));
void cetta_eval_outside_call_end(CettaOutsideCall *call,
    const CettaCallOutcome *out) __attribute__((weak));
void eval_outcome_free(EvalOutcome *outcome);
/* Derived, deliberately lossy projections of the exact occurrence bag.  The
   projected ResultSets borrow their Atom payloads from `outcome`; callers own
   only the ResultSet arrays and release them with result_set_free. */
void eval_outcome_project_values(const EvalOutcome *outcome, ResultSet *values);
void eval_outcome_project_faults(const EvalOutcome *outcome, ResultSet *faults);
CettaCount eval_outcome_value_count(const EvalOutcome *outcome);
CettaCount eval_outcome_fault_count(const EvalOutcome *outcome);
CettaEvalZeroStatus eval_outcome_zero_status(const EvalOutcome *outcome);
const char *eval_completion_reason(CettaEvalCompletion completion);
/* A native callback with incomplete work terminates its enclosing episode.
 * The first cause remains authoritative through catches and later entries. */
void eval_mark_interrupted(CettaEvalCompletion completion);
uint64_t eval_current_c_stack_budget_bytes(void);
/* Whether what is left of this thread's stack is no more than the evaluator
 * needs to go on.  A walk that calls itself for each level of a term asks it
 * and stops then. */
bool eval_native_stack_low(void) __attribute__((weak));
typedef struct {
    uintptr_t anchor;
    uint64_t budget_bytes;
} CettaEvalCStackBoundary;
/* Capture a service boundary and a budget that leaves room to unwind and
 * publish an evaluator fault before reaching the thread's guard page. */
void eval_c_stack_boundary_capture(CettaEvalCStackBoundary *boundary);

/* ── Evaluation (public API) ───────────────────────────────────────────── */

struct CettaPreparedPureProgram;
/* Library consumers of already evaluated values share the ordinary closed
 * call's dialect, purity, observer and source-currency admission. NULL means
 * run the authored consumer; it never means the callback returned no answer. */
struct CettaPreparedPureProgram *eval_prepare_pure_value_call(
    Space *space, Arena *owner, Atom *call);

/* Exact unary/binary lexical applications over ready values share the pure
 * expression machine used by the relational callable consumer. The owner
 * retains opened source syntax until the program is freed. Execute through
 * program_execute_controlled with those one/two values, not a closed-call
 * rebind. Refusal leaves the ordinary callable application authoritative. */
struct CettaPreparedPureProgram *eval_prepare_pure_lexical_values(
    Space *space, Arena *owner, Atom *callable, uint32_t arity);

/* Each entry owns its mutable query banks and compiled scratch. Reentrant
 * entry suspends that owner; returning restores it. Newly appended structural
 * results are published in `a` before the invocation's storage is released.
 * Identity-bearing foreign resources retain their own lifetime contracts. */
void eval_top(Space *s, Arena *a, Atom *expr, ResultSet *rs);
void eval_top_one_step(Space *s, Arena *a, Atom *expr, ResultSet *rs);
void eval_top_with_registry(Space *s, Arena *a, Arena *persistent, Registry *r, Atom *expr, ResultSet *rs);
/* The same top evaluator with explicit completion. A partial result prefix
 * does not certify exhaustion after fuel, cancellation or service refusal. */
CettaEvalCompletion eval_top_with_registry_completion(Space *space,Arena *arena,Arena *persistent,
    Registry *registry,Atom *expression,ResultSet *results);
#if defined(__has_builtin)
#if __has_builtin(__builtin_stack_address)
#define CETTA_NATIVE_STACK_ADDRESS_BUILTIN 1
#endif
#endif
/* The current native stack address, without requiring a frame. */
static inline uintptr_t cetta_native_stack_here(void) {
#ifdef CETTA_NATIVE_STACK_ADDRESS_BUILTIN
    return (uintptr_t)__builtin_stack_address();
#else
    return (uintptr_t)__builtin_frame_address(0);
#endif
}
/* The native stack address below which typing on this thread asks where the
 * stack ends: a megabyte below where the thread's first directive or branch
 * began, then the evaluator's stack budget below it, then the stack's own end
 * above the service reserve, each read when typing first passes the one
 * before; above every address once a typing stack fault stands.  0 on a
 * thread no evaluation began on. */
extern __thread uintptr_t g_cetta_typing_stack_watch
    __attribute__((visibility("hidden")));
/* The thread's first directive or branch begins at `top`. */
void cetta_typing_stack_watch_from(uintptr_t top);
/* A directive at the top begins without the typing stack fault of the one
 * before. */
void cetta_typing_stack_fault_clear(void);
/* cetta_typing_stack_stops below the watch: reads the next watch, and within
 * the reserve above the stack's end interrupts the current observation with
 * a stack fault, as at the evaluator's frames.  Typing links without the
 * evaluator too, where nothing sets the watch. */
bool cetta_typing_stack_reached(uintptr_t here)
    __attribute__((weak, visibility("hidden")));
/* Typing reads a term to its depth on the native stack.  Whether it stops
 * here: the directive met a typing stack fault already, or the stack ends
 * within the service reserve, which is the fault.  Typing that stops answers
 * nothing, and nothing typed under the fault is kept. */
static inline bool cetta_typing_stack_stops(void) {
    uintptr_t here = cetta_native_stack_here();
    if (__builtin_expect(here < g_cetta_typing_stack_watch, 0))
        return cetta_typing_stack_reached && cetta_typing_stack_reached(here);
    return false;
}
extern __thread bool g_cetta_typing_stack_fault
    __attribute__((visibility("hidden")));

/* An unmetered CLI directive records its completion on the fault path. */
extern __thread CettaEvalEpisode g_eval_session_episode
    __attribute__((visibility("hidden")));
void eval_session_observe_directives(void);
void eval_session_unobserve_directives(void);
CettaEvalCompletion eval_session_directive_settle(void);
static inline CettaEvalCompletion eval_session_directive_completion(void) {
    if (__builtin_expect(
            g_eval_session_episode.completion != CETTA_EVAL_COMPLETE, 0))
        return eval_session_directive_settle();
    return CETTA_EVAL_COMPLETE;
}
void eval_top_with_registry_petta_plan_outcome(
    Space *s, Arena *a, Arena *persistent, Registry *r, Atom *expr,
    const struct PettaPlanNode *plan, EvalOutcome *outcome);
void eval_top_with_registry_outcome(
    Space *s, Arena *a, Arena *persistent, Registry *r, Atom *expr,
    EvalOutcome *outcome, CettaPrimeNeedAnswerObserver observer,
    void *observer_context);

/* Evaluate a proposal in a host-owned HE context. Load trusted program modules
 * before calling; registry/query spaces must be fresh in-memory projections of
 * the exact observation being validated. No live handles or cached state may
 * be supplied. Context must not be concurrently used by another caller.
 * Nested rho evaluation inherits the policy and budget. fuel_limit must be
 * positive. The host must reject any incomplete outcome or effect_denials > 0,
 * then validate closed output before committing a selected proposal. This API
 * performs no durable commitment. Supply an initialized, empty outcome. */
void eval_top_speculative(CettaLibraryContext *context, Space *space,
    Arena *arena, Arena *persistent, Registry *registry, Atom *expression,
    int fuel_limit, EvalOutcome *outcome);
/* Re-entrant callback for both PeTTa predicate providers. An incomplete
 * callback exports no partial atoms. */
bool eval_petta_from_lib_prolog(Arena *a, Atom *expr, ResultSet *results,
                              CettaEvalCompletion *completion);
/* Reclaim completed top-level temporaries. During a callback into an active
 * evaluator this defers cleanup to that caller's completion boundary. */
void eval_release_temporary_spaces(void);
/* The rules that are ready have their turns (waiting_rules.h), each as a form of
 * the program in SPACE.  What follows from a firing answers nobody, so OBSERVE is
 * given only a turn that has failed: incomplete, with an error, or in the
 * program's exit, its atoms made in KEEP.  It says what becomes of the others: they
 * GO ON; they REST for now, and what has begun on other threads is finished; or the
 * program ENDS, and that is stopped too.
 * _turn: a form has been evaluated, and one rule has its turn, or all have where
 * there are several threads for it; none where that was inside another form.
 * _turns: until no rule is ready, false where OBSERVE did not let them go on.
 * _turns_inside: the form that is being evaluated waits for something outside; none
 * in a branch, in a transaction, or while a space is held, where the others could
 * not see what the turns do. */
typedef enum { EVAL_TURNS_GO_ON, EVAL_TURNS_REST, EVAL_TURNS_END } EvalTurnsThen;
typedef EvalTurnsThen (*EvalTurnObserver)(void *context, const EvalOutcome *outcome);
typedef enum { EVAL_TURN_NONE, EVAL_TURN_GIVEN, EVAL_TURN_STOPS } EvalTurnGiven;
EvalTurnGiven eval_waiting_turn(Space *space, Registry *registry, Arena *keep,
                                Arena *persistent, EvalTurnObserver observe,
                                void *context);
bool eval_waiting_turns(Space *space, Registry *registry, Arena *keep,
                        Arena *persistent, EvalTurnObserver observe, void *context);
bool eval_waiting_turns_inside(Arena *keep, EvalTurnObserver observe, void *context);
/* No rule is ready, and this thread sleeps until something has come from outside.
 * False: nothing is due there that a rule waits for, or the wait was interrupted. */
bool eval_waiting_rest(void);
void eval_reset_form_gc_survivor(void);
void eval_set_default_fuel(int fuel);
/* The symbols whose type declarations are written in HE (the standard
 * library's).  In Prime an `Atom` position of such a declaration holds its
 * argument, as in HE; elsewhere in Prime `Atom` is the top type. */
void eval_prime_set_he_signature_heads(const SymbolId *heads, size_t count);
/* Register the HE-authored declarations of a just-loaded library space. */
void eval_prime_set_he_signature_space(Space *library);
/* Heads the Prime evaluator owns for the relational plan (eval.c), and
 * among them `lift`, which the relational machine hands to the evaluator. */
bool cetta_prime_host_intrinsic_head(SymbolId head);
bool cetta_prime_lift_head(SymbolId head);
/* `scope:profile`, a scope declaration evaluated as a query, in Prime. */
bool cetta_prime_scope_declaration_head(SymbolId head);
/* `unquote` (`*`) and its second stage, in Prime: the evaluator opens code
 * itself, elaborating the term it forms. */
bool cetta_prime_open_code_head(SymbolId head);
int eval_get_default_fuel(void);
int eval_current_effective_fuel_limit(void);
bool eval_current_prefer_rationals(void);
bool eval_current_profile_enables_cetta_extensions(void) __attribute__((weak));
bool eval_current_uses_rust_he_compat_semantics(void) __attribute__((weak));
bool eval_current_builtin_allowed(const char *name) __attribute__((weak));
/* Whether HEAD's name has a builtin policy, which lists the profiles that
 * offer it; and whether the active PeTTa session offers such a name (its
 * profile does, or a library it imports enables it). */
bool eval_builtin_symbol_has_policy(SymbolId head) __attribute__((weak));
bool eval_current_builtin_symbol_allowed(SymbolId head) __attribute__((weak));
/* The native modules the active session has imported.  The names a PeTTa
 * session offers come from its profile, which does not change, and from
 * these modules, so they change only when this mask does. */
uint64_t eval_current_module_mask(void) __attribute__((weak));
/* COPY, which only the calling thread's transaction reaches, got a definition. */
void eval_note_copied_definitions(Space *copy) __attribute__((weak));
/* A step that changed what SPACES define ends, still holding them. */
void eval_settle_definitions(Space *const *spaces, size_t count)
    __attribute__((weak));
/* Non-space authority inputs consulted by PeTTa source-plan revalidation
 * (host context, imported foreign capabilities, native/memo admissions,
 * active profile, and symbol table instance). */
typedef struct {
    uint64_t host_identity;
    uint64_t foreign_instance;
    uint64_t foreign_capability_revision;
    uint64_t admission_revision;
    uint64_t symbol_table_instance;
    uint64_t profile_identity;
} CettaPettaPlanAuthority;
static inline bool petta_program_plan_authority_eq(
        const CettaPettaPlanAuthority *left,
        const CettaPettaPlanAuthority *right) {
    return left->host_identity == right->host_identity &&
        left->foreign_instance == right->foreign_instance &&
        left->foreign_capability_revision == right->foreign_capability_revision &&
        left->admission_revision == right->admission_revision &&
        left->symbol_table_instance == right->symbol_table_instance &&
        left->profile_identity == right->profile_identity;
}
void eval_current_petta_plan_authority(CettaPettaPlanAuthority *out) __attribute__((weak));
/* The same for what a question goes by: it is asked while no space is held, and
 * whether it still goes by the same is asked while some are. */
void eval_current_question_authority(CettaPettaPlanAuthority *out) __attribute__((weak));
bool eval_current_pattern_module_enabled(void) __attribute__((weak));
uint32_t eval_current_pattern_control_arity(SymbolId head) __attribute__((weak));
uint32_t eval_current_pattern_operation_arity(SymbolId head) __attribute__((weak));
uint64_t eval_current_native_observer_mask(void) __attribute__((weak));
SymbolId eval_current_pattern_head(SymbolId head) __attribute__((weak));
Space *eval_resolve_space_read(Space *space) __attribute__((weak));
/* The space that SPACE_REF names in ROOT, for those who will write there later on;
 * a name gets one now where the language gives names their spaces like that.  NULL:
 * there is none, or none that can be written. */
Space *eval_space_to_write(Space *root, Arena *arena, Atom *space_ref) __attribute__((weak));
/* ATOM comes to SPACE as add-atom puts it there.  The error that refuses it, or NULL. */
Atom *eval_space_put(Space *root, Arena *arena, Space *space, Atom *atom) __attribute__((weak));
/* One atom of SPACE that matches PATTERN is taken, as remove-atom takes it: whether
 * there was one, or an ERROR. */
bool eval_space_take(Space *root, Arena *arena, Space *space, Atom *pattern,
                     Atom **error) __attribute__((weak));
/* What is put off until the transaction that the caller is in has ended, which may fail or
 * begin again.  Outside one these answer false, and the caller does it at once.
 *
 * DEED is done when that transaction is committed and all those around it are, in the
 * order in which they were put off.  Where one of them fails or begins again it is not, and
 * is told so: STANDS is false.  SINCE: the transaction in which that has begun outside which
 * it is about, or 0; where that one fails, or one around it, DEED is done, too.  TURN,
 * unless it is NULL, is that of the thing outside which CONTEXT is: whoever commits has it
 * until DEED is done, and SUBJECT changes with the commit (eval_outside_changed). */
typedef void EvalDeed(void *context, uint64_t subject, Space *space, bool stands);
bool eval_once_committed(EvalDeed *deed, CettaTurn *turn, void *context, uint64_t subject,
                         Space *space, uint64_t since) __attribute__((weak));
/* A step has asked CONTEXT, a thing outside whose turn the caller has, about SUBJECT, or
 * that changes there: whoever had asked begins again, as with a name. */
void eval_outside_asked(const void *context, uint64_t subject) __attribute__((weak));
void eval_outside_changed(const void *context, uint64_t subject) __attribute__((weak));
/* The transaction that the caller is in, and the outermost one around it, by number: what
 * begins later has a greater one, and what begins again keeps its own.  0: there is none. */
uint64_t eval_transaction_number(uint64_t *outermost) __attribute__((weak));
/* The number of the transaction that the caller is in, or 0, which loads the file that TABLE
 * knows by NAME, and tells it how it has ended (cetta_library_settle_files). */
uint64_t eval_transaction_loads(const void *table, SymbolId name) __attribute__((weak));
/* Whether the caller is in the transaction with this NUMBER, or in one inside it. */
bool eval_transaction_around(uint64_t number) __attribute__((weak));
/* LET_GO is called after all of those, once the transaction that the caller is in has failed
 * or the outermost one around it is over, however often that had to start again; if
 * OUTERMOST, only then. */
bool eval_once_over(CettaOutsideLetGo *let_go, void *context,
                    uint64_t subject, bool outermost) __attribute__((weak));
/* Whether DEED has been put off here for SUBJECT; then SPACE, unless it is NULL, gets the
 * space of the last one. */
bool eval_put_off(EvalDeed *deed, const void *context, uint64_t subject,
                  Space **space) __attribute__((weak));
/* What SPACE is to the transaction that the caller is in: the copy that it
 * has written, which is made now if it WRITES, or SPACE itself. */
Space *eval_transaction_space(Space *space, bool writes) __attribute__((weak));
/* Every space among ARGS is one whose rows are all its own: a transaction's that lies over
 * another becomes a copy.  False: there was no memory for it. */
bool eval_operand_spaces_fill(Atom **args, uint32_t nargs) __attribute__((weak));
/* The same of SPACE, as eval_resolve_space_read gives it, for one that stands inside an
 * argument. */
Space *eval_whole_space_read(Space *space) __attribute__((weak));
/* The space that ATOM names where a name is a value of its own, as in PeTTa. */
Space *eval_named_space(const Atom *atom, bool writes) __attribute__((weak));
/* The space that SPACE is a transaction's own copy of, or SPACE itself. */
Space *eval_original_space(Space *space) __attribute__((weak));
/* A file is about to be loaded into SPACE.  Where the calling thread has made that for a new
 * name, the other branches know it by its name from now on. */
void eval_import_begins(Arena *a, Space *space) __attribute__((weak));
/* The rules that wait at SPACE, as a space that the caller may change; NULL where none
 * ever has. */
Space *eval_waiting_rules(Space *space) __attribute__((weak));
/* The innermost transaction that the caller is in, or NULL; and the space whose waiting
 * rules LIST holds as that transaction LEVEL has them, or as they are if LEVEL is NULL.
 * NULL for any other space. */
const void *eval_transaction_level(void) __attribute__((weak));
const Space *eval_rules_home(Space *list, const void *level) __attribute__((weak));
/* The row ID that the transaction LEVEL has written to its copy of SPACE, as others know it. */
AtomId eval_row_outside(const void *level, Space *space, AtomId id) __attribute__((weak));
/* The space that ATOM is or names, as an operation reads or writes it that is
 * given ATOM; NULL: there is none. */
static inline Space *eval_operand_space(const Atom *atom, bool writes) {
    if (atom && atom->kind == ATOM_SYMBOL)
        return eval_named_space ? eval_named_space(atom, writes) : NULL;
    Space *space = atom && atom->kind == ATOM_GROUNDED &&
        atom->ground.gkind == GV_SPACE ? atom->ground.ptr : NULL;
    return space && eval_transaction_space ? eval_transaction_space(space, writes)
                                           : space;
}
/* Resolve the captured transactional state view. This supplies neither an
 * owner lifetime nor permission to mutate the returned resource. */
StateCell *eval_resolve_state_read(StateCell *cell) __attribute__((weak));
/* Resolve a transactional view and register its live-space dependency with
 * every active retained/native observer. Ordinary execution has a cold
 * no-observer fast path. */
Space *eval_observe_space_read(Space *space) __attribute__((weak));
/* A synchronous borrowed observer of the existing evaluator read hooks.
 * Nested scopes all receive the original tokens. Returning false marks the
 * active evaluation incomplete; it never denotes an empty result. Resource
 * owners outlive the observation and any retained validation of its tokens. */
struct StateCellImage;
struct CettaEvalPayloadFrame;
typedef struct {
    CettaReadPath path;
    bool did;               /* the code had done something by then */
} CettaEvalAnswerPath;
typedef struct {
    CettaEvalAnswerPath *items;
    size_t len, cap;
} CettaEvalAnswerPaths;
/* The run of code that may only look.  It is stopped where it would do something, and
 * that stays undone. */
typedef struct {
    _Atomic bool stopped;
    CettaEvalCancellationScope cancellation;
    CettaEvalEpisode episode;
} CettaEvalOnlyLooks;
typedef struct CettaEvalReadScope {
    bool (*observe)(void *context, SpaceReadToken read);
    void *context;
    struct CettaEvalReadScope *previous;
    bool incomplete;
    /* The code has done something: it has changed a space or a state, made one,
     * printed, or asked outside what may be otherwise the next time.  Or it
     * has asked for a change of a space or a state, whether or not there was
     * anything to change.  An observer of several questions clears both. */
    bool acted, wrote;
    /* A symbolic location may have no backing Space yet. */
    bool (*location)(void *context, Atom *name, Atom *pattern, SpaceReadToken created);
    /* IMAGE was read, or this invocation replaced it by WRITTEN. */
    bool (*state)(void *context, StateCell *cell, struct StateCellImage *image,
                  struct StateCellImage *written);
    /* REVISION was read, or this invocation replaced it. */
    bool (*named)(void *context, Registry *registry, const Atom *name,
                  uint64_t revision, bool written);
    /* An explicit query can depend on only part of an append-only prefix.
     * It read the space as it stood at AT, when not NULL, and not as READ
     * names it (a later leg of a conjunction). */
    bool (*match)(void *context, SpaceReadToken read, Atom *pattern,
                  const SpaceEntry *at);
    /* Evaluation in a space consults its equations and declarations, and no
     * other atom of it.  Without this hook it has read the whole space. */
    bool (*program)(void *context, SpaceReadToken read);
    /* A memoized or tabled function gave an answer it keeps while what
     * functions remember stands at MEMORY.  Without this hook the observer
     * is told what the answer was once made of. */
    bool (*remembered)(void *context, uint64_t memory);
    /* A synchronous mutation during the question. Its old revision
     * distinguishes a write to the observed state from a later write
     * following an intervening change by another evaluator. */
    bool (*written)(void *context, Space *space, uint64_t before);
    /* CHANGE, of which the journal of SPACE says so, is a part of the mutation
     * that WRITTEN hears of next. */
    void (*stepped)(void *context, Space *space, const SpaceChange *change);
    /* SPACE ends, in which there is still a point to read from. */
    void (*ended)(void *context, const Space *space);
    const void *transaction;
    /* The number of the first space that was made after it began, and its own among all. */
    uint64_t next_space, number;
    /* The payload the observation began in, or NULL. One that began later
     * reads through views of its own, which are freed with it: here they
     * stand for what they were made of. */
    const struct CettaEvalPayloadFrame *payload;
    /* An observer that asks what each answer rests on sets ANSWERS. Its
     * callbacks put their reports on LOG's present path (read_log.h), and
     * answers->items[i] is then the path of the i-th value received; a
     * value received past them rests on the path when it is. The evaluation
     * asked for them takes ANSWERS away while it runs, since what it
     * evaluates on its way has answers of its own. ENTERED is where the
     * observation began. */
    CettaEvalAnswerPaths *answers;
    CettaReadLog *log;
    CettaReadMark entered;
    /* Set before the scope is left when an answer handed on to an enclosing
     * observer names a path in it. */
    bool keeps_paths;
    /* The value set the answers are received in, and their paths; borrowed. */
    const ResultSet *destination;
    CettaEvalAnswerPaths *received;
    /* Where this is given, the code may only look. */
    CettaEvalOnlyLooks *looks;
} CettaEvalReadScope;
void eval_read_scope_enter(CettaEvalReadScope *scope);
void eval_read_scope_leave(CettaEvalReadScope *scope);
void eval_note_space_write(Space *space, uint64_t before) __attribute__((weak));
void eval_note_space_change(Space *space, const SpaceChange *change) __attribute__((weak));
void eval_note_space_end(const Space *space) __attribute__((weak));
void eval_note_prime_control_space_end(const Space *space) __attribute__((weak));
/* The code that runs has done something that no change of a space or a state
 * tells. */
void eval_note_act(void) __attribute__((weak));
/* It is about to: false where it may only look, and then it must not. */
bool eval_may_act(void) __attribute__((weak));
/* Evaluate the stored code of an interaction request through the ordinary
 * complete-frontier host boundary. The caller owns its request and observer. */
bool eval_interaction_values(Space *space, Arena *arena, Atom *expression,
    Atom ***values_out, size_t *len_out, Atom **error_out);
bool eval_current_profile_enables_dependent_telescope(void) __attribute__((weak));
/* Native call boundaries consult this only after a producer has recorded
 * its own fault. It never classifies an arbitrary Error-shaped value. */
bool eval_current_uses_failure_values(void) __attribute__((weak));
/* Called only on a producer's native raised edge, before legacy projection.
 * An explicit dynamic observer may retain that edge for its own handler. */
bool eval_outcome_kernel_native_raise(Atom *diagnostic) __attribute__((weak));
bool eval_outcome_kernel_capture_active(void) __attribute__((weak));

/* Capability-authorized head write/remove entry points used by `lib/seal`
 * (`seal:head-add` and `seal:head-remove`).  Returns true on success; on
 * refusal sets `*seal_reason_out` (for `(SealFault REASON)`) or `*error_out`. */
struct CettaSealObject;
bool eval_authorized_head_space_add(
    Space *target, Arena *arena, Atom *call, Atom *payload,
    struct CettaSealObject *facet, const char **seal_reason_out,
    Atom **error_out) __attribute__((weak));
bool eval_authorized_head_space_remove(
    Space *target, Arena *arena, Atom *call, Atom *payload,
    struct CettaSealObject *facet, const char **seal_reason_out,
    Atom **error_out) __attribute__((weak));
/* The type stamp store (space.c) keeps typings across inferences where the
 * evaluator vouches for an atom's arena.  eval_type_stamp_scope says whether
 * the current evaluation may, and names the language and profile it types
 * under; eval_type_stamp_atom_epoch gives the identity and current reset
 * epoch of the arena that holds `atom`. */
bool eval_type_stamp_scope(uint64_t *scope) __attribute__((weak));
bool eval_type_stamp_atom_epoch(const Space *space, const Atom *atom,
                                uint32_t *arena, uint64_t *epoch)
    __attribute__((weak));
CettaLanguageId eval_current_language_id(void) __attribute__((weak));
unsigned eval_admitted_rule_forms(void);

/* HE types a declared head at every arity. Other callers ask whether
 * the reached arity has a signature. */
static inline bool cetta_call_untyped(Space *space, CettaLanguageId language,
                                     SymbolId head, CettaExprLen arity) {
    return language == CETTA_LANGUAGE_HE
        ? !space_head_declares_type(space, head)
        : !space_head_has_arrow_signature(space, head, arity);
}

static inline SpaceTypeReading cetta_type_reading(CettaLanguageId language) {
    return language == CETTA_LANGUAGE_PETTA
        ? SPACE_TYPES_WRITTEN_DISTINCT : SPACE_TYPES_SCHEMATIC_IN_ORDER;
}

CettaLanguageId eval_set_active_language_id(CettaLanguageId next) __attribute__((weak));
/* The error a minimal instruction answers for arguments outside `expected`:
 * (Error <call> "expected: <expected>, found: <call>"). */
Atom *cetta_call_signature_error(Arena *a, Atom *call, const char *expected);
/* Whether the running PeTTa version is of the typed line (1.1.c). */
bool eval_current_petta_typed_line(void) __attribute__((weak));
/* Whether the program extends a classifier PeTTa's typed-call guard
 * evaluates (get-type, get-metatype) with an equation at its one-input arity
 * that can run; a protected default-program definition cannot. */
bool eval_petta_classifier_extended(Space *space, SymbolId classifier)
    __attribute__((weak));
/* Whether head/arity has a trusted version of its typed relation in the
 * running PeTTa program that enters on arguments each passing its guard and
 * ground (PETTA_CONTRACT_ENTRY_ANY or _GROUND), matching no space by name;
 * *range_proved then tells whether the version proves its range. */
bool eval_petta_structural_version(Space *space, SymbolId head,
                                   uint32_t arity, bool *range_proved,
                                   Atom **instances, Arena *instance_arena)
    __attribute__((weak));
/* Whether VALUE passes PeTTa's typed-call guard at the closed TYPE exactly
 * once, by the intrinsic type service's bound query. */
bool eval_petta_value_typed_once(Space *space, Atom *value, Atom *type)
    __attribute__((weak));
/* Whether the active session is PeTTa's ai profile, whose type relation types
 * an application of a function by its tuple type only (sealed sorts). */
bool eval_petta_sealed_sorts(void) __attribute__((weak));
bool eval_uses_fork_he_laws(void) __attribute__((weak));
/* Whether HEAD names a function in PeTTa: the program defines an equation
 * headed by it, or it is a registered builtin.  These are the symbols whose
 * get-metatype is Grounded, the truth values aside. */
bool eval_petta_head_is_function(Space *space, SymbolId head)
    __attribute__((weak));
bool eval_petta_visit_function_heads(
    bool (*visit)(void *context, SymbolId head), void *context)
    __attribute__((weak));
/* The shared profile-aware HE type inference engine. Returned arrays are heap
   allocated and must be freed by the caller; atoms live in `a`. */
uint32_t eval_get_atom_types_profiled(Space *s, Arena *a, Atom *atom,
                                      Atom ***out_types);
/* Whether a symbol or expression may require a declared or tuple
 * typing beyond the operand kinds the machine can decide. */
bool eval_he_value_typed(Space *space, Atom *value);
/* An equality needs the full HE check when a declaration or tuple
 * typing on one side could exclude the other. */
bool eval_he_equality_needs_check(Space *space, Atom *left, Atom *right);
/* The same profile-aware judgment without publishing the subject or result in
   the persistent memo.  Use for nursery-owned machine values whose identities
   are intentionally shorter-lived than the evaluation episode. */
uint32_t eval_get_atom_types_profiled_transient(
    Space *s, Arena *a, Atom *atom, Atom ***out_types);
/* Whether `atom` is a symbol whose types, as the transient judgment reports
   them in `s`, are %Undefined% for as long as the declarations of `s` are
   unchanged: no type annotation in `s` names it, it is not a registry token,
   and its dialect gives it no intrinsic type.  An inference budget can only
   truncate that answer to no types. */
bool eval_symbol_type_undefined(Space *s, Atom *atom);
/* The space an operand denotes, through the registry; NULL otherwise. */
Space *prime_public_space_argument(Arena *arena, Atom *atom);
/* Add a record a scoped judgment published to its theory space, and
 * admit it there. */
bool eval_admit_scoped_record(Space *space, Arena *arena, Atom *record);
/* In Prime, why a name is a protected original or an implementation form
   without an installed editable definition. Standard public bindings may
   be extended or replaced; qualified originals retain their meaning. */
const char *cetta_prime_reserved_name_reason(Atom *name);
/* In Prime, `(Error atom (reserved-name N reason))` when `atom` is an
   equation or a type declaration for such a name N; NULL otherwise. */
Atom *cetta_prime_reserved_definition_error(Arena *a, Atom *atom);
/* Whether `space` is the program's root space, where the public naming
   policy applies. A separately interpreted theory owns its constants. */
bool cetta_prime_space_is_program_space(const Space *space);
uint32_t eval_get_atom_types_profiled_budgeted(
    Space *s, Arena *a, Atom *atom, Atom ***out_types,
    CettaTypeInferenceBudget *budget);
uint32_t eval_get_atom_types_structural_profiled(Space *s, Arena *a,
                                                 Atom *atom,
                                                 Atom ***out_types);
uint32_t eval_get_atom_types_structural_profiled_budgeted(
    Space *s, Arena *a, Atom *atom, Atom ***out_types,
    CettaTypeInferenceBudget *budget);
uint64_t eval_current_max_rational_digits(void);
uint32_t eval_current_num_threads(void);
void eval_set_library_context(CettaLibraryContext *ctx);
/* Preserve the loaded standards and install editable native delegates. Call
 * after standard type declarations and before loading the user's program. */
bool eval_prime_install_standard_library(Space *space, Arena *arena);
/* Select an existing invocation context without initializing its options.
 * The scoped caller restores the returned context before yielding. */
CettaLibraryContext *eval_swap_library_context(CettaLibraryContext *next);
/* Scoped host entry preserves the engine's own options. The returned
 * context is reinstalled by the caller at the end of this execution. */
CettaLibraryContext *eval_exchange_library_context(CettaLibraryContext *ctx);
CettaLibraryContext *eval_current_library_context(void);
/* The live application root of the current top evaluation. Observation only;
 * callers retain no lifetime/authority by saving this borrowed pointer. */
Space *eval_current_root_space(void);

/* A Prime typing judgment, or Prime's `get-type`, is in progress.  An entry
 * to HE's type engine made inside one is counted for the census.  Evaluation
 * that a judgment asks for is not part of it: suspend clears the mark and
 * returns it, resume restores it. */
void eval_prime_judgment_enter(void);
void eval_prime_judgment_leave(void);
uint32_t eval_prime_judgment_suspend(void);
void eval_prime_judgment_resume(uint32_t depth);
void eval_prime_judgment_note_he_engine(void);

/* Evaluate one closed request of the hosted HOL Light checker's own
 * operations in its private space.  False, with a reason, when the checker
 * cannot be loaded, is already running, or gives no single answer. */
/* The hosted LF kernel: the same contract as the HOL Light checker above. */
bool eval_prime_lf_guest_evaluate(Arena *a, Atom *request,
                                  Atom **answer_out, Atom **reason_out);
bool eval_prime_hol_guest_evaluate(Arena *a, Atom *request,
                                   Atom **answer_out, Atom **reason_out);
bool eval_prime_hol_guest_running(void);
Atom *eval_materialize_runtime_value(Space *, Arena *, Atom *);
/* Called after retained computations have released any named lock. */
void eval_named_mutex_registry_free(CettaLibraryContext *);
bool eval_named_mutex_acquire(CettaLibraryContext *, Arena *, Atom *, void **);
void eval_named_mutex_release(void *);

/* Rhometta deferred payload mode: each payload evaluates against a
 * sibling-isolated transactional snapshot.  The flag marks that context; the
 * owner epoch distinguishes payload-local scratch from shared resources. */
bool eval_set_payload_transactional(bool v);
bool eval_payload_transactional(void);
/* Open a quoted deferred payload with its host's ordinary code-opening
 * semantics. Prime preserves its authored ownership and freshens owned names;
 * opening does not execute the code or grant permission to execute it. */
Atom *eval_open_payload_code(Arena *arena, Atom *quoted);
/* A payload's named states: those it writes stay in REGISTRY, its own, and
 * any other it reads as the program around it does, whose registry is
 * OUTSIDE. */
typedef struct EvalPayloadStates {
    Registry *registry;
    Registry *outside;
    Registry *worker;
    struct EvalPayloadStates *outer;
} EvalPayloadStates;
void eval_payload_states_enter(EvalPayloadStates *states, Registry *registry,
                               Registry *outside);
void eval_payload_states_leave(EvalPayloadStates *states);
uint64_t eval_set_payload_owner_epoch(uint64_t epoch);
uint64_t eval_payload_owner_epoch(void);
uint64_t eval_next_payload_owner_epoch(void);
/* Successful begins nest; end releases only the current scratch inventory
 * and restores the parent's maps. A failed begin leaves its parent intact. */
bool eval_payload_redirects_begin(Arena *owner);
void eval_payload_redirects_end(void);
/* A frame retains its parent redirects, scratch resources and complete
 * captured Need environment independently of activation. A validity lease
 * detects retirement/reset of borrowed invocation banks without retaining a
 * frame-bank cycle. Output, State/Space and service owners remain caller-held.
 * Frames and activation scopes stay on their creating thread. */
typedef struct CettaEvalPayloadFrame CettaEvalPayloadFrame;
typedef struct {
    CettaEvalPayloadFrame *previous, *entered;
} CettaEvalPayloadScope;
CettaEvalPayloadFrame *eval_payload_frame_open(Arena *owner);
bool eval_payload_frame_enter(CettaEvalPayloadFrame *frame,
                               CettaEvalPayloadScope *scope);
void eval_payload_frame_leave(CettaEvalPayloadScope *scope);
void eval_payload_frame_close(CettaEvalPayloadFrame *frame);
/* Read the world captured when this selected frame opened. The frame owns
 * its environment; retirement or reset of borrowed invocation banks refuses
 * before reading. External resource/service owners stay caller-held.
 * False is service refusal, never permission for a physical-cell fallback.
 * Neither slot is executed. */
bool eval_payload_frame_source_state(CettaEvalPayloadFrame *frame,Arena *arena,
    StateCell *cell,Atom **value,Atom **content_type);
/* Optional ordinary Prime stack provider for the rho payload protocol. The
 * caller keeps source services selected on every open/step/close. Its grant
 * counts stack/return phases, not the work of atomic native operations. */
struct RhocalcPayloadProvider;
const struct RhocalcPayloadProvider *eval_prime_payload_provider(void);
/* Ordinary synchronous Prime evaluation with per-result logical resource
 * views retained until close, including builds without the stack provider.
 * NULL selects the existing evaluator for other language profiles. */
const struct RhocalcPayloadProvider *eval_payload_synchronous_provider(void);
bool eval_payload_note_space_redirect(Space *orig, Space *redirect);
bool eval_payload_note_state_redirect(StateCell *orig, StateCell *redirect);
bool eval_payload_track_scratch_space(Space *space);
bool eval_payload_track_scratch_state(StateCell *cell);
/* Track a `new-space`-created space (persistent-arena struct) so its heap
 * internals are released at session teardown; eval_cleanup_owned_new_spaces
 * frees the ones not bound in the registry (registry-bound ones are freed by
 * the registry teardown pass). Return false before exposing an unowned
 * initialized shell; cleanup ownership does not publish its contents. */
bool eval_track_new_space(Space *space);
/* Construct the existing arena-held ordinary Space value for language
 * adapters. Copies retain the same managed Space lifetime. */
Atom *eval_new_managed_space(Space *source, Arena *arena);
typedef struct CettaEvalResources CettaEvalResources;
typedef struct CettaEvalGc CettaEvalGc;
CettaEvalGc *eval_resources_collector(CettaEvalResources *);
CettaEvalGc *eval_collector_exchange(CettaEvalGc *);
struct PettaProgram;
CettaEvalResources *eval_resources_new(void);
void eval_resources_set_native_memory(CettaEvalResources *, CettaNativeMemory *);
CettaEvalResources *eval_resources_exchange(CettaEvalResources *);
/* The session retires registry-owned spaces separately. Their identities
 * remain in the registry until these tracked resources have been released. */
void eval_resources_free(CettaEvalResources *, struct PettaProgram *, Registry *, Space *);
void eval_cleanup_owned_new_spaces_for_current_thread(void);
void eval_drain_owned_new_spaces_for_current_thread(void);
void eval_match_decision_cache_free_for_current_thread(void);
void eval_profiled_type_cache_free_for_current_thread(void);
void eval_cleanup_owned_new_spaces(Registry *registry, Space *root);
CettaCount eval_payload_space_redirect_count(void);
bool eval_payload_space_redirect_at(CettaCount idx, Space **orig,
                                    Space **redirect);
CettaCount eval_payload_state_redirect_count(void);
bool eval_payload_state_redirect_at(CettaCount idx, StateCell **orig,
                                    StateCell **redirect);
Registry *eval_current_registry(void) __attribute__((weak));
/* Base PeTTa protects the default program's static primitive predicates.
 * Named owners and extended profiles admit their own equations. */
bool eval_petta_builtin_definition_protected(
    Registry *registry, Space *space, SymbolId head, CettaExprLen input_arity);
Atom *eval_petta_builtin_definition_error(
    Arena *arena, Registry *registry, Space *space, Atom *equation);

Arena *eval_current_persistent_arena(void);
Space *eval_space_snapshot_clone(Space *src, Arena *a);
/* `atom` with each registry token bound in `registry` replaced by its value,
   as HE's tokenizer replaces a token when a module's text is read: the
   module's own `&self` and the tokens its code has bound so far.  `atom`
   itself when nothing is bound. */
Atom *eval_capture_registry_tokens(Registry *registry, Arena *a, Atom *atom);
/* How the texts in named languages are read, (NAME# "TEXT" $x ...) in the
 * data raw_source_region.h describes.  The value REGISTRY binds NAME to is
 * the language, and (lang:read-region LANGUAGE TEXT DEPTH), evaluated in
 * SPACE (NULL: the space of the running evaluation), says what TEXT is, for
 * a fence of DEPTH #.  (LangTermV1 TERM) is the term that takes the text's
 * place, with the program's $x where TERM has (LangHoleV1 "x").
 * (LangTextRefusedV1 MESSAGE) is a mistake in the program's text: the form
 * is not read, and REFUSED holds the name with its fence, the text and the
 * message.  After any other answer, and for a name bound to nothing, the
 * form keeps its data. */
typedef struct {
    Registry *registry;
    Space *space;
    Arena *persistent;
    Atom *refused;
} CettaRegionReader;
/* The words "error: NAME#: MESSAGE" of a refused text. */
void eval_print_refused_region(FILE *out, const CettaRegionReader *regions);
/* Put the HE whole-word tokens, including &-names, into a newly read form,
 * and read its texts in named languages; a NULL registry has no words, NULL
 * regions leave the texts.  What is put in is not traversed or interpreted
 * as further source text.  Returns `atom` itself when nothing in it changes,
 * NULL when a text is refused. */
Atom *eval_read_registry_words(Registry *registry, CettaRegionReader *regions,
                               Arena *a, Atom *atom)
    __attribute__((weak));

/* Nonexecuting Prime judgment view in the active owned world. Inspection
 * follows only permitted immutable origins; explicit promises stay values.
 * A refused traversal leaves the operand opaque. Protocol consumers must
 * validate the resulting shape, and retain the original stored artifact as
 * their admission identity. The caller retains its payload/world lifetime. */
Atom *prime_public_operand_syntax(Arena *arena, Atom *atom);
/* Copy a top-level HE form into its evaluation arena while reading its names.
 * Inserted values are copied without applying the reader to their contents. */
Atom *eval_copy_read_registry_form(Registry *registry, CettaRegionReader *regions,
                                    TermUniverse *universe, Arena *a, AtomId form);
/* The same for a stored form: the id of the form as read, which is `form`
 * itself when nothing in it is bound, without decoding unchanged forms.
 * Changed forms use the existing value ownership/admission path through
 * `storage`. Admission failure returns NONE. */
AtomId eval_read_registry_words_id(Registry *registry, CettaRegionReader *regions,
                                   TermUniverse *universe,
                                   Arena *scratch, Arena *storage, AtomId form);

/* Visit each distinct free variable of an executable expression in lexical
 * occurrence order.  Binder policy is shared with evaluator closure/env
 * projection so machines do not publish lexical locals as query answers. */
typedef bool (*CettaFreeVariableVisitor)(
    void *context, VarId var_id, SymbolId spelling,
    Atom *name_key);
bool eval_visit_lexical_free_variables(
    Atom *expression, CettaFreeVariableVisitor visitor,
    void *context);

/* Callability metadata for an extended-profile occurrence program. This is
 * a name classification, not a global builtin or an arity/effect licence. */
bool eval_native_weight_head(SymbolId head);

/* Internal: evaluate an atom fully (recursive).
   type is the expected type (NULL means %Undefined%). */
void metta_eval(Space *s, Arena *a, Atom *type, Atom *atom, int fuel, ResultSet *rs);
/* Evaluate through the same engine as metta_eval while also reporting whether
   the returned frontier is complete for the supplied resource bound. */
/* he-dtt under automatic type checking: the errors of a form added to the
 * program, none when it is typed (or the profile does not check forms). */
uint32_t eval_he_dtt_added_errors(Space *s, Arena *a, Atom *form,
                                  ResultSet *errors);
/* he-dtt under automatic type checking: the errors of a query, none when it
 * has a valid typing (or the profile does not check queries). */
uint32_t eval_he_dtt_query_errors(Space *s, Arena *a, Atom *query,
                                  ResultSet *errors);
void metta_eval_outcome(Space *s, Arena *a, Atom *type, Atom *atom, int fuel,
                        EvalOutcome *outcome);

/* ── Legacy aliases (transitional, will be removed) ────────────────────── */
/* These exist so that the refactor can proceed incrementally.
   metta_eval_bind and metta_call_bind will be merged into the
   OutcomeSet-based engine. During transition, both old and new types
   are available. */

typedef Outcome ResultWithBindings;
typedef OutcomeSet ResultBindSet;

static inline void rb_set_init(ResultBindSet *rbs) { outcome_set_init(rbs); }
static inline void rb_set_add(ResultBindSet *rbs, Atom *atom, Bindings *b) {
    outcome_set_add(rbs, atom, b);
}
static inline void rb_set_free(ResultBindSet *rbs) { outcome_set_free(rbs); }

bool cetta_petta_profile_admits_data_and_as_patterns(void);
bool cetta_petta_data_op_applies(SymbolId head);
/* A block stores the authored equations. Its executable forms alias
 * ATOM_IDS unless the block has a lambda to close. */
AtomId *cetta_petta_prepare_declarations(
    Space *space, TermUniverse *universe, AtomId *atom_ids, int atom_count, Arena *arena);
void cetta_petta_prepare_document_forms(
    Space *space, TermUniverse *universe, AtomId *atom_ids, int atom_count);
bool cetta_petta_source_head_resolves_in_engine(SymbolId head, CettaExprLen nargs);
bool cetta_petta_head_names_extension(SymbolId head);
bool cetta_petta_source_head_has_runtime_meaning(
    Space *space, SymbolId head, CettaExprLen nargs);

#endif /* CETTA_EVAL_H */
