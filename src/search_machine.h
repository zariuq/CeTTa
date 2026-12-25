#ifndef CETTA_SEARCH_MACHINE_H
#define CETTA_SEARCH_MACHINE_H

#include "atom.h"
#include "match.h"

/*
 * Context-role seam for the post-SymbolId runtime split.
 *
 * Positive example:
 *   - SearchContext owns branch-local speculative bindings, rollback marks,
 *     and scratch allocation.
 *
 * Negative example:
 *   - Repeating ad hoc `bindings_builder_save/rollback` and `arena_mark/reset`
 *     pairs across evaluator hot paths.
 */

typedef struct {
    uint32_t bindings_mark;
    ArenaMark scratch_mark;
    bool has_scratch_mark;
} ChoicePoint;

typedef struct {
    Arena *scratch_arena;
    BindingsBuilder bindings;
    Arena owned_scratch_arena;
    bool owns_scratch_arena;
} SearchContext;

/*
 * Algebraic branch-storage seam shared by evaluator backends.
 *
 * Capacity describes ownership, not traversal order.  A depth-first,
 * breadth-first, valuation-driven, or learned controller may request any
 * storage mode; the weakest component of the concrete evaluator state decides
 * which mode is physically admissible.
 *
 * Positive example: immutable syntax plus independently owned ABT state may
 * admit an owned frontier.  Negative example: a live transaction with no
 * snapshot operation remains inline-only even when the controller asks for
 * breadth-first order.
 */
typedef enum {
    CETTA_BRANCH_CAPTURE_INLINE_ONLY = 0,
    CETTA_BRANCH_CAPTURE_ONE_SHOT,
    CETTA_BRANCH_CAPTURE_MULTI_SHOT,
} CettaBranchCaptureCapacity;

typedef enum {
    CETTA_BRANCH_STORAGE_INLINE = 0,
    CETTA_BRANCH_STORAGE_EXCLUSIVE_ONE_SHOT,
    CETTA_BRANCH_STORAGE_OWNED_MULTI_SHOT,
} CettaBranchStorageMode;

/* Controller policy names semantic occurrence order, not an evaluator
 * dialect.  Ordered streams, prefixes, and bounded observations may therefore
 * distinguish policies.  Completed runs agree across controllers only after
 * an order-quotient readout such as an occurrence bag; equal occurrences keep
 * their multiplicity.  This enum contains only representation-level built-ins.
 * Valuation, portfolio, and learned scorers are controller data; they do not
 * create profile names or one enum value per scoring discipline. */
typedef enum {
    CETTA_SEARCH_CONTROLLER_INLINE_DEPTH_FIRST = 0,
    CETTA_SEARCH_CONTROLLER_FIFO,
    CETTA_SEARCH_CONTROLLER_RATIO,
} CettaSearchControllerPolicy;

const char *cetta_search_controller_policy_name(
    CettaSearchControllerPolicy policy);
bool cetta_search_controller_policy_parse(
    const char *name, CettaSearchControllerPolicy *policy);

/* Observation-indexed default control.  This is a scope-entry plan, not a
 * traversal-mode alias: CONTROLLED leaves the concrete frontier discipline
 * open, and BULK is available only with a separate serializability license. */
typedef enum {
    CETTA_OBSERVATION_FIRST = 0,
    CETTA_OBSERVATION_FINITE_PREFIX,
    CETTA_OBSERVATION_COMPLETE_BAG,
    CETTA_OBSERVATION_ORDERED_STREAM,
    CETTA_OBSERVATION_UNDETERMINED,
} CettaObservationCompletion;

typedef struct {
    CettaObservationCompletion completion;
    uint64_t prefix_limit;
} CettaObservationDemand;

/* Completion demand and contraction algebra are independent coordinates.
 * The former governs how much of a producer must run; the latter records
 * which distinctions its consumer retains.  Keep the catalogue restricted
 * to realized contracts: exact occurrences, Boolean existence, the count
 * used by collapse after language-owned preferred/fallback classification,
 * and the fold algebras of the native fold (fold_algebra.h). */
typedef enum {
    CETTA_OBSERVATION_ALGEBRA_EXACT_OCCURRENCES = 0,
    CETTA_OBSERVATION_ALGEBRA_EXISTENCE,
    CETTA_OBSERVATION_ALGEBRA_PREFERRED_FALLBACK_COUNT,
    /* An ordered stream folded by steps that compose in a monoid (affine
     * over the integers or modulo a literal).  Order is retained only
     * through the product: contiguous runs may be regrouped and a run of one
     * step taken as a power, but occurrences may not be permuted. */
    CETTA_OBSERVATION_ALGEBRA_AFFINE_FOLD,
    /* A complete bag folded by steps that commute with each other
     * (translations, or scalings).  Only occurrences and multiplicities are
     * retained, so an unordered producer such as a join may feed it. */
    CETTA_OBSERVATION_ALGEBRA_COMMUTATIVE_FOLD,
    /* A set folded by a semilattice step (the accumulator's min or max with
     * an item's bound): which items occur is retained, not their order or
     * multiplicity. */
    CETTA_OBSERVATION_ALGEBRA_IDEMPOTENT_FOLD,
} CettaObservationAlgebra;

typedef struct {
    CettaObservationDemand demand;
    CettaObservationAlgebra algebra;
} CettaObservationContract;

/* A private intermediate may be represented by an observer summary only
 * when every live occurrence is consumed by that observer.  Dialects supply
 * semantic head predicates; the traversal and escape checks are shared.
 * Returning false is always a safe decline to ordinary evaluation. */
typedef bool (*CettaObservationUnaryConsumerPredicate)(
    void *context, SymbolId head);
/* What a call does with one of its arguments: it keeps it as written (stores
 * it, quotes it, matches with it, hands it on), it runs it where the call
 * stands, or it takes a list of pairs, each a pattern and what runs. */
typedef enum {
    CETTA_ARGUMENT_HELD = 0,
    CETTA_ARGUMENT_RUNS,
    CETTA_ARGUMENT_PAIRS,
    CETTA_ARGUMENT_PAIR,        /* one of those */
} CettaArgumentUse;
/* The use of CALL's element ARGUMENT, its head being element 0. */
typedef CettaArgumentUse (*CettaArgumentUseJudgment)(
    void *context, const Atom *call, CettaExprIndex argument);

/* Whether LEFT and RIGHT mention a variable in common.  True also where the
 * answer would take a look at many variables. */
bool cetta_observation_atoms_share_variable(const Atom *left, const Atom *right);

bool cetta_observation_atom_contains_var(
    const Atom *root, VarId variable);
bool cetta_observation_environment_var_is_private(
    const Bindings *environment, VarId variable);
/* ROOT is something that runs, or a PAIR.  Only an occurrence that runs is a
 * consumer's: one held as written shows its reader the value itself. */
bool cetta_observation_variable_uses_only_unary_consumers(
    const Atom *root, CettaArgumentUse root_use, VarId variable,
    CettaObservationUnaryConsumerPredicate is_consumer,
    CettaArgumentUseJudgment argument_use,
    void *context, uint64_t *uses);

/* A physical occurrence presented to a preferred/fallback contraction.
 * Language adapters decide the channel; the contraction itself is dialect
 * neutral.  Positive multiplicities preserve occurrence bags without
 * retaining one payload per occurrence. */
typedef enum {
    CETTA_OBSERVATION_CHANNEL_PREFERRED = 0,
    CETTA_OBSERVATION_CHANNEL_FALLBACK,
} CettaObservationChannel;

typedef struct {
    uint64_t preferred;
    uint64_t fallback;
} CettaPreferredFallbackCount;

static inline bool cetta_observation_count_add_bounded(
        uint64_t *accumulator, uint64_t amount, uint64_t maximum) {
    if (!accumulator || *accumulator > maximum ||
        amount > maximum - *accumulator) {
        return false;
    }
    *accumulator += amount;
    return true;
}

static inline bool cetta_observation_count_multiply_bounded(
        uint64_t left, uint64_t right, uint64_t maximum,
        uint64_t *product) {
    if (!product || left > maximum || right > maximum ||
        (left != 0u && right > maximum / left)) {
        return false;
    }
    *product = left * right;
    return true;
}

static inline bool cetta_preferred_fallback_count_present(
        CettaPreferredFallbackCount *presentation,
        CettaObservationChannel channel, uint64_t multiplicity,
        uint64_t maximum) {
    if (!presentation || multiplicity == 0u)
        return false;
    if (channel == CETTA_OBSERVATION_CHANNEL_PREFERRED) {
        return cetta_observation_count_add_bounded(
            &presentation->preferred, multiplicity, maximum);
    }
    if (channel == CETTA_OBSERVATION_CHANNEL_FALLBACK) {
        return cetta_observation_count_add_bounded(
            &presentation->fallback, multiplicity, maximum);
    }
    return false;
}

static inline uint64_t cetta_preferred_fallback_count_observe(
        const CettaPreferredFallbackCount *presentation) {
    if (!presentation)
        return 0u;
    return presentation->preferred != 0u
        ? presentation->preferred : presentation->fallback;
}

bool cetta_observation_contract_valid(
    CettaObservationContract contract);

/* Existential contraction is the Boolean image of an occurrence producer.
 * A positive witness absorbs the remainder; a negative result still requires
 * a completed source. */
static inline bool cetta_observation_contract_is_existence(
        CettaObservationContract contract) {
    return contract.demand.completion == CETTA_OBSERVATION_FIRST &&
        contract.demand.prefix_limit == 0u &&
        contract.algebra == CETTA_OBSERVATION_ALGEBRA_EXISTENCE;
}

/* True only for the realized contract whose complete answer bag may be
 * represented by weighted preferred/fallback occurrences.  Classification
 * remains language-owned provenance; this predicate grants no classifier. */
static inline bool
cetta_observation_contract_is_complete_preferred_count(
        CettaObservationContract contract) {
    return contract.demand.completion ==
               CETTA_OBSERVATION_COMPLETE_BAG &&
        contract.demand.prefix_limit == 0u &&
        contract.algebra ==
               CETTA_OBSERVATION_ALGEBRA_PREFERRED_FALLBACK_COUNT;
}

typedef enum {
    CETTA_CONTROL_BATCH_SINGLETON_ONLY = 0,
    CETTA_CONTROL_BATCH_SERIALIZABLE,
} CettaControlBatchAuthority;

typedef enum {
    CETTA_CONTROL_BRANCH_GENERAL = 0,
    CETTA_CONTROL_BRANCH_SINGLE_PATH,
} CettaControlBranchAuthority;

typedef enum {
    CETTA_CONTROL_ACTIVATE_NONE = 0,
    CETTA_CONTROL_ACTIVATE_SINGLE_PATH,
    CETTA_CONTROL_ACTIVATE_CONTROLLED,
    CETTA_CONTROL_ACTIVATE_BULK,
} CettaControlActivation;

typedef struct {
    CettaObservationCompletion readout;
    CettaControlActivation activation;
    uint64_t prefix_limit;
} CettaControlPlan;

/* Derive the demand-indexed plan licensed by separate branching and batching
 * authorities.  First-answer demand stops after a witness; it does not grant
 * single-path execution before one is found.  Invalid inputs leave PLAN
 * unchanged.  A graded guard may later refine a plan, but it cannot
 * manufacture either authority. */
bool cetta_control_plan_derive(
    CettaObservationDemand demand,
    CettaControlBranchAuthority branch_authority,
    CettaControlBatchAuthority batch_authority,
    CettaControlPlan *plan);

/* True exactly when OBSERVED occurrences discharge the plan's finite
 * observation demand.  Complete bags, ordered streams, and undetermined
 * readouts require an exhaustion/closure judgment instead and therefore
 * never become satisfied from a finite count alone. */
bool cetta_control_plan_observation_satisfied(
    const CettaControlPlan *plan, uint64_t observed);

/* Selection discipline as checked data: a deterministic tick automaton whose
 * current state names which end of the controller-neutral occurrence store
 * is selected next.  FIFO and depth-biased ratio disciplines are instances
 * of one mechanism, not separate mechanisms.
 *
 * Admission checks the lane-recurrence property on the automaton itself:
 * the unique cycle reachable from the current state must visit an
 * OLDEST-lane state.  Composing that recurrence with the insertion-ordered
 * occurrence store is the separate persistent-selection duty.  A pure
 * NEWEST cycle (bare LIFO) is representable but fails the recurrence check:
 * it may be requested as inline descent, never admitted where recurrent
 * oldest selection is required.
 *
 * Positive example: ratio with a newest share of 3 cycles through
 * NEWEST,NEWEST,NEWEST,OLDEST and passes the check.  Negative example: the
 * one-state NEWEST automaton fails it. */
#define CETTA_SELECTION_AUTOMATON_STATE_CAPACITY 64u

typedef enum {
    CETTA_SELECTION_LANE_OLDEST = 0,
    CETTA_SELECTION_LANE_NEWEST,
} CettaSelectionLane;

/* A schedule duty is explicit scope data, not an implicit property of an
 * observation or a controller name.  NONE permits deliberately incomplete
 * disciplines.  RECURRENT_OLDEST requires a checked automaton whose reachable
 * cycle revisits the oldest lane. */
typedef enum {
    CETTA_SELECTION_DUTY_NONE = 0,
    CETTA_SELECTION_DUTY_RECURRENT_OLDEST,
} CettaSelectionDuty;

typedef struct {
    uint32_t state_count;
    uint32_t state;
    uint8_t lane[CETTA_SELECTION_AUTOMATON_STATE_CAPACITY];
    uint32_t next[CETTA_SELECTION_AUTOMATON_STATE_CAPACITY];
} CettaSelectionAutomaton;

bool cetta_selection_automaton_fifo(
    CettaSelectionAutomaton *automaton);
bool cetta_selection_automaton_lifo(
    CettaSelectionAutomaton *automaton);
/* The newest share of the fair-descent schedule an observation that names
 * no control takes: deep selections, then one oldest, cyclic.  Every share
 * is fair; a search whose answers lie deep pays at most (share + 1) / share
 * of its descent, one whose answers wait behind an infinite first branch at
 * most share + 1 times its oldest lane's work. */
#define CETTA_FAIR_DESCENT_NEWEST_SHARE 4u

/* NEWEST_SHARE deep selections followed by one OLDEST selection, cyclic.
 * A zero share degenerates to FIFO. */
bool cetta_selection_automaton_ratio(
    uint32_t newest_share,
    CettaSelectionAutomaton *automaton);
bool cetta_selection_automaton_valid(
    const CettaSelectionAutomaton *automaton);
/* Compare the checked transition graph, independently of its retained phase.
 * Updating an observation allowance does not initialize a new controller. */
bool cetta_selection_automaton_same_graph(
    const CettaSelectionAutomaton *left,
    const CettaSelectionAutomaton *right);
/* The lane-recurrence check described above.  Structural: it inspects only
 * the automaton data, never an occurrence-store run. */
bool cetta_selection_automaton_has_recurrent_oldest(
    const CettaSelectionAutomaton *automaton);
/* Advance one tick and select an index into a live frontier of LENGTH
 * occurrences: 0 for the oldest, LENGTH-1 for the newest.  Fails only on an
 * invalid automaton or an empty frontier, leaving INDEX unchanged.  A
 * singleton frontier is controller-free: it selects index 0 without
 * advancing the automaton phase. */
bool cetta_selection_automaton_select(
    CettaSelectionAutomaton *automaton,
    size_t length,
    size_t *index);
/* Parse "fifo", "lifo", "ratio", or "ratio:<newest-share>". */
bool cetta_selection_automaton_parse(
    const char *name,
    CettaSelectionAutomaton *automaton);

CettaBranchCaptureCapacity cetta_branch_capture_weakest(
    CettaBranchCaptureCapacity first,
    CettaBranchCaptureCapacity second);
bool cetta_branch_capture_admits(
    CettaBranchCaptureCapacity available,
    CettaBranchStorageMode requested);
/* Admit only the requested physical mode.  Refusal leaves ADMITTED unchanged;
 * storage capacity never selects a traversal policy or substitute mode. */
bool cetta_branch_storage_admit_exact(
    CettaBranchCaptureCapacity available,
    CettaBranchStorageMode requested,
    CettaBranchStorageMode *admitted);

#define CETTA_BRANCH_AUTHORITY_TOKEN_WORD_CAPACITY 8u
typedef struct {
    uint64_t words[CETTA_BRANCH_AUTHORITY_TOKEN_WORD_CAPACITY];
    uint32_t length;
} CettaBranchAuthorityToken;

bool cetta_branch_authority_token_equal(
    const CettaBranchAuthorityToken *left,
    const CettaBranchAuthorityToken *right);

/* Admission is sampled before and after capture.  AVAILABLE supplies the
 * host-owned component's capacity and exact mutable authority.  DEFERRED
 * makes no portability claim; INVALIDATED reports that no stable judgment
 * could be made for the current revision. */
typedef enum {
    CETTA_BRANCH_ADMISSION_DEFERRED = 0,
    CETTA_BRANCH_ADMISSION_AVAILABLE,
    CETTA_BRANCH_ADMISSION_INVALIDATED,
} CettaBranchAdmissionStatus;

typedef struct {
    CettaBranchAdmissionStatus status;
    CettaBranchCaptureCapacity capacity;
    CettaBranchAuthorityToken authority;
} CettaBranchAdmission;

typedef enum {
    CETTA_CONTINUATION_READY = 0,
    CETTA_CONTINUATION_DEFERRED,
    CETTA_CONTINUATION_UNSUPPORTED,
    CETTA_CONTINUATION_INVALIDATED,
    CETTA_CONTINUATION_CAPACITY,
} CettaContinuationStatus;

typedef struct CettaContinuationProvider CettaContinuationProvider;

/* A provider-erased machine endpoint.  PeTTa relational control, Prime's
 * evaluation stack, and HE outcome continuations may provide different
 * adapters without sharing their physical state layout. */
typedef struct {
    void *machine;
    const CettaContinuationProvider *provider;
} CettaContinuationMachine;

/* An owned delimited continuation plus the evaluator state required for
 * resumption.  The provider remains visible only as an identity/operation
 * table; a controller treats the payload as opaque.  The handle is move-only
 * by convention and one successful restore consumes it.  Multi-shot capacity
 * means that independently captured images may coexist; it does not make one
 * C handle implicitly copyable. */
typedef struct {
    void *payload;
    const CettaContinuationProvider *provider;
    /* Assigned exactly once when the handle enters an occurrence store.
     * This identity belongs to the logical occurrence, not to the backend
     * payload: equal payloads and shared physical images remain distinct. */
    uint64_t occurrence_id;
    /* Controller-neutral causal lineage.  Zero names a frontier root.  This
     * is advisory/provenance data only; it never licenses restoration. */
    uint64_t parent_occurrence_id;
    uint64_t resume_store;
    uint64_t resume_lease;
} CettaOwnedContinuation;

/* A bounded advisor may inspect a provider-projected, owned description of a
 * continuation without learning its physical payload layout.  Projection
 * identity revisions the meaning of BYTES; consumers must reject a model
 * learned under any other identity. */
typedef struct {
    uint8_t *bytes;
    size_t length;
    uint64_t projection_identity;
} CettaContinuationTrace;

/* Projection is advisory and must remain bounded even when a backend owns a
 * very large continuation image. */
#define CETTA_CONTINUATION_TRACE_BYTE_LIMIT ((size_t)65536u)

/* Physical storage receipt for one continuation occurrence.  Shared bytes
 * are counted once per non-NULL identity across a live frontier; exclusive
 * bytes belong only to this occurrence.  An eagerly materialized owned
 * snapshot therefore uses a distinct identity per payload, while a shared
 * representation may report one identity for many lightweight branch
 * handles. */
typedef struct {
    const void *shared_identity;
    size_t shared_bytes;
    size_t exclusive_bytes;
} CettaContinuationStorage;

/* A scorer sees only authorized occurrence identities and opaque owned
 * continuations.  Equal continuation payloads remain distinct occurrences;
 * a scorer may reorder them but cannot remove or duplicate one. */
typedef struct {
    uint64_t occurrence_id;
    uint64_t age;
    const CettaOwnedContinuation *continuation;
} CettaControllerCandidateView;

typedef enum {
    CETTA_CONTROLLER_RANK_READY = 0,
    CETTA_CONTROLLER_RANK_DEFERRED,
    CETTA_CONTROLLER_RANK_INVALIDATED,
} CettaControllerRankStatus;

typedef CettaControllerRankStatus (*CettaControllerBatchRankFn)(
    void *context,
    const CettaControllerCandidateView *candidates,
    size_t length,
    size_t *permutation);

typedef struct {
    CettaControllerBatchRankFn rank;
    void *context;
    uint64_t scorer_identity;
    uint64_t model_revision;
} CettaControllerBatchRanker;

typedef enum {
    CETTA_CONTROLLER_RANKING_APPLIED = 0,
    CETTA_CONTROLLER_RANKING_IDENTITY_DEFAULT,
    CETTA_CONTROLLER_RANKING_IDENTITY_DEFERRED,
    CETTA_CONTROLLER_RANKING_IDENTITY_INVALID,
} CettaControllerRankingDecision;

typedef struct {
    CettaControllerRankingDecision decision;
    uint64_t scorer_identity;
    uint64_t model_revision;
    size_t candidates;
} CettaControllerRankingReceipt;

/* Rank one complete live occurrence set.  PERMUTATION is always initialized
 * to a total source-order permutation first.  A ready scorer replaces it only
 * when its result contains every input index exactly once; deferred, stale,
 * malformed, or absent scorers therefore have a deterministic zero-semantic-
 * effect fallback. */
CettaControllerRankingDecision cetta_controller_rank_complete(
    const CettaControllerBatchRanker *ranker,
    const CettaControllerCandidateView *candidates,
    size_t length,
    size_t *permutation,
    CettaControllerRankingReceipt *receipt);

/* A provider-produced sequence of independent successor continuations.
 * Expansion preserves occurrence identity: two equal successors remain two
 * entries.  The sequence order is the provider's authored occurrence order;
 * DFS, FIFO, valuation, and learned controllers may store or select the
 * entries differently without changing their denotation. */
typedef struct {
    CettaOwnedContinuation *items;
    size_t length;
} CettaContinuationBatch;

typedef struct {
    uint64_t occurrence;
    uint64_t lease;
    void *payload;
    const CettaContinuationProvider *provider;
} CettaContinuationLease;

/* One controller-neutral live-occurrence store.  Each payload occurs exactly
 * once; FIFO, LIFO, valuation, and learned selectors choose an index without
 * converting or copying the stored continuation representation. */
typedef struct {
    CettaOwnedContinuation *items;
    size_t begin;
    /* The boundary of a fair-descent hub's two regions (old [begin, mid),
     * deep [mid, end)); begin otherwise. */
    size_t mid;
    size_t end;
    size_t capacity;
    uint64_t next_occurrence_id;
    uint64_t identity;
    uint64_t next_lease;
    CettaContinuationLease *leases;
    size_t lease_length;
    size_t lease_capacity;
} CettaContinuationStore;

/* Evaluator-neutral control hub for one observation scope.  The hub owns one
 * occurrence store and one checked schedule state; changing a discipline
 * changes only the schedule/index view, never the continuation payloads.
 * Observation demand is carried beside selection so first/prefix stopping
 * cannot be mistaken for commitment to a particular branch. */
typedef struct {
    CettaContinuationStore store;
    CettaSelectionAutomaton schedule;
    CettaSelectionDuty selection_duty;
    CettaControlPlan plan;
    uint64_t observed_occurrences;
    bool initialized;
    /* Fair descent (cetta_continuation_hub_enable_fair_descent): the lane of
     * the last selection places what its service queues, and the oldest
     * lane alternates between the two regions. */
    bool fair_descent;
    CettaSelectionLane last_lane;
    bool oldest_from_old_region;
} CettaContinuationHub;

/* One entry in the parent's prepared payload transport. SOURCE borrows an
 * actual queued or issued handle; PREPARED owns a separately prepared handle
 * of the same provider, with all occurrence/lease fields initially zero.
 * The parent transport must preserve payload meaning, shared graph aliases,
 * and independent writable ownership. A matching pointer or provider tag
 * cannot establish these obligations. Independently retained immutable
 * payloads may share physical storage. */
typedef struct {
    const CettaOwnedContinuation *source;
    CettaOwnedContinuation prepared;
} CettaContinuationTransport;

typedef struct {
    CettaContinuationStatus (*capture)(
        void *machine, void **payload);
    CettaContinuationStatus (*restore)(
        void *machine, void **payload);
    void (*destroy)(void *payload);
    /* Optional census. Its absence makes storage observation unavailable;
     * capture, restore and destruction retain their ownership contract. */
    bool (*storage)(
        const void *payload,
        CettaContinuationStorage *storage);
    /* Optional ownership-graph observation under the provider's quiescence
     * contract. Shared allocations retain their actual identities across
     * providers and other live roots. Missing support refuses a complete
     * census; aggregate advisory bytes cannot supply allocation identity. */
    CettaStorageVisitor storage_census;
} CettaContinuationOwnershipOps;

typedef struct {
    CettaContinuationStatus (*expand)(
        void *machine, void ***payloads, size_t *length);
} CettaContinuationBranchOps;

typedef struct {
    /* Optional, read-only advisory projection.  READY returns one non-empty
     * malloc-owned trace.  A missing callback or any non-ready result makes
     * guidance decline; it never affects continuation authority. */
    CettaContinuationStatus (*trace)(
        const void *payload,
        CettaContinuationTrace *trace);
} CettaContinuationProjectionOps;

/* Stable semantic roles inside one physical continuation provider.  They are
 * accounting and replacement seams, not separately selectable backends: a
 * continuation is admitted, captured, validated, and restored as one atomic
 * product.  A provider may omit detailed component receipts when it has no
 * meaningful decomposition. */
typedef enum {
    CETTA_CONTINUATION_COMPONENT_AUTHORITY = 0,
    CETTA_CONTINUATION_COMPONENT_TERMS,
    CETTA_CONTINUATION_COMPONENT_BINDINGS,
    CETTA_CONTINUATION_COMPONENT_CONTROL,
    CETTA_CONTINUATION_COMPONENT_OBLIGATIONS,
    CETTA_CONTINUATION_COMPONENT_READOUT,
    CETTA_CONTINUATION_COMPONENT_COUNT,
} CettaContinuationComponent;

typedef struct {
    const char *representation[CETTA_CONTINUATION_COMPONENT_COUNT];
    bool (*storage)(
        const void *payload,
        CettaContinuationComponent component,
        CettaContinuationStorage *storage);
} CettaContinuationComponentOps;

/* Exact reclamation is a provider operation over the complete live payload
 * set, not a selection discipline or a second continuation backend.  READY
 * returns one newly owned payload for every source payload.  The hub commits
 * that replacement only after validating the whole vector, so failure leaves
 * every live occurrence untouched.  DEFERRED is the constant-cost path when
 * the provider decides that collection is not yet profitable. */
typedef struct {
    size_t live_occurrences;
    size_t shared_bytes_before;
    size_t shared_bytes_after;
    size_t exclusive_bytes_before;
    size_t exclusive_bytes_after;
} CettaContinuationReclamationReceipt;

typedef struct {
    /* Optional constant-cost profitability check on one representative live
     * payload.  False returns DEFERRED before the hub allocates a root vector. */
    bool (*reclaim_due)(const void *payload);
    CettaContinuationStatus (*reclaim)(
        const void *const *source_payloads,
        size_t length,
        void ***replacement_payloads,
        CettaContinuationReclamationReceipt *receipt);
} CettaContinuationMaintenanceOps;

/* One physical continuation provider assembled from orthogonal operations.
 * Ownership is mandatory.  Branch production and advisory projection are
 * independently optional, so adding a scorer or a new selection discipline
 * never creates another continuation representation. */
struct CettaContinuationProvider {
    /* Physical representation receipt.  This is not a controller name and
     * may change independently of FIFO, valuation, or learned selection. */
    const char *representation_name;
    CettaContinuationOwnershipOps ownership;
    CettaContinuationBranchOps branching;
    CettaContinuationProjectionOps projection;
    CettaContinuationComponentOps components;
    CettaContinuationMaintenanceOps maintenance;
};

const char *cetta_continuation_machine_representation_name(
    CettaContinuationMachine machine);

void cetta_owned_continuation_init(
    CettaOwnedContinuation *continuation);
void cetta_owned_continuation_destroy(
    CettaOwnedContinuation *continuation);
CettaContinuationStatus cetta_continuation_capture(
    CettaContinuationMachine machine,
    CettaOwnedContinuation *continuation);
/* Restore consumes the owned continuation exactly when it succeeds. */
CettaContinuationStatus cetta_continuation_restore(
    CettaContinuationMachine machine,
    CettaOwnedContinuation *continuation);
bool cetta_owned_continuation_storage(
    const CettaOwnedContinuation *continuation,
    CettaContinuationStorage *storage);
/* Read-only: does not capture, restore, retain or advance the continuation.
 * The payload and every reachable owner must remain quiescent. */
void cetta_owned_continuation_storage_census(
    const CettaOwnedContinuation *continuation,
    CettaStorageCensus *census);
const char *cetta_owned_continuation_component_representation(
    const CettaOwnedContinuation *continuation,
    CettaContinuationComponent component);
bool cetta_owned_continuation_component_storage(
    const CettaOwnedContinuation *continuation,
    CettaContinuationComponent component,
    CettaContinuationStorage *storage);
void cetta_continuation_trace_init(
    CettaContinuationTrace *trace);
void cetta_continuation_trace_destroy(
    CettaContinuationTrace *trace);
CettaContinuationStatus cetta_owned_continuation_trace(
    const CettaOwnedContinuation *continuation,
    CettaContinuationTrace *trace);
void cetta_continuation_batch_init(
    CettaContinuationBatch *batch);
void cetta_continuation_batch_destroy(
    CettaContinuationBatch *batch);
/* Expand one admitted semantic choice.  READY returns one or more owned
 * successor occurrences and leaves the source machine's semantic state
 * unchanged.  Failure leaves BATCH empty. */
CettaContinuationStatus cetta_continuation_expand(
    CettaContinuationMachine machine,
    CettaContinuationBatch *batch);
void cetta_continuation_store_init(
    CettaContinuationStore *store);
void cetta_continuation_store_destroy(
    CettaContinuationStore *store);
size_t cetta_continuation_store_length(
    const CettaContinuationStore *store);
/* Borrow one live occurrence without transferring ownership. */
const CettaOwnedContinuation *cetta_continuation_store_at(
    const CettaContinuationStore *store,
    size_t index);
/* Successful append consumes CONTINUATION. */
bool cetta_continuation_store_append(
    CettaContinuationStore *store,
    CettaOwnedContinuation *continuation);
/* Successful append consumes every item in BATCH. */
bool cetta_continuation_store_append_batch(
    CettaContinuationStore *store,
    CettaContinuationBatch *batch);
/* Successful removal transfers ownership to CONTINUATION while preserving
 * the relative order of every unselected live occurrence. */
bool cetta_continuation_store_take(
    CettaContinuationStore *store,
    size_t index,
    CettaOwnedContinuation *continuation);
bool cetta_continuation_store_storage(
    const CettaContinuationStore *store,
    size_t *shared_bytes,
    size_t *exclusive_bytes);
bool cetta_continuation_store_component_storage(
    const CettaContinuationStore *store,
    CettaContinuationComponent component,
    size_t *shared_bytes,
    size_t *exclusive_bytes);

bool cetta_continuation_hub_init(
    CettaContinuationHub *hub,
    const CettaSelectionAutomaton *schedule,
    CettaSelectionDuty selection_duty,
    const CettaControlPlan *plan);
void cetta_continuation_hub_destroy(CettaContinuationHub *hub);
/* Install one complete, quiescent prepared copy into an empty DESTINATION.
 * TRANSPORT covers every queued occurrence and every issued lease exactly
 * once, in any order. Issued entries must borrow the actual external owner
 * handles, including their parent lineage; a lease table alone does not
 * retain that lineage. No provider is executed and SOURCE is never consumed.
 *
 * Success preserves queue geometry, occurrence/parent IDs, counters, plan,
 * observation count and the entire retained schedule. It assigns a fresh
 * destination store identity. Queued PREPARED handles move into the new hub;
 * issued PREPARED handles remain in TRANSPORT with consistently remapped
 * return leases. Old-store handles cannot return to the new hub.
 *
 * Refusal changes neither hub nor any transport handle. It releases only
 * temporary control arrays; all prepared payloads remain caller-owned.
 * Enabled cost observation records control scans/allocations/captures, not
 * evaluator quanta. This copies the hub component, not its opaque parent
 * frames, arenas, services, or replay authority. */
CettaContinuationStatus cetta_continuation_hub_copy_prepared(
    const CettaContinuationHub *source,
    CettaContinuationTransport *transport, size_t length,
    CettaContinuationHub *destination);
size_t cetta_continuation_hub_length(const CettaContinuationHub *hub);
const CettaOwnedContinuation *cetta_continuation_hub_at(
    const CettaContinuationHub *hub, size_t index);
/* Return the lane and occurrence index selected for the current schedule
 * tick.  Singleton stores do not advance the schedule state. */
bool cetta_continuation_hub_select(
    CettaContinuationHub *hub,
    CettaSelectionLane *lane,
    size_t *index);
/* Replace only the schedule/index view.  The occurrence store and every
 * provider payload remain untouched.  The declared selection duty is
 * rechecked before the new schedule becomes visible. */
bool cetta_continuation_hub_switch_schedule(
    CettaContinuationHub *hub,
    const CettaSelectionAutomaton *schedule);
/* Fair descent: the newest lane serves the top of the deep region, the
 * oldest lane serves the front of the old region and the bottom of the deep
 * region in turn, and what a service queues joins the deep region after a
 * newest selection and the old region after an oldest one.  Every queued
 * occurrence is served after finitely many oldest ticks, and the oldest
 * lane's work never displaces the descent.  Only an empty hub switches. */
bool cetta_continuation_hub_enable_fair_descent(CettaContinuationHub *hub);
/* A lease authorizes return to this exact store. Refusal retains both the
 * queue and caller's residual. Release revokes a completed external owner. */
bool cetta_continuation_hub_take_for_resume(CettaContinuationHub *hub, size_t index,
    CettaOwnedContinuation *continuation);
bool cetta_continuation_hub_release_lease(CettaContinuationHub *hub,
    CettaOwnedContinuation *continuation);
bool cetta_continuation_hub_requeue(CettaContinuationHub *hub,
    CettaOwnedContinuation *continuation);
bool cetta_continuation_hub_append(
    CettaContinuationHub *hub,
    CettaOwnedContinuation *continuation);
bool cetta_continuation_hub_append_batch(
    CettaContinuationHub *hub,
    CettaContinuationBatch *batch);
bool cetta_continuation_hub_take(
    CettaContinuationHub *hub, size_t index,
    CettaOwnedContinuation *continuation);
bool cetta_continuation_hub_storage(
    const CettaContinuationHub *hub,
    size_t *shared_bytes,
    size_t *exclusive_bytes);
bool cetta_continuation_hub_component_storage(
    const CettaContinuationHub *hub,
    CettaContinuationComponent component,
    size_t *shared_bytes,
    size_t *exclusive_bytes);
size_t cetta_continuation_hub_control_capacity_bytes(
    const CettaContinuationHub *hub);
/* Ask the single physical provider to replace the hub's complete live root
 * set with an equivalent reclaimed representation.  Occurrence identity,
 * parentage, store order, observation state, and schedule state are preserved
 * exactly.  Empty or mixed-provider stores are not reclaimable. */
CettaContinuationStatus cetta_continuation_hub_reclaim(
    CettaContinuationHub *hub,
    CettaContinuationReclamationReceipt *receipt);
/* Add observed semantic occurrence mass with saturation and report whether
 * the finite observation demand is now discharged. */
bool cetta_continuation_hub_observe(
    CettaContinuationHub *hub, uint64_t occurrences);

bool search_context_init(SearchContext *ctx, const Bindings *base,
                         Arena *scratch_arena);
/* Initialize the binding-store component without admitting scratch
 * allocation.  A consumer using this capability may checkpoint only the
 * binding trail; search_context_scratch() returns NULL, so future code cannot
 * silently make an omitted scratch checkpoint observable. */
bool search_context_init_bindings_only(
    SearchContext *ctx, const Bindings *base);
void search_context_init_owned(SearchContext *ctx, Bindings *owned,
                               Arena *scratch_arena);
void search_context_free(SearchContext *ctx);
ChoicePoint search_context_save(SearchContext *ctx);
void search_context_rollback(SearchContext *ctx, ChoicePoint point);
Arena *search_context_scratch(SearchContext *ctx);
BindingsBuilder *search_context_builder(SearchContext *ctx);
const Bindings *search_context_bindings(const SearchContext *ctx);
void search_context_take(SearchContext *ctx, Bindings *out);

#endif /* CETTA_SEARCH_MACHINE_H */
