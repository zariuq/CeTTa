#ifndef CETTA_PETTA_SEARCH_MACHINE_H
#define CETTA_PETTA_SEARCH_MACHINE_H

#include "delay_service.h"
#include "call_outcome.h"
#include "eval.h"
#include "match_decision.h"
#include "nik_direct_authority.h"
#include "open_equation_machine.h"
#include "petta_program.h"
#include "petta_semantics.h"
#include "petta_specializer.h"
#include "prepared_pure_machine.h"
#include "read_log.h"
#include "search_machine.h"

/*
 * The relational operational fragment is represented by an explicit heap
 * machine.  The machine owns equation choice, continuation order, rollback, and
 * answer projection; language-owned Need, effect, and observation semantics
 * enter only through the host callbacks below.  PeTTa and Prime therefore
 * share this mechanism without either dialect naming its admission boundary.
 */

typedef enum {
    PETTA_MACHINE_HOST_NONE = 0,
    PETTA_MACHINE_HOST_STRICT_APPLICATION,
    /* Evaluate only argument zero.  Space operations use this mode because
     * their space expression is strict while atom payloads remain syntax. */
    PETTA_MACHINE_HOST_STRICT_FIRST_APPLICATION,
    /* Syntax query with a strict space operand. The existing match choices
     * own each leg; one immutable constraint batch owns its permissions. */
    PETTA_MACHINE_HOST_PATTERN_QUERY,
    PETTA_MACHINE_HOST_PATTERN_QUERY_READY,
    PETTA_MACHINE_HOST_PATTERN_ADAPTER,
    PETTA_MACHINE_HOST_READY_APPLICATION,
    /*
     * The host explicitly supersedes a machine-native form for a selected
     * semantic profile.  Unlike ordinary READY_APPLICATION, this mode is
     * consulted before the machine's direct-form dispatch.
     */
    PETTA_MACHINE_HOST_READY_OVERRIDE,
    /* Open a language-owned scope without collecting its answers. The
     * resulting control term runs under the same search continuation. */
    PETTA_MACHINE_HOST_SCOPE_ACTIVATION,
    PETTA_MACHINE_HOST_STRICT_RELATIONAL_EXTENSION,
    /*
     * The shared host owns the intrinsic cases, while explicit PeTTa
     * equations extend the same relation.  Host answers are enumerated
     * first; ordinary backtracking then reaches explicit relation equations.
     */
    PETTA_MACHINE_HOST_READY_RELATIONAL_EXTENSION,
    /* An authored realization that cannot transport residual constraints.
     * The machine uses READY_APPLICATION only when its current bindings
     * and delay service are unconstrained; otherwise equation search runs. */
    PETTA_MACHINE_HOST_READY_UNCONSTRAINED_REGION,
} PettaMachineHostMode;

typedef enum {
    PETTA_MACHINE_BUILTIN_EQUATIONS_NONE = 0,
    /* This profile permits a later authored alternative. No equation is
     * installed yet, so direct dispatch remains valid at the call itself. */
    PETTA_MACHINE_BUILTIN_EQUATIONS_AVAILABLE,
    PETTA_MACHINE_BUILTIN_EQUATIONS_APPEND,
    PETTA_MACHINE_BUILTIN_EQUATIONS_OWNED,
    PETTA_MACHINE_BUILTIN_EQUATIONS_PROTECTED,
} PettaMachineBuiltinEquations;

typedef enum {
    PETTA_OPEN_RELATION_UNCOMPILED = 0,
    PETTA_OPEN_RELATION_DECLINED,
    PETTA_OPEN_RELATION_ADMITTED,
} PettaOpenRelationAcquireStatus;

typedef enum {
    PETTA_MACHINE_FOLD_NOT_APPLICABLE = 0,
    PETTA_MACHINE_FOLD_VALUE,
    PETTA_MACHINE_FOLD_INTERRUPTED,
} PettaMachineFoldResult;

/* Admission concerns only the ordinary relational control path for a
 * revision-pinned Space and a known query head/arity.  It does not assert
 * determinism and never suppresses equation alternatives. */
typedef enum {
    PETTA_MACHINE_SPACE_QUERY_DEFER = 0,
    PETTA_MACHINE_SPACE_QUERY_ADMITTED,
    PETTA_MACHINE_SPACE_QUERY_INVALIDATED,
} PettaMachineSpaceQueryAdmission;

/* Exact, provider-defined mutable authority a host reports in addition to
 * the root Space (PettaMachineHost's callability and answer authority).
 * The machine compares this vector but does not interpret its components. */
#define PETTA_MACHINE_AUTHORITY_WORD_CAPACITY \
    CETTA_NIK_DIRECT_AUTHORITY_TOKEN_WORD_CAPACITY
typedef CettaNikDirectAuthorityTokenV1 PettaMachineAuthorityToken;

/*
 * Session-owned answer table for opt-in PeTTa tabling and memoization.
 * The representation is private to the machine; a root machine borrows the
 * table only when no other root is using it, while recursive generator
 * machines share that same lease.  This keeps cached answers alive across
 * top-level requests without making an evaluator arena their owner.
 */
typedef struct PettaMachineTable PettaMachineTable;

typedef enum {
    PETTA_MEMO_AGGREGATE_NONE = 0,
    PETTA_MEMO_AGGREGATE_MIN,
    PETTA_MEMO_AGGREGATE_MAX,
    PETTA_MEMO_AGGREGATE_SUM,
    PETTA_MEMO_AGGREGATE_COUNT,
} PettaMemoAggregateMode;

typedef enum {
    PETTA_MEMO_RETENTION_WTINYLFU = 0,
    PETTA_MEMO_RETENTION_LRU,
} PettaMemoRetentionPolicy;

typedef enum {
    /* Ordinary PeTTa tables answer from the program a call reaches (the
     * live reading, P-DEF-4): a completed table stands while the program it
     * was computed under is current, and the next call made after any
     * change to a definition, a type assignment, an import or an admission
     * (the program clock) computes it afresh.  Data writes keep it, as the
     * reference's tables keep theirs.  Work in flight when the program
     * changes finishes on the tables it is building. */
    PETTA_TABLE_MUTATION_PROGRAM_GUARDED = 0,
    /* Extended tables publish after their own effects. Intervening writes
     * from outside the computation or data changes after publication make
     * a new call recompute, for memo and table declarations alike.
     * Entered calls keep their alternatives. */
    PETTA_TABLE_MUTATION_REVISION_GUARDED,
} PettaTableMutationPolicy;

PettaMachineTable *petta_machine_table_new(void);
/* A top-level directive's bracket for the live reading (P-DEF-4): every
 * machine it runs decides a planned data occurrence again once the program
 * differs from the one the directive began under. */
void petta_machine_live_begin(void);
void petta_machine_live_begin_epoch(uint64_t confirmed_epoch);
void petta_machine_live_end(void);
uint64_t petta_machine_live_confirmed_epoch(void);
PettaMachineTable *petta_machine_table_new_with_mutation_policy(PettaTableMutationPolicy);
void petta_machine_table_free(PettaMachineTable *table);

/*
 * Compiled match decisions over the equations of a relation, kept for a
 * session.  Each entry states the equation projection, the host semantics
 * and the callability authority it was compiled under, and is used only
 * while they are current.  A root machine borrows the repository when no
 * other root holds it, and the machines it starts share its lease; a root
 * that finds it held compiles into a repository of its own.
 */
typedef struct PettaMatchDecisionRepository PettaMatchDecisionRepository;

PettaMatchDecisionRepository *petta_match_decision_repository_new(void);
void petta_match_decision_repository_free(
    PettaMatchDecisionRepository *repository);
/* Whether a root machine holds the repository now. */
bool petta_match_decision_repository_leased(
    const PettaMatchDecisionRepository *repository);
void petta_machine_table_reset(PettaMachineTable *table);
/* A number that changes when memoized and program-guarded answers of TABLE
 * are given up: a program changed, or the table was reset. */
uint64_t petta_machine_table_memory(const PettaMachineTable *table);

/* The number the next entry of any store takes. */
uint64_t petta_machine_tables_clock(void);

/* How a transaction ends for the tables: BEGAN is petta_machine_tables_clock
 * at its start.  ORIGIN turns a reading of one of its private copies into one
 * of the space that was copied and says whether it was one.  FAILED takes
 * back the answers functions first gave inside it, and OBSERVE, unless NULL,
 * is told what those had read: whoever learned that the transaction failed
 * learned it from them. */
typedef struct {
    uint64_t began;
    /* An invisible retry may carry answers held before its private edits.
     * Both numbers are zero for an ordinary commit or rollback. */
    uint64_t before_retry, after_retry;
    bool failed;
    bool (*origin)(void *context, SpaceReadToken *read);
    void (*observe)(void *context, SpaceReadToken read);
    void *context;
} PettaTransactionEnd;

/* For SESSION, the evaluation's shared table, and for the tables of every
 * machine that waits for this one.  Called before the private copies go. */
void petta_machine_tables_end_transaction(
    PettaMachineTable *session, const PettaTransactionEnd *end);
typedef struct {
    size_t control_bytes;
    size_t answer_vector_bytes;
    size_t dependency_bytes;
    size_t dependency_records;
    size_t arena_live_bytes;
    size_t arena_reserved_bytes;
} PettaMachineTableStorage;

/* One session table's owned payloads, including spare buffer capacity.
 * Shared generators refer to this single account. Arena reservation and live
 * usage are separate; allocator metadata belongs to process measurement. */
bool petta_machine_table_storage(
    const PettaMachineTable *table, PettaMachineTableStorage *out);
bool petta_machine_table_set_mutation_policy(
    PettaMachineTable *table, PettaTableMutationPolicy policy);
/* Enforce cache-only retention after a root machine has released its lease.
 * Completed non-memo SLG entries are not charged to these library controls.
 * On allocation failure the table is cleared, preserving answers by forcing
 * ordinary recomputation on the next call. */
bool petta_machine_table_maintain(
    PettaMachineTable *table,
    PettaMemoRetentionPolicy policy,
    uint32_t unique_limit,
    uint64_t size_limit_bytes);

/* A collection producer lends each fully evaluated item to a synchronous,
 * side-effect-free consumer.  The consumer must not retain item beyond the
 * callback.  A declined producer invalidates all consumer state accumulated
 * by that attempt, so callers use a private transactional accumulator. */
typedef bool (*PettaMachineBorrowedItemConsumer)(
    void *context, Atom *item);

/* A host may move an owned machine between executors at this boundary.
 * LOCAL advances only retained control/bindings; CALL presents the written
 * next call root (its activation fields may still be contextual); HOST
 * requires the host's own execution authority. These are readiness classes,
 * not a second language interpretation. */
typedef enum {
    PETTA_MACHINE_OPERATION_LOCAL,
    PETTA_MACHINE_OPERATION_CALL,
    PETTA_MACHINE_OPERATION_HOST,
} PettaMachineOperation;

/* Borrowed for one permission callback. The written operand stays in its
 * original goal; this view names the branch image and, for authored syntax,
 * its activation namespace. Reading it does not force or substitute a term.
 * A NULL view denotes a choice/control operation without an operand. */
typedef struct {
    Atom *expression;
    const Bindings *environment;
    CettaFrameIdentity activation_epoch;
    uint32_t activation_first_entry;
} PettaMachineOperationView;

/* Follow only existing root aliases. Open contextual results, cycles and
 * unavailable activation bindings defer; they grant no execution authority.
 * The returned Atom is borrowed and must not escape the permission callback. */
CettaGsltTermViewStatusV1 petta_machine_operation_view_root(
    const PettaMachineOperationView *view, Atom **root_out);

typedef bool (*PettaMachineOperationPermit)(void *context, Space *space,
    PettaMachineOperation operation, const PettaMachineOperationView *view);

/* An optional host debugger composes current authorization with a pure
 * stop-before test. Neither callback may advance the machine or force the
 * borrowed operand. Permission refusal does not run the stop test; a missing
 * authorization callback refuses. A guard hit retains the pending operation
 * before transition budgeting. Disabling the stop test does not grant rights.
 *
 * This object and both callback contexts must outlive the machine and its
 * retained images, just like the host context. They are not captured stack
 * scopes or execution capabilities. `breakpoint` describes the most recent
 * permission callback; interpret it with the returned machine status. */
typedef struct {
    PettaMachineOperationPermit authorize;
    void *authority_context;
    PettaMachineOperationPermit stop_before;
    void *stop_context;
    bool breakpoint;
} PettaMachineOperationControl;

bool petta_machine_operation_control_permit(void *context, Space *space,
    PettaMachineOperation operation, const PettaMachineOperationView *view);

/* An external identity is either pinned by an actual retained owner, or
 * borrowed from a host scope which outlives every machine/image using it.
 * Scope shutdown must destroy those images before releasing its resources.
 * This is lifetime authority only: mutable query revisions remain separate.
 * Callbacks with an owner are all required and use the Arena owner protocol. */
typedef struct {
    const void *scope;
    void *owner;
    void (*retain)(void *);
    void (*release)(void *);
    CettaStorageVisitor storage;
} PettaMachineResourceLease;
typedef enum {
    PETTA_MACHINE_NATIVE_COLLECTION_COMPLETE = 0,
    PETTA_MACHINE_NATIVE_COLLECTION_DEFERRED,
    PETTA_MACHINE_NATIVE_COLLECTION_CAPACITY,
} PettaMachineNativeCollectionResult;

/* Optional host facilities shared by every machine made from the same host.
 * The table is borrowed and must outlive those machines.  Keeping these cold
 * entry points together avoids enlarging each machine's copied host value. */
typedef struct {
    bool (*translator_rule_set)(
        void *context, SymbolId head, bool enabled);
    bool (*tabled_relation_set)(
        void *context, SymbolId head, CettaExprLen arity, bool enabled);
    SymbolId (*tabled_relation_join)(
        void *context, SymbolId head, CettaExprLen arity);
    bool (*tabled_relation_join_set)(
        void *context, SymbolId head, CettaExprLen arity, SymbolId join);
    /* The transform owns its prepared plan and lends each publication to the
     * machine. Opening performs no effects. A refused request remains with
     * the host's ordinary call dispatch. */
    bool (*transform_open)(
        void *context, Space *space, Arena *arena, Atom *call,
        Atom *conditions, bool first_firing, CettaOwnedExecution *execution);
    /* The error a failed native collection raised, taken from the host so
     * that the machine raises it under its own handlers, as it raises a
     * host application's error.  NULL when the host raised none. */
    Atom *(*take_raised)(void *context);
    /* Said before a call is handed over: WRITTEN is the call before the
     * values of its variables were put in their places.  An operand that
     * stands as a variable there is a value, whether the program has written
     * the variable or the machine has put it in place of what it has
     * computed. With COMPUTED every operand is one. FIRST says that the
     * call itself supplies the sole answer requested from this machine. */
    void (*handing_over)(void *context, const Atom *written, bool computed, bool first);
    /* Whether the call has come back: no operation takes it as it is written
     * and an operand is still to be computed.  Nothing of it has run.  The
     * machine computes the operands, which tells a value from a call, and
     * hands the call over once more. */
    bool (*given_back)(void *context);
    /* The plan of EXPRESSION, which opens the body CLOSED of a callable at
     * fresh parameters, as translate_source makes it.  Every opening is the
     * same code, so the plan is remembered with CLOSED. */
    const PettaPlanNode *(*translate_opened)(
        void *context, Space *space, Atom *expression, const Atom *closed,
        const Arena *const *source_arenas, size_t source_arena_count);
    /* A signature parsed from the same document. Its equation may still
     * be ahead of us, or its last body may have been withdrawn. */
    bool (*source_signature)(void *context, Space *space, SymbolId head, CettaExprLen arity);
} PettaMachineOptionalServices;

typedef struct {
    void *context;
    /* The semantic consumer contract remains separate from its derived
     * control plan: changing the contraction algebra cannot manufacture
     * scheduling or branch-storage authority.  NULL preserves exact ordered
     * answers for standalone embeddings. */
    const CettaObservationContract *observation_contract;
    /* Scope-entry observation plan supplied by the evaluator.  The machine
     * may use it only to preserve a delimiter across externalized branches;
     * it grants neither storage nor batching authority.  NULL keeps nested
     * observation boundaries inline. */
    const CettaControlPlan *control_plan;
    /* Request suspension only at an exactly externalizable equation or
     * correlated type-contract choice. Deterministic stretches remain inside
     * the machine; this avoids
     * polling the continuation hub after every transition. */
    bool externalize_equation_choices;
    /* The host contributes one component to the shared branch-capture
     * capacity.  The relational backend combines it with its internal state
     * profile and accepts an owned continuation only at multi-shot capacity.
     *
     * This is a semantically passive observation inside an owned episode:
     * the host keeps its program, process symbol table, thread-local library
     * context and resource owners stable across these observations. The observer
     * must not change either endpoint's meaning or authority. Bookkeeping or
     * cache synchronization is allowed only if it preserves that meaning and
     * authority; reassociating symbol-keyed library state is not passive.
     *
     * Tokens are observed sequentially. The machine cannot inspect arbitrary
     * state behind context, authenticate an untruthful observer, or construct
     * an atomic snapshot across concurrent authority changes. Such providers
     * need an additional synchronization/authority contract before admission. */
    CettaBranchAdmission (*admit_branch_capture)(
        void *context, Space *space);
    /* Admit a change of exclusive machine owner. Both endpoints must retain
     * the same source/program authority and language meaning, with separate
     * mutable execution services. The machine separately compares callbacks,
     * fixed policy fields, observation contracts and current capture tokens.
     * The transfer-policy callback is called once per admitted attempt;
     * current endpoint authority is checked again after private copying,
     * using capture observers subject to the passive-episode contract above.
     * NULL refuses transfer; ordinary same-machine restore is unchanged. */
    bool (*admit_branch_transfer)(
        void *destination_context, const void *source_context, Space *space);
    const void *resource_scope;
    bool (*capture_resource)(void *context, const Atom *resource,
                             PettaMachineResourceLease *lease);
    /* Candidate programs are meaningful only within this exact semantic
     * world.  Storage revision is tracked independently by SpaceReadToken. */
    CettaMatchDecisionSemanticIdentity match_decision_semantics;
    /* Wall-clock sampling is opt-in so normal evaluation pays no clock cost. */
    bool measure_stats;
    /* Quotation is presentation-owned.  PeTTa evaluates `(quote x)` to `x`,
     * while Prime keeps the quoted expression as inert first-class data. */
    bool quote_is_inert_data;
    bool graded_equations; /* dialect-owned authored execution view */
    /* HE's Empty is additive zero at a demanded expression. PeTTa's Empty
     * is ordinary data; its separate internal no-result value remains zero. */
    bool empty_symbol_is_no_result;
    /* PeTTa's translation places exposed result structure before ordered
     * equation effects. Other dialects require their own phase law. */
    bool source_output_constraints;
    /* Structural equation matching and literal binding patterns are separate
     * from evaluating a computation. An eager structural adapter must not
     * execute a relation embedded in a pattern. */
    bool structural_equation_heads;
    bool exact_equation_arity;
    bool literal_binding_patterns;
    /* HE: the variables of a binding pattern belong to the expression around
     * it, so an answer reports what it bound in them, as it reports its
     * other variables. */
    bool pattern_variables_visible;
    /* A completed call with no applicable equation may remain syntax. A
     * matched equation with no returns still completes with no returns. */
    bool unmatched_call_is_value;
    bool newest_match_first;
    bool empty_result_is_failure;
    /* HE's case: a key with no results is switched on Empty, so the first
     * arm whose pattern matches Empty answers, a variable pattern included,
     * and an Empty pattern matches an Empty value as data.  PeTTa's case
     * takes only a written Empty arm, for a key with no results. */
    bool case_switches_on_empty;
    /* PeTTa's typed calls, whose failed checks only filter: a value that a
     * callee's own range check, or a trusted version, typed at a closed
     * type is not checked there again. */
    bool range_discharge;
    bool retain_query_variable_identity;
    /* An eager tuple completes an argument before starting the next one.
     * A fault occurrence returns from this application, rather than becoming
     * a field in its constructed value. */
    bool eager_argument_faults;
    /* Typed raised occurrences propagate to the nearest explicit observer;
     * no Error-shaped completed value is reclassified here. */
    bool failure_values;
    /* A language whose declared-type applications follow a non-PeTTa typing
     * protocol (such as Prime's gradual/DTT BadArgType/BadType semantics)
     * declines declared-type applications rather than running PeTTa's
     * silent-failure type-guard protocol or constructing them unchecked. */
    bool decline_declared_typed_calls;
    /* PeTTa's collections are findall: an error raised while collecting
     * aborts the collection and propagates, as an exception does in
     * SWI-PeTTa.  Other dialects keep a raised error as an occurrence. */
    bool raises_abort_collections;
    /* PeTTa runs every dispatch it decides at run time -- an application
     * whose head is a variable or an expression, `reduce`, a list native's
     * element call -- under an implicit handler: an error its body raises
     * fails that path alone, and every other alternative remains
     * (DispatchErrorScope.recover_add).  Argument evaluation is outside it. */
    bool dispatch_recovers_branch_locally;
    /* PeTTa reads a special form as syntax only where it is written: a head
     * reached at run time is a value, applied to evaluated arguments
     * (petta_semantics_runtime_head). */
    bool forms_are_written_syntax;
    /* A `hyperpose` runs its branches in turn, each only when an answer of
     * it is asked for: PeTTa under an observer of what an answer read. */
    bool branches_in_turn;
    /* Optional query union uses the ordinary ordered choice trail.  A pipe
     * in a base-profile pattern remains literal atom syntax. */
    bool additive_match_queries;
    /* Syntax admitted by this execution view; zero is the ordinary dialect.
     * Each resulting candidate carries its own head-binding policy. */
    unsigned admitted_rule_forms;
    /* A `once` whose body is one call to the open tier takes its witness
     * from a portfolio of depth-first search and iterative deepening. */
    bool first_witness_portfolio;
    /* When a transform with takes or a destination space returns its
     * result to a `once`, the once limits it to its first firing; when that
     * firing answers nothing, the once goes on to its other alternatives. */
    bool once_observes_firing;
    /* What a variable holds is data in the code of a transform as it is in a
     * function's (cetta_transform_keep_values). */
    bool transform_keeps_values;
    /* The language's answer-traversal materializer beside `collapse`:
     * `reify` where the profile offers it, and `collapse` in plain PeTTa,
     * which has no `reify`.  A zero field means `collapse`, for standalone
     * machine clients that omit it. */
    SymbolId reify_head;
    /* PeTTa, whose extended profile offers `select` and `collect`: where the
     * profile allows them they are the machine's own controls, the first
     * answers of a body and all of them; otherwise they are the host's. */
    bool bounded_collections;
    /* A value is never evaluated again: where a value stands in a text that
     * runs, it stands there as a constant.  Only the text's plan tells such
     * a value from a call that is written there, so a text without a plan
     * has a variable in the value's place, bound to the value.  False for
     * HE, which evaluates what it has substituted. */
    bool values_are_constants;
    /* PeTTa's index-atom, intersection-atom and subtraction-atom relate
     * their operands: nth0/3 and select/3 bind the variables in them. */
    bool list_operations_unify;
    /* Explicit dependent domains belong to the active language profile,
     * not to the shared declaration cache. */
    bool dependent_type_domains;
    /* The 1.1 PeTTa law: car-atom of () raises; earlier versions return (). */
    bool raises_empty_car;
    /* petta@1.1.c's call contracts: a typed call checks a position whose
     * declared type is not a variable, its check commits to its first
     * answer and raises the language's type error when it has none, and no
     * run-time dispatch recovers that error. */
    bool call_contracts;
    /* HE gives `if` equations only for True and False, so a condition that
     * is neither leaves the call itself, branches unevaluated, as its value.
     * PeTTa takes any other condition value as false. */
    bool if_keeps_undecided_call;
    /* The same operand policy used by compiled equation cursors. */
    Atom *(*scalar_value)(Arena *arena, Atom *op, Atom *x, Atom *y);
    /* Cold-path refusal for values the source language leaves undecided
     * (non-Boolean `if` conditions, wrong-kind builtin operands, Error
     * values): the effect-free run declines so the language's own evaluator
     * answers the whole query. NULL for PeTTa and HE. */
    bool (*undecided)(void *context, const Atom *atom);
    /* Use the same body projection as the compiled equation entry. */
    CettaEquationBodyView equation_body_view;
    /* Whether a collected tuple would evaluate further where a binder
     * instantiates it, as HE evaluates it there: the machine declines its
     * run at such a tuple.  Set only for a run that can be declined and
     * reads a collected value so. */
    bool (*collected_value_reducible)(void *context, Space *space,
                                      Atom *value);
    /* A run admitted free of effects (completion_streams_successes): a
     * value a space's row gives a match's template that the language would
     * evaluate further, whose code may have effects, which a run evaluated
     * again would run twice.  The machine declines before any instance of
     * such a match runs. */
    bool (*row_value_reducible)(void *context, Space *space, Atom *value);
    /* The aggregate of a call of one of HE's library collection functions
     * whose library equation is in force (`unique` and the like), or
     * SYMBOL_ID_NONE: the machine runs the call as that definition, with
     * the arguments in place. */
    SymbolId (*he_library_stream)(void *context, Space *space, Atom *call);
    /* No computation of this run has an effect, so a completed producer may
     * hand its successes on as they arrive and hold back only its errors:
     * the completed answers, normalized, are the same. */
    bool completion_streams_successes;
    /*
     * Called immediately before a machine transition.  Returning false
     * suspends without consuming the pending goal, so the same machine can
     * resume when its caller restores a budget or clears cancellation. The
     * source packet is borrowed only for this call; its occurrence survives
     * suspension. Physical allowance is independent of its semantic debit.
     */
    bool (*permit_transition)(void *context, const CettaSourceStep *source);
    /* Checked before transition budgeting and before consuming the goal or
     * alternative. False retains that exact operation for a later executor.
     * The borrowed operand view is descriptive, not a forced value. */
    PettaMachineOperationPermit permit_operation;
    /* NULL uses the host context. A separate borrowed context lets a debugger
     * compose the permission callback without replacing every host service.
     * It shares the host's lifetime contract and is fixed across an image;
     * distinct external contexts do not acquire transfer equivalence merely
     * by using equal callback pointers. */
    void *permit_operation_context;
    /* A host may allocate into a private universe while executing against a
     * shared root Space. Only an outermost, quiescent machine boundary may
     * offer it; the host validates its current ownership and serializes the
     * physical transition. A missing pair keeps the Space's ordinary offer. */
    TermUniverse *allocation_universe;
    void (*collect_allocation_universe)(void *context, TermUniverse *universe);
    /* After committed full machine-root tracing, finish the owner's universe
     * trace and State/image reclamation at a quiescent boundary. DEFERRED
     * leaves pressure debt outstanding; only COMPLETE establishes survivors.
     * A missing hook offers no native-image reclamation guarantee. */
    PettaMachineNativeCollectionResult (*collect_native_images)(
        void *context, TermUniverse *universe);
    /* True only when compiled, bounded pure instructions do not consume a
     * finite transition purse.  A metered host leaves this false so equation
     * selection retains the canonical transition boundary. */
    bool unlimited_transition_budget;
    /* Only the ordinary, unmetered PeTTa host may observe private returns
     * for subsequent instantiation. Retained and scripted hosts default off. */
    bool allow_result_templates;
    PettaMachineHostMode (*classify)(
        void *context, Space *space, Atom *expression);
    /* The classifier may answer PETTA_MACHINE_HOST_READY_OVERRIDE, which
     * supersedes a machine-native form.  A host that never does leaves this
     * false; the machine then classifies only where another mode decides
     * something. */
    bool classify_may_override;
    /* Publish a space under a written name. Only a host that admits the
     * extended bind!-Space form supplies this operation. */
    bool (*bind_space)(void *context, Space *space, Arena *arena,
        Atom *name, Atom *value);
    /* Direct grounded execution is a physical realization of a language
     * call.  The host therefore retains profile-owned admission for each
     * shared opcode; absence preserves the standalone machine's unrestricted
     * embedding contract. */
    bool (*builtin_allowed)(void *context, SymbolId head);
    /* Optional language-owned application of an already completed primitive.
     * Numeric register instructions retain their common direct path; other
     * calls use the host's domain and result contracts. */
    bool (*grounded_call)(void *context, Space *space, Arena *arena,
        Atom *head, Atom **arguments, uint32_t argument_count,
        CettaCallOutcome *outcome);
    /* The resolved receiver supplies rows. The machine's program evaluates
     * each instance. A language with its own match rules (numeric coherence,
     * completed snapshots) supplies every row before any template runs. */
    bool (*match_atoms)(void *context, Space *space, Arena *arena,
        Atom *pattern, BindingSet *atoms);
    /* Optional: the same atoms given directly as instances of the template, in
     * atom order. False declines without effect; the atoms are then taken. */
    bool (*match_instances)(void *context, Space *space, Arena *arena,
        Atom *pattern, Atom *template, Atom ***instances, CettaIndex *count);
    /* The same instances where the run's reads are observed, each on the path
     * of the atoms it comes from. */
    bool (*match_answers)(void *context, Space *space, Arena *arena,
        Atom *pattern, Atom *template, OutcomeSet *instances);
    /* Optional: a language that completes every producer before its caller
     * consumes it may let an admitted relation stream its answers instead. */
    bool (*stream_head_admitted)(void *context, Space *space, Arena *arena,
        SymbolId head, uint32_t arity);
    bool (*stream_admitted)(void *context, Space *space, Arena *arena,
        Atom *call);
    /* Authority for authored equations sharing an intrinsic head. APPEND
     * enumerates the intrinsic first; OWNED selects this space's equations;
     * PROTECTED retains atoms as data without executing them. */
    /* Whether running an occurrence, or the goals it runs before child
     * BEFORE_CHILD, may change the program
     * (petta_program_occurrence_may_change_program).  An output projection
     * leaves open each data occurrence such goals precede.  NULL: any goal
     * with a call may. */
    bool (*may_change_program)(void *context, Space *space, Atom *source,
                               const PettaPlanNode *plan,
                               uint32_t before_child);
    PettaMachineBuiltinEquations (*builtin_equations)(
        void *context, Space *space, SymbolId head, CettaExprLen arity);
    /* Exact mutable authority for deciding whether an expression root is
     * callable.  A missing token disables reuse of derived callability
     * judgments; it never makes an unknown host registry look immutable. */
    bool (*callability_authority_token)(
        void *context, PettaMachineAuthorityToken *token);
    /* The observer and fields are borrowed for this read-only callback. */
    PettaMachineSpaceQueryAdmission (*admit_space_query)(
        void *context, Space *space,
        SymbolId head, const CettaGsltTermCursorV1 *arguments,
        CettaExprLen arity, CettaGsltTermCursorObserverV1 observer);
    /* The typed counterpart retains one lexical context per argument.
     * It is used after strict argument evaluation has produced explicit
     * closure values but before a whole call is materialized. */
    PettaMachineSpaceQueryAdmission (*admit_space_query_values)(
        void *context, Space *space,
        SymbolId head, Bindings *environment,
        const BindingValue *arguments, CettaExprLen arity);
    Space *(*resolve_space)(
        void *context, Space *root_space, Arena *arena,
        Atom *reference);
    /* An actual query read, distinct from resolving a resource handle or
     * choosing a mutation destination. The host may retain this authority
     * after the local match cursor returns. */
    void (*observe_space_read)(void *context, SpaceReadToken read);
    /* A caller retaining individual query dependencies may also need
     * the pattern after applying the caller's bindings. An unresolved
     * location is supplied by name until it has storage. AT, when not NULL,
     * is the earlier point at which the space was read instead. */
    void (*observe_match)(void *context, SpaceReadToken read, Atom *pattern,
                          Atom *location, const SpaceEntry *at);
    /* Where that observer keeps what each answer rests on (read_log.h);
     * NULL when no answer is asked for it. */
    CettaReadLog *reads;
    /* A call has an answer that the shared table keeps: it has the same one
     * again until the table goes (petta_machine_table_memory), whatever has
     * become of the READS the answer was once made of. */
    void (*observe_remembered)(void *context, const SpaceReadToken *reads, size_t len);
    /* READ as a reading of the space that lasts: one of a transaction's
     * private copy as one of the space it was copied from, as that stood
     * then.  NULL when the host has no transactions. */
    SpaceReadToken (*lasting_read)(void *context, SpaceReadToken read);
    /* Outside a speculative step, NULL. Inside, the original of a
     * still-equivalent program copy, or the working program itself. */
    Space *(*step_program)(void *context, Space *space);
    /* A copy of SPACE as it stands, as a space atom in ARENA: what
     * with-space-snapshot binds.  NULL when it cannot be made. */
    Atom *(*snapshot_space)(void *context, Space *space, Arena *arena);
    /* Resolve a language-owned value reference only after its authored
     * occurrence reaches a SOLVE boundary.  A successful lookup returns a
     * machine-owned value in `resolved`; an unbound reference succeeds with
     * NULL so the original atom remains ordinary data.  Planning and
     * classification never invoke this service and therefore cannot add
     * demand merely to discover an optimization. */
    bool (*resolve_value_reference)(
        void *context, Arena *arena, Atom *reference,
        Atom **resolved);
    /* Some languages assign reference meaning even to an occurrence whose
     * source plan otherwise classifies it as a value.  Others preserve such
     * an authored occurrence as data.  The host owns that language policy;
     * the search machine still resolves only at a SOLVE boundary. */
    bool resolve_value_references_in_value_role;
    Atom *(*activate_scope)(void *context, Space *space, Arena *arena,
                            Atom *expression);
    /* Evaluate a goal the machine hands to the host, adding its answers to
     * `outcomes`; `end` says how the evaluation ended (call_outcome.h):
     * FAILURE once its answers are given, RAISED with an error the host
     * evaluation raised and did not catch, whose answers are then dropped,
     * or INTERRUPTED when cancellation or an exit request stopped it. */
    bool (*evaluate)(
        void *context, Space *space, Arena *arena, Atom *expression,
        const Bindings *environment, OutcomeSet *outcomes,
        CettaCallOutcome *end, const CettaDelayView *delay);
    /* Preserve the translation-stage classification of an authored source
     * occurrence when evaluation crosses a host-owned boundary.  The plan is
     * positional metadata for `expression`; NULL means that this boundary
     * has no earlier translation event to transport.  Hosts which do not
     * model staged callability may omit this callback and use `evaluate`.
     * An operation may leave its last evaluation to the machine: `end` is
     * then VALUE with the expression whose answers are the operation's, and
     * `plan` is its plan.  The machine solves it in the operation's place,
     * under the bindings of the one outcome.  `expression` itself is data:
     * the machine evaluates its elements. first_answer is the demand
     * on this operation after its result constraint is accounted for.
     * It does not impose a limit on its operands. */
    bool (*evaluate_planned)(
        void *context, Space *space, Arena *arena, Atom *expression,
        const PettaPlanNode **plan,
        const Bindings *environment, OutcomeSet *outcomes,
        CettaCallOutcome *end, const CettaDelayView *delay, bool first_answer);
    /* A strict application whose arguments the machine has computed.  The
     * host applies its operation to those values without evaluating them
     * again, and returns false, adding nothing, when the operation needs
     * the ordinary evaluator; the call then goes to evaluate as before.
     * `end` is how an applied operation ended, as for `evaluate`: RAISED
     * with its error, which adds no answer.  `declined` is set when the
     * operation was tried and does not apply to these values.  Optional. */
    bool (*apply_ready_values)(
        void *context, Space *space, Arena *arena,
        const CettaInvocation *invocation,
        const Bindings *environment, OutcomeSet *outcomes,
        CettaCallOutcome *end, bool *declined);
    /* A typed call whose arguments `computed` marks the machine is about
     * to evaluate, read before any of them runs: `written` holds the call's
     * `length` elements as written, `ready` its other arguments' values.
     * False where the host types no such call.  Otherwise *defer leaves the
     * call, as written, to the host's evaluation, or formals[i] is what
     * argument i's value is cast at once it returns (he_cast_argument): a
     * type, a variable holding another argument's value, whose type it is,
     * or NULL for no cast; and batches[i] whether that argument may give
     * more than one answer, which the cast then reads as one batch.
     * Optional. */
    bool (*he_argument_formals)(
        void *context, Space *space, Arena *arena, Atom *const *written,
        CettaExprLen length, Atom *const *ready, const uint8_t *computed,
        Atom **formals, uint8_t *batches, bool *defer);
    /* The cast of an argument's value at its formal: adds nothing where it
     * passes, otherwise the errors that answer the call.  With `peer`,
     * `formal` is the value whose type the formal is.  Required with
     * he_argument_formals. */
    bool (*he_cast_argument)(
        void *context, Space *space, Arena *arena, Atom *value,
        Atom *formal, bool peer, OutcomeSet *errors);
    /* Mark a completed datum (a native operation's completed value or a
     * matched space row) so later demand treats its closed expressions as
     * values rather than re-executing them as code. */
    Atom *(*complete_value)(
        void *context, Space *space, Arena *arena, Atom *value);
    /* HE interpretation owns source demand and first-applicable overload
     * selection. Terminal judgments return values; an admitted application
     * returns fresh signatures with each correlated result contract. Arrays
     * are caller-owned, atoms belong to arena. No source body runs here. */
    bool (*prepare_he_type)(
        void *context, Space *space, Arena *arena, Atom *source, Atom *type,
        bool *handled, bool *untyped, PettaTypeCall **calls, uint32_t *count,
        OutcomeSet *values);
    /* One host-owned intrinsic reduction after the HE argument contracts
     * have run. Atom operands are still held syntax. Interpreted results
     * return through the same retained HE_INTERPRET goal as an equation RHS;
     * an unreduced result is already the final observation of this call. */
    bool (*reduce_he_call)(
        void *context, Space *space, Arena *arena, Atom *call,
        const Bindings *environment, bool *handled, bool *interpret,
        OutcomeSet *values, CettaCallOutcome *end);
    /* The surrounding owned agenda supplies preferred HE argument streams.
     * A pending source retains its type and real machine return point. */
    bool external_he_sources;
    /* An enclosing native handler owns this held call. Its source, expected
     * type and caller destination stay in the machine until an owned return
     * supplies a value and the completed branch environment. */
    bool (*owns_call)(void *context, const Atom *expression);
    /* Whether the operation `head` names makes a value built to be consumed
     * by later calls, such as a grounder's program: the machine then gives
     * apply_ready_values its old generation as the arena, so no collection
     * copies the value, and settles there whatever of the answers refers to
     * younger storage.  Optional. */
    bool (*result_long_lived)(void *context, const Atom *head);
    /* Cold table-control entry points shared by all machines from this host. */
    const PettaMachineOptionalServices *optional_services;
    /* Complete a native invocation that has already executed. No refusal
     * or native replay is permitted here; terminal faults go through end.
     * Its values retain their provenance and conditional roots. */
    void (*deliver_native_return)(
        void *context, Space *space, Arena *arena, CettaCallOutcome outcome,
        const Bindings *environment, OutcomeSet *outcomes,
        CettaCallOutcome *end, CettaEvalCompletion *completion);
    /* Create a new translation event at an explicit forcing boundary such as
     * PeTTa `eval`.  A returned plan fixes callability for that occurrence;
     * NULL declines because the host could not establish the event. */
    const PettaPlanNode *(*translate_source)(
        void *context, Space *space, Atom *expression,
        const Arena *const *source_arenas, size_t source_arena_count);
    /* Enumerate the intrinsic answers of the language's `get-type`
     * relation after its subject has reached the ready-value boundary.
     * The returned pointer array is caller-owned; every Atom is owned by
     * `arena`. A NULL target is a fresh type; a non-NULL target is the
     * current required-type operand, not a post-enumeration filter.
     * Explicit user equations remain ordinary later relation
     * equations and are not included by this service. */
    bool (*get_type)(
        void *context, Space *space, Arena *arena, Atom *value, Atom *target,
        Atom ***types, uint32_t *count, CettaEvalCompletion *completion);
    /* Construct the active language's public Boolean datum.  Search owns the
     * truth relation; spelling and representation remain language-owned. */
    Atom *(*boolean_value)(
        void *context, Arena *arena, bool value);
    /* Profile-owned data constructors are fixed when the machine is built;
     * the machine never consults ambient session state while executing. */
    bool (*is_data_constructor)(
        void *context, SymbolId head, CettaExprLen arity);
    /* An executable source or residual occurrence has been resolved under
     * the current branch environment but has not executed.  A transactional
     * host may refuse it and restart through its canonical evaluator.
     * Residual static calls are included because specialization must not
     * erase the authority boundary of a dynamic source head. */
    bool (*prepare_resolved_call)(
        void *context, Space *space, Arena *arena,
        Atom *resolved_call, Atom **prepared_call);
    /* A generated determinate-fold program may own a lexical fold without
     * constructing one goal and accumulator variable per input item. */
    PettaMachineFoldResult (*foldl_single_result)(
        void *context, Space *space, Arena *arena,
        Atom *items, Atom *initial,
        Atom *accumulator_binder, Atom *item_binder,
        Atom *step_expression, const PettaPlanNode *step_plan, const Bindings *environment,
        Atom **result_out);
    /* Sequence a closed numeric producer directly into a lexical fold.
     * A completed value is ready for unification. An expression result is
     * the already-materialized undelivered suffix and its prior accumulator;
     * the machine resumes its existing fold continuation over those values. */
    bool (*foldl_producer)(
        void *context, Space *space, Arena *arena,
        Atom *items, Atom *initial, Atom *accumulator_binder, Atom *item_binder,
        Atom *body, const Bindings *environment, CettaCallOutcome *result);
    /* A generated determinate-map program may own a lexical map without
     * allocating one result variable and one relational goal per item.
     * NOT_APPLICABLE preserves the complete relational product. */
    PettaMachineFoldResult (*map_single_result)(
        void *context, Space *space, Arena *arena,
        Atom *items, Atom *item_binder, Atom *body_expression,
        const PettaPlanNode *body_plan, const Bindings *environment, Atom **result_out);
    /* A generated determinate predicate may own a lexical filter.  It keeps
     * each source occurrence whose unique pure result is the active
     * language's true value, preserving order and duplicates.  Any effect,
     * choice, suspension, stale read, or unsupported result declines before
     * publication, leaving the existential relational filter authoritative. */
    PettaMachineFoldResult (*filter_single_result)(
        void *context, Space *space, Arena *arena,
        Atom *items, Atom *item_binder, Atom *predicate_expression,
        const PettaPlanNode *body_plan, const Bindings *environment, Atom **result_out);
    /* Give the answers of a collapse one by one, without building their
     * list.  The callback is the consumer algebra; length is only its first
     * use.  NOT_APPLICABLE leaves canonical evaluation authoritative. */
    PettaMachineFoldResult (*pull_collection_single_result)(
        void *context, Space *space, Atom *producer,
        const Bindings *environment,
        PettaMachineBorrowedItemConsumer consume_item,
        void *consumer_context);
    /* Consume a let-bound pure collection that BODY alone reads directly into
     * a data append. The host stages all atoms before publication; false
     * leaves the original let authoritative, including effects and visible
     * bindings. */
    bool (*append_private_collection)(
        void *context, Space *space, Arena *arena,
        Atom *binder, Atom *producer, Atom *body,
        const PettaPlanNode *producer_plan,
        const Bindings *environment, CettaCallOutcome *result);
    /*
     * Named-state arguments have already been evaluated by the PeTTa
     * machine.  The host owns only registry lookup/mutation; it must not
     * recursively reinterpret the ready value through another evaluator.
     * Outcome environments may contain only substitutions learned by the
     * operation.  The machine retains the input environment; legacy hosts
     * that return it again are reduced to an exact-prefix delta before use.
     */
    bool (*named_state)(
        void *context, Space *space, Arena *arena, PeTTaForm form,
        Atom *name, Atom *value,
        const Bindings *environment, OutcomeSet *outcomes,
        CettaCallOutcome *end);
    /*
     * `add-atom` after the space argument is a value and the payload has
     * been substituted: a ground payload, or one holding variables where
     * the set keeps the atom as its alpha key (space_keys_open_occurrence).  The host owns storage, typing, and program
     * observation through the shared admit authority.  Returning false
     * declines to ordinary host evaluation.  On true, `*result` is the
     * language success value or an error atom. True commits entry; a
     * missing result is a host fault and cannot reopen ordinary evaluation.
     */
    bool (*admit_atom)(
        void *context, Space *space, Arena *arena,
        Atom *call, Atom **result);
    /*
     * A match a collection takes whole, `query` with its bindings applied,
     * answered at once by the native query path when the host admits it: DONE
     * sets `*value` to the collection, or under `count_only` to its count;
     * DECLINED has done nothing; FAILED may have made some of the match's
     * effects.  The path reads a query by its atoms alone, and declines one
     * whose plan says otherwise.
     */
    CettaNativeQueryStatus (*native_collect)(
        void *context, Space *space, Arena *arena, PettaText query,
        bool count_only, bool wrap_collection, Atom **value);
    /* The same for a query whose source reads everything before it makes
     * anything (a collection spread by superpose). */
    CettaNativeQueryStatus (*native_collect_snapshot)(
        void *context, Space *space, Arena *arena, PettaText query,
        bool count_only, bool wrap_collection, Atom **value);
    /* The same for `(match S P (let PAT T E))` answered once for each
     * distinct instance of T (a collection's unique-atom spread). */
    CettaNativeQueryStatus (*native_collect_distinct_snapshot)(
        void *context, Space *space, Arena *arena, PettaText query,
        bool count_only, Atom **value);
    /* `(match S P (if TEST DATA (empty)))`, either branch empty, with its
     * bindings applied: P one pattern, TEST comparisons of the solutions'
     * values that the native path reads, and DATA an atom answering itself.
     * DONE sets `*value` to the instances of DATA for the solutions TEST
     * passes, read on the occurrences of S visible now; it reads no other
     * space and makes no effect.  DECLINED has done nothing.  Optional. */
    CettaNativeQueryStatus (*native_filter)(
        void *context, Space *space, Arena *arena, PettaText query,
        Atom **value);
    PettaSpecializeResult (*prepare_call)(
        void *context, Space *space, Arena *result_arena,
        Atom *call, Atom **prepared_call);
    /* A closed revision-pinned pure invocation borrows its ready operands
     * synchronously. `source_call` is optional syntax already owned by the
     * caller; admission must not require a reconstructed call expression.
     * Returns a completed value, logical failure or interruption. Only false
     * declines the realization, with the borrowed invocation untouched. */
    bool (*execute_prepared_pure_call)(
        void *context, Space *space, Arena *result_arena,
        const CettaInvocation *invocation, Atom *source_call,
        CettaCallOutcome *outcome);
    /* A closed call whose arguments are calls, run as one register region:
     * the register code evaluates the arguments and the call, and no
     * intermediate value leaves it.  Returns a completed value, logical
     * failure or interruption; false declines, having done nothing. */
    bool (*execute_prepared_pure_region)(
        void *context, Space *space, Arena *result_arena, Atom *expression,
        CettaCallOutcome *outcome);
    /* A revision-keyed program fact: the relation has already declined
     * prepared compilation, so no closed call of it executes there.  Read
     * before a call is proved closed or materialized; false means only
     * that no decline is known. */
    bool (*prepared_pure_call_declined)(
        void *context, Space *space, SymbolId head, CettaExprLen arity);
    /* A current proof about a closed pure call with ready operands.
     * The ordinary machine remains responsible for dispatch, evaluation
     * and completion. A refusal preserves every alternative. */
    bool (*prepared_pure_branching)(
        void *context, Space *space, Arena *scratch, Atom *call,
        CettaPreparedPureBranching *fact);
    /* A revision-keyed program fact: the relation has declined compilation
     * of its ordered answers (collect_closed_answers).  False means only
     * that no decline is known. */
    bool (*closed_answers_declined)(
        void *context, Space *space, SymbolId head, CettaExprLen arity);
    /* For a language whose producers complete before their callers consume
     * them: the closed call's finite answers from the same producer its
     * canonical evaluator uses, run to completion. True transfers completed
     * data occurrences in `outcomes`. False with COMPLETE publishes nothing
     * and leaves the invocation to equation search. An incomplete cause
     * stops the caller without publishing the unconsumed frontier or retrying
     * the producer. Completion metadata remains separate from answer shape. */
    bool (*collect_closed_answers)(
        void *context, Space *space, Arena *result_arena,
        Atom *prepared_call, OutcomeSet *outcomes, CettaEvalCompletion *completion);
    /* Whether a ground term evaluates to itself in the host language: a
     * grounded value, a symbol nothing defines, or a term of constructors
     * with no error field. */
    bool (*normal_data_value)(
        void *context, Space *space, Arena *scratch, Atom *atom);
    /* Every host authority an open cursor's enumeration depends on besides
     * the Space program: callability, transaction state, and the
     * relation-dispatch registrations.  Equal tokens at two times mean the
     * cursor's remaining answers are the ones equation search would find. */
    bool (*answer_authority_token)(
        void *context, PettaMachineAuthorityToken *token);
    /* Open a revision-pinned enumeration of a call whose arguments may hold
     * unbound variables, over the compiled open equation tier using an
     * already-acquired, retained `program`, with the consumer's `expected`
     * value as its destination.  Each answer reports the call's value and
     * the values of `query_vars` (every variable of the call and of
     * `expected`), built in `answer_arena`.  With `source_output_constraints`
     * an equation's statically known output meets the destination before its
     * effects, as in this machine.  NULL declines to canonical equation
     * search. The call is already prepared: its argument demands and guards
     * have run. With evaluate_result=false the equation RHS is returned as
     * substituted data instead of evaluated. */
    CettaOpenEquationCursor *(*open_relation_cursor)(
        void *context, Space *space, Arena *answer_arena,
        Arena *stable_arena, CettaOpenEquationProgram *program, Atom *call,
        Atom *expected, Atom *const *query_vars, uint32_t query_var_count,
        bool evaluate_result, bool source_output_constraints, bool dispatch_recovers,
        bool count_only, uint64_t activation_budget, uint32_t depth_bound);
    /* The answers of `body`, a compound form, compiled on the open tier as
     * the body of an equation over `parameters` (the body's variables its
     * caller bound), entered with `arguments` (their values); a query's
     * body has none.  NULL when the tier does not take it. */
    CettaOpenEquationCursor *(*open_body_cursor)(
        void *context, Space *space, Arena *answer_arena,
        Arena *stable_arena, Atom *body, Atom *const *parameters,
        Atom *const *arguments, uint32_t arity,
        Atom *expected, Atom *const *query_vars, uint32_t query_var_count,
        bool source_output_constraints, bool dispatch_recovers,
        bool count_only);
    /* Look up (and when `create` is true, compile) the open-tier program for
     * (head, arity) in one cache probe.  On PETTA_OPEN_RELATION_ADMITTED,
     * `*program_out` holds a retained, non-relaying program that the caller
     * releases via cetta_open_equation_program_release. */
    PettaOpenRelationAcquireStatus (*open_relation_acquire)(
        void *context, Space *space, SymbolId head, CettaExprLen arity,
        bool evaluate_result, bool create,
        CettaOpenEquationProgram **program_out);
    /* Native opt-in capabilities whose names are not part of the core
     * PeTTa presentation.  Returning known=false leaves the occurrence
     * available to ordinary equations, data, or an optional foreign
     * extension. */
    PeTTaNamedArity (*native_named_arity)(
        void *context, SymbolId head, CettaExprLen supplied);
    PeTTaNamedArity (*foreign_named_arity)(
        void *context, SymbolId head, CettaExprLen supplied);
    /* Same classification including plan-time auto-resolved engine names;
     * consulted only for occurrences whose compiled plan is a call. */
    PeTTaNamedArity (*foreign_named_arity_resolved)(
        void *context, SymbolId head, CettaExprLen supplied);
    /* Engine-probing variant for call-by-construction sites (symbol-space
     * match): may register the name as auto-resolved on first proof. */
    PeTTaNamedArity (*foreign_named_arity_resolving)(
        void *context, SymbolId head, CettaExprLen supplied);
    /* Whether the foreign engine defines the predicate name/arity now,
     * registering nothing.  NULL: it defines none. */
    bool (*foreign_predicate_defined)(
        void *context, SymbolId name, CettaExprLen arity);
    /* Document signatures constrain input counts even while the particular
     * equation has yet to be installed or has been removed. */
    PettaProgram *source_program;
    /* A program function with no current equation may have live rows
     * asserted for the same source arity in the predicate store. */
    bool (*source_predicate)(void *context, Space *space, SymbolId name, CettaExprLen arity);
    /* Whether NAME at ARITY arguments is a function of PeTTa's library
     * still as the library defines it, no Prolog the program ran having
     * redefined it.  NULL: the session has no such library. */
    bool (*library_function_current)(
        void *context, SymbolId name, CettaExprLen arity);
    /* `end`: how a recognized call ended (call_outcome.h), FAILURE after
     * its answers or RAISED with its error. */
    /* `delay`: the machine's delayed goals, which the call carries in and
     * reads back (delay_service.h). */
    bool (*extension_call)(
        void *context, Arena *arena,
        Atom *expression, Atom *expected,
        const Bindings *environment, OutcomeSet *outcomes,
        bool *recognized, CettaCallOutcome *end,
        const CettaDelayView *delay);
    bool (*candidate_snapshot_lease)(
        void *context, Space *space, SymbolId head,
        PettaCandidateSnapshotLease *lease,
        PettaCandidateSnapshotStats *stats);
    /* The few candidates of a closed call of a function that keeps changing;
     * false asks for all (petta_program_call_candidate_lease). */
    bool (*function_changes)(void *context, Space *space, SymbolId head);
    /* Whether leaving out the goals of an occurrence could be noticed
     * (petta_program_occurrence_is_observable). */
    bool (*occurrence_is_observable)(void *context, Space *space, Atom *source,
                                     const PettaPlanNode *plan);
    /* An open one counts, and takes them all. */
    void (*count_open_call)(void *context, Space *space, SymbolId head);
    bool (*call_candidate_lease)(
        void *context, Space *space, Atom *call,
        PettaCandidateSnapshotLease *lease);
    /* Optional evidence interpretation for a relational call.  The first
     * callback creates one branch-independent call occurrence; the second
     * appends evidence for a successfully matched equation to a branch-local
     * delta.  That delta joins the same rollback trail as substitutions.
     * A NULL pair means that equation execution has no evidence side channel. */
    uint64_t (*begin_relation_call)(
        void *context, SpaceReadToken read, Atom *query);
    bool (*record_equation_use)(
        void *context, Arena *owner, uint64_t call_occurrence,
        const PettaEquationCandidate *candidate, Atom *result,
        const Bindings *environment, Bindings *evidence_delta);
    /* Notification after the recorded evidence joins the branch's live
     * environment. A consumer may retain the resulting occurrence identity;
     * the notification cannot change the merge or authorize another step. */
    void (*equation_use_merged)(
        void *context, const Bindings *evidence_delta, const Bindings *environment);
    /* True only when record_equation_use observes the structural result payload.
     * A host that supplies record_equation_use but omits this callback is treated
     * conservatively as payload-observing.  When false, the machine may fuse
     * activation and outer-environment substitution before recording the
     * occurrence IDs; the callback must then ignore the result payload. */
    bool (*equation_result_payload_observed)(void *context);
    bool (*translator_rule_contains)(
        void *context, SymbolId head);
    /* A declaration fixes the call's answer semantics even when its
     * generator has effects. Reusing an unfinished round is separate. */
    bool (*tabled_relation_contains)(
        void *context, SymbolId head, CettaExprLen arity);
    bool (*tabled_relation_incremental)(
        void *context, SymbolId head, CettaExprLen arity);
    /* A named dynamic predicate declared incremental covers matches of
     * that space and row width. A missing space can acquire a name later. */
    void (*observe_incremental_match)(void *context, Space *program,
        const Space *source, SymbolId name, Atom *pattern, CettaLook *look);
    /* Deep candidate selection (MatchDecision) for a call of a named
     * relation.  Selection omits only the equations whose left-hand sides
     * cannot match the call; it binds nothing and runs nothing, so a
     * relation's effects do not bear on it.  Absence or refusal attempts
     * every equation in source order. */
    bool (*selection_relation_admissible)(
        void *context, Space *space,
        SymbolId head, CettaExprLen arity);
    /* The earliest program revision whose interpretation of this relation
     * is still equivalent. Absence keeps global invalidation. */
    uint64_t (*tabled_relation_unchanged_since)(
        void *context, Space *space, SymbolId head, CettaExprLen arity);
    /* A generator's complete observation depends only on the pinned Space
     * and the table answers it reads. Refusal preserves ordinary rounds.
     * The machine captures that Space version, withdraws the license after
     * a change, and requires append-only active answers in a leased table.
     * Completed-answer retention follows the separate table mutation policy. */
    bool (*tabled_relation_round_reusable)(
        void *context, Space *space,
        SymbolId head, CettaExprLen arity);
    /* A shared table is an optional physical realization.  The language
     * still decides which relations are memoized through the callbacks
     * below; merely supplying storage cannot make a call cacheable. */
    PettaMachineTable *shared_table;
    /* Optional session storage for the compiled match decisions of the
     * root machine's space. */
    PettaMatchDecisionRepository *match_decisions;
    bool (*memoized_relation_contains)(
        void *context, SymbolId head, CettaExprLen arity);
    PettaMemoAggregateMode (*memoized_relation_aggregate)(
        void *context, SymbolId head, CettaExprLen arity);
    uint32_t (*memoized_relation_float_precision)(
        void *context, SymbolId head, CettaExprLen arity);
    uint32_t (*memoized_relation_answer_limit)(
        void *context, SymbolId head, CettaExprLen arity);
    uint64_t (*memoized_relation_size_limit_bytes)(
        void *context, SymbolId head, CettaExprLen arity);
    void (*memoized_relation_observed)(
        void *context, SymbolId head, CettaExprLen arity,
        bool cache_hit);
    void (*memoized_relation_bypassed)(
        void *context, SymbolId head, CettaExprLen arity);
    void (*memoized_relation_truncated)(
        void *context, SymbolId head, CettaExprLen arity);
    /*
     * Transactions are explicit machine delimiters.  The host owns the
     * mutable-resource snapshot, while the machine owns relational control:
     * the first successful body path commits and body exhaustion rolls back.
     * A begun transaction must remain valid across machine suspension.
     */
    bool (*transaction_begin)(
        void *context, Space *space, Arena *arena,
        void **transaction, Space **transaction_space);
    bool (*transaction_commit)(
        void *context, void *transaction);
    void (*transaction_rollback)(
        void *context, void *transaction);
    /*
     * A host whose transactions run beside other writers says here whether
     * what TRANSACTION, or for NULL the one the thread is inside of, has read
     * still stands.  When it does not, whatever the body came to counts for
     * nothing, and transaction_again puts a new transaction in the place of
     * the old one, for the body to run again.  ENDED: the body has come to
     * an end that keeps nothing, so a transaction that stands is over.  Both
     * hooks or neither.
     */
    bool (*transaction_stands)(
        void *context, void *transaction, bool ended);
    bool (*transaction_again)(
        void *context, Space *space, Arena *arena,
        void **transaction, Space **transaction_space);
    /*
     * With them: the error, in ARENA, with which TRANSACTION ends in the
     * place of what its BODY came to, where the body did something outside
     * the program before it ran again and then went another way; or NULL.
     */
    Atom *(*transaction_error)(
        void *context, void *transaction, Atom *body, Arena *arena);
    /*
     * A begun transaction's working state may hold atoms of the machine heap
     * (the registry values and state cells it works on).  A heap collection
     * copies them through its own session into staged storage, then
     * publishes the copies when the collection commits or drops them when it
     * fails, so a transaction never blocks collection.  A host without these
     * hooks leaves the heap uncollected while a transaction is open.
     */
    bool (*transaction_relocate)(
        void *context, void *transaction, AtomDeepCopySession *session,
        void **staged);
    void (*transaction_relocate_commit)(
        void *context, void *transaction, void *staged);
    void (*transaction_relocate_discard)(
        void *context, void *staged);
    bool (*mutex_acquire)(
        void *context, Arena *arena, Atom *name,
        void **mutex);
    void (*mutex_release)(
        void *context, void *mutex);
    /* Variables the caller reads from every answer, (v...): each is visible,
     * and its binding exported, whether or not the query binds it
     * lexically.  A hyperpose branch runs apart from its caller, whose
     * variables its let patterns bind. */
    Atom *export_variables;
    /* Observe a ready value's intrinsic metatype without interpreting it.
     * A true return with NULL output means no metatype; false is a service
     * fault. The output belongs to arena. Authored equations remain on the
     * ordinary relation path; NULL callback keeps generic host dispatch. */
    bool (*get_metatype)(
        void *context, Space *space, Arena *arena, Atom *value, Atom **type);
    /* Compile/instantiate declaration facts, not relational type answers.
     * Atoms and literal modes belong to arena; free the returned call array.
     * A NULL service uses the same uncached compilation. */
    bool (*type_calls)(
        void *context, Space *space, Arena *arena, Atom *head,
        CettaExprLen supplied, PettaTypeArity arity, PettaTypeCall **calls,
        uint32_t *count, bool *hold_body);
    /* Optional host-owned storage for the complete occurrence attached to a
     * return.  The host keeps this region alive for every published carrier;
     * NULL keeps the ordinary answer-arena promotion.  This chooses storage,
     * not a branch world or any additional execution authority. */
    Arena *(*return_occurrence_owner)(void *context, Arena *answer_arena,
                                      const Bindings *environment);
    /* Language-owned support hidden behind opaque values participates in
     * host calls and returned closures. Project the existing environment
     * without evaluating the value or adding execution authority. The
     * initialized output owns its bindings; its atoms belong to arena or
     * to the input's retained owners. NULL uses syntactic reachability. */
    bool (*project_environment)(void *context, Arena *arena, Atom *value,
        const Bindings *environment, Bindings *projected);
    /* An entered provider stopped with an incomplete cause. This records
     * metadata in the enclosing host episode; it never evaluates a term.
     * A physical allowance pause does not call this service. */
    void (*record_completion)(void *context, CettaEvalCompletion completion);
} PettaMachineHost;

/* Whole native collections share this admission at machine and directive
 * entry. A finite source purse or an observer of internal transitions needs
 * ordinary execution until that region supplies its source correspondence. */
bool petta_machine_host_admits_native_collection(const PettaMachineHost *host);

typedef enum {
    PETTA_MACHINE_STEP_ANSWER = 0,
    PETTA_MACHINE_STEP_EXHAUSTED,
    PETTA_MACHINE_STEP_DECLINED,
    PETTA_MACHINE_STEP_INVALIDATED,
    PETTA_MACHINE_STEP_STACK,
    PETTA_MACHINE_STEP_CAPACITY,
    PETTA_MACHINE_STEP_HOST_ERROR,
    PETTA_MACHINE_STEP_SUSPENDED,
} PettaMachineStep;

typedef struct PettaMachineImpl PettaMachineImpl;

typedef struct {
    PettaMachineImpl *impl;
} PettaMachine;
/* Resume an IO suspension without restarting the search. True identifies
 * source progress, including finite sources with no external wait. */
bool petta_machine_await_source(PettaMachine *machine);

/* Relational-control adapter for the evaluator-neutral continuation seam.
 * Capture is observational and restore is same-machine, authority-pinned, and
 * consuming.  The current physical realization is a fully owned image; that
 * contingent representation is receipted separately from multi-shot capacity.
 * Richer effects decline rather than selecting another controller. */
CettaContinuationMachine petta_machine_continuation_machine(
    PettaMachine *machine);

/* Move a captured residual into a pristine, independently initialized host.
 * Refusal leaves the image and both machines' execution states intact.
 * Success consumes IMAGE, copies its mutable state, atoms and positional
 * plans into destination ownership, and keeps physical source leases. The
 * source may then be destroyed; its program/Space lifetime is still part of
 * the explicitly admitted host contract. This is not ordinary restore. */
CettaContinuationStatus petta_machine_transfer_continuation(
    PettaMachine *destination, const PettaMachine *source,
    CettaOwnedContinuation *image);

/* Staged copy of captured images sharing one real provider term pool. Prepare
 * the group before installing the enclosing injective arena map; add its pair
 * once, then copy every carrier through that same session. The group pins the
 * source pool and owns a fresh destination pool. The caller keeps source
 * images quiescent and alive, and frees the session before freeing the group.
 * Program/Space owners remain separately retained and revision-pinned.
 *
 * RESOURCE_SCOPE is the destination's admitted resource domain. Every source
 * lease must match it. Payload admission is independent of memo hits and also
 * checks rollback/Need/state/coefficient roots. Unsupported opaque producers
 * refuse without consuming the original. Failed preparation requires disposal
 * of the unpublished session/destination graph; it never proves exhaustion.
 *
 * READY publishes a fresh owned handle with zero occurrence/store/lease fields.
 * It preserves the source endpoint/read authority and does not license a new
 * machine endpoint, source-current execution or replay. The parent separately
 * installs its checked hub/return authority. Destination scopes are restored
 * on every exit. This quiescent preparation executes no evaluator transition;
 * allocation, validation and copying are separate physical expenditure. */
typedef struct PettaContinuationCopyGroup PettaContinuationCopyGroup;
CettaContinuationStatus petta_continuation_copy_group_new(
    const CettaOwnedContinuation *source, const void *resource_scope,
    PettaContinuationCopyGroup **out);
bool petta_continuation_copy_group_arena_pair(
    const PettaContinuationCopyGroup *group, AtomDeepCopyArenaPair *out);
CettaContinuationStatus petta_continuation_copy_group_prepare(
    PettaContinuationCopyGroup *group, const CettaOwnedContinuation *source,
    AtomDeepCopySession *session, CettaOwnedContinuation *out);
void petta_continuation_copy_group_free(PettaContinuationCopyGroup *group);

/* Checked transfer using the enclosing parent's staged group and common memo.
 * It applies the ordinary transfer's host/context/source checks before and
 * after preparation, then installs through ordinary restore. Success consumes
 * IMAGE; refusal retains it and both machines' execution states. An unpublished
 * failed copy requires disposal of the enclosing graph, as above. No new
 * parent occurrence, return lease or source-replay authority is issued here. */
CettaContinuationStatus petta_machine_transfer_continuation_with_session(
    PettaMachine *destination, const PettaMachine *source,
    CettaOwnedContinuation *image, PettaContinuationCopyGroup *group,
    AtomDeepCopySession *session);


/* True exactly when the active machine is at a provider-supported owned
 * relational choice that may be split into independent continuations. */
bool petta_machine_external_branch_ready(const PettaMachine *machine);

/* Whether a let binder that only counting operations read is represented
 * by its producer's count (CETTA_PETTA_LET_COUNT_FUSION: on unless 0, false
 * or off).  Every tier that runs PeTTa equations follows the same switch. */
bool petta_machine_let_count_fusion_enabled(void);

bool petta_machine_init(
    PettaMachine *machine, Space *space, Arena *answer_arena,
    Atom *query, const Bindings *base_environment,
    const PettaMachineHost *host);

/* Its driver takes every answer of this machine before anything consumes
 * them, as a collection or a completed evaluation does. */
void petta_machine_set_answers_collected_whole(PettaMachine *machine);
/* Its observer reads at most `limit` of this machine's answers (0: all),
 * as `select` does: a query that is one call may then take them from the
 * portfolio of depth-first search and iterative deepening. */
void petta_machine_set_answer_limit(PettaMachine *machine, size_t limit);
/* Its answers are read as values alone (a query whose bindings no caller
 * keeps): its body's variables are its own, and a compound body may run on
 * the compiled open tier as a nullary equation's. A driver merging with
 * an enclosing substitution still observes consistency of the exports. */
void petta_machine_set_answers_are_values(PettaMachine *machine, bool needs_merge);
/* Change capture admission only at a suspended work boundary. Existing
 * producers still have to satisfy the provider capture contract. */
void petta_machine_set_branch_capture(
    PettaMachine *machine,
    CettaBranchAdmission (*admit)(void *context, Space *space));
bool petta_machine_init_with_plan(
    PettaMachine *machine, Space *space, Arena *answer_arena,
    Atom *query, const PettaPlanNode *plan,
    const Bindings *base_environment,
    const PettaMachineHost *host);

/* Borrow the selected continuation's current bindings while its machine is
 * paused. The view expires at the next step, restore, or destruction. */
const Bindings *petta_machine_pending_environment(const PettaMachine *machine);
/* Initialize a HE argument interpretation with its captured type contract,
 * using the same machine and source/world ownership as ordinary roots. */
bool petta_machine_init_he_interpret(
    PettaMachine *machine, Space *space, Arena *answer_arena,
    Atom *query, Atom *type, const Bindings *base_environment,
    const PettaMachineHost *host);

/* Borrow the unconsumed HE source and type request. Supply resolves that
 * exact return point in a restored owned branch; it executes no source. */
Atom *petta_machine_pending_he_source(const PettaMachine *machine, Atom **type);
bool petta_machine_supply_he_source(PettaMachine *machine,
    Atom *value, const Bindings *environment);
Atom *petta_machine_pending_owned_call(const PettaMachine *machine, Atom **type);
bool petta_machine_supply_owned_call(PettaMachine *machine,
    Atom *value, const Bindings *environment);
/* Project an occurrence's output without entering its computation, using this
 * machine's source host and authored-builtin policy. The caller supplies its
 * captured occurrence plan, whose source and owners must still be live.
 * A successful NULL result is opaque, not a failed or empty computation.
 * The independent result preserves source variable identities and gives each
 * opaque descendant its own fresh hole. No bindings or effects are published. */
bool petta_machine_project_output(
    PettaMachine *machine, Atom *source, const PettaPlanNode *plan,
    Arena *arena, Atom **pattern);

/* Deliver an entered packet to one retained caller-DAG root. The graph's
 * immutable syntax and plans stay live through the machine; its temporary
 * arrays and binding vectors may be freed after successful initialization.
 * Captures enter the authoritative branch before delayed goals can wake.
 * Root zero delivers the packet directly. Failure leaves no machine. */
bool petta_machine_init_with_caller_return(
    PettaMachine *machine, Space *space, Arena *answer_arena,
    const CettaPreparedPureCallerGraph *callers, const CettaOwnedReturn *returned,
    const PettaMachineHost *host);

PettaMachineStep petta_machine_next(
    PettaMachine *machine, Atom **answer, Bindings *environment);
/* Synchronous host reads made during active table generators join their
 * cached read certificates. Replaying a cached value reports the first
 * token of each space to its caller without executing the generator again. */
bool petta_machine_records_host_reads(void);
bool petta_machine_observe_host_read(SpaceReadToken read);

/* The first incomplete cause reported by an entered provider. COMPLETE
 * here is neutral metadata, not a certificate that the machine exhausted. */
CettaEvalCompletion petta_machine_entered_completion(const PettaMachine *machine);

/* How many steps of machines are under way on this thread, one inside another. */
uint32_t petta_machine_steps_open(void);

/* Work of a table store since a root machine leased it.  Forwarding: a
 * table whose generator ends in a call of a complete table delivers that
 * table's answers through an edge.  Membership index work of answer merges:
 * round answers examined, index probes and inserted keys.  A count of a
 * complete table in its reader's tail position is one answer weighted by the
 * table's size.  The store keeps these counters, not every machine. */
typedef struct {
    uint64_t forward_edges;
    uint64_t forward_view_reads;
    uint64_t forward_expanded_answers;
    uint64_t forward_declined_continuation;
    uint64_t forward_declined_open;
    uint64_t forward_declined_incomplete;
    uint64_t forward_declined_policy;
    uint64_t forward_declined_branching;
    uint64_t forward_declined_shared_child;
    uint64_t forward_declined_overlap;
    uint64_t merge_answers;
    uint64_t index_probes;
    uint64_t index_inserts;
    uint64_t count_folds;
    uint64_t count_fold_answers;
} PettaTableStats;

bool petta_machine_table_stats(
    const PettaMachine *machine, PettaTableStats *stats);

/* True when the last answer is an Error that was raised and not caught,
 * rather than an Error value. */
bool petta_machine_last_answer_raised(const PettaMachine *machine);
/* Read an interrupted root collector's already-established, unconditional
 * prefix and terminal diagnostic. This performs no computation or resumption;
 * pending logical conditions cannot be exported as unconditional answers. */
bool petta_machine_observe_interrupted_collection(
    PettaMachine *machine, Arena *arena, Atom *diagnostic, Atom **value);
/* A machine created to evaluate for a caller that delays goals starts from
 * a copy of them, as a child machine does. */
bool petta_machine_inherit_delayed_goals(PettaMachine *machine,
                                         const CettaDelayService *service);
/* Local obligations and goals on an answer's variables (those of the
 * answer, the values its environment gives, and the visible variables it
 * leaves unbound), as a conditional answer's payload (carried components):
 * the caller withdraws what it delays on those variables and suspends these
 * in their place.  NULL when there is none. */
bool petta_machine_answer_delayed(PettaMachine *machine, Atom *answer,
                                  const Bindings *environment, Arena *arena,
                                  Atom **payload);

void petta_machine_destroy(PettaMachine *machine);
/* The caller keeps the machine and borrowed host/source services quiescent.
 * Counts native owned storage by allocation identity without executing it.
 * Unsupported foreign/cursor owners remain explicit incomplete observations. */
void petta_machine_storage_census(
    const PettaMachine *machine, CettaStorageCensus *census);
/* The bytes the machine holds now: its heap and its tenured store. */
size_t petta_machine_retained_bytes(const PettaMachine *machine);
/* Whether CETTA_PETTA_QUERY_TRACE asks to see each query of `head`: the
 * head it names, or every head for `*`. */
bool petta_machine_query_traced(SymbolId head);

/*
 * Introspection used by complexity gates.  These counters describe semantic
 * machine work rather than wall time.
 */
typedef struct {
    uint64_t transitions;
    uint64_t solve_goal_transitions;
    uint64_t call_goal_transitions;
    uint64_t unify_goal_transitions;
    uint64_t collection_goal_transitions;
    uint64_t control_goal_transitions;
    uint64_t host_goal_transitions;
    uint64_t other_goal_transitions;
    uint64_t candidate_snapshot_calls;
    uint64_t candidate_snapshot_cache_hits;
    uint64_t candidate_snapshot_live_occurrences;
    uint64_t candidate_snapshot_records_examined;
    uint64_t candidate_snapshot_pointer_identity_hits;
    uint64_t candidate_snapshot_equality_checks;
    uint64_t candidate_snapshot_alpha_checks;
    uint64_t candidate_snapshot_candidates;
    uint64_t candidate_snapshot_candidates_copied;
    uint64_t equation_candidates;
    uint64_t equation_candidates_shape_pruned;
    uint64_t equation_guard_prune_attempts;
    uint64_t equation_guard_pruned;
    uint64_t equation_guard_retained;
    uint64_t match_decision_compilations;
    uint64_t match_decision_cache_hits;
    uint64_t match_decision_runs;
    uint64_t match_decision_equation_inputs;
    uint64_t match_decision_equation_survivors;
    uint64_t match_decision_key_index_build_probes;
    uint64_t match_decision_key_index_select_probes;
    uint64_t match_decision_generic_key_policy_scans;
    uint64_t match_decision_linear_fallbacks;
    uint64_t match_decision_unavailable_path_fallbacks;
    uint64_t match_decision_discriminator_unbound_skips;
    /* Closed calls built once as ground terms for ground-template equations. */
    uint64_t closed_ground_queries;
    uint64_t match_decision_invalidations;
    uint64_t equation_match_attempts;
    /* Candidate occurrences whose branch goals were successfully installed.
     * This is a control event, not a claim that the branch later produced an
     * answer.  On a completed run, attempts minus scheduled branches is the
     * exact number rejected before entering the branch. */
    uint64_t equation_branches_scheduled;
    uint64_t equation_match_allocated_bytes;
    uint64_t match_candidates;
    uint64_t match_prefix_cursor_reuse;
    uint64_t match_candidate_epoch_views;
    uint64_t unification_calls;
    uint64_t unification_failures;
    uint64_t unification_binding_writes;
    uint64_t unification_allocated_bytes;
    uint64_t equation_binding_merge_calls;
    uint64_t equation_binding_merge_source_items;
    uint64_t equation_binding_merge_logical_writes;
    uint64_t equation_binding_merge_failures;
    uint64_t outcome_binding_merge_calls;
    uint64_t outcome_binding_merge_source_items;
    uint64_t outcome_binding_merge_logical_writes;
    uint64_t outcome_binding_merge_failures;
    uint64_t outcome_prefix_factor_attempts;
    uint64_t outcome_prefix_factor_successes;
    uint64_t outcome_prefix_logical_items_elided;
    uint64_t outcome_prefix_residual_items;
    uint64_t binding_apply_calls;
    uint64_t binding_apply_rewrites;
    uint64_t binding_apply_allocated_bytes;
    uint64_t binding_apply_environment_entries;
    uint64_t binding_apply_epoch_calls;
    uint64_t binding_apply_frame_entries;
    uint64_t solve_expression_apply_calls;
    uint64_t solve_expression_apply_allocated_bytes;
    uint64_t solve_expression_open_template_admitted_calls;
    uint64_t solve_expression_open_template_admitted_allocated_bytes;
    uint64_t solve_expected_apply_calls;
    uint64_t solve_expected_apply_allocated_bytes;
    uint64_t solve_expected_open_template_admitted_calls;
    uint64_t solve_expected_open_template_admitted_allocated_bytes;
    uint64_t activation_materialization_calls;
    uint64_t activation_materialization_allocated_bytes;
    uint64_t activation_open_template_admitted_calls;
    uint64_t activation_open_template_admitted_allocated_bytes;
    uint64_t constructor_slot_frame_entries;
    uint64_t constructor_slot_frame_direct_unifications;
    uint64_t pure_grounded_slot_frame_entries;
    uint64_t pure_grounded_slot_frame_direct_dispatches;
    uint64_t relation_slot_frame_entries;
    uint64_t relation_slot_operands_reused;
    uint64_t activation_scalar_argument_segment_attempts;
    uint64_t activation_scalar_argument_segment_commits;
    uint64_t activation_scalar_argument_segment_declines;
    uint64_t activation_scalar_argument_segment_operations;
    uint64_t atom_copy_calls;
    uint64_t atom_copy_allocated_bytes;
    uint64_t atom_copy_query_calls;
    uint64_t atom_copy_query_allocated_bytes;
    uint64_t atom_copy_answer_calls;
    uint64_t atom_copy_answer_allocated_bytes;
    uint64_t atom_copy_visible_variable_calls;
    uint64_t atom_copy_visible_variable_allocated_bytes;
    uint64_t atom_copy_visible_value_calls;
    uint64_t atom_copy_visible_value_allocated_bytes;
    uint64_t atom_copy_error_calls;
    uint64_t atom_copy_error_allocated_bytes;
    uint64_t atom_freshen_calls;
    uint64_t atom_freshen_allocated_bytes;
    uint64_t specializer_prepare_calls;
    uint64_t specializer_prepare_filtered;
    uint64_t specializer_prepare_relation_filtered;
    uint64_t specializer_prepare_relevance_bounded;
    uint64_t specializer_prepare_rewritten;
    uint64_t specializer_prepare_unchanged;
    uint64_t specializer_prepare_capacity_declines;
    uint64_t specializer_prepare_elapsed_ns;
    uint64_t choice_resumes;
    uint64_t choice_continuation_snapshots;
    uint64_t choice_continuation_items_copied;
    uint64_t choice_continuation_items_trailed;
    uint64_t choice_continuation_trail_compactions;
    uint64_t choice_continuation_trail_discarded;
    uint64_t deterministic_equation_choices_elided;
    uint64_t singleton_outcome_choices_elided;
    uint64_t rollbacks;
    uint64_t answers;
    uint64_t deterministic_heap_collections;
    uint64_t deterministic_minor_heap_collections;
    uint64_t deterministic_major_heap_collections;
    uint64_t deterministic_heap_collection_elapsed_ns;
    uint64_t deterministic_minor_heap_collection_elapsed_ns;
    uint64_t deterministic_major_heap_collection_elapsed_ns;
    uint64_t deterministic_goal_roots_scanned;
    uint64_t deterministic_heap_bytes_promoted;
    uint64_t deterministic_minor_heap_bytes_promoted;
    uint64_t deterministic_major_heap_bytes_promoted;
    uint64_t deterministic_root_atom_bytes_promoted;
    uint64_t deterministic_query_atom_bytes_promoted;
    uint64_t deterministic_visible_atom_bytes_promoted;
    uint64_t deterministic_goal_atom_bytes_promoted;
    uint64_t deterministic_goal_context_bytes_promoted;
    uint64_t deterministic_goal_first_bytes_promoted;
    uint64_t deterministic_goal_second_bytes_promoted;
    uint64_t deterministic_goal_third_bytes_promoted;
    uint64_t deterministic_goal_fourth_bytes_promoted;
    uint64_t deterministic_binding_atom_bytes_promoted;
    uint64_t deterministic_heap_bytes_reclaimed;
    uint64_t deterministic_binding_entries_discarded;
    uint64_t choice_binding_collections;
    uint64_t choice_binding_items_discarded;
    uint64_t choice_trail_entries_discarded;
    uint64_t choice_nursery_evacuations;
    uint64_t choice_nursery_evacuation_elapsed_ns;
    uint64_t choice_nursery_goal_roots_scanned;
    uint64_t choice_nursery_bytes_evacuated;
    uint64_t choice_nursery_bytes_reclaimed;
    /* Both generations evacuated while ordered alternatives remain live. */
    uint64_t choice_major_heap_collections;
    uint64_t choice_major_elapsed_ns;
    uint64_t choice_major_goal_roots_scanned;
    uint64_t choice_major_bytes_evacuated;
    uint64_t choice_major_bytes_reclaimed;
    uint64_t choice_heap_resets;
    uint64_t choice_heap_bytes_reclaimed;
    uint64_t owned_continuation_capture_attempts;
    uint64_t owned_continuation_captures;
    uint64_t owned_continuation_capture_deferred;
    uint64_t owned_continuation_capture_unsupported;
    uint64_t owned_continuation_capture_invalidated;
    uint64_t owned_continuation_restores;
    uint64_t owned_continuation_restore_invalidated;
    uint64_t owned_continuation_atom_bytes_captured;
    uint64_t owned_continuation_vector_bytes_captured;
    uint64_t owned_continuation_expansion_attempts;
    uint64_t owned_continuation_expansions;
    uint64_t owned_continuation_expansion_successors;
    uint64_t owned_continuation_expansion_deferred;
    uint64_t owned_continuation_expansion_unsupported;
    uint64_t owned_continuation_expansion_invalidated;
    uint64_t owned_continuation_expansion_capacity;
    uint64_t table_lookups;
    uint64_t table_hits;
    uint64_t table_generator_rounds;
    uint64_t table_generator_rounds_reused;
    uint64_t table_scc_completions;
    uint64_t table_scc_merges;
    uint64_t table_answer_replays;
    uint64_t count_aggregate_answers;
    uint64_t count_aggregate_boundary_copies_avoided;
    uint64_t count_aggregate_match_folds;
    uint64_t count_aggregate_match_answers;
    uint64_t count_aggregate_match_view_folds;
    uint64_t count_aggregate_let_fusions;
    uint64_t match_existence_observer_folds;
    uint64_t child_machine_init_attempts;
    uint64_t child_machine_init_successes;
    uint64_t child_machine_projected_entries;
    uint64_t child_machine_projection_elapsed_ns;
    uint64_t child_machine_init_elapsed_ns;
    uint64_t child_machine_destroy_calls;
    uint64_t child_machine_destroy_elapsed_ns;
    uint64_t host_environment_entries_observed;
    uint64_t host_environment_entries_forwarded;
    size_t maximum_goal_depth;
    size_t maximum_choice_depth;
    size_t maximum_choice_continuation_trail;
    size_t maximum_nursery_live_bytes;
    size_t maximum_tenured_live_bytes;
    size_t maximum_heap_live_bytes;
    size_t maximum_binding_entries;
    size_t maximum_binding_apply_environment_entries;
    size_t maximum_binding_apply_frame_entries;
    size_t maximum_host_environment_entries_forwarded;
    uint64_t active_elapsed_ns;
    uint64_t time_to_first_answer_ns;
    uint64_t first_answer_transition;
    uint64_t native_pressure_censuses;
    uint64_t native_pressure_census_retries;
    uint64_t native_pressure_major_requests;
    uint64_t native_pressure_reclamations;
    uint64_t native_pressure_reclamation_deferrals;
    uint64_t native_pressure_unadapted_containers;
    size_t maximum_owned_native_image_bytes;
} PettaMachineStats;

bool petta_machine_stats(
    const PettaMachine *machine, PettaMachineStats *stats);

/* A read-only view of the State/Image accounting domain. Between full traces
 * its bytes conservatively include newly discovered storage and publication
 * work, including storage already retired by an overwrite. It excludes opaque
 * host-container edges until their owner supplies a corresponding adapter. */
typedef struct {
    bool active;
    bool reclamation_outstanding;
    /* Last full owner-domain census plus conservatively accumulated direct
     * discoveries, publication exposure and discovery metadata since then.
     * It can include storage already freed by an immediate overwrite. */
    size_t last_owned_bytes;
    /* Cumulative conservative work/storage debt since accepted COMPLETE.
     * Neither this nor last_owned_bytes is exact live RSS or a measured sum
     * of rootless native garbage awaiting physical reclamation. */
    size_t outstanding_bytes;
    size_t accepted_survivor_threshold;
    size_t next_offer_bytes;
} PettaMachineNativePressure;
bool petta_machine_native_pressure(const PettaMachine *machine,
                                    PettaMachineNativePressure *pressure);

typedef struct {
    uint64_t owner_entries;
    uint64_t node_versions;
    uint64_t state_images;
    uint64_t wrapper_images;
    uint64_t batches;
    size_t certificate_storage_bytes;
} PettaMachineNativeDiscoveryStats;
bool petta_machine_native_discovery_stats(const PettaMachine *machine,
    PettaMachineNativeDiscoveryStats *stats);

/* Imported closures that were not covered before publication leave a
 * persistent cleanup obligation even if a later publication hides them.
 * Only full tracing followed by completed, version-stable native cleanup
 * advances accepted_epoch. Retry boundaries count existing source-progress
 * collection opportunities, independently of allocations and byte charges. */
typedef struct {
    uint64_t current_epoch, accepted_epoch, offered_epoch;
    uint32_t retry_boundaries, retry_window;
} PettaMachineNativeObligation;
bool petta_machine_native_obligation(const PettaMachine *machine,
    PettaMachineNativeObligation *obligation);

/* After an unsupported choice-heap collection, retry only after another
 * amortization window of nursery growth.  Saturation means no finite retry
 * remains representable; it never wraps into an immediate retry loop. */
size_t petta_machine_choice_collection_retry_threshold(
    size_t nursery_live, size_t retry_window);

#endif /* CETTA_PETTA_SEARCH_MACHINE_H */
