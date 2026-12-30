#ifndef CETTA_EVAL_H
#define CETTA_EVAL_H

#include "answer_bank.h"
#include "atom.h"
#include "eval_completion.h"
#include "space.h"
#include "term_canon.h"
#include "variant_instance.h"
typedef struct CettaLibraryContext CettaLibraryContext;
/* Cooperatively poll the active execution's interruption at a blocking
 * native boundary. A true result must release owned host work and unwind. */
bool eval_native_interrupted(void);
/* No part of the value is a call where it is asked: evaluating it in `space`,
 * or any part of it, runs nothing. Variables are not looked into. */
bool eval_value_is_inert(Space *space, const Atom *value);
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
    CettaOutcomeKind kind;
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
void outcome_set_add_move(OutcomeSet *os, Atom *atom, Bindings *env);
void outcome_set_free(OutcomeSet *os);
/* Stage an independent outcome vector through one graph relocation session.
 * The caller owns both vectors until it commits or abandons the staged copy. */
bool outcome_set_relocate_clone(OutcomeSet *dst, const OutcomeSet *src,
                               Arena *owner, AtomDeepCopySession *session);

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
    /* PeTTa: whether the evaluator knows which of the directive's Error
       answers were raised and not caught, and whether any was. */
    bool petta_raise_known;
    bool petta_raised_error;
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

void eval_outcome_init(EvalOutcome *outcome);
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
/* Re-entrant callback for both PeTTa predicate providers. An incomplete
 * callback exports no partial atoms. */
bool eval_petta_from_lib_prolog(Arena *a, Atom *expr, ResultSet *results,
                              CettaEvalCompletion *completion);
/* Reclaim completed top-level temporaries. During a callback into an active
 * evaluator this defers cleanup to that caller's completion boundary. */
void eval_release_temporary_spaces(void);
void eval_reset_form_gc_survivor(void);
void eval_set_default_fuel(int fuel);
int eval_get_default_fuel(void);
int eval_current_effective_fuel_limit(void);
bool eval_current_prefer_rationals(void);
bool eval_current_profile_enables_cetta_extensions(void) __attribute__((weak));

bool eval_current_uses_rust_he_compat_semantics(void);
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
bool eval_current_pattern_module_enabled(void) __attribute__((weak));
uint32_t eval_current_pattern_control_arity(SymbolId head) __attribute__((weak));
uint32_t eval_current_pattern_operation_arity(SymbolId head) __attribute__((weak));
uint64_t eval_current_native_observer_mask(void) __attribute__((weak));
SymbolId eval_current_pattern_head(SymbolId head) __attribute__((weak));
Space *eval_resolve_space_read(Space *space) __attribute__((weak));
bool eval_current_profile_enables_dependent_telescope(void) __attribute__((weak));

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
/* Scoped host entry preserves the engine's own options. The returned
 * context is reinstalled by the caller at the end of this execution. */
CettaLibraryContext *eval_exchange_library_context(CettaLibraryContext *ctx);
CettaLibraryContext *eval_current_library_context(void);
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
bool eval_payload_note_space_redirect(Space *orig, Space *redirect);
bool eval_payload_note_state_redirect(StateCell *orig, StateCell *redirect);
bool eval_payload_track_scratch_space(Space *space);
bool eval_payload_track_scratch_state(StateCell *cell);
/* Track a `new-space`-created space (persistent-arena struct) so its heap
 * internals are released at session teardown; eval_cleanup_owned_new_spaces
 * frees the ones not bound in the registry (registry-bound ones are freed by
 * the registry teardown pass). */
void eval_track_new_space(Space *space);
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
