#ifndef CETTA_PETTA_PROGRAM_H
#define CETTA_PETTA_PROGRAM_H

#include "atom.h"
#include "gslt_ground_dense_term_v1.h"
#include "match.h"
#include "space.h"
#include "petta_type_policy.h"
#include "petta_semantics.h"
#include "term_universe.h"

/*
 * PeTTa compiles each source expression immediately before that expression
 * is installed or executed.  A plan records whether each source occurrence
 * was compiled as a value, inert data, a statically known call, or a dynamic
 * head dispatch.  Plans are private evaluator metadata: they never enter
 * Atom equality, ordering, printing, matching, or the user-visible Space.
 */
typedef enum {
    PETTA_PLAN_VALUE = 0,
    PETTA_PLAN_DATA,
    PETTA_PLAN_STATIC_CALL,
    PETTA_PLAN_DYNAMIC_CALL,
} PettaPlanRole;

typedef enum {
    PETTA_PLAN_EXEC_GENERIC = 0,
    PETTA_PLAN_EXEC_CONSTRUCTOR_SLOTS,
    PETTA_PLAN_EXEC_PURE_GROUNDED_SLOTS,
    PETTA_PLAN_EXEC_RELATION_SLOTS,
} PettaPlanExecution;

/* Source-derived continuation boundaries.  These tags refine the existing
 * plan tree across parent/child edges; they do not reclassify either child.
 * The anonymous-hole form records that an open producer must retain every
 * occurrence, while its always-successful anonymous match may be omitted
 * before resuming the authored body. */
typedef enum {
    PETTA_PLAN_CONTINUATION_GENERIC = 0,
    PETTA_PLAN_CONTINUATION_AFTER_ANONYMOUS_HOLE,
} PettaPlanContinuation;

/* Abstract output shape for a source occurrence. Opaque results are connected
 * by runtime goals; constructors and transparent children can constrain an
 * enclosing equation before effects run. */
typedef enum {
    PETTA_PLAN_OUTPUT_OPAQUE = 0,
    PETTA_PLAN_OUTPUT_VALUE,
    PETTA_PLAN_OUTPUT_CONSTRUCTOR,
    PETTA_PLAN_OUTPUT_CHILD,
    PETTA_PLAN_OUTPUT_QUOTED_CHILD,
    PETTA_PLAN_OUTPUT_TRUE,
} PettaPlanOutput;

_Static_assert(PETTA_PLAN_DYNAMIC_CALL <= UINT8_MAX &&
               PETTA_PLAN_EXEC_RELATION_SLOTS <= UINT8_MAX &&
               PETTA_PLAN_CONTINUATION_AFTER_ANONYMOUS_HOLE <= UINT8_MAX &&
               PETTA_PLAN_OUTPUT_TRUE <= UINT8_MAX,
               "plan classification tags must fit their compact fields");

typedef struct PettaPlanNode PettaPlanNode;

/* One qualified physical realization of a deterministic RegionPlan.  It is
 * not a language limit and not the eventual equation-plan ABI.  The compiler
 * emits this compact program only for a validated, call-free scalar region;
 * every open call and unsupported observer remains in the generic machine.
 *
 * Shape nodes pair runtime source occurrences with the already compiled
 * syntax plan.  A TermUniverse-stable authored occurrence may additionally
 * retain its exact source pointer; alpha-equivalent or transient occurrences
 * still use validated runtime shape pairing. */
typedef enum {
    PETTA_REGION_SCALAR_LOAD = 0,
    PETTA_REGION_SCALAR_APPLY,
} PettaRegionScalarInstructionKind;

typedef struct {
    const PettaPlanNode *source_plan;
    Atom *stable_source;
    size_t first_child;
    size_t child_count;
} PettaRegionScalarShapeNode;

typedef struct {
    PettaRegionScalarInstructionKind kind;
    size_t source_node;
    uint8_t argument_count;
} PettaRegionScalarInstruction;

typedef struct PettaDeterministicRegionProgram {
    const PettaPlanNode *root_plan;
    size_t source_node_count;
    size_t instruction_count;
    uint32_t operation_count;
    size_t maximum_stack;
    const PettaRegionScalarShapeNode *source_nodes;
    const PettaRegionScalarInstruction *instructions;
} PettaDeterministicRegionProgram;

/* Source-derived physical realizations of alternating Region/Hole paths.
 * Every card is tied to one exact authored occurrence and immutable plan.
 * A runtime occurrence which does not carry that identity must validate the
 * complete source shape or decline to the canonical machine.
 *
 * Boolean branching contributes one deterministic entry Region followed by
 * one selected Hole.  A binding sequence alternates producer Holes with
 * deterministic pattern-binding Regions before its final body Region.  These
 * are realizations of the common Region/Hole normal form, not new control
 * semantics or a closed inventory of possible realizations. */
typedef enum {
    PETTA_REGION_HOLE_BOOLEAN_BRANCH = 0,
    PETTA_REGION_HOLE_BINDING_SEQUENCE,
} PettaRegionHoleProgramKind;

typedef struct {
    CettaExprIndex source_child;
    const PettaPlanNode *plan;
} PettaRegionHoleBranch;

typedef struct {
    CettaExprIndex binding_index;
    CettaExprIndex pattern_child;
    CettaExprIndex producer_child;
    const PettaPlanNode *binding_plan;
    const PettaPlanNode *pattern_plan;
    const PettaPlanNode *producer_plan;
} PettaRegionHoleBinding;

/* Operands of a structural equality can be observed through their
 * activation. No winning branch or activation identity is cached. */
typedef enum {
    PETTA_BRANCH_UNSUPPORTED,
    PETTA_BRANCH_VALUE,
    PETTA_BRANCH_METATYPE,
    PETTA_BRANCH_SIZE,
} PettaBranchRead;

typedef struct {
    const PettaDeterministicRegionProgram *entry_region;
    CettaExprIndex entry_source_child;
    size_t branch_count;
    const PettaRegionHoleBranch *branches;
} PettaRegionHoleBooleanProgram;

typedef struct {
    CettaExprIndex bindings_source_child;
    CettaExprIndex body_source_child;
    const PettaPlanNode *bindings_plan;
    const PettaPlanNode *body_plan;
    size_t binding_count;
    const PettaRegionHoleBinding *bindings;
} PettaRegionHoleBindingSequenceProgram;

typedef struct PettaRegionHoleProgram {
    const PettaPlanNode *root_plan;
    Atom *stable_source;
    PettaRegionHoleProgramKind kind;
    union {
        PettaRegionHoleBooleanProgram boolean_branch;
        PettaRegionHoleBindingSequenceProgram binding_sequence;
    } as;
} PettaRegionHoleProgram;

/* The names that head the expressions of ground data, each once, in the
 * order of their ids. */
typedef struct {
    uint64_t hash;
    uint32_t count;
    SymbolId items[];
} PettaDataNames;
static inline bool petta_data_names_have(const PettaDataNames *names,
                                         SymbolId name) {
    uint32_t low = 0u, high = names->count;
    while (low < high) {
        uint32_t middle = low + (high - low) / 2u;
        if (names->items[middle] < name)
            low = middle + 1u;
        else
            high = middle;
    }
    return low < names->count && names->items[low] == name;
}

/* Runtime translations share plans by content (petta_plan_node_key in
 * petta_program.c), so every field other than `children` is part of that
 * key. */
struct PettaPlanNode {
    uint8_t role;
    uint8_t execution;
    CettaComputationPlan computation;
    /* Authored (Empty body), distinct from a variable pattern bound to Empty.
     * The arm occurrence keeps this fact through translation and substitution. */
    bool literal_case_default;
    uint8_t continuation;
    uint8_t output;
    /* Source positions are assigned before normalization. A zero position
     * is an unannotated adapter; its legacy canonical visit costs one. */
    uint32_t source_position;
    uint32_t source_debit;
    /* How often the variable that this `let`, or this binding of a `let*`,
     * binds occurs in the whole equation or directive, its binding place
     * included.  A form that finds that many occurrences among its own parts
     * knows that nothing else reads the variable, no goal that waits for the
     * let either.  Zero where it is not known: a translated fragment may
     * share its variables with what surrounds it. */
    uint8_t binder_occurrences;
    /* In a `(let $v (collapse X) B)` one more than the number of X's own
     * variables, those occurring nowhere else (or in B too, when B spreads
     * the list by X's template itself), when each other variable of X is a
     * parameter of the equation, which occurs in X and the left side alone;
     * zero otherwise.  An instance of X holding more variables than its own
     * took one from a call's argument. */
    uint8_t value_variables;
    /* A unary structural producer whose input is a value. Its destination
     * and the current operation still have to be admitted at entry. */
    bool structural_binding;
    CettaExprIndex output_child;
    bool contains_cardinality_call;
    bool contains_call;
    /* A cut that commits the body this occurrence stands in may run in it.
     * What an own body cuts stays there. */
    bool may_cut;
    /* This subtree contains an operator which transports authored child
     * occurrences across an evaluation stage.  Its positional plan must
     * therefore remain available until those deferred occurrences run. */
    bool contains_deferred_occurrence_transport;
    /* Source-plan evidence that this complete subtree consists of
     * plain scalar leaves and admitted scalar operators.  The operation
     * count is exact whenever the evidence is present; runtime leaf values
     * and dialect authority remain independently checked before execution. */
    bool plain_scalar_tree;
    /* The occurrence is evaluated as a body of its own
     * (petta_semantics_own_body). */
    bool own_body;
    uint32_t plain_scalar_tree_operations;
    /* Positive program-snapshot evidence that this occurrence's symbol head
     * names a Space relation.  Intrinsics and engine-known names remain
     * callable without acquiring this execution license. */
    bool relation_head_admitted;
    /* Whether the session offered this occurrence's symbol head as an engine
     * name when the plan was built.  A module imported later can offer a
     * clean extension that was an unknown name before, so a plan that read
     * this is read again when the session's modules change. */
    bool extension_offered;
    /* Every node of an admitted equation RHS inherits this mark.  Open
     * admission permits a finite LHS/RHS variable inventory and excludes
     * cons constraints; C0 compilation remains independently restricted to
     * RHS variables supplied by the LHS and ground-query execution. */
    bool open_template_admitted;
    /* The occurrence is dispatched at run time: a call whose head is a
     * variable or a computation, or the application `reduce` dispatches; a
     * callable that the text itself has as the head is called directly.
     * PeTTa runs a dispatched body under an implicit handler, under which an
     * error the body raises fails that path alone (DispatchErrorScope).  It
     * is derived from the syntax, so every translation of the occurrence
     * carries the handler, a specialized one included.  Whoever runs the
     * occurrence drops it where the head is an application of a name that
     * waits for more inputs (petta_plan_call_is_known / petta_written_head). */
    bool dispatch_handler;
    /* Of a `(function BODY)`: every way through BODY that has an answer ends
     * at a `return`, so BODY's answers are the function's.  Of such a
     * `(return X)`: its answer is X as it stands.  In any other body a
     * `(return X)` at which a way ends is a held value, and the function
     * tells it from an answer that is not returned.  Everywhere else `return`
     * heads data. */
    bool returns;
    /* An admitted equation occurrence may refer directly to its finite
     * activation-frame slot.  This is derived program data: source variables
     * and the exact matcher remain semantic authority. */
    bool has_equation_variable_slot;
    /* Paired reads for == in either result or control position. */
    uint8_t comparison[2];
    uint32_t equation_variable_slot;
    /* Of ground data that is planned as this one node, without children: the
     * names that head its expressions.  None of them called anything when
     * the plan was made; once one does, the data is read again as it is
     * written.  NULL for every other node. */
    const PettaDataNames *data_names;
    /* Separate immutable residual program compiled from this exact source
     * structure.  NULL means that this backend realization declined. */
    const PettaDeterministicRegionProgram *deterministic_region;
    /* A normalized deterministic-region/observable-hole path compiled from
     * this exact source occurrence.  NULL preserves ordinary evaluation. */
    const PettaRegionHoleProgram *region_hole_program;
    CettaExprLen child_count;
    const PettaPlanNode *children;
};

/* Retain the authored roles and control boundaries in an owned arena. The
 * optional source-pointer-specific compiled realizations are not copied. */
const PettaPlanNode *petta_plan_copy_semantics(Arena *owner, const PettaPlanNode *source);
typedef struct {
    uint64_t hash;
    const PettaPlanNode *plan;
} PettaPlanSnapshotEntry;

/* Copy a descriptor-free plan into `owner`, sharing identical copies by
 * content in the caller's bounded cache. No source pointer survives. NULL
 * declines (descriptor, node/cache capacity or allocation failure); callers
 * must retain the original owner instead. Entries live until owner resets. */
const PettaPlanNode *petta_plan_plain_snapshot(
    Arena *owner, const PettaPlanNode *source,
    PettaPlanSnapshotEntry *cache, size_t *cache_len, size_t cache_capacity,
    size_t node_limit);

/* Source roles establish interpretation authority. The computation plan
 * states what executes with that authority; it does not grant callee or
 * lifetime admission. Unelaborated adapter nodes keep their existing role. */
/* Elaboration owns the executable word. Reading it does not reinterpret
 * source roles or grant callee/lifetime admission. An absent word retains
 * the dialect adapter's existing fresh-elaboration path. */
static inline CettaComputationPlan petta_plan_computation(
        const PettaPlanNode *plan) {
    return plan ? plan->computation : (CettaComputationPlan){0};
}

typedef struct PettaEquationTemplateC0 PettaEquationTemplateC0;
typedef struct PettaEquationTemplate PettaEquationTemplate;

typedef struct {
    Atom *lhs;
    Atom *rhs;
    CettaRuleBindingPolicy binding;
    uint32_t static_variable_count;
    /* An invalid derived fact is unknown and requires exact recomputation. */
    bool lhs_contains_cons_constraint_valid;
    bool lhs_contains_cons_constraint;
} PettaEquationActivationLayout;

typedef struct {
    Atom *equation;
    uint64_t source_root;
    const PettaPlanNode *rhs_plan;
    /* Program-owned, proof-erased derived code for the conservative C0
     * fragment.  The source equation remains semantic authority. */
    const PettaEquationTemplateC0 *equation_template_c0;
    /* Finite variable inventory shared by the LHS matcher and every RHS
     * source view.  This is the per-equation leaf of the revision-pinned
     * Space/query executable, not a semantic replacement for the equation. */
    const PettaEquationTemplate *equation_template;
    /* Revision-pinned source layout used to activate a relational equation
     * without rediscovering its sides or copying its complete syntax. */
    PettaEquationActivationLayout activation_layout;
    /* The right side has a variable the left side lacks: the body binds
     * variables of its own. */
    bool rhs_binds_variables;
    /* `equation` is the occurrence's translator-rule expansion
     * (petta_program_set_translator_host), not the row as written: the
     * occurrence identity below names the row. */
    bool expanded_execution;
    /* Stable only within the captured Space revision.  The executor treats
     * this as evidence provenance, never as a replacement for the equation
     * or its authoritative matcher. */
    SpaceEquationOccurrenceId occurrence;
} PettaEquationCandidate;

typedef enum {
    PETTA_EQUATION_TEMPLATE_C0_NOT_APPLICABLE = 0,
    PETTA_EQUATION_TEMPLATE_C0_MISMATCH,
    PETTA_EQUATION_TEMPLATE_C0_MATCH,
    PETTA_EQUATION_TEMPLATE_C0_CAPACITY,
} PettaEquationTemplateC0Status;

/* Borrow the template's sorted source-variable inventory.  All returned
 * pointers remain owned by the PettaProgram and are valid for the same
 * lifetime as the candidate carrying the template. */
bool petta_equation_template_variable_inventory(
    const PettaEquationTemplate *template,
    const VarId **source_ids_out,
    Atom *const **source_variables_out,
    uint32_t *variable_count_out);

/* Borrow the immutable schema; a binding activation retains its own reference. */
BindingsFrameSchema *petta_equation_template_frame_schema(
    const PettaEquationTemplate *template);

/* Program-owned execution syntax uses dense frame-local variable slots.
 * The candidate's equation separately retains authored occurrence identity. */
Atom *petta_equation_template_syntax(const PettaEquationTemplate *template);

/* Borrow the exact finite LHS occurrence plan compiled with this equation.
 * NULL means the source lay outside the admitted acyclic first-order tree
 * fragment; ordinary matching remains authoritative. */
const CettaOpenPatternPlan *petta_equation_template_lhs_match_plan(
    const PettaEquationTemplate *template);

/* Apply only the conservative C0 equation template: match the LHS and
 * instantiate the RHS. Selection, revisions, occurrence identity,
 * choicepoints, and rollback remain machine-owned. */
PettaEquationTemplateC0Status petta_equation_template_c0_apply(
    const PettaEquationTemplateC0 *template,
    CettaGsltGroundDenseWorkspaceV1 *workspace,
    Atom *closed_query, Arena *arena, Atom **result_out);

/* A retained declaration-ordered candidate generation. Catalog mutation may
 * retire its cache entry but cannot change or release the retained records.
 * Plans and source terms retain their existing program/Space-owner lifetime:
 * those owners must outlive execution and any captured continuation.
 * Host-produced leases may instead own an independent array, or borrow an
 * array until pin() establishes ownership. Release exactly once per lease. */
typedef struct PettaCandidateSnapshotStorage PettaCandidateSnapshotStorage;
typedef struct {
    const PettaEquationCandidate *items;
    size_t len;
    PettaEquationCandidate *owned_items;
    PettaCandidateSnapshotStorage *storage;
    /* Allocation capacity of owned_items; zero for a borrowed or pinned view. */
    size_t owned_capacity;
} PettaCandidateSnapshotLease;

/* Index selections may complete a plan locally without altering the catalog. */
typedef struct {
    uint32_t index;
    const PettaPlanNode *rhs_plan;
} PettaEquationSelectionEntry;
typedef struct PettaEquationProjection PettaEquationProjection;

/* Transfer a pinned lease and optional index vector into an immutable selected
 * observation. NULL entries denote the contiguous range [first, first+len).
 * On catalog retirement, sparse observations promote only their live records
 * when that retains less storage than sharing the retired generation. */
PettaEquationProjection *petta_program_equation_projection_take(
    PettaCandidateSnapshotLease *catalog, PettaEquationSelectionEntry *entries,
    size_t entries_capacity, size_t first, size_t len);
bool petta_program_equation_projection_retain(PettaEquationProjection *projection);
void petta_program_equation_projection_release(PettaEquationProjection *projection);
PettaEquationCandidate petta_program_equation_projection_get(
    const PettaEquationProjection *projection, size_t index);
size_t petta_program_equation_projection_retained_bytes(
    const PettaEquationProjection *projection);
/* Quiescent ownership observation; borrowed source terms/plans retain their
 * declared enclosing program/Space lifetime. Linked projection back-pointers
 * do not make sibling projections owned by a catalog. */
void petta_program_equation_projection_storage_census(
    const PettaEquationProjection *projection, CettaStorageCensus *census);
void petta_program_candidate_snapshot_lease_storage_census(
    const PettaCandidateSnapshotLease *lease, CettaStorageCensus *census);

/*
 * Physical work performed while reconciling the declaration-ordered PeTTa
 * catalog with the live Space occurrence stream.  These are diagnostic
 * counters only: the live Space remains semantic authority.
 */
typedef struct {
    uint64_t snapshots;
    uint64_t cache_hits;
    uint64_t live_occurrences_scanned;
    uint64_t declaration_records_examined;
    uint64_t pointer_identity_hits;
    uint64_t structural_equality_checks;
    uint64_t alpha_equality_checks;
    uint64_t candidates_emitted;
} PettaCandidateSnapshotStats;

/* Evaluator-neutral logical-update snapshot using the same occurrence and
 * syntax owners as program-qualified candidate leases. NONE selects all
 * heads. No executable plan is borrowed in this source-only projection. */
bool petta_rule_snapshot_lease(Space *space, SymbolId head, unsigned admitted_forms,
    PettaCandidateSnapshotLease *lease);

typedef struct PettaProgram PettaProgram;
typedef struct PettaDeclarationBlock PettaDeclarationBlock;

/* A program-owned immutable plan remains at this address until program
 * retirement, so it may serve as a semantic cache identity. Caller-owned
 * and transient plans deliberately fail this test. */
bool petta_program_retains_plan(
    const PettaProgram *program, const PettaPlanNode *plan);

/* PLAN with the value of its child CHILD in that child's place, in ARENA. */
const PettaPlanNode *petta_program_plan_with_value(
    Arena *arena, const PettaPlanNode *plan, CettaExprIndex child);

/* Intern a normalized computation using already established source roles.
 * Children are plans owned by this program. This neither looks up a
 * declaration nor reclassifies Atom syntax. */
const PettaPlanNode *petta_program_project_computation(
    PettaProgram *program, const PettaPlanNode *source,
    CettaComputationPlan computation, bool dynamic, bool relation_head_admitted,
    const PettaPlanNode *const *children, CettaExprLen child_count);

/* PLAN as this program keeps it, one for each content: a goal may hold it
 * however long it waits, and a loop that asks again gets the same one.  NULL
 * without memory. */
const PettaPlanNode *petta_program_keep_plan(
    PettaProgram *program, const PettaPlanNode *plan);

typedef enum {
    PETTA_RELATION_SAFETY_UNSAFE = 0,
    PETTA_RELATION_SAFETY_STATIC,
    PETTA_RELATION_SAFETY_GUARDED_DYNAMIC,
} PettaRelationSafety;

/* A deliberately small evaluator-neutral relation fragment.  The positive
 * class contains only structural equation heads, inert data constructors,
 * recursive calls within the same revision-pinned Space, and ordinary
 * declaration-order alternatives.  Language-owned intrinsics, dynamic
 * heads, effects, quotation, and specialized list constraints remain
 * unqualified. */
typedef enum {
    CETTA_RELATIONAL_EXECUTION_UNQUALIFIED = 0,
    CETTA_RELATIONAL_EXECUTION_STRUCTURAL_EQUATIONS_V1,
} CettaRelationalExecutionClass;

typedef enum {
    PETTA_RESOLVED_CALL_UNSAFE = 0,
    PETTA_RESOLVED_CALL_MACHINE_LOCAL,
    PETTA_RESOLVED_CALL_RELATION,
} PettaResolvedCallClass;

PettaProgram *petta_program_new(void);
/* Set once at program construction for the owning dialect/profile. */
void petta_program_enable_graded_equations(PettaProgram *program);
bool petta_program_interprets_graded_equations(const PettaProgram *program);
/* A fixed language-owned host vocabulary, installed before any plans exist.
 * Such occurrences are calls, not inert data or user relation slots. */
PettaProgram *petta_program_new_with_host_intrinsics(
    bool (*is_host_intrinsic)(SymbolId head));
/* Plans of this program follow the program they run in: an equation's plan
 * is revalidated at entry once the program clock has moved since it was
 * decided.  Only before any space is synchronized. */
bool petta_program_enable_plan_revalidation(PettaProgram *program);
/* Whether an occurrence headed by HEAD is a call: a name the engine provides
 * or the session offers, or a head with equations (HAS_EQUATIONS).  A plan
 * decides each occurrence with it when it is built, and the search machine
 * decides with it again once the program changed after the plan was made. */
bool petta_program_head_calls(SymbolId head, bool has_equations);
/* The same decision with whether the session offers HEAD already read
 * (petta_program_head_applies_at_any_arity), as a plan records it. */
bool petta_program_head_calls_offered(SymbolId head, bool has_equations,
                                      bool offered);
/* Whether ATOM is ground and has so many parts, each counted as often as it
 * occurs, that PeTTa's plans and compiled bodies hold it as one constant
 * where nothing in it calls.  A value shares its parts, and part by part it
 * can be exponentially larger. */
bool petta_program_constant_is_whole(const PettaProgram *program,
                                     const Atom *atom);
/* Whether ATOM is such a constant and nothing in it calls in the program as
 * it is now. */
bool petta_program_constant_is_data(PettaProgram *program, const Atom *atom);
/* Declaration admission is fixed for this owned program and retained by its
 * revision views. The ordinary constructor admits only base equations. */
PettaProgram *petta_program_new_with_rules(unsigned admitted_forms);
/* Each call enumerates matching equations in this order. The order of
 * facts read by a pattern and explicit alternatives stays independent. */
typedef enum {
    CETTA_EQUATIONS_OLDEST_FIRST,
    CETTA_EQUATIONS_NEWEST_FIRST,
} CettaEquationOrder;
PettaProgram *petta_program_new_with_rules_and_host_intrinsics(unsigned admitted_forms,
    CettaEquationOrder order,
    bool (*is_host_intrinsic)(SymbolId head));
/* The program's language scopes a let: the names it binds are variables of
 * their own, seen only in its body. Chosen before any equation is recorded. */
void petta_program_scope_lets(PettaProgram *program);
bool petta_program_admits_equation(const PettaProgram *program, Atom *atom);
/* Published resource cleanup can outlive the execution context. These
 * references keep only the program identity alive after free closes its
 * metadata. They do not authorize execution after closure. */
bool petta_program_lifetime_retain(PettaProgram *program);
void petta_program_lifetime_release(PettaProgram *program);
void petta_program_free(PettaProgram *program);
/* The complete source/Atom backing region is independently held and the
 * program is quiescent. This counts owned allocations, not borrowed worlds. */
void petta_program_storage_census(const PettaProgram *program, CettaStorageCensus *census);
/* Signature facts are owned by the existing program and keyed by the live
 * SpaceTheoryToken. Data-only changes preserve them; equation, declaration,
 * overlay and lifetime changes invalidate them. This caches declarations,
 * never answers to a type query. The returned array is caller-owned; its
 * fresh signatures and literal modes belong to arena. Full source predicate
 * calls select exact-arity arrows; underapplications retain compatible longer
 * arrows. NULL program performs the same compilation without retaining facts. */
bool petta_program_type_calls(PettaProgram *program, Space *space, Atom *head,
                              CettaExprLen supplied, Arena *arena,
                              PettaTypeCall **calls, uint32_t *count,
                              bool *hold_body);
/* An evaluator can already know whether the application is complete,
 * including for functions whose arities belong to a foreign provider.
 * Select from the same cached family without recording a provider decision
 * as a fact about the program. */
typedef enum {
    PETTA_TYPE_ARITY_PROGRAM,
    PETTA_TYPE_ARITY_PREFIX,
    PETTA_TYPE_ARITY_EXACT,
} PettaTypeArity;
bool petta_program_type_calls_at(PettaProgram *program, Space *space, Atom *head,
                                 CettaExprLen supplied, PettaTypeArity arity,
                                 Arena *arena, PettaTypeCall **calls,
                                 uint32_t *count, bool *hold_body);
/* Whether the declarations petta_program_type_calls selects for this call
 * leave it as an undeclared call: none, or, for a full call, each translates
 * every argument unchecked and neither checks nor holds the result (every
 * domain and the range %Undefined%).  The typed protocol then applies HEAD
 * to its arguments' values once.  Read from the same declaration facts. */
bool petta_program_call_types_unconstrained(PettaProgram *program, Space *space,
                                            Atom *head, CettaExprLen supplied);
bool petta_program_is_equation(Atom *atom);
/* True exactly when adding atom can change the program-owned equation or
 * declaration catalog.  Ordinary data remains solely a Space occurrence. */
bool petta_program_atom_affects_metadata(Atom *atom);
/* Whether the stored form `id` may affect the program's metadata: a
 * three-part expression headed by a rule form or a type declaration's colon.
 * It reads the id's record without decoding the form, so a loader can store
 * a fact without building it; petta_program_atom_affects_metadata decides
 * the rest. */
bool petta_program_form_id_may_affect_metadata(const TermUniverse *universe,
                                               AtomId id);
/* Observe one already-admitted Space addition.  Data outside the program
 * projection is accepted without copying; equations and declarations are
 * retained in the program-owned catalog. STORAGE is NULL when the loader
 * already pinned the source. ROOT receives the new equation's identity,
 * or zero for data and type declarations. */
bool petta_program_observe_addition(
    PettaProgram *program, Space *space, Arena *storage,
    Atom *atom, AtomId code, const PettaPlanNode *plan, uint64_t *root);

/* Build a revision-pinned occurrence catalog directly from the live Space.
 * This is the common ingress for evaluators whose document reader does not
 * already maintain PettaProgram incrementally.  A concurrent mutation makes
 * the operation decline and leaves no catalog for that Space. */
bool petta_program_synchronize_space(
    PettaProgram *program, Space *space);

/* Synchronize SPACE and plan every equation of its catalog that still waits
 * for its first entry, so that the catalog is complete: a comparison of two
 * catalogs reads every plan. */
bool petta_program_prepare_space(PettaProgram *program, Space *space);

/* Compare complete native occurrence catalogs, synchronized and with every
 * equation planned (petta_program_prepare_space), while both
 * programs, Spaces, term universes and backing owners are held and quiescent.
 * The Atom callback supplies the completed source/image relation for every
 * ordered row. Plans retain every semantic key field and ordered child; only
 * their two source-specific compiled realization pointers are erased.
 * Refresh mode is compared too. Enabled refresh compares derived planning
 * shape and callable-name observations through scalar reads, with VALUE
 * positions opaque; those constructed roots are not authored Atom-map edges.
 *
 * This provider requires scalar, atom, service and service_release. Service
 * admission reserves temporary bytes before allocation, and release follows
 * free on every exit. Every catalog/row/plan read and stack copy is paid.
 * The provider itself checks scalar equality, so a permissive scalar visitor
 * cannot admit unequal plans. It acquires no ownership or execution authority.
 * Returns 1 for agreement, 0 for mismatch/unqualified catalog, and -1 when a
 * visitor or allocation refuses comparison; no input is modified. */
int petta_program_snapshot_semantics_compare(
    const PettaProgram *left, const Space *left_space,
    const PettaProgram *right, const Space *right_space,
    const CettaCheckpointCompare *read);

/* Classify one call only after synchronize_space has established a current
 * complete catalog.  UNQUALIFIED is conservative: canonical evaluation keeps
 * authority and no continuation controller is installed. */
CettaRelationalExecutionClass
petta_program_relational_execution_class(
        PettaProgram *program, Space *space, Atom *call);

/* Structural equation execution with eager argument/constructor returns.
 * Uses the same pinned complete catalog as the portable checker. Dynamic
 * callable heads, host intrinsics and specialized PeTTa values are excluded. */
bool petta_program_native_eager_equations(
    PettaProgram *program, Space *space, Atom *expression);

typedef struct {
    void *context;
    /* A nonzero arity identifies the enclosing answer constructor.
     * All other positions require an ordinary name at every arity. */
    bool (*ordinary)(void *context, SymbolId head, CettaExprLen answer_arity);
    /* A closed query on an installed theory cannot consult or edit a Space. */
    bool equations_only;
    /* A caller recording a completed observation can also use deterministic
     * equations. Ordinary dispatch leaves those to prepared execution. */
    bool include_deterministic;
} CettaEagerSource;

bool cetta_eager_binary_operation(SymbolId head);

/* A closed data destination may determine the complete answer to an
 * otherwise open call. This is a property of the checked clauses, not
 * of the presence or absence of variables in the surrounding query. */
typedef enum {
    CETTA_EAGER_DECLINED,
    CETTA_EAGER_ORDINARY,
    CETTA_EAGER_CLOSED_DESTINATION
} CettaEagerAdmission;

CettaEagerAdmission petta_program_eager_region(PettaProgram *program, Space *space,
                                             Atom *query, const CettaEagerSource *source);

/* True when PeTTa's relational machine, rather than an ordinary user
 * equation or inert constructor, owns the head's execution semantics. */
bool petta_program_head_is_intrinsic(SymbolId head);
/* Whether the running language has the word HEAD of PeTTa's vocabulary.
 * PeTTa has all its own words; another language has those that its own table
 * gives it, and every other name is the program's to define. */
bool petta_program_language_has_word(SymbolId head);
/* The arities that the reference's prelude registers for HEAD, whichever route
 * implements it: outside a form's own shapes an application is partial or
 * over-applied as there (RegisteredArity.classify_or).  `let` and `let*`
 * reached at run time are data (swi_differences, entry 3). */
PeTTaNamedArity petta_program_prelude_named_arity(SymbolId head,
                                                  CettaExprLen supplied);
/* A name the engine provides and this session offers is applied at any
 * arity, whether the application is written or reached at run time: a call
 * at one of its arities, otherwise a partial application or an
 * over-application, which dispatch decides (RegisteredArity.reference). */
bool petta_program_head_applies_at_any_arity(SymbolId head);
/* Whether a special form keeps its expression where a pattern is written, in
 * an equation's head and in a case arm's.  Only functions run in a pattern,
 * and most special forms have no function of their name: `(if $a $b)` there
 * is an expression like any other, whose parts are patterns in turn, until
 * the program defines `if`. */
bool petta_program_pattern_keeps_form(SymbolId head);

/*
 * PeTTa parses a document before executing its directives.  Registering the
 * heads of its top-level equation forms here makes those names callable from
 * earlier imports without installing any equation before source order reaches
 * it.  Equations constructed later by effects are deliberately absent.
 */
bool petta_program_predeclare_equation(
    PettaProgram *program, Space *space, Atom *atom);
/* A file keeps the identities that it actually announced, even when its
 * statements later acquire tokens or move to another term store. On
 * failure withdraw just those announcements. On either exit release the
 * record. A document with no rollback can pass NULL. */
typedef struct PettaSourceAnnouncements PettaSourceAnnouncements;
bool petta_program_announce_equation(PettaProgram *program, Space *space,
                                     Atom *atom, PettaSourceAnnouncements **file);
void petta_program_join_announcements(PettaProgram *program, PettaSourceAnnouncements **outer,
                                      PettaSourceAnnouncements **inner, bool catalog_moved);
void petta_program_finish_announcements(PettaProgram *program, Space *space,
                                        PettaSourceAnnouncements *file, bool keeps);
/* Original membership for rows in the predicate store, and the effective
 * document widths for dispatch in the presence of live replacements. */
bool petta_program_source_arity(PettaProgram *, Space *, SymbolId, CettaExprLen);
PeTTaNamedArity petta_program_source_arities(
    PettaProgram *, Space *, SymbolId, CettaExprLen);

/*
 * SWI-PeTTa's fun/1 for `head` beyond its builtins, in `space` (the
 * program's own): an equation of the space defines the head, or the parse
 * pass of a document loaded into the space declared it and no equation with
 * that head has been added to or removed from the space since.  SWI-PeTTa
 * registers a head as it parses, and retracts the registration once a
 * removal leaves the space no clause of it.
 */
bool petta_program_function_registered(
    PettaProgram *program, Space *space, SymbolId head);
bool petta_program_visit_function_heads(
    PettaProgram *program, Space *space,
    bool (*visit)(void *context, SymbolId head), void *context);

/*
 * True when the parsed document or a live Space occurrence declares a named
 * equation head.  This is the source-order-independent name check used by
 * opt-in library controls such as memoize: the document is parsed before its
 * directives run, but no later equation is installed early merely to prove
 * that its function name exists.
 */
bool petta_program_head_declared(
    const PettaProgram *program, SymbolId head);

/*
 * Derive a source-occurrence plan from the currently live program.  Top-level
 * execution and module initialization call this only when prior source forms
 * have completed, so runtime definitions become visible in source order.
 */
const PettaPlanNode *petta_program_plan_current(
    PettaProgram *program, Atom *atom);

/* Derive semantic occurrence plans in the caller's storage. The caller keeps
 * the source syntax live through compilation; physical source-specific
 * workers are separate from these plans. No plan is retained by the program. */
const PettaPlanNode *petta_program_plan_current_in(
    PettaProgram *program, Arena *plans, Atom *atom);

/*
 * Translate a runtime term at an explicit forcing boundary (eval, a computed
 * hyperpose branch).  The plan records the term's code, a call-free subtree
 * being one VALUE place, and equal plans are one program object, so the
 * program keeps a plan per distinct code shape rather than per event.
 */
/* Exact context read by runtime translation. The source arena only licenses
 * weak pointer reuse until its next reset; it never grants ownership. */
typedef struct {
    const Arena *const *source_arenas;
    size_t source_arena_count;
    /* The body of a callable that the term opens at fresh parameters, or
     * NULL.  Every opening of it is the same code. */
    const Atom *opened;
    const void *host_identity;
    uint64_t foreign_instance;
    uint64_t foreign_revision;
    uint64_t admission_revision;
    uint64_t symbol_table_instance;
    uint64_t profile_identity;
    uint64_t features;
} PettaTranslationEnvironment;

/* SPACE, when given, is the program space the translated term runs over:
 * a term whose goals may change its program keeps its call-free subterms as
 * data occurrences, decided when they are reached. */
const PettaPlanNode *petta_program_plan_transient(
    PettaProgram *program, Space *space, Atom *atom,
    const PettaTranslationEnvironment *environment);

/*
 * A declaration block is the maximal run of non-executable top-level forms
 * between two source directives.  Its top-level equation heads are mutually
 * visible, matching PeTTa's forward-reference semantics, while definitions
 * created by a directive become visible only to the following block.
 */
PettaDeclarationBlock *petta_program_declaration_block_new(
    PettaProgram *program, const TermUniverse *universe,
    const AtomId *atoms, int atom_count);
void petta_program_declaration_block_free(
    PettaDeclarationBlock *block);
/* Definition-time programs supply an equation plan here. A live program
 * may defer the plan to the first candidate read. Pass the result, including
 * NULL, to petta_program_note_add for the corresponding source occurrence. */
const PettaPlanNode *petta_program_declaration_block_plan_at(
    const PettaDeclarationBlock *block, int index);

/*
 * An equation is compiled against the currently live program plus its own
 * head, permitting direct recursion without making later source definitions
 * visible early.  The live registry changes only when note_add succeeds.
 */
const PettaPlanNode *petta_program_plan_dynamic_add(
    PettaProgram *program, Atom *atom);
/* The plan of an equation the specializer derived, where each of `held`, a
 * value substituted for a parameter, is a value wherever it stands, as the
 * reference's specialized clause holds the selected term.  `callee`, unless
 * it is SYMBOL_ID_NONE, is the one function the equation calls, whatever
 * equations the program has for it now. */
const PettaPlanNode *petta_program_plan_derived_add(
    PettaProgram *program, Atom *atom, SymbolId callee, Atom *const *held,
    size_t held_len);

/* Prove that one successful match produces exactly one ordinary data answer
 * under PeTTa's translation-time occurrence plan.  Payload spelling is not
 * an answer-classification authority: an `Error` expression in a VALUE or
 * call-free DATA occurrence remains ordinary data. */
bool petta_plan_match_template_is_single_data_answer(
    const PettaPlanNode *template_plan);

/* A text that runs, and its plan, which says what each place of the text
 * means.  A value stands at a VALUE place: however it is spelled, it is no
 * call.  A text without a plan means what its atoms say
 * (petta_text_by_atoms). */
typedef struct PettaText {
    Atom *atom;
    const PettaPlanNode *plan;
} PettaText;

/* A text whose atoms alone say what it means: each call that is spelled in
 * it was written there, or its values have been looked at
 * (petta_text_needs_plan). */
static inline PettaText petta_text_by_atoms(Atom *atom) {
    return (PettaText){.atom = atom};
}

/* The part of TEXT, an expression, at INDEX.  The parts of a value are
 * values, and so is a part that the plan does not describe. */
PettaText petta_text_part(PettaText text, CettaExprIndex index);

/* Whether TEXT, an occurrence with PLAN whose variables have their values,
 * reads otherwise by its atoms alone: where it is evaluated, a value that
 * READS_AS_CALL would be taken for a call, and a call written in the list
 * that a let spreads for an element.  What a form takes as it stands is read
 * the same either way: a match's space and pattern, the atom an addition or a
 * removal names, a quoted term, data without calls.  Only the head of a value
 * is read, whatever the value's size.  A text without a plan stands as it is
 * written. */
bool petta_text_needs_plan(
    const Atom *text, const PettaPlanNode *plan,
    AtomTreePredicate reads_as_call, void *context);

/* PLAN's binder_occurrences and value_variables for LET, a `(let $v X B)`
 * within ROOT, an equation whose left side is LHS, or a directive (LHS
 * NULL).  When B spreads the list by X's template itself, the template's
 * variables may also occur in B. */
void petta_plan_mark_let_scope(const Atom *root, const Atom *lhs,
                               const Atom *let, PettaPlanNode *plan);
/* PLAN for ROOT when ROOT is the whole scope of its variables, as a
 * directive is whose evaluation hands no binding back: a copy in ARENA with
 * the scopes of its lets, PLAN itself when no let binds a variable. */
const PettaPlanNode *petta_plan_of_scope(
    Arena *arena, const Atom *root, const PettaPlanNode *plan);

bool petta_program_note_add(
    PettaProgram *program, Space *space, Atom *atom,
    const PettaPlanNode *plan);

/*
 * Translator rules (add-translator-rule!) run once, where an equation is
 * installed or a directive is translated, as SWI-PeTTa runs them: the code a
 * rule answers takes its call's place in the execution syntax, while the
 * Space keeps the equation as written.  A call whose expansion is not
 * decided by what is written (petta_translator_expansion.h) keeps the
 * translation at each call.  The host answers which heads are rules; a
 * program without one expands nothing.
 */
typedef struct {
    void *context;
    bool (*is_rule)(void *context, SymbolId head);
    /* Whether any rule is registered; a program with none reads nothing. */
    bool (*any_rule)(void *context);
    /* An installed equation executes other code than before, because a rule
     * that its expansion read answers something else.  Nothing written for its
     * own head changed, so what was derived from it learns of it here. */
    void (*answers_changed)(void *context);
} PettaTranslatorHost;

void petta_program_set_translator_host(PettaProgram *program,
                                       const PettaTranslatorHost *host);
bool petta_program_translator_rule(const PettaProgram *program, SymbolId head);
/* A rule was registered or removed (SYMBOL_ID_NONE: any rule): installed
 * equations that call it, or whose expansion read it, are expanded again.
 * A call already entered keeps the equation it selected. */
bool petta_program_translator_rules_changed(PettaProgram *program,
                                            SymbolId head);
/* The directive `atom`, planned as `plan`, with its rule calls expanded; NULL
 * when none expands.  *plan_out is the expansion's plan. */
Atom *petta_program_expand_translator_directive(
    PettaProgram *program, Space *space, Atom *atom,
    const PettaPlanNode *plan, const PettaPlanNode **plan_out);
/* A translator can itself change the space. Visit stable source occurrences
 * outside the catalog lock, then publish only to the same occurrence.
 * A missing name can become callable at parse time. A registered rule
 * additionally needs an installed equation at the given call width. */
typedef struct PettaPendingCall {
    SymbolId head;
    CettaExprLen width; /* zero watches the name alone */
    struct PettaPendingCall *next;
} PettaPendingCall;
typedef struct {
    uint64_t root;
    Atom *source;
    const PettaPlanNode *plan;
    Atom *executable;
    PettaPendingCall *pending;
} PettaRuleTranslation;
typedef bool (*PettaTranslateRules)(void *, PettaRuleTranslation *);
bool petta_program_translate_rules(PettaProgram *program, Space *space,
        uint64_t added, PettaTranslateRules translate, void *context);
/* A structural choice that depends on a caller's unbound value cannot
 * be made by interpreting the rule during installation either. */
bool petta_program_translation_needs_values(PettaProgram *program, Space *space,
                                             Arena *arena, Atom *call);
void petta_program_note_remove_all(
    PettaProgram *program, Space *space, Atom *atom);
void petta_program_note_remove_one(
    PettaProgram *program, Space *space, Atom *atom);

/*
 * Transaction/import workspaces preserve the compiled occurrence stream.
 * Copy and replace affect only private plans; Space remains semantic
 * authority and candidate_snapshot validates every record against it.
 */
bool petta_program_clone_space(
    PettaProgram *program, const Space *source, Space *destination);
bool petta_program_replace_space(
    PettaProgram *program, Space *destination, const Space *source);
/* The runtime has transported every source row, in order, into an unpublished
 * destination with its own syntax/resource owner. Transfer accepted source
 * occurrence roles and rebuild templates/compiled regions against that syntax;
 * source-arena pointers and current callability are not substituted for roles. */
bool petta_program_transfer_space_roles(
    PettaProgram *program, const Space *source, Space *destination);
/* DESTINATION is about to get the content that a transaction prepared in
 * WORKING.  The functions that WORKING defines are callable then, also where
 * its equations are the first ones of DESTINATION. */
void petta_program_note_transaction(
    PettaProgram *program, Space *destination, const Space *working);
void petta_program_forget_space(
    PettaProgram *program, const Space *space);

/* What the program's spaces define is kept per space, so that deciding a
 * plan takes no space and waits for no writer.  A step that changed what
 * SPACES define brings their tables up to date while it still holds them
 * (cetta_step_note_change). */
void petta_program_settle(
    PettaProgram *program, Space *const *spaces, size_t count);
/* Branches on other threads are about to share the program. */
void petta_program_begin_sharing(PettaProgram *program);

/* Capture program-projection revisions from registered, evaluator-owned
 * Spaces. Callers free the returned vector. Validating a borrowed identity
 * first checks catalog membership, without dereferencing an unregistered
 * address. These observations do not retain or authorize a Space. */
bool petta_program_capture_projections(PettaProgram *program,
    SpaceTheoryToken **reads, size_t *length);
bool petta_program_registered_space_token(PettaProgram *program,
    const Space *identity, uint64_t instance, SpaceTheoryToken *token);

/* Private evaluator images retain complete occurrence catalogs without
 * registering their working Spaces in the shared program. Immutable plans
 * remain owned by the enclosing program; catalog vectors have image lifetime.
 * A scope only selects those owned catalogs. It grants no language authority. */
typedef struct PettaTransactionCatalog PettaTransactionCatalog;
typedef struct PettaProgramPrivateScope {
    PettaProgram *program;
    void *context;
    PettaTransactionCatalog *(*catalog)(void *, const Space *);
    Space *(*map)(void *, Space *);
    Space *(*image_at)(void *, size_t);
    const struct PettaProgramPrivateScope *previous;
} PettaProgramPrivateScope;
const PettaProgramPrivateScope *petta_program_private_scope_current(void);
const PettaProgramPrivateScope *petta_program_private_scope_swap(
    const PettaProgramPrivateScope *scope);
void petta_program_private_scope_enter(PettaProgramPrivateScope *scope);
void petta_program_private_scope_leave(PettaProgramPrivateScope *scope);
bool petta_program_space_is_private(PettaProgram *program, const Space *space);
PettaTransactionCatalog *petta_program_transaction_catalog_new(
    PettaProgram *program, const Space *source, Space *image, bool borrow_source);
void petta_program_transaction_catalog_free(PettaTransactionCatalog *catalog);
void petta_program_transaction_catalog_storage(
    const PettaTransactionCatalog *catalog, CettaStorageCensus *census);
/* Reserve the maximum new public catalog slots before any semantic state is
 * published. Publication then transfers vectors without allocation. */
bool petta_program_transaction_reserve_publication(PettaProgram *program, size_t count);
void petta_program_transaction_catalog_publish(
    PettaProgram *program, Space *destination, PettaTransactionCatalog *catalog);
/* DESTINATION took the last COUNT rows that the copy IMAGE describes gained:
 * the copy holds them as HELD, the destination as TAKEN.  Their equations run
 * as they were planned where they were written; planned again here, a call the
 * program has come to define since would change its meaning. */
bool petta_program_transaction_catalog_publish_gained(PettaProgram *program,
    const PettaTransactionCatalog *image, Space *destination,
    Atom *const *held, Atom *const *taken, size_t count);

/*
 * Return a declaration-ordered snapshot for one call head.  The caller owns
 * the candidate array and frees it with free(3); plans remain program-owned.
 * Unregistered equations are retained with a NULL plan, preserving the live
 * Space as the differential oracle.
 */
bool petta_program_candidate_snapshot(
    PettaProgram *program, Space *space, SymbolId head,
    PettaEquationCandidate **candidates, size_t *candidate_count);

/* Return a candidate lease selected from the live Space. A cache generation is
 * retained when its complete read revision is current; a data-only append
 * can instead return an owned lease with refreshed occurrence provenance.
 * Ordinary callers should continue to use `petta_program_candidate_snapshot`
 * when they need an independent array.
 */
bool petta_program_candidate_snapshot_lease_profiled(
    PettaProgram *program, Space *space, SymbolId head,
    PettaCandidateSnapshotLease *lease,
    PettaCandidateSnapshotStats *stats);
/* Whether a function with many equations keeps changing between its uses,
 * so that reading it as a whole does not pay. Asking is a use. */
bool petta_program_function_changes(PettaProgram *program, Space *space,
    SymbolId head);

/* A call of such a function that is not closed reads all its equations. As
 * many of these as it has equations pay for preparing it again. */
void petta_program_count_open_call(PettaProgram *program, Space *space,
    SymbolId head);

/* Moves when a function that kept changing is worth preparing after all.
 * Whoever has left one out of its code looks again then. */
uint64_t petta_program_settled_epoch(const PettaProgram *program);

/* The equations of a large function that can fit a closed call, at most
 * CAPACITY, in the order of the program and as PeTTa reads its patterns.
 * False: more can fit, or the space's index cannot tell. */
bool petta_program_call_rules(PettaProgram *program, Space *space, Atom *call,
    CettaRuleDescriptor *rules, size_t capacity, size_t *count);

/* The same few equations as candidates of a call, for a function that keeps
 * changing. Nothing is prepared for the others. False: the call needs all
 * candidates. */
bool petta_program_call_candidate_lease(PettaProgram *program, Space *space,
    Atom *call, PettaCandidateSnapshotLease *lease);
void petta_program_candidate_snapshot_lease_release(
    PettaCandidateSnapshotLease *lease);
/* Pin a host lease before retaining it across a callback or suspension.
 * Existing retained/owned records are not copied. Borrowed host records are
 * copied once. Clone creates an independent release obligation. */
bool petta_program_candidate_snapshot_lease_pin(PettaCandidateSnapshotLease *lease);
bool petta_program_candidate_snapshot_lease_clone(
    const PettaCandidateSnapshotLease *source, PettaCandidateSnapshotLease *out);

/*
 * An immutable, revision-bound selection view of the authored equation
 * program.  Capture acquires an owned lease from the program-space authority:
 * an exact-key repeat reuses the view, while a changed revision detaches the
 * cached reference and builds a replacement.  Existing leases remain valid
 * until released with `petta_program_revision_view_free`.
 *
 * Source-owned plans and templates are explicitly erased: alpha-equivalence
 * supplies no representation map for compiled payloads.  Binding to the
 * source Space at the captured revision is the identity presentation;
 * binding to another Space checks the complete ordered equation family.
 * Both erased payloads and stale projections use the generic target-equation
 * realization; neither may refuse evaluation.
 */
typedef struct PettaProgramRevisionView PettaProgramRevisionView;

/* Count the retained view's own allocations once, including a detached
 * revision. Source syntax remains borrowed from the enclosing universe. */
void petta_program_revision_view_storage_census(
    const PettaProgramRevisionView *view, CettaStorageCensus *census);

typedef struct {
    const PettaProgramRevisionView *view;
    SpaceEquationToken target;
} PettaProgramRevisionProjection;

/* Join a private shallow image's live occurrences with its source's compiled
 * roles. No image catalog/cache is published. In concurrent scopes the source
 * roles must come from the explicitly captured immutable projection. */
bool petta_program_private_image_candidate_lease(
    PettaProgram *program, const PettaProgramRevisionProjection *projection,
    Space *source, Space *image, SymbolId head,
    PettaCandidateSnapshotLease *lease, PettaCandidateSnapshotStats *stats);

PettaProgramRevisionView *petta_program_revision_view_capture(
    PettaProgram *program, Space *source);
bool petta_program_revision_view_retain(PettaProgramRevisionView *view);
void petta_program_revision_view_free(
    PettaProgramRevisionView *view);
bool petta_program_revision_view_bind(
    const PettaProgramRevisionView *view, Space *target,
    PettaProgramRevisionProjection *projection);
bool petta_program_revision_projection_current(
    const PettaProgramRevisionProjection *projection,
    const Space *target);
/* Whether the current projection is its source's identity presentation.
 * Check eligibility separately from acquiring a lease: allocation failure
 * must not silently erase semantic roles through a fallback. */
bool petta_program_revision_projection_is_source(
    const PettaProgramRevisionProjection *projection, const Space *target);
bool petta_program_revision_projection_targets_source(
    const PettaProgramRevisionProjection *projection, const Space *target);
/* The program and source remain owned by the caller. This validates the
 * extra dependencies needed to borrow this view's compiled source plans. */
bool petta_program_revision_view_source_plans_current(
    PettaProgram *program, Space *source, const PettaProgramRevisionView *view);
bool petta_program_revision_view_equation_lease(
    const PettaProgramRevisionProjection *projection,
    Space *space, SymbolId head,
    PettaCandidateSnapshotLease *lease,
    PettaCandidateSnapshotStats *stats);

/* Borrow translation payloads only when a captured projection still names
 * the identical source Space.  An alpha-equivalent target preserves equation
 * selection but supplies no representation map for source-owned plans. */
bool petta_program_revision_view_source_candidate_lease(
    const PettaProgramRevisionProjection *projection,
    Space *space, SymbolId head,
    PettaCandidateSnapshotLease *lease,
    PettaCandidateSnapshotStats *stats);

/* Return the declaration-ordered live equation catalog for one Space.  The
 * caller owns only the pointer array; equation atoms remain Space-owned. */
bool petta_program_equation_snapshot(
    PettaProgram *program, Space *space,
    Atom ***equations, size_t *equation_count);

bool petta_program_candidate_snapshot_profiled(
    PettaProgram *program, Space *space, SymbolId head,
    PettaEquationCandidate **candidates, size_t *candidate_count,
    PettaCandidateSnapshotStats *stats);

/* Earliest program revision still known to support the declared relation.
 * TABLE_COUNT counts explicit table declarations in this program. */
uint64_t petta_program_relation_unchanged_since(
    PettaProgram *program, Space *space, SymbolId head, CettaExprLen arity,
    uint32_t table_count);

/*
 * Prove that every currently reachable equation body for a named relation is
 * free of effects and dynamically selected calls.  The proof is
 * conservative: false means "run through ordinary relational search", not
 * that the relation is invalid.  Results are cached against the exact Space
 * instance and revision, so dynamic definition changes cannot make a stale
 * admission authoritative.
 */
bool petta_program_relation_table_safe(
    PettaProgram *program, Space *space,
    SymbolId head, CettaExprLen arity);

/* A guarded relation has no statically known unsafe operation, but contains
 * at least one dynamically headed application.  Such a relation may run
 * only behind a transactional caller which checks every resolved executable
 * call before executing it and can discard the whole attempt on refusal.
 * Checking every call is intentional: specialization may turn a dynamic
 * source head into a static-looking residual call without granting it new
 * authority. */
PettaRelationSafety petta_program_relation_safety(
    PettaProgram *program, Space *space,
    SymbolId head, CettaExprLen arity);

/* Whether running SOURCE under PLAN may change the program, or, for a
 * nonzero BEFORE_CHILD, running the goals SOURCE runs before that child (a
 * binding's pattern is data, not a goal).  May change: a goal reaches an
 * effect on the program (any effect but a data atom's addition or removal),
 * a dynamically headed application, or a relation the safety proof above,
 * counting only such effects, does not show free of both, in the current
 * program.  Conservative: false is a proof that the program stays as it is.
 * A plan that decides an occurrence before it is reached (an output
 * projection) may rely on that proof for the occurrences such goals
 * precede. */
bool petta_program_occurrence_may_change_program(
    PettaProgram *program, Space *space, Atom *source,
    const PettaPlanNode *plan, CettaExprIndex before_child);

/* Whether it could be noticed that the goals SOURCE runs under PLAN are left
 * out, or meet a variable with a value that it gets after them otherwise:
 * one of them reaches an effect, an operation or a typed call that may
 * raise an error, one that sees whether a variable is bound (a comparison,
 * a choice, a collection), a dynamically headed application, or a relation
 * not shown free of these in the current program.  That a goal may not end
 * does not count.  Conservative: false is a proof. */
bool petta_program_occurrence_is_observable(
    PettaProgram *program, Space *space, Atom *source,
    const PettaPlanNode *plan);

/* The same of the bodies of named relations.  KNOWN collects the relations
 * that have been read, each once, and what was found of it; a finding that
 * it is not observable holds while the equations of the relations it
 * reaches, which are among them, stay as they are.  The caller frees
 * `items`. */
typedef struct {
    struct {
        SymbolId head;
        CettaExprLen arity;
        bool observable;
    } *items;
    size_t len, cap;
} PettaObservableRelations;
bool petta_program_relation_is_observable(
    PettaProgram *program, Space *space, SymbolId head, CettaExprLen arity,
    PettaObservableRelations *known);
PettaResolvedCallClass petta_program_classify_resolved_call(
    PettaProgram *program, Space *space, Atom *call);
/* Whether running TERM, the body of an applied lambda, can reach no effect:
 * planned against the live program, as such a body is translated when it is
 * reached, the table-safety scan
 * finds no effect in it and no application whose head is decided at run
 * time, and every relation it calls is free of effects but those of the
 * calls its heads resolve to, which a guard reads where they stand. */
bool petta_program_unplanned_term_effect_free(
    PettaProgram *program, Space *space, Atom *term);
/* Whether running TERM changes nothing, though it may read a state, where no
 * guard reads the calls its relations resolve at run time: those relations
 * change nothing whatever such a call would be. */
bool petta_program_term_changes_nothing(
    PettaProgram *program, Space *space, Atom *term);

static inline const PettaPlanNode *petta_plan_child(
    const PettaPlanNode *plan, CettaExprIndex index) {
    return plan && index < plan->child_count
        ? &plan->children[index] : NULL;
}

/* Whether FUNCTION, a name, applied to GIVEN inputs waits for more. */
typedef bool (*PettaApplicationWaits)(void *context, Atom *function,
                                      CettaExprLen given);
/* Whether the function that CALL applies is known where CALL is written: its
 * head is a lambda, an application of a name or a lambda that waits for more
 * inputs, or a form that answers one of these, or a name, by a child
 * (petta_semantics_head_result_child, quote).  Such a call is that function's
 * own.
 * What a call, a choice or a variable gives is known only when it is there.
 * PLAN is CALL's: it tells a written name from the value of a variable, and is
 * NULL for source.  Without WAITS an application of a name is not known. */
bool petta_plan_call_is_known(Atom *call, const PettaPlanNode *plan,
                              PettaApplicationWaits waits, void *context);

/* Link one projection's prepared-call meaning to its authored argument.
 * The interpreter still installs dispatch/type/effect protocols separately.
 * A VALUE occurrence can contain an unbound variable. */
typedef struct {
    CettaSequenceProjectionCall call;
    const PettaPlanNode *argument;
    bool source_arguments_are_values;
} PettaSequenceCallInterpretation;

static inline PettaSequenceCallInterpretation petta_plan_sequence_call(
    const PettaPlanNode *plan, SymbolId head, CettaExprLen nargs,
    CettaSequenceProjectionPolicy policy) {
    const PettaPlanNode *argument = nargs == 1u ? petta_plan_child(plan, 1u) : NULL;
    CettaSequenceProjectionCall call = cetta_sequence_projection_call(head, nargs, policy);
    return (PettaSequenceCallInterpretation){
        .call = call,
        .argument = argument,
        .source_arguments_are_values = call.projection != CETTA_SEQUENCE_PROJECTION_NONE &&
            plan && plan->role == PETTA_PLAN_STATIC_CALL && argument &&
            (argument->role == PETTA_PLAN_VALUE ||
             (argument->role == PETTA_PLAN_DATA && !argument->contains_call)),
    };
}

#endif /* CETTA_PETTA_PROGRAM_H */
