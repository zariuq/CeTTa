#ifndef CETTA_PREPARED_PURE_MACHINE_H
#define CETTA_PREPARED_PURE_MACHINE_H

#include "owned_execution.h"
#include "lang.h"
#include "eval.h"

#include "match_decision.h"
#include "prepared_pure_native.h"
#include "space.h"
#include "space_match_scan.h"

/*
 * Revision-pinned machine for the deterministic, effect-free equation
 * fragment used by prepared folds.  The program compiler consumes the
 * generated control/register vocabulary and the space's equation graph;
 * execution uses positional slots and an explicit heap stack.  A program
 * outside the fragment is rejected and remains on the ordinary evaluator.
 */
typedef struct CettaPreparedPureProgram CettaPreparedPureProgram;
/* The caller holds the Program, arena and source/services exclusively until
 * close. These checks reject same-scope misuse; ordinary Program APIs and
 * reclamation are not independently thread-safe. Only step/readout reject
 * competing entry atomically on an already held execution. No collection is
 * performed in this initial bounded profile. */
typedef struct CettaPreparedPureClosedExecution CettaPreparedPureClosedExecution;
typedef enum {
    CETTA_PREPARED_CLOSED_SUSPENDED = 0,
    CETTA_PREPARED_CLOSED_ANSWER,
    CETTA_PREPARED_CLOSED_EXHAUSTED,
    CETTA_PREPARED_CLOSED_DECLINED,
    CETTA_PREPARED_CLOSED_INVALIDATED,
    CETTA_PREPARED_CLOSED_REFUSED,
    CETTA_PREPARED_CLOSED_SERVICE,
} CettaPreparedClosedStep;
typedef struct CettaPreparedServiceCut CettaPreparedServiceCut;
typedef struct {
    uint64_t ordinal;
    Atom *call;
    uint64_t ready_arguments;
    uint32_t operand_count, value_base;
    size_t frame_index;
    bool source_expression;
    bool normalize_result;
    /* Runtime sources and mixed-role applications retain operand origins. */
    bool export_source;
} CettaPreparedServiceRequest;

/* These operations borrow the same held execution, arena and source owner.
 * A reply's value is already evaluated in that interpretation. Unresolved
 * operands require a separate Need transport contract at the service. */
bool cetta_prepared_pure_closed_enable_service(
    CettaPreparedPureClosedExecution *, const void *owner);
bool cetta_prepared_pure_closed_service_request(
    CettaPreparedPureClosedExecution *, const void *owner,
    CettaPreparedServiceRequest *);
CettaPreparedServiceCut *cetta_prepared_pure_closed_service_capture(
    CettaPreparedPureClosedExecution *, const void *owner, uint64_t ordinal);
bool cetta_prepared_pure_closed_service_restore(
    CettaPreparedPureClosedExecution *, const void *owner, CettaPreparedServiceCut *);
bool cetta_prepared_pure_closed_service_reply(
    CettaPreparedPureClosedExecution *, Arena *, const void *owner,
    CettaPreparedServiceCut *, uint64_t ordinal, uint64_t reply_position, Atom *);
bool cetta_prepared_pure_closed_service_complete(
    CettaPreparedPureClosedExecution *, const void *owner,
    CettaPreparedServiceCut *, uint64_t ordinal, uint64_t reply_position);

/* The callback materializes one occurrence under the caller-held owner.
 * Equal syntax is not an origin. Refusal leaves the prepared cut unchanged;
 * the callback retains any partially materialized cells for an exact retry. */
typedef Atom *(*CettaPreparedServiceExportFn)(void *context,Atom *source,
    uint64_t source_occurrence_id,uint32_t source_argument_index,
    uint64_t reply_position,Atom *value,bool ready);
bool cetta_prepared_pure_closed_service_export(
    CettaPreparedPureClosedExecution *,Arena *,const void *owner,
    CettaPreparedServiceCut *,uint64_t ordinal,
    CettaPreparedServiceExportFn,void *context,Atom **result);

typedef enum {
    CETTA_PREPARED_INSTRUCTION_OTHER = 0,
    CETTA_PREPARED_INSTRUCTION_CALL,
    CETTA_PREPARED_INSTRUCTION_TAIL_CALL,
    CETTA_PREPARED_INSTRUCTION_RETURN,
    CETTA_PREPARED_INSTRUCTION_NONE,
    CETTA_PREPARED_NODE_CALL,
    CETTA_PREPARED_NODE_CALL_RETURN,
} CettaPreparedInstruction;
typedef struct {
    uint64_t performed, terminal_dispatches;
    size_t frames, slots, memo_entries;
    uint32_t pc, base, poll_countdown;
    uint32_t frame_state, node_kind;
    size_t values, contexts;
    bool register_code, runtime_frame;
    CettaPreparedInstruction next;
    CettaPreparedClosedStep status;
    const void *frame_storage, *slot_storage;
    const char *decline;
    bool optional_result;
    Atom *pending_answer;
} CettaPreparedClosedState;
CettaPreparedPureClosedExecution *cetta_prepared_pure_closed_open(
    CettaPreparedPureProgram *program, Arena *arena, const void *owner);
/* The optional register worker retains its exact instruction prefix. A zero
 * instruction completes empty; a value stays pending until explicit owner
 * acknowledgement. Repeated observation, including zero allowance, returns
 * the same borrowed value and performs no instruction or terminal probe. */
CettaPreparedPureClosedExecution *cetta_prepared_pure_closed_open_optional(
    CettaPreparedPureProgram *program, Arena *arena, const void *owner);
bool cetta_prepared_pure_closed_accept_optional(
    CettaPreparedPureClosedExecution *execution, const void *owner, Atom *answer);
CettaPreparedClosedStep cetta_prepared_pure_closed_step(
    CettaPreparedPureClosedExecution *execution, Arena *arena, const void *owner,
    uint64_t allowance, uint64_t *spent, Atom **answer);
bool cetta_prepared_pure_closed_read(
    CettaPreparedPureClosedExecution *execution, CettaPreparedClosedState *state);
/* Read-only validation of an externally held exclusive invocation. This
 * checks the existing reservation; it neither acquires lifetime nor resumes.
 * Earned optional outcomes retain that reservation after source edits;
 * unfinished work additionally requires its current source view. */
bool cetta_prepared_pure_closed_owned_by(
    CettaPreparedPureClosedExecution *execution,
    const CettaPreparedPureProgram *program, const Arena *arena, const void *owner);
bool cetta_prepared_pure_closed_close(
    CettaPreparedPureClosedExecution *execution, const void *owner);

/* Transfer a pure scalar/optional invocation into the common return driver.
 * The receiving driver must be zero-initialized or previously cancelled.
 * Program, arena and source/services remain caller-held until cancellation;
 * the driver releases the invocation, not those enclosing owners. Each pull
 * grants at most quantum instruction/node iterations. Zero grants no work.
 * An earned value is a final borrowed return, retained across consumer refusal
 * and source edits; unfinished work still requires its captured source view.
 * A previously acknowledged answer and service-bearing programs cannot be
 * transferred. Failure preserves both invocation and receiving driver. */
bool cetta_prepared_pure_closed_own_execution(
    CettaOwnedExecution *driver, CettaPreparedPureClosedExecution *execution,
    const void *owner, uint64_t quantum);

typedef enum {
    CETTA_PREPARED_PURE_COMPILE_UNCERTIFIED,
    CETTA_PREPARED_PURE_COMPILE_READY,
    CETTA_PREPARED_PURE_COMPILE_INPUT_REFUSED,
    CETTA_PREPARED_PURE_COMPILE_RESOURCE_REFUSED,
    CETTA_PREPARED_PURE_COMPILE_INVALIDATED,
    CETTA_PREPARED_PURE_COMPILE_STABLE_REFUSED,
} CettaPreparedPureCompileStatus;

/* The demands a refusal can hold for: one answer, all answers, and at most
 * one answer. */
enum {
    CETTA_PREPARED_PURE_REFUSE_SCALAR = 1u,
    CETTA_PREPARED_PURE_REFUSE_ANSWERS = 2u,
    CETTA_PREPARED_PURE_REFUSE_OPTIONAL = 4u,
};

/* Preparation metadata, never an evaluation outcome. A failure can certify
 * the other demand without certifying its own: a prior answer gate survives
 * a later uncertified scalar failure. Unclassified failures remain retryable.
 * The source is borrowed for the duration of its owner's preparation scope. */
typedef struct {
    SpaceTheoryToken source;
    CettaPreparedPureCompileStatus status;
    uint8_t refusals;
} CettaPreparedPureCompileReport;

static inline bool cetta_prepared_pure_compile_refused(
        const CettaPreparedPureCompileReport *report, Space *space, uint8_t demand) {
    return report && (report->refusals & demand) != 0u &&
        space_theory_token_matches_live_space(report->source, space);
}
/* Whether an open caller can request a prepared entry without proving
 * operand readiness first. A typed HE-DTT head needs that evidence. The
 * dialect leaves the head untyped, or it is an HE head whose one signature
 * has that arity and value-class parameters and range (Number, String, Bool
 * or %Undefined%), which the machine checks where HE casts them. */
bool cetta_prepared_pure_call_policy_supported(
    Space *space, SymbolId head, CettaExprLen arity);
/* The running language's generated intrinsic row for `head` at `arity`:
 * its operand discipline and instruction.  Source admission, lowering and
 * execution read the same rows; a row scoped to dialects holds only in
 * them, and the generator gives no language two rows for one head and
 * arity. */
bool cetta_prepared_pure_intrinsic_row(
    SymbolId head, CettaExprLen arity,
    CettaGsltPreparedPureIntrinsicOperandDiscipline *discipline_out,
    CettaGsltPreparedPureIntrinsicInstruction *instruction_out);
/* Whether `head` has such a value-class signature at `arity`; *checks_range
 * says whether its range names a class (Number, String or Bool) a call's
 * answer must have, rather than accepting every value. */
/* Whether head/arity's one signature writes its range as the type variable
 * of one bare parameter, *parameter, that no other position names, the
 * prepared machine checking that argument's class as the answer's. */
/* Whether `head` with `arity` arguments, a head without equations, is an HE
 * constructor the machine builds with a typing check: one declared function
 * type of that arity over parameters that are no metatype. */
bool cetta_prepared_pure_he_checked_constructor(Space *space, SymbolId head,
                                                CettaExprLen arity);
/* The identity and current reset epoch of the arena holding `atom` where it
 * is the running program's arena or its collector's survivor. */
bool cetta_prepared_pure_stamp_arena_epoch(const Atom *atom, uint32_t *arena,
                                           uint64_t *epoch);
bool cetta_prepared_pure_parameter_range(Space *space, SymbolId head,
                                         CettaExprLen arity,
                                         CettaExprLen *parameter);
/* A unique closed scalar arrow returning Bool. The caller still checks
 * the actual operands and the origin of the result. */
bool cetta_prepared_pure_he_predicate(Space *space, SymbolId head, CettaExprLen arity);
/* *checks_range: a value-class range the answer is checked at;
 * *structural_range: a closed range that is no value class, which HE
 * checks where each activation returns. */
bool cetta_prepared_pure_value_signature(
    Space *space, SymbolId head, CettaExprLen arity, bool *checks_range,
    bool *structural_range);
/* Whether `head` takes every argument as a value and answers a value it is
 * given no type for, so that the machine gives it the syntax an argument of
 * range Atom answers (a callee of that syntax). */
bool cetta_prepared_pure_head_takes_values(Space *space, SymbolId head,
                                           CettaExprLen arity);
/* The functions a call of HE names in its text at parameters the callee
 * applies: functions->id[i] is the symbol written as argument i where some
 * equation of `head` applies that parameter, or passes it to one that does,
 * and an application of the symbol may be more than data.  False where there
 * is none, and in every other dialect: PeTTa decides `($f $x)` as it compiles
 * the clause, before a call supplies `$f`. */
bool cetta_prepared_pure_function_arguments(
    Space *space, SymbolId head, Atom *const *arguments, CettaExprLen arity,
    PpnSymbols *functions);
/* The right side `rhs` of an equation as HE answers a call with those
 * functions: each at every place of its parameter.  An equation the call
 * cannot match (one parameter twice, two functions) gives `rhs` itself; NULL
 * where the storage for it is refused. */
Atom *cetta_prepared_pure_equation_instance(
    Arena *arena, const Atom *lhs, Atom *rhs, const PpnSymbols *functions);
/* Whether HE's (let PATTERN PRODUCER ..) gives a variable to a function
 * written there, and the let's scope with FUNCTION in VARIABLE's place, as HE
 * goes on with it. */
bool cetta_prepared_pure_let_names_function(
    Space *space, const Atom *pattern, const Atom *producer);
Atom *cetta_prepared_pure_let_instance(
    Arena *arena, Atom *variable, Atom *function, Atom *scope);
/* Authored dialect restrictions are shared by source admission, lowering
 * and execution. Unscoped intrinsics retain their existing policy. */
bool cetta_prepared_pure_intrinsic_scope_supported(SymbolId head, CettaExprLen arity);
/* Shared interpretation of the authored strict primitive fragment. This is
 * operation metadata, not source authority or permission to speculate. */
bool cetta_prepared_pure_intrinsic_program(
    SymbolId head, CettaExprLen arity,
    CettaGsltPreparedPureIntrinsicInstruction *instruction_out);
/* A pure constructor, called during preparation as well as execution. Its
 * false/true images must be distinct and preserve canonical Boolean polarity.
 * Plain symbol/Bool images are cached by the program and decoded at Boolean
 * operation/branch boundaries. Data projections do not acquire that role. */
typedef Atom *(*CettaPreparedPureBooleanValue)(Arena *arena, bool value);
typedef Atom *(*CettaPreparedPureConstructValue)(
    Arena *arena, Atom **elements, CettaExprLen length);
/* Whether the constructor builds, for every value of `length` elements
 * headed by `head`, exactly the expression atom_expr builds.  The machine
 * then builds such a value with atom_expr itself.  NULL: no head is known
 * to, and every value goes through the constructor. */
typedef bool (*CettaPreparedPureConstructsExpression)(
    const Atom *head, CettaExprLen length);
/* The classifier of atom_expr as a constructor: every head. */
bool cetta_prepared_pure_constructs_expression_always(
    const Atom *head, CettaExprLen length);
typedef bool (*CettaPreparedPureOpaqueValue)(const Atom *value);
typedef bool (*CettaPreparedPureInterruptPollFn)(void *context);
/* Map a dialect-owned syntax head to a semantic register instruction.
 * The generated common-head table is consulted first; this hook exists for
 * spellings whose meaning differs between compositions. */
typedef bool (*CettaPreparedPureRegisterViewFn)(
    SymbolId head, CettaExprLen arity,
    CettaGsltRegisterResultKind *result_kind,
    CettaGsltRegisterInstruction *instruction);
typedef enum {
    CETTA_PREPARED_PURE_OBSERVE_IS_EXPRESSION = 0,
    CETTA_PREPARED_PURE_OBSERVE_IS_VARIABLE,
} CettaPreparedPureValueObservation;
typedef enum {
    CETTA_PREPARED_PURE_EXPRESSION_DEFAULT = 0,
    CETTA_PREPARED_PURE_EXPRESSION_PROJECT,
    CETTA_PREPARED_PURE_EXPRESSION_OBSERVE,
    CETTA_PREPARED_PURE_EXPRESSION_DECLINE,
    CETTA_PREPARED_PURE_EXPRESSION_CANONICAL_ONLY,
    CETTA_PREPARED_PURE_EXPRESSION_ZERO,
    /* Project only inside a closed single-result attempt. If evaluation
     * declines, the caller must discard the attempt and run the original
     * expression. Never valid for a producer that publishes answers. */
    CETTA_PREPARED_PURE_EXPRESSION_PROJECT_SINGLE_RESULT,
    /* A dialect-owned value. Inspection must not enter its payload. */
    CETTA_PREPARED_PURE_EXPRESSION_OPAQUE_VALUE,
    /* A committed first-match selection: operand 1's value is tested
     * against the patterns of operand 2's (pattern body) arms in order, and
     * the first that matches answers its body under the pattern's bindings.
     * No matching arm answers nothing.  Nor does a key without an answer,
     * unless an arm takes that, as the dialect has it: an arm written Empty
     * does.  A pattern any part of which computes is left to the canonical
     * evaluator. */
    CETTA_PREPARED_PURE_EXPRESSION_SELECT,
    /* The complete expression is syntax data. Substitute lexical slots and
     * build its fields without interpreting a head or demanding an operand. */
    CETTA_PREPARED_PURE_EXPRESSION_DATA,
    /* A question to a space, which is a match or an expression around one
     * that asks no more of it than CettaPreparedPureAsk says. */
    CETTA_PREPARED_PURE_EXPRESSION_ASK,
    /* A symbol that names the space the program runs in, and stands for it. */
    CETTA_PREPARED_PURE_EXPRESSION_SELF,
} CettaPreparedPureExpressionViewState;
/* What a match is asked for. */
typedef enum {
    /* The match alone: the answer for the one atom that fits.  Without one
     * there is no answer; several are the evaluator's. */
    CETTA_PREPARED_PURE_ASK_ONE = 0,
    /* The answer for the first atom that fits, as the dialect reads them. */
    CETTA_PREPARED_PURE_ASK_FIRST,
    /* A truth value: whether the match has an answer. */
    CETTA_PREPARED_PURE_ASK_ANY,
} CettaPreparedPureAsk;
typedef enum {
    CETTA_PREPARED_PURE_PROJECT_SOURCE = 0,
    /* Dispatch the outer application; retain its children's source roles. */
    CETTA_PREPARED_PURE_PROJECT_APPLICATION,
    /* Interpret the entire projected term in the current program. */
    CETTA_PREPARED_PURE_PROJECT_CODE,
    /* The same, where each variable of the term holds a value in place of
     * which the term is read: a value that is an expression would run as
     * code, so the machine declines it where it runs. */
    CETTA_PREPARED_PURE_PROJECT_CODE_OVER_VALUES,
} CettaPreparedPureProjectionMode;
typedef struct {
    Atom *projected;
    CettaPreparedPureProjectionMode projection_mode;
    CettaPreparedPureValueObservation observation;
    /* ASK: the match, and the children that lead to it from the expression;
     * ANY: the truth value of the expression where the match has an answer. */
    CettaPreparedPureAsk ask;
    Atom *match;
    CettaExprIndex match_path[2];
    uint8_t match_depth;
    bool found;
} CettaPreparedPureExpressionView;
/* Classify dialect-owned expression forms before the generic constructor
 * fallback, and the symbols a dialect reserves for its own evaluator (only
 * canonical-only and self are read for a symbol).  A projection names the source child which is the form's value;
 * an observation names a pure outer-value discriminator whose operand is
 * data rather than an evaluation position.  Decline prevents an unhandled
 * form from falling through as inert syntax after shared prepared
 * instructions have had their chance.  Canonical-only rejects the form at
 * both compilation and dynamic execution boundaries.  Zero identifies a
 * dialect-owned no-result form; it is usable only as an explicitly guarded
 * equation branch and never becomes an ordinary prepared value. The optional
 * computation is the borrowed word of this occurrence, valid for this call
 * only. NULL requests fresh syntax interpretation; a retained operation
 * governs the stage even when the operand carrier has a different head.
 * The caller supplies that word for this occurrence under the retained source
 * program version. Space remains the actual source context; prepared programs
 * validate its program token before reuse or further cursor execution. */
typedef CettaPreparedPureExpressionViewState
(*CettaPreparedPureExpressionViewFn)(
    Space *space, const Atom *expression, const CettaComputationPlan *computation,
    CettaPreparedPureExpressionView *view);

/* The words of a dialect around a match M: (ONCE M) is its first answer, and
 * (NONE (collapse M)) says whether it has none. Without a word NONE a comparison
 * of the collected answers with () says so. */
typedef struct {
    SymbolId once;
    SymbolId none[2];
} CettaPreparedPureAskWords;

/* Whether EXPRESSION is, by its shape, a question to a space: (match S P T),
 * or such a match with WORDS around it, in VIEW as an ASK.  The dialect knows
 * whether the words mean that. */
bool cetta_prepared_pure_question(const Atom *expression, CettaPreparedPureAskWords words,
                                  CettaPreparedPureExpressionView *view);

/* Whether PROGRAM asks spaces: then its answer depends on their atoms too. */
bool cetta_prepared_pure_program_asks(const CettaPreparedPureProgram *program);

/* A closed single-result program cannot represent a branch whose selected
 * arm has no answer.  Detect that direct answer-effect boundary before
 * constructing a program; false means only "not established" and never
 * licenses execution. */
bool cetta_prepared_pure_single_result_requires_answer_effect(
    Space *space, const Atom *expression,
    CettaPreparedPureExpressionViewFn expression_view);
typedef enum {
    CETTA_PREPARED_PURE_PATTERN_VIEW_NOT_APPLICABLE = 0,
    CETTA_PREPARED_PURE_PATTERN_VIEW_MISMATCH,
    CETTA_PREPARED_PURE_PATTERN_VIEW_DECOMPOSE,
    /* The form applies, but only the dialect's own matcher can decide this
     * value; prepared matching declines rather than guess. */
    CETTA_PREPARED_PURE_PATTERN_VIEW_UNDECIDED,
} CettaPreparedPurePatternViewState;
typedef struct {
    Atom *const *pattern_children;
    Atom *const *value_children;
    CettaExprLen child_count;
} CettaPreparedPurePatternView;
/* Whether a view applies is a property of the pattern: NOT_APPLICABLE for
 * one value means NOT_APPLICABLE for every value.  The prepared compiler
 * relies on this to compile the matching of patterns no view form reaches. */
typedef CettaPreparedPurePatternViewState
(*CettaPreparedPurePatternViewFn)(
    const Atom *pattern, const Atom *value,
    CettaPreparedPurePatternView *view);

/*
 * Optional language-owned evidence for the authored occurrence paired with
 * an Atom. The prepared machine receives the common computation word, a
 * small source-authority algebra and the occurrence tree; the language keeps
 * its concrete planning representation private. A missing view preserves
 * the ordinary live-space classifier.
 *
 * The equation callback supplies the authored RHS view for an exact live
 * equation occurrence.  Refusal is an accelerator decline, leaving the
 * canonical evaluator authoritative.
 */
typedef enum {
    CETTA_PREPARED_PURE_SOURCE_UNSPECIFIED = 0,
    CETTA_PREPARED_PURE_SOURCE_VALUE,
    CETTA_PREPARED_PURE_SOURCE_DATA,
    CETTA_PREPARED_PURE_SOURCE_CALL,
    CETTA_PREPARED_PURE_SOURCE_DYNAMIC_CALL,
    CETTA_PREPARED_PURE_SOURCE_DECLINE,
} CettaPreparedPureSourceRole;
typedef CettaPreparedPureSourceRole
(*CettaPreparedPureSourceRoleFn)(
    void *context, const void *source_view);
/* Immutable executable metadata for an admitted source occurrence. NONE
 * means this adapter supplies no word and needs fresh dialect elaboration.
 * An invocation without a specialised native body still enters its callee. */
typedef CettaComputationPlan (*CettaPreparedPureSourceComputationFn)(
    void *context, const void *source_view);
typedef const void *(*CettaPreparedPureSourceChildFn)(
    void *context, const void *source_view,
    CettaExprIndex child_index);
/* The plan of an equation occurrence's right side, and the equation the
 * program executes for it: the occurrence as written, or the expansion of
 * its translator-rule calls, which is compiled in its place. */
typedef bool (*CettaPreparedPureEquationSourceFn)(
    void *context, Space *space, SymbolId head,
    size_t occurrence_ordinal,
    SpaceEquationOccurrenceId occurrence,
    const Atom *equation, const void **rhs_view_out,
    Atom **execution_out);

/* The normalized reading of an existing computation node. Captured slots
 * and completed literals become value places; surviving operations retain
 * their computation words. Projection consults immutable source metadata,
 * never the live Space or the shape of a returned value. The adapter owns
 * the resulting plan for at least as long as its execution host. */
typedef struct {
    const void *source;
    CettaPreparedPureSourceRole role;
    CettaComputationPlan computation;
    const void *const *children;
    CettaExprLen child_count;
    bool relation_head_admitted;
} CettaPreparedPureSourceProjection;
typedef const void *(*CettaPreparedPureProjectSourceFn)(
    void *context, const CettaPreparedPureSourceProjection *projection);
/* True only when `source_view` has an immutable identity retained by
 * `context` for the lifetime of every cache that uses this adapter. A
 * temporary source descriptor may still be compiled and executed once, but
 * its address cannot key a reusable program or refusal. */
typedef bool (*CettaPreparedPureSourceIdentityRetainedFn)(
    void *context, const void *source_view);
/* Whether the tier admits spellings by their normal form (the admission
 * normalizer's rules; CETTA_ADMISSION_NORMALIZE=0 turns it off). */
bool cetta_prepared_pure_admission_normalize_enabled(void);

/* Words the host changes whenever a source call's ownership may change:
 * the program clock, its dispatch registrations and its observers.  Equal
 * words at two times mean that every ownership verdict read at the first
 * still holds at the second. */
typedef struct {
    uint64_t words[11];
} CettaPreparedPureOwnershipStamp;

/* How a dialect's match reads a space. */
typedef struct {
    /* The space that NAMED, a word or a value, stands for in a program of
     * SPACE, to be asked for atoms of HEAD; NULL where the evaluator has to
     * read it. */
    Space *(*space)(void *context, Space *space, Atom *named, SymbolId head);
    /* The order in which it meets the atoms. */
    SpaceMatchScanOrder order;
    /* Whether VALUE, a part of a stored atom, is itself what a name bound to
     * it gives: not where the dialect evaluates the answer of a match and
     * something in it computes.  NULL: always. */
    bool (*value)(void *context, Space *space, Atom *value);
} CettaPreparedPureQuestions;

typedef struct {
    void *context;
    const void *root;
    CettaCallResultPolicy result_policy;
    /* NULL: this program asks no space, and an ASK is the evaluator's. */
    const CettaPreparedPureQuestions *questions;
    /* Applying a symbol supplied as a value can enter an ordinary pure
     * equation on ready operands. Recheck live redirects on every reuse. */
    bool (*value_head_admitted)(Space *space, SymbolId head);
    CettaPreparedPureSourceRoleFn role;
    CettaPreparedPureSourceComputationFn computation;
    CettaPreparedPureSourceChildFn child;
    CettaPreparedPureEquationSourceFn equation_rhs;
    CettaPreparedPureProjectSourceFn project_source;
    CettaPreparedPureSourceIdentityRetainedFn cache_identity_retained;
    /* Whether SOURCE, which has no source view, as in the body of a lambda,
     * is a constant that the dialect's own plans hold as one value.  NULL
     * for a dialect whose plans hold none. */
    bool (*constant_is_value)(void *context, const Atom *source);
    /* The names a let binds are variables of their own, seen only in its
     * body, whatever else has these names (cetta_scope_let_names). */
    bool scoped_lets;
    /* Decline a named executable occurrence whose admitted rule semantics
     * this compiler cannot realize. Checked during compilation, including
     * callees, and at runtime-created application boundaries. */
    bool (*head_admitted)(void *context, Space *space, SymbolId head);
    /* Positive source ownership at this arity: no imported host override,
     * memo/table protocol or checked-language boundary is being bypassed.
     * This grants no effect or value fact. */
    bool (*source_call_owned)(Space *space, SymbolId head, CettaExprLen arity);
    /* The stamp source_call_owned's verdicts hold under; NULL or false
     * keeps every verdict read again. */
    bool (*source_ownership_stamp)(Space *space,
                                   CettaPreparedPureOwnershipStamp *stamp);
    /* Execute a native whose head/arity was positively admitted by the
     * generated intrinsic contract. False with complete invocation status
     * declines before entry and transfers no packet. True with complete
     * status transfers the tagged result, including zero or raised control.
     * Completion reports this invocation's own cause, independently of any
     * enclosing diagnostic or the receiver's episode. A false return with
     * incomplete completion is a preparation refusal; it never licenses
     * fallback or claims native entry, and authorizes no following work.
     * The native context is separate because a language's source-plan owner
     * and its library registry have distinct lifetimes and representations. */
    void *native_context;
    bool (*native_call)(
        void *context, Space *space, Arena *arena,
        const CettaInvocation *invocation, CettaCallOutcome *outcome,
        CettaEvalCompletion *completion);
    /* The language keeps the values an incomplete native earned (Prime): a
     * streaming cursor hands them off with the native's own cause and claims
     * no completed frontier. Otherwise an incomplete native interrupts the
     * cursor and the caller's evaluation answers the call (HE, PeTTa). */
    bool native_keeps_incomplete_values;
} CettaPreparedPureSourceView;

CettaPreparedPureProgram *cetta_prepared_pure_program_compile(
    Space *space, Atom *expression,
    VarId accumulator_var, VarId item_var,
    CettaGsltPureCallMode call_mode,
    CettaPreparedPureBooleanValue boolean_value,
    CettaPreparedPureConstructValue construct_value,
    CettaPreparedPureConstructsExpression constructs_expression,
    CettaPreparedPureOpaqueValue opaque_value,
    CettaPreparedPureRegisterViewFn register_view,
    CettaPreparedPureExpressionViewFn expression_view,
    CettaPreparedPurePatternViewFn pattern_view,
    const CettaPreparedPureSourceView *source_view,
    bool total_structural_equality,
    CettaMatchDecisionSemanticIdentity match_decision_semantics);

/* The parameter vector is borrowed for compilation only. */
CettaPreparedPureProgram *cetta_prepared_pure_program_compile_parameters(
    Space *space, Atom *expression,
    const VarId *parameters, uint32_t parameter_count,
    CettaGsltPureCallMode call_mode,
    CettaPreparedPureBooleanValue boolean_value,
    CettaPreparedPureConstructValue construct_value,
    CettaPreparedPureConstructsExpression constructs_expression,
    CettaPreparedPureOpaqueValue opaque_value,
    CettaPreparedPureRegisterViewFn register_view,
    CettaPreparedPureExpressionViewFn expression_view,
    CettaPreparedPurePatternViewFn pattern_view,
    const CettaPreparedPureSourceView *source_view,
    bool total_structural_equality,
    CettaMatchDecisionSemanticIdentity match_decision_semantics);

/* Admit native entry only at a terminal node of an open eager body. All
 * operands and every compiled callee are native-free. Controlled execution
 * then transfers the native packet to its caller, which owns completion and
 * the remaining continuation. Refusal has entered no native operation. */
bool cetta_prepared_pure_program_use_native_tail_returns(
    CettaPreparedPureProgram *program);

/* Compile a closed, deterministic, effect-free expression into the same
 * explicit-stack machine used by prepared folds.  Callable arguments are
 * retained as machine suspensions and forced according to call_mode. The
 * optional report separates this attempt's status from certified refusals.
 * A generic ready entry can retain a terminal dialect refusal for this
 * demand; crossing demands additionally requires a shared terminal refusal
 * before demand inspection, or an explicit answer-excluding gate. Failure
 * alone supplies no certificate. Remaining callback/authority inputs must
 * stay fixed before any caller publishes a refusal. */
CettaPreparedPureProgram *cetta_prepared_pure_program_compile_closed(
    Space *space, Atom *expression,
    CettaGsltPureCallMode call_mode,
    CettaPreparedPureBooleanValue boolean_value,
    CettaPreparedPureConstructValue construct_value,
    CettaPreparedPureConstructsExpression constructs_expression,
    CettaPreparedPureOpaqueValue opaque_value,
    CettaPreparedPureRegisterViewFn register_view,
    CettaPreparedPureExpressionViewFn expression_view,
    CettaPreparedPurePatternViewFn pattern_view,
    const CettaPreparedPureSourceView *source_view,
    bool entry_arguments_are_values,
    bool total_structural_equality,
    CettaMatchDecisionSemanticIdentity match_decision_semantics,
    CettaPreparedPureCompileReport *report);

/* Prepare an eager value-argument call once for a receiver accepting either
 * an ordinary value or an optional result. Prefer the ordinary result ABI
 * when the compiled graph needs no choice-zero node; otherwise enforce the
 * same at-most-one admission as compile_closed_optional. Inspect
 * program_returns_optional before selecting the executor. */
CettaPreparedPureProgram *cetta_prepared_pure_program_compile_closed_result(
    Space *space, Atom *expression,
    CettaGsltPureCallMode call_mode,
    CettaPreparedPureBooleanValue boolean_value,
    CettaPreparedPureConstructValue construct_value,
    CettaPreparedPureConstructsExpression constructs_expression,
    CettaPreparedPureOpaqueValue opaque_value,
    CettaPreparedPureRegisterViewFn register_view,
    CettaPreparedPureExpressionViewFn expression_view,
    CettaPreparedPurePatternViewFn pattern_view,
    const CettaPreparedPureSourceView *source_view,
    bool entry_arguments_are_values,
    bool total_structural_equality,
    CettaMatchDecisionSemanticIdentity match_decision_semantics,
    CettaPreparedPureCompileReport *report);

/* Compile an eager, effect-free at-most-one worker from actual equations.
 * Arguments must have the supplied value interpretation; unsupported code
 * and potentially overlapping answers refuse admission. No annotation is
 * used as evidence, and no commitment is introduced. */
CettaPreparedPureProgram *cetta_prepared_pure_program_compile_closed_optional(
    Space *space, Atom *expression,
    CettaGsltPureCallMode call_mode,
    CettaPreparedPureBooleanValue boolean_value,
    CettaPreparedPureConstructValue construct_value,
    CettaPreparedPureConstructsExpression constructs_expression,
    CettaPreparedPureOpaqueValue opaque_value,
    CettaPreparedPureRegisterViewFn register_view,
    CettaPreparedPureExpressionViewFn expression_view,
    CettaPreparedPurePatternViewFn pattern_view,
    const CettaPreparedPureSourceView *source_view,
    bool entry_arguments_are_values,
    bool total_structural_equality,
    CettaMatchDecisionSemanticIdentity match_decision_semantics);

/* Retained call-by-need service profile. Closed canonical source nodes issue
 * occurrence-bound requests; the supplied owner must enable/drive services
 * and acknowledge every reply through the retained execution API. Open
 * lexical source requests still decline. Ordinary execute APIs refuse this
 * Program; source/call authority remains the embedding owner's obligation. */
CettaPreparedPureProgram *cetta_prepared_pure_program_compile_closed_service(
    Space *space, Atom *expression,
    CettaGsltPureCallMode call_mode,
    CettaPreparedPureBooleanValue boolean_value,
    CettaPreparedPureConstructValue construct_value,
    CettaPreparedPureConstructsExpression constructs_expression,
    CettaPreparedPureOpaqueValue opaque_value,
    CettaPreparedPureRegisterViewFn register_view,
    CettaPreparedPureExpressionViewFn expression_view,
    CettaPreparedPurePatternViewFn pattern_view,
    const CettaPreparedPureSourceView *source_view,
    bool entry_arguments_are_values,
    bool total_structural_equality,
    CettaMatchDecisionSemanticIdentity match_decision_semantics);

/* Compile the finite answer-producing fragment of a closed pure relation.
 * An equation whose body is a fully determined value, or a pure tail call on
 * fully determined arguments, answers directly.  Any other body is lowered to
 * steps: deterministic regions evaluate on the machine, while calls that may
 * choose, let patterns, conditional branches and choice zero become steps that
 * resume after each answer.  Unsupported answer effects decline compilation;
 * they are never interpreted as an empty answer set. */
CettaPreparedPureProgram *cetta_prepared_pure_program_compile_closed_answers(
    Space *space, Atom *expression,
    CettaGsltPureCallMode call_mode,
    CettaPreparedPureBooleanValue boolean_value,
    CettaPreparedPureConstructValue construct_value,
    CettaPreparedPureConstructsExpression constructs_expression,
    CettaPreparedPureOpaqueValue opaque_value,
    CettaPreparedPureRegisterViewFn register_view,
    CettaPreparedPureExpressionViewFn expression_view,
    CettaPreparedPurePatternViewFn pattern_view,
    const CettaPreparedPureSourceView *source_view,
    bool entry_arguments_are_values,
    bool total_structural_equality,
    CettaMatchDecisionSemanticIdentity match_decision_semantics,
    CettaPreparedPureCompileReport *report);

/* Compile a body over distinct ready-value parameters into the ordinary
 * answer cursor's continuation steps. The root has no Space equation or
 * named-call admission. Source syntax remains owned by the caller. */
CettaPreparedPureProgram *cetta_prepared_pure_program_compile_body_answers(
    Space *space, Atom *expression, const VarId *parameters, uint32_t arity,
    CettaPreparedPureBooleanValue boolean_value,
    CettaPreparedPureConstructValue construct_value,
    CettaPreparedPureConstructsExpression constructs_expression,
    CettaPreparedPureOpaqueValue opaque_value,
    CettaPreparedPureRegisterViewFn register_view,
    CettaPreparedPureExpressionViewFn expression_view,
    CettaPreparedPurePatternViewFn pattern_view,
    const CettaPreparedPureSourceView *source_view,
    bool total_structural_equality,
    CettaMatchDecisionSemanticIdentity match_decision_semantics);

/* Every reachable authored head has disjoint WHNF alternatives. This is
 * classification only; it executes no call and grants no service authority. */
uint64_t cetta_prepared_pure_program_host_stamp(
    const CettaPreparedPureProgram *program);
void cetta_prepared_pure_program_set_host_stamp(
    CettaPreparedPureProgram *program, uint64_t stamp);

bool cetta_prepared_pure_program_all_heads_determinate(
    const CettaPreparedPureProgram *program);

bool cetta_prepared_pure_program_is_current(
    CettaPreparedPureProgram *program);

/* The number of applicable direct data equations, saturating at two.
 * NONE concerns the rules. A dialect can still return the unmatched
 * call itself. UNKNOWN covers both missing and inconclusive evidence. */
typedef enum {
    CETTA_PREPARED_OCCURRENCES_UNKNOWN = 0,
    CETTA_PREPARED_OCCURRENCES_NONE,
    CETTA_PREPARED_OCCURRENCES_ONE,
    CETTA_PREPARED_OCCURRENCES_MANY,
} CettaPreparedOccurrences;

/* Bounds for one closed, eager call with ready operands. Each false
 * field means unknown. A matching equation may itself branch. Distinct
 * equation occurrences may return equal values. This summary carries
 * neither a termination claim nor permission to execute a cached call. */
typedef struct {
    SpaceTheoryToken source;
    CettaPettaPlanAuthority authority;
    uint64_t modules;
    CettaLanguageId language;
    bool scoped_types;
    SymbolId head;
    CettaExprLen arity;
    bool at_most_one_match;
    bool at_most_one_occurrence;
    bool at_most_one_target;
    bool value_bodies;
    /* A non-NULL subject restricts the result to this borrowed invocation.
     * It never enters a cache. Retain neither subject nor fact beyond
     * the scope in which the caller owns this expression. */
    const Atom *subject;
    CettaPreparedOccurrences occurrences;
} CettaPreparedPureBranching;

bool cetta_prepared_pure_branching_current(
    const CettaPreparedPureBranching *fact, Space *space, const Atom *call);

/* A value bound cannot license the elimination of a choice point in a
 * machine observing occurrences. The empty fact always declines. */
static inline bool cetta_prepared_pure_single_occurrence(
        const CettaPreparedPureBranching *fact, Space *space, const Atom *call) {
    return cetta_prepared_pure_branching_current(fact, space, call) &&
        fact->at_most_one_match && fact->at_most_one_occurrence &&
        fact->at_most_one_target && fact->occurrences != CETTA_PREPARED_OCCURRENCES_MANY;
}

/* Inspect the existing program under a live observation of its Space.
 * The host must also check its dialect, capabilities and source view.
 * Use the result only within that observation and authority. */
bool cetta_prepared_pure_program_branching(
    CettaPreparedPureProgram *program, Space *space, SymbolId head,
    CettaExprLen arity, CettaPreparedPureBranching *out);

/* Inspect ready data clauses for this actual call. The same compiled
 * pattern machine checks cold and warm invocations. The cold path owns
 * its temporary analysis. It never evaluates a body, publishes code
 * or retains an operand. The host supplies the ordinary admission
 * evidence and keeps the Space and its authority stable throughout. */
bool cetta_prepared_pure_program_occurrences(
    CettaPreparedPureProgram *program, Space *space, Atom *call,
    CettaPreparedPureBranching *out);
bool cetta_prepared_pure_direct_occurrences(
    Space *space, Atom *call,
    CettaPreparedPureBooleanValue boolean_value,
    CettaPreparedPureConstructValue construct_value,
    CettaPreparedPureConstructsExpression constructs_expression,
    CettaPreparedPureOpaqueValue opaque_value,
    CettaPreparedPureRegisterViewFn register_view,
    CettaPreparedPureExpressionViewFn expression_view,
    CettaPreparedPurePatternViewFn pattern_view,
    const CettaPreparedPureSourceView *source_view,
    bool total_structural_equality,
    CettaMatchDecisionSemanticIdentity match_decision_semantics,
    CettaPreparedPureBranching *out);

/* Revalidate an immutable compiled program against `space` using its recorded
 * per-head dependency set.  Unrelated edits (data writes, definitions or
 * type assignments on other head symbols) leave the program valid and advance
 * its version guard without recompiling. */
bool cetta_prepared_pure_program_refresh(
    CettaPreparedPureProgram *program, Space *space)
    __attribute__((cold, noinline));

/* Borrow the sorted, deduplicated dependency head symbols recorded during
 * compilation.  Returns NULL if the dependency set is incomplete or empty. */
const SymbolId *cetta_prepared_pure_program_read_heads(
    const CettaPreparedPureProgram *program, uint32_t *count_out);

/* True when a program compiled against a module space can be safely shared
 * across every importer that adds nothing on its dependency heads. */
bool cetta_prepared_pure_program_module_shareable(
    const CettaPreparedPureProgram *program);

/* True when the compiled node graph contains at least two user-defined call
 * sites (a cheap O(nodes) pre-filter for branching recursion). */
bool cetta_prepared_pure_program_has_multiple_calls(
    const CettaPreparedPureProgram *program);

/* The compiler-selected result representation, without executing a body.
 * This inspection grants neither source freshness nor execution authority. */
bool cetta_prepared_pure_program_returns_optional(
    const CettaPreparedPureProgram *program);

/* What the last run was worth, in calls of the ordinary evaluator.  A host
 * that takes the call back after a run, because the run declined or its
 * outcome is for the evaluator to give, has lost as much
 * (cetta_prepared_retry_refused). */
uint64_t cetta_prepared_pure_program_run_worth(
    const CettaPreparedPureProgram *program);

/* The compiled node graph only selects, constructs, or observes values.
 * It neither interprets argument syntax nor matches/binds caller variables.
 * A live unresolved branch condition can still decline at execution. */
bool cetta_prepared_pure_program_accepts_open_values(
    const CettaPreparedPureProgram *program);
/* Immutable slot accounting for root admission and retained-storage bounds. */
size_t cetta_prepared_pure_program_root_local_count(
    const CettaPreparedPureProgram *program);

/* For a fresh open-input node program, select canonical or execution-arena
 * ownership for Boolean values that may outlive this private plan.
 * Refuses a plan whose literals already retain its inline Boolean cache. */
bool cetta_prepared_pure_program_use_exportable_booleans(
    CettaPreparedPureProgram *program);

/* Rebind closed unqualified values from captured and supplied spans. Arity,
 * every operand and lexical scope are checked before any slot changes.
 * The invocation and operands remain borrowed; this grants no source authority. */
bool cetta_prepared_pure_program_rebind_closed_invocation(
    CettaPreparedPureProgram *program, const CettaInvocation *invocation);

/* Rebind the runtime arguments of a previously compiled closed entry call.
 * The head, arity and argument role promised at compilation must still hold;
 * this low-level operation cannot recheck a dialect's value predicate. */
bool cetta_prepared_pure_program_rebind_closed_entry_call(
    CettaPreparedPureProgram *program, Atom *expression);

/* Release every invocation-owned argument reference before a reusable entry
 * program is parked.  Compiled code and its revision pin remain intact. */
void cetta_prepared_pure_program_clear_closed_entry_call(
    CettaPreparedPureProgram *program);

bool cetta_prepared_pure_program_execute(
    CettaPreparedPureProgram *program, Arena *arena,
    Atom *accumulator, Atom *item, Atom **result_out);

/* True transfers a completed value, logical failure or interruption from
 * an open-entry invocation. False declines this realization. Values borrow
 * the same storage as execute; payload syntax does not classify completion. */
bool cetta_prepared_pure_program_execute_controlled(
    CettaPreparedPureProgram *program, Arena *arena,
    Atom *accumulator, Atom *item,
    CettaPreparedPureInterruptPollFn interrupt_poll,
    void *interrupt_context, CettaCallOutcome *outcome,
    CettaEvalCompletion *completion);

/* A new vector of ready values is supplied at each invocation. */
bool cetta_prepared_pure_program_execute_arguments(
    CettaPreparedPureProgram *program, Arena *arena,
    Atom *const *arguments, uint32_t argument_count,
    CettaPreparedPureInterruptPollFn interrupt_poll,
    void *interrupt_context, CettaCallOutcome *outcome,
    CettaEvalCompletion *completion);

/* Execute using a caller-owned scratch arena.  A nonzero nursery budget
 * enables copying collection at the machine's generated-root loop boundary;
 * zero preserves the same execution without collection. A result can borrow
 * an entry value or reside in the program's invocation survivor arena.
 * Keep the entry alive through handback. Copy or materialize the result
 * before publishing it beyond that scope; see release_closed_execution. */
bool cetta_prepared_pure_program_execute_closed(
    CettaPreparedPureProgram *program, Arena *arena,
    size_t nursery_budget_bytes,
    Atom **result_out);

/* True carries a completed value, logical failure or interruption. False
 * declines the pure realization. Failure never becomes an ordinary datum.
 * Value storage has the same borrowed lifetime as execute_closed above. */
bool cetta_prepared_pure_program_execute_closed_controlled(
    CettaPreparedPureProgram *program, Arena *arena,
    size_t nursery_budget_bytes,
    CettaPreparedPureInterruptPollFn interrupt_poll,
    void *interrupt_context, CettaCallOutcome *outcome);

typedef enum {
    CETTA_PREPARED_PURE_OPTIONAL_VALUE = 0,
    CETTA_PREPARED_PURE_OPTIONAL_EMPTY,
    CETTA_PREPARED_PURE_OPTIONAL_DECLINED,
    CETTA_PREPARED_PURE_OPTIONAL_INTERRUPTED,
    CETTA_PREPARED_PURE_OPTIONAL_INVALIDATED,
} CettaPreparedPureOptionalResult;

/* EMPTY is an answer of none: from the dialect's explicit zero operation, a
 * value that no arm or let pattern matches, or a call that no equation takes
 * where the dialect gives such a call none. An unsupported operation declines
 * without claiming emptiness. VALUE is borrowed under the same
 * scratch/survivor lifetime as closed execution.
 * This pure synchronous ABI supplies no retained resumption or effect rights. */
CettaPreparedPureOptionalResult cetta_prepared_pure_program_execute_closed_optional(
    CettaPreparedPureProgram *program, Arena *arena,
    size_t nursery_budget_bytes,
    CettaPreparedPureInterruptPollFn interrupt_poll,
    void *interrupt_context, Atom **result_out);

typedef bool (*CettaPreparedPureAnswerVisitorFn)(
    Atom *answer, void *context);

typedef enum {
    CETTA_PREPARED_PURE_ANSWERS_DECLINED = 0,
    CETTA_PREPARED_PURE_ANSWERS_COMPLETE = 1,
    CETTA_PREPARED_PURE_ANSWERS_STOPPED = 2,
    CETTA_PREPARED_PURE_ANSWERS_LIMIT = 3,
} CettaPreparedPureAnswersResult;

typedef struct {
    uint64_t max_transitions;
    size_t max_scratch_bytes;
    /* Must bound one construct_value call's live arena allocation with
     * hash-consing disabled.  No callback means constructed values decline.
     * Native and dialect-owned constructors supply separate cost adapters. */
    bool (*construct_allocation_bound)(CettaExprLen length, size_t *bytes_out);
} CettaPreparedPureAnswerLimits;

/* What a call that matches no equation answers, by dialect. */
typedef enum {
    /* Nothing: the call fails. */
    CETTA_PREPARED_PURE_UNMATCHED_FAILS = 0,
    /* The cursor stops with the call on its frontier. */
    CETTA_PREPARED_PURE_UNMATCHED_DECLINES,
    /* One answer: the call itself, as data. */
    CETTA_PREPARED_PURE_UNMATCHED_REDUCES_TO_ITSELF,
} CettaPreparedPureUnmatchedCall;

/* Enumerate a compiled closed answer producer in authored occurrence order.
 * COMPLETE includes the legitimate zero-answer case.  DECLINED means the
 * canonical evaluator remains authoritative; STOPPED means the caller or
 * interrupt observer requested an early boundary.  LIMIT is physical budget
 * exhaustion, never logical zero or completion.  All earlier visitor calls
 * are provisional unless a consumer has a separate partial-stream contract.
 * Limits bound loop transitions and charged constructor allocations; input,
 * compiled metadata, matcher workspace, arena block overhead, and output
 * publication have separate ownership and resource obligations.  The
 * enumeration has a private arena it reclaims as it goes; an answer is
 * valid only during its visit. */
CettaPreparedPureAnswersResult
cetta_prepared_pure_program_visit_closed_answers(
    CettaPreparedPureProgram *program,
    const CettaPreparedPureAnswerLimits *limits,
    CettaPreparedPureUnmatchedCall unmatched_call,
    CettaPreparedPureAnswerVisitorFn visitor, void *visitor_context,
    CettaPreparedPureInterruptPollFn interrupt_poll,
    void *interrupt_context, uint64_t *answer_count_out,
    uint64_t *tail_call_count_out);

/* A suspended enumeration of a closed answer producer.  Its state is the
 * depth-first frontier of the producer: a stack of calls, each with the
 * ordinal of its next untried equation occurrence.  Every step either
 * completes or leaves that frontier exactly as it was, so a consumer that
 * cannot continue here can resume the same enumeration elsewhere from the
 * frontier. */
typedef bool (*CettaPreparedPureHeadAdmissionFn)(
    void *context, SymbolId head);

typedef struct CettaPreparedPureAnswerCursor CettaPreparedPureAnswerCursor;

typedef enum {
    CETTA_PREPARED_PURE_CURSOR_ANSWER = 0,
    CETTA_PREPARED_PURE_CURSOR_EXHAUSTED = 1,
    /* The frontier is intact and the reason says why this cursor stopped. */
    CETTA_PREPARED_PURE_CURSOR_HANDOFF = 2,
    /* A requested scheduling quantum ended with the full frontier retained.
     * This is resumable and does not spend or replenish the physical purse. */
    CETTA_PREPARED_PURE_CURSOR_PAUSED = 3,
} CettaPreparedPureCursorStep;

typedef enum {
    CETTA_PREPARED_PURE_HANDOFF_NONE = 0,
    /* The next step leaves the producer fragment, or enters a relation its
     * consumer did not admit. */
    CETTA_PREPARED_PURE_HANDOFF_UNSUPPORTED = 1,
    /* A call matched no equation and the cursor was opened to decline
     * rather than read that as zero answers. */
    CETTA_PREPARED_PURE_HANDOFF_NO_MATCH = 2,
    /* The transition or scratch purse is spent. */
    CETTA_PREPARED_PURE_HANDOFF_LIMIT = 3,
    CETTA_PREPARED_PURE_HANDOFF_INTERRUPT = 4,
    /* The Space program the producer was compiled from has changed. */
    CETTA_PREPARED_PURE_HANDOFF_STALE = 5,
    /* An actual native return, or a ready invocation declined before native
     * entry, is retained with its continuation. It is not an equation retry. */
    CETTA_PREPARED_PURE_HANDOFF_NATIVE_RETURN = 6,
} CettaPreparedPureHandoffReason;

/* A cursor owns a private scratch arena, from which it reclaims the storage
 * of consumed answers and finished calls. */
typedef struct {
    CettaPreparedPureAnswerLimits limits;
    CettaPreparedPureUnmatchedCall unmatched_call;
    CettaPreparedPureInterruptPollFn interrupt_poll;
    void *interrupt_context;
    /* Steps between interrupt polls; zero means every step. */
    uint32_t interrupt_poll_interval;
    /* Optional; every relation is admitted without it. */
    CettaPreparedPureHeadAdmissionFn head_admission;
    void *head_admission_context;

    /* A program with a body that resumes after a call keeps continuations on
     * its frontier.  That frontier has no equation-choice reading.  A consumer
     * may open it when the cursor runs those continuations itself.  On handoff
     * the consumer must not rebuild a continuation frame as an equation
     * choice: that either replays the call or publishes the callee in place of
     * the continuation.  Cancellation and resource exhaustion are not logical
     * completion, and answers already delivered stay delivered. */
    bool allow_continuations;
    /* Optional host authority for saved continuations. Completion workers
     * may change declarations or foreign dispatch without changing Space. */
    bool (*continuation_current)(const void *context);
    const void *continuation_context;
    /* Zero uses the ordinary collection floor. A caller with a complete
     * observation can supply the collection threshold for its local cursor. */
    size_t collection_floor_bytes;
    /* A caller-owned arena may be borrowed for a strictly scoped reader.
     * Such a cursor cannot be detached across retirement of that arena. */
    Arena *arena;
} CettaPreparedPureAnswerCursorOptions;

/* Open a cursor at the program's bound closed entry call.  The cursor
 * retains the program; it borrows the entry arguments, which must stay valid
 * until the cursor is closed or detached. The source Space/read view remains
 * borrowed from the host and must outlive the cursor; detachment moves value
 * storage, not semantic authority. Revision changes cause a stale handoff.
 * Completed native calls preserve this loan. A retained native producer
 * first owns its frontier, returned packet and live continuation, so the
 * host can reclaim entry storage while that producer remains suspended.
 * NULL declines, including when the
 * entry relation is not admitted. */
CettaPreparedPureAnswerCursor *cetta_prepared_pure_answer_cursor_open(
    CettaPreparedPureProgram *program,
    const CettaPreparedPureAnswerCursorOptions *options);

/* Closed, resource-free ready parameters enter the compiled root body
 * directly. They are borrowed until detachment or an entered native return
 * retains the frontier. The entry source belongs to the program's caller. */
CettaPreparedPureAnswerCursor *cetta_prepared_pure_answer_cursor_open_body(
    CettaPreparedPureProgram *program, Atom *const *arguments, uint32_t arity,
    const CettaPreparedPureAnswerCursorOptions *options);

/* Produce the next answer.  An answer is borrowed until the next call on
 * this cursor.  After HANDOFF the frontier describes the remaining
 * enumeration and the cursor must not be advanced again. */
CettaPreparedPureCursorStep cetta_prepared_pure_answer_cursor_next(
    CettaPreparedPureAnswerCursor *cursor, Atom **answer_out);

/* Advance at most allowance ordinary cursor-loop transitions, stopping at
 * the first answer, exhaustion, handoff or scheduling pause. spent counts
 * those transitions, not source firings, elapsed time or all primitive work.
 * Zero allowance preserves the borrowed answer and the complete frontier;
 * it reports only an already empty frontier or stored handoff as terminal.
 * A positive call releases the preceding borrowed answer as next does.
 * Physical limits and interruption remain handoffs, never scheduler pauses.
 * The caller holds the same exclusive cursor and its source/services. */
CettaPreparedPureCursorStep cetta_prepared_pure_answer_cursor_advance(
    CettaPreparedPureAnswerCursor *cursor, uint64_t allowance,
    uint64_t *spent, Atom **answer_out);

/* Read-only completion evidence for the retained frontier. True means every
 * remaining call has matched and has no untried equation, so only reclamation
 * remains. This executes no body, continuation, guard or interrupt observer;
 * it does not release the borrowed answer. An unmatched call, a running
 * program, a pending body root or a handoff cannot establish completion;
 * established exhaustion needs no new execution authority. A withdrawn
 * answer restores an unfinished equation and revokes that certificate. */
bool cetta_prepared_pure_answer_cursor_frontier_is_complete(
    const CettaPreparedPureAnswerCursor *cursor);

/* Whether detach can release entry-argument borrows into a private arena.
 * Caller-arena cursors and programs with unsupported continuation locals
 * are not admitted. This query does not mutate the cursor or allocate; a
 * subsequent detach can still fail on allocation. */
bool cetta_prepared_pure_answer_cursor_can_detach(
    const CettaPreparedPureAnswerCursor *cursor);

/* Copy every value the frontier holds into the cursor's own arena, so that
 * nothing it holds borrows storage its caller may move or free.  An answer
 * borrowed before the call is released. */
bool cetta_prepared_pure_answer_cursor_detach(
    CettaPreparedPureAnswerCursor *cursor);

/* Transfer the cursor to a resumable return/sequence owner. Completed answers
 * are loaned unchanged; a handoff preserves the cursor's complete residual.
 * The destination must be zero-initialized or cancelled. A cursor transfers
 * at most once; refusal preserves both owners. The caller serializes transfer
 * and uses the receiving driver for advancement and release afterward. */
bool cetta_prepared_pure_answer_cursor_own_execution(
    CettaOwnedExecution *execution, CettaPreparedPureAnswerCursor *cursor);
/* Select bounded pulling once when transferring the cursor to its owner.
 * Each next request permits at most quantum cursor-loop transitions. A
 * scheduling pause retains the same computation and any accepted prefix.
 * Zero quantum is inert; cancellation still releases the owned cursor. */
bool cetta_prepared_pure_answer_cursor_own_execution_bounded(
    CettaOwnedExecution *execution, CettaPreparedPureAnswerCursor *cursor,
    uint64_t quantum);
/* The cursor's native return adapter, also usable by an owner that adds
 * independent host-authority checks around the same stored computation. */
CettaOwnedExecutionStep cetta_prepared_pure_answer_cursor_return(
    void *cursor, CettaOwnedReturn *returned, CettaEvalCompletion *completion);

/* Execution storage, separately from any borrowed input graph. A containing
 * owner must detach this cursor before relocating that storage. */
bool cetta_prepared_pure_answer_cursor_uses_arena(
    const CettaPreparedPureAnswerCursor *cursor, const Arena *arena);

/* Keep a result in destination storage before releasing its loan. Values
 * already allocated in that caller arena need no second materialization. */
Atom *cetta_prepared_pure_answer_cursor_copy_value(
    const CettaPreparedPureAnswerCursor *cursor, Arena *destination, Atom *value);

/* The consumer has taken the answer just produced for good and keeps the
 * cursor only for its remaining alternatives: the answer can no longer be
 * withdrawn, its storage is released now rather than at the next step, and
 * the blocks the frontier does not use go back to the allocator. */
void cetta_prepared_pure_answer_cursor_suspend(
    CettaPreparedPureAnswerCursor *cursor);

CettaPreparedPureHandoffReason cetta_prepared_pure_answer_cursor_handoff_reason(
    const CettaPreparedPureAnswerCursor *cursor);

/* Inspect the ready call or actual pending return at a native boundary.
 * The loan remains owned by the cursor. No source call or producer is run.
 * When entered is false, the caller may execute the ready invocation once;
 * otherwise it completes the returned packet without repeating that call.
 * Stale authority permits inspection of retained data. It does not grant
 * resumption of compiled work. */
bool cetta_prepared_pure_answer_cursor_native_boundary(
    CettaPreparedPureAnswerCursor *cursor, CettaInvocation *invocation,
    bool *entered, CettaOwnedReturn *returned, CettaEvalCompletion *completion);
/* Move a replacement producer for that boundary into the retained cursor.
 * An entered packet remains live until the replacement finishes. A stale or
 * interrupted cursor refuses the move without changing either owner. */
bool cetta_prepared_pure_answer_cursor_resume_native(
    CettaOwnedExecution *execution, CettaOwnedExecution *replacement);
bool cetta_prepared_pure_answer_cursor_native_started(
    const CettaPreparedPureAnswerCursor *cursor);
/* Internal qualification switch and demand for HE input refinement.
 * These predicates never establish that a particular argument is inert. */
bool cetta_prepared_pure_he_structural_enabled(void);
bool cetta_prepared_pure_program_projects_inputs(const CettaPreparedPureProgram *program);
/* Immutable compilation metadata for consumers that own only scalar or
 * equation frontiers and cannot yet complete a retained native return. */
bool cetta_prepared_pure_program_has_native_calls(
    const CettaPreparedPureProgram *program);
size_t cetta_prepared_pure_program_equation_count(
    const CettaPreparedPureProgram *program);
bool cetta_prepared_pure_program_equation_signature(
    const CettaPreparedPureProgram *program, size_t index,
    SymbolId *head_out, uint32_t *arity_out);
bool cetta_prepared_pure_program_has_repeated_entry_calls(
    const CettaPreparedPureProgram *program);
/* Structural control metadata; dialects still own completion permission. */
/* A transferred canonical caller owns every remaining computation; the
 * retired compiled frontier contains no future lookup or executable step. */
bool cetta_prepared_pure_answer_cursor_owns_native_frontier(
    const CettaPreparedPureAnswerCursor *cursor);
/* Read structural completeness before moving the native owner. This does
 * not grant authority to execute a saved caller or an untried equation. */
bool cetta_prepared_pure_answer_cursor_native_frontier_complete(
    const CettaPreparedPureAnswerCursor *cursor);
void cetta_prepared_pure_answer_cursor_defer_native_completion(
    CettaPreparedPureAnswerCursor *cursor);
bool cetta_prepared_pure_answer_cursor_native_transfer_ready(
    CettaPreparedPureAnswerCursor *cursor);
bool cetta_prepared_pure_answer_cursor_take_native(
    CettaPreparedPureAnswerCursor *cursor, CettaOwnedExecution *destination);
/* After the exact moved producer and its parent caller bodies have finished,
 * retire that native frame and retain the actual compiled alternatives.
 * Success consumes completed; refusal preserves it. Stale authority refuses
 * untried compiled work, allowing a frozen frontier to take over; retiring
 * an exhausted frontier requires no new source authority. */
bool cetta_prepared_pure_answer_cursor_resume_native_frontier(
    CettaPreparedPureAnswerCursor *cursor, CettaOwnedExecution *completed);

bool cetta_prepared_pure_program_has_branches(
    const CettaPreparedPureProgram *program);
/* Extend physical work only at an intact frontier transition boundary. This
 * neither grants semantic fuel nor changes pending values or continuations.
 * Scratch exhaustion inside an operation is not such a boundary. */
/* Borrowed cursor consumers use the same retained-boundary transitions as
 * owned execution. Refilling preserves the exact frontier and records stale
 * authority; installing completion takes the replacement only on success.
 * completes_callers certifies that the replacement consumes the entire saved
 * caller chain. Its results must not enter that chain again. When all other
 * frames are matched and exhausted, this owner needs no compiled authority;
 * its own dialect machine checks all of its remaining work. */
bool cetta_prepared_pure_answer_cursor_refill_transitions(
    CettaPreparedPureAnswerCursor *cursor, uint64_t allowance,
    CettaEvalCompletion *completion);
bool cetta_prepared_pure_answer_cursor_complete_native(
    CettaPreparedPureAnswerCursor *cursor, CettaOwnedExecution *replacement,
    bool completes_callers);

/* The named-call frontier, outermost call first.  `next_ordinal` indexes the head's
 * equation occurrences in Space cursor order.  While it is below
 * `equation_count`, `next_equation` and `next_logical_index` name that
 * occurrence.  Arguments are owned by the cursor. */
typedef struct {
    SymbolId head;
    Atom *const *arguments;
    uint32_t arity;
    uint32_t next_ordinal;
    uint32_t equation_count;
    const Atom *next_equation;
    CettaIndex next_logical_index;
    /* This call's answers resume a caller's step program.  They are not
     * themselves the consumer's answers. */
    bool resumes_continuation;
} CettaPreparedPureAnswerFrame;

size_t cetta_prepared_pure_answer_cursor_head_count(
    const CettaPreparedPureAnswerCursor *cursor);
SymbolId cetta_prepared_pure_answer_cursor_head(
    const CettaPreparedPureAnswerCursor *cursor, size_t index);

size_t cetta_prepared_pure_answer_cursor_frame_count(
    const CettaPreparedPureAnswerCursor *cursor);
bool cetta_prepared_pure_answer_cursor_frame(
    const CettaPreparedPureAnswerCursor *cursor, size_t index,
    CettaPreparedPureAnswerFrame *frame_out);

/* A remaining authored equation occurrence, under the cursor's current
 * source authority. This reads retained code; it does not restart its call. */
Atom *cetta_prepared_pure_answer_cursor_frame_equation(
    const CettaPreparedPureAnswerCursor *cursor, size_t index, uint32_t ordinal);

/* Copy a value the cursor holds into the caller's arena. */
typedef Atom *(*CettaPreparedPureImportValueFn)(void *context, Atom *value);

/* The source computation a frame's answers still owe: its chain of pending
 * callers decoded from their resume templates, innermost inside, with `hole`
 * standing for the frame's answer.  Solving the result once per answer of the
 * frame's call gives exactly the answers the cursor would have delivered for
 * that call, in the same order; operands the callers had already evaluated
 * appear as fresh ports in `captures`, so the ordinary binding owner reads
 * their values without evaluating them again. `captures` must be initialized;
 * success replaces it, and refusal leaves it unchanged. A native frame reads
 * its actual retained continuation; a native tail has the identity residual.
 * Reading retained code does not grant execution authority. False when an
 * ordinary frame resumes no continuation or a caller has no source reading. */
bool cetta_prepared_pure_answer_cursor_frame_resumption(
    const CettaPreparedPureAnswerCursor *cursor, size_t index, Arena *arena,
    Atom *hole, CettaPreparedPureImportValueFn import_value,
    void *import_context, Bindings *captures, Atom **term_out);

/* A caller is decoded once, with an input value port and a parent root.
 * Root zero denotes the consumer; node i has root i+1 and an older parent.
 * Captures are immutable input values, not a second branch binding state.
 * This readout neither enters code nor transfers the cursor's producer. */
typedef struct {
    size_t parent;
    Atom *input;
    Atom *term;
    Bindings captures;
    /* Immutable plan projected by the same source adapter during lowering.
     * NULL preserves the consumer's fresh, authority-checked elaboration. */
    const void *plan;
} CettaPreparedPureCaller;

typedef struct {
    CettaPreparedPureCaller *nodes;
    size_t length;
    size_t *roots;
    size_t root_count;
} CettaPreparedPureCallerGraph;

/* Select callers by frame index, sharing actual retained ancestor records.
 * The destination must be empty. Failure leaves it empty; imported atoms
 * belong to arena, and the graph's arrays/capture vectors are freed below.
 * For example sibling frames can select different roots with one ancestor.
 * An invalid index or a caller without a source reading refuses the readout. */
bool cetta_prepared_pure_answer_cursor_read_callers(
    const CettaPreparedPureAnswerCursor *cursor,
    const size_t *frames, size_t frame_count, Arena *arena,
    CettaPreparedPureImportValueFn import_value, void *import_context,
    CettaPreparedPureCallerGraph *destination);
void cetta_prepared_pure_caller_graph_free(CettaPreparedPureCallerGraph *graph);

uint64_t cetta_prepared_pure_answer_cursor_answer_count(
    const CettaPreparedPureAnswerCursor *cursor);
uint64_t cetta_prepared_pure_answer_cursor_tail_call_count(
    const CettaPreparedPureAnswerCursor *cursor);

/* Private execution storage, including external bytes accounted by its arena.
 * Caller-arena cursors report zero arena bytes; their metadata remains owned.
 * The retained compiled program and temporary copy workspace are separate. Collection
 * moves live values only; it is not a producer firing or a semantic charge. */
typedef struct {
    size_t live_bytes;
    size_t reserved_bytes;
    size_t metadata_bytes;
    uint64_t collections;
    uint64_t copied_bytes;
} CettaPreparedPureCursorStorage;
CettaPreparedPureCursorStorage cetta_prepared_pure_answer_cursor_storage(
    const CettaPreparedPureAnswerCursor *cursor);

void cetta_prepared_pure_answer_cursor_close(
    CettaPreparedPureAnswerCursor *cursor);
void cetta_prepared_pure_answer_cursor_storage_census(
    const CettaPreparedPureAnswerCursor *cursor, CettaStorageCensus *census);

/* Programs are reference counted: the creator holds one reference and
 * cetta_prepared_pure_program_free releases one. */
CettaPreparedPureProgram *cetta_prepared_pure_program_retain(
    CettaPreparedPureProgram *program);

/* Number of bounded, already-ready scalar regions in the compiled code.
 * This reports admission, not an assertion that every region was executed. */
size_t cetta_prepared_pure_program_scalar_tree_count(
    const CettaPreparedPureProgram *program);

/* Resume a closed expression through the revision-pinned code and semantic
 * views of an existing Need program.  This is the producer-side dual of the
 * prepared fold API: callers may retain a small continuation expression and
 * request only its next weak-head value, without rebuilding the original
 * entry result.  The expression remains caller-owned.  The result is borrowed
 * from either the scratch or invocation survivor arena and must be consumed
 * before the next execution, explicit release, or program destruction. */
bool cetta_prepared_pure_program_execute_closed_expression_controlled(
    CettaPreparedPureProgram *program, Arena *arena,
    Atom *expression, size_t nursery_budget_bytes,
    CettaPreparedPureInterruptPollFn interrupt_poll,
    void *interrupt_context, Atom **result_out);

/* True when the program's dialect-aware callable classifier finds no
 * suspended computation anywhere in value.  Producer consumers use this to
 * preserve eager element evaluation while allowing the collection tail to
 * remain suspended. */
/* An incomplete inspection grants neither readiness nor permission to run
 * the value as code. COMPLETE is required. */
bool cetta_prepared_pure_program_value_is_fully_evaluated(
    CettaPreparedPureProgram *program, Atom *value, bool *complete);

/* A collected closed execution can return a result owned by the program's
 * invocation survivor arena.  The result remains valid until the next
 * execution, program destruction, or this explicit release.  A caller which
 * publishes the result into another arena must copy or materialize it first. */
/* The arena holding a closed execution's collection survivors, or NULL when
 * no collection ran or a held execution keeps them; it dies with
 * cetta_prepared_pure_program_release_closed_execution. */
Arena *cetta_prepared_pure_program_closed_survivor_arena(
    CettaPreparedPureProgram *program);
void cetta_prepared_pure_program_release_closed_execution(
    CettaPreparedPureProgram *program);

void cetta_prepared_pure_program_free(
    CettaPreparedPureProgram *program);

void cetta_prepared_pure_program_storage_census(const CettaPreparedPureProgram *program, CettaStorageCensus *census);

#endif /* CETTA_PREPARED_PURE_MACHINE_H */
