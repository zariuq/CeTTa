#include "fixpoint.h"
#include "prepared_pure_machine.h"
#include "prepared_pure_native.h"
#include "he_macro_expansion.h"
#include "gc_budget.h"

#include "eval.h"
#include "grounded.h"
#include "petta_semantics.h"
#include "shared_transition.h"
#include "space_type_evidence.h"
#include "stats.h"
#include "symbol.h"
#include "u64_index.h"

#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef enum {
    PREPARED_PURE_LITERAL = 0,
    PREPARED_PURE_ENTRY_ARGUMENT,
    PREPARED_PURE_EVAL_ENTRY_ARGUMENT,
    PREPARED_PURE_SLOT,
    PREPARED_PURE_EVAL_SLOT,
    PREPARED_PURE_BUILD,
    PREPARED_PURE_OBSERVE,
    PREPARED_PURE_REGISTER,
    PREPARED_PURE_INTRINSIC,
    PREPARED_PURE_BIND,
    PREPARED_PURE_IF,
    PREPARED_PURE_CALL,
    /* Choice zero: no answer.  A producer's step lowering makes it a failing
     * step; in a single-answer program it fails the call, as a let whose
     * pattern its value fails. */
    PREPARED_PURE_ZERO,
    /* No answer in a single-answer program: the program declines, and the
     * canonical evaluator answers the call, as it answers HE's Empty. */
    PREPARED_PURE_DECLINE,
    /* An HE constructor with one declared function type over computed
     * parameters (cetta_prepared_pure_he_checked_constructor): its arguments
     * are built as PREPARED_PURE_BUILD's, and the built atom is a value where
     * HE's typing finds the application well typed; elsewhere the program
     * declines, and the canonical evaluator gives HE's type error. */
    PREPARED_PURE_TYPED_BUILD,
} PreparedPureNodeKind;

/* An observation that tests a value against a bind pattern carries the
 * pattern's index under this flag. */
#define PREPARED_PURE_OBSERVE_PATTERN_TEST UINT32_C(0x80000000)
#define PREPARED_PURE_OBSERVE_INERT_VALUE UINT32_C(0x20000000)
#define PREPARED_PURE_OBSERVE_NOT_SPACE UINT32_C(0x10000000)
/* An observation of whether a value is an expression atom, HE's
 * Expression meta-type. */
#define PREPARED_PURE_OBSERVE_ATOM_EXPRESSION UINT32_C(0x40000000)

typedef struct {
    PreparedPureNodeKind kind;
    Atom *atom;
    SymbolId head;
    CettaGsltRegisterInstruction instruction;
    CettaGsltRegisterResultKind result_kind;
    CettaGsltPreparedPureIntrinsicInstruction intrinsic_instruction;
    uint32_t first_child;
    uint32_t child_count;
    uint32_t auxiliary;
    uint32_t first_live_slot;
    uint32_t live_slot_count;
    bool call_arguments_are_values;
    bool tail_position;
    /* A register over typed structural operands: bit i marks operand i as a
     * literal symbol whose only type is %Undefined%.  match_types takes that
     * type as a wildcard, so the operands share a type without a query; the
     * source program token pins the declarations the fact was read from. */
    uint8_t undefined_type_operands;
} PreparedPureNode;

typedef struct {
    VarId var;
    uint32_t slot;
    /* A match refines a caller unknown even when its source was captured
     * before this slot existed. Fresh lexical binders do not. */
    bool refinement;
} PreparedPureVarSlot;

typedef struct {
    VarId var;
    uint32_t slot;
    bool prebound;
} PreparedPureBindVar;

typedef struct {
    Atom *pattern;
    uint32_t first_var;
    uint32_t var_count;
    /* A non-variable head over distinct fresh variables: field i binds
     * bind_vars[first_var + i - 1]. */
    bool flat_fresh_fields;
    /* An admitted first-order equality pattern, without cons/list views.
     * Closed subtrees compare literally and cannot add bindings. */
    bool first_order;
    /* Distinct fresh variables only, the head among them: element i binds
     * bind_vars[first_var + i]. */
    bool fresh_tuple;
    /* A source bind whose producer computes first only if its destination
     * evidence holds (prepared_pure_binds_meet_destinations). */
    bool destination_evidence;
} PreparedPureBindPattern;

typedef struct {
    Atom **items;
    size_t len;
} PreparedPureAtomSpan;

typedef struct {
    CettaPreparedPureProgram *program;
} PreparedPureEphemeronAtomMap;

#define PREPARED_PURE_DECLARE_STRONG_ATOM_SLOT(name) Atom **name;
#define PREPARED_PURE_DECLARE_STRONG_ATOM_SPAN(name) PreparedPureAtomSpan name;
#define PREPARED_PURE_DECLARE_LOGICAL_BINDINGS(name) void *name;
#define PREPARED_PURE_DECLARE_OUTCOME_SET(name) void *name;
#define PREPARED_PURE_DECLARE_VARIANT_INSTANCE(name) void *name;
#define PREPARED_PURE_DECLARE_EPHEMERON_ATOM_MAP(name) \
    PreparedPureEphemeronAtomMap name;
typedef struct {
    CETTA_EVAL_GC_FRAME_FIELDS_prepared_pure_machine(
        PREPARED_PURE_DECLARE_STRONG_ATOM_SLOT,
        PREPARED_PURE_DECLARE_STRONG_ATOM_SPAN,
        PREPARED_PURE_DECLARE_LOGICAL_BINDINGS,
        PREPARED_PURE_DECLARE_OUTCOME_SET,
        PREPARED_PURE_DECLARE_VARIANT_INSTANCE,
        PREPARED_PURE_DECLARE_EPHEMERON_ATOM_MAP)
} PreparedPureGcRoots;
#undef PREPARED_PURE_DECLARE_EPHEMERON_ATOM_MAP
#undef PREPARED_PURE_DECLARE_OUTCOME_SET
#undef PREPARED_PURE_DECLARE_VARIANT_INSTANCE
#undef PREPARED_PURE_DECLARE_LOGICAL_BINDINGS
#undef PREPARED_PURE_DECLARE_STRONG_ATOM_SPAN
#undef PREPARED_PURE_DECLARE_STRONG_ATOM_SLOT

/* Executable locals and lowerings belong to a body. Equation matching and
 * source occurrences are separate; an invocation root needs no equation. */
typedef struct {
    uint32_t root;
    uint32_t local_count;
    uint32_t first_step;
    uint32_t step_count;
    uint32_t frame_slot_count;
    uint32_t first_code;
    uint32_t register_count;
    bool tail_only;
    bool register_entry;
} PreparedPureBody;

typedef struct {
    Atom *lhs;
    PreparedPureBody body;
    /* The Space occurrence compiled here; a resumed enumeration names its
     * next untried equation by it. */
    Atom *equation;
    CettaIndex logical_index;
    uint32_t arity;
    uint32_t first_pattern_var;
    uint32_t pattern_var_count;
    uint32_t scalar_guard;
    /* When every argument pattern is a variable, argument i binds the slot
     * argument_slots[first_argument_slot + i]. */
    uint32_t first_argument_slot;
    bool variable_arguments;
    /* Otherwise, when no pattern node is a dialect view form, matching
     * ready arguments runs match_ops[first_match_op, +match_op_count) over
     * match_register_count registers, the first `arity` holding the
     * arguments. */
    bool compiled_match;
    uint32_t first_match_op;
    uint32_t match_op_count;
    uint32_t match_register_count;
    /* The position among those ops of the first bind, or UINT32_MAX:
     * a check failing after it fails after a variable was bound. */
    uint32_t first_bind_op;
    /* A pattern variable occurs more than once.  Its first occurrence binds
     * it; each later one requires an equal value, as the canonical matcher
     * decides a pair of ground values.  Compiled only where every argument
     * is a value when equations are matched. */
    bool repeated_variables;
    /* An answer producer's equation whose body is a value tree or a last
     * call over value trees answers directly.  Any other runs as the step
     * program steps[first_step, +step_count) over frame_slot_count locals:
     * its local_count, then temporaries. */
    /* A body that builds a value around one call -- a constructor whose
     * only call child, not its head, is child `context_hole` -- or
     * PREPARED_PURE_NO_CONTEXT. */
    uint32_t context_hole;
    /* When every other child of that constructor, and every argument of
     * the call, is a literal or a slot, recording the context reads
     * context_reads[first_context_read, +child_count - 1 + call arity) and
     * evaluates nothing; otherwise PREPARED_PURE_NO_CONTEXT. */
    uint32_t first_context_read;
    /* In a keyed group whose first argument's key this equation tests:
     * every op after that test binds a fresh variable to an argument or to
     * a field of the keyed expression. */
    bool binds_after_key;
    /* The body as register code: code[first_code, ...) over
     * register_count registers, its local_count locals first.  A call
     * entering it by its head's SINGLE or KEYED entry has decided its
     * first code_key_ops match ops, which tested the first argument's head
     * and code_key_length.  With code_binds it then binds
     * code_binds[first_bind, +bind_count); otherwise it runs its match ops
     * from code_key_ops on. */
    uint32_t first_bind;
    uint32_t bind_count;
    /* The first bind_field_count binds read fields of arguments, the rest
     * arguments. */
    uint32_t bind_field_count;
    uint32_t code_key_ops;
    uint32_t code_key_length;
    bool code_binds;
    /* The body is `(let PATTERN (decons-atom $x) ...)`, its pattern only
     * variables and $x head argument `decons_guard_argument`: nothing runs
     * before PeTTa's decons-atom reads that argument, so a call whose value
     * there is one decons-atom has no answer for cannot answer from this
     * equation, and selection passes over it (prepared_pure_skip_refuted).
     * PREPARED_PURE_NO_DECONS_GUARD otherwise. */
    uint32_t decons_guard_argument;
} PreparedPureEquation;

typedef enum {
    /* slot <- the value of node */
    PREPARED_PURE_STEP_EVAL = 0,
    /* slot <- each answer of the head applied to the argument slots */
    PREPARED_PURE_STEP_CALL,
    /* The answers of the head applied to the argument slots are this body's
     * answers. */
    PREPARED_PURE_STEP_TAIL,
    /* Bind the pattern against slot; a mismatch leaves no answer. */
    PREPARED_PURE_STEP_MATCH,
    /* True in slot continues, False jumps to target. */
    PREPARED_PURE_STEP_BRANCH,
    PREPARED_PURE_STEP_JUMP,
    /* The value of node is an answer of this body. */
    PREPARED_PURE_STEP_RETURN,
    /* No answer. */
    PREPARED_PURE_STEP_FAIL,
    /* A native invocation over ready operand values. Its tagged return
     * either continues inline or remains an owned producer on the frontier. */
    PREPARED_PURE_STEP_NATIVE,
    /* Match and bind on success; a mismatch jumps to target. */
    PREPARED_PURE_STEP_MATCH_ELSE,
} PreparedPureStepKind;

typedef struct {
    uint8_t kind;
    /* EVAL and RETURN: the node is a value tree, built without the executor. */
    bool value_tree;
    uint32_t node;
    uint32_t slot;
    uint32_t target;
    /* CALL and TAIL: the head index; MATCH: the bind pattern. */
    uint32_t auxiliary;
    /* CALL and TAIL: argument slots step_arguments[first_argument, +arity). */
    uint32_t first_argument;
    uint32_t arity;
    /* CALL: a node for the rest of the equation body once the call's answer
     * is in `slot` -- operands already evaluated are slot reads, the rest is
     * source structure.  It is deoptimization metadata: decoding it gives
     * the source computation the continuation stands for.  NO_TEMPLATE when
     * the lowering could not describe it. */
    uint32_t resume_template;
    /* EVAL and RETURN not over a value tree, in a program with register
     * code: the node lowered to code[first_code, ...) over register_count
     * registers, the step frame's slots first. */
    bool coded;
    uint32_t first_code;
    uint32_t register_count;
} PreparedPureStep;

#define PREPARED_PURE_NO_TEMPLATE UINT32_MAX

typedef enum {
    /* Slot `operand` takes register `source`. */
    PREPARED_PURE_MATCH_OP_BIND = 0,
    /* Register `source` equals the atomic literal. */
    PREPARED_PURE_MATCH_OP_ATOM = 1,
    /* Register `source` is an expression of `length` elements, which load
     * into registers `operand` onward. */
    PREPARED_PURE_MATCH_OP_EXPR = 2,
    /* Register `source` equals the value slot `operand` took earlier. */
    PREPARED_PURE_MATCH_OP_SAME = 3,
} PreparedPureMatchOpKind;

typedef struct {
    Atom *literal;
    uint32_t source;
    uint32_t operand;
    uint32_t length;
    uint8_t kind;
} PreparedPureMatchOp;

enum {
    PREPARED_PURE_MATCH_MAX_REGISTERS = 64u,
    PREPARED_PURE_MATCH_MAX_OPS = 256u,
};

typedef struct {
    Atom *literal;
    uint32_t slot;
    bool from_slot;
} PreparedPureScalarGuardArgument;

typedef struct {
    Atom *head;
    uint32_t first_argument;
    uint32_t argument_count;
    bool expected_truth;
} PreparedPureScalarGuard;

/* The key an equation's pattern tests at one argument position: a symbol
 * (length 0), or an expression of `length` elements headed by a symbol;
 * symbol SYMBOL_ID_NONE when the pattern there tests none. */
typedef struct {
    SymbolId symbol;
    uint32_t length;
    uint32_t equation;
} PreparedPureArgumentKey;

enum { PREPARED_PURE_KEY_MAX_POSITIONS = 4u };

typedef struct {
    uint32_t arity;
    uint32_t equation_count;
    uint64_t universally_constrained_arguments;
    CettaMatchDecision *selector;
    /* A group whose every two equations test different keys at one of
     * the first key_positions arguments:
     * argument_keys[first_key, +equation_count * key_positions), the keys
     * of each equation in turn. Single-position groups are sorted by key.
     * tested_positions marks the positions some equation tests. */
    bool keyed;
    uint32_t first_key;
    uint32_t key_positions;
    uint32_t tested_positions;
} PreparedPureDecisionProgram;

typedef struct {
    SymbolId head;
    uint32_t first_equation;
    uint32_t equation_count;
    uint32_t first_decision;
    uint32_t decision_count;
    bool compiled;
    /* Weak-head matching selects at most one equation, and no body reaches
     * choice: a call that is not deterministic, or choice zero. */
    bool deterministic;
    /* Matching permission is independent of the body's answer multiplicity. */
    bool unique_match;
    /* A type annotation names the head. */
    bool declares_type;
    /* Its equations form one keyed group: decisions[first_decision]. */
    bool keyed;
    /* An HE head with one value-class signature: a call takes typed_arity
     * arguments, value_classes[first_value_class, +typed_arity) are its
     * parameters' classes and range_class its range's.  checks_arguments
     * when some parameter's class is not %Undefined%; checks_return when
     * some body is not shown to be of the range's class, whose value a call
     * then checks when it returns. */
    bool typed;
    bool checks_arguments;
    bool checks_return;
    uint8_t range_class;
    /* Where range_class is PREPARED_PURE_VALUE_PARAMETER: the parameter
     * whose argument's class the answer has. */
    uint32_t range_parameter;
    /* Some position is PREPARED_PURE_VALUE_STRUCTURAL, and the head's
     * trusted version keeps its calls to itself typed. */
    bool self_trusted;
    /* An HE head with a structural position: every call checks each such
     * argument at its formal by HE's typing, and a structural range, kept
     * in range_formal, is checked where the head's activation returns. */
    bool he_structural;
    Atom *range_formal;
    /* A PeTTa head with a trusted version and a closed structural range:
     * that range, which the version proves of every answer. */
    Atom *petta_range;
    /* An untyped HE head of one arity: its parameters' and its answer's
     * typings inferred over the program (prepared_pure_infer_untyped),
     * inferred_sets[first_inferred, +inferred_arity] with the answer's
     * last; UINT32_MAX for none. */
    uint32_t first_inferred;
    uint32_t inferred_arity;
    /* Every return position of the head's equations gives a value HE's
     * check at range_formal passes (prepared_pure_he_range_shown), so no
     * activation owes that check. */
    bool range_shown;
    /* Some return position is a tail call that shows an open range only
     * by meeting the callee's range with the activation's instance, and
     * that meet is not implied by the call's checks
     * (prepared_pure_returns_unmet_call), or the implied ones mix builds
     * over a parameter with fields of it: every activation computes that
     * instance. */
    bool range_meets_tail;
    /* The structural positions whose formals share a variable with an open
     * range_formal, as bits: a call's range instance types each of these
     * arguments once (prepared_pure_he_range_instance), which is their
     * check. */
    uint64_t instance_formals;
    uint32_t typed_arity;
    uint32_t first_value_class;
    /* A fold its two equations spell (prepared_pure_recognize_fold):
     * (= (g nil) base) and (= (g (cons .. $r ..)) (op e (g $r))), e a field
     * (fold_item) or an integer (fold_literal); fold_op 0 for none. */
    uint8_t fold_op;
    uint8_t fold_cons_len;
    uint8_t fold_rest;
    uint8_t fold_item;
    SymbolId fold_nil;
    SymbolId fold_cons;
    int64_t fold_base;
    int64_t fold_literal;
    /* PeTTa's ai profile: the fold's formal is a sealed-closed list or
     * Peano sort (prepared_pure_fold_sealed), so a ground argument reaching
     * the fold is a spine of the sort's cells and the walk reads each
     * expression as a cell by position, up to fold_max_index, without the
     * cell test (SealedSorts.sealed_list_drop, sealed_nat_drop). */
    bool fold_sealed;
    uint8_t fold_max_index;
} PreparedPureHead;

typedef struct {
    SymbolId head;
    uint32_t arity;
    bool callable;
    bool occupied;
} PreparedPureCallableCacheEntry;

typedef struct {
    uint32_t node;
    uint32_t runtime_head_index;
    uint32_t local_base;
    uint32_t value_base;
    uint32_t child_index;
    uint32_t saved_slot_len;
    uint64_t ready_arguments;
    uint32_t demanded_argument;
    uint32_t memo_index;
    /* The contexts this call recorded, the top ones of the context stack:
     * its value is built into them when it answers. */
    uint32_t context_count;
    uint8_t state;
} PreparedPureFrame;

/* A value recording a context reads: `literal`, or the local `slot` of the
 * equation's matched locals when literal is NULL. */
typedef struct {
    Atom *literal;
    uint32_t slot;
} PreparedPureContextRead;

/* A recorded context: the constructor node whose child `hole` awaits the
 * value of a call.  Its other children's values lie on the value stack,
 * below the recording frame's working values. */
typedef struct {
    uint32_t node;
    uint32_t hole;
} PreparedPureContext;

/* Register code for a closed eager program.  Each equation body, and the
 * program's root, is lowered to a flat sequence of instructions over its
 * activation's registers: the body's locals first, then one register for
 * each value computed on the way.  An operand is a register, or a literal
 * when PREPARED_PURE_CODE_LITERAL is set.  Operands are computed left to
 * right, a condition before its branch and a bound value before its
 * pattern, as the node executor computes them, and each instruction
 * performs the operation of its node's frame on the same values. */
typedef enum {
    /* destination <- operand */
    PREPARED_PURE_CODE_MOVE = 0,
    /* destination <- the operation of node `auxiliary` on the operands */
    PREPARED_PURE_CODE_BUILD,
    /* BUILD where the dialect's constructor builds the expression itself. */
    PREPARED_PURE_CODE_BUILD_EXPRESSION,
    PREPARED_PURE_CODE_REGISTER,
    /* A bounded register-only tree over already-ready locals/literals.
     * Its operand list names every local read, for ordinary liveness. */
    PREPARED_PURE_CODE_SCALAR_TREE,
    PREPARED_PURE_CODE_INTRINSIC,
    PREPARED_PURE_CODE_OBSERVE,
    /* A true operand continues; a false one continues at `target`. */
    PREPARED_PURE_CODE_BRANCH,
    /* BRANCH on the value of register node `auxiliary` on the operands. */
    PREPARED_PURE_CODE_BRANCH_REGISTER,
    PREPARED_PURE_CODE_JUMP,
    /* Bind pattern `auxiliary` against the operand. */
    PREPARED_PURE_CODE_MATCH,
    /* MATCH, where an operand the pattern does not match continues at
     * `target`. */
    PREPARED_PURE_CODE_MATCH_ELSE,
    /* Bind fresh-pair pattern `auxiliary` against what decons-atom node
     * `target` answers for the operand, its two parts met directly where
     * the pair they make is an ordinary expression. */
    PREPARED_PURE_CODE_DECONS_MATCH,
    /* destination <- head `auxiliary` applied to the operands */
    PREPARED_PURE_CODE_CALL,
    /* Head `auxiliary` applied to the operands answers for this body. */
    PREPARED_PURE_CODE_TAIL_CALL,
    /* The operand answers for this body. */
    PREPARED_PURE_CODE_RETURN,
    /* No answer here: the program declines. */
    PREPARED_PURE_CODE_DECLINE,
    PREPARED_PURE_CODE_FAIL,
} PreparedPureCodeKind;

#define PREPARED_PURE_CODE_LITERAL UINT32_C(0x80000000)
#define PREPARED_PURE_SCALAR_LITERAL UINT32_C(0x80000000)
#define PREPARED_PURE_SCALAR_LOCAL UINT32_C(0x40000000)

typedef struct {
    uint8_t kind;
    uint32_t destination;
    uint32_t auxiliary;
    uint32_t first_operand;
    uint32_t operand_count;
    /* BRANCH and BRANCH_REGISTER: where a false condition continues;
     * MATCH_ELSE: where a mismatch continues; JUMP: where it goes;
     * BUILD_EXPRESSION: its head, code_heads[target];
     * SCALAR_TREE: its first compact instruction, scalar_code[target]. */
    uint32_t target;
    /* CALL and TAIL_CALL: the registers the body reads after the call
     * returns, code_live[first_live, +live_count); none after a tail call. */
    uint32_t first_live;
    uint32_t live_count;
    /* A value instruction in tail position: its value answers for the
     * body, as a RETURN of it would, and no register takes it. */
    bool returns;
    /* CALL and TAIL_CALL: the kind of its head's entry when the call has
     * the entry's arity, GENERAL otherwise (PreparedPureCodeEntryKind). */
    uint8_t entry;
    /* SCALAR_TREE only: bounded compact register instruction count. */
    uint8_t scalar_count;
    /* CALL and TAIL_CALL into a head with structural positions: the
     * argument positions (bits 0..7) whose structural check what the caller
     * already knows decides (prepared_pure_discharged_arguments). */
    uint8_t discharged;
    /* CALL and TAIL_CALL: compilation knows every argument's class passes
     * the callee's typed argument check (prepared_pure_typed_arguments_known),
     * so the run skips it. */
    bool typed_arguments_known;
    /* CALL and TAIL_CALL: compilation decides the callee's structural
     * argument check (prepared_pure_structural_arguments_known), so the run
     * skips it. */
    bool structural_arguments_known;
} PreparedPureCode;

/* An activation of register code: its next instruction, and its registers
 * program->slots[base, +register_count of its body). */
typedef struct {
    uint32_t pc;
    uint32_t base;
    /* The head whose body runs, or UINT32_MAX for the root. */
    uint32_t head;
    /* The class its value must have when it returns, or
     * PREPARED_PURE_VALUE_UNDEFINED: the range of a head that checks its
     * value at return (PreparedPureHead.checks_return), kept through the
     * tail calls that re-enter in its place. */
    uint8_t return_class;
    /* The HE head whose structural range its value must have when it
     * returns, or UINT32_MAX, kept through tail calls as return_class is. */
    uint32_t return_head;
    /* The type an HE activation owes, NULL for none: its head's range,
     * an open one read under the call's argument typings and met at a tail
     * call with the type its caller owed.  It is checked at return where
     * return_head is set; a tail call meets it in any case. */
    Atom *expected;
    /* The program->witness_marks slot above whose mark this frame's
     * `expected` lives, UINT32_MAX where it owns none. */
    uint32_t witness_slot;
} PreparedPureCodeFrame;

/* How a call of a head enters its equation, decided when the program is
 * lowered, as prepared_pure_direct_entry decides it at each call: SINGLE,
 * its only equation; KEYED, the equation of its keyed group admitting the
 * arguments' keys; GENERAL, the executor's selection. */
typedef enum {
    PREPARED_PURE_CODE_ENTRY_GENERAL = 0,
    PREPARED_PURE_CODE_ENTRY_SINGLE,
    PREPARED_PURE_CODE_ENTRY_KEYED,
} PreparedPureCodeEntryKind;

typedef struct {
    uint8_t kind;
    uint32_t arity;
    /* SINGLE enters the equation in target. KEYED uses the same decision
     * table as node selection. */
    uint32_t target;
    uint32_t decision;
} PreparedPureCodeEntry;

/* A local a call's entry binds: argument `source`, or among an equation's
 * first bind_field_count binds, field `field` of argument `source`. */
typedef struct {
    uint32_t local;
    uint32_t source;
    uint32_t field;
} PreparedPureCodeBind;

#define PREPARED_PURE_NO_CONTEXT UINT32_MAX
enum { PREPARED_PURE_CONTEXT_MAX_CHILDREN = 16u };

#define PREPARED_PURE_RUNTIME_NODE UINT32_MAX
#define PREPARED_PURE_NO_MEMO UINT32_MAX

/* Keep the mutually recursive answer interpreter in one compiler-managed hot
 * text region.  This also isolates its branch layout from unrelated growth in
 * storage-provider translation units. */
#if defined(__GNUC__) || defined(__clang__)
#define PREPARED_PURE_HOT __attribute__((hot))
#define PREPARED_PURE_NOINLINE __attribute__((noinline))
#define PREPARED_PURE_ALWAYS_INLINE inline __attribute__((always_inline))
#else
#define PREPARED_PURE_HOT
#define PREPARED_PURE_NOINLINE
#define PREPARED_PURE_ALWAYS_INLINE inline
#endif

typedef enum {
    PREPARED_PURE_MEMO_EVALUATING = 1,
    PREPARED_PURE_MEMO_VALUE = 2,
    PREPARED_PURE_MEMO_TAIL_PENDING = 3,
} PreparedPureMemoState;

typedef struct {
    Atom *pattern;
    Atom *value;
    uint32_t argument;
} PreparedPurePatternPair;

typedef struct {
    Atom *atom;
    uint32_t value_base;
    uint32_t child_index;
} PreparedPureDynamicFrame;

typedef struct {
    VarId var;
    Atom *syntax;
    size_t bindings;
    size_t held;
} PreparedPureHeldSyntax;

typedef struct {
    PreparedPureVarSlot *bindings;
    size_t len;
    size_t cap;
    uint32_t next_slot;
    PreparedPureHeldSyntax *held;
    size_t held_len;
    size_t held_cap;
    /* Variables a binder bound whose scope has ended: HE and PeTTa keep
     * such a binding for the rest of the body, so a later binder of one is
     * an equality test, which the body leaves to the canonical evaluator. */
    VarId *retired;
    size_t retired_len;
    size_t retired_cap;
    /* Retirements of earlier alternatives, set aside while a later one
     * compiles (prepared_pure_alternatives_next). */
    VarId *aside;
    size_t aside_len;
    size_t aside_cap;
    /* A retirement could not be recorded: no variable binds afresh. */
    bool retire_lost;
} PreparedPureCompileContext;

typedef struct {
    size_t retired;
    size_t aside;
} PreparedPureAlternatives;

/* Whether a symbol heads data at an arity as a run-time head
 * (prepared_pure_bound_head_builds_data): a direct-mapped memo of the
 * judgment, which reads only the program's pinned revision and its fixed
 * views.  State 0 is empty, 1 data, 2 a call. */
enum { PREPARED_PURE_BOUND_HEAD_MEMO = 16u };
typedef struct {
    SymbolId head;
    uint32_t arity;
    uint8_t state;
} PreparedPureBoundHeadMemo;

typedef struct {
    SymbolId head;
    CettaExprLen arity;
} PreparedPureOwnedSource;

struct CettaPreparedPureProgram {
    PreparedPureBoundHeadMemo bound_heads[PREPARED_PURE_BOUND_HEAD_MEMO];
    /* Owners: the creator, and each answer cursor reading the program. */
    uint32_t references;
    /* One empty, bounded worker for synchronous body entries. It holds no
     * program reference, value, authority callback or caller arena. */
    PreparedPureOwnedSource *owned_sources;
    size_t owned_source_len;
    size_t owned_source_cap;
    /* The stamp every owned source was last read owned under. */
    CettaPreparedPureOwnershipStamp owned_stamp;
    bool owned_stamp_valid;
    Space *space;
    /* Unified theory-token + atomic program-clock guard
     * (space_theory_atomic_clock_guard_is_current). */
    SpaceTheoryAtomicClockGuard source_theory;
    SpaceEquationToken equation_projection;
    CettaPreparedPureBooleanValue boolean_value;
    /* Immutable Boolean leaves copied into program-owned storage at compile
     * time. Register and observation instructions reuse them instead of
     * allocating the same scalar on every loop iteration. */
    Atom boolean_atoms[2];
    bool boolean_atoms_ready;
    bool exports_boolean_results;
    CettaPreparedPureConstructValue construct_value;
    CettaPreparedPureConstructsExpression constructs_expression;
    CettaPreparedPureOpaqueValue opaque_value;
    CettaPreparedPureRegisterViewFn register_view;
    CettaPreparedPureExpressionViewFn expression_view;
    CettaPreparedPurePatternViewFn pattern_view;
    CettaGsltPureCallMode call_mode;
    bool total_structural_equality;
    CettaMatchDecisionSemanticIdentity match_decision_semantics;
    /* Nodes before this index hold no bind still awaiting its destination
     * evidence (prepared_pure_binds_meet_destinations). */
    uint32_t checked_bind_nodes;
    bool closed_program;
    bool accepts_open_values;
    bool answer_producer;
    bool compile_result_demand_observed;
    bool compile_shared_view_refused;
    bool compile_answer_gate_refused;
    bool allow_callable_templates;
    PreparedPureBody body;
    uint32_t accumulator_slot;
    uint32_t item_slot;

    /* Closed entry values belong to one invocation, not to the compiled
     * node graph.  Keeping them separate makes a parked cached program
     * root-free and prevents it from retaining pointers into an eval arena. */
    SymbolId entry_head;
    Atom **entry_arguments;
    size_t entry_argument_count;

    PreparedPureNode *nodes;
    size_t node_len;
    size_t node_cap;
    /* Cold metadata only. During compilation an entry is its source view;
     * lowering replaces it with the source adapter's normalized plan.
     * Instructions and live values retain their existing sizes. */
    const void **node_sources;
    size_t node_source_cap;
    size_t projected_sources;
    const void *compiling_source;
    bool caller_plans_complete;
    uint32_t *children;
    size_t child_len;
    size_t child_cap;
    PreparedPureHead *heads;
    size_t head_len;
    size_t head_cap;
    uint32_t *head_buckets;
    size_t head_bucket_cap;
    PreparedPureCallableCacheEntry *callable_buckets;
    size_t callable_bucket_cap;
    size_t callable_bucket_len;
    PreparedPureEquation *equations;
    size_t equation_len;
    size_t equation_cap;
    PreparedPureScalarGuard *scalar_guards;
    size_t scalar_guard_len;
    size_t scalar_guard_cap;
    PreparedPureScalarGuardArgument *scalar_guard_arguments;
    size_t scalar_guard_argument_len;
    size_t scalar_guard_argument_cap;
    /* Parameter classes of typed heads (PreparedPureValueClass). */
    uint8_t *value_classes;
    size_t value_class_len;
    size_t value_class_cap;
    /* Beside each class, the closed formal of a STRUCTURAL one, in the
     * syntax arena; NULL elsewhere. */
    Atom **value_formals;
    size_t value_formal_cap;
    /* The syntax of expanded macro definitions, which the program's nodes
     * read; it lives as long as the program and interns nothing. */
    Arena *syntax_arena;
    uint32_t expansion_depth;
    /* The variables of the definitions being expanded: compile-time
     * metavariables a fold may bind.  Every other variable is opaque. */
    VarId *expansion_vars;
    size_t expansion_var_len;
    size_t expansion_var_cap;
    PreparedPureDecisionProgram *decisions;
    size_t decision_len;
    size_t decision_cap;
    PreparedPureArgumentKey *argument_keys;
    size_t argument_key_len;
    size_t argument_key_cap;
    PreparedPureVarSlot *pattern_vars;
    size_t pattern_var_len;
    size_t pattern_var_cap;
    PreparedPureBindPattern *bind_patterns;
    size_t bind_pattern_len;
    size_t bind_pattern_cap;
    PreparedPureBindVar *bind_vars;
    size_t bind_var_len;
    size_t bind_var_cap;
    uint32_t *live_slots;
    size_t live_slot_len;
    size_t live_slot_cap;
    uint32_t *argument_slots;
    size_t argument_slot_len;
    size_t argument_slot_cap;
    PreparedPureMatchOp *match_ops;
    size_t match_op_len;
    size_t match_op_cap;
    /* Some equation is not tail-only, so its answers resume continuations. */
    bool continuation_steps;
    bool native_tail_returns;
    PreparedPureStep *steps;
    size_t step_len;
    size_t step_cap;
    uint32_t *step_arguments;
    size_t step_argument_len;
    size_t step_argument_cap;

    PreparedPureFrame *frames;
    size_t frame_len;
    size_t frame_cap;
    Atom **frame_atoms;
    size_t frame_atom_cap;
    Atom **values;
    size_t value_len;
    size_t value_cap;
    PreparedPureContext *contexts;
    size_t context_len;
    size_t context_cap;
    PreparedPureContextRead *context_reads;
    size_t context_read_len;
    size_t context_read_cap;
    /* Every equation and the root lowered to register code; the root's
     * registers are its locals, then the entry arguments, then its values. */
    bool code_ready;
    /* Some head checks its value at return (PreparedPureHead.checks_return):
     * the program runs only as register code without an answer cursor,
     * whose frames carry the checks. */
    bool return_checks;
    /* Some head checks a structural argument where another head calls it
     * (PREPARED_PURE_VALUE_STRUCTURAL): its frames know their head, so the
     * program runs only as register code without an answer cursor. */
    bool structural_checks;
    PreparedPureCode *code;
    size_t code_len;
    size_t code_cap;
    uint32_t *code_operands;
    size_t code_operand_len;
    size_t code_operand_cap;
    /* Native-aware code lowers the existing step programme. Its first
     * frame_slot_count registers are those same slots; this cold map retains
     * the source step for each emitted instruction. */
    uint32_t *code_steps;
    size_t code_step_cap;
    /* Triples: operation node, left operand, right operand. Literals refer
     * to existing nodes; this code adds no Atom roots. */
    uint32_t *scalar_code;
    size_t scalar_code_len;
    size_t scalar_code_cap;
    Atom **code_literals;
    size_t code_literal_len;
    size_t code_literal_cap;
    /* The heads of BUILD_EXPRESSION instructions, folded once:
     * code_heads[target]. */
    AtomExprHead *code_heads;
    size_t code_head_len;
    size_t code_head_cap;
    /* One per head: how its calls enter. */
    PreparedPureCodeEntry *code_entries;
    PreparedPureCodeBind *code_binds;
    size_t code_bind_len;
    size_t code_bind_cap;
    uint32_t *code_live;
    size_t code_live_len;
    size_t code_live_cap;
    PreparedPureCodeFrame *code_frames;
    size_t code_frame_len;
    size_t code_frame_cap;
    /* The running activation's call has returned into its destination
     * (a safe point at a return), rather than being about to read its
     * operands (a safe point at a call). */
    bool code_resumed;
    /* The register code as native code (prepared_pure_native.h), once
     * tried: NULL where it is outside the native fragment.  The heads of
     * its scalar guards, which a dialect may come to own. */
    bool native_tried;
    /* The turns (calls and returns) its register code has made beyond each
     * run's first poll, toward a compile (PREPARED_PURE_NATIVE_TIER_TURNS); and
     * whether the root run under way may stop to restart natively, and has. */
    uint64_t interpreted_turns;
    bool native_tier_up_allowed;
    bool native_tier_up;
    PpnImage *native;
    Atom **native_guard_heads;
    size_t native_guard_head_len;
    Atom **slots;
    size_t slot_len;
    size_t slot_cap;
    uint8_t *slot_live;
    size_t slot_live_cap;
    Atom **match_values;
    size_t match_cap;
    Atom **selected_values;
    size_t selected_cap;
    PreparedPurePatternPair *pattern_pairs;
    size_t pattern_pair_len;
    size_t pattern_pair_cap;
    PreparedPureDynamicFrame *dynamic_frames;
    size_t dynamic_frame_len;
    size_t dynamic_frame_cap;
    Atom **dynamic_values;
    size_t dynamic_value_len;
    size_t dynamic_value_cap;

    /* Call-by-need update cells.  Source expressions remain immutable Atoms;
     * this side table supplies the missing indirection/update operation while
     * preserving pointer sharing between every occurrence of a suspension. */
    Atom **memo_keys;
    size_t memo_key_cap;
    Atom **memo_values;
    size_t memo_value_cap;
    uint8_t *memo_states;
    size_t memo_state_cap;
    size_t memo_len;
    uint32_t *memo_buckets;
    size_t memo_bucket_cap;

    /* Translation evidence is consulted only while the immutable node graph
     * is compiled.  Keep it after execution-hot frames, values, slots, and
     * memo state so adding a source observer does not perturb their layout. */
    CettaPreparedPureSourceView source_view;
    bool has_native_calls;

    Arena gc_survivor;
    bool gc_survivor_ready;
    size_t gc_survivor_bytes;
    /* A checked build whose typing its children's known types decide
     * (prepared_pure_static_type): that type, by node, in the syntax arena;
     * its code skips the check. */
    Atom **node_static_types;
    /* Typings inferred for untyped heads (PreparedPureHead.first_inferred). */
    struct PreparedPureTypeSet *inferred_sets;
    size_t inferred_len;
    /* The value the run's latest such build made, and its type, until a
     * collection moves values: where the run answers that value, its
     * typing is kept for it (prepared_pure_keep_result_typing). */
    Atom *built_last;
    Atom *built_last_type;
    /* Whether some HE head owes a structural range. */
    bool he_range_checks;
    /* PeTTa's ai profile: the declarations are functional and rigid in head,
     * so a call whose head's declared result has another head path than the
     * checked type it feeds answers nothing (SealedJudgments.refute_version,
     * refutesGround_of_shape) and is compiled not to run. */
    bool refutes_by_shape;
    /* The instances of HE ranges its activations owe
     * (PreparedPureCodeFrame.expected), kept apart from the collected
     * arena: a frame owning one keeps it above witness_marks[its slot],
     * the marks a stack as the frames are.  They are computed in
     * witness_scratch, emptied after each call that used it. */
    Arena witness;
    Arena witness_scratch;
    ArenaMark witness_base;
    ArenaMark witness_scratch_base;
    ArenaMark *witness_marks;
    uint32_t witness_mark_len;
    size_t witness_mark_cap;
    bool witness_ready;
    /* The survivor arena's size after the last major collection. */
    size_t gc_major_survivor_bytes;
    size_t gc_low_reclaim_growth_bytes;
    /* A failed structural inspection supplies no stable compiler refusal. */
    bool compile_inspection_incomplete;

    /* Cold per-head refresh metadata: kept at the end so execution-hot
     * frames, values, slots, and memo state preserve their cache layout. */
    SpaceReadToken source_atoms;
    CettaCount source_atom_count;
    uint64_t source_module_dep_epoch;
    SymbolId read_heads_inline[16];
    SymbolId *read_heads;
    uint32_t read_head_len;
    uint32_t read_head_cap;
    bool read_heads_complete;
    bool read_depends_on_all_decls;
    SpaceHeadSetStamp head_stamp;

};

enum {
    PREPARED_PURE_MAX_COMPILE_DEPTH = 256u,
    PREPARED_PURE_MAX_HEADS = 4096u,
    PREPARED_PURE_MAX_EQUATIONS = 65536u,
    PREPARED_PURE_MAX_SLOTS = 65536u,
    /* Sparse decision lookup is load-bearing for large generated equation
     * families, while the direct matcher is cheaper for tiny groups. */
    PREPARED_PURE_DECISION_MIN_EQUATIONS = 8u,
    PREPARED_PURE_MAX_SCALAR_GUARD_ARGUMENTS = 16u,
};

#define PREPARED_PURE_NO_SCALAR_GUARD UINT32_MAX
#define PREPARED_PURE_NO_DECONS_GUARD UINT32_MAX

static const PreparedPureBody *prepared_pure_body(
        const CettaPreparedPureProgram *program, uint32_t index) {
    return index < program->equation_len
        ? &program->equations[index].body : NULL;
}

static bool prepared_pure_metatype_name(const Atom *type);

/* Whether `head` with `arity` arguments, a head without equations, is an HE
 * constructor the machine builds with a typing check: exactly one declared
 * type, a function type of that arity whose parameters are no metatype, so
 * that HE computes every argument as the untyped build does, and no type row
 * but that declaration.  The build's check counts typings, and a row on an
 * application, (: (Box 1 "s") T) next to (: Box (-> $t $t R)), counts
 * whatever the arguments, while HE checks them against the constructor's
 * type; such a head is HE's to build.  A row added later advances the
 * declaration revision, so the program is prepared again. */
bool cetta_prepared_pure_he_checked_constructor(Space *space, SymbolId head,
                                                CettaExprLen arity) {
    if (!space || head == SYMBOL_ID_NONE || arity == 0u || arity > 64u ||
        !eval_current_language_id ||
        eval_current_language_id() != CETTA_LANGUAGE_HE ||
        !space_type_rows_only_declare(space, head))
        return false;
    Arena scratch;
    arena_init(&scratch);
    Atom **types = NULL;
    uint32_t count = get_atom_types(space, &scratch,
                                    atom_symbol_id(&scratch, head), &types);
    Atom *type = count == 1u ? types[0] : NULL;
    bool ok = type && type->kind == ATOM_EXPR &&
        type->expr.len == (CettaExprLen)(arity + 2u) &&
        atom_is_symbol_id(type->expr.elems[0], g_builtin_syms.arrow);
    for (CettaExprLen i = 0u; ok && i < arity; i++)
        ok = !prepared_pure_metatype_name(type->expr.elems[i + 1u]);
    free(types);
    arena_free(&scratch);
    return ok;
}

/* Whether HE's typing finds the built application well typed: its
 * operator's declared type admits the arguments' types.  The type stamp
 * store reads the arguments' typings by their addresses. */
static bool prepared_pure_value_typing_nests_undefined(
    CettaPreparedPureProgram *program, Arena *arena, Atom *value);

static bool prepared_pure_typed_build_holds(CettaPreparedPureProgram *program,
                                            Arena *arena, Atom *built) {
    /* Typing a value at run time reads the space's declarations: one
     * observation of the shared space. */
    CETTA_SCOPED_SPACE_OBSERVE(typing, program->space);
    /* A child typed with %Undefined% below its top is HE's to read. */
    for (CettaExprIndex i = 1u; built && built->kind == ATOM_EXPR &&
             i < built->expr.len; i++)
        if (prepared_pure_value_typing_nests_undefined(program, arena,
                                                       built->expr.elems[i]))
            return false;
    int known = space_type_stamps_count(program->space, arena, built);
    if (known >= 0)
        return known > 0;
    Atom **types = NULL;
    uint32_t count = get_atom_types(program->space, arena, built, &types);
    free(types);
    return count > 0u;
}

/* Whether `type` names %Undefined% anywhere. */
static bool prepared_pure_type_names_undefined(const Atom *type) {
    if (!type)
        return false;
    if (type->kind == ATOM_SYMBOL)
        return type->sym_id == g_builtin_syms.undefined_type;
    if (type->kind != ATOM_EXPR)
        return false;
    for (CettaExprIndex i = 0u; i < type->expr.len; i++)
        if (prepared_pure_type_names_undefined(type->expr.elems[i]))
            return true;
    return false;
}

/* Whether one of `value`'s typings names %Undefined% below its top, where
 * HE does not take it as any type but match_types does. */
static bool prepared_pure_value_typing_nests_undefined(
    CettaPreparedPureProgram *program, Arena *arena, Atom *value) {
    if (!value || (value->kind != ATOM_EXPR && value->kind != ATOM_SYMBOL))
        return false;
    Atom *const *held = NULL;
    int count = space_type_stamps_types(program->space, arena, value, &held);
    Atom **types = NULL;
    if (count < 0) {
        count = (int)get_atom_types(program->space, arena, value, &types);
        held = types;
    }
    bool nests = false;
    for (int i = 0; !nests && i < count; i++)
        nests = held[i] && held[i]->kind == ATOM_EXPR &&
            prepared_pure_type_names_undefined(held[i]);
    free(types);
    return nests;
}

/* Whether HE's typing gives `value` a type that matches the closed formal
 * `formal`, as HE's argument check reads it: one of the value's types
 * unifies with the formal (an untyped value's %Undefined% does).  A typing
 * naming %Undefined% below its top is HE's to read. */
/* Whether a type row may type an expression node of `value`: HE checks
 * such a value at a formal by the first typing that unifies, which a row
 * may give, and then checks the node's own application at that instance. */
static bool prepared_pure_value_row_typed(const CettaPreparedPureProgram *program,
                                          Atom *value) {
    return value && value->kind == ATOM_EXPR &&
        !space_type_rows_free_below(program->space, value);
}

static bool prepared_pure_he_value_has_type(
    CettaPreparedPureProgram *program, Arena *arena, Atom *value,
    Atom *formal) {
    /* Typing a value at run time reads the space's declarations: one
     * observation of the shared space. */
    CETTA_SCOPED_SPACE_OBSERVE(typing, program->space);
    if (!value || !formal ||
        prepared_pure_value_typing_nests_undefined(program, arena, value))
        return false;
    /* A typing the store keeps vouches that no node of the value is typed
     * by a row on an expression; any other value is walked. */
    if (space_type_stamps_has_type(program->space, arena, value, formal))
        return true;
    int unifies = space_type_stamps_unifies(program->space, arena, value, formal);
    if (unifies >= 0)
        return unifies > 0;
    if (prepared_pure_value_row_typed(program, value))
        return false;
    Atom **types = NULL;
    uint32_t count = get_atom_types(program->space, arena, value, &types);
    bool found = false;
    for (uint32_t i = 0u; !found && i < count; i++) {
        Bindings bindings;
        bindings_init(&bindings);
        found = types[i] && match_types(types[i], formal, &bindings, arena);
        bindings_free(&bindings);
    }
    free(types);
    return found;
}

/* The program executing on this thread and the arena it runs on, for the
 * type stamp store's arena oracle. */
static _Thread_local const CettaPreparedPureProgram *g_prepared_pure_stamp_program;
static _Thread_local const Arena *g_prepared_pure_stamp_arena;

/* The prepared program's source theory observations (the equations and
 * declarations of its space, of the spaces it reads through, and that
 * space's identity) still hold via SpaceTheoryAtomicClockGuard. */
static inline bool prepared_pure_source_current(
    CettaPreparedPureProgram *program) {
    return space_theory_atomic_clock_guard_is_current(&program->source_theory);
}

static void prepared_pure_note_read_head(CettaPreparedPureProgram *program,
                                         SymbolId head) {
    if (!program || !program->read_heads_complete || head == SYMBOL_ID_NONE)
        return;
    if (program->read_head_len <= 16u) {
        for (uint32_t i = 0u; i < program->read_head_len; i++) {
            if (program->read_heads[i] == head)
                return;
        }
    }
    if (program->read_head_len >= program->read_head_cap) {
        uint32_t next_cap = program->read_head_cap
            ? (program->read_head_cap * 2u) : 16u;
        if (next_cap < program->read_head_len + 1u ||
            next_cap > (uint32_t)(SIZE_MAX / sizeof(*program->read_heads))) {
            program->read_heads_complete = false;
            return;
        }
        SymbolId *grown = NULL;
        if (program->read_heads == program->read_heads_inline) {
            grown = malloc((size_t)next_cap * sizeof(*grown));
            if (grown)
                memcpy(grown, program->read_heads_inline,
                       (size_t)program->read_head_len * sizeof(*grown));
        } else {
            grown = realloc(program->read_heads,
                            (size_t)next_cap * sizeof(*grown));
        }
        if (!grown) {
            program->read_heads_complete = false;
            return;
        }
        program->read_heads = grown;
        program->read_head_cap = next_cap;
    }
    program->read_heads[program->read_head_len++] = head;
}

static int prepared_pure_read_head_compare(const void *left,
                                           const void *right) {
    SymbolId a = *(const SymbolId *)left;
    SymbolId b = *(const SymbolId *)right;
    return (a > b) - (a < b);
}

static bool prepared_pure_reads_head(const CettaPreparedPureProgram *program,
                                     SymbolId head) {
    if (!program || !program->read_heads || program->read_head_len == 0u ||
        head == SYMBOL_ID_NONE)
        return false;
    uint32_t lo = 0u, hi = program->read_head_len;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2u;
        if (program->read_heads[mid] < head)
            lo = mid + 1u;
        else
            hi = mid;
    }
    return lo < program->read_head_len && program->read_heads[lo] == head;
}

static __attribute__((cold, noinline)) void prepared_pure_read_heads_finish(CettaPreparedPureProgram *program) {
    if (!program || !program->read_heads_complete)
        return;
    for (size_t i = 0u; i < program->head_len; i++)
        prepared_pure_note_read_head(program, program->heads[i].head);
    for (size_t i = 0u; i < program->owned_source_len; i++)
        prepared_pure_note_read_head(program, program->owned_sources[i].head);
    if (!program->read_heads_complete || program->read_head_len == 0u)
        return;
    if (program->read_head_len <= 32u) {
        for (uint32_t i = 1u; i < program->read_head_len; i++) {
            SymbolId key = program->read_heads[i];
            uint32_t j = i;
            while (j > 0u && program->read_heads[j - 1u] > key) {
                program->read_heads[j] = program->read_heads[j - 1u];
                j--;
            }
            program->read_heads[j] = key;
        }
    } else {
        qsort(program->read_heads, program->read_head_len,
              sizeof(*program->read_heads), prepared_pure_read_head_compare);
    }
    uint32_t unique = 1u;
    for (uint32_t i = 1u; i < program->read_head_len; i++) {
        if (program->read_heads[i] != program->read_heads[unique - 1u])
            program->read_heads[unique++] = program->read_heads[i];
    }
    program->read_head_len = unique;
    /* Only arm per-head version counters eagerly when this space already has
     * head clocks active; 1-shot programs keep `head_clocks == NULL`. */
    if (program->space && !program->space->overlay_base &&
        program->space->head_clocks != NULL) {
        (void)space_theory_head_set_clock_capture(
            program->space, program->read_heads, program->read_head_len,
            SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_DECLS |
                SPACE_THEORY_ROLE_ALIAS,
            &program->head_stamp);
    }
}

bool cetta_prepared_pure_stamp_arena_epoch(const Atom *atom, uint32_t *arena,
                                           uint64_t *epoch) {
    const Arena *run = g_prepared_pure_stamp_arena;
    const CettaPreparedPureProgram *program = g_prepared_pure_stamp_program;
    if (!atom || !arena || !epoch || !run || !program)
        return false;
    if (atom->arena_id == run->identity) {
        *arena = atom->arena_id;
        *epoch = run->reset_epoch;
        return true;
    }
    if (program->gc_survivor_ready &&
        atom->arena_id == program->gc_survivor.identity) {
        *arena = atom->arena_id;
        *epoch = program->gc_survivor.reset_epoch;
        return true;
    }
    return false;
}

static bool prepared_pure_debug_enabled(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *debug = getenv("CETTA_PREPARED_PURE_DEBUG");
        enabled = debug && debug[0] != '\0' && debug[0] != '0';
    }
    return enabled != 0;
}

/* CETTA_PREPARED_PURE_DEBUG=code also prints each program's register code. */
static bool prepared_pure_code_dump_enabled(void) {
    if (!prepared_pure_debug_enabled())
        return false;
    const char *debug = getenv("CETTA_PREPARED_PURE_DEBUG");
    return debug && strcmp(debug, "code") == 0;
}

static bool prepared_pure_scalar_guard_enabled(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *reference = getenv(
            "CETTA_PREPARED_PURE_SCALAR_GUARD_REFERENCE");
        enabled = !(reference && reference[0] != '\0' &&
                    reference[0] != '0');
    }
    return enabled != 0;
}

/* CETTA_PREPARED_PURE_CODE_REFERENCE runs every program on the node
 * executor, the reference register code is measured against. */
static bool prepared_pure_code_enabled(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *reference = getenv(
            "CETTA_PREPARED_PURE_CODE_REFERENCE");
        enabled = !(reference && reference[0] != '\0' &&
                    reference[0] != '0');
    }
    return enabled != 0;
}

static bool prepared_pure_is_space_node(const Atom *atom, void *context) {
    (void)context;
    return atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_SPACE;
}

/* HE matches a space against a pattern other than a variable by querying the
 * space, wherever a match happens: unify, let, case, an equation's head.  The
 * machine's matchers compare structure, so in HE a value holding a space is
 * matched by the canonical evaluator.  The identity-grounded summary bit
 * proves the absence of a space in O(1). */
static bool prepared_pure_he_value_holds_space(const Atom *value, bool *complete) {
    if (complete)
        *complete = true;
    if (!value || !atom_has_identity_grounded(value) ||
        !eval_current_language_id || eval_current_language_id() != CETTA_LANGUAGE_HE)
        return false;
    bool finished = false;
    bool found = atom_graph_any_checked(value, prepared_pure_is_space_node,
        NULL, NULL, SIZE_MAX, &finished);
    if (complete)
        *complete = finished;
    return !finished || found;
}

/* A frontend refusal can cross result demands only before the compiler
 * inspected that demand. Later lowering and runtime reads need no record. */
static bool prepared_pure_wants_answers(CettaPreparedPureProgram *program) {
    program->compile_result_demand_observed = true;
    return program->answer_producer;
}

static bool prepared_pure_reject(
    CettaPreparedPureProgram *program, const char *reason, Atom *atom) {
    (void)program;
    if (prepared_pure_debug_enabled()) {
        fprintf(stderr, "prepared-pure compile decline: %s", reason);
        if (atom) {
            fputs(" atom=", stderr);
            atom_print(atom, stderr);
        }
        fputc('\n', stderr);
    }
    return false;
}

static bool prepared_pure_runtime_decline(
    const CettaPreparedPureProgram *program, const char *reason,
    const PreparedPureNode *node) {
    (void)program;
    if (prepared_pure_debug_enabled()) {
        fprintf(stderr, "prepared-pure runtime decline: %s\n", reason);
        if (node && node->atom) {
            fputs("prepared-pure declining operation: ", stderr);
            atom_print(node->atom, stderr);
            fputc('\n', stderr);
        }
    }
    return false;
}

static bool prepared_pure_reserve(
    void **items, size_t item_size, size_t *capacity, size_t required) {
    if (required <= *capacity)
        return true;
    size_t next = *capacity ? *capacity : 16u;
    while (next < required) {
        if (next > SIZE_MAX / 2u)
            return false;
        next *= 2u;
    }
    if (item_size != 0u && next > SIZE_MAX / item_size)
        return false;
    void *grown = realloc(*items, item_size * next);
    if (!grown)
        return false;
    *items = grown;
    *capacity = next;
    return true;
}

static size_t prepared_pure_symbol_hash(SymbolId symbol) {
    uint64_t bits = (uint64_t)symbol;
    bits ^= bits >> 33u;
    bits *= UINT64_C(0xff51afd7ed558ccd);
    bits ^= bits >> 33u;
    bits *= UINT64_C(0xc4ceb9fe1a85ec53);
    bits ^= bits >> 33u;
    return (size_t)bits;
}

static size_t prepared_pure_callable_hash(
    SymbolId head, uint32_t arity) {
    uint64_t bits = (uint64_t)prepared_pure_symbol_hash(head);
    bits ^= (uint64_t)arity + UINT64_C(0x9e3779b97f4a7c15) +
            (bits << 6u) + (bits >> 2u);
    bits ^= bits >> 33u;
    bits *= UINT64_C(0xff51afd7ed558ccd);
    bits ^= bits >> 33u;
    return (size_t)bits;
}

static bool prepared_pure_callable_bucket_insert(
    CettaPreparedPureProgram *program,
    PreparedPureCallableCacheEntry entry) {
    if (!program || !entry.occupied || entry.head == SYMBOL_ID_NONE ||
        program->callable_bucket_cap == 0u)
        return false;
    size_t mask = program->callable_bucket_cap - 1u;
    size_t bucket = prepared_pure_callable_hash(
        entry.head, entry.arity) & mask;
    for (size_t probe = 0u;
         probe < program->callable_bucket_cap; probe++) {
        PreparedPureCallableCacheEntry *slot =
            &program->callable_buckets[bucket];
        if (!slot->occupied) {
            *slot = entry;
            program->callable_bucket_len++;
            return true;
        }
        if (slot->head == entry.head && slot->arity == entry.arity) {
            slot->callable = entry.callable;
            return true;
        }
        bucket = (bucket + 1u) & mask;
    }
    return false;
}

static bool prepared_pure_callable_buckets_rebuild(
    CettaPreparedPureProgram *program, size_t required_entries) {
    if (!program || required_entries > SIZE_MAX / 2u)
        return false;
    size_t required_buckets = 16u;
    while (required_buckets < required_entries * 2u) {
        if (required_buckets > SIZE_MAX / 2u)
            return false;
        required_buckets *= 2u;
    }
    if (program->callable_bucket_cap >= required_buckets)
        return true;
    PreparedPureCallableCacheEntry *previous =
        program->callable_buckets;
    size_t previous_cap = program->callable_bucket_cap;
    PreparedPureCallableCacheEntry *grown = calloc(
        required_buckets, sizeof(*grown));
    if (!grown)
        return false;
    program->callable_buckets = grown;
    program->callable_bucket_cap = required_buckets;
    program->callable_bucket_len = 0u;
    for (size_t i = 0u; i < previous_cap; i++) {
        if (previous[i].occupied &&
            !prepared_pure_callable_bucket_insert(
                program, previous[i])) {
            free(previous);
            return false;
        }
    }
    free(previous);
    return true;
}

static bool prepared_pure_callable_cache_lookup(
    const CettaPreparedPureProgram *program, SymbolId head,
    uint32_t arity, bool *callable) {
    if (!program || head == SYMBOL_ID_NONE || !callable ||
        program->callable_bucket_cap == 0u)
        return false;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_CALLABLE_LOOKUP);
    size_t mask = program->callable_bucket_cap - 1u;
    size_t bucket = prepared_pure_callable_hash(head, arity) & mask;
    for (size_t probe = 0u;
         probe < program->callable_bucket_cap; probe++) {
        const PreparedPureCallableCacheEntry *slot =
            &program->callable_buckets[bucket];
        if (!slot->occupied)
            return false;
        if (slot->head == head && slot->arity == arity) {
            *callable = slot->callable;
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_PREPARED_PURE_CALLABLE_HIT);
            return true;
        }
        bucket = (bucket + 1u) & mask;
    }
    return false;
}

static bool prepared_pure_callable_cache_store(
    CettaPreparedPureProgram *program, SymbolId head,
    uint32_t arity, bool callable) {
    if (!program || head == SYMBOL_ID_NONE)
        return false;
    if (program->callable_bucket_cap == 0u ||
        program->callable_bucket_len + 1u >
            program->callable_bucket_cap / 2u) {
        if (!prepared_pure_callable_buckets_rebuild(
                program, program->callable_bucket_len + 1u))
            return false;
    }
    return prepared_pure_callable_bucket_insert(
        program, (PreparedPureCallableCacheEntry){
            .head = head,
            .arity = arity,
            .callable = callable,
            .occupied = true,
        });
}

static bool prepared_pure_head_bucket_insert(
    CettaPreparedPureProgram *program, uint32_t head_index) {
    if (!program || head_index >= program->head_len ||
        program->head_bucket_cap == 0u)
        return false;
    size_t mask = program->head_bucket_cap - 1u;
    size_t bucket = prepared_pure_symbol_hash(
        program->heads[head_index].head) & mask;
    for (size_t probe = 0u; probe < program->head_bucket_cap; probe++) {
        if (program->head_buckets[bucket] == 0u) {
            program->head_buckets[bucket] = head_index + 1u;
            return true;
        }
        bucket = (bucket + 1u) & mask;
    }
    return false;
}

static bool prepared_pure_head_buckets_rebuild(
    CettaPreparedPureProgram *program, size_t required_heads) {
    if (!program || required_heads > UINT32_MAX)
        return false;
    size_t required_buckets = 16u;
    while (required_buckets < required_heads * 2u) {
        if (required_buckets > SIZE_MAX / 2u)
            return false;
        required_buckets *= 2u;
    }
    if (program->head_bucket_cap >= required_buckets)
        return true;
    uint32_t *grown = realloc(
        program->head_buckets,
        sizeof(*program->head_buckets) * required_buckets);
    if (!grown)
        return false;
    program->head_buckets = grown;
    program->head_bucket_cap = required_buckets;
    memset(program->head_buckets, 0,
           sizeof(*program->head_buckets) * program->head_bucket_cap);
    for (uint32_t i = 0u; i < program->head_len; i++) {
        if (!prepared_pure_head_bucket_insert(program, i))
            return false;
    }
    return true;
}

static bool prepared_pure_head_bucket_lookup(
    const CettaPreparedPureProgram *program, SymbolId symbol,
    uint32_t *head_index) {
    if (!program || symbol == SYMBOL_ID_NONE || !head_index ||
        program->head_bucket_cap == 0u)
        return false;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_HEAD_LOOKUP);
    size_t mask = program->head_bucket_cap - 1u;
    size_t bucket = prepared_pure_symbol_hash(symbol) & mask;
    for (size_t probe = 0u; probe < program->head_bucket_cap; probe++) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PREPARED_PURE_HEAD_PROBE);
        uint32_t encoded = program->head_buckets[bucket];
        if (encoded == 0u)
            return false;
        uint32_t index = encoded - 1u;
        if (index < program->head_len &&
            program->heads[index].head == symbol) {
            *head_index = index;
            return true;
        }
        bucket = (bucket + 1u) & mask;
    }
    return false;
}

static size_t prepared_pure_memo_hash(Atom *key) {
    uintptr_t bits = (uintptr_t)key;
    bits ^= bits >> 17u;
    bits *= (uintptr_t)UINT64_C(0xed5ad4bb);
    bits ^= bits >> 11u;
    return (size_t)bits;
}

static bool prepared_pure_memo_insert_bucket(
    CettaPreparedPureProgram *program, uint32_t index) {
    if (!program || index >= program->memo_len ||
        !program->memo_keys[index] || program->memo_bucket_cap == 0u)
        return false;
    size_t mask = program->memo_bucket_cap - 1u;
    size_t bucket = prepared_pure_memo_hash(
        program->memo_keys[index]) & mask;
    for (size_t probe = 0u; probe < program->memo_bucket_cap; probe++) {
        if (program->memo_buckets[bucket] == 0u) {
            program->memo_buckets[bucket] = index + 1u;
            return true;
        }
        bucket = (bucket + 1u) & mask;
    }
    return false;
}

/* Moving collection rewrites the live ephemeron keys, so the pointer index is
 * rebuilt after every generated evacuation/compaction pass. */
static bool prepared_pure_memo_rebuild_buckets(
    CettaPreparedPureProgram *program, size_t required_entries) {
    if (!program || required_entries > UINT32_MAX)
        return false;
    size_t required_buckets = 16u;
    while (required_buckets < required_entries * 2u) {
        if (required_buckets > SIZE_MAX / 2u)
            return false;
        required_buckets *= 2u;
    }
    if (program->memo_bucket_cap < required_buckets) {
        uint32_t *grown = realloc(
            program->memo_buckets,
            sizeof(*program->memo_buckets) * required_buckets);
        if (!grown)
            return false;
        program->memo_buckets = grown;
        program->memo_bucket_cap = required_buckets;
    }
    memset(program->memo_buckets, 0,
           sizeof(*program->memo_buckets) * program->memo_bucket_cap);
    for (uint32_t i = 0u; i < program->memo_len; i++) {
        if (!prepared_pure_memo_insert_bucket(program, i))
            return false;
    }
    return true;
}

static bool prepared_pure_memo_lookup(
    const CettaPreparedPureProgram *program, Atom *key,
    uint32_t *index_out) {
    if (index_out)
        *index_out = PREPARED_PURE_NO_MEMO;
    if (!program || !key || !index_out || program->memo_bucket_cap == 0u)
        return false;
    size_t mask = program->memo_bucket_cap - 1u;
    size_t bucket = prepared_pure_memo_hash(key) & mask;
    for (size_t probe = 0u; probe < program->memo_bucket_cap; probe++) {
        uint32_t encoded = program->memo_buckets[bucket];
        if (encoded == 0u)
            return false;
        uint32_t index = encoded - 1u;
        if (index < program->memo_len &&
            program->memo_keys[index] == key) {
            *index_out = index;
            return true;
        }
        bucket = (bucket + 1u) & mask;
    }
    return false;
}

static bool prepared_pure_memo_begin(
    CettaPreparedPureProgram *program, Atom *key,
    uint32_t *index_out, bool *existing_out) {
    if (index_out)
        *index_out = PREPARED_PURE_NO_MEMO;
    if (existing_out)
        *existing_out = false;
    if (!program || !key || !index_out || !existing_out)
        return false;
    if (prepared_pure_memo_lookup(program, key, index_out)) {
        *existing_out = true;
        return true;
    }
    if (program->memo_len >= UINT32_MAX ||
        !prepared_pure_reserve(
            (void **)&program->memo_keys, sizeof(*program->memo_keys),
            &program->memo_key_cap, program->memo_len + 1u) ||
        !prepared_pure_reserve(
            (void **)&program->memo_values, sizeof(*program->memo_values),
            &program->memo_value_cap, program->memo_len + 1u) ||
        !prepared_pure_reserve(
            (void **)&program->memo_states, sizeof(*program->memo_states),
            &program->memo_state_cap, program->memo_len + 1u))
        return false;
    if (program->memo_bucket_cap == 0u ||
        (program->memo_len + 1u) * 10u >=
            program->memo_bucket_cap * 7u) {
        if (!prepared_pure_memo_rebuild_buckets(
                program, program->memo_len + 1u))
            return false;
    }
    uint32_t index = (uint32_t)program->memo_len++;
    program->memo_keys[index] = key;
    program->memo_values[index] = NULL;
    program->memo_states[index] = PREPARED_PURE_MEMO_EVALUATING;
    if (!prepared_pure_memo_insert_bucket(program, index)) {
        program->memo_len--;
        return false;
    }
    *index_out = index;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_CALL_THUNK_MEMO_STORE);
    return true;
}

static bool prepared_pure_memo_complete(
    CettaPreparedPureProgram *program,
    const PreparedPureFrame *frame, Atom *value) {
    if (!program || !frame || !value)
        return false;
    if (frame->memo_index == PREPARED_PURE_NO_MEMO)
        return true;
    if (frame->memo_index >= program->memo_len ||
        program->memo_states[frame->memo_index] !=
            PREPARED_PURE_MEMO_EVALUATING)
        return false;
    program->memo_values[frame->memo_index] = value;
    program->memo_states[frame->memo_index] = PREPARED_PURE_MEMO_VALUE;
    return true;
}

static bool prepared_pure_memo_defer_tail(
    CettaPreparedPureProgram *program,
    const PreparedPureFrame *frame) {
    if (!program || !frame)
        return false;
    if (frame->memo_index == PREPARED_PURE_NO_MEMO)
        return true;
    if (frame->memo_index >= program->memo_len ||
        program->memo_states[frame->memo_index] !=
            PREPARED_PURE_MEMO_EVALUATING ||
        program->memo_values[frame->memo_index] != NULL)
        return false;
    program->memo_states[frame->memo_index] =
        PREPARED_PURE_MEMO_TAIL_PENDING;
    return true;
}

static bool prepared_pure_memo_complete_deferred(
    CettaPreparedPureProgram *program, Atom *value) {
    if (!program || !value)
        return false;
    for (size_t i = 0u; i < program->memo_len; i++) {
        if (program->memo_states[i] !=
            PREPARED_PURE_MEMO_TAIL_PENDING)
            continue;
        if (program->memo_values[i] != NULL)
            return false;
        program->memo_values[i] = value;
        program->memo_states[i] = PREPARED_PURE_MEMO_VALUE;
    }
    return true;
}

static void prepared_pure_memo_clear(
    CettaPreparedPureProgram *program) {
    if (!program || program->memo_len == 0u)
        return;
    memset(program->memo_keys, 0,
           sizeof(*program->memo_keys) * program->memo_len);
    memset(program->memo_values, 0,
           sizeof(*program->memo_values) * program->memo_len);
    memset(program->memo_states, 0,
           sizeof(*program->memo_states) * program->memo_len);
    program->memo_len = 0u;
    if (program->memo_buckets && program->memo_bucket_cap > 0u)
        memset(program->memo_buckets, 0,
               sizeof(*program->memo_buckets) *
                   program->memo_bucket_cap);
}

static size_t prepared_pure_saturating_add(size_t left, size_t right) {
    return left > SIZE_MAX - right ? SIZE_MAX : left + right;
}

static size_t prepared_pure_arena_bytes_above(
    const Arena *arena, ArenaMark anchor) {
    size_t live = arena_accounted_live_bytes(arena);
    size_t base = arena_mark_accounted_live_bytes(anchor);
    return live >= base ? live - base : 0u;
}

/* A deep continuation may have many roots pointing to the same small
 * graph. Charge the scanned register/frame inventory as well as survivors,
 * without traversing it merely to decide whether to collect. */
static size_t prepared_pure_gc_root_scan_bytes(
    const CettaPreparedPureProgram *program) {
    size_t pointers = cetta_gc_budget_add(program->slot_len, program->value_len);
    pointers = cetta_gc_budget_add(pointers, program->frame_len);
    pointers = cetta_gc_budget_add(pointers,
        cetta_gc_budget_product(program->memo_len, 2u));
    size_t bytes = cetta_gc_budget_product(pointers, sizeof(Atom *));
    bytes = cetta_gc_budget_add(bytes,
        cetta_gc_budget_product(program->code_frame_len, sizeof(PreparedPureCodeFrame)));
    bytes = cetta_gc_budget_add(bytes,
        cetta_gc_budget_product(program->frame_len, sizeof(PreparedPureFrame)));
    return cetta_gc_budget_add(bytes,
        cetta_gc_budget_product(program->memo_bucket_cap, sizeof(uint32_t)));
}

static size_t prepared_pure_gc_trigger_bytes(
    CettaPreparedPureProgram *program, const Arena *arena,
    ArenaMark anchor, size_t nursery_budget_bytes) {
    if (!program || !arena || nursery_budget_bytes == 0u)
        return SIZE_MAX;
    size_t retained = cetta_gc_budget_add(program->gc_survivor_bytes,
        prepared_pure_gc_root_scan_bytes(program));
    size_t fresh_threshold = cetta_gc_collection_budget(nursery_budget_bytes, retained);
    fresh_threshold = prepared_pure_saturating_add(
        fresh_threshold, program->gc_low_reclaim_growth_bytes);
    return prepared_pure_saturating_add(
        arena_mark_accounted_live_bytes(anchor), fresh_threshold);
}

static bool prepared_pure_mark_node_live_slots(
    CettaPreparedPureProgram *program, uint32_t node_index,
    uint32_t local_base) {
    if (!program || node_index >= program->node_len)
        return false;
    const PreparedPureNode *node = &program->nodes[node_index];
    if (node->first_live_slot > program->live_slot_len ||
        node->live_slot_count >
            program->live_slot_len - node->first_live_slot)
        return false;
    for (uint32_t i = 0u; i < node->live_slot_count; i++) {
        uint32_t relative =
            program->live_slots[node->first_live_slot + i];
        size_t absolute = (size_t)local_base + relative;
        if (absolute >= program->slot_len)
            return false;
        program->slot_live[absolute] = 1u;
    }
    return true;
}

static bool prepared_pure_mark_bind_prebound_slots(
    CettaPreparedPureProgram *program, const PreparedPureNode *node,
    uint32_t local_base) {
    if (!program || !node || node->auxiliary >= program->bind_pattern_len)
        return false;
    const PreparedPureBindPattern *pattern =
        &program->bind_patterns[node->auxiliary];
    if (pattern->first_var > program->bind_var_len ||
        pattern->var_count >
            program->bind_var_len - pattern->first_var)
        return false;
    for (uint32_t i = 0u; i < pattern->var_count; i++) {
        const PreparedPureBindVar *binding =
            &program->bind_vars[pattern->first_var + i];
        if (!binding->prebound)
            continue;
        size_t absolute = (size_t)local_base + binding->slot;
        if (absolute >= program->slot_len)
            return false;
        program->slot_live[absolute] = 1u;
    }
    return true;
}

static bool prepared_pure_mark_frame_live_slots(
    CettaPreparedPureProgram *program,
    const PreparedPureFrame *frame) {
    if (!program || !frame)
        return false;
    if (frame->node == PREPARED_PURE_RUNTIME_NODE)
        return true;
    if (frame->node >= program->node_len)
        return false;
    const PreparedPureNode *node = &program->nodes[frame->node];

    if (node->kind == PREPARED_PURE_LITERAL ||
        node->kind == PREPARED_PURE_ENTRY_ARGUMENT ||
        node->kind == PREPARED_PURE_EVAL_ENTRY_ARGUMENT)
        return true;
    if (node->kind == PREPARED_PURE_SLOT ||
        node->kind == PREPARED_PURE_EVAL_SLOT) {
        return frame->state != 0u ||
               prepared_pure_mark_node_live_slots(
                   program, frame->node, frame->local_base);
    }
    if (node->kind == PREPARED_PURE_BIND) {
        if (frame->state == 0u)
            return prepared_pure_mark_node_live_slots(
                program, frame->node, frame->local_base);
        if (frame->state == 1u) {
            return prepared_pure_mark_bind_prebound_slots(
                       program, node, frame->local_base) &&
                   node->child_count == 2u &&
                   prepared_pure_mark_node_live_slots(
                       program,
                       program->children[node->first_child + 1u],
                       frame->local_base);
        }
        return true;
    }
    if (node->kind == PREPARED_PURE_IF) {
        if (frame->state == 0u)
            return prepared_pure_mark_node_live_slots(
                program, frame->node, frame->local_base);
        if (frame->state == 1u) {
            if (node->child_count != 3u)
                return false;
            return prepared_pure_mark_node_live_slots(
                       program,
                       program->children[node->first_child + 1u],
                       frame->local_base) &&
                   prepared_pure_mark_node_live_slots(
                       program,
                       program->children[node->first_child + 2u],
                       frame->local_base);
        }
        return true;
    }

    if (frame->state == 0u)
        return prepared_pure_mark_node_live_slots(
            program, frame->node, frame->local_base);
    if (frame->state != 1u)
        return true;
    if (frame->child_index >= node->child_count)
        return frame->child_index == node->child_count;
    for (uint32_t i = frame->child_index + 1u;
         i < node->child_count; i++) {
        if (!prepared_pure_mark_node_live_slots(
                program, program->children[node->first_child + i],
                frame->local_base))
            return false;
    }
    return true;
}

/* Compile-time node descriptors determine the exact positional environment
 * roots of every active continuation state.  Clearing the complement before
 * evacuation both trims environments and prevents stale from-space pointers
 * from surviving in slots the machine has proved it will never read again. */
static bool prepared_pure_trim_dead_slots(
    CettaPreparedPureProgram *program) {
    if (!program || !prepared_pure_reserve(
            (void **)&program->slot_live, sizeof(*program->slot_live),
            &program->slot_live_cap, program->slot_len))
        return false;
    if (program->slot_len > 0u)
        memset(program->slot_live, 0, program->slot_len);
    for (size_t i = 0u; i < program->frame_len; i++) {
        if (!prepared_pure_mark_frame_live_slots(
                program, &program->frames[i]))
            return false;
    }
    uint64_t live = 0u;
    uint64_t trimmed = 0u;
    for (size_t i = 0u; i < program->slot_len; i++) {
        if (program->slot_live[i]) {
            if (program->slots[i])
                live++;
        } else {
            /* An unwritten temporary has no value to inspect. The body
             * writes it before use, but a collection may precede that
             * write. Clear every dead register without reading its bits. */
            program->slots[i] = NULL;
            trimmed++;
        }
    }
    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_CALL_GC_DEAD_SLOTS,
        trimmed);
    cetta_runtime_stats_update_max(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_CALL_GC_LIVE_SLOTS_PEAK,
        live);
    return true;
}

static void prepared_pure_gc_discard_survivor(
    CettaPreparedPureProgram *program) {
    if (!program)
        return;
    program->gc_low_reclaim_growth_bytes = 0u;
    if (!program->gc_survivor_ready)
        return;
    arena_free(&program->gc_survivor);
    memset(&program->gc_survivor, 0, sizeof(program->gc_survivor));
    program->gc_survivor_ready = false;
    program->gc_survivor_bytes = 0u;
    program->gc_major_survivor_bytes = 0u;
}

/* Resolve completed update cells before the generic copier traverses their
 * immutable suspension syntax.  This is graph-update path compression: the
 * copied continuation points directly at the value, so evaluated thunk
 * spines do not survive merely because the source Atom graph was immutable. */
static Atom *prepared_pure_gc_resolve_thunk(
    void *context, Atom *source) {
    CettaPreparedPureProgram *program = context;
    if (!program || !source)
        return NULL;
    for (size_t hop = 0u; hop <= program->memo_len; hop++) {
        uint32_t index = PREPARED_PURE_NO_MEMO;
        if (!prepared_pure_memo_lookup(program, source, &index) ||
            program->memo_states[index] != PREPARED_PURE_MEMO_VALUE)
            return source;
        Atom *next = program->memo_values[index];
        if (!next || next == source)
            return NULL;
        source = next;
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PREPARED_PURE_CALL_THUNK_PATH_COMPRESSION);
    }
    return NULL;
}

/* Trace the update table as an ephemeron map.  Strong frame/register roots
 * are copied first by the generated arm.  A memoized value is copied only
 * when that episode has already forwarded its suspension key; copied values
 * can expose more keys, so the scan continues to a least fixed point.
 * Compaction also rewrites every active frame's memo index atomically with
 * the table, preserving the update-cell invariant across moving collection. */
static bool prepared_pure_gc_visit_thunk_updates(
    AtomDeepCopySession *session, PreparedPureEphemeronAtomMap map) {
    CettaPreparedPureProgram *program = map.program;
    if (!session || !program)
        return false;
    size_t old_len = program->memo_len;
    if (old_len == 0u)
        return true;
    if (old_len > SIZE_MAX / sizeof(uint32_t))
        return false;

    uint8_t *keep = calloc(old_len, sizeof(*keep));
    uint32_t *remap = malloc(old_len * sizeof(*remap));
    if (!keep || !remap) {
        free(remap);
        free(keep);
        return false;
    }
    for (size_t i = 0u; i < old_len; i++)
        remap[i] = PREPARED_PURE_NO_MEMO;

    bool changed;
    do {
        changed = false;
        for (size_t i = 0u; i < old_len; i++) {
            if (keep[i])
                continue;
            Atom *old_key = program->memo_keys[i];
            Atom *new_key = atom_deep_copy_session_forwarded(
                session, old_key);
            if (!new_key)
                continue;

            Atom *new_value = NULL;
            if (program->memo_states[i] == PREPARED_PURE_MEMO_VALUE) {
                Atom *old_value = program->memo_values[i];
                if (!old_value || !(new_value =
                        atom_deep_copy_session_copy(session, old_value))) {
                    free(remap);
                    free(keep);
                    return false;
                }
            } else if ((program->memo_states[i] !=
                            PREPARED_PURE_MEMO_EVALUATING &&
                        program->memo_states[i] !=
                            PREPARED_PURE_MEMO_TAIL_PENDING) ||
                       program->memo_values[i] != NULL) {
                free(remap);
                free(keep);
                return false;
            }
            program->memo_keys[i] = new_key;
            program->memo_values[i] = new_value;
            keep[i] = 1u;
            changed = true;
        }
    } while (changed);

    size_t write = 0u;
    for (size_t read = 0u; read < old_len; read++) {
        if (!keep[read])
            continue;
        remap[read] = (uint32_t)write;
        if (write != read) {
            program->memo_keys[write] = program->memo_keys[read];
            program->memo_values[write] = program->memo_values[read];
            program->memo_states[write] = program->memo_states[read];
        }
        write++;
    }
    for (size_t i = write; i < old_len; i++) {
        program->memo_keys[i] = NULL;
        program->memo_values[i] = NULL;
        program->memo_states[i] = 0u;
    }
    for (size_t i = 0u; i < program->frame_len; i++) {
        uint32_t old_index = program->frames[i].memo_index;
        if (old_index == PREPARED_PURE_NO_MEMO)
            continue;
        if (old_index >= old_len ||
            remap[old_index] == PREPARED_PURE_NO_MEMO) {
            free(remap);
            free(keep);
            return false;
        }
        program->frames[i].memo_index = remap[old_index];
    }
    program->memo_len = write;
    cetta_runtime_stats_update_max(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_CALL_EPHEMERON_LIVE_PEAK,
        (uint64_t)write);
    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_CALL_EPHEMERON_RECLAIMED,
        (uint64_t)(old_len - write));
    free(remap);
    free(keep);
    return true;
}

/* Register code collects only at calls and returns.  A suspended activation
 * reads, after its call returns, the registers its call's continuation
 * reads.  The running activation also reads its call's operands at a call,
 * and at a return the destination its call's value has just been written
 * to.  Every other register is cleared, as prepared_pure_trim_dead_slots
 * clears dead slots. */
static bool prepared_pure_code_trim_dead_registers(
    CettaPreparedPureProgram *program) {
    if (!prepared_pure_reserve(
            (void **)&program->slot_live, sizeof(*program->slot_live),
            &program->slot_live_cap, program->slot_len))
        return false;
    if (program->slot_len > 0u)
        memset(program->slot_live, 0, program->slot_len);
    for (size_t f = 0u; f < program->code_frame_len; f++) {
        const PreparedPureCodeFrame *frame = &program->code_frames[f];
        if (frame->pc == 0u || frame->pc > program->code_len)
            return false;
        const PreparedPureCode *code = &program->code[frame->pc - 1u];
        if (code->kind != PREPARED_PURE_CODE_CALL &&
            code->kind != PREPARED_PURE_CODE_TAIL_CALL)
            return false;
        for (uint32_t i = 0u; i < code->live_count; i++) {
            size_t slot = (size_t)frame->base +
                program->code_live[code->first_live + i];
            if (slot >= program->slot_len)
                return false;
            program->slot_live[slot] = 1u;
        }
        if (f + 1u < program->code_frame_len)
            continue;
        if (program->code_resumed) {
            size_t slot = (size_t)frame->base + code->destination;
            if (code->kind != PREPARED_PURE_CODE_CALL ||
                slot >= program->slot_len)
                return false;
            program->slot_live[slot] = 1u;
            continue;
        }
        const uint32_t *operands =
            &program->code_operands[code->first_operand];
        for (uint32_t i = 0u; i < code->operand_count; i++) {
            if (operands[i] & PREPARED_PURE_CODE_LITERAL)
                continue;
            size_t slot = (size_t)frame->base + operands[i];
            if (slot >= program->slot_len)
                return false;
            program->slot_live[slot] = 1u;
        }
    }
    uint64_t live = 0u;
    uint64_t trimmed = 0u;
    for (size_t i = 0u; i < program->slot_len; i++) {
        if (program->slot_live[i]) {
            if (program->slots[i])
                live++;
        } else {
            /* Dead registers include temporaries not written yet. Never
             * inspect their bits, even to count reclaimed references. */
            program->slots[i] = NULL;
            trimmed++;
        }
    }
    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_CALL_GC_DEAD_SLOTS,
        trimmed);
    cetta_runtime_stats_update_max(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_CALL_GC_LIVE_SLOTS_PEAK,
        live);
    return true;
}

/* The slots or registers the machine will not read again are cleared
 * first, so collection keeps only what the rest of the run reads. */

static __attribute__((noinline, cold)) size_t prepared_pure_gc_input_arenas(
    const CettaPreparedPureAnswerCursor *cursor, const Arena *arena,
    const Arena *survivor, uint32_t *identities, size_t capacity);

static void prepared_pure_gc_collect(
    CettaPreparedPureProgram *program, Arena *arena, ArenaMark anchor,
    const CettaPreparedPureAnswerCursor *cursor) {
    if (!program || !arena)
        return;
    if (!(program->code_frame_len == 0u
              ? prepared_pure_trim_dead_slots(program)
              : prepared_pure_code_trim_dead_registers(program)))
        return;

    size_t before_fresh = prepared_pure_arena_bytes_above(arena, anchor);
    size_t before_survivor = program->gc_survivor_ready
        ? arena_accounted_live_bytes(&program->gc_survivor) : 0u;
    size_t before = prepared_pure_saturating_add(
        before_fresh, before_survivor);

    /* A minor collection copies the nursery into the survivor arena.  An
     * atom is built after its children and never changes, so no atom the
     * survivor arena holds points into the nursery, and the copy session
     * keeps every atom that arena owns and is closed for, without copying
     * it.  A major collection copies everything into a fresh arena, once
     * the survivor arena has doubled since the last one, so dead survivors
     * cost at most as much again as live ones.  A program with update
     * cells collects majors only: its ephemeron pass keeps a cell whose key
     * the strong roots reached, and a kept survivor is not reached by
     * copying. */
    bool minor = program->gc_survivor_ready && program->memo_len == 0u &&
        before_survivor / 2u < program->gc_major_survivor_bytes;
    Arena evacuated;
    Arena *destination = &program->gc_survivor;
    if (!minor) {
        arena_init(&evacuated);
        arena_set_hashcons(&evacuated, NULL);
        arena_set_runtime_kind(
            &evacuated, CETTA_ARENA_RUNTIME_KIND_SURVIVOR);
        destination = &evacuated;
    }
    AtomDeepCopySession *session = atom_deep_copy_session_new(destination);
    if (!session) {
        if (!minor)
            arena_free(&evacuated);
        return;
    }
    /* Only an update cell resolves a copied atom; with none, every atom
     * is copied as it is. */
    if (program->memo_len > 0u)
        atom_deep_copy_session_set_resolver(
            session, prepared_pure_gc_resolve_thunk, program);
    /* The nursery dies with this collection, so without update cells to
     * resolve its atoms record their copies in place (Cheney forwarding). */
    else
        (void)atom_deep_copy_session_forward_region(session, arena, anchor);

    /* Entry storage remains borrowed until this cursor closes or detaches.
     * Copying collection may keep its closed subgraphs without certifying
     * persistent ownership. Update-cell resolution still traverses them. */
    uint32_t loan_arenas[64];
    if (cursor && program->memo_len == 0u) {
        size_t loan_count = prepared_pure_gc_input_arenas(cursor, arena,
            program->gc_survivor_ready ? &program->gc_survivor : NULL,
            loan_arenas, sizeof(loan_arenas) / sizeof(*loan_arenas));
        (void)atom_deep_copy_session_loan_arenas(session, loan_arenas, loan_count);
    }

    PreparedPureGcRoots roots = {
        .values = {program->values, program->value_len},
        .live_slots = {program->slots, program->slot_len},
        .runtime_frames = {program->frame_atoms, program->frame_len},
        .thunk_updates = {program},
    };
    bool copied = true;
#define CETTA_GC_VISIT_STRONG_ATOM_SPAN(SESSION, SPAN, FAIL) do {          \
    PreparedPureAtomSpan prepared_pure_span__ = (SPAN);                   \
    for (size_t prepared_pure_i__ = 0u;                                  \
         prepared_pure_i__ < prepared_pure_span__.len;                   \
         prepared_pure_i__++) {                                          \
        Atom **prepared_pure_slot__ =                                    \
            &prepared_pure_span__.items[prepared_pure_i__];              \
        if (!*prepared_pure_slot__)                                      \
            continue;                                                    \
        Atom *prepared_pure_next__ = atom_deep_copy_session_copy(        \
            (SESSION), *prepared_pure_slot__);                           \
        if (!prepared_pure_next__) { FAIL; }                             \
        *prepared_pure_slot__ = prepared_pure_next__;                    \
    }                                                                    \
} while (0)
#define CETTA_GC_VISIT_EPHEMERON_ATOM_MAP(SESSION, MAP, FAIL) do {         \
    if (!prepared_pure_gc_visit_thunk_updates((SESSION), (MAP))) {        \
        FAIL;                                                             \
    }                                                                     \
} while (0)
    CETTA_EVAL_GC_ARM_prepared_pure_machine(
        session, &roots, goto copy_failed);
    if (!prepared_pure_memo_rebuild_buckets(
            program, program->memo_len))
        goto copy_failed;
    /* The noted build moves with the roots that keep it; a build they do
     * not keep is forgotten. */
    if (program->built_last)
        program->built_last =
            atom_deep_copy_session_settled(session, program->built_last)
                ? program->built_last
                : atom_deep_copy_session_forwarded(session,
                                                   program->built_last);
    goto copy_finished;
copy_failed:
    copied = false;
copy_finished:
#undef CETTA_GC_VISIT_EPHEMERON_ATOM_MAP
#undef CETTA_GC_VISIT_STRONG_ATOM_SPAN
    atom_deep_copy_session_free(session);
    if (!copied) {
        /* A prior root may already point into the new semispace. */
        fputs("fatal: prepared pure-machine evacuation failed\n", stderr);
        abort();
    }

    arena_reset(arena, anchor);
    if (!minor) {
        if (program->gc_survivor_ready)
            arena_free(&program->gc_survivor);
        arena_set_runtime_kind(&evacuated, CETTA_ARENA_RUNTIME_KIND_OTHER);
        program->gc_survivor = evacuated;
        memset(&evacuated, 0, sizeof(evacuated));
        arena_set_runtime_kind(
            &program->gc_survivor, CETTA_ARENA_RUNTIME_KIND_SURVIVOR);
        arena_set_hashcons(&program->gc_survivor, NULL);
        program->gc_survivor_ready = true;
    }
    program->gc_survivor_bytes =
        arena_accounted_live_bytes(&program->gc_survivor);
    if (!minor)
        program->gc_major_survivor_bytes = program->gc_survivor_bytes;

    size_t reclaimed = before > program->gc_survivor_bytes
        ? before - program->gc_survivor_bytes : 0u;
    /* A copying collection that retains at least three quarters of its
     * input is dominated by immutable live structure, not garbage.  Give
     * that live graph one additional survivor-sized growth interval before
     * copying it again.  Reclamation-rich calls retain the ordinary budget,
     * and this evidence is reset with the invocation's survivor arena. */
    program->gc_low_reclaim_growth_bytes =
        before > 0u && reclaimed <= before / 4u
            ? program->gc_survivor_bytes : 0u;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_CALL_GC_COLLECTION);
    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_CALL_GC_EVACUATED_BYTES,
        (uint64_t)program->gc_survivor_bytes);
    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_CALL_GC_RECLAIMED_BYTES,
        (uint64_t)reclaimed);
    cetta_runtime_stats_update_max(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_CALL_GC_SURVIVOR_BYTES_PEAK,
        (uint64_t)program->gc_survivor_bytes);
    (void)reclaimed;
}


static bool prepared_pure_register_program(
    const CettaPreparedPureProgram *program,
    SymbolId head, CettaExprLen arity,
    CettaGsltRegisterResultKind *kind_out,
    CettaGsltRegisterInstruction *instruction_out) {
    /* A register instruction realizes an operation the current dialect
     * defines; one it leaves undefined is data. */
    CettaGsltRegisterResultKind kind;
    CettaGsltRegisterInstruction instruction;
    if (cetta_gslt_register_head_program(
            head, arity, &kind, &instruction, &g_builtin_syms) &&
        (!grounded_op_is_cetta_only(head) || is_grounded_op(head))) {
        if (kind_out)
            *kind_out = kind;
        if (instruction_out)
            *instruction_out = instruction;
        return true;
    }
    if (!program || !program->register_view)
        return false;
    CettaGsltRegisterOperandDiscipline discipline;
    if (!program->register_view(
            head, arity, &kind, &instruction) ||
        (kind != CETTA_GSLT_REGISTER_RESULT_EXACT_INTEGER &&
         kind != CETTA_GSLT_REGISTER_RESULT_BOOLEAN) ||
        !cetta_gslt_register_operand_discipline(
            instruction, &discipline))
        return false;
    (void)discipline;
    if (kind_out)
        *kind_out = kind;
    if (instruction_out)
        *instruction_out = instruction;
    return true;
}

/* A BUILD whose head is bound at run time rather than named: it builds data
 * only when the head's value is data. */
enum {
    PREPARED_PURE_BUILD_DATA_HEAD = 1u,
    /* Substitution into held source preserves its written constructors.
     * In particular, PeTTa's (cons a b) is not interpreted as a list here. */
    PREPARED_PURE_BUILD_SYNTAX = 2u,
};

static Atom *prepared_pure_build_value(
    const CettaPreparedPureProgram *program, Arena *arena,
    const PreparedPureNode *node, Atom **elements, uint32_t count) {
    return node->kind == PREPARED_PURE_BUILD &&
            node->auxiliary == PREPARED_PURE_BUILD_SYNTAX
        ? atom_expr(arena, elements, count)
        : program->construct_value(arena, elements, count);
}

/* A value that heads data and never a call: a number or a string. */
static bool prepared_pure_data_head_value(const Atom *value) {
    return value && value->kind == ATOM_GROUNDED &&
        (value->ground.gkind == GV_INT ||
         value->ground.gkind == GV_FLOAT ||
         value->ground.gkind == GV_BIGINT ||
         value->ground.gkind == GV_RATIONAL ||
         value->ground.gkind == GV_STRING);
}

/* Whether `head` computes an exact integer: a register whose result is one.
 * No equation is headed by a number, so an expression whose head computes
 * one is data over its evaluated fields. */
static bool prepared_pure_integer_head(
    const CettaPreparedPureProgram *program, const Atom *head) {
    CettaGsltRegisterResultKind kind;
    return head && head->kind == ATOM_EXPR && head->expr.len > 0u &&
        head->expr.elems[0]->kind == ATOM_SYMBOL &&
        prepared_pure_register_program(
            program, head->expr.elems[0]->sym_id, head->expr.len - 1u,
            &kind, NULL) &&
        kind == CETTA_GSLT_REGISTER_RESULT_EXACT_INTEGER;
}

bool cetta_prepared_pure_intrinsic_scope_supported(SymbolId head, CettaExprLen arity) {
    uint32_t dialect = 0u;
    if (eval_current_language_id) {
        switch (eval_current_language_id()) {
        case CETTA_LANGUAGE_HE: dialect = CETTA_GSLT_INTRINSIC_DIALECT_HE; break;
        case CETTA_LANGUAGE_PETTA: dialect = CETTA_GSLT_INTRINSIC_DIALECT_PETTA; break;
        case CETTA_LANGUAGE_PRIME: dialect = CETTA_GSLT_INTRINSIC_DIALECT_PRIME; break;
        default: break;
        }
    }
    return cetta_gslt_prepared_intrinsic_scope(
        head, arity, dialect, &g_builtin_syms);
}

bool cetta_prepared_pure_intrinsic_program(
    SymbolId head, CettaExprLen arity,
    CettaGsltPreparedPureIntrinsicInstruction *instruction_out) {
    CettaGsltPreparedPureIntrinsicOperandDiscipline discipline;
    return cetta_prepared_pure_intrinsic_scope_supported(head, arity) &&
        cetta_gslt_prepared_intrinsic_program(
            head, arity, &discipline, instruction_out, &g_builtin_syms) &&
        discipline == CETTA_GSLT_PREPARED_PURE_INTRINSIC_OPERANDS_STRICT_ALL;
}

static bool prepared_pure_builtin_syntax(SymbolId head) {
    return symbol_id_is_builtin(head);
}

static bool prepared_pure_context_lookup(
    const PreparedPureCompileContext *context, VarId var,
    uint32_t *slot_out) {
    if (!context || var_id_is_none(var))
        return false;
    for (size_t i = context->len; i > 0u; i--) {
        if (var_id_eq(context->bindings[i - 1u].var, var)) {
            if (slot_out)
                *slot_out = context->bindings[i - 1u].slot;
            return true;
        }
    }
    return false;
}

static const PreparedPureHeldSyntax *prepared_pure_held_binding(
    const PreparedPureCompileContext *context, VarId var) {
    for (size_t i = context->held_len; i > 0u; i--)
        if (var_id_eq(context->held[i - 1u].var, var))
            return &context->held[i - 1u];
    return NULL;
}

static Atom *prepared_pure_held_syntax(
    const PreparedPureCompileContext *context, VarId var) {
    for (size_t i = context->held_len; i > 0u; i--)
        if (var_id_eq(context->held[i - 1u].var, var))
            return context->held[i - 1u].syntax;
    return NULL;
}

static bool prepared_pure_hold_syntax(
    PreparedPureCompileContext *context, VarId var, Atom *syntax,
    size_t bindings, size_t held) {
    if (!prepared_pure_reserve((void **)&context->held,
            sizeof(*context->held), &context->held_cap, context->held_len + 1u))
        return false;
    context->held[context->held_len++] = (PreparedPureHeldSyntax){var, syntax, bindings, held};
    return true;
}

static bool prepared_pure_context_retired(
    const PreparedPureCompileContext *context, VarId var) {
    for (size_t i = 0u; i < context->retired_len; i++)
        if (var_id_eq(context->retired[i], var))
            return true;
    return false;
}

static void prepared_pure_context_retire(PreparedPureCompileContext *context,
                                         VarId var) {
    if (prepared_pure_context_retired(context, var))
        return;
    if (!prepared_pure_reserve((void **)&context->retired,
                               sizeof(*context->retired),
                               &context->retired_cap,
                               context->retired_len + 1u)) {
        context->retire_lost = true;
        return;
    }
    context->retired[context->retired_len++] = var;
}

/* The end of the scope a binder opened at `saved`: its variables leave the
 * context and stay bound for the rest of the body. */
static void prepared_pure_context_end_scope(PreparedPureCompileContext *context,
                                            size_t saved) {
    for (size_t i = saved; i < context->len; i++)
        prepared_pure_context_retire(context, context->bindings[i].var);
    context->len = saved;
}

/* Alternatives (branches, arms): each compiles under the retirements made
 * before the first, and what follows the last sees every one's. */
static PreparedPureAlternatives prepared_pure_alternatives_begin(
    const PreparedPureCompileContext *context) {
    return (PreparedPureAlternatives){
        .retired = context->retired_len, .aside = context->aside_len};
}

static void prepared_pure_alternatives_next(
    PreparedPureCompileContext *context,
    const PreparedPureAlternatives *alternatives) {
    size_t count = context->retired_len - alternatives->retired;
    if (count == 0u)
        return;
    if (!prepared_pure_reserve((void **)&context->aside,
                               sizeof(*context->aside), &context->aside_cap,
                               context->aside_len + count)) {
        context->retire_lost = true;
        return;
    }
    memcpy(&context->aside[context->aside_len],
           &context->retired[alternatives->retired],
           count * sizeof(*context->aside));
    context->aside_len += count;
    context->retired_len = alternatives->retired;
}

static void prepared_pure_alternatives_end(
    PreparedPureCompileContext *context,
    const PreparedPureAlternatives *alternatives) {
    size_t count = context->aside_len - alternatives->aside;
    for (size_t i = 0u; i < count; i++)
        prepared_pure_context_retire(
            context, context->aside[alternatives->aside + i]);
    context->aside_len = alternatives->aside;
}

static void prepared_pure_context_release(PreparedPureCompileContext *context) {
    free(context->bindings);
    free(context->held);
    free(context->retired);
    free(context->aside);
}

static bool prepared_pure_context_bind(
    PreparedPureCompileContext *context, VarId var,
    bool allow_shadow, uint32_t *slot_out) {
    if (!context || var_id_is_none(var) ||
        context->next_slot >= PREPARED_PURE_MAX_SLOTS ||
        context->retire_lost || prepared_pure_context_retired(context, var))
        return false;
    uint32_t existing = 0u;
    if (!allow_shadow &&
        prepared_pure_context_lookup(context, var, &existing))
        return false;
    if (!prepared_pure_reserve(
            (void **)&context->bindings, sizeof(*context->bindings),
            &context->cap, context->len + 1u))
        return false;
    uint32_t slot = context->next_slot++;
    context->bindings[context->len++] = (PreparedPureVarSlot){
        .var = var,
        .slot = slot,
    };
    if (slot_out)
        *slot_out = slot;
    return true;
}

static bool prepared_pure_bind_var_index(
    const CettaPreparedPureProgram *program,
    uint32_t first_var, uint32_t var_count, VarId var,
    uint32_t *index_out) {
    if (!program || !index_out || var_id_is_none(var) ||
        first_var > program->bind_var_len ||
        var_count > program->bind_var_len - first_var)
        return false;
    for (uint32_t i = 0u; i < var_count; i++) {
        if (var_id_eq(program->bind_vars[first_var + i].var, var)) {
            *index_out = i;
            return true;
        }
    }
    return false;
}

/* Compile a binder pattern into positional slot actions.  A variable already
 * visible at the binder is a rigid reference; the first occurrence of a fresh
 * variable allocates a slot, and later occurrences share that same slot. */
static bool prepared_pure_compile_bind_pattern(
    CettaPreparedPureProgram *program,
    PreparedPureCompileContext *context, Atom *pattern,
    uint32_t *pattern_index_out) {
    if (!program || !context || !pattern || !pattern_index_out ||
        program->bind_pattern_len >= UINT32_MAX ||
        program->bind_var_len >= UINT32_MAX)
        return false;

    const size_t saved_context_len = context->len;
    const uint32_t saved_next_slot = context->next_slot;
    const size_t saved_bind_var_len = program->bind_var_len;
    const uint32_t first_var = (uint32_t)saved_bind_var_len;
    Atom **stack = NULL;
    size_t stack_len = 0u;
    size_t stack_cap = 0u;
    bool ok = prepared_pure_reserve(
        (void **)&stack, sizeof(*stack), &stack_cap, 1u);
    if (ok)
        stack[stack_len++] = pattern;
    /* A list pattern with a rest, [h ... | t], meets a list by its prefix
     * and binds its rest to the list that remains, a value the match builds;
     * the matcher here reads only the atoms it is given, so such a pattern
     * stays with the dialect's own matcher. */
    bool list_rest = false;

    while (ok && stack_len > 0u) {
        Atom *current = stack[--stack_len];
        if (!current) {
            ok = false;
            break;
        }
        if (atom_is_list_rest(current)) {
            list_rest = true;
            ok = false;
            break;
        }
        if (current->kind == ATOM_VAR) {
            if (prepared_pure_held_syntax(context, current->var_id)) {
                ok = false;
                break;
            }
            uint32_t ignored = 0u;
            uint32_t count = (uint32_t)(
                program->bind_var_len - saved_bind_var_len);
            if (prepared_pure_bind_var_index(
                    program, first_var, count,
                    current->var_id, &ignored))
                continue;

            uint32_t slot = 0u;
            bool prebound = prepared_pure_context_lookup(
                context, current->var_id, &slot);
            if (!prebound && !prepared_pure_context_bind(
                    context, current->var_id, false, &slot)) {
                ok = false;
                break;
            }
            if (program->bind_var_len >= UINT32_MAX ||
                !prepared_pure_reserve(
                    (void **)&program->bind_vars,
                    sizeof(*program->bind_vars),
                    &program->bind_var_cap,
                    program->bind_var_len + 1u)) {
                ok = false;
                break;
            }
            program->bind_vars[program->bind_var_len++] =
                (PreparedPureBindVar){
                    .var = current->var_id,
                    .slot = slot,
                    .prebound = prebound,
                };
            continue;
        }
        if (current->kind != ATOM_EXPR || !atom_has_vars(current))
            continue;
        if (!prepared_pure_reserve(
                (void **)&stack, sizeof(*stack), &stack_cap,
                stack_len + current->expr.len)) {
            ok = false;
            break;
        }
        for (CettaExprIndex i = current->expr.len; i > 0u; i--)
            stack[stack_len++] = current->expr.elems[i - 1u];
    }
    free(stack);

    size_t count_size = program->bind_var_len - saved_bind_var_len;
    if (!ok || count_size > UINT32_MAX ||
        !prepared_pure_reserve(
            (void **)&program->bind_patterns,
            sizeof(*program->bind_patterns),
            &program->bind_pattern_cap,
            program->bind_pattern_len + 1u)) {
        context->len = saved_context_len;
        context->next_slot = saved_next_slot;
        program->bind_var_len = saved_bind_var_len;
        return list_rest
            ? prepared_pure_reject(program, "a list pattern with a rest", pattern)
            : false;
    }
    bool flat = pattern->kind == ATOM_EXPR && pattern->expr.len > 0u &&
        pattern->expr.elems[0] &&
        pattern->expr.elems[0]->kind != ATOM_VAR &&
        pattern->expr.elems[0]->kind != ATOM_EXPR &&
        count_size == pattern->expr.len - 1u;
    for (CettaExprIndex i = 1u; flat && i < pattern->expr.len; i++) {
        const PreparedPureBindVar *binding =
            &program->bind_vars[first_var + i - 1u];
        flat = pattern->expr.elems[i] &&
            pattern->expr.elems[i]->kind == ATOM_VAR &&
            var_id_eq(binding->var, pattern->expr.elems[i]->var_id) &&
            !binding->prebound;
    }
    bool fresh_tuple = pattern->kind == ATOM_EXPR &&
        pattern->expr.len > 0u && count_size == pattern->expr.len;
    for (CettaExprIndex i = 0u; fresh_tuple && i < pattern->expr.len; i++) {
        const PreparedPureBindVar *binding = &program->bind_vars[first_var + i];
        fresh_tuple = pattern->expr.elems[i] &&
            pattern->expr.elems[i]->kind == ATOM_VAR &&
            var_id_eq(binding->var, pattern->expr.elems[i]->var_id) &&
            !binding->prebound;
    }
    *pattern_index_out = (uint32_t)program->bind_pattern_len;
    program->bind_patterns[program->bind_pattern_len++] =
        (PreparedPureBindPattern){
            .pattern = pattern,
            .first_var = first_var,
            .var_count = (uint32_t)count_size,
            .flat_fresh_fields = flat,
            .fresh_tuple = fresh_tuple,
        };
    return true;
}

static bool prepared_pure_append_node_live_slot(
    CettaPreparedPureProgram *program, size_t first, uint32_t slot) {
    if (!program || first > program->live_slot_len)
        return false;
    for (size_t i = first; i < program->live_slot_len; i++) {
        if (program->live_slots[i] == slot)
            return true;
    }
    if (program->live_slot_len >= UINT32_MAX ||
        !prepared_pure_reserve(
            (void **)&program->live_slots,
            sizeof(*program->live_slots), &program->live_slot_cap,
            program->live_slot_len + 1u))
        return false;
    program->live_slots[program->live_slot_len++] = slot;
    return true;
}

static bool prepared_pure_add_node(
    CettaPreparedPureProgram *program, PreparedPureNode node,
    const uint32_t *children, uint32_t child_count,
    uint32_t *node_out) {
    if (!program || !node_out ||
        program->node_len >= UINT32_MAX ||
        program->child_len > UINT32_MAX - child_count)
        return false;
    if (node.kind == PREPARED_PURE_LITERAL) {
        bool complete = true;
        if (prepared_pure_he_value_holds_space(node.atom, &complete)) {
            if (!complete) {
                program->compile_inspection_incomplete = true;
                return false;
            }
            return prepared_pure_reject(
                program, "a literal holds a space, which HE matches by query", node.atom);
        }
    }
    if (!prepared_pure_reserve(
            (void **)&program->children, sizeof(*program->children),
            &program->child_cap, program->child_len + child_count) ||
        !prepared_pure_reserve(
            (void **)&program->nodes, sizeof(*program->nodes),
            &program->node_cap, program->node_len + 1u))
        return false;
    if (program->answer_producer && program->source_view.project_source &&
        !prepared_pure_reserve((void **)&program->node_sources,
            sizeof(*program->node_sources), &program->node_source_cap, program->node_len + 1u))
        return false;

    size_t first_live = program->live_slot_len;
    bool live_ok = true;
    if (node.kind == PREPARED_PURE_SLOT ||
        node.kind == PREPARED_PURE_EVAL_SLOT) {
        live_ok = prepared_pure_append_node_live_slot(
            program, first_live, node.auxiliary);
    } else if (node.kind == PREPARED_PURE_BIND) {
        if (node.auxiliary >= program->bind_pattern_len) {
            live_ok = false;
        } else {
            const PreparedPureBindPattern *pattern =
                &program->bind_patterns[node.auxiliary];
            if (pattern->first_var > program->bind_var_len ||
                pattern->var_count >
                    program->bind_var_len - pattern->first_var) {
                live_ok = false;
            } else {
                for (uint32_t i = 0u;
                     live_ok && i < pattern->var_count; i++) {
                    const PreparedPureBindVar *binding =
                        &program->bind_vars[pattern->first_var + i];
                    if (binding->prebound)
                        live_ok = prepared_pure_append_node_live_slot(
                            program, first_live, binding->slot);
                }
            }
        }
    }
    for (uint32_t i = 0u; live_ok && i < child_count; i++) {
        if (children[i] >= program->node_len) {
            live_ok = false;
            break;
        }
        const PreparedPureNode *child = &program->nodes[children[i]];
        if (child->first_live_slot > program->live_slot_len ||
            child->live_slot_count >
                program->live_slot_len - child->first_live_slot) {
            live_ok = false;
            break;
        }
        for (uint32_t j = 0u;
             live_ok && j < child->live_slot_count; j++) {
            live_ok = prepared_pure_append_node_live_slot(
                program, first_live,
                program->live_slots[child->first_live_slot + j]);
        }
    }
    size_t live_count = program->live_slot_len - first_live;
    if (!live_ok || first_live > UINT32_MAX || live_count > UINT32_MAX) {
        program->live_slot_len = first_live;
        return false;
    }
    node.first_live_slot = (uint32_t)first_live;
    node.live_slot_count = (uint32_t)live_count;
    node.first_child = (uint32_t)program->child_len;
    node.child_count = child_count;
    if (child_count > 0u)
        memcpy(&program->children[program->child_len], children,
               sizeof(*children) * child_count);
    program->child_len += child_count;
    *node_out = (uint32_t)program->node_len;
    if (program->node_sources)
        program->node_sources[program->node_len] = program->compiling_source;
    program->nodes[program->node_len++] = node;
    program->has_native_calls |= node.kind == PREPARED_PURE_INTRINSIC &&
        node.intrinsic_instruction ==
            CETTA_GSLT_PREPARED_PURE_INTRINSIC_LIBRARY_VALUE_DISPATCH;
    return true;
}

/* The classes of values HE's type cast decides by kind alone.  A parameter
 * or range of class UNDEFINED (%Undefined%) accepts every value; UNKNOWN is
 * only ever a static answer: nothing is known of the value. */
typedef enum {
    PREPARED_PURE_VALUE_UNDEFINED = 0,
    PREPARED_PURE_VALUE_NUMBER,
    PREPARED_PURE_VALUE_STRING,
    PREPARED_PURE_VALUE_BOOL,
    PREPARED_PURE_VALUE_UNKNOWN,
    /* A parameter and the range written as one type variable that no other
     * position names: the argument there has to be a value of some class,
     * and the call's answer has that class. */
    PREPARED_PURE_VALUE_PARAMETER,
    /* A closed type that is no value class nor a metatype's name, as Tree or
     * (List Number), of a PeTTa head with a trusted version: a call from
     * outside the head checks its argument at it once, a call the head makes
     * to itself keeps it by the version, and a range of the kind is the
     * version's to prove. */
    PREPARED_PURE_VALUE_STRUCTURAL,
} PreparedPureValueClass;

/* The class a declared type names, or false when it names none. */
static bool prepared_pure_type_value_class(const Atom *type, uint8_t *out) {
    if (!type || type->kind != ATOM_SYMBOL)
        return false;
    if (type->sym_id == g_builtin_syms.undefined_type) {
        *out = PREPARED_PURE_VALUE_UNDEFINED;
        return true;
    }
    if (type->sym_id == symbol_lookup_cstr(g_symbols, "Number"))
        *out = PREPARED_PURE_VALUE_NUMBER;
    else if (type->sym_id == symbol_lookup_cstr(g_symbols, "String"))
        *out = PREPARED_PURE_VALUE_STRING;
    else if (type->sym_id == symbol_lookup_cstr(g_symbols, "Bool"))
        *out = PREPARED_PURE_VALUE_BOOL;
    else
        return false;
    return true;
}

/* The class of a value, as get_grounded_type names it. */
static PREPARED_PURE_ALWAYS_INLINE uint8_t prepared_pure_value_class(
    const Atom *value) {
    if (!value || value->kind != ATOM_GROUNDED)
        return PREPARED_PURE_VALUE_UNKNOWN;
    switch (value->ground.gkind) {
    case GV_INT:
    case GV_BIGINT:
    case GV_RATIONAL:
    case GV_FLOAT:
        return PREPARED_PURE_VALUE_NUMBER;
    case GV_STRING:
        return PREPARED_PURE_VALUE_STRING;
    case GV_BOOL:
        return PREPARED_PURE_VALUE_BOOL;
    default:
        return PREPARED_PURE_VALUE_UNKNOWN;
    }
}

/* PeTTa's guard at a typed call evaluates get-type, then get-metatype, and a
 * program may extend either.  An authored alternative, or a type annotation
 * of a value subject, can give a value another type answer, which continues
 * the call again, with whatever the classifier does.  A value's class stands
 * for the guard only where neither can, as for the canonical machine's
 * intrinsic guard. */
static bool prepared_pure_petta_intrinsic_type_guard(Space *space) {
    SpaceTheoryView view = space_theory_view_borrow(space);
    return eval_petta_classifier_extended &&
        !eval_petta_classifier_extended(space, g_builtin_syms.get_type) &&
        !eval_petta_classifier_extended(space, g_builtin_syms.get_metatype) &&
        space_theory_view_type_annotations_symbol_only(&view);
}

static bool prepared_pure_type_mentions_var(
    const Atom *type, VarId id, uint32_t depth);

/* Whether position `index` of the arrow `signature` (its range when `index`
 * is `arity`) is a type variable that exactly one bare parameter and the
 * bare range name, and no other position mentions
 * (value_parameter_protocol_at). */
static bool prepared_pure_parameter_range_variable(
    const Atom *signature, CettaExprLen arity, CettaExprLen index) {
    const Atom *type = signature->expr.elems[index + 1u];
    const Atom *range = signature->expr.elems[arity + 1u];
    if (type->kind != ATOM_VAR || range->kind != ATOM_VAR ||
        !var_id_eq(type->var_id, range->var_id))
        return false;
    uint32_t parameters = 0u;
    for (CettaExprLen j = 0u; j < arity; j++) {
        const Atom *position = signature->expr.elems[j + 1u];
        if (position->kind == ATOM_VAR &&
            var_id_eq(position->var_id, range->var_id))
            parameters++;
        else if (prepared_pure_type_mentions_var(position, range->var_id, 0u))
            return false;
    }
    return parameters == 1u;
}

static bool prepared_pure_type_mentions_var(
    const Atom *type, VarId id, uint32_t depth);

/* Whether some variable of `left` occurs in `right`. */
static bool prepared_pure_types_share_var(const Atom *left, const Atom *right,
                                          uint32_t depth) {
    if (left->kind == ATOM_VAR)
        return prepared_pure_type_mentions_var(right, left->var_id, 0u);
    if (left->kind != ATOM_EXPR)
        return false;
    if (depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return true;
    for (CettaExprIndex i = 0u; i < left->expr.len; i++)
        if (prepared_pure_types_share_var(left->expr.elems[i], right,
                                          depth + 1u))
            return true;
    return false;
}

static bool prepared_pure_type_mentions_var(
    const Atom *type, VarId id, uint32_t depth) {
    if (type->kind == ATOM_VAR)
        return var_id_eq(type->var_id, id);
    if (type->kind != ATOM_EXPR)
        return false;
    if (depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return true;
    for (CettaExprIndex i = 0u; i < type->expr.len; i++) {
        if (prepared_pure_type_mentions_var(
                type->expr.elems[i], id, depth + 1u))
            return true;
    }
    return false;
}

/* Whether `head`'s one equation, over distinct variables, answers its
 * parameter `index` as it is given: (= (head ... $x ...) $x). */
static bool prepared_pure_head_answers_parameter(
    Space *space, SymbolId head, CettaExprLen arity, CettaExprLen index) {
    Atom *equation = space_single_linear_equation(space, head);
    if (!equation || equation->kind != ATOM_EXPR || equation->expr.len != 3u)
        return false;
    Atom *lhs = equation->expr.elems[1];
    Atom *rhs = equation->expr.elems[2];
    return lhs->kind == ATOM_EXPR &&
        lhs->expr.len == (CettaExprLen)(arity + 1u) &&
        lhs->expr.elems[index + 1u]->kind == ATOM_VAR &&
        rhs->kind == ATOM_VAR &&
        var_id_eq(rhs->var_id, lhs->expr.elems[index + 1u]->var_id);
}

/* A head's one signature, when it is an arrow of `arity` parameters whose
 * parameters and range all name value classes, or, in HE, type variables
 * the machine needs no type for: classes[0, arity) the parameters',
 * classes[arity] the range's.  HE selects among several
 * function types, and evaluates a head with another type as a tuple too;
 * the machine leaves such a head to the canonical evaluator.  PeTTa 1.0.6
 * checks the same classes where it calls, and answers nothing for a call
 * that fails them, where its guard is the intrinsic one; its typed line
 * checks calls by its own contracts. */
static bool prepared_pure_metatype_name(const Atom *type) {
    return type->kind == ATOM_SYMBOL &&
        (type->sym_id == g_builtin_syms.atom ||
         type->sym_id == g_builtin_syms.symbol ||
         type->sym_id == g_builtin_syms.variable ||
         type->sym_id == g_builtin_syms.expression ||
         type->sym_id == g_builtin_syms.grounded);
}

/* As prepared_pure_value_signature, also giving each STRUCTURAL position's
 * closed formal in FORMALS, copied into KEEP. */
enum { PREPARED_PURE_MAX_VERSION_ARITY = 16u };

/* Whether `type` names %Undefined% anywhere. */
static bool prepared_pure_type_mentions_undefined(const Atom *type,
                                                   uint32_t depth) {
    if (!type || depth > 64u)
        return type != NULL;
    if (type->kind == ATOM_SYMBOL)
        return type->sym_id == g_builtin_syms.undefined_type;
    if (type->kind != ATOM_EXPR)
        return false;
    for (CettaExprIndex i = 0u; i < type->expr.len; i++)
        if (prepared_pure_type_mentions_undefined(type->expr.elems[i],
                                                  depth + 1u))
            return true;
    return false;
}

static bool prepared_pure_value_signature_formals(
    Space *space, SymbolId head, CettaExprLen arity, uint8_t *classes,
    Atom **formals, Arena *keep) {
    if (!space || head == SYMBOL_ID_NONE || arity > 64u ||
        !eval_current_language_id)
        return false;
    CettaLanguageId language = eval_current_language_id();
    if (language != CETTA_LANGUAGE_HE &&
        (language != CETTA_LANGUAGE_PETTA ||
         !eval_current_petta_typed_line || eval_current_petta_typed_line() ||
         !prepared_pure_petta_intrinsic_type_guard(space)))
        return false;
    Atom *head_atom = atom_symbol_canonical(head);
    if (!head_atom)
        return false;
    Arena scratch;
    arena_init_detached(&scratch);
    Atom **types = NULL;
    uint32_t count = eval_get_atom_types_profiled(
        space, &scratch, head_atom, &types);
    bool ok = count == 1u && types && types[0] &&
        types[0]->kind == ATOM_EXPR &&
        types[0]->expr.len == (CettaExprLen)(arity + 2u) &&
        atom_is_symbol_id(types[0]->expr.elems[0], g_builtin_syms.arrow);
    bool structural = false;
    for (CettaExprLen i = 0u; ok && i <= arity; i++) {
        Atom *type = types[0]->expr.elems[i + 1u];
        if (formals)
            formals[i] = NULL;
        /* The variable of one parameter that the range repeats, and no
         * other position names: on a value of a class the argument's type
         * is its class, PeTTa's guard and HE's cast pass once, and the
         * answer has to be of that class, which a call checks where it
         * returns.  HE's head that answers its argument keeps the unchecked
         * rule below, and the range follows its parameter. */
        bool parameter_range = type->kind == ATOM_VAR &&
            prepared_pure_parameter_range_variable(types[0], arity, i);
        if (parameter_range && i < arity &&
            language == CETTA_LANGUAGE_HE &&
            prepared_pure_head_answers_parameter(space, head, arity, i))
            parameter_range = false;
        if (parameter_range && i == arity) {
            parameter_range = false;
            for (CettaExprLen p = 0u; p < arity; p++)
                parameter_range = parameter_range ||
                    classes[p] == PREPARED_PURE_VALUE_PARAMETER;
        }
        if (parameter_range) {
            classes[i] = PREPARED_PURE_VALUE_PARAMETER;
        } else if (type->kind == ATOM_VAR) {
            /* In HE a type variable written once accepts every value, as
             * %Undefined% does, and asks nothing of the answer.  Written in
             * two parameters, it asks their types to agree, which a value's
             * class does not show.  A parameter's variable that is also the
             * range asks the answer to have the argument's type, which the
             * machine shows only where the head answers that argument.
             * PeTTa's guard continues a call once for each type answer of
             * the argument that the variable matches, which a class does
             * not count. */
            classes[i] = PREPARED_PURE_VALUE_UNDEFINED;
            ok = language == CETTA_LANGUAGE_HE;
            for (CettaExprLen j = 0u; ok && i < arity && j <= arity; j++)
                ok = j == i ||
                    !prepared_pure_type_mentions_var(
                        types[0]->expr.elems[j + 1u], type->var_id, 0u) ||
                    (j == arity &&
                     types[0]->expr.elems[j + 1u]->kind == ATOM_VAR &&
                     prepared_pure_head_answers_parameter(
                         space, head, arity, i));
        } else if (!prepared_pure_type_value_class(type, &classes[i])) {
            classes[i] = PREPARED_PURE_VALUE_STRUCTURAL;
            /* HE reads %Undefined% as any type at the top of a formal
             * only; below it the canonical evaluator checks it. */
            if (prepared_pure_type_mentions_undefined(type, 0u)) {
                ok = false;
                break;
            }
            /* HE checks an open formal by unifying an argument's typing
             * with it at each call; PeTTa's trusted version decides an open
             * one below. */
            ok = !prepared_pure_metatype_name(type) &&
                (language == CETTA_LANGUAGE_PETTA ||
                 language == CETTA_LANGUAGE_HE);
            structural = structural || ok;
            if (ok && formals)
                ok = (formals[i] = keep ? atom_deep_copy(keep, type) : type) != NULL;
        }
    }
    /* structuralRun_eq_protocol: a head with a structural formal runs its
     * trusted version where the machine's checks pass.  Its parameters are
     * value classes, structural or unchecked (%Undefined%), and its range is
     * checked and proved by the version.  A type variable beside a structural
     * formal, or a range left unchecked or checked at the return, keeps the
     * head off the machine. */
    for (CettaExprLen i = 0u; ok && structural && i <= arity; i++)
        ok = classes[i] != PREPARED_PURE_VALUE_PARAMETER &&
            (language == CETTA_LANGUAGE_HE || i < arity ||
             classes[i] != PREPARED_PURE_VALUE_UNDEFINED);
    /* Open formals are checked one by one, so they share no variable,
     * whose binding HE would thread from one argument to the next. */
    for (CettaExprLen i = 0u; ok && structural && i < arity; i++) {
        Atom *left = types[0]->expr.elems[i + 1u];
        if (classes[i] != PREPARED_PURE_VALUE_STRUCTURAL || !atom_has_vars(left))
            continue;
        for (CettaExprLen j = i + 1u; ok && j < arity; j++)
            ok = classes[j] != PREPARED_PURE_VALUE_STRUCTURAL ||
                !prepared_pure_types_share_var(
                    left, types[0]->expr.elems[j + 1u], 0u);
    }
    /* HE checks a structural argument at every call and a structural range
     * where each activation returns (prepared_pure_he_value_has_type), so
     * it needs no trusted version. */
    if (ok && structural && language == CETTA_LANGUAGE_PETTA) {
        bool range_proved = false;
        Atom *instances[PREPARED_PURE_MAX_VERSION_ARITY];
        ok = arity <= PREPARED_PURE_MAX_VERSION_ARITY &&
            eval_petta_structural_version &&
            eval_petta_structural_version(space, head, (uint32_t)arity,
                                          &range_proved, instances, &scratch) &&
            range_proved;
        /* A formal with type variables: its version's closed instance, the
         * range read under the instances; or, with variables no other
         * position names, the formal itself, checked at some closed
         * instance. */
        Bindings unifier;
        bindings_init(&unifier);
        for (CettaExprLen i = 0u; ok && i < arity; i++) {
            Atom *formal = types[0]->expr.elems[i + 1u];
            if (classes[i] != PREPARED_PURE_VALUE_STRUCTURAL ||
                !atom_has_vars(formal))
                continue;
            if (instances[i]) {
                ok = match_types(formal, instances[i], &unifier, &scratch);
                if (ok && formals)
                    ok = (formals[i] = atom_deep_copy(keep, instances[i])) != NULL;
                continue;
            }
            for (CettaExprLen j = 0u; ok && j <= arity; j++)
                ok = j == i || !prepared_pure_types_share_var(
                    formal, types[0]->expr.elems[j + 1u], 0u);
        }
        Atom *range = types[0]->expr.elems[arity + 1u];
        if (ok && classes[arity] == PREPARED_PURE_VALUE_STRUCTURAL &&
            atom_has_vars(range)) {
            Atom *instance = bindings_apply_if_vars(&unifier, &scratch, range);
            ok = instance && !atom_has_vars(instance);
            if (ok && formals)
                ok = (formals[arity] = atom_deep_copy(keep, instance)) != NULL;
        }
        bindings_free(&unifier);
    }
    free(types);
    arena_free(&scratch);
    return ok;
}

static bool prepared_pure_value_signature(
    Space *space, SymbolId head, CettaExprLen arity, uint8_t *classes) {
    return prepared_pure_value_signature_formals(space, head, arity, classes,
                                                 NULL, NULL);
}

bool cetta_prepared_pure_call_policy_supported(
    Space *space, SymbolId head, CettaExprLen arity) {
    uint8_t classes[66];
    return space_head_call_untyped(space, head, arity) ||
        prepared_pure_value_signature(space, head, arity, classes);
}

bool cetta_prepared_pure_parameter_range(Space *space, SymbolId head,
                                         CettaExprLen arity,
                                         CettaExprLen *parameter) {
    uint8_t classes[66];
    if (!prepared_pure_value_signature(space, head, arity, classes) ||
        classes[arity] != PREPARED_PURE_VALUE_PARAMETER)
        return false;
    for (CettaExprLen i = 0u; i < arity; i++) {
        if (classes[i] == PREPARED_PURE_VALUE_PARAMETER) {
            if (parameter)
                *parameter = i;
            return true;
        }
    }
    return false;
}

bool cetta_prepared_pure_value_signature(
    Space *space, SymbolId head, CettaExprLen arity, bool *checks_range,
    bool *structural_range) {
    uint8_t classes[66];
    if (!prepared_pure_value_signature(space, head, arity, classes) ||
        classes[arity] == PREPARED_PURE_VALUE_PARAMETER)
        return false;
    if (checks_range)
        *checks_range = classes[arity] != PREPARED_PURE_VALUE_UNDEFINED &&
            classes[arity] != PREPARED_PURE_VALUE_STRUCTURAL;
    if (structural_range)
        *structural_range = classes[arity] == PREPARED_PURE_VALUE_STRUCTURAL;
    return true;
}

/* The policy of calls of head `head_index` with `arity` arguments: untyped,
 * or the head's value-class signature, which the head then records.  The
 * machine evaluates a typed head's arguments as it evaluates an untyped
 * head's; HE then casts each value to its parameter's type, which the call
 * checks (prepared_pure_typed_arguments_accepted). */
static Arena *prepared_pure_syntax_arena(CettaPreparedPureProgram *program);

static bool prepared_pure_head_call_policy(
    CettaPreparedPureProgram *program, uint32_t head_index,
    CettaExprLen arity) {
    PreparedPureHead *head = &program->heads[head_index];
    if (head->typed)
        return head->typed_arity == arity;
    if (space_head_call_untyped(program->space, head->head, arity))
        return true;
    uint8_t classes[66];
    Atom *formals[66];
    Arena *keep = prepared_pure_syntax_arena(program);
    if (prepared_pure_wants_answers(program) ||
        program->call_mode != CETTA_GSLT_PURE_CALL_EAGER || !keep ||
        !prepared_pure_value_signature_formals(
            program->space, head->head, arity, classes, formals, keep) ||
        !prepared_pure_reserve(
            (void **)&program->value_classes,
            sizeof(*program->value_classes), &program->value_class_cap,
            program->value_class_len + arity) ||
        !prepared_pure_reserve(
            (void **)&program->value_formals,
            sizeof(*program->value_formals), &program->value_formal_cap,
            program->value_class_len + arity))
        return false;
    head = &program->heads[head_index];
    head->typed = true;
    head->typed_arity = arity;
    head->first_value_class = (uint32_t)program->value_class_len;
    head->range_class = classes[arity];
    head->range_parameter = 0u;
    head->checks_arguments = false;
    head->self_trusted = false;
    for (CettaExprLen i = 0u; i < arity; i++) {
        program->value_formals[program->value_class_len] = formals[i];
        program->value_classes[program->value_class_len++] = classes[i];
        head->checks_arguments = head->checks_arguments ||
            classes[i] != PREPARED_PURE_VALUE_UNDEFINED;
        if (classes[i] == PREPARED_PURE_VALUE_PARAMETER)
            head->range_parameter = (uint32_t)i;
        head->self_trusted = head->self_trusted ||
            classes[i] == PREPARED_PURE_VALUE_STRUCTURAL;
    }
    head->self_trusted = head->self_trusted ||
        classes[arity] == PREPARED_PURE_VALUE_STRUCTURAL;
    head->he_structural = false;
    head->range_formal = NULL;
    head->petta_range = head->self_trusted &&
            classes[arity] == PREPARED_PURE_VALUE_STRUCTURAL &&
            formals[arity] && !atom_has_vars(formals[arity])
        ? formals[arity] : NULL;
    head->range_shown = false;
    head->range_meets_tail = false;
    if (head->self_trusted && eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_HE) {
        head->self_trusted = false;
        head->petta_range = NULL;
        head->he_structural = true;
        head->range_formal = classes[arity] == PREPARED_PURE_VALUE_STRUCTURAL
            ? formals[arity] : NULL;
        program->he_range_checks = program->he_range_checks ||
            head->range_formal != NULL;
        head->instance_formals = 0u;
        for (CettaExprLen i = 0u; head->range_formal &&
                 atom_has_vars(head->range_formal) && i < arity && i < 64u; i++)
            if (classes[i] == PREPARED_PURE_VALUE_STRUCTURAL &&
                atom_has_vars(formals[i]) &&
                prepared_pure_types_share_var(formals[i], head->range_formal, 0u))
                head->instance_formals |= UINT64_C(1) << i;
        /* An open range read from more arguments than one word names is
         * left to the canonical evaluator. */
        if (head->range_formal && atom_has_vars(head->range_formal) && arity > 64u)
            return false;
    }
    program->structural_checks = program->structural_checks ||
        head->self_trusted || head->he_structural;
    return true;
}

/* HE casts each argument of a typed call to its parameter's type before it
 * chooses an equation.  A value of the parameter's class passes; any other
 * argument leaves the call to the canonical evaluator, which answers it
 * with HE's own value or type error. */
static PREPARED_PURE_ALWAYS_INLINE bool prepared_pure_typed_arguments_accepted(
    const CettaPreparedPureProgram *program, uint32_t head_index,
    Atom *const *arguments, uint32_t arity) {
    const PreparedPureHead *head = &program->heads[head_index];
    if (!head->checks_arguments)
        return true;
    if (arity != head->typed_arity)
        return false;
    const uint8_t *classes = &program->value_classes[head->first_value_class];
    for (uint32_t i = 0u; i < arity; i++) {
        if (classes[i] == PREPARED_PURE_VALUE_UNDEFINED ||
            classes[i] == PREPARED_PURE_VALUE_STRUCTURAL)
            continue;
        uint8_t class = prepared_pure_value_class(arguments[i]);
        if (classes[i] == PREPARED_PURE_VALUE_PARAMETER
                ? class == PREPARED_PURE_VALUE_UNKNOWN
                : class != classes[i])
            return false;
    }
    return true;
}

/* A head's structural parameters (PREPARED_PURE_VALUE_STRUCTURAL) on a call
 * from outside the head: each argument ground and typed once at its formal,
 * which its trusted version enters on.  A call the head makes to itself
 * keeps them by that version (version_eq_protocol). */
static bool prepared_pure_types_share_var(const Atom *left, const Atom *right,
                                          uint32_t depth);

/* The instance of an HE head's open range at a call: each argument at a
 * structural formal sharing a variable with the range has exactly one
 * typing that unifies with the formal (formals share no variable), and the
 * range is read under those unifiers.  NULL where an argument has none or
 * several: the canonical evaluator then answers the call. */
static Atom *prepared_pure_he_range_instance(
    CettaPreparedPureProgram *program, Arena *scratch, uint32_t head_index,
    Atom *const *arguments, uint32_t arity) {
    /* Typing a value at run time reads the space's declarations: one
     * observation of the shared space. */
    CETTA_SCOPED_SPACE_OBSERVE(typing, program->space);
    const PreparedPureHead *head = &program->heads[head_index];
    Atom *range = head->range_formal;
    if (arity != head->typed_arity)
        return NULL;

    /* One argument decides the instance: the store keeps it per typing
     * state. */
    if (head->instance_formals &&
        (head->instance_formals & (head->instance_formals - 1u)) == 0u) {
        uint32_t i = (uint32_t)__builtin_ctzll(head->instance_formals);
        Atom *instance = NULL;
        int kept = i < arity ? space_type_stamps_instance(program->space,
            scratch, arguments[i],
            program->value_formals[head->first_value_class + i], range,
            &instance) : -1;
        if (kept >= 0)
            return kept ? instance : NULL;
    }
    const uint8_t *classes = &program->value_classes[head->first_value_class];
    Atom *const *formals = &program->value_formals[head->first_value_class];
    Bindings unifier;
    bindings_init(&unifier);
    bool ok = true;
    (void)classes;
    for (uint32_t i = 0u; ok && i < arity && i < 64u; i++) {
        Atom *formal = formals[i];
        if (!((head->instance_formals >> i) & 1u))
            continue;
        Atom *const *types = NULL;
        Atom **owned = NULL;
        int count = space_type_stamps_types(program->space, scratch,
                                            arguments[i], &types);
        if (count < 0) {
            /* A value the store keeps no typing for may hold a node a row
             * types as an expression, which is HE's to check. */
            if (prepared_pure_value_row_typed(program, arguments[i])) {
                ok = false;
                break;
            }
            count = (int)get_atom_types(program->space, scratch, arguments[i],
                                        &owned);
            types = owned;
        }
        uint32_t fits = 0u;
        Bindings chosen;
        bindings_init(&chosen);
        for (int t = 0; ok && fits < 2u && t < count; t++) {
            Bindings trial;
            if (!bindings_clone(&trial, &unifier)) {
                ok = false;
                break;
            }
            if (types[t] && match_types(types[t], formal, &trial, scratch) &&
                ++fits == 1u)
                bindings_replace(&chosen, &trial);
            else
                bindings_free(&trial);
        }
        free(owned);
        if (ok && fits == 1u)
            bindings_replace(&unifier, &chosen);
        else {
            bindings_free(&chosen);
            ok = false;
        }
    }
    Atom *instance = ok ? bindings_apply_if_vars(&unifier, scratch, range)
                        : NULL;
    bindings_free(&unifier);
    return instance;
}

/* What an activation owes after a tail call into a head owing `callee`
 * where its caller owed `caller`: the two unified, read on the callee's
 * side.  NULL where they do not unify, a call HE rejects before the
 * callee's body runs. */
static Atom *prepared_pure_he_range_meet(Arena *scratch, Atom *callee,
                                         Atom *caller) {
    if (callee == caller || atom_eq(callee, caller))
        return caller;
    Bindings unifier;
    bindings_init(&unifier);
    Atom *met = match_types(callee, caller, &unifier, scratch)
        ? bindings_apply_if_vars(&unifier, scratch, callee) : NULL;
    bindings_free(&unifier);
    return met;
}

/* A computed instance kept by the frame with witness slot `*slot`
 * (UINT32_MAX: a new one), its earlier instance released. */
static Atom *prepared_pure_witness_keep(CettaPreparedPureProgram *program,
                                        uint32_t *slot, Atom *expected) {
    /* A meet may share parts of the frame's earlier instance. */
    Atom *copy = atom_deep_copy(&program->witness_scratch, expected);
    if (!copy)
        return NULL;
    if (*slot == UINT32_MAX) {
        if (!prepared_pure_reserve(
                (void **)&program->witness_marks,
                sizeof(*program->witness_marks), &program->witness_mark_cap,
                (size_t)program->witness_mark_len + 1u))
            return NULL;
        *slot = program->witness_mark_len++;
        program->witness_marks[*slot] = arena_mark(&program->witness);
    } else
        arena_reset(&program->witness, program->witness_marks[*slot]);
    return atom_deep_copy(&program->witness, copy);
}

static bool prepared_pure_he_value_has_type(
    CettaPreparedPureProgram *program, Arena *arena, Atom *value,
    Atom *formal);

static bool prepared_pure_structural_arguments_accepted(
    CettaPreparedPureProgram *program, Arena *arena, uint32_t head_index,
    Atom *const *arguments, uint32_t arity, bool self_call,
    uint8_t discharged) {
    /* Typing a value at run time reads the space's declarations: one
     * observation of the shared space. */
    CETTA_SCOPED_SPACE_OBSERVE(typing, program->space);
    const PreparedPureHead *head = &program->heads[head_index];
    if (head->he_structural) {
        if (arity != head->typed_arity)
            return false;
        const uint8_t *classes =
            &program->value_classes[head->first_value_class];
        Atom *const *formals =
            &program->value_formals[head->first_value_class];
        for (uint32_t i = 0u; i < arity; i++) {
            if (classes[i] == PREPARED_PURE_VALUE_STRUCTURAL &&
                !(i < 64u && (head->instance_formals >> i) & 1u) &&
                !(i < 8u && (discharged >> i) & 1u) &&
                !prepared_pure_he_value_has_type(program, arena,
                                                 arguments[i], formals[i]))
                return false;
        }
        return true;
    }
    if (!head->self_trusted || self_call)
        return true;
    if (arity != head->typed_arity || !eval_petta_value_typed_once)
        return false;
    const uint8_t *classes = &program->value_classes[head->first_value_class];
    Atom *const *formals = &program->value_formals[head->first_value_class];
    for (uint32_t i = 0u; i < arity; i++) {
        if (classes[i] != PREPARED_PURE_VALUE_STRUCTURAL ||
            (i < 8u && (discharged >> i) & 1u))
            continue;
        if (!arguments[i] || !formals[i] || atom_has_vars(arguments[i]) ||
            !eval_petta_value_typed_once(program->space, arguments[i],
                                         formals[i]))
            return false;
    }
    return true;
}

/* What compilation knows of a node's value class: a literal's, an integer
 * or boolean register's, a typed call's range, a branch both of whose arms
 * agree, a let body's, a typed parameter's slot (slot_classes, slot_count
 * entries); UNKNOWN otherwise. */
static uint8_t prepared_pure_node_value_class(
    const CettaPreparedPureProgram *program, uint32_t node_index,
    const uint8_t *slot_classes, uint32_t slot_count, uint32_t depth) {
    if (node_index >= program->node_len ||
        depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return PREPARED_PURE_VALUE_UNKNOWN;
    const PreparedPureNode *node = &program->nodes[node_index];
    const uint32_t *children = node->first_child <= program->child_len &&
            node->child_count <= program->child_len - node->first_child
        ? &program->children[node->first_child] : NULL;
    switch (node->kind) {
    case PREPARED_PURE_LITERAL:
        return prepared_pure_value_class(node->atom);
    case PREPARED_PURE_REGISTER:
        return node->result_kind == CETTA_GSLT_REGISTER_RESULT_EXACT_INTEGER
            ? PREPARED_PURE_VALUE_NUMBER
            : node->result_kind == CETTA_GSLT_REGISTER_RESULT_BOOLEAN
                ? PREPARED_PURE_VALUE_BOOL : PREPARED_PURE_VALUE_UNKNOWN;
    case PREPARED_PURE_CALL:
        if (node->auxiliary < program->head_len &&
            program->heads[node->auxiliary].typed &&
            program->heads[node->auxiliary].range_class !=
                PREPARED_PURE_VALUE_UNDEFINED &&
            program->heads[node->auxiliary].range_class !=
                PREPARED_PURE_VALUE_PARAMETER &&
            program->heads[node->auxiliary].range_class !=
                PREPARED_PURE_VALUE_STRUCTURAL)
            return program->heads[node->auxiliary].range_class;
        return PREPARED_PURE_VALUE_UNKNOWN;
    case PREPARED_PURE_IF: {
        if (!children || node->child_count != 3u)
            return PREPARED_PURE_VALUE_UNKNOWN;
        uint8_t then_class = prepared_pure_node_value_class(
            program, children[1], slot_classes, slot_count, depth + 1u);
        return then_class == prepared_pure_node_value_class(
                   program, children[2], slot_classes, slot_count,
                   depth + 1u)
            ? then_class : PREPARED_PURE_VALUE_UNKNOWN;
    }
    case PREPARED_PURE_BIND:
        return children && node->child_count == 2u
            ? prepared_pure_node_value_class(
                  program, children[1], slot_classes, slot_count, depth + 1u)
            : PREPARED_PURE_VALUE_UNKNOWN;
    case PREPARED_PURE_SLOT:
    case PREPARED_PURE_EVAL_SLOT:
        return slot_classes && node->auxiliary < slot_count
            ? slot_classes[node->auxiliary] : PREPARED_PURE_VALUE_UNKNOWN;
    default:
        return PREPARED_PURE_VALUE_UNKNOWN;
    }
}

static bool prepared_pure_head_index_admitted(
    CettaPreparedPureProgram *program, SymbolId head,
    uint32_t *index_out) {
    if (!program || head == SYMBOL_ID_NONE || !index_out)
        return false;
    if (program->source_view.head_admitted &&
        !program->source_view.head_admitted(
            program->source_view.context, program->space, head))
        return prepared_pure_reject(
            program, "rule policy is outside the pure machine fragment", NULL);
    if (prepared_pure_head_bucket_lookup(program, head, index_out))
        return true;
    if (program->head_len >= PREPARED_PURE_MAX_HEADS ||
        program->head_len >= UINT32_MAX ||
        !prepared_pure_reserve(
            (void **)&program->heads, sizeof(*program->heads),
            &program->head_cap, program->head_len + 1u) ||
        !prepared_pure_head_buckets_rebuild(
            program, program->head_len + 1u))
        return false;
    if (!prepared_pure_source_current(program))
        return false;
    *index_out = (uint32_t)program->head_len;
    program->heads[program->head_len++] = (PreparedPureHead){
        .head = head,
    };
    return prepared_pure_head_bucket_insert(program, *index_out);
}

static bool prepared_pure_head_index(
    CettaPreparedPureProgram *program, SymbolId head,
    uint32_t *index_out) {
    if (!program || head == SYMBOL_ID_NONE || !index_out)
        return false;
    if (prepared_pure_head_bucket_lookup(program, head, index_out))
        return true;
    /* A call whose head a variable supplies is admitted when it runs, by
     * the head it then has, so it leaves the definition pure here. */
    bool defined = false;
    bool dynamic = false;
    if (space_query_static_effect_for_head(
            program->space, head, &defined, &dynamic) !=
            CETTA_GSLT_QUERY_EFFECT_PURE ||
        !defined ||
        !prepared_pure_source_current(program)) {
        return prepared_pure_reject(
            program, "user head is not revision-pinned pure", NULL);
    }
    return prepared_pure_head_index_admitted(
        program, head, index_out);
}

static bool prepared_pure_compile_held_read(
    CettaPreparedPureProgram *program, PreparedPureCompileContext *context,
    const PreparedPureHeldSyntax *captured, bool code, uint32_t depth,
    uint32_t *node_out);

static bool prepared_pure_compile_syntax(
    CettaPreparedPureProgram *program, PreparedPureCompileContext *context,
    Atom *syntax, uint32_t depth, uint32_t *node_out);

static bool prepared_pure_compile_template(
    CettaPreparedPureProgram *program,
    PreparedPureCompileContext *context,
    Atom *source, const void *source_view,
    uint32_t depth, bool require_inert_head,
    uint32_t *node_out);

static bool prepared_pure_compile_eval(
    CettaPreparedPureProgram *program,
    PreparedPureCompileContext *context,
    Atom *source, const void *source_view,
    uint32_t depth, uint32_t *node_out);

static CettaComputationPlan prepared_pure_source_computation(
        const CettaPreparedPureProgram *program, const void *source_view) {
    if (!source_view || !program->source_view.computation)
        return (CettaComputationPlan){0};
    return program->source_view.computation(
        program->source_view.context, source_view);
}

static CettaPreparedPureSourceRole prepared_pure_source_role(
        const CettaPreparedPureProgram *program,
        const void *source_view) {
    if (!program || !source_view)
        return CETTA_PREPARED_PURE_SOURCE_UNSPECIFIED;
    CettaPreparedPureSourceRole role = program->source_view.role
        ? program->source_view.role(program->source_view.context, source_view)
        : CETTA_PREPARED_PURE_SOURCE_UNSPECIFIED;
    if (role == CETTA_PREPARED_PURE_SOURCE_DECLINE ||
        role == CETTA_PREPARED_PURE_SOURCE_DYNAMIC_CALL)
        return role;
    CettaControlOperation operation = prepared_pure_source_computation(
        program, source_view).control.operation;
    /* A word can retain a completed result of a source call. It cannot
     * grant call authority to a value/data occurrence. */
    if ((role == CETTA_PREPARED_PURE_SOURCE_VALUE &&
         operation != CETTA_CONTROL_NONE && operation != CETTA_CONTROL_RETURN_VALUE) ||
        (role == CETTA_PREPARED_PURE_SOURCE_DATA &&
         operation != CETTA_CONTROL_NONE && operation != CETTA_CONTROL_RETURN_VALUE &&
         operation != CETTA_CONTROL_CONSTRUCT))
        return CETTA_PREPARED_PURE_SOURCE_DECLINE;
    if (operation == CETTA_CONTROL_RETURN_VALUE)
        return CETTA_PREPARED_PURE_SOURCE_VALUE;
    if (operation == CETTA_CONTROL_CONSTRUCT)
        return CETTA_PREPARED_PURE_SOURCE_DATA;
    return role;
}

static const void *prepared_pure_source_child(
        const CettaPreparedPureProgram *program,
        const void *source_view, CettaExprIndex child_index) {
    if (!program || !source_view || !program->source_view.child)
        return NULL;
    return program->source_view.child(
        program->source_view.context, source_view, child_index);
}


static CettaPreparedPureExpressionViewState prepared_pure_describe_expression(
        const CettaPreparedPureProgram *program, const Atom *source,
        const void *source_view, CettaPreparedPureExpressionView *view) {
    CettaComputationPlan computation =
        prepared_pure_source_computation(program, source_view);
    return program->expression_view(source,
        computation.control.operation == CETTA_CONTROL_NONE ? NULL : &computation,
        view);
}

/* Stored operation metadata precedes physical spelling. Fresh syntax has
 * no retained word and elaborates through the generated common vocabulary. */
static CettaControlOperationPlan prepared_pure_control_plan(
        const CettaPreparedPureProgram *program, Atom *source,
        const void *source_view) {
    CettaComputationPlan computation =
        prepared_pure_source_computation(program, source_view);
    if (computation.control.operation != CETTA_CONTROL_NONE)
        return computation.control;
    CettaControlOperationPlan control = {0};
    if (source && source->kind == ATOM_EXPR && source->expr.len &&
        source->expr.elems[0] && source->expr.elems[0]->kind == ATOM_SYMBOL)
        cetta_control_operation_decode(source->expr.elems[0]->sym_id,
            source->expr.len - 1u, &control, &g_builtin_syms);
    return control;
}

/* These lowerings consume three independent source places. Checking the
 * coordinates before reading also rejects absent and malformed operands. */
bool cetta_prepared_pure_admission_normalize_enabled(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *setting = getenv("CETTA_ADMISSION_NORMALIZE");
        enabled = !(setting && (strcmp(setting, "0") == 0 ||
                                strcmp(setting, "false") == 0 ||
                                strcmp(setting, "off") == 0));
    }
    return enabled != 0;
}

/* A branch written with no else, `(if c t)`, admitted as `(if c t
 * (empty))` where the dialect gives it that meaning (its view admits the
 * two-armed form). */
static bool prepared_pure_control_two_armed_branch(
        CettaControlOperationPlan plan, CettaExprLen arity) {
    return plan.operation == CETTA_CONTROL_BRANCH && arity == 2u &&
        plan.source == 0u && plan.first == 1u &&
        plan.last == CETTA_CONTROL_OPERAND_ABSENT &&
        eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_PETTA &&
        cetta_prepared_pure_admission_normalize_enabled();
}

static bool prepared_pure_control_three_places(
        CettaControlOperationPlan plan, CettaExprLen arity) {
    return arity == 3u && plan.source < arity && plan.first < arity &&
        plan.last < arity && plan.source != plan.first &&
        plan.source != plan.last && plan.first != plan.last;
}

static const void *prepared_pure_projected_source_child(
        const CettaPreparedPureProgram *program,
        Atom *source, const void *source_view, Atom *projected) {
    if (!source || !source_view || !projected ||
        source->kind != ATOM_EXPR)
        return NULL;
    for (CettaExprIndex index = 0u;
         index < source->expr.len; index++) {
        if (source->expr.elems[index] == projected)
            return prepared_pure_source_child(
                program, source_view, index);
    }
    /* An element of a child tuple, as a lone alternative: its view is the
     * tuple's child. */
    for (CettaExprIndex index = 0u;
         index < source->expr.len; index++) {
        Atom *child = source->expr.elems[index];
        if (!child || child->kind != ATOM_EXPR)
            continue;
        for (CettaExprIndex inner = 0u; inner < child->expr.len; inner++)
            if (child->expr.elems[inner] == projected) {
                const void *tuple = prepared_pure_source_child(
                    program, source_view, index);
                return tuple ? prepared_pure_source_child(program, tuple, inner)
                             : NULL;
            }
    }
    return NULL;
}

typedef enum {
    PREPARED_PURE_GUARDED_EQUATION_ERROR = -1,
    PREPARED_PURE_GUARDED_EQUATION_NOT_APPLICABLE = 0,
    PREPARED_PURE_GUARDED_EQUATION_READY = 1,
} PreparedPureGuardedEquationState;

static bool prepared_pure_expression_is_zero(
        CettaPreparedPureProgram *program, Atom *source,
        const void *source_view) {
    if (!program || !source)
        return false;
    CettaPreparedPureSourceRole source_role =
        prepared_pure_source_role(program, source_view);
    if (source_role != CETTA_PREPARED_PURE_SOURCE_UNSPECIFIED &&
        source_role != CETTA_PREPARED_PURE_SOURCE_CALL)
        return false;
    CettaComputationPlan computation =
        prepared_pure_source_computation(program, source_view);
    if (computation.control.operation != CETTA_CONTROL_NONE)
        return computation.control.operation == CETTA_CONTROL_FAILURE;
    if (!program->expression_view)
        return false;
    if (source_role == CETTA_PREPARED_PURE_SOURCE_UNSPECIFIED &&
        source->kind == ATOM_EXPR && source->expr.len > 0u &&
        source->expr.elems[0] &&
        source->expr.elems[0]->kind == ATOM_SYMBOL &&
        space_equations_may_match_known_head(
            program->space, source->expr.elems[0]->sym_id))
        return false;
    CettaPreparedPureExpressionView view = {0};
    return program->expression_view(source, NULL, &view) ==
        CETTA_PREPARED_PURE_EXPRESSION_ZERO;
}

bool cetta_prepared_pure_single_result_requires_answer_effect(
        const Atom *expression,
        CettaPreparedPureExpressionViewFn expression_view) {
    if (!expression || !expression_view ||
        expression->kind != ATOM_EXPR || expression->expr.len != 4u ||
        !expression->expr.elems[0] ||
        expression->expr.elems[0]->kind != ATOM_SYMBOL)
        return false;

    CettaGsltFoldControl control;
    if (!cetta_gslt_fold_control_program(
            expression->expr.elems[0]->sym_id, 3u, &control, &g_builtin_syms) ||
        control != CETTA_GSLT_FOLD_CONTROL_BRANCH)
        return false;

    CettaPreparedPureExpressionView view = {0};
    if (expression_view(expression->expr.elems[2], NULL, &view) ==
            CETTA_PREPARED_PURE_EXPRESSION_ZERO)
        return true;
    memset(&view, 0, sizeof(view));
    return expression_view(expression->expr.elems[3], NULL, &view) ==
        CETTA_PREPARED_PURE_EXPRESSION_ZERO;
}

static bool prepared_pure_scalar_guard_flat_lhs(Atom *lhs) {
    if (!lhs || lhs->kind != ATOM_EXPR || lhs->expr.len == 0u)
        return false;
    for (CettaExprIndex index = 1u; index < lhs->expr.len; index++) {
        Atom *pattern = lhs->expr.elems[index];
        if (!pattern ||
            (pattern->kind == ATOM_EXPR && pattern->expr.len != 0u))
            return false;
    }
    return true;
}

/* numeric-eq is a test only where the dialect defines it: PeTTa and Hyperon,
 * which he-compat follows, keep it data, as grounded dispatch does. */
static bool prepared_pure_numeric_eq_defined(void) {
    CettaLanguageId language = eval_current_language_id
        ? eval_current_language_id() : CETTA_LANGUAGE_HE;
    return language != CETTA_LANGUAGE_PETTA &&
        !eval_current_uses_rust_he_compat_semantics();
}

static bool prepared_pure_plain_scalar_truth_head(SymbolId head) {
    return head == g_builtin_syms.op_lt ||
           head == g_builtin_syms.op_gt ||
           head == g_builtin_syms.op_le ||
           head == g_builtin_syms.op_ge ||
           (head == g_builtin_syms.numeric_eq &&
            prepared_pure_numeric_eq_defined());
}

static bool prepared_pure_compile_scalar_guard(
        CettaPreparedPureProgram *program,
        const PreparedPureCompileContext *context,
        Atom *condition, bool expected_truth,
        uint32_t *guard_out) {
    if (!program || !context || !condition || !guard_out ||
        condition->kind != ATOM_EXPR || condition->expr.len == 0u ||
        condition->expr.len - 1u >
            PREPARED_PURE_MAX_SCALAR_GUARD_ARGUMENTS)
        return false;
    Atom *head = condition->expr.elems[0];
    if (!head || head->kind != ATOM_SYMBOL ||
        !prepared_pure_plain_scalar_truth_head(head->sym_id) ||
        !grounded_op_is_type_pure(head->sym_id) ||
        program->scalar_guard_len >= UINT32_MAX ||
        program->scalar_guard_argument_len >= UINT32_MAX)
        return false;

    size_t argument_mark = program->scalar_guard_argument_len;
    CettaExprLen argument_count = condition->expr.len - 1u;
    if (!prepared_pure_reserve(
            (void **)&program->scalar_guard_arguments,
            sizeof(*program->scalar_guard_arguments),
            &program->scalar_guard_argument_cap,
            argument_mark + argument_count) ||
        !prepared_pure_reserve(
            (void **)&program->scalar_guards,
            sizeof(*program->scalar_guards),
            &program->scalar_guard_cap,
            program->scalar_guard_len + 1u))
        return false;

    for (CettaExprIndex index = 1u;
         index < condition->expr.len; index++) {
        Atom *argument = condition->expr.elems[index];
        PreparedPureScalarGuardArgument compiled = {0};
        if (argument && argument->kind == ATOM_VAR) {
            uint32_t slot = 0u;
            if (!prepared_pure_context_lookup(
                    context, argument->var_id, &slot)) {
                program->scalar_guard_argument_len = argument_mark;
                return false;
            }
            compiled.slot = slot;
            compiled.from_slot = true;
        } else if (argument && argument->kind == ATOM_GROUNDED &&
                   (argument->ground.gkind == GV_INT ||
                    argument->ground.gkind == GV_FLOAT)) {
            compiled.literal = argument;
        } else {
            program->scalar_guard_argument_len = argument_mark;
            return false;
        }
        program->scalar_guard_arguments[
            program->scalar_guard_argument_len++] = compiled;
    }

    uint32_t guard_index = (uint32_t)program->scalar_guard_len;
    program->scalar_guards[program->scalar_guard_len++] =
        (PreparedPureScalarGuard){
            .head = head,
            .first_argument = (uint32_t)argument_mark,
            .argument_count = argument_count,
            .expected_truth = expected_truth,
        };
    *guard_out = guard_index;
    return true;
}

static PreparedPureGuardedEquationState
prepared_pure_compile_guarded_equation(
        CettaPreparedPureProgram *program,
        PreparedPureCompileContext *context,
        Atom *lhs, Atom *rhs, const void *rhs_view,
        uint32_t depth,
        uint32_t *root_out, uint32_t *guard_out) {
    if (!program || !context || !lhs || !rhs || !root_out || !guard_out)
        return PREPARED_PURE_GUARDED_EQUATION_ERROR;
    CettaPreparedPureSourceRole rhs_role =
        prepared_pure_source_role(program, rhs_view);
    if ((rhs_role != CETTA_PREPARED_PURE_SOURCE_UNSPECIFIED &&
         rhs_role != CETTA_PREPARED_PURE_SOURCE_CALL) ||
        !prepared_pure_scalar_guard_enabled() ||
        !prepared_pure_scalar_guard_flat_lhs(lhs) ||
        rhs->kind != ATOM_EXPR ||
        (rhs->expr.len != 4u && rhs->expr.len != 3u) ||
        !rhs->expr.elems[0] ||
        rhs->expr.elems[0]->kind != ATOM_SYMBOL)
        return PREPARED_PURE_GUARDED_EQUATION_NOT_APPLICABLE;

    CettaControlOperationPlan control =
        prepared_pure_control_plan(program, rhs, rhs_view);
    bool two_armed = rhs->kind == ATOM_EXPR && rhs->expr.len == 3u &&
        prepared_pure_control_two_armed_branch(control, 2u);
    if (control.operation != CETTA_CONTROL_BRANCH ||
        (!two_armed && !prepared_pure_control_three_places(control, 3u)))
        return PREPARED_PURE_GUARDED_EQUATION_NOT_APPLICABLE;
    CettaExprIndex condition = (CettaExprIndex)control.source + 1u;
    CettaExprIndex when_true = (CettaExprIndex)control.first + 1u;
    CettaExprIndex when_false = two_armed
        ? when_true : (CettaExprIndex)control.last + 1u;
    CettaComputationPlan condition_plan = prepared_pure_source_computation(
        program, prepared_pure_source_child(program, rhs_view, condition));
    if (condition_plan.control.operation != CETTA_CONTROL_NONE &&
        condition_plan.control.operation != CETTA_CONTROL_INVOKE)
        return PREPARED_PURE_GUARDED_EQUATION_NOT_APPLICABLE;
    bool then_zero = prepared_pure_expression_is_zero(
        program, rhs->expr.elems[when_true],
        prepared_pure_source_child(program, rhs_view, when_true));
    /* No else answers nothing. */
    bool else_zero = two_armed || prepared_pure_expression_is_zero(
        program, rhs->expr.elems[when_false],
        prepared_pure_source_child(program, rhs_view, when_false));
    if (then_zero == else_zero)
        return PREPARED_PURE_GUARDED_EQUATION_NOT_APPLICABLE;

    size_t guard_mark = program->scalar_guard_len;
    size_t argument_mark = program->scalar_guard_argument_len;
    uint32_t guard = PREPARED_PURE_NO_SCALAR_GUARD;
    bool expected_truth = else_zero;
    if (!prepared_pure_compile_scalar_guard(
            program, context, rhs->expr.elems[condition],
            expected_truth, &guard)) {
        program->scalar_guard_len = guard_mark;
        program->scalar_guard_argument_len = argument_mark;
        return PREPARED_PURE_GUARDED_EQUATION_NOT_APPLICABLE;
    }
    CettaExprIndex result = then_zero ? when_false : when_true;
    Atom *result_branch = rhs->expr.elems[result];
    const void *result_view = prepared_pure_source_child(
        program, rhs_view, result);
    if (!prepared_pure_compile_eval(
            program, context, result_branch, result_view,
            depth + 1u, root_out)) {
        program->scalar_guard_len = guard_mark;
        program->scalar_guard_argument_len = argument_mark;
        return PREPARED_PURE_GUARDED_EQUATION_ERROR;
    }
    *guard_out = guard;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_SCALAR_GUARD_ADMITTED);
    return PREPARED_PURE_GUARDED_EQUATION_READY;
}

static bool prepared_pure_compile_children(
    CettaPreparedPureProgram *program,
    PreparedPureCompileContext *context,
    Atom **source, CettaExprLen count,
    const void *parent_source_view,
    CettaExprIndex first_source_child, uint32_t depth,
    bool evaluate, bool require_inert_templates,
    uint32_t **children_out) {
    if (!children_out ||
        (count > 0u && (size_t)count > SIZE_MAX / sizeof(uint32_t)))
        return false;
    uint32_t *children = count ? malloc(sizeof(*children) * count) : NULL;
    if (count && !children)
        return false;
    for (CettaExprIndex i = 0u; i < count; i++) {
        const void *child_view = prepared_pure_source_child(
            program, parent_source_view, first_source_child + i);
        bool ok = evaluate
            ? prepared_pure_compile_eval(
                  program, context, source[i], child_view,
                  depth + 1u, &children[i])
            : prepared_pure_compile_template(
                  program, context, source[i], child_view, depth + 1u,
                  require_inert_templates, &children[i]);
        if (!ok) {
            free(children);
            return prepared_pure_reject(
                program,
                evaluate
                    ? "evaluated child is outside the pure machine fragment"
                    : "delayed child is outside the pure machine fragment",
                source[i]);
        }
    }
    *children_out = children;
    return true;
}

typedef enum {
    PREPARED_PURE_HEAD_INERT = 0,
    PREPARED_PURE_HEAD_CALLABLE = 1,
    PREPARED_PURE_HEAD_UNKNOWN = 2,
} PreparedPureHeadRole;

/*
 * One conservative capability judgment serves compilation, inert-template
 * validation, and run-time suspension handling.  UNKNOWN means that a
 * dialect owns the occurrence but this accelerator cannot implement it;
 * UNKNOWN therefore never licenses an inert-data optimization.
 */
static PreparedPureHeadRole prepared_pure_head_role(
    CettaPreparedPureProgram *program, Atom *source) {
    if (!program || !source)
        return PREPARED_PURE_HEAD_UNKNOWN;
    if (source->kind != ATOM_EXPR || source->expr.len == 0u)
        return PREPARED_PURE_HEAD_INERT;
    Atom *head = source->expr.elems[0];
    if (!head || head->kind != ATOM_SYMBOL)
        return PREPARED_PURE_HEAD_UNKNOWN;

    if (program->expression_view) {
        CettaPreparedPureExpressionView view = {0};
        CettaPreparedPureExpressionViewState state =
            program->expression_view(source, NULL, &view);
        if (state == CETTA_PREPARED_PURE_EXPRESSION_DATA)
            return PREPARED_PURE_HEAD_INERT;
        if (state == CETTA_PREPARED_PURE_EXPRESSION_DECLINE ||
            state == CETTA_PREPARED_PURE_EXPRESSION_CANONICAL_ONLY ||
            state == CETTA_PREPARED_PURE_EXPRESSION_ZERO)
            return PREPARED_PURE_HEAD_UNKNOWN;
        if (state == CETTA_PREPARED_PURE_EXPRESSION_PROJECT ||
            state == CETTA_PREPARED_PURE_EXPRESSION_PROJECT_SINGLE_RESULT ||
            state == CETTA_PREPARED_PURE_EXPRESSION_OBSERVE ||
            state == CETTA_PREPARED_PURE_EXPRESSION_SELECT)
            return PREPARED_PURE_HEAD_CALLABLE;
        if (state != CETTA_PREPARED_PURE_EXPRESSION_DEFAULT)
            return PREPARED_PURE_HEAD_UNKNOWN;
    }

    CettaExprLen arity = source->expr.len - 1u;
    if (cetta_gslt_fold_control_program(head->sym_id, arity, NULL, &g_builtin_syms) ||
        prepared_pure_register_program(program,
            head->sym_id, arity, NULL, NULL) ||
        cetta_prepared_pure_intrinsic_program(
            head->sym_id, arity, NULL) ||
        is_grounded_op(head->sym_id) ||
        prepared_pure_builtin_syntax(head->sym_id)) {
        return PREPARED_PURE_HEAD_CALLABLE;
    }
    bool defined = false;
    prepared_pure_note_read_head(program, head->sym_id);
    (void)space_query_effect_for_head(
        program->space, head->sym_id, &defined);
    return defined || space_equations_may_match_known_head(
                          program->space, head->sym_id)
        ? PREPARED_PURE_HEAD_CALLABLE
        : PREPARED_PURE_HEAD_INERT;
}

/* A template is data, not a suspended evaluator call.  Reject every outer
 * head not proved inert so the machine never changes an argument-evaluation
 * contract by treating active or unknown syntax as data. */
static bool prepared_pure_template_head_is_inert(
    CettaPreparedPureProgram *program, Atom *source) {
    return prepared_pure_head_role(program, source) ==
           PREPARED_PURE_HEAD_INERT;
}

/* Whether an application built under a head computed or bound at run time
 * is data.  A number or a string heads data.  In PeTTa so does a variable or
 * an expression that is no callable value (a partial, a lambda): run-time
 * dispatch applies only those.  A symbol heads data where the same
 * application written with that symbol compiles as data
 * (prepared_pure_compile_eval's eager build): the rule policy admits the
 * head, it names nothing the program can call, and outside PeTTa no
 * declaration types it.  Any other head makes the application a call, which
 * the program leaves to the evaluator. */
static bool prepared_pure_bound_head_builds_data(
    CettaPreparedPureProgram *program, Atom *built) {
    if (!program || !built || built->kind != ATOM_EXPR ||
        built->expr.len == 0u)
        return false;
    Atom *head = built->expr.elems[0];
    if (prepared_pure_data_head_value(head))
        return true;
    bool petta = eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_PETTA;
    if (petta && head && (head->kind == ATOM_VAR ||
                          (head->kind == ATOM_EXPR && program->opaque_value &&
                           !program->opaque_value(head))))
        return true;
    if (!head || head->kind != ATOM_SYMBOL)
        return false;
    uint32_t arity = (uint32_t)(built->expr.len - 1u);
    PreparedPureBoundHeadMemo *memo = &program->bound_heads[
        ((uint64_t)head->sym_id * UINT64_C(0x9e3779b97f4a7c15) + arity) >> 60];
    if (memo->state && memo->head == head->sym_id && memo->arity == arity)
        return memo->state == 1u;
    bool data =
        (!program->source_view.head_admitted ||
         program->source_view.head_admitted(
             program->source_view.context, program->space, head->sym_id)) &&
        prepared_pure_head_role(program, built) == PREPARED_PURE_HEAD_INERT &&
        (petta || space_head_call_untyped(program->space, head->sym_id,
                                          built->expr.len - 1u));
    *memo = (PreparedPureBoundHeadMemo){
        .head = head->sym_id, .arity = arity, .state = data ? 1u : 2u};
    return data;
}

/* Whether `atom` is a list the evaluator materialized: open list cells of
 * scalar values, ending in `()`.  Nothing in it computes, and its length is
 * not a depth of program syntax. */
static bool prepared_pure_materialized_scalar_list(const Atom *atom) {
    if (!petta_semantics_is_open_cons_value(atom))
        return false;
    while (petta_semantics_is_open_cons_value(atom)) {
        const Atom *item = atom->expr.elems[1];
        if (!item || item->kind == ATOM_EXPR || item->kind == ATOM_VAR)
            return false;
        atom = atom->expr.elems[2];
    }
    return atom && atom->kind == ATOM_EXPR && atom->expr.len == 0u;
}

static bool prepared_pure_compile_template_in_source(
    CettaPreparedPureProgram *program,
    PreparedPureCompileContext *context,
    Atom *source, const void *source_view,
    uint32_t depth, bool require_inert_head,
    uint32_t *node_out);

static bool prepared_pure_compile_template(
    CettaPreparedPureProgram *program,
    PreparedPureCompileContext *context,
    Atom *source, const void *source_view,
    uint32_t depth, bool require_inert_head,
    uint32_t *node_out) {
    if (!program)
        return false;
    if (!program->answer_producer || !program->source_view.project_source)
        return prepared_pure_compile_template_in_source(program, context, source, source_view, depth, require_inert_head, node_out);
    const void *saved = program->compiling_source;
    program->compiling_source = source_view;
    bool ok = prepared_pure_compile_template_in_source(program, context, source, source_view, depth, require_inert_head, node_out);
    program->compiling_source = saved;
    return ok;
}

static bool prepared_pure_compile_template_in_source(
    CettaPreparedPureProgram *program,
    PreparedPureCompileContext *context,
    Atom *source, const void *source_view,
    uint32_t depth, bool require_inert_head,
    uint32_t *node_out) {
    if (!program || !context || !source || !node_out ||
        depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return false;
    if (prepared_pure_materialized_scalar_list(source)) {
        return prepared_pure_add_node(
            program,
            (PreparedPureNode){
                .kind = PREPARED_PURE_LITERAL,
                .atom = source,
            },
            NULL, 0u, node_out);
    }
    if (source->kind == ATOM_VAR) {
        const PreparedPureHeldSyntax *held = prepared_pure_held_binding(context, source->var_id);
        if (held)
            return prepared_pure_compile_held_read(
                program, context, held, false, depth + 1u, node_out);
        uint32_t slot = 0u;
        if (!prepared_pure_context_lookup(context, source->var_id, &slot))
            return false;
        return prepared_pure_add_node(
            program,
            (PreparedPureNode){
                .kind = PREPARED_PURE_SLOT,
                .auxiliary = slot,
            },
            NULL, 0u, node_out);
    }
    if (source->kind != ATOM_EXPR) {
        return prepared_pure_add_node(
            program,
            (PreparedPureNode){
                .kind = PREPARED_PURE_LITERAL,
                .atom = source,
            },
            NULL, 0u, node_out);
    }
    CettaPreparedPureSourceRole source_role =
        prepared_pure_source_role(program, source_view);
    if (source_role == CETTA_PREPARED_PURE_SOURCE_DYNAMIC_CALL ||
        source_role == CETTA_PREPARED_PURE_SOURCE_DECLINE)
        return prepared_pure_reject(
            program, "source view declines prepared template", source);
    /* normalize-before-delay: a total register or control head inside
     * constructor payload is computation, not quoted data.  The canonical
     * evaluator computes these positions, so the machine must as well. */
    if ((source_role == CETTA_PREPARED_PURE_SOURCE_UNSPECIFIED ||
         source_role == CETTA_PREPARED_PURE_SOURCE_CALL) &&
        source->expr.len > 0u) {
        Atom *payload_head = source->expr.elems[0];
        if (payload_head && payload_head->kind == ATOM_SYMBOL) {
            CettaExprLen payload_arity = source->expr.len - 1u;
            if (prepared_pure_register_program(program,
                    payload_head->sym_id, payload_arity, NULL, NULL) ||
                cetta_prepared_pure_intrinsic_program(
                    payload_head->sym_id, payload_arity, NULL) ||
                cetta_control_operation_is_control_form(
                    prepared_pure_control_plan(program, source, source_view))) {
                return prepared_pure_compile_eval(
                    program, context, source, source_view,
                    depth, node_out);
            }
        }
    }
    bool source_head_is_inert =
        source_role == CETTA_PREPARED_PURE_SOURCE_VALUE ||
        source_role == CETTA_PREPARED_PURE_SOURCE_DATA ||
        (source_role == CETTA_PREPARED_PURE_SOURCE_UNSPECIFIED &&
         prepared_pure_template_head_is_inert(program, source));
    if (require_inert_head && !source_head_is_inert)
        return prepared_pure_reject(
            program, "callable syntax occurs in a data template", source);
    uint32_t *children = NULL;
    if (!prepared_pure_compile_children(
            program, context, source->expr.elems, source->expr.len,
            source_view, 0u, depth, false, false, &children))
        return false;
    bool ok = prepared_pure_add_node(
        program, (PreparedPureNode){.kind = PREPARED_PURE_BUILD},
        children, source->expr.len, node_out);
    free(children);
    return ok;
}

/* The operands of a register over typed structural operands that are
 * literal symbols typed %Undefined% by the program's declarations. */
static uint8_t prepared_pure_undefined_type_operands(
    const CettaPreparedPureProgram *program,
    CettaGsltRegisterInstruction instruction,
    const uint32_t *children, uint32_t arity) {
    CettaGsltRegisterOperandDiscipline discipline;
    if (!program || !children || arity != 2u ||
        program->total_structural_equality ||
        !cetta_gslt_register_operand_discipline(instruction, &discipline) ||
        discipline !=
            CETTA_GSLT_REGISTER_OPERANDS_TYPED_STRUCTURAL_OPERANDS)
        return 0u;
    uint8_t operands = 0u;
    for (uint32_t i = 0u; i < arity; i++) {
        const PreparedPureNode *child = &program->nodes[children[i]];
        if (child->kind == PREPARED_PURE_LITERAL &&
            eval_symbol_type_undefined(program->space, child->atom))
            operands |= (uint8_t)(1u << i);
    }
    return operands;
}

/* Whether no part of a pattern computes: the dialect's plan calls none of
 * its subterms, and where the dialect plans its source, no subterm the plan
 * leaves unspecified has a head not proved inert.  PeTTa evaluates a
 * pattern's function-headed subterms, at any depth, before it matches. */
/* PeTTa translates a pattern subterm whose head is a variable into a
 * run-time dispatch (reduce), and runs those dispatches before the let
 * unifies the whole pattern with its value.  A head that was not bound
 * before the let is therefore still unbound when its dispatch runs, and the
 * dispatch keeps the term as data: the subterm is a structural pattern.  A
 * head bound before the let may name a function, so it stays a dispatch. */
static bool prepared_pure_pattern_head_unbound(
        const PreparedPureCompileContext *context, const Atom *pattern) {
    return context && eval_current_language_id &&
           eval_current_language_id() == CETTA_LANGUAGE_PETTA &&
           pattern->kind == ATOM_EXPR && pattern->expr.len > 0u &&
           pattern->expr.elems[0]->kind == ATOM_VAR &&
           !prepared_pure_context_lookup(context,
                                         pattern->expr.elems[0]->var_id, NULL);
}

static bool prepared_pure_bind_pattern_is_inert(
        CettaPreparedPureProgram *program,
        const PreparedPureCompileContext *context, Atom *pattern,
        const void *source_view, uint32_t depth) {
    CettaPreparedPureSourceRole role =
        prepared_pure_source_role(program, source_view);
    bool unbound_head = prepared_pure_pattern_head_unbound(context, pattern);
    if (role == CETTA_PREPARED_PURE_SOURCE_CALL ||
        (role == CETTA_PREPARED_PURE_SOURCE_DYNAMIC_CALL && !unbound_head) ||
        role == CETTA_PREPARED_PURE_SOURCE_DECLINE)
        return false;
    if (pattern->kind != ATOM_EXPR)
        return true;
    if (depth > PREPARED_PURE_MAX_COMPILE_DEPTH ||
        (role == CETTA_PREPARED_PURE_SOURCE_UNSPECIFIED &&
         program->source_view.role && !unbound_head &&
         !prepared_pure_template_head_is_inert(program, pattern)))
        return false;
    for (CettaExprIndex index = 0u; index < pattern->expr.len; index++) {
        Atom *child = pattern->expr.elems[index];
        /* A head that is no expression is judged with its expression. */
        if (index == 0u && child->kind != ATOM_EXPR)
            continue;
        if (!prepared_pure_bind_pattern_is_inert(
                program, context, child,
                prepared_pure_source_child(program, source_view, index),
                depth + 1u))
            return false;
    }
    return true;
}

/* A structural bind consumes a pattern value. A source occurrence that
 * computes its pattern, or any part of it, must stay with the owning
 * evaluator; treating its syntax as a template would erase bindings
 * supplied by a consumer. */
static bool prepared_pure_compile_inert_bind_pattern(
        CettaPreparedPureProgram *program,
        PreparedPureCompileContext *context, Atom *pattern,
        const void *source_view, uint32_t *pattern_index_out) {
    if (!prepared_pure_bind_pattern_is_inert(program, context, pattern,
                                             source_view, 0u))
        return prepared_pure_reject(
            program, "binding pattern requires source evaluation", pattern);
    if (!prepared_pure_compile_bind_pattern(
            program, context, pattern, pattern_index_out))
        return false;
    /* A bound variable in a Need pattern consumes its cell's value. The
     * structural matcher only compares slots; it cannot demand that cell. */
    if (program->call_mode == CETTA_GSLT_PURE_CALL_CALL_BY_NEED) {
        const PreparedPureBindPattern *bound =
            &program->bind_patterns[*pattern_index_out];
        for (uint32_t i = 0u; i < bound->var_count; i++)
            if (program->bind_vars[bound->first_var + i].prebound)
                return prepared_pure_reject(
                    program, "binding pattern demands a bound Need value", pattern);
    }
    return true;
}

static bool prepared_pure_value_tree(
    const CettaPreparedPureProgram *program, uint32_t node_index, uint32_t depth);

/* Closed finite value work cannot inspect a logical variable that an early
 * destination match could refine. Slot-dependent computations, calls,
 * interpreted code and natives require their own evidence. */
static bool prepared_pure_finite_value_work(
        const CettaPreparedPureProgram *program, uint32_t index, uint32_t depth) {
    if (index >= program->node_len || depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return false;
    const PreparedPureNode *node = &program->nodes[index];
    switch (node->kind) {
    case PREPARED_PURE_LITERAL:
        return node->atom && !atom_has_vars(node->atom);
    case PREPARED_PURE_ZERO:
        return true;
    case PREPARED_PURE_BUILD:
    case PREPARED_PURE_OBSERVE:
    case PREPARED_PURE_REGISTER:
    case PREPARED_PURE_BIND:
    case PREPARED_PURE_IF:
        break;
    default:
        return false;
    }
    if (node->first_child > program->child_len ||
        node->child_count > program->child_len - node->first_child)
        return false;
    for (uint32_t child = 0u; child < node->child_count; child++)
        if (!prepared_pure_finite_value_work(program,
                program->children[node->first_child + child], depth + 1u))
            return false;
    return true;
}

static bool prepared_pure_pattern_repeats_variable(const Atom *pattern);

/* Source binds carry the dialect's call-result protocol. A fresh receiver
 * imposes no constraint on its producer. A value tree interprets nothing;
 * closed finite work may complete before its inert matcher. Another
 * demanded producer computes first only with destination evidence, read
 * once its callees compile (prepared_pure_binds_meet_destinations); a
 * pattern that repeats a variable relates its parts and retains ordinary
 * entry. */
static bool prepared_pure_compile_source_bind(CettaPreparedPureProgram *program,
        uint32_t pattern_index, uint32_t producer, uint32_t body,
        uint32_t *out) {
    const PreparedPureBindPattern *pattern = &program->bind_patterns[pattern_index];
    bool fresh = pattern->pattern->kind == ATOM_VAR && pattern->var_count == 1u &&
        !program->bind_vars[pattern->first_var].prebound;
    CettaCallResultPolicy policy = program->source_view.result_policy;
    if (policy == CETTA_CALL_RESULT_BY_DESTINATION && !fresh &&
        !prepared_pure_value_tree(program, producer, 0u) &&
        !prepared_pure_finite_value_work(program, producer, 0u)) {
        if (prepared_pure_pattern_repeats_variable(pattern->pattern))
            return prepared_pure_reject(program,
                "producer needs its caller's result destination",
                pattern->pattern);
        program->bind_patterns[pattern_index].destination_evidence = true;
    }
    uint32_t children[2] = {producer, body};
    return prepared_pure_add_node(program, (PreparedPureNode){
        .kind = PREPARED_PURE_BIND, .auxiliary = pattern_index},
        children, 2u, out);
}

/* A bind sequence (let*) from pair `index` on: the pair's value, then its
 * pattern bound for the rest, as nested binds ending in the body. */
static bool prepared_pure_compile_bind_sequence(
        CettaPreparedPureProgram *program,
        PreparedPureCompileContext *context,
        Atom *pairs, const void *pairs_view, CettaExprIndex index,
        Atom *body, const void *body_view,
        uint32_t depth, uint32_t *node_out) {
    if (index == pairs->expr.len)
        return prepared_pure_compile_eval(
            program, context, body, body_view, depth + 1u, node_out);
    Atom *pair = pairs->expr.elems[index];
    if (!pair || pair->kind != ATOM_EXPR || pair->expr.len != 2u ||
        !pair->expr.elems[0])
        return prepared_pure_reject(
            program, "let* pair is outside the fragment", pair);
    const void *pair_view =
        prepared_pure_source_child(program, pairs_view, index);
    uint32_t bound = 0u;
    if (!prepared_pure_compile_eval(
            program, context, pair->expr.elems[1],
            prepared_pure_source_child(program, pair_view, 1u),
            depth + 1u, &bound))
        return prepared_pure_reject(
            program, "let* bound expression is outside the fragment",
            pair->expr.elems[1]);
    /* PeTTa's (let* (.. ($y e)) $y) is (let* (..) e) where $y is free and
     * not yet retired once e is compiled, as (let $y e $y) is e. */
    if (index + 1u == pairs->expr.len && body && body->kind == ATOM_VAR &&
        pair->expr.elems[0]->kind == ATOM_VAR &&
        var_id_eq(pair->expr.elems[0]->var_id, body->var_id) &&
        !prepared_pure_context_lookup(context, body->var_id, NULL) &&
        !prepared_pure_context_retired(context, body->var_id) &&
        eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_PETTA &&
        cetta_prepared_pure_admission_normalize_enabled()) {
        prepared_pure_context_retire(context, body->var_id);
        *node_out = bound;
        return true;
    }
    size_t saved_bindings = context->len;
    uint32_t pattern_index = 0u;
    if (!prepared_pure_compile_inert_bind_pattern(
            program, context, pair->expr.elems[0],
            prepared_pure_source_child(program, pair_view, 0u),
            &pattern_index))
        return prepared_pure_reject(
            program, "let* pattern is outside the fragment",
            pair->expr.elems[0]);
    uint32_t rest = 0u;
    bool rest_ok = prepared_pure_compile_bind_sequence(
        program, context, pairs, pairs_view, index + 1u,
        body, body_view, depth, &rest);
    prepared_pure_context_end_scope(context, saved_bindings);
    if (!rest_ok)
        return false;
    return prepared_pure_compile_source_bind(
        program, pattern_index, bound, rest, node_out);
}

static bool prepared_pure_expansion_var(
    const CettaPreparedPureProgram *program, VarId id) {
    for (size_t i = program->expansion_var_len; i > 0u; i--) {
        if (var_id_eq(program->expansion_vars[i - 1u], id))
            return true;
    }
    return false;
}

static bool prepared_pure_collect_expansion_vars(
    CettaPreparedPureProgram *program, Atom *atom, uint32_t depth) {
    if (!atom || depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return false;
    if (atom->kind == ATOM_VAR) {
        if (prepared_pure_expansion_var(program, atom->var_id))
            return true;
        if (!prepared_pure_reserve(
                (void **)&program->expansion_vars,
                sizeof(*program->expansion_vars),
                &program->expansion_var_cap,
                program->expansion_var_len + 1u))
            return false;
        program->expansion_vars[program->expansion_var_len++] =
            atom->var_id;
        return true;
    }
    if (atom->kind != ATOM_EXPR)
        return true;
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++) {
        if (!prepared_pure_collect_expansion_vars(
                program, atom->expr.elems[i], depth + 1u))
            return false;
    }
    return true;
}

/* The machine's fold scope: an expansion's definition variables are
 * metavariables while it compiles, unless the compile context binds them to
 * a value. */
typedef struct {
    const CettaPreparedPureProgram *program;
    const PreparedPureCompileContext *context;
} PreparedPureFoldScope;

static bool prepared_pure_fold_metavariable(const void *scope, VarId id) {
    const PreparedPureFoldScope *fold = scope;
    return prepared_pure_expansion_var(fold->program, id) &&
        !prepared_pure_context_lookup(fold->context, id, NULL);
}

enum { PREPARED_PURE_MAX_EXPANSION_DEPTH = 64u };

static Arena *prepared_pure_syntax_arena(CettaPreparedPureProgram *program) {
    if (!program->syntax_arena) {
        program->syntax_arena = calloc(1u, sizeof(*program->syntax_arena));
        if (program->syntax_arena)
            arena_init_detached(program->syntax_arena);
    }
    return program->syntax_arena;
}

static bool prepared_pure_cache_boolean_atoms(
    CettaPreparedPureProgram *program) {
    if (!program || !program->boolean_value)
        return false;
    Arena temporary;
    arena_init_detached(&temporary);
    Atom *falsity = program->boolean_value(&temporary, false);
    Atom *truth = program->boolean_value(&temporary, true);
    /* A representation must distinguish the truths and preserve the
     * polarity of any canonical Boolean names or scalar Bool leaves. */
    bool false_truth = false, true_truth = true;
    if (!falsity || !truth || atom_eq(falsity, truth) ||
        (falsity->kind == ATOM_GROUNDED && falsity->ground.gkind == GV_BOOL &&
         falsity->ground.bval) ||
        (truth->kind == ATOM_GROUNDED && truth->ground.gkind == GV_BOOL &&
         !truth->ground.bval) ||
        (falsity->kind == ATOM_SYMBOL &&
         petta_semantics_truth_value(falsity, &false_truth) && false_truth) ||
        (truth->kind == ATOM_SYMBOL &&
         petta_semantics_truth_value(truth, &true_truth) && !true_truth)) {
        arena_free(&temporary);
        return false;
    }
    bool supported = falsity && truth &&
        ((falsity->kind == ATOM_SYMBOL && truth->kind == ATOM_SYMBOL) ||
         (falsity->kind == ATOM_GROUNDED && truth->kind == ATOM_GROUNDED &&
          falsity->ground.gkind == GV_BOOL &&
          truth->ground.gkind == GV_BOOL));
    if (supported) {
        program->boolean_atoms[0] = *falsity;
        program->boolean_atoms[1] = *truth;
        /* Program storage, like a global leaf, outlives every execution
         * arena. No child or byte payload is borrowed from `temporary`. */
        program->boolean_atoms[0].arena_id = 0u;
        program->boolean_atoms[1].arena_id = 0u;
        program->boolean_atoms_ready = true;
    }
    arena_free(&temporary);
    return true;
}

static bool prepared_pure_immediate_scalar(
    const CettaPreparedPureProgram *program, const Atom *value) {
    if (!value)
        return false;
    if (value->kind == ATOM_SYMBOL) {
        bool truth;
        return petta_semantics_truth_value(value, &truth) &&
            !space_equations_may_match_known_head(program->space, value->sym_id);
    }
    if (value->kind != ATOM_GROUNDED)
        return false;
    switch (value->ground.gkind) {
    case GV_INT: case GV_FLOAT: case GV_BOOL: case GV_STRING:
    case GV_BIGINT: case GV_RATIONAL:
        return true;
    default:
        return false;
    }
}

static bool prepared_pure_not_space(const Atom *value) {
    if (value->kind == ATOM_SYMBOL) {
        const char *name = symbol_bytes(g_symbols, value->sym_id);
        return !name || name[0] != '&';
    }
    return value->kind != ATOM_GROUNDED ||
        value->ground.gkind != GV_SPACE || !value->ground.ptr;
}

static bool prepared_pure_closed_first_order(const Atom *value) {
    return value && !atom_has_vars(value) &&
        !atom_has_identity_grounded(value) && !atom_has_registry_refs(value) &&
        !atom_has_thread_local_resource(value) &&
        !atom_structural_may_have_open_list(value) &&
        !atom_structural_may_have_list_carrier(value);
}

static Atom *prepared_pure_boolean_atom(
    const CettaPreparedPureProgram *program, Arena *arena, bool value) {
    if (!program || !program->boolean_value)
        return NULL;
    if (!program->boolean_atoms_ready)
        return program->boolean_value(arena, value);
    Atom *cached = (Atom *)&program->boolean_atoms[value ? 1u : 0u];
    if (!program->exports_boolean_results)
        return cached;
    /* A parent consumer may outlive this private program. Symbols have
     * canonical table-owned leaves; other Boolean spellings are made in
     * the execution arena whose results the consumer already retains. */
    return cached->kind == ATOM_SYMBOL
        ? atom_symbol_canonical(cached->sym_id)
        : program->boolean_value(arena, value);
}

/* HE's unify matches its first two operands with each other; the machine
 * matches a value against a pattern.  The value is the first operand whose
 * variables all hold values here (index 1 or 2 of the instruction), the
 * pattern the other; 0 when neither does. */
static bool prepared_pure_atom_vars_bound(
    const PreparedPureCompileContext *context, const Atom *atom,
    uint32_t depth) {
    if (atom->kind == ATOM_VAR)
        return prepared_pure_context_lookup(context, atom->var_id, NULL);
    if (atom->kind != ATOM_EXPR)
        return true;
    if (depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return false;
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++) {
        if (!prepared_pure_atom_vars_bound(
                context, atom->expr.elems[i], depth + 1u))
            return false;
    }
    return true;
}

static uint32_t prepared_pure_unify_value_side(
    const PreparedPureCompileContext *context, const Atom *instruction) {
    for (uint32_t index = 1u; index <= 2u; index++) {
        if (prepared_pure_atom_vars_bound(
                context, instruction->expr.elems[index], 0u))
            return index;
    }
    return 0u;
}

/* Whether two atoms of an expansion's syntax are equal, as if-equal compares
 * them, where the syntax decides it: a variable holds a value only a run
 * decides; atoms of different kinds or lengths differ whatever they hold. */
typedef enum {
    PREPARED_PURE_EQUAL_UNKNOWN = 0,
    PREPARED_PURE_EQUAL_SAME,
    PREPARED_PURE_EQUAL_DIFFERENT,
} PreparedPureStaticEqual;

static PreparedPureStaticEqual prepared_pure_static_equal(
    Atom *left, Atom *right, uint32_t depth) {
    if (!left || !right || depth > PREPARED_PURE_MAX_COMPILE_DEPTH ||
        left->kind == ATOM_VAR || right->kind == ATOM_VAR)
        return PREPARED_PURE_EQUAL_UNKNOWN;
    if (left->kind != right->kind)
        return PREPARED_PURE_EQUAL_DIFFERENT;
    if (left->kind != ATOM_EXPR)
        return atom_eq(left, right) ? PREPARED_PURE_EQUAL_SAME
                                    : PREPARED_PURE_EQUAL_DIFFERENT;
    if (left->expr.len != right->expr.len)
        return PREPARED_PURE_EQUAL_DIFFERENT;
    bool unknown = false;
    for (CettaExprIndex i = 0u; i < left->expr.len; i++) {
        PreparedPureStaticEqual equal = prepared_pure_static_equal(
            left->expr.elems[i], right->expr.elems[i], depth + 1u);
        if (equal == PREPARED_PURE_EQUAL_DIFFERENT)
            return PREPARED_PURE_EQUAL_DIFFERENT;
        unknown = unknown || equal == PREPARED_PURE_EQUAL_UNKNOWN;
    }
    return unknown ? PREPARED_PURE_EQUAL_UNKNOWN : PREPARED_PURE_EQUAL_SAME;
}

/* Where a function body's returned syntax goes: EVAL, the syntax evaluated,
 * or, with `var`, `template_atom` evaluated with the syntax in place of
 * `var` (the body of a callee given the syntax); CHAIN, the template of the
 * chain whose computation the function was, with the syntax in place of the
 * chain's variable, run in the continuation `outer`; SYNTAX, the syntax as
 * it is, which a call whose range is Atom answers. */
typedef enum {
    PREPARED_PURE_DELIVER_EVAL = 0,
    PREPARED_PURE_DELIVER_CHAIN,
    PREPARED_PURE_DELIVER_SYNTAX,
} PreparedPureDeliverKind;

typedef struct PreparedPureDelivery {
    PreparedPureDeliverKind kind;
    Atom *var;
    Atom *template_atom;
    const struct PreparedPureDelivery *outer;
} PreparedPureDelivery;

static bool prepared_pure_compile_function(
    CettaPreparedPureProgram *program, PreparedPureCompileContext *context,
    Atom *body, const PreparedPureDelivery *delivery, uint32_t depth,
    uint32_t *node_out);

static Atom *prepared_pure_substitute_var(
    Arena *arena, Atom *var, Atom *value, Atom *atom) {
    Bindings bindings;
    bindings_init(&bindings);
    Atom *result = bindings_add_var(&bindings, var, value)
        ? bindings_apply_if_vars(&bindings, arena, atom) : NULL;
    bindings_free(&bindings);
    return result;
}

/* A function answering Empty answers nothing, and one answering
 * NotReducible leaves its call to HE: both are the canonical evaluator's to
 * answer. */
static bool prepared_pure_no_answer_here(const Atom *value) {
    return atom_is_symbol_id((Atom *)value, g_builtin_syms.empty) ||
        atom_is_symbol_id((Atom *)value, g_builtin_syms.not_reducible);
}

/* Whether `call` is a call of a macro definition that takes every argument
 * as written and whose body is NotReducible: the call answers itself. */
static bool prepared_pure_written_constructor(
    CettaPreparedPureProgram *program, Atom *call) {
    HeMacroArgument arguments[HE_MACRO_MAX_ARITY];
    bool answers_syntax = false;
    if (!he_macro_signature(program->space, call, arguments,
                            &answers_syntax) ||
        !answers_syntax)
        return false;
    for (CettaExprLen i = 0u; i + 1u < call->expr.len; i++) {
        if (arguments[i] != HE_MACRO_ARGUMENT_WRITTEN)
            return false;
    }
    Atom *equation = space_single_linear_equation(
        program->space, call->expr.elems[0]->sym_id);
    return equation && equation->kind == ATOM_EXPR &&
        equation->expr.len == 3u &&
        atom_is_symbol_id(equation->expr.elems[2],
                          g_builtin_syms.not_reducible);
}

/* Whether HE evaluates `syntax` to itself: a value; a symbol no equation
 * names; an expression whose head is inert and whose elements are, or that
 * calls a written constructor (quote). */
static bool prepared_pure_syntax_is_inert(
    CettaPreparedPureProgram *program, Atom *syntax, uint32_t depth) {
    if (depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return false;
    if (syntax->kind == ATOM_SYMBOL)
        return !space_equations_may_match_known_head(
            program->space, syntax->sym_id);
    if (syntax->kind != ATOM_EXPR || syntax->expr.len == 0u)
        return true;
    if (prepared_pure_head_role(program, syntax) != PREPARED_PURE_HEAD_INERT)
        return syntax->expr.elems[0]->kind == ATOM_SYMBOL &&
            prepared_pure_written_constructor(program, syntax);
    for (CettaExprIndex i = 1u; i < syntax->expr.len; i++) {
        if (!prepared_pure_syntax_is_inert(
                program, syntax->expr.elems[i], depth + 1u))
            return false;
    }
    return true;
}

/* `syntax` as data: never evaluated, each variable of it the value the
 * program holds there. */
static bool prepared_pure_compile_syntax(
    CettaPreparedPureProgram *program, PreparedPureCompileContext *context,
    Atom *syntax, uint32_t depth, uint32_t *node_out) {
    if (depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return prepared_pure_reject(program, "syntax is too deep", syntax);
    if (syntax->kind == ATOM_VAR) {
        const PreparedPureHeldSyntax *held = prepared_pure_held_binding(context, syntax->var_id);
        if (held)
            return prepared_pure_compile_held_read(
                program, context, held, false, depth + 1u, node_out);
        uint32_t slot = 0u;
        if (!prepared_pure_context_lookup(context, syntax->var_id, &slot))
            return prepared_pure_reject(
                program, "answered syntax holds an unbound variable", syntax);
        return prepared_pure_add_node(
            program,
            (PreparedPureNode){
                .kind = PREPARED_PURE_SLOT,
                .auxiliary = slot,
            },
            NULL, 0u, node_out);
    }
    if (syntax->kind != ATOM_EXPR || !atom_has_vars(syntax))
        return prepared_pure_add_node(
            program,
            (PreparedPureNode){
                .kind = PREPARED_PURE_LITERAL,
                .atom = syntax,
            },
            NULL, 0u, node_out);
    if (syntax->expr.len > UINT32_MAX ||
        !cetta_expr_len_mul_fits_size(syntax->expr.len, sizeof(uint32_t)))
        return false;
    uint32_t *children = malloc(sizeof(*children) * syntax->expr.len);
    if (!children)
        return false;
    bool ok = true;
    for (CettaExprIndex i = 0u; ok && i < syntax->expr.len; i++)
        ok = prepared_pure_compile_syntax(
            program, context, syntax->expr.elems[i], depth + 1u,
            &children[i]);
    ok = ok && prepared_pure_add_node(
        program, (PreparedPureNode){.kind = PREPARED_PURE_BUILD,
            .auxiliary = PREPARED_PURE_BUILD_SYNTAX},
        children, (uint32_t)syntax->expr.len, node_out);
    free(children);
    return ok;
}

static bool prepared_pure_compile_delivery(
    CettaPreparedPureProgram *program, PreparedPureCompileContext *context,
    Atom *value, const PreparedPureDelivery *delivery, uint32_t depth,
    uint32_t *node_out) {
    if (depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return prepared_pure_reject(program, "function is too deep", value);
    if (delivery->kind == PREPARED_PURE_DELIVER_CHAIN) {
        Arena *arena = prepared_pure_syntax_arena(program);
        Atom *next = arena ? prepared_pure_substitute_var(
            arena, delivery->var, value, delivery->template_atom) : NULL;
        return next && prepared_pure_compile_function(
            program, context, next, delivery->outer, depth + 1u, node_out);
    }
    if (prepared_pure_no_answer_here(value))
        return prepared_pure_add_node(
            program, (PreparedPureNode){.kind = PREPARED_PURE_DECLINE},
            NULL, 0u, node_out);
    /* A value the program holds is final, so syntax it answers must be
     * what HE would make of it again: a callee given it, or a let's body,
     * evaluates it once more. */
    if (delivery->kind == PREPARED_PURE_DELIVER_SYNTAX)
        return prepared_pure_syntax_is_inert(program, value, 0u)
            ? prepared_pure_compile_syntax(
                  program, context, value, depth + 1u, node_out)
            : prepared_pure_reject(
                  program, "answered syntax is evaluated where it is used",
                  value);
    if (delivery->var) {
        Arena *arena = prepared_pure_syntax_arena(program);
        value = arena ? prepared_pure_substitute_var(
            arena, delivery->var, value, delivery->template_atom) : NULL;
        if (!value)
            return false;
        if (prepared_pure_no_answer_here(value))
            return prepared_pure_add_node(
                program, (PreparedPureNode){.kind = PREPARED_PURE_DECLINE},
                NULL, 0u, node_out);
    }
    return prepared_pure_compile_eval(
        program, context, value, NULL, depth + 1u, node_out);
}

/* One evaluation step of `call`, decided at compile time: the one equation
 * of its head whose left side the call's syntax matches, its right side
 * instantiated afresh under the match; NotReducible when the syntax matches
 * none; DYNAMIC when the syntax cannot decide or two equations match.  The
 * equation's variables become the expansion's for the rest of the
 * expansion. */
static HeMinimalFold prepared_pure_fold_step(
    CettaPreparedPureProgram *program,
    const PreparedPureCompileContext *context, Atom *call, Arena *arena,
    Atom **result_out) {
    SymbolId head = atom_head_symbol_id(call);
    bool defined = false;
    if (head == SYMBOL_ID_NONE || call->kind != ATOM_EXPR ||
        space_query_effect_for_head(program->space, head, &defined) !=
            CETTA_GSLT_QUERY_EFFECT_PURE || !defined)
        return HE_MINIMAL_FOLD_DYNAMIC;
    SpaceEquationCursor cursor;
    if (!space_equation_cursor_init(program->space, head, &cursor))
        return HE_MINIMAL_FOLD_DYNAMIC;
    PreparedPureFoldScope scope = {.program = program, .context = context};
    Atom *selected = NULL;
    for (;;) {
        SpaceEquationOccurrenceId id;
        SpaceEquationCursorStep step =
            space_equation_cursor_next(&cursor, &id);
        if (step == SPACE_EQUATION_CURSOR_END)
            break;
        SpaceEquationOccurrence occurrence = {0};
        if (step != SPACE_EQUATION_CURSOR_ITEM ||
            !space_equation_occurrence_resolve(id, &occurrence) ||
            !occurrence.equation)
            return HE_MINIMAL_FOLD_DYNAMIC;
        Atom *fresh = cetta_instantiate_frame_syntax(
            arena, occurrence.equation);
        if (!fresh || fresh->kind != ATOM_EXPR || fresh->expr.len != 3u ||
            !atom_is_symbol_id(fresh->expr.elems[0], g_builtin_syms.equals) ||
            fresh->expr.elems[1]->kind != ATOM_EXPR ||
            fresh->expr.elems[1]->expr.len == 0u ||
            !atom_is_symbol_id(fresh->expr.elems[1]->expr.elems[0], head) ||
            !prepared_pure_collect_expansion_vars(program, fresh, 0u))
            return HE_MINIMAL_FOLD_DYNAMIC;
        Bindings matched;
        bindings_init(&matched);
        HeMinimalFold fold = he_minimal_fold_unify(
            fresh->expr.elems[1], call, &matched, arena,
            prepared_pure_fold_metavariable, &scope);
        Atom *rewritten = fold == HE_MINIMAL_FOLD_STATIC
            ? bindings_apply_if_vars(&matched, arena, fresh->expr.elems[2])
            : NULL;
        bindings_free(&matched);
        if (fold == HE_MINIMAL_FOLD_DYNAMIC ||
            (fold == HE_MINIMAL_FOLD_STATIC && (!rewritten || selected)))
            return HE_MINIMAL_FOLD_DYNAMIC;
        if (fold == HE_MINIMAL_FOLD_STATIC)
            selected = rewritten;
    }
    *result_out = selected
        ? selected : atom_symbol_id(arena, g_builtin_syms.not_reducible);
    return *result_out ? HE_MINIMAL_FOLD_STATIC : HE_MINIMAL_FOLD_DYNAMIC;
}

/* A unify only a run decides, in a function body: a pattern test of the
 * operand holding a value chooses between the then branch, under the
 * pattern's bind, and the else branch, both in the body's continuation. */
static bool prepared_pure_compile_function_unify(
    CettaPreparedPureProgram *program, PreparedPureCompileContext *context,
    Atom *body, const PreparedPureDelivery *delivery, uint32_t depth,
    uint32_t *node_out) {
    uint32_t value_index = prepared_pure_unify_value_side(context, body);
    if (value_index == 0u)
        return prepared_pure_reject(
            program, "neither unify operand holds a value", body);
    Atom *pattern = body->expr.elems[value_index == 1u ? 2u : 1u];
    PreparedPureAlternatives alternatives =
        prepared_pure_alternatives_begin(context);
    uint32_t else_node = 0u;
    if (!prepared_pure_compile_function(
            program, context, body->expr.elems[4], delivery, depth + 1u,
            &else_node))
        return false;
    prepared_pure_alternatives_next(context, &alternatives);
    uint32_t target = 0u;
    if (!prepared_pure_compile_template(
            program, context, body->expr.elems[value_index], NULL,
            depth + 1u, true, &target))
        return prepared_pure_reject(
            program, "unify value is outside the fragment",
            body->expr.elems[value_index]);
    size_t saved_bindings = context->len;
    uint32_t saved_next_slot = context->next_slot;
    uint32_t test_pattern = 0u;
    if (!prepared_pure_compile_bind_pattern(
            program, context, pattern, &test_pattern))
        return false;
    context->len = saved_bindings;
    context->next_slot = saved_next_slot;
    const PreparedPureBindPattern *tested =
        &program->bind_patterns[test_pattern];
    for (uint32_t i = 0u; i < tested->var_count; i++) {
        if (program->bind_vars[tested->first_var + i].prebound)
            return prepared_pure_reject(
                program, "unify pattern compares a bound variable", pattern);
    }
    uint32_t test = 0u;
    if (!prepared_pure_add_node(
            program,
            (PreparedPureNode){
                .kind = PREPARED_PURE_OBSERVE,
                .auxiliary = PREPARED_PURE_OBSERVE_PATTERN_TEST |
                             test_pattern,
            },
            &target, 1u, &test))
        return false;
    uint32_t bind_pattern = 0u;
    if (!prepared_pure_compile_bind_pattern(
            program, context, pattern, &bind_pattern))
        return false;
    uint32_t then_body = 0u;
    bool then_ok = prepared_pure_compile_function(
        program, context, body->expr.elems[3], delivery, depth + 1u,
        &then_body);
    prepared_pure_context_end_scope(context, saved_bindings);
    prepared_pure_alternatives_end(context, &alternatives);
    if (!then_ok)
        return false;
    uint32_t bound[2] = {target, then_body};
    uint32_t then_node = 0u;
    if (!prepared_pure_add_node(
            program,
            (PreparedPureNode){
                .kind = PREPARED_PURE_BIND,
                .auxiliary = bind_pattern,
            },
            bound, 2u, &then_node))
        return false;
    uint32_t branch[3] = {test, then_node, else_node};
    return prepared_pure_add_node(
        program, (PreparedPureNode){.kind = PREPARED_PURE_IF},
        branch, 3u, node_out);
}

/* A function's body, in its continuation: a return delivers its syntax; a
 * chain runs its computation (folded, one evaluation step of a function
 * whose returns continue in the chain's template, or a value operation)
 * and continues in its template; a unify the syntax decides continues in
 * its branch, and one it does not is a pattern test whose two branches
 * share the continuation. */
static bool prepared_pure_compile_function(
    CettaPreparedPureProgram *program, PreparedPureCompileContext *context,
    Atom *body, const PreparedPureDelivery *delivery, uint32_t depth,
    uint32_t *node_out) {
    if (!body || depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return prepared_pure_reject(program, "function is too deep", body);
    Arena *arena = prepared_pure_syntax_arena(program);
    if (!arena)
        return false;
    PreparedPureFoldScope scope = {.program = program, .context = context};
    SymbolId head = atom_head_symbol_id(body);
    CettaExprLen len = body->kind == ATOM_EXPR ? body->expr.len : 0u;
    if (head == g_builtin_syms.return_text && len == 2u)
        return prepared_pure_compile_delivery(
            program, context, body->expr.elems[1], delivery, depth + 1u,
            node_out);
    if (head == g_builtin_syms.function && len == 2u)
        return prepared_pure_compile_function(
            program, context, body->expr.elems[1], delivery, depth + 1u,
            node_out);
    if (head == g_builtin_syms.chain && len == 4u &&
        body->expr.elems[2]->kind == ATOM_VAR) {
        Atom *nested = body->expr.elems[1];
        Atom *var = body->expr.elems[2];
        Atom *rest = body->expr.elems[3];
        Atom *step = NULL;
        bool grounded_step = false;
        if (atom_head_symbol_id(nested) == g_builtin_syms.eval &&
            nested->expr.len == 2u) {
            Atom *call = nested->expr.elems[1];
            SymbolId call_head = atom_head_symbol_id(call);
            CettaExprLen call_arity = call->kind == ATOM_EXPR &&
                    call->expr.len > 0u
                ? call->expr.len - 1u : 0u;
            /* One evaluation step of a grounded operation is its value. */
            grounded_step = call_head != SYMBOL_ID_NONE &&
                (cetta_prepared_pure_intrinsic_program(
                     call_head, call_arity, NULL) ||
                 prepared_pure_register_program(
                     program, call_head, call_arity, NULL, NULL));
            if (grounded_step) {
                /* compiled as a value bind below */
            } else if (call_head == g_builtin_syms.if_equal &&
                call->expr.len == 5u) {
                PreparedPureStaticEqual equal = prepared_pure_static_equal(
                    call->expr.elems[1], call->expr.elems[2], 0u);
                if (equal == PREPARED_PURE_EQUAL_UNKNOWN)
                    return prepared_pure_reject(
                        program, "if-equal over values is outside the fragment",
                        call);
                step = call->expr.elems[equal == PREPARED_PURE_EQUAL_SAME
                                            ? 3u : 4u];
            } else if (prepared_pure_fold_step(
                           program, context, call, arena, &step) !=
                       HE_MINIMAL_FOLD_STATIC) {
                return prepared_pure_reject(
                    program, "evaluation step is outside the fragment", call);
            }
            if (step && atom_head_symbol_id(step) == g_builtin_syms.function &&
                step->kind == ATOM_EXPR && step->expr.len == 2u) {
                PreparedPureDelivery chained = {
                    .kind = PREPARED_PURE_DELIVER_CHAIN,
                    .var = var,
                    .template_atom = rest,
                    .outer = delivery,
                };
                return prepared_pure_compile_function(
                    program, context, step->expr.elems[1], &chained,
                    depth + 1u, node_out);
            }
        } else if (he_minimal_fold_instruction(
                       nested, arena, prepared_pure_fold_metavariable,
                       &scope, &step) != HE_MINIMAL_FOLD_STATIC) {
            step = NULL;
        }
        if (step) {
            Atom *next = prepared_pure_substitute_var(arena, var, step, rest);
            return next && prepared_pure_compile_function(
                program, context, next, delivery, depth + 1u, node_out);
        }
        SymbolId nested_head = atom_head_symbol_id(nested);
        bool value_operation = grounded_step ||
            (nested_head == g_builtin_syms.decons_atom &&
             nested->expr.len == 2u &&
             nested->expr.elems[1]->kind == ATOM_VAR) ||
            (nested_head == g_builtin_syms.cons_atom &&
             nested->expr.len == 3u &&
             nested->expr.elems[2]->kind == ATOM_VAR);
        if (!value_operation)
            return prepared_pure_reject(
                program, "chain's computation is outside the fragment",
                nested);
        uint32_t bound = 0u;
        if (!prepared_pure_compile_eval(
                program, context, nested, NULL, depth + 1u, &bound))
            return false;
        size_t saved_bindings = context->len;
        uint32_t pattern_index = 0u;
        if (!prepared_pure_compile_bind_pattern(
                program, context, var, &pattern_index))
            return false;
        uint32_t continued = 0u;
        bool ok = prepared_pure_compile_function(
            program, context, rest, delivery, depth + 1u, &continued);
        /* A chain's variable is its template's alone. */
        context->len = saved_bindings;
        if (!ok)
            return false;
        uint32_t children[2] = {bound, continued};
        return prepared_pure_add_node(
            program,
            (PreparedPureNode){
                .kind = PREPARED_PURE_BIND,
                .auxiliary = pattern_index,
            },
            children, 2u, node_out);
    }
    if (head == g_builtin_syms.unify && len == 5u) {
        Bindings matched;
        bindings_init(&matched);
        HeMinimalFold fold = he_minimal_fold_unify(
            body->expr.elems[1], body->expr.elems[2], &matched, arena,
            prepared_pure_fold_metavariable, &scope);
        Atom *chosen = fold == HE_MINIMAL_FOLD_STATIC
            ? bindings_apply_if_vars(&matched, arena, body->expr.elems[3])
            : fold == HE_MINIMAL_FOLD_MISMATCH ? body->expr.elems[4] : NULL;
        bindings_free(&matched);
        if (chosen)
            return prepared_pure_compile_function(
                program, context, chosen, delivery, depth + 1u, node_out);
        return prepared_pure_compile_function_unify(
            program, context, body, delivery, depth, node_out);
    }
    return prepared_pure_reject(
        program, "function body is outside the fragment", body);
}

/* What a macro call answers once its evaluated arguments hold their values.
 * Where its range is not Atom, its body evaluated.  Where it is, the body
 * runs and the syntax it answers goes to `delivery`: as it is, or to the
 * callee given it.  A body of NotReducible leaves the call itself, with the
 * values of its evaluated arguments. */
static bool prepared_pure_compile_expansion_body(
    CettaPreparedPureProgram *program, PreparedPureCompileContext *context,
    const HeMacroExpansion *expansion, Atom *call,
    const PreparedPureDelivery *delivery, uint32_t depth,
    uint32_t *node_out) {
    if (!expansion->answers_syntax)
        return prepared_pure_compile_eval(
            program, context, expansion->body, NULL, depth + 1u, node_out);
    PreparedPureDelivery as_written = {.kind = PREPARED_PURE_DELIVER_SYNTAX};
    if (!delivery)
        delivery = &as_written;
    Atom *body = expansion->body;
    if (atom_is_symbol_id(body, g_builtin_syms.not_reducible)) {
        Arena *arena = prepared_pure_syntax_arena(program);
        CettaExprLen len = call->expr.len;
        Atom **elems = arena
            ? arena_alloc(arena, sizeof(*elems) * (size_t)len) : NULL;
        if (!elems)
            return false;
        elems[0] = call->expr.elems[0];
        for (CettaExprLen i = 1u; i < len; i++)
            elems[i] = expansion->arguments[i - 1u] ==
                    HE_MACRO_ARGUMENT_EVALUATED
                ? expansion->lhs->expr.elems[i] : call->expr.elems[i];
        Atom *unreduced = atom_expr(arena, elems, len);
        return unreduced && prepared_pure_compile_delivery(
            program, context, unreduced, delivery, depth + 1u, node_out);
    }
    if (atom_head_symbol_id(body) == g_builtin_syms.function &&
        body->expr.len == 2u)
        return prepared_pure_compile_function(
            program, context, body->expr.elems[1], delivery, depth + 1u,
            node_out);
    return prepared_pure_compile_delivery(
        program, context, body, delivery, depth + 1u, node_out);
}

/* The expansion's body under its arguments from `next` on: an evaluated one
 * binds its fresh parameter to its value, as HE evaluates such an argument
 * before the call; a variable given to an Expression parameter holds a
 * value HE requires to be an expression, and any other value leaves the
 * call to the canonical evaluator, which answers HE's argument type error. */
static bool prepared_pure_compile_expansion(
    CettaPreparedPureProgram *program, PreparedPureCompileContext *context,
    const HeMacroExpansion *expansion, Atom *call, const void *call_view,
    const PreparedPureDelivery *delivery, CettaExprLen next, uint32_t depth,
    uint32_t *node_out) {
    CettaExprLen arity = call->expr.len - 1u;
    while (next < arity &&
           expansion->arguments[next] == HE_MACRO_ARGUMENT_WRITTEN)
        next++;
    if (next == arity)
        return prepared_pure_compile_expansion_body(
            program, context, expansion, call, delivery, depth, node_out);
    if (expansion->arguments[next] == HE_MACRO_ARGUMENT_EXPRESSION_VALUE) {
        uint32_t value = 0u;
        if (!prepared_pure_compile_template(
                program, context, call->expr.elems[next + 1u],
                prepared_pure_source_child(program, call_view, next + 1u),
                depth + 1u, true, &value))
            return false;
        uint32_t test = 0u;
        if (!prepared_pure_add_node(
                program,
                (PreparedPureNode){
                    .kind = PREPARED_PURE_OBSERVE,
                    .auxiliary = PREPARED_PURE_OBSERVE_ATOM_EXPRESSION,
                },
                &value, 1u, &test))
            return false;
        uint32_t rest = 0u;
        if (!prepared_pure_compile_expansion(
                program, context, expansion, call, call_view, delivery,
                next + 1u, depth + 1u, &rest))
            return false;
        uint32_t declined = 0u;
        if (!prepared_pure_add_node(
                program, (PreparedPureNode){.kind = PREPARED_PURE_DECLINE},
                NULL, 0u, &declined))
            return false;
        uint32_t branch[3] = {test, rest, declined};
        return prepared_pure_add_node(
            program, (PreparedPureNode){.kind = PREPARED_PURE_IF},
            branch, 3u, node_out);
    }
    uint32_t bound = 0u;
    if (!prepared_pure_compile_eval(
            program, context, call->expr.elems[next + 1u],
            prepared_pure_source_child(program, call_view, next + 1u),
            depth + 1u, &bound))
        return false;
    size_t saved_bindings = context->len;
    uint32_t pattern_index = 0u;
    if (!prepared_pure_compile_bind_pattern(
            program, context, expansion->lhs->expr.elems[next + 1u],
            &pattern_index))
        return false;
    uint32_t rest = 0u;
    bool ok = prepared_pure_compile_expansion(
        program, context, expansion, call, call_view, delivery, next + 1u,
        depth + 1u, &rest);
    prepared_pure_context_end_scope(context, saved_bindings);
    if (!ok)
        return false;
    uint32_t children[2] = {bound, rest};
    return prepared_pure_add_node(
        program,
        (PreparedPureNode){
            .kind = PREPARED_PURE_BIND,
            .auxiliary = pattern_index,
        },
        children, 2u, node_out);
}

/* A call of a macro definition with one equation over distinct variables
 * is expanded where it is: the equation with fresh variables, each argument
 * taken as written substituted for its parameter, the others bound to their
 * values.  The definition read is the one the program is pinned to.
 * *expanded tells whether the call was a macro call. */
static bool prepared_pure_try_expand_macro(
    CettaPreparedPureProgram *program, PreparedPureCompileContext *context,
    Atom *source, const void *source_view,
    const PreparedPureDelivery *delivery, uint32_t depth,
    uint32_t *node_out, bool *expanded) {
    *expanded = false;
    if (!eval_current_language_id || eval_current_language_id() != CETTA_LANGUAGE_HE ||
        program->call_mode != CETTA_GSLT_PURE_CALL_EAGER ||
        prepared_pure_wants_answers(program))
        return true;
    Arena *arena = prepared_pure_syntax_arena(program);
    HeMacroExpansion expansion;
    HeMacroExpandResult expand = arena
        ? he_macro_expand(program->space, arena, source, &expansion)
        : HE_MACRO_NOT_A_MACRO;
    if (expand == HE_MACRO_NOT_A_MACRO)
        return true;
    *expanded = true;
    if (expand != HE_MACRO_EXPANDED)
        return prepared_pure_reject(
            program, "macro definition cannot be instantiated", source);
    if (program->expansion_depth >= PREPARED_PURE_MAX_EXPANSION_DEPTH)
        return prepared_pure_reject(
            program, "macro expansion is too deep", source);
    size_t expansion_vars = program->expansion_var_len;
    if (!prepared_pure_collect_expansion_vars(
            program, expansion.fresh, 0u)) {
        program->expansion_var_len = expansion_vars;
        return prepared_pure_reject(
            program, "macro definition's variables cannot be recorded",
            source);
    }
    program->expansion_depth++;
    bool ok = prepared_pure_compile_expansion(
        program, context, &expansion, source, source_view, delivery, 0u,
        depth, node_out);
    program->expansion_depth--;
    program->expansion_var_len = expansion_vars;
    return ok;
}

/* Whether `head` takes every argument as a value and answers a value it is
 * given no type for: untyped at `arity`, or one signature of %Undefined%
 * and type variables of their own. */
static bool prepared_pure_head_takes_values(
    Space *space, SymbolId head, CettaExprLen arity) {
    if (space_head_call_untyped(space, head, arity))
        return true;
    uint8_t classes[66];
    if (!prepared_pure_value_signature(space, head, arity, classes))
        return false;
    for (CettaExprLen i = 0u; i <= arity; i++) {
        if (classes[i] != PREPARED_PURE_VALUE_UNDEFINED)
            return false;
    }
    return true;
}

/* g's parameters from `next` on: each argument but the one that answers
 * syntax binds its parameter to its value, as HE evaluates it before the
 * call; that one then expands, and each syntax it answers stands for its
 * parameter in g's body, which is evaluated. */
static bool prepared_pure_compile_syntax_consumer(
    CettaPreparedPureProgram *program, PreparedPureCompileContext *context,
    Atom *call, Atom *lhs, Atom *body, CettaExprLen syntax_index,
    CettaExprLen next, uint32_t depth, uint32_t *node_out) {
    CettaExprLen arity = call->expr.len - 1u;
    if (next == syntax_index)
        next++;
    if (next >= arity) {
        PreparedPureDelivery into_body = {
            .kind = PREPARED_PURE_DELIVER_EVAL,
            .var = lhs->expr.elems[syntax_index + 1u],
            .template_atom = body,
        };
        bool expanded = false;
        Atom *argument = call->expr.elems[syntax_index + 1u];
        if (!prepared_pure_try_expand_macro(
                program, context, argument, NULL, &into_body, depth + 1u,
                node_out, &expanded))
            return false;
        return expanded || prepared_pure_reject(
            program, "an argument that answers syntax did not expand",
            argument);
    }
    uint32_t bound = 0u;
    if (!prepared_pure_compile_eval(
            program, context, call->expr.elems[next + 1u], NULL,
            depth + 1u, &bound))
        return false;
    size_t saved_bindings = context->len;
    uint32_t pattern_index = 0u;
    if (!prepared_pure_compile_bind_pattern(
            program, context, lhs->expr.elems[next + 1u], &pattern_index))
        return false;
    uint32_t rest = 0u;
    bool ok = prepared_pure_compile_syntax_consumer(
        program, context, call, lhs, body, syntax_index, next + 1u,
        depth + 1u, &rest);
    prepared_pure_context_end_scope(context, saved_bindings);
    if (!ok)
        return false;
    uint32_t children[2] = {bound, rest};
    return prepared_pure_add_node(
        program,
        (PreparedPureNode){
            .kind = PREPARED_PURE_BIND,
            .auxiliary = pattern_index,
        },
        children, 2u, node_out);
}

/* A call (g ... A ...) whose argument A calls a macro definition with range
 * Atom: HE evaluates g's other arguments, gives g the syntax A answers as
 * that argument's value, and evaluates what g answers.  Where g is one
 * equation over distinct variables that takes values and answers a value,
 * its body compiles in each of A's returns, the returned syntax in place of
 * its parameter.  *inlined tells whether the call was such a call. */
static bool prepared_pure_try_inline_syntax_consumer(
    CettaPreparedPureProgram *program, PreparedPureCompileContext *context,
    Atom *call, uint32_t depth, uint32_t *node_out, bool *inlined) {
    *inlined = false;
    if (!eval_current_language_id || eval_current_language_id() != CETTA_LANGUAGE_HE ||
        program->call_mode != CETTA_GSLT_PURE_CALL_EAGER ||
        prepared_pure_wants_answers(program) ||
        call->kind != ATOM_EXPR || call->expr.len < 2u ||
        call->expr.elems[0]->kind != ATOM_SYMBOL)
        return true;
    CettaExprLen arity = call->expr.len - 1u;
    CettaExprLen syntax_index = arity;
    for (CettaExprLen i = 0u; i < arity; i++) {
        HeMacroArgument arguments[HE_MACRO_MAX_ARITY];
        bool answers_syntax = false;
        Atom *argument = call->expr.elems[i + 1u];
        if (argument->kind != ATOM_EXPR ||
            !he_macro_signature(program->space, argument, arguments,
                                &answers_syntax) ||
            !answers_syntax)
            continue;
        if (syntax_index != arity)
            return true;
        syntax_index = i;
    }
    SymbolId head = call->expr.elems[0]->sym_id;
    prepared_pure_note_read_head(program, head);
    if (syntax_index == arity ||
        !prepared_pure_head_takes_values(program->space, head, arity))
        return true;
    Atom *equation = space_single_linear_equation(program->space, head);
    Arena *arena = prepared_pure_syntax_arena(program);
    Atom *fresh = equation && arena
        ? cetta_instantiate_frame_syntax(arena, equation) : NULL;
    Atom *lhs = fresh && fresh->kind == ATOM_EXPR && fresh->expr.len == 3u
        ? fresh->expr.elems[1] : NULL;
    if (!lhs || lhs->kind != ATOM_EXPR ||
        lhs->expr.len != (CettaExprLen)(arity + 1u))
        return true;
    *inlined = true;
    if (program->expansion_depth >= PREPARED_PURE_MAX_EXPANSION_DEPTH)
        return prepared_pure_reject(
            program, "macro expansion is too deep", call);
    size_t expansion_vars = program->expansion_var_len;
    if (!prepared_pure_collect_expansion_vars(program, fresh, 0u)) {
        program->expansion_var_len = expansion_vars;
        return prepared_pure_reject(
            program, "definition's variables cannot be recorded", call);
    }
    program->expansion_depth++;
    bool ok = prepared_pure_compile_syntax_consumer(
        program, context, call, lhs, fresh->expr.elems[2], syntax_index,
        0u, depth, node_out);
    program->expansion_depth--;
    program->expansion_var_len = expansion_vars;
    return ok;
}

/* The first occurrence of each distinct variable of `term`, appended to
 * `vars`. */
static bool prepared_pure_term_vars(
    Atom *term, Atom ***vars, size_t *len, size_t *capacity,
    uint32_t depth) {
    if (!term || depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return false;
    if (term->kind == ATOM_VAR) {
        for (size_t i = 0u; i < *len; i++) {
            if (var_id_eq((*vars)[i]->var_id, term->var_id))
                return true;
        }
        if (!prepared_pure_reserve(
                (void **)vars, sizeof(**vars), capacity, *len + 1u))
            return false;
        (*vars)[(*len)++] = term;
        return true;
    }
    if (term->kind != ATOM_EXPR)
        return true;
    for (CettaExprIndex i = 0u; i < term->expr.len; i++) {
        if (!prepared_pure_term_vars(
                term->expr.elems[i], vars, len, capacity, depth + 1u))
            return false;
    }
    return true;
}

/* `body` where no variable of `term` holds an expression, which declines
 * otherwise: one test of each variable's value, outermost first. */
static bool prepared_pure_guard_values_not_expressions(
    CettaPreparedPureProgram *program, PreparedPureCompileContext *context,
    Atom *term, uint32_t body, uint32_t depth, uint32_t *node_out) {
    Atom **vars = NULL;
    size_t len = 0u;
    size_t capacity = 0u;
    if (!prepared_pure_term_vars(term, &vars, &len, &capacity, depth)) {
        free(vars);
        return prepared_pure_reject(
            program, "eval term's variables cannot be recorded", term);
    }
    uint32_t guarded = body;
    bool ok = true;
    for (size_t i = len; ok && i > 0u; i--) {
        uint32_t value = 0u;
        uint32_t test = 0u;
        uint32_t declined = 0u;
        ok = prepared_pure_compile_template(
                 program, context, vars[i - 1u], NULL, depth + 1u, false,
                 &value) &&
            prepared_pure_add_node(
                program,
                (PreparedPureNode){
                    .kind = PREPARED_PURE_OBSERVE,
                    .auxiliary = PREPARED_PURE_OBSERVE_ATOM_EXPRESSION,
                },
                &value, 1u, &test) &&
            prepared_pure_add_node(
                program, (PreparedPureNode){.kind = PREPARED_PURE_DECLINE},
                NULL, 0u, &declined);
        if (ok) {
            uint32_t branch[3] = {test, declined, guarded};
            ok = prepared_pure_add_node(
                program, (PreparedPureNode){.kind = PREPARED_PURE_IF},
                branch, 3u, &guarded);
        }
    }
    free(vars);
    if (ok)
        *node_out = guarded;
    return ok;
}

/* Whether `source`, a ground HE expression, is data all the way down: each
 * subexpression headed by a symbol that no rule defines and no declaration
 * types, each leaf a scalar or a symbol the dialect does not keep for its own
 * evaluator.  Evaluated, it is itself, so it compiles as the literal it is;
 * compiled part by part, a value sharing its subterms would compile once per
 * path to each. */
static bool prepared_pure_ground_data(CettaPreparedPureProgram *program,
                                      Atom *source) {
    /* HE's: a dialect whose lowering decides what an expression denotes
     * (PeTTa's list forms) is compiled part by part. */
    if (!eval_current_language_id ||
        eval_current_language_id() != CETTA_LANGUAGE_HE)
        return false;
    if (!source || source->kind != ATOM_EXPR || source->expr.len == 0u ||
        atom_has_vars(source) || atom_has_registry_refs(source) ||
        atom_has_identity_grounded(source) ||
        (source->flags & ATOM_FLAG_HAS_THREAD_LOCAL_RESOURCE))
        return false;
    Atom **stack = NULL;
    size_t len = 0u, cap = 0u;
    AtomVisitSet seen = {0};
    bool fault = false;
    bool data = prepared_pure_reserve(
        (void **)&stack, sizeof(*stack), &cap, 1u);
    if (data)
        stack[len++] = source;
    while (data && len > 0u) {
        Atom *node = stack[--len];
        if (node->kind == ATOM_SYMBOL) {
            CettaPreparedPureExpressionView view = {0};
            data = !program->expression_view ||
                program->expression_view(node, NULL, &view) !=
                    CETTA_PREPARED_PURE_EXPRESSION_CANONICAL_ONLY;
            continue;
        }
        if (node->kind == ATOM_GROUNDED) {
            switch (node->ground.gkind) {
            case GV_INT: case GV_FLOAT: case GV_BOOL: case GV_STRING:
            case GV_BIGINT: case GV_RATIONAL:
                continue;
            default:
                data = false;
                continue;
            }
        }
        if (node->kind != ATOM_EXPR || node->expr.len == 0u) {
            data = node->kind == ATOM_EXPR;
            continue;
        }
        if (node != source && !fault &&
            !atom_visit_set_add(&seen, node, &fault) && !fault)
            continue;
        Atom *head = node->expr.elems[0];
        SpaceTheoryView view = space_theory_view_borrow(program->space);
        if (head && head->kind == ATOM_SYMBOL)
            prepared_pure_note_read_head(program, head->sym_id);
        if (!head || head->kind != ATOM_SYMBOL ||
            prepared_pure_head_role(program, node) != PREPARED_PURE_HEAD_INERT ||
            space_theory_view_head_declares_type(&view, head->sym_id) ||
            !prepared_pure_reserve((void **)&stack, sizeof(*stack), &cap,
                                   len + node->expr.len)) {
            data = false;
            continue;
        }
        for (CettaExprIndex i = 1u; i < node->expr.len; i++)
            stack[len++] = node->expr.elems[i];
    }
    free(stack);
    atom_visit_set_free(&seen);
    return data;
}

/* One arm of a selection over the value `held` names: a pattern test of
 * that value chooses between the arm's body, under the pattern's bind, and
 * `otherwise`, the arms after it. */
static bool prepared_pure_compile_select_arm(
    CettaPreparedPureProgram *program, PreparedPureCompileContext *context,
    Atom *held, Atom *arm, const void *arm_view, uint32_t otherwise,
    uint32_t depth, uint32_t *node_out) {
    Atom *pattern = arm->expr.elems[0];
    uint32_t target = 0u;
    if (!prepared_pure_compile_template(
            program, context, held, NULL, depth + 1u, true, &target))
        return false;
    size_t saved_bindings = context->len;
    uint32_t saved_next_slot = context->next_slot;
    uint32_t test_pattern = 0u;
    if (!prepared_pure_compile_inert_bind_pattern(
            program, context, pattern,
            prepared_pure_source_child(program, arm_view, 0u),
            &test_pattern))
        return prepared_pure_reject(
            program, "selection pattern is outside the fragment", pattern);
    context->len = saved_bindings;
    context->next_slot = saved_next_slot;
    /* The test reads only its value: a pattern that compares against a
     * variable bound before it is left to the canonical evaluator. */
    const PreparedPureBindPattern *tested =
        &program->bind_patterns[test_pattern];
    for (uint32_t i = 0u; i < tested->var_count; i++) {
        if (program->bind_vars[tested->first_var + i].prebound)
            return prepared_pure_reject(
                program, "selection pattern compares a bound variable",
                pattern);
    }
    uint32_t test = 0u;
    if (!prepared_pure_add_node(
            program,
            (PreparedPureNode){
                .kind = PREPARED_PURE_OBSERVE,
                .auxiliary = PREPARED_PURE_OBSERVE_PATTERN_TEST |
                             test_pattern,
            },
            &target, 1u, &test))
        return false;
    uint32_t bind_pattern = 0u;
    if (!prepared_pure_compile_bind_pattern(
            program, context, pattern, &bind_pattern))
        return false;
    uint32_t body = 0u;
    bool body_ok = prepared_pure_compile_eval(
        program, context, arm->expr.elems[1],
        prepared_pure_source_child(program, arm_view, 1u), depth + 1u,
        &body);
    prepared_pure_context_end_scope(context, saved_bindings);
    if (!body_ok)
        return prepared_pure_reject(
            program, "selection body is outside the fragment",
            arm->expr.elems[1]);
    uint32_t bound[2] = {target, body};
    uint32_t then_node = 0u;
    if (!prepared_pure_add_node(
            program,
            (PreparedPureNode){
                .kind = PREPARED_PURE_BIND,
                .auxiliary = bind_pattern,
            },
            bound, 2u, &then_node))
        return false;
    uint32_t branch[3] = {test, then_node, otherwise};
    return prepared_pure_add_node(
        program, (PreparedPureNode){.kind = PREPARED_PURE_IF},
        branch, 3u, node_out);
}

/* A committed first-match selection (CETTA_PREPARED_PURE_EXPRESSION_SELECT):
 * the key's value is bound once to a fresh variable, and the arms, last to
 * first, become pattern tests of it.  After the last arm nothing answers:
 * a single-answer program declines to the canonical evaluator, and an
 * answer producer answers zero. */
static bool prepared_pure_compile_select(
    CettaPreparedPureProgram *program, PreparedPureCompileContext *context,
    Atom *source, const void *source_view, uint32_t depth,
    uint32_t *node_out) {
    CettaControlOperationPlan control = prepared_pure_control_plan(program, source, source_view);
    CettaExprLen arity = source->expr.len - 1u;
    if (!cetta_control_operation_match_branches_layout(control, arity))
        return prepared_pure_reject(program, "invalid selection operand plan", source);
    CettaExprIndex key_child = (CettaExprIndex)control.source + 1u;
    CettaExprIndex arms_child = (CettaExprIndex)control.first + 1u;
    Atom *arms = source->expr.elems[arms_child];
    if (!arms || arms->kind != ATOM_EXPR || arms->expr.len == 0u)
        return prepared_pure_reject(
            program, "selection arms are outside the fragment", source);
    for (CettaExprIndex index = 0u; index < arms->expr.len; index++) {
        Atom *arm = arms->expr.elems[index];
        if (!arm || arm->kind != ATOM_EXPR || arm->expr.len != 2u)
            return prepared_pure_reject(
                program, "selection arm is not a pattern and a body", arms);
    }
    uint32_t key = 0u;
    if (!prepared_pure_compile_eval(
            program, context, source->expr.elems[key_child],
            prepared_pure_source_child(program, source_view, key_child),
            depth + 1u, &key))
        return prepared_pure_reject(
            program, "selection key is outside the fragment",
            source->expr.elems[key_child]);
    const void *arms_view =
        prepared_pure_source_child(program, source_view, arms_child);
    /* PeTTa's case commits to the first arm matching each answer of its
     * key; a fresh variable matches every one, so the case is (let $v key
     * body).  A $v bound or retired once the key is compiled compares, and
     * a mismatch falls through to the next arm, which the let cannot: only
     * a lone arm is then the let.  An arm written Empty is the case's own. */
    Atom *first_arm = arms->expr.elems[0];
    bool empty_arm = false;
    for (CettaExprIndex index = 0u; index < arms->expr.len; index++)
        empty_arm = empty_arm || atom_is_symbol_id(
            arms->expr.elems[index]->expr.elems[0], g_builtin_syms.empty);
    if (first_arm->expr.elems[0]->kind == ATOM_VAR && !empty_arm &&
        (arms->expr.len == 1u ||
         (!prepared_pure_context_lookup(
              context, first_arm->expr.elems[0]->var_id, NULL) &&
          !prepared_pure_context_retired(
              context, first_arm->expr.elems[0]->var_id))) &&
        eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_PETTA &&
        cetta_prepared_pure_admission_normalize_enabled()) {
        const void *arm_view =
            prepared_pure_source_child(program, arms_view, 0u);
        size_t saved_bindings = context->len;
        uint32_t pattern_index = 0u;
        if (!prepared_pure_compile_inert_bind_pattern(
                program, context, first_arm->expr.elems[0],
                prepared_pure_source_child(program, arm_view, 0u),
                &pattern_index))
            return prepared_pure_reject(
                program, "selection pattern is outside the fragment",
                first_arm->expr.elems[0]);
        uint32_t body = 0u;
        bool body_ok = prepared_pure_compile_eval(
            program, context, first_arm->expr.elems[1],
            prepared_pure_source_child(program, arm_view, 1u), depth + 1u,
            &body);
        prepared_pure_context_end_scope(context, saved_bindings);
        if (!body_ok)
            return prepared_pure_reject(
                program, "selection body is outside the fragment",
                first_arm->expr.elems[1]);
        return prepared_pure_compile_source_bind(
            program, pattern_index, key, body, node_out);
    }
    Arena *arena = prepared_pure_syntax_arena(program);
    Atom *held = arena
        ? atom_var_with_id(arena, "__select_key", fresh_var_id()) : NULL;
    if (!held)
        return false;
    size_t saved_bindings = context->len;
    uint32_t held_pattern = 0u;
    if (!prepared_pure_compile_bind_pattern(
            program, context, held, &held_pattern))
        return false;
    uint32_t next = 0u;
    bool ok = prepared_pure_add_node(
        program,
        (PreparedPureNode){
            .kind = PREPARED_PURE_ZERO,
        },
        NULL, 0u, &next);
    PreparedPureAlternatives alternatives =
        prepared_pure_alternatives_begin(context);
    for (CettaExprIndex index = arms->expr.len; ok && index-- > 0u;) {
        prepared_pure_alternatives_next(context, &alternatives);
        ok = prepared_pure_compile_select_arm(
            program, context, held, arms->expr.elems[index],
            prepared_pure_source_child(program, arms_view, index), next,
            depth, &next);
    }
    prepared_pure_alternatives_end(context, &alternatives);
    prepared_pure_context_end_scope(context, saved_bindings);
    if (!ok)
        return false;
    uint32_t children[2] = {key, next};
    return prepared_pure_add_node(
        program,
        (PreparedPureNode){
            .kind = PREPARED_PURE_BIND,
            .auxiliary = held_pattern,
        },
        children, 2u, node_out);
}

/* Source ownership is separate from purity. Only the closed eager worker
 * may replace a coarse read summary by admission of its actual source.  The
 * result demand is read last, once the source is owned: only then does the
 * answer depend on it, so a call no source view owns leaves a later
 * frontend refusal free to cross demands. */
static bool prepared_pure_owned_source(
    CettaPreparedPureProgram *program, SymbolId head, CettaExprLen arity) {
    if (!program->closed_program ||
        program->call_mode != CETTA_GSLT_PURE_CALL_EAGER ||
        !program->source_view.source_call_owned ||
        !program->source_view.source_call_owned(program->space, head, arity) ||
        prepared_pure_wants_answers(program))
        return false;
    for (size_t i = 0u; i < program->owned_source_len; i++)
        if (program->owned_sources[i].head == head &&
            program->owned_sources[i].arity == arity)
            return true;
    if (!prepared_pure_reserve((void **)&program->owned_sources,
            sizeof(*program->owned_sources), &program->owned_source_cap,
            program->owned_source_len + 1u)) {
        program->compile_inspection_incomplete = true;
        return false;
    }
    program->owned_sources[program->owned_source_len++] =
        (PreparedPureOwnedSource){head, arity};
    return true;
}
static bool prepared_pure_owned_builtin(
    CettaPreparedPureProgram *program, SymbolId head, CettaExprLen arity) {
    prepared_pure_note_read_head(program, head);
    SpaceTheoryView view = space_theory_view_borrow(program->space);
    return prepared_pure_owned_source(program, head, arity) &&
        !space_theory_view_head_declares_type(&view, head) &&
        !space_equations_may_match_known_head(program->space, head);
}

static bool prepared_pure_guard_value(
    CettaPreparedPureProgram *program, PreparedPureCompileContext *context,
    Atom *source, uint32_t observation, uint32_t body, uint32_t depth, uint32_t *node_out) {
    uint32_t value = 0u, test = 0u, refused = 0u;
    if (!prepared_pure_compile_syntax(program, context, source, depth + 1u, &value) ||
        !prepared_pure_add_node(program,
            (PreparedPureNode){.kind = PREPARED_PURE_OBSERVE,
                .auxiliary = observation},
            &value, 1u, &test) ||
        !prepared_pure_add_node(program,
            (PreparedPureNode){.kind = PREPARED_PURE_DECLINE}, NULL, 0u, &refused))
        return false;
    uint32_t children[3] = {test, body, refused};
    return prepared_pure_add_node(program,
        (PreparedPureNode){.kind = PREPARED_PURE_IF}, children, 3u, node_out);
}

typedef struct {
    Bindings seen;
    Atom *marker;
    Atom **variables;
    size_t count;
    size_t capacity;
    bool failed;
} PreparedPureCaptureVariables;

static bool prepared_pure_capture_node_runs(const Atom *node, void *opaque) {
    CettaPreparedPureProgram *program = opaque;
    if (node->kind == ATOM_SYMBOL)
        return space_equations_may_match_known_head(program->space, node->sym_id);
    if (node->kind == ATOM_EXPR)
        return (node->expr.len && (!program->constructs_expression ||
                !program->constructs_expression(node->expr.elems[0], node->expr.len))) ||
            prepared_pure_head_role(program, (Atom *)node) != PREPARED_PURE_HEAD_INERT;
    return node->kind != ATOM_GROUNDED ||
        !prepared_pure_immediate_scalar(program, node);
}

/* The existing DataOnly.inert law permits an explicitly forced capture to
 * reuse a closed constructor value. Its fields must be inert too: checking
 * only the outer constructor would miss runnable syntax nested inside it. */
static bool prepared_pure_inert_value(
    CettaPreparedPureProgram *program, const Atom *value) {
    if (prepared_pure_immediate_scalar(program, value))
        return true;
    if (!prepared_pure_closed_first_order(value))
        return false;
    bool complete = false;
    bool runs = atom_graph_any_checked(value,
        prepared_pure_capture_node_runs, NULL, program, SIZE_MAX, &complete);
    return complete && !runs;
}

static bool prepared_pure_capture_variable(const Atom *node, void *opaque) {
    PreparedPureCaptureVariables *set = opaque;
    if (node->kind != ATOM_VAR ||
        bindings_lookup_value_id(&set->seen, node->var_id).skeleton)
        return false;
    if (!prepared_pure_reserve((void **)&set->variables, sizeof(*set->variables),
            &set->capacity, set->count + 1u) ||
        !bindings_add_id(&set->seen, node->var_id, SYMBOL_ID_NONE, set->marker)) {
        set->failed = true;
        return true;
    }
    set->variables[set->count++] = (Atom *)node;
    return false;
}

/* Force reinterprets captured values as source. The inertness guard makes
 * that interpretation the same as reading the slot. Locals introduced inside
 * the captured code are checked by ordinary compilation, not mistaken for
 * captures. */
static bool prepared_pure_compile_held_force(
    CettaPreparedPureProgram *program, PreparedPureCompileContext *context,
    Atom *syntax, uint32_t depth, uint32_t *node_out) {
    if (syntax->kind == ATOM_VAR) {
        const PreparedPureHeldSyntax *held = prepared_pure_held_binding(context, syntax->var_id);
        if (held)
            return prepared_pure_compile_held_read(
                program, context, held, true, depth + 1u, node_out);
    }
    uint32_t body = 0u;
    if (!prepared_pure_compile_eval(program, context, syntax, NULL, depth + 1u, &body))
        return false;
    PreparedPureCaptureVariables set = {.marker = &program->boolean_atoms[0]};
    bindings_init(&set.seen);
    bool complete = true;
    bool stopped = atom_has_vars(syntax) && atom_graph_any_checked(
        syntax, prepared_pure_capture_variable, NULL, &set, SIZE_MAX, &complete);
    bool ok = complete && !stopped && !set.failed;
    if (!ok)
        program->compile_inspection_incomplete = true;
    for (size_t i = 0u; ok && i < set.count; i++) {
        VarId id = set.variables[i]->var_id;
        if (prepared_pure_context_lookup(context, id, NULL) ||
            prepared_pure_held_syntax(context, id))
            ok = prepared_pure_guard_value(
                program, context, set.variables[i], PREPARED_PURE_OBSERVE_INERT_VALUE,
                body, depth + 1u, &body);
    }
    bindings_free(&set.seen);
    free(set.variables);
    if (ok)
        *node_out = body;
    return ok;
}

/* A captured argument sees its caller's bindings and subsequent logical
 * refinements. A callee's fresh lexical locals stay hidden. Save the suffix
 * because source compilation may grow or overwrite its storage.
 * HeldConstructorMatching.projected_capture_readout gives this projection
 * law when fresh locals are apart from the captured source identities. */
static bool prepared_pure_compile_held_read(
    CettaPreparedPureProgram *program, PreparedPureCompileContext *context,
    const PreparedPureHeldSyntax *captured, bool code, uint32_t depth,
    uint32_t *node_out) {
    PreparedPureHeldSyntax loan = *captured;
    if (depth > PREPARED_PURE_MAX_COMPILE_DEPTH || loan.bindings > context->len ||
        loan.held > context->held_len)
        return false;
    size_t old_len = context->len, old_held = context->held_len;
    size_t bindings = old_len - loan.bindings, held = old_held - loan.held;
    PreparedPureVarSlot *saved_bindings = bindings ? malloc(bindings * sizeof(*saved_bindings)) : NULL;
    PreparedPureHeldSyntax *saved_held = held ? malloc(held * sizeof(*saved_held)) : NULL;
    if ((bindings && !saved_bindings) || (held && !saved_held)) {
        free(saved_bindings); free(saved_held);
        return false;
    }
    if (bindings)
        memcpy(saved_bindings, context->bindings + loan.bindings, bindings * sizeof(*saved_bindings));
    if (held)
        memcpy(saved_held, context->held + loan.held, held * sizeof(*saved_held));
    context->len = loan.bindings;
    context->held_len = loan.held;
    for (size_t i = 0u; i < bindings; i++)
        if (saved_bindings[i].refinement)
            context->bindings[context->len++] = saved_bindings[i];
    bool ok = code
        ? prepared_pure_compile_held_force(program, context, loan.syntax, depth + 1u, node_out)
        : prepared_pure_compile_syntax(program, context, loan.syntax, depth + 1u, node_out);
    if (bindings)
        memcpy(context->bindings + loan.bindings, saved_bindings, bindings * sizeof(*saved_bindings));
    if (held)
        memcpy(context->held + loan.held, saved_held, held * sizeof(*saved_held));
    context->len = old_len;
    context->held_len = old_held;
    free(saved_bindings); free(saved_held);
    return ok;
}

/* Follow a held formal only within the lexical prefix at which its source
 * was captured. Descending prefixes also bound chains of forwarded syntax. */
static Atom *prepared_pure_held_root(
    const PreparedPureCompileContext *context, Atom *source) {
    size_t limit = context->held_len;
    while (source->kind == ATOM_VAR) {
        const PreparedPureHeldSyntax *held = NULL;
        for (size_t i = limit; i > 0u; i--)
            if (var_id_eq(context->held[i - 1u].var, source->var_id)) {
                held = &context->held[i - 1u];
                break;
            }
        if (!held)
            break;
        source = held->syntax;
        limit = held->held;
    }
    return source;
}

static bool prepared_pure_equality_condition(
    CettaPreparedPureProgram *program, Atom *source, const void *source_view,
    const void **test_view_out) {
    CettaControlOperationPlan control = prepared_pure_control_plan(program, source, source_view);
    const void *test_view = prepared_pure_source_child(program, source_view, 1u);
    CettaPreparedPureSourceRole role = prepared_pure_source_role(program, test_view);
    Atom *test = source->expr.elems[1];
    if (!prepared_pure_control_three_places(control, 3u) ||
        control.source != 0u || control.first != 1u || control.last != 2u ||
        (role != CETTA_PREPARED_PURE_SOURCE_UNSPECIFIED &&
         role != CETTA_PREPARED_PURE_SOURCE_CALL) ||
        test->kind != ATOM_EXPR || test->expr.len != 3u ||
        !atom_is_symbol_id(test->expr.elems[0], g_builtin_syms.equals) ||
        !prepared_pure_owned_builtin(program, g_builtin_syms.equals, 2u))
        return false;
    *test_view_out = test_view;
    return true;
}

/* Admit an inert constructor pattern with fresh, distinct fields. Literal
 * equality and cons views have different representation contracts; open or
 * prebound fields and computed patterns retain relational execution. */
typedef struct {
    CettaPreparedPureProgram *program;
    const PreparedPureCompileContext *context;
} PreparedPureConstructorPatternCheck;

static bool prepared_pure_constructor_pattern_refused(const Atom *node, void *opaque) {
    PreparedPureConstructorPatternCheck *check = opaque;
    if (node->kind == ATOM_VAR)
        return prepared_pure_context_lookup(check->context, node->var_id, NULL) ||
            prepared_pure_context_retired(check->context, node->var_id) ||
            prepared_pure_held_binding(check->context, node->var_id);
    if (node->kind != ATOM_EXPR)
        return atom_has_identity_grounded(node) || atom_has_registry_refs(node);
    if (node->expr.len == 0u)
        return false;
    return node->expr.elems[0]->kind != ATOM_SYMBOL ||
        !check->program->constructs_expression ||
        !check->program->constructs_expression(node->expr.elems[0], node->expr.len) ||
        !prepared_pure_template_head_is_inert(check->program, (Atom *)node);
}

static bool prepared_pure_fresh_constructor_pattern(
    CettaPreparedPureProgram *program, const PreparedPureCompileContext *context,
    Atom *pattern) {
    if (!pattern || atom_structural_may_have_open_list(pattern) ||
        atom_structural_may_have_list_carrier(pattern))
        return false;
    PreparedPureConstructorPatternCheck check = {program, context};
    bool complete = false;
    bool refused = atom_graph_any_checked(pattern,
        prepared_pure_constructor_pattern_refused, NULL, &check, SIZE_MAX, &complete);
    if (!complete)
        program->compile_inspection_incomplete = true;
    return complete && !refused;
}

/* A one-sided constructor match transports fresh caller bindings into its
 * captured success code. Its value is prepared once, before the test; the
 * failure code compiles before any pattern binding exists. */
static bool prepared_pure_compile_constructor_if(
    CettaPreparedPureProgram *program, PreparedPureCompileContext *context,
    Atom *source, const void *source_view, uint32_t depth,
    uint32_t *node_out, bool *handled) {
    *handled = false;
    const void *test_view = NULL;
    if (!program->closed_program || prepared_pure_wants_answers(program) ||
        program->call_mode != CETTA_GSLT_PURE_CALL_EAGER ||
        !prepared_pure_equality_condition(program, source, source_view, &test_view))
        return true;
    Atom *test = source->expr.elems[1], *pattern = NULL;
    uint32_t value_side = 0u;
    /* Prefer the fresh-variable side; a closed constructor on the other
     * side is the value. Closed literal constructors are the zero-field
     * case of the same matcher. */
    for (uint32_t phase = 0u; phase < 2u && !pattern; phase++) {
        for (uint32_t i = 1u; i <= 2u; i++) {
            Atom *candidate = prepared_pure_held_root(context, test->expr.elems[i]);
            if ((candidate->kind == ATOM_EXPR || candidate->kind == ATOM_VAR) &&
                atom_has_vars(candidate) == (phase == 0u) &&
                prepared_pure_fresh_constructor_pattern(program, context, candidate) &&
                !prepared_pure_pattern_repeats_variable(candidate)) {
                pattern = candidate;
                value_side = i == 1u ? 2u : 1u;
                break;
            }
        }
    }
    if (!pattern)
        return true;
    *handled = true;
    uint32_t value = 0u;
    if (!prepared_pure_compile_eval(program, context, test->expr.elems[value_side],
            prepared_pure_source_child(program, test_view, value_side), depth + 1u, &value))
        return false;
    Arena *arena = prepared_pure_syntax_arena(program);
    Atom *key = arena ? atom_var_with_id(arena, "__match_value", fresh_var_id()) : NULL;
    if (!key)
        return false;
    size_t outer = context->len;
    uint32_t key_pattern = 0u, key_read = 0u;
    if (!prepared_pure_compile_bind_pattern(program, context, key, &key_pattern) ||
        !prepared_pure_compile_syntax(program, context, key, depth + 1u, &key_read))
        return false;
    PreparedPureAlternatives alternatives = prepared_pure_alternatives_begin(context);
    uint32_t no = 0u, yes = 0u, match_pattern = 0u, condition = 0u;
    bool ok = prepared_pure_compile_eval(program, context, source->expr.elems[3],
        prepared_pure_source_child(program, source_view, 3u), depth + 1u, &no);
    prepared_pure_alternatives_next(context, &alternatives);
    size_t match_scope = context->len;
    /* The whole raw pattern was checked above; no translated source plan
     * is substituted for its captured first-order syntax. */
    ok = ok && prepared_pure_compile_bind_pattern(program, context, pattern, &match_pattern);
    if (ok)
        program->bind_patterns[match_pattern].first_order = true;
    for (size_t i = match_scope; ok && i < context->len; i++)
        context->bindings[i].refinement = true;
    ok = ok && prepared_pure_add_node(program,
        (PreparedPureNode){.kind = PREPARED_PURE_OBSERVE,
            .auxiliary = PREPARED_PURE_OBSERVE_PATTERN_TEST | match_pattern},
        &key_read, 1u, &condition) &&
        prepared_pure_compile_eval(program, context, source->expr.elems[2],
            prepared_pure_source_child(program, source_view, 2u), depth + 1u, &yes);
    prepared_pure_context_end_scope(context, match_scope);
    prepared_pure_alternatives_end(context, &alternatives);
    uint32_t bound_children[2] = {key_read, yes}, bound = 0u, branch = 0u;
    uint32_t branches[3] = {condition, 0u, no};
    ok = ok && prepared_pure_add_node(program,
        (PreparedPureNode){.kind = PREPARED_PURE_BIND, .auxiliary = match_pattern},
        bound_children, 2u, &bound);
    branches[1] = bound;
    ok = ok && prepared_pure_add_node(program,
        (PreparedPureNode){.kind = PREPARED_PURE_IF}, branches, 3u, &branch) &&
        prepared_pure_guard_value(program, context, key,
            PREPARED_PURE_OBSERVE_INERT_VALUE, branch, depth + 1u, &branch);
    prepared_pure_context_end_scope(context, outer);
    uint32_t evaluated[2] = {value, branch};
    return ok && prepared_pure_add_node(program,
        (PreparedPureNode){.kind = PREPARED_PURE_BIND, .auxiliary = key_pattern},
        evaluated, 2u, node_out);
}

/* A native unification against a ground inert pattern has no escaping
 * binding. Its existing pattern observation therefore supplies the branch
 * test; all other unifications retain the relational machine. */
static bool prepared_pure_compile_ground_if(
    CettaPreparedPureProgram *program, PreparedPureCompileContext *context,
    Atom *source, const void *source_view, uint32_t depth,
    uint32_t *node_out, bool *handled) {
    *handled = false;
    const void *test_view = NULL;
    if (!prepared_pure_equality_condition(program, source, source_view, &test_view))
        return true;
    Atom *test = source->expr.elems[1];
    Atom *pattern = NULL;
    uint32_t value_side = 0u;
    for (uint32_t i = 1u; i <= 2u; i++) {
        Atom *candidate = prepared_pure_held_root(context, test->expr.elems[i]);
        if (!atom_has_vars(candidate) &&
            prepared_pure_immediate_scalar(program, candidate) &&
            prepared_pure_syntax_is_inert(program, candidate, 0u)) {
            pattern = candidate;
            value_side = i == 1u ? 2u : 1u;
            break;
        }
    }
    if (!pattern)
        return true;
    *handled = true;
    uint32_t value = 0u, pattern_index = 0u, condition = 0u;
    if (!prepared_pure_compile_eval(program, context, test->expr.elems[value_side],
            prepared_pure_source_child(program, test_view, value_side), depth + 1u, &value) ||
        !prepared_pure_compile_inert_bind_pattern(program, context, pattern, NULL, &pattern_index))
        return false;
    if (program->bind_patterns[pattern_index].var_count != 0u ||
        !prepared_pure_add_node(program,
            (PreparedPureNode){.kind = PREPARED_PURE_OBSERVE,
                .auxiliary = PREPARED_PURE_OBSERVE_PATTERN_TEST | pattern_index},
            &value, 1u, &condition))
        return false;
    PreparedPureAlternatives alternatives = prepared_pure_alternatives_begin(context);
    uint32_t yes = 0u, no = 0u;
    bool ok = prepared_pure_compile_eval(program, context, source->expr.elems[2],
        prepared_pure_source_child(program, source_view, 2u), depth + 1u, &yes);
    prepared_pure_alternatives_next(context, &alternatives);
    ok = ok && prepared_pure_compile_eval(program, context, source->expr.elems[3],
        prepared_pure_source_child(program, source_view, 3u), depth + 1u, &no);
    prepared_pure_alternatives_end(context, &alternatives);
    uint32_t branches[3] = {condition, yes, no};
    return ok && prepared_pure_add_node(program,
        (PreparedPureNode){.kind = PREPARED_PURE_IF}, branches, 3u, node_out);
}

/* Ordinary parameters retain left-to-right single evaluation. Held
 * parameters are compile-time syntax loans, interpreted only at their use. */
static bool prepared_pure_compile_held_arguments(
    CettaPreparedPureProgram *program, PreparedPureCompileContext *context,
    Atom *call, const void *call_view, Atom *lhs, Atom *body,
    const void *body_view, const bool *raw, const uint32_t *guards, uint32_t guard_count,
    uint32_t next, uint32_t depth, uint32_t *node_out) {
    uint32_t arity = (uint32_t)(call->expr.len - 1u);
    while (next < arity && raw[next])
        next++;
    if (next == arity) {
        uint32_t result = 0u;
        bool ok = prepared_pure_compile_eval(program, context, body, body_view, depth + 1u, &result);
        for (uint32_t i = 0u; ok && i < guard_count; i++)
            ok = prepared_pure_guard_value(program, context, lhs->expr.elems[guards[i] + 1u],
                PREPARED_PURE_OBSERVE_NOT_SPACE, result, depth + 1u, &result);
        if (ok)
            *node_out = result;
        return ok;
    }
    uint32_t argument = 0u, pattern = 0u, rest = 0u;
    if (!prepared_pure_compile_eval(program, context, call->expr.elems[next + 1u],
            prepared_pure_source_child(program, call_view, next + 1u), depth + 1u, &argument))
        return false;
    size_t saved = context->len;
    bool ok = prepared_pure_compile_bind_pattern(program, context, lhs->expr.elems[next + 1u], &pattern) &&
        prepared_pure_compile_held_arguments(program, context, call, call_view, lhs,
            body, body_view, raw, guards, guard_count, next + 1u, depth + 1u, &rest);
    prepared_pure_context_end_scope(context, saved);
    uint32_t children[2] = {argument, rest};
    return ok && prepared_pure_add_node(program,
        (PreparedPureNode){.kind = PREPARED_PURE_BIND, .auxiliary = pattern},
        children, 2u, node_out);
}

static bool prepared_pure_try_inline_held(
    CettaPreparedPureProgram *program, PreparedPureCompileContext *context,
    Atom *call, const void *call_view, uint32_t depth,
    uint32_t *node_out, bool *expanded) {
    *expanded = false;
    CettaExprLen supplied = call->expr.len - 1u;
    if (supplied > 64u)
        return true;
    uint32_t arity = (uint32_t)supplied;
    SymbolId head = call->expr.elems[0]->sym_id;
    if (is_grounded_op(head) ||
        head == g_builtin_syms.equals ||
        !prepared_pure_owned_source(program, head, arity) ||
        !prepared_pure_petta_intrinsic_type_guard(program->space))
        return true;
    Arena *arena = prepared_pure_syntax_arena(program);
    Atom **types = NULL;
    uint32_t type_count = space_get_declared_types(program->space, arena, call->expr.elems[0], &types);
    bool raw[64] = {0};
    bool any_raw = false;
    bool signature = type_count == 1u && types[0]->kind == ATOM_EXPR &&
        types[0]->expr.len == arity + 2u &&
        atom_is_symbol_id(types[0]->expr.elems[0], g_builtin_syms.arrow) &&
        atom_is_symbol_id(types[0]->expr.elems[arity + 1u], g_builtin_syms.undefined_type);
    for (uint32_t i = 0u; signature && i < arity; i++) {
        Atom *domain = types[0]->expr.elems[i + 1u];
        raw[i] = atom_is_symbol_id(domain, g_builtin_syms.atom);
        signature = raw[i] || atom_is_symbol_id(domain, g_builtin_syms.undefined_type);
        any_raw = any_raw || raw[i];
        /* Typed dispatch selects raw arguments before running their plans.
         * A plan for code inside such an argument is not permission to run it. */
    }
    free(types);
    if (!signature || !any_raw)
        return true;
    SpaceEquationCursor cursor;
    if (!space_equation_cursor_init(program->space, head, &cursor))
        return true;
    Atom *fresh = NULL;
    const void *rhs_view = NULL;
    uint32_t guards[16];
    uint32_t guard_count = 0u;
    size_t ordinal = 0u;
    for (;;) {
        SpaceEquationOccurrenceId id;
        SpaceEquationCursorStep step = space_equation_cursor_next(&cursor, &id);
        if (step == SPACE_EQUATION_CURSOR_END)
            break;
        SpaceEquationOccurrence occurrence = {0};
        if (step != SPACE_EQUATION_CURSOR_ITEM || guard_count >= 16u ||
            !space_equation_occurrence_resolve(id, &occurrence))
            return true;
        if (fresh) {
            Atom *prior_lhs = fresh->expr.elems[1], *prior = fresh->expr.elems[2];
            CettaControlOperationPlan prior_control =
                prepared_pure_control_plan(program, prior, rhs_view);
            if (prior->kind != ATOM_EXPR || prior->expr.len != 4u ||
                prior_control.operation != CETTA_CONTROL_BRANCH ||
                !prepared_pure_control_three_places(prior_control, 3u) ||
                prior_control.source != 0u || prior_control.first != 1u ||
                prior_control.last != 2u)
                return true;
            Atom *condition = prior->expr.elems[1], *otherwise = prior->expr.elems[3];
            CettaPreparedPureSourceRole condition_role = prepared_pure_source_role(
                program, prepared_pure_source_child(program, rhs_view, 1u));
            if (condition->kind != ATOM_EXPR || condition->expr.len != 2u ||
                (condition_role != CETTA_PREPARED_PURE_SOURCE_UNSPECIFIED &&
                 condition_role != CETTA_PREPARED_PURE_SOURCE_CALL) ||
                condition->expr.elems[0]->kind != ATOM_SYMBOL ||
                petta_semantics_form(condition->expr.elems[0]->sym_id) != PETTA_FORM_IS_SPACE ||
                condition->expr.elems[1]->kind != ATOM_VAR ||
                !prepared_pure_owned_builtin(program, condition->expr.elems[0]->sym_id, 1u) ||
                !prepared_pure_owned_builtin(program, prior->expr.elems[0]->sym_id, 3u) ||
                otherwise->kind != ATOM_EXPR || otherwise->expr.len != 1u ||
                otherwise->expr.elems[0]->kind != ATOM_SYMBOL ||
                !prepared_pure_owned_builtin(program, otherwise->expr.elems[0]->sym_id, 0u) ||
                prepared_pure_control_plan(program, otherwise,
                    prepared_pure_source_child(program, rhs_view, 3u)).operation != CETTA_CONTROL_FAILURE)
                return true;
            uint32_t parameter = 0u;
            for (; parameter < arity; parameter++)
                if (var_id_eq(prior_lhs->expr.elems[parameter + 1u]->var_id,
                              condition->expr.elems[1]->var_id))
                    break;
            if (parameter == arity)
                return true;
            guards[guard_count++] = parameter;
        }
        Atom *lhs = occurrence.lhs;
        if (!lhs || lhs->kind != ATOM_EXPR || lhs->expr.len != arity + 1u ||
            !atom_is_symbol_id(lhs->expr.elems[0], head))
            return true;
        for (uint32_t i = 1u; i <= arity; i++) {
            if (lhs->expr.elems[i]->kind != ATOM_VAR)
                return true;
            for (uint32_t j = 1u; j < i; j++)
                if (var_id_eq(lhs->expr.elems[i]->var_id, lhs->expr.elems[j]->var_id))
                    return true;
        }
        rhs_view = NULL;
        if (!program->source_view.equation_rhs ||
            !program->source_view.equation_rhs(program->source_view.context,
                program->space, head, ordinal++, occurrence.id, occurrence.equation, &rhs_view))
            return true;
        fresh = cetta_instantiate_frame_syntax(arena, occurrence.equation);
        if (!fresh || fresh->kind != ATOM_EXPR || fresh->expr.len != 3u)
            return true;
    }
    if (!fresh)
        return true;
    *expanded = true;
    if (program->expansion_depth >= PREPARED_PURE_MAX_EXPANSION_DEPTH)
        return false;
    size_t saved_held = context->held_len;
    size_t captured_bindings = context->len;
    Atom *lhs = fresh->expr.elems[1];
    bool ok = true;
    for (uint32_t i = 0u; ok && i < arity; i++)
        if (raw[i])
            ok = prepared_pure_hold_syntax(context, lhs->expr.elems[i + 1u]->var_id,
                                           call->expr.elems[i + 1u], captured_bindings, saved_held);
    program->expansion_depth++;
    uint32_t body = 0u;
    ok = ok && prepared_pure_compile_held_arguments(program, context, call, call_view,
        lhs, fresh->expr.elems[2], rhs_view, raw, guards, guard_count, 0u, depth + 1u, &body);
    program->expansion_depth--;
    context->held_len = saved_held;
    if (ok)
        *node_out = body;
    return ok;
}

static bool prepared_pure_compile_eval_with_role_in_source(
    CettaPreparedPureProgram *program,
    PreparedPureCompileContext *context,
    Atom *source, const void *source_view,
    CettaPreparedPureSourceRole source_role,
    uint32_t depth, uint32_t *node_out);

static bool prepared_pure_compile_eval_with_role(
    CettaPreparedPureProgram *program,
    PreparedPureCompileContext *context,
    Atom *source, const void *source_view,
    CettaPreparedPureSourceRole source_role,
    uint32_t depth, uint32_t *node_out) {
    if (!program)
        return false;
    if (!program->answer_producer || !program->source_view.project_source)
        return prepared_pure_compile_eval_with_role_in_source(program, context, source, source_view, source_role, depth, node_out);
    const void *saved = program->compiling_source;
    program->compiling_source = source_view;
    bool ok = prepared_pure_compile_eval_with_role_in_source(program, context, source, source_view, source_role, depth, node_out);
    program->compiling_source = saved;
    return ok;
}

static bool prepared_pure_compile_eval_with_role_in_source(
    CettaPreparedPureProgram *program,
    PreparedPureCompileContext *context,
    Atom *source, const void *source_view,
    CettaPreparedPureSourceRole source_role,
    uint32_t depth, uint32_t *node_out) {
    if (!program || !context || !source || !node_out ||
        depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return false;
    CettaControlOperationPlan control = prepared_pure_control_plan(
        program, source, source_view);
    if (source_role != CETTA_PREPARED_PURE_SOURCE_DYNAMIC_CALL &&
        source_role != CETTA_PREPARED_PURE_SOURCE_DECLINE &&
        (control.operation == CETTA_CONTROL_NONE ||
         control.operation == CETTA_CONTROL_RETURN_VALUE ||
         control.operation == CETTA_CONTROL_CONSTRUCT) &&
        prepared_pure_ground_data(program, source))
        return prepared_pure_add_node(
            program,
            (PreparedPureNode){
                .kind = PREPARED_PURE_LITERAL,
                .atom = source,
            },
            NULL, 0u, node_out);
    if (source->kind == ATOM_VAR) {
        const PreparedPureHeldSyntax *held = prepared_pure_held_binding(context, source->var_id);
        if (held)
            return prepared_pure_compile_held_read(
                program, context, held, false, depth + 1u, node_out);
        uint32_t slot = 0u;
        if (!prepared_pure_context_lookup(context, source->var_id, &slot))
            return false;
        /* Eager equation and let bindings are populated only after their
         * producing child has completed.  Re-evaluating an expression-valued
         * result would mistake flat data such as `(1)` for a dynamic call.
         * Need bindings retain EVAL_SLOT because they may still be suspended. */
        return prepared_pure_add_node(
            program,
            (PreparedPureNode){
                .kind = program->call_mode == CETTA_GSLT_PURE_CALL_EAGER
                    ? PREPARED_PURE_SLOT
                    : PREPARED_PURE_EVAL_SLOT,
                .auxiliary = slot,
            },
            NULL, 0u, node_out);
    }
    /* A dialect may reserve a symbol for its own evaluator, as HE reserves
     * NotReducible for its call-return protocol: the view marks such a
     * symbol canonical-only wherever it occurs. */
    if (source->kind == ATOM_SYMBOL && program->expression_view) {
        CettaPreparedPureExpressionView symbol_view = {0};
        if (prepared_pure_describe_expression(program, source, source_view,
                &symbol_view) ==
            CETTA_PREPARED_PURE_EXPRESSION_CANONICAL_ONLY)
            return prepared_pure_reject(
                program, "dialect-owned symbol requires canonical evaluation",
                source);
    }
    /* A dialect's run-time dispatch of an application whose head a variable
     * holds or an expression computes is the bound-head build below: data
     * when that head's value heads data, and otherwise a call the program
     * leaves to the evaluator. */
    Atom *dispatched_head = source->kind == ATOM_EXPR &&
        source->expr.len > 0u ? source->expr.elems[0] : NULL;
    bool bound_head_dispatch =
        source_role == CETTA_PREPARED_PURE_SOURCE_DYNAMIC_CALL &&
        program->call_mode == CETTA_GSLT_PURE_CALL_EAGER && dispatched_head &&
        ((dispatched_head->kind == ATOM_VAR &&
          prepared_pure_context_lookup(context, dispatched_head->var_id,
                                       NULL)) ||
         (dispatched_head->kind == ATOM_EXPR &&
          eval_current_language_id &&
          eval_current_language_id() == CETTA_LANGUAGE_PETTA));
    if ((source_role == CETTA_PREPARED_PURE_SOURCE_DYNAMIC_CALL &&
         !bound_head_dispatch) ||
        source_role == CETTA_PREPARED_PURE_SOURCE_DECLINE)
        return prepared_pure_reject(
            program, "source view declines prepared evaluation", source);
    if (source_role == CETTA_PREPARED_PURE_SOURCE_VALUE) {
        if (source->kind == ATOM_EXPR && atom_has_vars(source))
            return prepared_pure_reject(
                program, "open expression replaced a source value", source);
        return prepared_pure_add_node(
            program,
            (PreparedPureNode){
                .kind = PREPARED_PURE_LITERAL,
                .atom = source,
            },
            NULL, 0u, node_out);
    }
    /* Translation-time data classification says the source occurrence is
     * not a call; it does not override the dialect's value representation.
     * A closed partial/lambda/foreign value is already atomic to evaluation
     * and must not be decomposed into constructor work.  Open values continue
     * below so their variables are represented by slots. */
    if (source->kind == ATOM_EXPR && program->opaque_value &&
        program->opaque_value(source) && !atom_has_vars(source)) {
        return prepared_pure_add_node(
            program,
            (PreparedPureNode){
                .kind = PREPARED_PURE_LITERAL,
                .atom = source,
            },
            NULL, 0u, node_out);
    }
    if (source_role == CETTA_PREPARED_PURE_SOURCE_DATA) {
        if (source->kind != ATOM_EXPR)
            return prepared_pure_reject(
                program, "source data is not an expression", source);
        for (CettaExprIndex index = 0u;
             index < source->expr.len; index++) {
            if (!prepared_pure_source_child(
                    program, source_view, index))
                return prepared_pure_reject(
                    program, "source data shape does not match its view",
                    source);
        }
        uint32_t *children = NULL;
        bool evaluate_children =
            program->call_mode == CETTA_GSLT_PURE_CALL_EAGER;
        if (!prepared_pure_compile_children(
                program, context, source->expr.elems,
                source->expr.len, source_view, 0u, depth,
                evaluate_children, false, &children))
            return false;
        bool ok = prepared_pure_add_node(
            program, (PreparedPureNode){.kind = PREPARED_PURE_BUILD},
            children, source->expr.len, node_out);
        free(children);
        return ok;
    }
    CettaPreparedPureExpressionViewState expression_view_state =
        CETTA_PREPARED_PURE_EXPRESSION_DEFAULT;
    CettaPreparedPureExpressionView expression_view = {0};
    if (source->kind == ATOM_EXPR && source->expr.len > 1u &&
        source->expr.elems[0]->kind == ATOM_SYMBOL &&
        (control.operation == CETTA_CONTROL_NONE || control.operation == CETTA_CONTROL_INVOKE)) {
        bool expanded = false;
        bool ok = prepared_pure_try_inline_held(program, context, source, source_view,
            depth + 1u, node_out, &expanded);
        if (expanded || !ok)
            return ok;
    }
    if (source->kind == ATOM_EXPR && source->expr.len == 2u &&
        control.operation == CETTA_CONTROL_FORCE &&
        (source->expr.elems[1]->kind == ATOM_VAR || context->held_len > 0u) &&
        prepared_pure_owned_builtin(program, source->expr.elems[0]->sym_id, 1u))
        return prepared_pure_compile_held_force(
            program, context, source->expr.elems[1], depth + 1u, node_out);
    if (source->kind == ATOM_EXPR && source->expr.len == 4u &&
        control.operation == CETTA_CONTROL_BRANCH &&
        prepared_pure_owned_builtin(program, source->expr.elems[0]->sym_id, 3u)) {
        bool handled = false;
        bool ok = prepared_pure_compile_constructor_if(
            program, context, source, source_view, depth, node_out, &handled);
        if (handled || !ok)
            return ok;
        ok = prepared_pure_compile_ground_if(
            program, context, source, source_view, depth, node_out, &handled);
        if (handled)
            return ok;
    }
    if (source->kind == ATOM_EXPR && program->expression_view) {
        expression_view_state =
            prepared_pure_describe_expression(program, source, source_view,
                &expression_view);
        if (expression_view_state == CETTA_PREPARED_PURE_EXPRESSION_DATA) {
            if (cetta_control_operation_is_control_form(
                    prepared_pure_source_computation(program, source_view).control))
                return prepared_pure_reject(
                    program, "data view conflicts with retained computation", source);
            return prepared_pure_compile_syntax(
                program, context, source, depth + 1u, node_out);
        }
        if (expression_view_state ==
                CETTA_PREPARED_PURE_EXPRESSION_PROJECT ||
            expression_view_state ==
                CETTA_PREPARED_PURE_EXPRESSION_PROJECT_SINGLE_RESULT) {
            if (expression_view_state ==
                    CETTA_PREPARED_PURE_EXPRESSION_PROJECT_SINGLE_RESULT) {
                /* An unobserved prefix exports the answer gate across
                 * demands. An answer attempt also certifies its own reached
                 * rejection after an earlier demand read. */
                bool unobserved = !program->compile_result_demand_observed;
                bool rejected = !program->closed_program || prepared_pure_wants_answers(program);
                if (program->closed_program && (unobserved || rejected))
                    program->compile_answer_gate_refused = true;
                if (rejected)
                    return prepared_pure_reject(
                        program, "projection requires a single-result attempt",
                        source);
            }
            if (!expression_view.projected ||
                expression_view.projected == source)
                return prepared_pure_reject(
                    program, "dialect projection did not make progress",
                    source);
            const void *child_view = prepared_pure_projected_source_child(
                program, source, source_view, expression_view.projected);
            CettaPreparedPureSourceRole child_role =
                prepared_pure_source_role(program, child_view);
            switch (expression_view.projection_mode) {
            case CETTA_PREPARED_PURE_PROJECT_SOURCE:
                break;
            case CETTA_PREPARED_PURE_PROJECT_APPLICATION:
                /* A collapsed value has no argument plans. Reinterpreting
                 * its children would run values as code. The canonical
                 * dispatch retains that boundary. */
                if (child_role == CETTA_PREPARED_PURE_SOURCE_VALUE)
                    return prepared_pure_reject(
                        program, "application projection needs argument views",
                        source);
                if (child_role == CETTA_PREPARED_PURE_SOURCE_DATA)
                    child_role = CETTA_PREPARED_PURE_SOURCE_UNSPECIFIED;
                break;
            case CETTA_PREPARED_PURE_PROJECT_CODE:
            case CETTA_PREPARED_PURE_PROJECT_CODE_OVER_VALUES:
                child_view = NULL;
                child_role = CETTA_PREPARED_PURE_SOURCE_UNSPECIFIED;
                break;
            default:
                return prepared_pure_reject(
                    program, "invalid projection mode", source);
            }
            if (expression_view.projection_mode !=
                CETTA_PREPARED_PURE_PROJECT_CODE_OVER_VALUES)
                return prepared_pure_compile_eval_with_role(
                    program, context, expression_view.projected, child_view,
                    child_role,
                    depth + 1u, node_out);
            uint32_t body = 0u;
            return prepared_pure_compile_eval_with_role(
                       program, context, expression_view.projected,
                       child_view, child_role, depth + 1u, &body) &&
                prepared_pure_guard_values_not_expressions(
                    program, context, expression_view.projected, body,
                    depth + 1u, node_out);
        }
        if (expression_view_state ==
            CETTA_PREPARED_PURE_EXPRESSION_OBSERVE) {
            if (!expression_view.projected ||
                (expression_view.observation !=
                     CETTA_PREPARED_PURE_OBSERVE_IS_EXPRESSION &&
                 expression_view.observation !=
                     CETTA_PREPARED_PURE_OBSERVE_IS_VARIABLE))
                return prepared_pure_reject(
                    program, "invalid dialect value observation", source);
            /* PeTTa's is-expr observes the value of its operand. */
            uint32_t child = 0u;
            const void *operand_source = prepared_pure_projected_source_child(
                program, source, source_view, expression_view.projected);
            if (!(expression_view.projected->kind == ATOM_VAR
                      ? prepared_pure_compile_template(
                            program, context, expression_view.projected,
                            operand_source, depth + 1u, false, &child)
                      : prepared_pure_compile_eval(
                            program, context, expression_view.projected,
                            operand_source, depth + 1u, &child)))
                return false;
            return prepared_pure_add_node(
                program,
                (PreparedPureNode){
                    .kind = PREPARED_PURE_OBSERVE,
                    .auxiliary = (uint32_t)expression_view.observation,
                },
                &child, 1u, node_out);
        }
        if (expression_view_state ==
            CETTA_PREPARED_PURE_EXPRESSION_SELECT)
            return prepared_pure_compile_select(
                program, context, source, source_view, depth, node_out);
        if (expression_view_state ==
            CETTA_PREPARED_PURE_EXPRESSION_CANONICAL_ONLY) {
            return prepared_pure_reject(
                program, "dialect-owned form requires canonical evaluation",
                source);
        }
        /* Choice zero answers nothing: one fewer answer for a producer, and
         * for a single-answer program, whose every call matched one
         * equation, a call with no answer, as a let whose pattern its value
         * fails. */
        if (expression_view_state ==
            CETTA_PREPARED_PURE_EXPRESSION_ZERO) {
            return prepared_pure_add_node(
                program, (PreparedPureNode){.kind = PREPARED_PURE_ZERO},
                NULL, 0u, node_out);
        }
        if (expression_view_state == CETTA_PREPARED_PURE_EXPRESSION_DECLINE) {
            program->compile_shared_view_refused = true;
            return prepared_pure_reject(
                program, "dialect expression declines prepared evaluation", source);
        }
        if (expression_view_state !=
            CETTA_PREPARED_PURE_EXPRESSION_DEFAULT)
            return prepared_pure_reject(
                program, "invalid dialect expression view", source);
    }
    if (source->kind != ATOM_EXPR)
        return prepared_pure_compile_template(
            program, context, source, source_view,
            depth, true, node_out);
    if (source->expr.len == 0u)
        return prepared_pure_compile_template(
            program, context, source, source_view,
            depth, true, node_out);
    Atom *head_atom = source->expr.elems[0];
    if (!head_atom)
        return false;
    if (head_atom->kind != ATOM_SYMBOL) {
        /* A head the program computes or binds rather than names.  A value
         * that heads data, or an expression computing an integer, makes the
         * whole expression data over its evaluated fields.  A head bound to
         * a variable, or in PeTTa any other computed head, is data when its
         * value is (prepared_pure_bound_head_builds_data); otherwise the
         * program declines at run time and the call is left to the
         * evaluator. */
        bool bound_head = head_atom->kind == ATOM_VAR ||
            (head_atom->kind == ATOM_EXPR &&
             eval_current_language_id &&
             eval_current_language_id() == CETTA_LANGUAGE_PETTA &&
             !prepared_pure_integer_head(program, head_atom));
        if (program->call_mode != CETTA_GSLT_PURE_CALL_EAGER ||
            (!bound_head &&
             !prepared_pure_integer_head(program, head_atom) &&
             (head_atom->kind != ATOM_GROUNDED ||
              head_atom->ground.gkind == GV_CAPTURE ||
              head_atom->ground.gkind == GV_FOREIGN))) {
            return false;
        }
        uint32_t *children = NULL;
        if (!prepared_pure_compile_children(
                program, context, source->expr.elems, source->expr.len,
                source_view, 0u, depth, true, false, &children))
            return false;
        bool ok = prepared_pure_add_node(
            program,
            (PreparedPureNode){
                .kind = PREPARED_PURE_BUILD,
                .auxiliary = bound_head ? PREPARED_PURE_BUILD_DATA_HEAD : 0u,
            },
            children, source->expr.len, node_out);
        free(children);
        return ok;
    }
    SymbolId head = head_atom->sym_id;
    if (program->source_view.head_admitted &&
        !program->source_view.head_admitted(program->source_view.context, program->space, head))
        return prepared_pure_reject(program, "rule policy requires canonical evaluation", source);

    CettaExprLen arity = source->expr.len - 1u;
    bool he_instructions = program->call_mode == CETTA_GSLT_PURE_CALL_EAGER &&
        eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_HE;
    /* An HE function evaluated runs its body, and what it returns is
     * evaluated. */
    if (he_instructions && !prepared_pure_wants_answers(program) &&
        head == g_builtin_syms.function && arity == 1u) {
        PreparedPureDelivery evaluated = {.kind = PREPARED_PURE_DELIVER_EVAL};
        return prepared_pure_compile_function(
            program, context, source->expr.elems[1], &evaluated, depth + 1u,
            node_out);
    }
    /* An instruction an equation answers with runs, and the atom it answers
     * is evaluated.  Where the syntax decides what it answers, it runs here,
     * at compile time. */
    if (he_instructions &&
        ((head == g_builtin_syms.chain && arity == 3u &&
          source->expr.elems[2]->kind == ATOM_VAR) ||
         (head == g_builtin_syms.unify && arity == 4u))) {
        Arena *arena = prepared_pure_syntax_arena(program);
        Atom *answered = NULL;
        PreparedPureFoldScope scope = {
            .program = program,
            .context = context,
        };
        if (arena &&
            he_minimal_fold_instruction(
                source, arena, prepared_pure_fold_metavariable, &scope,
                &answered) == HE_MINIMAL_FOLD_STATIC &&
            answered != source)
            return prepared_pure_compile_eval(
                program, context, answered, NULL, depth + 1u, node_out);
    }
    /* A chain whose computation takes a value apart or builds one binds
     * that value; its template then runs, and what it answers is
     * evaluated. */
    if (he_instructions && head == g_builtin_syms.chain && arity == 3u &&
        source->expr.elems[2]->kind == ATOM_VAR) {
        Atom *nested = source->expr.elems[1];
        SymbolId nested_head = atom_head_symbol_id(nested);
        bool value_operation =
            (nested_head == g_builtin_syms.decons_atom &&
             nested->expr.len == 2u &&
             nested->expr.elems[1]->kind == ATOM_VAR) ||
            (nested_head == g_builtin_syms.cons_atom &&
             nested->expr.len == 3u &&
             nested->expr.elems[2]->kind == ATOM_VAR);
        if (!value_operation)
            return prepared_pure_reject(
                program, "chain's computation is outside the fragment",
                nested);
        uint32_t bound = 0u;
        if (!prepared_pure_compile_eval(
                program, context, nested,
                prepared_pure_source_child(program, source_view, 1u),
                depth + 1u, &bound))
            return false;
        size_t saved_bindings = context->len;
        uint32_t pattern_index = 0u;
        if (!prepared_pure_compile_bind_pattern(
                program, context, source->expr.elems[2], &pattern_index))
            return false;
        uint32_t body = 0u;
        bool body_ok = prepared_pure_compile_eval(
            program, context, source->expr.elems[3],
            prepared_pure_source_child(program, source_view, 3u),
            depth + 1u, &body);
        /* A chain's variable is its template's alone. */
        context->len = saved_bindings;
        if (!body_ok)
            return false;
        uint32_t children[2] = {bound, body};
        return prepared_pure_add_node(
            program,
            (PreparedPureNode){
                .kind = PREPARED_PURE_BIND,
                .auxiliary = pattern_index,
            },
            children, 2u, node_out);
    }
    /* HE's unify with any other else: a pattern test of the operand that
     * holds a value chooses between the then branch, evaluated under the
     * pattern's bind, and the else branch. */
    uint32_t unify_value = he_instructions &&
            head == g_builtin_syms.unify && arity == 4u
        ? prepared_pure_unify_value_side(context, source) : 0u;
    Atom *unify_pattern = unify_value == 0u ? NULL
        : source->expr.elems[unify_value == 1u ? 2u : 1u];
    if (unify_value != 0u && !prepared_pure_wants_answers(program) &&
        !atom_is_symbol_id(source->expr.elems[4], g_builtin_syms.empty) &&
        !atom_is_error(source->expr.elems[4])) {
        PreparedPureAlternatives alternatives =
            prepared_pure_alternatives_begin(context);
        uint32_t else_node = 0u;
        if (!prepared_pure_compile_eval(
                program, context, source->expr.elems[4],
                prepared_pure_source_child(program, source_view, 4u),
                depth + 1u, &else_node))
            return prepared_pure_reject(
                program, "unify else branch is outside the fragment",
                source->expr.elems[4]);
        prepared_pure_alternatives_next(context, &alternatives);
        uint32_t target = 0u;
        if (!prepared_pure_compile_template(
                program, context, source->expr.elems[unify_value],
                prepared_pure_source_child(program, source_view, unify_value),
                depth + 1u, true, &target))
            return prepared_pure_reject(
                program, "unify value is outside the fragment",
                source->expr.elems[unify_value]);
        size_t saved_bindings = context->len;
        uint32_t saved_next_slot = context->next_slot;
        uint32_t test_pattern = 0u;
        if (!prepared_pure_compile_bind_pattern(
                program, context, unify_pattern, &test_pattern))
            return prepared_pure_reject(
                program, "unify pattern is outside the fragment",
                unify_pattern);
        context->len = saved_bindings;
        context->next_slot = saved_next_slot;
        /* The test reads only its value: a pattern that compares against a
         * variable bound before it is left to the canonical evaluator. */
        const PreparedPureBindPattern *tested =
            &program->bind_patterns[test_pattern];
        for (uint32_t i = 0u; i < tested->var_count; i++) {
            if (program->bind_vars[tested->first_var + i].prebound)
                return prepared_pure_reject(
                    program, "unify pattern compares a bound variable",
                    unify_pattern);
        }
        uint32_t test = 0u;
        if (!prepared_pure_add_node(
                program,
                (PreparedPureNode){
                    .kind = PREPARED_PURE_OBSERVE,
                    .auxiliary = PREPARED_PURE_OBSERVE_PATTERN_TEST |
                                 test_pattern,
                },
                &target, 1u, &test))
            return false;
        uint32_t bind_pattern = 0u;
        if (!prepared_pure_compile_bind_pattern(
                program, context, unify_pattern, &bind_pattern))
            return false;
        uint32_t then_body = 0u;
        bool then_ok = prepared_pure_compile_eval(
            program, context, source->expr.elems[3],
            prepared_pure_source_child(program, source_view, 3u),
            depth + 1u, &then_body);
        prepared_pure_context_end_scope(context, saved_bindings);
        prepared_pure_alternatives_end(context, &alternatives);
        if (!then_ok)
            return prepared_pure_reject(
                program, "unify branch is outside the fragment",
                source->expr.elems[3]);
        uint32_t bound[2] = {target, then_body};
        uint32_t then_node = 0u;
        if (!prepared_pure_add_node(
                program,
                (PreparedPureNode){
                    .kind = PREPARED_PURE_BIND,
                    .auxiliary = bind_pattern,
                },
                bound, 2u, &then_node))
            return false;
        uint32_t branch[3] = {test, then_node, else_node};
        return prepared_pure_add_node(
            program, (PreparedPureNode){.kind = PREPARED_PURE_IF},
            branch, 3u, node_out);
    }
    /* HE's unify whose else is Empty or an error: a pattern bind of its
     * target as it is written, under which its then branch is evaluated; a
     * target the pattern does not match, which answers that else, is left
     * to the canonical evaluator.  It is the instruction a let reduces to,
     * whatever spells the let. */
    if (unify_value != 0u &&
        (atom_is_symbol_id(source->expr.elems[4], g_builtin_syms.empty) ||
         atom_is_error(source->expr.elems[4]))) {
        uint32_t bound = 0u;
        if (!prepared_pure_compile_template(
                program, context, source->expr.elems[unify_value],
                prepared_pure_source_child(program, source_view, unify_value),
                depth + 1u, true, &bound))
            return prepared_pure_reject(
                program, "unify value is outside the fragment",
                source->expr.elems[unify_value]);
        size_t saved_bindings = context->len;
        uint32_t pattern_index = 0u;
        if (!prepared_pure_compile_bind_pattern(
                program, context, unify_pattern, &pattern_index))
            return prepared_pure_reject(
                program, "unify pattern is outside the fragment",
                unify_pattern);
        uint32_t body = 0u;
        bool body_ok = prepared_pure_compile_eval(
            program, context, source->expr.elems[3],
            prepared_pure_source_child(program, source_view, 3u),
            depth + 1u, &body);
        prepared_pure_context_end_scope(context, saved_bindings);
        if (!body_ok)
            return prepared_pure_reject(
                program, "unify branch is outside the fragment",
                source->expr.elems[3]);
        uint32_t children[2] = {bound, body};
        return prepared_pure_add_node(
            program,
            (PreparedPureNode){
                .kind = PREPARED_PURE_BIND,
                .auxiliary = pattern_index,
            },
            children, 2u, node_out);
    }
    if (cetta_control_operation_is_control_form(control)) {
        if (control.operation == CETTA_CONTROL_FORCE ||
            control.operation == CETTA_CONTROL_RETURN_SCOPE) {
            /* A supplied force word needs the dialect's code projection,
             * handled above. Compiling its saved value as an ordinary
             * source child would erase the force/value distinction. */
            if (control.operation == CETTA_CONTROL_FORCE &&
                prepared_pure_source_computation(
                    program, source_view).control.operation != CETTA_CONTROL_NONE)
                return prepared_pure_reject(program,
                    "force requires an admitted code projection", source);
            CettaExprIndex child = (CettaExprIndex)control.source + 1u;
            return arity == 1u && control.source == 0u &&
                prepared_pure_compile_eval(
                program, context, source->expr.elems[child],
                prepared_pure_source_child(program, source_view, child),
                depth + 1u, node_out);
        }
        if (control.operation == CETTA_CONTROL_BRANCH) {
            bool two_armed =
                prepared_pure_control_two_armed_branch(control, arity);
            if (!two_armed && !prepared_pure_control_three_places(control, arity))
                return false;
            CettaExprIndex places[] = {(CettaExprIndex)control.source + 1u,
                (CettaExprIndex)control.first + 1u,
                two_armed ? 0u : (CettaExprIndex)control.last + 1u};
            uint32_t children[3];
            /* No else answers nothing: zero for an answer producer; a
             * single-answer program leaves the call to the canonical
             * evaluator there, as on (empty). */
            if (two_armed && !prepared_pure_add_node(program,
                    (PreparedPureNode){.kind = prepared_pure_wants_answers(program)
                        ? PREPARED_PURE_ZERO : PREPARED_PURE_DECLINE},
                    NULL, 0u, &children[2]))
                return false;
            PreparedPureAlternatives alternatives = {0};
            for (size_t index = 0u; index < (two_armed ? 2u : 3u); index++) {
                CettaExprIndex child = places[index];
                if (index == 1u)
                    alternatives = prepared_pure_alternatives_begin(context);
                else if (index == 2u)
                    prepared_pure_alternatives_next(context, &alternatives);
                if (!prepared_pure_compile_eval(
                        program, context, source->expr.elems[child],
                        prepared_pure_source_child(program, source_view, child),
                        depth + 1u, &children[index]))
                    return false;
            }
            prepared_pure_alternatives_end(context, &alternatives);
            return prepared_pure_add_node(
                program, (PreparedPureNode){.kind = PREPARED_PURE_IF},
                children, 3u, node_out);
        }
        if (control.operation == CETTA_CONTROL_SEQUENCE) {
            if (!prepared_pure_control_three_places(control, arity))
                return false;
            CettaExprIndex producer = (CettaExprIndex)control.source + 1u;
            CettaExprIndex binder = (CettaExprIndex)control.first + 1u;
            CettaExprIndex continuation = (CettaExprIndex)control.last + 1u;
            uint32_t bound = 0u;
            if (!prepared_pure_compile_eval(
                    program, context, source->expr.elems[producer],
                    prepared_pure_source_child(
                        program, source_view, producer),
                    depth + 1u, &bound))
                return prepared_pure_reject(
                    program, "let bound expression is outside the fragment",
                    source->expr.elems[producer]);
            /* PeTTa's `(let $y e $y)` is e: the bound value, unchanged.
             * A $y bound or retired once e is compiled (e may bind it) makes
             * the let a test of e's value. */
            if (source->expr.elems[binder]->kind == ATOM_VAR &&
                source->expr.elems[continuation]->kind == ATOM_VAR &&
                var_id_eq(source->expr.elems[binder]->var_id,
                          source->expr.elems[continuation]->var_id) &&
                !prepared_pure_context_lookup(
                    context, source->expr.elems[binder]->var_id, NULL) &&
                !prepared_pure_context_retired(
                    context, source->expr.elems[binder]->var_id) &&
                eval_current_language_id &&
                eval_current_language_id() == CETTA_LANGUAGE_PETTA &&
                cetta_prepared_pure_admission_normalize_enabled()) {
                prepared_pure_context_retire(
                    context, source->expr.elems[binder]->var_id);
                *node_out = bound;
                return true;
            }
            size_t saved_bindings = context->len;
            uint32_t pattern_index = 0u;
            if (!prepared_pure_compile_inert_bind_pattern(
                    program, context, source->expr.elems[binder],
                    prepared_pure_source_child(program, source_view, binder),
                    &pattern_index))
                return prepared_pure_reject(
                    program, "let pattern is outside the fragment",
                    source->expr.elems[binder]);
            uint32_t body = 0u;
            bool body_ok = prepared_pure_compile_eval(
                program, context, source->expr.elems[continuation],
                prepared_pure_source_child(
                    program, source_view, continuation),
                depth + 1u, &body);
            prepared_pure_context_end_scope(context, saved_bindings);
            if (!body_ok)
                return prepared_pure_reject(
                    program, "let body is outside the fragment",
                    source->expr.elems[continuation]);
            return prepared_pure_compile_source_bind(
                program, pattern_index, bound, body, node_out);
        }
        if (control.operation == CETTA_CONTROL_SEQUENCE_MANY) {
            if (arity != 2u || control.source >= arity ||
                control.last >= arity || control.source == control.last)
                return false;
            CettaExprIndex producer = (CettaExprIndex)control.source + 1u;
            CettaExprIndex continuation = (CettaExprIndex)control.last + 1u;
            Atom *pairs = source->expr.elems[producer];
            if (!pairs || pairs->kind != ATOM_EXPR)
                return prepared_pure_reject(
                    program, "let* bindings are outside the fragment", pairs);
            return prepared_pure_compile_bind_sequence(
                program, context, pairs,
                prepared_pure_source_child(program, source_view, producer), 0u,
                source->expr.elems[continuation],
                prepared_pure_source_child(program, source_view, continuation),
                depth, node_out);
        }
        return false;
    }

    CettaGsltRegisterResultKind result_kind;
    CettaGsltRegisterInstruction instruction;
    CettaGsltPreparedPureIntrinsicInstruction intrinsic_instruction;
    prepared_pure_note_read_head(program, head);
    /* A PeTTa space's own equations for a builtin head are how that space
     * evaluates it (in &self the builtin is protected): the canonical
     * evaluator applies that policy. */
    if (eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_PETTA &&
        (prepared_pure_register_program(program, head, arity, NULL, NULL) ||
         cetta_prepared_pure_intrinsic_program(head, arity, NULL)) &&
        space_equations_may_match_known_head(program->space, head))
        return prepared_pure_reject(program,
            "the space authors equations for a builtin head", source);
    if (prepared_pure_register_program(program,
            head, arity, &result_kind, &instruction)) {
        uint32_t *children = NULL;
        if (!prepared_pure_compile_children(
                program, context, &source->expr.elems[1], arity,
                source_view, 1u, depth, true, false, &children))
            return false;
        bool ok = prepared_pure_add_node(
            program,
            (PreparedPureNode){
                .kind = PREPARED_PURE_REGISTER,
                .atom = head_atom,
                .head = head,
                .instruction = instruction,
                .result_kind = result_kind,
                .undefined_type_operands =
                    prepared_pure_undefined_type_operands(
                        program, instruction, children, arity),
            },
            children, arity, node_out);
        free(children);
        return ok;
    }

    if (cetta_prepared_pure_intrinsic_program(
            head, arity, &intrinsic_instruction)) {
        uint32_t *children = NULL;
        if (!prepared_pure_compile_children(
                program, context, &source->expr.elems[1], arity,
                source_view, 1u, depth, true, false, &children))
            return false;
        bool ok = prepared_pure_add_node(
            program,
            (PreparedPureNode){
                .kind = PREPARED_PURE_INTRINSIC,
                .atom = head_atom,
                .head = head,
                .intrinsic_instruction = intrinsic_instruction,
            },
            children, arity, node_out);
        free(children);
        return ok;
    }

    /* Its calls of variable heads are admitted when they run (see
     * prepared_pure_head_index). */
    bool defined = false;
    bool dynamic = false;
    CettaGsltQueryEffect effect = space_query_static_effect_for_head(
        program->space, head, &defined, &dynamic);
    if (defined) {
        /* A macro call compiles as its expansion, each call of which is
         * asked its own effect; the macro's own effect reads its operands
         * as values, which they are not. */
        bool expanded = false;
        bool expansion_ok = prepared_pure_try_inline_syntax_consumer(
            program, context, source, depth, node_out, &expanded);
        if (expanded || !expansion_ok)
            return expansion_ok;
        expansion_ok = prepared_pure_try_expand_macro(
            program, context, source, source_view, NULL, depth, node_out,
            &expanded);
        if (expanded || !expansion_ok)
            return expansion_ok;
        if (effect != CETTA_GSLT_QUERY_EFFECT_PURE &&
            !(effect == CETTA_GSLT_QUERY_EFFECT_RELATIONAL_QUERY &&
              prepared_pure_owned_source(program, head, arity)))
            return prepared_pure_reject(
                program, "user call may have a relational effect", source);
        /* An unsupported typed head never joins the program. */
        uint8_t signature[66];
        if (!space_head_call_untyped(program->space, head, arity) &&
            (prepared_pure_wants_answers(program) ||
             program->call_mode != CETTA_GSLT_PURE_CALL_EAGER ||
             !prepared_pure_value_signature(
                 program->space, head, arity, signature)))
            return prepared_pure_reject(
                program, "call policy is unsupported", source);
        uint32_t head_index = 0u;
        if (!prepared_pure_head_index_admitted(
                program, head, &head_index))
            return false;
        if (!prepared_pure_head_call_policy(program, head_index, arity))
            return prepared_pure_reject(
                program, "call policy is unsupported", source);
        uint32_t *children = NULL;
        bool eager_arguments =
            program->call_mode == CETTA_GSLT_PURE_CALL_EAGER;
        if (!prepared_pure_compile_children(
                program, context, &source->expr.elems[1], arity,
                source_view, 1u, depth, eager_arguments,
                !program->allow_callable_templates,
                &children))
            return false;
        /* HE rejects a typed call whose argument's type is not the
         * parameter's before it evaluates anything; such a call is left to
         * it.  Arguments of unknown class are cast when the call runs, and
         * so is the argument whose class the answer takes (PARAMETER). */
        if (program->heads[head_index].typed) {
            const uint8_t *classes = &program->value_classes[
                program->heads[head_index].first_value_class];
            for (CettaExprLen i = 0u; i < arity; i++) {
                uint8_t known = prepared_pure_node_value_class(
                    program, children[i], NULL, 0u, 0u);
                if (classes[i] != PREPARED_PURE_VALUE_UNDEFINED &&
                    classes[i] != PREPARED_PURE_VALUE_PARAMETER &&
                    classes[i] != PREPARED_PURE_VALUE_STRUCTURAL &&
                    known != PREPARED_PURE_VALUE_UNKNOWN &&
                    known != classes[i]) {
                    free(children);
                    return prepared_pure_reject(
                        program, "typed argument is outside its parameter's class",
                        source);
                }
            }
        }
        bool ok = prepared_pure_add_node(
            program,
            (PreparedPureNode){
                .kind = PREPARED_PURE_CALL,
                .head = head,
                .auxiliary = head_index,
                .call_arguments_are_values = eager_arguments,
            },
            children, arity, node_out);
        free(children);
        return ok;
    }
    if (source_role == CETTA_PREPARED_PURE_SOURCE_CALL)
        return prepared_pure_reject(
            program, "translated call has no live implementation", source);
    PreparedPureHeadRole head_role =
        prepared_pure_head_role(program, source);
    if (head_role == PREPARED_PURE_HEAD_CALLABLE)
        return prepared_pure_reject(
            program, "unsupported evaluator syntax", source);
    if (head_role == PREPARED_PURE_HEAD_UNKNOWN)
        return prepared_pure_reject(
            program, "dialect-owned form requires canonical evaluation",
            source);
    /* A declared signature decides which of a constructor's arguments are
     * computed: HE keeps an argument at an Atom-typed position as written,
     * inside an equation's result as anywhere else.  The typed-demand
     * discipline owns such a constructor, as it owns a typed call.  PeTTa
     * computes a constructor's callable children whatever its declaration,
     * which is exactly the eager build below. */
    if (program->call_mode == CETTA_GSLT_PURE_CALL_EAGER &&
        !(eval_current_language_id &&
          eval_current_language_id() == CETTA_LANGUAGE_PETTA) &&
        !space_head_call_untyped(program->space, head, arity)) {
        /* One declared function type over computed parameters: HE computes
         * every argument, as the untyped build does, and the built atom is
         * checked by HE's typing where it is built. */
        if (!cetta_prepared_pure_he_checked_constructor(program->space, head,
                                                        arity))
            return prepared_pure_reject(
                program, "declared constructor signature decides argument demand",
                source);
        program->read_depends_on_all_decls = true;
        uint32_t *children = NULL;
        if (!prepared_pure_compile_children(
                program, context, source->expr.elems, source->expr.len,
                source_view, 0u, depth, true, false, &children))
            return false;
        bool ok = prepared_pure_add_node(
            program,
            (PreparedPureNode){.kind = PREPARED_PURE_TYPED_BUILD, .head = head},
            children, source->expr.len, node_out);
        free(children);
        return ok;
    }
    if (program->call_mode == CETTA_GSLT_PURE_CALL_EAGER) {
        uint32_t *children = NULL;
        if (!prepared_pure_compile_children(
                program, context, source->expr.elems, source->expr.len,
                source_view, 0u, depth, true, false, &children))
            return false;
        bool ok = prepared_pure_add_node(
            program, (PreparedPureNode){.kind = PREPARED_PURE_BUILD},
            children, source->expr.len, node_out);
        free(children);
        return ok;
    }
    return prepared_pure_compile_template(
        program, context, source, source_view,
        depth, true, node_out);
}

static bool prepared_pure_compile_eval(
    CettaPreparedPureProgram *program,
    PreparedPureCompileContext *context,
    Atom *source, const void *source_view,
    uint32_t depth, uint32_t *node_out) {
    return prepared_pure_compile_eval_with_role(
        program, context, source, source_view,
        prepared_pure_source_role(program, source_view), depth, node_out);
}

static bool prepared_pure_bind_pattern_vars(
    PreparedPureCompileContext *context, Atom *pattern, bool *repeated) {
    if (!context || !pattern || !repeated)
        return false;
    Atom **stack = NULL;
    size_t len = 0u;
    size_t cap = 0u;
    if (!prepared_pure_reserve(
            (void **)&stack, sizeof(*stack), &cap, 1u))
        return false;
    stack[len++] = pattern;
    while (len > 0u) {
        Atom *current = stack[--len];
        if (!current) {
            free(stack);
            return false;
        }
        if (current->kind == ATOM_VAR) {
            uint32_t existing = 0u;
            if (prepared_pure_context_lookup(
                    context, current->var_id, &existing)) {
                *repeated = true;
                continue;
            }
            if (!prepared_pure_context_bind(
                    context, current->var_id, false, NULL)) {
                free(stack);
                return false;
            }
            continue;
        }
        if (current->kind != ATOM_EXPR)
            continue;
        if (!prepared_pure_reserve(
                (void **)&stack, sizeof(*stack), &cap,
                len + current->expr.len)) {
            free(stack);
            return false;
        }
        for (CettaExprIndex i = 0u; i < current->expr.len; i++)
            stack[len++] = current->expr.elems[i];
    }
    free(stack);
    return true;
}

static int prepared_pure_var_slot_compare(
    const void *left_ptr, const void *right_ptr) {
    const PreparedPureVarSlot *left = left_ptr;
    const PreparedPureVarSlot *right = right_ptr;
    if (var_id_lt(left->var, right->var))
        return -1;
    if (var_id_lt(right->var, left->var))
        return 1;
    return 0;
}

static bool prepared_pure_append_pattern_vars(
    CettaPreparedPureProgram *program,
    const PreparedPureCompileContext *context,
    uint32_t *first_out, uint32_t *count_out) {
    if (!program || !context || !first_out || !count_out ||
        program->pattern_var_len > UINT32_MAX - context->len)
        return false;
    if (!prepared_pure_reserve(
            (void **)&program->pattern_vars,
            sizeof(*program->pattern_vars),
            &program->pattern_var_cap,
            program->pattern_var_len + context->len))
        return false;
    *first_out = (uint32_t)program->pattern_var_len;
    *count_out = (uint32_t)context->len;
    if (context->len > 0u) {
        PreparedPureVarSlot *destination =
            &program->pattern_vars[program->pattern_var_len];
        memcpy(destination, context->bindings,
               sizeof(*context->bindings) * context->len);
        qsort(destination, context->len, sizeof(*destination),
              prepared_pure_var_slot_compare);
    }
    program->pattern_var_len += context->len;
    return true;
}

/* The single-result machine may compile a multi-equation LHS only when every
 * same-arity pair is separated by information exposed at weak-head normal
 * form.  A variable overlaps everything.  Two expressions are separated here
 * only by outer arity or constructor head; differences below the constructor
 * would require a path-sensitive demand continuation, and overlapping equations
 * require a choicepoint machine.  Both cases therefore fall back to the
 * canonical evaluator instead of committing one result. */
static bool prepared_pure_patterns_whnf_disjoint(
    Atom *left, Atom *right) {
    if (!left || !right)
        return false;
    CettaGsltPatternKind left_kind = left->kind == ATOM_VAR
        ? CETTA_GSLT_PATTERN_VARIABLE
        : left->kind == ATOM_EXPR
          ? CETTA_GSLT_PATTERN_EXPRESSION
          : CETTA_GSLT_PATTERN_ATOM;
    CettaGsltPatternKind right_kind = right->kind == ATOM_VAR
        ? CETTA_GSLT_PATTERN_VARIABLE
        : right->kind == ATOM_EXPR
          ? CETTA_GSLT_PATTERN_EXPRESSION
          : CETTA_GSLT_PATTERN_ATOM;
    bool expressions = left->kind == ATOM_EXPR &&
                       right->kind == ATOM_EXPR;
    uint64_t left_arity = expressions ? left->expr.len : 0u;
    uint64_t right_arity = expressions ? right->expr.len : 0u;
    Atom *left_head = expressions && left->expr.len > 0u
        ? left->expr.elems[0] : NULL;
    Atom *right_head = expressions && right->expr.len > 0u
        ? right->expr.elems[0] : NULL;
    return cetta_gslt_pure_call_whnf_disjoint(
        left_kind, right_kind,
        !expressions && atom_eq(left, right),
        left_arity, right_arity,
        left_head && left_head->kind != ATOM_VAR &&
            left_head->kind != ATOM_EXPR,
        right_head && right_head->kind != ATOM_VAR &&
            right_head->kind != ATOM_EXPR,
        left_head && right_head && atom_eq(left_head, right_head));
}

static bool prepared_pure_equations_whnf_disjoint(
    const PreparedPureEquation *left, const PreparedPureEquation *right) {
    if (!left || !right)
        return false;
    if (left->arity != right->arity)
        return true;
    if (!left->lhs || !right->lhs || left->lhs->kind != ATOM_EXPR ||
        right->lhs->kind != ATOM_EXPR)
        return false;
    for (CettaExprIndex i = 0u; i < left->arity; i++) {
        if (prepared_pure_patterns_whnf_disjoint(
                left->lhs->expr.elems[i + 1u],
                right->lhs->expr.elems[i + 1u]))
            return true;
    }
    return false;
}

/* Fast common-case determinacy proof.  A single argument whose equations
 * are all distinct literals or distinct exact expression-head/arity pairs is
 * already a complete weak-head discriminator.  Proving that fact with an
 * open-addressed set avoids the old O(C^2) pairwise overlap pass for large
 * generated dispatch families; complex jointly-discriminating patterns retain
 * the exact pairwise fallback below. */
typedef struct {
    uint8_t kind;
    uint32_t expression_length;
    Atom *atom;
} PreparedPureWhnfDiscriminatorKey;

static size_t prepared_pure_whnf_discriminator_hash(
    uint8_t kind, uint32_t expression_length, Atom *atom) {
    uint64_t bits = (uint64_t)kind * UINT64_C(0x9e3779b185ebca87);
    bits ^= (uint64_t)expression_length *
        UINT64_C(0xc2b2ae3d27d4eb4f);
    bits ^= (uint64_t)atom_hash(atom) *
        UINT64_C(0x165667b19e3779f9);
    bits ^= bits >> 33u;
    bits *= UINT64_C(0xff51afd7ed558ccd);
    bits ^= bits >> 33u;
    return (size_t)bits;
}

static bool prepared_pure_whnf_discriminator_key_equal(
    const PreparedPureWhnfDiscriminatorKey *key,
    uint8_t kind, uint32_t expression_length, Atom *atom) {
    return key && key->kind == kind &&
           key->expression_length == expression_length && key->atom && atom &&
           (key->atom == atom || atom_eq(key->atom, atom));
}

static bool prepared_pure_argument_is_standalone_whnf_discriminator(
    const CettaPreparedPureProgram *program,
    const PreparedPureHead *head, uint32_t argument) {
    if (!program || !head || head->equation_count < 2u ||
        head->first_equation > program->equation_len ||
        head->equation_count > program->equation_len - head->first_equation)
        return false;
    uint32_t bucket_count = 4u;
    while (bucket_count < head->equation_count * 2u) {
        if (bucket_count > UINT32_MAX / 2u)
            return false;
        bucket_count *= 2u;
    }
    PreparedPureWhnfDiscriminatorKey *keys = calloc(
        head->equation_count, sizeof(*keys));
    uint32_t *buckets = calloc(bucket_count, sizeof(*buckets));
    if (!keys || !buckets) {
        free(keys);
        free(buckets);
        return false;
    }
    uint32_t key_count = 0u;
    bool distinct = true;
    uint32_t mask = bucket_count - 1u;
    for (uint32_t i = 0u; i < head->equation_count && distinct; i++) {
        const PreparedPureEquation *equation =
            &program->equations[head->first_equation + i];
        if (!equation->lhs || equation->lhs->kind != ATOM_EXPR ||
            argument >= equation->arity) {
            distinct = false;
            break;
        }
        Atom *pattern = equation->lhs->expr.elems[argument + 1u];
        if (!pattern || pattern->kind == ATOM_VAR) {
            distinct = false;
            break;
        }
        uint8_t kind = 1u;
        uint32_t expression_length = 0u;
        Atom *atom = pattern;
        if (pattern->kind == ATOM_EXPR) {
            expression_length = pattern->expr.len;
            Atom *pattern_head = expression_length > 0u
                ? pattern->expr.elems[0] : NULL;
            if (!pattern_head || pattern_head->kind == ATOM_VAR ||
                pattern_head->kind == ATOM_EXPR) {
                distinct = false;
                break;
            }
            kind = 2u;
            atom = pattern_head;
        }
        uint32_t bucket = (uint32_t)(
            prepared_pure_whnf_discriminator_hash(
                kind, expression_length, atom) & mask);
        bool inserted = false;
        for (uint32_t probe = 0u; probe < bucket_count; probe++) {
            uint32_t encoded = buckets[bucket];
            if (encoded == 0u) {
                if (key_count >= head->equation_count) {
                    distinct = false;
                    break;
                }
                keys[key_count] = (PreparedPureWhnfDiscriminatorKey){
                    .kind = kind,
                    .expression_length = expression_length,
                    .atom = atom,
                };
                buckets[bucket] = ++key_count;
                inserted = true;
                break;
            }
            uint32_t key_index = encoded - 1u;
            if (key_index >= key_count) {
                distinct = false;
                break;
            }
            if (prepared_pure_whnf_discriminator_key_equal(
                    &keys[key_index], kind, expression_length, atom)) {
                distinct = false;
                break;
            }
            bucket = (bucket + 1u) & mask;
        }
        if (!inserted && distinct)
            distinct = false;
    }
    free(keys);
    free(buckets);
    return distinct;
}

static bool prepared_pure_head_is_whnf_determinate(
    const CettaPreparedPureProgram *program,
    const PreparedPureHead *head) {
    if (!program || !head ||
        head->first_equation > program->equation_len ||
        head->equation_count > program->equation_len - head->first_equation)
        return false;
    if (head->equation_count > 1u) {
        uint32_t arity = program->equations[head->first_equation].arity;
        bool same_arity = arity <= 64u;
        for (uint32_t i = 1u; i < head->equation_count; i++) {
            if (program->equations[head->first_equation + i].arity != arity) {
                same_arity = false;
                break;
            }
        }
        if (same_arity) {
            for (uint32_t argument = 0u; argument < arity; argument++) {
                if (prepared_pure_argument_is_standalone_whnf_discriminator(
                        program, head, argument))
                    return true;
            }
        }
    }
    for (uint32_t i = 0u; i < head->equation_count; i++) {
        const PreparedPureEquation *left =
            &program->equations[head->first_equation + i];
        for (uint32_t j = i + 1u; j < head->equation_count; j++) {
            const PreparedPureEquation *right =
                &program->equations[head->first_equation + j];
            if (!prepared_pure_equations_whnf_disjoint(left, right))
                return false;
        }
    }
    return true;
}

static bool prepared_pure_compile_decision_group(
    CettaPreparedPureProgram *program, PreparedPureHead *head,
    uint32_t arity) {
    if (!program || !head || arity > 64u ||
        head->first_equation > program->equation_len ||
        head->equation_count > program->equation_len - head->first_equation)
        return false;

    uint32_t equation_count = 0u;
    for (uint32_t i = 0u; i < head->equation_count; i++) {
        if (program->equations[head->first_equation + i].arity == arity)
            equation_count++;
    }
    if (equation_count < PREPARED_PURE_DECISION_MIN_EQUATIONS || arity == 0u)
        return true;
    if (program->decision_len >= UINT32_MAX ||
        !prepared_pure_reserve(
            (void **)&program->decisions,
            sizeof(*program->decisions), &program->decision_cap,
            program->decision_len + 1u))
        return false;

    CettaMatchDecisionEquation *equations =
        malloc(sizeof(*equations) * equation_count);
    if (!equations)
        return false;
    uint64_t universally_constrained =
        arity == 64u
            ? UINT64_MAX
            : (UINT64_C(1) << arity) - 1u;
    uint32_t write = 0u;
    for (uint32_t i = 0u; i < head->equation_count; i++) {
        uint32_t equation_index = head->first_equation + i;
        PreparedPureEquation *equation = &program->equations[equation_index];
        if (equation->arity != arity)
            continue;
        if (!equation->lhs || equation->lhs->kind != ATOM_EXPR ||
            equation->lhs->expr.len != arity + 1u) {
            free(equations);
            return false;
        }
        equations[write++] = (CettaMatchDecisionEquation){
            .pattern = equation->lhs,
            .source_ref = equation_index,
        };
        for (uint32_t argument = 0u; argument < arity; argument++) {
            Atom *pattern = equation->lhs->expr.elems[argument + 1u];
            if (!pattern || pattern->kind == ATOM_VAR) {
                universally_constrained &=
                    ~(UINT64_C(1) << argument);
            }
        }
    }
    if (write != equation_count) {
        free(equations);
        return false;
    }

    CettaMatchDecision *selector =
        cetta_match_decision_compile_equation_projection(
        program->equation_projection,
        program->match_decision_semantics,
        equations, equation_count, CETTA_MATCH_DECISION_DEEP,
        0u, cetta_match_decision_realization_from_process(),
        NULL, NULL);
    free(equations);
    if (!selector)
        return false;

    uint32_t decision_index = (uint32_t)program->decision_len;
    program->decisions[program->decision_len++] =
        (PreparedPureDecisionProgram){
            .arity = arity,
            .equation_count = equation_count,
            .universally_constrained_arguments =
                universally_constrained,
            .selector = selector,
        };
    head = &program->heads[(uint32_t)(head - program->heads)];
    if (head->decision_count == 0u)
        head->first_decision = decision_index;
    head->decision_count++;
    return true;
}

/* The key an equation's compiled match tests at argument `position`: the
 * first op reading that argument's register compares it with a symbol, or
 * reads it as an expression whose head the next op compares with a symbol.
 * Any other first op -- a variable, a literal of another kind, a head that
 * is not a symbol -- tests no key there. */
static PreparedPureArgumentKey prepared_pure_equation_position_key(
    const CettaPreparedPureProgram *program,
    const PreparedPureEquation *equation, uint32_t position) {
    PreparedPureArgumentKey key = {.symbol = SYMBOL_ID_NONE};
    const PreparedPureMatchOp *first =
        &program->match_ops[equation->first_match_op];
    const PreparedPureMatchOp *end = first + equation->match_op_count;
    for (const PreparedPureMatchOp *op = first; op < end; op++) {
        if (op->source != position)
            continue;
        if (op->kind == PREPARED_PURE_MATCH_OP_ATOM && op->literal &&
            op->literal->kind == ATOM_SYMBOL) {
            key.symbol = op->literal->sym_id;
        } else if (op->kind == PREPARED_PURE_MATCH_OP_EXPR &&
                   op->length > 0u && op + 1 < end &&
                   op[1].kind == PREPARED_PURE_MATCH_OP_ATOM &&
                   op[1].source == op->operand && op[1].literal &&
                   op[1].literal->kind == ATOM_SYMBOL) {
            key.symbol = op[1].literal->sym_id;
            key.length = op->length;
        }
        break;
    }
    return key;
}

/* Whether every op of an equation's compiled match after its test of the
 * first argument's key `key` binds a variable met for the first time to an
 * argument, or to a field of the keyed expression. */
static bool prepared_pure_binds_after_key(
    const CettaPreparedPureProgram *program,
    const PreparedPureEquation *equation,
    const PreparedPureArgumentKey *key) {
    if (key->symbol == SYMBOL_ID_NONE)
        return false;
    const PreparedPureMatchOp *ops =
        &program->match_ops[equation->first_match_op];
    uint32_t key_ops = key->length > 0u ? 2u : 1u;
    uint32_t base = key->length > 0u ? ops[0].operand : 0u;
    if (equation->match_op_count < key_ops)
        return false;
    for (uint32_t i = key_ops; i < equation->match_op_count; i++) {
        const PreparedPureMatchOp *op = &ops[i];
        if (op->kind != PREPARED_PURE_MATCH_OP_BIND ||
            (op->source >= equation->arity &&
             (op->source < base || op->source - base >= key->length)))
            return false;
    }
    return true;
}

/* Whether two equations' keys at the first `positions` arguments tell them
 * apart: some position tests a key in both, and the keys differ
 * (KeyedEquationSelection.apart). */
static bool prepared_pure_keys_apart(
    const PreparedPureArgumentKey *left,
    const PreparedPureArgumentKey *right, uint32_t positions) {
    for (uint32_t p = 0u; p < positions; p++) {
        if (left[p].symbol != SYMBOL_ID_NONE &&
            right[p].symbol != SYMBOL_ID_NONE &&
            (left[p].symbol != right[p].symbol ||
             left[p].length != right[p].length))
            return true;
    }
    return false;
}

static inline uint64_t prepared_pure_argument_key_value(
    const PreparedPureArgumentKey *key) {
    return (uint64_t)key->symbol << 32 | key->length;
}

static int prepared_pure_compare_argument_keys(const void *left, const void *right) {
    uint64_t a = prepared_pure_argument_key_value(left);
    uint64_t b = prepared_pure_argument_key_value(right);
    return a < b ? -1 : a > b ? 1 : 0;
}

/* Publish a table already written after the live key array. A sorted
 * single-column table certifies separation by adjacent keys. */
static bool prepared_pure_publish_key_group(
    CettaPreparedPureProgram *program, uint32_t head_index, uint32_t arity,
    uint32_t count, uint32_t positions, uint32_t tested) {
    uint32_t first = (uint32_t)program->argument_key_len;
    PreparedPureArgumentKey *keys = &program->argument_keys[first];
    if (positions == 1u) {
        uint32_t i = 1u;
        for (; i < count; i++) {
            int order = prepared_pure_compare_argument_keys(&keys[i - 1u], &keys[i]);
            if (order == 0)
                return true;
            if (order > 0)
                break;
        }
        if (i < count) {
            qsort(keys, count, sizeof(*keys), prepared_pure_compare_argument_keys);
            for (i = 1u; i < count; i++)
                if (prepared_pure_argument_key_value(&keys[i - 1u]) ==
                    prepared_pure_argument_key_value(&keys[i]))
                    return true;
        }
    }
    if (program->decision_len >= UINT32_MAX ||
        !prepared_pure_reserve((void **)&program->decisions,
            sizeof(*program->decisions), &program->decision_cap,
            program->decision_len + 1u))
        return false;
    program->argument_key_len += (size_t)count * positions;
    for (uint32_t i = 0u; i < count; i++) {
        const PreparedPureArgumentKey *key = &keys[(size_t)i * positions];
        PreparedPureEquation *equation = &program->equations[key->equation];
        equation->binds_after_key = prepared_pure_binds_after_key(program, equation, key);
    }
    uint32_t decision = (uint32_t)program->decision_len;
    program->decisions[program->decision_len++] = (PreparedPureDecisionProgram){
        .arity = arity, .equation_count = count, .keyed = true,
        .first_key = first, .key_positions = positions, .tested_positions = tested,
    };
    PreparedPureHead *head = &program->heads[head_index];
    if (head->decision_count == 0u)
        head->first_decision = decision;
    head->decision_count++;
    return true;
}

static bool prepared_pure_compile_unary_keys(
    CettaPreparedPureProgram *program, uint32_t head_index, uint32_t count) {
    if (program->argument_key_len > UINT32_MAX - count ||
        !prepared_pure_reserve((void **)&program->argument_keys,
            sizeof(*program->argument_keys), &program->argument_key_cap,
            program->argument_key_len + count))
        return false;
    const PreparedPureHead *head = &program->heads[head_index];
    PreparedPureArgumentKey *keys = &program->argument_keys[program->argument_key_len];
    for (uint32_t i = 0u, next = 0u; i < head->equation_count; i++) {
        uint32_t ref = head->first_equation + i;
        const PreparedPureEquation *equation = &program->equations[ref];
        if (equation->arity != 1u)
            continue;
        PreparedPureArgumentKey key = prepared_pure_equation_position_key(program, equation, 0u);
        if (key.symbol == SYMBOL_ID_NONE)
            return true;
        key.equation = ref;
        keys[next++] = key;
    }
    return prepared_pure_publish_key_group(program, head_index, 1u, count, 1u, 1u);
}

/* A group is keyed when its equations' compiled
 * matches test keys at the first few arguments and every two equations
 * test different keys at one of them.  At most one equation then admits a
 * call's arguments (KeyedEquationSelection.admitted_length_le_one), every
 * other one failing a key test, so a call runs at most that equation, and
 * that selects what the scan of every equation selects
 * (KeyedEquationSelection.select_admitted, select_not_ambiguous_of_apart;
 * MatchDecisionContract.mem_candidates_of_realizes).  The fewest positions
 * that tell every two apart are kept.  The keys come from compiled matches
 * alone, which a dialect's pattern view never reinterprets: such a pattern
 * leaves its equation uncompiled and the group unkeyed. */
static bool prepared_pure_compile_key_group(
    CettaPreparedPureProgram *program, uint32_t head_index,
    uint32_t arity) {
    const PreparedPureHead *head = &program->heads[head_index];
    uint32_t count = 0u;
    for (uint32_t i = 0u; i < head->equation_count; i++) {
        const PreparedPureEquation *equation =
            &program->equations[head->first_equation + i];
        if (equation->arity != arity)
            continue;
        if (!equation->compiled_match)
            return true;
        count++;
    }
    if (arity == 0u || count < 2u)
        return true;
    if (arity == 1u)
        return prepared_pure_compile_unary_keys(program, head_index, count);
    if (count >= PREPARED_PURE_DECISION_MIN_EQUATIONS)
        return true;
    uint32_t most = arity < PREPARED_PURE_KEY_MAX_POSITIONS
        ? arity : PREPARED_PURE_KEY_MAX_POSITIONS;
    PreparedPureArgumentKey
        keys[PREPARED_PURE_DECISION_MIN_EQUATIONS]
            [PREPARED_PURE_KEY_MAX_POSITIONS];
    uint32_t written = 0u;
    for (uint32_t i = 0u; i < head->equation_count; i++) {
        uint32_t equation_index = head->first_equation + i;
        const PreparedPureEquation *equation =
            &program->equations[equation_index];
        if (equation->arity != arity)
            continue;
        for (uint32_t p = 0u; p < most; p++) {
            keys[written][p] = prepared_pure_equation_position_key(
                program, equation, p);
            keys[written][p].equation = equation_index;
        }
        written++;
    }
    uint32_t positions = 0u;
    for (uint32_t k = 1u; k <= most && positions == 0u; k++) {
        bool apart = true;
        for (uint32_t i = 0u; apart && i < written; i++) {
            for (uint32_t j = i + 1u; apart && j < written; j++)
                apart = prepared_pure_keys_apart(keys[i], keys[j], k);
        }
        if (apart)
            positions = k;
    }
    if (positions == 0u)
        return true;
    size_t total = (size_t)written * positions;
    if (program->argument_key_len > UINT32_MAX - total ||
        !prepared_pure_reserve(
            (void **)&program->argument_keys,
            sizeof(*program->argument_keys), &program->argument_key_cap,
            program->argument_key_len + total))
        return false;
    PreparedPureArgumentKey *stored = &program->argument_keys[program->argument_key_len];
    uint32_t tested = 0u;
    for (uint32_t i = 0u; i < written; i++) {
        for (uint32_t p = 0u; p < positions; p++) {
            *stored++ = keys[i][p];
            if (keys[i][p].symbol != SYMBOL_ID_NONE)
                tested |= UINT32_C(1) << p;
        }
    }
    return prepared_pure_publish_key_group(program, head_index, arity, written, positions, tested);
}

static bool prepared_pure_compile_decisions_for_head(
    CettaPreparedPureProgram *program, uint32_t head_index) {
    if (!program || head_index >= program->head_len)
        return false;
    PreparedPureHead *head = &program->heads[head_index];
    for (uint32_t i = 0u; i < head->equation_count; i++) {
        uint32_t arity =
            program->equations[head->first_equation + i].arity;
        bool seen = false;
        for (uint32_t j = 0u; j < i; j++) {
            if (program->equations[head->first_equation + j].arity == arity) {
                seen = true;
                break;
            }
        }
        if (seen)
            continue;
        size_t prior = program->decision_len;
        if (!prepared_pure_compile_key_group(program, head_index, arity))
            return false;
        /* Dialect-owned pattern views may reinterpret the outer pattern
         * shape.  Until the LanguageDef compiler emits a corresponding
         * discriminator, retain the exact generic matcher as the only
         * authority for a selector. */
        head = &program->heads[head_index];
        if (program->decision_len == prior && !program->pattern_view &&
            !prepared_pure_compile_decision_group(program, head, arity))
            return false;
        head = &program->heads[head_index];
    }
    head->keyed = head->decision_count == 1u &&
        program->decisions[head->first_decision].keyed;
    return true;
}

/* Mark only the result-preserving spine of an equation body.  A call reached
 * through a selected branch or let body is still in tail position; operands,
 * conditions, and bound expressions are not. */
static bool prepared_pure_mark_tail_spine(
    CettaPreparedPureProgram *program, uint32_t node_index,
    uint32_t depth) {
    if (!program || node_index >= program->node_len ||
        depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return false;
    PreparedPureNode *node = &program->nodes[node_index];
    node->tail_position = true;
    if (node->kind == PREPARED_PURE_IF) {
        if (node->child_count != 3u)
            return false;
        return prepared_pure_mark_tail_spine(
                   program,
                   program->children[node->first_child + 1u],
                   depth + 1u) &&
               prepared_pure_mark_tail_spine(
                   program,
                   program->children[node->first_child + 2u],
                   depth + 1u);
    }
    if (node->kind == PREPARED_PURE_BIND) {
        if (node->child_count != 2u)
            return false;
        return prepared_pure_mark_tail_spine(
            program, program->children[node->first_child + 1u],
            depth + 1u);
    }
    return true;
}

static bool prepared_pure_equation_var_slot(
    const CettaPreparedPureProgram *program,
    const PreparedPureEquation *equation, VarId var,
    uint32_t *slot_out);

/* Emit the match of one pattern node read from register `source`.  Clears
 * *compilable, emitting nothing further, when a node needs the general
 * matcher: a dialect view form, or a bound exceeded. */
static bool prepared_pure_emit_match_ops(
    CettaPreparedPureProgram *program, PreparedPureEquation *equation,
    Atom *pattern, uint32_t source, uint32_t *next_register,
    bool *compilable) {
    if (!*compilable)
        return true;
    if (!pattern) {
        *compilable = false;
        return true;
    }
    PreparedPureMatchOp op = {.source = source};
    if (pattern->kind == ATOM_VAR) {
        uint32_t slot = 0u;
        if (!prepared_pure_equation_var_slot(
                program, equation, pattern->var_id, &slot) ||
            slot >= equation->body.local_count) {
            *compilable = false;
            return true;
        }
        op.kind = PREPARED_PURE_MATCH_OP_BIND;
        op.operand = slot;
        const PreparedPureMatchOp *emitted =
            &program->match_ops[equation->first_match_op];
        for (uint32_t i = 0u; i < equation->match_op_count; i++) {
            if (emitted[i].kind == PREPARED_PURE_MATCH_OP_BIND &&
                emitted[i].operand == slot) {
                op.kind = PREPARED_PURE_MATCH_OP_SAME;
                break;
            }
        }
    } else {
        if (program->pattern_view) {
            CettaPreparedPurePatternView view = {0};
            if (program->pattern_view(pattern, pattern, &view) !=
                    CETTA_PREPARED_PURE_PATTERN_VIEW_NOT_APPLICABLE) {
                *compilable = false;
                return true;
            }
        }
        if (pattern->kind == ATOM_EXPR) {
            if (pattern->expr.len >
                    PREPARED_PURE_MATCH_MAX_REGISTERS - *next_register) {
                *compilable = false;
                return true;
            }
            op.kind = PREPARED_PURE_MATCH_OP_EXPR;
            op.literal = pattern;
            op.operand = *next_register;
            op.length = pattern->expr.len;
            *next_register += pattern->expr.len;
        } else {
            op.kind = PREPARED_PURE_MATCH_OP_ATOM;
            op.literal = pattern;
        }
    }
    if (equation->match_op_count >= PREPARED_PURE_MATCH_MAX_OPS) {
        *compilable = false;
        return true;
    }
    if (!prepared_pure_reserve(
            (void **)&program->match_ops, sizeof(*program->match_ops),
            &program->match_op_cap, program->match_op_len + 1u))
        return false;
    program->match_ops[program->match_op_len++] = op;
    equation->match_op_count++;
    if (op.kind != PREPARED_PURE_MATCH_OP_EXPR)
        return true;
    for (CettaExprIndex i = 0u; i < pattern->expr.len; i++) {
        if (!prepared_pure_emit_match_ops(
                program, equation, pattern->expr.elems[i],
                op.operand + i, next_register, compilable))
            return false;
    }
    return true;
}

/* Compile the patterns of an equation that has some constructor pattern.
 * A variable's first occurrence binds its slot and each later one compares
 * with it; ops run in emission order, so every bind precedes its checks. */
static bool prepared_pure_record_match_program(
    CettaPreparedPureProgram *program, PreparedPureEquation *equation) {
    equation->compiled_match = false;
    equation->first_match_op = (uint32_t)program->match_op_len;
    equation->match_op_count = 0u;
    if (equation->arity > PREPARED_PURE_MATCH_MAX_REGISTERS ||
        program->match_op_len > UINT32_MAX - PREPARED_PURE_MATCH_MAX_OPS)
        return true;
    uint32_t next_register = equation->arity;
    bool compilable = true;
    for (uint32_t i = 0u; compilable && i < equation->arity; i++) {
        if (!prepared_pure_emit_match_ops(
                program, equation, equation->lhs->expr.elems[i + 1u], i,
                &next_register, &compilable))
            return false;
    }
    if (!compilable) {
        program->match_op_len = equation->first_match_op;
        equation->match_op_count = 0u;
        return true;
    }
    equation->match_register_count = next_register;
    equation->first_bind_op = UINT32_MAX;
    for (uint32_t i = 0u; i < equation->match_op_count; i++) {
        if (program->match_ops[equation->first_match_op + i].kind ==
                PREPARED_PURE_MATCH_OP_BIND) {
            equation->first_bind_op = i;
            break;
        }
    }
    equation->compiled_match = true;
    return true;
}

/* The child of an equation body that builds a value around one call: the
 * body is a constructor, not one whose head is bound at run time, and
 * exactly one of its children is a call, other than its head.  Its value is
 * then the call's value built into the rest of the constructor, and the
 * call can run in the caller's place while the constructor waits as a
 * recorded context (ContextStackEvaluation.withContexts_eq). */
static uint32_t prepared_pure_context_hole(
    const CettaPreparedPureProgram *program, uint32_t root) {
    if (!program || root >= program->node_len)
        return PREPARED_PURE_NO_CONTEXT;
    const PreparedPureNode *node = &program->nodes[root];
    if (node->kind != PREPARED_PURE_BUILD ||
        node->auxiliary == PREPARED_PURE_BUILD_DATA_HEAD ||
        node->child_count < 2u ||
        node->child_count > PREPARED_PURE_CONTEXT_MAX_CHILDREN)
        return PREPARED_PURE_NO_CONTEXT;
    uint32_t hole = PREPARED_PURE_NO_CONTEXT;
    for (uint32_t i = 0u; i < node->child_count; i++) {
        uint32_t child = program->children[node->first_child + i];
        if (child >= program->node_len ||
            program->nodes[child].kind != PREPARED_PURE_CALL)
            continue;
        if (i == 0u || hole != PREPARED_PURE_NO_CONTEXT)
            return PREPARED_PURE_NO_CONTEXT;
        hole = i;
    }
    return hole;
}

/* Whether node `index` is read without evaluation: a literal or a slot. */
static bool prepared_pure_node_is_read(
    const CettaPreparedPureProgram *program, uint32_t index) {
    return index < program->node_len &&
        (program->nodes[index].kind == PREPARED_PURE_LITERAL ||
         program->nodes[index].kind == PREPARED_PURE_SLOT);
}

/* Append one read of a context's plan: a literal, or a local slot. */
static bool prepared_pure_append_context_read(
    CettaPreparedPureProgram *program,
    const PreparedPureEquation *equation, uint32_t index) {
    if (!prepared_pure_node_is_read(program, index))
        return false;
    const PreparedPureNode *node = &program->nodes[index];
    PreparedPureContextRead read = {.literal = node->atom};
    if (node->kind == PREPARED_PURE_SLOT) {
        if (node->auxiliary >= equation->body.local_count)
            return false;
        read = (PreparedPureContextRead){.slot = node->auxiliary};
    } else if (!read.literal) {
        return false;
    }
    if (!prepared_pure_reserve(
            (void **)&program->context_reads,
            sizeof(*program->context_reads), &program->context_read_cap,
            program->context_read_len + 1u))
        return false;
    program->context_reads[program->context_read_len++] = read;
    return true;
}

/* The read plan of an equation's context, when recording it only reads:
 * the constructor's other children, then the call's arguments.  Leaves
 * first_context_read at PREPARED_PURE_NO_CONTEXT otherwise. */
static void prepared_pure_compile_context_reads(
    CettaPreparedPureProgram *program, PreparedPureEquation *equation) {
    equation->first_context_read = PREPARED_PURE_NO_CONTEXT;
    uint32_t hole = equation->context_hole;
    if (hole == PREPARED_PURE_NO_CONTEXT ||
        program->context_read_len >= UINT32_MAX / 2u)
        return;
    size_t first = program->context_read_len;
    const PreparedPureNode *build = &program->nodes[equation->body.root];
    uint32_t call_index = program->children[build->first_child + hole];
    for (uint32_t i = 0u; i < build->child_count; i++) {
        if (i != hole &&
            !prepared_pure_append_context_read(
                program, equation,
                program->children[build->first_child + i])) {
            program->context_read_len = first;
            return;
        }
    }
    const PreparedPureNode *call = &program->nodes[call_index];
    for (uint32_t i = 0u; i < call->child_count; i++) {
        if (!prepared_pure_append_context_read(
                program, equation,
                program->children[call->first_child + i])) {
            program->context_read_len = first;
            return;
        }
    }
    equation->first_context_read = (uint32_t)first;
}

/* The head argument a PeTTa body destructures first with decons-atom, as
 * `(let PATTERN (decons-atom $x) ...)` with a pattern of variables (so no
 * call runs before the value) and $x a head argument; else
 * PREPARED_PURE_NO_DECONS_GUARD. */
static uint32_t prepared_pure_decons_guard_argument(Atom *lhs, Atom *rhs) {
    if (!lhs || !rhs || lhs->kind != ATOM_EXPR || rhs->kind != ATOM_EXPR ||
        rhs->expr.len != 4u ||
        !atom_is_symbol_id(rhs->expr.elems[0], g_builtin_syms.let))
        return PREPARED_PURE_NO_DECONS_GUARD;
    Atom *pattern = rhs->expr.elems[1];
    if (pattern->kind == ATOM_EXPR) {
        for (CettaExprIndex i = 0u; i < pattern->expr.len; i++)
            if (pattern->expr.elems[i]->kind != ATOM_VAR)
                return PREPARED_PURE_NO_DECONS_GUARD;
    } else if (pattern->kind != ATOM_VAR) {
        return PREPARED_PURE_NO_DECONS_GUARD;
    }
    Atom *value = rhs->expr.elems[2];
    if (value->kind != ATOM_EXPR || value->expr.len != 2u ||
        !atom_is_symbol_id(value->expr.elems[0], g_builtin_syms.decons_atom) ||
        value->expr.elems[1]->kind != ATOM_VAR)
        return PREPARED_PURE_NO_DECONS_GUARD;
    for (CettaExprIndex i = 1u; i < lhs->expr.len; i++)
        if (lhs->expr.elems[i]->kind == ATOM_VAR &&
            atom_eq(lhs->expr.elems[i], value->expr.elems[1]))
            return (uint32_t)(i - 1u);
    return PREPARED_PURE_NO_DECONS_GUARD;
}

/* Record the argument-to-slot map of an equation whose argument patterns are
 * all variables; matching it binds each argument to its slot, or compares it
 * with a repeated variable's first value.  Other equations compile a match
 * program when their patterns allow it, and keep the general matcher
 * otherwise. */
static bool prepared_pure_record_argument_slots(
    CettaPreparedPureProgram *program, PreparedPureEquation *equation) {
    equation->variable_arguments = false;
    for (uint32_t i = 0u; i < equation->arity; i++) {
        Atom *pattern = equation->lhs->expr.elems[i + 1u];
        if (!pattern || pattern->kind != ATOM_VAR)
            return prepared_pure_record_match_program(program, equation);
    }
    if (program->argument_slot_len > UINT32_MAX - equation->arity ||
        !prepared_pure_reserve(
            (void **)&program->argument_slots,
            sizeof(*program->argument_slots), &program->argument_slot_cap,
            program->argument_slot_len + equation->arity))
        return false;
    size_t first = program->argument_slot_len;
    for (uint32_t i = 0u; i < equation->arity; i++) {
        uint32_t slot = 0u;
        if (!prepared_pure_equation_var_slot(
                program, equation,
                equation->lhs->expr.elems[i + 1u]->var_id, &slot) ||
            slot >= equation->body.local_count)
            return true;
        program->argument_slots[first + i] = slot;
    }
    program->argument_slot_len += equation->arity;
    equation->first_argument_slot = (uint32_t)first;
    equation->variable_arguments = true;
    return true;
}

static bool prepared_pure_compile_head(
    CettaPreparedPureProgram *program, uint32_t head_index) {
    if (!program || head_index >= program->head_len)
        return false;
    PreparedPureHead *head = &program->heads[head_index];
    if (head->compiled)
        return true;
    SpaceTheoryView view = space_theory_view_borrow(program->space);
    head->declares_type =
        space_theory_view_head_declares_type(&view, head->head);
    if (head->declares_type || head->typed)
        program->read_depends_on_all_decls = true;
    SpaceEquationCursor cursor;
    if (!space_equation_cursor_init(program->space, head->head, &cursor))
        return false;
    head->first_equation = (uint32_t)program->equation_len;
    size_t occurrence_ordinal = 0u;
    for (;;) {
        SpaceEquationOccurrenceId id;
        SpaceEquationCursorStep step =
            space_equation_cursor_next(&cursor, &id);
        if (step == SPACE_EQUATION_CURSOR_END)
            break;
        if (step != SPACE_EQUATION_CURSOR_ITEM ||
            program->equation_len >= PREPARED_PURE_MAX_EQUATIONS ||
            program->equation_len >= UINT32_MAX)
            return false;
        SpaceEquationOccurrence occurrence = {0};
        if (!space_equation_occurrence_resolve(id, &occurrence) ||
            !occurrence.lhs || occurrence.lhs->kind != ATOM_EXPR ||
            occurrence.lhs->expr.len == 0u ||
            !atom_is_symbol_id(
                occurrence.lhs->expr.elems[0], head->head))
            return prepared_pure_reject(
                program, "wildcard or malformed equation", occurrence.lhs);
        if (atom_structural_may_have_open_list(occurrence.lhs))
            return prepared_pure_reject(
                program, "equation head holds a list pattern with a rest",
                occurrence.lhs);

        const void *rhs_view = NULL;
        if (program->source_view.equation_rhs &&
            !program->source_view.equation_rhs(
                program->source_view.context, program->space,
                head->head, occurrence_ordinal, occurrence.id,
                occurrence.equation, &rhs_view))
            return prepared_pure_reject(
                program, "equation has no exact source view",
                occurrence.rhs);
        occurrence_ordinal++;

        PreparedPureCompileContext context = {0};
        bool pattern_ok = true;
        bool repeated_variables = false;
        for (CettaExprIndex i = 1u;
             i < occurrence.lhs->expr.len; i++) {
            if (!prepared_pure_bind_pattern_vars(
                    &context, occurrence.lhs->expr.elems[i],
                    &repeated_variables)) {
                pattern_ok = false;
                break;
            }
        }
        /* Occurrences of a repeated variable compare values.  An eager
         * closed program forces every argument before it matches, so its
         * arguments are values; elsewhere one may still be unevaluated. */
        if (repeated_variables &&
            (!program->closed_program ||
             program->call_mode != CETTA_GSLT_PURE_CALL_EAGER))
            pattern_ok = false;
        uint32_t first_pattern_var = 0u;
        uint32_t pattern_var_count = 0u;
        if (!pattern_ok || !prepared_pure_append_pattern_vars(
                program, &context,
                &first_pattern_var, &pattern_var_count)) {
            prepared_pure_context_release(&context);
            return prepared_pure_reject(
                program,
                "oversized equation pattern, or a repeated variable "
                "matched before its arguments are values",
                occurrence.lhs);
        }
        uint32_t root = 0u;
        uint32_t scalar_guard = PREPARED_PURE_NO_SCALAR_GUARD;
        PreparedPureGuardedEquationState guarded =
            prepared_pure_compile_guarded_equation(
                program, &context, occurrence.lhs, occurrence.rhs,
                rhs_view,
                0u, &root, &scalar_guard);
        bool rhs_ok = guarded == PREPARED_PURE_GUARDED_EQUATION_READY;
        if (guarded == PREPARED_PURE_GUARDED_EQUATION_NOT_APPLICABLE) {
            program->compile_shared_view_refused = false;
            program->compile_answer_gate_refused = false;
            rhs_ok = prepared_pure_compile_eval(
                program, &context, occurrence.rhs, rhs_view,
                0u, &root);
        }
        if (rhs_ok) {
            program->compile_shared_view_refused = false;
            rhs_ok = prepared_pure_mark_tail_spine(
                program, root, 0u);
        }
        /* HE evaluates a typed head's result with its range as the expected
         * type, and PeTTa checks it at the range's class.  A body shown to
         * be of that class needs no check; the value of any other is checked
         * when its call returns, and one outside the class leaves the call
         * to the canonical evaluator.  The parameters of value classes were
         * cast when the call entered. */
        head = &program->heads[head_index];
        /* A structural range is the trusted version's to prove. */
        if (rhs_ok && head->typed &&
            head->range_class != PREPARED_PURE_VALUE_UNDEFINED &&
            head->range_class != PREPARED_PURE_VALUE_STRUCTURAL) {
            uint8_t slot_classes[PREPARED_PURE_MAX_SLOTS];
            uint32_t slot_count = context.next_slot < PREPARED_PURE_MAX_SLOTS
                ? context.next_slot : PREPARED_PURE_MAX_SLOTS;
            memset(slot_classes, PREPARED_PURE_VALUE_UNKNOWN, slot_count);
            for (CettaExprIndex i = 1u; i < occurrence.lhs->expr.len &&
                 i - 1u < head->typed_arity; i++) {
                Atom *parameter = occurrence.lhs->expr.elems[i];
                uint32_t slot = 0u;
                if (parameter->kind == ATOM_VAR &&
                    prepared_pure_context_lookup(
                        &context, parameter->var_id, &slot) &&
                    slot < slot_count)
                    slot_classes[slot] = program->value_classes[
                        head->first_value_class + i - 1u];
            }
            if (prepared_pure_node_value_class(
                    program, root, slot_classes, slot_count, 0u) !=
                head->range_class) {
                head->checks_return = true;
                program->return_checks = true;
            }
        }
        if (!rhs_ok || context.next_slot > PREPARED_PURE_MAX_SLOTS ||
            !prepared_pure_reserve(
                (void **)&program->equations,
                sizeof(*program->equations), &program->equation_cap,
                program->equation_len + 1u)) {
            prepared_pure_context_release(&context);
            return prepared_pure_reject(
                program, "equation body is outside the pure machine fragment",
                occurrence.rhs);
        }
        program->equations[program->equation_len++] = (PreparedPureEquation){
            .lhs = occurrence.lhs,
            .equation = occurrence.equation,
            .logical_index = occurrence.id.logical_index,
            .arity = occurrence.lhs->expr.len - 1u,
            .body = {.root = root, .local_count = context.next_slot},
            .first_pattern_var = first_pattern_var,
            .pattern_var_count = pattern_var_count,
            .scalar_guard = scalar_guard,
            .repeated_variables = repeated_variables,
            .context_hole = prepared_pure_context_hole(program, root),
            .decons_guard_argument = prepared_pure_decons_guard_argument(
                occurrence.lhs, occurrence.rhs),
        };
        prepared_pure_compile_context_reads(
            program, &program->equations[program->equation_len - 1u]);
        prepared_pure_context_release(&context);
        if (!prepared_pure_record_argument_slots(
                program, &program->equations[program->equation_len - 1u]))
            return prepared_pure_reject(
                program, "cannot record equation argument slots",
                occurrence.lhs);
        head = &program->heads[head_index];
        head->equation_count++;
    }
    head = &program->heads[head_index];
    if (head->equation_count == 0u ||
        !prepared_pure_source_current(program))
        return prepared_pure_reject(
            program, "empty or invalidated user head", NULL);
    bool has_scalar_guard = false;
    for (uint32_t i = 0u; i < head->equation_count; i++) {
        if (program->equations[head->first_equation + i].scalar_guard !=
                PREPARED_PURE_NO_SCALAR_GUARD) {
            has_scalar_guard = true;
            break;
        }
    }
    if (!prepared_pure_wants_answers(program) &&
        !prepared_pure_head_is_whnf_determinate(program, head) &&
        !has_scalar_guard)
        return prepared_pure_reject(
            program,
            "head is not determinate from weak-head patterns", NULL);
    if (!prepared_pure_compile_decisions_for_head(program, head_index))
        return prepared_pure_reject(
            program, "failed to compile shared match decision program",
            NULL);
    head = &program->heads[head_index];
    head->compiled = true;
    return true;
}

/* PeTTa unifies a let's pattern with its value's output before the value's
 * goals run (SWI-PeTTa writes `Pv = V` ahead of them).  The pattern is the
 * destination of the value, and it meets every output skeleton the value
 * reaches before the calls beneath that skeleton run: a constructor's
 * fields as written, the values of variables, an if branch's output once
 * its condition is computed, a let body's output ahead of the let's value,
 * and each called equation's output in its clause head.  A clash prunes the
 * calls beneath the skeleton.  The prepared machine computes the value
 * first.  The two agree when the destination certainly meets each skeleton
 * it reaches, so that it prunes nothing, or when what a clash would prune
 * makes no call.  A source bind the constructor left to this check
 * (prepared_pure_compile_source_bind) holds a pattern without repeated
 * variables; its program is refused unless the check succeeds once its
 * callees compile. */

typedef struct {
    uint32_t head;
    const Atom *pattern;
    bool certain;
} PreparedPureDestinationVisit;

typedef struct {
    const PreparedPureBindPattern *bind;
    PreparedPureDestinationVisit *items;
    size_t len;
    size_t cap;
} PreparedPureDestinationCheck;

/* Whether some variable occurs more than once in `pattern`; a pattern too
 * large to read here counts as one that does. */
static bool prepared_pure_pattern_repeats_variable(const Atom *pattern) {
    enum { PREPARED_PURE_PATTERN_READ = 64u };
    const Atom *seen[PREPARED_PURE_PATTERN_READ];
    const Atom *stack[PREPARED_PURE_PATTERN_READ];
    uint32_t seen_len = 0u;
    uint32_t length = 0u;
    stack[length++] = pattern;
    while (length) {
        const Atom *atom = stack[--length];
        if (atom->kind == ATOM_VAR) {
            for (uint32_t i = 0u; i < seen_len; i++) {
                if (var_id_eq(seen[i]->var_id, atom->var_id))
                    return true;
            }
            if (seen_len == PREPARED_PURE_PATTERN_READ)
                return true;
            seen[seen_len++] = atom;
            continue;
        }
        if (atom->kind != ATOM_EXPR || !atom_has_vars(atom))
            continue;
        for (CettaExprIndex i = 0u; i < atom->expr.len; i++) {
            if (length == PREPARED_PURE_PATTERN_READ)
                return true;
            stack[length++] = atom->expr.elems[i];
        }
    }
    return false;
}

/* Whether a variable of the checked pattern receives what it faces: the
 * pattern binds it, and no enclosing binding gave it a value. */
static bool prepared_pure_destination_receives(
    const CettaPreparedPureProgram *program,
    const PreparedPureDestinationCheck *check, const Atom *variable) {
    const PreparedPureBindPattern *bind = check->bind;
    for (uint32_t i = 0u; i < bind->var_count; i++) {
        const PreparedPureBindVar *var =
            &program->bind_vars[bind->first_var + i];
        if (var_id_eq(var->var, variable->var_id))
            return !var->prebound;
    }
    return false;
}

/* Whether `pattern` matches the ground atom `value`, binding only receiving
 * variables. */
static bool prepared_pure_pattern_certainly_matches(
    const CettaPreparedPureProgram *program,
    const PreparedPureDestinationCheck *check, const Atom *pattern,
    Atom *value, uint32_t depth) {
    if (depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return false;
    if (pattern->kind == ATOM_VAR)
        return prepared_pure_destination_receives(program, check, pattern);
    if (pattern->kind != ATOM_EXPR || value->kind != ATOM_EXPR)
        return atom_eq((Atom *)pattern, value);
    if (pattern->expr.len != value->expr.len)
        return false;
    for (CettaExprIndex i = 0u; i < pattern->expr.len; i++) {
        if (!prepared_pure_pattern_certainly_matches(
                program, check, pattern->expr.elems[i], value->expr.elems[i],
                depth + 1u))
            return false;
    }
    return true;
}

static bool prepared_pure_value_certainly_meets(
    CettaPreparedPureProgram *program, PreparedPureDestinationCheck *check,
    uint32_t node_index, const Atom *pattern, uint32_t depth);
static bool prepared_pure_value_admits_destination(
    CettaPreparedPureProgram *program, PreparedPureDestinationCheck *check,
    uint32_t node_index, const Atom *pattern, uint32_t depth);

/* Whether each equation of head `head_index`, entered with destination
 * `pattern`, certainly meets it (`certain`) or admits it.  A head met again
 * with the same destination is taken to: every equation reached is judged
 * once, and the judgments only combine by conjunction. */
static bool prepared_pure_call_destination(
    CettaPreparedPureProgram *program, PreparedPureDestinationCheck *check,
    uint32_t head_index, const Atom *pattern, bool certain, uint32_t depth) {
    if (head_index >= program->head_len ||
        !program->heads[head_index].compiled)
        return false;
    for (size_t i = 0u; i < check->len; i++) {
        if (check->items[i].head == head_index &&
            check->items[i].pattern == pattern &&
            check->items[i].certain == certain)
            return true;
    }
    if (!prepared_pure_reserve(
            (void **)&check->items, sizeof(*check->items), &check->cap,
            check->len + 1u))
        return false;
    check->items[check->len++] = (PreparedPureDestinationVisit){
        .head = head_index, .pattern = pattern, .certain = certain,
    };
    const PreparedPureHead *head = &program->heads[head_index];
    for (uint32_t i = 0u; i < head->equation_count; i++) {
        uint32_t equation = head->first_equation + i;
        if (equation >= program->equation_len)
            return false;
        uint32_t root = program->equations[equation].body.root;
        if (!(certain
                ? prepared_pure_value_certainly_meets(
                      program, check, root, pattern, depth + 1u)
                : prepared_pure_value_admits_destination(
                      program, check, root, pattern, depth + 1u)))
            return false;
    }
    return true;
}

/* Whether the destination `pattern` certainly meets the value of
 * `node_index`: each constructor it reaches spells the pattern's head at
 * the pattern's length, each literal matches its part, and every other
 * value faces a receiving variable.  Meeting it then prunes nothing. */
static bool prepared_pure_value_certainly_meets(
    CettaPreparedPureProgram *program, PreparedPureDestinationCheck *check,
    uint32_t node_index, const Atom *pattern, uint32_t depth) {
    if (node_index >= program->node_len ||
        depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return false;
    if (pattern->kind == ATOM_VAR)
        return prepared_pure_destination_receives(program, check, pattern);
    const PreparedPureNode *node = &program->nodes[node_index];
    const uint32_t *children = node->child_count &&
            node->first_child < program->child_len
        ? &program->children[node->first_child] : NULL;
    switch (node->kind) {
    case PREPARED_PURE_LITERAL:
        return node->atom && !atom_has_vars(node->atom) &&
            prepared_pure_pattern_certainly_matches(
                program, check, pattern, node->atom, depth + 1u);
    case PREPARED_PURE_IF:
        return node->child_count == 3u && children &&
            prepared_pure_value_certainly_meets(
                program, check, children[1], pattern, depth + 1u) &&
            prepared_pure_value_certainly_meets(
                program, check, children[2], pattern, depth + 1u);
    case PREPARED_PURE_BIND:
        /* The body's output meets the destination before the bound value's
         * goals run. */
        return node->child_count == 2u && children &&
            prepared_pure_value_certainly_meets(
                program, check, children[1], pattern, depth + 1u);
    case PREPARED_PURE_CALL:
        return prepared_pure_call_destination(
            program, check, node->auxiliary, pattern, true, depth + 1u);
    case PREPARED_PURE_BUILD: {
        /* The head is met as every other element.  A head the program
         * computes or binds meets only a receiving variable; where the
         * program continues past such a build, its value is the tuple
         * (prepared_pure_bound_head_builds_data). */
        if (!children || pattern->kind != ATOM_EXPR ||
            atom_is_list_form(pattern) ||
            pattern->expr.len != node->child_count)
            return false;
        for (uint32_t i = 0u; i < node->child_count; i++) {
            if (!prepared_pure_value_certainly_meets(
                    program, check, children[i], pattern->expr.elems[i],
                    depth + 1u))
                return false;
        }
        return true;
    }
    default:
        return false;
    }
}

/* Whether the value of `node_index` may be computed before it meets the
 * destination `pattern`: the destination certainly meets it, or the value
 * makes no call a clash could prune (a value tree, or closed finite work,
 * as prepared_pure_compile_source_bind admits at once).  Each branch of an
 * if and each equation of a call is judged on its own, since a clash in
 * one prunes only its own calls. */
/* Whether `pattern` only gives the value a shape: each of its variables
 * receives what it faces, and nothing in it is a constant to compare. */
static bool prepared_pure_pattern_only_receives(
    const CettaPreparedPureProgram *program,
    const PreparedPureDestinationCheck *check, const Atom *pattern,
    uint32_t depth) {
    if (depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return false;
    if (pattern->kind == ATOM_VAR)
        return prepared_pure_destination_receives(program, check, pattern);
    if (pattern->kind != ATOM_EXPR)
        return false;
    for (CettaExprIndex i = 0u; i < pattern->expr.len; i++)
        if (!prepared_pure_pattern_only_receives(
                program, check, pattern->expr.elems[i], depth + 1u))
            return false;
    return true;
}

static bool prepared_pure_value_admits_destination(
    CettaPreparedPureProgram *program, PreparedPureDestinationCheck *check,
    uint32_t node_index, const Atom *pattern, uint32_t depth) {
    if (node_index >= program->node_len ||
        depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return false;
    /* A strict intrinsic (decons-atom, cons-atom, arithmetic, comparison)
     * computes one value from its operands alone.  Meeting a destination
     * that only gives that value a shape before the intrinsic runs, as
     * PeTTa's call protocol does, or after it, as this machine does, gives
     * the same bindings, the same failure and the same error. */
    if (program->nodes[node_index].kind == PREPARED_PURE_INTRINSIC &&
        prepared_pure_pattern_only_receives(program, check, pattern, 0u))
        return true;
    if ((pattern->kind == ATOM_VAR &&
         prepared_pure_destination_receives(program, check, pattern)) ||
        prepared_pure_value_tree(program, node_index, 0u) ||
        prepared_pure_finite_value_work(program, node_index, 0u))
        return true;
    const PreparedPureNode *node = &program->nodes[node_index];
    const uint32_t *children = node->child_count &&
            node->first_child < program->child_len
        ? &program->children[node->first_child] : NULL;
    switch (node->kind) {
    case PREPARED_PURE_IF:
        return node->child_count == 3u && children &&
            prepared_pure_value_admits_destination(
                program, check, children[1], pattern, depth + 1u) &&
            prepared_pure_value_admits_destination(
                program, check, children[2], pattern, depth + 1u);
    case PREPARED_PURE_CALL:
        return prepared_pure_call_destination(
            program, check, node->auxiliary, pattern, false, depth + 1u);
    default:
        return prepared_pure_value_certainly_meets(
            program, check, node_index, pattern, depth);
    }
}

/* Whether every bind compiled since the last check that awaits destination
 * evidence has it. */
static bool prepared_pure_binds_meet_destinations(
    CettaPreparedPureProgram *program) {
    bool meets = true;
    PreparedPureDestinationCheck check = {0};
    for (uint32_t i = program->checked_bind_nodes;
         meets && i < program->node_len; i++) {
        const PreparedPureNode *node = &program->nodes[i];
        if (node->kind != PREPARED_PURE_BIND || node->child_count != 2u ||
            node->first_child >= program->child_len ||
            node->auxiliary >= program->bind_pattern_len ||
            !program->bind_patterns[node->auxiliary].destination_evidence)
            continue;
        check.bind = &program->bind_patterns[node->auxiliary];
        check.len = 0u;
        meets = prepared_pure_value_admits_destination(
            program, &check, program->children[node->first_child],
            check.bind->pattern, 0u);
        if (!meets)
            prepared_pure_reject(
                program, "producer needs its caller's result destination",
                check.bind->pattern);
    }
    free(check.items);
    if (meets)
        program->checked_bind_nodes = program->node_len;
    return meets;
}

static bool prepared_pure_compile_pending_heads(
    CettaPreparedPureProgram *program) {
    if (!program)
        return false;
    for (uint32_t i = 0u; i < program->head_len; i++) {
        if (!program->heads[i].compiled &&
            !prepared_pure_compile_head(program, i))
            return false;
    }
    return prepared_pure_source_current(program) &&
        prepared_pure_binds_meet_destinations(program);
}

static bool prepared_pure_runtime_head_index(
    CettaPreparedPureProgram *program, SymbolId head,
    uint32_t *head_index) {
    return program && program->closed_program && head_index &&
           prepared_pure_head_index(program, head, head_index) &&
           prepared_pure_compile_pending_heads(program);
}

static bool prepared_pure_push_frame(
    CettaPreparedPureProgram *program, uint32_t node,
    uint32_t local_base) {
    if (!program || node >= program->node_len ||
        !prepared_pure_reserve(
            (void **)&program->frames, sizeof(*program->frames),
            &program->frame_cap, program->frame_len + 1u) ||
        !prepared_pure_reserve(
            (void **)&program->frame_atoms, sizeof(*program->frame_atoms),
            &program->frame_atom_cap, program->frame_len + 1u))
        return false;
    size_t frame_index = program->frame_len++;
    program->frames[frame_index] = (PreparedPureFrame){
        .node = node,
        .local_base = local_base,
        .memo_index = PREPARED_PURE_NO_MEMO,
    };
    program->frame_atoms[frame_index] = NULL;
    return true;
}

static bool prepared_pure_push_runtime_frame(
    CettaPreparedPureProgram *program, Atom *atom) {
    if (!program || !program->closed_program || !atom ||
        !prepared_pure_reserve(
            (void **)&program->frames, sizeof(*program->frames),
            &program->frame_cap, program->frame_len + 1u) ||
        !prepared_pure_reserve(
            (void **)&program->frame_atoms, sizeof(*program->frame_atoms),
            &program->frame_atom_cap, program->frame_len + 1u))
        return false;
    size_t frame_index = program->frame_len++;
    program->frames[frame_index] = (PreparedPureFrame){
        .node = PREPARED_PURE_RUNTIME_NODE,
        .memo_index = PREPARED_PURE_NO_MEMO,
    };
    program->frame_atoms[frame_index] = atom;
    return true;
}

static bool PREPARED_PURE_HOT prepared_pure_push_value(
    CettaPreparedPureProgram *program, Atom *value) {
    if (!program || !value ||
        !prepared_pure_reserve(
            (void **)&program->values, sizeof(*program->values),
            &program->value_cap, program->value_len + 1u))
        return false;
    program->values[program->value_len++] = value;
    return true;
}

static bool prepared_pure_push_pattern_pair(
    CettaPreparedPureProgram *program, Atom *pattern, Atom *value,
    uint32_t argument) {
    if (!program || !pattern || !value ||
        !prepared_pure_reserve(
            (void **)&program->pattern_pairs,
            sizeof(*program->pattern_pairs),
            &program->pattern_pair_cap,
            program->pattern_pair_len + 1u))
        return false;
    program->pattern_pairs[program->pattern_pair_len++] =
        (PreparedPurePatternPair){pattern, value, argument};
    return true;
}

static bool prepared_pure_equation_var_slot(
    const CettaPreparedPureProgram *program,
    const PreparedPureEquation *equation, VarId var,
    uint32_t *slot_out) {
    if (!program || !equation || !slot_out)
        return false;
    uint32_t lower = 0u;
    uint32_t upper = equation->pattern_var_count;
    while (lower < upper) {
        uint32_t middle = lower + (upper - lower) / 2u;
        const PreparedPureVarSlot *entry =
            &program->pattern_vars[
                equation->first_pattern_var + middle];
        if (var_id_lt(entry->var, var)) {
            lower = middle + 1u;
        } else if (var_id_lt(var, entry->var)) {
            upper = middle;
        } else {
            *slot_out = entry->slot;
            return true;
        }
    }
    return false;
}

static bool prepared_pure_expression_is_callable(
    CettaPreparedPureProgram *program, Atom *value) {
    if (!program || !value || value->kind != ATOM_EXPR ||
        value->expr.len == 0u)
        return false;
    Atom *head = value->expr.elems[0];
    if (!head)
        return true;
    if (head->kind != ATOM_SYMBOL) {
        return head->kind != ATOM_GROUNDED ||
               head->ground.gkind == GV_CAPTURE ||
               head->ground.gkind == GV_FOREIGN;
    }
    CettaExprLen expression_arity = value->expr.len - 1u;
    if (expression_arity > UINT32_MAX)
        return true;
    uint32_t arity = (uint32_t)expression_arity;
    bool callable = false;
    if (prepared_pure_callable_cache_lookup(
            program, head->sym_id, arity, &callable))
        return callable;

    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_CALLABLE_MISS);
    callable = prepared_pure_head_role(program, value) !=
               PREPARED_PURE_HEAD_INERT;
    /* The program is pinned to one space revision and dialect.  This cache is
     * therefore semantic data for that program, not a process-global policy
     * table.  Allocation failure only loses the optimization. */
    (void)prepared_pure_callable_cache_store(
        program, head->sym_id, arity, callable);
    return callable;
}

typedef struct {
    CettaPreparedPureProgram *program;
    Atom **slots;
    size_t capacity;
    size_t used;
} PreparedPureEscapingSuspensions;

static bool prepared_pure_escaping_suspensions_grow(
    PreparedPureEscapingSuspensions *seen) {
    if (!seen || seen->capacity > SIZE_MAX / 2u)
        return false;
    size_t next_capacity = seen->capacity ? seen->capacity * 2u : 16u;
    if (next_capacity > SIZE_MAX / sizeof(*seen->slots))
        return false;
    Atom **next = calloc(next_capacity, sizeof(*next));
    if (!next)
        return false;
    for (size_t i = 0u; i < seen->capacity; i++) {
        Atom *atom = seen->slots[i];
        if (!atom)
            continue;
        size_t index = (size_t)atom_hash(atom) & (next_capacity - 1u);
        while (next[index])
            index = (index + 1u) & (next_capacity - 1u);
        next[index] = atom;
    }
    free(seen->slots);
    seen->slots = next;
    seen->capacity = next_capacity;
    return true;
}

/* Returns false when an equivalent suspension was already present. */
static bool prepared_pure_escaping_suspensions_insert(
    PreparedPureEscapingSuspensions *seen, Atom *atom) {
    if (!seen || !atom)
        return false;
    if (seen->capacity == 0u ||
        seen->used + 1u > seen->capacity / 2u) {
        if (!prepared_pure_escaping_suspensions_grow(seen))
            return false;
    }
    size_t index = (size_t)atom_hash(atom) & (seen->capacity - 1u);
    while (seen->slots[index]) {
        if (atom_eq(seen->slots[index], atom))
            return false;
        index = (index + 1u) & (seen->capacity - 1u);
    }
    seen->slots[index] = atom;
    seen->used++;
    return true;
}

static bool prepared_pure_duplicate_callable_result_node(
    const Atom *atom, void *context) {
    PreparedPureEscapingSuspensions *seen = context;
    if (!seen || !prepared_pure_expression_is_callable(
                     seen->program, (Atom *)atom))
        return false;
    return !prepared_pure_escaping_suspensions_insert(
        seen, (Atom *)atom);
}

static bool prepared_pure_result_data_barrier(const Atom *atom, void *context) {
    CettaPreparedPureProgram *program = context;
    if (!program || !program->expression_view || !atom ||
        atom->kind != ATOM_EXPR)
        return false;
    CettaPreparedPureExpressionView view = {0};
    return program->expression_view(atom, NULL, &view) ==
        CETTA_PREPARED_PURE_EXPRESSION_DATA;
}

static bool prepared_pure_escaping_data_barrier(const Atom *atom, void *context) {
    PreparedPureEscapingSuspensions *seen = context;
    return seen && prepared_pure_result_data_barrier(atom, seen->program);
}

/* The private memo table is an execution-time implementation of Need update
 * cells.  Two equivalent raw calls cannot cross the machine boundary in its
 * place: once embedded in a returned constructor they would be two new
 * computations rather than two references to one computation.  A single
 * suspended continuation may safely return to the outer machine.  Until the
 * result ABI carries virtual suspensions, decline the ambiguous duplicated
 * representation and let the ordinary Prime machine preserve source CellId. */
static bool prepared_pure_result_has_escaping_suspension(
    CettaPreparedPureProgram *program, Atom *result) {
    if (!program || !result || !program->closed_program ||
        program->call_mode != CETTA_GSLT_PURE_CALL_CALL_BY_NEED)
        return false;
    PreparedPureEscapingSuspensions seen = {
        .program = program,
    };
    bool duplicated = atom_tree_any_pruned(result,
        prepared_pure_duplicate_callable_result_node,
        prepared_pure_escaping_data_barrier, &seen);
    free(seen.slots);
    return duplicated;
}

typedef enum {
    PREPARED_PURE_MATCH_ERROR = -1,
    PREPARED_PURE_MATCH_MISMATCH = 0,
    PREPARED_PURE_MATCH_MATCHED = 1,
    PREPARED_PURE_MATCH_NEEDS_ARGUMENT = 2,
} PreparedPureMatchState;

/* Why an equation head refused its arguments, as equation search counts a
 * failed unification attempt. */
typedef enum {
    PREPARED_PURE_MISMATCH_HEAD = 0,
    PREPARED_PURE_MISMATCH_AFTER_BIND,
    PREPARED_PURE_MISMATCH_REPEATED_VARIABLE,
} PreparedPureMismatch;

/* A list carrier under the runtime's open-cons tag is not the expression it
 * spells: a cell and a flat list can spell one list. */
static bool prepared_pure_holds_list_carrier(const Atom *value) {
    return atom_structural_may_have_list_carrier(value);
}

static bool prepared_pure_is_list_carrier(const Atom *value) {
    return __builtin_expect(petta_semantics_open_cons_built(), 0) &&
           value->kind == ATOM_EXPR && value->expr.len == 3u &&
           prepared_pure_holds_list_carrier(value) &&
           atom_is_internal_tag(value->expr.elems[0],
                                CETTA_INTERNAL_TAG_PETTA_OPEN_CONS);
}

/* Whether a list carrier's chain of cells ends in a list value or a list
 * pattern rather than in an expression, for a pattern of `length` elements.
 * A chain of more than `length` cells spells a longer list than the pattern
 * whatever it ends in, so reading stops there: the pattern's own length
 * check refuses it, and a recursion over a long chain stays linear. */
static bool prepared_pure_carrier_ends_in_list_form(
    const Atom *value, CettaExprLen length) {
    for (CettaExprLen cells = 0u; prepared_pure_is_list_carrier(value);
         cells++) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PREPARED_PURE_LIST_CARRIER_CELL_READ);
        if (cells >= length)
            return false;
        value = value->expr.elems[2];
    }
    return atom_is_list_form(value);
}

/* A carrier meets an expression pattern of `length` elements as the list it
 * spells: its first elements are the pattern's values when the list has
 * exactly that many (ListCells.unifies_cell_flat), and it differs otherwise
 * (ListCells.not_unifies_cell_nil for the empty pattern).  A tail that is not
 * a list, a partial list's included, leaves the call to the language's own
 * list matching. */
static PreparedPureMatchState prepared_pure_read_list_carrier(
    Atom *list, CettaExprLen length, Atom **elements) {
    switch (petta_semantics_read_list(list, length, elements)) {
    case PETTA_LIST_READ_EXACT:
        return PREPARED_PURE_MATCH_MATCHED;
    case PETTA_LIST_READ_OTHER_LENGTH:
        return PREPARED_PURE_MATCH_MISMATCH;
    case PETTA_LIST_READ_UNDECIDED:
        break;
    }
    return PREPARED_PURE_MATCH_ERROR;
}

/* A later occurrence of a pattern variable against the value its first
 * occurrence bound.  The canonical matcher decides a pair of ground values by
 * structural equality; a value with variables would unify instead, which
 * this matcher leaves to it.  Equal spellings are one list whatever carriers
 * they hold; unequal ones holding a carrier may still spell one list, which
 * the language's own list matching decides. */
static PreparedPureMatchState prepared_pure_match_same_value(
    Atom *bound, Atom *value) {
    if (!bound || !value || atom_has_vars(bound) || atom_has_vars(value))
        return PREPARED_PURE_MATCH_ERROR;
    if (atom_eq(bound, value) ||
        cetta_he_promoted_numbers_equal(bound, value))
        return PREPARED_PURE_MATCH_MATCHED;
    return prepared_pure_holds_list_carrier(bound) ||
            prepared_pure_holds_list_carrier(value)
        ? PREPARED_PURE_MATCH_ERROR : PREPARED_PURE_MATCH_MISMATCH;
}

static PreparedPureMatchState prepared_pure_match_mismatch(
    CettaPreparedPureProgram *program, Atom *value,
    uint32_t argument, uint64_t ready_arguments,
    uint32_t *demanded_argument) {
    if (argument < 64u &&
        (ready_arguments & (UINT64_C(1) << argument)) == 0u &&
        prepared_pure_expression_is_callable(program, value)) {
        if (demanded_argument)
            *demanded_argument = argument;
        return PREPARED_PURE_MATCH_NEEDS_ARGUMENT;
    }
    return PREPARED_PURE_MATCH_MISMATCH;
}

/* A finished equation-head match counts one unification attempt, classified
 * as equation search classifies one: success, a repeated variable's values
 * differing, or a mismatch before or after a variable was bound.  A decline
 * or a demanded argument is not an attempt; its match runs again. */
static inline PreparedPureMatchState prepared_pure_count_match(
    PreparedPureMatchState state, PreparedPureMismatch mismatch) {
    if (state == PREPARED_PURE_MATCH_MATCHED) {
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_UNIFICATION_ATTEMPT);
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_UNIFICATION_ATTEMPT_SUCCESS);
    } else if (state == PREPARED_PURE_MATCH_MISMATCH) {
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_UNIFICATION_ATTEMPT);
        cetta_runtime_stats_inc(
            mismatch == PREPARED_PURE_MISMATCH_REPEATED_VARIABLE
                ? CETTA_RUNTIME_COUNTER_UNIFICATION_ATTEMPT_REPEATED_VAR_FAIL
                : mismatch == PREPARED_PURE_MISMATCH_AFTER_BIND
                    ? CETTA_RUNTIME_COUNTER_UNIFICATION_ATTEMPT_AFTER_BIND_FAIL
                    : CETTA_RUNTIME_COUNTER_UNIFICATION_ATTEMPT_HEAD_FAIL);
    }
    return state;
}

/* Run an equation's compiled match from op `from` on, over `registers`
 * holding the arguments and whatever ops before `from` loaded, binding into
 * `locals`.  Every argument is a value, so a failed check is a mismatch. */
static PREPARED_PURE_ALWAYS_INLINE PreparedPureMatchState
prepared_pure_run_match_ops(
    CettaPreparedPureProgram *program,
    const PreparedPureEquation *equation, Atom **registers,
    uint32_t from, Atom **locals) {
    const PreparedPureMatchOp *first =
        &program->match_ops[equation->first_match_op];
    const PreparedPureMatchOp *end = first + equation->match_op_count;
    for (const PreparedPureMatchOp *op = first + from; op < end; op++) {
        Atom *value = registers[op->source];
        bool equal = true;
        switch ((PreparedPureMatchOpKind)op->kind) {
        case PREPARED_PURE_MATCH_OP_BIND:
            locals[op->operand] = value;
            break;
        case PREPARED_PURE_MATCH_OP_SAME: {
            PreparedPureMatchState same =
                prepared_pure_match_same_value(
                    locals[op->operand], value);
            if (same != PREPARED_PURE_MATCH_MATCHED)
                return prepared_pure_count_match(
                    same, PREPARED_PURE_MISMATCH_REPEATED_VARIABLE);
            break;
        }
        case PREPARED_PURE_MATCH_OP_ATOM:
            equal = value && op->literal &&
                ((value->kind == op->literal->kind &&
                  atom_eq(op->literal, value)) ||
                 cetta_he_promoted_numbers_equal(op->literal, value));
            break;
        case PREPARED_PURE_MATCH_OP_EXPR:
            equal = atom_petta_decomposition_compatible(op->literal, value) &&
                    value->kind == ATOM_EXPR && value->expr.len == op->length;
            /* A list carrier spells a list, not its three fields: it
             * is read as one where it has the pattern's length or
             * fails it. */
            if ((!equal || op->length == 3u) &&
                prepared_pure_is_list_carrier(value)) {
                PreparedPureMatchState read =
                    prepared_pure_read_list_carrier(
                        value, op->length, &registers[op->operand]);
                if (read == PREPARED_PURE_MATCH_ERROR)
                    return PREPARED_PURE_MATCH_ERROR;
                equal = read == PREPARED_PURE_MATCH_MATCHED;
                break;
            }
            /* An empty expression has no element array. */
            if (equal && op->length > 0u)
                memcpy(&registers[op->operand], value->expr.elems,
                       sizeof(*registers) * op->length);
            break;
        }
        if (!equal)
            return prepared_pure_count_match(
                PREPARED_PURE_MATCH_MISMATCH,
                (uint32_t)(op - first) > equation->first_bind_op
                    ? PREPARED_PURE_MISMATCH_AFTER_BIND
                    : PREPARED_PURE_MISMATCH_HEAD);
    }
    return prepared_pure_count_match(
        PREPARED_PURE_MATCH_MATCHED, PREPARED_PURE_MISMATCH_HEAD);
}

/* Match a call's arguments against an equation's head, binding into
 * `locals`, the equation's local_count locals, each NULL on entry. */
static PREPARED_PURE_ALWAYS_INLINE PreparedPureMatchState
prepared_pure_match_into(
    CettaPreparedPureProgram *program,
    const PreparedPureEquation *equation,
    Atom *const *arguments, uint32_t arity,
    uint64_t ready_arguments, uint32_t *demanded_argument,
    Atom **locals) {
    if (equation->variable_arguments && !equation->repeated_variables) {
        const uint32_t *slots =
            &program->argument_slots[equation->first_argument_slot];
        for (uint32_t i = 0u; i < arity; i++)
            locals[slots[i]] = arguments[i];
        return prepared_pure_count_match(
            PREPARED_PURE_MATCH_MATCHED, PREPARED_PURE_MISMATCH_HEAD);
    }
    uint64_t all_arguments = arity >= 64u
        ? UINT64_MAX : (UINT64_C(1) << arity) - UINT64_C(1);
    if (equation->variable_arguments) {
        const uint32_t *slots =
            &program->argument_slots[equation->first_argument_slot];
        /* A repeated variable compares values; see compilation. */
        if ((ready_arguments & all_arguments) != all_arguments)
            return PREPARED_PURE_MATCH_ERROR;
        for (uint32_t i = 0u; i < arity; i++) {
            Atom **slot = &locals[slots[i]];
            if (*slot) {
                PreparedPureMatchState same =
                    prepared_pure_match_same_value(*slot, arguments[i]);
                if (same != PREPARED_PURE_MATCH_MATCHED)
                    return prepared_pure_count_match(
                        same, PREPARED_PURE_MISMATCH_REPEATED_VARIABLE);
                continue;
            }
            *slot = arguments[i];
        }
        return prepared_pure_count_match(
            PREPARED_PURE_MATCH_MATCHED, PREPARED_PURE_MISMATCH_HEAD);
    }
    if (equation->compiled_match &&
        (ready_arguments & all_arguments) == all_arguments) {
        Atom *registers[PREPARED_PURE_MATCH_MAX_REGISTERS];
        for (uint32_t i = 0u; i < arity; i++)
            registers[i] = arguments[i];
        return prepared_pure_run_match_ops(
            program, equation, registers, 0u, locals);
    }
    /* A repeated variable compares values; see compilation. */
    if (equation->repeated_variables &&
        (ready_arguments & all_arguments) != all_arguments)
        return PREPARED_PURE_MATCH_ERROR;
    /* The general matcher follows its pairs in stack order; a mismatch
     * after a bind in that order fails after a variable was bound. */
    PreparedPureMismatch mismatch = PREPARED_PURE_MISMATCH_HEAD;
    program->pattern_pair_len = 0u;
    for (uint32_t i = 0u; i < arity; i++) {
        if (!prepared_pure_push_pattern_pair(
                program, equation->lhs->expr.elems[i + 1u],
                arguments[i], i))
            return PREPARED_PURE_MATCH_ERROR;
    }
    while (program->pattern_pair_len > 0u) {
        PreparedPurePatternPair pair =
            program->pattern_pairs[--program->pattern_pair_len];
        Atom *pattern = pair.pattern;
        Atom *value = pair.value;
        if (pattern->kind == ATOM_VAR) {
            uint32_t slot = 0u;
            if (!prepared_pure_equation_var_slot(
                    program, equation, pattern->var_id, &slot) ||
                slot >= equation->body.local_count)
                return PREPARED_PURE_MATCH_ERROR;
            if (equation->repeated_variables &&
                locals[slot]) {
                PreparedPureMatchState same =
                    prepared_pure_match_same_value(
                        locals[slot], value);
                if (same != PREPARED_PURE_MATCH_MATCHED)
                    return prepared_pure_count_match(
                        same, PREPARED_PURE_MISMATCH_REPEATED_VARIABLE);
                continue;
            }
            locals[slot] = value;
            mismatch = PREPARED_PURE_MISMATCH_AFTER_BIND;
            continue;
        }
        if (program->pattern_view) {
            CettaPreparedPurePatternView view = {0};
            CettaPreparedPurePatternViewState view_state =
                program->pattern_view(pattern, value, &view);
            if (view_state ==
                CETTA_PREPARED_PURE_PATTERN_VIEW_MISMATCH) {
                return prepared_pure_count_match(
                    prepared_pure_match_mismatch(
                        program, value, pair.argument, ready_arguments,
                        demanded_argument),
                    mismatch);
            }
            if (view_state ==
                CETTA_PREPARED_PURE_PATTERN_VIEW_DECOMPOSE) {
                if ((view.child_count > 0u &&
                     (!view.pattern_children || !view.value_children)))
                    return PREPARED_PURE_MATCH_ERROR;
                for (CettaExprIndex i = 0u;
                     i < view.child_count; i++) {
                    if (!prepared_pure_push_pattern_pair(
                            program, view.pattern_children[i],
                            view.value_children[i], pair.argument))
                        return PREPARED_PURE_MATCH_ERROR;
                }
                continue;
            }
            if (view_state !=
                CETTA_PREPARED_PURE_PATTERN_VIEW_NOT_APPLICABLE)
                return PREPARED_PURE_MATCH_ERROR;
        }
        if (pattern->kind == ATOM_EXPR &&
            prepared_pure_is_list_carrier(value)) {
            /* A list carrier spells a list, not its three fields.  A chain
             * ending in a list value or a list pattern spells a list of that
             * kind, and a list pattern reads a list by its own elements:
             * both are decided by the language's own list matching. */
            if (atom_is_list_form(pattern) ||
                prepared_pure_carrier_ends_in_list_form(
                    value, pattern->expr.len))
                return PREPARED_PURE_MATCH_ERROR;
            PreparedPureMatchState read = prepared_pure_read_list_carrier(
                value, pattern->expr.len, NULL);
            if (read == PREPARED_PURE_MATCH_ERROR)
                return PREPARED_PURE_MATCH_ERROR;
            if (read == PREPARED_PURE_MATCH_MISMATCH)
                return prepared_pure_count_match(
                    prepared_pure_match_mismatch(
                        program, value, pair.argument, ready_arguments,
                        demanded_argument),
                    mismatch);
            PeTTaLogicalListCursor cursor;
            petta_semantics_logical_list_cursor_init(&cursor, value);
            for (CettaExprIndex i = 0u; i < pattern->expr.len; i++) {
                Atom *item = NULL;
                if (petta_semantics_logical_list_cursor_next(
                        &cursor, &item) != PETTA_LOGICAL_LIST_ITEM ||
                    !prepared_pure_push_pattern_pair(
                        program, pattern->expr.elems[i], item,
                        pair.argument))
                    return PREPARED_PURE_MATCH_ERROR;
            }
            continue;
        }
        /* A list never meets an expression. */
        if (pattern->kind != value->kind ||
            (pattern->kind != ATOM_EXPR && !atom_eq(pattern, value)) ||
            (pattern->kind == ATOM_EXPR &&
             (pattern->expr.len != value->expr.len ||
              atom_is_list_form(pattern) != atom_is_list_form(value))))
            return prepared_pure_count_match(
                prepared_pure_match_mismatch(
                    program, value, pair.argument, ready_arguments,
                    demanded_argument),
                mismatch);
        if (pattern->kind != ATOM_EXPR)
            continue;
        for (CettaExprIndex i = 0u; i < pattern->expr.len; i++) {
            if (!prepared_pure_push_pattern_pair(
                    program, pattern->expr.elems[i],
                    value->expr.elems[i], pair.argument))
                return PREPARED_PURE_MATCH_ERROR;
        }
    }
    return prepared_pure_count_match(
        PREPARED_PURE_MATCH_MATCHED, PREPARED_PURE_MISMATCH_HEAD);
}

static PreparedPureMatchState prepared_pure_match_equation(
    CettaPreparedPureProgram *program,
    const PreparedPureEquation *equation,
    Atom *const *arguments, uint32_t arity,
    uint64_t ready_arguments, uint32_t *demanded_argument) {
    if (!program || !equation || (!arguments && arity > 0u) ||
        arity != equation->arity ||
        !prepared_pure_reserve(
            (void **)&program->match_values,
            sizeof(*program->match_values), &program->match_cap,
            equation->body.local_count))
        return PREPARED_PURE_MATCH_ERROR;
    if (equation->body.local_count > 0u)
        memset(program->match_values, 0,
               sizeof(*program->match_values) * equation->body.local_count);
    return prepared_pure_match_into(
        program, equation, arguments, arity, ready_arguments,
        demanded_argument, program->match_values);
}

typedef enum {
    PREPARED_PURE_GUARD_DECLINED = -1,
    PREPARED_PURE_GUARD_REFUTED = 0,
    PREPARED_PURE_GUARD_ACCEPTED = 1,
} PreparedPureGuardState;

/* The equation's scalar guard over its matched locals. */
static PreparedPureGuardState prepared_pure_evaluate_scalar_guard(
        CettaPreparedPureProgram *program,
        const PreparedPureEquation *equation, Atom *const *locals) {
    if (!program || !equation)
        return PREPARED_PURE_GUARD_DECLINED;
    if (equation->scalar_guard == PREPARED_PURE_NO_SCALAR_GUARD)
        return PREPARED_PURE_GUARD_ACCEPTED;
    if (equation->scalar_guard >= program->scalar_guard_len) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PREPARED_PURE_SCALAR_GUARD_DECLINED);
        return PREPARED_PURE_GUARD_DECLINED;
    }
    const PreparedPureScalarGuard *guard =
        &program->scalar_guards[equation->scalar_guard];
    if (!guard->head ||
        guard->argument_count >
            PREPARED_PURE_MAX_SCALAR_GUARD_ARGUMENTS ||
        guard->first_argument > program->scalar_guard_argument_len ||
        guard->argument_count >
            program->scalar_guard_argument_len - guard->first_argument) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PREPARED_PURE_SCALAR_GUARD_DECLINED);
        return PREPARED_PURE_GUARD_DECLINED;
    }

    Atom *arguments[PREPARED_PURE_MAX_SCALAR_GUARD_ARGUMENTS];
    for (uint32_t index = 0u; index < guard->argument_count; index++) {
        const PreparedPureScalarGuardArgument *argument =
            &program->scalar_guard_arguments[
                guard->first_argument + index];
        Atom *value = argument->literal;
        if (argument->from_slot) {
            if (argument->slot >= equation->body.local_count) {
                cetta_runtime_stats_inc(
                    CETTA_RUNTIME_COUNTER_PREPARED_PURE_SCALAR_GUARD_DECLINED);
                return PREPARED_PURE_GUARD_DECLINED;
            }
            value = locals[argument->slot];
        }
        if (!value || atom_has_vars(value) ||
            petta_semantics_value_contains_observable_open_cons(value)) {
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_PREPARED_PURE_SCALAR_GUARD_DECLINED);
            return PREPARED_PURE_GUARD_DECLINED;
        }
        arguments[index] = value;
    }

    bool truth = false;
    if (!grounded_try_plain_scalar_truth(
            guard->head, arguments, guard->argument_count, &truth)) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PREPARED_PURE_SCALAR_GUARD_DECLINED);
        return PREPARED_PURE_GUARD_DECLINED;
    }
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_SCALAR_GUARD_EVALUATED);
    if (truth != guard->expected_truth) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PREPARED_PURE_SCALAR_GUARD_REFUTED);
        return PREPARED_PURE_GUARD_REFUTED;
    }
    return PREPARED_PURE_GUARD_ACCEPTED;
}

/* One non-variable pattern atom against a value, as the binder matcher
 * below decides it: the dialect view first, then structural equality.
 * False when the view decomposes, which only the general matcher follows. */
static bool prepared_pure_match_rigid_atom(
    CettaPreparedPureProgram *program, Atom *pattern, Atom *value,
    bool *equal_out) {
    if (program->pattern_view) {
        CettaPreparedPurePatternView view = {0};
        CettaPreparedPurePatternViewState view_state =
            program->pattern_view(pattern, value, &view);
        if (view_state == CETTA_PREPARED_PURE_PATTERN_VIEW_MISMATCH) {
            *equal_out = false;
            return true;
        }
        if (view_state != CETTA_PREPARED_PURE_PATTERN_VIEW_NOT_APPLICABLE)
            return false;
    }
    *equal_out = pattern->kind == value->kind && atom_eq(pattern, value);
    return true;
}

/* The flat-field case of the binder matcher below, in its order: the
 * dialect view of the whole pattern first, then the head and the fields.
 * *handled_out is false for a view the general matcher must follow. */
static PreparedPureMatchState prepared_pure_match_flat_fields(
    CettaPreparedPureProgram *program,
    const PreparedPureBindPattern *descriptor,
    uint32_t local_base, Atom *value, bool *handled_out) {
    *handled_out = true;
    Atom *pattern = descriptor->pattern;
    /* A fresh tuple binds every element, the head too; a flat pattern
     * compares its head and binds the rest. */
    CettaExprIndex first = descriptor->fresh_tuple ? 0u : 1u;
    CettaExprLen fields = pattern->expr.len - first;
    Atom *const *values = NULL;
    if (program->pattern_view) {
        CettaPreparedPurePatternView view = {0};
        CettaPreparedPurePatternViewState view_state =
            program->pattern_view(pattern, value, &view);
        if (view_state == CETTA_PREPARED_PURE_PATTERN_VIEW_MISMATCH)
            return PREPARED_PURE_MATCH_MISMATCH;
        if (view_state == CETTA_PREPARED_PURE_PATTERN_VIEW_DECOMPOSE) {
            if (view.child_count != fields ||
                view.pattern_children != pattern->expr.elems + first ||
                !view.value_children) {
                *handled_out = false;
                return PREPARED_PURE_MATCH_ERROR;
            }
            values = view.value_children;
        } else if (view_state !=
                   CETTA_PREPARED_PURE_PATTERN_VIEW_NOT_APPLICABLE) {
            return PREPARED_PURE_MATCH_ERROR;
        }
    }
    if (!values) {
        if (value->kind != ATOM_EXPR ||
            value->expr.len != pattern->expr.len)
            return PREPARED_PURE_MATCH_MISMATCH;
        if (first == 1u) {
            bool equal = false;
            if (!value->expr.elems[0] ||
                !prepared_pure_match_rigid_atom(
                    program, pattern->expr.elems[0], value->expr.elems[0],
                    &equal)) {
                *handled_out = false;
                return PREPARED_PURE_MATCH_ERROR;
            }
            if (!equal)
                return PREPARED_PURE_MATCH_MISMATCH;
        }
        values = value->expr.elems + first;
    }
    for (CettaExprLen i = 0u; i < fields; i++) {
        size_t slot = (size_t)local_base +
            program->bind_vars[descriptor->first_var + i].slot;
        if (slot >= program->slot_len || !values[i])
            return PREPARED_PURE_MATCH_ERROR;
        program->slots[slot] = values[i];
    }
    return PREPARED_PURE_MATCH_MATCHED;
}

/* Match `value` against a bind pattern; with `commit`, write the pattern's
 * fresh variables into their slots, otherwise only test. */
static PreparedPureMatchState prepared_pure_match_bind_pattern_into(
    CettaPreparedPureProgram *program,
    const PreparedPureBindPattern *descriptor,
    uint32_t local_base, Atom *value, bool commit) {
    if (commit && program && descriptor && value &&
        (descriptor->flat_fresh_fields || descriptor->fresh_tuple)) {
        bool handled = false;
        PreparedPureMatchState flat = prepared_pure_match_flat_fields(
            program, descriptor, local_base, value, &handled);
        if (handled)
            return flat;
    }
    if (!program || !descriptor || !value ||
        descriptor->first_var > program->bind_var_len ||
        descriptor->var_count >
            program->bind_var_len - descriptor->first_var ||
        !prepared_pure_reserve(
            (void **)&program->match_values,
            sizeof(*program->match_values), &program->match_cap,
            descriptor->var_count))
        return PREPARED_PURE_MATCH_ERROR;
    if (descriptor->var_count > 0u)
        memset(program->match_values, 0,
               sizeof(*program->match_values) * descriptor->var_count);

    program->pattern_pair_len = 0u;
    if (!prepared_pure_push_pattern_pair(
            program, descriptor->pattern, value, 0u))
        return PREPARED_PURE_MATCH_ERROR;
    while (program->pattern_pair_len > 0u) {
        PreparedPurePatternPair pair =
            program->pattern_pairs[--program->pattern_pair_len];
        Atom *pattern = pair.pattern;
        Atom *candidate = pair.value;
        if (pattern->kind == ATOM_VAR) {
            uint32_t index = 0u;
            if (!prepared_pure_bind_var_index(
                    program, descriptor->first_var,
                    descriptor->var_count, pattern->var_id, &index))
                return PREPARED_PURE_MATCH_ERROR;
            const PreparedPureBindVar *binding =
                &program->bind_vars[descriptor->first_var + index];
            if (binding->prebound) {
                size_t slot = (size_t)local_base + binding->slot;
                if (slot >= program->slot_len ||
                    !program->slots[slot])
                    return PREPARED_PURE_MATCH_ERROR;
                if (!atom_eq(program->slots[slot], candidate))
                    return PREPARED_PURE_MATCH_MISMATCH;
            } else if (program->match_values[index]) {
                if (!atom_eq(program->match_values[index], candidate))
                    return PREPARED_PURE_MATCH_MISMATCH;
            } else {
                program->match_values[index] = candidate;
            }
            continue;
        }
        if (descriptor->first_order && !atom_has_vars(pattern)) {
            if (!atom_eq(pattern, candidate))
                return PREPARED_PURE_MATCH_MISMATCH;
            continue;
        }
        if (program->pattern_view) {
            CettaPreparedPurePatternView view = {0};
            CettaPreparedPurePatternViewState view_state =
                program->pattern_view(pattern, candidate, &view);
            if (view_state ==
                CETTA_PREPARED_PURE_PATTERN_VIEW_MISMATCH)
                return PREPARED_PURE_MATCH_MISMATCH;
            if (view_state ==
                CETTA_PREPARED_PURE_PATTERN_VIEW_DECOMPOSE) {
                if ((view.child_count > 0u &&
                     (!view.pattern_children || !view.value_children)))
                    return PREPARED_PURE_MATCH_ERROR;
                for (CettaExprIndex i = view.child_count; i > 0u; i--) {
                    CettaExprIndex child = i - 1u;
                    if (!prepared_pure_push_pattern_pair(
                            program, view.pattern_children[child],
                            view.value_children[child], 0u))
                        return PREPARED_PURE_MATCH_ERROR;
                }
                continue;
            }
            if (view_state !=
                CETTA_PREPARED_PURE_PATTERN_VIEW_NOT_APPLICABLE)
                return PREPARED_PURE_MATCH_ERROR;
        }
        if (pattern->kind != candidate->kind)
            return PREPARED_PURE_MATCH_MISMATCH;
        if (pattern->kind != ATOM_EXPR) {
            if (!atom_eq(pattern, candidate))
                return PREPARED_PURE_MATCH_MISMATCH;
            continue;
        }
        if (pattern->expr.len != candidate->expr.len ||
            atom_is_list_form(pattern) != atom_is_list_form(candidate))
            return PREPARED_PURE_MATCH_MISMATCH;
        for (CettaExprIndex i = pattern->expr.len; i > 0u; i--) {
            CettaExprIndex child = i - 1u;
            if (!prepared_pure_push_pattern_pair(
                    program, pattern->expr.elems[child],
                    candidate->expr.elems[child], 0u))
                return PREPARED_PURE_MATCH_ERROR;
        }
    }

    if (!commit)
        return PREPARED_PURE_MATCH_MATCHED;
    for (uint32_t i = 0u; i < descriptor->var_count; i++) {
        const PreparedPureBindVar *binding =
            &program->bind_vars[descriptor->first_var + i];
        if (binding->prebound)
            continue;
        size_t slot = (size_t)local_base + binding->slot;
        if (slot >= program->slot_len || !program->match_values[i])
            return PREPARED_PURE_MATCH_ERROR;
        program->slots[slot] = program->match_values[i];
    }
    return PREPARED_PURE_MATCH_MATCHED;
}

static PreparedPureMatchState prepared_pure_match_bind_pattern(
    CettaPreparedPureProgram *program,
    const PreparedPureBindPattern *descriptor,
    uint32_t local_base, Atom *value) {
    return prepared_pure_match_bind_pattern_into(
        program, descriptor, local_base, value, true);
}

typedef enum {
    PREPARED_PURE_DECISION_ERROR = -1,
    PREPARED_PURE_DECISION_NOT_APPLICABLE = 0,
    PREPARED_PURE_DECISION_READY = 1,
    PREPARED_PURE_DECISION_NEEDS_ARGUMENT = 2,
} PreparedPureDecisionState;

static const PreparedPureDecisionProgram *
prepared_pure_decision_for_arity(
    const CettaPreparedPureProgram *program,
    const PreparedPureHead *head, uint32_t arity) {
    if (!program || !head ||
        head->first_decision > program->decision_len ||
        head->decision_count >
            program->decision_len - head->first_decision)
        return NULL;
    for (uint32_t i = 0u; i < head->decision_count; i++) {
        const PreparedPureDecisionProgram *decision =
            &program->decisions[head->first_decision + i];
        if (decision->arity == arity)
            return decision;
    }
    return NULL;
}

/* The key of an argument value, as a pattern's key test reads it: a symbol
 * (length 0), or the head and length of an expression headed by a symbol.
 * False for any other value; a list carrier's head is an internal tag,
 * never a symbol. */
static inline bool prepared_pure_value_key(
    const Atom *value, SymbolId *symbol, uint32_t *length) {
    if (atom_petta_value_representation(value) != PETTA_VALUE_ORDINARY)
        return false;
    if (!value)
        return false;
    if (value->kind == ATOM_SYMBOL) {
        *symbol = value->sym_id;
        *length = 0u;
        return true;
    }
    if (value->kind == ATOM_EXPR && value->expr.len > 0u &&
        value->expr.len <= UINT32_MAX && value->expr.elems[0] &&
        value->expr.elems[0]->kind == ATOM_SYMBOL) {
        *symbol = value->expr.elems[0]->sym_id;
        *length = (uint32_t)value->expr.len;
        return true;
    }
    return false;
}

typedef enum {
    PREPARED_PURE_KEY_NOT_APPLICABLE = 0,
    PREPARED_PURE_KEY_NONE,
    PREPARED_PURE_KEY_ADMITTED,
} PreparedPureKeyLookup;

/* The equation of a keyed group admitting the arguments: each key it tests
 * equals the argument's key there (KeyedEquationSelection.admits).  At most
 * one does, so the first is the one.  Not applicable when an argument at a
 * tested position has no key: the general matcher decides it.  The caller
 * has every argument as a value, as the compiled match's key tests need. */
static inline PreparedPureKeyLookup prepared_pure_key_lookup(
    const CettaPreparedPureProgram *program,
    const PreparedPureDecisionProgram *decision,
    Atom *const *arguments,
    const PreparedPureArgumentKey **admitted_out) {
    uint32_t positions = decision->key_positions;
    const PreparedPureArgumentKey *keys =
        &program->argument_keys[decision->first_key];
    if (positions == 1u) {
        /* Every equation tests the first argument's key. */
        SymbolId symbol = SYMBOL_ID_NONE;
        uint32_t length = 0u;
        if (!prepared_pure_value_key(arguments[0], &symbol, &length))
            return PREPARED_PURE_KEY_NOT_APPLICABLE;
        uint64_t target = (uint64_t)symbol << 32 | length;
        uint32_t low = 0u, high = decision->equation_count;
        while (low < high) {
            uint32_t middle = low + (high - low) / 2u;
            if (prepared_pure_argument_key_value(&keys[middle]) < target)
                low = middle + 1u;
            else
                high = middle;
        }
        if (low < decision->equation_count &&
            prepared_pure_argument_key_value(&keys[low]) == target) {
            *admitted_out = &keys[low];
            return PREPARED_PURE_KEY_ADMITTED;
        }
        return PREPARED_PURE_KEY_NONE;
    }
    SymbolId symbols[PREPARED_PURE_KEY_MAX_POSITIONS];
    uint32_t lengths[PREPARED_PURE_KEY_MAX_POSITIONS];
    for (uint32_t p = 0u; p < positions; p++) {
        if (!prepared_pure_value_key(arguments[p], &symbols[p],
                                     &lengths[p])) {
            if ((decision->tested_positions >> p) & 1u)
                return PREPARED_PURE_KEY_NOT_APPLICABLE;
            symbols[p] = SYMBOL_ID_NONE;
            lengths[p] = 0u;
        }
    }
    for (uint32_t i = 0u; i < decision->equation_count;
         i++, keys += positions) {
        bool admits = true;
        for (uint32_t p = 0u; admits && p < positions; p++) {
            admits = keys[p].symbol == SYMBOL_ID_NONE ||
                (keys[p].symbol == symbols[p] &&
                 keys[p].length == lengths[p]);
        }
        if (admits) {
            *admitted_out = keys;
            return PREPARED_PURE_KEY_ADMITTED;
        }
    }
    return PREPARED_PURE_KEY_NONE;
}

/* A keyed group runs the one equation admitting the arguments, or none.
 * Only while every argument is a value: the compiled match then tests the
 * keys, where the general matcher visits the arguments in another order and
 * may demand one of them first. */
static PreparedPureDecisionState prepared_pure_key_candidates(
    const CettaPreparedPureProgram *program,
    const PreparedPureDecisionProgram *decision,
    Atom *const *arguments, uint32_t arity, uint64_t ready_arguments,
    const uint32_t **candidate_refs_out, size_t *candidate_count_out) {
    uint64_t all_arguments = arity >= 64u
        ? UINT64_MAX : (UINT64_C(1) << arity) - UINT64_C(1);
    if ((ready_arguments & all_arguments) != all_arguments)
        return PREPARED_PURE_DECISION_NOT_APPLICABLE;
    const PreparedPureArgumentKey *admitted = NULL;
    PreparedPureKeyLookup lookup = prepared_pure_key_lookup(
        program, decision, arguments, &admitted);
    if (lookup == PREPARED_PURE_KEY_NOT_APPLICABLE)
        return PREPARED_PURE_DECISION_NOT_APPLICABLE;
    if (lookup == PREPARED_PURE_KEY_ADMITTED) {
        *candidate_refs_out = &admitted->equation;
        *candidate_count_out = 1u;
    }
    return PREPARED_PURE_DECISION_READY;
}

/* Shared MatchDecision performs refutation only.  Already available
 * non-callable arguments may be observed without changing Need behaviour;
 * callable arguments remain unavailable until the evaluator has forced them.
 * Direct demand is permitted only when every equation constrains the same
 * argument, preserving the exact matcher's source-order demand policy. */
static PreparedPureDecisionState prepared_pure_decision_candidates(
    CettaPreparedPureProgram *program,
    const PreparedPureHead *head,
    Atom *const *arguments, uint32_t arity,
    uint64_t ready_arguments,
    const uint32_t **candidate_refs_out,
    size_t *candidate_count_out,
    uint32_t *demanded_argument_out) {
    if (candidate_refs_out)
        *candidate_refs_out = NULL;
    if (candidate_count_out)
        *candidate_count_out = 0u;
    if (demanded_argument_out)
        *demanded_argument_out = 0u;
    if (!program || !head || !arguments || !candidate_refs_out ||
        !candidate_count_out || !demanded_argument_out)
        return PREPARED_PURE_DECISION_ERROR;

    const PreparedPureDecisionProgram *decision =
        prepared_pure_decision_for_arity(program, head, arity);
    if (decision && decision->keyed)
        return prepared_pure_key_candidates(
            program, decision, arguments, arity, ready_arguments,
            candidate_refs_out, candidate_count_out);
    if (!decision ||
        decision->equation_count < PREPARED_PURE_DECISION_MIN_EQUATIONS)
        return PREPARED_PURE_DECISION_NOT_APPLICABLE;
    if (!decision->selector)
        return PREPARED_PURE_DECISION_ERROR;

    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_DECISION_RUN);
    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_DECISION_EQUATION_INPUT,
        decision->equation_count);

    uint64_t observable_arguments = ready_arguments;
    for (uint32_t argument = 0u; argument < arity; argument++) {
        uint64_t bit = UINT64_C(1) << argument;
        if ((observable_arguments & bit) == 0u &&
            !prepared_pure_expression_is_callable(
                program, arguments[argument])) {
            observable_arguments |= bit;
        }
    }

    uint64_t unresolved =
        decision->universally_constrained_arguments &
        ~observable_arguments;
    while (unresolved != 0u) {
        uint32_t argument = (uint32_t)__builtin_ctzll(unresolved);
        unresolved &= unresolved - 1u;
        if (argument >= arity || !arguments[argument])
            return PREPARED_PURE_DECISION_ERROR;
        if (prepared_pure_expression_is_callable(
                program, arguments[argument])) {
            *demanded_argument_out = argument;
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_PREPARED_PURE_DECISION_DIRECT_DEMAND);
            return PREPARED_PURE_DECISION_NEEDS_ARGUMENT;
        }
    }

    if (head->first_equation >= program->equation_len)
        return PREPARED_PURE_DECISION_ERROR;
    Atom *lhs = program->equations[head->first_equation].lhs;
    if (!lhs || lhs->kind != ATOM_EXPR || lhs->expr.len == 0u)
        return PREPARED_PURE_DECISION_ERROR;
    CettaMatchDecisionSelectState selected =
        cetta_match_decision_select_parts(
            decision->selector, program->space,
            program->match_decision_semantics,
            lhs->expr.elems[0], arguments, arity,
            observable_arguments,
            candidate_refs_out, candidate_count_out);
    if (selected == CETTA_MATCH_DECISION_SELECT_INVALIDATED)
        return PREPARED_PURE_DECISION_ERROR;
    if (selected != CETTA_MATCH_DECISION_SELECT_READY)
        return PREPARED_PURE_DECISION_ERROR;

    cetta_runtime_stats_add(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_DECISION_EQUATION_SURVIVOR,
        *candidate_count_out);
    /* An equation the decision refutes counts as the head failure equation
     * search would meet, as a shape-pruned candidate does there. */
    if (*candidate_count_out < decision->equation_count) {
        cetta_runtime_stats_add(
            CETTA_RUNTIME_COUNTER_UNIFICATION_ATTEMPT,
            decision->equation_count - *candidate_count_out);
        cetta_runtime_stats_add(
            CETTA_RUNTIME_COUNTER_UNIFICATION_ATTEMPT_HEAD_FAIL,
            decision->equation_count - *candidate_count_out);
    }
    return PREPARED_PURE_DECISION_READY;
}

typedef enum {
    PREPARED_PURE_SELECT_ERROR = -1,
    PREPARED_PURE_SELECT_NO_MATCH = 0,
    PREPARED_PURE_SELECT_SELECTED = 1,
    PREPARED_PURE_SELECT_NEEDS_ARGUMENT = 2,
    PREPARED_PURE_SELECT_AMBIGUOUS = 3,
} PreparedPureSelectState;

typedef struct {
    PreparedPureSelectState state;
    const PreparedPureEquation *equation;
    uint32_t demanded_argument;
} PreparedPureSelection;

static PreparedPureSelectState PREPARED_PURE_HOT
prepared_pure_consider_equation(
    CettaPreparedPureProgram *program,
    const PreparedPureEquation *equation,
    Atom *const *arguments, uint32_t arity,
    uint64_t ready_arguments,
    const PreparedPureEquation **selected,
    bool *needs_argument,
    uint32_t *first_demanded_argument) {
    if (!program || !equation || !arguments || !selected ||
        !needs_argument || !first_demanded_argument)
        return PREPARED_PURE_SELECT_ERROR;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_DECISION_FULL_MATCH);
    uint32_t demanded_argument = 0u;
    PreparedPureMatchState matched = prepared_pure_match_equation(
        program, equation, arguments, arity,
        ready_arguments, &demanded_argument);
    if (matched == PREPARED_PURE_MATCH_ERROR)
        return PREPARED_PURE_SELECT_ERROR;
    if (matched == PREPARED_PURE_MATCH_NEEDS_ARGUMENT) {
        if (!*needs_argument ||
            demanded_argument < *first_demanded_argument)
            *first_demanded_argument = demanded_argument;
        *needs_argument = true;
        return PREPARED_PURE_SELECT_NO_MATCH;
    }
    if (matched != PREPARED_PURE_MATCH_MATCHED)
        return PREPARED_PURE_SELECT_NO_MATCH;
    PreparedPureGuardState guard =
        prepared_pure_evaluate_scalar_guard(
            program, equation, program->match_values);
    if (guard == PREPARED_PURE_GUARD_DECLINED)
        return PREPARED_PURE_SELECT_ERROR;
    if (guard == PREPARED_PURE_GUARD_REFUTED)
        return PREPARED_PURE_SELECT_NO_MATCH;
    if (*selected)
        return PREPARED_PURE_SELECT_AMBIGUOUS;
    if (!prepared_pure_reserve(
            (void **)&program->selected_values,
            sizeof(*program->selected_values),
            &program->selected_cap, equation->body.local_count))
        return PREPARED_PURE_SELECT_ERROR;
    if (equation->body.local_count > 0u)
        memcpy(program->selected_values, program->match_values,
               sizeof(*program->selected_values) * equation->body.local_count);
    *selected = equation;
    return PREPARED_PURE_SELECT_NO_MATCH;
}

static PreparedPureSelection prepared_pure_select_equation(
    CettaPreparedPureProgram *program, uint32_t head_index,
    Atom *const *arguments, uint32_t arity,
    uint64_t ready_arguments) {
    PreparedPureSelection result = {
        .state = PREPARED_PURE_SELECT_NO_MATCH,
    };
    if (!program || head_index >= program->head_len)
        return (PreparedPureSelection){
            .state = PREPARED_PURE_SELECT_ERROR,
        };
    const PreparedPureHead *head = &program->heads[head_index];
    if (head->checks_arguments) {
        uint64_t all_arguments = arity >= 64u
            ? UINT64_MAX : (UINT64_C(1) << arity) - UINT64_C(1);
        for (uint32_t i = 0u; i < arity; i++) {
            if ((ready_arguments & (UINT64_C(1) << i)) == 0u)
                return (PreparedPureSelection){
                    .state = PREPARED_PURE_SELECT_NEEDS_ARGUMENT,
                    .demanded_argument = i,
                };
        }
        if ((ready_arguments & all_arguments) != all_arguments ||
            !prepared_pure_typed_arguments_accepted(
                program, head_index, arguments, arity))
            return (PreparedPureSelection){
                .state = PREPARED_PURE_SELECT_ERROR,
            };
    }
    const PreparedPureEquation *selected = NULL;
    bool needs_argument = false;
    uint32_t first_demanded_argument = 0u;
    const uint32_t *decision_candidate_refs = NULL;
    size_t decision_candidate_count = 0u;
    uint32_t decision_demanded_argument = 0u;
    PreparedPureDecisionState decision_state =
        prepared_pure_decision_candidates(
            program, head, arguments, arity, ready_arguments,
            &decision_candidate_refs, &decision_candidate_count,
            &decision_demanded_argument);
    if (decision_state == PREPARED_PURE_DECISION_NEEDS_ARGUMENT)
        return (PreparedPureSelection){
            .state = PREPARED_PURE_SELECT_NEEDS_ARGUMENT,
            .demanded_argument = decision_demanded_argument,
        };
    if (decision_state == PREPARED_PURE_DECISION_ERROR)
        return (PreparedPureSelection){
            .state = PREPARED_PURE_SELECT_ERROR,
        };
    if (decision_state == PREPARED_PURE_DECISION_READY) {
        for (size_t i = 0u; i < decision_candidate_count; i++) {
            uint32_t equation_index = decision_candidate_refs[i];
            if (equation_index >= program->equation_len)
                return (PreparedPureSelection){
                    .state = PREPARED_PURE_SELECT_ERROR,
                };
            PreparedPureSelectState state =
                prepared_pure_consider_equation(
                    program, &program->equations[equation_index],
                    arguments, arity, ready_arguments,
                    &selected, &needs_argument,
                    &first_demanded_argument);
            if (state == PREPARED_PURE_SELECT_ERROR ||
                state == PREPARED_PURE_SELECT_AMBIGUOUS)
                return (PreparedPureSelection){.state = state};
        }
    } else {
        for (uint32_t i = 0u; i < head->equation_count; i++) {
            const PreparedPureEquation *equation =
                &program->equations[head->first_equation + i];
            if (equation->arity != arity)
                continue;
            PreparedPureSelectState state =
                prepared_pure_consider_equation(
                    program, equation, arguments, arity,
                    ready_arguments, &selected, &needs_argument,
                    &first_demanded_argument);
            if (state == PREPARED_PURE_SELECT_ERROR ||
                state == PREPARED_PURE_SELECT_AMBIGUOUS)
                return (PreparedPureSelection){.state = state};
        }
    }
    if (needs_argument) {
        result.state = PREPARED_PURE_SELECT_NEEDS_ARGUMENT;
        result.demanded_argument = first_demanded_argument;
        return result;
    }
    if (selected) {
        result.state = PREPARED_PURE_SELECT_SELECTED;
        result.equation = selected;
    }
    return result;
}

static bool prepared_pure_read_boolean(
        const CettaPreparedPureProgram *program, Atom *atom, bool *value) {
    if (!atom || !value)
        return false;
    if (program && program->boolean_atoms_ready && atom->kind == ATOM_SYMBOL &&
        program->boolean_atoms[0].kind == ATOM_SYMBOL) {
        if (atom->sym_id == program->boolean_atoms[0].sym_id) {
            *value = false;
            return true;
        }
        if (atom->sym_id == program->boolean_atoms[1].sym_id) {
            *value = true;
            return true;
        }
    }
    if (eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_PETTA &&
        petta_semantics_truth_value(atom, value))
        return true;
    if (atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_BOOL) {
        *value = atom->ground.bval;
        return true;
    }
    if (atom_is_symbol_id(atom, g_builtin_syms.true_text)) {
        *value = true;
        return true;
    }
    if (atom_is_symbol_id(atom, g_builtin_syms.false_text)) {
        *value = false;
        return true;
    }
    return false;
}

static bool prepared_pure_is_true(
        const CettaPreparedPureProgram *program, Atom *atom) {
    bool value;
    return prepared_pure_read_boolean(program, atom, &value) && value;
}

static bool prepared_pure_is_false(
        const CettaPreparedPureProgram *program, Atom *atom) {
    bool value;
    return prepared_pure_read_boolean(program, atom, &value) && !value;
}

/* PeTTa `if` takes the else branch for any other non-empty, non-error value.
 * A variable still belongs to the general machine, which tries both branches. */
static bool prepared_pure_petta_else_value(Atom *condition) {
    return eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_PETTA &&
        condition &&
        condition->kind != ATOM_VAR &&
        !atom_is_error(condition) &&
        !atom_is_petta_no_result(condition);
}

#if CETTA_BUILD_WITH_GMP
typedef struct {
    mpz_t storage;
    mpz_srcptr value;
    bool owns_storage;
} PreparedPureIntegerView;

static bool prepared_pure_integer_view_init(
    Atom *atom, PreparedPureIntegerView *view) {
    if (!atom || !view || atom->kind != ATOM_GROUNDED)
        return false;
    view->value = NULL;
    view->owns_storage = false;
    if (atom->ground.gkind == GV_BIGINT) {
        view->value = atom_bigint_mpz_view(atom);
        return view->value != NULL;
    }
    if (atom->ground.gkind != GV_INT)
        return false;
    mpz_init(view->storage);
    view->owns_storage = true;
    uint64_t magnitude = atom->ground.ival < 0
        ? (uint64_t)(-(atom->ground.ival + 1)) + 1u
        : (uint64_t)atom->ground.ival;
    mpz_import(
        view->storage, 1u, -1, sizeof(magnitude), 0, 0, &magnitude);
    if (atom->ground.ival < 0)
        mpz_neg(view->storage, view->storage);
    view->value = view->storage;
    return true;
}

static void prepared_pure_integer_view_clear(
    PreparedPureIntegerView *view) {
    if (view && view->owns_storage)
        mpz_clear(view->storage);
}
#endif

static bool prepared_pure_numeric_ground_kind(GroundedKind kind) {
    return kind == GV_INT || kind == GV_BIGINT ||
           kind == GV_RATIONAL || kind == GV_FLOAT;
}

/* Grounded literals carry an intrinsic HE/Prime type independent of the
 * mutable annotation space.  Proving that two operands share that intrinsic
 * type lets the generated register machine avoid a full type-service query;
 * cases whose type depends on payload or space state deliberately fall back. */
static bool prepared_pure_grounded_intrinsic_type_equal(
    Atom *left, Atom *right) {
    if (!left || !right || left->kind != ATOM_GROUNDED ||
        right->kind != ATOM_GROUNDED)
        return false;
    GroundedKind left_kind = left->ground.gkind;
    GroundedKind right_kind = right->ground.gkind;
    if (prepared_pure_numeric_ground_kind(left_kind) &&
        prepared_pure_numeric_ground_kind(right_kind))
        return true;
    if (left_kind != right_kind)
        return false;
    switch (left_kind) {
    case GV_BOOL:
    case GV_STRING:
        return true;
    case GV_INT:
    case GV_FLOAT:
    case GV_BIGINT:
    case GV_RATIONAL:
        return true;
    case GV_SPACE:
    case GV_STATE:
    case GV_CAPTURE:
    case GV_BINDINGS:
    case GV_FOREIGN:
    case GV_STRUCTURAL:
    case GV_SEAL:
    case GV_TERM_GRAPH:
    case GV_INTERNAL_TAG:
    case GV_PRIME_NEED_CAPABILITY:
    case GV_PRIME_CONTEXT:
        /* These values carry identity-, payload-, capability-, or
         * space-dependent typing.  Kind equality alone is not evidence. */
        return false;
    }
    return false;
}

static bool prepared_pure_operands_share_type(
    const CettaPreparedPureProgram *program, Arena *arena,
    uint8_t undefined_type_operands, Atom *left, Atom *right) {
    if (!program || !arena || !left || !right)
        return false;
    if (program->total_structural_equality || atom_eq(left, right))
        return true;
    if (undefined_type_operands != 0u) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PREPARED_PURE_UNDEFINED_TYPE_OPERAND);
        return true;
    }
    if (prepared_pure_grounded_intrinsic_type_equal(left, right)) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PREPARED_PURE_INTRINSIC_TYPE_HIT);
        return true;
    }
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_TYPE_SERVICE_FALLBACK);

    Atom **left_types = NULL;
    Atom **right_types = NULL;
    uint32_t left_count = eval_get_atom_types_profiled_transient(
        program->space, arena, left, &left_types);
    uint32_t right_count = eval_get_atom_types_profiled_transient(
        program->space, arena, right, &right_types);
    bool compatible = left_count == 0u || right_count == 0u;
    for (uint32_t i = 0u; !compatible && i < left_count; i++) {
        for (uint32_t j = 0u; !compatible && j < right_count; j++) {
            Bindings type_bindings;
            bindings_init(&type_bindings);
            compatible = match_types(
                right_types[j], left_types[i], &type_bindings, arena);
            bindings_free(&type_bindings);
        }
    }
    free(right_types);
    free(left_types);
    return compatible;
}

/* Equality observes the list value a private carrier spells, including cells
 * nested in a record. Quotes and closures keep their existing opaque policy.
 * Scalar realizations leave these operands to the boxed observation below. */
static bool prepared_pure_equality_needs_observation(const Atom *value) {
    return value && atom_structural_may_have_list_carrier(value) &&
           petta_semantics_value_contains_observable_open_cons(value);
}

/* CETTA_PREPARED_PURE_OBSERVED_EQUALITY_CHECK=1 also materializes both
 * operands of every equality decided in place, and stops the run where the
 * two answers differ. */
static bool prepared_pure_observed_equality_checked(void) {
    static _Thread_local int checked = -1;
    if (checked < 0) {
        const char *value = getenv("CETTA_PREPARED_PURE_OBSERVED_EQUALITY_CHECK");
        checked = value && *value && strcmp(value, "0") != 0;
    }
    return checked != 0;
}

static __attribute__((cold, noreturn)) void
prepared_pure_observed_equality_mismatch(Atom *left, Atom *right,
                                         PeTTaObservedEquality decided) {
    fprintf(stderr, "observed equality decided %s, materialized comparison differs:\n",
            decided == PETTA_OBSERVED_EQUAL ? "equal" : "different");
    atom_print(left, stderr);
    fputc('\n', stderr);
    atom_print(right, stderr);
    fputc('\n', stderr);
    abort();
}

/* Execute the generated register arm directly.  Dialect dispatch is absent by
 * construction: instruction and result layout were emitted from the active
 * execution-contract presentation when the program was compiled. */
static Atom *prepared_pure_execute_register(
    const CettaPreparedPureProgram *program, Arena *arena,
    CettaGsltRegisterInstruction instruction,
    CettaGsltRegisterResultKind expected_kind,
    uint8_t undefined_type_operands,
    Atom *const *arguments, uint32_t arity) {
    if (!program || !program->boolean_value || !arena || !arguments ||
        arity != 2u)
        return NULL;
    Atom *observed[2];
    if (instruction == CETTA_GSLT_REGISTER_INSTRUCTION_ATOM_EQUAL) {
        /* Equality as observed, decided in place: a list spelled by cons
         * cells compares as that list without being built.  The answer is
         * the boolean of the materialized comparison wherever the operands'
         * shared type is not in question. */
        PeTTaObservedEquality decided = PETTA_OBSERVED_UNDECIDED;
        if (expected_kind == CETTA_GSLT_REGISTER_RESULT_BOOLEAN &&
            (program->total_structural_equality ||
             undefined_type_operands != 0u) &&
            arguments[0] && arguments[1] &&
            (atom_structural_may_have_list_carrier(arguments[0]) ||
             atom_structural_may_have_list_carrier(arguments[1]))) {
            decided = petta_semantics_observed_equal(arguments[0], arguments[1]);
            if (decided != PETTA_OBSERVED_UNDECIDED &&
                !prepared_pure_observed_equality_checked()) {
                cetta_runtime_stats_inc(
                    CETTA_RUNTIME_COUNTER_PREPARED_PURE_OBSERVED_EQUALITY);
                return prepared_pure_boolean_atom(
                    program, arena, decided == PETTA_OBSERVED_EQUAL);
            }
        }
        for (uint32_t i = 0u; i < 2u; i++) {
            observed[i] = prepared_pure_equality_needs_observation(arguments[i])
                ? petta_semantics_materialize_value(arena, arguments[i])
                : arguments[i];
            if (!observed[i])
                return NULL;
        }
        if (decided != PETTA_OBSERVED_UNDECIDED &&
            atom_value_eq(observed[0], observed[1]) !=
                (decided == PETTA_OBSERVED_EQUAL))
            prepared_pure_observed_equality_mismatch(
                arguments[0], arguments[1], decided);
        arguments = observed;
    }
    CettaGsltRegisterOperandDiscipline discipline;
    if (!cetta_gslt_register_operand_discipline(
            instruction, &discipline))
        return NULL;
    if (discipline ==
            CETTA_GSLT_REGISTER_OPERANDS_TYPED_STRUCTURAL_OPERANDS &&
        !prepared_pure_operands_share_type(
            program, arena, undefined_type_operands,
            arguments[0], arguments[1]))
        return NULL;
    bool atom_boolean_result = false;
    CettaGsltRegisterResultKind atom_result_kind = expected_kind;
    if (cetta_gslt_register_execute_atom_binary(
            instruction, arguments[0], arguments[1],
            &atom_boolean_result, &atom_result_kind)) {
        if (atom_result_kind != expected_kind ||
            atom_result_kind != CETTA_GSLT_REGISTER_RESULT_BOOLEAN)
            return NULL;
        return prepared_pure_boolean_atom(
            program, arena, atom_boolean_result);
    }
    if (arguments[0] && arguments[1] &&
        arguments[0]->kind == ATOM_GROUNDED &&
        arguments[1]->kind == ATOM_GROUNDED &&
        arguments[0]->ground.gkind == GV_INT &&
        arguments[1]->ground.gkind == GV_INT) {
        int64_t integer_result = 0;
        bool boolean_result = false;
        bool promote = false;
        CettaGsltRegisterResultKind actual_kind = expected_kind;
        if (!cetta_gslt_register_execute_small_binary(
                instruction, &integer_result, &boolean_result,
                arguments[0]->ground.ival, arguments[1]->ground.ival,
                &actual_kind, &promote) ||
            actual_kind != expected_kind)
            return NULL;
        if (!promote &&
            actual_kind == CETTA_GSLT_REGISTER_RESULT_EXACT_INTEGER)
            return atom_int(arena, integer_result);
        if (!promote &&
            actual_kind == CETTA_GSLT_REGISTER_RESULT_BOOLEAN)
            return prepared_pure_boolean_atom(
                program, arena, boolean_result);
    }
#if CETTA_BUILD_WITH_GMP
    PreparedPureIntegerView left = {0};
    PreparedPureIntegerView right = {0};
    mpz_t integer_result;
    mpz_init(integer_result);
    bool boolean_result = false;
    CettaGsltRegisterResultKind actual_kind = expected_kind;
    bool ok = prepared_pure_integer_view_init(arguments[0], &left) &&
              prepared_pure_integer_view_init(arguments[1], &right) &&
              cetta_gslt_register_execute_binary(
                  instruction, integer_result, &boolean_result,
                  left.value, right.value, &actual_kind) &&
              actual_kind == expected_kind;
    Atom *result = NULL;
    if (ok && actual_kind == CETTA_GSLT_REGISTER_RESULT_EXACT_INTEGER)
        result = atom_bigint_take_mpz(arena, integer_result);
    else if (ok && actual_kind == CETTA_GSLT_REGISTER_RESULT_BOOLEAN)
        result = prepared_pure_boolean_atom(
            program, arena, boolean_result);
    prepared_pure_integer_view_clear(&right);
    prepared_pure_integer_view_clear(&left);
    mpz_clear(integer_result);
    return result;
#else
    (void)arena;
    (void)instruction;
    (void)expected_kind;
    (void)arguments;
    (void)arity;
    return NULL;
#endif
}

/* Execute only the successful value arm named by the generated intrinsic
 * program.  A fault, computation zero, or unsupported payload returns NULL;
 * the caller then replays the source through the canonical evaluator. */
/* Whether PeTTa's decons-atom has no answer for `operand`: the empty
 * expression, or a ground value that is no expression.  A variable or a value
 * with an internal representation stays the canonical evaluator's. */
static bool prepared_pure_petta_decons_refutes(const Atom *operand) {
    if (operand->kind == ATOM_EXPR)
        return operand->expr.len == 0u;
    return operand->kind == ATOM_SYMBOL ||
        (operand->kind == ATOM_GROUNDED &&
         operand->ground.gkind != GV_INTERNAL_TAG &&
         operand->ground.gkind != GV_CAPTURE &&
         operand->ground.gkind != GV_FOREIGN);
}

/* Whether a PeTTa decons-atom node met an operand it has no answer for. */
static bool prepared_pure_petta_deconstruct_fails(
    const PreparedPureNode *node, Atom *const *values, uint32_t count) {
    if (!node || node->kind != PREPARED_PURE_INTRINSIC ||
        node->intrinsic_instruction !=
            CETTA_GSLT_PREPARED_PURE_INTRINSIC_DECONSTRUCT_NONEMPTY_EXPRESSION ||
        count != 1u || !values || !values[0] ||
        !eval_current_language_id ||
        eval_current_language_id() != CETTA_LANGUAGE_PETTA)
        return false;
    return prepared_pure_petta_decons_refutes(values[0]);
}

/* The two parts decons-atom answers for `list`.  A cons cell is its head
 * and its tail.  A list value is its first element and the list value of
 * the others.  An expression is its first element and the rest, a view
 * sharing the expression's storage, so a walk by deconstruction costs the
 * expression's length, and the rest is data as it stands, never read as a
 * Cons however it begins.  Any other internal representation, and an empty
 * or atomic value, has none here. */
static bool prepared_pure_deconstruct_parts(Arena *arena, Atom *list,
                                            Atom *parts[2]) {
    Atom *const *elems;
    CettaExprLen len;
    if (!atom_sequence_view(list, &elems, &len) || len == 0u)
        return false;
    if (petta_semantics_is_open_cons_value(list)) {
        parts[0] = list->expr.elems[1];
        parts[1] = list->expr.elems[2];
    } else if (atom_is_list(list)) {
        parts[0] = elems[0];
        parts[1] = atom_list(arena, elems + 1u, len - 1u);
    } else if (list->expr.elems[0]->kind == ATOM_GROUNDED &&
               list->expr.elems[0]->ground.gkind == GV_INTERNAL_TAG) {
        return false;
    } else {
        parts[0] = list->expr.elems[0];
        parts[1] = atom_expr_suffix(arena, list, 1u);
    }
    return parts[1] != NULL;
}

static Atom *prepared_pure_execute_intrinsic(
    const CettaPreparedPureProgram *program, Arena *arena,
    CettaGsltPreparedPureIntrinsicInstruction instruction,
    Atom *head, Atom *const *arguments, uint32_t arity) {
    if (!program || !program->construct_value || !arena || !head || head->kind != ATOM_SYMBOL ||
        !arguments || !cetta_prepared_pure_intrinsic_scope_supported(head->sym_id, arity))
        return NULL;
    switch (instruction) {
    case CETTA_GSLT_PREPARED_PURE_INTRINSIC_GROUNDED_DISPATCH: {
        Atom *result = grounded_dispatch(arena, head, (Atom **)arguments, arity);
        return result && !atom_is_empty_or_error(result) ? result : NULL;
    }
    case CETTA_GSLT_PREPARED_PURE_INTRINSIC_BOOLEAN_DISPATCH: {
        if (arity != 1u && arity != 2u)
            return NULL;
        CettaPlainScalar inputs[2], result;
        for (uint32_t index = 0u; index < arity; index++) {
            inputs[index].kind = CETTA_PLAIN_SCALAR_BOOL;
            if (!prepared_pure_read_boolean(
                    program, arguments[index], &inputs[index].as.boolean))
                return NULL;
        }
        /* One scalar implementation computes truth; the program owns its
         * input and output representation. No intermediate Atom is needed. */
        return grounded_try_plain_scalar_operation(head, inputs, arity, &result) &&
                result.kind == CETTA_PLAIN_SCALAR_BOOL
            ? prepared_pure_boolean_atom(program, arena, result.as.boolean) : NULL;
    }
    case CETTA_GSLT_PREPARED_PURE_INTRINSIC_LIBRARY_VALUE_DISPATCH: {
        /* Native entry belongs to the retained step program. A scalar
         * attempt can decline here without executing the native twice. */
        return NULL;
    }
    case CETTA_GSLT_PREPARED_PURE_INTRINSIC_COMPARISON_SELECT: {
        /* PeTTa's min and max select one of the evaluated operands
         * (petta_numeric_min_max). */
        if (arity != 2u || (head->sym_id != g_builtin_syms.petta_min &&
                            head->sym_id != g_builtin_syms.petta_max))
            return NULL;
        /* Two machine integers: the smaller (larger); a tie is one
         * value. */
        if (arguments[0]->kind == ATOM_GROUNDED &&
            arguments[0]->ground.gkind == GV_INT &&
            arguments[1]->kind == ATOM_GROUNDED &&
            arguments[1]->ground.gkind == GV_INT) {
            int64_t a = arguments[0]->ground.ival;
            int64_t b = arguments[1]->ground.ival;
            bool first = head->sym_id == g_builtin_syms.petta_min ? a <= b
                                                                  : a > b;
            return arguments[first ? 0u : 1u];
        }
        /* Numbers and constants: the selection petta_numeric_min_max
         * makes. */
        Atom *computed = NULL;
        if (petta_numeric_min_max(arena,
                                  head->sym_id == g_builtin_syms.petta_min,
                                  (Atom *)arguments[0], (Atom *)arguments[1],
                                  &computed))
            return computed;
        Atom *comparison = atom_symbol_id(arena,
            head->sym_id == g_builtin_syms.petta_min ? g_builtin_syms.op_le
                                                     : g_builtin_syms.op_ge);
        Atom *ordered = comparison
            ? grounded_dispatch(arena, comparison, (Atom **)arguments, 2u)
            : NULL;
        bool first = false;
        if (!ordered || atom_is_empty_or_error(ordered) ||
            !petta_semantics_truth_value(ordered, &first))
            return NULL;
        return arguments[first ? 0u : 1u];
    }
    /* The structural intrinsics read an expression's children or a list's
     * elements, and build a result of the same kind; a list pattern is
     * declined to the canonical evaluator. */
    case CETTA_GSLT_PREPARED_PURE_INTRINSIC_DECONSTRUCT_NONEMPTY_EXPRESSION: {
        Atom *pair[2];
        if (arity != 1u ||
            !prepared_pure_deconstruct_parts(arena, arguments[0], pair))
            return NULL;
        return program->construct_value(arena, pair, 2u);
    }
    case CETTA_GSLT_PREPARED_PURE_INTRINSIC_CONSTRUCT_EXPRESSION_CONS: {
        Atom *const *tail_elems;
        CettaExprLen tail_len;
        /* A cons cell tail is a logical list cell, never three children:
         * the canonical evaluator builds on it. */
        if (arity != 2u || !arguments[0] ||
            petta_semantics_is_open_cons_value(arguments[1]) ||
            !atom_sequence_view(arguments[1], &tail_elems, &tail_len) ||
            tail_len == UINT64_MAX)
            return NULL;
        if (atom_is_list(arguments[1])) {
            /* A list value stays a list. */
            CettaExprLen length = tail_len + 1u;
            if (!cetta_expr_len_mul_fits_size(length, sizeof(Atom *)))
                return NULL;
            Atom **elements = arena_alloc(
                arena, sizeof(*elements) * (size_t)length);
            elements[0] = arguments[0];
            if (tail_len > 0u) {
                memcpy(elements + 1u, tail_elems,
                       sizeof(*elements) * (size_t)tail_len);
            }
            return atom_list(arena, elements, length);
        }
        /* The expression with the head before the tail's children, in
         * amortized constant time when the tail has room below it
         * (PrefixBuffer.claimable_iff_free_below): a list built by
         * repeated cons costs its length, not its square. */
        return atom_expr_prepend(arena, arguments[0], arguments[1]);
    }
    case CETTA_GSLT_PREPARED_PURE_INTRINSIC_CONCATENATE_EXPRESSIONS: {
        Atom *const *left_elems, *const *right_elems;
        CettaExprLen left_len, right_len;
        if (arity != 2u)
            return NULL;
        /* PeTTa's union-atom is append/3 over logical lists: a chain of
         * cons cells that closes reads as the flat list it spells; an open
         * or improper one, which has no flat image, is the canonical
         * evaluator's. */
        Atom *left = arguments[0];
        Atom *right = arguments[1];
        if (petta_semantics_is_open_cons_value(left))
            left = petta_semantics_materialize_closed_logical_list(arena, left);
        if (left && petta_semantics_is_open_cons_value(right))
            right = petta_semantics_materialize_closed_logical_list(
                arena, right);
        if (!left || !right ||
            !atom_sequence_view(left, &left_elems, &left_len) ||
            !atom_sequence_view(right, &right_elems, &right_len) ||
            left_len > UINT64_MAX - right_len)
            return NULL;
        CettaExprLen length = left_len + right_len;
        if (!cetta_expr_len_mul_fits_size(length, sizeof(Atom *)))
            return NULL;
        Atom **elements = length
            ? arena_alloc(arena, sizeof(*elements) * (size_t)length)
            : NULL;
        if (left_len > 0u) {
            memcpy(elements, left_elems,
                   sizeof(*elements) * (size_t)left_len);
        }
        if (right_len > 0u) {
            memcpy(elements + left_len, right_elems,
                   sizeof(*elements) * (size_t)right_len);
        }
        return atom_is_list(left)
            ? atom_list(arena, elements, length)
            : atom_expr(arena, elements, length);
    }
    }
    return NULL;
}

/* A head can have two authored realizations: a representation-specific
 * register arm and a general pure intrinsic. Compose them at the ready-value
 * boundary, without replaying operand computations. The register result kind
 * describes only that arm; the intrinsic retains its own value contract. */
static Atom *prepared_pure_execute_register_intrinsic(
    const CettaPreparedPureProgram *program, Arena *arena,
    CettaGsltRegisterResultKind expected_kind,
    Atom *head, Atom *const *arguments, uint32_t arity) {
    CettaGsltPreparedPureIntrinsicInstruction intrinsic_instruction;
    if (!head || head->kind != ATOM_SYMBOL ||
        !cetta_prepared_pure_intrinsic_program(
            head->sym_id, arity, &intrinsic_instruction) ||
        intrinsic_instruction !=
            CETTA_GSLT_PREPARED_PURE_INTRINSIC_GROUNDED_DISPATCH)
        return NULL;
    Atom *result = prepared_pure_execute_intrinsic(
        program, arena, intrinsic_instruction, head, arguments, arity);
    if (result && expected_kind == CETTA_GSLT_REGISTER_RESULT_BOOLEAN) {
        /* Grounded comparison truth is shared; its public representation is
         * owned by the calling dialect, just as for the exact register arm. */
        if (!program->boolean_value)
            return NULL;
        if (prepared_pure_is_true(program, result))
            return prepared_pure_boolean_atom(program, arena, true);
        if (prepared_pure_is_false(program, result))
            return prepared_pure_boolean_atom(program, arena, false);
        return NULL;
    }
    return result;
}

static bool prepared_pure_push_dynamic_frame(
    CettaPreparedPureProgram *program, Atom *atom) {
    if (!program || !atom || program->dynamic_value_len > UINT32_MAX ||
        !prepared_pure_reserve(
            (void **)&program->dynamic_frames,
            sizeof(*program->dynamic_frames),
            &program->dynamic_frame_cap,
            program->dynamic_frame_len + 1u))
        return false;
    program->dynamic_frames[program->dynamic_frame_len++] =
        (PreparedPureDynamicFrame){
            .atom = atom,
            .value_base = (uint32_t)program->dynamic_value_len,
        };
    return true;
}

static bool prepared_pure_push_dynamic_value(
    CettaPreparedPureProgram *program, Atom *atom) {
    if (!program || !atom ||
        !prepared_pure_reserve(
            (void **)&program->dynamic_values,
            sizeof(*program->dynamic_values),
            &program->dynamic_value_cap,
            program->dynamic_value_len + 1u))
        return false;
    program->dynamic_values[program->dynamic_value_len++] = atom;
    return true;
}

/* Evaluate the value demanded by an eval-position variable.  This deliberately
 * accepts only the generated register and intrinsic languages.  Any user call,
 * control form, unadmitted grounded extension, or inert constructor expression
 * declines to the canonical evaluator.  The explicit stack keeps nested
 * arithmetic and structural operations off the native C stack. */
static bool prepared_pure_eval_dynamic_register_value(
    CettaPreparedPureProgram *program, Arena *arena,
    Atom *input, Atom **result_out) {
    if (result_out)
        *result_out = NULL;
    if (!program || !arena || !input || !result_out)
        return false;
    program->dynamic_frame_len = 0u;
    program->dynamic_value_len = 0u;
    if (!prepared_pure_push_dynamic_frame(program, input))
        return false;
    while (program->dynamic_frame_len > 0u) {
        PreparedPureDynamicFrame *frame =
            &program->dynamic_frames[program->dynamic_frame_len - 1u];
        Atom *current = frame->atom;
        if (current->kind != ATOM_EXPR || current->expr.len == 0u) {
            if (!prepared_pure_push_dynamic_value(program, current))
                return false;
            program->dynamic_frame_len--;
            continue;
        }
        Atom *head = current->expr.elems[0];
        CettaExprLen arity = current->expr.len - 1u;
        CettaGsltRegisterResultKind result_kind = {0};
        CettaGsltRegisterInstruction instruction = {0};
        CettaGsltPreparedPureIntrinsicInstruction intrinsic_instruction = {0};
        if (!head || head->kind != ATOM_SYMBOL)
            return false;
        bool is_register = prepared_pure_register_program(
            program, head->sym_id, arity, &result_kind, &instruction);
        bool is_intrinsic = !is_register &&
            cetta_prepared_pure_intrinsic_program(
                head->sym_id, arity, &intrinsic_instruction);
        if (!is_register && !is_intrinsic)
            return false;
        if (frame->child_index < arity) {
            if (program->dynamic_value_len !=
                (size_t)frame->value_base + frame->child_index)
                return false;
            Atom *child =
                current->expr.elems[frame->child_index + 1u];
            frame->child_index++;
            if (!prepared_pure_push_dynamic_frame(program, child))
                return false;
            continue;
        }
        if (program->dynamic_value_len !=
            (size_t)frame->value_base + arity)
            return false;
        Atom *result = is_register
            ? prepared_pure_execute_register(
                  program, arena, instruction, result_kind, 0u,
                  &program->dynamic_values[frame->value_base], arity)
            : prepared_pure_execute_intrinsic(
                  program, arena, intrinsic_instruction, head,
                  &program->dynamic_values[frame->value_base], arity);
        if (!result && is_register)
            result = prepared_pure_execute_register_intrinsic(
                program, arena, result_kind, head,
                &program->dynamic_values[frame->value_base], arity);
        program->dynamic_value_len = frame->value_base;
        if (!result || atom_is_error(result) ||
            !prepared_pure_push_dynamic_value(program, result))
            return false;
        program->dynamic_frame_len--;
    }
    if (program->dynamic_value_len != 1u ||
        !program->dynamic_values[0])
        return false;
    *result_out = program->dynamic_values[0];
    return true;
}

typedef enum {
    PREPARED_PURE_CHILDREN_FAILED = -1,
    PREPARED_PURE_CHILDREN_PENDING = 0,
    PREPARED_PURE_CHILDREN_READY = 1,
} PreparedPureChildrenState;

enum {
    /* Bounds on the operand tree one machine step evaluates in place, so a
     * step stays a bounded unit of work between interrupt polls. */
    PREPARED_PURE_INLINE_DEPTH = 4u,
    PREPARED_PURE_INLINE_NODES = 32u,
    PREPARED_PURE_INLINE_OPERANDS = 8u,
};

/* The value of a node that needs no evaluation step: a literal, a
 * positional slot or a ready entry argument.  NULL leaves the node to its
 * frame, which reports a missing value itself. */
static inline Atom *prepared_pure_immediate_value(
    const CettaPreparedPureProgram *program, const PreparedPureNode *node,
    uint32_t local_base) {
    switch (node->kind) {
    case PREPARED_PURE_LITERAL:
        return node->atom;
    case PREPARED_PURE_SLOT: {
        size_t slot = (size_t)local_base + node->auxiliary;
        return slot < program->slot_len ? program->slots[slot] : NULL;
    }
    case PREPARED_PURE_ENTRY_ARGUMENT:
        return node->auxiliary < program->entry_argument_count
            ? program->entry_arguments[node->auxiliary] : NULL;
    default:
        return NULL;
    }
}

/* A register operand held unboxed where its register arm allows: `atom` is
 * its value as an atom when one exists (every immediate operand); a small
 * exact integer or a truth computed here may have none. */
typedef struct {
    Atom *atom;
    union { int64_t integer; double floating; };
    bool is_integer;
    bool is_float;
    bool is_boolean;
    bool boolean;
} PreparedPureScalar;

static bool prepared_pure_scalar_tree_reference_enabled(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *value = getenv("CETTA_PREPARED_PURE_SCALAR_TREE_REFERENCE");
        enabled = value && *value && strcmp(value, "0") != 0;
    }
    return enabled != 0;
}

static inline PreparedPureScalar prepared_pure_scalar_atom(Atom *atom) {
    PreparedPureScalar value = {.atom = atom};
    if (atom && atom->kind == ATOM_GROUNDED) {
        if (atom->ground.gkind == GV_INT) {
            value.is_integer = true;
            value.integer = atom->ground.ival;
        } else if (atom->ground.gkind == GV_FLOAT) {
            value.is_float = true;
            value.floating = atom->ground.fval;
        }
    }
    return value;
}

static bool prepared_pure_scalar_plain(
    const PreparedPureScalar *value, CettaPlainScalar *plain) {
    if (value->is_integer) {
        *plain = (CettaPlainScalar){.kind = CETTA_PLAIN_SCALAR_INT,
            .as.integer = value->integer};
        return true;
    }
    if (value->is_float) {
        *plain = (CettaPlainScalar){.kind = CETTA_PLAIN_SCALAR_FLOAT,
            .as.floating = value->floating};
        return true;
    }
    if (value->is_boolean) {
        *plain = (CettaPlainScalar){.kind = CETTA_PLAIN_SCALAR_BOOL,
            .as.boolean = value->boolean};
        return true;
    }
    return grounded_plain_scalar_from_atom(value->atom, plain);
}

/* Reuse the successful ordinary intrinsic arm. The generated register arm
 * itself still denotes exact integers; a float is never relabelled as one. */
static bool prepared_pure_scalar_float_operation(
    const PreparedPureNode *node, const PreparedPureScalar *left,
    const PreparedPureScalar *right, PreparedPureScalar *out) {
    CettaGsltPreparedPureIntrinsicInstruction instruction;
    if ((!left->is_float && !right->is_float) || !node->atom ||
        node->atom->kind != ATOM_SYMBOL ||
        !cetta_prepared_pure_intrinsic_program(node->atom->sym_id, 2u, &instruction) ||
        instruction != CETTA_GSLT_PREPARED_PURE_INTRINSIC_GROUNDED_DISPATCH)
        return false;
    CettaPlainScalar arguments[2], result;
    if (!prepared_pure_scalar_plain(left, &arguments[0]) ||
        !prepared_pure_scalar_plain(right, &arguments[1]) ||
        !grounded_try_plain_scalar_operation(node->atom, arguments, 2u, &result) ||
        (node->result_kind == CETTA_GSLT_REGISTER_RESULT_BOOLEAN &&
         result.kind != CETTA_PLAIN_SCALAR_BOOL))
        return false;
    if (result.kind == CETTA_PLAIN_SCALAR_FLOAT) {
        out->is_float = true;
        out->floating = result.as.floating;
    } else if (result.kind == CETTA_PLAIN_SCALAR_BOOL) {
        out->is_boolean = true;
        out->boolean = result.as.boolean;
    } else {
        out->is_integer = true;
        out->integer = result.as.integer;
    }
    return true;
}

static Atom *prepared_pure_scalar_leaf(
    const PreparedPureScalar *value, Atom *storage) {
    if (value->atom) return value->atom;
    if (value->is_integer) atom_scalar_leaf_int(storage, value->integer);
    else if (value->is_float) atom_scalar_leaf_float(storage, value->floating);
    /* A computed truth's Atom representation belongs to boolean_value.
     * Leave a representation observation to the boxed dialect boundary. */
    else return NULL;
    return storage;
}

static Atom *prepared_pure_inline_value(
    CettaPreparedPureProgram *program, Arena *arena,
    const PreparedPureNode *node, uint32_t local_base, uint32_t depth,
    uint32_t *budget);

/* Whether prepared_pure_operands_share_type holds of two unboxed operands,
 * decided without the type service: the same structural, literal and
 * intrinsic facts, an unboxed integer standing for a Number.  False leaves
 * the node to its frame, which asks the type service. */
static bool prepared_pure_scalar_operands_share_type(
    const CettaPreparedPureProgram *program, const PreparedPureNode *node,
    const PreparedPureScalar *left, const PreparedPureScalar *right) {
    if (program->total_structural_equality)
        return true;
    CettaGsltRegisterOperandDiscipline discipline;
    if (!cetta_gslt_register_operand_discipline(
            node->instruction, &discipline))
        return false;
    if (discipline !=
            CETTA_GSLT_REGISTER_OPERANDS_TYPED_STRUCTURAL_OPERANDS ||
        (left->atom && right->atom && atom_eq(left->atom, right->atom)))
        return true;
    if (node->undefined_type_operands != 0u) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PREPARED_PURE_UNDEFINED_TYPE_OPERAND);
        return true;
    }
    bool left_number = left->is_integer || left->is_float ||
        (left->atom && left->atom->kind == ATOM_GROUNDED &&
         prepared_pure_numeric_ground_kind(left->atom->ground.gkind));
    bool right_number = right->is_integer || right->is_float ||
        (right->atom && right->atom->kind == ATOM_GROUNDED &&
         prepared_pure_numeric_ground_kind(right->atom->ground.gkind));
    if ((left_number && right_number) ||
        (left->atom && right->atom &&
         prepared_pure_grounded_intrinsic_type_equal(
             left->atom, right->atom))) {
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PREPARED_PURE_INTRINSIC_TYPE_HIT);
        return true;
    }
    return false;
}

static bool prepared_pure_inline_register_scalar(
    CettaPreparedPureProgram *program, Arena *arena,
    const PreparedPureNode *node, uint32_t local_base, uint32_t depth,
    uint32_t *budget, PreparedPureScalar *out);

static PREPARED_PURE_ALWAYS_INLINE bool prepared_pure_scalar_binary(
    CettaPreparedPureProgram *program, const PreparedPureNode *node,
    const PreparedPureScalar *left_value, const PreparedPureScalar *right_value,
    PreparedPureScalar *out);

/* A node's value held unboxed where no step is needed: an immediate or
 * inline value, or a register arm decided on unboxed operands.  False
 * leaves the node to its frame. */
static bool prepared_pure_inline_scalar(
    CettaPreparedPureProgram *program, Arena *arena,
    const PreparedPureNode *node, uint32_t local_base, uint32_t depth,
    uint32_t *budget, PreparedPureScalar *out) {
    *out = (PreparedPureScalar){0};
    Atom *atom = prepared_pure_immediate_value(program, node, local_base);
    if (!atom && node->kind != PREPARED_PURE_REGISTER) {
        atom = prepared_pure_inline_value(
            program, arena, node, local_base, depth, budget);
    }
    if (atom) {
        *out = prepared_pure_scalar_atom(atom);
        return true;
    }
    if (node->kind != PREPARED_PURE_REGISTER || node->child_count != 2u ||
        depth == 0u || *budget == 0u)
        return false;
    return prepared_pure_inline_register_scalar(
        program, arena, node, local_base, depth, budget, out);
}

/* The register arm of prepared_pure_execute_register on unboxed operands,
 * for the cases where it is decided without a boxed value: structural
 * equality of operands known to share a type, and small exact integers
 * without overflow.  Every other case returns false and the node is
 * evaluated on atoms.  Kept out of line so that the immediate operands of
 * prepared_pure_inline_scalar need no frame for these operands. */
static bool PREPARED_PURE_NOINLINE prepared_pure_inline_register_scalar(
    CettaPreparedPureProgram *program, Arena *arena,
    const PreparedPureNode *node, uint32_t local_base, uint32_t depth,
    uint32_t *budget, PreparedPureScalar *out) {
    (*budget)--;
    PreparedPureScalar left;
    PreparedPureScalar right;
    if (!prepared_pure_inline_scalar(
            program, arena,
            &program->nodes[program->children[node->first_child]],
            local_base, depth - 1u, budget, &left) ||
        !prepared_pure_inline_scalar(
            program, arena,
            &program->nodes[program->children[node->first_child + 1u]],
            local_base, depth - 1u, budget, &right))
        return false;
    return prepared_pure_scalar_binary(program, node, &left, &right, out);
}

static PREPARED_PURE_ALWAYS_INLINE bool prepared_pure_scalar_binary(
    CettaPreparedPureProgram *program, const PreparedPureNode *node,
    const PreparedPureScalar *left_value, const PreparedPureScalar *right_value,
    PreparedPureScalar *out) {
    PreparedPureScalar left = *left_value, right = *right_value;
    *out = (PreparedPureScalar){0};
    if (node->instruction == CETTA_GSLT_REGISTER_INSTRUCTION_ATOM_EQUAL) {
        if (prepared_pure_equality_needs_observation(left.atom) ||
            prepared_pure_equality_needs_observation(right.atom))
            return false;
        if (node->result_kind != CETTA_GSLT_REGISTER_RESULT_BOOLEAN ||
            (!program->total_structural_equality &&
             !prepared_pure_scalar_operands_share_type(
                 program, node, &left, &right)))
            return false;
        bool equal;
        if (left.atom && right.atom) {
            /* Two integers are equal by value, as value equality has it. */
            equal = left.atom->kind == ATOM_GROUNDED &&
                    right.atom->kind == ATOM_GROUNDED &&
                    left.atom->ground.gkind == GV_INT &&
                    right.atom->ground.gkind == GV_INT
                ? left.atom->ground.ival == right.atom->ground.ival
                : atom_value_eq(left.atom, right.atom);
        } else if (left.is_integer && right.is_integer) {
            equal = left.integer == right.integer;
        } else {
            Atom left_storage, right_storage;
            Atom *left_value = prepared_pure_scalar_leaf(&left, &left_storage);
            Atom *right_value = prepared_pure_scalar_leaf(&right, &right_storage);
            if (!left_value || !right_value) return false;
            equal = atom_value_eq(left_value, right_value);
        }
        out->is_boolean = true;
        out->boolean = equal;
        return true;
    }
    if (!left.is_integer || !right.is_integer)
        return prepared_pure_scalar_float_operation(node, &left, &right, out);
    CettaGsltRegisterOperandDiscipline discipline;
    if (!cetta_gslt_register_operand_discipline(
            node->instruction, &discipline) ||
        discipline != CETTA_GSLT_REGISTER_OPERANDS_EXACT_INTEGER_OPERANDS)
        return false;
    int64_t integer = 0;
    bool boolean = false;
    bool promote = false;
    CettaGsltRegisterResultKind kind = node->result_kind;
    if (!cetta_gslt_register_execute_small_binary(
            node->instruction, &integer, &boolean,
            left.integer, right.integer, &kind, &promote) ||
        promote || kind != node->result_kind)
        return false;
    if (kind == CETTA_GSLT_REGISTER_RESULT_EXACT_INTEGER) {
        out->is_integer = true;
        out->integer = integer;
        return true;
    }
    if (kind == CETTA_GSLT_REGISTER_RESULT_BOOLEAN) {
        out->is_boolean = true;
        out->boolean = boolean;
        return true;
    }
    return false;
}

/* Evaluate a register, intrinsic or constructor node whose operands are
 * immediate or again such nodes, without frames.  Each operation is the one
 * its frame runs, on the same operand values; NULL leaves the node to its
 * frames, which also report any decline. */
static Atom *prepared_pure_inline_value(
    CettaPreparedPureProgram *program, Arena *arena,
    const PreparedPureNode *node, uint32_t local_base, uint32_t depth,
    uint32_t *budget) {
    Atom *immediate =
        prepared_pure_immediate_value(program, node, local_base);
    if (immediate)
        return immediate;
    if (depth == 0u || *budget == 0u ||
        node->child_count > PREPARED_PURE_INLINE_OPERANDS ||
        (node->kind != PREPARED_PURE_REGISTER &&
         node->kind != PREPARED_PURE_INTRINSIC &&
         node->kind != PREPARED_PURE_BUILD))
        return NULL;
    if (node->kind == PREPARED_PURE_REGISTER) {
        uint32_t scalar_budget = *budget;
        PreparedPureScalar scalar;
        if (prepared_pure_inline_scalar(
                program, arena, node, local_base, depth, &scalar_budget,
                &scalar)) {
            *budget = scalar_budget;
            if (scalar.is_boolean)
                return prepared_pure_boolean_atom(
                    program, arena, scalar.boolean);
            if (scalar.atom)
                return scalar.atom;
            if (scalar.is_float)
                return atom_float(arena, scalar.floating);
            return scalar.is_integer ? atom_int(arena, scalar.integer) : NULL;
        }
    }
    (*budget)--;
    Atom *operands[PREPARED_PURE_INLINE_OPERANDS];
    for (uint32_t i = 0u; i < node->child_count; i++) {
        operands[i] = prepared_pure_inline_value(
            program, arena,
            &program->nodes[program->children[node->first_child + i]],
            local_base, depth - 1u, budget);
        if (!operands[i])
            return NULL;
    }
    if (node->kind == PREPARED_PURE_BUILD) {
        Atom *built = prepared_pure_build_value(
            program, arena, node, operands, node->child_count);
        if (node->auxiliary == PREPARED_PURE_BUILD_DATA_HEAD &&
            !prepared_pure_bound_head_builds_data(program, built))
            return NULL;
        return built;
    }
    if (node->kind == PREPARED_PURE_INTRINSIC) {
        Atom *result = prepared_pure_execute_intrinsic(
            program, arena, node->intrinsic_instruction, node->atom,
            operands, node->child_count);
        return result && !atom_is_error(result) ? result : NULL;
    }
    Atom *result = prepared_pure_execute_register(
        program, arena, node->instruction, node->result_kind,
        node->undefined_type_operands, operands, node->child_count);
    if (!result)
        result = prepared_pure_execute_register_intrinsic(
            program, arena, node->result_kind, node->atom,
            operands, node->child_count);
    return result &&
        !(result->kind == ATOM_EXPR && atom_is_error(result))
        ? result : NULL;
}

typedef enum {
    PREPARED_PURE_TRUTH_UNAVAILABLE = 0,
    PREPARED_PURE_TRUTH_TRUE,
    PREPARED_PURE_TRUTH_FALSE,
    PREPARED_PURE_TRUTH_NOT_BOOLEAN,
} PreparedPureTruth;

/* The truth of a conditional's condition when it can be evaluated in place.
 * UNAVAILABLE schedules the condition's frame; NOT_BOOLEAN is the value the
 * frame would reject. */
static PreparedPureTruth prepared_pure_inline_truth(
    CettaPreparedPureProgram *program, Arena *arena,
    const PreparedPureNode *node, uint32_t local_base) {
    uint32_t budget = PREPARED_PURE_INLINE_NODES;
    PreparedPureScalar condition;
    if (!prepared_pure_inline_scalar(
            program, arena,
            &program->nodes[program->children[node->first_child]],
            local_base, PREPARED_PURE_INLINE_DEPTH, &budget, &condition))
        return PREPARED_PURE_TRUTH_UNAVAILABLE;
    if (condition.is_boolean)
        return condition.boolean
            ? PREPARED_PURE_TRUTH_TRUE : PREPARED_PURE_TRUTH_FALSE;
    if (condition.atom && prepared_pure_is_true(program, condition.atom))
        return PREPARED_PURE_TRUTH_TRUE;
    if (condition.atom &&
        (prepared_pure_is_false(program, condition.atom) ||
         prepared_pure_petta_else_value(condition.atom)))
        return PREPARED_PURE_TRUTH_FALSE;
    return PREPARED_PURE_TRUTH_NOT_BOOLEAN;
}

/* Out of line, so that its callers do not multiply the inlined copies of
 * prepared_pure_inline_value that the children loop relies on. */
static PREPARED_PURE_NOINLINE Atom *prepared_pure_inline_child(
    CettaPreparedPureProgram *program, Arena *arena,
    const PreparedPureNode *node, uint32_t child, uint32_t local_base) {
    uint32_t budget = PREPARED_PURE_INLINE_NODES;
    return prepared_pure_inline_value(
        program, arena,
        &program->nodes[program->children[node->first_child + child]],
        local_base, PREPARED_PURE_INLINE_DEPTH, &budget);
}

/* Out of line, with its value helpers inlined into its loop: the layout the
 * executor's hot loop was measured with. */
static PREPARED_PURE_NOINLINE PreparedPureChildrenState
prepared_pure_finish_children(
    CettaPreparedPureProgram *program, Arena *arena,
    PreparedPureFrame *frame, const PreparedPureNode *node) {
    if (frame->state == 0u) {
        frame->value_base = (uint32_t)program->value_len;
        frame->child_index = 0u;
        frame->state = 1u;
    } else if (frame->child_index < node->child_count) {
        if (program->value_len !=
            (size_t)frame->value_base + frame->child_index + 1u)
            return PREPARED_PURE_CHILDREN_FAILED;
        frame->child_index++;
    }
    uint32_t budget = PREPARED_PURE_INLINE_NODES;
    while (frame->child_index < node->child_count) {
        uint32_t child =
            program->children[node->first_child + frame->child_index];
        Atom *value = prepared_pure_inline_value(
            program, arena, &program->nodes[child], frame->local_base,
            PREPARED_PURE_INLINE_DEPTH, &budget);
        if (!value) {
            if (!prepared_pure_push_frame(program, child, frame->local_base))
                return PREPARED_PURE_CHILDREN_FAILED;
            return PREPARED_PURE_CHILDREN_PENDING;
        }
        if (!prepared_pure_push_value(program, value))
            return PREPARED_PURE_CHILDREN_FAILED;
        frame->child_index++;
    }
    if (node->kind == PREPARED_PURE_CALL &&
        node->call_arguments_are_values) {
        if (node->child_count > 64u)
            return PREPARED_PURE_CHILDREN_FAILED;
        frame->ready_arguments = node->child_count == 64u
            ? UINT64_MAX
            : (UINT64_C(1) << node->child_count) - UINT64_C(1);
    }
    return PREPARED_PURE_CHILDREN_READY;
}

/* Replace a completed equation's tail-continuation spine with the tail call's
 * already-evaluated argument frame.  The nearest waiting call owns that
 * equation activation; selected branches and let bodies are transparent only
 * when the compiler marked their result spine as tail-position. */
static bool prepared_pure_tail_reenter(
    CettaPreparedPureProgram *program, bool *reentered_out) {
    if (reentered_out)
        *reentered_out = false;
    if (!program || !reentered_out || program->frame_len == 0u)
        return false;
    size_t current = program->frame_len - 1u;
    PreparedPureFrame *tail = &program->frames[current];
    if (tail->node >= program->node_len ||
        program->nodes[tail->node].kind != PREPARED_PURE_CALL ||
        !program->nodes[tail->node].tail_position)
        return true;

    size_t owner = current;
    bool found = false;
    while (owner > 0u) {
        owner--;
        PreparedPureFrame *candidate = &program->frames[owner];
        bool is_call = candidate->node == PREPARED_PURE_RUNTIME_NODE;
        if (!is_call && candidate->node < program->node_len)
            is_call = program->nodes[candidate->node].kind ==
                PREPARED_PURE_CALL;
        if (is_call && candidate->state == 2u) {
            found = true;
            break;
        }
    }
    /* A caller that recorded contexts still builds its value into them. */
    if (!found || program->frames[owner].context_count > 0u)
        return true;
    for (size_t i = owner + 1u; i < current; i++) {
        PreparedPureFrame *intermediate = &program->frames[i];
        if (intermediate->node >= program->node_len ||
            !program->nodes[intermediate->node].tail_position)
            return false;
    }

    PreparedPureFrame *caller = &program->frames[owner];
    if (caller->saved_slot_len > program->slot_len ||
        !prepared_pure_memo_defer_tail(program, caller))
        return false;
    PreparedPureFrame next = *tail;
    Atom *next_atom = program->frame_atoms[current];
    program->slot_len = caller->saved_slot_len;
    program->frames[owner] = next;
    program->frame_atoms[owner] = next_atom;
    program->frame_len = owner + 1u;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_CALL_TAIL_REENTRY);
    *reentered_out = true;
    return true;
}

/* The value of a child that a context records or a continued call takes:
 * read directly when it is a literal or a slot, evaluated in place
 * otherwise; NULL when it needs a frame. */
static inline Atom *prepared_pure_context_child(
    CettaPreparedPureProgram *program, Arena *arena,
    const PreparedPureNode *node, uint32_t child, uint32_t local_base) {
    const PreparedPureNode *value_node =
        &program->nodes[program->children[node->first_child + child]];
    switch (value_node->kind) {
    case PREPARED_PURE_LITERAL:
    case PREPARED_PURE_SLOT:
    case PREPARED_PURE_ENTRY_ARGUMENT:
        return prepared_pure_immediate_value(
            program, value_node, local_base);
    default:
        return prepared_pure_inline_child(
            program, arena, node, child, local_base);
    }
}

typedef enum {
    PREPARED_PURE_CONTEXT_NOT_ENTERED = 0,
    PREPARED_PURE_CONTEXT_ENTERED,
    PREPARED_PURE_CONTEXT_FAILED,
} PreparedPureContextEntry;

/* A selected equation whose body builds a value around one call records the
 * constructor as a context and lets the call take the caller's frame.  The
 * constructor's other children and the call's arguments must be values
 * here; otherwise the body runs as usual.  The recorded children stay on the
 * value stack, below the call's arguments, and the equation's locals are
 * released, since nothing reads them after this point. */
static PREPARED_PURE_NOINLINE PreparedPureContextEntry
prepared_pure_enter_context(
    CettaPreparedPureProgram *program, Arena *arena,
    PreparedPureFrame *frame, const PreparedPureEquation *equation,
    uint32_t call_base) {
    const PreparedPureNode *build = &program->nodes[equation->body.root];
    uint32_t hole = equation->context_hole;
    uint32_t call_index = program->children[build->first_child + hole];
    const PreparedPureNode *call = &program->nodes[call_index];
    uint32_t recorded = build->child_count - 1u;
    uint32_t staged_count = recorded + call->child_count;
    Atom *staged[2u * PREPARED_PURE_CONTEXT_MAX_CHILDREN];
    if (call->child_count > PREPARED_PURE_CONTEXT_MAX_CHILDREN ||
        call->child_count > 64u)
        return PREPARED_PURE_CONTEXT_NOT_ENTERED;
    if (equation->first_context_read != PREPARED_PURE_NO_CONTEXT) {
        /* Read in place: literals, and the matched locals at call_base. */
        if (!prepared_pure_reserve(
                (void **)&program->contexts, sizeof(*program->contexts),
                &program->context_cap, program->context_len + 1u) ||
            !prepared_pure_reserve(
                (void **)&program->values, sizeof(*program->values),
                &program->value_cap,
                (size_t)frame->value_base + staged_count))
            return PREPARED_PURE_CONTEXT_FAILED;
        const PreparedPureContextRead *reads =
            &program->context_reads[equation->first_context_read];
        Atom *const *locals = &program->slots[call_base];
        Atom **out = &program->values[frame->value_base];
        for (uint32_t i = 0u; i < staged_count; i++) {
            Atom *value = reads[i].literal
                ? reads[i].literal : locals[reads[i].slot];
            if (!value)
                return PREPARED_PURE_CONTEXT_NOT_ENTERED;
            out[i] = value;
        }
        goto recorded;
    }
    uint32_t written = 0u;
    for (uint32_t i = 0u; i < build->child_count; i++) {
        if (i == hole)
            continue;
        Atom *value = prepared_pure_context_child(
            program, arena, build, i, call_base);
        if (!value)
            return PREPARED_PURE_CONTEXT_NOT_ENTERED;
        staged[written++] = value;
    }
    for (uint32_t i = 0u; i < call->child_count; i++) {
        Atom *value = prepared_pure_context_child(
            program, arena, call, i, call_base);
        if (!value)
            return PREPARED_PURE_CONTEXT_NOT_ENTERED;
        staged[written++] = value;
    }
    if (!prepared_pure_reserve(
            (void **)&program->contexts, sizeof(*program->contexts),
            &program->context_cap, program->context_len + 1u) ||
        !prepared_pure_reserve(
            (void **)&program->values, sizeof(*program->values),
            &program->value_cap,
            (size_t)frame->value_base + staged_count))
        return PREPARED_PURE_CONTEXT_FAILED;
    for (uint32_t i = 0u; i < staged_count; i++)
        program->values[frame->value_base + i] = staged[i];
recorded:
    program->contexts[program->context_len++] = (PreparedPureContext){
        .node = equation->body.root,
        .hole = hole,
    };
    frame->context_count++;
    frame->value_base += recorded;
    program->value_len = (size_t)frame->value_base + call->child_count;
    program->slot_len = frame->saved_slot_len;
    frame->node = call_index;
    frame->child_index = call->child_count;
    frame->ready_arguments = call->call_arguments_are_values
        ? (call->child_count == 64u
               ? UINT64_MAX
               : (UINT64_C(1) << call->child_count) - UINT64_C(1))
        : 0u;
    frame->state = 4u;
    return PREPARED_PURE_CONTEXT_ENTERED;
}

/* A call that answers builds its value into the contexts it recorded, the
 * last recorded first (ContextStackEvaluation.plug), at most
 * PREPARED_PURE_PLUG_BATCH contexts per step of the executor.  Between steps
 * the value built so far stays on the value stack, where the collector finds
 * it, and the executor polls for interrupts as it does between frames.
 * After the last context the call completes as any call does. */
enum { PREPARED_PURE_PLUG_BATCH = 8u, PREPARED_PURE_CONTEXT_RUN = 32u };

static PREPARED_PURE_NOINLINE bool prepared_pure_plug_context_step(
    CettaPreparedPureProgram *program, Arena *arena,
    PreparedPureFrame *frame) {
    if (frame->context_count == 0u ||
        program->value_len != (size_t)frame->value_base + 1u)
        return false;
    Atom *value = program->values[frame->value_base];
    uint32_t base = frame->value_base;
    for (uint32_t step = 0u;
         step < PREPARED_PURE_PLUG_BATCH && frame->context_count > 0u;
         step++) {
        if (program->context_len == 0u)
            return false;
        PreparedPureContext context =
            program->contexts[--program->context_len];
        const PreparedPureNode *build = &program->nodes[context.node];
        uint32_t recorded = build->child_count - 1u;
        if (base < recorded || context.hole >= build->child_count ||
            build->child_count > PREPARED_PURE_CONTEXT_MAX_CHILDREN)
            return false;
        base -= recorded;
        Atom *elements[PREPARED_PURE_CONTEXT_MAX_CHILDREN];
        for (uint32_t i = 0u, read = base; i < build->child_count; i++)
            elements[i] = i == context.hole ? value : program->values[read++];
        value = prepared_pure_build_value(
            program, arena, build, elements, build->child_count);
        if (!value)
            return false;
        program->values[base] = value;
        program->value_len = (size_t)base + 1u;
        frame->value_base = base;
        frame->context_count--;
    }
    if (frame->context_count > 0u)
        return true;
    if (frame->saved_slot_len > program->slot_len ||
        !prepared_pure_memo_complete(program, frame, value))
        return false;
    program->slot_len = frame->saved_slot_len;
    program->frame_len--;
    return true;
}

/* The match of a direct entry that needs registers, out of line so the
 * executor's call path keeps a small frame.  With `key_ops` > 0 the key
 * tested the first argument's head and length, as the equation's first
 * ops do (prepared_pure_equation_position_key): load what they load and
 * run the rest. */
static PREPARED_PURE_NOINLINE PreparedPureMatchState
prepared_pure_direct_match(
    CettaPreparedPureProgram *program,
    const PreparedPureEquation *equation,
    Atom *const *arguments, uint32_t arity, uint64_t ready_arguments,
    uint32_t key_ops, uint32_t key_length, Atom **locals) {
    if (key_ops == 0u) {
        uint32_t demanded_argument = 0u;
        return prepared_pure_match_into(
            program, equation, arguments, arity, ready_arguments,
            &demanded_argument, locals);
    }
    Atom *registers[PREPARED_PURE_MATCH_MAX_REGISTERS];
    for (uint32_t i = 0u; i < arity; i++)
        registers[i] = arguments[i];
    if (key_length > 0u)
        memcpy(&registers[
                   program->match_ops[equation->first_match_op].operand],
               arguments[0]->expr.elems, sizeof(*registers) * key_length);
    return prepared_pure_run_match_ops(
        program, equation, registers, key_ops, locals);
}

typedef enum {
    PREPARED_PURE_DIRECT_FAILED = -1,
    PREPARED_PURE_DIRECT_NOT_APPLICABLE = 0,
    PREPARED_PURE_DIRECT_MATCHED = 1,
} PreparedPureDirectState;

/* A call whose arguments are all values, on a head with one candidate
 * equation for them -- its only equation of that arity, or the one of a
 * keyed group admitting their keys -- matches it straight into the free slots
 * above slot_len, which the entered body owns: selection would try that
 * equation alone and copy the same bindings there.  FAILED is where
 * selection meets no equation, or a match error.  An equation the general
 * matcher decides, through the dialect's pattern views, is selected as
 * usual. */
static PREPARED_PURE_ALWAYS_INLINE PreparedPureDirectState
prepared_pure_direct_entry_arguments(
    CettaPreparedPureProgram *program, uint32_t head_index,
    Atom *const *arguments, uint64_t ready_arguments, uint32_t arity,
    const PreparedPureEquation **equation_out) {
    uint64_t all_arguments = arity >= 64u
        ? UINT64_MAX : (UINT64_C(1) << arity) - UINT64_C(1);
    if ((ready_arguments & all_arguments) != all_arguments)
        return PREPARED_PURE_DIRECT_NOT_APPLICABLE;
    if (!prepared_pure_typed_arguments_accepted(
            program, head_index, arguments, arity))
        return PREPARED_PURE_DIRECT_FAILED;
    const PreparedPureHead *head = &program->heads[head_index];
    uint32_t equation_index = head->first_equation;
    /* The first argument's key the admitted equation tests: its length,
     * and the match ops that test it, which then need not run again. */
    uint32_t key_length = 0u;
    uint32_t key_ops = 0u;
    if (head->equation_count != 1u) {
        if (!head->keyed)
            return PREPARED_PURE_DIRECT_NOT_APPLICABLE;
        const PreparedPureDecisionProgram *decision =
            &program->decisions[head->first_decision];
        if (decision->arity != arity || arity == 0u)
            return PREPARED_PURE_DIRECT_NOT_APPLICABLE;
        const PreparedPureArgumentKey *admitted = NULL;
        PreparedPureKeyLookup lookup = prepared_pure_key_lookup(
            program, decision, arguments, &admitted);
        if (lookup == PREPARED_PURE_KEY_NOT_APPLICABLE)
            return PREPARED_PURE_DIRECT_NOT_APPLICABLE;
        if (lookup == PREPARED_PURE_KEY_NONE)
            return PREPARED_PURE_DIRECT_FAILED;
        equation_index = admitted->equation;
        /* The first argument's key, when tested, is its first ops. */
        if (admitted->symbol != SYMBOL_ID_NONE) {
            key_length = admitted->length;
            key_ops = key_length > 0u ? 2u : 1u;
        }
    }
    if (equation_index >= program->equation_len)
        return PREPARED_PURE_DIRECT_FAILED;
    const PreparedPureEquation *equation =
        &program->equations[equation_index];
    if (equation->arity != arity ||
        (!equation->compiled_match && !equation->variable_arguments) ||
        (key_ops > 0u &&
         (!equation->compiled_match ||
          equation->match_op_count < key_ops)))
        return PREPARED_PURE_DIRECT_NOT_APPLICABLE;
    if (program->slot_len > UINT32_MAX - equation->body.local_count ||
        !prepared_pure_reserve(
            (void **)&program->slots, sizeof(*program->slots),
            &program->slot_cap, program->slot_len + equation->body.local_count))
        return PREPARED_PURE_DIRECT_FAILED;
    cetta_runtime_stats_inc(
        CETTA_RUNTIME_COUNTER_PREPARED_PURE_DECISION_FULL_MATCH);
    Atom **locals = &program->slots[program->slot_len];
    PreparedPureMatchState matched;
    /* The pattern's variables hold the first locals.  The two binding
     * paths below give each of them its value, so only the body's own
     * locals above them start unbound; the full match starts from none. */
    if (key_ops == 0u && equation->variable_arguments &&
        !equation->repeated_variables) {
        const uint32_t *slots =
            &program->argument_slots[equation->first_argument_slot];
        for (uint32_t i = 0u; i < arity; i++)
            locals[slots[i]] = arguments[i];
        for (uint32_t i = equation->pattern_var_count;
             i < equation->body.local_count; i++)
            locals[i] = NULL;
        matched = prepared_pure_count_match(
            PREPARED_PURE_MATCH_MATCHED, PREPARED_PURE_MISMATCH_HEAD);
    } else if (key_ops > 0u && equation->binds_after_key) {
        /* The rest of the match binds registers the key ops loaded: the
         * arguments, and the keyed expression's fields. */
        const PreparedPureMatchOp *op =
            &program->match_ops[equation->first_match_op];
        const PreparedPureMatchOp *end = op + equation->match_op_count;
        Atom *const *fields =
            key_length > 0u ? arguments[0]->expr.elems : NULL;
        uint32_t base = key_length > 0u ? op->operand : 0u;
        for (op += key_ops; op < end; op++)
            locals[op->operand] = op->source < arity
                ? arguments[op->source] : fields[op->source - base];
        for (uint32_t i = equation->pattern_var_count;
             i < equation->body.local_count; i++)
            locals[i] = NULL;
        matched = prepared_pure_count_match(
            PREPARED_PURE_MATCH_MATCHED, PREPARED_PURE_MISMATCH_HEAD);
    } else {
        if (equation->body.local_count > 0u)
            memset(locals, 0, sizeof(*locals) * equation->body.local_count);
        matched = prepared_pure_direct_match(
            program, equation, arguments, arity, ready_arguments,
            key_ops, key_length, locals);
    }
    if (matched != PREPARED_PURE_MATCH_MATCHED ||
        (equation->scalar_guard != PREPARED_PURE_NO_SCALAR_GUARD &&
         prepared_pure_evaluate_scalar_guard(program, equation, locals) !=
             PREPARED_PURE_GUARD_ACCEPTED))
        return PREPARED_PURE_DIRECT_FAILED;
    *equation_out = equation;
    return PREPARED_PURE_DIRECT_MATCHED;
}

static PREPARED_PURE_ALWAYS_INLINE PreparedPureDirectState
prepared_pure_direct_entry(
    CettaPreparedPureProgram *program, uint32_t head_index,
    const PreparedPureFrame *frame, uint32_t arity,
    const PreparedPureEquation **equation_out) {
    return prepared_pure_direct_entry_arguments(
        program, head_index, &program->values[frame->value_base],
        frame->ready_arguments, arity, equation_out);
}

static bool PREPARED_PURE_HOT prepared_pure_resume_call(
    CettaPreparedPureProgram *program, Arena *arena,
    PreparedPureFrame *frame,
    uint32_t head_index, uint32_t arity) {
    if (!program || !arena || !frame || head_index >= program->head_len)
        return false;
    if (frame->state == 2u) {
        if (program->value_len !=
                (size_t)frame->value_base + 1u ||
            frame->saved_slot_len > program->slot_len)
            return false;
        /* State 5: the call's value is being built into its recorded
         * contexts, one per step. */
        if (__builtin_expect(frame->context_count > 0u, 0)) {
            frame->state = 5u;
            return true;
        }
        if (!prepared_pure_memo_complete(
                program, frame,
                program->values[frame->value_base]))
            return false;
        program->slot_len = frame->saved_slot_len;
        program->frame_len--;
        return true;
    }
    if (frame->state == 3u) {
        if (frame->demanded_argument >= arity ||
            frame->demanded_argument >= 64u ||
            program->value_len !=
                (size_t)frame->value_base + arity + 1u)
            return false;
        Atom *value = program->values[--program->value_len];
        CettaLanguageId language = eval_current_language_id
            ? eval_current_language_id() : CETTA_LANGUAGE_HE;
        if ((language == CETTA_LANGUAGE_PETTA
                 ? atom_is_petta_no_result(value)
                 : language != CETTA_LANGUAGE_PRIME && atom_is_empty(value)) ||
            atom_is_error(value))
            return false;
        program->values[
            frame->value_base + frame->demanded_argument] = value;
        frame->ready_arguments |=
            UINT64_C(1) << frame->demanded_argument;
        frame->state = 1u;
    }
    /* State 4 is a call a recorded context continues with: its arguments
     * are staged, as a call in state 1 has them. */
    if (frame->state != 1u && frame->state != 4u) {
        if (frame->state == 5u)
            return prepared_pure_plug_context_step(program, arena, frame);
        return false;
    }
    /* A call that records a context continues with its inner call in the
     * same step, up to PREPARED_PURE_CONTEXT_RUN calls: the executor loop
     * would resume that state-4 frame next, and recording allocates no
     * atom, so the collector has nothing new to see in between. */
    uint32_t continued = 0u;
continue_call:
    if (program->value_len != (size_t)frame->value_base + arity ||
        (program->closed_program && arity > 64u))
        return false;

    /* An eager call demands the first argument that is not yet a value;
     * a call whose arguments are all ready has none to demand. */
    uint64_t all_arguments = arity >= 64u
        ? UINT64_MAX : (UINT64_C(1) << arity) - UINT64_C(1);
    if (program->closed_program &&
        program->call_mode == CETTA_GSLT_PURE_CALL_EAGER &&
        (frame->ready_arguments & all_arguments) != all_arguments) {
        for (uint32_t i = 0u; i < arity; i++) {
            uint64_t bit = UINT64_C(1) << i;
            if ((frame->ready_arguments & bit) != 0u)
                continue;
            Atom *argument = program->values[frame->value_base + i];
            if (!prepared_pure_expression_is_callable(
                    program, argument)) {
                frame->ready_arguments |= bit;
                continue;
            }
            frame->demanded_argument = i;
            frame->state = 3u;
            return prepared_pure_push_runtime_frame(
                program, argument);
        }
    }

    const PreparedPureEquation *equation = NULL;
    PreparedPureDirectState direct = prepared_pure_direct_entry(
        program, head_index, frame, arity, &equation);
    if (direct == PREPARED_PURE_DIRECT_FAILED)
        return false;
    if (direct == PREPARED_PURE_DIRECT_NOT_APPLICABLE) {
        PreparedPureSelection selection = prepared_pure_select_equation(
            program, head_index,
            &program->values[frame->value_base], arity,
            frame->ready_arguments);
        if (selection.state == PREPARED_PURE_SELECT_NEEDS_ARGUMENT) {
            uint32_t argument = selection.demanded_argument;
            if (!program->closed_program || argument >= 64u ||
                argument >= arity)
                return false;
            frame->demanded_argument = argument;
            frame->state = 3u;
            return prepared_pure_push_runtime_frame(
                program, program->values[frame->value_base + argument]);
        }
        equation = selection.equation;
        if (selection.state != PREPARED_PURE_SELECT_SELECTED || !equation ||
            program->slot_len > UINT32_MAX - equation->body.local_count ||
            !prepared_pure_reserve(
                (void **)&program->slots,
                sizeof(*program->slots), &program->slot_cap,
                program->slot_len + equation->body.local_count))
            return false;
        if (equation->body.local_count > 0u)
            memcpy(&program->slots[program->slot_len],
                   program->selected_values,
                   sizeof(*program->slots) * equation->body.local_count);
    }
    frame = &program->frames[program->frame_len - 1u];
    frame->saved_slot_len = (uint32_t)program->slot_len;
    uint32_t call_base = frame->saved_slot_len;
    program->slot_len += equation->body.local_count;
    program->value_len = frame->value_base;
    if (__builtin_expect(
            equation->context_hole != PREPARED_PURE_NO_CONTEXT, 0) &&
        frame->node != PREPARED_PURE_RUNTIME_NODE &&
        frame->memo_index == PREPARED_PURE_NO_MEMO) {
        PreparedPureContextEntry entry = prepared_pure_enter_context(
            program, arena, frame, equation, call_base);
        if (entry == PREPARED_PURE_CONTEXT_ENTERED) {
            const PreparedPureNode *call = &program->nodes[frame->node];
            if (++continued >= PREPARED_PURE_CONTEXT_RUN ||
                call->auxiliary >= program->head_len)
                return true;
            head_index = call->auxiliary;
            arity = call->child_count;
            goto continue_call;
        }
        if (entry == PREPARED_PURE_CONTEXT_FAILED)
            return false;
    }
    frame->state = 2u;
    return prepared_pure_push_frame(
        program, equation->body.root, call_base);
}

/* This is a capability of the compiled value algebra, not a property of
 * the current arguments. In particular, a match test or an evaluated slot
 * must never acquire it merely because its last invocation was ground. */
static bool prepared_pure_open_value_program(
    const CettaPreparedPureProgram *program) {
    if (!program || program->closed_program || program->answer_producer ||
        program->call_mode != CETTA_GSLT_PURE_CALL_EAGER)
        return false;
    for (size_t index = 0u; index < program->node_len; index++) {
        const PreparedPureNode *node = &program->nodes[index];
        switch (node->kind) {
        case PREPARED_PURE_LITERAL:
            if (!node->atom || atom_has_vars(node->atom) ||
                atom_is_error(node->atom) || atom_is_petta_no_result(node->atom))
                return false;
            break;
        case PREPARED_PURE_SLOT:
            if (node->auxiliary != program->accumulator_slot &&
                node->auxiliary != program->item_slot)
                return false;
            break;
        case PREPARED_PURE_BUILD:
            break;
        case PREPARED_PURE_IF:
            if (node->child_count != 3u)
                return false;
            break;
        case PREPARED_PURE_OBSERVE:
            if (node->child_count > 1u ||
                (node->child_count == 0u &&
                 (!node->atom || atom_has_vars(node->atom))) ||
                (node->auxiliary != CETTA_PREPARED_PURE_OBSERVE_IS_VARIABLE &&
                 node->auxiliary != CETTA_PREPARED_PURE_OBSERVE_IS_EXPRESSION &&
                 node->auxiliary != PREPARED_PURE_OBSERVE_ATOM_EXPRESSION))
                return false;
            break;
        default:
            return false;
        }
    }
    return true;
}

static CettaPreparedPureProgram *prepared_pure_program_new(
    Space *space, CettaGsltPureCallMode call_mode,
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
    CettaPreparedPureCompileReport *report) {
    if (!space || !boolean_value || !construct_value ||
        (call_mode != CETTA_GSLT_PURE_CALL_EAGER &&
         call_mode != CETTA_GSLT_PURE_CALL_CALL_BY_NEED))
        return NULL;
    CettaPreparedPureProgram *program = calloc(1u, sizeof(*program));
    if (!program) {
        if (report)
            report->status = CETTA_PREPARED_PURE_COMPILE_RESOURCE_REFUSED;
        return NULL;
    }
    program->references = 1u;
    program->space = space;
    /* Read clock before token via SpaceTheoryAtomicClockGuard. */
    space_theory_atomic_clock_guard_capture(&program->source_theory, space);
    program->equation_projection = space_equation_token(space);
    program->source_atoms = space_read_token(space);
    program->source_atom_count = space_rule_rows64(space);
    program->source_module_dep_epoch =
        atomic_load_explicit(&space->module_dependency_epoch, memory_order_relaxed);
    program->read_heads = program->read_heads_inline;
    program->read_head_cap = 16u;
    program->read_heads_complete = true;
    program->boolean_value = boolean_value;
    if (!prepared_pure_cache_boolean_atoms(program)) {
        cetta_prepared_pure_program_free(program);
        return NULL;
    }
    program->construct_value = construct_value;
    program->constructs_expression = constructs_expression;
    program->opaque_value = opaque_value;
    program->register_view = register_view;
    program->expression_view = expression_view;
    program->pattern_view = pattern_view;
    if (source_view)
        program->source_view = *source_view;
    program->call_mode = call_mode;
    program->total_structural_equality = total_structural_equality;
    program->match_decision_semantics = match_decision_semantics;
    return program;
}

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
    CettaMatchDecisionSemanticIdentity match_decision_semantics) {
    if (!space || !expression || var_id_is_none(accumulator_var) ||
        var_id_is_none(item_var) || var_id_eq(accumulator_var, item_var) ||
        !boolean_value || !construct_value ||
        (call_mode != CETTA_GSLT_PURE_CALL_EAGER &&
         call_mode != CETTA_GSLT_PURE_CALL_CALL_BY_NEED))
        return NULL;
    CettaPreparedPureProgram *program = prepared_pure_program_new(
        space, call_mode, boolean_value, construct_value, constructs_expression,
        opaque_value, register_view, expression_view, pattern_view, source_view,
        total_structural_equality, match_decision_semantics, NULL);
    if (!program)
        return NULL;
    PreparedPureCompileContext context = {0};
    if (!prepared_pure_context_bind(
            &context, accumulator_var, false,
            &program->accumulator_slot) ||
        !prepared_pure_context_bind(
            &context, item_var, false, &program->item_slot) ||
        !prepared_pure_compile_eval(
            program, &context, expression,
            program->source_view.root, 0u, &program->body.root)) {
        prepared_pure_context_release(&context);
        cetta_prepared_pure_program_free(program);
        return NULL;
    }
    program->body.local_count = context.next_slot;
    prepared_pure_context_release(&context);
    if (!prepared_pure_compile_pending_heads(program)) {
        cetta_prepared_pure_program_free(program);
        return NULL;
    }
    program->accepts_open_values = prepared_pure_open_value_program(program);
    prepared_pure_read_heads_finish(program);
    return program;
}

static bool prepared_pure_native_tail_node(
        const CettaPreparedPureProgram *program, uint32_t index,
        bool tail, uint32_t depth) {
    if (index >= program->node_len || depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return false;
    const PreparedPureNode *node = &program->nodes[index];
    if (node->kind == PREPARED_PURE_INTRINSIC &&
        node->intrinsic_instruction ==
            CETTA_GSLT_PREPARED_PURE_INTRINSIC_LIBRARY_VALUE_DISPATCH && !tail)
        return false;
    if (node->first_child > program->child_len ||
        node->child_count > program->child_len - node->first_child)
        return false;
    for (uint32_t child = 0u; child < node->child_count; child++) {
        bool child_tail = tail &&
            ((node->kind == PREPARED_PURE_BIND && child == 1u) ||
             (node->kind == PREPARED_PURE_IF && child > 0u));
        if (!prepared_pure_native_tail_node(program,
                program->children[node->first_child + child], child_tail,
                depth + 1u))
            return false;
    }
    return true;
}

bool cetta_prepared_pure_program_use_native_tail_returns(
        CettaPreparedPureProgram *program) {
    if (!program || program->closed_program || program->answer_producer ||
        program->call_mode != CETTA_GSLT_PURE_CALL_EAGER ||
        program->frame_len || program->slot_len || program->value_len ||
        !prepared_pure_native_tail_node(program, program->body.root, true, 0u))
        return false;
    /* Named callees retain their existing scalar contract. Their native
     * continuations belong to the answer cursor, not this terminal entry. */
    for (size_t index = 0u; index < program->equation_len; index++)
        if (!prepared_pure_native_tail_node(program,
                program->equations[index].body.root, false, 0u))
            return false;
    program->native_tail_returns = program->has_native_calls;
    return true;
}

/* A closed Need entry receives suspended arguments, while a CALL_READY entry
 * receives values already computed by its enclosing machine.  Neither is
 * source syntax to recursively recompile.  Entry nodes preserve that boundary
 * and make admission independent of the depth of the carried representation. */
static bool prepared_pure_compile_entry_arguments(
    CettaPreparedPureProgram *program, Atom *expression,
    PreparedPureNodeKind kind, uint32_t **children_out) {
    if (children_out)
        *children_out = NULL;
    if (!program || !expression || !children_out ||
        expression->kind != ATOM_EXPR || expression->expr.len == 0u ||
        (kind != PREPARED_PURE_ENTRY_ARGUMENT &&
         kind != PREPARED_PURE_EVAL_ENTRY_ARGUMENT) ||
        program->entry_head != SYMBOL_ID_NONE ||
        program->entry_arguments || program->entry_argument_count != 0u)
        return false;

    CettaExprLen arity = expression->expr.len - 1u;
    program->entry_arguments = arity
        ? calloc((size_t)arity, sizeof(*program->entry_arguments))
        : NULL;
    program->entry_argument_count = arity;
    if (arity > 0u && !program->entry_arguments)
        return false;

    uint32_t *children = arity
        ? malloc(sizeof(*children) * (size_t)arity)
        : NULL;
    if (arity > 0u && !children)
        return false;
    for (CettaExprIndex i = 0u; i < arity; i++) {
        if (!prepared_pure_add_node(
                program,
                (PreparedPureNode){
                    .kind = kind,
                    .auxiliary = i,
                },
                NULL, 0u, &children[i])) {
            free(children);
            return false;
        }
        program->entry_arguments[i] = expression->expr.elems[i + 1u];
    }
    *children_out = children;
    return true;
}

static bool prepared_pure_compile_closed_entry_call(
    CettaPreparedPureProgram *program, Atom *expression,
    bool entry_arguments_are_values,
    bool *admitted, uint32_t *root_out) {
    if (admitted)
        *admitted = false;
    if (!program || !expression || !admitted || !root_out ||
        (program->call_mode != CETTA_GSLT_PURE_CALL_CALL_BY_NEED &&
         !entry_arguments_are_values) ||
        expression->kind != ATOM_EXPR || expression->expr.len == 0u ||
        !expression->expr.elems[0] ||
        expression->expr.elems[0]->kind != ATOM_SYMBOL)
        return true;

    CettaPreparedPureSourceRole source_role =
        prepared_pure_source_role(
            program, program->source_view.root);
    if (source_role == CETTA_PREPARED_PURE_SOURCE_VALUE ||
        source_role == CETTA_PREPARED_PURE_SOURCE_DATA)
        return true;
    if (source_role == CETTA_PREPARED_PURE_SOURCE_DYNAMIC_CALL ||
        source_role == CETTA_PREPARED_PURE_SOURCE_DECLINE)
        return false;

    /* A retained control word belongs to the per-expression lowerer, before
     * a dialect projection considers a reusable invocation. Captured operands
     * keep their individual source roles through that lowering. */
    if (cetta_control_operation_is_control_form(prepared_pure_source_computation(
            program, program->source_view.root).control))
        return true;

    /* Entry arguments being values does not make the operator an equation
     * call.  Apply the same dialect interpretation as compile_eval before
     * installing the reusable entry-call instruction.  A projection retains
     * the entry's value/demand discipline; recompiling an already evaluated
     * child as source could execute callable-looking data a second time. */
    if (program->expression_view) {
        CettaPreparedPureExpressionView view = {0};
        CettaPreparedPureExpressionViewState state =
            prepared_pure_describe_expression(program, expression,
                program->source_view.root, &view);
        if (state == CETTA_PREPARED_PURE_EXPRESSION_DATA)
            return true;
        if (state == CETTA_PREPARED_PURE_EXPRESSION_PROJECT) {
            /* An entry value cannot stand for evaluation as code or for
             * dispatch of an application. Compile those boundaries from
             * the expression instead of aliasing an argument register. */
            if (view.projection_mode != CETTA_PREPARED_PURE_PROJECT_SOURCE)
                return true;
            for (CettaExprIndex index = 1u;
                 index < expression->expr.len; index++) {
                if (expression->expr.elems[index] != view.projected)
                    continue;
                uint32_t *children = NULL;
                *admitted = true;
                if (!prepared_pure_compile_entry_arguments(
                        program, expression,
                        entry_arguments_are_values
                            ? PREPARED_PURE_ENTRY_ARGUMENT
                            : PREPARED_PURE_EVAL_ENTRY_ARGUMENT,
                        &children))
                    return false;
                *root_out = children[index - 1u];
                free(children);
                program->entry_head = expression->expr.elems[0]->sym_id;
                return true;
            }
            return prepared_pure_reject(
                program, "dialect projection is not an entry argument",
                expression);
        }
        if (state != CETTA_PREPARED_PURE_EXPRESSION_DEFAULT)
            return prepared_pure_reject(
                program, "dialect-owned entry requires canonical evaluation",
                expression);
    }

    SymbolId head = expression->expr.elems[0]->sym_id;
    CettaExprLen arity = expression->expr.len - 1u;
    CettaControlOperationPlan control = prepared_pure_control_plan(
        program, expression, program->source_view.root);
    if (cetta_control_operation_is_control_form(control)) {
        /* A Need control's operands are invocation data while its scheduling
         * discipline is generated language semantics.  Compile that fixed
         * discipline once and demand only the operands selected at runtime.
         * Bind carries a pattern/environment extension and therefore remains
         * on the ordinary per-expression compiler until it has an equally
         * general parameter representation. */
        if (program->call_mode != CETTA_GSLT_PURE_CALL_CALL_BY_NEED ||
            (control.operation != CETTA_CONTROL_BRANCH &&
             control.operation != CETTA_CONTROL_FORCE &&
             control.operation != CETTA_CONTROL_RETURN_SCOPE))
            return true;

        uint32_t *children = NULL;
        *admitted = true;
        if (!prepared_pure_compile_entry_arguments(
                program, expression,
                PREPARED_PURE_EVAL_ENTRY_ARGUMENT, &children))
            return false;
        bool compiled = false;
        if (control.operation == CETTA_CONTROL_BRANCH &&
            prepared_pure_control_three_places(control, arity)) {
            uint32_t branch[] = {children[control.source],
                children[control.first], children[control.last]};
            compiled = prepared_pure_add_node(
                program,
                (PreparedPureNode){.kind = PREPARED_PURE_IF},
                branch, 3u, root_out);
        } else if ((control.operation == CETTA_CONTROL_FORCE ||
                    control.operation == CETTA_CONTROL_RETURN_SCOPE) &&
                   arity == 1u && control.source == 0u) {
            *root_out = children[control.source];
            compiled = true;
        }
        free(children);
        if (compiled)
            program->entry_head = head;
        return compiled;
    }
    /* Generated value rows are expressions, not equation-defined entry
     * relations.  Let compile_eval lower their concrete occurrences. */
    if (prepared_pure_register_program(
            program, head, arity, NULL, NULL) ||
        cetta_prepared_pure_intrinsic_program(head, arity, NULL)) {
        return true;
    }
    /* Its calls of variable heads are admitted when they run (see
     * prepared_pure_head_index). */
    bool defined = false;
    bool dynamic = false;
    CettaGsltQueryEffect effect = space_query_static_effect_for_head(
        program->space, head, &defined, &dynamic);
    if ((effect != CETTA_GSLT_QUERY_EFFECT_PURE &&
         !(effect == CETTA_GSLT_QUERY_EFFECT_RELATIONAL_QUERY &&
           prepared_pure_owned_source(program, head, arity))) || !defined)
        return true;

    if (!cetta_prepared_pure_call_policy_supported(
            program->space, head, arity))
        return true;
    *admitted = true;
    uint32_t head_index = 0u;
    if (!prepared_pure_head_index_admitted(
            program, head, &head_index))
        return false;
    if (!prepared_pure_head_call_policy(program, head_index, arity))
        return prepared_pure_reject(
            program, "call policy is unsupported", expression);

    uint32_t *children = NULL;
    if (!prepared_pure_compile_entry_arguments(
            program, expression, PREPARED_PURE_ENTRY_ARGUMENT,
            &children))
        return false;
    bool compiled = prepared_pure_add_node(
        program,
        (PreparedPureNode){
            .kind = PREPARED_PURE_CALL,
            .head = head,
            .auxiliary = head_index,
            .call_arguments_are_values = entry_arguments_are_values,
        },
        children, arity, root_out);
    free(children);
    if (compiled)
        program->entry_head = head;
    return compiled;
}

static bool prepared_pure_answer_value_node(
    const CettaPreparedPureProgram *program,
    const PreparedPureEquation *equation, uint32_t node_index,
    uint32_t depth) {
    if (!program || !equation || node_index >= program->node_len ||
        depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return false;
    const PreparedPureNode *node = &program->nodes[node_index];
    if (node->kind == PREPARED_PURE_LITERAL)
        return node->atom != NULL;
    if (node->kind == PREPARED_PURE_SLOT)
        return node->auxiliary < equation->body.local_count;
    /* As in prepared_pure_value_tree: a build whose head is bound at run time
     * is a call unless that head's value is data, so it is no answer value. */
    if (node->kind != PREPARED_PURE_BUILD ||
        node->auxiliary == PREPARED_PURE_BUILD_DATA_HEAD ||
        node->first_child > program->child_len ||
        node->child_count > program->child_len - node->first_child)
        return false;
    for (uint32_t index = 0u; index < node->child_count; index++) {
        if (!prepared_pure_answer_value_node(
                program, equation,
                program->children[node->first_child + index],
                depth + 1u))
            return false;
    }
    return true;
}

/* A node whose evaluation cannot choose: it holds no choice zero and calls
 * only deterministic heads. */
/* Whether a node can produce more than one answer: a zero, a call to a
 * head that is not deterministic, or such a node below it. */
static bool prepared_pure_node_chooses(
    const CettaPreparedPureProgram *program, uint32_t node_index,
    uint32_t depth) {
    if (!program || node_index >= program->node_len ||
        depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return true;
    const PreparedPureNode *node = &program->nodes[node_index];
    /* After native entry, each remaining operation needs an exact ready
     * invocation boundary. Keep its already-computed operands in slots. */
    if (program->has_native_calls && program->answer_producer &&
        node->kind != PREPARED_PURE_LITERAL && node->kind != PREPARED_PURE_SLOT &&
        node->kind != PREPARED_PURE_ENTRY_ARGUMENT && node->kind != PREPARED_PURE_BUILD)
        return true;
    if (node->kind == PREPARED_PURE_ZERO)
        return true;
    if (node->kind == PREPARED_PURE_INTRINSIC &&
        node->intrinsic_instruction ==
            CETTA_GSLT_PREPARED_PURE_INTRINSIC_LIBRARY_VALUE_DISPATCH)
        return true;
    if (node->kind == PREPARED_PURE_CALL &&
        (node->auxiliary >= program->head_len ||
         !program->heads[node->auxiliary].deterministic))
        return true;
    if (node->first_child > program->child_len ||
        node->child_count > program->child_len - node->first_child)
        return true;
    for (uint32_t index = 0u; index < node->child_count; index++) {
        if (prepared_pure_node_chooses(
                program, program->children[node->first_child + index],
                depth + 1u))
            return true;
    }
    return false;
}

/* One equation tree's part of the classification: whether it can choose
 * by itself (a zero, a call outside the program, a malformed or too deep
 * node), and the heads it calls, appended to `calls`. */
typedef struct {
    size_t *items;
    size_t len;
    size_t cap;
    bool failed;
} PreparedPureCalls;

static bool prepared_pure_tree_chooses_locally(
    const CettaPreparedPureProgram *program, uint32_t node_index,
    uint32_t depth, PreparedPureCalls *calls) {
    if (!program || node_index >= program->node_len ||
        depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return true;
    const PreparedPureNode *node = &program->nodes[node_index];
    if (node->kind == PREPARED_PURE_ZERO)
        return true;
    if (node->kind == PREPARED_PURE_INTRINSIC &&
        node->intrinsic_instruction ==
            CETTA_GSLT_PREPARED_PURE_INTRINSIC_LIBRARY_VALUE_DISPATCH)
        return true;
    if (node->kind == PREPARED_PURE_CALL) {
        if (node->auxiliary >= program->head_len)
            return true;
        if (calls->len == calls->cap) {
            size_t cap = calls->cap ? calls->cap * 2u : 16u;
            size_t *items = realloc(calls->items, cap * sizeof(*items));
            if (!items) {
                calls->failed = true;
                return true;
            }
            calls->items = items;
            calls->cap = cap;
        }
        calls->items[calls->len++] = node->auxiliary;
    }
    if (node->first_child > program->child_len ||
        node->child_count > program->child_len - node->first_child)
        return true;
    for (uint32_t index = 0u; index < node->child_count; index++) {
        if (prepared_pure_tree_chooses_locally(
                program, program->children[node->first_child + index],
                depth + 1u, calls))
            return true;
    }
    return false;
}

/* The greatest fixed point (fixpoint.h): a head is deterministic when weak-
 * head matching makes it determinate, no equation body can choose by
 * itself, and every head its bodies call is deterministic.  Should the
 * graph not fit in memory, no head is. */
static void prepared_pure_classify_deterministic_heads(
    CettaPreparedPureProgram *program) {
    size_t heads = program->head_len;
    size_t *first = malloc((heads + 1u) * sizeof(*first));
    bool *admitted = malloc((heads ? heads : 1u) * sizeof(*admitted));
    PreparedPureCalls calls = {0};
    bool ok = first && admitted;
    for (uint32_t index = 0u; ok && index < heads; index++) {
        PreparedPureHead *head = &program->heads[index];
        first[index] = calls.len;
        admitted[index] = head->compiled &&
            prepared_pure_head_is_whnf_determinate(program, head);
        head->unique_match = admitted[index];
        for (uint32_t offset = 0u;
             admitted[index] && offset < head->equation_count; offset++) {
            const PreparedPureEquation *equation =
                &program->equations[head->first_equation + offset];
            if (prepared_pure_tree_chooses_locally(
                    program, equation->body.root, 0u, &calls))
                admitted[index] = false;
        }
        ok = !calls.failed;
    }
    if (ok) {
        first[heads] = calls.len;
        CettaFixpointGraph graph = {heads, first, calls.items};
        ok = cetta_fixpoint_greatest(&graph, admitted);
    }
    for (uint32_t index = 0u; index < heads; index++)
        program->heads[index].deterministic = ok && admitted[index];
    free(first);
    free(admitted);
    free(calls.items);
}

/* A value tree evaluates to itself: literals and locals under constructors,
 * with no computation to order. A build whose head is bound at run time is
 * not a constructor: it is a call unless that head's value is data. */
static bool prepared_pure_value_tree(
    const CettaPreparedPureProgram *program, uint32_t node_index,
    uint32_t depth) {
    if (!program || node_index >= program->node_len ||
        depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return false;
    const PreparedPureNode *node = &program->nodes[node_index];
    if (node->kind == PREPARED_PURE_LITERAL)
        return node->atom != NULL;
    if (node->kind == PREPARED_PURE_SLOT)
        return true;
    if (node->kind != PREPARED_PURE_BUILD ||
        node->auxiliary == PREPARED_PURE_BUILD_DATA_HEAD ||
        node->first_child > program->child_len ||
        node->child_count > program->child_len - node->first_child)
        return false;
    for (uint32_t index = 0u; index < node->child_count; index++) {
        if (!prepared_pure_value_tree(
                program, program->children[node->first_child + index],
                depth + 1u))
            return false;
    }
    return true;
}

/* One enclosing construct of the node being lowered: its copy, the child
 * position the node occupies, and the operands already lowered before it. */
typedef struct {
    PreparedPureNode node;
    uint32_t hole;
    const uint32_t *before;
    const void *source;
} PreparedPureZipperFrame;

typedef struct {
    CettaPreparedPureProgram *program;
    uint32_t next_slot;
    PreparedPureZipperFrame *zipper;
    size_t zipper_len;
    size_t zipper_cap;
} PreparedPureLowering;

static bool prepared_pure_zipper_push(
    PreparedPureLowering *lowering, const PreparedPureNode *node,
    uint32_t hole, const uint32_t *before) {
    if (!prepared_pure_reserve(
            (void **)&lowering->zipper, sizeof(*lowering->zipper),
            &lowering->zipper_cap, lowering->zipper_len + 1u))
        return false;
    lowering->zipper[lowering->zipper_len++] = (PreparedPureZipperFrame){
        .node = *node, .hole = hole, .before = before,
        .source = lowering->program->compiling_source,
    };
    return true;
}

static void prepared_pure_zipper_pop(PreparedPureLowering *lowering) {
    if (lowering->zipper_len > 0u)
        lowering->zipper_len--;
}

/* The rest of the body once a call's answer is in `slot`: rebuild each
 * enclosing construct around the hole, innermost first.  Operands lowered
 * before the hole are the nodes that read their values; later children are
 * the source nodes still to run. */
static uint32_t prepared_pure_resume_template(
    PreparedPureLowering *lowering, uint32_t slot) {
    CettaPreparedPureProgram *program = lowering->program;
    uint32_t current = 0u;
    if (!prepared_pure_add_node(
            program,
            (PreparedPureNode){.kind = PREPARED_PURE_SLOT, .auxiliary = slot},
            NULL, 0u, &current))
        return PREPARED_PURE_NO_TEMPLATE;
    for (size_t index = lowering->zipper_len; index-- > 0u;) {
        const PreparedPureZipperFrame *frame = &lowering->zipper[index];
        uint32_t count = frame->node.child_count;
        if (frame->hole >= count ||
            frame->node.first_child > program->child_len ||
            count > program->child_len - frame->node.first_child)
            return PREPARED_PURE_NO_TEMPLATE;
        uint32_t *children = malloc(sizeof(*children) * count);
        if (!children)
            return PREPARED_PURE_NO_TEMPLATE;
        for (uint32_t child = 0u; child < count; child++) {
            if (child == frame->hole)
                children[child] = current;
            else if (child < frame->hole && frame->before)
                children[child] = frame->before[child];
            else
                children[child] =
                    program->children[frame->node.first_child + child];
        }
        const void *saved_source = program->compiling_source;
        program->compiling_source = frame->source;
        bool ok = prepared_pure_add_node(
            program, frame->node, children, count, &current);
        program->compiling_source = saved_source;
        free(children);
        if (!ok)
            return PREPARED_PURE_NO_TEMPLATE;
    }
    return current;
}

static bool prepared_pure_emit_step(
    PreparedPureLowering *lowering, PreparedPureStep step,
    uint32_t *index_out) {
    CettaPreparedPureProgram *program = lowering->program;
    if (program->step_len >= UINT32_MAX ||
        !prepared_pure_reserve(
            (void **)&program->steps, sizeof(*program->steps),
            &program->step_cap, program->step_len + 1u))
        return false;
    if (index_out)
        *index_out = (uint32_t)program->step_len;
    program->steps[program->step_len++] = step;
    return true;
}

static bool prepared_pure_lower_node(
    PreparedPureLowering *lowering, uint32_t node_index, bool tail,
    uint32_t destination, uint32_t depth);

/* The slot holding a child's value once its steps have run. */
static bool prepared_pure_lower_to_slot(
    PreparedPureLowering *lowering, uint32_t child, uint32_t depth,
    uint32_t *slot_out) {
    CettaPreparedPureProgram *program = lowering->program;
    if (child < program->node_len &&
        program->nodes[child].kind == PREPARED_PURE_SLOT) {
        *slot_out = program->nodes[child].auxiliary;
        return true;
    }
    if (lowering->next_slot >= PREPARED_PURE_MAX_SLOTS)
        return false;
    uint32_t temporary = lowering->next_slot++;
    if (!prepared_pure_lower_node(
            lowering, child, false, temporary, depth + 1u))
        return false;
    *slot_out = temporary;
    return true;
}

/* A node standing for a child once its steps have run: a value tree stays
 * in place, since it has no evaluation to order; anything else becomes a
 * read of the temporary its steps fill. */
static bool prepared_pure_lower_operand(
    PreparedPureLowering *lowering, uint32_t child, uint32_t depth,
    uint32_t *node_out) {
    CettaPreparedPureProgram *program = lowering->program;
    if (prepared_pure_value_tree(program, child, 0u)) {
        *node_out = child;
        return true;
    }
    uint32_t slot = 0u;
    return prepared_pure_lower_to_slot(lowering, child, depth, &slot) &&
        prepared_pure_add_node(
            program,
            (PreparedPureNode){.kind = PREPARED_PURE_SLOT, .auxiliary = slot},
            NULL, 0u, node_out);
}

static bool prepared_pure_lower_operands(
    PreparedPureLowering *lowering, const PreparedPureNode *node,
    uint32_t depth, uint32_t **operands_out) {
    CettaPreparedPureProgram *program = lowering->program;
    uint32_t count = node->child_count;
    uint32_t first = node->first_child;
    uint32_t *operands = malloc(sizeof(*operands) * (count ? count : 1u));
    if (!operands)
        return false;
    for (uint32_t index = 0u; index < count; index++) {
        bool ok = prepared_pure_zipper_push(lowering, node, index, operands) &&
            prepared_pure_lower_operand(
                lowering, program->children[first + index], depth,
                &operands[index]);
        prepared_pure_zipper_pop(lowering);
        if (!ok) {
            free(operands);
            return false;
        }
    }
    *operands_out = operands;
    return true;
}

/* Whether an if's then branch binds the pattern its condition tests, to
 * the value the test reads: the test and the bind are then one match.
 * `*body_out` is the bind's body. */
static bool prepared_pure_test_binds(
    const CettaPreparedPureProgram *program,
    const PreparedPureNode *condition, uint32_t then_node,
    uint32_t *body_out) {
    if ((condition->auxiliary & PREPARED_PURE_OBSERVE_PATTERN_TEST) == 0u ||
        condition->child_count != 1u ||
        condition->first_child >= program->child_len ||
        then_node >= program->node_len)
        return false;
    uint32_t tested =
        condition->auxiliary & ~PREPARED_PURE_OBSERVE_PATTERN_TEST;
    const PreparedPureNode *then = &program->nodes[then_node];
    if (tested >= program->bind_pattern_len ||
        then->kind != PREPARED_PURE_BIND || then->child_count != 2u ||
        then->auxiliary >= program->bind_pattern_len ||
        then->first_child > program->child_len ||
        2u > program->child_len - then->first_child ||
        program->children[then->first_child] !=
            program->children[condition->first_child] ||
        program->bind_patterns[then->auxiliary].pattern !=
            program->bind_patterns[tested].pattern)
        return false;
    *body_out = program->children[then->first_child + 1u];
    return true;
}
/* Lower one node of an answer producer's body into steps, in the order the
 * executor evaluates it: operands left to right, a condition before its
 * selected branch, a bound expression before its pattern and body.  A node
 * that cannot choose stays one executor step.  In tail position the node's
 * answers are the body's; otherwise its value lands in `destination`. */
static bool prepared_pure_lower_node_in_source(
    PreparedPureLowering *lowering, uint32_t node_index, bool tail,
    uint32_t destination, uint32_t depth);

static bool prepared_pure_lower_node(
    PreparedPureLowering *lowering, uint32_t node_index, bool tail,
    uint32_t destination, uint32_t depth) {
    CettaPreparedPureProgram *program = lowering->program;
    if (!program)
        return false;
    if (!program->answer_producer || !program->source_view.project_source)
        return prepared_pure_lower_node_in_source(lowering, node_index, tail, destination, depth);
    const void *saved = program->compiling_source;
    program->compiling_source = program->node_sources && node_index < program->node_len
        ? program->node_sources[node_index] : NULL;
    bool ok = prepared_pure_lower_node_in_source(lowering, node_index, tail, destination, depth);
    program->compiling_source = saved;
    return ok;
}

static bool prepared_pure_lower_node_in_source(
    PreparedPureLowering *lowering, uint32_t node_index, bool tail,
    uint32_t destination, uint32_t depth) {
    CettaPreparedPureProgram *program = lowering->program;
    if (node_index >= program->node_len ||
        depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return false;
    if (!prepared_pure_node_chooses(program, node_index, 0u))
        return prepared_pure_emit_step(
            lowering,
            (PreparedPureStep){
                .kind = tail ? PREPARED_PURE_STEP_RETURN
                             : PREPARED_PURE_STEP_EVAL,
                .value_tree =
                    prepared_pure_value_tree(program, node_index, 0u),
                .node = node_index,
                .slot = destination,
            },
            NULL);
    /* Nodes are appended below; work from a copy. */
    PreparedPureNode node = program->nodes[node_index];
    if (node.first_child > program->child_len ||
        node.child_count > program->child_len - node.first_child)
        return false;
    const uint32_t *children = &program->children[node.first_child];
    switch (node.kind) {
    case PREPARED_PURE_ZERO:
        return prepared_pure_emit_step(
            lowering, (PreparedPureStep){.kind = PREPARED_PURE_STEP_FAIL},
            NULL);
    case PREPARED_PURE_IF: {
        if (node.child_count != 3u)
            return false;
        uint32_t then_node = children[1];
        uint32_t else_node = children[2];
        uint32_t condition = 0u;
        uint32_t branch = 0u;
        uint32_t join = 0u;
        uint32_t condition_node = children[0];
        uint32_t bind_body = 0u;
        uint32_t bind_pattern = 0u;
        bool match_branch = condition_node < program->node_len &&
            program->nodes[condition_node].kind == PREPARED_PURE_OBSERVE &&
            prepared_pure_test_binds(program, &program->nodes[condition_node],
                                     then_node, &bind_body);
        /* No call may enter while preparing the tested value. Its binding
         * is installed before the selected body; a mismatch leaves the
         * original locals for the next arm. */
        if (match_branch) {
            bind_pattern = program->nodes[then_node].auxiliary;
            const PreparedPureNode *test = &program->nodes[condition_node];
            condition_node = program->children[test->first_child];
            match_branch = prepared_pure_value_tree(program, condition_node, 0u);
            if (match_branch)
                then_node = bind_body;
            else
                condition_node = children[0];
        }
        bool lowered_condition =
            prepared_pure_zipper_push(lowering, &node, 0u, NULL) &&
            prepared_pure_lower_to_slot(
                lowering, condition_node, depth, &condition);
        prepared_pure_zipper_pop(lowering);
        if (!lowered_condition ||
            !prepared_pure_emit_step(
                lowering,
                (PreparedPureStep){
                    .kind = match_branch ? PREPARED_PURE_STEP_MATCH_ELSE
                                         : PREPARED_PURE_STEP_BRANCH,
                    .slot = condition, .auxiliary = bind_pattern},
                &branch) ||
            !prepared_pure_lower_node(
                lowering, then_node, tail, destination, depth + 1u) ||
            (!tail &&
             !prepared_pure_emit_step(
                 lowering,
                 (PreparedPureStep){.kind = PREPARED_PURE_STEP_JUMP},
                 &join)))
            return false;
        program->steps[branch].target = (uint32_t)program->step_len;
        if (!prepared_pure_lower_node(
                lowering, else_node, tail, destination, depth + 1u))
            return false;
        if (!tail)
            program->steps[join].target = (uint32_t)program->step_len;
        return true;
    }
    case PREPARED_PURE_BIND: {
        if (node.child_count != 2u)
            return false;
        uint32_t body = children[1];
        uint32_t bound = 0u;
        bool lowered_bound =
            prepared_pure_zipper_push(lowering, &node, 0u, NULL) &&
            prepared_pure_lower_to_slot(
                lowering, children[0], depth, &bound);
        prepared_pure_zipper_pop(lowering);
        return lowered_bound &&
            prepared_pure_emit_step(
                lowering,
                (PreparedPureStep){
                    .kind = PREPARED_PURE_STEP_MATCH,
                    .slot = bound,
                    .auxiliary = node.auxiliary,
                },
                NULL) &&
            prepared_pure_lower_node(
                lowering, body, tail, destination, depth + 1u);
    }
    case PREPARED_PURE_CALL:
        if (node.auxiliary >= program->head_len)
            return false;
        if (program->has_native_calls || !program->heads[node.auxiliary].deterministic) {
            uint32_t *operands = NULL;
            if (!prepared_pure_lower_operands(
                    lowering, &node, depth, &operands))
                return false;
            bool ok = program->step_argument_len <=
                    UINT32_MAX - node.child_count &&
                prepared_pure_reserve(
                    (void **)&program->step_arguments,
                    sizeof(*program->step_arguments),
                    &program->step_argument_cap,
                    program->step_argument_len + node.child_count);
            uint32_t first_argument = (uint32_t)program->step_argument_len;
            if (ok) {
                if (node.child_count > 0u)
                    memcpy(&program->step_arguments[first_argument],
                           operands,
                           sizeof(*operands) * node.child_count);
                program->step_argument_len += node.child_count;
            }
            free(operands);
            uint32_t resume_template = ok && !tail
                ? prepared_pure_resume_template(lowering, destination)
                : PREPARED_PURE_NO_TEMPLATE;
            return ok && prepared_pure_emit_step(
                lowering,
                (PreparedPureStep){
                    .kind = tail ? PREPARED_PURE_STEP_TAIL
                                 : PREPARED_PURE_STEP_CALL,
                    .slot = destination,
                    .auxiliary = node.auxiliary,
                    .first_argument = first_argument,
                    .arity = node.child_count,
                    .resume_template = resume_template,
                },
                NULL);
        }
        /* fall through: only the operands choose */
    case PREPARED_PURE_BUILD:
    case PREPARED_PURE_REGISTER:
    case PREPARED_PURE_INTRINSIC:
    case PREPARED_PURE_OBSERVE: {
        uint32_t *operands = NULL;
        uint32_t lowered = 0u;
        if (!prepared_pure_lower_operands(
                lowering, &node, depth, &operands))
            return false;
        bool ok = prepared_pure_add_node(
            program, node, operands, node.child_count, &lowered);
        free(operands);
        bool native = node.kind == PREPARED_PURE_INTRINSIC &&
            node.intrinsic_instruction ==
                CETTA_GSLT_PREPARED_PURE_INTRINSIC_LIBRARY_VALUE_DISPATCH;
        uint32_t resume_template = ok && native && !tail
            ? prepared_pure_resume_template(lowering, destination)
            : PREPARED_PURE_NO_TEMPLATE;
        return ok && prepared_pure_emit_step(
            lowering,
            (PreparedPureStep){
                .kind = native ? PREPARED_PURE_STEP_NATIVE
                    : tail ? PREPARED_PURE_STEP_RETURN : PREPARED_PURE_STEP_EVAL,
                .value_tree = prepared_pure_value_tree(program, lowered, 0u),
                .node = lowered,
                .slot = destination,
                .auxiliary = tail,
                .resume_template = resume_template,
            },
            NULL);
    }
    default:
        return prepared_pure_reject(
            program, "node kind has no step lowering", node.atom);
    }
}

static bool prepared_pure_equation_tail_only(
    const CettaPreparedPureProgram *program,
    const PreparedPureEquation *equation) {
    if (prepared_pure_answer_value_node(
            program, equation, equation->body.root, 0u))
        return true;
    const PreparedPureNode *root = &program->nodes[equation->body.root];
    if (root->kind != PREPARED_PURE_CALL || !root->tail_position ||
        root->auxiliary >= program->head_len ||
        root->first_child > program->child_len ||
        root->child_count > program->child_len - root->first_child)
        return false;
    for (uint32_t child = 0u; child < root->child_count; child++) {
        if (!prepared_pure_answer_value_node(
                program, equation,
                program->children[root->first_child + child], 0u))
            return false;
    }
    return true;
}

/* This is an answer-effect capability check, not a second evaluator.  An
 * equation whose body is a value tree, or a last call over value trees,
 * answers directly.  Every other body is lowered to a step program whose
 * deterministic regions stay executor evaluations; a failed lowering leaves
 * the canonical evaluator authoritative. */
static bool prepared_pure_lower_body(
        CettaPreparedPureProgram *program, PreparedPureBody *body) {
    PreparedPureLowering lowering = {
        .program = program,
        .next_slot = body->local_count,
    };
    size_t first_step = program->step_len;
    bool lowered = first_step <= UINT32_MAX &&
        prepared_pure_lower_node(&lowering, body->root, true, 0u, 0u);
    free(lowering.zipper);
    if (!lowered)
        return prepared_pure_reject(
            program, "answer body has no step lowering", NULL);
    body->first_step = (uint32_t)first_step;
    body->step_count = (uint32_t)(program->step_len - first_step);
    body->frame_slot_count = lowering.next_slot;
    program->continuation_steps = true;
    return true;
}

/* Project the normalized reading before execution can mutate declarations.
 * Children precede their parents. The adapter preserves source occurrences,
 * while introduced value ports have no executable head to rediscover. */
static __attribute__((cold, noinline)) bool prepared_pure_project_sources(CettaPreparedPureProgram *program) {
    if (!program->node_sources)
        return true;
    CettaPreparedPureSourceProjection projection = {
        .role = CETTA_PREPARED_PURE_SOURCE_VALUE,
        .computation.control = CETTA_CONTROL_RETURN_VALUE_PLAN,
    };
    const void *value = program->source_view.project_source(
        program->source_view.context, &projection);
    if (!value)
        return false;
    const void **children = NULL;
    size_t capacity = 0u;
    bool ok = true;
    for (; ok && program->projected_sources < program->node_len; program->projected_sources++) {
        size_t index = program->projected_sources;
        const PreparedPureNode *node = &program->nodes[index];
        const void *source = program->node_sources[index];
        projection = (CettaPreparedPureSourceProjection){
            .source = source, .role = CETTA_PREPARED_PURE_SOURCE_CALL,
        };
        uint32_t count = node->child_count, offset = 0u;
        SymbolId head = SYMBOL_ID_NONE;
        switch (node->kind) {
        case PREPARED_PURE_LITERAL:
        case PREPARED_PURE_SLOT:
            projection.role = CETTA_PREPARED_PURE_SOURCE_VALUE;
            projection.computation.control = CETTA_CONTROL_RETURN_VALUE_PLAN;
            count = 0u;
            break;
        case PREPARED_PURE_BUILD:
            projection.role = node->auxiliary == PREPARED_PURE_BUILD_DATA_HEAD
                ? CETTA_PREPARED_PURE_SOURCE_DYNAMIC_CALL : CETTA_PREPARED_PURE_SOURCE_DATA;
            projection.computation.control = node->auxiliary == PREPARED_PURE_BUILD_DATA_HEAD
                ? CETTA_CONTROL_INVOKE_PLAN : CETTA_CONTROL_CONSTRUCT_PLAN;
            break;
        case PREPARED_PURE_CALL:
            projection.relation_head_admitted = true;
            head = node->head;
            offset = 1u;
            projection.computation.control = CETTA_CONTROL_INVOKE_PLAN;
            break;
        case PREPARED_PURE_REGISTER:
        case PREPARED_PURE_INTRINSIC:
            head = node->head;
            offset = 1u;
            projection.computation.control = CETTA_CONTROL_INVOKE_PLAN;
            cetta_invocation_plan_decode(head, count, &projection.computation.invocation, &g_builtin_syms);
            break;
        case PREPARED_PURE_BIND:
            if (count != 2u) { ok = false; break; }
            head = symbol_intern_cstr(g_symbols, "let");
            offset = 2u;
            cetta_control_operation_decode(head, 3u, &projection.computation.control, &g_builtin_syms);
            break;
        case PREPARED_PURE_IF:
            if (count != 3u) { ok = false; break; }
            head = symbol_intern_cstr(g_symbols, "if");
            offset = 1u;
            cetta_control_operation_decode(head, 3u, &projection.computation.control, &g_builtin_syms);
            break;
        case PREPARED_PURE_ZERO:
            head = symbol_intern_cstr(g_symbols, "empty");
            offset = 1u;
            count = 0u;
            cetta_control_operation_decode(head, 0u, &projection.computation.control, &g_builtin_syms);
            break;
        default:
            program->node_sources[index] = NULL;
            continue;
        }
        if (!ok || count > UINT32_MAX - offset ||
            !prepared_pure_reserve((void **)&children, sizeof(*children), &capacity, count + offset)) {
            ok = false;
            break;
        }
        for (uint32_t child = 0u; child < offset; child++)
            children[child] = value;
        bool readable = !offset || head != SYMBOL_ID_NONE;
        if (count && (node->first_child > program->child_len ||
            count > program->child_len - node->first_child)) { ok = false; break; }
        for (uint32_t child = 0u; child < count; child++) {
            uint32_t prior = program->children[node->first_child + child];
            children[offset + child] = prior < index ? program->node_sources[prior] : NULL;
            readable &= children[offset + child] != NULL;
        }
        projection.children = children;
        projection.child_count = count + offset;
        program->node_sources[index] = readable ? program->source_view.project_source(
            program->source_view.context, &projection) : NULL;
    }
    free(children);
    program->caller_plans_complete = ok;
    for (size_t index = 0u; ok && index < program->step_len; index++) {
        uint32_t resume = program->steps[index].resume_template;
        if ((program->steps[index].kind == PREPARED_PURE_STEP_CALL ||
             program->steps[index].kind == PREPARED_PURE_STEP_NATIVE) &&
            resume != PREPARED_PURE_NO_TEMPLATE &&
            (resume >= program->projected_sources || !program->node_sources[resume]))
            program->caller_plans_complete = false;
    }
    return ok && program->caller_plans_complete;
}

static bool prepared_pure_lower_answer_producer(
    CettaPreparedPureProgram *program) {
    if (!program || !program->answer_producer ||
        !program->closed_program ||
        program->call_mode != CETTA_GSLT_PURE_CALL_EAGER ||
        program->body.root >= program->node_len ||
        program->entry_argument_count > 64u)
        return false;
    const PreparedPureNode *entry = &program->nodes[program->body.root];
    if (entry->kind != PREPARED_PURE_CALL ||
        entry->head != program->entry_head ||
        entry->auxiliary >= program->head_len ||
        entry->child_count != program->entry_argument_count)
        return prepared_pure_reject(
            program, "answer producer entry is not a closed call", NULL);
    for (uint32_t head_index = 0u;
         head_index < program->head_len; head_index++) {
        const PreparedPureHead *head = &program->heads[head_index];
        if (!head->compiled || head->equation_count == 0u ||
            head->first_equation > program->equation_len ||
            head->equation_count >
                program->equation_len - head->first_equation)
            return prepared_pure_reject(
                program, "answer producer reaches an uncompiled head",
                NULL);
    }
    prepared_pure_classify_deterministic_heads(program);
    for (size_t index = 0u; index < program->equation_len; index++) {
        PreparedPureEquation *equation = &program->equations[index];
        if (equation->arity > 64u ||
            equation->body.root >= program->node_len)
            return false;
        equation->body.tail_only = !program->has_native_calls &&
            prepared_pure_equation_tail_only(program, equation);
        if (equation->body.tail_only)
            continue;
        if (!prepared_pure_lower_body(program, &equation->body))
            return false;
    }
    return prepared_pure_project_sources(program);
}

bool cetta_prepared_pure_constructs_expression_always(
    const Atom *head, CettaExprLen length) {
    (void)head;
    (void)length;
    return true;
}

/* Whether the dialect's constructor builds an ordinary expression for every
 * value of `length` elements headed by `head`. */
static bool prepared_pure_constructs_expression(
    const CettaPreparedPureProgram *program, const Atom *head,
    uint32_t length) {
    return program->constructs_expression &&
        program->constructs_expression(head, length);
}

typedef struct {
    CettaPreparedPureProgram *program;
    /* The body's locals, and the entry arguments' first register (the
     * root's only). */
    uint32_t local_count;
    uint32_t entry_base;
    bool root;
    uint32_t next_register;
    /* The equation and head whose body is lowered, or NULL/UINT32_MAX. */
    const PreparedPureEquation *equation;
    uint32_t head;
    /* Per local: the node a let in scope binds it to as a whole, or
     * UINT32_MAX (prepared_pure_static_type reads its type there). */
    uint32_t *bound_by;
} PreparedPureCodeLowering;

static bool prepared_pure_code_emit(
    CettaPreparedPureProgram *program, PreparedPureCode code,
    const uint32_t *operands, uint32_t operand_count,
    uint32_t *index_out) {
    if (program->code_len >= UINT32_MAX ||
        program->code_operand_len > UINT32_MAX - operand_count ||
        !prepared_pure_reserve(
            (void **)&program->code, sizeof(*program->code),
            &program->code_cap, program->code_len + 1u) ||
        !prepared_pure_reserve(
            (void **)&program->code_operands,
            sizeof(*program->code_operands), &program->code_operand_cap,
            program->code_operand_len + operand_count + 1u))
        return false;
    code.first_operand = (uint32_t)program->code_operand_len;
    code.operand_count = operand_count;
    if (operand_count > 0u)
        memcpy(&program->code_operands[program->code_operand_len],
               operands, sizeof(*operands) * operand_count);
    program->code_operand_len += operand_count;
    if (index_out)
        *index_out = (uint32_t)program->code_len;
    program->code[program->code_len++] = code;
    return true;
}

static bool prepared_pure_code_node(
    PreparedPureCodeLowering *lowering, uint32_t node_index, bool tail,
    uint32_t destination, uint32_t depth);

/* The operand standing for a node's value: a literal, a local or an entry
 * argument is read where it is; any other node is computed into a register
 * of its own first. */
static bool prepared_pure_code_operand(
    PreparedPureCodeLowering *lowering, uint32_t node_index, uint32_t depth,
    uint32_t *operand_out) {
    CettaPreparedPureProgram *program = lowering->program;
    if (node_index >= program->node_len)
        return false;
    const PreparedPureNode *node = &program->nodes[node_index];
    switch (node->kind) {
    case PREPARED_PURE_LITERAL:
        if (!node->atom ||
            program->code_literal_len >= PREPARED_PURE_CODE_LITERAL ||
            !prepared_pure_reserve(
                (void **)&program->code_literals,
                sizeof(*program->code_literals),
                &program->code_literal_cap, program->code_literal_len + 1u))
            return false;
        *operand_out = PREPARED_PURE_CODE_LITERAL |
                       (uint32_t)program->code_literal_len;
        program->code_literals[program->code_literal_len++] = node->atom;
        return true;
    case PREPARED_PURE_SLOT:
        if (node->auxiliary >= lowering->local_count)
            return false;
        *operand_out = node->auxiliary;
        return true;
    case PREPARED_PURE_ENTRY_ARGUMENT:
        if (!lowering->root ||
            node->auxiliary >= program->entry_argument_count)
            return false;
        *operand_out = lowering->entry_base + node->auxiliary;
        return true;
    default:
        break;
    }
    if (lowering->next_register >= PREPARED_PURE_MAX_SLOTS)
        return false;
    uint32_t reg = lowering->next_register++;
    if (!prepared_pure_code_node(lowering, node_index, false, reg, depth))
        return false;
    *operand_out = reg;
    return true;
}

/* Admit only bounded trees of pure register operations whose leaves already
 * hold values. Calls, forced slots, bindings and constructors are boundaries:
 * hoisting them could change failure, effect or termination order. */
static bool prepared_pure_code_scalar_tree(
    PreparedPureCodeLowering *lowering, uint32_t index, uint32_t depth,
    uint32_t *budget, uint32_t *operations, uint32_t *locals, uint32_t *count,
    uint32_t *tape, uint32_t *tape_count, bool *floating) {
    CettaPreparedPureProgram *program = lowering->program;
    if (index >= program->node_len || *budget == 0u) return false;
    (*budget)--;
    const PreparedPureNode *node = &program->nodes[index];
    if (node->kind == PREPARED_PURE_LITERAL) {
        CettaPlainScalar value;
        if (!grounded_plain_scalar_from_atom(node->atom, &value)) return false;
        *floating |= value.kind == CETTA_PLAIN_SCALAR_FLOAT;
        tape[(*tape_count)++] = index;
        return true;
    }
    if (node->kind == PREPARED_PURE_SLOT) {
        if (node->auxiliary >= lowering->local_count ||
            *count >= PREPARED_PURE_INLINE_NODES) return false;
        locals[(*count)++] = node->auxiliary;
        tape[(*tape_count)++] = index;
        return true;
    }
    if (depth == 0u || node->kind != PREPARED_PURE_REGISTER ||
        node->child_count != 2u || !node->atom ||
        !grounded_is_plain_scalar_tree_operator(node->atom, 2u) ||
        node->first_child > program->child_len ||
        2u > program->child_len - node->first_child) return false;
    CettaGsltPreparedPureIntrinsicInstruction intrinsic;
    if (!cetta_prepared_pure_intrinsic_program(node->atom->sym_id,2u,&intrinsic) ||
        intrinsic != CETTA_GSLT_PREPARED_PURE_INTRINSIC_GROUNDED_DISPATCH) return false;
    (*operations)++;
    if (!prepared_pure_code_scalar_tree(lowering,
               program->children[node->first_child], depth-1u,
               budget, operations, locals, count, tape, tape_count, floating) ||
        !prepared_pure_code_scalar_tree(lowering,
               program->children[node->first_child+1u], depth-1u,
               budget, operations, locals, count, tape, tape_count, floating))
        return false;
    tape[(*tape_count)++] = index;
    return true;
}

/* Lower the admitted postorder tree to register operations. Locals and
 * literals are operands, not runtime push instructions; each computed value
 * has a fresh compact register. Repeated occurrences are not deduplicated. */
static bool prepared_pure_scalar_registers(CettaPreparedPureProgram *program,
    const uint32_t *tape, uint32_t count, uint32_t *code, uint32_t *operations) {
    uint32_t stack[PREPARED_PURE_INLINE_NODES], height = 0u;
    *operations = 0u;
    for (uint32_t i=0u; i<count; i++) {
        const PreparedPureNode *node = &program->nodes[tape[i]];
        if (node->kind == PREPARED_PURE_LITERAL) {
            if (tape[i] >= PREPARED_PURE_SCALAR_LOCAL) return false;
            stack[height++] = PREPARED_PURE_SCALAR_LITERAL | tape[i];
        } else if (node->kind == PREPARED_PURE_SLOT) {
            if (node->auxiliary >= PREPARED_PURE_SCALAR_LOCAL) return false;
            stack[height++] = PREPARED_PURE_SCALAR_LOCAL | node->auxiliary;
        } else {
            if (height < 2u || node->kind != PREPARED_PURE_REGISTER) return false;
            uint32_t right = stack[--height], left = stack[--height];
            uint32_t op = (*operations)++;
            code[op*3u] = tape[i]; code[op*3u+1u] = left; code[op*3u+2u] = right;
            stack[height++] = op;
        }
    }
    return height == 1u && *operations > 0u;
}

/* The operands of a node's children, left to right, in a new array. */
static bool prepared_pure_code_operands(
    PreparedPureCodeLowering *lowering, uint32_t first_child,
    uint32_t child_count, uint32_t depth, uint32_t **operands_out) {
    CettaPreparedPureProgram *program = lowering->program;
    if (first_child > program->child_len ||
        child_count > program->child_len - first_child)
        return false;
    uint32_t *operands =
        malloc(sizeof(*operands) * (child_count ? child_count : 1u));
    if (!operands)
        return false;
    for (uint32_t i = 0u; i < child_count; i++) {
        if (!prepared_pure_code_operand(
                lowering, program->children[first_child + i], depth + 1u,
                &operands[i])) {
            free(operands);
            return false;
        }
    }
    *operands_out = operands;
    return true;
}

/* Which argument, and which field of it (UINT32_MAX: the whole argument),
 * the equation binds slot `slot` to: by its variable arguments, its code
 * binds, or its match ops (registers 0..arity-1 hold the arguments, an EXPR
 * op loads an argument's elements, a BIND op gives a slot a register).
 * False where the slot is neither. */
static bool prepared_pure_slot_field(const CettaPreparedPureProgram *program,
                                     const PreparedPureEquation *equation,
                                     uint32_t slot, uint32_t *source,
                                     uint32_t *field) {
    if (equation->variable_arguments) {
        for (uint32_t i = 0u; i < equation->arity; i++)
            if (program->argument_slots[equation->first_argument_slot + i] ==
                    slot) {
                *source = i;
                *field = UINT32_MAX;
                return true;
            }
        return false;
    }
    if (equation->code_binds) {
        for (uint32_t b = 0u; b < equation->bind_count; b++) {
            const PreparedPureCodeBind *bind =
                &program->code_binds[equation->first_bind + b];
            if (bind->local == slot) {
                *source = bind->source;
                *field = b < equation->bind_field_count ? bind->field
                                                        : UINT32_MAX;
                return true;
            }
        }
        return false;
    }
    if (!equation->compiled_match || equation->match_register_count == 0u ||
        equation->match_register_count > 4096u)
        return false;
    uint32_t count = equation->match_register_count;
    uint32_t *argument_of = malloc(sizeof(*argument_of) * count * 2u);
    if (!argument_of)
        return false;
    uint32_t *field_of = argument_of + count;
    for (uint32_t r = 0u; r < count; r++) {
        argument_of[r] = r < equation->arity ? r : UINT32_MAX;
        field_of[r] = UINT32_MAX;
    }
    bool found = false;
    for (uint32_t i = 0u; i < equation->match_op_count; i++) {
        const PreparedPureMatchOp *op =
            &program->match_ops[equation->first_match_op + i];
        if (op->kind == PREPARED_PURE_MATCH_OP_EXPR && op->source < count &&
            argument_of[op->source] != UINT32_MAX &&
            field_of[op->source] == UINT32_MAX) {
            for (uint32_t k = 0u; k < op->length &&
                     (size_t)op->operand + k < count; k++) {
                argument_of[op->operand + k] = argument_of[op->source];
                field_of[op->operand + k] = k;
            }
        } else if (op->kind == PREPARED_PURE_MATCH_OP_BIND &&
                   op->operand == slot && op->source < count) {
            if (argument_of[op->source] != UINT32_MAX) {
                *source = argument_of[op->source];
                *field = field_of[op->source];
                found = true;
            }
            break;
        }
    }
    free(argument_of);
    return found;
}

/* The one function type a constructor's only type rows declare, or NULL. */
static Atom *prepared_pure_constructor_type(
    const CettaPreparedPureProgram *program, Arena *scratch, Atom *head,
    size_t length) {
    if (!head || head->kind != ATOM_SYMBOL ||
        !space_type_rows_only_declare(program->space, head->sym_id))
        return NULL;
    Atom **types = NULL;
    uint32_t count = get_atom_types(program->space, scratch, head, &types);
    Atom *type = count == 1u ? types[0] : NULL;
    free(types);
    return type && type->kind == ATOM_EXPR && type->expr.len == length + 1u &&
        atom_is_symbol_id(type->expr.elems[0], g_builtin_syms.arrow)
        ? type : NULL;
}

/* The closed type HE's typing gives the value of `node_index` in the body of
 * the lowered equation, where the head's checks, its callees' ranges and its
 * constructors' declarations decide it; NULL where they do not.
 *   - a slot the equation binds to a whole argument at a closed checked
 *     formal: that formal;
 *   - a slot bound to field k of such an argument, matched by a constructor
 *     C whose only rows declare one function type (-> T1 .. Tm R): Tk under
 *     the unifier of R with the formal (inversion of C's typing);
 *   - a literal with one type;
 *   - a checked build of such a constructor over children of known types:
 *     its range under the unifier of its parameters with them;
 *   - a call of an HE head owing a closed range: that range, which the
 *     callee's activation shows or checks. */
/* The typings a value at a node may have: each member a possible value's
 * one typing (with its own variables), `known` false where any typing is
 * possible, and known with no member where no value reaches the node. */
enum { PREPARED_PURE_TYPE_SET_MAX = 4u, PREPARED_PURE_TYPE_COMBINATIONS = 64u };
typedef struct PreparedPureTypeSet {
    bool known;
    uint8_t count;
    Atom *types[PREPARED_PURE_TYPE_SET_MAX];
} PreparedPureTypeSet;

static void prepared_pure_static_types(const PreparedPureCodeLowering *lowering,
                                       Arena *scratch, uint32_t node_index,
                                       uint32_t depth,
                                       struct PreparedPureTypeSet *out,
                                       bool *checked);
static const struct PreparedPureTypeSet *prepared_pure_inferred(
    const CettaPreparedPureProgram *program, uint32_t head, uint32_t i);
static Atom *prepared_pure_type_set_closed(
    const struct PreparedPureTypeSet *set);

static Atom *prepared_pure_static_type_any(
    const PreparedPureCodeLowering *lowering, Arena *scratch,
    uint32_t node_index, uint32_t depth);

/* Whether node `node` reads an inferred set: a slot of a head with inferred
 * typings, at a position its declaration gives no closed type (an untyped
 * head's, or an open structural formal), or a call of such a head whose
 * range gives none.  A let's variable reads its bound value. */
static bool prepared_pure_inferred_site(const PreparedPureCodeLowering *lowering,
                                        const PreparedPureNode *node) {
    const CettaPreparedPureProgram *program = lowering->program;
    if (node->kind == PREPARED_PURE_CALL) {
        if (node->auxiliary >= program->head_len)
            return false;
        const PreparedPureHead *callee = &program->heads[node->auxiliary];
        return callee->first_inferred != UINT32_MAX &&
            (!callee->typed ||
             (callee->he_structural && callee->range_formal &&
              atom_has_vars(callee->range_formal)));
    }
    if (node->kind != PREPARED_PURE_SLOT || lowering->head >= program->head_len ||
        (lowering->bound_by && node->auxiliary < lowering->local_count &&
         lowering->bound_by[node->auxiliary] != UINT32_MAX))
        return false;
    const PreparedPureHead *caller = &program->heads[lowering->head];
    if (caller->first_inferred == UINT32_MAX)
        return false;
    if (!caller->typed)
        return true;
    uint32_t source = 0u, field = 0u;
    if (!lowering->equation ||
        !prepared_pure_slot_field(program, lowering->equation, node->auxiliary,
                                  &source, &field) ||
        source >= caller->typed_arity)
        return false;
    Atom *formal = program->value_formals[caller->first_value_class + source];
    return program->value_classes[caller->first_value_class + source] ==
            PREPARED_PURE_VALUE_STRUCTURAL &&
        formal && atom_has_vars(formal);
}

/* A static type naming %Undefined% stands for no typing: HE reads it as any
 * type at a formal's top only. */
static Atom *prepared_pure_static_type(const PreparedPureCodeLowering *lowering,
                                       Arena *scratch, uint32_t node_index,
                                       uint32_t depth) {
    Atom *type = prepared_pure_static_type_any(lowering, scratch, node_index,
                                               depth);
    return type && !prepared_pure_type_mentions_undefined(type, 0u) ? type
                                                                     : NULL;
}

static Atom *prepared_pure_static_type_any(
    const PreparedPureCodeLowering *lowering, Arena *scratch,
    uint32_t node_index, uint32_t depth) {
    const CettaPreparedPureProgram *program = lowering->program;
    const PreparedPureEquation *equation = lowering->equation;
    if (node_index >= program->node_len || depth > 32u)
        return NULL;
    const PreparedPureNode *node = &program->nodes[node_index];
    if (node->kind == PREPARED_PURE_SLOT && lowering->bound_by &&
        node->auxiliary < lowering->local_count &&
        lowering->bound_by[node->auxiliary] != UINT32_MAX)
        /* A let's variable is its bound value. */
        return prepared_pure_static_type(lowering, scratch,
            lowering->bound_by[node->auxiliary], depth + 1u);
    /* An argument or answer its declaration does not type: its inferred
     * typings, where they are one closed type. */
    if (prepared_pure_inferred_site(lowering, node)) {
        PreparedPureTypeSet set;
        bool checked = true;
        if (node->kind == PREPARED_PURE_CALL) {
            const PreparedPureTypeSet *answer = prepared_pure_inferred(program,
                node->auxiliary, program->heads[node->auxiliary].inferred_arity);
            return prepared_pure_type_set_closed(answer);
        }
        prepared_pure_static_types(lowering, scratch, node_index, depth + 1u,
                                   &set, &checked);
        return prepared_pure_type_set_closed(&set);
    }
    if (node->kind == PREPARED_PURE_SLOT) {
        if (!equation || lowering->head >= program->head_len)
            return NULL;
        const PreparedPureHead *caller = &program->heads[lowering->head];
        uint32_t source = 0u, field = 0u;
        if (!prepared_pure_slot_field(program, equation, node->auxiliary,
                                      &source, &field) ||
            source >= caller->typed_arity)
            return NULL;
        uint8_t class = program->value_classes[caller->first_value_class + source];
        /* A value class's formal is its type's name; a structural one is
         * kept. */
        Atom *formal =
            class == PREPARED_PURE_VALUE_NUMBER ? atom_symbol(scratch, "Number")
            : class == PREPARED_PURE_VALUE_STRING ? atom_symbol(scratch, "String")
            : class == PREPARED_PURE_VALUE_BOOL ? atom_symbol(scratch, "Bool")
            : program->value_formals[caller->first_value_class + source];
        if (!formal || atom_has_vars(formal) ||
            class == PREPARED_PURE_VALUE_UNDEFINED ||
            class == PREPARED_PURE_VALUE_PARAMETER ||
            ((caller->instance_formals >> source) & 1u))
            return NULL;
        if (field == UINT32_MAX)
            return formal;
        Atom *occurrence = equation->equation;
        Atom *lhs = occurrence && occurrence->kind == ATOM_EXPR &&
                occurrence->expr.len == 3u ? occurrence->expr.elems[1] : NULL;
        Atom *pattern = lhs && lhs->kind == ATOM_EXPR &&
                source + 1u < lhs->expr.len ? lhs->expr.elems[source + 1u]
                                            : NULL;
        if (!pattern || pattern->kind != ATOM_EXPR || field == 0u ||
            field >= pattern->expr.len)
            return NULL;
        Atom *type = prepared_pure_constructor_type(program, scratch,
            pattern->expr.elems[0], pattern->expr.len);
        if (!type)
            return NULL;
        Bindings unifier;
        bindings_init(&unifier);
        Atom *result = match_types(type->expr.elems[type->expr.len - 1u],
                                   formal, &unifier, scratch)
            ? bindings_apply_if_vars(&unifier, scratch, type->expr.elems[field])
            : NULL;
        bindings_free(&unifier);
        return result && !atom_has_vars(result) ? result : NULL;
    }
    if (node->kind == PREPARED_PURE_LITERAL) {
        if (!node->atom || node->atom->kind == ATOM_EXPR ||
            node->atom->kind == ATOM_VAR)
            return NULL;
        Atom **types = NULL;
        uint32_t count = get_atom_types(program->space, scratch, node->atom,
                                        &types);
        Atom *type = count == 1u && types[0] &&
            !atom_is_meta_type(types[0]) &&
            !atom_is_symbol_id(types[0], g_builtin_syms.undefined_type)
            ? types[0] : NULL;
        free(types);
        return type;
    }
    if (node->kind == PREPARED_PURE_CALL) {
        if (node->auxiliary >= program->head_len)
            return NULL;
        const PreparedPureHead *callee = &program->heads[node->auxiliary];
        return callee->he_structural && callee->range_formal &&
            !atom_has_vars(callee->range_formal) ? callee->range_formal : NULL;
    }
    if (node->kind == PREPARED_PURE_TYPED_BUILD) {
        if (node->first_child > program->child_len ||
            node->child_count > program->child_len - node->first_child)
            return NULL;
        /* Its children are the source's elements, the head first. */
        Atom *type = prepared_pure_constructor_type(program, scratch,
            atom_symbol_id(scratch, node->head), (size_t)node->child_count);
        if (!type || node->child_count == 0u)
            return NULL;
        Bindings unifier;
        bindings_init(&unifier);
        bool ok = true;
        for (uint32_t i = 1u; ok && i < node->child_count; i++) {
            Atom *child = prepared_pure_static_type(lowering, scratch,
                program->children[node->first_child + i], depth + 1u);
            /* A child's type with variables would share them with the
             * declaration's; only closed ones are read. */
            ok = child && !atom_has_vars(child) &&
                match_types(child, type->expr.elems[i], &unifier, scratch);
        }
        Atom *result = ok ? bindings_apply_if_vars(&unifier, scratch,
            type->expr.elems[type->expr.len - 1u]) : NULL;
        bindings_free(&unifier);
        return result && !atom_has_vars(result) ? result : NULL;
    }
    return NULL;
}

static void prepared_pure_type_set_any(PreparedPureTypeSet *set) {
    set->known = false;
    set->count = 0u;
}

/* Adds `type`, kept in `keep`, as a member; a bare variable or a fifth
 * member makes any typing possible.  Whether the set changed. */
static bool prepared_pure_type_set_add(Arena *keep, PreparedPureTypeSet *set,
                                       Atom *type) {
    if (!set->known)
        return false;
    if (!type || type->kind == ATOM_VAR ||
        prepared_pure_type_names_undefined(type) ||
        atom_is_meta_type(type)) {
        prepared_pure_type_set_any(set);
        return true;
    }
    for (uint8_t i = 0u; i < set->count; i++)
        if (atom_alpha_eq(set->types[i], type))
            return false;
    Atom *kept = set->count < PREPARED_PURE_TYPE_SET_MAX
        ? atom_deep_copy(keep, type) : NULL;
    if (!kept) {
        prepared_pure_type_set_any(set);
        return true;
    }
    set->types[set->count++] = kept;
    return true;
}

static bool prepared_pure_type_set_join(Arena *keep, PreparedPureTypeSet *into,
                                        const PreparedPureTypeSet *from) {
    if (!into->known)
        return false;
    if (!from->known) {
        prepared_pure_type_set_any(into);
        return true;
    }
    bool changed = false;
    for (uint8_t i = 0u; i < from->count && into->known; i++)
        changed |= prepared_pure_type_set_add(keep, into, from->types[i]);
    return changed;
}

/* The inferred set of untyped head `head`'s position `i` (its answer at
 * the head's arity), or NULL. */
static const PreparedPureTypeSet *prepared_pure_inferred(
    const CettaPreparedPureProgram *program, uint32_t head, uint32_t i) {
    if (head >= program->head_len)
        return NULL;
    const PreparedPureHead *known = &program->heads[head];
    return known->first_inferred != UINT32_MAX && i <= known->inferred_arity
        ? &program->inferred_sets[known->first_inferred + i] : NULL;
}

/* An inferred set's one closed member, or NULL. */
static Atom *prepared_pure_type_set_closed(const PreparedPureTypeSet *set) {
    return set && set->known && set->count == 1u &&
            !atom_has_vars(set->types[0])
        ? set->types[0] : NULL;
}

static void prepared_pure_static_types(const PreparedPureCodeLowering *lowering,
                                       Arena *scratch, uint32_t node_index,
                                       uint32_t depth, PreparedPureTypeSet *out,
                                       bool *checked);

/* A checked build's typings over its children's: each combination of
 * their members, read freshly, unified with the constructor's parameters
 * gives its range; *checked is false where some combination fails the
 * constructor's check (the build is then checked when it runs). */
static void prepared_pure_static_build_types(
    const PreparedPureCodeLowering *lowering, Arena *scratch,
    const PreparedPureNode *node, uint32_t depth, PreparedPureTypeSet *out,
    bool *checked) {
    const CettaPreparedPureProgram *program = lowering->program;
    *checked = false;
    prepared_pure_type_set_any(out);
    if (node->first_child > program->child_len ||
        node->child_count > program->child_len - node->first_child ||
        node->child_count < 2u || node->child_count > 9u)
        return;
    Atom *type = prepared_pure_constructor_type(program, scratch,
        atom_symbol_id(scratch, node->head), (size_t)node->child_count);
    if (!type)
        return;
    PreparedPureTypeSet children[8];
    uint32_t combinations = 1u;
    for (uint32_t i = 1u; i < node->child_count; i++) {
        bool inner = true;
        prepared_pure_static_types(lowering, scratch,
            program->children[node->first_child + i], depth + 1u,
            &children[i - 1u], &inner);
        if (!children[i - 1u].known)
            return;
        if (children[i - 1u].count == 0u) {
            /* No value reaches a child, so none reaches the build. */
            out->known = true;
            out->count = 0u;
            *checked = true;
            return;
        }
        combinations *= children[i - 1u].count;
        if (combinations > PREPARED_PURE_TYPE_COMBINATIONS)
            return;
    }
    out->known = true;
    out->count = 0u;
    bool all = true;
    for (uint32_t c = 0u; c < combinations && out->known; c++) {
        Atom *fresh = cetta_instantiate_frame_syntax(scratch, type);
        if (!fresh) {
            prepared_pure_type_set_any(out);
            return;
        }
        Bindings unifier;
        bindings_init(&unifier);
        bool ok = true;
        uint32_t rest = c;
        for (uint32_t i = 1u; ok && i < node->child_count; i++) {
            const PreparedPureTypeSet *child = &children[i - 1u];
            Atom *member = cetta_instantiate_frame_syntax(
                scratch, child->types[rest % child->count]);
            rest /= child->count;
            ok = member && match_types(member, fresh->expr.elems[i],
                                       &unifier, scratch);
        }
        if (ok)
            prepared_pure_type_set_add(scratch, out,
                bindings_apply_if_vars(&unifier, scratch,
                    fresh->expr.elems[fresh->expr.len - 1u]));
        else {
            /* Lower bounds can fail where the values they cover pass: no
             * proof that no value reaches the build. */
            all = false;
            prepared_pure_type_set_any(out);
        }
        bindings_free(&unifier);
    }
    *checked = all && out->known;
}

/* The typings a value at node `node_index` may have: the single static type
 * where prepared_pure_static_type knows it; an untyped head's inferred
 * parameter (a whole argument, or a field by inversion of its matched
 * constructor's only declaration) and answer; a literal's one typing, open
 * ones included; a register's result class; both branches of an if; a
 * let's body; a checked build's typings over its children's.  *checked is
 * false where a checked build below may fail its check. */
/* Whether every variable of `type` occurs in `within`. */
static bool prepared_pure_type_vars_within(const Atom *type, const Atom *within,
                                           uint32_t depth) {
    if (!type || depth > 64u)
        return false;
    if (type->kind == ATOM_VAR)
        return prepared_pure_type_mentions_var(within, type->var_id, 0u);
    if (type->kind != ATOM_EXPR)
        return true;
    for (CettaExprIndex i = 0u; i < type->expr.len; i++)
        if (!prepared_pure_type_vars_within(type->expr.elems[i], within,
                                            depth + 1u))
            return false;
    return true;
}

static void prepared_pure_static_types(const PreparedPureCodeLowering *lowering,
                                       Arena *scratch, uint32_t node_index,
                                       uint32_t depth, PreparedPureTypeSet *out,
                                       bool *checked) {
    const CettaPreparedPureProgram *program = lowering->program;
    prepared_pure_type_set_any(out);
    if (node_index >= program->node_len || depth > 32u)
        return;
    const PreparedPureNode *node = &program->nodes[node_index];
    if (node->kind == PREPARED_PURE_TYPED_BUILD) {
        bool built = false;
        prepared_pure_static_build_types(lowering, scratch, node, depth, out,
                                         &built);
        *checked = *checked && built;
        return;
    }
    /* An untyped head's argument or answer is read from its inferred set
     * here, not through the single static type, which reads it here. */
    bool inferred_site = prepared_pure_inferred_site(lowering, node);
    Atom *single = inferred_site ? NULL
        : prepared_pure_static_type(lowering, scratch, node_index, depth + 1u);
    if (single) {
        out->known = true;
        prepared_pure_type_set_add(scratch, out, single);
        return;
    }
    switch (node->kind) {
    case PREPARED_PURE_SLOT: {
        if (lowering->bound_by && node->auxiliary < lowering->local_count &&
            lowering->bound_by[node->auxiliary] != UINT32_MAX) {
            prepared_pure_static_types(lowering, scratch,
                lowering->bound_by[node->auxiliary], depth + 1u, out, checked);
            return;
        }
        uint32_t source = 0u, field = 0u;
        const PreparedPureEquation *equation = lowering->equation;
        if (!equation || !prepared_pure_slot_field(program, equation,
                node->auxiliary, &source, &field))
            return;
        const PreparedPureTypeSet *parameter =
            prepared_pure_inferred(program, lowering->head, source);
        if (!parameter || !parameter->known ||
            source >= program->heads[lowering->head].inferred_arity)
            return;
        if (field == UINT32_MAX) {
            *out = *parameter;
            return;
        }
        Atom *occurrence = equation->equation;
        Atom *lhs = occurrence && occurrence->kind == ATOM_EXPR &&
                occurrence->expr.len == 3u ? occurrence->expr.elems[1] : NULL;
        Atom *pattern = lhs && lhs->kind == ATOM_EXPR &&
                source + 1u < lhs->expr.len ? lhs->expr.elems[source + 1u] : NULL;
        if (!pattern || pattern->kind != ATOM_EXPR || field == 0u ||
            field >= pattern->expr.len)
            return;
        Atom *type = prepared_pure_constructor_type(program, scratch,
            pattern->expr.elems[0], pattern->expr.len);
        if (!type ||
            !prepared_pure_type_vars_within(type->expr.elems[field],
                type->expr.elems[type->expr.len - 1u], 0u))
            return;
        out->known = true;
        for (uint8_t i = 0u; i < parameter->count && out->known; i++) {
            Atom *fresh = cetta_instantiate_frame_syntax(scratch, type);
            Atom *member = cetta_instantiate_frame_syntax(scratch,
                                                          parameter->types[i]);
            Bindings unifier;
            bindings_init(&unifier);
            /* A value of a typing the constructor's range does not meet does
             * not match the pattern: it reaches no field. */
            if (fresh && member && match_types(
                    fresh->expr.elems[fresh->expr.len - 1u], member,
                    &unifier, scratch))
                prepared_pure_type_set_add(scratch, out,
                    bindings_apply_if_vars(&unifier, scratch,
                                           fresh->expr.elems[field]));
            else if (!fresh || !member)
                prepared_pure_type_set_any(out);
            bindings_free(&unifier);
        }
        return;
    }
    case PREPARED_PURE_LITERAL: {
        if (!node->atom || node->atom->kind == ATOM_EXPR ||
            node->atom->kind == ATOM_VAR)
            return;
        Atom **types = NULL;
        uint32_t count = get_atom_types(program->space, scratch, node->atom,
                                        &types);
        if (count == 1u) {
            out->known = true;
            prepared_pure_type_set_add(scratch, out, types[0]);
        }
        free(types);
        return;
    }
    case PREPARED_PURE_CALL: {
        const PreparedPureTypeSet *answer = node->auxiliary < program->head_len
            ? prepared_pure_inferred(program, node->auxiliary,
                  program->heads[node->auxiliary].inferred_arity)
            : NULL;
        /* No answer yet is none: the fixpoint has not reached one. */
        if (answer && answer->known)
            *out = *answer;
        return;
    }
    case PREPARED_PURE_REGISTER:
        out->known = true;
        prepared_pure_type_set_add(scratch, out, atom_symbol(scratch,
            node->result_kind == CETTA_GSLT_REGISTER_RESULT_BOOLEAN
                ? "Bool" : "Number"));
        return;
    case PREPARED_PURE_IF: {
        if (node->child_count != 3u || node->first_child > program->child_len ||
            3u > program->child_len - node->first_child)
            return;
        PreparedPureTypeSet other;
        prepared_pure_static_types(lowering, scratch,
            program->children[node->first_child + 1u], depth + 1u, out, checked);
        prepared_pure_static_types(lowering, scratch,
            program->children[node->first_child + 2u], depth + 1u, &other,
            checked);
        prepared_pure_type_set_join(scratch, out, &other);
        return;
    }
    case PREPARED_PURE_BIND: {
        if (node->child_count != 2u || node->first_child > program->child_len ||
            2u > program->child_len - node->first_child ||
            node->auxiliary >= program->bind_pattern_len)
            return;
        const PreparedPureBindPattern *pattern =
            &program->bind_patterns[node->auxiliary];
        uint32_t local = UINT32_MAX, outer = UINT32_MAX;
        if (lowering->bound_by && pattern->pattern &&
            pattern->pattern->kind == ATOM_VAR && pattern->var_count == 1u &&
            program->bind_vars[pattern->first_var].slot < lowering->local_count) {
            local = program->bind_vars[pattern->first_var].slot;
            outer = lowering->bound_by[local];
            lowering->bound_by[local] = program->children[node->first_child];
        }
        prepared_pure_static_types(lowering, scratch,
            program->children[node->first_child + 1u], depth + 1u, out, checked);
        if (local != UINT32_MAX)
            lowering->bound_by[local] = outer;
        return;
    }
    default:
        return;
    }
}

/* Joins, into the inferred sets, the typings the program's calls of
 * untyped heads pass and their bodies answer, walking the body at
 * `node_index` with its lets in scope.  Whether a set changed. */
static bool prepared_pure_infer_walk(const PreparedPureCodeLowering *lowering,
                                     Arena *scratch, uint32_t node_index,
                                     uint32_t depth) {
    CettaPreparedPureProgram *program = lowering->program;
    if (node_index >= program->node_len || depth > 64u)
        return false;
    const PreparedPureNode *node = &program->nodes[node_index];
    if (node->first_child > program->child_len ||
        node->child_count > program->child_len - node->first_child)
        return false;
    bool changed = false;
    Arena *keep = prepared_pure_syntax_arena(program);
    if (node->kind == PREPARED_PURE_CALL && node->auxiliary < program->head_len) {
        const PreparedPureHead *callee = &program->heads[node->auxiliary];
        if (callee->first_inferred != UINT32_MAX) {
            for (uint32_t j = 0u; j < node->child_count; j++) {
                PreparedPureTypeSet *parameter =
                    &program->inferred_sets[callee->first_inferred + j];
                if (j >= callee->inferred_arity || !parameter->known)
                    continue;
                PreparedPureTypeSet passed;
                bool checked = true;
                prepared_pure_static_types(lowering, scratch,
                    program->children[node->first_child + j], 0u, &passed,
                    &checked);
                changed |= prepared_pure_type_set_join(keep, parameter, &passed);
            }
        }
    }
    uint32_t local = UINT32_MAX, outer = UINT32_MAX;
    for (uint32_t i = 0u; i < node->child_count; i++) {
        if (node->kind == PREPARED_PURE_BIND && i == 1u &&
            node->auxiliary < program->bind_pattern_len && lowering->bound_by) {
            const PreparedPureBindPattern *pattern =
                &program->bind_patterns[node->auxiliary];
            if (pattern->pattern && pattern->pattern->kind == ATOM_VAR &&
                pattern->var_count == 1u &&
                program->bind_vars[pattern->first_var].slot <
                    lowering->local_count) {
                local = program->bind_vars[pattern->first_var].slot;
                outer = lowering->bound_by[local];
                lowering->bound_by[local] = program->children[node->first_child];
            }
        }
        changed |= prepared_pure_infer_walk(lowering, scratch,
            program->children[node->first_child + i], depth + 1u);
    }
    if (local != UINT32_MAX)
        lowering->bound_by[local] = outer;
    return changed;
}

/* One pass over a body: its calls, and, for an untyped head's equation,
 * its answer. */
static bool prepared_pure_infer_body(CettaPreparedPureProgram *program,
                                     const PreparedPureEquation *equation,
                                     uint32_t head, uint32_t root,
                                     uint32_t local_count) {
    PreparedPureCodeLowering lowering = {
        .program = program, .local_count = local_count, .equation = equation,
        .head = head,
        .bound_by = local_count ? malloc(sizeof(uint32_t) * local_count) : NULL,
    };
    if (local_count && !lowering.bound_by)
        return false;
    for (uint32_t i = 0u; i < local_count; i++)
        lowering.bound_by[i] = UINT32_MAX;
    Arena scratch;
    arena_init(&scratch);
    bool changed = prepared_pure_infer_walk(&lowering, &scratch, root, 0u);
    PreparedPureTypeSet *answer = head < program->head_len &&
            program->heads[head].first_inferred != UINT32_MAX
        ? &program->inferred_sets[program->heads[head].first_inferred +
                                  program->heads[head].inferred_arity]
        : NULL;
    if (answer && answer->known) {
        PreparedPureTypeSet returned;
        bool checked = true;
        prepared_pure_static_types(&lowering, &scratch, root, 0u, &returned,
                                   &checked);
        changed |= prepared_pure_type_set_join(
            prepared_pure_syntax_arena(program), answer, &returned);
    }
    arena_free(&scratch);
    free(lowering.bound_by);
    return changed;
}

/* Typings for the untyped heads of a closed HE program: each parameter has
 * the typings its call sites in the program pass, each answer those its
 * equations' return positions give, from no typing up to a fixpoint (sets
 * grow, at most four members each).  A head whose symbol the program also
 * holds as a value, or that no call in the program reaches, may be called
 * with anything: its parameters are unknown. */
static void prepared_pure_infer_untyped(CettaPreparedPureProgram *program) {
    for (size_t h = 0u; h < program->head_len; h++)
        program->heads[h].first_inferred = UINT32_MAX;
    if (!eval_current_language_id ||
        eval_current_language_id() != CETTA_LANGUAGE_HE ||
        !prepared_pure_syntax_arena(program))
        return;
    size_t total = 0u;
    for (size_t h = 0u; h < program->head_len; h++) {
        PreparedPureHead *head = &program->heads[h];
        if ((head->typed && !head->he_structural) || !head->compiled ||
            head->equation_count == 0u ||
            head->first_equation > program->equation_len ||
            head->equation_count > program->equation_len - head->first_equation)
            continue;
        uint32_t arity = program->equations[head->first_equation].arity;
        bool one_arity = arity <= 8u;
        for (uint32_t e = 1u; one_arity && e < head->equation_count; e++)
            one_arity = program->equations[head->first_equation + e].arity ==
                arity;
        if (!one_arity || (head->typed && arity != head->typed_arity))
            continue;
        head->first_inferred = (uint32_t)total;
        head->inferred_arity = arity;
        total += (size_t)arity + 1u;
    }
    if (total == 0u)
        return;
    free(program->inferred_sets);
    program->inferred_sets = calloc(total, sizeof(*program->inferred_sets));
    program->inferred_len = program->inferred_sets ? total : 0u;
    if (!program->inferred_sets) {
        for (size_t h = 0u; h < program->head_len; h++)
            program->heads[h].first_inferred = UINT32_MAX;
        return;
    }
    for (size_t i = 0u; i < total; i++)
        program->inferred_sets[i].known = true;
    /* A head the program holds as a value may be called from anywhere. */
    for (size_t n = 0u; n < program->node_len; n++) {
        const PreparedPureNode *node = &program->nodes[n];
        if (node->kind != PREPARED_PURE_LITERAL || !node->atom ||
            node->atom->kind != ATOM_SYMBOL)
            continue;
        for (size_t h = 0u; h < program->head_len; h++)
            if (program->heads[h].head == node->atom->sym_id &&
                program->heads[h].first_inferred != UINT32_MAX)
                for (uint32_t i = 0u; i < program->heads[h].inferred_arity; i++)
                    prepared_pure_type_set_any(&program->inferred_sets[
                        program->heads[h].first_inferred + i]);
    }
    bool changed = true;
    for (uint32_t round = 0u; changed && round < 16u; round++) {
        changed = prepared_pure_infer_body(program, NULL, UINT32_MAX,
            program->body.root, program->body.local_count);
        for (size_t h = 0u; h < program->head_len; h++) {
            const PreparedPureHead *head = &program->heads[h];
            if (!head->compiled || head->first_equation > program->equation_len ||
                head->equation_count >
                    program->equation_len - head->first_equation)
                continue;
            for (uint32_t e = 0u; e < head->equation_count; e++) {
                const PreparedPureEquation *equation =
                    &program->equations[head->first_equation + e];
                changed |= prepared_pure_infer_body(program, equation,
                    (uint32_t)h, equation->body.root, equation->body.local_count);
            }
        }
    }
    for (size_t i = 0u; i < total; i++) {
        PreparedPureTypeSet *set = &program->inferred_sets[i];
        /* Not settled, or never reached: anything. */
        if (changed || (set->known && set->count == 0u))
            prepared_pure_type_set_any(set);
    }
}

/* Whether node `node_index`'s static type is its value's exact typing: a
 * literal's one typing, a register's result class, an argument at a
 * value-class formal, a checked build over such children.  Every other
 * static type is one the value's typing is at least as general as. */
static bool prepared_pure_static_type_exact(
    const PreparedPureCodeLowering *lowering, uint32_t node_index,
    uint32_t depth) {
    const CettaPreparedPureProgram *program = lowering->program;
    if (node_index >= program->node_len || depth > 32u)
        return false;
    const PreparedPureNode *node = &program->nodes[node_index];
    switch (node->kind) {
    case PREPARED_PURE_LITERAL:
    case PREPARED_PURE_REGISTER:
        return true;
    case PREPARED_PURE_SLOT: {
        if (lowering->bound_by && node->auxiliary < lowering->local_count &&
            lowering->bound_by[node->auxiliary] != UINT32_MAX)
            return prepared_pure_static_type_exact(lowering,
                lowering->bound_by[node->auxiliary], depth + 1u);
        uint32_t source = 0u, field = 0u;
        if (!lowering->equation || lowering->head >= program->head_len ||
            !prepared_pure_slot_field(program, lowering->equation,
                                      node->auxiliary, &source, &field) ||
            field != UINT32_MAX)
            return false;
        const PreparedPureHead *caller = &program->heads[lowering->head];
        if (!caller->typed || source >= caller->typed_arity)
            return false;
        uint8_t class = program->value_classes[caller->first_value_class + source];
        return class == PREPARED_PURE_VALUE_NUMBER ||
            class == PREPARED_PURE_VALUE_STRING ||
            class == PREPARED_PURE_VALUE_BOOL;
    }
    case PREPARED_PURE_TYPED_BUILD:
        if (node->first_child > program->child_len ||
            node->child_count > program->child_len - node->first_child)
            return false;
        for (uint32_t i = 1u; i < node->child_count; i++)
            if (!prepared_pure_static_type_exact(lowering,
                    program->children[node->first_child + i], depth + 1u))
                return false;
        return true;
    default:
        return false;
    }
}

/* Whether a checked build's own typing is decided by its children's known
 * types: its code then skips the check, and the type is kept for the node
 * in the syntax arena. */
static bool prepared_pure_static_build_type(
    const PreparedPureCodeLowering *lowering, uint32_t node_index) {
    CettaPreparedPureProgram *program = lowering->program;
    Arena scratch;
    arena_init(&scratch);
    PreparedPureTypeSet set;
    bool checked = true;
    prepared_pure_static_types(lowering, &scratch, node_index, 0u, &set,
                               &checked);
    /* Every combination of its children's typings passes: no check; a
     * typing is kept where they give one closed type. */
    bool passes = checked && set.known;
    /* The type kept for the answer is its exact typing only. */
    Atom *type = prepared_pure_static_type_exact(lowering, node_index, 0u)
        ? prepared_pure_type_set_closed(&set) : NULL;
    bool kept = passes && !type;
    if (passes && type) {
        Arena *syntax = prepared_pure_syntax_arena(program);
        if (syntax && !program->node_static_types)
            program->node_static_types =
                calloc(program->node_len, sizeof(*program->node_static_types));
        Atom *copy = syntax && program->node_static_types
            ? atom_deep_copy(syntax, type) : NULL;
        if (copy) {
            program->node_static_types[node_index] = copy;
            kept = true;
        }
    }
    arena_free(&scratch);
    return kept;
}

/* PeTTa: whether node `child` is known to pass PeTTa's check at the closed
 * `formal`: a whole argument of the head whose body is lowered, at a
 * structural position whose formal is `formal` (every activation of a PeTTa
 * head with a trusted version has passed its check there: a call from
 * outside checks it, a call to itself keeps it by the version), or a call
 * into a head whose version proves the range `formal` of its answers.  A
 * call passing that value on at the same formal passes the same check of
 * the same value. */
static bool prepared_pure_petta_slot_at_formal(
    const PreparedPureCodeLowering *lowering, uint32_t child, const Atom *formal) {
    const CettaPreparedPureProgram *program = lowering->program;
    /* A let's variable is its bound value. */
    for (uint32_t depth = 0u; child < program->node_len &&
             program->nodes[child].kind == PREPARED_PURE_SLOT &&
             lowering->bound_by &&
             program->nodes[child].auxiliary < lowering->local_count &&
             lowering->bound_by[program->nodes[child].auxiliary] != UINT32_MAX &&
             depth < 32u; depth++)
        child = lowering->bound_by[program->nodes[child].auxiliary];
    if (child < program->node_len &&
        program->nodes[child].kind == PREPARED_PURE_CALL &&
        program->nodes[child].auxiliary < program->head_len) {
        const Atom *range = program->heads[program->nodes[child].auxiliary].petta_range;
        return range && atom_eq((Atom *)range, (Atom *)formal);
    }
    if (child >= program->node_len || !lowering->equation ||
        lowering->head >= program->head_len ||
        program->nodes[child].kind != PREPARED_PURE_SLOT)
        return false;
    const PreparedPureHead *caller = &program->heads[lowering->head];
    uint32_t source = 0u, field = 0u;
    if (!caller->self_trusted ||
        !prepared_pure_slot_field(program, lowering->equation,
                                  program->nodes[child].auxiliary, &source,
                                  &field) ||
        field != UINT32_MAX || source >= caller->typed_arity ||
        program->value_classes[caller->first_value_class + source] !=
            PREPARED_PURE_VALUE_STRUCTURAL)
        return false;
    const Atom *known = program->value_formals[caller->first_value_class + source];
    return known && atom_eq((Atom *)known, (Atom *)formal);
}

/* Whether compilation knows a call passes its callee's typed argument check
 * (prepared_pure_typed_arguments_accepted): each argument at a value-class
 * parameter has that class by its node (prepared_pure_node_value_class), and
 * one at the parameter whose class the answer takes has some class.  That
 * check is the guard itself under the head's typed admission, so a class
 * known to pass it passes at every run. */
static bool prepared_pure_typed_arguments_known(
    const CettaPreparedPureProgram *program, const PreparedPureNode *node) {
    const PreparedPureHead *head = &program->heads[node->auxiliary];
    if (!head->checks_arguments)
        return true;
    if (node->child_count != head->typed_arity ||
        node->first_child > program->child_len ||
        node->child_count > program->child_len - node->first_child)
        return false;
    const uint8_t *classes = &program->value_classes[head->first_value_class];
    for (uint32_t i = 0u; i < node->child_count; i++) {
        uint8_t formal = classes[i];
        if (formal == PREPARED_PURE_VALUE_UNDEFINED ||
            formal == PREPARED_PURE_VALUE_STRUCTURAL)
            continue;
        uint8_t known = prepared_pure_node_value_class(
            program, program->children[node->first_child + i], NULL, 0u, 0u);
        if (formal == PREPARED_PURE_VALUE_PARAMETER
                ? known == PREPARED_PURE_VALUE_UNKNOWN
                : known != formal)
            return false;
    }
    return true;
}

/* Under sealed sorts a function's range types no value, so it need not be
 * rigid in head for a refutation by shape. */
static bool prepared_pure_function_range_exempt(void *context, SymbolId subject) {
    return eval_petta_head_is_function &&
        eval_petta_head_is_function((Space *)context, subject);
}

/* A closed type a typed head checks: a value class's name, or a structural
 * formal or range. */
typedef struct {
    SymbolId name;
    const Atom *type;
} PreparedPureCheckedType;

static bool prepared_pure_class_checked(uint8_t class, const Atom *formal,
                                        PreparedPureCheckedType *out) {
    const char *name = class == PREPARED_PURE_VALUE_NUMBER ? "Number"
        : class == PREPARED_PURE_VALUE_STRING ? "String"
        : class == PREPARED_PURE_VALUE_BOOL ? "Bool" : NULL;
    if (name) {
        *out = (PreparedPureCheckedType){
            .name = symbol_lookup_cstr(g_symbols, name)};
        return out->name != SYMBOL_ID_NONE;
    }
    if (class != PREPARED_PURE_VALUE_STRUCTURAL || !formal ||
        atom_has_vars(formal) || prepared_pure_metatype_name(formal))
        return false;
    *out = (PreparedPureCheckedType){.name = SYMBOL_ID_NONE, .type = formal};
    return true;
}

/* Whether two closed types differ in head path: a different symbol, or an
 * application of another length or whose first elements differ so.  A
 * variable, or a leaf that is no symbol, decides nothing. */
static bool prepared_pure_head_paths_differ(const Atom *a, const Atom *b) {
    for (uint32_t depth = 0u; a && b && depth < 64u; depth++) {
        if (a->kind == ATOM_VAR || b->kind == ATOM_VAR)
            return false;
        bool a_expr = a->kind == ATOM_EXPR, b_expr = b->kind == ATOM_EXPR;
        if (a_expr != b_expr)
            return true;
        if (!a_expr)
            return a->kind == ATOM_SYMBOL && b->kind == ATOM_SYMBOL &&
                a->sym_id != b->sym_id;
        if (a->expr.len != b->expr.len)
            return true;
        if (a->expr.len == 0u)
            return false;
        a = a->expr.elems[0];
        b = b->expr.elems[0];
    }
    return false;
}

/* A structural type is no value class's name, so a class and a structural
 * type always differ in head path. */
static bool prepared_pure_checked_types_differ(PreparedPureCheckedType a,
                                               PreparedPureCheckedType b) {
    if (a.type && b.type)
        return prepared_pure_head_paths_differ(a.type, b.type);
    if (!a.type && !b.type)
        return a.name != b.name;
    return true;
}

/* The checked range of a head whose answers are ground values of it: a
 * value class its return check or shown range holds, or a closed structural
 * range its version proves. */
static bool prepared_pure_result_checked(const CettaPreparedPureProgram *program,
                                         uint32_t index,
                                         PreparedPureCheckedType *out) {
    if (index >= program->head_len)
        return false;
    const PreparedPureHead *head = &program->heads[index];
    if (head->petta_range)
        return prepared_pure_class_checked(PREPARED_PURE_VALUE_STRUCTURAL,
                                           head->petta_range, out);
    return head->typed && head->range_class != PREPARED_PURE_VALUE_STRUCTURAL &&
        prepared_pure_class_checked(head->range_class, NULL, out);
}

/* PeTTa's ai profile: whether a call node answers nothing because an
 * argument at a checked closed formal is a call to a head whose declared
 * range has another head path, or because, in a tail position, its own
 * range has another head path than the range of the head whose body is
 * lowered.  No answer of such a call passes the check it feeds
 * (refutesGround_of_shape, refute_version), so it is compiled not to run. */
static bool prepared_pure_call_refuted(const PreparedPureCodeLowering *lowering,
                                       const PreparedPureNode *node, bool tail) {
    const CettaPreparedPureProgram *program = lowering->program;
    if (!program->refutes_by_shape || node->auxiliary >= program->head_len ||
        node->first_child > program->child_len ||
        node->child_count > program->child_len - node->first_child)
        return false;
    PreparedPureCheckedType formal, result;
    if (tail && lowering->head < program->head_len) {
        const PreparedPureHead *caller = &program->heads[lowering->head];
        if (prepared_pure_result_checked(program, node->auxiliary, &result) &&
            caller->typed &&
            (caller->petta_range
                ? prepared_pure_class_checked(PREPARED_PURE_VALUE_STRUCTURAL,
                                              caller->petta_range, &formal)
                : (caller->range_class != PREPARED_PURE_VALUE_STRUCTURAL &&
                   prepared_pure_class_checked(caller->range_class, NULL,
                                               &formal))) &&
            prepared_pure_checked_types_differ(result, formal))
            return true;
    }
    const PreparedPureHead *head = &program->heads[node->auxiliary];
    if (!head->typed || node->child_count != head->typed_arity)
        return false;
    for (uint32_t i = 0u; i < node->child_count; i++) {
        uint32_t child = program->children[node->first_child + i];
        if (child >= program->node_len ||
            program->nodes[child].kind != PREPARED_PURE_CALL)
            continue;
        if (prepared_pure_class_checked(
                program->value_classes[head->first_value_class + i],
                program->value_formals[head->first_value_class + i], &formal) &&
            prepared_pure_result_checked(program, program->nodes[child].auxiliary,
                                         &result) &&
            prepared_pure_checked_types_differ(result, formal))
            return true;
    }
    return false;
}

/* Whether compilation decides a call's structural argument check
 * (prepared_pure_structural_arguments_accepted), given the positions
 * `discharged` it already decides: HE, every structural argument
 * discharged or read by the open range's instance; PeTTa, a callee without
 * a trusted structural version, the head's call to itself, or every
 * structural argument discharged. */
static bool prepared_pure_structural_arguments_known(
    const PreparedPureCodeLowering *lowering, const PreparedPureNode *node,
    uint8_t discharged) {
    const CettaPreparedPureProgram *program = lowering->program;
    const PreparedPureHead *head = &program->heads[node->auxiliary];
    if (!head->he_structural &&
        (!head->self_trusted || lowering->head == node->auxiliary))
        return true;
    if (node->child_count != head->typed_arity)
        return false;
    const uint8_t *classes = &program->value_classes[head->first_value_class];
    for (uint32_t i = 0u; i < node->child_count; i++) {
        if (classes[i] != PREPARED_PURE_VALUE_STRUCTURAL)
            continue;
        if (head->he_structural && i < 64u &&
            ((head->instance_formals >> i) & 1u))
            continue;
        if (i >= 8u || !((discharged >> i) & 1u))
            return false;
    }
    return true;
}

/* The argument positions of a call whose structural check the types the
 * caller already knows decide, so the call site skips it.  HE: an argument
 * whose static type (prepared_pure_static_type) is the callee's closed
 * formal there passes the callee's check.  PeTTa: an argument the caller
 * itself holds at the same formal (prepared_pure_petta_slot_at_formal). */
static uint8_t prepared_pure_discharged_arguments(
    const PreparedPureCodeLowering *lowering, const PreparedPureNode *node) {
    const CettaPreparedPureProgram *program = lowering->program;
    if (node->auxiliary >= program->head_len ||
        node->first_child > program->child_len ||
        node->child_count > program->child_len - node->first_child)
        return 0u;
    const PreparedPureHead *callee = &program->heads[node->auxiliary];
    if (callee->self_trusted) {
        uint8_t mask = 0u;
        for (uint32_t j = 0u; j < node->child_count && j < 8u &&
                 j < callee->typed_arity; j++) {
            Atom *formal = program->value_formals[callee->first_value_class + j];
            if (program->value_classes[callee->first_value_class + j] ==
                    PREPARED_PURE_VALUE_STRUCTURAL &&
                formal && !atom_has_vars(formal) &&
                prepared_pure_petta_slot_at_formal(
                    lowering, program->children[node->first_child + j], formal))
                mask |= (uint8_t)(1u << j);
        }
        return mask;
    }
    if (!callee->he_structural)
        return 0u;
    uint8_t mask = 0u;
    Arena scratch;
    arena_init(&scratch);
    for (uint32_t j = 0u; j < node->child_count && j < 8u &&
             j < callee->typed_arity; j++) {
        if (program->value_classes[callee->first_value_class + j] !=
                PREPARED_PURE_VALUE_STRUCTURAL)
            continue;
        Atom *formal = program->value_formals[callee->first_value_class + j];
        if (!formal)
            continue;
        /* HE's check: the argument's one typing unifies with the formal,
         * for every typing the argument may have (an open formal read
         * freshly, as each call reads it: its variables are its own). */
        PreparedPureTypeSet types;
        bool checked = true;
        prepared_pure_static_types(lowering, &scratch,
            program->children[node->first_child + j], 0u, &types, &checked);
        bool fits = types.known && types.count > 0u;
        for (uint8_t t = 0u; fits && t < types.count; t++) {
            Bindings unifier;
            bindings_init(&unifier);
            Atom *member = cetta_instantiate_frame_syntax(&scratch,
                                                          types.types[t]);
            Atom *read = atom_has_vars(formal)
                ? cetta_instantiate_frame_syntax(&scratch, formal) : formal;
            fits = member && read && (atom_eq(member, read) ||
                              match_types(member, read, &unifier, &scratch));
            bindings_free(&unifier);
        }
        if (fits)
            mask |= (uint8_t)(1u << j);
    }
    arena_free(&scratch);
    return mask;
}

/* Lower one node into code that puts its value in `destination`, or, in
 * tail position, answers it for the body. */
static bool prepared_pure_code_node(
    PreparedPureCodeLowering *lowering, uint32_t node_index, bool tail,
    uint32_t destination, uint32_t depth) {
    CettaPreparedPureProgram *program = lowering->program;
    if (node_index >= program->node_len ||
        depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return false;
    PreparedPureNode node = program->nodes[node_index];
    switch (node.kind) {
    case PREPARED_PURE_LITERAL:
    case PREPARED_PURE_SLOT:
    case PREPARED_PURE_ENTRY_ARGUMENT: {
        uint32_t operand = 0u;
        return prepared_pure_code_operand(
                   lowering, node_index, depth, &operand) &&
            prepared_pure_code_emit(
                program,
                (PreparedPureCode){
                    .kind = tail ? PREPARED_PURE_CODE_RETURN
                                 : PREPARED_PURE_CODE_MOVE,
                    .destination = destination,
                },
                &operand, 1u, NULL);
    }
    case PREPARED_PURE_BUILD:
    case PREPARED_PURE_TYPED_BUILD:
    case PREPARED_PURE_REGISTER:
    case PREPARED_PURE_INTRINSIC:
    case PREPARED_PURE_OBSERVE: {
        if (node.kind == PREPARED_PURE_REGISTER && node.child_count == 2u &&
            node.first_child < program->child_len &&
            2u <= program->child_len-node.first_child &&
            program->children[node.first_child] < program->node_len &&
            program->children[node.first_child+1u] < program->node_len &&
            (program->nodes[program->children[node.first_child]].kind == PREPARED_PURE_REGISTER ||
             program->nodes[program->children[node.first_child+1u]].kind == PREPARED_PURE_REGISTER) &&
            !prepared_pure_scalar_tree_reference_enabled()) {
            uint32_t locals[PREPARED_PURE_INLINE_NODES];
            uint32_t tape[PREPARED_PURE_INLINE_NODES], tape_count = 0u;
            bool floating = false;
            uint32_t count = 0u, operations = 0u;
            uint32_t budget = PREPARED_PURE_INLINE_NODES;
            if (prepared_pure_code_scalar_tree(lowering, node_index,
                    PREPARED_PURE_INLINE_DEPTH, &budget, &operations,
                    locals, &count, tape, &tape_count, &floating) &&
                operations > 1u && floating) {
                uint32_t compact[PREPARED_PURE_INLINE_NODES*3u], op_count = 0u;
                if (!prepared_pure_scalar_registers(program,tape,tape_count,compact,&op_count))
                    return false;
                uint32_t words = op_count*3u;
                if (program->scalar_code_len > UINT32_MAX-words ||
                    !prepared_pure_reserve((void **)&program->scalar_code,
                        sizeof(*program->scalar_code), &program->scalar_code_cap,
                        program->scalar_code_len+words)) return false;
                uint32_t first = (uint32_t)program->scalar_code_len;
                memcpy(program->scalar_code+first,compact,words*sizeof(*compact));
                program->scalar_code_len += words;
                return prepared_pure_code_emit(program,
                    (PreparedPureCode){.kind = PREPARED_PURE_CODE_SCALAR_TREE,
                        .destination = destination, .auxiliary = node_index,
                        .target = first, .scalar_count = (uint8_t)op_count,
                        .returns = tail}, locals, count, NULL);
            }
        }
        uint32_t *operands = NULL;
        if (!prepared_pure_code_operands(
                lowering, node.first_child, node.child_count, depth,
                &operands))
            return false;
        const PreparedPureNode *head =
            node.child_count > 0u
                ? &program->nodes[program->children[node.first_child]]
                : NULL;
        bool expression = (node.kind == PREPARED_PURE_TYPED_BUILD ||
                           (node.kind == PREPARED_PURE_BUILD &&
                            node.auxiliary == 0u)) &&
            head &&
            head->kind == PREPARED_PURE_LITERAL &&
            prepared_pure_constructs_expression(
                program, head->atom, node.child_count);
        uint8_t kind = expression
            ? PREPARED_PURE_CODE_BUILD_EXPRESSION
            : node.kind == PREPARED_PURE_BUILD ||
              node.kind == PREPARED_PURE_TYPED_BUILD
            ? PREPARED_PURE_CODE_BUILD
            : node.kind == PREPARED_PURE_REGISTER
            ? PREPARED_PURE_CODE_REGISTER
            : node.kind == PREPARED_PURE_INTRINSIC
            ? PREPARED_PURE_CODE_INTRINSIC
            : PREPARED_PURE_CODE_OBSERVE;
        uint32_t head_index = 0u;
        if (expression) {
            if (program->code_head_len >= UINT32_MAX ||
                !prepared_pure_reserve(
                    (void **)&program->code_heads,
                    sizeof(*program->code_heads), &program->code_head_cap,
                    program->code_head_len + 1u)) {
                free(operands);
                return false;
            }
            head_index = (uint32_t)program->code_head_len++;
            atom_expr_head_init(&program->code_heads[head_index], head->atom);
        }
        bool ok = prepared_pure_code_emit(
            program,
            (PreparedPureCode){
                .kind = kind,
                .destination = destination,
                .auxiliary = node_index,
                .target = head_index,
                .returns = tail,
                .discharged = node.kind == PREPARED_PURE_TYPED_BUILD &&
                    prepared_pure_static_build_type(lowering, node_index),
            },
            operands, node.child_count, NULL);
        free(operands);
        return ok;
    }
    case PREPARED_PURE_IF: {
        if (node.child_count != 3u || node.first_child > program->child_len ||
            3u > program->child_len - node.first_child)
            return false;
        uint32_t condition_node = program->children[node.first_child];
        uint32_t then_node = program->children[node.first_child + 1u];
        uint32_t else_node = program->children[node.first_child + 2u];
        uint32_t branch = 0u;
        uint32_t join = 0u;
        if (condition_node >= program->node_len)
            return false;
        const PreparedPureNode *condition =
            &program->nodes[condition_node];
        bool emitted = false;
        uint32_t bind_body = 0u;
        if (condition->kind == PREPARED_PURE_OBSERVE &&
            prepared_pure_test_binds(
                program, condition, then_node, &bind_body)) {
            /* The pattern test and the then branch's bind of the same
             * pattern to the same value, as one match. */
            uint32_t bound = 0u;
            emitted = prepared_pure_code_operand(
                          lowering, program->children[condition->first_child],
                          depth + 1u, &bound) &&
                prepared_pure_code_emit(
                    program,
                    (PreparedPureCode){
                        .kind = PREPARED_PURE_CODE_MATCH_ELSE,
                        .auxiliary = program->nodes[then_node].auxiliary,
                    },
                    &bound, 1u, &branch);
            then_node = bind_body;
        } else if (condition->kind == PREPARED_PURE_REGISTER &&
            condition->child_count == 2u) {
            /* The condition's register operation and the branch on its
             * value, as one instruction. */
            uint32_t *operands = NULL;
            emitted = prepared_pure_code_operands(
                          lowering, condition->first_child, 2u, depth + 1u,
                          &operands) &&
                prepared_pure_code_emit(
                    program,
                    (PreparedPureCode){
                        .kind = PREPARED_PURE_CODE_BRANCH_REGISTER,
                        .auxiliary = condition_node,
                    },
                    operands, 2u, &branch);
            free(operands);
            if (!emitted)
                return false;
        } else {
            uint32_t value = 0u;
            emitted = prepared_pure_code_operand(
                          lowering, condition_node, depth + 1u, &value) &&
                prepared_pure_code_emit(
                    program,
                    (PreparedPureCode){.kind = PREPARED_PURE_CODE_BRANCH},
                    &value, 1u, &branch);
        }
        if (!emitted ||
            !prepared_pure_code_node(
                lowering, then_node, tail, destination, depth + 1u) ||
            (!tail &&
             !prepared_pure_code_emit(
                 program,
                 (PreparedPureCode){.kind = PREPARED_PURE_CODE_JUMP},
                 NULL, 0u, &join)))
            return false;
        program->code[branch].target = (uint32_t)program->code_len;
        if (!prepared_pure_code_node(
                lowering, else_node, tail, destination, depth + 1u))
            return false;
        if (!tail)
            program->code[join].target = (uint32_t)program->code_len;
        return true;
    }
    case PREPARED_PURE_BIND: {
        if (node.child_count != 2u ||
            node.auxiliary >= program->bind_pattern_len ||
            node.first_child > program->child_len ||
            2u > program->child_len - node.first_child)
            return false;
        uint32_t producer = program->children[node.first_child];
        const PreparedPureNode *made = &program->nodes[producer];
        /* decons-atom met by a pattern of two fresh variables binds them to
         * its parts; the pair is never built. */
        bool decons_pair =
            program->bind_patterns[node.auxiliary].fresh_tuple &&
            program->bind_patterns[node.auxiliary].pattern->expr.len == 2u &&
            made->kind == PREPARED_PURE_INTRINSIC &&
            made->intrinsic_instruction ==
                CETTA_GSLT_PREPARED_PURE_INTRINSIC_DECONSTRUCT_NONEMPTY_EXPRESSION &&
            made->child_count == 1u && made->first_child < program->child_len;
        uint32_t bound = 0u;
        if (!prepared_pure_code_operand(
                lowering,
                decons_pair ? program->children[made->first_child] : producer,
                depth + 1u, &bound) ||
            !prepared_pure_code_emit(
                program,
                (PreparedPureCode){
                    .kind = decons_pair ? PREPARED_PURE_CODE_DECONS_MATCH
                                        : PREPARED_PURE_CODE_MATCH,
                    .auxiliary = node.auxiliary,
                    .target = decons_pair ? producer : 0u,
                },
                &bound, 1u, NULL))
            return false;
        /* A variable pattern binds its local to the bound value, in the
         * body's scope. */
        const PreparedPureBindPattern *pattern =
            &program->bind_patterns[node.auxiliary];
        uint32_t local = UINT32_MAX, outer = UINT32_MAX;
        if (lowering->bound_by && pattern->pattern &&
            pattern->pattern->kind == ATOM_VAR && pattern->var_count == 1u &&
            program->bind_vars[pattern->first_var].slot < lowering->local_count) {
            local = program->bind_vars[pattern->first_var].slot;
            outer = lowering->bound_by[local];
            lowering->bound_by[local] = program->children[node.first_child];
        }
        bool ok = prepared_pure_code_node(
            lowering, program->children[node.first_child + 1u], tail,
            destination, depth + 1u);
        if (local != UINT32_MAX)
            lowering->bound_by[local] = outer;
        return ok;
    }
    case PREPARED_PURE_ZERO:
        return prepared_pure_code_emit(
            program, (PreparedPureCode){.kind = PREPARED_PURE_CODE_FAIL},
            NULL, 0u, NULL);
    case PREPARED_PURE_DECLINE:
        return prepared_pure_code_emit(
            program, (PreparedPureCode){.kind = PREPARED_PURE_CODE_DECLINE},
            NULL, 0u, NULL);
    case PREPARED_PURE_CALL: {
        /* In an answer producer, code runs only regions that cannot
         * choose, whose calls are all to determinate heads. */
        if (node.auxiliary >= program->head_len || node.child_count > 64u ||
            !node.call_arguments_are_values ||
            (program->answer_producer &&
             !(program->has_native_calls
                 ? program->heads[node.auxiliary].unique_match
                 : program->heads[node.auxiliary].deterministic)))
            return false;
        if (prepared_pure_call_refuted(lowering, &node, tail)) {
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_PREPARED_PURE_REFUTED_CALL);
            return prepared_pure_code_emit(
                program, (PreparedPureCode){.kind = PREPARED_PURE_CODE_FAIL},
                NULL, 0u, NULL);
        }
        uint32_t *operands = NULL;
        if (!prepared_pure_code_operands(
                lowering, node.first_child, node.child_count, depth,
                &operands))
            return false;
        uint8_t discharged = prepared_pure_discharged_arguments(
            lowering, &node);
        bool ok = prepared_pure_code_emit(
            program,
            (PreparedPureCode){
                .kind = tail ? PREPARED_PURE_CODE_TAIL_CALL
                             : PREPARED_PURE_CODE_CALL,
                .destination = destination,
                .auxiliary = node.auxiliary,
                .discharged = discharged,
                .typed_arguments_known =
                    prepared_pure_typed_arguments_known(program, &node),
                .structural_arguments_known =
                    prepared_pure_structural_arguments_known(
                        lowering, &node, discharged),
            },
            operands, node.child_count, NULL);
        free(operands);
        return ok;
    }
    default:
        return false;
    }
}

/* Liveness over a body's registers, one bit each. */
static void prepared_pure_code_live_set(
    uint64_t *set, uint32_t reg) {
    set[reg / 64u] |= UINT64_C(1) << (reg % 64u);
}

static void prepared_pure_code_live_clear(
    uint64_t *set, uint32_t reg) {
    set[reg / 64u] &= ~(UINT64_C(1) << (reg % 64u));
}

/* Record, for each call of the body code[start, end), the registers the
 * body reads after the call returns.  One backward pass: every jump of a
 * body goes forward.  An instruction reads its register operands, and a
 * let pattern also the locals it compares against; it writes its
 * destination, and a let pattern the locals it binds. */
static bool prepared_pure_code_liveness(
    CettaPreparedPureProgram *program, uint32_t start, uint32_t end,
    uint32_t register_count) {
    size_t words = register_count / 64u + 1u;
    size_t rows = (size_t)(end - start) + 1u;
    uint64_t *live_in = calloc(rows * words, sizeof(*live_in));
    uint64_t *out = malloc(words * sizeof(*out));
    if (!live_in || !out) {
        free(out);
        free(live_in);
        return false;
    }
    bool ok = true;
    for (uint32_t index = end; ok && index-- > start;) {
        PreparedPureCode *code = &program->code[index];
        memset(out, 0, words * sizeof(*out));
        bool falls_through = code->kind != PREPARED_PURE_CODE_RETURN &&
            code->kind != PREPARED_PURE_CODE_DECLINE &&
            code->kind != PREPARED_PURE_CODE_FAIL &&
            code->kind != PREPARED_PURE_CODE_TAIL_CALL &&
            code->kind != PREPARED_PURE_CODE_JUMP && !code->returns;
        bool jumps = code->kind == PREPARED_PURE_CODE_JUMP ||
            code->kind == PREPARED_PURE_CODE_BRANCH ||
            code->kind == PREPARED_PURE_CODE_BRANCH_REGISTER ||
            code->kind == PREPARED_PURE_CODE_MATCH_ELSE;
        bool matches = code->kind == PREPARED_PURE_CODE_MATCH ||
            code->kind == PREPARED_PURE_CODE_MATCH_ELSE ||
            code->kind == PREPARED_PURE_CODE_DECONS_MATCH;
        if (falls_through) {
            const uint64_t *next = &live_in[(size_t)(index + 1u - start) * words];
            for (size_t w = 0u; w < words; w++)
                out[w] |= next[w];
        }
        /* A match binds its locals on the way it continues, and a
         * MATCH_ELSE only there: its mismatch leaves them for `target`.
         * The locals it compares against it reads either way. */
        const PreparedPureBindPattern *bind_pattern = NULL;
        if (matches) {
            bind_pattern = &program->bind_patterns[code->auxiliary];
            if (bind_pattern->first_var > program->bind_var_len ||
                bind_pattern->var_count >
                    program->bind_var_len - bind_pattern->first_var) {
                ok = false;
                break;
            }
            for (uint32_t i = 0u; i < bind_pattern->var_count; i++) {
                const PreparedPureBindVar *binding =
                    &program->bind_vars[bind_pattern->first_var + i];
                if (binding->slot >= register_count) {
                    ok = false;
                    break;
                }
                if (!binding->prebound)
                    prepared_pure_code_live_clear(out, binding->slot);
            }
            if (!ok)
                break;
        }
        if (jumps) {
            if (code->target <= index || code->target > end) {
                ok = false;
                break;
            }
            const uint64_t *next =
                &live_in[(size_t)(code->target - start) * words];
            for (size_t w = 0u; w < words; w++)
                out[w] |= next[w];
        }
        bool writes = !code->returns &&
            (code->kind == PREPARED_PURE_CODE_MOVE ||
             code->kind == PREPARED_PURE_CODE_BUILD ||
             code->kind == PREPARED_PURE_CODE_BUILD_EXPRESSION ||
             code->kind == PREPARED_PURE_CODE_REGISTER ||
             code->kind == PREPARED_PURE_CODE_SCALAR_TREE ||
             code->kind == PREPARED_PURE_CODE_INTRINSIC ||
             code->kind == PREPARED_PURE_CODE_OBSERVE ||
             code->kind == PREPARED_PURE_CODE_CALL);
        if (writes && code->destination >= register_count) {
            ok = false;
            break;
        }
        if (writes)
            prepared_pure_code_live_clear(out, code->destination);
        if (program->has_native_calls ||
            code->kind == PREPARED_PURE_CODE_CALL ||
            code->kind == PREPARED_PURE_CODE_TAIL_CALL) {
            uint32_t count = 0u;
            if (code->kind != PREPARED_PURE_CODE_TAIL_CALL && !code->returns) {
                for (uint32_t reg = 0u; reg < register_count; reg++)
                    count += (out[reg / 64u] >> (reg % 64u)) & 1u;
            }
            if (program->code_live_len > UINT32_MAX - count ||
                !prepared_pure_reserve(
                    (void **)&program->code_live, sizeof(*program->code_live),
                    &program->code_live_cap,
                    program->code_live_len + (count ? count : 1u))) {
                ok = false;
                break;
            }
            code->first_live = (uint32_t)program->code_live_len;
            code->live_count = count;
            for (uint32_t reg = 0u; count > 0u && reg < register_count; reg++) {
                if ((out[reg / 64u] >> (reg % 64u)) & 1u)
                    program->code_live[program->code_live_len++] = reg;
            }
        }
        if (bind_pattern) {
            for (uint32_t i = 0u; i < bind_pattern->var_count; i++) {
                const PreparedPureBindVar *binding =
                    &program->bind_vars[bind_pattern->first_var + i];
                if (binding->prebound)
                    prepared_pure_code_live_set(out, binding->slot);
            }
        }
        const uint32_t *operands =
            &program->code_operands[code->first_operand];
        for (uint32_t i = 0u; ok && i < code->operand_count; i++) {
            if (operands[i] & PREPARED_PURE_CODE_LITERAL)
                continue;
            if (operands[i] >= register_count) {
                ok = false;
                break;
            }
            prepared_pure_code_live_set(out, operands[i]);
        }
        memcpy(&live_in[(size_t)(index - start) * words], out,
               words * sizeof(*out));
    }
    free(out);
    free(live_in);
    return ok;
}

static bool prepared_pure_code_add_bind(
    CettaPreparedPureProgram *program, uint32_t local, uint32_t source,
    uint32_t field) {
    if (!prepared_pure_reserve(
            (void **)&program->code_binds, sizeof(*program->code_binds),
            &program->code_bind_cap, program->code_bind_len + 1u))
        return false;
    program->code_binds[program->code_bind_len++] = (PreparedPureCodeBind){
        .local = local, .source = source, .field = field,
    };
    return true;
}

/* Whether `equation` can be entered with its first `key_ops` match ops
 * decided (prepared_pure_direct_entry): by its arguments binding its
 * variables in turn, or by its compiled match. */
static bool prepared_pure_code_enterable(
    const CettaPreparedPureProgram *program,
    const PreparedPureEquation *equation, uint32_t key_ops) {
    if (equation->arity > 64u)
        return false;
    /* Arguments that are all variables are bound in turn; a repeated one
     * is compared by the general matcher (prepared_pure_match_into). */
    if (key_ops == 0u && equation->variable_arguments)
        return !equation->repeated_variables &&
            equation->first_argument_slot <= program->argument_slot_len &&
            equation->arity <=
                program->argument_slot_len - equation->first_argument_slot;
    return equation->compiled_match &&
        equation->match_register_count <=
            PREPARED_PURE_MATCH_MAX_REGISTERS &&
        equation->match_op_count >= key_ops &&
        equation->first_match_op <= program->match_op_len &&
        equation->match_op_count <=
            program->match_op_len - equation->first_match_op;
}

/* Where register `reg` of an equation's compiled match comes from when the
 * key row `keys` (at the first `positions` arguments) has been admitted:
 * argument `reg`, or field `*field_out` of the argument `*source_out`
 * whose key's expression test loaded it.  False for any other register. */
static bool prepared_pure_ready_register_source(
    const CettaPreparedPureProgram *program,
    const PreparedPureEquation *equation,
    const PreparedPureArgumentKey *keys, uint32_t positions, uint32_t reg,
    uint32_t *source_out, uint32_t *field_out) {
    if (reg < equation->arity) {
        *source_out = reg;
        *field_out = UINT32_MAX;
        return true;
    }
    const PreparedPureMatchOp *first =
        &program->match_ops[equation->first_match_op];
    const PreparedPureMatchOp *end = first + equation->match_op_count;
    for (const PreparedPureMatchOp *op = first; op < end; op++) {
        if (op->kind != PREPARED_PURE_MATCH_OP_EXPR ||
            op->source >= positions || keys[op->source].length == 0u ||
            keys[op->source].length != op->length)
            continue;
        if (reg >= op->operand && reg - op->operand < op->length) {
            *source_out = op->source;
            *field_out = reg - op->operand;
            return true;
        }
    }
    return false;
}

/* Whether `op` is a test that admitting the key row `keys` has decided:
 * an argument's symbol, or the length of an argument's expression with the
 * test of its head that follows it. */
static bool prepared_pure_code_key_op(
    const PreparedPureMatchOp *op, const PreparedPureMatchOp *end,
    const PreparedPureArgumentKey *keys, uint32_t positions,
    uint32_t *skip_out) {
    *skip_out = 1u;
    if (op->source >= positions || keys[op->source].symbol == SYMBOL_ID_NONE)
        return false;
    const PreparedPureArgumentKey *key = &keys[op->source];
    if (op->kind == PREPARED_PURE_MATCH_OP_ATOM)
        return key->length == 0u && op->literal &&
            op->literal->kind == ATOM_SYMBOL &&
            op->literal->sym_id == key->symbol;
    if (op->kind != PREPARED_PURE_MATCH_OP_EXPR || key->length == 0u ||
        op->length != key->length || op + 1 >= end ||
        op[1].kind != PREPARED_PURE_MATCH_OP_ATOM ||
        op[1].source != op->operand || !op[1].literal ||
        op[1].literal->kind != ATOM_SYMBOL ||
        op[1].literal->sym_id != key->symbol)
        return false;
    *skip_out = 2u;
    return true;
}

/* Record how a call enters `equation`, whose group's key row `keys` at the
 * first `positions` arguments has been admitted (none for a head's only
 * equation).  The compact form binds each variable from an argument or a
 * field of one when every other op of the compiled match is a test the
 * admitted keys decided (prepared_pure_direct_entry makes those tests, and
 * binds the same variables); otherwise the match ops run from the first
 * key's tests on.  False when the binds cannot be stored. */
static bool prepared_pure_code_enter_equation(
    CettaPreparedPureProgram *program, PreparedPureEquation *equation,
    const PreparedPureArgumentKey *keys, uint32_t positions) {
    const PreparedPureArgumentKey none = {.symbol = SYMBOL_ID_NONE};
    const PreparedPureArgumentKey *key = positions ? &keys[0] : &none;
    uint32_t key_ops = key->symbol == SYMBOL_ID_NONE
        ? 0u : key->length > 0u ? 2u : 1u;
    equation->code_key_ops = key_ops;
    equation->code_key_length = key_ops > 0u ? key->length : 0u;
    equation->code_binds = false;
    equation->first_bind = (uint32_t)program->code_bind_len;
    equation->bind_count = 0u;
    equation->bind_field_count = 0u;
    if (key_ops == 0u && equation->variable_arguments &&
        !equation->repeated_variables) {
        for (uint32_t i = 0u; i < equation->arity; i++) {
            uint32_t local = program->argument_slots[
                equation->first_argument_slot + i];
            if (local >= equation->pattern_var_count ||
                !prepared_pure_code_add_bind(program, local, i, UINT32_MAX))
                return false;
        }
        equation->bind_count = equation->arity;
        equation->code_binds = true;
        return true;
    }
    if (positions == 0u || !equation->compiled_match)
        return true;
    const PreparedPureMatchOp *first =
        &program->match_ops[equation->first_match_op];
    const PreparedPureMatchOp *end = first + equation->match_op_count;
    /* Every op is a decided key test or binds a fresh variable from an
     * argument or a keyed argument's field. */
    for (const PreparedPureMatchOp *op = first; op < end;) {
        uint32_t skip = 1u;
        uint32_t source = 0u;
        uint32_t field = 0u;
        if (prepared_pure_code_key_op(op, end, keys, positions, &skip)) {
            op += skip;
            continue;
        }
        if (op->kind != PREPARED_PURE_MATCH_OP_BIND ||
            op->operand >= equation->pattern_var_count ||
            !prepared_pure_ready_register_source(
                program, equation, keys, positions, op->source, &source,
                &field))
            /* Not the compact form: the match ops enter it. */
            return true;
        op++;
    }
    /* Each bind binds a distinct fresh variable, so the binds may be made
     * in any order: the fields' first, then the arguments'. */
    for (int pass = 0; pass < 2; pass++) {
        for (const PreparedPureMatchOp *op = first; op < end;) {
            uint32_t skip = 1u;
            if (prepared_pure_code_key_op(op, end, keys, positions, &skip)) {
                op += skip;
                continue;
            }
            uint32_t source = 0u;
            uint32_t field = 0u;
            (void)prepared_pure_ready_register_source(
                program, equation, keys, positions, op->source, &source,
                &field);
            bool is_field = field != UINT32_MAX;
            if (is_field == (pass == 0)) {
                if (!prepared_pure_code_add_bind(
                        program, op->operand, source, field))
                    return false;
                if (is_field)
                    equation->bind_field_count++;
            }
            op++;
        }
    }
    equation->bind_count =
        (uint32_t)program->code_bind_len - equation->first_bind;
    equation->code_binds = true;
    return true;
}

/* How calls of `head` enter (PreparedPureCodeEntry), with how each of its
 * equations is entered.  prepared_pure_direct_entry makes the same choice
 * at each call and binds the same locals. */
static bool prepared_pure_code_entry(
    CettaPreparedPureProgram *program, const PreparedPureHead *head,
    PreparedPureCodeEntry *entry_out) {
    *entry_out = (PreparedPureCodeEntry){
        .kind = PREPARED_PURE_CODE_ENTRY_GENERAL,
    };
    if (!head->compiled || head->equation_count == 0u ||
        head->first_equation > program->equation_len ||
        head->equation_count >
            program->equation_len - head->first_equation)
        return true;
    if (head->equation_count == 1u) {
        PreparedPureEquation *equation =
            &program->equations[head->first_equation];
        if (!prepared_pure_code_enterable(program, equation, 0u))
            return true;
        if (!prepared_pure_code_enter_equation(program, equation, NULL, 0u))
            return false;
        *entry_out = (PreparedPureCodeEntry){
            .kind = PREPARED_PURE_CODE_ENTRY_SINGLE,
            .arity = equation->arity,
            .target = head->first_equation,
        };
        return true;
    }
    if (!head->keyed || head->first_decision >= program->decision_len)
        return true;
    const PreparedPureDecisionProgram *decision =
        &program->decisions[head->first_decision];
    uint32_t positions = decision->key_positions;
    if (decision->selector || !decision->keyed || positions == 0u ||
        positions > PREPARED_PURE_KEY_MAX_POSITIONS ||
        decision->arity == 0u || decision->arity > 64u ||
        decision->arity < positions ||
        decision->first_key > program->argument_key_len ||
        (size_t)decision->equation_count * positions >
            program->argument_key_len - decision->first_key)
        return true;
    for (uint32_t i = 0u; i < decision->equation_count; i++) {
        const PreparedPureArgumentKey *key =
            &program->argument_keys[decision->first_key + i * positions];
        if (key->equation >= program->equation_len)
            return true;
        const PreparedPureEquation *equation =
            &program->equations[key->equation];
        uint32_t key_ops = key->symbol == SYMBOL_ID_NONE
            ? 0u : key->length > 0u ? 2u : 1u;
        if (equation->arity != decision->arity ||
            !prepared_pure_code_enterable(program, equation, key_ops))
            return true;
    }
    for (uint32_t i = 0u; i < decision->equation_count; i++) {
        const PreparedPureArgumentKey *key =
            &program->argument_keys[decision->first_key + i * positions];
        if (!prepared_pure_code_enter_equation(
                program, &program->equations[key->equation], key,
                positions))
            return false;
    }
    *entry_out = (PreparedPureCodeEntry){
        .kind = PREPARED_PURE_CODE_ENTRY_KEYED,
        .arity = decision->arity,
        .decision = head->first_decision,
    };
    return true;
}

/* Lower `node` as a body whose first `local_count` registers are its
 * locals, and record which registers each of its calls' continuations
 * read.  A body `owned` by its activation may end in a tail call, whose
 * callee takes over those registers.  An answer producer's step does not
 * own them: the cursor reads its frame's slots after the step, so the
 * step's value is computed into a register of its own and returned. */
static bool prepared_pure_lower_code_body(
    CettaPreparedPureProgram *program, uint32_t node, uint32_t local_count,
    uint32_t entry_argument_count, bool root, bool owned,
    uint32_t *first_code_out, uint32_t *register_count_out,
    const PreparedPureEquation *equation, uint32_t head) {
    if (local_count >= PREPARED_PURE_MAX_SLOTS ||
        entry_argument_count > PREPARED_PURE_MAX_SLOTS - local_count - 1u)
        return false;
    PreparedPureCodeLowering lowering = {
        .program = program,
        .local_count = local_count,
        .entry_base = local_count,
        .root = root,
        .next_register = local_count + entry_argument_count,
        .equation = equation,
        .head = head,
        .bound_by = local_count > 0u
            ? malloc(sizeof(uint32_t) * local_count) : NULL,
    };
    if (local_count > 0u && !lowering.bound_by)
        return false;
    for (uint32_t i = 0u; i < local_count; i++)
        lowering.bound_by[i] = UINT32_MAX;
    uint32_t first_code = (uint32_t)program->code_len;
    uint32_t value = lowering.next_register;
    if (!owned)
        lowering.next_register++;
    bool lowered = owned
        ? prepared_pure_code_node(&lowering, node, true, 0u, 0u)
        : prepared_pure_code_node(&lowering, node, false, value, 0u) &&
              prepared_pure_code_emit(
                  program,
                  (PreparedPureCode){.kind = PREPARED_PURE_CODE_RETURN},
                  &value, 1u, NULL);
    free(lowering.bound_by);
    if (!lowered ||
        !prepared_pure_code_liveness(
            program, first_code, (uint32_t)program->code_len,
            lowering.next_register))
        return false;
    *first_code_out = first_code;
    *register_count_out = lowering.next_register;
    return true;
}

/* Native-aware register execution is a lowering of the continuation steps,
 * not a second lowering of the source tree. Logical slots keep their exact
 * coordinates; only short-lived constructor operands need extra registers. */
static __attribute__((noinline, cold)) bool prepared_pure_lower_native_code(CettaPreparedPureProgram *program) {
    /* The cursor already selected this equation. Other equations remain
     * cursor alternatives; calls from code still require a unique match,
     * or transfer their ready call and return frames to that cursor. */
    for (size_t e = 0u; e < program->equation_len; e++) {
        PreparedPureBody *body = &program->equations[e].body;
        body->register_entry = true;
        for (uint32_t index = 0u; index < body->step_count; index++) {
            const PreparedPureStep *step = &program->steps[body->first_step + index];
            if ((step->kind == PREPARED_PURE_STEP_CALL || step->kind == PREPARED_PURE_STEP_TAIL) &&
                !program->heads[step->auxiliary].unique_match)
                body->register_entry = false;
        }
        uint32_t start = (uint32_t)program->code_len;
        uint32_t *positions = calloc((size_t)body->step_count + 1u, sizeof(*positions));
        if (!positions)
            return false;
        /* Native code runs under no one head's parameters: no call is the
         * head's call to itself, and no slot takes a parameter's type. */
        PreparedPureCodeLowering lowering = {.program = program,
            .local_count = body->frame_slot_count,
            .next_register = body->frame_slot_count,
            .head = UINT32_MAX};
        bool ok = true;
        for (uint32_t k = 0u; ok && k < body->step_count; k++) {
            uint32_t pc = body->first_step + k;
            const PreparedPureStep step = program->steps[pc];
            uint32_t first = (uint32_t)program->code_len;
            positions[k] = first;
            switch (step.kind) {
            case PREPARED_PURE_STEP_EVAL:
            case PREPARED_PURE_STEP_RETURN:
            case PREPARED_PURE_STEP_NATIVE:
                ok = prepared_pure_code_node(&lowering, step.node,
                    step.kind == PREPARED_PURE_STEP_RETURN ||
                        (step.kind == PREPARED_PURE_STEP_NATIVE && step.auxiliary),
                    step.slot, 0u);
                break;
            case PREPARED_PURE_STEP_CALL:
            case PREPARED_PURE_STEP_TAIL: {
                uint32_t *operands = NULL;
                ok = step.arity <= 64u && prepared_pure_reserve(
                    (void **)&program->code_operands, sizeof(*program->code_operands),
                    &program->code_operand_cap, program->code_operand_len + step.arity + 1u);
                operands = ok ? malloc(sizeof(*operands) * (step.arity ? step.arity : 1u)) : NULL;
                ok = operands != NULL;
                for (uint32_t i = 0u; ok && i < step.arity; i++)
                    ok = prepared_pure_code_operand(&lowering,
                        program->step_arguments[step.first_argument + i], 0u, &operands[i]);
                if (ok)
                    ok = prepared_pure_code_emit(program, (PreparedPureCode){
                        .kind = step.kind == PREPARED_PURE_STEP_TAIL
                            ? PREPARED_PURE_CODE_TAIL_CALL : PREPARED_PURE_CODE_CALL,
                        .destination = step.slot, .auxiliary = step.auxiliary},
                        operands, step.arity, NULL);
                free(operands);
                break;
            }
            case PREPARED_PURE_STEP_MATCH:
                ok = prepared_pure_code_emit(program, (PreparedPureCode){
                    .kind = PREPARED_PURE_CODE_MATCH, .auxiliary = step.auxiliary},
                    &step.slot, 1u, NULL);
                break;
            case PREPARED_PURE_STEP_MATCH_ELSE:
                ok = prepared_pure_code_emit(program, (PreparedPureCode){
                    .kind = PREPARED_PURE_CODE_MATCH_ELSE,
                    .auxiliary = step.auxiliary, .target = step.target},
                    &step.slot, 1u, NULL);
                break;
            case PREPARED_PURE_STEP_BRANCH:
                ok = prepared_pure_code_emit(program, (PreparedPureCode){
                    .kind = PREPARED_PURE_CODE_BRANCH, .target = step.target},
                    &step.slot, 1u, NULL);
                break;
            case PREPARED_PURE_STEP_JUMP:
                ok = prepared_pure_code_emit(program, (PreparedPureCode){
                    .kind = PREPARED_PURE_CODE_JUMP, .target = step.target}, NULL, 0u, NULL);
                break;
            case PREPARED_PURE_STEP_FAIL:
                ok = prepared_pure_code_emit(program, (PreparedPureCode){
                    .kind = PREPARED_PURE_CODE_FAIL}, NULL, 0u, NULL);
                break;
            default:
                ok = false;
                break;
            }
            if (ok)
                ok = prepared_pure_reserve((void **)&program->code_steps,
                    sizeof(*program->code_steps), &program->code_step_cap, program->code_len);
            for (size_t i = first; ok && i < program->code_len; i++)
                program->code_steps[i] = pc;
        }
        positions[body->step_count] = (uint32_t)program->code_len;
        for (size_t i = start; ok && i < program->code_len; i++) {
            PreparedPureCode *code = &program->code[i];
            if (code->kind != PREPARED_PURE_CODE_BRANCH &&
                code->kind != PREPARED_PURE_CODE_MATCH_ELSE &&
                code->kind != PREPARED_PURE_CODE_JUMP)
                continue;
            if (code->target < body->first_step ||
                code->target - body->first_step > body->step_count) {
                ok = false;
                break;
            }
            code->target = positions[code->target - body->first_step];
        }
        free(positions);
        if (!ok || !prepared_pure_code_liveness(program, start,
                (uint32_t)program->code_len, lowering.next_register))
            return false;
        body->first_code = start;
        body->register_count = lowering.next_register;
    }
    return true;
}

/* Lower to register code every equation a call from code can enter and
 * every entry into code: the root of a program that answers once, or
 * each step of an answer producer that evaluates a region that cannot
 * choose.  In an answer producer those regions call only determinate
 * heads, so only their equations are lowered.  A body outside the code's
 * node kinds leaves the program to the node executor. Native-aware code
 * instead lowers selected equations' continuation steps and transfers an
 * ambiguous ready call to the cursor with its actual return frames. */
/* Whether every return position under `node_index` gives a value that HE's
 * check at the closed range `range` passes, as HE checks an expression by
 * its operator's function type: a checked build of a constructor whose one
 * declared range is `range`, a symbol declared at `range` alone, an if whose
 * branches both do, or a tail call into an HE head whose range is `range`
 * (which either checks it or shows it in turn). */
static bool prepared_pure_he_range_shown(CettaPreparedPureProgram *program,
                                         Arena *scratch, uint32_t head_index,
                                         const PreparedPureEquation *equation,
                                         uint32_t node_index,
                                         Atom *range, uint32_t depth) {
    if (node_index >= program->node_len || depth > 64u)
        return false;
    const PreparedPureNode *node = &program->nodes[node_index];
    if (node->kind == PREPARED_PURE_IF) {
        if (node->child_count != 3u || node->first_child > program->child_len ||
            3u > program->child_len - node->first_child)
            return false;
        return prepared_pure_he_range_shown(program, scratch, head_index,
                   equation, program->children[node->first_child + 1u], range,
                   depth + 1u) &&
            prepared_pure_he_range_shown(program, scratch, head_index,
                   equation, program->children[node->first_child + 2u], range,
                   depth + 1u);
    }
    /* A parameter whose formal is the range itself, its variables the
     * range's: the call's check of the argument shows the answer. */
    if (node->kind == PREPARED_PURE_SLOT && equation &&
        equation->variable_arguments) {
        const PreparedPureHead *head = &program->heads[head_index];
        for (uint32_t i = 0u; i < equation->arity && i < head->typed_arity; i++) {
            if (program->argument_slots[equation->first_argument_slot + i] !=
                node->auxiliary)
                continue;
            Atom *formal = program->value_formals[head->first_value_class + i];
            return formal && atom_eq(formal, range);
        }
        return false;
    }
    /* A slot whose static type is the closed range itself: a whole
     * argument at that formal, or a field the constructor's declaration
     * types so under the argument's formal. */
    if (node->kind == PREPARED_PURE_SLOT && equation && !atom_has_vars(range)) {
        PreparedPureCodeLowering lowering = {
            .program = program, .equation = equation, .head = head_index};
        Atom *type = prepared_pure_static_type(&lowering, scratch, node_index,
                                               0u);
        return type && atom_eq(type, range);
    }
    /* A tail call into a head owing a structural range shows it: the
     * call meets the callee's instance with the caller's, and the callee
     * owes the result (the machine's TAIL_CALL).  A constructor whose
     * declared range is the range shows it only when the range is closed:
     * an open range is instantiated per activation, the constructor's
     * application by its own arguments. */
    bool closed = !atom_has_vars(range);
    if (node->kind == PREPARED_PURE_CALL) {
        if (node->auxiliary >= program->head_len)
            return false;
        const PreparedPureHead *callee = &program->heads[node->auxiliary];
        return callee->he_structural && callee->range_formal &&
            (!closed || atom_eq(callee->range_formal, range));
    }
    Atom *typed = NULL;
    if (node->kind == PREPARED_PURE_TYPED_BUILD && !closed)
        return false;
    if (node->kind == PREPARED_PURE_TYPED_BUILD)
        typed = atom_symbol_id(scratch, node->head);
    else if (node->kind == PREPARED_PURE_LITERAL && node->atom &&
             node->atom->kind == ATOM_SYMBOL)
        typed = node->atom;
    if (!typed)
        return false;
    Atom **types = NULL;
    uint32_t count = get_atom_types(program->space, scratch, typed, &types);
    Atom *type = count == 1u ? types[0] : NULL;
    bool shown = false;
    if (type && node->kind == PREPARED_PURE_TYPED_BUILD)
        shown = type->kind == ATOM_EXPR && type->expr.len >= 2u &&
            atom_is_symbol_id(type->expr.elems[0], g_builtin_syms.arrow) &&
            atom_eq(type->expr.elems[type->expr.len - 1u], range);
    else if (type)
        shown = atom_eq(type, range);
    free(types);
    return shown;
}

/* The field of `type`, a constructor's declared (-> T1 .. Tm R), that it
 * types as R itself; 0 for none. */
static CettaExprIndex prepared_pure_range_field(Atom *type,
                                                CettaExprIndex from) {
    if (!type || type->kind != ATOM_EXPR || type->expr.len < 3u)
        return 0u;
    Atom *range = type->expr.elems[type->expr.len - 1u];
    for (CettaExprIndex k = from; k + 1u < type->expr.len; k++)
        if (atom_eq(type->expr.elems[k], range))
            return k;
    return 0u;
}

/* Whether the meet of the head's open range at the instance the tail call
 * `call`'s arguments give with the activation's own instance is implied by
 * the checks the call makes: the call is the head's own, and each argument
 * at a formal the range reads is the activation's parameter there, a
 * checked build over it at a field its constructor types as its range, or
 * such a field of it.  The build's typing is the field's typing under the
 * build check's unifier (the matched value's, the field's under its own),
 * so one unifier gives both formals their instances. */
enum { PREPARED_PURE_MEET_BUILD = 1u, PREPARED_PURE_MEET_FIELD = 2u };

static bool prepared_pure_tail_meet_implied(CettaPreparedPureProgram *program,
                                            Arena *scratch, uint32_t head_index,
                                            const PreparedPureEquation *equation,
                                            const PreparedPureNode *call,
                                            uint8_t *kinds) {
    const PreparedPureHead *head = &program->heads[head_index];
    if (call->auxiliary != head_index || !equation || !equation->lhs ||
        equation->lhs->kind != ATOM_EXPR ||
        equation->lhs->expr.len != head->typed_arity + 1u ||
        call->child_count != head->typed_arity ||
        call->first_child > program->child_len ||
        call->child_count > program->child_len - call->first_child)
        return false;
    for (uint32_t i = 0u; i < head->typed_arity && i < 64u; i++) {
        if (!((head->instance_formals >> i) & 1u))
            continue;
        uint32_t argument = program->children[call->first_child + i];
        if (argument >= program->node_len)
            return false;
        const PreparedPureNode *node = &program->nodes[argument];
        Atom *parameter = equation->lhs->expr.elems[i + 1u];
        uint32_t slot = 0u;
        if (parameter->kind == ATOM_VAR) {
            if (!prepared_pure_equation_var_slot(program, equation,
                                                 parameter->var_id, &slot))
                return false;
            /* (a) */
            if (node->kind == PREPARED_PURE_SLOT && node->auxiliary == slot)
                continue;
            /* (b) */
            if (node->kind != PREPARED_PURE_TYPED_BUILD ||
                node->child_count < 2u ||
                node->first_child > program->child_len ||
                node->child_count > program->child_len - node->first_child)
                return false;
            Atom *type = prepared_pure_constructor_type(program, scratch,
                atom_symbol_id(scratch, node->head), node->child_count);
            bool held = false;
            for (CettaExprIndex k = prepared_pure_range_field(type, 1u);
                 !held && k != 0u && k < node->child_count;
                 k = prepared_pure_range_field(type, k + 1u)) {
                uint32_t field = program->children[node->first_child + k];
                held = field < program->node_len &&
                    program->nodes[field].kind == PREPARED_PURE_SLOT &&
                    program->nodes[field].auxiliary == slot;
            }
            if (!held)
                return false;
            *kinds |= PREPARED_PURE_MEET_BUILD;
            continue;
        }
        /* (c) */
        if (parameter->kind != ATOM_EXPR || parameter->expr.len < 2u ||
            node->kind != PREPARED_PURE_SLOT)
            return false;
        Atom *type = prepared_pure_constructor_type(program, scratch,
            parameter->expr.elems[0], parameter->expr.len);
        bool held = false;
        for (CettaExprIndex k = prepared_pure_range_field(type, 1u);
             !held && k != 0u && k < parameter->expr.len;
             k = prepared_pure_range_field(type, k + 1u)) {
            Atom *field = parameter->expr.elems[k];
            held = field->kind == ATOM_VAR &&
                prepared_pure_equation_var_slot(program, equation,
                                                field->var_id, &slot) &&
                node->auxiliary == slot;
            /* A variable the pattern names twice is compared, not bound. */
            for (CettaExprIndex j = 1u; held && j < parameter->expr.len; j++)
                held = j == k || parameter->expr.elems[j]->kind != ATOM_VAR ||
                    !var_id_eq(parameter->expr.elems[j]->var_id, field->var_id);
        }
        if (!held)
            return false;
        *kinds |= PREPARED_PURE_MEET_FIELD;
    }
    return true;
}

/* Whether a return position under `node_index` is a call whose meet with
 * the activation's instance the call's checks do not imply. */
static bool prepared_pure_returns_unmet_call(CettaPreparedPureProgram *program,
                                             Arena *scratch, uint32_t head_index,
                                             const PreparedPureEquation *equation,
                                             uint32_t node_index,
                                             uint32_t depth, uint8_t *kinds) {
    if (node_index >= program->node_len || depth > 64u)
        return true;
    const PreparedPureNode *node = &program->nodes[node_index];
    if (node->kind == PREPARED_PURE_CALL)
        return !prepared_pure_tail_meet_implied(program, scratch, head_index,
                                                equation, node, kinds);
    if (node->kind != PREPARED_PURE_IF || node->child_count != 3u ||
        node->first_child > program->child_len ||
        3u > program->child_len - node->first_child)
        return false;
    return prepared_pure_returns_unmet_call(program, scratch, head_index,
               equation, program->children[node->first_child + 1u],
               depth + 1u, kinds) ||
        prepared_pure_returns_unmet_call(program, scratch, head_index,
               equation, program->children[node->first_child + 2u],
               depth + 1u, kinds);
}

static void prepared_pure_he_ranges_shown(CettaPreparedPureProgram *program) {
    Arena scratch;
    arena_init(&scratch);
    for (size_t h = 0u; h < program->head_len; h++) {
        PreparedPureHead *head = &program->heads[h];
        if (!head->he_structural || !head->range_formal || !head->compiled ||
            head->first_equation > program->equation_len ||
            head->equation_count > program->equation_len - head->first_equation)
            continue;
        bool shown = head->equation_count > 0u;
        for (uint32_t i = 0u; shown && i < head->equation_count; i++) {
            const PreparedPureEquation *equation =
                &program->equations[head->first_equation + i];
            shown = prepared_pure_he_range_shown(
                program, &scratch, (uint32_t)h, equation, equation->body.root,
                head->range_formal, 0u);
        }
        head->range_shown = shown;
        head->range_meets_tail = false;
        uint8_t kinds = 0u;
        for (uint32_t i = 0u; shown && atom_has_vars(head->range_formal) &&
                 i < head->equation_count; i++) {
            const PreparedPureEquation *equation =
                &program->equations[head->first_equation + i];
            head->range_meets_tail = head->range_meets_tail ||
                prepared_pure_returns_unmet_call(program, &scratch,
                    (uint32_t)h, equation, equation->body.root, 0u, &kinds);
        }
        /* A field step leaves its caller's more specific instance owed,
         * which a build step after it can fail. */
        if (kinds == (PREPARED_PURE_MEET_BUILD | PREPARED_PURE_MEET_FIELD))
            head->range_meets_tail = true;
    }
    arena_free(&scratch);
}

enum { PREPARED_PURE_FOLD_ADD = 1u, PREPARED_PURE_FOLD_MUL = 2u };

/* The integer a literal is, where it is a machine integer. */
static bool prepared_pure_fold_integer(const Atom *atom, int64_t *out) {
    if (!atom || atom->kind != ATOM_GROUNDED || atom->ground.gkind != GV_INT)
        return false;
    *out = atom->ground.ival;
    return true;
}

/* PeTTa's ai profile: whether a typed fold's one formal is a sealed-closed
 * sort whose cells the fold reads: (List t) over Nil and (Cons item rest),
 * or Nat over Z and (S rest) (space_type_sort_sealed_closed).  Every
 * argument that reaches the fold has passed the head's check at that formal
 * under the profile's relation, is a producer's answer whose version proves
 * that range, or is the recursive field of an argument of the head's own
 * activation, so a ground one is a spine of the sort's cells
 * (SealedSorts.sealed_spine_of_count, sealed_nat_spine_of_count,
 * producer_answers_spines). */
static bool prepared_pure_fold_sealed(CettaPreparedPureProgram *program,
                                      const PreparedPureHead *head) {
    if (!eval_petta_sealed_sorts || !eval_petta_sealed_sorts() ||
        !program->space || !head->typed || !head->self_trusted ||
        head->typed_arity != 1u ||
        program->value_classes[head->first_value_class] !=
            PREPARED_PURE_VALUE_STRUCTURAL)
        return false;
    const Atom *formal = program->value_formals[head->first_value_class];
    if (!formal)
        return false;
    SymbolId sort = SYMBOL_ID_NONE, nil = SYMBOL_ID_NONE,
             cons = SYMBOL_ID_NONE;
    bool parametric = formal->kind == ATOM_EXPR;
    if (parametric) {
        sort = symbol_lookup_cstr(g_symbols, "List");
        nil = symbol_lookup_cstr(g_symbols, "Nil");
        cons = symbol_lookup_cstr(g_symbols, "Cons");
        if (formal->expr.len != 2u ||
            formal->expr.elems[0]->kind != ATOM_SYMBOL ||
            formal->expr.elems[0]->sym_id != sort ||
            head->fold_cons_len != 3u || head->fold_rest != 2u)
            return false;
    } else {
        sort = symbol_lookup_cstr(g_symbols, "Nat");
        nil = symbol_lookup_cstr(g_symbols, "Z");
        cons = symbol_lookup_cstr(g_symbols, "S");
        if (formal->kind != ATOM_SYMBOL || formal->sym_id != sort ||
            head->fold_cons_len != 2u || head->fold_rest != 1u)
            return false;
    }
    return sort != SYMBOL_ID_NONE && nil != SYMBOL_ID_NONE &&
        cons != SYMBOL_ID_NONE && head->fold_nil == nil &&
        head->fold_cons == cons &&
        space_type_sort_sealed_closed(program->space, sort, parametric, nil,
                                      cons, prepared_pure_function_range_exempt,
                                      program->space);
}

/* A head of one argument whose only two equations are a fold over a free
 * constructor (structure-by-proof R1): (= (g nil) base), nil a free symbol
 * and base an integer; and (= (g (cons $v1 .. $vm)) (op a b)), the $vi
 * distinct variables, cons free, op + or *, one of a, b the call (g $vr) on
 * a field, the other a field other than $vr or an integer.  A call then
 * walks the argument's spine of cons cells to nil and folds the fields from
 * the right; any other argument runs the equations. */
static void prepared_pure_recognize_fold(CettaPreparedPureProgram *program,
                                         uint32_t h) {
    PreparedPureHead *head = &program->heads[h];
    head->fold_op = 0u;
    head->fold_sealed = false;
    if (!head->compiled || head->equation_count != 2u ||
        head->first_equation > program->equation_len ||
        2u > program->equation_len - head->first_equation ||
        !program->space)
        return;
    /* + and * are the grounded operations only where no equation names
     * them. */
    SymbolId add = symbol_lookup_cstr(g_symbols, "+");
    SymbolId mul = symbol_lookup_cstr(g_symbols, "*");
    if (add != SYMBOL_ID_NONE &&
        space_equations_may_match_known_head(program->space, add))
        add = SYMBOL_ID_NONE;
    if (mul != SYMBOL_ID_NONE &&
        space_equations_may_match_known_head(program->space, mul))
        mul = SYMBOL_ID_NONE;
    int64_t base = 0, literal = 0;
    SymbolId nil = SYMBOL_ID_NONE, cons = SYMBOL_ID_NONE;
    uint8_t op = 0u, cons_len = 0u, rest = 0u, item = 0u;
    bool have_base = false, have_step = false;
    for (uint32_t e = 0u; e < 2u; e++) {
        Atom *occurrence = program->equations[head->first_equation + e].equation;
        if (!occurrence || occurrence->kind != ATOM_EXPR ||
            occurrence->expr.len != 3u)
            return;
        Atom *lhs = occurrence->expr.elems[1];
        Atom *rhs = occurrence->expr.elems[2];
        if (lhs->kind != ATOM_EXPR || lhs->expr.len != 2u ||
            !atom_is_symbol_id(lhs->expr.elems[0], head->head))
            return;
        Atom *pattern = lhs->expr.elems[1];
        if (pattern->kind == ATOM_SYMBOL && !have_base &&
            prepared_pure_fold_integer(rhs, &base) &&
            !space_equations_may_match_known_head(program->space,
                                                  pattern->sym_id)) {
            nil = pattern->sym_id;
            have_base = true;
            continue;
        }
        if (pattern->kind != ATOM_EXPR || have_step || pattern->expr.len < 2u ||
            pattern->expr.len > 8u ||
            pattern->expr.elems[0]->kind != ATOM_SYMBOL ||
            space_equations_may_match_known_head(program->space,
                pattern->expr.elems[0]->sym_id))
            return;
        for (CettaExprIndex i = 1u; i < pattern->expr.len; i++) {
            if (pattern->expr.elems[i]->kind != ATOM_VAR)
                return;
            for (CettaExprIndex j = 1u; j < i; j++)
                if (var_id_eq(pattern->expr.elems[i]->var_id,
                              pattern->expr.elems[j]->var_id))
                    return;
        }
        if (rhs->kind != ATOM_EXPR || rhs->expr.len != 3u ||
            rhs->expr.elems[0]->kind != ATOM_SYMBOL)
            return;
        SymbolId operation = rhs->expr.elems[0]->sym_id;
        if (operation == SYMBOL_ID_NONE ||
            (operation != add && operation != mul))
            return;
        /* Which operand is the recursive call, and which field it takes. */
        for (CettaExprIndex side = 1u; side <= 2u && !have_step; side++) {
            Atom *call = rhs->expr.elems[side];
            Atom *other = rhs->expr.elems[3u - side];
            if (call->kind != ATOM_EXPR || call->expr.len != 2u ||
                !atom_is_symbol_id(call->expr.elems[0], head->head) ||
                call->expr.elems[1]->kind != ATOM_VAR)
                continue;
            uint8_t r = 0u, k = 0u;
            for (CettaExprIndex i = 1u; i < pattern->expr.len; i++) {
                if (var_id_eq(pattern->expr.elems[i]->var_id,
                              call->expr.elems[1]->var_id))
                    r = (uint8_t)i;
                if (other->kind == ATOM_VAR &&
                    var_id_eq(pattern->expr.elems[i]->var_id, other->var_id))
                    k = (uint8_t)i;
            }
            if (!r || k == r)
                continue;
            if (!k && !prepared_pure_fold_integer(other, &literal))
                continue;
            cons = pattern->expr.elems[0]->sym_id;
            cons_len = (uint8_t)pattern->expr.len;
            rest = r;
            item = k;
            op = operation == add ? PREPARED_PURE_FOLD_ADD
                                  : PREPARED_PURE_FOLD_MUL;
            have_step = true;
        }
        if (!have_step)
            return;
    }
    if (!have_base || !have_step || nil == cons)
        return;
    /* A typed head's calls to itself are checked: the fold skips them only
     * where the constructor's only declaration, read at the head's formal,
     * types the recursive field at that formal (an open formal at each of
     * its instances: the unifier names the formal's own variables). */
    if (head->typed) {
        Atom *formal = head->typed_arity == 1u &&
                program->value_classes[head->first_value_class] ==
                    PREPARED_PURE_VALUE_STRUCTURAL
            ? program->value_formals[head->first_value_class] : NULL;
        if (!formal || prepared_pure_type_mentions_undefined(formal, 0u))
            return;
        Arena scratch;
        arena_init(&scratch);
        Atom *type = prepared_pure_constructor_type(program, &scratch,
            atom_symbol_id(&scratch, cons), (size_t)cons_len);
        Bindings unifier;
        bindings_init(&unifier);
        bool inverts = type && match_types(type->expr.elems[type->expr.len - 1u],
                                           formal, &unifier, &scratch);
        Atom *field = inverts
            ? bindings_apply_if_vars(&unifier, &scratch, type->expr.elems[rest])
            : NULL;
        inverts = field && atom_eq(field, formal);
        bindings_free(&unifier);
        arena_free(&scratch);
        if (!inverts)
            return;
    }
    head->fold_op = op;
    head->fold_cons_len = cons_len;
    head->fold_rest = rest;
    head->fold_item = item;
    head->fold_nil = nil;
    head->fold_cons = cons;
    head->fold_base = base;
    head->fold_literal = literal;
    head->fold_max_index = rest > item ? rest : item;
    head->fold_sealed = prepared_pure_fold_sealed(program, head);
}

/* A recognized fold's value at `argument`: the spine of cons cells to nil,
 * its fields folded from the right in machine integers, each step as the
 * equations take it.  NULL where the argument is not such a spine, a field
 * is not a machine integer, or a step leaves the machine integers: the
 * equations then run. */
static Atom *prepared_pure_run_fold_exact(CettaPreparedPureProgram *program,
                                          Arena *arena,
                                          const PreparedPureHead *head,
                                          Atom *argument) {
    size_t count = 0u;
    for (Atom *cell = argument;; count++) {
        if (cell->kind == ATOM_SYMBOL && cell->sym_id == head->fold_nil)
            break;
        if (cell->kind != ATOM_EXPR || cell->expr.len != head->fold_cons_len ||
            cell->expr.elems[0]->kind != ATOM_SYMBOL ||
            cell->expr.elems[0]->sym_id != head->fold_cons)
            return NULL;
        cell = cell->expr.elems[head->fold_rest];
    }
    /* The fields wait above the machine's live values. */
    size_t top = program->value_len;
    if (count > 0u && head->fold_item &&
        !prepared_pure_reserve((void **)&program->values,
                               sizeof(*program->values), &program->value_cap,
                               top + count))
        return NULL;
    Atom **fields = &program->values[top];
    size_t n = 0u;
    for (Atom *cell = argument; cell->kind == ATOM_EXPR;
         cell = cell->expr.elems[head->fold_rest]) {
        if (head->fold_item) {
            Atom *field = cell->expr.elems[head->fold_item];
            if (field->kind != ATOM_GROUNDED || field->ground.gkind != GV_INT)
                return NULL;
            fields[n] = field;
        }
        n++;
    }
    /* From the right, as the equations compute it: where no step leaves
     * the machine integers, theirs does not either. */
    int64_t acc = head->fold_base;
    for (size_t i = n; i > 0u; i--) {
        int64_t value = head->fold_item ? fields[i - 1u]->ground.ival
                                        : head->fold_literal;
        if (head->fold_op == PREPARED_PURE_FOLD_ADD
                ? __builtin_add_overflow(value, acc, &acc)
                : __builtin_mul_overflow(value, acc, &acc))
            return NULL;
    }
    return atom_int(arena, acc);
}

/* A recognized fold's value at `argument`, as prepared_pure_run_fold_exact
 * gives it.  A sum takes one pass from the left: each partial sum the
 * equations form from the right is base plus some of the fields, so where
 * |base| + n * max|field| is a machine integer none of them leaves the
 * machine integers, and the total is theirs.  TRUSTED drops the cell test,
 * as SealedSorts.trustedOperands walks: every expression is read as a cell
 * by position, an index beyond it declining, and anything else ends the
 * spine. */
static inline __attribute__((always_inline)) Atom *prepared_pure_run_fold_pass(
    CettaPreparedPureProgram *program, Arena *arena,
    const PreparedPureHead *head, Atom *argument, bool trusted) {
    if (head->fold_op != PREPARED_PURE_FOLD_ADD)
        return prepared_pure_run_fold_exact(program, arena, head, argument);
    const CettaExprIndex cons_len = head->fold_cons_len;
    const CettaExprIndex last = head->fold_max_index;
    const uint8_t rest = head->fold_rest, item = head->fold_item;
    const SymbolId cons = head->fold_cons;
    uint64_t largest = 0u, total = 0u, count = 0u;
    Atom *cell = argument;
    for (; cell->kind == ATOM_EXPR; cell = cell->expr.elems[rest], count++) {
        Atom *const *elems = cell->expr.elems;
        if (trusted ? cell->expr.len <= last
                    : cell->expr.len != cons_len ||
                          elems[0]->kind != ATOM_SYMBOL ||
                          elems[0]->sym_id != cons)
            return NULL;
        if (item) {
            const Atom *field = elems[item];
            if (field->kind != ATOM_GROUNDED || field->ground.gkind != GV_INT)
                return NULL;
            uint64_t value = (uint64_t)field->ground.ival;
            uint64_t magnitude = field->ground.ival < 0 ? -value : value;
            largest = magnitude > largest ? magnitude : largest;
            total += value;
        }
    }
    if (!trusted &&
        (cell->kind != ATOM_SYMBOL || cell->sym_id != head->fold_nil))
        return NULL;
    int64_t base = head->fold_base;
    if (!item) {
        /* The partial sums base + j * literal run monotonically from base
         * to the total. */
        int64_t steps;
        if (count > (uint64_t)INT64_MAX ||
            __builtin_mul_overflow((int64_t)count, head->fold_literal, &steps) ||
            __builtin_add_overflow(base, steps, &steps))
            return NULL;
        return atom_int(arena, steps);
    }
    uint64_t bound;
    if (__builtin_mul_overflow(count, largest, &bound) ||
        __builtin_add_overflow(bound,
                               base < 0 ? -(uint64_t)base : (uint64_t)base,
                               &bound) ||
        bound > (uint64_t)INT64_MAX)
        return prepared_pure_run_fold_exact(program, arena, head, argument);
    return atom_int(arena, (int64_t)(total + (uint64_t)base));
}

static Atom *prepared_pure_run_fold(CettaPreparedPureProgram *program,
                                    Arena *arena, const PreparedPureHead *head,
                                    Atom *argument) {
    return prepared_pure_run_fold_pass(program, arena, head, argument, false);
}

/* The pass without the cell test, for a ground argument of a sealed fold
 * (PreparedPureHead.fold_sealed): on such an argument it has the tested
 * pass's value (SealedSorts.trustedMachine_eq_equations). */
static Atom *prepared_pure_run_fold_trusted(CettaPreparedPureProgram *program,
                                            Arena *arena,
                                            const PreparedPureHead *head,
                                            Atom *argument) {
    return prepared_pure_run_fold_pass(program, arena, head, argument, true);
}

static bool prepared_pure_lower_code(CettaPreparedPureProgram *program) {
    if (!program || !program->closed_program ||
        program->call_mode != CETTA_GSLT_PURE_CALL_EAGER ||
        program->body.root >= program->node_len)
        return false;
    prepared_pure_infer_untyped(program);
    prepared_pure_he_ranges_shown(program);
    program->refutes_by_shape = program->space &&
        eval_petta_sealed_sorts && eval_petta_sealed_sorts() &&
        space_type_annotations_functional(program->space) &&
        space_type_annotations_rigid(program->space,
                                     prepared_pure_function_range_exempt,
                                     program->space);
    for (size_t h = 0u; h < program->head_len; h++)
        prepared_pure_recognize_fold(program, (uint32_t)h);
    bool producer = program->answer_producer;
    if (producer && program->has_native_calls) {
        if (!prepared_pure_lower_native_code(program))
            return false;
        goto entries;
    }
    for (size_t h = 0u; h < program->head_len; h++) {
        const PreparedPureHead *head = &program->heads[h];
        if (!head->compiled || (producer && !head->deterministic))
            continue;
        if (head->first_equation > program->equation_len ||
            head->equation_count >
                program->equation_len - head->first_equation)
            return false;
        for (uint32_t i = 0u; i < head->equation_count; i++) {
            PreparedPureEquation *equation =
                &program->equations[head->first_equation + i];
            if (!prepared_pure_lower_code_body(
                    program, equation->body.root, equation->body.local_count, 0u,
                    false, true, &equation->body.first_code,
                    &equation->body.register_count, equation, (uint32_t)h))
                return false;
        }
    }
    if (!producer) {
        if (!prepared_pure_lower_code_body(
                program, program->body.root, program->body.local_count,
                (uint32_t)program->entry_argument_count, true, true,
                &program->body.first_code, &program->body.register_count,
                NULL, UINT32_MAX))
            return false;
    } else {
        for (size_t e = 0u; e < program->equation_len; e++) {
            const PreparedPureBody *body = &program->equations[e].body;
            if (body->tail_only)
                continue;
            if (body->first_step > program->step_len ||
                body->step_count >
                    program->step_len - body->first_step)
                return false;
            for (uint32_t k = 0u; k < body->step_count; k++) {
                PreparedPureStep *step =
                    &program->steps[body->first_step + k];
                if ((step->kind != PREPARED_PURE_STEP_EVAL &&
                     step->kind != PREPARED_PURE_STEP_RETURN) ||
                    step->value_tree)
                    continue;
                uint32_t first_code = 0u;
                uint32_t register_count = 0u;
                if (!prepared_pure_lower_code_body(
                        program, step->node, body->frame_slot_count, 0u,
                        false, false, &first_code, &register_count,
                        NULL, UINT32_MAX))
                    return false;
                step = &program->steps[body->first_step + k];
                step->coded = true;
                step->first_code = first_code;
                step->register_count = register_count;
            }
        }
    }
entries:
    free(program->code_entries);
    program->code_entries = calloc(
        program->head_len ? program->head_len : 1u,
        sizeof(*program->code_entries));
    if (!program->code_entries)
        return false;
    for (size_t index = 0u; index < program->head_len; index++) {
        if (!prepared_pure_code_entry(
                program, &program->heads[index],
                &program->code_entries[index]))
            return false;
    }
    for (size_t index = 0u; index < program->code_len; index++) {
        PreparedPureCode *code = &program->code[index];
        if (code->kind != PREPARED_PURE_CODE_CALL &&
            code->kind != PREPARED_PURE_CODE_TAIL_CALL)
            continue;
        const PreparedPureCodeEntry *entry =
            &program->code_entries[code->auxiliary];
        code->entry = entry->arity == code->operand_count
            ? entry->kind : PREPARED_PURE_CODE_ENTRY_GENERAL;
    }
    return true;
}

static bool prepared_pure_head_takes_arity(
    const CettaPreparedPureProgram *program,
    const PreparedPureHead *head, uint32_t arity);

/* Native-aware lowerings require elaborated arity and a fixed executable
 * head before entry. This admission belongs to the compiled plan, for roots
 * and named calls alike. */
static bool prepared_pure_native_calls_supported(const CettaPreparedPureProgram *program) {
    if (!program->has_native_calls)
        return true;
    for (size_t index = 0u; index < program->node_len; index++) {
        const PreparedPureNode *node = &program->nodes[index];
        if (node->kind == PREPARED_PURE_CALL &&
            (node->auxiliary >= program->head_len ||
             !prepared_pure_head_takes_arity(program, &program->heads[node->auxiliary],
                node->child_count)))
            return false;
        if (node->kind == PREPARED_PURE_BUILD &&
            node->auxiliary == PREPARED_PURE_BUILD_DATA_HEAD)
            return false;
    }
    return true;
}

static void prepared_pure_compile_failure_report(
        CettaPreparedPureCompileReport *report, Space *space,
        const CettaPreparedPureProgram *program, bool generic_entry,
        bool entry_values, CettaGsltPureCallMode mode, bool answers) {
    if (!report)
        return;
    report->refusals = 0u;
    if (!space_theory_token_matches_live_space(report->source, space)) {
        report->status = CETTA_PREPARED_PURE_COMPILE_INVALIDATED;
        return;
    }
    if (program && program->compile_inspection_incomplete) {
        report->status = CETTA_PREPARED_PURE_COMPILE_RESOURCE_REFUSED;
        return;
    }
    if (program && generic_entry && entry_values && mode == CETTA_GSLT_PURE_CALL_EAGER) {
        if (program->compile_shared_view_refused) {
            report->refusals = answers ? CETTA_PREPARED_PURE_REFUSE_ANSWERS
                                      : CETTA_PREPARED_PURE_REFUSE_SCALAR;
            if (!program->compile_result_demand_observed)
                report->refusals |= CETTA_PREPARED_PURE_REFUSE_SCALAR |
                                    CETTA_PREPARED_PURE_REFUSE_ANSWERS;
        }
        if (program->compile_answer_gate_refused)
            report->refusals |= CETTA_PREPARED_PURE_REFUSE_ANSWERS;
    }
    uint8_t current = answers ? CETTA_PREPARED_PURE_REFUSE_ANSWERS
                              : CETTA_PREPARED_PURE_REFUSE_SCALAR;
    if ((report->refusals & current) != 0u)
        report->status = CETTA_PREPARED_PURE_COMPILE_STABLE_REFUSED;
}

static void prepared_pure_code_dump_operand(
    const CettaPreparedPureProgram *program, uint32_t operand, FILE *out) {
    if ((operand & PREPARED_PURE_CODE_LITERAL) != 0u) {
        fputc('\'', out);
        atom_print(program->code_literals[operand & ~PREPARED_PURE_CODE_LITERAL], out);
    } else {
        fprintf(out, "r%u", operand);
    }
}

/* The program's heads, equations and register code, one line each. */
static void prepared_pure_code_dump(const CettaPreparedPureProgram *program,
                                    FILE *out) {
    static const char *const kinds[] = {
        "MOVE", "BUILD", "BUILD_EXPRESSION", "REGISTER", "SCALAR_TREE",
        "INTRINSIC", "OBSERVE", "BRANCH", "BRANCH_REGISTER", "JUMP", "MATCH",
        "MATCH_ELSE", "DECONS_MATCH", "CALL", "TAIL_CALL", "RETURN",
        "DECLINE", "FAIL"};
    static const char *const entries[] = {"general", "single", "keyed"};
    fprintf(out, "prepared-pure program: root code %u, %u registers\n",
            program->body.first_code, program->body.register_count);
    for (size_t h = 0u; h < program->head_len; h++) {
        const PreparedPureHead *head = &program->heads[h];
        const PreparedPureCodeEntry *entry = &program->code_entries[h];
        fprintf(out, "head %zu %s: equations %u+%u, entry %s (target %u, "
                "arity %u, decision %u), deterministic %d, unique %d, typed %d, "
                "checks %d/%d, fold %u\n",
                h, symbol_bytes(g_symbols, head->head), head->first_equation,
                head->equation_count,
                entry->kind < 3u ? entries[entry->kind] : "?", entry->target,
                entry->arity, entry->decision, head->deterministic, head->unique_match,
                head->typed, head->checks_arguments, head->checks_return,
                head->fold_op);
    }
    for (size_t e = 0u; e < program->equation_len; e++) {
        const PreparedPureEquation *equation = &program->equations[e];
        fprintf(out, "equation %zu: ", e);
        atom_print(equation->lhs, out);
        fprintf(out, " arity %u, guard %u, compiled match %d, variable "
                "arguments %d, code %u, registers %u, locals %u\n",
                equation->arity, equation->scalar_guard,
                equation->compiled_match, equation->variable_arguments,
                equation->body.first_code, equation->body.register_count,
                equation->body.local_count);
    }
    for (size_t c = 0u; c < program->code_len; c++) {
        const PreparedPureCode *code = &program->code[c];
        fprintf(out, "  %4zu %-16s r%u", c,
                code->kind < sizeof(kinds) / sizeof(kinds[0])
                    ? kinds[code->kind] : "?",
                code->destination);
        for (uint32_t i = 0u; i < code->operand_count; i++) {
            fputc(' ', out);
            prepared_pure_code_dump_operand(
                program, program->code_operands[code->first_operand + i], out);
        }
        fprintf(out, " aux %u target %u%s\n", code->auxiliary, code->target,
                code->returns ? " returns" : "");
    }
}

static CettaPreparedPureProgram *
prepared_pure_program_compile_closed_mode(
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
    bool answer_producer, CettaPreparedPureCompileReport *report) {
    if (report)
        *report = (CettaPreparedPureCompileReport){
            .status = CETTA_PREPARED_PURE_COMPILE_INPUT_REFUSED,
        };
    if (!space || !expression || atom_has_vars(expression) ||
        !boolean_value || !construct_value ||
        (call_mode != CETTA_GSLT_PURE_CALL_EAGER &&
         call_mode != CETTA_GSLT_PURE_CALL_CALL_BY_NEED) ||
        (answer_producer &&
         (call_mode != CETTA_GSLT_PURE_CALL_EAGER ||
          !entry_arguments_are_values)))
        return NULL;
    SpaceTheoryToken observed = space_theory_token(space);
    if (report)
        *report = (CettaPreparedPureCompileReport){
            .source = observed, .status = CETTA_PREPARED_PURE_COMPILE_UNCERTIFIED,
        };
    if (expression->kind == ATOM_EXPR && expression->expr.len > 0u) {
        Atom *root_head = expression->expr.elems[0];
        CettaExprLen root_arity = expression->expr.len - 1u;
        bool generated_expression =
            root_head && root_head->kind == ATOM_SYMBOL &&
            (cetta_gslt_fold_control_program(
                 root_head->sym_id, root_arity, NULL, &g_builtin_syms) ||
             prepared_pure_register_program(
                 NULL, root_head->sym_id, root_arity, NULL, NULL) ||
             cetta_prepared_pure_intrinsic_program(
                 root_head->sym_id, root_arity, NULL));
        HeMacroArgument macro_arguments[HE_MACRO_MAX_ARITY];
        if (!generated_expression && root_head &&
            root_head->kind == ATOM_SYMBOL &&
            !cetta_prepared_pure_call_policy_supported(
                space, root_head->sym_id,
                root_arity) &&
            !he_macro_signature(space, expression, macro_arguments, NULL))
            return NULL;
    }
    CettaPreparedPureProgram *program = prepared_pure_program_new(
        space, call_mode, boolean_value, construct_value, constructs_expression,
        opaque_value, register_view, expression_view, pattern_view, source_view,
        total_structural_equality, match_decision_semantics, report);
    if (!program) {
        prepared_pure_compile_failure_report(report, space, NULL, false,
            entry_arguments_are_values, call_mode, answer_producer);
        return NULL;
    }
    program->closed_program = true;
    program->answer_producer = answer_producer;
    program->allow_callable_templates = true;
    PreparedPureCompileContext context = {0};
    bool entry_call_admitted = false;
    bool compiled = prepared_pure_compile_closed_entry_call(
        program, expression, entry_arguments_are_values,
        &entry_call_admitted, &program->body.root);
    if (compiled && !entry_call_admitted) {
        compiled = prepared_pure_compile_eval(
            program, &context, expression,
            program->source_view.root, 0u, &program->body.root);
    }
    program->body.local_count = context.next_slot;
    prepared_pure_context_release(&context);
    if (compiled)
        compiled = prepared_pure_compile_pending_heads(program);
    if (compiled)
        compiled = prepared_pure_native_calls_supported(program);
    if (!compiled) {
        prepared_pure_compile_failure_report(report, space, program,
            entry_call_admitted, entry_arguments_are_values, call_mode, answer_producer);
        cetta_prepared_pure_program_free(program);
        return NULL;
    }
    if (answer_producer && !prepared_pure_lower_answer_producer(program)) {
        prepared_pure_compile_failure_report(report, space, NULL, false,
            entry_arguments_are_values, call_mode, answer_producer);
        cetta_prepared_pure_program_free(program);
        return NULL;
    }
    if (call_mode == CETTA_GSLT_PURE_CALL_EAGER &&
        prepared_pure_code_enabled()) {
        program->code_ready = prepared_pure_lower_code(program);
        if (prepared_pure_debug_enabled())
            fprintf(stderr, "prepared-pure code: %s\n",
                    program->code_ready
                        ? "bodies lowered to register code"
                        : "a body left to the node executor");
        if (program->code_ready && prepared_pure_code_dump_enabled())
            prepared_pure_code_dump(program, stderr);
    }
    if ((program->return_checks || program->structural_checks) &&
        !program->code_ready) {
        (void)prepared_pure_reject(program,
            "a value checked at return needs register code", NULL);
        prepared_pure_compile_failure_report(report, space, NULL, false,
            entry_arguments_are_values, call_mode, answer_producer);
        cetta_prepared_pure_program_free(program);
        return NULL;
    }
    if (!space_theory_token_matches_live_space(observed, space)) {
        prepared_pure_compile_failure_report(report, space, NULL, false,
            entry_arguments_are_values, call_mode, answer_producer);
        cetta_prepared_pure_program_free(program);
        return NULL;
    }
    prepared_pure_read_heads_finish(program);
    if (report)
        report->status = CETTA_PREPARED_PURE_COMPILE_READY;
    return program;
}

bool cetta_prepared_pure_program_has_multiple_calls(
        const CettaPreparedPureProgram *program) {
    if (!program)
        return false;
    /* One PREPARED_PURE_CALL is the closed root invocation itself, and a
     * linear-recursive function adds only one body call (total <= 2).
     * True branching recursion requires at least two body calls (total >= 3). */
    uint32_t calls = 0u;
    for (size_t i = 0u; i < program->node_len; i++) {
        if (program->nodes[i].kind == PREPARED_PURE_CALL) {
            if (++calls >= 3u)
                return true;
        }
    }
    return false;
}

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
    CettaPreparedPureCompileReport *report) {
    return prepared_pure_program_compile_closed_mode(
        space, expression, call_mode, boolean_value, construct_value,
        constructs_expression, opaque_value, register_view,
        expression_view, pattern_view,
        source_view, entry_arguments_are_values,
        total_structural_equality, match_decision_semantics, false, report);
}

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
    CettaPreparedPureCompileReport *report) {
    return prepared_pure_program_compile_closed_mode(
        space, expression, call_mode, boolean_value, construct_value,
        constructs_expression, opaque_value, register_view,
        expression_view, pattern_view,
        source_view, entry_arguments_are_values,
        total_structural_equality, match_decision_semantics, true, report);
}

bool cetta_prepared_pure_program_accepts_open_values(
    const CettaPreparedPureProgram *program) {
    return program && program->accepts_open_values;
}

size_t cetta_prepared_pure_program_root_local_count(
        const CettaPreparedPureProgram *program) {
    return program ? program->body.local_count : 0u;
}

static bool prepared_pure_is_cached_boolean(const Atom *atom, void *context) {
    const CettaPreparedPureProgram *program = context;
    return atom == &program->boolean_atoms[0] ||
           atom == &program->boolean_atoms[1];
}

bool cetta_prepared_pure_program_use_exportable_booleans(
    CettaPreparedPureProgram *program) {
    if (!program || program->closed_program || program->code_ready ||
        program->frame_len || program->value_len || program->slot_len)
        return false;
    if (program->boolean_atoms_ready) {
        for (size_t index = 0u; index < program->node_len; index++) {
            if (program->nodes[index].atom) {
                bool complete = false;
                bool private_boolean = atom_graph_any_checked(program->nodes[index].atom,
                    prepared_pure_is_cached_boolean, NULL, program, SIZE_MAX, &complete);
                if (!complete || private_boolean)
                    return false;
            }
        }
    }
    program->exports_boolean_results = true;
    return true;
}

bool cetta_prepared_pure_program_is_current(
    CettaPreparedPureProgram *program) {
    if (!program || !prepared_pure_source_current(program))
        return false;
    if (!program->owned_source_len)
        return true;
    /* Ownership is read again only where the host's stamp has moved. */
    CettaPreparedPureOwnershipStamp stamp;
    bool stamped = program->source_view.source_ownership_stamp &&
        program->source_view.source_ownership_stamp(program->space, &stamp);
    if (stamped && program->owned_stamp_valid &&
        memcmp(&stamp, &program->owned_stamp, sizeof(stamp)) == 0)
        return true;
    program->owned_stamp_valid = false;
    for (size_t i = 0u; i < program->owned_source_len; i++)
        if (!program->source_view.source_call_owned ||
            !program->source_view.source_call_owned(
                program->space, program->owned_sources[i].head,
                program->owned_sources[i].arity))
            return false;
    if (stamped) {
        program->owned_stamp = stamp;
        program->owned_stamp_valid = true;
    }
    return true;
}

const SymbolId *cetta_prepared_pure_program_read_heads(
        const CettaPreparedPureProgram *program, uint32_t *count_out) {
    if (count_out)
        *count_out = 0u;
    if (!program || !program->read_heads_complete ||
        !program->read_heads || program->read_head_len == 0u)
        return NULL;
    if (count_out)
        *count_out = program->read_head_len;
    return program->read_heads;
}

bool cetta_prepared_pure_program_module_shareable(
        const CettaPreparedPureProgram *program) {
    return program && program->closed_program && !program->answer_producer &&
           program->entry_head != SYMBOL_ID_NONE &&
           program->read_heads_complete && program->read_heads != NULL &&
           program->read_head_len > 0u &&
           !program->read_depends_on_all_decls &&
           !program->return_checks && !program->structural_checks &&
           !program->has_native_calls &&
           program->owned_source_len == 0u;
}

bool cetta_prepared_pure_program_refresh(
        CettaPreparedPureProgram *program, Space *space) {
    if (!program || !space || program->space != space)
        return false;
    if (cetta_prepared_pure_program_is_current(program))
        return true;
    for (size_t i = 0u; i < program->owned_source_len; i++) {
        if (!program->source_view.source_call_owned ||
            !program->source_view.source_call_owned(
                space, program->owned_sources[i].head,
                program->owned_sources[i].arity))
            return false;
    }
    if (!program->read_heads_complete || !program->read_heads ||
        program->read_head_len == 0u || space->overlay_base ||
        space->match_backend.kind != SPACE_ENGINE_NATIVE ||
        program->source_theory.token.instance_id == 0u ||
        program->source_theory.token.instance_id != space_instance_id(space))
        return false;
    if (program->read_depends_on_all_decls &&
        space_declaration_revision(space) !=
            program->source_theory.token.declaration_revision)
        return false;

    uint64_t clock = space_global_program_epoch();
    SpaceTheoryToken now_theory = space_theory_token(space);
    SpaceReadToken now_atoms = space_read_token(space);
    CettaCount count = space_rule_rows64(space);
    uint64_t dep_epoch = atomic_load_explicit(
        &space->module_dependency_epoch, memory_order_relaxed);
    SpaceHeadSetStamp next_stamp = program->head_stamp;

    bool head_clock_hit =
        program->head_stamp.active &&
        space_theory_head_set_clock_current(
            space, program->read_heads, program->read_head_len,
            &program->head_stamp);
    if (!head_clock_hit) {
        if (!space_read_token_prefix_intact(program->source_atoms) ||
            program->source_atom_count > count ||
            dep_epoch != program->source_module_dep_epoch)
            return false;
        for (CettaIndex idx = program->source_atom_count; idx < count; idx++) {
            Atom *atom = space_get_at64(space, idx);
            if (!atom)
                return false;
            SymbolId head = SYMBOL_ID_NONE;
            bool compound_subject = false;
            SpaceTheoryAtomKind kind = space_theory_classify_atom(
                atom, &head, &compound_subject);
            switch (kind) {
            case SPACE_THEORY_ATOM_DATA:
                continue;
            case SPACE_THEORY_ATOM_SUBTYPE_ASSIGNMENT:
            case SPACE_THEORY_ATOM_EQUATION:
                return false;
            case SPACE_THEORY_ATOM_DEFINITION:
            case SPACE_THEORY_ATOM_DIRECTIONAL_DEFINITION:
                if (head == SYMBOL_ID_NONE ||
                    prepared_pure_reads_head(program, head))
                    return false;
                break;
            case SPACE_THEORY_ATOM_TYPE_ASSIGNMENT:
                if (compound_subject)
                    continue;
                if (head == SYMBOL_ID_NONE ||
                    prepared_pure_reads_head(program, head))
                    return false;
                break;
            }
        }
        (void)space_theory_head_set_clock_capture(
            space, program->read_heads, program->read_head_len,
            SPACE_THEORY_ROLE_RULES | SPACE_THEORY_ROLE_DECLS |
                SPACE_THEORY_ROLE_ALIAS,
            &next_stamp);
    }
    if (!space_read_token_matches_live_space(now_atoms, space) ||
        !space_theory_token_matches_live_space(now_theory, space))
        return false;
    program->source_theory.token = now_theory;
    atomic_store_explicit(
        &program->source_theory.program_clock,
        space_theory_token_cacheable(now_theory) ? clock : UINT64_MAX,
        memory_order_relaxed);
    program->equation_projection = space_equation_token(space);
    program->source_atoms = now_atoms;
    program->source_atom_count = count;
    program->source_module_dep_epoch = dep_epoch;
    program->head_stamp = next_stamp;
    return true;
}

/* Whether the program still answers for its space, read where execution
 * re-enters the space's observation boundary.  The space's words and its
 * overlay chain change only under the space's write guard, so the read
 * takes its guard; outside a concurrent scope the guard is inert. */
static bool prepared_pure_program_current_observed(
    CettaPreparedPureProgram *program) {
    CETTA_SCOPED_SPACE_OBSERVE(authority, program ? program->space : NULL);
    return cetta_prepared_pure_program_is_current(program);
}

bool cetta_prepared_pure_program_rebind_closed_invocation(
    CettaPreparedPureProgram *program, const CettaInvocation *invocation) {
    CettaExprLen arity = 0u;
    if (!program || !program->closed_program ||
        !cetta_invocation_arity(invocation, &arity) ||
        binding_value_is_contextual(invocation->head) ||
        invocation->head.skeleton->kind != ATOM_SYMBOL ||
        program->body.root >= program->node_len ||
        program->entry_head == SYMBOL_ID_NONE ||
        program->entry_head != invocation->head.skeleton->sym_id ||
        program->entry_argument_count != arity ||
        (arity && !program->entry_arguments))
        return false;
    /* Stage every operand before publishing any: a refused late operand
     * must not leave a mixture of two invocations in a reusable program. */
    for (CettaExprIndex index = 0u; index < arity; index++) {
        BindingValue value = cetta_invocation_argument(invocation, index);
        if (binding_value_is_contextual(value) || !value.skeleton ||
            atom_has_vars(value.skeleton))
            return false;
    }
    for (CettaExprIndex index = 0u; index < arity; index++)
        program->entry_arguments[index] =
            cetta_invocation_argument(invocation, index).skeleton;
    return true;
}

bool cetta_prepared_pure_program_rebind_closed_entry_call(
    CettaPreparedPureProgram *program, Atom *expression) {
    if (!expression || expression->kind != ATOM_EXPR || !expression->expr.len)
        return false;
    CettaInvocation invocation = {
        .head = binding_value_from_atom(expression->expr.elems[0]),
        .supplied = {.atoms = expression->expr.elems + 1u,
            .count = expression->expr.len - 1u},
    };
    return cetta_prepared_pure_program_rebind_closed_invocation(program, &invocation);
}

void cetta_prepared_pure_program_clear_closed_entry_call(
    CettaPreparedPureProgram *program) {
    if (!program || !program->entry_arguments)
        return;
    memset(program->entry_arguments, 0,
           sizeof(*program->entry_arguments) *
               program->entry_argument_count);
}

/* Whether an equation of `head` takes `arity` arguments. */
static bool prepared_pure_head_takes_arity(
    const CettaPreparedPureProgram *program, const PreparedPureHead *head,
    uint32_t arity) {
    for (uint32_t index = 0u; index < head->equation_count; index++) {
        if (program->equations[head->first_equation + index].arity == arity)
            return true;
    }
    return false;
}

/* Where an answer of a call goes: the step after the call in its caller's
 * step program, over the caller's locals as they stood at the call.  A NULL
 * continuation is the cursor's consumer.  Saved values are semantically
 * immutable; detachment may relocate their storage.  Every answer of the
 * call resumes the same state. */
typedef struct PreparedPureContinuation PreparedPureContinuation;
typedef struct PreparedPureNativeFrame PreparedPureNativeFrame;
struct PreparedPureContinuation {
    const PreparedPureContinuation *parent;
    Atom **locals;
    uint32_t body_index;
    uint32_t step;
    uint32_t slot;
    /* Detachment visits shared continuation tails only once. */
    bool locals_detached;
};

typedef struct {
    uint32_t head_index;
    uint32_t arity;
    uint32_t next_equation;
    size_t argument_base;
    bool matched_equation;
    /* Value-arena position before this call's arguments were built.  A call
     * entered as a last call inherits its caller's position, because its
     * arguments may share the caller's. */
    ArenaMark mark;
    /* Position once the call was entered: what its earlier equations built
     * lies above it and is dead when it tries the next. */
    ArenaMark alternative_mark;
    union {
        const PreparedPureContinuation *continuation;
        PreparedPureNativeFrame *native;
    };
} PreparedPureAnswerFrame;

#define PREPARED_PURE_NATIVE_FRAME UINT32_MAX

typedef struct PreparedPureNativeBind {
    CettaOwnedBind bind;
    CettaOwnedExecution replacement;
    CettaCallReturnCursor identity;
    struct PreparedPureNativeBind *previous;
    bool completes_callers;
} PreparedPureNativeBind;

struct PreparedPureNativeFrame {
    CettaCallReturnCursor returns;
    CettaOwnedExecution producer;
    const PreparedPureContinuation *continuation;
    PreparedPureNativeBind *bindings;
    Atom *head;
    bool entered;
    bool body_active;
    bool transferred;
};

/* Build a value tree over `locals`: matched variables for a direct answer,
 * or the running step program's locals. */
static bool prepared_pure_project_answer_value(
    CettaPreparedPureProgram *program, Arena *arena,
    Atom *const *locals, uint32_t local_count, uint32_t node_index,
    uint32_t depth, const CettaPreparedPureAnswerLimits *limits,
    size_t *scratch_remaining, bool *limit_hit, Atom **value_out) {
    if (value_out)
        *value_out = NULL;
    if (!program || !arena || (!locals && local_count > 0u) ||
        !value_out || node_index >= program->node_len ||
        depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return false;
    const PreparedPureNode *node = &program->nodes[node_index];
    if (node->kind == PREPARED_PURE_LITERAL) {
        *value_out = node->atom;
        return *value_out != NULL;
    }
    if (node->kind == PREPARED_PURE_SLOT) {
        if (node->auxiliary >= local_count)
            return false;
        *value_out = locals[node->auxiliary];
        return *value_out != NULL;
    }
    if (node->kind != PREPARED_PURE_BUILD ||
        node->first_child > program->child_len ||
        node->child_count > program->child_len - node->first_child)
        return false;

    size_t allocation_bound = 0u;
    if (!limits->construct_allocation_bound)
        return false;
    if (!limits->construct_allocation_bound(
            node->child_count, &allocation_bound) ||
        allocation_bound > *scratch_remaining) {
        *limit_hit = true;
        return false;
    }
    *scratch_remaining -= allocation_bound;

    enum { PREPARED_PURE_INLINE_ANSWER_CHILDREN = 16u };
    Atom *inline_children[PREPARED_PURE_INLINE_ANSWER_CHILDREN];
    Atom **children = node->child_count <=
            PREPARED_PURE_INLINE_ANSWER_CHILDREN
        ? inline_children
        : malloc(sizeof(*children) * node->child_count);
    if (!children)
        return false;
    bool ok = true;
    for (uint32_t child = 0u; child < node->child_count; child++) {
        if (!prepared_pure_project_answer_value(
                program, arena, locals, local_count,
                program->children[node->first_child + child],
                depth + 1u, limits, scratch_remaining, limit_hit,
                &children[child])) {
            ok = false;
            break;
        }
    }
    /* A head bound at run time builds data only when its value is data, as
     * in every other executor; otherwise the application is a call, which
     * a projection does not make. */
    if (ok)
        *value_out = prepared_pure_build_value(
            program, arena, node, children, node->child_count);
    if (ok && node->auxiliary == PREPARED_PURE_BUILD_DATA_HEAD &&
        !prepared_pure_bound_head_builds_data(program, *value_out))
        ok = false;
    if (children != inline_children)
        free(children);
    return ok && *value_out != NULL;
}

/* A cursor's arena starts with a small block and grows geometrically: most
 * cursors build little, and a suspended one keeps only what it holds. */
#define PREPARED_PURE_CURSOR_FIRST_BLOCK 256u

struct CettaPreparedPureAnswerCursor {
    CettaPreparedPureProgram *program;
    void *lifetime_hold;
    Arena *arena;
    Arena owned_arena;
    bool owns_arena;
    /* The frontier's values all live in the owned arena. */
    bool detached;
    CettaPreparedPureUnmatchedCall unmatched_call;
    CettaPreparedPureAnswerLimits limits;
    uint64_t remaining_transitions;
    /* A caller arena is charged and never recharged.  An owned arena bounds
     * the bytes live above base_live, so reclaimed storage is recharged. */
    size_t scratch_remaining;
    size_t base_live;
    size_t next_collection_bytes;
    uint64_t collections;
    uint64_t copied_bytes;
    CettaPreparedPureInterruptPollFn interrupt_poll;
    void *interrupt_context;
    uint32_t poll_interval;
    uint32_t poll_countdown;
    PreparedPureAnswerFrame *frames;
    size_t frame_len;
    size_t frame_cap;
    Atom **arguments;
    size_t argument_len;
    size_t argument_cap;
    /* Owned arena: the storage of the last answer, dead once consumed. */
    bool answer_pending;
    ArenaMark answer_mark;
    uint64_t answers;
    uint64_t tail_calls;
    CettaPreparedPureHandoffReason handoff;
    CettaCallOutcome last_return;
    bool native_started;
    bool native_frontier_owned;
    bool raised_return;
    bool transition_boundary;
    size_t native_metadata_bytes;
    CettaEvalCompletion completion;
    PreparedPureNativeFrame *native_spare;
    bool (*continuation_current)(const void *context);
    const void *continuation_context;
};

/* A cursor's authority: its program still answers for its space and the
 * caller's continuation is still current.  Both are read in one
 * observation of the shared space. */
static bool prepared_pure_answer_cursor_authority_current(
    const CettaPreparedPureAnswerCursor *cursor) {
    CETTA_SCOPED_SPACE_OBSERVE(authority, cursor && cursor->program ? cursor->program->space : NULL);
    return cetta_prepared_pure_program_is_current(cursor->program) &&
        (!cursor->continuation_current ||
         cursor->continuation_current(cursor->continuation_context));
}


static void prepared_pure_space_hold_release(void **hold) {
    if (space_lifetime_unpin)
        space_lifetime_unpin(*hold);
}

static __attribute__((noinline, cold)) size_t prepared_pure_gc_input_arenas(
        const CettaPreparedPureAnswerCursor *cursor, const Arena *arena,
        const Arena *survivor, uint32_t *identities, size_t capacity) {
    size_t count = 0u;
    for (size_t index = 0u; index < cursor->argument_len; index++) {
        const Atom *argument = cursor->arguments[index];
        uint32_t identity = argument ? argument->arena_id : 0u;
        if (!identity ||
            identity == arena->identity ||
            (survivor && identity == survivor->identity))
            continue;
        size_t found = 0u;
        while (found < count && identities[found] != identity)
            found++;
        if (found == count && count < capacity)
            identities[count++] = identity;
    }
    return count;
}

static bool prepared_pure_answer_cursor_detach_with_session(
    CettaPreparedPureAnswerCursor *cursor, AtomDeepCopySession *session);

/* Whether a relation the cursor enters is one of its program's. */
static bool prepared_pure_answer_cursor_see_head(
    CettaPreparedPureAnswerCursor *cursor, uint32_t head_index) {
    return head_index < cursor->program->head_len;
}

/* Reserve room for one more call before anything is written, so a failed
 * push leaves the frontier intact. */
static bool prepared_pure_answer_cursor_reserve(
    CettaPreparedPureAnswerCursor *cursor, uint32_t arity) {
    return arity <= 64u &&
        cursor->argument_len <= SIZE_MAX - arity &&
        prepared_pure_reserve(
            (void **)&cursor->frames, sizeof(*cursor->frames),
            &cursor->frame_cap, cursor->frame_len + 1u) &&
        prepared_pure_reserve(
            (void **)&cursor->arguments, sizeof(*cursor->arguments),
            &cursor->argument_cap, cursor->argument_len + arity);
}

/* A fresh entry rolls back to its entry position. Tail replacement instead
 * supplies the earlier caller position, keeping the two marks distinct. */
static void prepared_pure_answer_cursor_push_reserved(
    CettaPreparedPureAnswerCursor *cursor, uint32_t head_index,
    Atom *const *arguments, uint32_t arity, const ArenaMark *rollback_mark,
    const PreparedPureContinuation *continuation) {
    ArenaMark entered = arena_mark(cursor->arena);
    size_t base = cursor->argument_len;
    if (arity > 0u)
        memcpy(&cursor->arguments[base], arguments,
               sizeof(*cursor->arguments) * arity);
    cursor->frames[cursor->frame_len++] = (PreparedPureAnswerFrame){
        .head_index = head_index,
        .arity = arity,
        .argument_base = base,
        .mark = rollback_mark ? *rollback_mark : entered,
        .alternative_mark = entered,
        .continuation = continuation,
    };
    cursor->argument_len += arity;
}

/* Replacing an exhausted call transfers its arena position, without
 * resetting storage still read by the actual callee or continuation. A
 * native producer keeps its loan until its children retire. */
static ArenaMark prepared_pure_answer_cursor_retire_call(
        CettaPreparedPureAnswerCursor *cursor, size_t index, ArenaMark mark) {
    if (index + 1u != cursor->frame_len)
        return mark;
    const PreparedPureAnswerFrame *frame = &cursor->frames[index];
    if (frame->head_index == PREPARED_PURE_NATIVE_FRAME ||
        frame->head_index >= cursor->program->head_len ||
        frame->next_equation < cursor->program->heads[frame->head_index].equation_count)
        return mark;
    mark = frame->mark;
    cursor->argument_len = frame->argument_base;
    cursor->frame_len--;
    return mark;
}

static size_t prepared_pure_answer_cursor_scratch(
    const CettaPreparedPureAnswerCursor *cursor) {
    if (!cursor->owns_arena)
        return cursor->scratch_remaining;
    size_t live = arena_accounted_live_bytes(cursor->arena);
    size_t used = live > cursor->base_live ? live - cursor->base_live : 0u;
    return used < cursor->limits.max_scratch_bytes
        ? cursor->limits.max_scratch_bytes - used : 0u;
}

/* Copy only an owned graph. Permanent symbol IDs and immediate scalars may
 * come from the program; a foreign graph needs its own lifetime contract.
 * Returning NULL abandons the fresh copy without changing the source. */
static Atom *prepared_pure_answer_cursor_copy_owned(void *context, Atom *atom) {
    const Arena *source = context;
    if (atom->arena_id == source->identity || atom->kind == ATOM_SYMBOL)
        return atom;
    if (atom->kind == ATOM_GROUNDED &&
        (atom->ground.gkind == GV_INT || atom->ground.gkind == GV_FLOAT ||
         atom->ground.gkind == GV_BOOL))
        return atom;
    return NULL;
}

typedef struct {
    const PreparedPureContinuation *source;
    PreparedPureContinuation *target;
} PreparedPureContinuationCopy;

typedef struct {
    PreparedPureContinuationCopy *entries;
    size_t capacity;
    size_t length;
} PreparedPureContinuationCopies;

static size_t prepared_pure_continuation_hash(
    const PreparedPureContinuation *record) {
    uintptr_t hash = (uintptr_t)record >> 3u;
    hash ^= hash >> 17u;
    hash *= UINT64_C(0x9e3779b97f4a7c15);
    return (size_t)(hash ^ (hash >> 23u));
}

static PreparedPureContinuationCopy *prepared_pure_continuation_copy_slot(
    PreparedPureContinuationCopies *copies,
    const PreparedPureContinuation *source) {
    size_t slot = prepared_pure_continuation_hash(source) &
                  (copies->capacity - 1u);
    while (copies->entries[slot].source &&
           copies->entries[slot].source != source)
        slot = (slot + 1u) & (copies->capacity - 1u);
    return &copies->entries[slot];
}

static bool prepared_pure_continuation_copies_reserve(
    PreparedPureContinuationCopies *copies) {
    if (copies->capacity && copies->length < copies->capacity / 2u)
        return true;
    size_t capacity = copies->capacity ? copies->capacity * 2u : 32u;
    if (capacity <= copies->capacity ||
        capacity > SIZE_MAX / sizeof(*copies->entries))
        return false;
    PreparedPureContinuationCopy *entries =
        calloc(capacity, sizeof(*entries));
    if (!entries)
        return false;
    PreparedPureContinuationCopies grown = {
        .entries = entries,
        .capacity = capacity,
        .length = copies->length,
    };
    for (size_t index = 0u; index < copies->capacity; index++) {
        if (copies->entries[index].source)
            *prepared_pure_continuation_copy_slot(
                &grown, copies->entries[index].source) = copies->entries[index];
    }
    free(copies->entries);
    *copies = grown;
    return true;
}

static const PreparedPureBody *prepared_pure_continuation_body(
        const CettaPreparedPureAnswerCursor *cursor, const PreparedPureContinuation *source) {
    if (!arena_owns_ptr(cursor->arena, source))
        return NULL;
    const PreparedPureBody *body = prepared_pure_body(cursor->program, source->body_index);
    if (!body || source->slot >= body->frame_slot_count ||
        source->step < body->first_step || source->step - body->first_step >= body->step_count ||
        !source->locals || !arena_owns_ptr(cursor->arena, source->locals))
        return NULL;
    for (uint32_t slot = 0u; slot < body->frame_slot_count; slot++) {
        Atom *value = source->locals[slot];
        if (value && (atom_has_identity_grounded(value) || atom_has_thread_local_resource(value)))
            return NULL;
    }
    return body;
}

/* Continuation records and their local arrays are roots as well as the atoms
 * in those arrays. One map preserves shared tails; the same atom-copy episode
 * is used for arguments and every saved local. No source record is modified. */
static bool prepared_pure_answer_cursor_copy_continuation(
    CettaPreparedPureAnswerCursor *cursor, Arena *fresh,
    AtomDeepCopySession *copy, PreparedPureContinuationCopies *copies,
    const PreparedPureContinuation *source,
    const PreparedPureContinuation **target_out) {
    PreparedPureContinuation *previous = NULL;
    *target_out = NULL;
    while (source) {
        if (!prepared_pure_continuation_copies_reserve(copies))
            return false;
        PreparedPureContinuationCopy *entry =
            prepared_pure_continuation_copy_slot(copies, source);
        if (entry->source) {
            if (previous)
                previous->parent = entry->target;
            else
                *target_out = entry->target;
            return true;
        }
        const PreparedPureBody *body = prepared_pure_continuation_body(cursor, source);
        if (!body)
            return false;
        uint32_t count = body->frame_slot_count;
        if (fresh == cursor->arena && source->locals_detached) {
            /* Detachment already owns this immutable suffix under the
             * cursor's reset marks. Preserve its actual shared records;
             * relocating to a different arena still copies every node. */
            for (const PreparedPureContinuation *tail = source->parent; tail; tail = tail->parent)
                if (!tail->locals_detached || !prepared_pure_continuation_body(cursor, tail))
                    return false;
            if (previous)
                previous->parent = source;
            else
                *target_out = source;
            return true;
        }
        PreparedPureContinuation *target = arena_alloc(fresh, sizeof(*target));
        Atom **locals = arena_alloc(fresh, sizeof(*locals) * (count ? count : 1u));
        if (!target || !locals)
            return false;
        for (uint32_t slot = 0u; slot < count; slot++) {
            Atom *value = source->locals[slot];
            locals[slot] = value ? atom_deep_copy_session_copy(copy, value) : NULL;
            if (value && !locals[slot])
                return false;
        }
        *target = *source;
        target->locals = locals;
        target->parent = NULL;
        target->locals_detached = true;
        *entry = (PreparedPureContinuationCopy){source, target};
        copies->length++;
        if (previous)
            previous->parent = target;
        else
            *target_out = target;
        previous = target;
        source = source->parent;
    }
    return true;
}

/* Collection runs between transitions, after the previous answer's loan and
 * unyield window have expired. Arguments, pending alternatives and complete
 * saved continuations are copied before the old arena is retired. All copied
 * roots lie below the rebased marks; later alternative/pop resets cannot free
 * a sibling's roots. Equation ordinals and the residual stack stay unchanged. */
static bool prepared_pure_answer_cursor_relocate(
    CettaPreparedPureAnswerCursor *cursor, bool compact,
    const PreparedPureContinuation **extra) {
    size_t before = arena_accounted_live_bytes(cursor->arena);
    if (cursor->argument_len > SIZE_MAX / sizeof(Atom *) ||
        cursor->frame_len > SIZE_MAX / sizeof(PreparedPureAnswerFrame))
        return false;
    for (size_t index = 0u; index < cursor->frame_len; index++) {
        const PreparedPureAnswerFrame *frame = &cursor->frames[index];
        if (frame->head_index >= cursor->program->head_len ||
            frame->argument_base > cursor->argument_len ||
            frame->arity > cursor->argument_len - frame->argument_base)
            return false;
    }
    for (size_t index = 0u; index < cursor->argument_len; index++) {
        const Atom *argument = cursor->arguments[index];
        if (!argument || atom_has_identity_grounded(argument) ||
            atom_has_thread_local_resource(argument))
            return false;
    }

    Arena fresh;
    arena_init_detached(&fresh);
    arena_set_runtime_kind(&fresh, CETTA_ARENA_RUNTIME_KIND_SCRATCH);
    arena_set_ledger_tag(&fresh, CETTA_ARENA_LEDGER_CURSOR);
    arena_set_block_growth(&fresh, PREPARED_PURE_CURSOR_FIRST_BLOCK);
    Atom **arguments = cursor->argument_len
        ? malloc(sizeof(*arguments) * cursor->argument_len) : NULL;
    PreparedPureAnswerFrame *frames =
        malloc(sizeof(*frames) * cursor->frame_len);
    PreparedPureContinuationCopies continuations = {0};
    AtomDeepCopySession *copy = atom_deep_copy_session_new(&fresh);
    bool ok = copy && frames && (!cursor->argument_len || arguments);
    if (copy && compact)
        atom_deep_copy_session_set_resolver(
            copy, prepared_pure_answer_cursor_copy_owned, cursor->arena);
    for (size_t index = 0u; ok && index < cursor->argument_len; index++) {
        arguments[index] = atom_deep_copy_session_copy(
            copy, cursor->arguments[index]);
        ok = arguments[index] != NULL;
    }
    for (size_t index = 0u; ok && index < cursor->frame_len; index++) {
        frames[index] = cursor->frames[index];
        ok = prepared_pure_answer_cursor_copy_continuation(
            cursor, &fresh, copy, &continuations,
            cursor->frames[index].continuation, &frames[index].continuation);
    }
    const PreparedPureContinuation *saved_extra = NULL;
    if (ok && extra && *extra)
        ok = prepared_pure_answer_cursor_copy_continuation(
            cursor, &fresh, copy, &continuations, *extra, &saved_extra);
    atom_deep_copy_session_free(copy);
    free(continuations.entries);
    size_t after = arena_accounted_live_bytes(&fresh);
    if (!ok || (compact && after > before - before / 4u) ||
        (!compact && after > cursor->scratch_remaining)) {
        free(frames);
        free(arguments);
        arena_free(&fresh);
        return false;
    }

    if (cursor->argument_len)
        memcpy(cursor->arguments, arguments,
               sizeof(*arguments) * cursor->argument_len);
    bool owned_before = cursor->owns_arena;
    Arena old = cursor->owned_arena;
    cursor->owned_arena = fresh;
    cursor->arena = &cursor->owned_arena;
    cursor->owns_arena = true;
    ArenaMark mark = arena_mark(cursor->arena);
    for (size_t index = 0u; index < cursor->frame_len; index++) {
        frames[index].mark = mark;
        frames[index].alternative_mark = mark;
    }
    memcpy(cursor->frames, frames, sizeof(*frames) * cursor->frame_len);
    free(frames);
    free(arguments);
    if (extra)
        *extra = saved_extra;
    cursor->answer_pending = false;
    cursor->detached = true;
    cursor->base_live = 0u;
    cursor->next_collection_bytes = after > SIZE_MAX / 2u
        ? SIZE_MAX : after * 2u;
    cursor->collections += compact;
    cursor->copied_bytes = after > UINT64_MAX - cursor->copied_bytes
        ? UINT64_MAX : cursor->copied_bytes + after;
    /* Value registers and memo entries are transition-local scratch, not
     * saved continuations. Forget their pointer caches before freeing storage. */
    prepared_pure_memo_clear(cursor->program);
    cursor->program->slot_len = 0u;
    if (owned_before)
        arena_free(&old);
    return true;
}


static void prepared_pure_answer_cursor_collect(
    CettaPreparedPureAnswerCursor *cursor) {
    enum { MIN_COLLECTION_BYTES = 64u * 1024u };
    if (!cursor->owns_arena || cursor->frame_len == 0u ||
        cursor->answer_pending)
        return;
    size_t before = arena_accounted_live_bytes(cursor->arena);
    size_t threshold = cursor->next_collection_bytes;
    if (threshold < MIN_COLLECTION_BYTES)
        threshold = MIN_COLLECTION_BYTES;
    if (before < threshold)
        return;
    cursor->next_collection_bytes = before > SIZE_MAX / 2u
        ? SIZE_MAX : before * 2u;
    (void)prepared_pure_answer_cursor_relocate(cursor, true, NULL);
}

static CettaPreparedPureCursorStep prepared_pure_answer_cursor_handoff(
    CettaPreparedPureAnswerCursor *cursor,
    CettaPreparedPureHandoffReason reason) {
    if (prepared_pure_debug_enabled()) {
        static const char *const names[] = {
            "none", "unsupported", "no match", "limit", "interrupt", "stale",
        };
        fprintf(stderr, "prepared-pure cursor handoff: %s\n",
                (size_t)reason < sizeof(names) / sizeof(names[0])
                    ? names[reason] : "unknown");
    }
    cursor->handoff = reason;
    return CETTA_PREPARED_PURE_CURSOR_HANDOFF;
}

/* Undo a step that failed after advancing its call: the frontier returns to
 * the state before the step, and an owned arena drops what it built. */
static void prepared_pure_answer_cursor_restore_step(
    CettaPreparedPureAnswerCursor *cursor, size_t frame_index,
    uint32_t next_equation, bool matched_equation, ArenaMark step_mark) {
    PreparedPureAnswerFrame *frame = &cursor->frames[frame_index];
    frame->next_equation = next_equation;
    frame->matched_equation = matched_equation;
    if (cursor->owns_arena)
        arena_reset(cursor->arena, step_mark);
}

static bool prepared_pure_he_entry_arguments_without_space(
    const CettaPreparedPureProgram *program) {
    for (size_t i = 0u; program->entry_arguments &&
             i < program->entry_argument_count; i++) {
        if (prepared_pure_he_value_holds_space(program->entry_arguments[i], NULL))
            return false;
    }
    return true;
}

static PREPARED_PURE_ALWAYS_INLINE CettaPreparedPureAnswerCursor *
prepared_pure_answer_cursor_open_entry(
    CettaPreparedPureProgram *program, Atom *const *arguments,
    uint32_t arity, uint32_t head_index,
    const CettaPreparedPureAnswerCursorOptions *options) {
    if (!program || !options || !program->answer_producer ||
        (program->continuation_steps && !options->allow_continuations) ||
        !prepared_pure_program_current_observed(program) ||
        program->body.root >= program->node_len)
        return NULL;
    CettaPreparedPureAnswerCursor *cursor = calloc(1u, sizeof(*cursor));
    if (!cursor)
        return NULL;
    cursor->program = cetta_prepared_pure_program_retain(program);
    cursor->lifetime_hold = space_lifetime_pin
        ? space_lifetime_pin(program->space) : NULL;
    if (!cursor->program) {
        cetta_prepared_pure_answer_cursor_close(cursor);
        return NULL;
    }
    cursor->unmatched_call = options->unmatched_call;
    cursor->limits = options->limits;
    cursor->remaining_transitions = options->limits.max_transitions;
    cursor->scratch_remaining = options->limits.max_scratch_bytes;
    cursor->interrupt_poll = options->interrupt_poll;
    cursor->interrupt_context = options->interrupt_context;
    cursor->poll_interval = options->interrupt_poll_interval
        ? options->interrupt_poll_interval : 1u;
    cursor->poll_countdown = cursor->poll_interval;
    cursor->continuation_current = options->continuation_current;
    cursor->continuation_context = options->continuation_context;
    {
        arena_init(&cursor->owned_arena);
        arena_set_runtime_kind(
            &cursor->owned_arena, CETTA_ARENA_RUNTIME_KIND_SCRATCH);
        arena_set_ledger_tag(&cursor->owned_arena, CETTA_ARENA_LEDGER_CURSOR);
        arena_set_block_growth(
            &cursor->owned_arena, PREPARED_PURE_CURSOR_FIRST_BLOCK);
        arena_set_hashcons(&cursor->owned_arena, NULL);
        cursor->arena = &cursor->owned_arena;
        cursor->owns_arena = true;
    }

    bool ok = true;
    for (uint32_t index = 0u; ok && index < arity; index++)
        ok = arguments[index] != NULL;
    cursor->base_live = arena_accounted_live_bytes(cursor->arena);
    /* Sized for the entry call: most cursors stay one frame deep, and a
     * deeper one doubles from here. */
    if (ok && !cursor->frames) {
        cursor->frames = malloc(sizeof(*cursor->frames));
        cursor->frame_cap = cursor->frames ? 1u : 0u;
    }
    if (ok && arity && !cursor->arguments) {
        cursor->arguments = malloc(sizeof(*cursor->arguments) * arity);
        cursor->argument_cap = cursor->arguments ? arity : 0u;
    }
    ok = ok && prepared_pure_answer_cursor_reserve(cursor, arity);
    if (ok) {
        prepared_pure_answer_cursor_push_reserved(
            cursor, head_index, arguments, arity, NULL, NULL);
        ok = prepared_pure_answer_cursor_see_head(cursor, head_index);
    }
    if (!ok) {
        cetta_prepared_pure_answer_cursor_close(cursor);
        return NULL;
    }
    return cursor;
}

CettaPreparedPureAnswerCursor *cetta_prepared_pure_answer_cursor_open(
    CettaPreparedPureProgram *program,
    const CettaPreparedPureAnswerCursorOptions *options) {
    if (!program ||
        !prepared_pure_he_entry_arguments_without_space(program) ||
        program->body.root >= program->node_len)
        return NULL;
    const PreparedPureNode *entry = &program->nodes[program->body.root];
    if (entry->kind != PREPARED_PURE_CALL || entry->auxiliary >= program->head_len ||
        entry->child_count != program->entry_argument_count ||
        entry->child_count > 64u ||
        (entry->child_count && !program->entry_arguments))
        return NULL;
    return prepared_pure_answer_cursor_open_entry(program, program->entry_arguments,
        entry->child_count, entry->auxiliary, options);
}

static bool PREPARED_PURE_HOT prepared_pure_program_execute_internal(
    CettaPreparedPureProgram *program, Arena *arena,
    Atom *accumulator, Atom *item, Atom *runtime_expression,
    uint32_t step_node, uint32_t step_slot_count,
    bool closed,
    size_t nursery_budget_bytes,
    CettaPreparedPureInterruptPollFn interrupt_poll,
    void *interrupt_context,
    Atom **result_out, CettaCallOutcome *outcome, bool *native_entered);

static bool PREPARED_PURE_HOT prepared_pure_run_code_from(
    CettaPreparedPureProgram *program, Arena *arena, uint32_t first_code,
    uint32_t register_count, bool step, size_t nursery_budget_bytes,
    CettaPreparedPureInterruptPollFn interrupt_poll,
    void *interrupt_context, Atom **result_out, CettaCallOutcome *outcome);

static bool PREPARED_PURE_HOT PREPARED_PURE_NOINLINE prepared_pure_run_owned_code_from(
    CettaPreparedPureProgram *program, Arena *arena, uint32_t first_code,
    uint32_t register_count, bool step, size_t nursery_budget_bytes,
    CettaPreparedPureInterruptPollFn interrupt_poll,
    void *interrupt_context, Atom **result_out,
    CettaPreparedPureAnswerCursor *cursor,
    const PreparedPureContinuation *continuation);

/* The call a frame stands for, as data. */
static Atom *prepared_pure_answer_cursor_call_atom(
    CettaPreparedPureAnswerCursor *cursor, size_t frame_index) {
    CettaPreparedPureProgram *program = cursor->program;
    const PreparedPureAnswerFrame *frame = &cursor->frames[frame_index];
    enum { PREPARED_PURE_INLINE_CALL_ELEMENTS = 17u };
    Atom *inline_elements[PREPARED_PURE_INLINE_CALL_ELEMENTS];
    Atom **elements = frame->arity < PREPARED_PURE_INLINE_CALL_ELEMENTS
        ? inline_elements
        : malloc(sizeof(*elements) * (frame->arity + 1u));
    if (!elements || frame->head_index >= program->head_len)
        return NULL;
    elements[0] = atom_symbol_id(
        cursor->arena, program->heads[frame->head_index].head);
    if (frame->arity > 0u)
        memcpy(&elements[1], &cursor->arguments[frame->argument_base],
               sizeof(*elements) * frame->arity);
    Atom *call = elements[0]
        ? program->construct_value(cursor->arena, elements, frame->arity + 1u)
        : NULL;
    if (elements != inline_elements)
        free(elements);
    return call;
}

typedef enum {
    PREPARED_PURE_RUN_CONTINUE = 0,
    PREPARED_PURE_RUN_ANSWER,
    PREPARED_PURE_RUN_HANDOFF,
} PreparedPureRunResult;

/* A caller arena is charged for what an executor evaluation built; an owned
 * arena is measured live. */
static bool prepared_pure_answer_cursor_charge(
    CettaPreparedPureAnswerCursor *cursor, size_t live_before) {
    if (cursor->owns_arena)
        return prepared_pure_answer_cursor_scratch(cursor) > 0u;
    size_t live = arena_accounted_live_bytes(cursor->arena);
    size_t built = live > live_before ? live - live_before : 0u;
    if (built > cursor->scratch_remaining) {
        cursor->scratch_remaining = 0u;
        return false;
    }
    cursor->scratch_remaining -= built;
    return true;
}

static void prepared_pure_native_clear(PreparedPureNativeFrame *native) {
    if (!native)
        return;
    cetta_owned_execution_cancel(&native->producer);
    PreparedPureNativeBind *node = native->bindings;
    while (node) {
        PreparedPureNativeBind *previous = node->previous;
        cetta_owned_execution_cancel(&node->replacement);
        free(node);
        node = previous;
    }
    memset(native, 0, sizeof(*native));
}

static void prepared_pure_native_release(PreparedPureNativeFrame *native) {
    if (!native)
        return;
    prepared_pure_native_clear(native);
    free(native);
}

static bool prepared_pure_native_replacement(void *context,
        const CettaOwnedReturn *returned, CettaOwnedExecution *body) {
    PreparedPureNativeBind *node = context;
    if (node->replacement.computation) {
        *body = node->replacement;
        node->replacement = (CettaOwnedExecution){0};
        return true;
    }
    if (node->completes_callers || returned->outcome.kind != CETTA_CALL_VALUE ||
        returned->outcome.result_form != CETTA_CALL_RESULT_COMPLETED_VALUE ||
        !returned->outcome.term || atom_has_vars(returned->outcome.term) ||
        atom_has_thread_local_resource(returned->outcome.term))
        return false;
    node->completes_callers = false;
    node->identity = (CettaCallReturnCursor){
        .outcome = returned->outcome, .environment = returned->environment};
    cetta_owned_execution_init(body, &node->identity, cetta_call_return_next, NULL);
    return true;
}

/* An incomplete callback cannot decline into another execution. A complete
 * pre-entry decline transfers no output storage, whatever it contains. */
static PREPARED_PURE_ALWAYS_INLINE bool prepared_pure_invoke_native_source(
        CettaPreparedPureProgram *program, Arena *arena,
        const CettaInvocation *invocation, bool execute,
        CettaCallOutcome *outcome, CettaEvalCompletion *completion) {
    *completion = CETTA_EVAL_COMPLETE;
    bool entered = execute && program->source_view.native_call &&
        program->source_view.native_call(program->source_view.native_context,
            program->space, arena, invocation, outcome, completion);
    if (*completion != CETTA_EVAL_COMPLETE)
        *outcome = cetta_call_interrupted();
    else if (!entered)
        *outcome = (CettaCallOutcome){0};
    return entered;
}

/* Prepare storage before entry. The tagged result decides whether ordinary
 * value execution can continue; an entered residual is never invoked again. */
static PreparedPureRunResult prepared_pure_native_invoke(
        CettaPreparedPureAnswerCursor *cursor, Atom *head, Atom *const *arguments,
        uint32_t arity, bool execute, CettaCallOutcome *outcome, bool *entered,
        Atom **inline_value) {
    CettaPreparedPureProgram *program = cursor->program;
    if (!prepared_pure_answer_cursor_reserve(cursor, arity))
        goto capacity;
    if (!cursor->native_spare) {
        cursor->native_spare = calloc(1u, sizeof(*cursor->native_spare));
        if (!cursor->native_spare)
            goto capacity;
        cursor->native_metadata_bytes += sizeof(*cursor->native_spare);
    }
    CettaInvocation invocation = {.head = binding_value_from_atom(head),
        .supplied = {.atoms = arguments, .count = arity}};
    CettaEvalCompletion completion;
    *entered = prepared_pure_invoke_native_source(program, cursor->arena,
        &invocation, execute, outcome, &completion);
    cursor->native_started |= *entered;
    if (completion != CETTA_EVAL_COMPLETE) {
        cetta_eval_completion_record(&cursor->completion, completion);
        (void)prepared_pure_answer_cursor_handoff(cursor,
            CETTA_PREPARED_PURE_HANDOFF_INTERRUPT);
        return PREPARED_PURE_RUN_HANDOFF;
    }
    if (*entered && !prepared_pure_answer_cursor_authority_current(cursor)) {
        (void)prepared_pure_answer_cursor_handoff(cursor, CETTA_PREPARED_PURE_HANDOFF_STALE);
        return PREPARED_PURE_RUN_HANDOFF;
    }
    if (*entered && outcome->kind == CETTA_CALL_VALUE && outcome->term &&
        outcome->result_form == CETTA_CALL_RESULT_COMPLETED_VALUE &&
        !atom_has_vars(outcome->term) && !atom_has_thread_local_resource(outcome->term)) {
        *inline_value = outcome->term;
        return PREPARED_PURE_RUN_ANSWER;
    }
    if (*entered && outcome->kind == CETTA_CALL_FAILURE)
        return PREPARED_PURE_RUN_CONTINUE;
    return PREPARED_PURE_RUN_HANDOFF;
capacity:
    (void)prepared_pure_answer_cursor_handoff(cursor, CETTA_PREPARED_PURE_HANDOFF_LIMIT);
    return PREPARED_PURE_RUN_HANDOFF;
}

static PreparedPureRunResult prepared_pure_native_retain(
        CettaPreparedPureAnswerCursor *cursor, Atom *head, Atom *const *arguments,
        uint32_t arity, CettaCallOutcome outcome, bool entered,
        const PreparedPureContinuation *continuation) {
    /* Synchronous native calls borrow their operands. Only a retained native
     * producer can outlive the parent's current heap segment. Own its full
     * frontier before installing the opaque producer, while detachment can
     * still traverse every ordinary frame. Keep an entered return on failure
     * so capacity exhaustion cannot retry its effects. */
    Atom *owned[64];
    CettaCallOutcome saved = outcome;
    const PreparedPureContinuation *saved_continuation = continuation;
    PreparedPureContinuationCopies records = {0};
    AtomDeepCopySession *copy = atom_deep_copy_session_new(cursor->arena);
    bool ok = arity <= 64u && copy &&
        prepared_pure_answer_cursor_detach_with_session(cursor, copy);
    for (uint32_t i = 0u; ok && i < arity; i++) {
        owned[i] = atom_deep_copy_session_copy(copy, arguments[i]);
        ok = owned[i] != NULL;
    }
    if (ok && outcome.term)
        ok = (saved.term = atom_deep_copy_session_copy(copy, outcome.term)) != NULL;
    if (ok && outcome.delayed)
        ok = (saved.delayed = atom_deep_copy_session_copy(copy, outcome.delayed)) != NULL;
    if (ok && saved_continuation)
        ok = prepared_pure_answer_cursor_copy_continuation(cursor, cursor->arena,
            copy, &records, saved_continuation, &saved_continuation);
    atom_deep_copy_session_free(copy);
    free(records.entries);
    PreparedPureNativeFrame *native = cursor->native_spare;
    cursor->native_spare = NULL;
    native->head = head;
    native->entered = entered;
    native->continuation = ok ? saved_continuation : continuation;
    native->returns = (CettaCallReturnCursor){.outcome = ok ? saved : outcome};
    if (entered)
        cetta_owned_execution_init(&native->producer, &native->returns,
                                  cetta_call_return_next, NULL);
    prepared_pure_answer_cursor_push_reserved(cursor, PREPARED_PURE_NATIVE_FRAME,
        ok ? owned : arguments, arity, NULL, NULL);
    cursor->frames[cursor->frame_len - 1u].native = native;
    if (!ok) {
        (void)prepared_pure_answer_cursor_handoff(cursor,
            CETTA_PREPARED_PURE_HANDOFF_LIMIT);
        return PREPARED_PURE_RUN_HANDOFF;
    }
    if (!entered) {
        (void)prepared_pure_answer_cursor_handoff(cursor,
            CETTA_PREPARED_PURE_HANDOFF_NATIVE_RETURN);
        return PREPARED_PURE_RUN_HANDOFF;
    }
    return PREPARED_PURE_RUN_CONTINUE;
}

/* Retain the actual return and remaining CPS body, never its source call. */
static PreparedPureRunResult prepared_pure_answer_cursor_native(
        CettaPreparedPureAnswerCursor *cursor, uint32_t equation, uint32_t pc,
        const PreparedPureStep *step,
        const PreparedPureContinuation *continuation, bool execute_native,
        Atom **inline_value) {
    CettaPreparedPureProgram *program = cursor->program;
    const PreparedPureBody *body = prepared_pure_body(program, equation);
    if (!body || step->node >= program->node_len)
        return PREPARED_PURE_RUN_HANDOFF;
    const PreparedPureNode node = program->nodes[step->node];
    uint32_t arity = node.child_count;
    if (!node.atom || node.atom->kind != ATOM_SYMBOL || arity > 64u ||
        node.first_child > program->child_len ||
        arity > program->child_len - node.first_child)
        return PREPARED_PURE_RUN_HANDOFF;
    Atom *arguments[64];
    size_t scratch = prepared_pure_answer_cursor_scratch(cursor);
    bool limit = false;
    for (uint32_t index = 0u; index < arity; index++) {
        if (!prepared_pure_project_answer_value(program, cursor->arena,
                program->slots, body->frame_slot_count,
                program->children[node.first_child + index], 0u,
                &cursor->limits, &scratch, &limit, &arguments[index]))
            return PREPARED_PURE_RUN_HANDOFF;
    }
    if (!cursor->owns_arena)
        cursor->scratch_remaining = scratch;
    CettaCallOutcome outcome = {0};
    bool entered = false;
    PreparedPureRunResult result = prepared_pure_native_invoke(cursor, node.atom,
        arguments, arity, execute_native, &outcome, &entered, inline_value);
    if (result != PREPARED_PURE_RUN_HANDOFF ||
        (cursor->handoff != CETTA_PREPARED_PURE_HANDOFF_NONE &&
         cursor->handoff != CETTA_PREPARED_PURE_HANDOFF_STALE))
        return result;
    bool captured = true;
    if (!step->auxiliary) {
        uint32_t count = body->frame_slot_count;
        PreparedPureContinuation *record = arena_alloc(cursor->arena, sizeof(*record));
        Atom **locals = arena_alloc(cursor->arena,
            sizeof(*locals) * (count ? count : 1u));
        captured = record && locals;
        if (captured) {
            memcpy(locals, program->slots, sizeof(*locals) * count);
            *record = (PreparedPureContinuation){.parent = continuation,
                .locals = locals, .body_index = equation, .step = pc + 1u,
                .slot = step->slot};
            continuation = record;
        }
    }
    result = prepared_pure_native_retain(cursor, node.atom, arguments, arity,
        outcome, entered, continuation);
    if (!captured) {
        (void)prepared_pure_answer_cursor_handoff(cursor, CETTA_PREPARED_PURE_HANDOFF_LIMIT);
        return PREPARED_PURE_RUN_HANDOFF;
    }
    return cursor->handoff == CETTA_PREPARED_PURE_HANDOFF_NONE
        ? result : PREPARED_PURE_RUN_HANDOFF;
}

/* A register node's operation on two operand values, decided unboxed where
 * prepared_pure_inline_register_scalar decides it on the same values:
 * structural equality of operands known to share a type, and small exact
 * integers without overflow.  False leaves it to the boxed arm. */
static PREPARED_PURE_ALWAYS_INLINE bool prepared_pure_ready_register_scalar(
    const CettaPreparedPureProgram *program, const PreparedPureNode *node,
    Atom *left_atom, Atom *right_atom, CettaPlainScalar *out) {
    bool left_integer = left_atom->kind == ATOM_GROUNDED &&
        left_atom->ground.gkind == GV_INT;
    bool right_integer = right_atom->kind == ATOM_GROUNDED &&
        right_atom->ground.gkind == GV_INT;
    if (node->instruction == CETTA_GSLT_REGISTER_INSTRUCTION_ATOM_EQUAL) {
        if (prepared_pure_equality_needs_observation(left_atom) ||
            prepared_pure_equality_needs_observation(right_atom))
            return false;
        PreparedPureScalar left = {.atom = left_atom};
        PreparedPureScalar right = {.atom = right_atom};
        if (node->result_kind != CETTA_GSLT_REGISTER_RESULT_BOOLEAN ||
            (!program->total_structural_equality &&
             !prepared_pure_scalar_operands_share_type(
                 program, node, &left, &right)))
            return false;
        *out = (CettaPlainScalar){
            .kind = CETTA_PLAIN_SCALAR_BOOL,
            .as.boolean = left_integer && right_integer
                ? left_atom->ground.ival == right_atom->ground.ival
                : atom_value_eq(left_atom, right_atom),
        };
        return true;
    }
    CettaGsltRegisterOperandDiscipline discipline;
    if (!left_integer || !right_integer ||
        !cetta_gslt_register_operand_discipline(
            node->instruction, &discipline) ||
        discipline != CETTA_GSLT_REGISTER_OPERANDS_EXACT_INTEGER_OPERANDS)
        return false;
    int64_t integer = 0;
    bool boolean = false;
    bool promote = false;
    CettaGsltRegisterResultKind kind = node->result_kind;
    if (!cetta_gslt_register_execute_small_binary(
            node->instruction, &integer, &boolean,
            left_atom->ground.ival, right_atom->ground.ival, &kind, &promote) ||
        promote || kind != node->result_kind)
        return false;
    if (kind == CETTA_GSLT_REGISTER_RESULT_EXACT_INTEGER) {
        *out = (CettaPlainScalar){
            .kind = CETTA_PLAIN_SCALAR_INT, .as.integer = integer};
        return true;
    }
    if (kind == CETTA_GSLT_REGISTER_RESULT_BOOLEAN) {
        *out = (CettaPlainScalar){
            .kind = CETTA_PLAIN_SCALAR_BOOL, .as.boolean = boolean};
        return true;
    }
    return false;
}

/* Keep general float dispatch off the small-integer register arm: that arm
 * remains a call-free inline operation, including in the branch executor. */
static PREPARED_PURE_NOINLINE bool prepared_pure_ready_float_scalar(
    const PreparedPureNode *node, Atom *left_atom, Atom *right_atom,
    CettaPlainScalar *out) {
    CettaGsltPreparedPureIntrinsicInstruction instruction;
    CettaPlainScalar arguments[2];
    if (!node->atom || node->atom->kind != ATOM_SYMBOL ||
        !cetta_prepared_pure_intrinsic_program(node->atom->sym_id, 2u, &instruction) ||
        instruction != CETTA_GSLT_PREPARED_PURE_INTRINSIC_GROUNDED_DISPATCH ||
        !grounded_plain_scalar_from_atom(left_atom, &arguments[0]) ||
        !grounded_plain_scalar_from_atom(right_atom, &arguments[1]) ||
        (arguments[0].kind != CETTA_PLAIN_SCALAR_FLOAT &&
         arguments[1].kind != CETTA_PLAIN_SCALAR_FLOAT))
        return false;
    return grounded_try_plain_scalar_operation(node->atom, arguments, 2u, out) &&
        (node->result_kind != CETTA_GSLT_REGISTER_RESULT_BOOLEAN ||
         out->kind == CETTA_PLAIN_SCALAR_BOOL);
}

/* The value of a register node on its operand values, as its frame
 * computes it; NULL where the frame declines. */
static PREPARED_PURE_ALWAYS_INLINE Atom *prepared_pure_ready_register(
    const CettaPreparedPureProgram *program, Arena *arena,
    const PreparedPureNode *node, Atom *const *values, uint32_t count) {
    CettaPlainScalar scalar;
    if (count == 2u &&
        (prepared_pure_ready_register_scalar(
            program, node, values[0], values[1], &scalar) ||
         prepared_pure_ready_float_scalar(node, values[0], values[1], &scalar))) {
        if (scalar.kind == CETTA_PLAIN_SCALAR_BOOL)
            return prepared_pure_boolean_atom(
                program, arena, scalar.as.boolean);
        if (scalar.kind == CETTA_PLAIN_SCALAR_INT)
            return atom_int(arena, scalar.as.integer);
        if (scalar.kind == CETTA_PLAIN_SCALAR_FLOAT)
            return atom_float(arena, scalar.as.floating);
    }
    Atom *value = prepared_pure_execute_register(
        program, arena, node->instruction, node->result_kind,
        node->undefined_type_operands, values, count);
    if (!value)
        value = prepared_pure_execute_register_intrinsic(
            program, arena, node->result_kind, node->atom, values, count);
    return value && !(value->kind == ATOM_EXPR && atom_is_error(value))
        ? value : NULL;
}

/* An EVAL or RETURN over the installed locals keeps logical exhaustion
 * separate from a worker that cannot realize the step. */
static bool prepared_pure_answer_step_return(
    CettaPreparedPureAnswerCursor *cursor, const PreparedPureStep *step,
    uint32_t slot_count, bool *limit_hit, CettaCallOutcome *outcome) {
    *outcome = (CettaCallOutcome){0};
    CettaPreparedPureProgram *program = cursor->program;
    Atom *value = NULL;
    size_t live_before = arena_accounted_live_bytes(cursor->arena);
    if (step->value_tree) {
        size_t scratch = prepared_pure_answer_cursor_scratch(cursor);
        if (!prepared_pure_project_answer_value(
                program, cursor->arena, program->slots, slot_count,
                step->node, 0u, &cursor->limits, &scratch, limit_hit,
                &value))
            return false;
        if (!cursor->owns_arena)
            cursor->scratch_remaining = scratch;
        *outcome = cetta_call_completed_value(value);
        return true;
    }
    /* Native-aware CPS splits computations at ready operand boundaries.
     * A scalar leaf uses the same bounded operation as the node machine;
     * entering a whole executor for each such leaf repeats its setup. */
    if (program->has_native_calls && prepared_pure_code_enabled() &&
        !prepared_pure_scalar_tree_reference_enabled() &&
        step->node < program->node_len &&
        program->nodes[step->node].kind == PREPARED_PURE_REGISTER) {
        const PreparedPureNode *node = &program->nodes[step->node];
        bool ready = node->child_count == 2u;
        Atom *operands[2];
        for (uint32_t index = 0u; ready && index < 2u; index++) {
            operands[index] = prepared_pure_immediate_value(program,
                &program->nodes[program->children[node->first_child + index]], 0u);
            ready = operands[index] != NULL;
        }
        if (ready)
            value = prepared_pure_ready_register(program, cursor->arena, node, operands, 2u);
        else {
            uint32_t budget = PREPARED_PURE_INLINE_NODES;
            value = prepared_pure_inline_value(program, cursor->arena,
                node, 0u, PREPARED_PURE_INLINE_DEPTH, &budget);
        }
        if (value) {
            if (!prepared_pure_answer_cursor_charge(cursor, live_before)) {
                *limit_hit = true;
                return false;
            }
            *outcome = cetta_call_completed_value(value);
            return true;
        }
    }
    /* A step's region runs as its register code when the program has
     * code, over the same slots, as the node executor would run it. */
    bool evaluated = program->code_ready && step->coded
        ? prepared_pure_run_code_from(
              program, cursor->arena, step->first_code,
              step->register_count, true, 0u, NULL, NULL, &value, outcome)
        : prepared_pure_program_execute_internal(
              program, cursor->arena, NULL, NULL, NULL, step->node,
              slot_count, true, 0u, NULL, NULL, &value, outcome, NULL);
    program->frame_len = 0u;
    program->value_len = 0u;
    program->slot_len = slot_count;
    if (!prepared_pure_answer_cursor_charge(cursor, live_before)) {
        *limit_hit = true;
        return false;
    }
    if (evaluated)
        *outcome = cetta_call_completed_value(value);
    return evaluated || outcome->kind == CETTA_CALL_FAILURE ||
        outcome->kind == CETTA_CALL_INTERRUPTED;
}

/* Enter the call of a CALL or TAIL step.  A CALL records where its answers
 * resume; a TAIL passes on the continuation it runs under.  The caller is
 * the frontier's last call; with no equation left it is replaced. */
static PreparedPureRunResult prepared_pure_answer_cursor_enter(
    CettaPreparedPureAnswerCursor *cursor, size_t frame_index,
    uint32_t ordinal, bool matched_before, ArenaMark step_mark,
    uint32_t equation_index, uint32_t pc, const PreparedPureStep *step,
    const PreparedPureContinuation *continuation) {
    CettaPreparedPureProgram *program = cursor->program;
    const PreparedPureBody *body = prepared_pure_body(program, equation_index);
    uint32_t callee = step->auxiliary;
    uint32_t arity = step->arity;
    if (!body || callee >= program->head_len || arity > 64u ||
        step->first_argument > program->step_argument_len ||
        arity > program->step_argument_len - step->first_argument) {
        prepared_pure_answer_cursor_restore_step(
            cursor, frame_index, ordinal, matched_before, step_mark);
        (void)prepared_pure_answer_cursor_handoff(
            cursor, CETTA_PREPARED_PURE_HANDOFF_UNSUPPORTED);
        return PREPARED_PURE_RUN_HANDOFF;
    }
    enum { PREPARED_PURE_INLINE_STEP_ARGUMENTS = 16u };
    Atom *inline_arguments[PREPARED_PURE_INLINE_STEP_ARGUMENTS];
    Atom **arguments = arity <= PREPARED_PURE_INLINE_STEP_ARGUMENTS
        ? inline_arguments
        : malloc(sizeof(*arguments) * arity);
    size_t scratch = prepared_pure_answer_cursor_scratch(cursor);
    bool limit_hit = false;
    bool projected = arguments != NULL;
    for (uint32_t index = 0u; projected && index < arity; index++) {
        projected = prepared_pure_project_answer_value(
                program, cursor->arena, program->slots,
                body->frame_slot_count,
                program->step_arguments[step->first_argument + index],
                0u, &cursor->limits, &scratch, &limit_hit,
                &arguments[index]) &&
            arguments[index] &&
            !atom_has_vars(arguments[index]) &&
            !atom_has_thread_local_resource(arguments[index]);
    }
    if (!cursor->owns_arena)
        cursor->scratch_remaining = scratch;
    const PreparedPureContinuation *callee_continuation = continuation;
    if (projected && step->kind == PREPARED_PURE_STEP_CALL) {
        size_t live_before = arena_accounted_live_bytes(cursor->arena);
        uint32_t slot_count = body->frame_slot_count;
        PreparedPureContinuation *record =
            arena_alloc(cursor->arena, sizeof(*record));
        Atom **locals = arena_alloc(
            cursor->arena, sizeof(*locals) * (slot_count ? slot_count : 1u));
        if (!record || !locals) {
            projected = false;
        } else {
            if (slot_count > 0u)
                memcpy(locals, program->slots, sizeof(*locals) * slot_count);
            *record = (PreparedPureContinuation){
                .parent = continuation,
                .locals = locals,
                .body_index = equation_index,
                .step = pc + 1u,
                .slot = step->slot,
            };
            callee_continuation = record;
            if (!prepared_pure_answer_cursor_charge(cursor, live_before)) {
                projected = false;
                limit_hit = true;
            }
        }
    }
    bool reserved = projected &&
        prepared_pure_answer_cursor_reserve(cursor, arity);
    if (!reserved) {
        if (arguments != inline_arguments)
            free(arguments);
        prepared_pure_answer_cursor_restore_step(
            cursor, frame_index, ordinal, matched_before, step_mark);
        (void)prepared_pure_answer_cursor_handoff(
            cursor, limit_hit || projected
                ? CETTA_PREPARED_PURE_HANDOFF_LIMIT
                : CETTA_PREPARED_PURE_HANDOFF_UNSUPPORTED);
        return PREPARED_PURE_RUN_HANDOFF;
    }
    ArenaMark child_mark = prepared_pure_answer_cursor_retire_call(
        cursor, frame_index, step_mark);
    prepared_pure_answer_cursor_push_reserved(
        cursor, callee, arguments, arity, &child_mark, callee_continuation);
    if (arguments != inline_arguments)
        free(arguments);
    if (step->kind == PREPARED_PURE_STEP_TAIL)
        cursor->tail_calls++;
    else
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PREPARED_PURE_ANSWER_PRODUCER_CONTINUATION_CALL);
    if (!prepared_pure_answer_cursor_see_head(cursor, callee)) {
        (void)prepared_pure_answer_cursor_handoff(
            cursor, CETTA_PREPARED_PURE_HANDOFF_UNSUPPORTED);
        return PREPARED_PURE_RUN_HANDOFF;
    }
    return PREPARED_PURE_RUN_CONTINUE;
}

/* Run a step program from a matched equation's first step, or deliver a
 * value to `continuation`, until an answer reaches the consumer, a call is
 * entered, or no answer remains on this path.  Each resumption starts from
 * the continuation's own copy of the caller's locals. */
static PreparedPureRunResult prepared_pure_answer_cursor_run(
    CettaPreparedPureAnswerCursor *cursor, size_t frame_index,
    uint32_t ordinal, bool matched_before, ArenaMark step_mark,
    uint32_t equation_index, const PreparedPureContinuation *continuation,
    Atom *delivered, Atom **answer_out) {
    CettaPreparedPureProgram *program = cursor->program;
    const PreparedPureBody *body = NULL;
    uint32_t equation = equation_index;
    uint32_t pc = 0u;
    Atom *value = delivered;
    ArenaMark value_mark = step_mark;
    bool limit_hit = false;
    if (!value) {
        body = prepared_pure_body(program, equation);
        if (!body || !prepared_pure_reserve(
                (void **)&program->slots, sizeof(*program->slots),
                &program->slot_cap, body->frame_slot_count))
            goto unsupported;
        if (body->local_count > 0u)
            memcpy(program->slots, program->match_values,
                   sizeof(*program->slots) * body->local_count);
        if (body->frame_slot_count > body->local_count)
            memset(&program->slots[body->local_count], 0,
                   sizeof(*program->slots) *
                       (body->frame_slot_count - body->local_count));
        program->slot_len = body->frame_slot_count;
        pc = body->first_step;
        if (program->has_native_calls && program->code_ready && body->register_entry &&
            prepared_pure_code_enabled() && cursor->remaining_transitions >= 64u) {
            PreparedPureAnswerFrame *entered = &cursor->frames[frame_index];
            const PreparedPureHead *head = &program->heads[entered->head_index];
            if (head->unique_match)
                entered->next_equation = head->equation_count;
            Atom *result = NULL;
            size_t nursery = cursor->limits.max_scratch_bytes / 2u;
            if (nursery > 1024u * 1024u)
                nursery = 1024u * 1024u;
            bool completed = prepared_pure_run_owned_code_from(program, cursor->arena,
                body->first_code, body->register_count, true, nursery,
                cursor->interrupt_poll, cursor->interrupt_context, &result,
                cursor, continuation);
            if (!completed) {
                if (!cursor->native_started &&
                    cursor->handoff == CETTA_PREPARED_PURE_HANDOFF_UNSUPPORTED)
                    goto unsupported;
                return cursor->handoff == CETTA_PREPARED_PURE_HANDOFF_NONE
                    ? PREPARED_PURE_RUN_CONTINUE : PREPARED_PURE_RUN_HANDOFF;
            }
            value = result;
        }
    }
    for (;;) {
        if (value) {
            if (!continuation) {
                cursor->answers++;
                if (cursor->owns_arena) {
                    cursor->answer_pending = true;
                    cursor->answer_mark = value_mark;
                }
                *answer_out = value;
                return PREPARED_PURE_RUN_ANSWER;
            }
            equation = continuation->body_index;
            if (!prepared_pure_body(program, equation))
                goto unsupported;
            body = prepared_pure_body(program, equation);
            if (continuation->slot >= body->frame_slot_count ||
                !prepared_pure_reserve(
                    (void **)&program->slots, sizeof(*program->slots),
                    &program->slot_cap, body->frame_slot_count))
                goto unsupported;
            memcpy(program->slots, continuation->locals,
                   sizeof(*program->slots) * body->frame_slot_count);
            program->slots[continuation->slot] = value;
            program->slot_len = body->frame_slot_count;
            pc = continuation->step;
            continuation = continuation->parent;
            value = NULL;
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_PREPARED_PURE_ANSWER_PRODUCER_RESUMPTION);
            continue;
        }
        if (pc < body->first_step ||
            pc - body->first_step >= body->step_count)
            goto unsupported;
        const PreparedPureStep *step = &program->steps[pc];
        switch (step->kind) {
        case PREPARED_PURE_STEP_EVAL:
        case PREPARED_PURE_STEP_RETURN: {
            ArenaMark mark = arena_mark(cursor->arena);
            CettaCallOutcome returned;
            bool handled = prepared_pure_answer_step_return(
                cursor, step, body->frame_slot_count, &limit_hit, &returned);
            if (handled && returned.kind == CETTA_CALL_FAILURE)
                return PREPARED_PURE_RUN_CONTINUE;
            if (handled && returned.kind == CETTA_CALL_INTERRUPTED) {
                (void)prepared_pure_answer_cursor_handoff(
                    cursor, CETTA_PREPARED_PURE_HANDOFF_INTERRUPT);
                return PREPARED_PURE_RUN_HANDOFF;
            }
            Atom *result = handled && returned.kind == CETTA_CALL_VALUE
                ? returned.term : NULL;
            if (!result && cursor->native_started && !limit_hit) {
                PreparedPureStep pending = *step;
                pending.auxiliary = step->kind == PREPARED_PURE_STEP_RETURN;
                PreparedPureRunResult retained = prepared_pure_answer_cursor_native(
                    cursor, equation, pc, &pending, continuation, false, &result);
                if (cursor->handoff != CETTA_PREPARED_PURE_HANDOFF_NONE)
                    return retained;
            }
            if (!result || atom_has_vars(result) ||
                atom_has_thread_local_resource(result))
                goto unsupported;
            if (step->kind == PREPARED_PURE_STEP_RETURN) {
                value = result;
                value_mark = mark;
                break;
            }
            if (step->slot >= body->frame_slot_count)
                goto unsupported;
            program->slots[step->slot] = result;
            pc++;
            break;
        }
        case PREPARED_PURE_STEP_NATIVE: {
            Atom *result = NULL;
            PreparedPureRunResult native = prepared_pure_answer_cursor_native(
                cursor, equation, pc, step, continuation, true, &result);
            if (native == PREPARED_PURE_RUN_HANDOFF) {
                if (cursor->handoff == CETTA_PREPARED_PURE_HANDOFF_NONE)
                    goto unsupported;
                return native;
            }
            if (!result)
                return PREPARED_PURE_RUN_CONTINUE;
            if (step->auxiliary) {
                value = result;
                value_mark = step_mark;
            } else {
                if (step->slot >= body->frame_slot_count)
                    goto unsupported;
                program->slots[step->slot] = result;
                pc++;
            }
            break;
        }
        case PREPARED_PURE_STEP_MATCH:
        case PREPARED_PURE_STEP_MATCH_ELSE: {
            if (step->slot >= body->frame_slot_count ||
                step->auxiliary >= program->bind_pattern_len ||
                !program->slots[step->slot])
                goto unsupported;
            PreparedPureMatchState matched =
                prepared_pure_match_bind_pattern(
                    program, &program->bind_patterns[step->auxiliary], 0u,
                    program->slots[step->slot]);
            if (matched == PREPARED_PURE_MATCH_MISMATCH) {
                if (step->kind == PREPARED_PURE_STEP_MATCH_ELSE) {
                    pc = step->target;
                    break;
                }
                return PREPARED_PURE_RUN_CONTINUE;
            }
            if (matched != PREPARED_PURE_MATCH_MATCHED)
                goto unsupported;
            pc++;
            break;
        }
        case PREPARED_PURE_STEP_BRANCH: {
            Atom *condition = step->slot < body->frame_slot_count
                ? program->slots[step->slot] : NULL;
            if (condition && prepared_pure_is_true(program, condition))
                pc++;
            else if (condition &&
                     (prepared_pure_is_false(program, condition) ||
                      prepared_pure_petta_else_value(condition)))
                pc = step->target;
            else
                goto unsupported;
            break;
        }
        case PREPARED_PURE_STEP_JUMP:
            pc = step->target;
            break;
        case PREPARED_PURE_STEP_FAIL:
            return PREPARED_PURE_RUN_CONTINUE;
        case PREPARED_PURE_STEP_CALL:
        case PREPARED_PURE_STEP_TAIL:
            return prepared_pure_answer_cursor_enter(
                cursor, frame_index, ordinal, matched_before, step_mark,
                equation, pc, step, continuation);
        default:
            goto unsupported;
        }
    }
unsupported:
    if (prepared_pure_debug_enabled())
        fprintf(stderr, "prepared-pure step program stops at step %u (%s)\n",
                pc, body && pc - body->first_step < body->step_count
                    ? (const char *[]){"eval", "call", "tail", "match",
                                       "branch", "jump", "return", "fail", "native", "match-else"}
                          [program->steps[pc].kind]
                    : "resumption");
    prepared_pure_answer_cursor_restore_step(
        cursor, frame_index, ordinal, matched_before, step_mark);
    (void)prepared_pure_answer_cursor_handoff(
        cursor, limit_hit ? CETTA_PREPARED_PURE_HANDOFF_LIMIT
                          : CETTA_PREPARED_PURE_HANDOFF_UNSUPPORTED);
    return PREPARED_PURE_RUN_HANDOFF;
}

static size_t prepared_pure_native_bytes(const PreparedPureNativeFrame *native) {
    size_t bytes = sizeof(*native);
    for (const PreparedPureNativeBind *node = native->bindings; node; node = node->previous)
        bytes += sizeof(*node);
    return bytes;
}

static void prepared_pure_answer_cursor_pop_native(CettaPreparedPureAnswerCursor *cursor) {
    PreparedPureAnswerFrame *frame = &cursor->frames[cursor->frame_len - 1u];
    if (cursor->native_spare) {
        cursor->native_metadata_bytes -= prepared_pure_native_bytes(frame->native);
        prepared_pure_native_release(frame->native);
    } else {
        cursor->native_metadata_bytes -= prepared_pure_native_bytes(frame->native) - sizeof(*frame->native);
        prepared_pure_native_clear(frame->native);
        cursor->native_spare = frame->native;
    }
    cursor->argument_len = frame->argument_base;
    cursor->frame_len--;
    /* The saved parent still owns the equation's arena position. Do not
     * reset here: sibling returns can share the native producer's inputs. */
}

bool cetta_prepared_pure_answer_cursor_native_started(
        const CettaPreparedPureAnswerCursor *cursor) {
    return cursor && cursor->native_started;
}

bool cetta_prepared_pure_program_has_native_calls(
        const CettaPreparedPureProgram *program) {
    return program && program->has_native_calls;
}

bool cetta_prepared_pure_answer_cursor_owns_native_frontier(
        const CettaPreparedPureAnswerCursor *cursor) {
    return cursor && cursor->native_frontier_owned;
}

/* A whole-frontier certificate requires every ordinary frame to be
 * exhausted. Parent transfer can retain untried frames through shared
 * caller roots; frame multiplicity does not duplicate caller suffixes. */
static bool prepared_pure_native_frontier(
        const CettaPreparedPureAnswerCursor *cursor, bool exhausted, size_t *unfinished_out) {
    if (!cursor || !cursor->program || !cursor->frame_len)
        return false;
    size_t unfinished = 0u;
    for (size_t index = 0u; index + 1u < cursor->frame_len; index++) {
        const PreparedPureAnswerFrame *frame = &cursor->frames[index];
        if (frame->head_index >= cursor->program->head_len || !frame->matched_equation)
            return false;
        if (frame->next_equation < cursor->program->heads[frame->head_index].equation_count) {
            if (exhausted)
                return false;
            unfinished++;
        }
    }
    if (unfinished_out)
        *unfinished_out = unfinished;
    return true;
}

bool cetta_prepared_pure_answer_cursor_native_frontier_complete(const CettaPreparedPureAnswerCursor *cursor) {
    return cursor && cursor->frame_len &&
        cursor->frames[cursor->frame_len - 1u].head_index == PREPARED_PURE_NATIVE_FRAME &&
        cursor->frames[cursor->frame_len - 1u].native &&
        prepared_pure_native_frontier(cursor, true, NULL);
}

bool cetta_prepared_pure_program_has_branches(const CettaPreparedPureProgram *program) {
    for (size_t i = 0u; program && i < program->step_len; i++)
        if (program->steps[i].kind == PREPARED_PURE_STEP_BRANCH ||
            program->steps[i].kind == PREPARED_PURE_STEP_MATCH_ELSE)
            return true;
    return false;
}

bool cetta_prepared_pure_answer_cursor_refill_transitions(
        CettaPreparedPureAnswerCursor *cursor, uint64_t allowance,
        CettaEvalCompletion *completion) {
    if (!completion || *completion != CETTA_EVAL_COMPLETE || !allowance)
        return false;
    if (!cursor || !cursor->native_started ||
        !cursor->transition_boundary ||
        cursor->handoff != CETTA_PREPARED_PURE_HANDOFF_LIMIT ||
        allowance > UINT64_MAX - cursor->limits.max_transitions)
        return false;
    if (!cursor->native_frontier_owned &&
        !prepared_pure_answer_cursor_authority_current(cursor)) {
        cursor->handoff = CETTA_PREPARED_PURE_HANDOFF_STALE;
        cetta_eval_completion_record(completion, CETTA_EVAL_INCOMPLETE_INVALIDATED);
        return false;
    }
    cursor->limits.max_transitions += allowance;
    cursor->remaining_transitions = allowance;
    cursor->transition_boundary = false;
    cursor->handoff = CETTA_PREPARED_PURE_HANDOFF_NONE;
    return true;
}

static const CettaOwnedReturn *prepared_pure_native_pending(
        const PreparedPureNativeFrame *native) {
    if (native->producer.has_pending)
        return &native->producer.pending;
    return native->bindings ? cetta_owned_bind_pending(&native->bindings->bind) : NULL;
}

bool cetta_prepared_pure_answer_cursor_native_boundary(
        CettaPreparedPureAnswerCursor *cursor, CettaInvocation *invocation,
        bool *entered, CettaOwnedReturn *returned) {
    if (!cursor || !invocation || !entered || !returned ||
        (cursor->handoff != CETTA_PREPARED_PURE_HANDOFF_NATIVE_RETURN &&
         cursor->handoff != CETTA_PREPARED_PURE_HANDOFF_STALE) ||
        !cursor->frame_len)
        return false;
    if (!cursor->native_frontier_owned &&
        !prepared_pure_answer_cursor_authority_current(cursor)) {
        cursor->handoff = CETTA_PREPARED_PURE_HANDOFF_STALE;
    }
    const PreparedPureAnswerFrame *frame = &cursor->frames[cursor->frame_len - 1u];
    if (frame->head_index != PREPARED_PURE_NATIVE_FRAME || !frame->native)
        return false;
    const PreparedPureNativeFrame *native = frame->native;
    *invocation = (CettaInvocation){.head = binding_value_from_atom(native->head),
        .supplied = {.atoms = &cursor->arguments[frame->argument_base], .count = frame->arity}};
    *entered = native->entered;
    *returned = (CettaOwnedReturn){0};
    if (!native->entered)
        return true;
    const CettaOwnedReturn *pending = prepared_pure_native_pending(native);
    if (pending) {
        *returned = *pending;
        return true;
    }
    if (native->producer.computation == &native->returns && native->returns.position == 0u) {
        *returned = (CettaOwnedReturn){.outcome = native->returns.outcome,
            .environment = native->returns.environment, .final = true};
        return true;
    }
    return false;
}

bool cetta_prepared_pure_answer_cursor_complete_native(
        CettaPreparedPureAnswerCursor *cursor, CettaOwnedExecution *replacement,
        bool completes_callers) {
    CettaInvocation call;
    bool entered;
    CettaOwnedReturn returned;
    if (!replacement || !replacement->computation || !replacement->next ||
        !cetta_prepared_pure_answer_cursor_native_boundary(cursor, &call, &entered, &returned))
        return false;
    if (cursor->handoff != CETTA_PREPARED_PURE_HANDOFF_NATIVE_RETURN)
        return false;
    PreparedPureNativeFrame *native = cursor->frames[cursor->frame_len - 1u].native;
    if (completes_callers && !entered)
        return false;
    if (!entered) {
        native->producer = *replacement;
        *replacement = (CettaOwnedExecution){0};
        native->entered = cursor->native_started = true;
    } else if (native->bindings && native->bindings->bind.awaiting_body &&
               native->producer.terminal) {
        if (!cetta_owned_bind_resume(&native->producer, &native->bindings->bind, replacement))
            return false;
        native->bindings->completes_callers = completes_callers;
    } else {
        PreparedPureNativeBind *node = calloc(1u, sizeof(*node));
        if (!node)
            return false;
        CettaOwnedExecution source = native->producer;
        if (!cetta_owned_bind_open(&native->producer, &node->bind, &source,
                                  prepared_pure_native_replacement, node)) {
            free(node);
            return false;
        }
        node->replacement = *replacement;
        *replacement = (CettaOwnedExecution){0};
        node->previous = native->bindings;
        node->completes_callers = completes_callers;
        native->bindings = node;
        cursor->native_metadata_bytes += sizeof(*node);
    }
    if (completes_callers && cetta_prepared_pure_answer_cursor_native_frontier_complete(cursor))
        cursor->native_frontier_owned = true;
    cursor->handoff = CETTA_PREPARED_PURE_HANDOFF_NONE;
    return true;
}

/* Whether an equation's head refutes a call's arguments: the structural
 * tests of its compiled match, run over the arguments without binding.  An
 * argument that is missing or a variable, a list carrier, and everything
 * below one pass every test, and a repeated variable is not compared.  Each
 * test is the matcher's own over values (prepared_pure_run_match_ops), so
 * an equation refuted here is one whose match fails, and one that can match
 * is never refuted.  `*mismatch` classifies the failure as the match would. */
static bool prepared_pure_head_refutes(
    const CettaPreparedPureProgram *program,
    const PreparedPureEquation *equation, Atom *const *arguments,
    uint32_t arity, PreparedPureMismatch *mismatch) {
    if (!equation->compiled_match || equation->variable_arguments ||
        equation->arity != arity || arity > equation->match_register_count ||
        equation->match_register_count > PREPARED_PURE_MATCH_MAX_REGISTERS)
        return false;
    Atom *registers[PREPARED_PURE_MATCH_MAX_REGISTERS];
    for (uint32_t index = 0u; index < equation->match_register_count; index++)
        registers[index] = index < arity ? arguments[index] : NULL;
    const PreparedPureMatchOp *first =
        &program->match_ops[equation->first_match_op];
    for (uint32_t at = 0u; at < equation->match_op_count; at++) {
        const PreparedPureMatchOp *op = &first[at];
        if (op->kind != PREPARED_PURE_MATCH_OP_ATOM &&
            op->kind != PREPARED_PURE_MATCH_OP_EXPR)
            continue;
        Atom *value = registers[op->source];
        bool open = !value || value->kind == ATOM_VAR ||
            prepared_pure_is_list_carrier(value);
        bool equal = open;
        if (!open && op->kind == PREPARED_PURE_MATCH_OP_ATOM)
            equal = op->literal &&
                ((value->kind == op->literal->kind &&
                  atom_eq(op->literal, value)) ||
                 cetta_he_promoted_numbers_equal(op->literal, value));
        else if (!open)
            equal = atom_petta_decomposition_compatible(op->literal, value) &&
                    value->kind == ATOM_EXPR && value->expr.len == op->length;
        if (!equal) {
            *mismatch = at > equation->first_bind_op
                ? PREPARED_PURE_MISMATCH_AFTER_BIND
                : PREPARED_PURE_MISMATCH_HEAD;
            return true;
        }
        if (op->kind == PREPARED_PURE_MATCH_OP_EXPR)
            for (uint32_t child = 0u; child < op->length; child++)
                registers[op->operand + child] =
                    open ? NULL : value->expr.elems[child];
    }
    return false;
}

/* Pass over the equations after the selected one that cannot answer the
 * call: those of another arity, those whose heads refute its arguments
 * (prepared_pure_head_refutes), each counted as the failed attempt its match
 * would be, and PeTTa equations whose body begins by destructuring an
 * argument decons-atom has no answer for, whose heads take any arguments.
 * None can answer or act, so a call whose remaining equations all fall that
 * way has no alternative behind its answer, as the open-equation machine's
 * settle leaves none (oem_settle). */
static void prepared_pure_skip_refuted(
    const CettaPreparedPureProgram *program, const PreparedPureHead *head,
    PreparedPureAnswerFrame *frame, Atom *const *arguments) {
    bool petta = eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_PETTA;
    while (frame->next_equation < head->equation_count) {
        const PreparedPureEquation *equation =
            &program->equations[head->first_equation + frame->next_equation];
        if (equation->arity == frame->arity) {
            PreparedPureMismatch mismatch = PREPARED_PURE_MISMATCH_HEAD;
            if (prepared_pure_head_refutes(program, equation, arguments,
                                           frame->arity, &mismatch)) {
                prepared_pure_count_match(PREPARED_PURE_MATCH_MISMATCH,
                                          mismatch);
                frame->next_equation++;
                continue;
            }
            if (!petta || equation->decons_guard_argument >= equation->arity ||
                !equation->variable_arguments || equation->repeated_variables ||
                equation->scalar_guard != PREPARED_PURE_NO_SCALAR_GUARD ||
                !arguments[equation->decons_guard_argument] ||
                !prepared_pure_petta_decons_refutes(
                    arguments[equation->decons_guard_argument]))
                return;
            frame->matched_equation = true;
            cetta_runtime_stats_inc(
                CETTA_RUNTIME_COUNTER_PREPARED_PURE_ENTRY_GUARD_REFUTED);
        }
        frame->next_equation++;
    }
}

CettaPreparedPureCursorStep cetta_prepared_pure_answer_cursor_next(
    CettaPreparedPureAnswerCursor *cursor, Atom **answer_out) {
    if (answer_out)
        *answer_out = NULL;
    if (!cursor || !answer_out)
        return CETTA_PREPARED_PURE_CURSOR_HANDOFF;
    if (cursor->handoff != CETTA_PREPARED_PURE_HANDOFF_NONE)
        return CETTA_PREPARED_PURE_CURSOR_HANDOFF;
    cursor->last_return = (CettaCallOutcome){0};
    if (cursor->raised_return) {
        for (size_t index = 0u; index < cursor->frame_len; index++)
            if (cursor->frames[index].head_index == PREPARED_PURE_NATIVE_FRAME)
                prepared_pure_native_release(cursor->frames[index].native);
        cursor->frame_len = cursor->argument_len = 0u;
        cursor->native_metadata_bytes = cursor->native_spare ? sizeof(*cursor->native_spare) : 0u;
        cursor->raised_return = false;
        return CETTA_PREPARED_PURE_CURSOR_EXHAUSTED;
    }
    if (cursor->answer_pending) {
        arena_reset(cursor->arena, cursor->answer_mark);
        cursor->answer_pending = false;
    }
    CettaPreparedPureProgram *program = cursor->program;
    if (!cursor->native_frontier_owned &&
        (!prepared_pure_source_current(program) ||
         (cursor->continuation_current &&
          !cursor->continuation_current(cursor->continuation_context)))) {
        if (!cetta_prepared_pure_answer_cursor_frontier_is_complete(cursor))
            return prepared_pure_answer_cursor_handoff(cursor, CETTA_PREPARED_PURE_HANDOFF_STALE);
        cursor->frame_len = cursor->argument_len = 0u;
        return CETTA_PREPARED_PURE_CURSOR_EXHAUSTED;
    }

    while (cursor->frame_len > 0u) {
        if (cursor->interrupt_poll && --cursor->poll_countdown == 0u) {
            cursor->poll_countdown = cursor->poll_interval;
            if (cursor->interrupt_poll(cursor->interrupt_context))
                return prepared_pure_answer_cursor_handoff(
                    cursor, CETTA_PREPARED_PURE_HANDOFF_INTERRUPT);
        }
        if (cursor->remaining_transitions == 0u) {
            cursor->transition_boundary = true;
            return prepared_pure_answer_cursor_handoff(
                cursor, CETTA_PREPARED_PURE_HANDOFF_LIMIT);
        }
        prepared_pure_answer_cursor_collect(cursor);
        cursor->remaining_transitions--;
        size_t frame_index = cursor->frame_len - 1u;
        PreparedPureAnswerFrame *frame = &cursor->frames[frame_index];
        if (frame->head_index == PREPARED_PURE_NATIVE_FRAME) {
            PreparedPureNativeFrame *native = frame->native;
            if (!native || !native->entered)
                return prepared_pure_answer_cursor_handoff(cursor,
                    CETTA_PREPARED_PURE_HANDOFF_NATIVE_RETURN);
            if (native->body_active) {
                /* The body has retired; keep the producer loan and its
                 * pre-existing roots, reclaiming only this value reading. */
                if (cursor->owns_arena)
                    arena_reset(cursor->arena, frame->alternative_mark);
                if (!cetta_owned_execution_accept(&native->producer))
                    return prepared_pure_answer_cursor_handoff(cursor,
                        CETTA_PREPARED_PURE_HANDOFF_UNSUPPORTED);
                native->body_active = false;
            }
            const CettaOwnedReturn *returned = NULL;
            CettaOwnedExecutionStep next = cetta_owned_execution_loan(&native->producer, &returned);
            if (next == CETTA_OWNED_EXECUTION_COMPLETE) {
                if (native->producer.completion != CETTA_EVAL_COMPLETE)
                    return prepared_pure_answer_cursor_handoff(cursor,
                        CETTA_PREPARED_PURE_HANDOFF_NATIVE_RETURN);
                prepared_pure_answer_cursor_pop_native(cursor);
                continue;
            }
            if (next != CETTA_OWNED_EXECUTION_RETURN) {
                if (next == CETTA_OWNED_EXECUTION_PAUSED)
                    continue;
                cetta_eval_completion_record(&cursor->completion, native->producer.completion);
                return prepared_pure_answer_cursor_handoff(cursor,
                    next == CETTA_OWNED_EXECUTION_INTERRUPTED &&
                            native->producer.completion == CETTA_EVAL_INCOMPLETE_CANCELLED
                        ? CETTA_PREPARED_PURE_HANDOFF_INTERRUPT
                        : CETTA_PREPARED_PURE_HANDOFF_NATIVE_RETURN);
            }
            CettaCallOutcome outcome = returned->outcome;
            if (!cursor->native_frontier_owned &&
                !prepared_pure_answer_cursor_authority_current(cursor))
                return prepared_pure_answer_cursor_handoff(cursor,
                    CETTA_PREPARED_PURE_HANDOFF_STALE);
            if (!cetta_call_outcome_shape_valid(outcome))
                return prepared_pure_answer_cursor_handoff(cursor,
                    CETTA_PREPARED_PURE_HANDOFF_NATIVE_RETURN);
            if (outcome.kind == CETTA_CALL_RAISED) {
                cursor->last_return = outcome;
                cursor->raised_return = true;
                *answer_out = outcome.term;
                return CETTA_PREPARED_PURE_CURSOR_ANSWER;
            }
            /* This body has already consumed the retained caller chain in
             * its dialect machine. Lend its actual packet and world; applying
             * the prepared continuation again would replay that chain. */
            if (native->bindings && native->bindings->completes_callers &&
                (outcome.kind == CETTA_CALL_SUSPENDED ||
                 (outcome.kind == CETTA_CALL_VALUE &&
                  outcome.result_form == CETTA_CALL_RESULT_COMPLETED_VALUE))) {
                cursor->last_return = outcome;
                frame->alternative_mark = arena_mark(cursor->arena);
                native->body_active = true;
                *answer_out = outcome.term;
                return CETTA_PREPARED_PURE_CURSOR_ANSWER;
            }
            if (outcome.kind != CETTA_CALL_VALUE ||
                outcome.result_form != CETTA_CALL_RESULT_COMPLETED_VALUE)
                return prepared_pure_answer_cursor_handoff(cursor,
                    CETTA_PREPARED_PURE_HANDOFF_NATIVE_RETURN);
            /* A completed value is read in its actual logical world. Closed
             * continuation admission follows substitution, without executing
             * the value or changing the producer's retained packet. */
            ArenaMark mark = arena_mark(cursor->arena);
            size_t live_before = arena_accounted_live_bytes(cursor->arena);
            Atom *ready = bindings_apply_if_vars(
                returned->environment, cursor->arena, outcome.term);
            if (!ready || atom_has_vars(ready) || atom_has_thread_local_resource(ready)) {
                arena_reset(cursor->arena, mark);
                return prepared_pure_answer_cursor_handoff(cursor,
                    CETTA_PREPARED_PURE_HANDOFF_NATIVE_RETURN);
            }
            if (!prepared_pure_answer_cursor_charge(cursor, live_before)) {
                arena_reset(cursor->arena, mark);
                return prepared_pure_answer_cursor_handoff(cursor,
                    CETTA_PREPARED_PURE_HANDOFF_LIMIT);
            }
            frame->alternative_mark = mark;
            native->body_active = true;
            PreparedPureRunResult run = prepared_pure_answer_cursor_run(cursor,
                frame_index, 0u, true, mark, 0u, native->continuation,
                ready, answer_out);
            if (run == PREPARED_PURE_RUN_CONTINUE)
                continue;
            return run == PREPARED_PURE_RUN_ANSWER
                ? CETTA_PREPARED_PURE_CURSOR_ANSWER : CETTA_PREPARED_PURE_CURSOR_HANDOFF;
        }
        if (frame->head_index >= program->head_len ||
            frame->argument_base > cursor->argument_len ||
            frame->arity > cursor->argument_len - frame->argument_base)
            return prepared_pure_answer_cursor_handoff(
                cursor, CETTA_PREPARED_PURE_HANDOFF_UNSUPPORTED);
        const PreparedPureHead *head =
            &program->heads[frame->head_index];
        if (frame->next_equation >= head->equation_count) {
            /* A dialect that reduces an unmatched call to itself still
             * type-checks a call of a head with declared types; that call is
             * left to it.  In a dialect where an unmatched call fails, a call
             * of an arity no equation takes is an application of a different
             * kind, partial or over-applied, and is left to it too. */
            if (!frame->matched_equation &&
                (cursor->unmatched_call ==
                     CETTA_PREPARED_PURE_UNMATCHED_DECLINES ||
                 (cursor->unmatched_call ==
                      CETTA_PREPARED_PURE_UNMATCHED_REDUCES_TO_ITSELF &&
                  head->declares_type) ||
                 (cursor->unmatched_call ==
                      CETTA_PREPARED_PURE_UNMATCHED_FAILS &&
                  !prepared_pure_head_takes_arity(
                      program, head, frame->arity))))
                return prepared_pure_answer_cursor_handoff(
                    cursor, CETTA_PREPARED_PURE_HANDOFF_NO_MATCH);
            if (!frame->matched_equation &&
                cursor->unmatched_call ==
                    CETTA_PREPARED_PURE_UNMATCHED_REDUCES_TO_ITSELF) {
                /* The call's one answer is itself; afterwards the call is
                 * finished like any other. */
                frame->matched_equation = true;
                ArenaMark self_mark = cursor->owns_arena
                    ? arena_mark(cursor->arena) : (ArenaMark){0};
                size_t live_before = arena_accounted_live_bytes(cursor->arena);
                Atom *self = prepared_pure_answer_cursor_call_atom(
                    cursor, frame_index);
                if (!self || !prepared_pure_answer_cursor_charge(
                        cursor, live_before)) {
                    prepared_pure_answer_cursor_restore_step(
                        cursor, frame_index, frame->next_equation, false,
                        self_mark);
                    return prepared_pure_answer_cursor_handoff(
                        cursor, self ? CETTA_PREPARED_PURE_HANDOFF_LIMIT
                                     : CETTA_PREPARED_PURE_HANDOFF_UNSUPPORTED);
                }
                if (!frame->continuation) {
                    cursor->answers++;
                    if (cursor->owns_arena) {
                        cursor->answer_pending = true;
                        cursor->answer_mark = self_mark;
                    }
                    *answer_out = self;
                    return CETTA_PREPARED_PURE_CURSOR_ANSWER;
                }
                PreparedPureRunResult run = prepared_pure_answer_cursor_run(
                    cursor, frame_index, frame->next_equation, false,
                    self_mark, 0u, frame->continuation, self, answer_out);
                if (run == PREPARED_PURE_RUN_CONTINUE)
                    continue;
                return run == PREPARED_PURE_RUN_ANSWER
                    ? CETTA_PREPARED_PURE_CURSOR_ANSWER
                    : CETTA_PREPARED_PURE_CURSOR_HANDOFF;
            }
            cursor->argument_len = frame->argument_base;
            cursor->frame_len--;
            if (cursor->owns_arena)
                arena_reset(cursor->arena, frame->mark);
            continue;
        }
        /* What this call's earlier equations built is dead. */
        if (cursor->owns_arena)
            arena_reset(cursor->arena, frame->alternative_mark);
        uint32_t ordinal = frame->next_equation;
        bool matched_before = frame->matched_equation;
        const PreparedPureEquation *equation =
            &program->equations[head->first_equation + ordinal];
        frame->next_equation++;
        prepared_pure_skip_refuted(program, head, frame,
                                   &cursor->arguments[frame->argument_base]);
        if (equation->arity != frame->arity)
            continue;
        uint64_t ready_arguments = frame->arity == 64u
            ? UINT64_MAX
            : (UINT64_C(1) << frame->arity) - UINT64_C(1);
        uint32_t demanded_argument = 0u;
        cetta_runtime_stats_inc(
            CETTA_RUNTIME_COUNTER_PREPARED_PURE_DECISION_FULL_MATCH);
        PreparedPureMatchState matched = prepared_pure_match_equation(
            program, equation, &cursor->arguments[frame->argument_base],
            frame->arity, ready_arguments, &demanded_argument);
        if (matched == PREPARED_PURE_MATCH_MISMATCH)
            continue;
        if (matched != PREPARED_PURE_MATCH_MATCHED) {
            frame->next_equation = ordinal;
            return prepared_pure_answer_cursor_handoff(
                cursor, CETTA_PREPARED_PURE_HANDOFF_UNSUPPORTED);
        }
        frame->matched_equation = true;
        PreparedPureGuardState guard =
            prepared_pure_evaluate_scalar_guard(
                program, equation, program->match_values);
        if (guard == PREPARED_PURE_GUARD_REFUTED)
            continue;
        ArenaMark step_mark = cursor->owns_arena
            ? arena_mark(cursor->arena) : (ArenaMark){0};
        if (guard != PREPARED_PURE_GUARD_ACCEPTED) {
            prepared_pure_answer_cursor_restore_step(
                cursor, frame_index, ordinal, matched_before, step_mark);
            return prepared_pure_answer_cursor_handoff(
                cursor, CETTA_PREPARED_PURE_HANDOFF_UNSUPPORTED);
        }

        if (!equation->body.tail_only) {
            PreparedPureRunResult run = prepared_pure_answer_cursor_run(
                cursor, frame_index, ordinal, matched_before, step_mark,
                head->first_equation + ordinal, frame->continuation, NULL,
                answer_out);
            if (run == PREPARED_PURE_RUN_CONTINUE)
                continue;
            return run == PREPARED_PURE_RUN_ANSWER
                ? CETTA_PREPARED_PURE_CURSOR_ANSWER
                : CETTA_PREPARED_PURE_CURSOR_HANDOFF;
        }

        const PreparedPureNode *root = &program->nodes[equation->body.root];
        size_t scratch = prepared_pure_answer_cursor_scratch(cursor);
        bool limit_hit = false;
        if (root->kind != PREPARED_PURE_CALL) {
            Atom *answer = NULL;
            if (!prepared_pure_project_answer_value(
                    program, cursor->arena, program->match_values,
                    equation->body.local_count, equation->body.root, 0u,
                    &cursor->limits, &scratch, &limit_hit, &answer) ||
                !answer || atom_has_vars(answer) ||
                atom_has_thread_local_resource(answer)) {
                prepared_pure_answer_cursor_restore_step(
                    cursor, frame_index, ordinal, matched_before,
                    step_mark);
                return prepared_pure_answer_cursor_handoff(
                    cursor, limit_hit
                        ? CETTA_PREPARED_PURE_HANDOFF_LIMIT
                        : CETTA_PREPARED_PURE_HANDOFF_UNSUPPORTED);
            }
            if (!cursor->owns_arena)
                cursor->scratch_remaining = scratch;
            if (frame->continuation) {
                PreparedPureRunResult run = prepared_pure_answer_cursor_run(
                    cursor, frame_index, ordinal, matched_before, step_mark,
                    0u, frame->continuation, answer, answer_out);
                if (run == PREPARED_PURE_RUN_CONTINUE)
                    continue;
                return run == PREPARED_PURE_RUN_ANSWER
                    ? CETTA_PREPARED_PURE_CURSOR_ANSWER
                    : CETTA_PREPARED_PURE_CURSOR_HANDOFF;
            }
            cursor->answers++;
            if (cursor->owns_arena) {
                cursor->answer_pending = true;
                cursor->answer_mark = step_mark;
            }
            *answer_out = answer;
            return CETTA_PREPARED_PURE_CURSOR_ANSWER;
        }

        enum { PREPARED_PURE_INLINE_TAIL_ARGUMENTS = 16u };
        Atom *inline_tail_arguments[PREPARED_PURE_INLINE_TAIL_ARGUMENTS];
        uint32_t callee = root->auxiliary;
        uint32_t arity = root->child_count;
        Atom **tail_arguments = arity <= PREPARED_PURE_INLINE_TAIL_ARGUMENTS
            ? inline_tail_arguments
            : malloc(sizeof(*tail_arguments) * arity);
        bool projected = tail_arguments != NULL &&
            callee < program->head_len;
        for (uint32_t child = 0u; projected && child < arity; child++) {
            projected = prepared_pure_project_answer_value(
                    program, cursor->arena, program->match_values,
                    equation->body.local_count,
                    program->children[root->first_child + child],
                    0u, &cursor->limits, &scratch, &limit_hit,
                    &tail_arguments[child]) &&
                tail_arguments[child] &&
                !atom_has_vars(tail_arguments[child]) &&
                !atom_has_thread_local_resource(tail_arguments[child]);
        }
        bool reserved = projected &&
            prepared_pure_answer_cursor_reserve(cursor, arity);
        if (!reserved) {
            if (tail_arguments != inline_tail_arguments)
                free(tail_arguments);
            prepared_pure_answer_cursor_restore_step(
                cursor, frame_index, ordinal, matched_before, step_mark);
            return prepared_pure_answer_cursor_handoff(
                cursor, limit_hit || projected
                    ? CETTA_PREPARED_PURE_HANDOFF_LIMIT
                    : CETTA_PREPARED_PURE_HANDOFF_UNSUPPORTED);
        }
        /* Reservation can move the frame array. */
        frame = &cursor->frames[frame_index];
        ArenaMark child_mark = step_mark;
        const PreparedPureContinuation *inherited = frame->continuation;
        if (frame->next_equation >= head->equation_count) {
            /* Last call: the caller has no alternative left. */
            child_mark = frame->mark;
            cursor->argument_len = frame->argument_base;
            cursor->frame_len--;
        }
        prepared_pure_answer_cursor_push_reserved(
            cursor, callee, tail_arguments, arity, &child_mark, inherited);
        if (tail_arguments != inline_tail_arguments)
            free(tail_arguments);
        if (!cursor->owns_arena)
            cursor->scratch_remaining = scratch;
        cursor->tail_calls++;
        /* The call is on the frontier either way; a relation its consumer
         * does not admit is never stepped here. */
        if (!prepared_pure_answer_cursor_see_head(cursor, callee))
            return prepared_pure_answer_cursor_handoff(
                cursor, CETTA_PREPARED_PURE_HANDOFF_UNSUPPORTED);
    }
    return CETTA_PREPARED_PURE_CURSOR_EXHAUSTED;
}

bool cetta_prepared_pure_answer_cursor_frontier_is_complete(
    const CettaPreparedPureAnswerCursor *cursor) {
    if (!cursor || !cursor->program ||
        cursor->handoff != CETTA_PREPARED_PURE_HANDOFF_NONE)
        return false;
    const CettaPreparedPureProgram *program = cursor->program;
    for (size_t index = 0u; index < cursor->frame_len; index++) {
        const PreparedPureAnswerFrame *frame = &cursor->frames[index];
        if (frame->head_index == PREPARED_PURE_NATIVE_FRAME)
            return false;
        if (frame->head_index >= program->head_len ||
            frame->argument_base > cursor->argument_len ||
            frame->arity > cursor->argument_len - frame->argument_base ||
            !frame->matched_equation)
            return false;
        const PreparedPureHead *head = &program->heads[frame->head_index];
        if (!head->compiled || head->first_equation > program->equation_len ||
            head->equation_count > program->equation_len - head->first_equation ||
            frame->next_equation < head->equation_count)
            return false;
    }
    return true;
}

CettaOwnedExecutionStep cetta_prepared_pure_answer_cursor_return(
    void *computation, CettaOwnedReturn *returned,
    CettaEvalCompletion *completion) {
    CettaPreparedPureAnswerCursor *cursor = computation;
    Atom *value = NULL;
    CettaPreparedPureCursorStep step =
        cetta_prepared_pure_answer_cursor_next(cursor, &value);
    if (step == CETTA_PREPARED_PURE_CURSOR_ANSWER) {
        returned->outcome = cursor->last_return.term
            ? cursor->last_return : cetta_call_completed_value(value);
        returned->environment = NULL;
        if (cursor->last_return.term && cursor->frame_len) {
            const PreparedPureAnswerFrame *frame = &cursor->frames[cursor->frame_len - 1u];
            if (frame->head_index == PREPARED_PURE_NATIVE_FRAME && frame->native) {
                const CettaOwnedReturn *pending = prepared_pure_native_pending(frame->native);
                if (pending)
                    returned->environment = pending->environment;
            }
        }
        returned->final =
            cetta_prepared_pure_answer_cursor_frontier_is_complete(cursor);
        if (returned->final)
            *completion = CETTA_EVAL_COMPLETE;
        return CETTA_OWNED_EXECUTION_RETURN;
    }
    if (step == CETTA_PREPARED_PURE_CURSOR_EXHAUSTED) {
        *completion = CETTA_EVAL_COMPLETE;
        return CETTA_OWNED_EXECUTION_COMPLETE;
    }
    cetta_eval_completion_record(completion, cursor ? cursor->completion
        : CETTA_EVAL_INCOMPLETE_HOST_FAILURE);
    if (cursor && cursor->handoff == CETTA_PREPARED_PURE_HANDOFF_INTERRUPT &&
        cursor->completion != CETTA_EVAL_COMPLETE)
        return CETTA_OWNED_EXECUTION_INTERRUPTED;
    switch (cetta_prepared_pure_answer_cursor_handoff_reason(cursor)) {
    case CETTA_PREPARED_PURE_HANDOFF_NATIVE_RETURN:
        return CETTA_OWNED_EXECUTION_HANDOFF;
    case CETTA_PREPARED_PURE_HANDOFF_INTERRUPT:
        *completion = CETTA_EVAL_INCOMPLETE_CANCELLED;
        return CETTA_OWNED_EXECUTION_INTERRUPTED;
    case CETTA_PREPARED_PURE_HANDOFF_STALE:
        *completion = CETTA_EVAL_INCOMPLETE_INVALIDATED;
        break;
    case CETTA_PREPARED_PURE_HANDOFF_LIMIT:
        if (cursor && cursor->native_started && cursor->transition_boundary)
            return CETTA_OWNED_EXECUTION_HANDOFF;
        *completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
        break;
    default:
        *completion = CETTA_EVAL_INCOMPLETE_HOST_FAILURE;
        break;
    }
    return CETTA_OWNED_EXECUTION_HANDOFF;
}

static void prepared_pure_answer_owned_release(void *computation) {
    cetta_prepared_pure_answer_cursor_close(computation);
}

static bool prepared_pure_answer_final_is_current(void *computation) {
    return cetta_prepared_pure_answer_cursor_frontier_is_complete(computation);
}

void cetta_prepared_pure_answer_cursor_own_execution(
    CettaOwnedExecution *execution, CettaPreparedPureAnswerCursor *cursor) {
    cetta_owned_execution_init(execution, cursor,
        cetta_prepared_pure_answer_cursor_return, prepared_pure_answer_owned_release);
    execution->final_is_current = prepared_pure_answer_final_is_current;
}

static bool prepared_pure_answer_cursor_detach_with_session(
    CettaPreparedPureAnswerCursor *cursor, AtomDeepCopySession *session) {
    if (!cursor)
        return false;
    if (!cursor->owns_arena || cursor->detached)
        return true;
    for (size_t index = 0u; index < cursor->frame_len; index++)
        if (cursor->frames[index].head_index == PREPARED_PURE_NATIVE_FRAME)
            return false;
    /* Saved locals can borrow entry values even after the corresponding
     * call's arguments have left the frontier.  Copy them as roots too.
     * The undo list makes failure leave the cursor and its borrowed answer
     * untouched; marking visited records avoids rewalking shared tails. */
    typedef struct {
        PreparedPureContinuation *record;
        Atom **locals;
    } DetachedLocals;
    DetachedLocals *changed = NULL;
    size_t changed_len = 0u, changed_cap = 0u;
    ArenaMark before = arena_mark(cursor->arena);
    Atom **arguments = cursor->argument_len
        ? malloc(sizeof(*arguments) * cursor->argument_len) : NULL;
    bool ok = session != NULL && (!cursor->argument_len || arguments);
    for (size_t index = 0u; ok && index < cursor->argument_len; index++) {
        arguments[index] = atom_deep_copy_session_copy(
            session, cursor->arguments[index]);
        ok = arguments[index] != NULL;
    }
    for (size_t index = 0u; ok && index < cursor->frame_len; index++) {
        for (PreparedPureContinuation *record =
                 (PreparedPureContinuation *)cursor->frames[index].continuation;
             ok && record && !record->locals_detached;
             record = (PreparedPureContinuation *)record->parent) {
            if (!prepared_pure_body(cursor->program, record->body_index) ||
                !prepared_pure_reserve(
                    (void **)&changed, sizeof(*changed), &changed_cap,
                    changed_len + 1u)) {
                ok = false;
                break;
            }
            uint32_t count = prepared_pure_body(cursor->program, record->body_index)->frame_slot_count;
            Atom **locals = arena_alloc(
                cursor->arena, sizeof(*locals) * (count ? count : 1u));
            ok = locals != NULL && (!count || record->locals);
            for (uint32_t slot = 0u; ok && slot < count; slot++) {
                locals[slot] = record->locals[slot]
                    ? atom_deep_copy_session_copy(session, record->locals[slot])
                    : NULL;
                ok = !record->locals[slot] || locals[slot];
            }
            if (ok) {
                changed[changed_len++] = (DetachedLocals){record, record->locals};
                record->locals = locals;
                record->locals_detached = true;
            }
        }
    }
    if (ok) {
        if (cursor->argument_len)
            memcpy(cursor->arguments, arguments,
                   sizeof(*arguments) * cursor->argument_len);
        /* Copies sit above every call's position.  Neither a consumed
         * answer nor a completed alternative may reclaim below them. */
        cursor->answer_pending = false;
        ArenaMark mark = arena_mark(cursor->arena);
        for (size_t index = 0u; index < cursor->frame_len; index++) {
            cursor->frames[index].mark = mark;
            cursor->frames[index].alternative_mark = mark;
        }
        cursor->detached = true;
    } else {
        for (size_t index = 0u; index < changed_len; index++) {
            changed[index].record->locals = changed[index].locals;
            changed[index].record->locals_detached = false;
        }
        arena_reset(cursor->arena, before);
    }
    free(changed);
    free(arguments);
    return ok;
}

bool cetta_prepared_pure_answer_cursor_detach(
    CettaPreparedPureAnswerCursor *cursor) {
    if (!cursor)
        return false;
    if (!cursor->owns_arena || cursor->detached)
        return true;
    AtomDeepCopySession *copy = atom_deep_copy_session_new(cursor->arena);
    bool ok = copy && prepared_pure_answer_cursor_detach_with_session(cursor, copy);
    atom_deep_copy_session_free(copy);
    return ok;
}

CettaPreparedPureHandoffReason cetta_prepared_pure_answer_cursor_handoff_reason(
    const CettaPreparedPureAnswerCursor *cursor) {
    return cursor ? cursor->handoff : CETTA_PREPARED_PURE_HANDOFF_NONE;
}

size_t cetta_prepared_pure_answer_cursor_frame_count(
    const CettaPreparedPureAnswerCursor *cursor) {
    return cursor ? cursor->frame_len : 0u;
}

bool cetta_prepared_pure_answer_cursor_frame(
    const CettaPreparedPureAnswerCursor *cursor, size_t index,
    CettaPreparedPureAnswerFrame *frame_out) {
    if (!cursor || !frame_out || index >= cursor->frame_len)
        return false;
    const CettaPreparedPureProgram *program = cursor->program;
    const PreparedPureAnswerFrame *frame = &cursor->frames[index];
    if (frame->head_index >= program->head_len)
        return false;
    const PreparedPureHead *head = &program->heads[frame->head_index];
    *frame_out = (CettaPreparedPureAnswerFrame){
        .head = head->head,
        .arguments = &cursor->arguments[frame->argument_base],
        .arity = frame->arity,
        .next_ordinal = frame->next_equation,
        .equation_count = head->equation_count,
    };
    if (frame->next_equation < head->equation_count) {
        const PreparedPureEquation *equation =
            &program->equations[head->first_equation + frame->next_equation];
        frame_out->next_equation = equation->equation;
        frame_out->next_logical_index = equation->logical_index;
    }
    frame_out->resumes_continuation = frame->continuation != NULL;
    return true;
}

Atom *cetta_prepared_pure_answer_cursor_frame_equation(
    const CettaPreparedPureAnswerCursor *cursor, size_t index, uint32_t ordinal) {
    if (!cursor || index >= cursor->frame_len ||
        !prepared_pure_program_current_observed(cursor->program))
        return NULL;
    const PreparedPureAnswerFrame *frame = &cursor->frames[index];
    if (frame->head_index >= cursor->program->head_len)
        return NULL;
    const PreparedPureHead *head = &cursor->program->heads[frame->head_index];
    if (ordinal < frame->next_equation || ordinal >= head->equation_count)
        return NULL;
    return cursor->program->equations[head->first_equation + ordinal].equation;
}

/* Decoding a resume template back into source syntax.  Slot values are
 * imported into the destination arena; a slot not yet computed at the call
 * (a pattern variable bound later, for example) becomes one fresh variable
 * shared by every read of that slot. */
typedef struct {
    const CettaPreparedPureProgram *program;
    Arena *arena;
    Atom *const *locals;
    Atom *input;
    Atom **fresh;
    uint32_t slot_count;
    CettaPreparedPureImportValueFn import_value;
    void *import_context;
    Bindings *captures;
    uint32_t delivered_slot;
} PreparedPureDecode;

static Atom *prepared_pure_decode_capture(PreparedPureDecode *decode, Atom *value) {
    Atom *port = value ? atom_var_with_id(decode->arena, "__captured", fresh_var_id()) : NULL;
    return port && bindings_add_var(decode->captures, port, value) ? port : NULL;
}

static Atom *prepared_pure_decode_slot(PreparedPureDecode *decode, uint32_t slot) {
    if (slot >= decode->slot_count)
        return NULL;
    /* The delivered slot stands for a computation, including inner callers.
     * Every other installed slot is an already-computed value. */
    if (slot == decode->delivered_slot)
        return decode->input;
    if (!decode->fresh[slot]) {
        /* A saved frame can hold inputs the resumed computation never
         * reads. Import only reached slots, once per slot in this caller. */
        Atom *source = decode->locals[slot];
        Atom *value = source ? decode->import_value(decode->import_context, source) : NULL;
        if (source && !value)
            return NULL;
        decode->fresh[slot] = value
            ? prepared_pure_decode_capture(decode, value)
            : atom_var_with_id(decode->arena, "__resume", fresh_var_id());
    }
    return decode->fresh[slot];
}

static Atom *prepared_pure_decode_pattern(
    PreparedPureDecode *decode, const PreparedPureBindPattern *pattern,
    Atom *atom, uint32_t depth) {
    if (!atom || depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return NULL;
    if (atom->kind == ATOM_VAR) {
        const CettaPreparedPureProgram *program = decode->program;
        for (uint32_t index = 0u; index < pattern->var_count; index++) {
            const PreparedPureBindVar *var =
                &program->bind_vars[pattern->first_var + index];
            if (var_id_eq(var->var, atom->var_id))
                return prepared_pure_decode_slot(decode, var->slot);
        }
        return NULL;
    }
    if (atom->kind != ATOM_EXPR)
        return decode->import_value(decode->import_context, atom);
    CettaExprLen len = atom->expr.len;
    Atom **elements = malloc(sizeof(*elements) * (len ? len : 1u));
    if (!elements)
        return NULL;
    bool ok = true;
    for (CettaExprLen index = 0u; ok && index < len; index++) {
        elements[index] = prepared_pure_decode_pattern(
            decode, pattern, atom->expr.elems[index], depth + 1u);
        ok = elements[index] != NULL;
    }
    Atom *result = ok ? atom_expr(decode->arena, elements, len) : NULL;
    free(elements);
    return result;
}

static Atom *prepared_pure_decode_node(
    PreparedPureDecode *decode, uint32_t node_index, uint32_t depth) {
    const CettaPreparedPureProgram *program = decode->program;
    if (node_index >= program->node_len ||
        depth > PREPARED_PURE_MAX_COMPILE_DEPTH)
        return NULL;
    const PreparedPureNode *node = &program->nodes[node_index];
    if (node->first_child > program->child_len ||
        node->child_count > program->child_len - node->first_child)
        return NULL;
    const uint32_t *children = &program->children[node->first_child];
    Atom *head = NULL;
    uint32_t offset = 0u;
    switch (node->kind) {
    case PREPARED_PURE_LITERAL:
        return node->atom
            ? prepared_pure_decode_capture(decode,
                decode->import_value(decode->import_context, node->atom))
            : NULL;
    case PREPARED_PURE_SLOT:
        return prepared_pure_decode_slot(decode, node->auxiliary);
    case PREPARED_PURE_ZERO: {
        Atom *empty = atom_symbol(decode->arena, "empty");
        return empty ? atom_expr(decode->arena, &empty, 1u) : NULL;
    }
    case PREPARED_PURE_BUILD:
        break;
    case PREPARED_PURE_CALL:
        head = atom_symbol_id(decode->arena, node->head);
        offset = 1u;
        break;
    case PREPARED_PURE_REGISTER:
    case PREPARED_PURE_INTRINSIC:
        head = node->atom
            ? decode->import_value(decode->import_context, node->atom)
            : NULL;
        offset = 1u;
        break;
    case PREPARED_PURE_IF:
        if (node->child_count != 3u)
            return NULL;
        head = atom_symbol(decode->arena, "if");
        offset = 1u;
        break;
    case PREPARED_PURE_BIND: {
        if (node->child_count != 2u ||
            node->auxiliary >= program->bind_pattern_len)
            return NULL;
        const PreparedPureBindPattern *pattern =
            &program->bind_patterns[node->auxiliary];
        Atom *elements[4] = {
            atom_symbol(decode->arena, "let"),
            prepared_pure_decode_pattern(decode, pattern, pattern->pattern, 0u),
            prepared_pure_decode_node(decode, children[0], depth + 1u),
            prepared_pure_decode_node(decode, children[1], depth + 1u),
        };
        for (size_t index = 0u; index < 4u; index++)
            if (!elements[index])
                return NULL;
        return atom_expr(decode->arena, elements, 4u);
    }
    default:
        /* No source reading: entry arguments, delayed slots, observers. */
        return NULL;
    }
    if (offset > 0u && !head)
        return NULL;
    uint32_t len = node->child_count + offset;
    Atom **elements = malloc(sizeof(*elements) * (len ? len : 1u));
    if (!elements)
        return NULL;
    if (offset > 0u)
        elements[0] = head;
    bool ok = true;
    for (uint32_t index = 0u; ok && index < node->child_count; index++) {
        if (children[index] >= program->node_len) {
            ok = false;
            break;
        }
        const PreparedPureNode *child = &program->nodes[children[index]];
        /* A written constructor head is operation metadata. Preserve its
         * static dispatch; the fields remain captured values or computations. */
        bool static_head = node->kind == PREPARED_PURE_BUILD && !index &&
            node->auxiliary != PREPARED_PURE_BUILD_DATA_HEAD &&
            child->kind == PREPARED_PURE_LITERAL && child->atom &&
            child->atom->kind == ATOM_SYMBOL;
        elements[index + offset] = static_head
            ? decode->import_value(decode->import_context, child->atom)
            : prepared_pure_decode_node(decode, children[index], depth + 1u);
        ok = elements[index + offset] != NULL;
    }
    Atom *result = ok ? atom_expr(decode->arena, elements, len) : NULL;
    free(elements);
    return result;
}

/* Decode one caller independently of the callers above it. The input port
 * denotes a completed callee value; other installed slots remain data. */
static Atom *prepared_pure_decode_caller(
    const CettaPreparedPureProgram *program, const PreparedPureContinuation *record,
    Arena *arena, Atom *input, CettaPreparedPureImportValueFn import_value,
    void *import_context, Bindings *captures) {
    const PreparedPureBody *body = prepared_pure_body(program, record->body_index);
    if (!body || !record->step || !record->locals)
        return NULL;
    uint32_t call = record->step - 1u;
    if (call < body->first_step || call - body->first_step >= body->step_count)
        return NULL;
    const PreparedPureStep *step = &program->steps[call];
    uint32_t slots = body->frame_slot_count;
    if ((step->kind != PREPARED_PURE_STEP_CALL && step->kind != PREPARED_PURE_STEP_NATIVE) ||
        step->resume_template == PREPARED_PURE_NO_TEMPLATE || record->slot >= slots)
        return NULL;
    Atom **fresh = calloc(slots ? slots : 1u, sizeof(*fresh));
    PreparedPureDecode decode = {
        .program = program, .arena = arena, .locals = record->locals, .input = input,
        .fresh = fresh, .slot_count = slots,
        .import_value = import_value, .import_context = import_context,
        .captures = captures, .delivered_slot = record->slot,
    };
    Atom *term = fresh ? prepared_pure_decode_node(&decode, step->resume_template, 0u) : NULL;
    free(fresh);
    return term;
}

bool cetta_prepared_pure_answer_cursor_frame_resumption(
    const CettaPreparedPureAnswerCursor *cursor, size_t index, Arena *arena,
    Atom *hole, CettaPreparedPureImportValueFn import_value,
    void *import_context, Bindings *captures, Atom **term_out) {
    if (term_out)
        *term_out = NULL;
    if (!cursor || !arena || !hole || !import_value || !captures || !term_out ||
        index >= cursor->frame_len)
        return false;
    const CettaPreparedPureProgram *program = cursor->program;
    const PreparedPureAnswerFrame *frame = &cursor->frames[index];
    bool native = frame->head_index == PREPARED_PURE_NATIVE_FRAME;
    if (native && !frame->native)
        return false;
    Bindings captured;
    bindings_init(&captured);
    Atom *term = hole;
    for (const PreparedPureContinuation *record =
             native ? frame->native->continuation : frame->continuation;
         record; record = record->parent) {
        Atom *outer = prepared_pure_decode_caller(program, record, arena, term,
            import_value, import_context, &captured);
        if (!outer)
            goto refused;
        term = outer;
    }
    if (term == hole && !native)
        goto refused;
    bindings_replace(captures, &captured);
    *term_out = term;
    return true;
refused:
    bindings_free(&captured);
    return false;
}

void cetta_prepared_pure_caller_graph_free(CettaPreparedPureCallerGraph *graph) {
    if (!graph) return;
    for (size_t i = 0u; i < graph->length; i++)
        bindings_free(&graph->nodes[i].captures);
    free(graph->nodes);
    free(graph->roots);
    *graph = (CettaPreparedPureCallerGraph){0};
}

bool cetta_prepared_pure_answer_cursor_read_callers(
    const CettaPreparedPureAnswerCursor *cursor,
    const size_t *frames, size_t frame_count, Arena *arena,
    CettaPreparedPureImportValueFn import_value, void *import_context,
    CettaPreparedPureCallerGraph *destination) {
    if (!cursor || !arena || !import_value || !destination ||
        destination->nodes || destination->roots || destination->length ||
        destination->root_count || (frame_count && !frames) ||
        frame_count > SIZE_MAX / sizeof(size_t))
        return false;
    typedef struct {
        const PreparedPureContinuation *record;
        size_t root; /* Zero while this ancestor is still being visited. */
    } CallerVisit;
    CallerVisit *visits = NULL;
    size_t visit_len = 0u, visit_cap = 0u, node_cap = 0u;
    uint32_t *pending = NULL;
    size_t pending_len = 0u, pending_cap = 0u;
    CettaU64Index index;
    cetta_u64_index_init(&index);
    CettaPreparedPureCallerGraph graph = {.root_count = frame_count};
    graph.roots = frame_count ? calloc(frame_count, sizeof(*graph.roots)) : NULL;
    bool ok = !frame_count || graph.roots;
    for (size_t f = 0u; ok && f < frame_count; f++) {
        if (frames[f] >= cursor->frame_len) { ok = false; break; }
        const PreparedPureAnswerFrame *frame = &cursor->frames[frames[f]];
        bool native = frame->head_index == PREPARED_PURE_NATIVE_FRAME;
        if (native && !frame->native) { ok = false; break; }
        const PreparedPureContinuation *record = native
            ? frame->native->continuation : frame->continuation;
        size_t parent = 0u;
        while (ok && record) {
            uint32_t seen;
            if (cetta_u64_index_find(&index, (uint64_t)(uintptr_t)record, &seen)) {
                /* An incomplete visit denotes a cycle, not an empty caller. */
                if (seen >= visit_len || !visits[seen].root) { ok = false; break; }
                parent = visits[seen].root;
                break;
            }
            if (!arena_owns_ptr(cursor->arena, record) ||
                !record->locals || !arena_owns_ptr(cursor->arena, record->locals) ||
                visit_len >= UINT32_MAX ||
                !prepared_pure_reserve((void **)&visits, sizeof(*visits), &visit_cap, visit_len + 1u) ||
                !prepared_pure_reserve((void **)&pending, sizeof(*pending), &pending_cap, pending_len + 1u)) {
                ok = false;
                break;
            }
            seen = (uint32_t)visit_len++;
            visits[seen] = (CallerVisit){.record = record};
            if (cetta_u64_index_insert(&index, (uint64_t)(uintptr_t)record, seen) !=
                CETTA_GSLT_U32_INDEX_INSERTED_V1) { ok = false; break; }
            pending[pending_len++] = seen;
            record = record->parent;
        }
        /* Parents are completed first, so every published root points back
         * into the older prefix, independently of frame traversal order. */
        while (ok && pending_len) {
            uint32_t seen = pending[--pending_len];
            if (!prepared_pure_reserve((void **)&graph.nodes, sizeof(*graph.nodes),
                    &node_cap, graph.length + 1u)) { ok = false; break; }
            CettaPreparedPureCaller *node = &graph.nodes[graph.length++];
            *node = (CettaPreparedPureCaller){.parent = parent};
            bindings_init(&node->captures);
            node->input = atom_var_with_id(arena, "__caller_input", fresh_var_id());
            node->term = node->input ? prepared_pure_decode_caller(cursor->program,
                visits[seen].record, arena, node->input, import_value,
                import_context, &node->captures) : NULL;
            if (!node->term) { ok = false; break; }
            const PreparedPureContinuation *caller = visits[seen].record;
            uint32_t resume = cursor->program->steps[caller->step - 1u].resume_template;
            node->plan = cursor->program->node_sources && resume < cursor->program->projected_sources
                ? cursor->program->node_sources[resume] : NULL;
            if (cursor->program->source_view.project_source && !node->plan) {
                ok = false;
                break;
            }
            parent = graph.length;
            visits[seen].root = parent;
        }
        if (ok) graph.roots[f] = parent;
    }
    cetta_u64_index_free(&index);
    free(visits);
    free(pending);
    if (!ok) {
        cetta_prepared_pure_caller_graph_free(&graph);
        return false;
    }
    *destination = graph;
    return true;
}

uint64_t cetta_prepared_pure_answer_cursor_answer_count(
    const CettaPreparedPureAnswerCursor *cursor) {
    return cursor ? cursor->answers : 0u;
}

uint64_t cetta_prepared_pure_answer_cursor_tail_call_count(
    const CettaPreparedPureAnswerCursor *cursor) {
    return cursor ? cursor->tail_calls : 0u;
}

CettaPreparedPureCursorStorage cetta_prepared_pure_answer_cursor_storage(
    const CettaPreparedPureAnswerCursor *cursor) {
    if (!cursor)
        return (CettaPreparedPureCursorStorage){0};
    return (CettaPreparedPureCursorStorage){
        .live_bytes = cursor->owns_arena
            ? arena_accounted_live_bytes(cursor->arena) : 0u,
        .reserved_bytes = cursor->owns_arena
            ? cursor->arena->reserved_bytes : 0u,
        .metadata_bytes = sizeof(*cursor) + cursor->native_metadata_bytes +
            cursor->frame_cap * sizeof(*cursor->frames) +
            cursor->argument_cap * sizeof(*cursor->arguments),
        .collections = cursor->collections,
        .copied_bytes = cursor->copied_bytes,
    };
}

void cetta_prepared_pure_answer_cursor_close(
    CettaPreparedPureAnswerCursor *cursor) {
    if (!cursor)
        return;
    __attribute__((cleanup(prepared_pure_space_hold_release))) void *space_hold =
        cursor->lifetime_hold;
    cursor->lifetime_hold = NULL;
    for (size_t index = 0u; index < cursor->frame_len; index++)
        if (cursor->frames[index].head_index == PREPARED_PURE_NATIVE_FRAME)
            prepared_pure_native_release(cursor->frames[index].native);
    free(cursor->native_spare);
    free(cursor->frames);
    free(cursor->arguments);
    if (cursor->owns_arena)
        arena_free(&cursor->owned_arena);
    cetta_prepared_pure_program_free(cursor->program);
    free(cursor);
}

CettaPreparedPureAnswersResult
cetta_prepared_pure_program_visit_closed_answers(
    CettaPreparedPureProgram *program,
    const CettaPreparedPureAnswerLimits *limits,
    CettaPreparedPureUnmatchedCall unmatched_call,
    CettaPreparedPureAnswerVisitorFn visitor, void *visitor_context,
    CettaPreparedPureInterruptPollFn interrupt_poll,
    void *interrupt_context, uint64_t *answer_count_out,
    uint64_t *tail_call_count_out) {
    if (answer_count_out)
        *answer_count_out = 0u;
    if (tail_call_count_out)
        *tail_call_count_out = 0u;
    if (!limits || !visitor || cetta_prepared_pure_program_has_native_calls(program))
        return CETTA_PREPARED_PURE_ANSWERS_DECLINED;
    /* Every answer is visited before the next step, and nothing escapes a
     * run that stops short of completion. */
    CettaPreparedPureAnswerCursorOptions options = {
        .limits = *limits,
        .unmatched_call = unmatched_call,
        .interrupt_poll = interrupt_poll,
        .interrupt_context = interrupt_context,
        .interrupt_poll_interval = 1u,
        .allow_continuations = true,
    };
    CettaPreparedPureAnswerCursor *cursor =
        cetta_prepared_pure_answer_cursor_open(program, &options);
    if (!cursor)
        return CETTA_PREPARED_PURE_ANSWERS_DECLINED;
    CettaPreparedPureAnswersResult result =
        CETTA_PREPARED_PURE_ANSWERS_DECLINED;
    for (;;) {
        Atom *answer = NULL;
        CettaPreparedPureCursorStep step =
            cetta_prepared_pure_answer_cursor_next(cursor, &answer);
        if (step == CETTA_PREPARED_PURE_CURSOR_ANSWER) {
            if (visitor(answer, visitor_context))
                continue;
            result = CETTA_PREPARED_PURE_ANSWERS_STOPPED;
        } else if (step == CETTA_PREPARED_PURE_CURSOR_EXHAUSTED) {
            result = CETTA_PREPARED_PURE_ANSWERS_COMPLETE;
        } else if (cursor->handoff == CETTA_PREPARED_PURE_HANDOFF_LIMIT) {
            result = CETTA_PREPARED_PURE_ANSWERS_LIMIT;
        } else if (cursor->handoff == CETTA_PREPARED_PURE_HANDOFF_INTERRUPT) {
            result = CETTA_PREPARED_PURE_ANSWERS_STOPPED;
        }
        break;
    }
    if (answer_count_out)
        *answer_count_out = cursor->answers;
    if (tail_call_count_out)
        *tail_call_count_out = cursor->tail_calls;
    cetta_prepared_pure_answer_cursor_close(cursor);
    return result;
}

static PREPARED_PURE_ALWAYS_INLINE Atom *prepared_pure_code_value(
    const CettaPreparedPureProgram *program, Atom *const *registers,
    uint32_t operand) {
    return (operand & PREPARED_PURE_CODE_LITERAL) != 0u
        ? program->code_literals[operand & ~PREPARED_PURE_CODE_LITERAL]
        : registers[operand];
}

enum {
    PREPARED_PURE_CODE_INLINE_OPERANDS = 16u,
    PREPARED_PURE_CODE_POLL_CALLS = 256u,
    /* The register code's turns that cost what compiling a program to
     * native code costs (measured: a compile about 260,000 instructions, a
     * turn about 320): a program is compiled once it has spent that, the
     * deterministic rule whose total is at most twice the better choice's
     * known in hindsight. */
    PREPARED_PURE_NATIVE_TIER_TURNS = 1024u,
};

/* A safe point, every PREPARED_PURE_CODE_POLL_CALLS calls and returns: the
 * interrupt poll, and the collector when the nursery is full.  Between two
 * safe points one body runs straight-line code, so it allocates a bounded
 * amount.  False when interrupted. */
static PREPARED_PURE_NOINLINE bool prepared_pure_code_safe_point(
    CettaPreparedPureProgram *program, Arena *arena, bool resumed,
    size_t nursery_budget_bytes, ArenaMark gc_anchor,
    size_t *gc_trigger_bytes,
    CettaPreparedPureInterruptPollFn interrupt_poll,
    void *interrupt_context, const CettaPreparedPureAnswerCursor *cursor) {
    if (interrupt_poll && interrupt_poll(interrupt_context))
        return false;
    /* A root run that has spent a compile's worth of turns stops here, to
     * restart natively (prepared_pure_run_code). */
    if (!cursor && program->native_tier_up_allowed &&
        program->interpreted_turns >= PREPARED_PURE_NATIVE_TIER_TURNS) {
        program->native_tier_up = true;
        return false;
    }
    /* Calls and returns can grow or shrink the root inventory between
     * collections. Refresh its constant-time charge at the safe point,
     * rather than retaining the previous continuation's deadline. */
    if (nursery_budget_bytes != 0u)
        *gc_trigger_bytes = prepared_pure_gc_trigger_bytes(
            program, arena, gc_anchor, nursery_budget_bytes);
    if (nursery_budget_bytes != 0u &&
        prepared_pure_saturating_add(
            arena->live_bytes, arena->external_bytes) >= *gc_trigger_bytes) {
        program->code_resumed = resumed;
        prepared_pure_gc_collect(program, arena, gc_anchor, cursor);
        program->code_resumed = false;
        *gc_trigger_bytes = prepared_pure_gc_trigger_bytes(
            program, arena, gc_anchor, nursery_budget_bytes);
    }
    return true;
}

static PREPARED_PURE_ALWAYS_INLINE bool prepared_pure_scalar_operand(
    const CettaPreparedPureProgram *program, const CettaPlainScalar *registers,
    uint32_t operand, uint32_t local_base, CettaPlainScalar *out) {
    if (operand & PREPARED_PURE_SCALAR_LITERAL) {
        uint32_t index = operand & ~PREPARED_PURE_SCALAR_LITERAL;
        return grounded_plain_scalar_from_atom(
            index < program->node_len ? program->nodes[index].atom : NULL, out);
    }
    if (operand & PREPARED_PURE_SCALAR_LOCAL) {
        size_t index = (size_t)local_base +
            (operand & ~PREPARED_PURE_SCALAR_LOCAL);
        return grounded_plain_scalar_from_atom(
            index < program->slot_len ? program->slots[index] : NULL, out);
    }
    *out = registers[operand];
    return true;
}

static PREPARED_PURE_ALWAYS_INLINE bool prepared_pure_scalar_numbers(
    const PreparedPureNode *node, const CettaPlainScalar *arguments,
    CettaPlainScalar *out) {
    if (arguments[0].kind == CETTA_PLAIN_SCALAR_BOOL ||
        arguments[1].kind == CETTA_PLAIN_SCALAR_BOOL)
        return false;
    if (arguments[0].kind == CETTA_PLAIN_SCALAR_INT &&
        arguments[1].kind == CETTA_PLAIN_SCALAR_INT) {
        bool boolean = false, promote = false;
        int64_t integer = 0;
        if (node->instruction == CETTA_GSLT_REGISTER_INSTRUCTION_ATOM_EQUAL) {
            *out = (CettaPlainScalar){.kind = CETTA_PLAIN_SCALAR_BOOL,
                .as.boolean = arguments[0].as.integer == arguments[1].as.integer};
            return true;
        }
        CettaGsltRegisterResultKind kind = node->result_kind;
        if (!cetta_gslt_register_execute_small_binary(node->instruction, &integer,
                &boolean, arguments[0].as.integer, arguments[1].as.integer,
                &kind, &promote) || promote || kind != node->result_kind)
            return false;
        if (kind == CETTA_GSLT_REGISTER_RESULT_BOOLEAN)
            *out = (CettaPlainScalar){
                .kind = CETTA_PLAIN_SCALAR_BOOL, .as.boolean = boolean};
        else if (kind == CETTA_GSLT_REGISTER_RESULT_EXACT_INTEGER)
            *out = (CettaPlainScalar){
                .kind = CETTA_PLAIN_SCALAR_INT, .as.integer = integer};
        else
            return false;
        return true;
    }
    return grounded_try_plain_scalar_operation(node->atom, arguments, 2u, out) &&
        (node->result_kind != CETTA_GSLT_REGISTER_RESULT_BOOLEAN ||
         out->kind == CETTA_PLAIN_SCALAR_BOOL);
}

/* A compact scalar region has no calls, effects, safepoints or published
 * intermediates. Refusal re-enters the broader boxed operation tree. The
 * literal float evidence selects this realization; exact-integer code keeps
 * its measured call-free register realization. */
static PREPARED_PURE_NOINLINE Atom *prepared_pure_scalar_region(
    CettaPreparedPureProgram *program, Arena *arena,
    const PreparedPureCode *code, uint32_t local_base) {
    CettaPlainScalar registers[PREPARED_PURE_INLINE_NODES];
    if (code->target > program->scalar_code_len ||
        (uint32_t)code->scalar_count * 3u >
            program->scalar_code_len - code->target ||
        code->scalar_count > PREPARED_PURE_INLINE_NODES)
        return NULL;
    for (uint32_t i = 0u; i < code->scalar_count; i++) {
        const uint32_t *instruction = &program->scalar_code[code->target + i * 3u];
        uint32_t index = instruction[0];
        if (index >= program->node_len)
            return NULL;
        const PreparedPureNode *node = &program->nodes[index];
        CettaPlainScalar arguments[2];
        if (!prepared_pure_scalar_operand(
                program, registers, instruction[1], local_base, &arguments[0]) ||
            !prepared_pure_scalar_operand(
                program, registers, instruction[2], local_base, &arguments[1]) ||
            !prepared_pure_scalar_numbers(node, arguments, &registers[i]))
            goto boxed;
    }
    if (code->scalar_count > 0u) {
        const CettaPlainScalar *value = &registers[code->scalar_count - 1u];
        if (value->kind == CETTA_PLAIN_SCALAR_BOOL)
            return prepared_pure_boolean_atom(program, arena, value->as.boolean);
        return grounded_plain_scalar_materialize(arena, value);
    }
boxed:;
    uint32_t budget = PREPARED_PURE_INLINE_NODES;
    return prepared_pure_inline_value(
        program, arena, &program->nodes[code->auxiliary], local_base,
        PREPARED_PURE_INLINE_DEPTH, &budget);
}

/* Read back only initialized live logical slots. Registers beyond the
 * step frame are constructor temporaries and cannot escape an instruction.
 * Source and target use the same slot coordinates by construction. A native
 * residual borrows these roots until the common retain boundary copies them;
 * a plain code frontier supplies its own multi-root copy episode. */
static bool prepared_pure_code_readback(CettaPreparedPureAnswerCursor *cursor,
        AtomDeepCopySession *copy, const PreparedPureContinuation *outer,
        const PreparedPureContinuation **continuation) {
    CettaPreparedPureProgram *program = cursor->program;
    *continuation = outer;
    for (size_t f = 0u; f < program->code_frame_len; f++) {
        const PreparedPureCodeFrame *frame = &program->code_frames[f];
        if (!frame->pc || frame->pc > program->code_len)
            return false;
        uint32_t index = frame->pc - 1u;
        uint32_t pc = program->code_steps[index];
        uint32_t equation = 0u;
        for (; equation < program->equation_len; equation++) {
            const PreparedPureBody *body = prepared_pure_body(program, equation);
            if (pc >= body->first_step && pc - body->first_step < body->step_count)
                break;
        }
        if (equation == program->equation_len)
            return false;
        const PreparedPureStep *step = &program->steps[pc];
        const PreparedPureCode *code = &program->code[index];
        bool tail = step->kind == PREPARED_PURE_STEP_TAIL ||
            step->kind == PREPARED_PURE_STEP_RETURN ||
            (step->kind == PREPARED_PURE_STEP_NATIVE && step->auxiliary);
        if (tail) {
            if (f + 1u != program->code_frame_len)
                return false;
            continue;
        }
        const PreparedPureBody *body = prepared_pure_body(program, equation);
        uint32_t count = body->frame_slot_count;
        if (step->slot >= count || code->first_live > program->code_live_len ||
            code->live_count > program->code_live_len - code->first_live)
            return false;
        PreparedPureContinuation *record = arena_alloc(cursor->arena, sizeof(*record));
        Atom **locals = arena_alloc(cursor->arena, sizeof(*locals) * (count ? count : 1u));
        if (!record || !locals)
            return false;
        memset(locals, 0, sizeof(*locals) * count);
        for (uint32_t i = 0u; i < code->live_count; i++) {
            uint32_t slot = program->code_live[code->first_live + i];
            if (slot >= count || (size_t)frame->base + slot >= program->slot_len)
                return false;
            Atom *value = program->slots[(size_t)frame->base + slot];
            if (!value || !(locals[slot] = copy
                    ? atom_deep_copy_session_copy(copy, value) : value))
                return false;
        }
        *record = (PreparedPureContinuation){.parent = *continuation,
            .locals = locals, .body_index = equation, .step = pc + 1u,
            .slot = step->slot, .locals_detached = copy != NULL};
        *continuation = record;
    }
    return true;
}

/* Read the actual register residual before reusable program storage can be
 * entered again. The common native retain boundary owns its arguments,
 * tagged return and live continuation in one copy episode. */
static void prepared_pure_code_retain(CettaPreparedPureAnswerCursor *cursor,
        const PreparedPureContinuation *outer, Atom *head, Atom *const *arguments,
        uint32_t arity, CettaCallOutcome outcome, bool entered) {
    const PreparedPureContinuation *continuation = outer;
    bool ok = prepared_pure_code_readback(cursor, NULL, outer, &continuation);
    (void)prepared_pure_native_retain(cursor, head, arguments, arity,
        outcome, entered, continuation);
    if (!ok)
        (void)prepared_pure_answer_cursor_handoff(cursor, CETTA_PREPARED_PURE_HANDOFF_LIMIT);
}

/* Both budget exit and callee refusal transfer the ready call to the
 * same CPS frontier. The saved continuation includes every waiting caller;
 * only the actual callee is matched again, without replaying its producer. */
static bool prepared_pure_code_enter_frontier(CettaPreparedPureAnswerCursor *cursor,
        const PreparedPureContinuation *outer, const PreparedPureCode *code,
        Atom *const *arguments, uint32_t arity, bool paused) {
    AtomDeepCopySession *copy = atom_deep_copy_session_new(cursor->arena);
    const PreparedPureContinuation *saved = outer;
    Atom *owned[64];
    bool ok = copy && arity <= 64u && prepared_pure_answer_cursor_reserve(cursor, arity);
    for (uint32_t i = 0u; ok && i < arity; i++) {
        owned[i] = atom_deep_copy_session_copy(copy, arguments[i]);
        ok = owned[i] != NULL;
    }
    if (ok)
        ok = prepared_pure_code_readback(cursor, copy, outer, &saved);
    atom_deep_copy_session_free(copy);
    if (!ok) {
        (void)prepared_pure_answer_cursor_handoff(cursor, CETTA_PREPARED_PURE_HANDOFF_LIMIT);
        return false;
    }
    ArenaMark mark = prepared_pure_answer_cursor_retire_call(
        cursor, cursor->frame_len - 1u, arena_mark(cursor->arena));
    prepared_pure_answer_cursor_push_reserved(cursor, code->auxiliary,
        owned, arity, &mark, saved);
    if (!prepared_pure_answer_cursor_see_head(cursor, code->auxiliary)) {
        (void)prepared_pure_answer_cursor_handoff(cursor, CETTA_PREPARED_PURE_HANDOFF_UNSUPPORTED);
        return false;
    }
    if (paused) {
        cursor->transition_boundary = true;
        (void)prepared_pure_answer_cursor_handoff(cursor, CETTA_PREPARED_PURE_HANDOFF_LIMIT);
    }
    return true;
}

/* Run the program's register code from its root.  Activations are on
 * code_frames and their registers on the slots, each activation's above its
 * caller's.  A call reads its arguments before its callee's registers are
 * bound, so a tail call's callee takes over its caller's registers.  The
 * collector and the interrupt poll run at calls, where every activation's
 * registers are the roots. */
/* Run register code from the body at `first_code`, whose registers are the
 * first `register_count` slots: its locals, installed by the caller, then
 * registers the body writes before reading.  An answer producer's `step`
 * runs this way over its frame's slots; its value is an internal step, not
 * a published result. */
static PREPARED_PURE_ALWAYS_INLINE bool prepared_pure_run_code_worker(
    CettaPreparedPureProgram *program, Arena *arena, uint32_t first_code,
    uint32_t register_count, bool step, size_t nursery_budget_bytes,
    CettaPreparedPureInterruptPollFn interrupt_poll,
    void *interrupt_context, Atom **result_out,
    CettaPreparedPureAnswerCursor *cursor,
    const PreparedPureContinuation *continuation, CettaCallOutcome *outcome) {
    if (cursor && (program->return_checks || program->structural_checks))
        return prepared_pure_runtime_decline(
            program, "an answer cursor keeps no return checks", NULL);
    if (!prepared_pure_reserve(
            (void **)&program->slots, sizeof(*program->slots),
            &program->slot_cap, register_count ? register_count : 1u) ||
        !prepared_pure_reserve(
            (void **)&program->code_frames, sizeof(*program->code_frames),
            &program->code_frame_cap, 1u))
        return prepared_pure_runtime_decline(
            program, "cannot allocate root registers", NULL);
    program->slot_len = register_count;
    /* HE ranges owed by activations are kept apart from the collected
     * arena, from empty at each run. */
    if (program->he_range_checks && !program->witness_ready) {
        arena_init(&program->witness);
        arena_set_hashcons(&program->witness, NULL);
        arena_init(&program->witness_scratch);
        arena_set_hashcons(&program->witness_scratch, NULL);
        program->witness_base = arena_mark(&program->witness);
        program->witness_scratch_base = arena_mark(&program->witness_scratch);
        program->witness_ready = true;
    }
    if (program->witness_ready) {
        arena_reset(&program->witness, program->witness_base);
        arena_reset(&program->witness_scratch, program->witness_scratch_base);
        program->witness_mark_len = 0u;
    }
    program->code_frames[0] = (PreparedPureCodeFrame){
        .pc = first_code,
        .head = UINT32_MAX,
        .return_head = UINT32_MAX,
        .witness_slot = UINT32_MAX,
    };
    program->code_frame_len = 1u;
    program->built_last = NULL;

    ArenaMark gc_anchor = arena_mark(arena);
    size_t gc_trigger_bytes = prepared_pure_gc_trigger_bytes(
        program, arena, gc_anchor, nursery_budget_bytes);
    /* The first call polls. */
    uint32_t poll_countdown = 1u;
    uint32_t polled_turns = 0u;
    program->code_resumed = false;
    PreparedPureCodeFrame *frame = &program->code_frames[0];
    Atom **registers = program->slots;
    Atom *inline_operands[PREPARED_PURE_CODE_INLINE_OPERANDS];
    Atom *returned = NULL;
    Atom *result = NULL;
    const char *decline = NULL;
    const PreparedPureNode *decline_node = NULL;
    const PreparedPureCode *active_code = NULL;
    for (;;) {
        const PreparedPureCode *code = &program->code[frame->pc++];
        active_code = code;
        const uint32_t *operands =
            &program->code_operands[code->first_operand];
        switch (code->kind) {
        case PREPARED_PURE_CODE_MOVE:
            registers[code->destination] =
                prepared_pure_code_value(program, registers, operands[0]);
            continue;
        case PREPARED_PURE_CODE_BUILD_EXPRESSION: {
            uint32_t count = code->operand_count;
            const AtomExprHead *head = &program->code_heads[code->target];
            Atom *value;
            /* A constructor of up to three arguments takes its elements
             * in registers. */
            switch (count) {
            case 2u:
                value = atom_expr_headed2(
                    arena, head,
                    prepared_pure_code_value(program, registers, operands[0]),
                    prepared_pure_code_value(program, registers, operands[1]));
                goto built;
            case 3u:
                value = atom_expr_headed3(
                    arena, head,
                    prepared_pure_code_value(program, registers, operands[0]),
                    prepared_pure_code_value(program, registers, operands[1]),
                    prepared_pure_code_value(program, registers, operands[2]));
                goto built;
            case 4u:
                value = atom_expr_headed4(
                    arena, head,
                    prepared_pure_code_value(program, registers, operands[0]),
                    prepared_pure_code_value(program, registers, operands[1]),
                    prepared_pure_code_value(program, registers, operands[2]),
                    prepared_pure_code_value(program, registers, operands[3]));
                goto built;
            default:
                break;
            }
            Atom **values = inline_operands;
            if (count > PREPARED_PURE_CODE_INLINE_OPERANDS) {
                if (!prepared_pure_reserve(
                        (void **)&program->values, sizeof(*program->values),
                        &program->value_cap, count)) {
                    decline = "cannot stage operands";
                    goto declined;
                }
                values = program->values;
            }
            for (uint32_t i = 0u; i < count; i++)
                values[i] = prepared_pure_code_value(
                    program, registers, operands[i]);
            value = atom_expr_headed(arena, head, values, count);
        built:
            /* A build whose typing is known needs no check; the run notes
             * it, in case the run answers this value. */
            if (code->discharged && value &&
                program->nodes[code->auxiliary].kind ==
                    PREPARED_PURE_TYPED_BUILD) {
                program->built_last = value;
                program->built_last_type = program->node_static_types
                    ? program->node_static_types[code->auxiliary] : NULL;
            } else if (program->nodes[code->auxiliary].kind == PREPARED_PURE_TYPED_BUILD &&
                (!value ||
                 !prepared_pure_typed_build_holds(program, arena, value))) {
                decline_node = &program->nodes[code->auxiliary];
                decline = "a constructor's arguments are outside its declared type";
                goto declined;
            }
            if (code->returns) {
                returned = value;
                goto return_value;
            }
            registers[code->destination] = value;
            continue;
        }
        case PREPARED_PURE_CODE_SCALAR_TREE: {
            const PreparedPureNode *node = &program->nodes[code->auxiliary];
            Atom *value = prepared_pure_scalar_region(program,arena,code,frame->base);
            if (!value) {
                decline_node = node;
                decline = "scalar tree declined";
                goto declined;
            }
            if (code->returns) { returned = value; goto return_value; }
            registers[code->destination] = value;
            continue;
        }
        case PREPARED_PURE_CODE_BUILD:
        case PREPARED_PURE_CODE_REGISTER:
        case PREPARED_PURE_CODE_INTRINSIC:
        case PREPARED_PURE_CODE_OBSERVE: {
            const PreparedPureNode *node = &program->nodes[code->auxiliary];
            decline_node = node;
            uint32_t count = code->operand_count;
            Atom **values = inline_operands;
            if (count > PREPARED_PURE_CODE_INLINE_OPERANDS) {
                if (!prepared_pure_reserve(
                        (void **)&program->values, sizeof(*program->values),
                        &program->value_cap, count)) {
                    decline = "cannot stage operands";
                    goto declined;
                }
                values = program->values;
            }
            for (uint32_t i = 0u; i < count; i++)
                values[i] = prepared_pure_code_value(
                    program, registers, operands[i]);
            Atom *value = NULL;
            if (code->kind == PREPARED_PURE_CODE_BUILD) {
                value = prepared_pure_build_value(
                    program, arena, node, values, count);
                if (node->kind == PREPARED_PURE_BUILD &&
                    node->auxiliary == PREPARED_PURE_BUILD_DATA_HEAD &&
                    !prepared_pure_bound_head_builds_data(program, value)) {
                    decline = "a bound head is not data";
                    goto declined;
                }
                if (node->kind == PREPARED_PURE_TYPED_BUILD &&
                    (!value ||
                     !prepared_pure_typed_build_holds(program, arena, value))) {
                    decline = "a constructor's arguments are outside its declared type";
                    goto declined;
                }
            } else if (code->kind == PREPARED_PURE_CODE_REGISTER) {
                value = prepared_pure_ready_register(
                    program, arena, node, values, count);
            } else if (code->kind == PREPARED_PURE_CODE_INTRINSIC) {
                if (cursor && node->intrinsic_instruction ==
                        CETTA_GSLT_PREPARED_PURE_INTRINSIC_LIBRARY_VALUE_DISPATCH) {
                    CettaCallOutcome outcome = {0};
                    bool entered = false;
                    PreparedPureRunResult called = prepared_pure_native_invoke(
                        cursor, node->atom, values, count, true, &outcome, &entered, &value);
                    if (called == PREPARED_PURE_RUN_CONTINUE)
                        goto empty;
                    if (called == PREPARED_PURE_RUN_HANDOFF) {
                        if (cursor->handoff == CETTA_PREPARED_PURE_HANDOFF_NONE ||
                            cursor->handoff == CETTA_PREPARED_PURE_HANDOFF_STALE)
                            prepared_pure_code_retain(cursor, continuation, node->atom,
                                values, count, outcome, entered);
                        goto residual;
                    }
                } else {
                    value = prepared_pure_execute_intrinsic(
                        program, arena, node->intrinsic_instruction, node->atom,
                        values, count);
                }
                if (value && atom_is_error(value))
                    if (!cursor || node->intrinsic_instruction !=
                            CETTA_GSLT_PREPARED_PURE_INTRINSIC_LIBRARY_VALUE_DISPATCH)
                        value = NULL;
            } else if ((node->auxiliary &
                        PREPARED_PURE_OBSERVE_PATTERN_TEST) != 0u) {
                uint32_t pattern =
                    node->auxiliary & ~PREPARED_PURE_OBSERVE_PATTERN_TEST;
                PreparedPureMatchState tested =
                    count == 1u && pattern < program->bind_pattern_len
                    ? prepared_pure_match_bind_pattern_into(
                          program, &program->bind_patterns[pattern],
                          frame->base, values[0], false)
                    : PREPARED_PURE_MATCH_ERROR;
                if (tested != PREPARED_PURE_MATCH_MATCHED &&
                    tested != PREPARED_PURE_MATCH_MISMATCH) {
                    decline = "pattern test failed";
                    goto declined;
                }
                value = prepared_pure_boolean_atom(
                    program,
                    arena, tested == PREPARED_PURE_MATCH_MATCHED);
            } else if (node->auxiliary ==
                       PREPARED_PURE_OBSERVE_ATOM_EXPRESSION) {
                value = count == 1u && values[0]
                    ? prepared_pure_boolean_atom(
                          program,
                          arena, values[0]->kind == ATOM_EXPR)
                    : NULL;
            } else {
                if ((node->auxiliary !=
                         CETTA_PREPARED_PURE_OBSERVE_IS_EXPRESSION &&
                     node->auxiliary !=
                         CETTA_PREPARED_PURE_OBSERVE_IS_VARIABLE &&
                     node->auxiliary != PREPARED_PURE_OBSERVE_INERT_VALUE &&
                     node->auxiliary != PREPARED_PURE_OBSERVE_NOT_SPACE) ||
                    count > 1u) {
                    decline = "invalid value observation descriptor";
                    goto declined;
                }
                Atom *operand = count == 1u ? values[0] : node->atom;
                value = operand
                    ? prepared_pure_boolean_atom(
                          program,
                          arena,
                          node->auxiliary ==
                                  CETTA_PREPARED_PURE_OBSERVE_IS_VARIABLE
                              ? operand->kind == ATOM_VAR
                              : node->auxiliary == PREPARED_PURE_OBSERVE_INERT_VALUE
                              ? prepared_pure_inert_value(program, operand)
                              : node->auxiliary == PREPARED_PURE_OBSERVE_NOT_SPACE
                              ? prepared_pure_not_space(operand)
                              : petta_semantics_is_closed_list(operand))
                    : NULL;
            }
            /* PeTTa's decons-atom has no answer for the empty expression or
             * a value that is no expression: the path fails there, as the
             * reference's does, rather than handing the call back. */
            if (!value && prepared_pure_petta_deconstruct_fails(node, values, count))
                goto empty;
            if (!value) {
                if (prepared_pure_debug_enabled() && node->atom) {
                    fputs("prepared-pure declined operands for ", stderr);
                    atom_print(node->atom, stderr);
                    fputs(":", stderr);
                    for (uint32_t i = 0u; i < count; i++) {
                        fputc(' ', stderr);
                        atom_print(values[i], stderr);
                    }
                    fputc('\n', stderr);
                }
                decline = "operation declined";
                goto declined;
            }
            if (code->returns) {
                returned = value;
                goto return_value;
            }
            registers[code->destination] = value;
            continue;
        }
        case PREPARED_PURE_CODE_BRANCH: {
            Atom *condition =
                prepared_pure_code_value(program, registers, operands[0]);
            if (prepared_pure_is_true(program, condition))
                continue;
            if (prepared_pure_is_false(program, condition) ||
                prepared_pure_petta_else_value(condition)) {
                frame->pc = code->target;
                continue;
            }
            decline = "non-boolean branch condition";
            goto declined;
        }
        case PREPARED_PURE_CODE_BRANCH_REGISTER: {
            const PreparedPureNode *node = &program->nodes[code->auxiliary];
            Atom *values[2] = {
                prepared_pure_code_value(program, registers, operands[0]),
                prepared_pure_code_value(program, registers, operands[1]),
            };
            CettaPlainScalar scalar;
            if (prepared_pure_ready_register_scalar(
                    program, node, values[0], values[1], &scalar) &&
                scalar.kind == CETTA_PLAIN_SCALAR_BOOL) {
                if (!scalar.as.boolean)
                    frame->pc = code->target;
                continue;
            }
            Atom *condition = prepared_pure_ready_register(
                program, arena, node, values, 2u);
            if (!condition) {
                decline = "operation declined";
                goto declined;
            }
            if (prepared_pure_is_true(program, condition))
                continue;
            if (prepared_pure_is_false(program, condition) ||
                prepared_pure_petta_else_value(condition)) {
                frame->pc = code->target;
                continue;
            }
            decline = "non-boolean branch condition";
            goto declined;
        }
        case PREPARED_PURE_CODE_JUMP:
            frame->pc = code->target;
            continue;
        case PREPARED_PURE_CODE_DECONS_MATCH: {
            const PreparedPureNode *node = &program->nodes[code->target];
            const PreparedPureBindPattern *pair_pattern =
                &program->bind_patterns[code->auxiliary];
            Atom *list =
                prepared_pure_code_value(program, registers, operands[0]);
            Atom *parts[2];
            bool parted = list &&
                cetta_prepared_pure_intrinsic_scope_supported(
                    node->atom->sym_id, 1u) &&
                prepared_pure_deconstruct_parts(arena, list, parts);
            /* The pair they make is an ordinary expression, no error, which
             * the fresh pair pattern meets part for part. */
            if (parted && !atom_is_symbol_id(parts[0], g_builtin_syms.error) &&
                (!program->pattern_view ||
                 atom_petta_expression_representation(2u, parts[0], 0u, NULL) ==
                     PETTA_VALUE_ORDINARY)) {
                for (uint32_t i = 0u; i < 2u; i++)
                    registers[program->bind_vars[pair_pattern->first_var + i].slot] =
                        parts[i];
                continue;
            }
            /* Otherwise as decons-atom's instruction and then the match. */
            Atom *value = parted
                ? program->construct_value(arena, parts, 2u) : NULL;
            if (value && atom_is_error(value))
                value = NULL;
            if (!value) {
                if (prepared_pure_petta_deconstruct_fails(node, &list, 1u))
                    goto empty;
                decline_node = node;
                decline = "operation declined";
                goto declined;
            }
            PreparedPureMatchState matched = prepared_pure_match_bind_pattern(
                program, pair_pattern, frame->base, value);
            if (matched == PREPARED_PURE_MATCH_MISMATCH)
                goto empty;
            if (matched != PREPARED_PURE_MATCH_MATCHED) {
                decline = "let pattern matcher failed";
                goto declined;
            }
            continue;
        }
        case PREPARED_PURE_CODE_MATCH:
        case PREPARED_PURE_CODE_MATCH_ELSE: {
            Atom *value =
                prepared_pure_code_value(program, registers, operands[0]);
            PreparedPureMatchState matched =
                prepared_pure_match_bind_pattern(
                    program, &program->bind_patterns[code->auxiliary],
                    frame->base, value);
            if (matched == PREPARED_PURE_MATCH_MISMATCH &&
                code->kind == PREPARED_PURE_CODE_MATCH_ELSE) {
                frame->pc = code->target;
                continue;
            }
            if (matched != PREPARED_PURE_MATCH_MATCHED) {
                if (matched == PREPARED_PURE_MATCH_MISMATCH)
                    goto empty;
                decline = "let pattern matcher failed";
                goto declined;
            }
            continue;
        }
        case PREPARED_PURE_CODE_CALL:
        case PREPARED_PURE_CODE_TAIL_CALL: {
            if (--poll_countdown == 0u) {
                poll_countdown = PREPARED_PURE_CODE_POLL_CALLS;
                program->interpreted_turns += polled_turns;
                polled_turns = PREPARED_PURE_CODE_POLL_CALLS;
                if (!prepared_pure_code_safe_point(
                        program, arena, false, nursery_budget_bytes,
                        gc_anchor, &gc_trigger_bytes, interrupt_poll,
                        interrupt_context, cursor)) {
                    if (outcome)
                        *outcome = cetta_call_interrupted();
                    if (cursor) {
                        (void)prepared_pure_answer_cursor_handoff(cursor,
                            CETTA_PREPARED_PURE_HANDOFF_INTERRUPT);
                        goto residual;
                    }
                    decline = program->native_tier_up
                        ? "a compile's worth of turns spent" : "execution interrupted";
                    goto declined;
                }
            }
            uint32_t arity = code->operand_count;
            Atom *staged[PREPARED_PURE_CODE_INLINE_OPERANDS];
            Atom **arguments = staged;
            if (arity > PREPARED_PURE_CODE_INLINE_OPERANDS) {
                if (!prepared_pure_reserve(
                        (void **)&program->values, sizeof(*program->values),
                        &program->value_cap, arity)) {
                    decline = "cannot stage call arguments";
                    goto declined;
                }
                arguments = program->values;
            }
            for (uint32_t i = 0u; i < arity; i++)
                arguments[i] = prepared_pure_code_value(
                    program, registers, operands[i]);
            if (cursor) {
                if (!cursor->remaining_transitions) {
                    (void)prepared_pure_code_enter_frontier(cursor, continuation,
                        code, arguments, arity, true);
                    goto residual;
                }
                cursor->remaining_transitions--;
                if (!prepared_pure_answer_cursor_see_head(cursor, code->auxiliary)) {
                    (void)prepared_pure_answer_cursor_handoff(cursor,
                        CETTA_PREPARED_PURE_HANDOFF_UNSUPPORTED);
                    goto residual;
                }
            }
            if (!code->typed_arguments_known &&
                !prepared_pure_typed_arguments_accepted(
                    program, code->auxiliary, arguments, arity)) {
                decline = "a typed argument is outside its parameter's class";
                goto call_refused;
            }
            if (!code->structural_arguments_known &&
                !prepared_pure_structural_arguments_accepted(
                    program, arena, code->auxiliary, arguments, arity,
                    frame->head == code->auxiliary, code->discharged)) {
                decline = "a structural argument is not of its formal's type";
                goto call_refused;
            }
            /* A recognized fold answers in one walk of its spine, where its
             * value meets the range class its head checks; an activation
             * owing a structural type runs its equations. */
            if (program->heads[code->auxiliary].fold_op && !cursor &&
                arity == 1u && !program->heads[code->auxiliary].range_formal) {
                const PreparedPureHead *folded = &program->heads[code->auxiliary];
                /* A sealed fold's ground argument has passed the head's
                 * check here, been discharged by its producer's range, or
                 * is the recursive field of the activation's own, so it is
                 * a spine: its walk drops the cell test. */
                bool sealed = folded->fold_sealed &&
                    !atom_has_vars(arguments[0]);
                Atom *value = sealed
                    ? prepared_pure_run_fold_trusted(program, arena, folded,
                                                     arguments[0])
                    : prepared_pure_run_fold(program, arena, folded,
                                             arguments[0]);
                if (value && (!folded->checks_return ||
                              (folded->range_class !=
                                   PREPARED_PURE_VALUE_PARAMETER &&
                               prepared_pure_value_class(value) ==
                                   folded->range_class))) {
                    cetta_runtime_stats_inc(
                        CETTA_RUNTIME_COUNTER_PREPARED_PURE_RECOGNIZED_FOLD);
                    if (sealed)
                        cetta_runtime_stats_inc(
                            CETTA_RUNTIME_COUNTER_PREPARED_PURE_SEALED_FOLD);
                    if (code->kind == PREPARED_PURE_CODE_TAIL_CALL) {
                        returned = value;
                        goto return_value;
                    }
                    registers[code->destination] = value;
                    continue;
                }
            }
            bool tail = code->kind == PREPARED_PURE_CODE_TAIL_CALL;
            if (cursor && tail)
                cursor->tail_calls++;
            /* The class the callee's activation owes at return: the
             * callee's range where it checks its value there, and for a
             * tail call the class its caller's activation owes already. */
            const PreparedPureHead *callee = &program->heads[code->auxiliary];
            uint8_t return_class = !callee->checks_return
                ? PREPARED_PURE_VALUE_UNDEFINED
                : callee->range_class == PREPARED_PURE_VALUE_PARAMETER
                ? prepared_pure_value_class(arguments[callee->range_parameter])
                : callee->range_class;
            if (tail && frame->return_class != PREPARED_PURE_VALUE_UNDEFINED) {
                if (return_class != PREPARED_PURE_VALUE_UNDEFINED &&
                    return_class != frame->return_class) {
                    decline = "a tail call owes two range classes";
                    goto declined;
                }
                return_class = frame->return_class;
            }
            /* An HE head's structural range is the type its activation
             * owes: an open one read under the call's argument typings, and
             * at a tail call met with the type its caller owed, as HE
             * checks a call against its expected type before the body
             * runs.  It is checked where the activation returns unless
             * every return position shows it.  A tail call into a head
             * owing none keeps its caller's obligation. */
            Atom *expected = NULL;
            uint32_t return_head = UINT32_MAX;
            bool scratched = false;
            /* An open range's instance is wanted where the activation
             * checks its answer (a range not shown), where it is shown by
             * a tail call, which meets the callee's range with it, where a
             * tail call meets the type its caller owes, or where an
             * argument it types is not known to pass its formal. */
            bool instance_wanted = callee->he_structural &&
                callee->range_formal && atom_has_vars(callee->range_formal) &&
                (!callee->range_shown || callee->range_meets_tail ||
                 (tail && frame->expected) ||
                 (callee->instance_formals & ~(uint64_t)code->discharged) != 0u);
            if (callee->he_structural && callee->range_formal &&
                atom_has_vars(callee->range_formal) && !instance_wanted) {
                /* Shown, owed by no caller, its arguments known: no
                 * instance, no check. */
            } else if (callee->he_structural && callee->range_formal) {
                expected = callee->range_formal;
                scratched = atom_has_vars(expected);
                if (atom_has_vars(expected)) {
                    expected = prepared_pure_he_range_instance(
                        program, &program->witness_scratch, code->auxiliary,
                        arguments, arity);
                    if (!expected) {
                        arena_reset(&program->witness_scratch,
                                    program->witness_scratch_base);
                        decline = "an open range has no single instance here";
                        goto call_refused;
                    }
                }
                if (tail && frame->expected && expected != frame->expected &&
                    !scratched && !atom_has_vars(frame->expected)) {
                    /* Two closed ranges meet only where they are equal. */
                    if (!atom_eq(expected, frame->expected)) {
                        decline = "a tail call's range does not meet its caller's";
                        goto declined;
                    }
                    expected = frame->expected;
                } else if (tail && frame->expected && expected != frame->expected) {
                    scratched = true;
                    expected = prepared_pure_he_range_meet(
                        &program->witness_scratch, expected, frame->expected);
                    if (!expected) {
                        arena_reset(&program->witness_scratch,
                                    program->witness_scratch_base);
                        decline = "a tail call's range does not meet its caller's";
                        goto declined;
                    }
                }
                if (!callee->range_shown)
                    return_head = code->auxiliary;
            } else if (tail) {
                expected = frame->expected;
                return_head = frame->return_head;
            }
            if (expected && return_class != PREPARED_PURE_VALUE_UNDEFINED) {
                decline = "a tail call owes a range class and a range type";
                goto declined;
            }
            uint32_t base = tail ? frame->base : (uint32_t)program->slot_len;
            program->slot_len = base;
            const PreparedPureCodeEntry *entry =
                &program->code_entries[code->auxiliary];
            const PreparedPureEquation *equation = NULL;
            if (code->entry == PREPARED_PURE_CODE_ENTRY_SINGLE) {
                equation = &program->equations[entry->target];
            } else if (code->entry == PREPARED_PURE_CODE_ENTRY_KEYED) {
                const PreparedPureArgumentKey *admitted = NULL;
                PreparedPureKeyLookup lookup = prepared_pure_key_lookup(
                    program, &program->decisions[entry->decision],
                    arguments, &admitted);
                if (lookup == PREPARED_PURE_KEY_NONE) {
                    decline = "user call was not uniquely matched";
                    goto call_refused;
                }
                if (lookup == PREPARED_PURE_KEY_ADMITTED)
                    equation = &program->equations[admitted->equation];
            }
            if (equation) {
                if (!prepared_pure_reserve(
                        (void **)&program->slots, sizeof(*program->slots),
                        &program->slot_cap,
                        (size_t)base + equation->body.register_count)) {
                    decline = "cannot allocate call registers";
                    goto declined;
                }
                /* The pattern's variables; the body writes every other
                 * register before reading it. */
                Atom **locals = &program->slots[base];
                if (equation->code_binds) {
                    const PreparedPureCodeBind *bind =
                        &program->code_binds[equation->first_bind];
                    const PreparedPureCodeBind *fields_end =
                        bind + equation->bind_field_count;
                    const PreparedPureCodeBind *bind_end =
                        bind + equation->bind_count;
                    for (; bind < fields_end; bind++)
                        locals[bind->local] =
                            arguments[bind->source]->expr.elems[bind->field];
                    for (; bind < bind_end; bind++)
                        locals[bind->local] = arguments[bind->source];
                } else {
                    Atom *const *fields =
                        arity > 0u && arguments[0]->kind == ATOM_EXPR
                            ? arguments[0]->expr.elems : NULL;
                    /* The match ops after the decided ones, over the
                     * arguments and the fields the key's ops would have
                     * loaded (prepared_pure_direct_match). */
                    Atom *match_registers[PREPARED_PURE_MATCH_MAX_REGISTERS];
                    for (uint32_t i = 0u; i < arity; i++)
                        match_registers[i] = arguments[i];
                    if (equation->code_key_length > 0u)
                        memcpy(&match_registers[program->match_ops[
                                   equation->first_match_op].operand],
                               fields,
                               sizeof(*fields) * equation->code_key_length);
                    if (prepared_pure_run_match_ops(
                            program, equation, match_registers,
                            equation->code_key_ops, locals) !=
                        PREPARED_PURE_MATCH_MATCHED) {
                        decline = "user call was not uniquely matched";
                        goto call_refused;
                    }
                }
                if (equation->scalar_guard != PREPARED_PURE_NO_SCALAR_GUARD &&
                    prepared_pure_evaluate_scalar_guard(
                        program, equation, locals) !=
                        PREPARED_PURE_GUARD_ACCEPTED) {
                    decline = "user call was not uniquely matched";
                    goto call_refused;
                }
            } else {
                uint64_t ready = arity >= 64u
                    ? UINT64_MAX : (UINT64_C(1) << arity) - UINT64_C(1);
                PreparedPureDirectState direct =
                    prepared_pure_direct_entry_arguments(
                        program, code->auxiliary, arguments, ready, arity,
                        &equation);
                if (direct == PREPARED_PURE_DIRECT_FAILED) {
                    decline = "user call was not uniquely matched";
                    goto call_refused;
                }
                if (direct == PREPARED_PURE_DIRECT_NOT_APPLICABLE) {
                    PreparedPureSelection selection =
                        prepared_pure_select_equation(
                            program, code->auxiliary, arguments, arity,
                            ready);
                    equation = selection.equation;
                    if (selection.state != PREPARED_PURE_SELECT_SELECTED ||
                        !equation ||
                        !prepared_pure_reserve(
                            (void **)&program->slots,
                            sizeof(*program->slots), &program->slot_cap,
                            (size_t)base + equation->body.local_count)) {
                        decline = "user call was not uniquely matched";
                        goto call_refused;
                    }
                    if (equation->body.local_count > 0u)
                        memcpy(&program->slots[base],
                               program->selected_values,
                               sizeof(*program->slots) *
                                   equation->body.local_count);
                }
                if (!prepared_pure_reserve(
                        (void **)&program->slots, sizeof(*program->slots),
                        &program->slot_cap,
                        (size_t)base + equation->body.register_count)) {
                    decline = "cannot allocate call registers";
                    goto declined;
                }
            }
            if (!tail &&
                !prepared_pure_reserve(
                    (void **)&program->code_frames,
                    sizeof(*program->code_frames),
                    &program->code_frame_cap,
                    program->code_frame_len + 1u)) {
                decline = "cannot allocate call registers";
                goto declined;
            }
            /* A computed instance is kept by the callee's frame; a tail
             * call's replaces its caller's. */
            uint32_t witness_slot = tail ? frame->witness_slot : UINT32_MAX;
            if (scratched) {
                if (expected != callee->range_formal &&
                    expected != (tail ? frame->expected : NULL)) {
                    expected = prepared_pure_witness_keep(
                        program, &witness_slot, expected);
                    if (!expected) {
                        decline = "cannot keep a range instance";
                        goto declined;
                    }
                }
                arena_reset(&program->witness_scratch,
                            program->witness_scratch_base);
            }
            program->slot_len = (size_t)base + equation->body.register_count;
            /* A tail call's callee re-enters in place of its caller, as
             * the node executor's tail reentry does. */
            if (!tail)
                program->code_frame_len++;
            else
                cetta_runtime_stats_inc(
                    CETTA_RUNTIME_COUNTER_PREPARED_PURE_CALL_TAIL_REENTRY);
            frame = &program->code_frames[program->code_frame_len - 1u];
            *frame = (PreparedPureCodeFrame){
                .pc = equation->body.first_code,
                .base = base,
                .head = code->auxiliary,
                .return_class = return_class,
                .return_head = return_head,
                .expected = expected,
                .witness_slot = witness_slot,
            };
            registers = &program->slots[base];
            continue;
        call_refused:
            if (cursor) {
                (void)prepared_pure_code_enter_frontier(cursor, continuation,
                    code, arguments, arity, false);
                goto residual;
            }
            goto declined;
        }
        case PREPARED_PURE_CODE_RETURN:
            returned =
                prepared_pure_code_value(program, registers, operands[0]);
            goto return_value;
        case PREPARED_PURE_CODE_DECLINE:
            if (cursor)
                goto empty;
            decline = "the program answers nothing here";
            goto declined;
        case PREPARED_PURE_CODE_FAIL:
            goto empty;
        default:
            decline = "unknown code instruction";
            goto declined;
        }
    return_value:
        /* The body answers `returned`: into its caller's destination, or
         * as the program's value, once it meets the class its activation
         * owes. */
        if (frame->return_class != PREPARED_PURE_VALUE_UNDEFINED &&
            prepared_pure_value_class(returned) != frame->return_class) {
            decline = "a typed result is outside its range's class";
            goto declined;
        }
        if (frame->return_head != UINT32_MAX &&
            !prepared_pure_he_value_has_type(
                program, arena, returned, frame->expected)) {
            decline = "a typed result is outside its range's type";
            goto declined;
        }
        if (frame->witness_slot != UINT32_MAX) {
            arena_reset(&program->witness,
                        program->witness_marks[frame->witness_slot]);
            program->witness_mark_len = frame->witness_slot;
        }
        program->slot_len = frame->base;
        if (--program->code_frame_len == 0u) {
            result = returned;
            goto finished;
        }
        frame = &program->code_frames[program->code_frame_len - 1u];
        registers = &program->slots[frame->base];
        registers[program->code[frame->pc - 1u].destination] = returned;
        if (--poll_countdown == 0u) {
            poll_countdown = PREPARED_PURE_CODE_POLL_CALLS;
            program->interpreted_turns += polled_turns;
            polled_turns = PREPARED_PURE_CODE_POLL_CALLS;
            if (!prepared_pure_code_safe_point(
                    program, arena, true, nursery_budget_bytes,
                    gc_anchor, &gc_trigger_bytes, interrupt_poll,
                    interrupt_context, cursor)) {
                if (outcome)
                    *outcome = cetta_call_interrupted();
                if (cursor) {
                    (void)prepared_pure_answer_cursor_handoff(cursor,
                        CETTA_PREPARED_PURE_HANDOFF_INTERRUPT);
                    goto residual;
                }
                decline = "execution interrupted";
                goto declined;
            }
        }
    }
finished:
    program->code_frame_len = 0u;
    /* Values in the run keep no typing, their code knowing their types; the
     * answer, which a check outside may read, keeps the typing of the build
     * that made it. */
    if (result && result == program->built_last)
        space_type_stamps_record_type(program->space, arena, result,
                                      program->built_last_type);
    program->built_last = NULL;
    if (!result ||
        !prepared_pure_memo_complete_deferred(program, result))
        return prepared_pure_runtime_decline(
            program, "code did not produce one value", NULL);
    if (!step && prepared_pure_result_has_escaping_suspension(program, result))
        return prepared_pure_runtime_decline(
            program, "call-by-need result requires a virtual suspension",
            NULL);
    bool loan_inputs = program->memo_len == 0u;
    prepared_pure_memo_clear(program);
    /* Without a collection, values live in the cursor, its borrowed entry,
     * or its retained immutable program. Only collection survivors need to
     * cross out of the program's reusable invocation storage here. */
    if (cursor && program->gc_survivor_ready) {
        AtomDeepCopySession *copy = atom_deep_copy_session_new(arena);
        uint32_t loan_arenas[64];
        if (copy && loan_inputs) {
            size_t loan_count = prepared_pure_gc_input_arenas(cursor, arena,
                &program->gc_survivor, loan_arenas,
                sizeof(loan_arenas) / sizeof(*loan_arenas));
            (void)atom_deep_copy_session_loan_arenas(copy, loan_arenas, loan_count);
        }
        Atom *owned = copy ? atom_deep_copy_session_copy(copy, result) : NULL;
        atom_deep_copy_session_free(copy);
        if (!owned) {
            (void)prepared_pure_answer_cursor_handoff(cursor, CETTA_PREPARED_PURE_HANDOFF_LIMIT);
            return false;
        }
        result = owned;
    }
    *result_out = result;
    return true;
declined:
    if (cursor && cursor->native_started && active_code && decline_node &&
        decline_node->atom && decline_node->atom->kind == ATOM_SYMBOL &&
        active_code->operand_count <= 64u &&
        (active_code->kind == PREPARED_PURE_CODE_REGISTER ||
         active_code->kind == PREPARED_PURE_CODE_INTRINSIC ||
         active_code->kind == PREPARED_PURE_CODE_OBSERVE)) {
        Atom *arguments[64];
        const uint32_t *operands = &program->code_operands[active_code->first_operand];
        for (uint32_t i = 0u; i < active_code->operand_count; i++)
            arguments[i] = prepared_pure_code_value(program, registers, operands[i]);
        CettaCallOutcome outcome = {0};
        bool entered = false;
        Atom *unused = NULL;
        (void)prepared_pure_native_invoke(cursor, decline_node->atom,
            arguments, active_code->operand_count, false, &outcome, &entered, &unused);
        if (cursor->handoff == CETTA_PREPARED_PURE_HANDOFF_NONE)
            prepared_pure_code_retain(cursor, continuation, decline_node->atom,
                arguments, active_code->operand_count, outcome, false);
        goto residual;
    }
    if (cursor)
        (void)prepared_pure_answer_cursor_handoff(cursor,
            CETTA_PREPARED_PURE_HANDOFF_UNSUPPORTED);
    program->code_frame_len = 0u;
    return prepared_pure_runtime_decline(program, decline, decline_node);
empty:
    if (outcome)
        *outcome = cetta_call_failure();
residual:
    program->code_frame_len = 0u;
    return false;
}

/* Compile the same worker for the two admitted ownership contracts. The
 * ordinary realization carries no native cursor checks in its hot loop. */

static bool PREPARED_PURE_HOT prepared_pure_run_code_from(
    CettaPreparedPureProgram *program, Arena *arena, uint32_t first_code,
    uint32_t register_count, bool step, size_t nursery_budget_bytes,
    CettaPreparedPureInterruptPollFn interrupt_poll,
    void *interrupt_context, Atom **result_out, CettaCallOutcome *outcome) {
    return prepared_pure_run_code_worker(program, arena, first_code, register_count,
        step, nursery_budget_bytes, interrupt_poll, interrupt_context, result_out,
        NULL, NULL, outcome);
}

static bool PREPARED_PURE_HOT PREPARED_PURE_NOINLINE prepared_pure_run_owned_code_from(
    CettaPreparedPureProgram *program, Arena *arena, uint32_t first_code,
    uint32_t register_count, bool step, size_t nursery_budget_bytes,
    CettaPreparedPureInterruptPollFn interrupt_poll,
    void *interrupt_context, Atom **result_out,
    CettaPreparedPureAnswerCursor *cursor,
    const PreparedPureContinuation *continuation) {
    if (!cursor)
        return false;
    return prepared_pure_run_code_worker(program, arena, first_code, register_count,
        step, nursery_budget_bytes, interrupt_poll, interrupt_context, result_out,
        cursor, continuation, NULL);
}

/* ---- the native image (prepared_pure_native.h) ----------------------------
 * The register code of a program over exact integers and truth values, whose
 * heads carry no typing, folds or return checks, and whose calls enter their
 * heads by literal and variable patterns and scalar guards, as a view the
 * native lowering compiles; anything else is refused. */

/* CETTA_PREPARED_PURE_NATIVE=0 leaves every program to the register code:
 * the reference the native image is compared against. */
typedef enum {
    PREPARED_PURE_NATIVE_OFF = 0,
    PREPARED_PURE_NATIVE_BY_WORK,
    PREPARED_PURE_NATIVE_EAGER,
} PreparedPureNativeTier;

/* CETTA_PREPARED_PURE_NATIVE: 0 never compiles, eager compiles at a
 * program's first run, and otherwise a program is compiled by its work. */
static PreparedPureNativeTier prepared_pure_native_tier(void) {
    static _Thread_local int tier = -1;
    if (tier < 0) {
        const char *setting = getenv("CETTA_PREPARED_PURE_NATIVE");
        tier = setting && strcmp(setting, "0") == 0 ? PREPARED_PURE_NATIVE_OFF
             : setting && strcmp(setting, "eager") == 0 ? PREPARED_PURE_NATIVE_EAGER
             : PREPARED_PURE_NATIVE_BY_WORK;
    }
    return (PreparedPureNativeTier)tier;
}

static bool prepared_pure_native_enabled(void) {
    return prepared_pure_native_tier() != PREPARED_PURE_NATIVE_OFF;
}

/* Whether this dialect's constructors build plain expressions, as the
 * native heap holds them (HE and Prime; PeTTa's build cons cells). */
static bool prepared_pure_native_terms(const CettaPreparedPureProgram *program) {
    return program->construct_value == atom_expr;
}

/* A memo from keys (atoms copied in, records copied out) to what they
 * became, so a shared subterm is copied once. */
typedef struct {
    uint64_t *keys;
    uint64_t *values;
    size_t cap, len;
} PreparedPureNativeMemo;

static size_t prepared_pure_native_memo_home(const PreparedPureNativeMemo *memo,
                                             uint64_t key) {
    size_t j = (size_t)(key * UINT64_C(0x9E3779B97F4A7C15)) & (memo->cap - 1u);
    while (memo->keys[j] && memo->keys[j] != key)
        j = (j + 1u) & (memo->cap - 1u);
    return j;
}

static bool prepared_pure_native_memo_find(const PreparedPureNativeMemo *memo,
                                           uint64_t key, uint64_t *value) {
    if (memo->cap == 0u)
        return false;
    size_t j = prepared_pure_native_memo_home(memo, key);
    if (memo->keys[j] != key)
        return false;
    *value = memo->values[j];
    return true;
}

static bool prepared_pure_native_memo_put(PreparedPureNativeMemo *memo,
                                          uint64_t key, uint64_t value) {
    if (memo->len * 2u >= memo->cap) {
        size_t cap = memo->cap ? memo->cap * 2u : 64u;
        PreparedPureNativeMemo grown = {
            .keys = calloc(cap, sizeof(uint64_t)),
            .values = calloc(cap, sizeof(uint64_t)), .cap = cap};
        if (!grown.keys || !grown.values) {
            free(grown.keys);
            free(grown.values);
            return false;
        }
        for (size_t i = 0u; i < memo->cap; i++) {
            if (!memo->keys[i])
                continue;
            size_t j = prepared_pure_native_memo_home(&grown, memo->keys[i]);
            grown.keys[j] = memo->keys[i];
            grown.values[j] = memo->values[i];
            grown.len++;
        }
        free(memo->keys);
        free(memo->values);
        *memo = grown;
    }
    size_t j = prepared_pure_native_memo_home(memo, key);
    if (!memo->keys[j])
        memo->len++;
    memo->keys[j] = key;
    memo->values[j] = value;
    return true;
}

static void prepared_pure_native_memo_free(PreparedPureNativeMemo *memo) {
    free(memo->keys);
    free(memo->values);
}

/* A leaf atom's term word: an integer of 63 bits, a symbol or a truth
 * value. */
static bool prepared_pure_native_leaf_word(const CettaPreparedPureProgram *program,
                                           Atom *atom, uint64_t *word) {
    bool truth = false;
    if (atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_INT)
        return ppn_word_from_int(atom->ground.ival, word);
    if (prepared_pure_read_boolean(program, atom, &truth)) {
        *word = ppn_word_from_bool(truth);
        return true;
    }
    if (atom->kind == ATOM_SYMBOL) {
        *word = ppn_word_from_symbol(atom->sym_id);
        return true;
    }
    return false;
}

/* A ground value of integers, symbols, truth values and expressions as a
 * term word, its expressions placed in `heap`; false for any other atom.
 * Iterative: a list is as deep as it is long. */
static bool prepared_pure_native_copy_in(const CettaPreparedPureProgram *program,
                                         PpnHeap *heap, Atom *value,
                                         uint64_t *word_out) {
    typedef struct { Atom *atom; uint32_t next; size_t base; } Frame;
    Frame *frames = NULL;
    uint64_t *words = NULL;
    size_t frame_len = 0u, frame_cap = 0u, word_len = 0u, word_cap = 0u;
    PreparedPureNativeMemo memo = {0};
    bool ok = false;
    if (value->kind != ATOM_EXPR) {
        ok = prepared_pure_native_leaf_word(program, value, word_out);
        goto done;
    }
#define PPN_PUSH(array, len, cap, item) do {                                  \
        if ((len) == (cap)) {                                                 \
            size_t grown = (cap) ? 2u * (cap) : 64u;                          \
            void *more = realloc((array), grown * sizeof(*(array)));          \
            if (!more) goto done;                                             \
            (array) = more;                                                   \
            (cap) = grown;                                                    \
        }                                                                     \
        (array)[(len)++] = (item);                                            \
    } while (0)
    PPN_PUSH(frames, frame_len, frame_cap, ((Frame){value, 0u, 0u}));
    while (frame_len > 0u) {
        Frame *top = &frames[frame_len - 1u];
        if (top->next < top->atom->expr.len) {
            Atom *child = top->atom->expr.elems[top->next++];
            uint64_t word = 0u;
            if (child->kind != ATOM_EXPR) {
                if (!prepared_pure_native_leaf_word(program, child, &word))
                    goto done;
                PPN_PUSH(words, word_len, word_cap, word);
                continue;
            }
            if (prepared_pure_native_memo_find(&memo, (uint64_t)(uintptr_t)child, &word)) {
                PPN_PUSH(words, word_len, word_cap, word);
                continue;
            }
            PPN_PUSH(frames, frame_len, frame_cap, ((Frame){child, 0u, word_len}));
            continue;
        }
        uint64_t word = 0u;
        if (!ppn_heap_expression(heap, (uint32_t)top->atom->expr.len,
                                 words + top->base, &word))
            goto done;
        word_len = top->base;
        Atom *done_atom = top->atom;
        frame_len--;
        if (frame_len == 0u) {
            *word_out = word;
            ok = true;
            goto done;
        }
        if (!prepared_pure_native_memo_put(&memo, (uint64_t)(uintptr_t)done_atom, word))
            goto done;
        PPN_PUSH(words, word_len, word_cap, word);
    }
done:
    free(frames);
    free(words);
    prepared_pure_native_memo_free(&memo);
    return ok;
}

static bool prepared_pure_native_literal(const CettaPreparedPureProgram *program,
                                         Atom *atom, PpnOperand *out) {
    if (atom && atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_INT) {
        *out = (PpnOperand){.literal = true, .literal_type = PPN_TYPE_INT,
                            .value = atom->ground.ival};
        return true;
    }
    if (atom && (prepared_pure_is_true(program, atom) ||
                 prepared_pure_is_false(program, atom))) {
        *out = (PpnOperand){.literal = true, .literal_type = PPN_TYPE_BOOL,
                            .value = prepared_pure_is_true(program, atom)};
        return true;
    }
    if (atom && atom->kind == ATOM_SYMBOL) {
        *out = (PpnOperand){.literal = true, .literal_type = PPN_TYPE_TERM,
                            .value = (int64_t)ppn_word_from_symbol(atom->sym_id)};
        return true;
    }
    return false;
}

/* A code operand: a register, an atomic literal, or (where the dialect's
 * expressions are plain) a literal expression placed among the view's
 * constants. */
static bool prepared_pure_native_operand(const CettaPreparedPureProgram *program,
                                         PpnView *view, bool terms,
                                         uint32_t operand, PpnOperand *out) {
    if ((operand & PREPARED_PURE_CODE_LITERAL) == 0u) {
        *out = (PpnOperand){.reg = operand};
        return true;
    }
    Atom *literal = program->code_literals[operand & ~PREPARED_PURE_CODE_LITERAL];
    if (literal && literal->kind == ATOM_EXPR) {
        uint64_t word = 0u;
        if (!terms || !prepared_pure_native_copy_in(program, &view->constants,
                                                    literal, &word))
            return false;
        *out = (PpnOperand){.literal = true, .literal_type = PPN_TYPE_TERM,
                            .value = (int64_t)word};
        return true;
    }
    return prepared_pure_native_literal(program, literal, out);
}

/* The native operation of a register node: integer arithmetic and orders,
 * or the atom equality of two values, which every dialect but PeTTa and
 * Prime also checks by type. */
static bool prepared_pure_native_op(const PreparedPureNode *node, uint8_t *op) {
    CettaGsltRegisterOperandDiscipline discipline;
    if (node->undefined_type_operands)
        return false;
    switch (node->instruction) {
    case CETTA_GSLT_REGISTER_INSTRUCTION_ATOM_EQUAL:
        *op = eval_current_language_id &&
                (eval_current_language_id() == CETTA_LANGUAGE_PETTA ||
                 eval_current_language_id() == CETTA_LANGUAGE_PRIME)
            ? PPN_SAME : PPN_SAME_TYPED;
        return node->result_kind == CETTA_GSLT_REGISTER_RESULT_BOOLEAN;
    case CETTA_GSLT_REGISTER_INSTRUCTION_INTEGER_ADD: *op = PPN_ADD; break;
    case CETTA_GSLT_REGISTER_INSTRUCTION_INTEGER_SUBTRACT: *op = PPN_SUB; break;
    case CETTA_GSLT_REGISTER_INSTRUCTION_INTEGER_MULTIPLY: *op = PPN_MUL; break;
    case CETTA_GSLT_REGISTER_INSTRUCTION_INTEGER_REMAINDER: *op = PPN_REM; break;
    case CETTA_GSLT_REGISTER_INSTRUCTION_INTEGER_FLOOR_MODULO: *op = PPN_FMOD; break;
    case CETTA_GSLT_REGISTER_INSTRUCTION_INTEGER_EQUAL: *op = PPN_EQ; break;
    case CETTA_GSLT_REGISTER_INSTRUCTION_INTEGER_LESS: *op = PPN_LT; break;
    case CETTA_GSLT_REGISTER_INSTRUCTION_INTEGER_GREATER: *op = PPN_GT; break;
    case CETTA_GSLT_REGISTER_INSTRUCTION_INTEGER_LESS_EQUAL: *op = PPN_LE; break;
    case CETTA_GSLT_REGISTER_INSTRUCTION_INTEGER_GREATER_EQUAL: *op = PPN_GE; break;
    default:
        return false;
    }
    if (!cetta_gslt_register_operand_discipline(node->instruction, &discipline) ||
        discipline != CETTA_GSLT_REGISTER_OPERANDS_EXACT_INTEGER_OPERANDS)
        return false;
    return node->result_kind == (*op < PPN_EQ
        ? CETTA_GSLT_REGISTER_RESULT_EXACT_INTEGER
        : CETTA_GSLT_REGISTER_RESULT_BOOLEAN);
}

static bool prepared_pure_native_guard_op(SymbolId head, uint8_t *op) {
    if (head == g_builtin_syms.op_lt) *op = PPN_LT;
    else if (head == g_builtin_syms.op_gt) *op = PPN_GT;
    else if (head == g_builtin_syms.op_le) *op = PPN_LE;
    else if (head == g_builtin_syms.op_ge) *op = PPN_GE;
    else if (head == g_builtin_syms.op_eq) *op = PPN_EQ;
    else return false;
    return true;
}

static bool prepared_pure_native_push_op(PpnView *view, size_t cap, PpnMatchOp op) {
    if (view->match_op_len >= cap)
        return false;
    view->match_ops[view->match_op_len++] = op;
    return true;
}

/* An equation's patterns as a match program over its arguments: its
 * compiled match, or its argument slots bound in order. */
static bool prepared_pure_native_equation_ops(
    const CettaPreparedPureProgram *program, const PreparedPureEquation *equation,
    PpnView *view, size_t cap, bool terms) {
    if (equation->variable_arguments) {
        if (equation->repeated_variables)
            return false;
        for (uint32_t i = 0u; i < equation->arity; i++)
            if (!prepared_pure_native_push_op(view, cap, (PpnMatchOp){
                    .kind = PPN_MATCH_BIND, .source = i,
                    .operand = program->argument_slots[
                        equation->first_argument_slot + i]}))
                return false;
        return true;
    }
    if (!equation->compiled_match ||
        equation->match_register_count > PPN_MATCH_REGISTERS)
        return false;
    for (uint32_t k = 0u; k < equation->match_op_count; k++) {
        const PreparedPureMatchOp *op =
            &program->match_ops[equation->first_match_op + k];
        PpnMatchOp out = {.source = op->source, .operand = op->operand,
                          .length = op->length};
        switch ((PreparedPureMatchOpKind)op->kind) {
        case PREPARED_PURE_MATCH_OP_BIND: out.kind = PPN_MATCH_BIND; break;
        case PREPARED_PURE_MATCH_OP_SAME: out.kind = PPN_MATCH_SAME; break;
        case PREPARED_PURE_MATCH_OP_ATOM:
            out.kind = PPN_MATCH_ATOM;
            if (!prepared_pure_native_literal(program, op->literal, &out.literal))
                return false;
            break;
        case PREPARED_PURE_MATCH_OP_EXPR:
            if (!terms || op->operand + op->length > PPN_MATCH_REGISTERS)
                return false;
            out.kind = PPN_MATCH_EXPR;
            break;
        default:
            return false;
        }
        if (out.source >= PPN_MATCH_REGISTERS ||
            !prepared_pure_native_push_op(view, cap, out))
            return false;
    }
    return true;
}

/* A first-order let pattern as a match program over register 0, the value
 * it meets: its variables bind their slots (a prebound or repeated one
 * compares), its atoms compare, its expressions load their elements. */
static bool prepared_pure_native_pattern_ops(
    const CettaPreparedPureProgram *program, const PreparedPureBindPattern *pattern,
    PpnView *view, size_t cap, bool terms) {
    if (!pattern->pattern || pattern->destination_evidence ||
        !(pattern->first_order || pattern->fresh_tuple || pattern->flat_fresh_fields))
        return false;
    Atom *queue[PPN_MATCH_REGISTERS];
    bool bound[PPN_MATCH_REGISTERS] = {false};
    uint32_t next = 1u, at = 0u;
    queue[0] = pattern->pattern;
    for (; at < next; at++) {
        Atom *atom = queue[at];
        PpnMatchOp op = {.source = at};
        if (atom->kind == ATOM_VAR) {
            uint32_t v = 0u;
            for (; v < pattern->var_count; v++)
                if (var_id_eq(program->bind_vars[pattern->first_var + v].var, atom->var_id))
                    break;
            if (v == pattern->var_count || v >= PPN_MATCH_REGISTERS)
                return false;
            const PreparedPureBindVar *var = &program->bind_vars[pattern->first_var + v];
            op.kind = var->prebound || bound[v] ? PPN_MATCH_SAME : PPN_MATCH_BIND;
            op.operand = var->slot;
            bound[v] = true;
        } else if (atom->kind == ATOM_EXPR) {
            if (!terms || next + atom->expr.len > PPN_MATCH_REGISTERS)
                return false;
            op.kind = PPN_MATCH_EXPR;
            op.operand = next;
            op.length = atom->expr.len;
            for (uint32_t k = 0u; k < atom->expr.len; k++)
                queue[next++] = atom->expr.elems[k];
        } else {
            op.kind = PPN_MATCH_ATOM;
            if (!prepared_pure_native_literal(program, atom, &op.literal))
                return false;
        }
        if (!prepared_pure_native_push_op(view, cap, op))
            return false;
    }
    return true;
}

/* The native view of a program's register code, or false where some part
 * of it is outside the fragment. */
/* What part of a code instruction the native view could not take. */
static const char *prepared_pure_native_code_reason(uint8_t kind) {
    switch (kind) {
    case PREPARED_PURE_CODE_MOVE: return "a move of an unrepresented literal";
    case PREPARED_PURE_CODE_REGISTER:
    case PREPARED_PURE_CODE_BRANCH_REGISTER: return "a register operation";
    case PREPARED_PURE_CODE_BUILD:
    case PREPARED_PURE_CODE_BUILD_EXPRESSION: return "a build";
    case PREPARED_PURE_CODE_MATCH:
    case PREPARED_PURE_CODE_MATCH_ELSE: return "a let pattern";
    case PREPARED_PURE_CODE_CALL:
    case PREPARED_PURE_CODE_TAIL_CALL: return "a call";
    case PREPARED_PURE_CODE_SCALAR_TREE: return "a floating-point tree";
    case PREPARED_PURE_CODE_INTRINSIC: return "an intrinsic";
    case PREPARED_PURE_CODE_OBSERVE: return "an observation";
    case PREPARED_PURE_CODE_DECONS_MATCH: return "a decons-atom match";
    default: return "an instruction";
    }
}

static bool prepared_pure_native_view(CettaPreparedPureProgram *program,
                                      PpnView *view, const char **why) {
#define PPN_REFUSE(reason) do { *why = (reason); return false; } while (0)
    if (!program->code_ready || program->answer_producer ||
        program->head_len == 0u || program->code_len > UINT32_MAX / 2u ||
        program->entry_argument_count > 16u)
        PPN_REFUSE("not a single-answer program of register code");
    bool terms = prepared_pure_native_terms(program);
    size_t op_cap = program->match_op_len + program->equation_len * 16u +
                    program->code_len * PPN_MATCH_REGISTERS + 1u;
    view->code = calloc(program->code_len, sizeof(*view->code));
    view->args = calloc(program->code_operand_len + 1u, sizeof(*view->args));
    view->equations = calloc(program->equation_len + 1u, sizeof(*view->equations));
    view->heads = calloc(program->head_len, sizeof(*view->heads));
    view->match_ops = calloc(op_cap, sizeof(*view->match_ops));
    program->native_guard_heads =
        calloc(program->equation_len + 1u, sizeof(*program->native_guard_heads));
    if (!view->code || !view->args || !view->equations || !view->heads ||
        !view->match_ops || !program->native_guard_heads)
        PPN_REFUSE("out of memory");
    for (size_t h = 0u; h < program->head_len; h++) {
        const PreparedPureHead *head = &program->heads[h];
        /* A recognized fold is the register code's faster reading of its
         * two equations, which the native code runs as they are. */
        if (!head->compiled || head->he_structural || head->self_trusted ||
            head->equation_count == 0u)
            PPN_REFUSE("a head whose equations check structure");
        PpnHead *out = &view->heads[h];
        *out = (PpnHead){
            .arity = program->equations[head->first_equation].arity,
            .first_equation = head->first_equation,
            .equation_count = head->equation_count,
        };
        /* A typed head's value classes, which the native code checks where
         * the register code does: each argument on entry, and the range
         * where some body does not show it. */
        if (!head->typed)
            continue;
        if (head->typed_arity != out->arity || out->arity > PPN_MAX_ARITY)
            PPN_REFUSE("a typed head called at another arity");
        const uint8_t *classes = &program->value_classes[head->first_value_class];
        for (uint32_t i = 0u; head->checks_arguments && i < out->arity; i++) {
            switch (classes[i]) {
            case PREPARED_PURE_VALUE_UNDEFINED: break;
            case PREPARED_PURE_VALUE_NUMBER: out->classes[i] = PPN_CLASS_NUMBER; break;
            case PREPARED_PURE_VALUE_BOOL: out->classes[i] = PPN_CLASS_BOOL; break;
            case PREPARED_PURE_VALUE_PARAMETER: out->classes[i] = PPN_CLASS_KNOWN; break;
            default: PPN_REFUSE("a typed head with a String or structural parameter");
            }
        }
        if (head->checks_return) {
            switch (head->range_class) {
            case PREPARED_PURE_VALUE_UNDEFINED: break;
            case PREPARED_PURE_VALUE_NUMBER: out->range = PPN_CLASS_NUMBER; break;
            case PREPARED_PURE_VALUE_BOOL: out->range = PPN_CLASS_BOOL; break;
            case PREPARED_PURE_VALUE_PARAMETER:
                out->range_from_parameter = true;
                out->range_parameter = head->range_parameter;
                break;
            default: PPN_REFUSE("a typed head with a String or structural range");
            }
        }
    }
    view->head_len = program->head_len;
    for (size_t e = 0u; e < program->equation_len; e++) {
        const PreparedPureEquation *equation = &program->equations[e];
        Atom *lhs = equation->lhs;
        if (!lhs || lhs->kind != ATOM_EXPR || lhs->expr.len != equation->arity + 1u)
            PPN_REFUSE("an equation without an expression head");
        PpnEquation *out = &view->equations[e];
        *out = (PpnEquation){
            .arity = equation->arity,
            .first_op = (uint32_t)view->match_op_len,
            .first_code = equation->body.first_code,
            .registers = equation->body.register_count,
        };
        if (!prepared_pure_native_equation_ops(program, equation, view, op_cap, terms))
            PPN_REFUSE("an equation's patterns");
        out->op_count = (uint32_t)(view->match_op_len - out->first_op);
        if (equation->scalar_guard != PREPARED_PURE_NO_SCALAR_GUARD) {
            if (equation->scalar_guard >= program->scalar_guard_len)
                PPN_REFUSE("a scalar guard");
            const PreparedPureScalarGuard *guard =
                &program->scalar_guards[equation->scalar_guard];
            if (!guard->head || guard->head->kind != ATOM_SYMBOL ||
                guard->argument_count != 2u ||
                !prepared_pure_native_guard_op(guard->head->sym_id, &out->guard_op))
                PPN_REFUSE("a scalar guard");
            PpnOperand *operands[2] = {&out->guard_a, &out->guard_b};
            for (uint32_t i = 0u; i < 2u; i++) {
                const PreparedPureScalarGuardArgument *argument =
                    &program->scalar_guard_arguments[guard->first_argument + i];
                if (argument->from_slot)
                    *operands[i] = (PpnOperand){.reg = argument->slot};
                else if (!prepared_pure_native_literal(program, argument->literal,
                                                       operands[i]) ||
                         operands[i]->literal_type != PPN_TYPE_INT)
                    PPN_REFUSE("a scalar guard");
            }
            out->guarded = true;
            out->guard_truth = guard->expected_truth;
            program->native_guard_heads[program->native_guard_head_len++] = guard->head;
        }
    }
    view->equation_len = program->equation_len;
    for (size_t c = 0u; c < program->code_len; c++) {
        const PreparedPureCode *code = &program->code[c];
        const uint32_t *operands = &program->code_operands[code->first_operand];
        PpnCode *out = &view->code[c];
        *out = (PpnCode){.dst = code->destination, .target = code->target,
                         .returns = code->returns};
        switch (code->kind) {
        case PREPARED_PURE_CODE_MOVE:
            out->kind = PPN_MOVE;
            if (!prepared_pure_native_operand(program, view, terms, operands[0], &out->a))
                PPN_REFUSE(prepared_pure_native_code_reason(code->kind));
            break;
        case PREPARED_PURE_CODE_REGISTER:
        case PREPARED_PURE_CODE_BRANCH_REGISTER:
            out->kind = code->kind == PREPARED_PURE_CODE_REGISTER
                ? PPN_BINARY : PPN_BRANCH_BINARY;
            if (code->operand_count != 2u ||
                !prepared_pure_native_op(&program->nodes[code->auxiliary], &out->op) ||
                !prepared_pure_native_operand(program, view, terms, operands[0], &out->a) ||
                !prepared_pure_native_operand(program, view, terms, operands[1], &out->b))
                PPN_REFUSE(prepared_pure_native_code_reason(code->kind));
            break;
        case PREPARED_PURE_CODE_BUILD:
        case PREPARED_PURE_CODE_BUILD_EXPRESSION: {
            /* An expression of the operands: what the dialect's constructor
             * builds as one, or held syntax as written. */
            if (code->kind == PREPARED_PURE_CODE_BUILD) {
                const PreparedPureNode *node = &program->nodes[code->auxiliary];
                if (node->kind != PREPARED_PURE_BUILD ||
                    node->auxiliary == PREPARED_PURE_BUILD_DATA_HEAD ||
                    (node->auxiliary != PREPARED_PURE_BUILD_SYNTAX && !terms))
                    PPN_REFUSE(prepared_pure_native_code_reason(code->kind));
            } else if (!terms) {
                PPN_REFUSE(prepared_pure_native_code_reason(code->kind));
            }
            out->kind = PPN_BUILD;
            out->first_arg = (uint32_t)view->arg_len;
            out->argc = code->operand_count;
            for (uint32_t i = 0u; i < code->operand_count; i++)
                if (!prepared_pure_native_operand(program, view, terms, operands[i],
                                                  &view->args[view->arg_len++]))
                    PPN_REFUSE(prepared_pure_native_code_reason(code->kind));
            break;
        }
        case PREPARED_PURE_CODE_MATCH:
        case PREPARED_PURE_CODE_MATCH_ELSE:
            out->kind = PPN_MATCH;
            out->target = code->kind == PREPARED_PURE_CODE_MATCH_ELSE
                ? code->target : PPN_NO_TARGET;
            out->first_op = (uint32_t)view->match_op_len;
            if (code->auxiliary >= program->bind_pattern_len ||
                !prepared_pure_native_operand(program, view, terms, operands[0], &out->a) ||
                !prepared_pure_native_pattern_ops(
                    program, &program->bind_patterns[code->auxiliary], view,
                    op_cap, terms))
                PPN_REFUSE(prepared_pure_native_code_reason(code->kind));
            out->op_count = (uint32_t)(view->match_op_len - out->first_op);
            break;
        case PREPARED_PURE_CODE_BRANCH:
            out->kind = PPN_BRANCH;
            if (!prepared_pure_native_operand(program, view, terms, operands[0], &out->a))
                PPN_REFUSE(prepared_pure_native_code_reason(code->kind));
            break;
        case PREPARED_PURE_CODE_JUMP:
            out->kind = PPN_JUMP;
            break;
        case PREPARED_PURE_CODE_CALL:
        case PREPARED_PURE_CODE_TAIL_CALL:
            out->kind = code->kind == PREPARED_PURE_CODE_CALL ? PPN_CALL : PPN_TAIL_CALL;
            if (code->auxiliary >= program->head_len ||
                code->operand_count != view->heads[code->auxiliary].arity)
                PPN_REFUSE(prepared_pure_native_code_reason(code->kind));
            out->callee = code->auxiliary;
            out->first_arg = (uint32_t)view->arg_len;
            out->argc = code->operand_count;
            for (uint32_t i = 0u; i < code->operand_count; i++)
                if (!prepared_pure_native_operand(program, view, terms, operands[i],
                                                  &view->args[view->arg_len++]))
                    PPN_REFUSE(prepared_pure_native_code_reason(code->kind));
            break;
        case PREPARED_PURE_CODE_RETURN:
            out->kind = PPN_RETURN;
            if (!prepared_pure_native_operand(program, view, terms, operands[0], &out->a))
                PPN_REFUSE(prepared_pure_native_code_reason(code->kind));
            break;
        case PREPARED_PURE_CODE_FAIL:
            out->kind = PPN_FAIL;
            break;
        case PREPARED_PURE_CODE_DECLINE:
            out->kind = PPN_DECLINE;
            break;
        default:
            PPN_REFUSE(prepared_pure_native_code_reason(code->kind));
        }
    }
    view->code_len = program->code_len;
    view->root_code = program->body.first_code;
    view->root_registers = program->body.register_count;
    view->root_argument_base = program->body.local_count;
    view->root_arguments = (uint32_t)program->entry_argument_count;
    /* The entry arguments' types, as this invocation's arguments have them:
     * integers, or terms. */
    for (size_t i = 0u; i < program->entry_argument_count; i++) {
        Atom *argument = program->entry_arguments[i];
        view->root_argument_types[i] =
            argument && argument->kind == ATOM_GROUNDED &&
                    argument->ground.gkind == GV_INT
                ? PPN_TYPE_INT : PPN_TYPE_TERM;
    }
    return true;
#undef PPN_REFUSE
}

static void prepared_pure_native_prepare(CettaPreparedPureProgram *program) {
    program->native_tried = true;
    PpnView view = {0};
    char why[160] = {0};
    const char *refused = NULL;
    if (prepared_pure_native_view(program, &view, &refused))
        program->native = ppn_compile(&view, why, sizeof why);
    else
        snprintf(why, sizeof why, "outside the native fragment: %s", refused);
    if (prepared_pure_debug_enabled())
        fprintf(stderr, "prepared-pure native: %s\n",
                program->native ? "register code lowered to native code" : why);
    free(view.code);
    free(view.args);
    ppn_heap_free(&view.constants);
    free(view.match_ops);
    free(view.equations);
    free(view.heads);
}

typedef enum {
    PREPARED_PURE_NATIVE_NOT_RUN = 0,
    PREPARED_PURE_NATIVE_ANSWERED,
    PREPARED_PURE_NATIVE_EMPTY,
    PREPARED_PURE_NATIVE_INTERRUPTED,
} PreparedPureNativeOutcome;

/* A term word as an atom, a shared record built once. */
static Atom *prepared_pure_native_copy_out(const CettaPreparedPureProgram *program,
                                           const PpnHeap *heap, Arena *arena,
                                           uint64_t word) {
    if (ppn_word_is_int(word))
        return atom_int(arena, ppn_word_int(word));
    if (ppn_word_is_symbol(word))
        return atom_symbol_id(arena, ppn_word_symbol(word));
    if (ppn_word_is_bool(word))
        return prepared_pure_boolean_atom(program, arena, ppn_word_bool(word));
    typedef struct { uint64_t word; uint32_t next; size_t base; } Frame;
    Frame *frames = NULL;
    Atom **atoms = NULL;
    size_t frame_len = 0u, frame_cap = 0u, atom_len = 0u, atom_cap = 0u;
    PreparedPureNativeMemo memo = {0};
    Atom *result = NULL;
    PPN_PUSH(frames, frame_len, frame_cap, ((Frame){word, 0u, 0u}));
    while (frame_len > 0u) {
        Frame *top = &frames[frame_len - 1u];
        uint32_t len = 0u;
        const uint64_t *elements = NULL;
        if (!ppn_heap_read(heap, top->word, &len, &elements))
            goto done;
        if (top->next < len) {
            uint64_t child = elements[top->next++];
            Atom *atom = NULL;
            if (ppn_word_is_expression(child)) {
                uint64_t built = 0u;
                if (!prepared_pure_native_memo_find(&memo, child, &built)) {
                    PPN_PUSH(frames, frame_len, frame_cap, ((Frame){child, 0u, atom_len}));
                    continue;
                }
                atom = (Atom *)(uintptr_t)built;
            } else {
                atom = prepared_pure_native_copy_out(program, heap, arena, child);
            }
            if (!atom)
                goto done;
            PPN_PUSH(atoms, atom_len, atom_cap, atom);
            continue;
        }
        Atom *built = atom_expr(arena, atoms + top->base, len);
        if (!built)
            goto done;
        atom_len = top->base;
        uint64_t done_word = top->word;
        frame_len--;
        if (frame_len == 0u) {
            result = built;
            goto done;
        }
        if (!prepared_pure_native_memo_put(&memo, done_word, (uint64_t)(uintptr_t)built))
            goto done;
        PPN_PUSH(atoms, atom_len, atom_cap, built);
    }
done:
    free(frames);
    free(atoms);
    prepared_pure_native_memo_free(&memo);
    return result;
#undef PPN_PUSH
}

/* The root on native code, where the program has an image and the entry
 * arguments fit its types; NOT_RUN leaves it to the register code. */
static PreparedPureNativeOutcome prepared_pure_run_native(
    CettaPreparedPureProgram *program, Arena *arena,
    CettaPreparedPureInterruptPollFn interrupt_poll, void *interrupt_context,
    Atom **result_out) {
    if (!prepared_pure_native_enabled())
        return PREPARED_PURE_NATIVE_NOT_RUN;
    if (!program->native_tried) {
        /* Compiled once its register code has spent what a compile costs. */
        if (prepared_pure_native_tier() == PREPARED_PURE_NATIVE_BY_WORK &&
            program->interpreted_turns < PREPARED_PURE_NATIVE_TIER_TURNS)
            return PREPARED_PURE_NATIVE_NOT_RUN;
        prepared_pure_native_prepare(program);
    }
    if (!program->native || program->entry_argument_count > 16u)
        return PREPARED_PURE_NATIVE_NOT_RUN;
    /* A guard's comparison stays the dialect's where one owns its head. */
    if (program->native_guard_head_len > 0u) {
        Atom *zero = atom_int(arena, 0);
        Atom *pair[2] = {zero, zero};
        bool truth = false;
        for (size_t i = 0u; i < program->native_guard_head_len; i++)
            if (!zero || !grounded_try_plain_scalar_truth(
                    program->native_guard_heads[i], pair, 2u, &truth))
                return PREPARED_PURE_NATIVE_NOT_RUN;
    }
    /* Prime's arguments may be suspensions the register code forces as it
     * meets them: there only words enter. */
    bool expressions_enter = !(eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_PRIME);
    PpnHeap *heap = ppn_begin(program->native);
    uint64_t arguments[16];
    for (size_t i = 0u; i < program->entry_argument_count; i++) {
        Atom *argument = program->entry_arguments[i];
        if (!argument)
            return PREPARED_PURE_NATIVE_NOT_RUN;
        if (ppn_argument_type(program->native, (uint32_t)i) == PPN_TYPE_INT) {
            if (argument->kind != ATOM_GROUNDED || argument->ground.gkind != GV_INT)
                return PREPARED_PURE_NATIVE_NOT_RUN;
            arguments[i] = (uint64_t)argument->ground.ival;
        } else if ((argument->kind == ATOM_EXPR && !expressions_enter) ||
                   !prepared_pure_native_copy_in(program, heap, argument,
                                                 &arguments[i])) {
            return PREPARED_PURE_NATIVE_NOT_RUN;
        }
    }
    uint64_t value = 0u;
    PpnType type = PPN_TYPE_UNKNOWN;
    switch (ppn_run(program->native, arguments,
                    (uint32_t)program->entry_argument_count, interrupt_poll,
                    interrupt_context, &value, &type)) {
    case PPN_RUN_ANSWER:
        *result_out = type == PPN_TYPE_BOOL
            ? prepared_pure_boolean_atom(program, arena, value != 0u)
            : type == PPN_TYPE_INT
                ? atom_int(arena, (int64_t)value)
                : prepared_pure_native_copy_out(program, heap, arena, value);
        return *result_out ? PREPARED_PURE_NATIVE_ANSWERED
                           : PREPARED_PURE_NATIVE_NOT_RUN;
    case PPN_RUN_EMPTY:
        return PREPARED_PURE_NATIVE_EMPTY;
    case PPN_RUN_INTERRUPTED:
        return PREPARED_PURE_NATIVE_INTERRUPTED;
    default:
        if (prepared_pure_debug_enabled())
            fprintf(stderr, "prepared-pure native: run declined: %s\n",
                    ppn_declined(program->native));
        return PREPARED_PURE_NATIVE_NOT_RUN;
    }
}

/* Run the root of a program that answers once: its locals cleared, then
 * the invocation's entry arguments. */
static bool prepared_pure_run_code(
    CettaPreparedPureProgram *program, Arena *arena,
    size_t nursery_budget_bytes,
    CettaPreparedPureInterruptPollFn interrupt_poll,
    void *interrupt_context, Atom **result_out, CettaCallOutcome *outcome) {
    uint32_t root_registers = program->body.register_count;
    if (!prepared_pure_reserve(
            (void **)&program->slots, sizeof(*program->slots),
            &program->slot_cap, root_registers ? root_registers : 1u))
        return prepared_pure_runtime_decline(
            program, "cannot allocate root registers", NULL);
    bool may_tier_up = !program->native_tried &&
        prepared_pure_native_tier() == PREPARED_PURE_NATIVE_BY_WORK;
    ArenaMark start = may_tier_up ? arena_mark(arena) : (ArenaMark){0};
    for (int attempt = 0; attempt < 2; attempt++) {
        if (root_registers > 0u)
            memset(program->slots, 0, sizeof(*program->slots) * root_registers);
        for (size_t i = 0u; i < program->entry_argument_count; i++) {
            if (!program->entry_arguments[i])
                return prepared_pure_runtime_decline(
                    program, "missing invocation entry argument", NULL);
            program->slots[program->body.local_count + i] =
                program->entry_arguments[i];
        }
        switch (prepared_pure_run_native(program, arena, interrupt_poll,
                                         interrupt_context, result_out)) {
        case PREPARED_PURE_NATIVE_ANSWERED:
            return true;
        case PREPARED_PURE_NATIVE_EMPTY:
            if (outcome)
                *outcome = cetta_call_failure();
            return false;
        case PREPARED_PURE_NATIVE_INTERRUPTED:
            if (outcome)
                *outcome = cetta_call_interrupted();
            return prepared_pure_runtime_decline(program, "execution interrupted", NULL);
        case PREPARED_PURE_NATIVE_NOT_RUN:
            break;
        }
        /* The first attempt may stop once it has spent a compile's worth of
         * turns; the program has no effects, so it is run again from its
         * entry, natively where it compiles. */
        program->native_tier_up = false;
        program->native_tier_up_allowed = attempt == 0 && may_tier_up;
        bool answered = prepared_pure_run_code_from(
            program, arena, program->body.first_code, root_registers, false,
            nursery_budget_bytes, interrupt_poll, interrupt_context, result_out,
            outcome);
        program->native_tier_up_allowed = false;
        if (answered || !program->native_tier_up)
            return answered;
        program->native_tier_up = false;
        arena_reset(arena, start);
        if (outcome)
            *outcome = (CettaCallOutcome){0};
        if (result_out)
            *result_out = NULL;
    }
    return false;
}

/* `step_node`, when not PREPARED_PURE_RUNTIME_NODE, evaluates that node of an
 * answer producer's step program over the step_slot_count locals already
 * installed at the base of program->slots. */
static bool PREPARED_PURE_HOT prepared_pure_program_execute_internal_run(
    CettaPreparedPureProgram *program, Arena *arena,
    Atom *accumulator, Atom *item, Atom *runtime_expression,
    uint32_t step_node, uint32_t step_slot_count,
    bool closed,
    size_t nursery_budget_bytes,
    CettaPreparedPureInterruptPollFn interrupt_poll,
    void *interrupt_context,
    Atom **result_out, CettaCallOutcome *outcome, bool *native_entered) {
    if (native_entered)
        *native_entered = false;
    if (result_out)
        *result_out = NULL;
    if (outcome)
        *outcome = (CettaCallOutcome){0};
    bool step = step_node != PREPARED_PURE_RUNTIME_NODE;
    if (!program || !arena || !result_out ||
        program->closed_program != closed ||
        (!closed && (!accumulator || !item)) ||
        (!closed && runtime_expression) ||
        (runtime_expression && atom_has_vars(runtime_expression)) ||
        (step && (runtime_expression || !closed ||
                  step_node >= program->node_len ||
                  step_slot_count > program->slot_cap)) ||
        !prepared_pure_program_current_observed(program) ||
        !prepared_pure_reserve(
            (void **)&program->slots, sizeof(*program->slots),
            &program->slot_cap, program->body.local_count))
        return prepared_pure_runtime_decline(
            program, "invalid or stale execution request", NULL);
    if (prepared_pure_he_value_holds_space(accumulator, NULL) ||
        prepared_pure_he_value_holds_space(item, NULL) ||
        prepared_pure_he_value_holds_space(runtime_expression, NULL) ||
        (closed && !prepared_pure_he_entry_arguments_without_space(program)))
        return prepared_pure_runtime_decline(
            program, "a value holds a space, which HE matches by query",
            NULL);
    prepared_pure_gc_discard_survivor(program);
    prepared_pure_memo_clear(program);
    program->frame_len = 0u;
    program->value_len = 0u;
    program->context_len = 0u;
    program->code_frame_len = 0u;
    if (closed && !step && !runtime_expression && program->code_ready &&
        !program->answer_producer)
        return prepared_pure_run_code(
            program, arena, nursery_budget_bytes, interrupt_poll,
            interrupt_context, result_out, outcome);
    if (program->return_checks || program->structural_checks)
        return prepared_pure_runtime_decline(
            program, "the node executor keeps no return checks", NULL);
    if (step) {
        program->slot_len = step_slot_count;
    } else {
        program->slot_len = program->body.local_count;
        if (program->slot_len > 0u)
            memset(program->slots, 0,
                   sizeof(*program->slots) * program->slot_len);
    }
    if (!closed) {
        program->slots[program->accumulator_slot] = accumulator;
        program->slots[program->item_slot] = item;
    }
    bool pushed_root = step
        ? prepared_pure_push_frame(program, step_node, 0u)
        : runtime_expression
        ? prepared_pure_push_runtime_frame(program, runtime_expression)
        : prepared_pure_push_frame(program, program->body.root, 0u);
    if (!pushed_root)
        return prepared_pure_runtime_decline(
            program, "cannot push root frame", NULL);

    bool gc_active = closed && nursery_budget_bytes != 0u;
    ArenaMark gc_anchor = gc_active ? arena_mark(arena) : (ArenaMark){0};
    size_t gc_trigger_bytes = gc_active
        ? prepared_pure_gc_trigger_bytes(
              program, arena, gc_anchor, nursery_budget_bytes)
        : SIZE_MAX;
    uint32_t interrupt_poll_steps = 0u;

    while (program->frame_len > 0u) {
        if (interrupt_poll &&
            (interrupt_poll_steps++ & 255u) == 0u &&
            interrupt_poll(interrupt_context)) {
            if (outcome)
                *outcome = cetta_call_interrupted();
            return prepared_pure_runtime_decline(
                program, "execution interrupted", NULL);
        }
        if (gc_active) {
            size_t gc_current_bytes = prepared_pure_saturating_add(
                arena->live_bytes, arena->external_bytes);
            gc_trigger_bytes = prepared_pure_gc_trigger_bytes(
                program, arena, gc_anchor, nursery_budget_bytes);
            if (gc_current_bytes >= gc_trigger_bytes) {
                prepared_pure_gc_collect(program, arena, gc_anchor, NULL);
                gc_trigger_bytes = prepared_pure_gc_trigger_bytes(
                    program, arena, gc_anchor, nursery_budget_bytes);
            }
        }
        PreparedPureFrame *frame =
            &program->frames[program->frame_len - 1u];
        if (frame->node == PREPARED_PURE_RUNTIME_NODE) {
            Atom *source = program->frame_atoms[program->frame_len - 1u];
            if (!source)
                return prepared_pure_runtime_decline(
                    program, "runtime frame has no expression", NULL);
            if (frame->state == 0u) {
                if (program->source_view.head_admitted && source->kind == ATOM_EXPR &&
                    source->expr.len && source->expr.elems[0]->kind == ATOM_SYMBOL &&
                    !program->source_view.head_admitted(program->source_view.context,
                        program->space, source->expr.elems[0]->sym_id))
                    return prepared_pure_runtime_decline(program,
                        "runtime rule policy requires canonical evaluation", NULL);
                if (source->kind == ATOM_EXPR &&
                    program->expression_view) {
                    CettaPreparedPureExpressionView view = {0};
                    CettaPreparedPureExpressionViewState state =
                        program->expression_view(source, NULL, &view);
                    if (state == CETTA_PREPARED_PURE_EXPRESSION_DATA) {
                        if (!prepared_pure_push_value(program, source))
                            return prepared_pure_runtime_decline(
                                program, "cannot retain runtime data", NULL);
                        program->frame_len--;
                        continue;
                    }
                    if (state ==
                            CETTA_PREPARED_PURE_EXPRESSION_CANONICAL_ONLY ||
                        state == CETTA_PREPARED_PURE_EXPRESSION_ZERO ||
                        state ==
                            CETTA_PREPARED_PURE_EXPRESSION_PROJECT_SINGLE_RESULT ||
                        state == CETTA_PREPARED_PURE_EXPRESSION_SELECT) {
                        return prepared_pure_runtime_decline(
                            program,
                            "dynamic dialect form requires canonical evaluation",
                            NULL);
                    }
                }
                if (!prepared_pure_expression_is_callable(
                        program, source)) {
                    if (!prepared_pure_push_value(program, source))
                        return prepared_pure_runtime_decline(
                            program, "cannot push runtime value", NULL);
                    program->frame_len--;
                    continue;
                }
                if (program->call_mode ==
                        CETTA_GSLT_PURE_CALL_CALL_BY_NEED) {
                    uint32_t memo_index = PREPARED_PURE_NO_MEMO;
                    bool existing = false;
                    if (!prepared_pure_memo_begin(
                            program, source, &memo_index, &existing))
                        return prepared_pure_runtime_decline(
                            program, "cannot allocate thunk update cell",
                            NULL);
                    if (existing) {
                        if (memo_index >= program->memo_len)
                            return prepared_pure_runtime_decline(
                                program, "thunk update cell is invalid",
                                NULL);
                        if (program->memo_states[memo_index] ==
                                PREPARED_PURE_MEMO_VALUE) {
                            Atom *memo_value =
                                program->memo_values[memo_index];
                            if (!memo_value ||
                                !prepared_pure_push_value(
                                    program, memo_value))
                                return prepared_pure_runtime_decline(
                                    program, "memoized thunk has no value",
                                    NULL);
                            cetta_runtime_stats_inc(
                                CETTA_RUNTIME_COUNTER_PREPARED_PURE_CALL_THUNK_MEMO_HIT);
                            program->frame_len--;
                            continue;
                        }
                        cetta_runtime_stats_inc(
                            CETTA_RUNTIME_COUNTER_PREPARED_PURE_CALL_THUNK_BLACKHOLE);
                        return prepared_pure_runtime_decline(
                            program, "recursive thunk blackhole", NULL);
                    }
                    frame->memo_index = memo_index;
                }
                if (source->kind != ATOM_EXPR ||
                    source->expr.len == 0u ||
                    !source->expr.elems[0] ||
                    source->expr.elems[0]->kind != ATOM_SYMBOL)
                    return prepared_pure_runtime_decline(
                        program, "runtime operator is not a symbol", NULL);
                SymbolId head = source->expr.elems[0]->sym_id;
                /* The prepared machine keeps arities in 32 bits; a longer
                 * call stays with the general evaluator. */
                if (source->expr.len - 1u > UINT32_MAX)
                    return prepared_pure_runtime_decline(
                        program, "call arity exceeds the prepared machine", NULL);
                uint32_t arity = (uint32_t)(source->expr.len - 1u);
                CettaGsltFoldControl control;
                if (cetta_gslt_fold_control_program(
                        head, arity, &control, &g_builtin_syms)) {
                    frame->value_base = (uint32_t)program->value_len;
                    if (control == CETTA_GSLT_FOLD_CONTROL_EVALUATE &&
                        arity == 1u) {
                        frame->state = 20u;
                        if (!prepared_pure_push_runtime_frame(
                                program, source->expr.elems[1]))
                            return prepared_pure_runtime_decline(
                                program, "cannot push dynamic evaluation",
                                NULL);
                        continue;
                    }
                    if (control == CETTA_GSLT_FOLD_CONTROL_BRANCH &&
                        arity == 3u) {
                        frame->state = 30u;
                        if (!prepared_pure_push_runtime_frame(
                                program, source->expr.elems[1]))
                            return prepared_pure_runtime_decline(
                                program,
                                "cannot push dynamic branch condition",
                                NULL);
                        continue;
                    }
                    return prepared_pure_runtime_decline(
                        program,
                        "dynamic control lies outside the machine",
                        NULL);
                }
                CettaGsltRegisterResultKind result_kind = {0};
                CettaGsltRegisterInstruction instruction = {0};
                CettaGsltPreparedPureIntrinsicInstruction
                    intrinsic_instruction = {0};
                bool generated_value_program =
                    prepared_pure_register_program(program,
                        head, arity, &result_kind, &instruction);
                if (!generated_value_program) {
                    generated_value_program =
                        cetta_prepared_pure_intrinsic_program(
                            head, arity, &intrinsic_instruction);
                }
                if (generated_value_program) {
                    (void)result_kind;
                    (void)instruction;
                    (void)intrinsic_instruction;
                    frame->value_base = (uint32_t)program->value_len;
                    frame->child_index = 0u;
                    frame->state = 10u;
                    if (arity == 0u)
                        return prepared_pure_runtime_decline(
                            program, "zero-arity generated instruction",
                            NULL);
                    if (!prepared_pure_push_runtime_frame(
                            program, source->expr.elems[1]))
                        return prepared_pure_runtime_decline(
                            program, "cannot push generated argument", NULL);
                    continue;
                }
                uint32_t head_index = 0u;
                /* HE's and PeTTa's typed calls are judged where they
                 * compile, so one computed at run time is left to the
                 * canonical evaluator; another language judges its typed
                 * calls in its own layer (Prime's telescopes among them). */
                CettaLanguageId runtime_language = eval_current_language_id
                    ? eval_current_language_id() : CETTA_LANGUAGE_HE;
                if ((runtime_language == CETTA_LANGUAGE_HE ||
                     runtime_language == CETTA_LANGUAGE_PETTA) &&
                    !space_head_call_untyped(program->space, head, arity))
                    return prepared_pure_runtime_decline(
                        program, "runtime call of a typed head", NULL);
                if (!prepared_pure_runtime_head_index(
                        program, head, &head_index))
                    return prepared_pure_runtime_decline(
                        program, "runtime head is not revision-pinned pure",
                        NULL);
                frame = &program->frames[program->frame_len - 1u];
                frame->runtime_head_index = head_index;
                frame->value_base = (uint32_t)program->value_len;
                for (uint32_t i = 0u; i < arity; i++) {
                    if (!prepared_pure_push_value(
                            program, source->expr.elems[i + 1u]))
                        return prepared_pure_runtime_decline(
                            program, "cannot stage runtime argument", NULL);
                }
                frame->state = 1u;
            }
            frame = &program->frames[program->frame_len - 1u];
            source = program->frame_atoms[program->frame_len - 1u];
            /* Admitted in state 0 within 32 bits. */
            uint32_t arity = (uint32_t)(source->expr.len - 1u);
            if (frame->state == 20u) {
                if (program->value_len !=
                    (size_t)frame->value_base + 1u)
                    return prepared_pure_runtime_decline(
                        program,
                        "dynamic evaluation return invariant failed",
                        NULL);
                if (!prepared_pure_memo_complete(
                        program, frame,
                        program->values[frame->value_base]))
                    return prepared_pure_runtime_decline(
                        program, "cannot update demanded thunk", NULL);
                program->frame_len--;
                continue;
            }
            if (frame->state == 30u) {
                if (program->value_len !=
                    (size_t)frame->value_base + 1u)
                    return prepared_pure_runtime_decline(
                        program,
                        "dynamic branch condition invariant failed",
                        NULL);
                Atom *condition =
                    program->values[--program->value_len];
                CettaExprIndex branch;
                if (prepared_pure_is_true(program, condition))
                    branch = 2u;
                else if (prepared_pure_is_false(program, condition) ||
                         prepared_pure_petta_else_value(condition))
                    branch = 3u;
                else
                    return prepared_pure_runtime_decline(
                        program,
                        "dynamic branch condition is not boolean",
                        NULL);
                frame->state = 31u;
                if (!prepared_pure_push_runtime_frame(
                        program, source->expr.elems[branch]))
                    return prepared_pure_runtime_decline(
                        program, "cannot push dynamic selected branch",
                        NULL);
                continue;
            }
            if (frame->state == 31u) {
                if (program->value_len !=
                    (size_t)frame->value_base + 1u)
                    return prepared_pure_runtime_decline(
                        program,
                        "dynamic selected branch invariant failed",
                        NULL);
                if (!prepared_pure_memo_complete(
                        program, frame,
                        program->values[frame->value_base]))
                    return prepared_pure_runtime_decline(
                        program, "cannot update dynamic branch thunk",
                        NULL);
                program->frame_len--;
                continue;
            }
            if (frame->state == 10u) {
                if (program->value_len !=
                    (size_t)frame->value_base + frame->child_index + 1u)
                    return prepared_pure_runtime_decline(
                        program, "generated argument invariant failed",
                        NULL);
                frame->child_index++;
                if (frame->child_index < arity) {
                    if (!prepared_pure_push_runtime_frame(
                            program,
                            source->expr.elems[frame->child_index + 1u]))
                        return prepared_pure_runtime_decline(
                            program, "cannot push generated argument", NULL);
                    continue;
                }
                CettaGsltRegisterResultKind result_kind = {0};
                CettaGsltRegisterInstruction instruction = {0};
                CettaGsltPreparedPureIntrinsicInstruction
                    intrinsic_instruction = {0};
                Atom *head = source->expr.elems[0];
                bool is_register = prepared_pure_register_program(
                    program, head->sym_id, arity,
                    &result_kind, &instruction);
                bool is_intrinsic = !is_register &&
                    cetta_prepared_pure_intrinsic_program(
                        head->sym_id, arity, &intrinsic_instruction);
                if (!is_register && !is_intrinsic)
                    return prepared_pure_runtime_decline(
                        program, "generated descriptor changed", NULL);
                Atom *result = is_register
                    ? prepared_pure_execute_register(
                          program, arena, instruction, result_kind, 0u,
                          &program->values[frame->value_base], arity)
                    : prepared_pure_execute_intrinsic(
                          program, arena, intrinsic_instruction, head,
                          &program->values[frame->value_base], arity);
                if (!result && is_register)
                    result = prepared_pure_execute_register_intrinsic(
                        program, arena, result_kind, head,
                        &program->values[frame->value_base], arity);
                program->value_len = frame->value_base;
                if (!result || atom_is_error(result) ||
                    !prepared_pure_push_value(program, result))
                    return prepared_pure_runtime_decline(
                        program, "dynamic generated arm declined", NULL);
                if (!prepared_pure_memo_complete(
                        program, frame, result))
                    return prepared_pure_runtime_decline(
                        program, "cannot update demanded thunk", NULL);
                program->frame_len--;
                continue;
            }
            if (!prepared_pure_resume_call(
                    program, arena, frame,
                    frame->runtime_head_index, arity))
                return prepared_pure_runtime_decline(
                    program, "runtime call declined", NULL);
            continue;
        }
        if (frame->node >= program->node_len)
            return prepared_pure_runtime_decline(
                program, "frame references an invalid node", NULL);
        const PreparedPureNode *node = &program->nodes[frame->node];
        if (node->kind == PREPARED_PURE_LITERAL) {
            if (!prepared_pure_push_value(program, node->atom))
                return prepared_pure_runtime_decline(
                    program, "cannot push literal", node);
            program->frame_len--;
            continue;
        }
        if (node->kind == PREPARED_PURE_ENTRY_ARGUMENT) {
            if (node->auxiliary >= program->entry_argument_count ||
                !program->entry_arguments[node->auxiliary] ||
                !prepared_pure_push_value(
                    program,
                    program->entry_arguments[node->auxiliary]))
                return prepared_pure_runtime_decline(
                    program, "missing invocation entry argument", node);
            program->frame_len--;
            continue;
        }
        if (node->kind == PREPARED_PURE_EVAL_ENTRY_ARGUMENT) {
            if (node->auxiliary >= program->entry_argument_count ||
                !program->entry_arguments[node->auxiliary])
                return prepared_pure_runtime_decline(
                    program, "missing demanded entry argument", node);
            if (frame->state == 0u) {
                Atom *source =
                    program->entry_arguments[node->auxiliary];
                if (!prepared_pure_expression_is_callable(
                        program, source)) {
                    if (!prepared_pure_push_value(program, source))
                        return prepared_pure_runtime_decline(
                            program, "cannot push demanded entry value",
                            node);
                    program->frame_len--;
                    continue;
                }
                frame->value_base = (uint32_t)program->value_len;
                frame->state = 1u;
                if (!prepared_pure_push_runtime_frame(program, source))
                    return prepared_pure_runtime_decline(
                        program,
                        "demanded entry argument lies outside the machine",
                        node);
                continue;
            }
            if (frame->state != 1u ||
                program->value_len !=
                    (size_t)frame->value_base + 1u)
                return prepared_pure_runtime_decline(
                    program,
                    "demanded entry argument return invariant failed",
                    node);
            program->entry_arguments[node->auxiliary] =
                program->values[frame->value_base];
            program->frame_len--;
            continue;
        }
        if (node->kind == PREPARED_PURE_SLOT) {
            size_t slot = (size_t)frame->local_base + node->auxiliary;
            if (slot >= program->slot_len || !program->slots[slot] ||
                !prepared_pure_push_value(program, program->slots[slot]))
                return prepared_pure_runtime_decline(
                    program, "missing positional slot", node);
            program->frame_len--;
            continue;
        }
        if (node->kind == PREPARED_PURE_EVAL_SLOT) {
            size_t slot = (size_t)frame->local_base + node->auxiliary;
            if (program->closed_program) {
                if (frame->state == 0u) {
                    if (slot >= program->slot_len || !program->slots[slot])
                        return prepared_pure_runtime_decline(
                            program, "missing dynamic positional slot", node);
                    Atom *source = program->slots[slot];
                    if (!prepared_pure_expression_is_callable(
                            program, source)) {
                        if (!prepared_pure_push_value(program, source))
                            return prepared_pure_runtime_decline(
                                program, "cannot push dynamic value", node);
                        program->frame_len--;
                        continue;
                    }
                    frame->value_base = (uint32_t)program->value_len;
                    frame->state = 1u;
                    if (!prepared_pure_push_runtime_frame(program, source))
                        return prepared_pure_runtime_decline(
                            program, "dynamic value lies outside the machine",
                            NULL);
                    continue;
                }
                if (frame->state != 1u ||
                    program->value_len !=
                        (size_t)frame->value_base + 1u)
                    return prepared_pure_runtime_decline(
                        program, "dynamic value return invariant failed",
                        node);
                /* Call-by-need is call-by-name plus update.  Every later use
                 * of this positional binding must see the demanded value,
                 * rather than rebuilding and re-evaluating the original
                 * suspension. */
                program->slots[slot] =
                    program->values[frame->value_base];
                program->frame_len--;
                continue;
            }
            Atom *evaluated = NULL;
            if (slot >= program->slot_len || !program->slots[slot] ||
                !prepared_pure_eval_dynamic_register_value(
                    program, arena, program->slots[slot], &evaluated) ||
                !prepared_pure_push_value(program, evaluated))
                return prepared_pure_runtime_decline(
                    program, "dynamic register value declined", node);
            program->frame_len--;
            continue;
        }
        /* A let body's value and a selected branch's value are the value of
         * the form itself, so the body or branch takes over the form's frame
         * rather than returning through it. */
        if (node->kind == PREPARED_PURE_BIND) {
            if (node->auxiliary >= program->bind_pattern_len)
                return prepared_pure_runtime_decline(
                    program, "let pattern descriptor is invalid", node);
            Atom *value = NULL;
            if (frame->state == 0u) {
                value = prepared_pure_inline_child(
                    program, arena, node, 0u, frame->local_base);
                if (!value) {
                    frame->value_base = (uint32_t)program->value_len;
                    frame->state = 1u;
                    if (!prepared_pure_push_frame(
                            program, program->children[node->first_child],
                            frame->local_base))
                        return prepared_pure_runtime_decline(
                            program, "cannot push let binding", node);
                    continue;
                }
            } else {
                if (program->value_len !=
                    (size_t)frame->value_base + 1u)
                    return prepared_pure_runtime_decline(
                        program, "let binding produced wrong arity", node);
                value = program->values[--program->value_len];
            }
            PreparedPureMatchState matched =
                prepared_pure_match_bind_pattern(
                    program, &program->bind_patterns[node->auxiliary],
                    frame->local_base, value);
            if (matched == PREPARED_PURE_MATCH_MISMATCH) {
                if (outcome)
                    *outcome = cetta_call_failure();
                return false;
            }
            if (matched != PREPARED_PURE_MATCH_MATCHED)
                return prepared_pure_runtime_decline(
                    program, "let pattern matcher failed", node);
            *frame = (PreparedPureFrame){
                .node = program->children[node->first_child + 1u],
                .local_base = frame->local_base,
                .memo_index = PREPARED_PURE_NO_MEMO,
            };
            continue;
        }
        if (node->kind == PREPARED_PURE_IF) {
            PreparedPureTruth truth = PREPARED_PURE_TRUTH_UNAVAILABLE;
            if (frame->state == 0u) {
                truth = prepared_pure_inline_truth(
                    program, arena, node, frame->local_base);
                if (truth == PREPARED_PURE_TRUTH_UNAVAILABLE) {
                    frame->value_base = (uint32_t)program->value_len;
                    frame->state = 1u;
                    if (!prepared_pure_push_frame(
                            program, program->children[node->first_child],
                            frame->local_base))
                        return prepared_pure_runtime_decline(
                            program, "cannot push branch condition", node);
                    continue;
                }
            } else {
                if (program->value_len !=
                    (size_t)frame->value_base + 1u)
                    return prepared_pure_runtime_decline(
                        program, "branch condition produced wrong arity",
                        node);
                Atom *condition = program->values[--program->value_len];
                truth = prepared_pure_is_true(program, condition)
                    ? PREPARED_PURE_TRUTH_TRUE
                    : prepared_pure_is_false(program, condition) ||
                        prepared_pure_petta_else_value(condition)
                        ? PREPARED_PURE_TRUTH_FALSE
                        : PREPARED_PURE_TRUTH_NOT_BOOLEAN;
            }
            if (truth == PREPARED_PURE_TRUTH_NOT_BOOLEAN)
                return prepared_pure_runtime_decline(
                    program, "non-boolean branch condition", node);
            uint32_t branch = truth == PREPARED_PURE_TRUTH_TRUE ? 1u : 2u;
            *frame = (PreparedPureFrame){
                .node = program->children[node->first_child + branch],
                .local_base = frame->local_base,
                .memo_index = PREPARED_PURE_NO_MEMO,
            };
            continue;
        }

        /* States 2 to 5: a call awaiting its body, a demanded argument, a
         * recorded context's continuation, or a value being built into
         * recorded contexts. */
        if (node->kind == PREPARED_PURE_CALL && frame->state >= 2u) {
            /* A body that answered, into no recorded context: the call
             * completes as prepared_pure_resume_call completes it. */
            if (frame->state == 2u && frame->context_count == 0u) {
                if (program->value_len !=
                        (size_t)frame->value_base + 1u ||
                    frame->saved_slot_len > program->slot_len ||
                    !prepared_pure_memo_complete(
                        program, frame,
                        program->values[frame->value_base]))
                    return prepared_pure_runtime_decline(
                        program, "user call continuation failed", node);
                program->slot_len = frame->saved_slot_len;
                program->frame_len--;
                continue;
            }
            if (!prepared_pure_resume_call(
                    program, arena, frame, node->auxiliary,
                    node->child_count))
                return prepared_pure_runtime_decline(
                    program, "user call continuation failed", node);
            continue;
        }

        PreparedPureChildrenState children_state =
            prepared_pure_finish_children(program, arena, frame, node);
        if (children_state == PREPARED_PURE_CHILDREN_FAILED)
            return prepared_pure_runtime_decline(
                program, "child scheduling failed", node);
        if (children_state == PREPARED_PURE_CHILDREN_PENDING)
            continue;
        frame = &program->frames[program->frame_len - 1u];
        node = &program->nodes[frame->node];
        if (program->value_len !=
            (size_t)frame->value_base + node->child_count)
            return prepared_pure_runtime_decline(
                program, "child evaluation arity invariant failed", node);

        if (node->kind == PREPARED_PURE_BUILD) {
            Atom *built = prepared_pure_build_value(
                program, arena, node,
                &program->values[frame->value_base],
                node->child_count);
            if (node->auxiliary == PREPARED_PURE_BUILD_DATA_HEAD &&
                !prepared_pure_bound_head_builds_data(program, built))
                return prepared_pure_runtime_decline(
                    program, "a bound head is not data", node);
            program->value_len = frame->value_base;
            if (!prepared_pure_push_value(program, built))
                return prepared_pure_runtime_decline(
                    program, "cannot push constructed value", node);
            program->frame_len--;
            continue;
        }
        if (node->kind == PREPARED_PURE_TYPED_BUILD) {
            Atom *built = program->construct_value(
                arena,
                &program->values[frame->value_base],
                node->child_count);
            program->value_len = frame->value_base;
            if (!built || !prepared_pure_typed_build_holds(program, arena, built))
                return prepared_pure_runtime_decline(
                    program, "a constructor's arguments are outside its declared type",
                    node);
            if (!prepared_pure_push_value(program, built))
                return prepared_pure_runtime_decline(
                    program, "cannot push constructed value", node);
            program->frame_len--;
            continue;
        }
        if (node->kind == PREPARED_PURE_ZERO) {
            if (outcome)
                *outcome = cetta_call_failure();
            return false;
        }
        if (node->kind == PREPARED_PURE_DECLINE)
            return prepared_pure_runtime_decline(
                program, "the program answers nothing here", node);
        if (node->kind == PREPARED_PURE_OBSERVE &&
            node->auxiliary == PREPARED_PURE_OBSERVE_ATOM_EXPRESSION) {
            if (node->child_count != 1u ||
                program->value_len != (size_t)frame->value_base + 1u)
                return prepared_pure_runtime_decline(
                    program, "invalid expression observation", node);
            Atom *operand = program->values[frame->value_base];
            Atom *result = operand
                ? prepared_pure_boolean_atom(
                      program, arena, operand->kind == ATOM_EXPR)
                : NULL;
            program->value_len = frame->value_base;
            if (!result || !prepared_pure_push_value(program, result))
                return prepared_pure_runtime_decline(
                    program, "cannot push expression observation", node);
            program->frame_len--;
            continue;
        }
        if (node->kind == PREPARED_PURE_OBSERVE &&
            (node->auxiliary & PREPARED_PURE_OBSERVE_PATTERN_TEST) != 0u) {
            uint32_t pattern =
                node->auxiliary & ~PREPARED_PURE_OBSERVE_PATTERN_TEST;
            if (node->child_count != 1u ||
                pattern >= program->bind_pattern_len ||
                program->value_len != (size_t)frame->value_base + 1u)
                return prepared_pure_runtime_decline(
                    program, "invalid pattern test", node);
            PreparedPureMatchState tested =
                prepared_pure_match_bind_pattern_into(
                    program, &program->bind_patterns[pattern],
                    frame->local_base, program->values[frame->value_base],
                    false);
            if (tested != PREPARED_PURE_MATCH_MATCHED &&
                tested != PREPARED_PURE_MATCH_MISMATCH)
                return prepared_pure_runtime_decline(
                    program, "pattern test failed", node);
            Atom *result = prepared_pure_boolean_atom(
                program, arena, tested == PREPARED_PURE_MATCH_MATCHED);
            program->value_len = frame->value_base;
            if (!result || !prepared_pure_push_value(program, result))
                return prepared_pure_runtime_decline(
                    program, "cannot push pattern test", node);
            program->frame_len--;
            continue;
        }
        if (node->kind == PREPARED_PURE_OBSERVE) {
            if ((node->auxiliary !=
                     CETTA_PREPARED_PURE_OBSERVE_IS_EXPRESSION &&
                 node->auxiliary !=
                     CETTA_PREPARED_PURE_OBSERVE_IS_VARIABLE &&
                 node->auxiliary != PREPARED_PURE_OBSERVE_INERT_VALUE &&
                     node->auxiliary != PREPARED_PURE_OBSERVE_NOT_SPACE) ||
                node->child_count > 1u)
                return prepared_pure_runtime_decline(
                    program, "invalid value observation descriptor", node);
            Atom *operand = node->child_count == 1u
                ? program->values[frame->value_base]
                : node->atom;
            Atom *result = operand
                ? prepared_pure_boolean_atom(
                      program,
                      arena,
                      node->auxiliary ==
                              CETTA_PREPARED_PURE_OBSERVE_IS_VARIABLE
                          ? operand->kind == ATOM_VAR
                          : node->auxiliary == PREPARED_PURE_OBSERVE_INERT_VALUE
                              ? prepared_pure_inert_value(program, operand)
                              : node->auxiliary == PREPARED_PURE_OBSERVE_NOT_SPACE
                                  ? prepared_pure_not_space(operand)
                                  : petta_semantics_is_closed_list(operand))
                : NULL;
            program->value_len = frame->value_base;
            if (!result || !prepared_pure_push_value(program, result))
                return prepared_pure_runtime_decline(
                    program, "value observation failed", node);
            program->frame_len--;
            continue;
        }
        if (node->kind == PREPARED_PURE_REGISTER) {
            Atom *result = prepared_pure_execute_register(
                program, arena, node->instruction, node->result_kind,
                node->undefined_type_operands,
                &program->values[frame->value_base], node->child_count);
            if (!result)
                result = prepared_pure_execute_register_intrinsic(
                    program, arena, node->result_kind, node->atom,
                    &program->values[frame->value_base], node->child_count);
            program->value_len = frame->value_base;
            if (!result ||
                (result->kind == ATOM_EXPR && atom_is_error(result)) ||
                !prepared_pure_push_value(program, result))
                return prepared_pure_runtime_decline(
                    program, "generated register arm declined", node);
            program->frame_len--;
            continue;
        }
        if (node->kind == PREPARED_PURE_INTRINSIC &&
            node->intrinsic_instruction ==
                CETTA_GSLT_PREPARED_PURE_INTRINSIC_LIBRARY_VALUE_DISPATCH &&
            program->native_tail_returns && native_entered && outcome &&
            program->frame_len == 1u && program->source_view.native_call) {
            CettaInvocation invocation = {
                .head = binding_value_from_atom(node->atom),
                .supplied = {.atoms = &program->values[frame->value_base],
                    .count = node->child_count},
            };
            /* There is no local continuation after this call. Keep the
             * provider's packet verbatim, even if malformed: its caller must
             * fault rather than retry an operation that has already entered. */
            CettaEvalCompletion completion;
            bool entered = prepared_pure_invoke_native_source(program, arena,
                &invocation, true, outcome, &completion);
            if (entered || completion != CETTA_EVAL_COMPLETE) {
                *native_entered = entered;
                prepared_pure_memo_clear(program);
                program->frame_len = program->value_len = program->slot_len = 0u;
                return false;
            }
            return prepared_pure_runtime_decline(
                program, "terminal native refused before entry", node);
        }
        if (node->kind == PREPARED_PURE_INTRINSIC) {
            Atom *result = prepared_pure_execute_intrinsic(
                program, arena, node->intrinsic_instruction, node->atom,
                &program->values[frame->value_base], node->child_count);
            program->value_len = frame->value_base;
            if (!result || atom_is_error(result) ||
                !prepared_pure_push_value(program, result))
                return prepared_pure_runtime_decline(
                    program, "generated intrinsic arm declined", node);
            program->frame_len--;
            continue;
        }
        if (node->kind == PREPARED_PURE_CALL) {
            bool tail_reentered = false;
            if (!prepared_pure_tail_reenter(
                    program, &tail_reentered))
                return prepared_pure_runtime_decline(
                    program, "tail-call frame reuse failed", node);
            if (tail_reentered)
                frame = &program->frames[program->frame_len - 1u];
            if (!prepared_pure_resume_call(
                    program, arena, frame, node->auxiliary,
                    node->child_count))
                return prepared_pure_runtime_decline(
                    program, "user call was not uniquely matched", node);
            continue;
        }
        return prepared_pure_runtime_decline(
            program, "unknown machine node", node);
    }
    if (program->value_len != 1u || !program->values[0])
        return prepared_pure_runtime_decline(
            program, "machine did not produce one value", NULL);
    Atom *result = program->values[0];
    if (!prepared_pure_memo_complete_deferred(program, result))
        return prepared_pure_runtime_decline(
            program, "cannot complete deferred tail updates", NULL);
    /* A runtime-expression execution is an internal weak-head step: its
     * caller consumes the value synchronously and owns any continuation
     * identity proof.  The ordinary closed-entry ABI publishes its result,
     * so it retains the stricter duplicate-suspension boundary. */
    if (!runtime_expression && !step &&
        prepared_pure_result_has_escaping_suspension(program, result))
        return prepared_pure_runtime_decline(
            program,
            "call-by-need result requires a virtual suspension",
            NULL);
    prepared_pure_memo_clear(program);
    *result_out = result;
    return true;
}

static bool PREPARED_PURE_HOT prepared_pure_program_execute_internal(
    CettaPreparedPureProgram *program, Arena *arena,
    Atom *accumulator, Atom *item, Atom *runtime_expression,
    uint32_t step_node, uint32_t step_slot_count,
    bool closed,
    size_t nursery_budget_bytes,
    CettaPreparedPureInterruptPollFn interrupt_poll,
    void *interrupt_context,
    Atom **result_out, CettaCallOutcome *outcome, bool *native_entered) {
    const CettaPreparedPureProgram *outer_program = g_prepared_pure_stamp_program;
    const Arena *outer_arena = g_prepared_pure_stamp_arena;
    g_prepared_pure_stamp_program = program;
    g_prepared_pure_stamp_arena = arena;
    /* A pure run changes neither the program's declarations nor the
     * evaluator's language and profile: its typings keep one scope.  Binding
     * that scope reads the space's declaration words, an observation of the
     * shared space. */
    const Space *outer_scope;
    {
        CETTA_SCOPED_SPACE_OBSERVE(typing_scope, program ? program->space : NULL);
        outer_scope = space_type_stamps_run_enter(
            program ? program->space : NULL);
    }
    bool completed = prepared_pure_program_execute_internal_run(
        program, arena, accumulator, item, runtime_expression, step_node,
        step_slot_count, closed, nursery_budget_bytes, interrupt_poll,
        interrupt_context, result_out, outcome, native_entered);
    space_type_stamps_run_leave(outer_scope);
    g_prepared_pure_stamp_program = outer_program;
    g_prepared_pure_stamp_arena = outer_arena;
    return completed;
}

bool cetta_prepared_pure_program_execute(
    CettaPreparedPureProgram *program, Arena *arena,
    Atom *accumulator, Atom *item, Atom **result_out) {
    return prepared_pure_program_execute_internal(
        program, arena, accumulator, item, NULL,
        PREPARED_PURE_RUNTIME_NODE, 0u, false, 0u,
        NULL, NULL, result_out, NULL, NULL);
}

bool cetta_prepared_pure_program_execute_controlled(
    CettaPreparedPureProgram *program, Arena *arena,
    Atom *accumulator, Atom *item,
    CettaPreparedPureInterruptPollFn interrupt_poll,
    void *interrupt_context, CettaCallOutcome *outcome) {
    if (!outcome)
        return false;
    Atom *value = NULL;
    bool native_entered = false;
    bool completed = prepared_pure_program_execute_internal(
        program, arena, accumulator, item, NULL,
        PREPARED_PURE_RUNTIME_NODE, 0u, false, 0u,
        interrupt_poll, interrupt_context, &value, outcome, &native_entered);
    if (completed)
        *outcome = cetta_call_completed_value(value);
    return completed || native_entered || outcome->kind == CETTA_CALL_FAILURE ||
        outcome->kind == CETTA_CALL_INTERRUPTED;
}

bool cetta_prepared_pure_program_execute_closed(
    CettaPreparedPureProgram *program, Arena *arena,
    size_t nursery_budget_bytes,
    Atom **result_out) {
    if (!result_out)
        return false;
    *result_out = NULL;
    CettaCallOutcome outcome;
    bool handled = cetta_prepared_pure_program_execute_closed_controlled(
        program, arena, nursery_budget_bytes, NULL, NULL, &outcome);
    if (!handled || outcome.kind != CETTA_CALL_VALUE)
        return false;
    *result_out = outcome.term;
    return true;
}

bool cetta_prepared_pure_program_execute_closed_controlled(
    CettaPreparedPureProgram *program, Arena *arena,
    size_t nursery_budget_bytes,
    CettaPreparedPureInterruptPollFn interrupt_poll,
    void *interrupt_context, CettaCallOutcome *outcome) {
    if (!outcome)
        return false;
    Atom *value = NULL;
    bool completed = prepared_pure_program_execute_internal(
        program, arena, NULL, NULL, NULL,
        PREPARED_PURE_RUNTIME_NODE, 0u, true,
        nursery_budget_bytes, interrupt_poll, interrupt_context,
        &value, outcome, NULL);
    if (completed)
        *outcome = cetta_call_completed_value(value);
    return completed || outcome->kind == CETTA_CALL_FAILURE ||
        outcome->kind == CETTA_CALL_INTERRUPTED;
}

bool cetta_prepared_pure_program_execute_closed_expression_controlled(
    CettaPreparedPureProgram *program, Arena *arena,
    Atom *expression, size_t nursery_budget_bytes,
    CettaPreparedPureInterruptPollFn interrupt_poll,
    void *interrupt_context, Atom **result_out) {
    return prepared_pure_program_execute_internal(
        program, arena, NULL, NULL, expression,
        PREPARED_PURE_RUNTIME_NODE, 0u, true,
        nursery_budget_bytes, interrupt_poll, interrupt_context,
        result_out, NULL, NULL);
}

static bool prepared_pure_value_has_callable_node(
    const Atom *atom, void *context) {
    return prepared_pure_expression_is_callable(
        context, (Atom *)atom);
}

bool cetta_prepared_pure_program_value_is_fully_evaluated(
    CettaPreparedPureProgram *program, Atom *value, bool *complete) {
    if (complete)
        *complete = false;
    if (!program || !value || !complete)
        return false;
    bool callable = atom_graph_any_checked(value,
        prepared_pure_value_has_callable_node,
        prepared_pure_result_data_barrier, program, SIZE_MAX, complete);
    return *complete && !callable;
}

Arena *cetta_prepared_pure_program_closed_survivor_arena(
    CettaPreparedPureProgram *program) {
    return program && program->gc_survivor_ready
        ? &program->gc_survivor : NULL;
}

void cetta_prepared_pure_program_release_closed_execution(
    CettaPreparedPureProgram *program) {
    if (!program)
        return;
    prepared_pure_gc_discard_survivor(program);
    prepared_pure_memo_clear(program);
    program->frame_len = 0u;
    program->value_len = 0u;
    program->slot_len = 0u;
}

size_t cetta_prepared_pure_program_scalar_tree_count(
    const CettaPreparedPureProgram *program) {
    size_t count = 0u;
    if (program)
        for (size_t i = 0u; i < program->code_len; i++)
            count += program->code[i].kind == PREPARED_PURE_CODE_SCALAR_TREE;
    return count;
}

CettaPreparedPureProgram *cetta_prepared_pure_program_retain(
    CettaPreparedPureProgram *program) {
    if (!program || program->references == 0u ||
        program->references == UINT32_MAX)
        return NULL;
    program->references++;
    return program;
}

void cetta_prepared_pure_program_free(
    CettaPreparedPureProgram *program) {
    if (!program)
        return;
    if (program->references > 1u) {
        program->references--;
        return;
    }
    ppn_free(program->native);
    free(program->native_guard_heads);
    free(program->owned_sources);
    if (program->read_heads != program->read_heads_inline)
        free(program->read_heads);
    free(program->nodes);
    free(program->node_sources);
    free(program->entry_arguments);
    free(program->children);
    free(program->heads);
    free(program->head_buckets);
    free(program->callable_buckets);
    free(program->equations);
    free(program->scalar_guards);
    free(program->scalar_guard_arguments);
    free(program->value_classes);
    free(program->value_formals);
    free(program->node_static_types);
    free(program->inferred_sets);
    if (program->witness_ready) {
        arena_free(&program->witness);
        arena_free(&program->witness_scratch);
    }
    free(program->witness_marks);
    if (program->syntax_arena) {
        arena_free(program->syntax_arena);
        free(program->syntax_arena);
    }
    free(program->expansion_vars);
    for (size_t index = 0u; index < program->decision_len; index++)
        cetta_match_decision_free(program->decisions[index].selector);
    free(program->decisions);
    free(program->argument_keys);
    free(program->pattern_vars);
    free(program->bind_patterns);
    free(program->bind_vars);
    free(program->live_slots);
    free(program->argument_slots);
    free(program->match_ops);
    free(program->steps);
    free(program->step_arguments);
    free(program->frames);
    free(program->frame_atoms);
    free(program->contexts);
    free(program->context_reads);
    free(program->code);
    free(program->code_operands);
    free(program->code_steps);
    free(program->scalar_code);
    free(program->code_literals);
    free(program->code_heads);
    free(program->code_entries);
    free(program->code_binds);
    free(program->code_live);
    free(program->code_frames);
    free(program->values);
    free(program->slots);
    free(program->slot_live);
    free(program->match_values);
    free(program->selected_values);
    free(program->pattern_pairs);
    free(program->dynamic_frames);
    free(program->dynamic_values);
    free(program->memo_keys);
    free(program->memo_values);
    free(program->memo_states);
    free(program->memo_buckets);
    prepared_pure_gc_discard_survivor(program);
    free(program);
}
