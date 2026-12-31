#ifndef CETTA_GROUNDED_H
#define CETTA_GROUNDED_H

#include "atom.h"
#include "call_outcome.h"

/* A compact carrier for the closed Int/Float/Bool fragment.  This is a
 * representation of an already admitted grounded value, never a new public
 * Atom kind.  Values may remain in this carrier only inside a deterministic
 * region with no intermediate representation observer. */
typedef enum {
    CETTA_PLAIN_SCALAR_INT = 0,
    CETTA_PLAIN_SCALAR_FLOAT,
    CETTA_PLAIN_SCALAR_BOOL,
} CettaPlainScalarKind;

typedef struct {
    CettaPlainScalarKind kind;
    union {
        int64_t integer;
        double floating;
        bool boolean;
    } as;
} CettaPlainScalar;

/* An operation of the running language on such values, found once for a head and its
 * number of operands, and then computed without a look at the head. */
typedef enum {
    CETTA_PLAIN_NONE = 0,
    CETTA_PLAIN_ADD, CETTA_PLAIN_SUB, CETTA_PLAIN_MUL, CETTA_PLAIN_DIV,
    CETTA_PLAIN_POW, CETTA_PLAIN_LOG, CETTA_PLAIN_MIN, CETTA_PLAIN_MAX, CETTA_PLAIN_CLAMP,
    /* the pairs of the math library: towards zero, Euclidean, floored */
    CETTA_PLAIN_QUOT, CETTA_PLAIN_REM, CETTA_PLAIN_EUCLID_DIV, CETTA_PLAIN_EUCLID_MOD,
    CETTA_PLAIN_FLOOR_DIV, CETTA_PLAIN_FLOOR_MOD,
    CETTA_PLAIN_ABS, CETTA_PLAIN_TRUNC, CETTA_PLAIN_CEIL, CETTA_PLAIN_FLOOR, CETTA_PLAIN_ROUND,
    CETTA_PLAIN_SQRT, CETTA_PLAIN_EXP, CETTA_PLAIN_LN, CETTA_PLAIN_SIN, CETTA_PLAIN_COS,
    CETTA_PLAIN_TAN, CETTA_PLAIN_ASIN, CETTA_PLAIN_ACOS, CETTA_PLAIN_ATAN,
    CETTA_PLAIN_ISNAN, CETTA_PLAIN_ISINF,
    CETTA_PLAIN_EQ, CETTA_PLAIN_LT, CETTA_PLAIN_GT, CETTA_PLAIN_LE, CETTA_PLAIN_GE,
} CettaPlainOperation;
CettaPlainOperation grounded_plain_operation(SymbolId head, uint32_t nargs);

/* What grounded_dispatch gives for the operation on OPERANDS, where that is such a value
 * too.  False where it is not, or where an error, a flag of the language or a constant
 * has a say: then the dispatch decides. */
bool grounded_plain_compute(CettaPlainOperation operation, const CettaPlainScalar *operands,
                            CettaPlainScalar *value);

/* Try to dispatch a grounded operation.
   If head is a known grounded op and args are valid, returns result atom.
   Otherwise returns NULL (not a grounded op). The argument vector is borrowed
   for the synchronous call: operations neither modify nor retain the vector.
   An escaping result must own any vector storage it needs. */
Atom *grounded_dispatch(Arena *a, Atom *head, Atom **args, uint32_t nargs);
/* PeTTa's min (`minimum`) or max of two numbers or arithmetic constants:
 * the operand that is least (greatest) by the numeric value it stands for,
 * a NaN operand propagating; on a tie (-0.0 ties 0 and 0.0, having their
 * value) the first for min and the second for max, so the two are a stable
 * sort of the operands by value; the standard order of terms is another
 * relation, which reads a constant as a symbol and puts 1.0 before 1.  False
 * where an operand is not a number or constant (the caller's comparison then
 * answers or raises). */
bool petta_numeric_min_max(Arena *a, bool minimum, Atom *x, Atom *y,
                           Atom **out);

/* Whether an inexact quotient of two integers is a float now. Hyperon's
 * numbers truncate it, and a session may prefer rationals. */
bool grounded_inexact_quotient_is_float(void);

/* Immutable library-family classification, not activation or admission.
 * A library ABI operation may additionally have a core implementation. */
bool grounded_op_is_library_native(SymbolId head);
bool grounded_op_is_binary_numeric(SymbolId head);
/* Whether the running language floors the remainder `%` of integers, so that it has
 * the sign of the divisor: PeTTa does, and HE's extended profile, whose `%` pairs
 * with `//`.  Elsewhere it has the sign of the dividend. */
bool grounded_remainder_floors(void);
/* Whether the running language rounds the quotient `/` of two integers towards zero,
 * as HE does but for its extended profile.  Elsewhere `/` gives an integer only where
 * the quotient is one. */
bool grounded_quotient_rounds(void);
/* Whether grounded_dispatch declines HEAD before it reads an argument: a
 * library's native operation that no core grounded operation shares, which
 * only the session's libraries serve. */
bool grounded_dispatch_declines_head(const Atom *head);

/* Run a grounded operation and report what it did (call_outcome.h): its
 * value; FAILURE for PeTTa's no-result; RAISED for the error it raised.
 * An operation raises the errors it constructs, and in PeTTa's grounded
 * errors raise; HE and Prime keep every result, errors included, as a
 * value.  An Error the operation returns as data, such as a list element,
 * is a value.  False when `head` is not a grounded operation or declines
 * these arguments (grounded_dispatch's NULL). */
bool grounded_call(Arena *a, Atom *head, Atom **args, uint32_t nargs,
                   CettaCallOutcome *out);
/* The evaluator can pass the result of its written-argument check. Formal
 * HE then treats an inapplicable numeric primitive as a declined call. */
bool grounded_call_with_operand_types(Arena *a, Atom *head, Atom **args,
    uint32_t nargs, bool checked, CettaCallOutcome *out);

/* Until grounded_petta_clause_leave restores the value returned, the PeTTa
 * operations dispatched run in the clause of the operation HEAD of NARGS
 * arguments, which uses them to compute its own result: an error their
 * arithmetic raises names HEAD's clause, HEAD/(NARGS+1), as the reference's
 * HEAD raises it. */
uint64_t grounded_petta_clause_enter(SymbolId head, uint32_t nargs);
void grounded_petta_clause_leave(uint64_t previous);

/* Decide PeTTa == on already delivered roots only where substitutions
 * below them cannot affect the result. False requests ordinary evaluation. */
bool grounded_try_root_equality(Atom *left, Atom *right, bool *truth);

/* Evaluate the allocation-free scalar subset of truth-valued grounded
 * operations.  True means `truth_out` is the exact result; false means the
 * caller must use grounded_dispatch, which remains authoritative for every
 * unsupported operator, payload, arity, or dialect-specific override. */
bool grounded_try_plain_scalar_truth(Atom *head, Atom **args,
                                     uint32_t nargs, bool *truth_out);

/* Observe or publish the compact scalar carrier at an explicit
 * representation boundary. */
bool grounded_plain_scalar_from_atom(
    const Atom *atom, CettaPlainScalar *value_out);
Atom *grounded_plain_scalar_materialize(
    Arena *arena, const CettaPlainScalar *value);

/* Interpret one admitted scalar operation without allocating intermediate
 * Atoms.  False is an exact specialization refusal: the ordinary grounded
 * dispatcher remains authoritative for overflow, unsupported payloads,
 * dialect-owned spellings, and operations outside this fragment. */
bool grounded_try_plain_scalar_operation(
    Atom *head, const CettaPlainScalar *arguments, uint32_t nargs,
    CettaPlainScalar *value_out);

/* Classify the source spelling and arity of the closed scalar-tree fragment.
   This is a syntactic admission fact only: callers must still establish that
   every leaf is a plain scalar and use one of the exact evaluators below. */
bool grounded_is_plain_scalar_tree_operator(
    Atom *head, uint32_t nargs);

/* Evaluate the positive, effect-free scalar arithmetic fragment used by
 * bounded source-derived execution segments.  True means `value_out` is the
 * exact ordinary grounded result.  False leaves the caller responsible for
 * canonical evaluation.  Dialect-owned spellings, non-scalar operands,
 * division, errors, and results outside Int/Float are deliberately refused. */
bool grounded_try_plain_scalar_arithmetic(
    Arena *arena, Atom *head, Atom **args, uint32_t nargs,
    Atom **value_out);

/* Select the values carrying the greatest numeric keys while retaining source
   occurrence order and preferring earlier occurrences at a boundary tie.
   The two expression-backed sequences must have equal length.  False leaves
   the caller responsible for its ordinary fallback semantics. */
bool grounded_retain_top_k_numeric_projection(
    Arena *arena, Atom *keys, Atom *values, int64_t requested,
    Atom **result_out);

/* Exact numeric comparison for native selection.  Refuses nonnumbers and
 * NaNs; shares the arithmetic layer's integer/rational comparison. */
bool grounded_compare_numeric_atoms(Atom *left, Atom *right, int *ordering);

/* Check if a symbol is a known grounded op head (by SymbolId). */
bool is_grounded_op(SymbolId id);

/* Source-declared sequence constructors return completed data, and may hold
 * individual operands. Unlisted heads keep their existing call contract. */
bool grounded_op_is_sequence_constructor(SymbolId id);
bool grounded_op_preserves_result_origin(SymbolId id);
bool grounded_op_sequence_accepts_arity(SymbolId id, uint32_t arity);
bool grounded_op_sequence_data_arg(SymbolId id, uint32_t argument_index);
/* Bit i identifies a list-compatible sequence operand. The result flag
 * says whether to preserve the input's list representation. */
uint32_t grounded_sequence_operands(SymbolId head_id, uint32_t nargs, bool *sequence_result);
/* The operation reads a list through its cells, and answers a truth value, a
 * count or a part of the list as it stands: a call need not flatten the list
 * for it. */
bool grounded_op_reads_list_cells(SymbolId id, uint32_t arity);

/* Structural ordering has a separate profile licence from numeric order. */
static inline bool grounded_op_is_term_order(SymbolId id) {
    return id == g_builtin_syms.term_lt || id == g_builtin_syms.term_gt ||
           id == g_builtin_syms.term_le || id == g_builtin_syms.term_ge;
}

static inline bool grounded_op_is_pattern(SymbolId id) {
    return id >= g_builtin_syms.pat_solve && id <= g_builtin_syms.pat_is_variant;
}

/* Capability: ops admitted into TYPE-LEVEL conversion (normalize_type_expr
   and the typing operations' checked normalizer).  Deterministic, effect-free, and
   independent of live mutable state.  A positive list, not a blocklist: an op
   absent here is left un-dispatched inside a type, so new grounded ops never
   silently become type-runnable.  Deliberately absent: space mutation
   (add-atom/remove-atom, mork ops), I/O (println!/trace!/print-alternatives!),
   foreign calls (py-*), evaluator-coupled folds, parsing, `size` (reads live
   mutable space state), and every __cetta_lib_ op (semantics not audited).
   Everything here is a pure function of its argument atoms. */
/* Operators only CeTTa's own dialects define (integer floor division and
 * numeric-eq): PeTTa and Hyperon, which he-compat follows, keep them data.
 * is_grounded_op decides them per dialect. */
static inline bool grounded_op_is_cetta_only(SymbolId id) {
    return id == g_builtin_syms.op_floor_div ||
           id == g_builtin_syms.numeric_eq;
}

static inline bool grounded_op_is_type_pure(SymbolId id) {
    return (symbol_flags(g_symbols, id) &
            CETTA_SYMBOL_FLAG_TYPE_PURE_GROUNDED_OP) != 0u;
}

/* This operation creates local syntax identities without invoking a world
 * service. Separate executions can produce different identities, so this is
 * neither a replay licence nor a type-purity classification. */
static inline bool grounded_op_is_local_freshening(SymbolId id) {
    return id == g_builtin_syms.sealed_text;
}

/* Shared fold/reduce binder substitution helper. It substitutes the
   accumulator/item variables and freshens the remaining variables so the step
   expression can be reused safely across evaluator and grounded folds. */
Atom *cetta_fold_bind_step_atom(Arena *a, Atom *atom,
                                Atom *acc_var, Atom *acc_val,
                                Atom *item_var, Atom *item_val);

#endif /* CETTA_GROUNDED_H */
