#ifndef CETTA_LEAN_OPERATIONS_H
#define CETTA_LEAN_OPERATIONS_H

#include "lean_arithmetic.h"

enum {
    F = PROOF_OPERATIONS, G, X, Y, A, B, C, D,
    INFER, CHECK, COMPARE, TYPE_OF, DOMAIN, INSTANTIATE, AS_PI, AS_SORT, EXPOSE,
    VARIABLE, UNIVERSE, CONSTANT, LITERAL_TYPE, APPLY, ABSTRACT, PRODUCT,
    DEFINE, PROJECT, CONVERT, APP_EQ, LAM_EQ, PI_EQ, BETA_STEP, ZETA_STEP,
    LOCAL_TYPE, LABEL, LEVELS, NAME_OF, LEVELS_OF, TYPE_SCHEME, AT_LEVELS, MAKE_SORT,
    HAS_NATURALS, HAS_STRINGS, NAT_TYPE, STRING_TYPE,
    H, P, Q, GIVEN, WHNF, OPERAND, SAME_NAME, EQUAL_LEVELS, SAME_PROJECTION, SORT_EQ, CONST_EQ, RECEIVER,
    FIELD_EQ, AS_PROP, IRREL, ETA_STEP, MAKE_LAM, MAKE_APP, CONSTRUCTOR, PARAMETERS, PROJECTIONS,
    RECORD_ETA, RIGHT, OPERATOR, FUNCTION, ARGUMENT, FOURTH, ARGUMENTS, FIELDS, PREFIX, APPEND,
    ONE, TWO, FOLD, OPEN_ALL, LOCAL_VALUE, LOCAL_STEP, BODY_SCHEME, DELTA_STEP, AS_CTOR,
    METHOD_SCHEME, IOTA_STEP, ONLY_CASE, AS_QUOT_MK, QUOT_STEP, FIELD_AT, FIELD_STEP, NEW_RECEIVER,
    EXPAND_LITERAL, LITERAL_STEP, PRIMITIVE, COMPUTE_ONE, COMPUTE_TWO, NAT_CASE, NAT_SUCC, OFFSET_STEP,
    ITERATE, FIRST, HEAD_STEP, SELECT, RETARGET, CHANGED, BY_CASE, HAS_K, UNIQUE_PROOF,
    RECORD_ELIM, EXPAND_RECORD, PROOF_FORM, AT_BETA, AT_REC, AT_QUOT, USE_REC, USE_QUOT,
    MAY_UNFOLD, ARITHMETIC, POSITIVE_NUMERAL, ZERO_NUMERAL, ZERO_UNIT, EITHER,
    ADDITION, BY_OFFSET, UNFOLD, UNDER_APP,
    CONSTRUCTOR_WITNESS, DATA_HEAD,
    EARLIER, SOLVE, STUCK, ADVANCE, ATTEMPT, REVERSE, IDENTICAL, COMMON_DEF, OBSERVE, REDUCE_OFFSET,
    SAME_RECEIVER, VISIBLE_FIELD, SIMILAR, DISSIMILAR, CONGRUENT,
    PROOF_CANDIDATE, PROOF_EQUALITY, IS_PROOF,
    INCOMPATIBLE, EXPAND_STRING, PRINCIPAL, PREFERRED, EXPAND_ETA, UNIT_EQUALITY, EXPAND_NUMBER,
    LEVEL_U, LEVEL_V, LEVEL_INDEX, NORMAL, EMPTY_MAX, ONE_TERM, JOIN_MAX, COLLECT,
    PARAMETER, CONSTANT_ONE, RAISE, GUARD, RESTRICT, EVERY, SOME_OF, BOTH, SUBSET,
    IF_CONSTANT, SAME_BASE, AT_MOST, OFFSET_OF, MINIMUM,
    CTOR_TYPE, EARLIER_FIELDS, DOMAIN_AFTER, LAST_MENTIONED, IF_DATA, PROJECT_PROOF,
    CHOOSE_TYPE, REQUIRE_TYPE, IS_PI, IS_SORT, PROP_TYPE, SAME_EXPR, PRESERVES, COERCE, COERCE_AT,
    CHOOSE_LEVEL, SAME_LEVEL, NO_HIGHER, LEVEL_ZERO, LEVEL_SUCC, LEVEL_MAX, LEVEL_IMAX
};

bool lean_propose_level_eq(LeanKernel *, LeanTerm, LeanTerm);
LeanTerm lean_propose_product(LeanKernel *, LeanTerm, LeanTerm);
LeanProof lean_program_head(LeanKernel *, LeanTerm, LeanTerm, bool, LeanTerm *);
bool lean_expanding(LeanKernel *, LeanTerm, LeanTerm, LeanTerm);
LeanProof lean_conversion(LeanKernel *, LeanTerm, LeanTerm, LeanTerm, LeanTerm *residual);
LeanProof lean_proof_equality(LeanKernel *, LeanTerm, LeanTerm, LeanTerm);
LeanProof lean_computation(LeanKernel *, LeanJustification, LeanTerm, LeanTerm, LeanProof, LeanProof);

LeanTerm lean_constructor(LeanKernel *, LeanTerm, bool);
LeanProof lean_proof_form(LeanKernel *, LeanTerm, LeanTerm);
LeanProof lean_demand_head(LeanKernel *, LeanTerm, LeanTerm, LeanTerm *);
LeanProof lean_operand(LeanKernel *, LeanTerm, LeanTerm, LeanTerm *);
LeanProof lean_data_head(LeanKernel *, LeanTerm, LeanTerm, LeanTerm *);
LeanProof lean_head_closure(LeanKernel *, LeanTerm, LeanTerm, TcTerm);
LeanProof lean_program_apply(LeanKernel *, LeanTerm, LeanTerm, LeanTerm, TcTerm, LeanTerm *);
bool lean_saturated(const LeanDecl *, uint32_t);
bool lean_can_unfold(LeanKernel *, LeanTerm, LeanTerm, bool, LeanTerm *);
LeanProof lean_under_application(LeanKernel *, LeanTerm, LeanTerm, bool, LeanTerm *);

/* Scheduling hints inspect syntax. They cannot establish a judgment. */
bool lean_clash(LeanKernel *, LeanTerm, LeanTerm, LeanTerm *conflict);
bool lean_blocked_case(LeanKernel *, LeanTerm, const LeanDecl *, LeanTerm,
                       const LeanDecl *, LeanTerm);
bool lean_preferred(LeanKernel *, const LeanDecl *, LeanTerm, const LeanDecl *, LeanTerm);

#endif
