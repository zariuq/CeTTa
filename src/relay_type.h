#ifndef CETTA_RELAY_TYPE_H
#define CETTA_RELAY_TYPE_H

#include "abt.h"
#include "eval_completion.h"
#include "nik_direct_authority.h"
#include "space.h"

typedef enum {
    RELAY_SYNTHESIZE, RELAY_NORMALIZE, RELAY_SPECIALIZE, RELAY_ELABORATE, RELAY_INDUCTION,
    RELAY_CONTRACT, RELAY_EXECUTE, RELAY_USES, RELAY_SPINE, RELAY_LEVELS, RELAY_SOURCE,
    RELAY_DEFINITION
} RelayRequest;

/* An omitted parameter has no position in the original call. A retry
 * supplies the expanded arguments with the same slots as the equations. */
typedef struct {
    Atom *term, *expected, *other;
} RelayRetry;

/* Closed solutions for the caller's named input slots. The evaluator
 * publishes them together only after the full judgment succeeds. */
typedef struct RelaySolution {
    Atom *slot, *value;
    struct RelaySolution *next;
} RelaySolution;

typedef struct {
    CettaNikOutcomeV1 outcome;
    Atom *type;
    Atom *normal;
    Atom *witness; /* checked form of a value with a distinct native representation */
    Atom *residual;
    RelayRetry *retry;
    RelaySolution *solutions;
    Atom *declaration; /* non-NULL only if signature admission failed */
    const char *reason;
    uint64_t steps;
} RelayJudgment;

/* Immutable declaration syntax belongs to one compiled theory revision.
 * Logical admission is checked independently in the current judgment. */
typedef struct RelayDeclaration {
    Atom *name, *spec;
    struct RelayDeclaration *next;
} RelayDeclaration;

struct TmProgram;
struct RelayAdmission;
void relay_admission_release(struct RelayAdmission *admission);

typedef struct RelayCheckCursor RelayCheckCursor;
typedef struct {
    struct ContractField *field;
    RelayCheckCursor *operand;
} RelayDataCursor;

/* The caller can supply evidence that a ground application has no
 * applicable clause. Omit it for proof-bearing arguments. */
typedef CettaNikOutcomeV1 (*RelayUnmatched)(void *context, Atom *term);
CettaNikOutcomeV1 relay_data_contract(struct TmProgram *program, Space *space, Arena *arena,
    CettaEvalEpisode *episode, Atom *value, Atom *expected, RelayUnmatched unmatched, void *context,
    SpaceTheoryReads *reads, RelayDataCursor *cursor);

/* Choose a matching view of an already checked Nat argument. */
Atom *relay_natural_argument(const struct TmProgram *program, Arena *arena, Atom *call,
                            unsigned position, Atom *number, Atom *witness);

/* Reread an already evaluated call. Each completed input and each
 * inspected numeral pattern stays paid for while the program is pinned. */
typedef struct {
    CettaExprIndex position;
    Atom *normal, *witness;
    size_t i, end;
    bool expose;
    RelayCheckCursor *check;
} RelayInputCursor;

bool relay_contract_inputs(struct TmProgram *, Space *, Arena *, CettaEvalEpisode *,
                           const SpaceRuleUse *, RelayInputCursor *);

/* Check syntax without executing it. A NULL expected type requests synthesis.
 * For conversion supply two terms and their common type. For RELAY_USES
 * the optional third input is (Without names) or (Opening names (Without
 * excluded)). With Opening, Infer in the type position requests synthesis.
 * RELAY_SPINE takes a synthesizing subject and separate operands in other.
 * RELAY_SOURCE reads an ordinary application from this program revision.
 * Its elaboration has to check independently of the live equations.
 * RELAY_DEFINITION also returns the checked declaration for publication.
 * RELAY_LEVELS reports the eliminator requirements of a written judgment.
 * A non-NULL limit restricts checking or conversion to that part of the tower. */
RelayJudgment relay_judge(struct TmProgram *, Arena *, CettaEvalEpisode *,
                          Atom *term, Atom *expected, Atom *other, RelayRequest request,
                          Atom *limit);

/* Include the source lookups, even the unsuccessful ones, when the
 * judgment can influence a later decision in a revised theory. */
RelayJudgment relay_judge_record(struct TmProgram *, Arena *, CettaEvalEpisode *,
                                 Atom *term, Atom *expected, Atom *other, RelayRequest request,
                                 Atom *limit, SpaceTheoryReads *reads);

/* A live, fixed-arrow application or return can keep the unfinished
 * operand and the remaining dependent result checks in its own arena. */
RelayJudgment relay_judge_contract(struct TmProgram *, Arena *, CettaEvalEpisode *,
                                  Atom *term, Atom *expected, SpaceTheoryReads *,
                                  RelayCheckCursor **);
bool relay_contract_check_current(const RelayCheckCursor *, const Space *);

#endif
