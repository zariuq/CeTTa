#ifndef CETTA_RELAY_TYPE_H
#define CETTA_RELAY_TYPE_H

#include "abt.h"
#include "eval_completion.h"
#include "nik_direct_authority.h"
#include "space.h"

typedef enum {
    RELAY_SYNTHESIZE, RELAY_NORMALIZE, RELAY_SPECIALIZE, RELAY_ELABORATE, RELAY_INDUCTION,
    RELAY_CONTRACT, RELAY_EXECUTE, RELAY_USES, RELAY_SPINE, RELAY_LEVELS, RELAY_SOURCE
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

/* Choose a matching view of an already checked Nat argument. */
Atom *relay_natural_argument(const struct TmProgram *program, Arena *arena, Atom *call,
                            unsigned position, Atom *number, Atom *witness);

/* Check syntax without executing it. A NULL expected type requests synthesis.
 * For conversion supply two terms and their common type. For RELAY_USES
 * the optional third input is (Without names) or (Opening names (Without
 * excluded)). With Opening, Infer in the type position requests synthesis.
 * RELAY_SPINE takes a synthesizing subject and separate operands in other.
 * RELAY_SOURCE reads an ordinary application from this program revision.
 * Its elaboration has to check independently of the live equations.
 * RELAY_LEVELS reports the eliminator requirements of a written judgment.
 * A non-NULL limit restricts checking or conversion to that part of the tower. */
RelayJudgment relay_judge(struct TmProgram *, Arena *, CettaEvalEpisode *,
                          Atom *term, Atom *expected, Atom *other, RelayRequest request,
                          Atom *limit);

#endif
