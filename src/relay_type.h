#ifndef CETTA_RELAY_TYPE_H
#define CETTA_RELAY_TYPE_H

#include "abt.h"
#include "eval_completion.h"
#include "nik_direct_authority.h"
#include "space.h"

typedef enum {
    RELAY_SYNTHESIZE, RELAY_NORMALIZE, RELAY_SPECIALIZE, RELAY_ELABORATE, RELAY_INDUCTION,
    RELAY_CONTRACT, RELAY_EXECUTE
} RelayRequest;

typedef struct {
    CettaNikOutcomeV1 outcome;
    Atom *type;
    Atom *normal;
    Atom *residual;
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

/* Check syntax without executing it. A NULL expected type requests synthesis.
 * For a conversion request supply two terms and their common type. */
RelayJudgment relay_judge(struct TmProgram *, Arena *, CettaEvalEpisode *,
                          Atom *term, Atom *expected, Atom *other, RelayRequest request);

#endif
