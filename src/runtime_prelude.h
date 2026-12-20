#ifndef CETTA_RUNTIME_PRELUDE_H
#define CETTA_RUNTIME_PRELUDE_H
#include "space.h"
#include "session.h"

/* Shared CLI/embedding initialization, under the host's active name domain. */
bool cetta_runtime_load_prelude(Space *, Arena *, CettaLanguageId,
                               const CettaProfile *);

/* A signature in the imported prefix is a witness that the written
 * arguments fit. The preflight refuses a call only when every signature
 * refuses it. Extra declarations cannot invalidate this witness.
 * Remember only these shapes, never a borrowed type or a row pointer. */
enum {
    HE_LIBRARY_ONCE = 1u,
    HE_LIBRARY_LET = 2u,
    HE_LIBRARY_FOLD = 4u,
    HE_LIBRARY_CONTEXT = 8u,
    HE_LIBRARY_CAR = 16u,
    HE_LIBRARY_CDR = 32u,
};

unsigned cetta_he_prelude_shapes(const Space *space);
#endif
