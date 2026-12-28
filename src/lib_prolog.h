#ifndef CETTA_LIB_PROLOG_H
#define CETTA_LIB_PROLOG_H

#include "atom.h"

#include <stdbool.h>
#include <stdint.h>

typedef struct CettaLibPrologRuntime CettaLibPrologRuntime;

typedef struct {
    uint64_t instance_id;
    uint64_t revision;
} CettaLibPrologReadToken;

typedef enum {
    CETTA_LIB_PROLOG_QUERY_UNAVAILABLE = 0,
    CETTA_LIB_PROLOG_QUERY_FAILED,
    CETTA_LIB_PROLOG_QUERY_OK,
    CETTA_LIB_PROLOG_QUERY_OPEN,
} CettaLibPrologQueryStatus;

CettaLibPrologRuntime *cetta_lib_prolog_runtime_new(void);
void cetta_lib_prolog_runtime_free(CettaLibPrologRuntime *runtime);
bool cetta_lib_prolog_runtime_set_working_dir(
    CettaLibPrologRuntime *runtime, const char *path);

/*
 * Final process-level shutdown for an adapter-owned Prolog engine.  Runtime
 * contexts must be freed first. A live context, nested foreign entry or live
 * worker episode refuses without closing admission. Success joins workers,
 * destroys detached engines and reclaims the owned engine. It is idempotent
 * and intentionally does not support creating another runtime afterward.
 */
bool cetta_lib_prolog_global_shutdown(void);

/*
 * Probe the optional engine and prepare this context's private module.
 * Merely constructing a CeTTa language context never initializes Prolog.
 */
bool cetta_lib_prolog_runtime_available(
    CettaLibPrologRuntime *runtime);

/* Snapshot the callable/import authority without preparing or probing the
 * optional engine.  Instance identity prevents ABA across runtime reuse;
 * revision advances whenever the callable registry can change. */
CettaLibPrologReadToken cetta_lib_prolog_read_token(
    CettaLibPrologRuntime *runtime);

/*
 * Run `goal` in the context-private Prolog module and return one explicit
 * MeTTa bag containing `projection` once per solution, in Prolog order.
 * Duplicate projections are retained.  A successful query with no solutions
 * returns the empty expression. If any projection is conditional, OPEN
 * supplies (prolog:conditional-answers REPLIES) with one tagged reply
 * per occurrence and the conditions needed for each open result.
 */
CettaLibPrologQueryStatus cetta_lib_prolog_query(
    CettaLibPrologRuntime *runtime, Arena *arena,
    Atom *goal, Atom *projection, Atom **answers);

#endif /* CETTA_LIB_PROLOG_H */
