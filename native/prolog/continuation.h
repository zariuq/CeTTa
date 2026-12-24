#ifndef CETTA_PROLOG_CONTINUATION_H
#define CETTA_PROLOG_CONTINUATION_H

#include "prolog.h"
#include "search_machine.h"

/* A session lends a machine endpoint to CeTTa's scheduler. Capture moves
 * the query's control, bindings and readout into one owned continuation.
 * Until restore, next returns PL_PENDING and clause edits remain possible.
 * Restoration succeeds once, on the same live session. Discard cancels
 * the query. Closing the query or session invalidates any queued handle.
 * All operations on a session and its continuation are serialized. */
CettaContinuationMachine cetta_prolog_machine(PlSession *);

#endif
