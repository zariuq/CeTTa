#ifndef CETTA_LIBRARY_IO_H
#define CETTA_LIBRARY_IO_H

#include "atom.h"

typedef struct CettaIoRuntime CettaIoRuntime;
struct CettaLibraryContext;

CettaIoRuntime *cetta_io_runtime_new(void);
/* Portable CSP1 value policy, fixed before requests are submitted. Other
 * providers retain their own request-specific byte allowances. */
CettaIoRuntime *cetta_io_runtime_new_with_value_limit(size_t maximum_bytes);
void cetta_io_runtime_set_library_context(CettaIoRuntime *runtime, struct CettaLibraryContext *ctx);
void cetta_io_runtime_free(CettaIoRuntime *runtime);
/* The table of requests serves one operation at a time. */
void cetta_io_turn_take(CettaIoRuntime *runtime);
/* Whether an answer goes, or will go, to a space of the program (io:submit REQUEST
 * SPACE).  What has come is written there by a turn of the program's rules: */
bool cetta_io_addressed(const CettaIoRuntime *runtime);
/* that stands in their line after _look, whose caller has the table's turn, or */
void cetta_io_look(CettaIoRuntime *runtime);
/* after _rest, which sleeps until something has come.  False: none is due that a
 * rule waits for, or the wait was interrupted. */
bool cetta_io_rest(CettaIoRuntime *runtime);
/* Nobody will ask for the request ID any more; its turn is taken. */
void cetta_io_forget(CettaIoRuntime *runtime, uint64_t id);

/*
 * Dispatch the internal operations exported by lib/io.metta.  Provider
 * work runs independently of evaluation. Native workers own only C data;
 * arena atoms are built here at explicit poll/wait/read boundaries. This
 * adapter is ephemeral; the durable host uses the worker's recording hooks
 * instead.
 */
Atom *cetta_io_dispatch(CettaIoRuntime *runtime, struct Space *space, Arena *arena,
                        Atom *head, Atom **args, uint32_t nargs);

#endif
