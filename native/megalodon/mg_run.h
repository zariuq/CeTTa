#ifndef CETTA_MEGALODON_RUN_H
#define CETTA_MEGALODON_RUN_H

/*
 * Running Megalodon documents as the megalodon binary runs them: the
 * signatures (-I) first, in order, then the document, each read by
 * mg_source and evaluated by mg_elab item by item.
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdio.h>

#include "mg_elab.h"

typedef struct {
    const char *path; /* NULL for the command line's standard input */
    bool signature;
} MgRunFile;

typedef enum {
    MG_RUN_OK = 0,
    MG_RUN_FAILURE = 1,     /* a syntax error or failure, as Megalodon reports it */
    MG_RUN_EXCEPTION = 2,   /* where Megalodon stops with an uncaught exception */
    MG_RUN_REFUSED = 3,     /* the kernel refused what Megalodon accepts */
    MG_RUN_UNREADABLE = 4,  /* a file could not be read */
    MG_RUN_RESOURCE = 5,    /* memory or stack ran out: no verdict */
    MG_RUN_INTERRUPTED = 6, /* the caller gave the run up (MgElabOptions) */
    MG_RUN_PENDING = 7,     /* the original proof request remains open */
} MgRunStatus;

/* Evaluate the files in order, stopping at the first that does not go
 * through.  `message` receives what stopped it: Megalodon's syntax error
 * or failure text (one or two lines), the uncaught exception, the kernel's
 * refusal, what ran out, or the unreadable path. A pending tactic
 * gives MG_RUN_PENDING with no error message. */
MgRunStatus mg_run_files(MgElab *e, const MgRunFile *files, int count, char *message, size_t cap);

#endif
