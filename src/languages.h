#ifndef CETTA_LANGUAGES_H
#define CETTA_LANGUAGES_H

#include "call_outcome.h"
#include "library.h"
#include "space.h"

/* The languages of one program.
 *
 * A program is written in one language and may use others beside it.  Each
 * has one session in the run: its own program space, names and imports.  The
 * store of atoms is one for all.  So a space, a right or any other value made
 * in one of them is the same value in another, and a PeTTa rule can wait at
 * the world a Relay program writes. */

/* The library `languages`: (__cetta_lib_languages_in LANGUAGE EXPRESSION),
 * the answers EXPRESSION has as a program of LANGUAGE. */
bool cetta_languages_module_call(CettaLibraryContext *library, Space *space, Arena *arena,
                                 Atom *head, Atom **args, uint32_t nargs, CettaCallOutcome *out);

#endif
