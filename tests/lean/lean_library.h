#ifndef CETTA_LEAN_LIBRARY_H
#define CETTA_LEAN_LIBRARY_H

#include "lean_history.h"

/* A library owns the admitted declarations, their display data and the
 * budget policy. Callers serialize access, including temporary checks. */
typedef struct LeanLibrary LeanLibrary;

LeanLibrary *lean_library_new(const CettaLeanCliOpts *, const char **error);
void lean_library_free(LeanLibrary *);
void lean_library_budget(LeanLibrary *, uint64_t);
LeanHistoryInfo lean_library_info(const LeanLibrary *);
LeanVerdict lean_library_read(LeanLibrary *, FILE *, bool retain, bool observe, LeanObservation *);
char *lean_library_name(const LeanLibrary *, size_t index);
bool lean_library_lookup(LeanLibrary *, const char *root, LeanDeclaration *);
bool lean_library_axioms(LeanLibrary *, const char *root, char ***names, size_t *count);
char *lean_library_explain(LeanLibrary *, const char *, LeanVerdict *);
#endif
