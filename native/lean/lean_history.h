#ifndef CETTA_LEAN_HISTORY_H
#define CETTA_LEAN_HISTORY_H

#include "lean_kernel.h"

/* A session owns its admitted prefix. Names, expression indices and
 * levels in the input reader are local to each new export. */
typedef struct {
    LeanKernel kernels[2];
    size_t engines;
    LeanTerm *roots;
    size_t size, capacity, start;
    LeanTerm attempted;
    uint64_t budget, total_work;
    char digest[65];
    double elapsed_ms;
} LeanHistory;

bool lean_history_open(LeanHistory *, const CettaLeanCliOpts *, CettaProofEngines);
void lean_history_close(LeanHistory *);
LeanVerdict lean_history_read(LeanHistory *, FILE *, const CettaLeanCliOpts *);
const LeanDecl *lean_history_root(LeanHistory *, const char *);
char *lean_history_explain(LeanHistory *, const char *, LeanVerdict *);
char *lean_display_name(const LeanKernel *, LeanTerm);
const char *lean_decl_kind(LeanDeclKind);
bool lean_decl_hashes(const LeanKernel *, const LeanDecl *, uint64_t *type, uint64_t *value);
bool lean_axioms(const LeanKernel *, const LeanDecl *, char ***names, size_t *count);
void lean_names_free(char **, size_t count);

typedef struct {
    TcTermMemo seen;
    LeanTerm *todo;
    size_t size, capacity;
} LeanReferences;

bool lean_collect(const LeanKernel *, LeanReferences *, LeanTerm, bool transitive);
void lean_references_free(LeanReferences *);

#endif
