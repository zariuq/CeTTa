#ifndef CETTA_LEAN_HISTORY_H
#define CETTA_LEAN_HISTORY_H

#include "lean_cli.h"
#include "checked.h"

typedef enum {
    LEAN_ACCEPT, LEAN_REFUSE, LEAN_DECLINE, LEAN_FAULT, LEAN_RESOURCE
} LeanVerdict;

/* The reader owns all terms and publishes only fully admitted blocks.
 * An observation has no authority to install a declaration. */
typedef struct LeanHistory LeanHistory;
typedef struct {
    size_t size, added, procedures;
    uint64_t work;
    const char *reason;
    CettaProofEngine engine;
} LeanHistoryInfo;

typedef struct {
    char *name;
    const char *kind;
    uint64_t type, proof;
    bool has_proof;
} LeanDeclaration;

/* An observation owns its strings. No authority to cite a declaration
 * leaves a temporary extension. */
typedef struct {
    LeanDeclaration root;
    char **axioms;
    size_t naxioms, added;
    char *attempted;
    const char *reason;
} LeanObservation;

LeanHistory *lean_history_new(const CettaLeanCliOpts *, CettaProofEngines, const char **error);
void lean_history_free(LeanHistory *);
LeanVerdict lean_history_read(LeanHistory *, FILE *, const CettaLeanCliOpts *);
LeanVerdict lean_history_check(LeanHistory *, FILE *, bool extend, LeanObservation *);
void lean_observation_free(LeanObservation *);
void lean_history_budget(LeanHistory *, uint64_t);
LeanHistoryInfo lean_history_info(const LeanHistory *);

/* Identities of the embedded specification and binary base, respectively.
 * They describe a successful check and are not inputs to it. */
typedef struct {
    char specification[65], binary[65];
} LeanReceiptBasis;
const LeanReceiptBasis *lean_receipt_basis(void);

/* Caller owns the returned name and explanation strings. Indexing starts
 * at zero. The first unfilled index names the failed block, when known. */
char *lean_history_name(const LeanHistory *, size_t index);
bool lean_history_lookup(LeanHistory *, const char *root, LeanDeclaration *);
bool lean_history_axioms(LeanHistory *, const char *root, char ***names, size_t *count);
void lean_names_free(char **, size_t count);
char *lean_history_explain(LeanHistory *, const char *, bool last_input, LeanVerdict *);
#endif
