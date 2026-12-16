#ifndef CETTA_MG_CLI_H
#define CETTA_MG_CLI_H

#include "../../src/proof_program.h"

extern const CettaProofLanguage mg_inference;

/* Megalodon options, zero or more signatures and the main document. */
int cetta_mg_run_files(int count, char **args, const CettaProofProgram *first,
                       const CettaProofProgram *second);

#endif
