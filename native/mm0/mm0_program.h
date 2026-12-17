#ifndef CETTA_MM0_PROGRAM_H
#define CETTA_MM0_PROGRAM_H
#include "mm0.h"
#include "../../src/proof_program.h"
#include <stdio.h>

extern const CettaProofLanguage mm0_instructions;

/* A borrowed byte string or a borrowed input stream at the start of
 * either document. Neither stream needs to support seeking. */
typedef struct {
    const uint8_t *bytes;
    size_t size;
    FILE *stream;
} Mm0Source;

/* A supplied library makes the public claims independent. Proofs may
 * cite the library and prior private lemmas. Counts become available
 * only after the entire file and specification agree. */
typedef struct {
    const CettaProofProgram *program;
    const Mm0Theory *library;
    size_t claims;
    Mm0TheoryStats *counts;
    uint64_t *bytes_read;
} Mm0Verification;

Mm0Status mm0_load_mmb_with(Mm0Verification, Mm0Theory *, Mm0Source proof,
                             Mm0Source spec, const Mm0Options *, Mm0Error *);
#endif
