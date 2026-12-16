#ifndef CETTA_MM0_PROGRAM_H
#define CETTA_MM0_PROGRAM_H
#include "mm0.h"
#include "../../src/proof_program.h"

extern const CettaProofLanguage mm0_instructions;

Mm0Status mm0_load_mmb_with(const CettaProofProgram *, Mm0Theory *, const uint8_t *, size_t,
                             const char *, size_t, const Mm0Options *, Mm0Error *);
#endif
