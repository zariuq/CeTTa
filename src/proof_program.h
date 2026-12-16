#ifndef CETTA_PROOF_PROGRAM_H
#define CETTA_PROOF_PROGRAM_H

#include "checked.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Evaluate the kernel's functions on the constructors of its input.
 * The operands are formal parameters. The resulting compositions are
 * shared by all occurrences of the same constructor in a document.
 * A parameter beginning with ^ is a body over one bound variable. */
typedef struct {
    const char *function, *constructor;
    const char *fields[6];
    char result;
} CettaProofQuestion;

/* First the result sort, then the operand sorts. A lowercase operand
 * denotes a scope whose body has the corresponding uppercase sort.
 * The language supplies the sort of a bound variable. */
typedef struct { const char *name, *signature; } CettaProofOperation;
typedef struct {
    const CettaProofQuestion *questions;
    size_t count;
    const CettaProofOperation *operations;
    size_t symbols;
    char variable;
} CettaProofLanguage;

enum { PROOF_INVALID, PROOF_SCOPE, PROOF_VARIABLE, PROOF_OPERATIONS };
struct TcTerms;
typedef struct CettaProofProgram {
    struct TcTerms *terms;
    CettaProofEngine engine;
    uint32_t *answers;
    uint16_t *operators;
    uint32_t (*item)(const struct TcTerms *, uint32_t, uint32_t);
    int64_t (*integer)(const struct TcTerms *, uint32_t);
} CettaProofProgram;

static inline uint16_t proof_op(const CettaProofProgram *p, uint32_t term) {
    return p->operators[term];
}

static inline uint32_t proof_arg(const CettaProofProgram *p, uint32_t term, uint32_t i) {
    return p->item(p->terms, term, i+1);
}

static inline uint32_t proof_index(const CettaProofProgram *p, uint32_t variable) {
    return (uint32_t)p->integer(p->terms, proof_arg(p, variable, 0));
}

bool cetta_proof_program_open(CettaProofProgram *, CettaCheckRoute,
                              CettaProofEngine, const CettaProofLanguage *);
bool cetta_proof_program_read(CettaProofProgram *, CettaProofEngine,
                              const CettaProofLanguage *, const uint8_t *, size_t);
void cetta_proof_program_close(CettaProofProgram *);
#endif
