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

/* First the result sort, then the operand sorts. An operand (X->Y)
 * binds an X in a body of sort Y. */
typedef struct { const char *name, *signature; } CettaProofOperation;
typedef struct {
    const CettaProofQuestion *questions;
    size_t count;
    const CettaProofOperation *operations;
    size_t symbols;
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

/* A scoped operation borrows an operand for the duration of its body.
 * The program reader checks the sort of every occurrence at that depth.
 * No allocation or copy of the operand is needed, even for nested reads. */
typedef struct CettaProofBinding {
    void *value;
    const struct CettaProofBinding *outer;
} CettaProofBinding;

static inline void *proof_bound(const CettaProofProgram *p, const CettaProofBinding *env,
                                uint32_t variable) {
    if (proof_op(p, variable) != PROOF_VARIABLE) return NULL;
    uint32_t i = proof_index(p, variable);
    while (env && i--) env = env->outer;
    return env ? env->value : NULL;
}

bool cetta_proof_program_open(CettaProofProgram *, CettaCheckRoute,
                              CettaProofEngine, const CettaProofLanguage *);
bool cetta_proof_program_read(CettaProofProgram *, CettaProofEngine,
                              const CettaProofLanguage *, const uint8_t *, size_t);
void cetta_proof_program_close(CettaProofProgram *);

/* A host owns the procedures for the lifetime of the theory. Native
 * arithmetic and inference need no interpreter object. */
typedef struct {
    CettaProofProgram primary, peer;
} CettaProofPrograms;

bool cetta_proof_programs_open(CettaProofPrograms *, CettaCheckRoute,
                               CettaProofEngines, const CettaProofLanguage *);
void cetta_proof_programs_close(CettaProofPrograms *);
#endif
