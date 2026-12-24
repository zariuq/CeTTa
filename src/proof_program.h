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

/* First the result sort, then the operand sorts. An operand (X->Y->Z)
 * binds an X and then a Y in a body of sort Z. */
typedef struct { const char *name, *signature; } CettaProofOperation;
struct CettaProofProgram;
typedef struct {
    const CettaProofQuestion *questions;
    size_t count;
    const CettaProofOperation *operations;
    size_t symbols;
    /* A kernel can refuse a well-sorted answer to one of the questions,
     * when its machine would not run what the answer says. */
    bool (*admits)(const struct CettaProofProgram *, size_t question);
} CettaProofLanguage;

enum { PROOF_INVALID, PROOF_SCOPE, PROOF_VARIABLE, PROOF_OPERATIONS };
/* The procedure is immutable after scope and sort checking. An operation
 * or a binder borrows its ordered children from the original term pool.
 * A variable has no children and records its checked binding depth. */
typedef struct {
    uint16_t operation, arity;
    uint32_t first;
} CettaProofNode;
struct TcTerms;
typedef struct CettaProofProgram {
    struct TcTerms *terms;
    CettaProofEngine engine;
    uint32_t *answers;
    CettaProofNode *nodes;
    const uint32_t *items;
} CettaProofProgram;

static inline uint16_t proof_op(const CettaProofProgram *p, uint32_t term) {
    return p->nodes[term].operation;
}

static inline uint32_t proof_arg(const CettaProofProgram *p, uint32_t term, uint32_t i) {
    CettaProofNode n = p->nodes[term];
    return i < n.arity ? p->items[n.first + i] : 0;
}

static inline uint32_t proof_index(const CettaProofProgram *p, uint32_t variable) {
    return p->nodes[variable].first;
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
