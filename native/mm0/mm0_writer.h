#ifndef CETTA_MM0_WRITER_H
#define CETTA_MM0_WRITER_H

/* Direct MMB output over a checked base library. A statement is supplied
 * independently of its proof. The only proof constructors are a reference
 * to a statement hypothesis and application of a library or private
 * theorem. Private lemmas expose only their statements across graphs. */
#include "mm0_internal.h"
#include "../tcalc/tcalc_cursor.h"
#include "../tcalc/tcalc_pool.h"
#include "../../src/string_ops.h"
#include <stdio.h>

typedef TcTerm MmbTerm;
typedef TcTerm MmbProof;
typedef struct MmbLemma MmbLemma;
enum { MMB_MAX_HYPOTHESES = 256 };
typedef struct {
    const char *name;
    uint64_t type; /* mmb.md argument descriptor */
} MmbArgument;

typedef struct {
    const char *name;
    const MmbArgument *vars;
    uint32_t nargs;
    const MmbTerm *hyps;
    uint32_t nhyps;
    MmbTerm conclusion;
} MmbStatement;

typedef struct {
    Mm0Theory *base;
    const uint8_t *binary;
    size_t binary_size;
    CettaByteBuffer text, table, descriptors;
    FILE *statements, *proofs;
    uint64_t verified_bytes;
    bool finished;
    Mm0NameMap labels;
    Mm0Arena names;
    uint64_t applications, references;
    uint32_t peak_heap, locals;
    Mm0Error error;
} MmbWriter;

typedef struct {
    MmbWriter *writer;
    TcTerms *terms;
    MmbStatement statement;
    uint32_t dummy_sort;
    uintptr_t anchor;
    size_t stack;
} MmbGraph;

bool mmb_writer_open(MmbWriter *, const uint8_t *binary, size_t binary_size,
                     const uint8_t *spec, size_t spec_size, const char *preface);
void mmb_writer_close(MmbWriter *);
bool mmb_graph_open(MmbGraph *, MmbWriter *, const char *dummy_sort);
void mmb_graph_close(MmbGraph *);
/* Named statements are public and unnamed ones are private. */
bool mmb_statement(MmbGraph *, MmbStatement);
bool mmb_prove(MmbGraph *, MmbProof);
const MmbLemma *mmb_prove_local(MmbGraph *, MmbProof);
/* Finish into a new seekable update stream. The assembled document
 * is checked before the caller can publish it. Replay accepts a pipe. */
bool mmb_finish(MmbWriter *, FILE *);
bool mmb_verify(MmbWriter *, FILE *);
bool mmb_write_spec(MmbWriter *, FILE *);
bool mmb_error(MmbWriter *, Mm0Status, const char *reason);

MmbTerm mmb_variable(MmbGraph *, uint32_t);
MmbTerm mmb_operator(MmbGraph *, const char *name, const MmbTerm *, uint32_t);
MmbProof mmb_hypothesis(MmbGraph *, uint32_t);
/* With goal zero, infer the conclusion from the premises. */
MmbProof mmb_apply(MmbGraph *, const char *name, MmbTerm goal, const MmbProof *, uint32_t);
/* Instantiate the hypotheses of a library theorem in order. The caller
 * supplies proofs. The ordinary application check rechecks their claims. */
typedef MmbProof (*MmbDischarge)(void *, MmbTerm);
MmbProof mmb_derive(MmbGraph *, const char *name, const MmbTerm *values, uint32_t count,
                    MmbDischarge discharge, void *context);
MmbProof mmb_invoke(MmbGraph *, const MmbLemma *, const MmbTerm *values, uint32_t count,
                    MmbDischarge discharge, void *context);

static inline MmbTerm mmb_arg(const MmbGraph *g, MmbTerm expr, uint32_t i) {
    return i == UINT32_MAX ? 0 : tc_child(tc_children(g->terms, expr), i + 1);
}
static inline MmbTerm mmb_claim(const MmbGraph *g, MmbProof proof) {
    return mmb_arg(g, proof, 0);
}
static inline bool mmb_is_variable(const MmbGraph *g, MmbTerm e) {
    return e && tc_kind(g->terms, e) == TC_INTEGER;
}
static inline uint32_t mmb_head(const MmbGraph *g, MmbTerm e) {
    TcTerm head = tc_child(tc_children(g->terms, e), 0);
    return head ? (uint32_t)tc_value(g->terms, head) : UINT32_MAX;
}
static inline const char *mmb_symbol(const MmbGraph *g, MmbTerm e) {
    uint32_t i = mmb_head(g, e);
    return i < g->writer->base->nterms ? g->writer->base->terms[i].name : "";
}

#endif
