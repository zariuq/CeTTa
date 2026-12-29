#ifndef CETTA_GSLT_LOWERING_H
#define CETTA_GSLT_LOWERING_H

#include "cesta.h"
#include "source.h"

/* In-memory view of a closed presentation for a declared-step target.
 * A declined projection leaves the source available to other consumers. */
typedef struct {
    const char *text;
    size_t rules, frames;
} GsltProgram;

bool cetta_gslt_declared_program(CeGrammar *grammar, CeArena *arena, CeTree *root,
                                 const char *entry, GsltProgram *out);

/* The first text has already been parsed as root by the caller.
 * Resolve every import against this closed catalog of texts. */
bool cetta_gslt_declared_sources(CeGrammar *grammar, CeArena *arena, CeTree *root,
                                 const CettaGsltSource *sources, size_t count,
                                 CettaGsltLibrary library, const char *entry, GsltProgram *out);

#endif
