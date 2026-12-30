#ifndef CETTA_GSLT_H
#define CETTA_GSLT_H

#include <stdbool.h>
#include <stddef.h>
#include <stdio.h>
#include "source.h"

#ifdef __cplusplus
extern "C" {
#endif

/* An immutable, typed presentation with its higher-order Transform program.
 * The program describes a particular reading of the declarations. Its
 * structural equations, external premises and reverse coverage are retained
 * in the presentation for observation clients. */
typedef struct CettaGslt CettaGslt;
typedef struct {
    const char *allocate;
    const char *reflect;
    CettaGsltLibrary library;
    /* Local to the entry module and the selected theory. */
    const char *strategy;
    /* A list of term abbreviations in the selected signature. */
    const char *notation;
} CettaGsltReading;

/* Empty theory selects the module's entry. A catalog of texts is closed
 * under relative imports. Neither constructor retains any input buffer. */
CettaGslt *cetta_gslt_open(const char *file, const char *theory, CettaGsltReading reading, FILE *err);
CettaGslt *cetta_gslt_open_sources(const CettaGsltSource *sources, size_t count, const char *theory,
                                   CettaGsltReading reading, FILE *err);
void cetta_gslt_close(CettaGslt *language);

/* Returned text and port arrays are borrowed until the language is closed.
 * A port lists binder domains from outermost to innermost. The binder names
 * array, when present, may have null entries for anonymous slots. */
typedef struct {
    const char *name, *result;
    size_t levels;
    const char *const *domains;
    const char *const *binders;
} CettaGsltPort;
const char *cetta_gslt_name(const CettaGslt *language);
const char *cetta_gslt_program(const CettaGslt *language);
size_t cetta_gslt_constructors(const CettaGslt *language);
bool cetta_gslt_constructor(const CettaGslt *language, size_t index, const char **name,
                            const char **result, size_t *arity);
bool cetta_gslt_port(const CettaGslt *language, size_t index, size_t argument, CettaGsltPort *port);
/* An indexed declaration has a telescope in Transform syntax. Its
 * leading sort parameters are included in the argument count. */
bool cetta_gslt_telescope(const CettaGslt *language, size_t index, const char **type,
                          size_t *sort_parameters);
/* A variadic port has a block of zero or more binders at domains[0].
 * Any remaining domains describe the function returned by that block. */
bool cetta_gslt_variadic(const CettaGslt *language, size_t index, size_t argument);

#ifdef __cplusplus
}
#endif
#endif
