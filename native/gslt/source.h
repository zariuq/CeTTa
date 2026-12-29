#ifndef CETTA_GSLT_SOURCE_H
#define CETTA_GSLT_SOURCE_H

#include <stddef.h>

/* A closed catalog refers to sources by relative logical name. */
typedef struct {
    const char *name;
    const char *bytes;
    size_t length;
} CettaGsltSource;

/* Look beside the importing document first, then in these directories
 * in order. With supplied texts these are directories in the catalog.
 * The array and its names are borrowed only while opening a language. */
typedef struct {
    const char *const *directories;
    size_t count;
} CettaGsltLibrary;

/* A label identifies the instantiated equation in this presentation.
 * The declaring theory stays visible after joins and applications. */
typedef struct {
    const char *theory, *law;
} CettaGsltLaw;

#endif
